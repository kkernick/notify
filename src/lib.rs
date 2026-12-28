#![doc = include_str!("../README.md")]

use console::{StyledObject, style};
use dbus::{
    Message, MessageType,
    arg::Variant,
    blocking::{BlockingSender, LocalConnection, SyncConnection},
    channel::MatchingReceiver,
    message::MatchRule,
};
use heck::ToTitleCase;
use log::{Level, Record};
use nix::errno;
use parking_lot::{Mutex, ReentrantMutex};
use std::{
    borrow::Cow,
    collections::HashMap,
    env,
    fmt::{self, Write},
    io::{IsTerminal, stderr, stdout},
    process,
    sync::{
        Arc, LazyLock, OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};
use thiserror::Error;

/// The current log level, set by the `RUST_LOG` environment variable
pub static LEVEL: LazyLock<log::Level> = LazyLock::new(|| {
    env::var("RUST_LOG").map_or(Level::Error, |e| match e.to_lowercase().as_str() {
        "trace" => log::Level::Trace,
        "warn" => log::Level::Warn,
        "info" => log::Level::Info,
        "debug" => log::Level::Debug,
        _ => log::Level::Error,
    })
});

/// The current level to which messages should be notified.
///
/// By default, only errors cause prompts. This is controlled via the
/// NOTIFY environment variable.
pub static PROMPT_LEVEL: LazyLock<Option<log::Level>> = LazyLock::new(|| {
    env::var("NOTIFY").map_or(Some(Level::Error), |e| match e.to_lowercase().as_str() {
        "none" => None,
        "trace" => Some(log::Level::Trace),
        "warn" => Some(log::Level::Warn),
        "info" => Some(log::Level::Info),
        "debug" => Some(log::Level::Debug),
        _ => Some(log::Level::Error),
    })
});

/// The global Logger
static LOGGER: OnceLock<NotifyLogger> = OnceLock::new();

/// A lock to ensure only a single thread can log at a time.
static LOCK: LazyLock<ReentrantMutex<()>> = LazyLock::new(ReentrantMutex::default);

/// A custom Notifier that the LOGGER will use, if set.
static NOTIFIER: OnceLock<Box<Notifier>> = OnceLock::new();

/// The maximum number of consecutive session-bus failures tolerated before this
/// process stops attempting desktop notifications and falls back to the console.
const MAX_BUS_FAILURES: usize = 3;

/// Counts consecutive session-bus failures
static BUS_FAILURES: AtomicUsize = AtomicUsize::new(0);

/// The cached session-bus connection used to send notifications.
static SESSION: OnceLock<SyncConnection> = OnceLock::new();

/// The application name reported to the notification server.
static APP_NAME: LazyLock<String> = LazyLock::new(|| {
    env::current_exe()
        .ok()
        .and_then(|path| {
            path.file_name()
                .map(|name| name.to_string_lossy().to_title_case())
        })
        .unwrap_or_else(|| "Notify".to_owned())
});

/// A D-Bus Map
#[allow(clippy::absolute_paths)]
type VariantMap<'a> = HashMap<&'a str, Variant<Box<dyn dbus::arg::RefArg>>>;

/// A Notifier function, which accepts the Record and Level of each Log, and
/// returns whether the logging was successful.
type Notifier = dyn Fn(&Record, Level) -> bool + Send + Sync + 'static;

/// Errors for the `NotifyLogger`.
#[derive(Debug, Error)]
pub enum Error {
    /// Errors with the dbus crate
    #[error("Failed to communicate with the user bus: {0}")]
    Dbus(#[from] dbus::Error),

    /// Miscellaneous errors returning an Errno.
    #[error("System error: {0}")]
    Errno(#[from] errno::Errno),

    /// Errors initializing the Logger.
    #[error("Failed to initialize logger")]
    Init,

    /// Errors setting the Notifier.
    #[error("Failed to set notify logger")]
    Set,

    /// The session bus was unavailable, or the reply was unexpected.
    #[error("No usable session-bus connection, or an unexpected reply")]
    Connection,

    /// Timeout waiting for response
    #[error("Timeout waiting for response")]
    Timeout,
}

/// The urgency level of a Notification.
/// The Desktop Environment is free to interpret this as it wants.
/// This should, therefore, be seen as a suggestion.
#[derive(Default, Clone, Copy, Debug)]
#[cfg_attr(feature = "clap", derive(clap::ValueEnum))]
pub enum Urgency {
    Low,

    #[default]
    Normal,

    Critical,
}
impl Urgency {
    /// Get the Byte for this Urgency Level, to send across the Bus.
    const fn byte(self) -> u8 {
        match self {
            Self::Low => 0,
            Self::Normal => 1,
            Self::Critical => 2,
        }
    }
}
impl fmt::Display for Urgency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Low => write!(f, "low"),
            Self::Normal => write!(f, "normal"),
            Self::Critical => write!(f, "critical"),
        }
    }
}

/// Where a notification was delivered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Delivery {
    /// The notification was sent to the desktop via the user session bus.
    Desktop,

    /// The notification was printed to the console instead, because the
    /// session bus was unavailable or the message could not be delivered.
    Console,
}

/// Remove control characters from a string.
fn sanitize(content: &str) -> Cow<'_, str> {
    if content.chars().any(char::is_control) {
        Cow::Owned(content.chars().filter(|c| !c.is_control()).collect())
    } else {
        Cow::Borrowed(content)
    }
}

/// Convert the HTML tags defined by the Notification Spec to console formatting.
#[allow(
    clippy::arithmetic_side_effects,
    reason = "Indices are bounded by the content length, so the additions cannot overflow."
)]
fn style_tag<F>(content: &str, open: &str, close: &str, style: F) -> String
where
    F: Fn(&str) -> StyledObject<&str>,
{
    let mut out = String::with_capacity(content.len());
    let mut rest = content;
    while let Some(start) = rest.find(open) {
        out.push_str(&rest[..start]);
        let after_open = &rest[start + open.len()..];
        if let Some(end) = after_open.find(close) {
            out.push_str(&style(&after_open[..end]).force_styling(true).to_string());
            rest = &after_open[end + close.len()..];
        } else {
            out.push_str(open);
            rest = after_open;
        }
    }
    out.push_str(rest);
    out
}

/// Construct a Message to send across the User Bus.
#[allow(clippy::ref_option, clippy::unwrap_used)]
fn get_msg(
    title: &str,
    body: &str,
    timeout: &Option<Duration>,
    urgency: Option<Urgency>,
    actions: Option<&Vec<String>>,
) -> Message {
    let mut hints = VariantMap::new();
    if let Some(urgency) = urgency {
        let _ = hints.insert("urgency", Variant(Box::new(urgency.byte())));
    }
    let _ = hints.insert(
        "sender-pid",
        Variant(Box::new(i32::try_from(process::id()).unwrap_or(i32::MAX))),
    );

    let a_placeholder = Vec::new();
    let a = actions.unwrap_or(&a_placeholder);

    Message::new_method_call(
        "org.freedesktop.Notifications",
        "/org/freedesktop/Notifications",
        "org.freedesktop.Notifications",
        "Notify",
    )
    .unwrap()
    // App Name
    .append1(APP_NAME.as_str())
    // Replace ID and Icon are empty
    .append2(0u32, "")
    // Summary and Body
    .append2(title, body)
    // Actions and Hints
    .append2(a, hints)
    // Timeout
    .append1(timeout.map_or(-1, |timeout| {
        i32::try_from(timeout.as_millis()).unwrap_or(i32::MAX)
    }))
}

/// Record a session-bus failure
fn note_bus_failure() {
    let _ = BUS_FAILURES.fetch_add(1, Ordering::Relaxed);
}

/// Send a method call on the cached session-bus connection and await the
/// reply, recording failures for the circuit breaker.
fn send_bus_call(msg: Message) -> Result<Message, Error> {
    if BUS_FAILURES.load(Ordering::Relaxed) >= MAX_BUS_FAILURES {
        return Err(Error::Connection);
    }
    let connection = SESSION.get().map_or_else(
        || {
            SyncConnection::new_session().map_or_else(
                |_| {
                    note_bus_failure();
                    None
                },
                |connection| {
                    let _ = SESSION.set(connection);
                    SESSION.get()
                },
            )
        },
        Some,
    );
    let Some(connection) = connection else {
        return Err(Error::Connection);
    };
    match connection.send_with_reply_and_block(msg, Duration::from_secs(1)) {
        Ok(reply) => {
            BUS_FAILURES.store(0, Ordering::Relaxed);
            Ok(reply)
        }
        Err(error) => {
            note_bus_failure();
            Err(error.into())
        }
    }
}

/// Send a stateless Notification across the User Bus.
pub fn notify(
    title: impl Into<Cow<'static, str>>,
    body: impl Into<Cow<'static, str>>,
    timeout: Option<Duration>,
    urgency: Option<Urgency>,
) -> Delivery {
    let title = title.into();
    let body = body.into();

    let msg = get_msg(&title, &body, &timeout, urgency, None);
    if send_bus_call(msg).is_ok() {
        Delivery::Desktop
    } else {
        let title = sanitize(&title);
        let body = sanitize(&body);
        let mut console = format!(
            "{}: {body}",
            match urgency.unwrap_or_default() {
                Urgency::Low => style(&*title).blue().bold(),
                Urgency::Normal => style(&*title).bold(),
                Urgency::Critical => style(&*title).red().bold(),
            }
            .force_styling(true),
        );
        console = style_tag(&console, "<b>", "</b>", |tag: &str| style(tag).bold());
        console = style_tag(&console, "<i>", "</i>", |tag: &str| style(tag).italic());
        let _lock = LOCK.lock();
        println!("{console}");
        Delivery::Console
    }
}

/// Send a Notification across the User Bus with a set of Actions.
///
/// The returned value is the key of the action invoked by the user. Note that
/// notification IDs are assigned by the notification server and are shared by
/// all applications using it
///
/// # Errors
/// This function will fail if the notification could not be sent, if the
/// session bus was lost while waiting, or if no action was invoked within
/// `wait`.
pub fn action(
    title: impl Into<Cow<'static, str>>,
    body: impl Into<Cow<'static, str>>,
    timeout: Option<Duration>,
    urgency: Option<Urgency>,
    actions: Vec<(impl Into<String>, impl Into<String>)>,
    wait: Option<Duration>,
) -> Result<String, Error> {
    let title = title.into();
    let body = body.into();

    // Format the actions as alternating key/value pairs.
    let mut a = Vec::new();
    for (key, value) in actions {
        a.push(key.into());
        a.push(value.into());
    }

    let msg = get_msg(&title, &body, &timeout, urgency, Some(&a));

    // Start monitoring sending, so an action invoked immediately is not missed.
    let monitor = LocalConnection::new_session()?;

    let mut rule = MatchRule::new()
        .with_path("/org/freedesktop/Notifications")
        .with_interface("org.freedesktop.Notifications")
        .with_member("ActionInvoked")
        .with_type(MessageType::Signal);

    let proxy = monitor.with_proxy(
        "org.freedesktop.DBus",
        "/org/freedesktop/DBus",
        Duration::from_secs(1),
    );

    let owner: Result<(String,), dbus::Error> = proxy.method_call(
        "org.freedesktop.DBus",
        "GetNameOwner",
        ("org.freedesktop.Notifications",),
    );
    if let Ok((owner,)) = owner {
        rule = rule.with_sender(Cow::Owned(owner));
    }

    let _: () = proxy.method_call(
        "org.freedesktop.DBus.Monitoring",
        "BecomeMonitor",
        (vec![rule.match_str()], 0u32),
    )?;

    // Buffer action signals until the notification's ID is known.
    let pending = Arc::new(Mutex::new(Vec::<(u32, String)>::new()));
    let pending_clone = Arc::clone(&pending);
    let _ = monitor.start_receive(
        rule,
        Box::new(move |msg: Message, _conn: &LocalConnection| -> bool {
            if let Ok((notif_id, action_key)) = msg.read2() {
                pending_clone.lock().push((notif_id, action_key));
            }
            true
        }),
    );

    let id = send_bus_call(msg)?.get1::<u32>().ok_or(Error::Connection)?;
    let wait = wait.unwrap_or(Duration::from_secs(10));
    let start = Instant::now();
    while start.elapsed() < wait {
        if monitor.process(Duration::from_secs(1)).is_err() {
            break;
        }
        let action = {
            let mut pending = pending.lock();
            pending
                .iter()
                .position(|(pending_id, _)| *pending_id == id)
                .map(|index| pending.remove(index).1)
        };
        if let Some(action) = action {
            return Ok(action);
        }
    }

    Err(Error::Timeout)
}

/// Get the color that should be used for particular log level.
#[must_use]
pub fn level_color(level: log::Level) -> StyledObject<&'static str> {
    match level {
        log::Level::Error => style("ERROR").red().bold().blink(),
        log::Level::Warn => style("WARN").yellow().bold(),
        log::Level::Info => style("INFO").green().bold(),
        log::Level::Debug => style("DEBUG").blue().bold(),
        log::Level::Trace => style("TRACE").cyan().bold(),
    }
}

/// Get the pretty name of a log level.
#[must_use]
pub const fn level_name(level: log::Level) -> &'static str {
    match level {
        log::Level::Error => "Error",
        log::Level::Warn => "Warning",
        log::Level::Info => "Info",
        log::Level::Debug => "Debug",
        log::Level::Trace => "Trace",
    }
}

/// Get the recommended notification urgency for each level.
#[must_use]
pub const fn level_urgency(level: log::Level) -> Urgency {
    match level {
        log::Level::Error => Urgency::Critical,
        log::Level::Warn => Urgency::Normal,
        _ => Urgency::Low,
    }
}

/// A `log::Log` implementation that is controlled by `RUST_LOG` for console logs,
/// and NOTIFY for which of those should be promoted to Notifications.
struct NotifyLogger {
    /// Whether to print to stderr instead of stdout.
    error: bool,
}
impl NotifyLogger {
    /// Create a new logger.
    const fn new(error: bool) -> Self {
        Self { error }
    }
}

impl log::Log for NotifyLogger {
    fn enabled(&self, metadata: &log::Metadata) -> bool {
        metadata.level() <= *LEVEL
    }

    fn log(&self, record: &log::Record) {
        let level = record.level();
        if !self.enabled(record.metadata()) {
            return;
        }

        let args = record.args().to_string();
        let args = sanitize(&args);
        let mut msg = String::new();
        let _ = write!(
            msg,
            "[{} {}] {}",
            level_color(record.level()),
            style(record.target()).bold().italic(),
            args
        );

        if !msg.ends_with('\n') {
            msg.push('\n');
        }

        {
            let _lock = LOCK.lock();
            if self.error {
                eprint!("{msg}");
            } else {
                print!("{msg}");
            }
        }

        // Notifications are only promoted when the logger's stream is not a
        // terminal
        let stream_is_terminal = if self.error {
            stderr().is_terminal()
        } else {
            stdout().is_terminal()
        };
        if let Some(prompt) = *PROMPT_LEVEL
            && level <= prompt
            && !stream_is_terminal
        {
            if let Some(cb) = NOTIFIER.get()
                && cb(record, record.level())
            {
            } else {
                let _ = notify(
                    format!("{}: {}", level_name(level), record.target()),
                    format!("{}", record.args()),
                    None,
                    Some(level_urgency(level)),
                );
            }
        }
    }

    fn flush(&self) {}
}

/// Initialize the `NotifyLogger` as the program's Logger.
///
/// ## Errors
/// `Error::Init`: If the logger could not be set, or already was.
pub fn init() -> Result<(), Error> {
    init_logger(false)
}

/// Initialize the `NotifyLogger` as the program's Logger, but print to
/// stderr instead of stdout. Note that this only applies to direct logging,
/// notification call fallback still prints to stdout.
///
/// ## Errors
/// `Error::Init`: If the logger could not be set, or already was.
pub fn init_error() -> Result<(), Error> {
    init_logger(true)
}

/// Initialize the `NotifyLogger` as the program's Logger
#[allow(clippy::unwrap_used, reason = "The logger was just set above.")]
fn init_logger(error: bool) -> Result<(), Error> {
    if LOGGER.set(NotifyLogger::new(error)).is_ok() {
        log::set_logger(LOGGER.get().unwrap()).map_err(|_| Error::Init)?;
        log::set_max_level(log::LevelFilter::Trace);
        Ok(())
    } else {
        Err(Error::Init)
    }
}

/// Set an optional Notifier function that is called instead of the
/// `notify()` function defined here.
///
/// ## Errors
/// `Error::Set`: If the logger could not be set, or already was.
pub fn set_notifier(function: Box<Notifier>) -> Result<(), Error> {
    NOTIFIER.set(function).map_err(|_| Error::Set)
}

/// Return whether a particular log level can be notified via a notification.
pub fn can_notify() -> bool {
    PROMPT_LEVEL.is_some_and(|level| log::log_enabled!(level))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unbalanced_style_tags_do_not_panic() {
        for input in ["</b><b>", "<b>", "</b>", "", "<b>a<b>b</b>c</b>", "plain"] {
            let _ = style_tag(input, "<b>", "</b>", |tag: &str| style(tag).bold());
        }
    }

    #[test]
    fn sanitize_strips_control_characters() {
        assert_eq!(&*sanitize("ok\x1b[31mred\x07"), "ok[31mred");
        assert_eq!(&*sanitize("plain"), "plain");
    }

    #[test]
    fn simple_notify() {
        let _ = notify("Notify Test", "This is a notification test!", None, None);
    }

    #[test]
    fn notify_action_times_out_without_user_input() {
        let result = action(
            "Notify Test",
            "This is an action test!",
            None,
            None,
            vec![("Test".to_owned(), "Test".to_owned())],
            Some(Duration::from_secs(1)),
        );
        assert!(
            result.is_err(),
            "expected an error without user interaction"
        );
    }

    #[test]
    fn test_logger() {
        assert!(init().is_ok(), "Failed to init");
        log::info!("Test!");
    }
}
