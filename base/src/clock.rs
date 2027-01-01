//! Dates, for the command. The histories only know seconds since 1970, in UTC.

use std::time::{SystemTime, UNIX_EPOCH};

use herbrand_history::Time;

const DAY: i64 = 86_400;

pub fn now() -> Time {
    let past = SystemTime::now().duration_since(UNIX_EPOCH);
    Time(past.map_or(0, |d| d.as_secs() as i64))
}

/// Reads `2026-03-01T09:30`, with seconds or not. A date alone is the end of this day: with it,
/// a question sees all that was recorded that day.
pub fn read(text: &str) -> Option<Time> {
    let (date, time) = match text.split_once(['T', ' ']) {
        Some((date, time)) => (date, Some(time)),
        None => (text, None),
    };
    let [year, month, day] = numbers(date, '-', &[4, 2, 2])?.try_into().ok()?;
    let days = days(year, month, day);
    if written(days) != (year, month, day) {
        return None;
    }
    let seconds = match time {
        None => DAY - 1,
        Some(time) => {
            let widths = if time.len() == 5 { &[2, 2][..] } else { &[2, 2, 2] };
            let parts = numbers(time, ':', widths)?;
            let (hour, minute, second) = (parts[0], parts[1], *parts.get(2).unwrap_or(&0));
            if hour > 23 || minute > 59 || second > 59 {
                return None;
            }
            hour * 3600 + minute * 60 + second
        }
    };
    Some(Time(days * DAY + seconds))
}

/// What [`read`] reads.
pub fn show(Time(time): Time) -> String {
    let (year, month, day) = written(time.div_euclid(DAY));
    let seconds = time.rem_euclid(DAY);
    let (hour, minute, second) = (seconds / 3600, seconds / 60 % 60, seconds % 60);
    let end = if second == 0 { String::new() } else { format!(":{second:02}") };
    format!("{year:04}-{month:02}-{day:02}T{hour:02}:{minute:02}{end}")
}

fn numbers(text: &str, separator: char, widths: &[usize]) -> Option<Vec<i64>> {
    let parts: Vec<&str> = text.split(separator).collect();
    let digits = |(p, w): (&&str, &usize)| p.len() == *w && p.bytes().all(|b| b.is_ascii_digit());
    if parts.len() != widths.len() || !parts.iter().zip(widths).all(digits) {
        return None;
    }
    parts.iter().map(|p| p.parse().ok()).collect()
}

/// Days since 1970-01-01. A year starts in March here, so that the leap day is its last one.
/// 400 years always have the same number of days.
fn days(year: i64, month: i64, day: i64) -> i64 {
    let year = if month <= 2 { year - 1 } else { year };
    let (cycle, year) = (year.div_euclid(400), year.rem_euclid(400));
    let in_year = (153 * ((month + 9) % 12) + 2) / 5 + day - 1;
    cycle * 146_097 + year * 365 + year / 4 - year / 100 + in_year - 719_468
}

/// The opposite of [`days`]: the year, the month and the day.
fn written(days: i64) -> (i64, i64, i64) {
    let days = days + 719_468;
    let (cycle, rest) = (days.div_euclid(146_097), days.rem_euclid(146_097));
    let year = (rest - rest / 1460 + rest / 36_524 - rest / 146_096) / 365;
    let rest = rest - (365 * year + year / 4 - year / 100);
    let month = (5 * rest + 2) / 153;
    let day = rest - (153 * month + 2) / 5 + 1;
    let month = if month < 10 { month + 3 } else { month - 9 };
    (cycle * 400 + year + i64::from(month <= 2), month, day)
}

#[test]
fn dates_are_read_as_they_are_written() {
    // From `date -u -d ... +%s`.
    for (text, time) in [
        ("1970-01-01T00:00", 0),
        ("2000-02-29T12:00", 951_825_600),
        ("2026-03-01T09:30", 1_772_357_400),
        ("2100-03-01T00:00:01", 4_107_542_401),
        ("1969-12-31T23:59:59", -1),
    ] {
        assert_eq!(read(text), Some(Time(time)), "{text}");
        assert_eq!(show(Time(time)), text);
    }
    assert_eq!(read("2026-03-01"), read("2026-03-01T23:59:59"));
    for day in -800_000..800_000 {
        let (y, m, d) = written(day);
        assert_eq!(days(y, m, d), day);
    }
    let wrong =
        ["", "2026", "2026-02-29", "2026-13-01", "26-01-01", "2026-01-01T24:00", "2026-1-1"];
    for text in wrong.into_iter().chain(["2026-01-01T10", "2026-01-01T10:00Z", "+026-01-01"]) {
        assert_eq!(read(text), None, "{text}");
    }
}
