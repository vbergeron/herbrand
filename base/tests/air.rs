//! The example of `examples/air`: its laws, its data, and what the Court of Justice decided.

use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "../../tests/swipl/mod.rs"]
#[allow(dead_code)]
mod swipl;

fn example(file: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../examples/air").join(file)
}

/// A folder that is deleted at the end.
struct Place(PathBuf);

impl Place {
    fn new(test: &str) -> Place {
        let name = format!("herbrand-air-{test}-{}", std::process::id());
        let path = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir(&path).unwrap();
        Place(path)
    }

    /// Did it succeed, and what it prints: the errors first.
    fn run(&self, args: &[&str]) -> (bool, String) {
        let mut command = Command::new(env!("CARGO_BIN_EXE_herbrand"));
        let out = command.args(args).current_dir(&self.0).output().unwrap();
        let text = [out.stderr, out.stdout].map(|b| String::from_utf8(b).unwrap()).concat();
        (out.status.success(), text)
    }

    fn ok(&self, args: &[&str]) -> String {
        let (ok, text) = self.run(args);
        assert!(ok, "{args:?}\n{text}");
        text
    }

    /// With the files of changes of the example, in this order.
    fn with_data(test: &str) -> Place {
        let place = Place::new(test);
        place.ok(&["new", "air", example("rules.herbrand").to_str().unwrap()]);
        for file in ["world.changes", "judgments.changes", "season.changes"] {
            place.ok(&["apply", "air", example(file).to_str().unwrap()]);
        }
        place
    }
}

impl Drop for Place {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn every_law_and_promise_is_proved() {
    let place = Place::new("laws");
    place.ok(&["check", "--strict", example("rules.herbrand").to_str().unwrap()]);
}

#[test]
fn false_laws_are_not_proved() {
    let place = Place::new("false");
    let rules = std::fs::read_to_string(example("rules.herbrand")).unwrap();
    for law in [
        // Exactly at the limit, a delay gives twice as much as a new flight.
        "l(b, n): delay_amount(b, n) <= rerouted_amount(b, n)",
        "l(b, n): n >= 180 -> delay_amount(b, n) = amount(b)",
        "l(a, b, r, s): a <= b -> amount(band(a, r)) <= amount(band(b, s))",
        "l(e, n): close_enough(Middle, e, n) -> close_enough(Last, e, n)",
        "l(d): d >= 13 -> warning(d) = Early",
        "l(c): blame(c) = Exempt -> c != OutsideStrike",
        // Overseas departments count as the Union for article 7, and not for article 10.
        "l(n): seat_band(n, Europe, Overseas) = band(n, Inside)",
    ] {
        std::fs::write(place.0.join("false.herbrand"), format!("{rules}\nlaw {law}\nproof auto\n"))
            .unwrap();
        let (ok, text) = place.run(&["check", "false.herbrand"]);
        assert!(ok && text.contains("UNPROVED  l\n") && text.contains("\ngoal\n"), "{law}\n{text}");
    }
}

#[test]
fn the_judgments_are_followed() {
    if !swipl::available() {
        return;
    }
    let place = Place::with_data("judgments");
    for (query, answer) in [
        // The amount depends on the 1326 km between both ends, not on the 1656 km flown.
        ("booking(bossen, _, a?, b?, _), distance(a?, b?, n?)", "a? = fco, b? = ham, n? = 1326\n"),
        ("compensation(bossen) = n?", "n? = 250\n"),
        ("compensation(folkerts) = n?", "n? = 600\n"),
        ("compensation(henning) = n?", "n? = 250\n"),
        // Nothing to pay after a volcano, but every service is due.
        ("compensation(mcdonagh) = n?", "n? = 0\n"),
        ("refusal(mcdonagh, w?)", "w? = Excused\n"),
        ("care(mcdonagh, s?)", "s? = Meals\ns? = Calls\ns? = Hotel\ns? = Transfer\n"),
        ("refusal(schenkel, w?)", "w? = NotProtected\n"),
        ("compensation(lassooy) = n?", "n? = 400\n"),
    ] {
        assert_eq!(place.ok(&["query", "air", query]), answer, "{query}");
    }
}

/// The actions of the staff, at each limit of the cancellation rules.
#[test]
fn a_cancellation_and_its_new_flight() {
    if !swipl::available() {
        return;
    }
    let place = Place::with_data("actions");
    let mut number = 0;
    for (days, early, late, answer) in [
        (14, 999, 999, 0),
        (13, 120, 239, 0),
        (13, 121, 120, 125),
        (13, 120, 240, 250),
        (7, 120, 239, 0),
        (6, 60, 119, 0),
        (6, 61, 119, 125),
        (6, 60, 120, 125),
        (6, 60, 121, 250),
    ] {
        number += 1;
        let (k, f) = (format!("t{number}"), format!("g{number}"));
        let change = format!(
            "change \"booked\"\n+ booking({k}, alba, szg, cgn, Public)\n+ leg({k}, {f})\n\
             change \"cancelled\"\ncancel_flight({f}, {days}, Technical)\n\
             change \"moved\"\nreroute({k}, {early}, {late})\n"
        );
        std::fs::write(place.0.join("change"), change).unwrap();
        place.ok(&["apply", "air", "change"]);
        let found = place.ok(&["query", "air", &format!("compensation({k}) = n?")]);
        assert_eq!(found, format!("n? = {answer}\n"), "{days} {early} {late}");
    }
}
