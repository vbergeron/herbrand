#!/usr/bin/env python3
"""Writes world.changes and season.changes from the public domain data of OurAirports.

    curl -O https://davidmegginson.github.io/ourairports-data/airports.csv
    python3 generate.py airports.csv

The airports and the distances are real. The carriers, flights and incidents are invented.
"""

import csv
import math
import pathlib
import random
import sys

HERE = pathlib.Path(__file__).parent
# Switzerland, Norway and Iceland apply the regulation by agreement: they are left out, and so
# are the territories whose status needs a lawyer.
UNION = "AT BE BG CY CZ DE DK EE ES FI FR GR HR HU IE IT LT LU LV MT NL PL PT RO SE SI SK".split()
OVERSEAS = "GP MQ GF RE YT".split()
# The busiest airports of each side, by hand, and those of the judgments.
WANTED = """AMS ARN ATH BCN BER BRE BRU BUD CDG CGN CPH DUB DUS FAO FCO FRA HAM HEL LIS MAD MRS MUC MXP
NCE ORY OTP PMI PRG RIX SOF SZG TLL TLS VIE VNO WAW ZAG LPA
PTP FDF CAY RUN DZA
ASU ATL BKK CAI CMN DEL DXB GRU HND IST JFK LHR MNL NBO SIN TUN YUL""".split()
CARRIERS = {"alba": "Community", "borea": "Community", "celtis": "Community",
            "dune": "Foreign", "equator": "Foreign"}
JUDGED = [("FCO", "HAM"), ("BRE", "ASU"), ("SZG", "CGN"), ("FAO", "DUB"), ("MNL", "DUS"),
          ("BCN", "HEL")]


def km(a, b):
    """The great circle on a sphere, which the ellipsoid changes by less than 0.6 %."""
    (p, l), (q, m) = (map(math.radians, x) for x in (a, b))
    h = math.sin((q - p) / 2) ** 2 + math.cos(p) * math.cos(q) * math.sin((m - l) / 2) ** 2
    return round(2 * 6371.0088 * math.asin(math.sqrt(h)))


def read(path):
    places = {}
    with open(path, encoding="utf-8", newline="") as file:
        for row in csv.DictReader(file):
            code, country = row["iata_code"], row["iso_country"]
            if code in WANTED and row["scheduled_service"] == "yes":
                zone = "Europe" if country in UNION else "Overseas" if country in OVERSEAS else "Third"
                places[code] = (zone, (float(row["latitude_deg"]), float(row["longitude_deg"])))
    missing = set(WANTED) - set(places)
    assert not missing, missing
    return dict(sorted(places.items()))


def write(name, comment, changes):
    lines = [f"-- {line}".rstrip() for line in comment]
    for title, rows in changes:
        lines += ["", f'change "{title}"'] + [f"  {row}" for row in rows]
    (HERE / name).write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    places = read(sys.argv[1])
    draw = random.Random(261)
    codes = list(places)
    routes = list(JUDGED)
    while len(routes) < 60:
        pair = tuple(draw.sample(codes, 2))
        if pair not in routes:
            routes.append(pair)

    flights, people, events = [], [], []
    causes = "Weather Airspace BirdStrike OutsideStrike StaffStrike Technical Overbooking".split()
    number = 0
    for i, (a, b) in enumerate(routes[len(JUDGED):] * 2, start=1):
        carrier, flight = draw.choice(list(CARRIERS)), f"f{i}"
        passengers = []
        for _ in range(draw.randint(2, 5)):
            number += 1
            k = f"b{number}"
            passengers.append(k)
            fare = draw.choices(["Public", "Loyalty", "Staff", "Free"], [85, 8, 4, 3])[0]
            people += [f"+ booking({k}, {carrier}, {a.lower()}, {b.lower()}, {fare})",
                       f"+ leg({k}, {flight})"]
            # Most are on time, a few are not.
            people.append(f"+ presented({k}, {draw.choices([draw.randint(45, 150), draw.randint(5, 44)], [95, 5])[0]})")
        cause = draw.choice(causes)
        what = draw.choices(["none", "delay", "cancel", "denied"], [25, 40, 25, 10])[0]
        if what == "delay":
            departure = draw.choice([30, 120, 150, 179, 180, 200, 240, 290, 300, 420])
            arrival = max(0, departure + draw.randint(-30, 20))
            flights.append(f"delay_flight({flight}, {departure}, {arrival}, {cause})")
        elif what == "cancel":
            flights.append(f"cancel_flight({flight}, {draw.choice([0, 1, 3, 6, 7, 10, 13, 14, 30])}, {cause})")
        elif what == "denied":
            how = draw.choice(["Volunteer", "Refused", "Refused", "Justified"])
            k = passengers[0]
            events.append(("denied", [f"+ incident({k}, Denied)", f"+ boarding({k}, {how})"]))
        if what in ("delay", "cancel") and cause in causes[:4] and draw.random() < 0.7:
            events.append(("measures", [f"prove_measures({flight})"]))
        if what == "cancel":
            for k in passengers:
                if draw.random() < 0.6:
                    early, late = draw.choice([0, 30, 60, 61, 120, 180]), draw.choice([0, 60, 119, 120, 180, 239, 240, 400])
                    events.append(("new", [f"reroute({k}, {early}, {late})"]))
                elif draw.random() < 0.5:
                    events.append(("night", [f"+ overnight({k})"]))
        if what == "none" and draw.random() < 0.3:
            events.append(("seat", [f"+ downgraded({passengers[0]}, {draw.randint(60, 1900)})"]))

    def group(kind):
        return [row for what, rows in events if what == kind for row in rows]

    write("world.changes",
          ["Written by generate.py. Airports: OurAirports, in the public domain.",
           "Distances in kilometres, along the great circle. The carriers are invented."],
          [("airports", [f"+ airport({c.lower()}, {z})" for c, (z, _) in places.items()]),
           ("carriers", [f"+ carrier({c}, {l})" for c, l in CARRIERS.items()]),
           ("distances", [f"+ distance({a.lower()}, {b.lower()}, {km(places[a][1], places[b][1])})"
                          for a, b in sorted(routes)])])
    write("season.changes",
          ["Written by generate.py. Everything here is invented, except the distances."],
          [("bookings", people), ("delays and cancellations", flights),
           ("passengers left behind", group("denied")),
           ("the carrier shows its measures", group("measures")),
           ("new flights", group("new")), ("nights", group("night")),
           ("lower classes", group("seat"))])


main()
