# The rights of air passengers

A larger example than `pricing.herbrand`: Regulation (EC) No 261/2004, which says what a passenger
is owed when a flight is late, cancelled or full.

| File | Content |
| --- | --- |
| `rules.herbrand` | 24 rules, 7 tables, 21 laws, 4 actions, in the order of the articles |
| `world.changes` | 60 airports and 60 distances, real; 5 invented carriers |
| `judgments.changes` | 6 journeys judged by the Court of Justice |
| `season.changes` | 374 bookings and their incidents, **invented** |
| `generate.py` | Writes `world.changes` and `season.changes` |

```
$ herbrand check --strict rules.herbrand
$ herbrand new air rules.herbrand
$ herbrand apply air world.changes
$ herbrand apply air judgments.changes
$ herbrand apply air season.changes
$ herbrand query air 'compensation(bossen) = n?'
n? = 250
$ herbrand query air 'care(mcdonagh, s?)'
s? = Meals
s? = Calls
s? = Hotel
s? = Transfer
$ herbrand query air 'delay_amount(Long, l?) = 300'
l? >= 180, l? <= 239
```

`refusal(k, w?)` says why a passenger gets nothing. The test is `base/tests/air.rs`.

## What the proofs found

The law "a delay never gives more than a new flight that is as late" looks obvious. It is false:
with a delay of exactly four hours on a long journey, a late flight gives 600 euros and a new flight
300. The Court says "less than four hours", and article 7(2) "does not exceed". The same happens at
three hours on a medium journey. The law says so now, and the false one is a test.

## How far to trust it

**This is an example, not legal advice.** The sites with the official text could not be reached when
it was written: it was written from memory, then compared with what a web search quotes. Read the
text before you rely on it.

| Point | Status |
| --- | --- |
| Amounts, distances (art. 7), notice and new flights (art. 5), lower classes (art. 10) | Found |
| Three hours of delay (*Sturgeon*), services (art. 9), refund after five hours | Found |
| Halved amount after 2, 3 or 4 hours (art. 7(2)) | Found in a secondary source |
| "Less than" or "does not exceed" at the limit | **From memory** |
| Waiting times of 2, 3 and 4 hours before care (art. 6) | Found in part |
| At the check-in 45 minutes before (art. 3(2)) | **From memory** |
| *Bossen*, *Henning*, *Krüsemann*, *Wallentin-Hermann*, *Pešková* | Found |
| *Folkerts*, *McDonagh*, *Schenkel* | Found, except the 600 euros, the route and the cause |
| *Lassooy* | **From memory**: the summary of the search said otherwise |
| Weather, closed airspace and outside strikes are always excuses | Simplified: a judge decides |

Times and check-ins that no source gives are filled in, such as the 90 minutes of each passenger.

A reform was agreed in June 2026. It seems to keep three hours and the amounts, and may apply from
2027. It is not modelled.

## Not modelled

- Switzerland, Norway and Iceland, which apply the regulation by agreement.
- The deadlines to claim and to pay, and what national law adds.
- Overseas departments in detail: only articles 7 and 10 tell them apart from the rest.
- Dates: a cancellation is announced a number of days before, and a delay is in minutes.
- Upgrades, which are free for the passenger.

## Sources

Airports: [OurAirports](https://ourairports.com/data/), in the public domain. Distances are computed
from them, along the great circle.
