# ledger

A money question over a table, read as one of six operations and computed in
exact decimal.

The question that started this package: *given a table of clients, gains and
expenses, what is the roi per client for november?* There are two halves to it.
Which operation the words name is a rename over a catalogue, the same rename
`prover/phrase.py` does for Lean statements. What the values are comes from the
file. Nothing in between needs a model, and everything in between is testable.

## Use it

```sh
python3 ledger/ask.py --table ledger/example.csv \
    --ask "what is the roi per client for november"
```

Or from code:

```python
import ask

table = ask.load("ledger/example.csv")
query, refusal = ask.read("roi per client in november")
query["asked"] = "roi per client in november"
query, why = ask.resolve(query, table)
print(ask.text(ask.answer(table, query)))
```

`read` returns `(query, refusal)`. A refusal names every word it could not
place, so the next turn can fix the words instead of guessing what was meant.

## The catalogue

| Operation | Formula | Needs |
|---|---|---|
| `roi` | `(gains - expenses) / expenses` | gains, expenses |
| `margin` | `(gains - expenses) / gains` | gains, expenses |
| `profit` | `gains - expenses` | gains, expenses |
| `revenue` | `gains` | gains |
| `expenses` | `expenses` | expenses |
| `roas` | `gains / spend` | gains, spend |

`on ad spend` in the question moves the denominator from `expenses` to `spend`,
and the answer prints which one it used. Headers are matched by role, so a
table with `revenue` and `cost` is the same table as one with `gains` and
`expenses`.

## The rules

1. An unknown word is a refusal that names it. `forecast` is not an operation,
   and `last month` is a window that moves, which a report cannot reproduce.
2. A ratio is the ratio of the sums, not the mean of the ratios. On the example
   table that is 60.87% for november against a mean of 30.56% across the three
   clients: two different numbers, and the second answers a question nobody
   asked.
3. A window is inclusive at both ends and is echoed back, so a date range can
   be corrected rather than argued about.
4. Money is exact decimal, so 0.10 plus 0.20 is 0.30, and a total is the same
   number twice.

## Suites

```sh
python3 ledger/ask_test.py
```

Twenty-one gates, no toolchain and no model. The numbers are cross-checked
against an independent `awk` pass in the branch README, which is the only way
an arithmetic suite can disagree with itself.
