# research

The benches that produce this branch's numbers, and the artifacts they
produced. Nothing in production imports anything here.

| Module | What it is |
|---|---|
| `bench_close.py` | Closes a bench instead of ranking it: per-goal attribution of which stage closed it, with a denominator. Imports the rung lists from `hybrid` so the bench and the pipeline cannot drift apart |
| `retrieval_bench.py` | Measures both premise retrievers on the verified bench, with recall@k and the pool it was measured over |

## `results/`

The record: one JSON per measurement run, named after the runner and the
bench it used. `bench_close_hard_search.json` is the run that took the hard
bench from 6/14 to 11/14; `bench_close_search.json` is the 47-pair bench at
47/47; `mathA.json` and the `math*.json` files are the byte model's repair
attempts, kept because a negative result that was measured is still a result.

Nothing here is regenerated as part of a suite. Re-run a bench by hand to
rewrite its artifact:

```bash
python3 research/bench_close.py --bench hard --backend embed
```

## Import convention

Cross-package imports use the shim at the top of each file:

```python
sys.path.insert(0, os.path.join(HERE, os.pardir, "prover"))
```
