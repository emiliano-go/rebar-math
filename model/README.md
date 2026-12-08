# model

The seam onto the base, and the two guards that keep it honest.

| Module | What it is |
|---|---|
| `core.py` | The single seam onto the base repo. Resolves the checkout (`REBAR_HOME`, then the `vendor/rebar` submodule, then a sibling `../rebar`), reports which won as `REBAR_SOURCE` and which were skipped as `REBAR_SKIPPED`, and re-exports the model with `load_model`, `load_gate`, `decode`, `ByteIndex`, `CopyGate` and the `textshards` loaders |
| `core_test.py` | Seam smoke test: both checkpoint generations load, the gate is trained in v7 and identity in v6, and sub-chunk timing hits a within-tile repeat |
| `sync_test.py` | Drift guard: every seam export resolves, and both base layouts are found |

This branch copies no decoder: generation here goes through `core.decode`
(no KV cache, one forward per byte), because the repair loop regenerates short
candidates and a graphed loop would cost more than it saves. `rebar-code`
carries the copy that `sync_test.py` there guards against drift.

## Import convention

These modules import each other by bare name (`import core`), so this
directory has to be on `sys.path`. Modules elsewhere add it with the shim at
the top of the file:

```python
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))
```

No `__init__.py` on purpose: the modules are loaded flat, exactly the way the
base loads its own `model/`.
