# garry-agent-guard

Deterministic, fail-closed rule verification kernel in pure Rust, exposed over C-ABI (`cdylib`) for Python/Go AI agent runners.

Designed to sit downstream of VLM/LLM extraction: the model extracts dimensions and references from engineering drawings; this library enforces numerical tolerances, evidence-presence gates, and immutable audit seals without floating-point drift or heap allocation.

## Core properties

- Zero external crates (`Cargo.toml` has no dependencies) and zero `unsafe` blocks.
- Stack-bounded execution: 16-slot L1 working memory (`BoundedStorage`), 256-slot L2 active rule pool (`AxiomHyperGraphL2`) with `FNV-1a` + 64-bit bitmask routing (`AcceptDenyFunnel`), and 4-slot sliding pipeline (`SlidingAxiomPipeline`).
- Exact 128-bit integer nanometer bounds inside `DeterministicSmtProver` (rejects rounding drift, `NaN`, `Inf`, and missing evidence).
- Every verdict exports a fixed 7,865-byte `GARRYMTH` checkpoint sealed with IEEE 802.3 CRC-32.

## Build and run

Requires Rust (`cargo`) and Python 3 (stdlib `ctypes` only). Verified on Linux (`.so`), macOS (`.dylib`), and Windows (`.dll`) via GitHub Actions.

Linux / macOS:

```bash
cargo test
cargo build --release
python3 examples/drawing_guard_demo.py
```

Windows (PowerShell):

```powershell
cargo test
cargo build --release
python examples/drawing_guard_demo.py
```

Docker (Linux container, no local Rust/Python needed):

```bash
docker build -t garry-drawing-guard .
docker run --rm garry-drawing-guard
```

## Example output

Measured on Windows x86_64 (`cargo build --release`, 1,000 Python `ctypes` calls):

```text
[FAIL_CLOSED] hull_bilge_taper (below 1:3 boundary)
  input   : len=299.4 mm, height=100.0 mm, min_ratio=3:1
  reason  : SMT_INVARIANT_VIOLATED (margin=-0.6000 mm, dag=1/3, l1=1, fsm=Failed, rule=v20)

[FAIL_CLOSED] shaft_strength (missing calc sheet)
  input   : actual=520.0 mm, required=None, has_evidence=0
  reason  : MISSING_EVIDENCE (margin=+0.0000 mm, dag=0/3, l1=1, fsm=Failed, rule=v1)

[FAIL_CLOSED] shaft_strength (NaN extraction)
  input   : actual=NaN, required=400.0 mm, has_evidence=1
  reason  : INVALID_NUMERIC (margin=+0.0000 mm, dag=0/3, l1=1, fsm=Failed, rule=v1)

[PASS] hull_bilge_taper (compliant)
  input   : len=305.0 mm, height=100.0 mm, min_ratio=3:1
  reason  : OK (margin=+5.0000 mm, dag=3/3, l1=1, fsm=Completed, rule=v20)

benchmark (1000 calls via Python ctypes): ~34 us/verdict
```

## Layout

- `src/lib.rs` - deterministic FSM, L1 `BoundedStorage`, `DeterministicSmtProver`, 7,865-byte checkpoint serializer
- `src/hypergraph.rs` - 256-slot L2 rule hypergraph and L1 promotion
- `src/ephemeral.rs` - FNV-1a fast-gate funnel, 4-slot sliding pipeline, JSONL rule persistence
- `src/plan.rs`, `src/metering.rs`, `src/crc.rs`, `src/prng.rs` - stack DAG, step metering, CRC-32, PRNG
- `src/ffi.rs` - C-ABI entrypoints (`garry_verify_taper_ratio`, `garry_verify_min_threshold`)
- `examples/drawing_guard_demo.py` - Python `ctypes` demo

## License

MIT