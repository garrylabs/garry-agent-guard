# garry-agent-guard

A deterministic, fail-closed verification kernel written in Rust and exposed via C-ABI (`cdylib`) for Python, Go, C/C++, and other host runtimes.

Designed to sit downstream of LLM/VLM or control planning pipelines. It checks exact 128-bit integer constraints, filters user rules through an L2/L1 axiom pipeline, verifies candidate patches against forbidden states, and outputs a 7,865-byte `GARRYMTH` v3 checkpoint (with an IEEE 802.3 CRC-32 integrity checksum) alongside standalone SMT-LIB2 and Lean 4 proof files.

## Features

- Zero third-party dependencies (`Cargo.toml` has an empty `[dependencies]` table), `#![deny(unsafe_code)]` across the crate, and no `if`/`else` branches in `src/*.rs`. `#[allow(unsafe_code)]` is restricted to the `#[no_mangle]` C-ABI entrypoints in `src/ffi.rs`.
- Fixed stack memory layout: 16-slot L1 storage (`BoundedStorage`), 256-slot L2 rule hypergraph (`AxiomHyperGraphL2`) with vitality decay, FNV-1a and 64-bit bitmask filtering (`AcceptDenyFunnel`), and a 4-slot sliding window (`SlidingAxiomPipeline`).
- Exact 128-bit interval arithmetic with Bellman-Ford negative-cycle detection (`DeterministicSmtProver`) for `QF_LIA` linear difference and bound constraints.
- Per-verdict SMT-LIB2 (`QF_LIA`) and Lean 4 core (`omega`, omitting Mathlib, checked with `#print axioms`) proof generation. Pre-SMT gate rejections (`MISSING_EVIDENCE`, `INVALID_NUMERIC`, and `FUNNEL_DENIED`) emit no proof file instead of vacuous `0 = 1` stubs.
- Fixed-size (7,865-byte) `GARRYMTH` v3 checkpoint sealed with an IEEE 802.3 CRC-32 integrity checksum.

## C-ABI

All seven `#[repr(C)]` structs and their compile-time `sizeof` checks live in `include/garry_agent_guard.h`. Exported functions pass and return structs by value with no raw pointers:

- Reference checks: `garry_verify_taper_ratio[_with_proof]`, `garry_verify_min_threshold[_with_proof]`
- General linear systems: `garry_verify_custom_system[_with_proof]` (`GarryCustomSystemSpec`, 784 bytes)
- Swarm-filtered L2 axioms: `garry_verify_swarm_system[_with_proof]` (`GarrySwarmVerifySpec`, 992 bytes)
- Patch deadlock analysis (checking liveness and unreachability of forbidden states): `garry_verify_patch_deadlock[_with_proof]` (`GarryPatchDeadlockSpec`, 792 bytes)

## Boundaries

- Tier I (verified in kernel and Lean 4): `formal_proofs/GarryAgentGuardTier1.lean` contains 17 Lean 4 core theorems (`0 sorryAx`, `0` custom axioms) covering interval contradiction detection, division-by-zero avoidance, exact cross-multiplied nanometer constraints, Bellman-Ford negative-cycle unsatisfiability, terminal FSM state immutability, 5-gate fail-closed logic, swarm accept/deny enforcement, and pairwise disjointness of `PatchSealed`, `PatchBypassed`, and `PatchVacuous`.
- Tier II (host side): Upstream data extraction, host OS/hardware integrity, and binary provenance are treated as external assumptions in `Tier2HostBoundary` (with non-vacuity witness `tier2_host_boundary_nonvacuous`).
- Solver scope: The stack prover handles linear integer constraints of the form `v_i op v_j + c` and `v_i op c` (`op` in `>`, `>=`, `<`, `<=`, `=`, `!=`) over `[0, i128::MAX / 2]`. Non-linear polynomial properties must be linearized upstream or handled by dedicated Tier I components.

See `SECURITY.md` for the full trust boundary model and vulnerability reporting instructions.

## Build and run

Requires Rust (`cargo`) and Python 3 (stdlib `ctypes` only). Optionally place `z3` and `lean` on `PATH` to independently verify generated proof files in the example scripts.

```bash
git clone [https://github.com/garrylabs/garry-agent-guard.git](https://github.com/garrylabs/garry-agent-guard.git)
cd garry-agent-guard
```

Linux / macOS:

```bash
cargo clippy --all-targets -- -D warnings
cargo test
cargo build --release
python3 examples/drawing_guard_demo.py
python3 examples/fin_settlement_swarm_demo.py
python3 examples/ind_ai_guard_demo.py
python3 benches/ctypes_latency.py 2000
```

Run C11 ABI test (Linux / macOS, after `cargo build --release`):

```bash
cc -std=c11 -Wall -Wextra -Werror -Iinclude examples/c_smoke.c \
  -Ltarget/release -lgarry_drawing_guard -Wl,-rpath,target/release \
  -o target/c_smoke
./target/c_smoke
```

Windows (PowerShell):

```powershell
cargo clippy --all-targets -- -D warnings
cargo test
cargo build --release
python examples/drawing_guard_demo.py
python examples/fin_settlement_swarm_demo.py
python examples/ind_ai_guard_demo.py
python benches/ctypes_latency.py 2000
```

Docker (Linux container, no local Rust or Python required):

```bash
docker build -t garry-drawing-guard .
docker run --rm garry-drawing-guard
```

## Manual checks (without Python)

All proofs and static invariants can be verified directly from the command line:

```bash
# 1. Verify zero external crates
cargo tree --depth 1

# 2. Verify Tier I Lean 4 module (17 theorems, 0 sorryAx, 0 custom axioms)
lean -DwarningAsError=true formal_proofs/GarryAgentGuardTier1.lean

# 3. Verify any emitted SMT-LIB2 / Lean 4 certificate directly
#    (after running examples/drawing_guard_demo.py to populate garry_workspace/proofs/)
z3 garry_workspace/proofs/taper_pass_compliant.smt2
lean -DwarningAsError=true garry_workspace/proofs/taper_pass_compliant.lean

# 4. Static scan for prohibited placeholders or custom axioms
grep -rnE '^\s*(private\s+)?axiom\b|\b(sorry|sorryAx|admit)\b' formal_proofs/ garry_workspace/proofs/
```

## Example outputs

Windows x86_64 (after `cargo build --release`, with `z3` and `lean` on `PATH`):

```text
[FAIL_CLOSED] hull_bilge_taper (below 1:3 boundary)
  input   : len=299.4 mm, height=100.0 mm, min_ratio=3:1
  reason  : SMT_INVARIANT_VIOLATED (margin=-0.6000 mm, dag=1/3, l1=4, edges=3, pipe=20, fsm=Failed, rule=v20)
  seal    : ax=5:0x9E8DC3A7, crc32=0x3CE7DDED (7865 B)
  proof   : taper_fail_drift.smt2 -> z3 verified (unsat)
  proof   : taper_fail_drift.lean -> lean4 verified (1 thm, axioms=['Quot.sound', 'propext'], 0 sorryAx)

[FAIL_CLOSED] shaft_strength (missing calc sheet)
  input   : actual=520.0 mm, required=None, has_evidence=0
  reason  : MISSING_EVIDENCE (margin=+0.0000 mm, dag=0/3, l1=4, edges=4, pipe=20, fsm=Failed, rule=v1)
  proof   : N/A (rejected at pre-SMT gate; sealed in CRC-32 checkpoint)

[PASS] patch_deadlock [MOD::SEC] hardened patch mathematically sealed
  input   : base(escrow in [100,1000], net=escrow-50) + patch(payout<=net) + bad(payout>net)
  reason  : OK (margin=+0.0000 mm, dag=3/3, l1=4, edges=4, pipe=20, fsm=Completed, rule=v2)
  proof   : patch_deadlock_sealed.smt2 -> z3 verified (sat + forbidden unsat)
  proof   : patch_deadlock_sealed.lean -> lean4 verified (2 thm, axioms=['Quot.sound', 'propext'], 0 sorryAx)

[TAMPER AUDIT] Mutating compliant proof to confirm external verifiers reject forgery
  z3      : forged PASS rejected (flipped sat -> unsat)
  lean4   : forged PASS rejected (exit 1)

[TIER-I LEAN AUDIT] formal_proofs/GarryAgentGuardTier1.lean
  lean4   : 17 theorems verified (axioms=['Quot.sound', 'propext'], 0 sorryAx)

benchmark (1000 calls via Python ctypes): ~39 us/verdict
```

## Structure

- `src/lib.rs` - Deterministic FSM, `BoundedStorage` (L1), `DeterministicSmtProver` (interval arithmetic and Bellman-Ford), and `GARRYMTH` v3 checkpoint serializer.
- `src/hypergraph.rs` - 256-slot L2 rule hypergraph with vitality decay and L1 promotion.
- `src/ephemeral.rs` - FNV-1a accept/deny funnel, 4-slot sliding window, and JSONL rule persistence.
- `src/proof.rs` - Stack-bounded SMT-LIB2 (`QF_LIA`) and Lean 4 proof generator.
- `src/ffi.rs` - C-ABI entrypoints (`taper_ratio`, `min_threshold`, `custom_system`, `swarm_system`, `patch_deadlock`).
- `src/plan.rs`, `src/metering.rs`, `src/crc.rs`, `src/prng.rs` - Stack execution DAG, step metering, CRC-32 checksum, and PRNG.
- `include/garry_agent_guard.h` - C11 API header with compile-time `sizeof` assertions.
- `tests/adversarial_ffi.rs` - ABI layout checks, pre-SMT boundary tests, CRC-32 bit-flip tests, and deterministic fuzzing.
- `benches/ctypes_latency.py` - Repeatable Python `ctypes` latency benchmark (`mean`, `p50`, `p95`, `p99`).
- `formal_proofs/GarryAgentGuardTier1.lean` - Tier I kernel proofs and Tier II host boundary specification in Lean 4 core.
- `examples/c_smoke.c` - Standalone C11 ABI smoke test.
- `examples/drawing_guard_demo.py` - Drawing rules, custom system, patch deadlock, tamper checks, and SHA-256 manifest generation.
- `examples/fin_settlement_swarm_demo.py` - `MOD::FIN` swarmed settlement rules and escrow patch deadlock checks.
- `examples/ind_ai_guard_demo.py` - `MOD::IND` and `MOD::AI` actuator envelopes, AI budget guardrails, and controller patch deadlock checks.
- `SECURITY.md` - Tier I / Tier II trust boundaries and vulnerability disclosure policy.
- `COMMERCIAL_LICENSE.md` - Commercial licensing tiers, eligibility, and terms.

## License

Dual-licensed under GNU AGPL-3.0-only (see `LICENSE`) or a GarryLabs commercial license for proprietary and closed-source deployment (see `COMMERCIAL_LICENSE.md` or email `contact@garrylabs.dev`).