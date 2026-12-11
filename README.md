# garry-agent-guard

Deterministic and fail-closed verification engine implemented in Rust. Exports functionality via C-ABI (`cdylib`) for external (Python, Go, C++, etc.) programs to call.

Downstream of LLM/VLM and/or control planning engines. Processes precise 128-bit integer constraints; applies user-provided rules through an L2/L1 axioms processing pipeline; analyses candidate patch updates to check for any remaining invalid cases; and produces a CRC-32 checksummed checkpoint, along with separate SMT-LIB2 and Lean 4 proof files.

## Key features

- No external libraries (`Cargo.toml` does not list any), `#![deny(unsafe_code)]` crate-wide, and no `if`/`else` statements in `src/*.rs`. Note that `#[allow(unsafe_code)]` applies only to functions exported via the C-ABI (marked with `#[no_mangle]`).
- Stack-constrained verification components comprise: 16-cell L1 storage (`BoundedStorage`); 256-cell L2 rule hypergraph (`AxiomHyperGraphL2`) with rule age (vitality) management; FNV-1a plus 64-bit bitmask accept/reject filter (`AcceptDenyFunnel`); and 4-cell moving window (`SlidingAxiomPipeline`).
- Precise 128-bit interval arithmetic with Bellman-Ford negative-cycle detection (`DeterministicSmtProver`) for analysing `QF_LIA` difference and bound constraints.
- Per-result SMT-LIB2 (`QF_LIA`) and Lean 4 core (`omega` — without Mathlib, checked with `#print axioms`) proofs are produced. Prior-to-SMT checks (`MISSING_EVIDENCE`, `INVALID_NUMERIC`, and `FUNNEL_DENIED`) do not produce any proof file (rather than producing vacuous `0 = 1` proof files).
- Each result generates a fixed-size (7,865 bytes) `GARRYMTH` version 3 checkpoint which is sealed with an IEEE 802.3 CRC-32 checksum.

## C-ABI functions

All 7 C-ABI structures (marked with `#[repr(C)]`) and their compile-time `sizeof` checks are declared in `include/garry_agent_guard.h`. Functions take and return structure instances by value (no raw pointers):

- Reference validation functions: `garry_verify_taper_ratio[_with_proof]`, `garry_verify_min_threshold[_with_proof]`
- General linear constraint definitions: `garry_verify_custom_system[_with_proof]` (`GarryCustomSystemSpec` — 784 bytes)
- Swarm-filtered L2 axioms: `garry_verify_swarm_system[_with_proof]` (`GarrySwarmVerifySpec` — 992 bytes)
- Patch deadlock analysis (ensuring liveness and non-reachability of prohibited states): `garry_verify_patch_deadlock[_with_proof]` (`GarryPatchDeadlockSpec` — 792 bytes)

## Boundaries and trust

- **Tier I (verified both within the kernel and Lean 4):** `formal_proofs/GarryAgentGuardTier1.lean` contains 17 Lean 4 core (`0 sorryAx`, `0` user-defined axioms) proofs demonstrating correctness of features including interval inconsistency detection; prevention of division by zero; precise cross-multiplied nanometre-level constraints; Bellman-Ford negative-cycle unsatisfiability; terminal state immutability for FSMs; 5-gate fail-closed logic; enforcement of swarm accept/reject rules; and pairwise disjointness between `PatchSealed`, `PatchBypassed`, and `PatchVacuous`.
- **Tier II (host side):** Pre-C-ABI data extraction, host (OS and hardware) integrity, and binary authenticity are treated as externally-provided assumptions in `Tier2HostBoundary` (with non-vacuity witness `tier2_host_boundary_nonvacuous`).
- **Problem solving:** The stack-based verification engine processes linear integer constraints of the form `v_i op v_j + c` and `v_i op c` (where `op` is one of `>`, `>=`, `<`, `<=`, `=`, `!=`) within the range `[0, i128::MAX / 2]`. Non-linear polynomial properties must be linearised (or handled using specialised Tier I components) for analysis.

See `SECURITY.md` for details on boundaries defining the trust model, and for guidance on reporting security issues.

## Build and execute

Needs Rust (`cargo`) and Python 3 (only uses stdlib `ctypes`). Optionally, `z3` and `lean` may also be placed on `PATH` to allow standalone post-execution verification of generated proofs (within the example code).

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

Run C11 ABI test (Linux / macOS — after building with `cargo build --release`):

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

Docker (Linux-based container — no requirement for locally installed Rust and Python):

```bash
docker build -t garry-drawing-guard .
docker run --rm garry-drawing-guard
```

## Manual checks (without using Python)

All proofs and static properties can be checked using common command-line utilities:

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

## Example results

Windows x86_64 platform (after `cargo build --release`, with `z3` and `lean` on `PATH`):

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

- `src/lib.rs` - Deterministic finite state machine; `BoundedStorage` (L1); `DeterministicSmtProver` (interval arithmetic and Bellman-Ford); and `GARRYMTH` v3 checkpoint writer.
- `src/hypergraph.rs` - L2 hypergraph of 256 cells (rules) with rule age (vitality) management; promotes rules to L1.
- `src/ephemeral.rs` - Accept/reject filter (based on FNV-1a hash function), 4-cell sliding window, and JSONL format rules storage.
- `src/proof.rs` - Stack-constrained generator of SMT-LIB2 (`QF_LIA`) and Lean 4 proofs.
- `src/ffi.rs` - C-ABI functions (`taper_ratio`, `min_threshold`, `custom_system`, `swarm_system`, `patch_deadlock`).
- `src/plan.rs`, `src/metering.rs`, `src/crc.rs`, `src/prng.rs` - Stack-based plan, step counting, CRC-32 checksum, and pseudo-random number generator.
- `include/garry_agent_guard.h` - C11 interface definition with compile-time `sizeof` checks performed on structures.
- `tests/adversarial_ffi.rs` - Tests for C-ABI structure layout, pre-SMT and C-ABI boundary checks, CRC-32 bit-flip check, and deterministic random testing.
- `benches/ctypes_latency.py` - Python script for repeatable measurement of `ctypes` latency (`mean`, `p50`, `p95`, `p99` values).
- `formal_proofs/GarryAgentGuardTier1.lean` - Separate Lean 4 core file containing Tier I (verified within kernel and Lean 4) properties and Tier II (host-side) boundary definition.
- `examples/c_smoke.c` - Standalone C11 interface test.
- `examples/drawing_guard_demo.py` - Drawing rule definitions, custom system, patch deadlock, tamper checking, and SHA-256 manifest generation.
- `examples/fin_settlement_swarm_demo.py` - `MOD::FIN` swarming settlement rules and escrow patch deadlock analysis.
- `examples/ind_ai_guard_demo.py` - `MOD::IND` and `MOD::AI` actuator envelope, AI expenditure control, and controller patch deadlock analysis.
- `SECURITY.md` - Details of Tier I and Tier II boundaries, and guidance on submitting security issue reports.

## License

MIT