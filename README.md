# garry-agent-guard

Deterministic, fail-closed verification kernel in pure Rust, exposed over C-ABI (`cdylib`) for Python/Go/C++ runners.

Sits downstream of LLM/VLM extraction or control planners. The kernel evaluates exact 128-bit integer constraints, routes caller-supplied rules through an L2/L1 axiom pipeline, checks proposed patches for residual counterexamples, and exports CRC-32 sealed checkpoints alongside standalone SMT-LIB2 and Lean 4 proofs.

## Core properties

- Zero external crates (`Cargo.toml` has no dependencies), zero `if`/`else` branches in `src/*.rs`, and `#![deny(unsafe_code)]` (`#[allow(unsafe_code)]` is scoped only to `#[no_mangle]` C-ABI exports).
- Stack-bounded verification state: 16-slot L1 working memory (`BoundedStorage`), 256-slot L2 rule hypergraph (`AxiomHyperGraphL2`) with vitality decay, FNV-1a + 64-bit bitmask funnel (`AcceptDenyFunnel`), and 4-slot sliding pipeline (`SlidingAxiomPipeline`).
- Exact 128-bit interval propagation paired with Bellman-Ford negative-cycle checking in `DeterministicSmtProver` (`QF_LIA` difference and bound constraints).
- Per-verdict SMT-LIB2 (`QF_LIA`) and Lean 4 core (`omega`, zero Mathlib, `#print axioms`) proof export. Pre-SMT rejections (`MISSING_EVIDENCE`, `INVALID_NUMERIC`, `FUNNEL_DENIED`) emit no proof file instead of vacuous `0 = 1` certificates.
- Every verdict seals a fixed 7,865-byte `GARRYMTH` v3 checkpoint with IEEE 802.3 CRC-32.

## C-ABI entry points

- Reference drawing wrappers: `garry_verify_taper_ratio[_with_proof]`, `garry_verify_min_threshold[_with_proof]`
- Arbitrary linear constraint system: `garry_verify_custom_system[_with_proof]` (`GarryCustomSystemSpec`, 784 B)
- Swarm-filtered L2 axiom system: `garry_verify_swarm_system[_with_proof]` (`GarrySwarmVerifySpec`, 992 B)
- Patch deadlock verifier (liveness + forbidden-state unreachability): `garry_verify_patch_deadlock[_with_proof]` (`GarryPatchDeadlockSpec`, 792 B)

## Scope and trust boundary

- **Tier I (verified in kernel and Lean 4):** `formal_proofs/GarryAgentGuardTier1.lean` proves 17 theorems in Lean 4 core (`0 sorryAx`, `0` custom axioms) covering interval contradiction soundness, zero-divisor exclusion, exact cross-multiplied nanometer bounds, Bellman-Ford negative-cycle unsatisfiability, FSM terminal immutability, 5-gate fail-closed logic, swarm funnel enforcement, and mutual disjointness of `PatchSealed` / `PatchBypassed` / `PatchVacuous`.
- **Tier II (host boundary):** Input extraction fidelity prior to the C-ABI boundary, host OS/hardware integrity, and binary integrity are isolated explicitly as premises in `Tier2HostBoundary` (with non-vacuity witness `tier2_host_boundary_nonvacuous`).
- **Solver domain:** The stack prover handles linear integer difference and bound systems (`v_i op v_j + c`, `v_i op c`) over `[0, i128::MAX / 2]`. Non-linear polynomial invariants require domain-specific linearization or dedicated Tier-I modules.

## Build and run

Requires Rust (`cargo`) and Python 3 (stdlib `ctypes` only). Optional `z3` and `lean` on `PATH` enable independent proof checking inside the example scripts.

Linux / macOS:

```bash
cargo clippy --all-targets -- -D warnings
cargo test
cargo build --release
python3 examples/drawing_guard_demo.py
python3 examples/fin_settlement_swarm_demo.py
python3 examples/ind_ai_guard_demo.py
```

Windows (PowerShell):

```powershell
cargo clippy --all-targets -- -D warnings
cargo test
cargo build --release
python examples/drawing_guard_demo.py
python examples/fin_settlement_swarm_demo.py
python examples/ind_ai_guard_demo.py
```

Docker (Linux container, no local Rust/Python needed):

```bash
docker build -t garry-drawing-guard .
docker run --rm garry-drawing-guard
```

## Manual verification (without Python scripts)

All proofs and static invariants can be audited directly with standard CLI tools:

```bash
# 1. Verify zero external crates
cargo tree --depth 1

# 2. Verify Tier I Lean 4 module (17 theorems, 0 sorryAx, 0 custom axioms)
lean -DwarningAsError=true formal_proofs/GarryAgentGuardTier1.lean

# 3. Verify any emitted SMT-LIB2 / Lean 4 certificate directly
z3 garry_workspace/proofs/taper_pass_compliant.smt2
lean -DwarningAsError=true garry_workspace/proofs/taper_pass_compliant.lean

# 4. Static scan for prohibited placeholders or custom axioms
grep -rnE '^\s*(private\s+)?axiom\b|\b(sorry|sorryAx|admit)\b' formal_proofs/ garry_workspace/proofs/
```

## Example output

Measured on Windows x86_64 (`cargo build --release`, `z3` + `lean` on `PATH`):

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

## Layout

- `src/lib.rs` - deterministic FSM, L1 `BoundedStorage`, `DeterministicSmtProver` (interval + Bellman-Ford), 7,865-byte checkpoint serializer
- `src/hypergraph.rs` - 256-slot L2 rule hypergraph, vitality decay, and L1 promotion
- `src/ephemeral.rs` - FNV-1a fast-gate funnel, 4-slot sliding pipeline, JSONL rule persistence
- `src/proof.rs` - stack-bounded SMT-LIB2 (`QF_LIA`) and Lean 4 proof emitter
- `src/ffi.rs` - C-ABI entry points (`taper_ratio`, `min_threshold`, `custom_system`, `swarm_system`, `patch_deadlock`)
- `src/plan.rs`, `src/metering.rs`, `src/crc.rs`, `src/prng.rs` - stack DAG, step metering, CRC-32, PRNG
- `formal_proofs/GarryAgentGuardTier1.lean` - standalone Lean 4 core Tier I invariants and Tier II host boundary
- `examples/drawing_guard_demo.py` - drawing rules, custom systems, patch deadlock, tamper audit, and SHA-256 manifest
- `examples/fin_settlement_swarm_demo.py` - MOD::FIN swarmed settlement rules and escrow patch deadlock
- `examples/ind_ai_guard_demo.py` - MOD::IND + MOD::AI actuator envelope, AI budget guardrail, and controller patch deadlock

## License

MIT