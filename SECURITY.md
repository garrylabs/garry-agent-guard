# Security Policy

## Trust Boundary

This document lists what `garry-agent-guard` checks inside the Rust library and what remains the caller's responsibility. These boundaries match the split in `formal_proofs/GarryAgentGuardTier1.lean`.

### Inside the kernel (Tier I)

- Zero external crates (`[dependencies]` in `Cargo.toml` is empty).
- `#![deny(unsafe_code)]` across the crate; `#[allow(unsafe_code)]` is limited to the `#[no_mangle] pub extern "C"` entrypoints in `src/ffi.rs`.
- All exported C-ABI functions pass and return fixed-size `#[repr(C)]` structs by value, with no caller-supplied raw pointers.
- Fixed stack buffers (16-slot L1 storage, 256-slot L2 hypergraph, 32-constraint solver, 8,192-byte proof buffer).
- Non-finite floats (`NaN`, `±Inf`), missing evidence flags, out-of-range counts, unknown opcodes, and integer overflows fail closed with `VERDICT_FAIL_CLOSED` and emit no proof file.
- Standalone `.smt2` and `.lean` outputs can be checked independently with `z3` and `lean -DwarningAsError=true`.

### Outside the kernel (Tier II)

- Upstream inputs: the kernel only checks constraints over numbers passed across the C-ABI. It cannot tell whether an LLM, VLM, or parser extracted those numbers accurately from a document or sensor.
- Solver theory: the built-in stack prover covers `QF_LIA` (linear difference and bound constraints). Non-linear polynomial constraints must be linearized by the caller or handled by an external solver.
- Checksums vs. signatures: the IEEE 802.3 CRC-32 on the 7,865-byte `GARRYMTH` checkpoint and proof buffers catches corruption and basic tampering, not cryptographic forgery. If an attacker can rewrite both payload and checksum, sign artifacts externally (e.g., Ed25519 or Sigstore).
- Host environment: OS isolation, hardware integrity, and binary provenance are host responsibilities (`Tier2HostBoundary`).

## Reporting a Vulnerability

If you find a soundness bug (for example, `VERDICT_PASS` on an unsatisfiable `QF_LIA` system or a reachable zero divisor), an ABI mismatch, or a panic reachable through the C-ABI:

1. Use GitHub's Private Security Advisory (`Security` -> `Advisories` -> `Report a vulnerability`), or open a public issue if the bug is not sensitive.
2. Include the C-ABI input values, any generated `.smt2` or `.lean` output, and your OS/Rust toolchain version.