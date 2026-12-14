# Security Policy

## Supported Versions

Security fixes and soundness patches are provided for the latest `0.2.x` release on `main`. As the crate is pre-1.0, C-ABI signatures may evolve between minor releases and are documented in release notes.

| Version | Supported |
| ------- | --------- |
| `0.2.x` | Yes       |
| `< 0.2` | No        |

## Trust Boundary

This document defines what `garry-agent-guard` enforces inside the Rust library and what remains the caller's responsibility. These boundaries match the formal split in `formal_proofs/GarryAgentGuardTier1.lean`.

### Inside the kernel (Tier I)

- **Zero external dependencies:** `[dependencies]` in `Cargo.toml` is empty.
- **No network or implicit I/O:** The kernel performs no network calls, no telemetry, and no background filesystem writes. It is designed for fully offline, on-premise execution.
- **Scoped `unsafe` boundary:** `#![deny(unsafe_code)]` is enforced crate-wide; `#[allow(unsafe_code)]` is restricted strictly to the `#[no_mangle] pub extern "C"` entrypoints in `src/ffi.rs`.
- **Fixed-size value ABI:** All exported C-ABI functions pass and return fixed-size `#[repr(C)]` structs by value, with no caller-supplied raw pointers.
- **Bounded stack memory:** All internal structures use fixed stack buffers (16-slot L1 storage, 256-slot L2 hypergraph, 32-constraint solver, 8,192-byte proof buffer).
- **Fail-closed semantics:** Non-finite floats (`NaN`, `±Inf`), missing evidence flags, out-of-range counts, unknown opcodes, and integer overflows fail closed with `VERDICT_FAIL_CLOSED` and emit no proof artifact.
- **Independent verification:** Standalone `.smt2` and `.lean` outputs can be audited independently using `z3` and `lean -DwarningAsError=true`.

### Outside the kernel (Tier II)

- **Upstream extraction accuracy:** The kernel verifies mathematical constraints over values passed across the C-ABI. It cannot verify whether an LLM, VLM, OCR pipeline, or parser extracted those values faithfully from a source document or sensor.
- **Solver theory scope:** The built-in stack prover covers `QF_LIA` (linear difference and bound constraints). Non-linear polynomial constraints must be linearized upstream or delegated to an external solver.
- **Integrity vs. authenticity:** The IEEE 802.3 CRC-32 checksum on the 7,865-byte `GARRYMTH` checkpoint and proof buffers detects accidental corruption and casual tampering, not cryptographic forgery. If an adversary can modify both payload and checksum, sign exported artifacts externally (e.g., with Ed25519 or Sigstore).
- **Host & build environment:** OS isolation, hardware integrity, C header synchronization, and binary provenance are host responsibilities (`Tier2HostBoundary`).

## Reporting a Vulnerability

If you discover a soundness bug (for example, `VERDICT_PASS` on an unsatisfiable `QF_LIA` system or a reachable zero divisor), an ABI layout mismatch, or a panic reachable across the C-ABI boundary:

1. Submit a report via GitHub's Private Security Advisory (`Security` -> `Advisories` -> `Report a vulnerability`), or open a public issue if the finding is non-sensitive.
2. Include the exact C-ABI input values, any generated `.smt2` or `.lean` artifacts, and your OS / Rust toolchain version.

**Response target:** Maintainers aim to acknowledge private reports within 3 business days and coordinate a fix before public disclosure.