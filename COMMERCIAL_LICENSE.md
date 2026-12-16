# Commercial License

`garry-agent-guard` is dual-licensed by GarryLabs (Nguyen Nhat Nam). You may use it under the GNU AGPL-3.0-only license (see `LICENSE`), or purchase a commercial license from GarryLabs.

No commercial license is needed for evaluation, academic research, or open-source projects that comply with AGPL-3.0. A commercial license is required if you embed `garry-agent-guard` in proprietary software, or expose it through a network service, without releasing your corresponding source code under AGPL-3.0.

## Tiers

### Indie / Solo (Self-Serve & Founding Pilot)

Available strictly to individual developers and independent teams with fewer than 5 members, no institutional funding, and under $500k in annual revenue. Venture-backed startups, corporate teams, and regulated financial or robotics organizations are not eligible for this tier.

- **Indie Commercial License & Reference Rule Pack:** Grants a non-exclusive commercial license to embed the public `garry-agent-guard` kernel (`as-is`) alongside a pre-packaged reference rule pack and Python `ctypes` wrapper in one commercial product. No custom engineering and no SLA. Offered at a flat indie-friendly fee — email `contact@garrylabs.dev` with your team size and deployment scope for the 1-page Order Form.
- **Founding Pilot — Custom Guardrail Pack (capped at 3 slots/month):** Includes the Indie Commercial License plus asynchronous delivery (48–72 hours) of 1–3 custom linearizable `QF_LIA` invariant rules, wrapper bindings, and reproducible test cases, with up to one revision round strictly against the pre-approved written specification. Scoped at a fixed indie pilot fee upon pre-screening approval.

**Indie / Founding Pilot operating rules:**
- **Pre-screening required:** Before any payment is collected for a Founding Pilot, submit a 2–3 line description of your target invariants to verify fit within the stack solver bounds (up to 16 variables and 32 linear integer constraints over `[0, i128::MAX / 2]`). Non-linear properties must be linearized upstream or scoped under Enterprise.
- **Asynchronous only:** All Indie and Founding Pilot engagements are conducted strictly via email with no live calls and no SLA.
- **Payment & execution:** Executed via a 1-page Commercial License Order Form. 100% upfront payment via invoice; non-refundable once the license certificate or package is delivered. Each order includes a written Certificate of Commercial License documenting the licensee, permitted product, kernel version, and order ID.

### Enterprise

Required for venture-backed companies, corporate engineering teams, and financial or robotics organizations. Covers organization-wide deployment, custom Tier-I invariant modules, and Lean 4 / Z3 proof deliverables under a signed MNDA and SOW.

## Ownership and liability

Commercial licenses grant non-exclusive usage rights only. All intellectual property in `garry-agent-guard`, its underlying tooling, and reusable universal invariant patterns remains solely with GarryLabs (Nguyen Nhat Nam). Separate written Enterprise agreements are required for mass-produced hardware, safety-critical control loops, or high-value financial infrastructure.

The software is provided "AS IS" without warranty of any kind. Subject to the Tier I and Tier II boundaries in `SECURITY.md` and `formal_proofs/GarryAgentGuardTier1.lean`, GarryLabs verifies constraints strictly on inputs crossing the C-ABI boundary and is not liable for upstream data extraction errors, host environment faults, or indirect financial losses. Total liability under any commercial license is capped at the license fees actually paid to GarryLabs.

## Contact

Email `contact@garrylabs.dev` for commercial licensing or Founding Pilot slot availability. Include your team size, intended deployment scope, and (for Founding Pilots) a 2–3 line summary of the invariants you need enforced.