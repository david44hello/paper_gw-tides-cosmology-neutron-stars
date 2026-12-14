<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Reading Guide

To audit the mathematical faithfulness and soundness of this formalization end-to-end, read the files in the following order:

1. **`RegistryChallenge.lean`** — The sole compared theorem `TidalSirenTOVTarget.tidal_siren_tov_core_theorems`, stated purely in Mathlib `v4.35.0` with zero custom definitions, zero custom interface structures, and zero custom axioms (`definition_names: []` in `comparator.json`), containing one intentional comparison placeholder.
2. **`RegistrySolution.lean`** — Exact signature-matched proof of `TidalSirenTOVTarget.tidal_siren_tov_core_theorems`, assembling all five pillars directly from the unconditional `TidalSirenTOV` library with zero open proofs and zero custom axioms.
3. **`CLAIM_MAP.tsv` & `PrintAxioms.lean`** — Complete 11-row index mapping the unified target theorem and its 10 supporting unconditional declarations to Theorems 2.1, 3.1, 4.1, 5.2, 5.3, 6.1–6.2, Proposition 3.2, Corollaries 2.3 and 4.2, Remark 6.3, and Appendices A–C of *Gravitational-Wave Tides Self-Calibrate Cosmic Expansion and Decode Neutron-Star Cores*, together with automated `#print axioms` verification.
4. **Unconditional Proof Library (`TidalSirenTOV/`):**
   - `Defs/Core.lean` — Shared definitions for Doppler-invariant observables, binary tidal weights, triangle/four-cycle matrices, derivative-free TOV–Hinderer coefficients `F, Ḃ, C₁, C₂`, and Hinderer exterior matching `Δ(x, Y), Λ(x, Y)`.
   - `Proofs/TOVHindererSign.lean` — Local Buchdahl bound, center Jacobian spectrum, derivative-free TOV–Hinderer reduction, upper/lower Riccati barriers, positive-response identity and strict positivity `C₁ > 0, C₂ > 0` across the entire Buchdahl domain, Hinderer exterior monotonicity `∂Λ/∂Y < 0`, and sharp Maxwell interface identities.
   - `Proofs/SelfCalBinaryMinimax.lean` — Bipartite incidence-graph shift uniqueness, isotropic single-detector antenna integrals, TaylorF2 monotonicity, triangle/four-cycle conditioning with cubic vanishing slope `264/2197`, flat-FLRW Hubble shift, Abel order-`3/2` improper Beta/Gamma integral, and sharp integer pilot-remainder dominance threshold (`s ≥ 12` vs. `s = 11`).
5. **`formalization.yaml` & `scripts/`** — Metadata, scope disclosure (clearly separating nonlinear global TOV ODE existence/regularity, stochastic empirical-process concentration, and numerical EoS benchmarks outside this comparison), `scripts/check.sh`, `scripts/audit.py`, and `scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
