# Gravitational-Wave Tides Self-Calibrate Cosmic Expansion and Decode Neutron-Star Cores

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/UNCFZ.LDZZO  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550557  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25189426  
**Preprint (Hexagon):** https://hexagonmath.org/2612.02024

## Overview

Gravitational waves from binary neutron stars encode cosmic expansion $H(z)$ and dense matter $p(\varepsilon)$, yet source masses mix with redshift, Doppler boosts, lensing, detector orientation, and nuclear physics. Under $z \to 0$ coverage, $L e^{-2\log m_{1,\mathrm{det}}}$ cancels Doppler boosts and recovers masses, velocity laws, heavy-tailed lensing ($p > 3/2$), and luminosity distance across the angular-diameter turnover, even from one interferometer without inclinations ($C = 4/25$). In binary tidal inversion, overlapping triples stay well conditioned ($\kappa \to 2$) while disjoint four-cycles degenerate cubically. In general relativity, the fixed-mass tidal response to a positive central point-mass perturbation obeys $\delta\Lambda < 0$ ($\Delta > 0$) unconditionally across smooth and rapid-conversion Maxwell-interface stars, yielding nonlinear pure-GW uniqueness on anchored smooth branches. Unobserved gaps allow smooth masquerades and fixed-crust shifts $H \mapsto e^{2\delta}H$ at shifted redshifts (broken by $z \to 0$ coverage or a mass/radius anchor), while $(R, \Lambda)$ data split one-sided near-edge bumps. We prove minimax rates $\Theta(n^{-1/7})$ for $H_0$ and $\Theta(N^{-s/(2s+4)})$, $\Theta(N^{-(s-1)/(2s+4)})$ for $\varepsilon, c_s^2$.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_gw-tides-cosmology-neutron-stars/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). The one checked statement (algebraic and calculus steps of Theorems 2.1, 3.1, 4.1, and 5.2, Corollary 2.3, and Appendices A.2 and B) is proved from facts that this paper proves by hand, among them the radial lapse inequality in the proof of Theorem 4.1 and the shift relation between two calibrations in the proof of Theorem 2.1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 2.1, 3.1, 4.1, 5.1, 5.2, 5.3, 6.1, and 6.2, Corollaries 2.3 and 4.2, and Proposition 3.2 are not formalized as stated.

## Files

- `gw_tides_cosmology_neutron_stars_v3.pdf` — preprint PDF (`v3`, 25 pages)
- `gw_tides_cosmology_neutron_stars_v3.tex` — LaTeX source (`v3`)
- `tidal-siren-tov-replay-v4.tar.gz` — Deterministic offline symbolic and numerical verification archive.
- `SHA256SUMS.txt` — Cryptographic checksums for the released files.

## Rights

All rights reserved by the author. No license is granted to redistribute or modify the manuscript, source, or verification archive without permission.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:20:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
