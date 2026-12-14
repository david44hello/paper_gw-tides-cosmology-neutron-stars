-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Relation

/-!
# Core Definitions for Tidal-Siren Self-Calibration and General-Relativistic TOV–Hinderer Sign

Pure-Mathlib definitions matching *Gravitational-Wave Tides Self-Calibrate Cosmic Expansion and
Decode Neutron-Star Cores* (public `v1.04`, Zenodo Concept DOI `10.5281/zenodo.25189426`).
Zero custom axioms, zero custom interface structures, zero proof placeholders.
-/

@[expose] public section

namespace TidalSirenTOV

open scoped Matrix

/-! ### Section 2 & Appendix C: Doppler-Invariant Observables and Binary Tidal Weights -/

/-- Angular-diameter distance `J(a) = D(a) e^{-2a}` (Section 2.1). -/
noncomputable def angularDiameterJ (D : ℝ → ℝ) (a : ℝ) : ℝ :=
  D a * Real.exp (-2 * a)

/-- Leading binary tidal weight `A(q) = (16/13) (1 + 12q) / (1 + q)^5` (Section 2.1). -/
noncomputable def tidalWeightA (q : ℝ) : ℝ :=
  (16 / 13 : ℝ) * (1 + 12 * q) / (1 + q) ^ 5

/-- Secondary binary tidal weight `B(q) = (16/13) (q + 12) q^4 / (1 + q)^5` (Section 2.1). -/
noncomputable def tidalWeightB (q : ℝ) : ℝ :=
  (16 / 13 : ℝ) * ((q + 12) * q ^ 4) / (1 + q) ^ 5

/-- Binary effective tidal deformability `Λ̃ = A(q) Λ(m₁) + B(q) Λ(m₂)` (Section 2.1). -/
noncomputable def tidalTilde (q Lam1 Lam2 : ℝ) : ℝ :=
  tidalWeightA q * Lam1 + tidalWeightB q * Lam2

/-- Ratio `r(q) = B(q) / A(q) = q^4 (q + 12) / (1 + 12q)` (Theorem 3.1(b)). -/
noncomputable def tidalRatioR (q : ℝ) : ℝ :=
  q ^ 4 * (q + 12) / (1 + 12 * q)

/-- Exact Doppler-invariant combination `R = L e^{-2X}` (Eq. (4), Section 2.1). -/
noncomputable def dopplerInvariantR (L X : ℝ) : ℝ :=
  L * Real.exp (-2 * X)

/-- Symmetric mass ratio `η(q) = q / (1 + q)^2` (Appendix C.2). -/
noncomputable def taylorF2SymMassRatio (q : ℝ) : ℝ :=
  q / (1 + q) ^ 2

/-- Leading 1PN phase coefficient `(3715/756 + (55/9) η) η^{-2/5}` (Appendix C.2). -/
noncomputable def taylorF2OnePNCoeff (eta : ℝ) : ℝ :=
  (3715 / 756 + (55 / 9 : ℝ) * eta) * eta ^ (-(2 / 5 : ℝ))

/-! ### Section 3: Triangle vs. Four-Cycle Binary Inversion Matrices -/

/-- The `3 × 3` triangle matrix `M_△(x, y, z)` for pairs `(x, y)`, `(x, z)`, `(y, z)` (Theorem 3.1(a)). -/
noncomputable def triangleMatrix (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![tidalWeightA (y / x), tidalWeightB (y / x), 0;
     tidalWeightA (z / x), 0, tidalWeightB (z / x);
     0, tidalWeightA (z / y), tidalWeightB (z / y)]

/-- Equal-mass limit matrix `(1/2) [[1,1,0],[1,0,1],[0,1,1]]` (Theorem 3.1(a)). -/
noncomputable def triangleLimitMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 / 2 : ℝ), (1 / 2 : ℝ), 0;
     (1 / 2 : ℝ), 0, (1 / 2 : ℝ);
     0, (1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- The `4 × 4` four-cycle matrix `M_□(x₁, x₂, y₁, y₂)` for pairs `(x_i, y_j)` (Theorem 3.1(b)). -/
noncomputable def fourCycleMatrix (x1 x2 y1 y2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![tidalWeightA (y1 / x1), 0, tidalWeightB (y1 / x1), 0;
     tidalWeightA (y2 / x1), 0, 0, tidalWeightB (y2 / x1);
     0, tidalWeightA (y1 / x2), tidalWeightB (y1 / x2), 0;
     0, tidalWeightA (y2 / x2), 0, tidalWeightB (y2 / x2)]

/-- Second log-derivative `12 q [1/(q+12)^2 - 1/(1+12q)^2]` of `log r(q)` (Theorem 3.1(b)). -/
noncomputable def logRatioSecondDeriv (q : ℝ) : ℝ :=
  12 * q * (1 / (q + 12) ^ 2 - 1 / (1 + 12 * q) ^ 2)

/-! ### Section 4 & Appendix A: Derivative-Free TOV–Hinderer System, Barriers, and Positive Response -/

/-- Center Jacobian `J_0` in derivative-free pressure coordinates (Section 4.1). -/
noncomputable def centerJacobianJ0 (U0 C0 eps0 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, -U0 / C0, 0;
      0, -(3 / 2 : ℝ), 0;
      0, eps0 / C0 ^ 2, -(5 / 2 : ℝ)]

/-- Left eigenrow `ℓ_3 = (0, 1, 0)` of `J_0` (Section 4.1). -/
def centerLeftRow3 : Fin 3 → ℝ := ![0, 1, 0]

/-- Left eigenrow `ℓ_5 = (0, -ε₀ / C₀², 1)` of `J_0` (Section 4.1). -/
noncomputable def centerLeftRow5 (C0 eps0 : ℝ) : Fin 3 → ℝ := ![0, -eps0 / C0 ^ 2, 1]

/-- Right eigenvector `d_2(0) = (U₀, 0, 0)` of `J_0` (Section 4.1). -/
def centerRightVec2 (U0 : ℝ) : Fin 3 → ℝ := ![U0, 0, 0]

/-- Right eigenvector `d_3(0) = (2 U₀ / C₀, 1, ε₀ / C₀²)` of `J_0` (Section 4.1). -/
noncomputable def centerRightVec3 (U0 C0 eps0 : ℝ) : Fin 3 → ℝ :=
  ![2 * U0 / C0, 1, eps0 / C0 ^ 2]

/-- Right eigenvector `d_5(0) = (0, 0, 1)` of `J_0` (Section 4.1). -/
def centerRightVec5 : Fin 3 → ℝ := ![0, 0, 1]

/-- Metric factor `S = 1 / (1 - 2z)` (Theorem 4.1). -/
noncomputable def tovS (z : ℝ) : ℝ := 1 / (1 - 2 * z)

/-- Auxiliary `A = (2 - a) a - (3 + a) u` in `ȧ = (1 + a) e + A` (Theorem 4.1). -/
def tovAaux (u a : ℝ) : ℝ := (2 - a) * a - (3 + a) * u

/-- Log-radial derivative `u̇ = (1 + 2u) (e - u)` (Theorem 4.1). -/
def tovUDot (u e : ℝ) : ℝ := (1 + 2 * u) * (e - u)

/-- Log-radial derivative `ȧ = (1 + a) e + A` (Theorem 4.1). -/
def tovADot (u a e : ℝ) : ℝ := (1 + a) * e + tovAaux u a

/-- Log-radial derivative `ḣ = (1 - h + ah) e / a - h (1 - h) (3 - a)` (Theorem 4.1). -/
noncomputable def tovHDot (a h e : ℝ) : ℝ :=
  (1 - h + a * h) * e / a - h * (1 - h) * (3 - a)

/-- Vacuum part `f(u, a, Y)` of `Ẏ = f + e k` (Theorem 4.1). -/
def tovF0 (u a Y : ℝ) : ℝ :=
  -Y ^ 2 - (1 + u + a) * Y + 6 + 21 * u - 9 * a + 4 * a ^ 2

/-- Density coefficient `k(u, a, Y)` in `Ẏ = f + e k` (Theorem 4.1). -/
noncomputable def tovK (u a Y : ℝ) : ℝ :=
  (1 - 2 / a) * Y - 7 - 1 / a - 3 * u / a ^ 2

/-- Derivative-free Hinderer right-hand side `F = f + e k` (Theorem 4.1). -/
noncomputable def tovF (u a e Y : ℝ) : ℝ :=
  tovF0 u a Y + e * tovK u a Y

/-- Log-radial derivative `Ḃ` of `B = Y + 3h` (Theorem 4.1). -/
noncomputable def tovBDot (a h e B : ℝ) : ℝ :=
  6 - B ^ 2 - B + (6 * B - 6) * h + a * (-B - 9 + (27 - B) * h) + 4 * a ^ 2 +
    e * (B - 7 + (2 - 2 * B) / a)

/-- Radial pulsation factor `P = a (2 + 2h + a)` (Theorem 4.1). -/
def tovP (a h : ℝ) : ℝ := a * (2 + 2 * h + a)

/-- Linearized Eulerian flux derivative `Ḣ = (2 - 2a - e + ah) H - P d` (Theorem 4.1). -/
def tovHDotPert (a h e d H : ℝ) : ℝ :=
  (2 - 2 * a - e + a * h) * H - tovP a h * d

/-- Leading center `O(r^2)` Taylor coefficient of `B - (2 - (8/5)a)` (Theorem 4.1). -/
noncomputable def centerTaylorCoeff (pc rhoc rho2 : ℝ) : ℝ :=
  4 * (3 * Real.pi * pc ^ 2 + 52 * Real.pi * pc * rhoc + 17 * Real.pi * rhoc ^ 2 - 3 * rho2) /
    (35 * (3 * pc + rhoc))

/-- Polynomial `D_1(a, h, B)` in the positive response identity (Theorem 4.1). -/
noncomputable def tovD1 (a h B : ℝ) : ℝ :=
  (2 * (B - 1) ^ 2 + 8) / a - B ^ 2 + (15 + 4 * h) * B - 10 + 6 * h - 6 * h ^ 2 +
    a * (-B + 17 * h + 23) + 4 * a ^ 2

/-- Positive response coefficient `C_1 = D_1 - (11 / (5a)) P` (Theorem 4.1). -/
noncomputable def tovC1 (a h B : ℝ) : ℝ :=
  tovD1 a h B - ((11 / 5 : ℝ) / a) * tovP a h

/-- Positive response coefficient `C_2(a, h, e, B)` with `L_0 = 11/5` (Theorem 4.1). -/
noncomputable def tovC2 (a h e B : ℝ) : ℝ :=
  -B + 3 * h - 9 + 8 * a + ((11 / 5 : ℝ) / a) * (1 + 2 * B - 3 * h + h * a) +
    (e / a ^ 2) * (2 * B + 1 + (11 / 5 : ℝ) * (1 - a))

/-- Growing exterior Schwarzschild quadrupole slope `Y_g(x) = 2 + 2x / (1 - 2x)` (Theorem 4.1). -/
noncomputable def hindererYg (x : ℝ) : ℝ := 2 + 2 * x / (1 - 2 * x)

/-- Hinderer numerator factor `N(x, Y) = 2 - 2x - (1 - 2x) Y` (Theorem 4.1). -/
def hindererN (x Y : ℝ) : ℝ := 2 - 2 * x - (1 - 2 * x) * Y

/-- Hinderer exterior matching denominator `Δ(x, Y)` (Theorem 4.1). -/
noncomputable def hindererDelta (x Y : ℝ) : ℝ :=
  2 * x * (6 - 3 * Y + 3 * x * (5 * Y - 8)) +
    4 * x ^ 3 * (13 - 11 * Y + x * (3 * Y - 2) + 2 * x ^ 2 * (1 + Y)) +
    3 * (1 - 2 * x) ^ 2 * hindererN x Y * Real.log (1 - 2 * x)

/-- Hinderer tidal deformability `Λ(x, Y) = (16/15) (1 - 2x)^2 N(x, Y) / Δ(x, Y)` (Theorem 4.1). -/
noncomputable def hindererLambda (x Y : ℝ) : ℝ :=
  (16 / 15 : ℝ) * (1 - 2 * x) ^ 2 * hindererN x Y / hindererDelta x Y

/-- Newtonian quadrupole Love number `k_2(Y) = (2 - Y) / (2 (3 + Y))` (Theorem 4.1 weak-field check). -/
noncomputable def newtonianK2 (Y : ℝ) : ℝ := (2 - Y) / (2 * (3 + Y))

end TidalSirenTOV
