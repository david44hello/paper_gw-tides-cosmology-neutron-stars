-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TidalSirenTOV.Defs.Core
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lane A: General-Relativistic TOV–Hinderer Sign Theorem & Sharp Maxwell Interfaces

Unconditional pure-Mathlib proofs of Theorems 4.1 & Corollary 4.2 (and Section 6.1 symbolic
identities, Section 4.1 center Jacobian, and Appendix A.1 shifted collar spectra).
-/

public section

namespace TidalSirenTOV

open scoped Matrix

/-- **Theorem 4.1 (Local Buchdahl interior bound, TeX line 439).** -/
theorem thm_4_1_buchdahl_local_bound :
    (∀ (z r zeta zeta' a : ℝ),
      0 < z → z < 1 / 2 → 0 < r → 0 < zeta →
      zeta' = a * zeta / r →
      zeta > Real.sqrt (1 - 2 * z) * zeta' * r / (1 + Real.sqrt (1 - 2 * z)) →
      a < 1 + Real.sqrt (tovS z)) ∧
    (∀ (z h a : ℝ),
      0 < z → z < 1 / 2 → 0 < h → h ≤ 1 →
      a = tovS z * z / h →
      a < 1 + Real.sqrt (tovS z) →
      1 < Real.sqrt (tovS z) ∧ Real.sqrt (tovS z) < 3 ∧ 0 < a ∧ a < 4 ∧ z < 4 / 9) := by
  refine ⟨?_, ?_⟩
  · intro z r zeta zeta' a _ hz2 hr hzeta hzeta' hineq
    have h12z : 0 < 1 - 2 * z := by linarith
    have hsq_pos : 0 < Real.sqrt (1 - 2 * z) := Real.sqrt_pos.2 h12z
    have hden_pos : 0 < 1 + Real.sqrt (1 - 2 * z) := by linarith
    have h1 : Real.sqrt (1 - 2 * z) * (a * zeta / r) * r <
        zeta * (1 + Real.sqrt (1 - 2 * z)) := by
      rw [hzeta'] at hineq
      exact (div_lt_iff₀ hden_pos).1 hineq
    have h2 : Real.sqrt (1 - 2 * z) * a * zeta < zeta * (1 + Real.sqrt (1 - 2 * z)) := by
      have hr0 : r ≠ 0 := ne_of_gt hr
      have hrew : Real.sqrt (1 - 2 * z) * (a * zeta / r) * r =
          Real.sqrt (1 - 2 * z) * a * zeta := by field_simp
      rwa [hrew] at h1
    have h3 : Real.sqrt (1 - 2 * z) * a < 1 + Real.sqrt (1 - 2 * z) := by nlinarith
    have hS : Real.sqrt (tovS z) = 1 / Real.sqrt (1 - 2 * z) := by
      simp only [tovS, Real.sqrt_div (show (0 : ℝ) ≤ 1 by norm_num), Real.sqrt_one]
    rw [hS]
    have h4 : a < (1 + Real.sqrt (1 - 2 * z)) / Real.sqrt (1 - 2 * z) :=
      (lt_div_iff₀' hsq_pos).2 h3
    have h5 : (1 + Real.sqrt (1 - 2 * z)) / Real.sqrt (1 - 2 * z) =
        1 + 1 / Real.sqrt (1 - 2 * z) := by
      have hne : Real.sqrt (1 - 2 * z) ≠ 0 := ne_of_gt hsq_pos
      field_simp; ring
    linarith
  · intro z h a hz0 hz2 hh0 hh1 ha hbuch
    have h12z : 0 < 1 - 2 * z := by linarith
    have hS_pos : 0 < tovS z := by simp only [tovS]; positivity
    have hS_gt1 : 1 < tovS z := by
      simp only [tovS]
      rw [one_lt_div h12z]
      linarith
    set s := Real.sqrt (tovS z) with hs_def
    have hs_pos : 0 < s := Real.sqrt_pos.2 hS_pos
    have hs_sq : s ^ 2 = tovS z := Real.sq_sqrt (le_of_lt hS_pos)
    have hs_gt1 : 1 < s := by nlinarith
    have hu_eq : 1 + 2 * (tovS z * z) = tovS z := by
      simp only [tovS]
      have hne : 1 - 2 * z ≠ 0 := ne_of_gt h12z
      field_simp; ring
    have ha_pos : 0 < a := by rw [ha]; positivity
    have hu_le_a : tovS z * z ≤ a := by
      rw [ha]
      have h1 : tovS z * z * h ≤ tovS z * z := by nlinarith [mul_pos hS_pos hz0]
      exact (le_div_iff₀ hh0).2 h1
    have hs_quad : s ^ 2 < 3 + 2 * s := by linarith
    have hs_lt3 : s < 3 := by nlinarith
    have ha_lt4 : a < 4 := by linarith
    have hS_lt9 : tovS z < 9 := by nlinarith
    have hz_lt : z < 4 / 9 := by
      simp only [tovS] at hS_lt9
      have h1 : 1 < 9 * (1 - 2 * z) := (div_lt_iff₀ h12z).1 hS_lt9
      linarith
    exact ⟨hs_gt1, hs_lt3, ha_pos, ha_lt4, hz_lt⟩

/-- **Section 4.1, Theorem 4.1, Section 6.1 & Appendix A.1 (Derivative-free TOV–Hinderer
reduction, center Jacobian spectrum, and linearized Eulerian flux equation).** -/
theorem thm_4_1_tov_hinderer_derivative_free_and_center_spectrum :
    (∀ (U0 C0 eps0 : ℝ), 0 < U0 → 0 < C0 →
      (centerLeftRow3 ᵥ* centerJacobianJ0 U0 C0 eps0 = (-(3 / 2 : ℝ)) • centerLeftRow3) ∧
      (centerLeftRow5 C0 eps0 ᵥ* centerJacobianJ0 U0 C0 eps0 =
        (-(5 / 2 : ℝ)) • centerLeftRow5 C0 eps0) ∧
      (centerJacobianJ0 U0 C0 eps0 *ᵥ centerRightVec2 U0 = (-1 : ℝ) • centerRightVec2 U0) ∧
      (centerJacobianJ0 U0 C0 eps0 *ᵥ centerRightVec3 U0 C0 eps0 =
        (-(3 / 2 : ℝ)) • centerRightVec3 U0 C0 eps0) ∧
      (centerJacobianJ0 U0 C0 eps0 *ᵥ centerRightVec5 = (-(5 / 2 : ℝ)) • centerRightVec5) ∧
      ((Matrix.of fun i j : Fin 3 =>
          match j with
          | ⟨0, _⟩ => centerRightVec2 U0 i
          | ⟨1, _⟩ => centerRightVec3 U0 C0 eps0 i
          | ⟨2, _⟩ => centerRightVec5 i).det = U0) ∧
      ((centerJacobianJ0 U0 C0 eps0 - 1) *ᵥ centerRightVec2 U0 = (-2 : ℝ) • centerRightVec2 U0) ∧
      ((centerJacobianJ0 U0 C0 eps0 - 1) *ᵥ centerRightVec3 U0 C0 eps0 =
        (-(5 / 2 : ℝ)) • centerRightVec3 U0 C0 eps0) ∧
      ((centerJacobianJ0 U0 C0 eps0 - 1) *ᵥ centerRightVec5 = (-(7 / 2 : ℝ)) • centerRightVec5) ∧
      ((centerJacobianJ0 U0 C0 eps0 + (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          centerRightVec2 U0 = (-(1 / 2 : ℝ)) • centerRightVec2 U0) ∧
      ((centerJacobianJ0 U0 C0 eps0 + (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          centerRightVec3 U0 C0 eps0 = (-1 : ℝ) • centerRightVec3 U0 C0 eps0) ∧
      ((centerJacobianJ0 U0 C0 eps0 + (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          centerRightVec5 = (-2 : ℝ) • centerRightVec5)) ∧
    (∀ (u a h e Y dedp : ℝ),
      1 + 2 * u ≠ 0 → a ≠ 0 → u = a * h →
      let z := u / (1 + 2 * u)
      let q := (a - u) / (1 + 2 * u)
      let E := e / (1 + 2 * u)
      let S := 1 / (1 - 2 * z)
      let z_dot := E - z
      let q_dot := 2 * q - (E + q) * (S * (z + q))
      let E_dot := 2 * E - (E + q) * (S * (z + q)) * dedp
      let u_dot_raw := (1 / (1 - 2 * z) ^ 2) * z_dot
      let a_dot_raw := (2 * (z + q) / (1 - 2 * z) ^ 2 + 1 / (1 - 2 * z)) * z_dot +
        (1 / (1 - 2 * z)) * q_dot
      let h_dot_raw := (q / (z + q) ^ 2) * z_dot - (z / (z + q) ^ 2) * q_dot
      let L_raw := E / (z + q)
      let y_raw := Y + L_raw
      let F_H := (1 - E + q) * S
      let r2Q_H := (5 * E + 9 * q + (E + q) * dedp - 6) * S - 4 * (S * (z + q)) ^ 2
      let y_dot_raw := -(y_raw ^ 2) - y_raw * F_H - r2Q_H
      let L_dot_raw := (E_dot * (z + q) - E * (z_dot + q_dot)) / (z + q) ^ 2
      let Y_dot_raw := y_dot_raw - L_dot_raw
      S = 1 + 2 * u ∧
      u_dot_raw = tovUDot u e ∧
      a_dot_raw = tovADot u a e ∧
      h_dot_raw = tovHDot a h e ∧
      Y_dot_raw = tovF u a e Y ∧
      tovF (a * h) a e (Y) + 3 * tovHDot a h e = tovBDot a h e (Y + 3 * h)) ∧
    (∀ (u a h e d d_dot H : ℝ),
      1 + 2 * u ≠ 0 → u = a * h →
      let z := u / (1 + 2 * u)
      let q := (a - u) / (1 + 2 * u)
      let E := e / (1 + 2 * u)
      let S := 1 / (1 - 2 * z)
      let dq := H - (S * (z + q)) * d
      let dE := d_dot + d
      let da_lin := (2 * (z + q) / (1 - 2 * z) ^ 2 + 1 / (1 - 2 * z)) * d + (1 / (1 - 2 * z)) * dq
      let du_lin := (1 / (1 - 2 * z) ^ 2) * d
      let de_lin := (2 * E / (1 - 2 * z) ^ 2) * d + (1 / (1 - 2 * z)) * dE
      let dq_dot_lin := 2 * dq - (dE + dq) * (S * (z + q)) - (E + q) * da_lin
      let H_dot_raw := dq_dot_lin + tovADot u a e * d + a * d_dot
      du_lin = (1 + 2 * u) ^ 2 * d ∧
      da_lin = (1 + 2 * u) * ((1 + a) * d + H) ∧
      de_lin = (1 + 2 * u) * (d_dot + (1 + 2 * e) * d) ∧
      H_dot_raw = tovHDotPert a h e d H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U0 C0 eps0 _ hC0
    have hC0ne : C0 ≠ 0 := ne_of_gt hC0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext j; fin_cases j <;>
        simp [centerLeftRow3, centerJacobianJ0, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · funext j; fin_cases j <;>
        simp [centerLeftRow5, centerJacobianJ0, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring
    · funext i; fin_cases i <;>
        simp [centerRightVec2, centerJacobianJ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · funext i; fin_cases i <;>
        simp [centerRightVec3, centerJacobianJ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        ring
    · funext i; fin_cases i <;>
        simp [centerRightVec5, centerJacobianJ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three, centerRightVec2, centerRightVec3, centerRightVec5]
    · funext i; fin_cases i <;>
        simp [centerRightVec2, centerJacobianJ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · funext i; fin_cases i <;>
        simp [centerRightVec3, centerJacobianJ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        ring
    · funext i; fin_cases i <;>
        simp [centerRightVec5, centerJacobianJ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · funext i; fin_cases i <;>
        simp [centerRightVec2, centerJacobianJ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · funext i; fin_cases i <;>
        simp [centerRightVec3, centerJacobianJ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        ring
    · funext i; fin_cases i <;>
        simp [centerRightVec5, centerJacobianJ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · intro u a h e Y dedp h12u ha hu
    have h12z : 1 - 2 * (u / (1 + 2 * u)) = 1 / (1 + 2 * u) := by field_simp; ring
    have hz_add_q : u / (1 + 2 * u) + (a - u) / (1 + 2 * u) = a / (1 + 2 * u) := by
      field_simp; ring
    have h12z_ne : 1 - 2 * (u / (1 + 2 * u)) ≠ 0 := by
      rw [h12z]; exact one_div_ne_zero h12u
    have hzq_ne : u / (1 + 2 * u) + (a - u) / (1 + 2 * u) ≠ 0 := by
      rw [hz_add_q]; exact div_ne_zero ha h12u
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h12z]; field_simp
    · simp only [tovUDot]; rw [h12z]; field_simp
    · simp only [tovADot, tovAaux]; rw [h12z, hz_add_q]; field_simp; ring
    · simp only [tovHDot]
      have hS : 1 / (1 - 2 * (u / (1 + 2 * u))) = 1 + 2 * u := by rw [h12z]; field_simp
      rw [hS, hz_add_q]
      apply mul_right_cancel₀ h12u
      field_simp
      rw [hu]; ring
    · simp only [tovF, tovF0, tovK]; rw [h12z, hz_add_q]; field_simp; ring
    · simp only [tovF, tovF0, tovK, tovHDot, tovBDot]; field_simp; ring
  · intro u a h e d d_dot H h12u hu
    have h12z : 1 - 2 * (u / (1 + 2 * u)) = 1 / (1 + 2 * u) := by field_simp; ring
    have hz_add_q : u / (1 + 2 * u) + (a - u) / (1 + 2 * u) = a / (1 + 2 * u) := by
      field_simp; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h12z]; field_simp
    · rw [h12z, hz_add_q]; field_simp; ring
    · rw [h12z]; field_simp; ring
    · simp only [tovADot, tovAaux, tovHDotPert, tovP]
      rw [h12z, hz_add_q]; field_simp; rw [hu]; ring

/-- **Theorem 4.1 (Riccati barriers `Y < 2 + 2a`, `B > 2 - (8/5)a`, vacuum barrier, and center
`O(r^2)` Taylor sign, TeX lines 451–467 & 488).** -/
theorem thm_4_1_riccati_barriers_and_center_taylor :
    (∀ (a h e : ℝ), 0 < a → 0 < h → h ≤ 1 → 0 ≤ e →
      tovF (a * h) a e (2 + 2 * a) - 2 * tovADot (a * h) a e =
        -25 * (1 - h) * a - e * (11 + (5 + 3 * h) / a) ∧
      tovF (a * h) a e (2 + 2 * a) - 2 * tovADot (a * h) a e ≤ 0 ∧
      (tovF (a * h) a e (2 + 2 * a) - 2 * tovADot (a * h) a e = 0 ↔ h = 1 ∧ e = 0)) ∧
    (∀ (a h e : ℝ), 0 < a → 0 < h → h ≤ 1 → 0 ≤ e → e ≤ 3 * h * a →
      let b : ℝ := 8 / 5
      tovBDot a h e (2 - b * a) + b * tovADot (a * h) a e =
        a * (1 / 5 + 10 * h) + (36 / 25 : ℝ) * a ^ 2 + (3 * h * a - e) * (1 / 5 + 2 / a) ∧
      a * (1 / 5 + 10 * h) + (36 / 25 : ℝ) * a ^ 2 ≤
        tovBDot a h e (2 - b * a) + b * tovADot (a * h) a e ∧
      0 < tovBDot a h e (2 - b * a) + b * tovADot (a * h) a e) ∧
    (∀ (a : ℝ), 0 < a →
      tovF a a 0 (-1 - (8 / 5 : ℝ) * a) + (8 / 5 : ℝ) * tovADot a a 0 =
        6 + (54 / 5 : ℝ) * a + (36 / 25 : ℝ) * a ^ 2 ∧
      0 < tovF a a 0 (-1 - (8 / 5 : ℝ) * a) + (8 / 5 : ℝ) * tovADot a a 0) ∧
    (∀ (pc rhoc rho2 : ℝ), 0 < pc → 0 < rhoc → rho2 ≤ 0 →
      0 < centerTaylorCoeff pc rhoc rho2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a h e ha hh0 hh1 he
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hid : tovF (a * h) a e (2 + 2 * a) - 2 * tovADot (a * h) a e =
        -25 * (1 - h) * a - e * (11 + (5 + 3 * h) / a) := by
      simp only [tovF, tovF0, tovK, tovADot, tovAaux]; field_simp; ring
    have hcoeff : 0 < 11 + (5 + 3 * h) / a := by positivity
    have ht1 : 0 ≤ 25 * (1 - h) * a := by nlinarith
    have ht2 : 0 ≤ e * (11 + (5 + 3 * h) / a) := mul_nonneg he (le_of_lt hcoeff)
    refine ⟨hid, by linarith, ?_⟩
    rw [hid]
    constructor
    · intro h0
      have h1 : 25 * (1 - h) * a = 0 := by linarith
      have h2 : e * (11 + (5 + 3 * h) / a) = 0 := by linarith
      have hh : h = 1 := by nlinarith
      have he0 : e = 0 := (mul_eq_zero.1 h2).resolve_right (ne_of_gt hcoeff)
      exact ⟨hh, he0⟩
    · rintro ⟨rfl, rfl⟩; ring
  · intro a h e ha hh0 _ _ hemax
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hid : tovBDot a h e (2 - (8 / 5 : ℝ) * a) + (8 / 5 : ℝ) * tovADot (a * h) a e =
        a * (1 / 5 + 10 * h) + (36 / 25 : ℝ) * a ^ 2 + (3 * h * a - e) * (1 / 5 + 2 / a) := by
      simp only [tovBDot, tovADot, tovAaux]; field_simp; ring
    have hrem : 0 ≤ (3 * h * a - e) * (1 / 5 + 2 / a) :=
      mul_nonneg (by linarith) (by positivity)
    have hbase : 0 < a * (1 / 5 + 10 * h) + (36 / 25 : ℝ) * a ^ 2 := by positivity
    exact ⟨hid, by linarith, by linarith⟩
  · intro a ha
    have hid : tovF a a 0 (-1 - (8 / 5 : ℝ) * a) + (8 / 5 : ℝ) * tovADot a a 0 =
        6 + (54 / 5 : ℝ) * a + (36 / 25 : ℝ) * a ^ 2 := by
      simp only [tovF, tovF0, tovK, tovADot, tovAaux]; ring
    exact ⟨hid, by rw [hid]; positivity⟩
  · intro pc rhoc rho2 hpc hrhoc hrho2
    simp only [centerTaylorCoeff]
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : 0 < 3 * Real.pi * pc ^ 2 := by positivity
    have h2 : 0 < 52 * Real.pi * pc * rhoc := by positivity
    have h3 : 0 < 17 * Real.pi * rhoc ^ 2 := by positivity
    have hnum : 0 < 4 * (3 * Real.pi * pc ^ 2 + 52 * Real.pi * pc * rhoc +
        17 * Real.pi * rhoc ^ 2 - 3 * rho2) := by linarith
    have hden : 0 < 35 * (3 * pc + rhoc) := by linarith
    exact div_pos hnum hden

/-- **Theorem 4.1 & Section 6.1 (Positive response identity `Ż = F_Y Z + S(C₁ d + C₂ H)`, exact
rational certificates `C₁ > 0`, `C₂ > 0` on the Buchdahl domain, and positivity of the integral
for `Z(R)`, TeX lines 469–486 & 613–615).** -/
theorem thm_4_1_positive_response_polynomials_and_positivity :
    (∀ (a h e B d d_dot H Z : ℝ),
      a ≠ 0 →
      let u := a * h
      let Y := B - 3 * h
      let S := 1 + 2 * u
      let k := tovK u a Y
      let l := (11 / 5 : ℝ) / a
      let F_u := -Y + 21 - 3 * e / a ^ 2
      let F_a := -Y - 9 + 8 * a + e * (2 * Y / a ^ 2 + 1 / a ^ 2 + 6 * u / a ^ 3)
      let F_e := k
      let F_Y := -2 * Y - (1 + u + a) + e * (1 - 2 / a)
      let dY := Z + S * k * d - S * l * H
      let dY_dot := F_u * (S ^ 2 * d) + F_a * (S * ((1 + a) * d + H)) +
        F_e * (S * (d_dot + (1 + 2 * e) * d)) + F_Y * dY
      let S_dot := 2 * tovUDot u e
      let k_dot := (-3 / a ^ 2) * tovUDot u e +
        (2 * Y / a ^ 2 + 1 / a ^ 2 + 6 * u / a ^ 3) * tovADot u a e +
        (1 - 2 / a) * tovF u a e Y
      let l_dot := (-(11 / 5 : ℝ) / a ^ 2) * tovADot u a e
      let Z_dot := dY_dot - (S_dot * k + S * k_dot) * d - S * k * d_dot +
        (S_dot * l + S * l_dot) * H + S * l * tovHDotPert a h e d H
      Z_dot - F_Y * Z = S * (tovC1 a h B * d + tovC2 a h e B * H)) ∧
    (∀ (a h B : ℝ), 0 < a → a < 4 → 0 < h → h ≤ 1 →
      2 - (8 / 5 : ℝ) * a ≤ B → B ≤ 2 + 2 * a + 3 * h →
      tovC1 a h (2 - (8 / 5 : ℝ) * a) =
        10 / a + 26 / 5 + (48 / 5 : ℝ) * h - 6 * h ^ 2 +
          (158 / 25 + (53 / 5 : ℝ) * h) * a + (76 / 25 : ℝ) * a ^ 2 ∧
      tovC1 a h (2 + 2 * a + 3 * h) =
        (10 + 12 * h + 18 * h ^ 2) / a + 98 / 5 + (333 / 5 : ℝ) * h - 3 * h ^ 2 +
          (244 / 5 + 10 * h) * a - 2 * a ^ 2 ∧
      (26 / 5 : ℝ) ≤ 26 / 5 + (48 / 5 : ℝ) * h - 6 * h ^ 2 ∧
      (204 / 5 : ℝ) < 244 / 5 + 10 * h - 2 * a ∧
      0 < tovC1 a h B) ∧
    ((4 * (48 / 5 : ℝ) * 11 - (-451 / 25 : ℝ) ^ 2 = 60599 / 625) ∧
     (4 * (48 / 5 : ℝ) * (22 / 5 : ℝ) - (-451 / 25 + 26 / 5 : ℝ) ^ 2 = 2559 / 625) ∧
     (4 * (48 / 5 : ℝ) * 26 - (-451 / 25 - 11 : ℝ) ^ 2 = 96924 / 625) ∧
     ∀ (a h e B : ℝ), 0 < a → a < 4 → 0 < h → h ≤ 1 → 0 ≤ e → e ≤ 3 * h * a →
       2 - (8 / 5 : ℝ) * a ≤ B →
       (1 / 10 : ℝ) < -1 + (22 / 5 : ℝ) / a + 2 * e / a ^ 2 ∧
       0 < tovC2 a h e B) ∧
    (∀ (R : ℝ) (f : ℝ → ℝ), 0 < R →
      ContinuousOn f (Set.Icc 0 R) →
      (∀ r ∈ Set.Ioc 0 R, 0 < f r) →
      0 < ∫ r in (0 : ℝ)..R, f r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a h e B d d_dot H Z ha
    simp only [tovK, tovUDot, tovADot, tovAaux, tovF, tovF0, tovHDotPert, tovP,
      tovC1, tovD1, tovC2]
    field_simp; ring
  · intro a h B ha0 ha4 hh0 hh1 hBlo hBup
    have ha_ne : a ≠ 0 := ne_of_gt ha0
    have hlo_eq : tovC1 a h (2 - (8 / 5 : ℝ) * a) =
        10 / a + 26 / 5 + (48 / 5 : ℝ) * h - 6 * h ^ 2 +
          (158 / 25 + (53 / 5 : ℝ) * h) * a + (76 / 25 : ℝ) * a ^ 2 := by
      simp only [tovC1, tovD1, tovP]; field_simp; ring
    have hup_eq : tovC1 a h (2 + 2 * a + 3 * h) =
        (10 + 12 * h + 18 * h ^ 2) / a + 98 / 5 + (333 / 5 : ℝ) * h - 3 * h ^ 2 +
          (244 / 5 + 10 * h) * a - 2 * a ^ 2 := by
      simp only [tovC1, tovD1, tovP]; field_simp; ring
    have hm_lo : (26 / 5 : ℝ) ≤ 26 / 5 + (48 / 5 : ℝ) * h - 6 * h ^ 2 := by nlinarith
    have hm_up : (204 / 5 : ℝ) < 244 / 5 + 10 * h - 2 * a := by linarith
    have hC1_lo_pos : 0 < tovC1 a h (2 - (8 / 5 : ℝ) * a) := by
      rw [hlo_eq]
      have h1 : 0 < 10 / a := by positivity
      have h2 : 0 < (158 / 25 + (53 / 5 : ℝ) * h) * a + (76 / 25 : ℝ) * a ^ 2 := by positivity
      linarith
    have hC1_up_pos : 0 < tovC1 a h (2 + 2 * a + 3 * h) := by
      rw [hup_eq]
      have h1 : 0 < (10 + 12 * h + 18 * h ^ 2) / a := by positivity
      have h2 : 0 < 98 / 5 + (333 / 5 : ℝ) * h - 3 * h ^ 2 := by nlinarith
      have h3 : (204 / 5 : ℝ) * a < (244 / 5 + 10 * h) * a - 2 * a ^ 2 := by nlinarith
      have h4 : 0 < (204 / 5 : ℝ) * a := by positivity
      linarith
    have hC1_pos : 0 < tovC1 a h B := by
      set Blo := 2 - (8 / 5 : ℝ) * a
      set Bup := 2 + 2 * a + 3 * h
      by_cases ha2 : a ≤ 2
      · have hdiff : tovC1 a h B - tovC1 a h Blo =
            (B - Blo) * ((2 / a - 1) * (B - Blo) +
              (4 / a + 23 / 5 + 4 * h + (11 / 5 : ℝ) * a)) := by
          simp only [tovC1, tovD1, tovP, Blo]; field_simp; ring
        have hlead : 0 ≤ 2 / a - 1 := by
          rw [sub_nonneg, le_div_iff₀ ha0]; linarith
        have hslope : 0 < 4 / a + 23 / 5 + 4 * h + (11 / 5 : ℝ) * a := by positivity
        have hge : 0 ≤ (B - Blo) * ((2 / a - 1) * (B - Blo) +
            (4 / a + 23 / 5 + 4 * h + (11 / 5 : ℝ) * a)) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      · push Not at ha2
        have hlen : 0 < Bup - Blo := by simp only [Bup, Blo]; linarith
        have h18 : 18 * a + 15 * h ≠ 0 := by linarith
        have hconv : tovC1 a h B =
            ((Bup - B) / (Bup - Blo)) * tovC1 a h Blo +
            ((B - Blo) / (Bup - Blo)) * tovC1 a h Bup +
            (1 - 2 / a) * (B - Blo) * (Bup - B) := by
          have hsub : Bup - Blo = (18 * a + 15 * h) / 5 := by simp only [Bup, Blo]; ring
          rw [hsub]
          simp only [tovC1, tovD1, tovP, Blo, Bup]; field_simp; ring
        have hcave : 0 < 1 - 2 / a := by
          rw [sub_pos, div_lt_iff₀ ha0]; linarith
        have hquad_nn : 0 ≤ (1 - 2 / a) * (B - Blo) * (Bup - B) := by
          have h1 : 0 ≤ (1 - 2 / a) * (B - Blo) := mul_nonneg (le_of_lt hcave) (by linarith)
          exact mul_nonneg h1 (by linarith)
        have hmin_pos : 0 < min (tovC1 a h Blo) (tovC1 a h Bup) := lt_min hC1_lo_pos hC1_up_pos
        have hcomb : min (tovC1 a h Blo) (tovC1 a h Bup) ≤
            ((Bup - B) / (Bup - Blo)) * tovC1 a h Blo +
            ((B - Blo) / (Bup - Blo)) * tovC1 a h Bup := by
          have hw1 : 0 ≤ (Bup - B) / (Bup - Blo) := div_nonneg (by linarith) (le_of_lt hlen)
          have hw2 : 0 ≤ (B - Blo) / (Bup - Blo) := div_nonneg (by linarith) (le_of_lt hlen)
          have hsum : (Bup - B) / (Bup - Blo) + (B - Blo) / (Bup - Blo) = 1 := by
            field_simp; ring
          have hm1 : ((Bup - B) / (Bup - Blo)) * min (tovC1 a h Blo) (tovC1 a h Bup) ≤
              ((Bup - B) / (Bup - Blo)) * tovC1 a h Blo :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hw1
          have hm2 : ((B - Blo) / (Bup - Blo)) * min (tovC1 a h Blo) (tovC1 a h Bup) ≤
              ((B - Blo) / (Bup - Blo)) * tovC1 a h Bup :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hw2
          calc
            min (tovC1 a h Blo) (tovC1 a h Bup)
                = ((Bup - B) / (Bup - Blo) + (B - Blo) / (Bup - Blo)) *
                    min (tovC1 a h Blo) (tovC1 a h Bup) := by rw [hsum, one_mul]
            _ = ((Bup - B) / (Bup - Blo)) * min (tovC1 a h Blo) (tovC1 a h Bup) +
                  ((B - Blo) / (Bup - Blo)) * min (tovC1 a h Blo) (tovC1 a h Bup) := by ring
            _ ≤ _ := add_le_add hm1 hm2
        linarith
    exact ⟨hlo_eq, hup_eq, hm_lo, hm_up, hC1_pos⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    intro a h e B ha0 ha4 hh0 hh1 he0 hemax hBlo
    have ha_ne : a ≠ 0 := ne_of_gt ha0
    have hslope : (1 / 10 : ℝ) < -1 + (22 / 5 : ℝ) / a + 2 * e / a ^ 2 := by
      have h1 : (11 / 10 : ℝ) < (22 / 5 : ℝ) / a := by
        rw [lt_div_iff₀ ha0]; linarith
      have h2 : 0 ≤ 2 * e / a ^ 2 := by positivity
      linarith
    have hC2_B : tovC2 a h e B = tovC2 a h e (2 - (8 / 5 : ℝ) * a) +
        (B - (2 - (8 / 5 : ℝ) * a)) * (-1 + (22 / 5 : ℝ) / a + 2 * e / a ^ 2) := by
      simp only [tovC2]; field_simp; ring
    have hC2_ge : tovC2 a h e (2 - (8 / 5 : ℝ) * a) ≤ tovC2 a h e B := by
      rw [hC2_B]
      have hnn : 0 ≤ (B - (2 - (8 / 5 : ℝ) * a)) * (-1 + (22 / 5 : ℝ) / a + 2 * e / a ^ 2) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hcorner : ∀ c1 cm1 c0 : ℝ, 0 < c1 → 0 < 4 * c1 * cm1 - c0 ^ 2 →
        0 < c1 * a + cm1 / a + c0 := by
      intro c1 cm1 c0 hc1 hdisc
      have hprod : 4 * c1 * a * (c1 * a + cm1 / a + c0) =
          (2 * c1 * a + c0) ^ 2 + (4 * c1 * cm1 - c0 ^ 2) := by
        field_simp; ring
      have hpos_prod : 0 < 4 * c1 * a * (c1 * a + cm1 / a + c0) := by
        rw [hprod]; nlinarith [sq_nonneg (2 * c1 * a + c0)]
      have h4ca : 0 < 4 * c1 * a := by positivity
      exact pos_of_mul_pos_right hpos_prod (le_of_lt h4ca)
    have h00 : 0 < (48 / 5 : ℝ) * a + 11 / a + (-451 / 25 : ℝ) :=
      hcorner (48 / 5) 11 (-451 / 25) (by norm_num) (by norm_num)
    have h10 : 0 < (48 / 5 : ℝ) * a + (22 / 5 : ℝ) / a + (-451 / 25 + 26 / 5 : ℝ) :=
      hcorner (48 / 5) (22 / 5) (-451 / 25 + 26 / 5) (by norm_num) (by norm_num)
    have h11 : 0 < (48 / 5 : ℝ) * a + 26 / a + (-451 / 25 - 11 : ℝ) :=
      hcorner (48 / 5) 26 (-451 / 25 - 11) (by norm_num) (by norm_num)
    have hC2_e0 : tovC2 a h 0 (2 - (8 / 5 : ℝ) * a) =
        (1 - h) * ((48 / 5 : ℝ) * a + 11 / a + (-451 / 25 : ℝ)) +
        h * ((48 / 5 : ℝ) * a + (22 / 5 : ℝ) / a + (-451 / 25 + 26 / 5 : ℝ)) := by
      simp only [tovC2]; field_simp; ring
    have hC2_emax : tovC2 a h (3 * h * a) (2 - (8 / 5 : ℝ) * a) =
        (1 - h) * ((48 / 5 : ℝ) * a + 11 / a + (-451 / 25 : ℝ)) +
        h * ((48 / 5 : ℝ) * a + 26 / a + (-451 / 25 - 11 : ℝ)) := by
      simp only [tovC2]; field_simp; ring
    have hpos_e0 : 0 < tovC2 a h 0 (2 - (8 / 5 : ℝ) * a) := by
      rw [hC2_e0]; nlinarith
    have hpos_emax : 0 < tovC2 a h (3 * h * a) (2 - (8 / 5 : ℝ) * a) := by
      rw [hC2_emax]; nlinarith
    have h3ha_pos : 0 < 3 * h * a := by positivity
    have h3ha_ne : 3 * h * a ≠ 0 := ne_of_gt h3ha_pos
    have hC2_lo_conv : tovC2 a h e (2 - (8 / 5 : ℝ) * a) =
        ((3 * h * a - e) / (3 * h * a)) * tovC2 a h 0 (2 - (8 / 5 : ℝ) * a) +
        (e / (3 * h * a)) * tovC2 a h (3 * h * a) (2 - (8 / 5 : ℝ) * a) := by
      simp only [tovC2]; field_simp; ring
    have hC2_lo_pos : 0 < tovC2 a h e (2 - (8 / 5 : ℝ) * a) := by
      rw [hC2_lo_conv]
      have hw1 : 0 ≤ (3 * h * a - e) / (3 * h * a) := div_nonneg (by linarith) (le_of_lt h3ha_pos)
      have hw2 : 0 ≤ e / (3 * h * a) := div_nonneg he0 (le_of_lt h3ha_pos)
      have hsum : (3 * h * a - e) / (3 * h * a) + e / (3 * h * a) = 1 := by field_simp; ring
      have hm : 0 < min (tovC2 a h 0 (2 - (8 / 5 : ℝ) * a))
          (tovC2 a h (3 * h * a) (2 - (8 / 5 : ℝ) * a)) := lt_min hpos_e0 hpos_emax
      nlinarith [min_le_left (tovC2 a h 0 (2 - (8 / 5 : ℝ) * a))
          (tovC2 a h (3 * h * a) (2 - (8 / 5 : ℝ) * a)),
        min_le_right (tovC2 a h 0 (2 - (8 / 5 : ℝ) * a))
          (tovC2 a h (3 * h * a) (2 - (8 / 5 : ℝ) * a))]
    exact ⟨hslope, lt_of_lt_of_le hC2_lo_pos hC2_ge⟩
  · intro R f hR hcont hpos
    exact intervalIntegral.integral_pos hR hcont (fun r hr => le_of_lt (hpos r hr))
      ⟨R, ⟨le_of_lt hR, le_refl R⟩, hpos R ⟨hR, le_refl R⟩⟩

/-- **Theorem 4.1, Corollary 4.2 & Section 6.1 (Hinderer exterior matching, exact derivative
`∂Λ/∂Y|_x < 0`, weak-field check, Kokkotas–Ruoff Sturm–Liouville identity, and sharp Maxwell
interface continuity `[Z] = 0` & truncation energy, TeX lines 443–448, 488–514, 617–619).** -/
theorem thm_4_1_cor_4_2_hinderer_derivative_and_maxwell_interfaces :
    (∀ (x : ℝ), 0 < x → x < 1 / 2 →
      hindererN x (hindererYg x) = 0 ∧
      hindererDelta x (hindererYg x) = 16 * x ^ 5 ∧
      0 < hindererDelta x (hindererYg x) ∧
      (∀ (Yd Y : ℝ), Yd < Y → Y < hindererYg x → hindererDelta x Yd = 0 →
        0 < hindererDelta x Y) ∧
      (∀ (Y : ℝ), hindererDelta x Y ≠ 0 →
        HasDerivAt (hindererLambda x)
          (-(256 / 15 : ℝ) * x ^ 5 * (1 - 2 * x) ^ 3 / (hindererDelta x Y) ^ 2) Y ∧
        -(256 / 15 : ℝ) * x ^ 5 * (1 - 2 * x) ^ 3 / (hindererDelta x Y) ^ 2 < 0)) ∧
    (HasDerivAt (fun Y => Real.log (newtonianK2 Y)) (-(5 / 6 : ℝ)) (-1) ∧
      (-(5 / 6 : ℝ)) * 3 + 5 * (-(1 / 3 : ℝ)) = -(25 / 6 : ℝ)) ∧
    (∀ (a h e d H dedp : ℝ),
      let lam_dot := e - a * h
      let nu_dot := a
      tovHDotPert a h e d H + (lam_dot + 2 * nu_dot - 2) * H = -tovP a h * d ∧
      dedp * (H - a * d) - (a - (1 + dedp) * a) * d = dedp * H) ∧
    (∀ (a u Y tau E_in E_out w_in w_out r_i W_in : ℝ),
      a ≠ 0 → 0 < w_in → 0 < w_out → 0 < r_i → 0 < a → E_out < E_in → W_in < 0 →
      let S := 1 + 2 * u
      let k := tovK u a Y
      let l := (11 / 5 : ℝ) / a
      let dq_jump := a * (E_out - E_in) * tau
      let d_jump := -(E_out - E_in) * tau
      let H_jump := dq_jump + a * d_jump
      let dY_jump := -S * k * (E_out - E_in) * tau
      let Z_jump := dY_jump - S * k * d_jump + S * l * H_jump
      H_jump = 0 ∧
      dY_jump = S * k * d_jump ∧
      Z_jump = 0 ∧
      (!![(1 : ℝ), r_i * (E_in - E_out) / (a * w_in);
          0, w_out / w_in]).det = w_out / w_in ∧
      0 < w_out / w_in ∧
      r_i * (E_in - E_out) * W_in / (a * w_in) < 0) ∧
    (∀ (X_in X_out alpha_i : ℝ), 0 < alpha_i → X_in * X_out ≤ 0 →
      let J_if := (X_out - X_in) / alpha_i
      X_in * J_if + X_in ^ 2 / alpha_i = X_in * X_out / alpha_i ∧
      X_in * J_if + X_in ^ 2 / alpha_i ≤ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx0 hx2
    have h12x : 0 < 1 - 2 * x := by linarith
    have h12x_ne : 1 - 2 * x ≠ 0 := ne_of_gt h12x
    have hN0 : hindererN x (hindererYg x) = 0 := by
      simp only [hindererN, hindererYg]; field_simp; ring
    have hD_Yg : hindererDelta x (hindererYg x) = 16 * x ^ 5 := by
      rw [hindererDelta, hN0, mul_zero, zero_mul, add_zero]
      simp only [hindererYg]
      field_simp; ring
    have hD_Yg_pos : 0 < hindererDelta x (hindererYg x) := by rw [hD_Yg]; positivity
    have hD_affine : ∀ Y : ℝ, hindererDelta x Y =
        hindererDelta x 0 + Y * (hindererDelta x 1 - hindererDelta x 0) := by
      intro Y; simp only [hindererDelta, hindererN]; ring
    refine ⟨hN0, hD_Yg, hD_Yg_pos, ?_, ?_⟩
    · intro Yd Y hYdY hYYg hDYd
      have hlen : 0 < hindererYg x - Yd := by linarith
      have hlen_ne : hindererYg x - Yd ≠ 0 := ne_of_gt hlen
      set c0 := hindererDelta x 0
      set c1 := hindererDelta x 1 - hindererDelta x 0
      have hlin : hindererDelta x Y =
          ((Y - Yd) / (hindererYg x - Yd)) * hindererDelta x (hindererYg x) := by
        have h1 : hindererDelta x Y = c0 + Y * c1 := hD_affine Y
        have h2 : 0 = c0 + Yd * c1 := hDYd ▸ hD_affine Yd
        have h3 : hindererDelta x (hindererYg x) = c0 + hindererYg x * c1 := hD_affine (hindererYg x)
        have hc0 : c0 = -(Yd * c1) := by linarith
        rw [h1, h3, hc0]; field_simp; ring
      rw [hlin]
      exact mul_pos (div_pos (by linarith) hlen) hD_Yg_pos
    · intro Y hDne
      have hdN : HasDerivAt (hindererN x) (-(1 - 2 * x)) Y := by
        have h1 : HasDerivAt (fun t : ℝ => 2 - 2 * x - (1 - 2 * x) * t)
            (-(1 - 2 * x)) Y := by
          have hmul : HasDerivAt (fun t : ℝ => (1 - 2 * x) * t) ((1 - 2 * x) * 1) Y :=
            (hasDerivAt_id' Y).const_mul (1 - 2 * x)
          simpa using hmul.const_sub (2 - 2 * x)
        exact h1
      set dDelta : ℝ := hindererDelta x 1 - hindererDelta x 0
      have hdDelta : HasDerivAt (hindererDelta x) dDelta Y := by
        have h1 : HasDerivAt (fun t : ℝ => hindererDelta x 0 + t * dDelta) dDelta Y := by
          have hmul : HasDerivAt (fun t : ℝ => t * dDelta) (1 * dDelta) Y :=
            (hasDerivAt_id' Y).mul_const dDelta
          simpa using hmul.const_add (hindererDelta x 0)
        have hfun : hindererDelta x = fun t => hindererDelta x 0 + t * dDelta :=
          funext hD_affine
        rw [hfun]; exact h1
      have hnum_deriv : HasDerivAt (fun t => (16 / 15 : ℝ) * (1 - 2 * x) ^ 2 * hindererN x t)
          ((16 / 15 : ℝ) * (1 - 2 * x) ^ 2 * (-(1 - 2 * x))) Y :=
        hdN.const_mul ((16 / 15 : ℝ) * (1 - 2 * x) ^ 2)
      have hquot : HasDerivAt (hindererLambda x)
          (((16 / 15 : ℝ) * (1 - 2 * x) ^ 2 * (-(1 - 2 * x)) * hindererDelta x Y -
            (16 / 15 : ℝ) * (1 - 2 * x) ^ 2 * hindererN x Y * dDelta) /
            (hindererDelta x Y) ^ 2) Y :=
        hnum_deriv.div hdDelta hDne
      have hnum_eq :
          (16 / 15 : ℝ) * (1 - 2 * x) ^ 2 * (-(1 - 2 * x)) * hindererDelta x Y -
            (16 / 15 : ℝ) * (1 - 2 * x) ^ 2 * hindererN x Y * dDelta =
          -(256 / 15 : ℝ) * x ^ 5 * (1 - 2 * x) ^ 3 := by
        simp only [dDelta, hindererDelta, hindererN]; ring
      rw [hnum_eq] at hquot
      refine ⟨hquot, ?_⟩
      have hnum_neg : -(256 / 15 : ℝ) * x ^ 5 * (1 - 2 * x) ^ 3 < 0 := by
        have hpos : 0 < (256 / 15 : ℝ) * x ^ 5 * (1 - 2 * x) ^ 3 := by positivity
        linarith
      exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_ne_zero hDne)
  · refine ⟨?_, by norm_num⟩
    have hd_num : HasDerivAt (fun Y : ℝ => 2 - Y) (-1 : ℝ) (-1) :=
      (hasDerivAt_id' (-1 : ℝ)).const_sub (2 : ℝ)
    have hd_den : HasDerivAt (fun Y : ℝ => 2 * (3 + Y)) (2 : ℝ) (-1) := by
      have h := ((hasDerivAt_id' (-1 : ℝ)).const_add (3 : ℝ)).const_mul (2 : ℝ)
      simpa using h
    have hd_k2 : HasDerivAt newtonianK2 (-(5 / 8 : ℝ)) (-1) := by
      have h := hd_num.div hd_den (by norm_num)
      have hfun : newtonianK2 = (fun Y : ℝ => 2 - Y) / (fun Y : ℝ => 2 * (3 + Y)) := rfl
      rw [hfun]
      convert h using 1; norm_num
    have hk2_val : newtonianK2 (-1) = 3 / 4 := by simp [newtonianK2]; norm_num
    have hlog := hd_k2.log (by rw [hk2_val]; norm_num)
    convert hlog using 1; rw [hk2_val]; norm_num
  · intro a h e d H dedp
    exact ⟨by simp only [tovHDotPert, tovP]; ring, by ring⟩
  · intro a u Y tau E_in E_out w_in w_out r_i W_in _ hwin hwout hri ha hE hW
    refine ⟨by ring, by ring, by ring, ?_, div_pos hwout hwin, ?_⟩
    · simp [Matrix.det_fin_two]
    · have hnum : r_i * (E_in - E_out) * W_in < 0 := by
        have hp : 0 < r_i * (E_in - E_out) := mul_pos hri (by linarith)
        nlinarith
      exact div_neg_of_neg_of_pos hnum (mul_pos ha hwin)
  · intro X_in X_out alpha_i halpha hprod
    have hne : alpha_i ≠ 0 := ne_of_gt halpha
    have hid : X_in * ((X_out - X_in) / alpha_i) + X_in ^ 2 / alpha_i =
        X_in * X_out / alpha_i := by field_simp; ring
    exact ⟨hid, by rw [hid]; exact div_nonpos_of_nonpos_of_nonneg hprod (le_of_lt halpha)⟩

end TidalSirenTOV
