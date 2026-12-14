-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TidalSirenTOV.Defs.Core

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Calibration, Binary Tidal Inversion, Obstructions, Multi-Messenger Splitting, and Minimax Rates

Unconditional pure-Mathlib proofs of Theorems 2.1(b)–(c), Corollary 2.2, Theorem 3.1(a)–(b),
Proposition 3.2(1)–(3), Theorems 5.2–5.3, Theorems 6.1–6.2, Remark 6.3, and Appendices A.2, B, C
of *Gravitational-Wave Tides Self-Calibrate Cosmic Expansion and Decode Neutron-Star Cores*
(public `v1.04`, Zenodo Concept DOI `10.5281/zenodo.25189426`).
-/

namespace TidalSirenTOV

open scoped Matrix

/-! ### Auxiliary Lemmas for Theorem 2.1 / Corollary 2.2 / Appendix C -/

private lemma taylorF2SymMassRatio_strictMonoOn :
    StrictMonoOn taylorF2SymMassRatio (Set.Ioc 0 1) := by
  intro q1 hq1 q2 hq2 hlt
  have h1p : 0 < 1 + q1 := by linarith [hq1.1]
  have h2p : 0 < 1 + q2 := by linarith [hq2.1]
  have hprod : q1 * q2 < 1 := by nlinarith [hq1.1, hq1.2, hq2.1, hq2.2]
  simp only [taylorF2SymMassRatio]
  rw [div_lt_div_iff₀ (pow_pos h1p 2) (pow_pos h2p 2)]
  nlinarith [hprod, hlt]

private lemma taylorF2OnePNCoeff_hasDerivAt {eta : ℝ} (heta : 0 < eta) :
    HasDerivAt taylorF2OnePNCoeff
      ((55 / 9 : ℝ) * eta ^ (-(2 / 5 : ℝ)) +
        (3715 / 756 + (55 / 9 : ℝ) * eta) * (-(2 / 5 : ℝ) * eta ^ (-(2 / 5 : ℝ) - 1))) eta := by
  unfold taylorF2OnePNCoeff
  have h1 : HasDerivAt (fun x : ℝ => 3715 / 756 + (55 / 9 : ℝ) * x) (55 / 9 : ℝ) eta := by
    simpa using (hasDerivAt_id eta).const_mul (55 / 9 : ℝ) |>.const_add (3715 / 756 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => x ^ (-(2 / 5 : ℝ)))
      (-(2 / 5 : ℝ) * eta ^ (-(2 / 5 : ℝ) - 1)) eta := by
    simpa using (hasDerivAt_id eta).rpow_const (Or.inl heta.ne') (p := -(2 / 5 : ℝ))
  exact h1.mul h2

private lemma taylorF2OnePNCoeff_strictAntiOn :
    StrictAntiOn taylorF2OnePNCoeff (Set.Ioc 0 (1 / 4)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (1 / 4)) ?_ ?_
  · intro x hx
    exact (taylorF2OnePNCoeff_hasDerivAt hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(taylorF2OnePNCoeff_hasDerivAt hx.1).deriv]
    have hpow : x ^ (-(2 / 5 : ℝ)) = x * x ^ (-(2 / 5 : ℝ) - 1) := by
      conv_lhs =>
        rw [show (-(2 / 5 : ℝ)) = 1 + (-(2 / 5 : ℝ) - 1) by ring,
          Real.rpow_add hx.1, Real.rpow_one]
    rw [hpow]
    have hpos : 0 < x ^ (-(2 / 5 : ℝ) - 1) := Real.rpow_pos_of_pos hx.1 _
    have hcoeff : (55 / 9 : ℝ) * x + (3715 / 756 + (55 / 9 : ℝ) * x) * -(2 / 5 : ℝ) < 0 := by
      linarith [hx.2]
    calc
      (55 / 9 : ℝ) * (x * x ^ (-(2 / 5 : ℝ) - 1)) +
          (3715 / 756 + (55 / 9 : ℝ) * x) * (-(2 / 5 : ℝ) * x ^ (-(2 / 5 : ℝ) - 1))
        = ((55 / 9 : ℝ) * x + (3715 / 756 + (55 / 9 : ℝ) * x) * -(2 / 5 : ℝ)) *
            x ^ (-(2 / 5 : ℝ) - 1) := by ring
      _ < 0 := mul_neg_of_neg_of_pos hcoeff hpos

/-! ### Auxiliary Lemmas for Theorem 3.1 -/

private lemma tidalRatioR_pos {q : ℝ} (hq : 0 < q) : 0 < tidalRatioR q := by
  unfold tidalRatioR
  positivity

private lemma log_tidalRatioR_exp_eq (u : ℝ) :
    Real.log (tidalRatioR (Real.exp u)) =
      4 * u + Real.log (Real.exp u + 12) - Real.log (1 + 12 * Real.exp u) := by
  have he : 0 < Real.exp u := Real.exp_pos u
  have h1 : 0 < Real.exp u + 12 := by linarith
  have h2 : 0 < 1 + 12 * Real.exp u := by linarith
  unfold tidalRatioR
  rw [Real.log_div (mul_pos (pow_pos he 4) h1).ne' h2.ne',
    Real.log_mul (pow_pos he 4).ne' h1.ne', Real.log_pow, Real.log_exp]
  ring

private lemma hasDerivAt_log_tidalRatioR_exp (t : ℝ) :
    HasDerivAt (fun u => Real.log (tidalRatioR (Real.exp u)))
      (4 + Real.exp t / (Real.exp t + 12) - 12 * Real.exp t / (1 + 12 * Real.exp t)) t := by
  have he : 0 < Real.exp t := Real.exp_pos t
  have h1 : Real.exp t + 12 ≠ 0 := by linarith
  have h2 : 1 + 12 * Real.exp t ≠ 0 := by linarith
  have hfun : (fun u => Real.log (tidalRatioR (Real.exp u))) =
      (fun u => 4 * u + Real.log (Real.exp u + 12) - Real.log (1 + 12 * Real.exp u)) :=
    funext log_tidalRatioR_exp_eq
  rw [hfun]
  have hd1 : HasDerivAt (fun u : ℝ => 4 * u) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
  have hd2 : HasDerivAt (fun u : ℝ => Real.log (Real.exp u + 12))
      (Real.exp t / (Real.exp t + 12)) t := by
    simpa using ((Real.hasDerivAt_exp t).add_const (12 : ℝ)).log h1
  have hd3 : HasDerivAt (fun u : ℝ => Real.log (1 + 12 * Real.exp u))
      (12 * Real.exp t / (1 + 12 * Real.exp t)) t := by
    have hinner : HasDerivAt (fun u : ℝ => 1 + 12 * Real.exp u) (12 * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).const_mul (12 : ℝ)).const_add (1 : ℝ)
    exact hinner.log h2
  exact (hd1.add hd2).sub hd3

private lemma hasDerivAt_second_log_tidalRatioR_exp (s : ℝ) :
    HasDerivAt (fun t => deriv (fun u => Real.log (tidalRatioR (Real.exp u))) t)
      (logRatioSecondDeriv (Real.exp s)) s := by
  have hfn : (fun t => deriv (fun u => Real.log (tidalRatioR (Real.exp u))) t) =
      (fun t => 4 + Real.exp t / (Real.exp t + 12) - 12 * Real.exp t / (1 + 12 * Real.exp t)) := by
    funext t
    exact (hasDerivAt_log_tidalRatioR_exp t).deriv
  rw [hfn]
  have he : 0 < Real.exp s := Real.exp_pos s
  have h1 : Real.exp s + 12 ≠ 0 := by linarith
  have h2 : 1 + 12 * Real.exp s ≠ 0 := by linarith
  have ha : HasDerivAt (fun t : ℝ => Real.exp t / (Real.exp t + 12))
      ((Real.exp s * (Real.exp s + 12) - Real.exp s * Real.exp s) / (Real.exp s + 12) ^ 2) s :=
    (Real.hasDerivAt_exp s).div ((Real.hasDerivAt_exp s).add_const (12 : ℝ)) h1
  have hb : HasDerivAt (fun t : ℝ => 12 * Real.exp t / (1 + 12 * Real.exp t))
      ((12 * Real.exp s * (1 + 12 * Real.exp s) - 12 * Real.exp s * (12 * Real.exp s)) /
        (1 + 12 * Real.exp s) ^ 2) s := by
    have hnum : HasDerivAt (fun t : ℝ => 12 * Real.exp t) (12 * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul (12 : ℝ)
    have hden : HasDerivAt (fun t : ℝ => 1 + 12 * Real.exp t) (12 * Real.exp s) s := by
      simpa using hnum.const_add (1 : ℝ)
    exact hnum.div hden h2
  have hcomb := (ha.const_add (4 : ℝ)).sub hb
  convert hcomb using 1
  unfold logRatioSecondDeriv
  field_simp [h1, h2]
  ring

private lemma logRatioSecondDeriv_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    logRatioSecondDeriv q < 0 := by
  unfold logRatioSecondDeriv
  have h1 : 0 < 1 + 12 * q := by linarith
  have h2 : 0 < q + 12 := by linarith
  have hlt : (1 + 12 * q) ^ 2 < (q + 12) ^ 2 := by nlinarith
  have hinv : 1 / (q + 12) ^ 2 < 1 / (1 + 12 * q) ^ 2 :=
    one_div_lt_one_div_of_lt (pow_pos h1 2) hlt
  nlinarith

private lemma fourCycle_ratio_ineq {x1 x2 y1 y2 : ℝ}
    (hy2 : 0 < y2) (hy : y2 < y1) (hyx : y1 < x2) (hx : x2 < x1) :
    tidalRatioR (y2 / x1) * tidalRatioR (y1 / x2) <
      tidalRatioR (y1 / x1) * tidalRatioR (y2 / x2) := by
  set g : ℝ → ℝ := fun u => Real.log (tidalRatioR (Real.exp u))
  have hg'_anti : StrictAntiOn (deriv g) (Set.Iio 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Iio 0) ?_ ?_
    · intro t _
      exact (hasDerivAt_second_log_tidalRatioR_exp t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Iio] at ht
      rw [(hasDerivAt_second_log_tidalRatioR_exp t).deriv]
      exact logRatioSecondDeriv_neg (Real.exp_pos t) (Real.exp_lt_one_iff.mpr ht)
  set δ : ℝ := Real.log (y1 / y2)
  have hδ : 0 < δ := Real.log_pos ((one_lt_div hy2).mpr hy)
  set φ : ℝ → ℝ := fun t => g (t + δ) - g t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (deriv g (t + δ) - deriv g t) t := by
    intro t
    have h1 : HasDerivAt (fun s => g (s + δ)) (deriv g (t + δ)) t := by
      have hg1 := hasDerivAt_log_tidalRatioR_exp (t + δ)
      rw [← hg1.deriv] at hg1
      have hc := hg1.comp t ((hasDerivAt_id t).add_const δ)
      simpa [Function.comp_def, g] using hc
    have h2 : HasDerivAt g (deriv g t) t := by
      have hg2 := hasDerivAt_log_tidalRatioR_exp t
      rw [← hg2.deriv] at hg2
      exact hg2
    exact h1.fun_sub h2
  have hφ_anti : StrictAntiOn φ (Set.Iio (-δ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Iio (-δ)) ?_ ?_
    · intro t _
      exact (hφ_deriv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Iio] at ht
      rw [(hφ_deriv t).deriv]
      have ht1 : t < t + δ := by linarith
      have ht2 : t + δ < 0 := by linarith [Set.mem_Iio.mp ht]
      have ht0 : t < 0 := lt_trans ht1 ht2
      have hlt := hg'_anti ht0 ht2 ht1
      linarith
  have hx1 : 0 < x1 := by linarith
  have hx2 : 0 < x2 := by linarith
  have hy1 : 0 < y1 := by linarith
  set a1 : ℝ := Real.log (y2 / x1)
  set a2 : ℝ := Real.log (y2 / x2)
  have ha12 : a1 < a2 := by
    apply Real.log_lt_log (div_pos hy2 hx1)
    exact div_lt_div_of_pos_left hy2 hx2 hx
  have ha2_shift : a2 + δ = Real.log (y1 / x2) := by
    dsimp [a2, δ]
    rw [← Real.log_mul (div_pos hy2 hx2).ne' (div_pos hy1 hy2).ne']
    congr 1
    field_simp [hy2.ne', hx2.ne']
  have ha1_shift : a1 + δ = Real.log (y1 / x1) := by
    dsimp [a1, δ]
    rw [← Real.log_mul (div_pos hy2 hx1).ne' (div_pos hy1 hy2).ne']
    congr 1
    field_simp [hy2.ne', hx1.ne']
  have ha2_mem : a2 ∈ Set.Iio (-δ) := by
    rw [Set.mem_Iio]
    have hneg : Real.log (y1 / x2) < 0 := Real.log_neg (div_pos hy1 hx2) ((div_lt_one hx2).mpr hyx)
    linarith [ha2_shift]
  have ha1_mem : a1 ∈ Set.Iio (-δ) := lt_trans ha12 ha2_mem
  have hφ_lt : φ a2 < φ a1 := hφ_anti ha1_mem ha2_mem ha12
  have hlog_lt :
      Real.log (tidalRatioR (y2 / x1)) + Real.log (tidalRatioR (y1 / x2)) <
        Real.log (tidalRatioR (y1 / x1)) + Real.log (tidalRatioR (y2 / x2)) := by
    have he1 : Real.exp a1 = y2 / x1 := Real.exp_log (div_pos hy2 hx1)
    have he2 : Real.exp a2 = y2 / x2 := Real.exp_log (div_pos hy2 hx2)
    have he3 : Real.exp (a1 + δ) = y1 / x1 := by
      rw [ha1_shift, Real.exp_log (div_pos hy1 hx1)]
    have he4 : Real.exp (a2 + δ) = y1 / x2 := by
      rw [ha2_shift, Real.exp_log (div_pos hy1 hx2)]
    dsimp [φ, g] at hφ_lt
    rw [he1, he2, he3, he4] at hφ_lt
    linarith
  have hpos1 : 0 < tidalRatioR (y2 / x1) := tidalRatioR_pos (div_pos hy2 hx1)
  have hpos2 : 0 < tidalRatioR (y1 / x2) := tidalRatioR_pos (div_pos hy1 hx2)
  have hpos3 : 0 < tidalRatioR (y1 / x1) := tidalRatioR_pos (div_pos hy1 hx1)
  have hpos4 : 0 < tidalRatioR (y2 / x2) := tidalRatioR_pos (div_pos hy2 hx2)
  rw [← Real.log_mul hpos1.ne' hpos2.ne', ← Real.log_mul hpos3.ne' hpos4.ne'] at hlog_lt
  exact (Real.log_lt_log_iff (mul_pos hpos1 hpos2) (mul_pos hpos3 hpos4)).mp hlog_lt

private lemma hasDerivAt_logRatioSecondDeriv_exp_zero :
    HasDerivAt (fun s => logRatioSecondDeriv (Real.exp s)) (264 / 2197 : ℝ) 0 := by
  have h1 : (Real.exp 0 + 12) ^ 2 ≠ 0 := by norm_num
  have h2 : (1 + 12 * Real.exp 0) ^ 2 ≠ 0 := by norm_num
  have hnum : HasDerivAt (fun s : ℝ => 12 * Real.exp s) (12 * Real.exp 0) 0 :=
    (Real.hasDerivAt_exp 0).const_mul (12 : ℝ)
  have hsq1 : HasDerivAt (fun s : ℝ => (Real.exp s + 12) ^ 2)
      (2 * (Real.exp 0 + 12) ^ 1 * Real.exp 0) 0 := by
    simpa using ((Real.hasDerivAt_exp 0).add_const (12 : ℝ)).fun_pow 2
  have hsq2 : HasDerivAt (fun s : ℝ => (1 + 12 * Real.exp s) ^ 2)
      (2 * (1 + 12 * Real.exp 0) ^ 1 * (12 * Real.exp 0)) 0 := by
    have hinner : HasDerivAt (fun s : ℝ => 1 + 12 * Real.exp s) (12 * Real.exp 0) 0 := by
      simpa using hnum.const_add (1 : ℝ)
    simpa using hinner.fun_pow 2
  have hinv1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hsq1 h1
  have hinv2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hsq2 h2
  have hprod := hnum.fun_mul (hinv1.fun_sub hinv2)
  unfold logRatioSecondDeriv
  convert hprod using 1
  norm_num

/-! ### Auxiliary Lemmas for Theorem 5.3 -/

private lemma abel_beta_integral_eq :
    ∫ z in (0 : ℝ)..1, (1 - z) ^ (-(1 / 2 : ℝ)) * z ^ (1 / 2 : ℝ) = Real.pi / 2 := by
  have hs : (0 : ℝ) < ((3 / 2 : ℂ)).re := by norm_num
  have ht : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  have h32 : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * Complex.Gamma (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)]
  have hsum : Complex.Gamma ((3 / 2 : ℂ) + (1 / 2 : ℂ)) = 1 := by
    rw [show (3 / 2 : ℂ) + (1 / 2 : ℂ) = (1 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 : ℂ) one_ne_zero, Complex.Gamma_one, one_mul]
  have hbeta_val : Complex.betaIntegral (3 / 2 : ℂ) (1 / 2 : ℂ) = ↑(Real.pi / 2) := by
    rw [h32, hsum, one_mul, Complex.Gamma_one_half_eq] at hbeta
    rw [← hbeta]
    have hsq : (↑Real.pi : ℂ) ^ (1 / 2 : ℂ) * (↑Real.pi : ℂ) ^ (1 / 2 : ℂ) = ↑Real.pi := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      norm_num
    calc
      (1 / 2 : ℂ) * (↑Real.pi : ℂ) ^ (1 / 2 : ℂ) * (↑Real.pi : ℂ) ^ (1 / 2 : ℂ)
        = (1 / 2 : ℂ) * ((↑Real.pi : ℂ) ^ (1 / 2 : ℂ) * (↑Real.pi : ℂ) ^ (1 / 2 : ℂ)) := by ring
      _ = (1 / 2 : ℂ) * ↑Real.pi := by rw [hsq]
      _ = ↑(Real.pi / 2) := by push_cast; ring
  have hcast :
      (↑(∫ z in (0 : ℝ)..1, (1 - z) ^ (-(1 / 2 : ℝ)) * z ^ (1 / 2 : ℝ)) : ℂ) =
        Complex.betaIntegral (3 / 2 : ℂ) (1 / 2 : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    refine intervalIntegral.integral_congr fun z hzu => ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at hzu
    have hz0 : 0 ≤ z := hzu.1
    have hz1 : 0 ≤ 1 - z := by linarith [hzu.2]
    push_cast
    rw [mul_comm, show (3 / 2 : ℂ) - 1 = ↑(1 / 2 : ℝ) by push_cast; ring,
      show (1 / 2 : ℂ) - 1 = ↑(-(1 / 2 : ℝ)) by push_cast; ring,
      show (1 : ℂ) - (z : ℂ) = ↑(1 - z) by push_cast; ring,
      Complex.ofReal_cpow hz0, Complex.ofReal_cpow hz1]
  exact Complex.ofReal_injective (hcast.trans hbeta_val)

private lemma intervalIntegral_pos_of_continuousOn_nonneg_exists_pos
    {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hnonneg : ∀ y ∈ Set.Icc a b, 0 ≤ f y)
    (hpos : ∃ y0 ∈ Set.Icc a b, 0 < f y0) :
    0 < ∫ y in a..b, f y := by
  have hint : IntervalIntegrable f MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab.le
  have hae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.uIoc a b)] f := by
    rw [Filter.EventuallyLE, Set.uIoc_of_le hab.le,
      MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with y hy
    exact hnonneg y ⟨hy.1.le, hy.2⟩
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hae hint]
  refine ⟨hab, ?_⟩
  rcases hpos with ⟨y0, hy0, hfy0⟩
  have hca : ContinuousWithinAt f (Set.Icc a b) y0 := hcont y0 hy0
  have hnbhd : {y : ℝ | 0 < f y} ∈ nhdsWithin y0 (Set.Icc a b) :=
    hca (isOpen_Ioi.mem_nhds hfy0)
  rw [Metric.mem_nhdsWithin_iff] at hnbhd
  rcases hnbhd with ⟨δ, hδ, hsub⟩
  set l := max a (y0 - δ)
  set r := min b (y0 + δ)
  have hlr : l < r := by
    simp only [l, r, max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [hy0.1, hy0.2, hδ]⟩, ⟨by linarith [hy0.1, hy0.2, hδ], by linarith [hδ]⟩⟩
  have hIoo_sub : Set.Ioo l r ⊆ Function.support f ∩ Set.Ioc a b := by
    intro y hy
    have hya : a < y := lt_of_le_of_lt (le_max_left _ _) hy.1
    have hyb : y < b := lt_of_lt_of_le hy.2 (min_le_left _ _)
    have hdist : dist y y0 < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_right a (y0 - δ), hy.1]
      · linarith [min_le_right b (y0 + δ), hy.2]
    have hfy : 0 < f y := hsub ⟨hdist, ⟨hya.le, hyb.le⟩⟩
    exact ⟨Function.mem_support.mpr hfy.ne', ⟨hya, hyb.le⟩⟩
  exact ((MeasureTheory.Measure.measure_Ioo_pos _).mpr hlr).trans_le
    (MeasureTheory.measure_mono hIoo_sub)

/-! ### Main Lane B Theorems (T06–T10) -/

public section

/-- **Section 2.1, Theorem 2.1(b)–(c), Corollary 2.2 & Appendix C (Exact Doppler cancellation,
bipartite incidence-graph connected-component shift uniqueness, single-detector antenna
projection `C = 4/25`, and TaylorF2 1PN monotonicity, TeX lines 267–331, 903–921).** -/
theorem thm_2_1_cor_2_2_doppler_invariance_and_single_detector :
    -- (1) Exact Doppler cancellation R = L e^{-2X} = e^{-2u} J(a) / √μ & D(a) recovery
    (∀ (D : ℝ → ℝ) (u a V mu : ℝ), 0 < mu → 0 < D a →
      let X := u + a + V
      let L := D a * Real.exp (2 * V) / Real.sqrt mu
      let R := dopplerInvariantR L X
      let U := u + a
      R = Real.exp (-2 * u) * angularDiameterJ D a / Real.sqrt mu ∧
      R ^ (-2 : ℤ) = Real.exp (4 * U) * (D a) ^ (-2 : ℤ) * mu ∧
      Real.exp (2 * U) / Real.sqrt (Real.exp (4 * U) * (D a) ^ (-2 : ℤ)) = D a) ∧
    -- (2) Bipartite incidence-graph connected-component shift uniqueness touching a = 0 (Thm 2.1(c))
    (∀ {W : Type} (E : ℝ → W → Prop) (D1 D2 : ℝ → ℝ) (g1 g2 : W → ℝ),
      Function.Injective D2 →
      (∀ a w, E a w → D1 a = D2 (a + (g1 w - g2 w))) →
      let adjW : W → W → Prop := fun w1 w2 => ∃ a, E a w1 ∧ E a w2
      (∀ w1 w2, Relation.ReflTransGen adjW w1 w2 → g1 w1 - g2 w1 = g1 w2 - g2 w2) ∧
      (∀ w0, E 0 w0 → D1 0 = 0 → D2 0 = 0 →
        ∀ a w, E a w → Relation.ReflTransGen adjW w0 w → g1 w = g2 w ∧ D1 a = D2 a)) ∧
    -- (3) Exact isotropic right-angle single-detector antenna projection constant C = 4/25 (App C.1)
    (((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, ((1 + t ^ 2) / 2) ^ 2 = 7 / 15) ∧
     ((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, t ^ 2 = 1 / 3) ∧
     ((1 / 5 : ℝ) * ((7 / 15 : ℝ) + (1 / 3 : ℝ)) = 4 / 25)) ∧
    -- (4) TaylorF2 strict monotonicity of η(q) on (0, 1] and 1PN coefficient on (0, 1/4] (App C.2)
    (StrictMonoOn taylorF2SymMassRatio (Set.Ioc 0 1) ∧
     StrictAntiOn taylorF2OnePNCoeff (Set.Ioc 0 (1 / 4))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (1): Exact Doppler cancellation & D(a) recovery
    intro D u a V mu hmu hDa
    dsimp only
    have hR : dopplerInvariantR (D a * Real.exp (2 * V) / Real.sqrt mu) (u + a + V) =
        Real.exp (-2 * u) * angularDiameterJ D a / Real.sqrt mu := by
      unfold dopplerInvariantR angularDiameterJ
      rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add,
        show 2 * V + -2 * (u + a + V) = -2 * u + -2 * a by ring, Real.exp_add]
      ring
    refine ⟨hR, ?_, ?_⟩
    · rw [hR]
      unfold angularDiameterJ
      have hsq : Real.sqrt mu ^ 2 = mu := Real.sq_sqrt hmu.le
      have hz1 : ∀ x : ℝ, x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := fun x => by
        rw [zpow_neg]
        norm_cast
      rw [hz1, hz1, div_pow, mul_pow, mul_pow, hsq, inv_div,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have hDa0 : D a ≠ 0 := hDa.ne'
      have hexp : Real.exp (4 * (u + a)) =
          (Real.exp (2 * (-2 * u)) * Real.exp (2 * (-2 * a)))⁻¹ := by
        rw [← Real.exp_add, ← Real.exp_neg]
        congr 1
        ring
      rw [hexp]
      field_simp [hDa0]
      norm_num
    · have h4U : Real.exp (4 * (u + a)) = (Real.exp (2 * (u + a))) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hDa_sq : (D a) ^ (-2 : ℤ) = ((D a)⁻¹) ^ 2 := by
        rw [zpow_neg, inv_pow]
        norm_cast
      rw [h4U, hDa_sq, ← mul_pow,
        Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hDa.le))]
      have hexp0 : Real.exp (2 * (u + a)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp0, hDa.ne']
  · -- Part (2): Bipartite incidence-graph connected-component shift uniqueness
    intro W E D1 D2 g1 g2 hD2inj hrep
    dsimp only
    have hconst : ∀ w1 w2,
        Relation.ReflTransGen (fun w1 w2 => ∃ a, E a w1 ∧ E a w2) w1 w2 →
        g1 w1 - g2 w1 = g1 w2 - g2 w2 := by
      intro w1 w2 hrel
      induction hrel with
      | refl => rfl
      | tail _ hstep ih =>
        rcases hstep with ⟨a, ha1, ha2⟩
        have heq : D2 (a + (g1 _ - g2 _)) = D2 (a + (g1 _ - g2 _)) :=
          (hrep a _ ha1).symm.trans (hrep a _ ha2)
        have hlin : g1 _ - g2 _ = g1 _ - g2 _ := add_left_cancel (hD2inj heq)
        exact ih.trans hlin
    refine ⟨hconst, ?_⟩
    intro w0 hw0 hD10 hD20 a w haw hpath
    have h0eq : D2 (0 + (g1 w0 - g2 w0)) = D2 0 := by
      rw [← hrep 0 w0 hw0, hD10, hD20]
    have hg0 : g1 w0 - g2 w0 = 0 := by
      have := hD2inj h0eq
      linarith
    have hgw : g1 w - g2 w = 0 := (hconst w0 w hpath).symm.trans hg0
    refine ⟨sub_eq_zero.mp hgw, ?_⟩
    rw [hrep a w haw, hgw, add_zero]
  · -- Part (3): Isotropic single-detector antenna projection constant C = 4/25
    refine ⟨?_, ?_, by norm_num⟩
    · have hexpand : (fun t : ℝ => ((1 + t ^ 2) / 2) ^ 2) =
          (fun t : ℝ => (1 / 4 : ℝ) * (1 + 2 * t ^ 2 + t ^ 4)) := by
        funext t
        ring
      rw [hexpand, intervalIntegral.integral_const_mul]
      have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (-1) 1 :=
        continuous_const.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2) MeasureTheory.volume (-1) 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      have hint3 : IntervalIntegrable (fun t : ℝ => t ^ 4) MeasureTheory.volume (-1) 1 :=
        (continuous_pow 4).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
        intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul]
      norm_num [integral_pow]
    · norm_num [integral_pow]
  · -- Part (4): TaylorF2 strict monotonicity
    exact ⟨taylorF2SymMassRatio_strictMonoOn, taylorF2OnePNCoeff_strictAntiOn⟩

/-- **Theorem 3.1(a)–(b) (Triangle vs. four-cycle binary tidal inversion: exact determinants,
equal-mass limit spectrum `(1, 1/2, 1/2)` with `κ = 2`, strict second log-derivative concavity,
strict four-cycle positivity, and cubic `O(h^3)` vanishing coefficient `264/2197`, TeX L340–354).** -/
theorem thm_3_1_triangle_and_four_cycle_conditioning :
    -- (1) Positivity of A(q), B(q) on (0, 1] and equal-mass values A(1) = B(1) = 1/2
    ((∀ q : ℝ, 0 < q → 0 < tidalWeightA q ∧ 0 < tidalWeightB q) ∧
      tidalWeightA 1 = 1 / 2 ∧ tidalWeightB 1 = 1 / 2) ∧
    -- (2) Part (a): Triangle determinant & equal-mass limit Gram spectrum (1, 1/4, 1/4) -> κ = 2
    (∀ x y z : ℝ, 0 < z → z < y → y < x →
      (triangleMatrix x y z).det =
        -(tidalWeightA (y / x) * tidalWeightB (z / x) * tidalWeightA (z / y) +
          tidalWeightB (y / x) * tidalWeightA (z / x) * tidalWeightB (z / y)) ∧
      (triangleMatrix x y z).det < 0) ∧
    (let G := triangleLimitMatrixᵀ * triangleLimitMatrix;
      G *ᵥ (![1, 1, 1] : Fin 3 → ℝ) = (1 : ℝ) • (![1, 1, 1] : Fin 3 → ℝ) ∧
      G *ᵥ (![1, -1, 0] : Fin 3 → ℝ) = (1 / 4 : ℝ) • (![1, -1, 0] : Fin 3 → ℝ) ∧
      G *ᵥ (![1, 0, -1] : Fin 3 → ℝ) = (1 / 4 : ℝ) • (![1, 0, -1] : Fin 3 → ℝ) ∧
      Real.sqrt 1 / Real.sqrt (1 / 4 : ℝ) = 2) ∧
    -- (3) Part (b): Second log-derivative of r(e^s) strictly negative on (-∞, 0), four-cycle
    --     determinant strictly positive, and linear vanishing slope 264/2197 at s = 0
    (∀ s : ℝ,
      HasDerivAt (fun t => deriv (fun u => Real.log (tidalRatioR (Real.exp u))) t)
        (logRatioSecondDeriv (Real.exp s)) s ∧
      (s < 0 → logRatioSecondDeriv (Real.exp s) < 0)) ∧
    (∀ x1 x2 y1 y2 : ℝ, 0 < y2 → y2 < y1 → y1 < x2 → x2 < x1 →
      tidalRatioR (y2 / x1) * tidalRatioR (y1 / x2) <
        tidalRatioR (y1 / x1) * tidalRatioR (y2 / x2) ∧
      (fourCycleMatrix x1 x2 y1 y2).det =
        tidalWeightA (y1 / x1) * tidalWeightA (y2 / x1) *
          tidalWeightA (y1 / x2) * tidalWeightA (y2 / x2) *
          (tidalRatioR (y1 / x1) * tidalRatioR (y2 / x2) -
            tidalRatioR (y2 / x1) * tidalRatioR (y1 / x2)) ∧
      0 < (fourCycleMatrix x1 x2 y1 y2).det) ∧
    HasDerivAt (fun s => logRatioSecondDeriv (Real.exp s)) (264 / 2197 : ℝ) 0 := by
  have hABpos : ∀ q : ℝ, 0 < q → 0 < tidalWeightA q ∧ 0 < tidalWeightB q := by
    intro q hq
    unfold tidalWeightA tidalWeightB
    exact ⟨by positivity, by positivity⟩
  refine ⟨⟨hABpos, by unfold tidalWeightA; norm_num, by unfold tidalWeightB; norm_num⟩,
    ?_, ?_, ?_, ?_, hasDerivAt_logRatioSecondDeriv_exp_zero⟩
  · -- Triangle determinant & strict negativity
    intro x y z hz hzy hyx
    have hdet : (triangleMatrix x y z).det =
        -(tidalWeightA (y / x) * tidalWeightB (z / x) * tidalWeightA (z / y) +
          tidalWeightB (y / x) * tidalWeightA (z / x) * tidalWeightB (z / y)) := by
      simp [triangleMatrix, Matrix.det_fin_three]
      ring
    refine ⟨hdet, ?_⟩
    rw [hdet]
    have hx : 0 < x := by linarith
    have hy : 0 < y := by linarith
    have h1 := hABpos (y / x) (div_pos hy hx)
    have h2 := hABpos (z / x) (div_pos hz hx)
    have h3 := hABpos (z / y) (div_pos hz hy)
    have hp1 : 0 < tidalWeightA (y / x) * tidalWeightB (z / x) * tidalWeightA (z / y) := by
      have := h1.1; have := h2.2; have := h3.1; positivity
    have hp2 : 0 < tidalWeightB (y / x) * tidalWeightA (z / x) * tidalWeightB (z / y) := by
      have := h1.2; have := h2.1; have := h3.2; positivity
    linarith
  · -- Equal-mass limit Gram matrix spectrum & κ = 2
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        simp [triangleLimitMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    · ext i
      fin_cases i <;>
        simp [triangleLimitMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    · ext i
      fin_cases i <;>
        simp [triangleLimitMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    · rw [Real.sqrt_one, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
  · -- Second log-derivative & negativity for s < 0
    intro s
    exact ⟨hasDerivAt_second_log_tidalRatioR_exp s, fun hs =>
      logRatioSecondDeriv_neg (Real.exp_pos s) (Real.exp_lt_one_iff.mpr hs)⟩
  · -- Four-cycle ratio inequality, exact determinant, and positivity
    intro x1 x2 y1 y2 hy2 hy hyx hx
    have hineq := fourCycle_ratio_ineq hy2 hy hyx hx
    have hx1 : 0 < x1 := by linarith
    have hx2 : 0 < x2 := by linarith
    have hy1 : 0 < y1 := by linarith
    have hA11 := (hABpos (y1 / x1) (div_pos hy1 hx1)).1
    have hA12 := (hABpos (y2 / x1) (div_pos hy2 hx1)).1
    have hA21 := (hABpos (y1 / x2) (div_pos hy1 hx2)).1
    have hA22 := (hABpos (y2 / x2) (div_pos hy2 hx2)).1
    have hB_eq : ∀ q : ℝ, 0 < q → tidalWeightB q = tidalWeightA q * tidalRatioR q := by
      intro q hq
      unfold tidalWeightA tidalWeightB tidalRatioR
      have h1 : 1 + 12 * q ≠ 0 := by linarith
      have h2 : (1 + q) ^ 5 ≠ 0 := pow_ne_zero 5 (by linarith)
      field_simp [h1, h2]
    have hdet : (fourCycleMatrix x1 x2 y1 y2).det =
        tidalWeightA (y1 / x1) * tidalWeightA (y2 / x1) *
          tidalWeightA (y1 / x2) * tidalWeightA (y2 / x2) *
          (tidalRatioR (y1 / x1) * tidalRatioR (y2 / x2) -
            tidalRatioR (y2 / x1) * tidalRatioR (y1 / x2)) := by
      have hraw : (fourCycleMatrix x1 x2 y1 y2).det =
          tidalWeightA (y2 / x1) * tidalWeightB (y1 / x1) *
            tidalWeightA (y1 / x2) * tidalWeightB (y2 / x2) -
          tidalWeightA (y1 / x1) * tidalWeightB (y2 / x1) *
            tidalWeightA (y2 / x2) * tidalWeightB (y1 / x2) := by
        unfold fourCycleMatrix
        rw [Matrix.det_succ_column_zero]
        simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
          Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two, Fin.succAbove]
        norm_num
        ring
      rw [hraw,
        hB_eq (y1 / x1) (div_pos hy1 hx1), hB_eq (y2 / x1) (div_pos hy2 hx1),
        hB_eq (y1 / x2) (div_pos hy1 hx2), hB_eq (y2 / x2) (div_pos hy2 hx2)]
      ring
    refine ⟨hineq, hdet, ?_⟩
    rw [hdet]
    have hprodA : 0 < tidalWeightA (y1 / x1) * tidalWeightA (y2 / x1) *
        tidalWeightA (y1 / x2) * tidalWeightA (y2 / x2) := by positivity
    exact mul_pos hprodA (sub_pos.mpr hineq)

/-- **Proposition 3.2(1)–(3) & Theorem 5.2 (Exact flux-cutoff mixture non-identification,
coherent velocity-evolution absorption & admissibility derivative, homogeneous GR scale symmetry,
TOV rescaling preserving `dp/dε`, and flat-FLRW Hubble shift `H_δ = e^{2δ} H`, TeX L358–365,
530–548).** -/
theorem prop_3_2_thm_5_2_obstructions_and_scale_ambiguity :
    -- (1) Hard flux-cutoff mixture construction (Prop 3.2(1))
    (∀ b m d f : ℝ, 0 < b → b < m → 0 < d → d < m → 0 < f → f < d → f < b →
      let p := (d - f) / (m - f)
      0 < p ∧ p < 1 ∧ p * m + (1 - p) * f = d ∧ p * (m / d) + (1 - p) * (f / d) = 1) ∧
    -- (2) Coherent velocity-evolution absorption and exact admissibility derivative (Prop 3.2(2))
    (∀ (u a V mu : ℝ) (D f : ℝ → ℝ),
      let V' := V + a - f a
      let Dnew_fa := D a * Real.exp (2 * (f a - a))
      u + f a + V' = u + a + V ∧
      Dnew_fa * Real.exp (2 * V') / Real.sqrt mu = D a * Real.exp (2 * V) / Real.sqrt mu) ∧
    (∀ (D f : ℝ → ℝ) (a D' f' : ℝ),
      HasDerivAt D D' a → HasDerivAt f f' a →
      HasDerivAt (fun x => Real.exp (-f x) * (D x * Real.exp (2 * (f x - x))))
        (Real.exp (f a - 2 * a) * (D' + (f' - 2) * D a)) a ∧
      (0 < D' + (f' - 2) * D a → 0 < Real.exp (f a - 2 * a) * (D' + (f' - 2) * D a))) ∧
    -- (3) Homogeneous GR scale symmetry, TOV causal rescaling, and flat-FLRW Hubble shift (Prop 3.2(3), Thm 5.2)
    (∀ (u a V _mu delta q : ℝ) (_D Lam : ℝ → ℝ),
      let a' := a + delta
      let u' := u - delta
      let Lam' : ℝ → ℝ := fun m => Lam (Real.exp delta * m)
      u' + a' + V = u + a + V ∧
      Lam' (Real.exp u') = Lam (Real.exp u) ∧
      Lam' (q * Real.exp u') = Lam (q * Real.exp u) ∧
      tidalTilde q (Lam' (Real.exp u')) (Lam' (q * Real.exp u')) =
        tidalTilde q (Lam (Real.exp u)) (Lam (q * Real.exp u))) ∧
    (∀ (p : ℝ → ℝ) (k eps p' : ℝ), k ≠ 0 →
      HasDerivAt p p' (k ^ 2 * eps) →
      HasDerivAt (fun x => k ^ (-2 : ℤ) * p (k ^ 2 * x)) p' eps) ∧
    (∀ (D : ℝ → ℝ) (c_light a delta D' : ℝ), 0 < c_light →
      HasDerivAt D D' a →
      let D_delta : ℝ → ℝ := fun b => D (b - delta)
      let comov_orig : ℝ → ℝ := fun z => D (Real.log (1 + z)) / (1 + z)
      let comov_shift : ℝ → ℝ := fun z => D_delta (Real.log (1 + z)) / (1 + z)
      let z_a := Real.exp a - 1
      let z_b := Real.exp (a + delta) - 1
      let d_orig := (D' - D a) * Real.exp (-2 * a)
      let d_shift := (D' - D a) * Real.exp (-2 * (a + delta))
      HasDerivAt comov_orig d_orig z_a ∧
      HasDerivAt comov_shift d_shift z_b ∧
      (d_orig ≠ 0 → c_light / d_shift = Real.exp (2 * delta) * (c_light / d_orig))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Hard flux-cutoff mixture
    intro b m d f _ _ hd hdm _ hfd _
    dsimp only
    have hmf : 0 < m - f := by linarith
    refine ⟨div_pos (by linarith) hmf, (div_lt_one hmf).mpr (by linarith), ?_, ?_⟩
    · field_simp [hmf.ne']
      ring
    · field_simp [hmf.ne', hd.ne']
      ring
  · -- (2a) Coherent velocity-evolution absorption
    intro u a V mu D f
    dsimp only
    refine ⟨by ring, ?_⟩
    rw [mul_assoc (D a), ← Real.exp_add]
    congr 3
    ring
  · -- (2b) Admissibility derivative
    intro D f a D' f' hD hf
    have hfun : (fun x => Real.exp (-f x) * (D x * Real.exp (2 * (f x - x)))) =
        (fun x => D x * Real.exp (f x - 2 * x)) := by
      funext x
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hfun]
    have hexp : HasDerivAt (fun x => Real.exp (f x - 2 * x))
        (Real.exp (f a - 2 * a) * (f' - 2)) a := by
      have hlin : HasDerivAt (fun x => f x - 2 * x) (f' - 2) a := by
        simpa using hf.fun_sub ((hasDerivAt_id a).const_mul (2 : ℝ))
      exact hlin.exp
    have hprod := hD.mul hexp
    refine ⟨?_, fun hpos => mul_pos (Real.exp_pos _) hpos⟩
    convert hprod using 1
    ring
  · -- (3a) Homogeneous GR scale invariance
    intro u a V mu delta q D Lam
    dsimp only
    have he1 : Real.exp delta * Real.exp (u - delta) = Real.exp u := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he2 : Real.exp delta * (q * Real.exp (u - delta)) = q * Real.exp u := by
      rw [mul_left_comm, he1]
    refine ⟨by ring, by rw [he1], by rw [he2], by rw [he1, he2]⟩
  · -- (3b) Causal TOV rescaling preserves dp/dε
    intro p k eps p' hk hp
    have hinner : HasDerivAt (fun x : ℝ => k ^ 2 * x) (k ^ 2) eps := by
      simpa using (hasDerivAt_id eps).const_mul (k ^ 2)
    have hcomp := (hp.comp eps hinner).const_mul (k ^ (-2 : ℤ))
    have hcomp' : HasDerivAt (fun x => k ^ (-2 : ℤ) * p (k ^ 2 * x))
        (k ^ (-2 : ℤ) * (p' * k ^ 2)) eps := by
      simpa [Function.comp_def] using hcomp
    convert hcomp' using 1
    rw [zpow_neg, zpow_two]
    field_simp [hk]
  · -- (3c) Flat-FLRW Hubble shift H_δ(e^b - 1) = e^{2δ} H(e^a - 1)
    intro D c_light a delta D' _ hD
    dsimp only
    have h1a : 1 + (Real.exp a - 1) = Real.exp a := by ring
    have h1b : 1 + (Real.exp (a + delta) - 1) = Real.exp (a + delta) := by ring
    have hea : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
    have heb : Real.exp (a + delta) ≠ 0 := (Real.exp_pos (a + delta)).ne'
    have horig : HasDerivAt (fun z => D (Real.log (1 + z)) / (1 + z))
        ((D' - D a) * Real.exp (-2 * a)) (Real.exp a - 1) := by
      have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 (Real.exp a - 1) := by
        simpa using (hasDerivAt_id (Real.exp a - 1)).const_add (1 : ℝ)
      have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / Real.exp a) (Real.exp a - 1) := by
        simpa [h1a] using hlin.log (by rw [h1a]; exact hea)
      have hDcomp : HasDerivAt (fun z : ℝ => D (Real.log (1 + z)))
          (D' * (1 / Real.exp a)) (Real.exp a - 1) := by
        have hD' : HasDerivAt D D' (Real.log (1 + (Real.exp a - 1))) := by
          simpa [h1a, Real.log_exp] using hD
        exact hD'.comp (Real.exp a - 1) hlog
      have hdiv := hDcomp.div hlin (by rw [h1a]; exact hea)
      convert hdiv using 1
      rw [h1a, Real.log_exp, show Real.exp (-2 * a) = ((Real.exp a) ^ 2)⁻¹ by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring]
      field_simp [hea]
    have hshift : HasDerivAt (fun z => D (Real.log (1 + z) - delta) / (1 + z))
        ((D' - D a) * Real.exp (-2 * (a + delta))) (Real.exp (a + delta) - 1) := by
      have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 (Real.exp (a + delta) - 1) := by
        simpa using (hasDerivAt_id (Real.exp (a + delta) - 1)).const_add (1 : ℝ)
      have hlog : HasDerivAt (fun z : ℝ => Real.log (1 + z) - delta)
          (1 / Real.exp (a + delta)) (Real.exp (a + delta) - 1) := by
        simpa [h1b] using (hlin.log (by rw [h1b]; exact heb)).sub_const delta
      have hDcomp : HasDerivAt (fun z : ℝ => D (Real.log (1 + z) - delta))
          (D' * (1 / Real.exp (a + delta))) (Real.exp (a + delta) - 1) := by
        have hD' : HasDerivAt D D' (Real.log (1 + (Real.exp (a + delta) - 1)) - delta) := by
          simpa [h1b, Real.log_exp] using hD
        exact hD'.comp (Real.exp (a + delta) - 1) hlog
      have hdiv := hDcomp.div hlin (by rw [h1b]; exact heb)
      convert hdiv using 1
      rw [h1b, Real.log_exp, show a + delta - delta = a by ring,
        show Real.exp (-2 * (a + delta)) = ((Real.exp (a + delta)) ^ 2)⁻¹ by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring]
      field_simp [heb]
    refine ⟨horig, hshift, ?_⟩
    intro hd0
    have hrel : (D' - D a) * Real.exp (-2 * (a + delta)) =
        Real.exp (-2 * delta) * ((D' - D a) * Real.exp (-2 * a)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hrel, show (-2 * delta : ℝ) = -(2 * delta) by ring, Real.exp_neg]
    have he2d : Real.exp (2 * delta) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hd0, he2d]

/-- **Theorem 5.3 & Appendix A.2 (Abel order-`3/2` Beta/Gamma kernel constant, mode-`3`
annihilation, strictly nonzero order-`1` Volterra diagonal `K_split(x, x) ≠ 0`, and nonzero
splitting integral on nonnegative smooth bumps, TeX lines 552–561, 849–855).** -/
theorem thm_5_3_multi_messenger_volterra_splitting :
    -- (1) Exact Abel order-3/2 Beta/Gamma constant and Gamma(5/2) / Gamma(3/2) = 3/2
    (((1 / Real.sqrt Real.pi) *
        ∫ z in (0 : ℝ)..1, (1 - z) ^ (-(1 / 2 : ℝ)) * z ^ (1 / 2 : ℝ) = Real.sqrt Real.pi / 2) ∧
      Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 ∧
      Real.Gamma (5 / 2 : ℝ) = (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ)) ∧
    -- (2) Exact mode-3 cancellation and nonzero order-1 Volterra diagonal K_split(x, x) ≠ 0
    (∀ (WR WL I3 B5L C0 kR : ℝ), WR ≠ 0 → B5L ≠ 0 → 0 < C0 → kR ≠ 0 →
      let d_ratio := WL / WR
      let b5_0 := -(5 / (2 * C0))
      let k5_diag := B5L * b5_0
      let m_diag := (Real.Gamma (3 / 2 : ℝ) * kR)⁻¹
      let K_split_diag := Real.Gamma (5 / 2 : ℝ) * k5_diag * m_diag
      (WL * I3 + k5_diag) - d_ratio * (WR * I3) = k5_diag ∧
      K_split_diag = (3 / 2 : ℝ) * k5_diag / kR ∧
      K_split_diag ≠ 0) ∧
    -- (3) Strictly nonzero Volterra split on any nonzero nonnegative continuous bump near upper edge
    (∀ (a b : ℝ) (K psi : ℝ → ℝ), a < b →
      ContinuousOn K (Set.Icc a b) →
      ContinuousOn psi (Set.Icc a b) →
      (∀ y ∈ Set.Icc a b, 0 < K y) →
      (∀ y ∈ Set.Icc a b, 0 ≤ psi y) →
      (∃ y0 ∈ Set.Icc a b, 0 < psi y0) →
      0 < ∫ y in a..b, K y * psi y) := by
  have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    ring
  have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  refine ⟨⟨?_, hG32, hG52⟩, ?_, ?_⟩
  · -- (1a) Exact Abel Beta integral
    rw [abel_beta_integral_eq]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    field_simp [hsp]
    linarith [hsq]
  · -- (2) Exact mode-3 cancellation & nonzero order-1 Volterra diagonal
    intro WR WL I3 B5L C0 kR hWR hB5L hC0 hkR
    dsimp only
    have hG32_ne : Real.Gamma (3 / 2 : ℝ) ≠ 0 := by
      rw [hG32]
      exact div_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' two_ne_zero
    have hK_eq : Real.Gamma (5 / 2 : ℝ) * (B5L * -(5 / (2 * C0))) *
        (Real.Gamma (3 / 2 : ℝ) * kR)⁻¹ =
        (3 / 2 : ℝ) * (B5L * -(5 / (2 * C0))) / kR := by
      rw [hG52]
      field_simp [hG32_ne, hkR]
    refine ⟨?_, hK_eq, ?_⟩
    · field_simp [hWR]
      ring
    · rw [hK_eq]
      have hb5 : -(5 / (2 * C0)) ≠ 0 := neg_ne_zero.mpr (div_pos (by norm_num) (by linarith)).ne'
      exact div_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hB5L hb5)) hkR
  · -- (3) Strictly positive Volterra split on any nonzero nonnegative continuous bump
    intro a b K psi hab hK hpsi hKpos hpsinonneg hpsipos
    rcases hpsipos with ⟨y0, hy0, hpy0⟩
    exact intervalIntegral_pos_of_continuousOn_nonneg_exists_pos hab
      (hK.mul hpsi)
      (fun y hy => mul_nonneg (hKpos y hy).le (hpsinonneg y hy))
      ⟨y0, hy0, mul_pos (hKpos y0 hy0) hpy0⟩

/-- **Theorems 6.1, 6.2, Remark 6.3 & Appendix B (Minimax rate balance for local `H_0`
(`n^{-1/7}`) and calibrated stellar EoS/sound speed (`N^{-s/(2s+4)}`, `N^{-(s-1)/(2s+4)}`),
sharp pilot-remainder dominance threshold at `s ≥ 12` with failure at `s = 11`, and
phase-transition boundary separation, TeX lines 570–603, 873–898).** -/
theorem thm_6_1_thm_6_2_minimax_rates_and_pilot_threshold :
    -- (1) Local H_0 minimax balance h = n^{-1/7} (Theorem 6.1)
    (∀ n : ℝ, 0 < n →
      let h := n ^ (-(1 / 7 : ℝ))
      (n * h ^ (5 : ℝ)) ^ (-(1 / 2 : ℝ)) = n ^ (-(1 / 7 : ℝ)) ∧
      n * h ^ (7 : ℝ) = 1) ∧
    -- (2) Calibrated stellar EoS & sound-speed minimax balance h = N^{-1/(2s+4)} (Theorem 6.2)
    (∀ (s : ℕ) (j : ℕ) (N : ℝ), 12 ≤ s → j ≤ 1 → 0 < N →
      let h := N ^ (-(1 / (2 * (s : ℝ) + 4)))
      h ^ ((s - j : ℕ) : ℝ) = N ^ (-((s - j : ℕ) : ℝ) / (2 * (s : ℝ) + 4)) ∧
      N ^ (-(1 / 2 : ℝ)) * h ^ (-(2 + (j : ℝ))) =
        N ^ (-((s - j : ℕ) : ℝ) / (2 * (s : ℝ) + 4)) ∧
      N * h ^ (2 * (s : ℝ) + 4) = 1) ∧
    -- (3) Sharp pilot-remainder dominance threshold at s ≥ 12 (Appendix B.2, line 885)
    ((∀ s : ℕ, 12 ≤ s →
        ((s : ℝ) / (2 * (s : ℝ) + 4)) <
          (((s : ℝ) - 3) * (2 - 10 / (s : ℝ))) / (2 * (s : ℝ) - 1)) ∧
      (((11 : ℝ) - 3) * (2 - 10 / (11 : ℝ))) / (2 * (11 : ℝ) - 1) <
        ((11 : ℝ) / (2 * (11 : ℝ) + 4))) ∧
    -- (4) Phase-transition boundary separation for N^{-1/2} << h << N^{-1/4} (Remark 6.3, line 602)
    (∀ alpha : ℝ, 1 / 4 < alpha → alpha < 1 / 2 →
      Filter.Tendsto (fun N : ℝ => N * (N ^ (-alpha)) ^ (4 : ℝ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N : ℝ => N ^ (1 / 2 : ℝ) * N ^ (-alpha)) Filter.atTop Filter.atTop) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Local H_0 minimax balance h = n^{-1/7}
    intro n hn
    dsimp only
    constructor
    · rw [← Real.rpow_mul hn.le, ← Real.rpow_one_add' hn.le (by norm_num),
        ← Real.rpow_mul hn.le]
      congr 1
      norm_num
    · rw [← Real.rpow_mul hn.le,
        show n * n ^ (-(1 / 7 : ℝ) * 7) = n ^ (1 : ℝ) * n ^ (-(1 / 7 : ℝ) * 7) by
          rw [Real.rpow_one],
        ← Real.rpow_add hn]
      norm_num
  · -- (2) Stellar EoS & sound-speed minimax balance
    intro s j N hs hj hN
    dsimp only
    have hs12 : (12 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hden : 2 * (s : ℝ) + 4 ≠ 0 := by linarith
    have hjs : j ≤ s := le_trans hj (by omega)
    have hcast : ((s - j : ℕ) : ℝ) = (s : ℝ) - (j : ℝ) := Nat.cast_sub hjs
    refine ⟨?_, ?_, ?_⟩
    · rw [← Real.rpow_mul hN.le]
      congr 1
      ring
    · rw [← Real.rpow_mul hN.le, ← Real.rpow_add hN]
      congr 1
      rw [hcast]
      field_simp [hden]
      ring
    · rw [← Real.rpow_mul hN.le,
        show -(1 / (2 * (s : ℝ) + 4)) * (2 * (s : ℝ) + 4) = -1 by field_simp [hden],
        show N * N ^ (-1 : ℝ) = N ^ (1 : ℝ) * N ^ (-1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hN]
      norm_num
  · -- (3) Sharp pilot-remainder threshold s ≥ 12 vs s = 11
    refine ⟨?_, by norm_num⟩
    intro s hs
    have hs12 : (12 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hs0 : (0 : ℝ) < (s : ℝ) := by linarith
    have hd1 : (0 : ℝ) < 2 * (s : ℝ) + 4 := by linarith
    have hd2 : (0 : ℝ) < 2 * (s : ℝ) - 1 := by linarith
    rw [div_lt_div_iff₀ hd1 hd2]
    have hrew : ((s : ℝ) - 3) * (2 - 10 / (s : ℝ)) * (2 * (s : ℝ) + 4) -
        (s : ℝ) * (2 * (s : ℝ) - 1) =
        (2 * ((s : ℝ) - 12) ^ 3 + 49 * ((s : ℝ) - 12) ^ 2 +
          308 * ((s : ℝ) - 12) + 216) / (s : ℝ) := by
      field_simp [hs0.ne']
      ring
    have hnum_pos : 0 < (2 * ((s : ℝ) - 12) ^ 3 + 49 * ((s : ℝ) - 12) ^ 2 +
        308 * ((s : ℝ) - 12) + 216) / (s : ℝ) := by
      have ht : 0 ≤ (s : ℝ) - 12 := by linarith
      positivity
    linarith [hrew, hnum_pos]
  · -- (4) Phase-transition boundary separation
    intro alpha ha1 ha2
    constructor
    · have hlt : 1 - 4 * alpha < 0 := by linarith
      have ht := tendsto_rpow_neg_atTop (show 0 < -(1 - 4 * alpha) by linarith)
      refine ht.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N hN
      rw [← Real.rpow_mul hN.le, show N * N ^ (-alpha * 4) = N ^ (1 : ℝ) * N ^ (-alpha * 4) by
        rw [Real.rpow_one], ← Real.rpow_add hN]
      congr 1
      ring
    · have hgt : 0 < 1 / 2 - alpha := by linarith
      have ht := tendsto_rpow_atTop hgt
      refine ht.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N hN
      rw [← Real.rpow_add hN, sub_eq_add_neg]

end

end TidalSirenTOV
