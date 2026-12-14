/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
import TidalSirenTOV

/-!
# Solution Module for `TidalSirenTOVTarget`

Complete proof of `TidalSirenTOVTarget.tidal_siren_tov_core_theorems` from the unconditional
pure-Mathlib `TidalSirenTOV` library (zero custom axioms, zero open proofs).
-/

@[expose] public section

namespace TidalSirenTOVTarget

open scoped Matrix

theorem tidal_siren_tov_core_theorems :
    let tovS : ℝ → ℝ := fun z => 1 / (1 - 2 * z)
    let tovUDot : ℝ → ℝ → ℝ := fun u e => (1 + 2 * u) * (e - u)
    let tovADot : ℝ → ℝ → ℝ → ℝ := fun u a e => (1 + a) * e + ((2 - a) * a - (3 + a) * u)
    let tovK : ℝ → ℝ → ℝ → ℝ := fun u a Y => (1 - 2 / a) * Y - 7 - 1 / a - 3 * u / a ^ 2
    let tovF : ℝ → ℝ → ℝ → ℝ → ℝ := fun u a e Y =>
      (-Y ^ 2 - (1 + u + a) * Y + 6 + 21 * u - 9 * a + 4 * a ^ 2) + e * tovK u a Y
    let tovBDot : ℝ → ℝ → ℝ → ℝ → ℝ := fun a h e B =>
      6 - B ^ 2 - B + (6 * B - 6) * h + a * (-B - 9 + (27 - B) * h) + 4 * a ^ 2 +
        e * (B - 7 + (2 - 2 * B) / a)
    let tovP : ℝ → ℝ → ℝ := fun a h => a * (2 + 2 * h + a)
    let tovHDotPert : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a h e d H =>
      (2 - 2 * a - e + a * h) * H - tovP a h * d
    let tovC1 : ℝ → ℝ → ℝ → ℝ := fun a h B =>
      ((2 * (B - 1) ^ 2 + 8) / a - B ^ 2 + (15 + 4 * h) * B - 10 + 6 * h - 6 * h ^ 2 +
        a * (-B + 17 * h + 23) + 4 * a ^ 2) - ((11 / 5 : ℝ) / a) * tovP a h
    let tovC2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun a h e B =>
      -B + 3 * h - 9 + 8 * a + ((11 / 5 : ℝ) / a) * (1 + 2 * B - 3 * h + h * a) +
        (e / a ^ 2) * (2 * B + 1 + (11 / 5 : ℝ) * (1 - a))
    let hindererYg : ℝ → ℝ := fun x => 2 + 2 * x / (1 - 2 * x)
    let hindererN : ℝ → ℝ → ℝ := fun x Y => 2 - 2 * x - (1 - 2 * x) * Y
    let hindererDelta : ℝ → ℝ → ℝ := fun x Y =>
      2 * x * (6 - 3 * Y + 3 * x * (5 * Y - 8)) +
        4 * x ^ 3 * (13 - 11 * Y + x * (3 * Y - 2) + 2 * x ^ 2 * (1 + Y)) +
        3 * (1 - 2 * x) ^ 2 * hindererN x Y * Real.log (1 - 2 * x)
    let hindererLambda : ℝ → ℝ → ℝ := fun x Y =>
      (16 / 15 : ℝ) * (1 - 2 * x) ^ 2 * hindererN x Y / hindererDelta x Y
    let tidalWeightA : ℝ → ℝ := fun q => (16 / 13 : ℝ) * (1 + 12 * q) / (1 + q) ^ 5
    let tidalWeightB : ℝ → ℝ := fun q => (16 / 13 : ℝ) * ((q + 12) * q ^ 4) / (1 + q) ^ 5
    let tidalRatioR : ℝ → ℝ := fun q => q ^ 4 * (q + 12) / (1 + 12 * q)
    let logRatioSecondDeriv : ℝ → ℝ := fun q =>
      12 * q * (1 / (q + 12) ^ 2 - 1 / (1 + 12 * q) ^ 2)
    -- (1) Theorem 4.1: Buchdahl bound, Riccati barriers, positive-response variation identity
    --     & strict positivity C₁ > 0, C₂ > 0 on the Buchdahl domain, Hinderer Δ > 0 & ∂Λ/∂Y < 0
    ((∀ (z r zeta zeta' h a : ℝ),
        0 < z → z < 1 / 2 → 0 < r → 0 < zeta → 0 < h → h ≤ 1 →
        zeta' = a * zeta / r →
        zeta > Real.sqrt (1 - 2 * z) * zeta' * r / (1 + Real.sqrt (1 - 2 * z)) →
        a = tovS z * z / h →
        1 < Real.sqrt (tovS z) ∧ Real.sqrt (tovS z) < 3 ∧ 0 < a ∧ a < 4 ∧ z < 4 / 9) ∧
     (∀ (a h e : ℝ), 0 < a → 0 < h → h ≤ 1 → 0 ≤ e →
        (tovF (a * h) a e (2 + 2 * a) - 2 * tovADot (a * h) a e ≤ 0 ∧
         (tovF (a * h) a e (2 + 2 * a) - 2 * tovADot (a * h) a e = 0 ↔ h = 1 ∧ e = 0)) ∧
        (e ≤ 3 * h * a →
          0 < tovBDot a h e (2 - (8 / 5 : ℝ) * a) + (8 / 5 : ℝ) * tovADot (a * h) a e)) ∧
     (∀ (a h e B d d_dot H Z : ℝ), a ≠ 0 →
        let u := a * h
        let Y := B - 3 * h
        let S := 1 + 2 * u
        let k := tovK u a Y
        let l := (11 / 5 : ℝ) / a
        let F_u := -Y + 21 - 3 * e / a ^ 2
        let F_a := -Y - 9 + 8 * a + e * (2 * Y / a ^ 2 + 1 / a ^ 2 + 6 * u / a ^ 3)
        let F_Y := -2 * Y - (1 + u + a) + e * (1 - 2 / a)
        let dY := Z + S * k * d - S * l * H
        let dY_dot := F_u * (S ^ 2 * d) + F_a * (S * ((1 + a) * d + H)) +
          k * (S * (d_dot + (1 + 2 * e) * d)) + F_Y * dY
        let S_dot := 2 * tovUDot u e
        let k_dot := (-3 / a ^ 2) * tovUDot u e +
          (2 * Y / a ^ 2 + 1 / a ^ 2 + 6 * u / a ^ 3) * tovADot u a e +
          (1 - 2 / a) * tovF u a e Y
        let l_dot := (-(11 / 5 : ℝ) / a ^ 2) * tovADot u a e
        let Z_dot := dY_dot - (S_dot * k + S * k_dot) * d - S * k * d_dot +
          (S_dot * l + S * l_dot) * H + S * l * tovHDotPert a h e d H
        Z_dot - F_Y * Z = S * (tovC1 a h B * d + tovC2 a h e B * H)) ∧
     (∀ (a h e B : ℝ), 0 < a → a < 4 → 0 < h → h ≤ 1 → 0 ≤ e → e ≤ 3 * h * a →
        2 - (8 / 5 : ℝ) * a ≤ B → B ≤ 2 + 2 * a + 3 * h →
        0 < tovC1 a h B ∧ 0 < tovC2 a h e B) ∧
     (∀ (x : ℝ), 0 < x → x < 1 / 2 →
        hindererDelta x (hindererYg x) = 16 * x ^ 5 ∧
        (∀ (Yd Y : ℝ), Yd < Y → Y < hindererYg x → hindererDelta x Yd = 0 →
          0 < hindererDelta x Y) ∧
        (∀ (Y : ℝ), hindererDelta x Y ≠ 0 →
          HasDerivAt (hindererLambda x)
            (-(256 / 15 : ℝ) * x ^ 5 * (1 - 2 * x) ^ 3 / (hindererDelta x Y) ^ 2) Y ∧
          -(256 / 15 : ℝ) * x ^ 5 * (1 - 2 * x) ^ 3 / (hindererDelta x Y) ^ 2 < 0))) ∧
    -- (2) Theorem 2.1(c), Corollary 2.3 & Appendix C: Bipartite incidence-graph shift uniqueness,
    --     exact isotropic antenna integrals (C = 4/25), and TaylorF2 monotonicity
    ((∀ {W : Type} (E : ℝ → W → Prop) (D1 D2 : ℝ → ℝ) (g1 g2 : W → ℝ),
        Function.Injective D2 →
        (∀ a w, E a w → D1 a = D2 (a + (g1 w - g2 w))) →
        let adjW : W → W → Prop := fun w1 w2 => ∃ a, E a w1 ∧ E a w2
        (∀ w1 w2, Relation.ReflTransGen adjW w1 w2 → g1 w1 - g2 w1 = g1 w2 - g2 w2) ∧
        (∀ w0, E 0 w0 → D1 0 = 0 → D2 0 = 0 →
          ∀ a w, E a w → Relation.ReflTransGen adjW w0 w → g1 w = g2 w ∧ D1 a = D2 a)) ∧
     ((1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, ((1 + t ^ 2) / 2) ^ 2 = 7 / 15 ∧
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, t ^ 2 = 1 / 3) ∧
     StrictMonoOn (fun q : ℝ => q / (1 + q) ^ 2) (Set.Ioc 0 1) ∧
     StrictAntiOn (fun eta : ℝ => (3715 / 756 + (55 / 9 : ℝ) * eta) * eta ^ (-(2 / 5 : ℝ)))
       (Set.Ioc 0 (1 / 4))) ∧
    -- (3) Theorem 3.1(a)–(b): Triangle determinant & Gram spectrum (κ = 2), log-ratio concavity,
    --     strict four-cycle determinant positivity, and cubic vanishing slope 264/2197 at s = 0
    ((∀ x y z : ℝ, 0 < z → z < y → y < x →
        (!![tidalWeightA (y / x), tidalWeightB (y / x), 0;
            tidalWeightA (z / x), 0, tidalWeightB (z / x);
            0, tidalWeightA (z / y), tidalWeightB (z / y)] : Matrix (Fin 3) (Fin 3) ℝ).det < 0) ∧
     (let M : Matrix (Fin 3) (Fin 3) ℝ :=
        !![(1 / 2 : ℝ), (1 / 2 : ℝ), 0; (1 / 2 : ℝ), 0, (1 / 2 : ℝ); 0, (1 / 2 : ℝ), (1 / 2 : ℝ)]
      let G := Mᵀ * M
      G *ᵥ (![1, 1, 1] : Fin 3 → ℝ) = (1 : ℝ) • (![1, 1, 1] : Fin 3 → ℝ) ∧
      G *ᵥ (![1, -1, 0] : Fin 3 → ℝ) = (1 / 4 : ℝ) • (![1, -1, 0] : Fin 3 → ℝ) ∧
      G *ᵥ (![1, 0, -1] : Fin 3 → ℝ) = (1 / 4 : ℝ) • (![1, 0, -1] : Fin 3 → ℝ)) ∧
     (∀ s : ℝ,
        HasDerivAt (fun t => deriv (fun u => Real.log (tidalRatioR (Real.exp u))) t)
          (logRatioSecondDeriv (Real.exp s)) s ∧
        (s < 0 → logRatioSecondDeriv (Real.exp s) < 0)) ∧
     (∀ x1 x2 y1 y2 : ℝ, 0 < y2 → y2 < y1 → y1 < x2 → x2 < x1 →
        0 < (!![tidalWeightA (y1 / x1), 0, tidalWeightB (y1 / x1), 0;
                tidalWeightA (y2 / x1), 0, 0, tidalWeightB (y2 / x1);
                0, tidalWeightA (y1 / x2), tidalWeightB (y1 / x2), 0;
                0, tidalWeightA (y2 / x2), 0, tidalWeightB (y2 / x2)] : Matrix (Fin 4) (Fin 4) ℝ).det) ∧
     HasDerivAt (fun s => logRatioSecondDeriv (Real.exp s)) (264 / 2197 : ℝ) 0) ∧
    -- (4) Theorem 5.2: Flat-FLRW crust-surviving Hubble shift H_δ = e^{2δ} H
    (∀ (D : ℝ → ℝ) (c_light a delta D' : ℝ), 0 < c_light →
      HasDerivAt D D' a →
      let comov_orig : ℝ → ℝ := fun z => D (Real.log (1 + z)) / (1 + z)
      let comov_shift : ℝ → ℝ := fun z => D (Real.log (1 + z) - delta) / (1 + z)
      let d_orig := (D' - D a) * Real.exp (-2 * a)
      let d_shift := (D' - D a) * Real.exp (-2 * (a + delta))
      HasDerivAt comov_orig d_orig (Real.exp a - 1) ∧
      HasDerivAt comov_shift d_shift (Real.exp (a + delta) - 1) ∧
      (d_orig ≠ 0 → c_light / d_shift = Real.exp (2 * delta) * (c_light / d_orig))) ∧
    -- (5) Theorem 5.3, Theorem 6.2 & Appendix B: Abel order-3/2 improper Beta/Gamma integral
    --     and sharp integer pilot-remainder dominance threshold (s ≥ 12 vs. failure at s = 11)
    (((1 / Real.sqrt Real.pi) *
        ∫ z in (0 : ℝ)..1, (1 - z) ^ (-(1 / 2 : ℝ)) * z ^ (1 / 2 : ℝ) = Real.sqrt Real.pi / 2 ∧
      Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2) ∧
     ((∀ s : ℕ, 12 ≤ s →
        ((s : ℝ) / (2 * (s : ℝ) + 4)) <
          (((s : ℝ) - 3) * (2 - 10 / (s : ℝ))) / (2 * (s : ℝ) - 1)) ∧
      (((11 : ℝ) - 3) * (2 - 10 / (11 : ℝ))) / (2 * (11 : ℝ) - 1) <
        ((11 : ℝ) / (2 * (11 : ℝ) + 4)))) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro z r zeta zeta' h a hz0 hz2 hr hzeta hh0 hh1 hzeta' hbound ha
    have hlt := TidalSirenTOV.thm_4_1_buchdahl_local_bound.1 z r zeta zeta' a hz0 hz2 hr hzeta
      hzeta' hbound
    exact TidalSirenTOV.thm_4_1_buchdahl_local_bound.2 z h a hz0 hz2 hh0 hh1 ha hlt
  · intro a h e ha hh0 hh1 he
    have hU := TidalSirenTOV.thm_4_1_riccati_barriers_and_center_taylor.1 a h e ha hh0 hh1 he
    refine ⟨⟨hU.2.1, hU.2.2⟩, fun hle => ?_⟩
    exact (TidalSirenTOV.thm_4_1_riccati_barriers_and_center_taylor.2.1 a h e ha hh0 hh1 he hle).2.2
  · exact TidalSirenTOV.thm_4_1_positive_response_polynomials_and_positivity.1
  · intro a h e B ha0 ha4 hh0 hh1 he0 hele hBlo hBhi
    exact ⟨(TidalSirenTOV.thm_4_1_positive_response_polynomials_and_positivity.2.1
        a h B ha0 ha4 hh0 hh1 hBlo hBhi).2.2.2.2,
      (TidalSirenTOV.thm_4_1_positive_response_polynomials_and_positivity.2.2.1.2.2.2
        a h e B ha0 ha4 hh0 hh1 he0 hele hBlo).2⟩
  · intro x hx0 hx2
    have hH := TidalSirenTOV.thm_4_1_cor_4_2_hinderer_derivative_and_maxwell_interfaces.1 x hx0 hx2
    exact ⟨hH.2.1, hH.2.2.2.1, hH.2.2.2.2⟩
  · exact TidalSirenTOV.thm_2_1_cor_2_2_doppler_invariance_and_single_detector.2.1
  · exact ⟨TidalSirenTOV.thm_2_1_cor_2_2_doppler_invariance_and_single_detector.2.2.1.1,
      TidalSirenTOV.thm_2_1_cor_2_2_doppler_invariance_and_single_detector.2.2.1.2.1⟩
  · exact TidalSirenTOV.thm_2_1_cor_2_2_doppler_invariance_and_single_detector.2.2.2.1
  · exact TidalSirenTOV.thm_2_1_cor_2_2_doppler_invariance_and_single_detector.2.2.2.2
  · intro x y z hz hzy hyx
    exact (TidalSirenTOV.thm_3_1_triangle_and_four_cycle_conditioning.2.1 x y z hz hzy hyx).2
  · have hG := TidalSirenTOV.thm_3_1_triangle_and_four_cycle_conditioning.2.2.1
    exact ⟨hG.1, hG.2.1, hG.2.2.1⟩
  · exact TidalSirenTOV.thm_3_1_triangle_and_four_cycle_conditioning.2.2.2.1
  · intro x1 x2 y1 y2 hy2 hy21 hy1x2 hx21
    exact (TidalSirenTOV.thm_3_1_triangle_and_four_cycle_conditioning.2.2.2.2.1
      x1 x2 y1 y2 hy2 hy21 hy1x2 hx21).2.2
  · exact TidalSirenTOV.thm_3_1_triangle_and_four_cycle_conditioning.2.2.2.2.2
  · exact TidalSirenTOV.prop_3_2_thm_5_2_obstructions_and_scale_ambiguity.2.2.2.2.2
  · exact ⟨TidalSirenTOV.thm_5_3_multi_messenger_volterra_splitting.1.1,
      TidalSirenTOV.thm_5_3_multi_messenger_volterra_splitting.1.2.1⟩
  · exact TidalSirenTOV.thm_6_1_thm_6_2_minimax_rates_and_pilot_threshold.2.2.1

end TidalSirenTOVTarget
