/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_0808_3438.Defs
public import Papers.arxiv_0808_3438.AuxiliaryHyperbolic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# First-Order Partial Derivatives of the BCS Gap Function `F`

This module formalizes Section 3 (Lemma 3.1, Lemma 3.2, Lemma 3.3) of
Watanabe (`arXiv:0808.3438v1`), together with the critical temperature zero `F(T_c, 0) = 0`
(Eq. (5.1)).

## Main declarations

* `Papers.«arxiv-0808.3438».lemma_gproperty`: packaged statement of Lemma 3.1.
* `Papers.«arxiv-0808.3438».gapF_Tc_zero`: `F(T_c, 0) = 0` (Eq. (5.1)).
* `Papers.«arxiv-0808.3438».hasDerivAt_gapF_fst_of_pos`,
  `Papers.«arxiv-0808.3438».hasDerivWithinAt_gapF_fst_zero`,
  `Papers.«arxiv-0808.3438».hasDerivAt_gapF_snd_of_pos`,
  `Papers.«arxiv-0808.3438».hasDerivAt_gapF_snd_zero`,
  `Papers.«arxiv-0808.3438».partialFst_gapF_of_mem`,
  `Papers.«arxiv-0808.3438».partialSnd_gapF_of_mem`,
  `Papers.«arxiv-0808.3438».partialSnd_gapF_zero`: Lemma 3.2.
* `Papers.«arxiv-0808.3438».partialFst_gapF_neg`,
  `Papers.«arxiv-0808.3438».partialSnd_gapF_neg`,
  `Papers.«arxiv-0808.3438».partialSnd_gapF_zero_neg`: Lemma 3.3 and `W₂` negativity.

## Source correspondence

* `main.tex` §3 (Lemma 3.1, Lemma 3.2, Lemma 3.3) and
  §5 (Eq. (5.1)).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_0808_3438

/-- Cutoff lower bound `2 * k_B * T_c * \varepsilon < \hbar \omega_D` implied by `IsSmallCutoff`. -/
theorem aux_interval_bounds {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    2 * kB * Tc * ε < hbar hPlanck * ωD := by
  have h1 : 1 ≤ Real.exp (1 / (U₀ * N₀)) := Real.one_le_exp (by positivity)
  have hpos : 0 ≤ 2 * kB * Tc * ε :=
    (mul_pos (mul_pos (mul_pos zero_lt_two hk) hTc) hε).le
  calc 2 * kB * Tc * ε
      ≤ 2 * kB * Tc * ε * Real.exp (1 / (U₀ * N₀)) := le_mul_of_one_le_right hpos h1
    _ < hbar hPlanck * ωD := hsmall

/-- Positivity of `\xi^2 + Y` on `[2 k_B T_c \varepsilon, \hbar \omega_D]` when `Y ≥ 0`. -/
theorem integrand_arg_pos {ε kB ωD hPlanck Tc Y ξ : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hTc : 0 < Tc)
    (hξ : ξ ∈ uIcc (2 * kB * Tc * ε) (hbar hPlanck * ωD)) (hY : 0 ≤ Y)
    (hle : 2 * kB * Tc * ε ≤ hbar hPlanck * ωD) :
    0 < ξ ^ 2 + Y := by
  rw [uIcc_of_le hle] at hξ
  have ha : 0 < 2 * kB * Tc * ε := by positivity
  have hξpos : 0 < ξ := ha.trans_le hξ.1
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hξpos) hY

private lemma cosh_lower_bound {x : ℝ} : 1 ≤ Real.cosh x ^ 2 := by
  simpa using sq_le_sq' (by linarith [Real.one_le_cosh x]) (Real.one_le_cosh x)

/-- Lemma 3.1: `g` (`auxG`) is `C^1` on `[0, ∞)` and satisfies `g(η) < 0`,
`g'(0) = 0`, `\lim_{η \to \infty} g(η) = 0`, and `\lim_{η \to \infty} g'(η) = 0`. -/
theorem lemma_gproperty :
    ContDiffOn ℝ 1 auxG (Ici 0) ∧
      (∀ η ∈ Ici (0 : ℝ), auxG η < 0) ∧
      deriv auxG 0 = 0 ∧
      Tendsto auxG atTop (𝓝 0) ∧
      Tendsto (deriv auxG) atTop (𝓝 0) :=
  ⟨contDiff_auxG.contDiffOn.of_le (by simp), fun η _ ↦ auxG_neg η, deriv_auxG_zero,
    tendsto_auxG_atTop, tendsto_deriv_auxG_atTop⟩

/-- Boundary zero `F(T_c, 0) = 0` (Eq. (5.1)) derived from `IsTransitionTemperature`. -/
theorem gapF_Tc_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc) :
    gapF ε kB ωD hPlanck N₀ U₀ Tc Tc 0 = 0 := by
  rcases hTc_def with ⟨hTc, hdef⟩
  have hkTc : 0 < 2 * kB * Tc := by positivity
  rw [gapF_def]
  have hint1 : ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), bcsIntegrand kB Tc 0 ξ =
      ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        (1 / ξ) * Real.tanh (ξ / (2 * kB * Tc)) := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [bcsIntegrand_of_ne_zero kB hTc.ne', add_zero]
    have hξ_pos : 0 ≤ ξ := by
      rcases Set.mem_uIcc.mp hξ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact le_trans (by positivity) h1
      · exact le_trans (mul_nonneg (hbar_pos hh).le hω.le) h1
    rw [Real.sqrt_sq hξ_pos]
  have hcomp : ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
      (1 / ξ) * Real.tanh (ξ / (2 * kB * Tc)) =
      ∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), Real.tanh η / η := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun ξ ↦ (1 / ξ) * Real.tanh (ξ / (2 * kB * Tc)))
      (a := ε) (b := hbar hPlanck * ωD / (2 * kB * Tc)) hkTc.ne'
    have hlb : (2 * kB * Tc) * ε = 2 * kB * Tc * ε := by ring
    have hub : (2 * kB * Tc) * (hbar hPlanck * ωD / (2 * kB * Tc)) = hbar hPlanck * ωD := by
      field_simp [hkTc.ne']
    rw [hlb, hub, smul_eq_mul] at hsub
    have hinv : ∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)),
        (1 / (2 * kB * Tc * η)) * Real.tanh (2 * kB * Tc * η / (2 * kB * Tc)) =
        (2 * kB * Tc)⁻¹ * ∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), Real.tanh η / η := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      by_cases hη : η = 0
      · subst hη; simp
      · field_simp [hkTc.ne', hη]
    rw [hinv] at hsub
    exact (mul_left_cancel₀ (inv_ne_zero hkTc.ne') hsub).symm
  rw [hint1, hcomp, ← hdef, sub_self]

/-! ### 1. Existence and formulas for first partial derivatives on `W` (Lemma 3.2) -/

/-- Differentiability of `T ↦ F(T, Y)` for `T > 0`, `Y ≥ 0` (Lemma 3.2, `W \ W₂`). -/
theorem hasDerivAt_gapF_fst_of_pos {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 ≤ Y) :
    HasDerivAt (fun t ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc t Y)
      (-(1 / (2 * kB * T ^ 2)) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) T := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  set s : Set ℝ := Ioo (T / 2) (2 * T)
  have hs : s ∈ 𝓝 T := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hT, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ bcsIntegrand kB t Y ξ
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    -(1 / (2 * kB * t ^ 2)) / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2
  have hdiff : ∀ t ∈ s, ∀ ξ ∈ uIcc a b, HasDerivAt (fun τ ↦ Φ τ ξ) (Φ' t ξ) t := by
    intro t ht ξ hξ
    have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
    have hrad : 0 < ξ ^ 2 + Y := integrand_arg_pos hε hk hTc hξ hY hab
    have hcongr : (fun τ ↦ Φ τ ξ) =ᶠ[𝓝 t] fun τ ↦
        (1 / Real.sqrt (ξ ^ 2 + Y)) * Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * τ)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht0] with τ hτ
      exact bcsIntegrand_of_ne_zero kB hτ.ne' Y ξ
    have hd_arg : HasDerivAt (fun τ ↦ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * τ))
        (-(Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t ^ 2))) t := by
      have hd_inv : HasDerivAt (fun τ ↦ τ⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0.ne'
      convert (hd_inv.const_mul (Real.sqrt (ξ ^ 2 + Y) / (2 * kB))) using 1
      · ext τ; ring
      · ring
    have hd_tanh : HasDerivAt (fun τ ↦ Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * τ)))
        ((1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2) *
          (-(Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t ^ 2)))) t :=
      (Real.hasDerivAt_tanh _).comp t hd_arg
    have hd_mul := hd_tanh.const_mul (1 / Real.sqrt (ξ ^ 2 + Y))
    refine hd_mul.congr_of_eventuallyEq hcongr |>.congr_deriv ?_
    have hsq_pos : 0 < Real.sqrt (ξ ^ 2 + Y) := Real.sqrt_pos.mpr hrad
    dsimp [Φ']
    field_simp [hsq_pos.ne', hk.ne', ht0.ne']
  have hΦ_meas : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (Φ t) (volume.restrict (Ι a b)) := by
    filter_upwards [hs] with t ht
    have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
    have hcont : ContinuousOn (fun ξ ↦
        (1 / Real.sqrt (ξ ^ 2 + Y)) * Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)))
        (uIcc a b) := by
      refine ContinuousOn.mul ?_ ?_
      · refine continuousOn_const.div ?_ (fun ξ hξ ↦ ?_)
        · exact ((continuousOn_pow 2).add continuousOn_const).sqrt
        · exact (Real.sqrt_pos.mpr (integrand_arg_pos hε hk hTc hξ hY hab)).ne'
      · refine Real.continuous_tanh.comp_continuousOn ?_
        exact (((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * t)
    refine ((hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).congr ?_
    filter_upwards with ξ
    exact (bcsIntegrand_of_ne_zero kB ht0.ne' Y ξ).symm
  have hΦ_int : IntervalIntegrable (Φ T) volume a b := by
    have hcont : ContinuousOn (fun ξ ↦
        (1 / Real.sqrt (ξ ^ 2 + Y)) * Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)))
        (uIcc a b) := by
      refine ContinuousOn.mul ?_ ?_
      · refine continuousOn_const.div ?_ (fun ξ hξ ↦ ?_)
        · exact ((continuousOn_pow 2).add continuousOn_const).sqrt
        · exact (Real.sqrt_pos.mpr (integrand_arg_pos hε hk hTc hξ hY hab)).ne'
      · refine Real.continuous_tanh.comp_continuousOn ?_
        exact (((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * T)
    exact (ContinuousOn.congr (g := Φ T) hcont fun ξ _ ↦
      bcsIntegrand_of_ne_zero kB hT.ne' Y ξ).intervalIntegrable
  have hΦ'_meas : AEStronglyMeasurable (Φ' T) (volume.restrict (Ι a b)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine continuousOn_const.div ?_ (fun ξ _ ↦ (pow_ne_zero 2 (Real.cosh_pos _).ne'))
    exact (Real.continuous_cosh.comp_continuousOn
      ((((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * T))).pow 2
  let M : ℝ := 1 / (2 * kB * (T / 2) ^ 2)
  have h_bound : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ t ∈ s, ‖Φ' t ξ‖ ≤ M := by
    filter_upwards with ξ _ t ht
    have ht0 : T / 2 < t := ht.1
    have hcosh : 1 ≤ Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2 := cosh_lower_bound
    rw [Real.norm_eq_abs]
    have hnonneg : 0 ≤ (1 / (2 * kB * t ^ 2)) /
        Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2 := by positivity
    dsimp [Φ']
    have heq_neg :
        (-(1 / (2 * kB * t ^ 2)) / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2) =
          -((1 / (2 * kB * t ^ 2)) / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2) :=
      neg_div _ _
    rw [heq_neg, abs_neg, abs_of_nonneg hnonneg]
    calc (1 / (2 * kB * t ^ 2)) / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2
        ≤ (1 / (2 * kB * t ^ 2)) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hcosh
      _ = 1 / (2 * kB * t ^ 2) := div_one _
      _ ≤ 1 / (2 * kB * (T / 2) ^ 2) := by gcongr
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) hs hΦ_meas hΦ_int hΦ'_meas h_bound intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ hξ t ht ↦ hdiff t ht ξ (uIoc_subset_uIcc hξ))
  have hint_eq :
      ∫ ξ in a..b, Φ' T ξ =
        -(1 / (2 * kB * T ^ 2)) *
          ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    dsimp [Φ']; ring
  have hgap : (fun t ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc t Y) =
      fun t ↦ (∫ ξ in a..b, Φ t ξ) - 1 / (U₀ * N₀) := by
    ext t; rfl
  rw [hgap]
  convert hmain.2.sub_const (1 / (U₀ * N₀)) using 1
  exact hint_eq.symm

/-- Right-hand derivative of `T ↦ F(T, Y)` at `T = 0` for `0 < Y` (`HasDerivWithinAt` on `Ici 0`;
Lemma 3.2, `W₂`). -/
theorem hasDerivWithinAt_gapF_fst_zero {ε kB ωD hPlanck N₀ U₀ Tc Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hY : 0 < Y) :
    HasDerivWithinAt (fun t ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc t Y) 0 (Ici 0) 0 := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have h_tendsto_deriv : Tendsto (fun t ↦
      -(1 / (2 * kB * t ^ 2)) *
        ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    set c : ℝ := Real.sqrt Y / (2 * kB)
    have hc : 0 < c := by positivity
    have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |-(1 / (2 * kB * t ^ 2)) *
          ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2| ≤
          (4 * (b - a) / (2 * kB)) * (Real.exp (-(2 * c / t)) / t ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Ioi] at ht
      have hint_nonneg : 0 ≤
          ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun ξ _ ↦ by positivity
      have hint_le : ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2 ≤
          ∫ ξ in a..b, 4 * Real.exp (-(2 * c / t)) := by
        refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const fun ξ _ ↦ ?_
        · refine ContinuousOn.intervalIntegrable ?_
          exact (continuousOn_const.div
            ((Real.continuous_cosh.comp_continuousOn
              ((((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * t))).pow 2)
            fun ξ _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')
        · have harg_ge : c / t ≤ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t) := by
            have hsq : Real.sqrt Y ≤ Real.sqrt (ξ ^ 2 + Y) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ])
            calc c / t = Real.sqrt Y / (2 * kB * t) := by dsimp [c]; ring
              _ ≤ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t) := by gcongr
          have hexp_ge : Real.exp (c / t) / 2 ≤
              Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) := by
            have h1 : Real.exp (c / t) / 2 ≤ Real.cosh (c / t) := by
              rw [Real.cosh_eq]
              linarith [Real.exp_pos (-(c / t))]
            have h2 : Real.cosh (c / t) ≤ Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) :=
              Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (div_pos hc ht).le,
                abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity))]; exact harg_ge)
            exact h1.trans h2
          have hsq_ge : (Real.exp (c / t) / 2) ^ 2 ≤
              Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2 := by
            gcongr
          calc 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2
              ≤ 1 / (Real.exp (c / t) / 2) ^ 2 :=
                one_div_le_one_div_of_le (by positivity) hsq_ge
            _ = 4 * Real.exp (-(2 * c / t)) := by
                rw [div_pow, one_div_div, Real.exp_neg, ← Real.exp_nat_mul]
                have hexp : Real.exp (↑(2 : ℕ) * (c / t)) = Real.exp (2 * c / t) := by
                  congr 1; push_cast; ring
                rw [hexp]; ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * kB * t ^ 2)),
        abs_of_nonneg hint_nonneg]
      calc (1 / (2 * kB * t ^ 2)) *
            ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2
          ≤ (1 / (2 * kB * t ^ 2)) * ((b - a) * (4 * Real.exp (-(2 * c / t)))) := by gcongr
        _ = (4 * (b - a) / (2 * kB)) * (Real.exp (-(2 * c / t)) / t ^ 2) := by ring
    have h_exp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * c / t)) / t ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hu : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
      have hexp : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-(2 * c * u))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun u : ℝ ↦ (2 * c * u) ^ 2 * Real.exp (-(2 * c * u)))
            atTop (𝓝 0) := by
          have hlin : Tendsto (fun u : ℝ ↦ 2 * c * u) atTop atTop :=
            Tendsto.const_mul_atTop (by positivity) tendsto_id
          exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hlin
        have h2 := h1.const_mul ((2 * c) ^ 2)⁻¹
        have hcongr : (fun u : ℝ ↦ u ^ 2 * Real.exp (-(2 * c * u))) =
            fun u ↦ ((2 * c) ^ 2)⁻¹ * ((2 * c * u) ^ 2 * Real.exp (-(2 * c * u))) := by
          ext u; field_simp [hc.ne']
        rw [hcongr]
        simpa using h2
      have hcomp := hexp.comp hu
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      dsimp [Function.comp_def]
      ring_nf
    have hnorm0 : Tendsto (fun t : ℝ ↦
        -(1 / (2 * kB * t ^ 2)) *
          ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h0 : Tendsto (fun t : ℝ ↦ (4 * (b - a) / (2 * kB)) *
          (Real.exp (-(2 * c / t)) / t ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using h_exp_lim.const_mul (4 * (b - a) / (2 * kB))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ hbound
      filter_upwards with t
      exact norm_nonneg _
    exact hnorm0
  have hcont_zero : ContinuousWithinAt (fun t ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc t Y) (Ioi 0) 0 := by
    have hint_lim : Tendsto (fun t : ℝ ↦ ∫ ξ in a..b, bcsIntegrand kB t Y ξ)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ ξ in a..b, bcsIntegrand kB 0 Y ξ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
        (bound := fun _ ↦ 1 / Real.sqrt Y) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [mem_Ioi] at ht
        have hcont : ContinuousOn (fun ξ ↦
            (1 / Real.sqrt (ξ ^ 2 + Y)) * Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)))
            (uIcc a b) := by
          refine ContinuousOn.mul ?_ ?_
          · exact continuousOn_const.div ((continuousOn_pow 2).add continuousOn_const).sqrt
              fun ξ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
          · exact Real.continuous_tanh.comp_continuousOn
              ((((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * t))
        refine ((hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).congr ?_
        filter_upwards with ξ
        exact (bcsIntegrand_of_ne_zero kB ht.ne' Y ξ).symm
      · filter_upwards [self_mem_nhdsWithin] with t ht
        filter_upwards with ξ _
        rw [mem_Ioi] at ht
        rw [bcsIntegrand_of_ne_zero kB ht.ne' Y ξ, Real.norm_eq_abs, abs_mul]
        have htanh_le : |Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t))| ≤ 1 := by
          have hpos : 0 ≤ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t) := by positivity
          rw [abs_of_nonneg (Real.tanh_nonneg hpos)]
          exact (Real.tanh_lt_one _).le
        have hinv_le : |1 / Real.sqrt (ξ ^ 2 + Y)| ≤ 1 / Real.sqrt Y := by
          rw [abs_of_nonneg (by positivity)]
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hY)
            (Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ]))
        calc |1 / Real.sqrt (ξ ^ 2 + Y)| * |Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t))|
            ≤ (1 / Real.sqrt Y) * 1 := mul_le_mul hinv_le htanh_le (abs_nonneg _) (by positivity)
          _ = 1 / Real.sqrt Y := mul_one _
      · filter_upwards with ξ _
        have hpos_arg : 0 < Real.sqrt (ξ ^ 2 + Y) / (2 * kB) :=
          div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
        have htanh : Tendsto (fun t : ℝ ↦ Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)))
            (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hlim : Tendsto (fun t : ℝ ↦ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t))
              (𝓝[>] (0 : ℝ)) atTop := by
            have heq : (fun t : ℝ ↦ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) =
                fun t ↦ (Real.sqrt (ξ ^ 2 + Y) / (2 * kB)) * t⁻¹ := by
              ext t; ring
            rw [heq]
            exact Tendsto.const_mul_atTop hpos_arg tendsto_inv_nhdsGT_zero
          exact Real.tendsto_tanh_atTop.comp hlim
        have hlim : Tendsto (fun t : ℝ ↦
            (1 / Real.sqrt (ξ ^ 2 + Y)) * Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)))
            (𝓝[>] (0 : ℝ)) (𝓝 ((1 / Real.sqrt (ξ ^ 2 + Y)) * 1)) :=
          htanh.const_mul (1 / Real.sqrt (ξ ^ 2 + Y))
        rw [mul_one] at hlim
        have hlim' : Tendsto (fun t : ℝ ↦ bcsIntegrand kB t Y ξ)
            (𝓝[>] (0 : ℝ)) (𝓝 (bcsIntegrand kB 0 Y ξ)) := by
          rw [bcsIntegrand_zero]
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact (bcsIntegrand_of_ne_zero kB (mem_Ioi.mp ht).ne' Y ξ).symm
        exact hlim'
    change Tendsto (fun t ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc t Y)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (gapF ε kB ωD hPlanck N₀ U₀ Tc 0 Y))
    simpa [gapF_def] using hint_lim.sub_const (1 / (U₀ * N₀))
  refine hasDerivWithinAt_Ici_of_tendsto_deriv ?_ hcont_zero self_mem_nhdsWithin ?_
  · intro t ht
    exact (hasDerivAt_gapF_fst_of_pos hε hk hN hU hTc hsmall ht
      hY.le).differentiableAt.differentiableWithinAt
  · refine h_tendsto_deriv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hasDerivAt_gapF_fst_of_pos hε hk hN hU hTc hsmall ht hY.le).deriv.symm

/-- Differentiability of `Y ↦ F(T, Y)` for `T > 0`, `Y ≥ 0` (including `(T, 0) ∈ W₃`). -/
theorem hasDerivAt_gapF_snd_of_pos {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 ≤ Y) :
    HasDerivAt (fun y ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc T y)
      ((1 / (2 * (2 * kB * T) ^ 3)) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          auxG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T))) Y := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have ha_pos : 0 < a := by positivity
  set δ : ℝ := a ^ 2 / 2
  have hδ : 0 < δ := by positivity
  set s : Set ℝ := Ioo (Y - δ) (Y + δ)
  have hs : s ∈ 𝓝 Y := IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩
  have hrad_pos : ∀ y ∈ s, ∀ ξ ∈ uIcc a b, 0 < ξ ^ 2 + y := by
    intro y hy ξ hξ
    rw [uIcc_of_le hab] at hξ
    have ha_le : a ^ 2 ≤ ξ ^ 2 := by
      have : a ≤ ξ := hξ.1
      nlinarith
    have h1 : Y - δ < y := hy.1
    have h2 : δ = a ^ 2 / 2 := rfl
    linarith
  let Φ : ℝ → ℝ → ℝ := fun y ξ ↦ bcsIntegrand kB T y ξ
  let Φ' : ℝ → ℝ → ℝ := fun y ξ ↦
    (1 / (2 * (2 * kB * T) ^ 3)) * auxG (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T))
  have hΦ_eq : ∀ y ∈ s, ∀ ξ ∈ uIcc a b,
      Φ y ξ = (1 / (2 * kB * T)) * tanhDiv (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) := by
    intro y hy ξ hξ
    have hr : 0 < Real.sqrt (ξ ^ 2 + y) := Real.sqrt_pos.mpr (hrad_pos y hy ξ hξ)
    have hη_ne : Real.sqrt (ξ ^ 2 + y) / (2 * kB * T) ≠ 0 := div_ne_zero hr.ne' (by positivity)
    dsimp [Φ]
    rw [bcsIntegrand_of_ne_zero kB hT.ne' y ξ, tanhDiv_of_ne_zero hη_ne]
    field_simp [hr.ne', hk.ne', hT.ne']
  have hdiff : ∀ y ∈ s, ∀ ξ ∈ uIcc a b, HasDerivAt (fun w ↦ Φ w ξ) (Φ' y ξ) y := by
    intro y hy ξ hξ
    have hr_sq : 0 < ξ ^ 2 + y := hrad_pos y hy ξ hξ
    have hr : 0 < Real.sqrt (ξ ^ 2 + y) := Real.sqrt_pos.mpr hr_sq
    have hη_ne : Real.sqrt (ξ ^ 2 + y) / (2 * kB * T) ≠ 0 := div_ne_zero hr.ne' (by positivity)
    have hcongr : (fun w ↦ Φ w ξ) =ᶠ[𝓝 y] fun w ↦
        (1 / (2 * kB * T)) * tanhDiv (Real.sqrt (ξ ^ 2 + w) / (2 * kB * T)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with w hw
      exact hΦ_eq w hw ξ hξ
    have hd_sum : HasDerivAt (fun w ↦ ξ ^ 2 + w) 1 y := by
      simpa using (hasDerivAt_id y).const_add (ξ ^ 2)
    have hd_sqrt : HasDerivAt (fun w ↦ Real.sqrt (ξ ^ 2 + w))
        (1 / (2 * Real.sqrt (ξ ^ 2 + y))) y :=
      hd_sum.sqrt hr_sq.ne'
    have hd_eta : HasDerivAt (fun w ↦ Real.sqrt (ξ ^ 2 + w) / (2 * kB * T))
        (1 / (2 * Real.sqrt (ξ ^ 2 + y)) / (2 * kB * T)) y :=
      hd_sqrt.div_const (2 * kB * T)
    have hd_tanhDiv : HasDerivAt tanhDiv
        ((Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) * auxG (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)))
        (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) := by
      have h0 := (contDiff_tanhDiv.differentiable (by simp)
        (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T))).hasDerivAt
      have heq : deriv tanhDiv (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) =
          (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) *
            auxG (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) := by
        rw [auxG_eq_dslope, dslope_of_ne _ hη_ne, slope_def_field, deriv_tanhDiv_zero, sub_zero,
          sub_zero, mul_div_cancel₀ _ hη_ne]
      rwa [heq] at h0
    have hd_comp := (hd_tanhDiv.comp y hd_eta).const_mul (1 / (2 * kB * T))
    refine hd_comp.congr_of_eventuallyEq hcongr |>.congr_deriv ?_
    dsimp [Φ']
    field_simp [hr.ne', hk.ne', hT.ne']
  have hΦ_meas : ∀ᶠ y in 𝓝 Y, AEStronglyMeasurable (Φ y) (volume.restrict (Ι a b)) := by
    filter_upwards [hs] with y hy
    have hcont : ContinuousOn (fun ξ ↦
        (1 / (2 * kB * T)) * tanhDiv (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T))) (uIcc a b) := by
      refine continuousOn_const.mul (contDiff_tanhDiv.continuous.comp_continuousOn ?_)
      exact (((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * T)
    refine ((hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
    exact (hΦ_eq y hy ξ (uIoc_subset_uIcc hξ)).symm
  have hΦ_int : IntervalIntegrable (Φ Y) volume a b := by
    have hcont : ContinuousOn (fun ξ ↦
        (1 / (2 * kB * T)) * tanhDiv (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T))) (uIcc a b) := by
      refine continuousOn_const.mul (contDiff_tanhDiv.continuous.comp_continuousOn ?_)
      exact (((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * T)
    exact (ContinuousOn.congr (g := Φ Y) hcont fun ξ hξ ↦
      hΦ_eq Y ⟨by linarith, by linarith⟩ ξ hξ).intervalIntegrable
  have hΦ'_meas : AEStronglyMeasurable (Φ' Y) (volume.restrict (Ι a b)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine continuousOn_const.mul (contDiff_auxG.continuous.comp_continuousOn ?_)
    exact (((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * T)
  have h_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ Ι a b, ∀ y ∈ s, ‖Φ' y ξ‖ ≤ C := by
    have hcontG :
        ContinuousOn (fun η ↦ |auxG η|)
          (Icc 0 (Real.sqrt (b ^ 2 + (Y + δ)) / (2 * kB * T))) :=
      (contDiff_auxG.continuous.abs).continuousOn
    obtain ⟨η₀, _, hη₀⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, le_refl 0, by positivity⟩ hcontG
    refine ⟨(1 / (2 * (2 * kB * T) ^ 3)) * |auxG η₀|, by positivity, fun ξ hξ y hy ↦ ?_⟩
    have hξu : ξ ∈ uIcc a b := uIoc_subset_uIcc hξ
    rw [uIcc_of_le hab] at hξu
    have hξ_le : ξ ^ 2 ≤ b ^ 2 := by
      have h0 : 0 ≤ a := ha_pos.le
      nlinarith [hξu.1, hξu.2]
    have harg_le : Real.sqrt (ξ ^ 2 + y) / (2 * kB * T) ≤
        Real.sqrt (b ^ 2 + (Y + δ)) / (2 * kB * T) := by
      gcongr
      exact hy.2.le
    have hmem_Icc : Real.sqrt (ξ ^ 2 + y) / (2 * kB * T) ∈
        Icc 0 (Real.sqrt (b ^ 2 + (Y + δ)) / (2 * kB * T)) := ⟨by positivity, harg_le⟩
    have hG_le := hη₀ hmem_Icc
    dsimp [Φ']
    change |(1 / (2 * (2 * kB * T) ^ 3)) * auxG (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T))| ≤
      (1 / (2 * (2 * kB * T) ^ 3)) * |auxG η₀|
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (2 * kB * T) ^ 3))]
    exact mul_le_mul_of_nonneg_left hG_le (by positivity)
  rcases h_bound with ⟨C, _, hC⟩
  have h_ae : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ y ∈ s, ‖Φ' y ξ‖ ≤ C :=
    Filter.Eventually.of_forall hC
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) hs hΦ_meas hΦ_int hΦ'_meas h_ae intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ hξ y hy ↦ hdiff y hy ξ (uIoc_subset_uIcc hξ))
  have hint_eq :
      ∫ ξ in a..b, Φ' Y ξ =
        (1 / (2 * (2 * kB * T) ^ 3)) *
          ∫ ξ in a..b, auxG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) := by
    rw [← intervalIntegral.integral_const_mul]
  have hgap : (fun y ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc T y) =
      fun y ↦ (∫ ξ in a..b, Φ y ξ) - 1 / (U₀ * N₀) := by
    ext y; rfl
  rw [hgap]
  convert hmain.2.sub_const (1 / (U₀ * N₀)) using 1
  exact hint_eq.symm

/-- Differentiability of `Y ↦ F(0, Y)` for `0 < Y` (Lemma 3.2, `W₂`). -/
theorem hasDerivAt_gapF_snd_zero {ε kB ωD hPlanck N₀ U₀ Tc Y : ℝ}
    (hY : 0 < Y) :
    HasDerivAt (fun y ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc 0 y)
      (-(1 / 2) * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        1 / (Real.sqrt (ξ ^ 2 + Y)) ^ 3) Y := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  set s : Set ℝ := Ioo (Y / 2) (2 * Y)
  have hs : s ∈ 𝓝 Y := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hY, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun y ξ ↦ 1 / Real.sqrt (ξ ^ 2 + y)
  let Φ' : ℝ → ℝ → ℝ := fun y ξ ↦ -(1 / 2) * (1 / Real.sqrt (ξ ^ 2 + y) ^ 3)
  have hrad_pos : ∀ y ∈ s, ∀ ξ : ℝ, 0 < ξ ^ 2 + y := fun y hy ξ ↦ by
    have hy0 : 0 < y := lt_trans (half_pos hY) hy.1
    positivity
  have hdiff : ∀ y ∈ s, ∀ ξ ∈ uIcc a b, HasDerivAt (fun w ↦ Φ w ξ) (Φ' y ξ) y := by
    intro y hy ξ _
    have hr_sq : 0 < ξ ^ 2 + y := hrad_pos y hy ξ
    have hr : 0 < Real.sqrt (ξ ^ 2 + y) := Real.sqrt_pos.mpr hr_sq
    have hd_sum : HasDerivAt (fun w ↦ ξ ^ 2 + w) 1 y := by
      simpa using (hasDerivAt_id y).const_add (ξ ^ 2)
    have hd_sqrt : HasDerivAt (fun w ↦ Real.sqrt (ξ ^ 2 + w))
        (1 / (2 * Real.sqrt (ξ ^ 2 + y))) y :=
      hd_sum.sqrt hr_sq.ne'
    have hd_inv : HasDerivAt (fun w ↦ 1 / Real.sqrt (ξ ^ 2 + w))
        (-(1 / (2 * Real.sqrt (ξ ^ 2 + y))) / Real.sqrt (ξ ^ 2 + y) ^ 2) y := by
      simpa [one_div] using hd_sqrt.fun_inv hr.ne'
    refine hd_inv.congr_deriv ?_
    dsimp [Φ']
    have hsq : Real.sqrt (ξ ^ 2 + y) ^ 2 = ξ ^ 2 + y := Real.sq_sqrt hr_sq.le
    field_simp [hr.ne']
  have hΦ_meas : ∀ᶠ y in 𝓝 Y, AEStronglyMeasurable (Φ y) (volume.restrict (Ι a b)) := by
    filter_upwards [hs] with y hy
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    exact continuousOn_const.div ((continuousOn_pow 2).add continuousOn_const).sqrt
      fun ξ _ ↦ (Real.sqrt_pos.mpr (hrad_pos y hy ξ)).ne'
  have hΦ_int : IntervalIntegrable (Φ Y) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.div ((continuousOn_pow 2).add continuousOn_const).sqrt
      fun ξ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hΦ'_meas : AEStronglyMeasurable (Φ' Y) (volume.restrict (Ι a b)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine continuousOn_const.mul (continuousOn_const.div
      ((((continuousOn_pow 2).add continuousOn_const).sqrt).pow 3)
      fun ξ _ ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne')
  let M : ℝ := (1 / 2) * (1 / Real.sqrt (Y / 2) ^ 3)
  have h_bound : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ y ∈ s, ‖Φ' y ξ‖ ≤ M := by
    filter_upwards with ξ _ y hy
    have hle : Real.sqrt (Y / 2) ≤ Real.sqrt (ξ ^ 2 + y) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ, hy.1])
    have hpow : Real.sqrt (Y / 2) ^ 3 ≤ Real.sqrt (ξ ^ 2 + y) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 3
    have hr_pos : 0 < Real.sqrt (ξ ^ 2 + y) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (half_pos hY) (by linarith [sq_nonneg ξ, hy.1]))
    dsimp [Φ']
    have heq_neg :
        (-(1 / 2 : ℝ) * (1 / Real.sqrt (ξ ^ 2 + y) ^ 3)) =
          -((1 / 2 : ℝ) * (1 / Real.sqrt (ξ ^ 2 + y) ^ 3)) := by ring
    change |-(1 / 2) * (1 / Real.sqrt (ξ ^ 2 + y) ^ 3)| ≤ M
    rw [heq_neg, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < (1 / 2 : ℝ)),
      abs_of_pos (by positivity : 0 < 1 / Real.sqrt (ξ ^ 2 + y) ^ 3)]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (pow_pos (Real.sqrt_pos.mpr (half_pos hY)) 3) hpow)
      (by positivity)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) hs hΦ_meas hΦ_int hΦ'_meas h_bound intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ hξ y hy ↦ hdiff y hy ξ (uIoc_subset_uIcc hξ))
  have hint_eq : ∫ ξ in a..b, Φ' Y ξ = -(1 / 2) * ∫ ξ in a..b, 1 / Real.sqrt (ξ ^ 2 + Y) ^ 3 := by
    rw [← intervalIntegral.integral_const_mul]
  have hgap : (fun y ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc 0 y) =
      fun y ↦ (∫ ξ in a..b, Φ y ξ) - 1 / (U₀ * N₀) := by
    ext y
    simp only [gapF_def]
    congr 1
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    exact bcsIntegrand_zero kB y ξ
  rw [hgap]
  convert hmain.2.sub_const (1 / (U₀ * N₀)) using 1
  exact hint_eq.symm

/-- Formula for `\partial_T F(T, Y)` on `W \ W₂` (`T > 0`, `Y ≥ 0`; Lemma 3.2). -/
theorem partialFst_gapF_of_mem {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 ≤ Y) :
    partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (T, Y) =
      -(1 / (2 * kB * T ^ 2)) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2 :=
  (hasDerivAt_gapF_fst_of_pos hε hk hN hU hTc hsmall hT hY).deriv

/-- Formula for `\partial_Y F(T, Y)` on `W \ W₂` (`T > 0`, `Y ≥ 0`; Lemma 3.2). -/
theorem partialSnd_gapF_of_mem {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 ≤ Y) :
    partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (T, Y) =
      (1 / (2 * (2 * kB * T) ^ 3)) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          auxG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) :=
  (hasDerivAt_gapF_snd_of_pos hε hk hN hU hTc hsmall hT hY).deriv

/-- Formula for `\partial_Y F(0, Y)` on `W₂` (`0 < Y`; Lemma 3.2). -/
theorem partialSnd_gapF_zero {ε kB ωD hPlanck N₀ U₀ Tc Y : ℝ}
    (hY : 0 < Y) :
    partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (0, Y) =
      -(1 / 2) * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        1 / (Real.sqrt (ξ ^ 2 + Y)) ^ 3 :=
  (hasDerivAt_gapF_snd_zero hY).deriv

/-! ### 2. Strict negativity on `W \ W₂` (Lemma 3.3) -/

/-- Lemma 3.3 (part 1): `\partial_T F(T, Y) < 0` on `W \ W₂` (`T > 0`, `Y ≥ 0`). -/
theorem partialFst_gapF_neg {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 ≤ Y) :
    partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (T, Y) < 0 := by
  rw [partialFst_gapF_of_mem hε hk hN hU hTc hsmall hT hY]
  have hab : 2 * kB * Tc * ε < hbar hPlanck * ωD :=
    aux_interval_bounds hε hk hN hU hTc hsmall
  have hint_pos : 0 < ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
      1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2 := by
    refine intervalIntegral.integral_pos hab ?_ (fun ξ _ ↦ by positivity)
      ⟨2 * kB * Tc * ε, left_mem_Icc.mpr hab.le, by positivity⟩
    refine continuousOn_const.div ?_ (fun ξ _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')
    exact (Real.continuous_cosh.comp_continuousOn
      ((((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * T))).pow 2
  have hcoef : -(1 / (2 * kB * T ^ 2)) < 0 := by
    rw [neg_lt_zero]
    positivity
  exact mul_neg_of_neg_of_pos hcoef hint_pos

/-- Lemma 3.3 (part 2): `\partial_Y F(T, Y) < 0` on `W \ W₂` (`T > 0`, `Y ≥ 0`). -/
theorem partialSnd_gapF_neg {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 ≤ Y) :
    partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (T, Y) < 0 := by
  rw [partialSnd_gapF_of_mem hε hk hN hU hTc hsmall hT hY]
  have hab : 2 * kB * Tc * ε < hbar hPlanck * ωD :=
    aux_interval_bounds hε hk hN hU hTc hsmall
  have hint_neg : ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
      auxG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) < 0 := by
    rw [← neg_pos, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_pos hab ?_
      (fun ξ _ ↦ neg_nonneg.mpr (auxG_neg _).le)
      ⟨2 * kB * Tc * ε, left_mem_Icc.mpr hab.le, neg_pos.mpr (auxG_neg _)⟩
    refine (contDiff_auxG.continuous.neg).comp_continuousOn ?_
    exact (((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * T)
  have hcoef : 0 < 1 / (2 * (2 * kB * T) ^ 3) := by positivity
  exact mul_neg_of_pos_of_neg hcoef hint_neg

/-- Strictly negative `\partial_Y F(0, Y) < 0` on `W₂` (`0 < Y`), used in Lemma 5.2. -/
theorem partialSnd_gapF_zero_neg {ε kB ωD hPlanck N₀ U₀ Tc Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hY : 0 < Y) :
    partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (0, Y) < 0 := by
  rw [partialSnd_gapF_zero hY]
  have hab : 2 * kB * Tc * ε < hbar hPlanck * ωD :=
    aux_interval_bounds hε hk hN hU hTc hsmall
  have hint_pos : 0 < ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
      1 / (Real.sqrt (ξ ^ 2 + Y)) ^ 3 := by
    refine intervalIntegral.integral_pos hab ?_ (fun ξ _ ↦ by positivity)
      ⟨2 * kB * Tc * ε, left_mem_Icc.mpr hab.le, by positivity⟩
    refine continuousOn_const.div
      ((((continuousOn_pow 2).add continuousOn_const).sqrt).pow 3)
      fun ξ _ ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_neg_of_neg_of_pos (by norm_num) hint_pos

end Papers.arxiv_0808_3438
