/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_0808_3438.AuxiliaryHyperbolic
public import Papers.arxiv_0808_3438.Defs
public import Papers.arxiv_0808_3438.FirstPartials
public import Papers.arxiv_0808_3438.GapContinuity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Existence, `C^1` Regularity, and Monotonicity of the BCS Squared Gap Function

This module formalizes the first half of Section 5 (Lemma 5.2, Eq. (5.2),
Lemma 5.3, and the monotonicity lemma) of Shuji Watanabe's paper *A mathematical proof that
the transition to a superconducting state is a second-order phase transition* (`arXiv:0808.3438v1`,
`main.tex`).

## Main declarations

* `Papers.«arxiv-0808.3438».gapRoot`: the unique nonnegative squared gap solution `f(T)` on
  `[0, T_c]` to `F(T, f(T)) = 0`, extended by `0` outside `[0, T_c]`.
* `Papers.«arxiv-0808.3438».gapRoot_nonneg`,
  `Papers.«arxiv-0808.3438».gapRoot_lt_two_deltaZero_sq`,
  `Papers.«arxiv-0808.3438».gapF_gapRoot`,
  `Papers.«arxiv-0808.3438».gapRoot_eq_of_solve`,
  `Papers.«arxiv-0808.3438».gapRoot_zero`,
  `Papers.«arxiv-0808.3438».gapRoot_Tc`,
  `Papers.«arxiv-0808.3438».gapRoot_pos`,
  `Papers.«arxiv-0808.3438».gapRoot_lt_deltaGap_sq`: pointwise bounds, boundary values, and
  uniqueness on `[0, T_c]`.
* `Papers.«arxiv-0808.3438».continuousOn_gapRoot`,
  `Papers.«arxiv-0808.3438».existsUnique_continuousOn_gapRoot`: Lemma 5.2.
* `Papers.«arxiv-0808.3438».hasDerivAt_gapRoot_Ioo`,
  `Papers.«arxiv-0808.3438».gapRoot_deriv_formula`,
  `Papers.«arxiv-0808.3438».hasDerivWithinAt_gapRoot_zero`,
  `Papers.«arxiv-0808.3438».hasDerivWithinAt_gapRoot_Tc`,
  `Papers.«arxiv-0808.3438».contDiffOn_one_gapRoot`,
  `Papers.«arxiv-0808.3438».gapRoot_deriv_Tc`,
  `Papers.«arxiv-0808.3438».gapRoot_deriv_Tc_neg`: Eq. (5.2) and Lemma 5.3
  (`f \in C^1([0, T_c])`, `f'(0) = 0`, and explicit negative formula for `f'(T_c)`).
* `Papers.«arxiv-0808.3438».strictAntiOn_gapRoot`: strict monotonicity of `f` on `[0, T_c]`
  (Section 5 monotonicity lemma).

## Source correspondence

* `main.tex` §5 (Lemma 5.2, Eq. (5.2), Lemma 5.3, and
  the following monotonicity lemma).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_0808_3438

/-! ### 1. Definition, slice monotonicity, existence, and uniqueness (Lemma 5.2, part 1) -/

/-- The squared gap function `f(T) = \Delta(T)^2` solving `F(T, f(T)) = 0` in `[0, 2 \Delta_0^2)`
for `T \in [0, T_c]`, and `0` outside `[0, T_c]`. -/
noncomputable def gapRoot (ε kB ωD hPlanck N₀ U₀ Tc T : ℝ) : ℝ :=
  if T ∈ Icc 0 Tc then
    Classical.epsilon fun y ↦
      0 ≤ y ∧ y < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 ∧
        gapF ε kB ωD hPlanck N₀ U₀ Tc T y = 0
  else 0

/-- Outside `[0, T_c]`, `gapRoot` takes the fallback value `0`. -/
theorem gapRoot_of_not_mem {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ} (hT : T ∉ Icc 0 Tc) :
    gapRoot ε kB ωD hPlanck N₀ U₀ Tc T = 0 := by
  simp [gapRoot, hT]

private lemma deltaGap_sq_lt_two_deltaZero_sq {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 := by
  have hΔ : 0 < deltaGap ε kB ωD hPlanck N₀ U₀ Tc :=
    deltaGap_pos hε hk hN hU hTc hsmall
  have hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀ := deltaZero_pos hω hh hN hU
  have hlt : deltaGap ε kB ωD hPlanck N₀ U₀ Tc < deltaZero ωD hPlanck N₀ U₀ :=
    deltaGap_lt_deltaZero hε hk hω hh hN hU hTc hsmall
  have hsq : deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2 < deltaZero ωD hPlanck N₀ U₀ ^ 2 := by
    nlinarith
  linarith [sq_pos_of_pos hΔ₀]

private lemma mem_domainW_of_Icc_of_pos {ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hTc : 0 < Tc) (hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀)
    (hT : T ∈ Icc 0 Tc) (hY0 : 0 < Y) (hY2 : Y < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) :
    (T, Y) ∈ domainW ωD hPlanck N₀ U₀ Tc := by
  rw [mem_domainW_iff hTc hΔ₀]
  rcases eq_or_lt_of_le hT.1 with rfl | hTpos
  · exact Or.inr ⟨rfl, hY0, hY2⟩
  · exact Or.inl ⟨hTpos, hT.2, hY0.le, hY2⟩

private lemma continuousOn_gapF_zero_Ici {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (fun y ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc 0 y) (Ici 0) := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have ha_pos : 0 < a := by positivity
  intro y hy
  have h_tendsto : Tendsto (fun w : ℝ ↦ ∫ ξ in a..b, bcsIntegrand kB 0 w ξ)
      (𝓝[Ici 0] y) (𝓝 (∫ ξ in a..b, bcsIntegrand kB 0 y ξ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (bound := fun _ ↦ 1 / a) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hcont : ContinuousOn (fun ξ ↦ 1 / Real.sqrt (ξ ^ 2 + w)) (uIcc a b) :=
        continuousOn_const.div ((continuousOn_pow 2).add continuousOn_const).sqrt
          fun ξ hξ ↦ (Real.sqrt_pos.mpr (integrand_arg_pos hε hk hTc hξ hw hab)).ne'
      refine ((hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).congr ?_
      filter_upwards with ξ
      exact (bcsIntegrand_zero kB w ξ).symm
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards with ξ hξ
      have hξu : ξ ∈ uIcc a b := uIoc_subset_uIcc hξ
      rw [uIcc_of_le hab] at hξu
      have hrad : a ^ 2 ≤ ξ ^ 2 + w := by nlinarith [hξu.1, mem_Ici.mp hw]
      have hsq : a ≤ Real.sqrt (ξ ^ 2 + w) := by
        simpa [Real.sqrt_sq ha_pos.le] using Real.sqrt_le_sqrt hrad
      rw [bcsIntegrand_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le ha_pos hsq
    · filter_upwards with ξ hξ
      have hrad : 0 < ξ ^ 2 + y := integrand_arg_pos hε hk hTc (uIoc_subset_uIcc hξ) hy hab
      have hcont : ContinuousAt (fun w : ℝ ↦ 1 / Real.sqrt (ξ ^ 2 + w)) y :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id).sqrt
          (Real.sqrt_pos.mpr hrad).ne'
      have hlim := tendsto_nhdsWithin_of_tendsto_nhds (s := Ici 0) hcont.tendsto
      simpa [bcsIntegrand_zero] using hlim
  change ContinuousWithinAt (fun w ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc 0 w) (Ici 0) y
  rw [ContinuousWithinAt]
  simpa [gapF_def] using h_tendsto.sub_const (1 / (U₀ * N₀))

private lemma strictAntiOn_gapF_snd_Ici {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 ≤ T) :
    StrictAntiOn (fun y ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc T y) (Ici 0) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun y ↦ partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (0, y))
      (convex_Ici 0) (continuousOn_gapF_zero_Ici hε hk hN hU hTc hsmall) ?_ ?_
    · intro y hy
      rw [interior_Ici] at hy
      rw [partialSnd_gapF_zero hy]
      exact (hasDerivAt_gapF_snd_zero hy).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact partialSnd_gapF_zero_neg hε hk hN hU hTc hsmall hy
  · refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun y ↦ partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (T, y))
      (convex_Ici 0) ?_ ?_ ?_
    · intro y hy
      exact (hasDerivAt_gapF_snd_of_pos hε hk hN hU hTc hsmall
        hTpos hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [partialSnd_gapF_of_mem hε hk hN hU hTc hsmall hTpos hy.le]
      exact (hasDerivAt_gapF_snd_of_pos hε hk hN hU hTc hsmall hTpos hy.le).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact partialSnd_gapF_neg hε hk hN hU hTc hsmall hTpos hy.le

private lemma gapF_Ioo_zero_pos {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Ioo 0 Tc) :
    0 < gapF ε kB ωD hPlanck N₀ U₀ Tc T 0 := by
  have hTc : 0 < Tc := hTc_def.1
  have hanti : StrictAntiOn (fun t ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc t 0) (Ioi 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun t ↦ partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (t, 0))
      (convex_Ioi 0) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_gapF_fst_of_pos hε hk hN hU hTc hsmall ht
        le_rfl).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [partialFst_gapF_of_mem hε hk hN hU hTc hsmall ht le_rfl]
      exact (hasDerivAt_gapF_fst_of_pos hε hk hN hU hTc hsmall ht le_rfl).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact partialFst_gapF_neg hε hk hN hU hTc hsmall ht le_rfl
  have hlt := hanti hT.1 hTc hT.2
  dsimp only at hlt
  rwa [gapF_Tc_zero hε hk hω hh hTc_def] at hlt

private lemma gapF_Ioc_deltaGap_sq_neg {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Ioc 0 Tc) :
    gapF ε kB ωD hPlanck N₀ U₀ Tc T (deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2) < 0 := by
  set Δ : ℝ := deltaGap ε kB ωD hPlanck N₀ U₀ Tc
  have hΔ : 0 < Δ := deltaGap_pos hε hk hN hU hTc hsmall
  have hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀ := deltaZero_pos hω hh hN hU
  have hΔ_bound : Δ ^ 2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 :=
    deltaGap_sq_lt_two_deltaZero_sq hε hk hω hh hN hU hTc hsmall
  have hcont : ContinuousOn (fun t ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc t (Δ ^ 2)) (Icc 0 Tc) := by
    refine (continuousOn_gapF_W hε hk hω hh hN hU hTc hsmall).comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ?_
    exact mem_domainW_of_Icc_of_pos hTc hΔ₀ ht (sq_pos_of_pos hΔ) hΔ_bound
  have hanti : StrictAntiOn (fun t ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc t (Δ ^ 2)) (Icc 0 Tc) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun t ↦
        partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (t, Δ ^ 2))
      (convex_Icc 0 Tc) hcont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      rw [partialFst_gapF_of_mem hε hk hN hU hTc hsmall ht.1 (sq_nonneg Δ)]
      exact (hasDerivAt_gapF_fst_of_pos hε hk hN hU hTc hsmall ht.1
        (sq_nonneg Δ)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact partialFst_gapF_neg hε hk hN hU hTc hsmall ht.1 (sq_nonneg Δ)
  have hlt := hanti (left_mem_Icc.mpr hTc.le) ⟨hT.1.le, hT.2⟩ hT.1
  dsimp only at hlt
  rwa [gapF_zero_eq_zero hε hk hω hh hN hU hTc hsmall] at hlt

private lemma exists_gapRoot_spec {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Icc 0 Tc) :
    ∃ y : ℝ, 0 ≤ y ∧ y < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 ∧
      gapF ε kB ωD hPlanck N₀ U₀ Tc T y = 0 := by
  have hTc : 0 < Tc := hTc_def.1
  set Δ : ℝ := deltaGap ε kB ωD hPlanck N₀ U₀ Tc
  have hΔ : 0 < Δ := deltaGap_pos hε hk hN hU hTc hsmall
  have hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀ := deltaZero_pos hω hh hN hU
  have hΔ_bound : Δ ^ 2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 :=
    deltaGap_sq_lt_two_deltaZero_sq hε hk hω hh hN hU hTc hsmall
  rcases eq_or_lt_of_le hT.1 with rfl | hTpos
  · exact ⟨Δ ^ 2, sq_nonneg Δ, hΔ_bound, gapF_zero_eq_zero hε hk hω hh hN hU hTc hsmall⟩
  · rcases eq_or_lt_of_le hT.2 with rfl | hTlt
    · exact ⟨0, le_rfl, by positivity, gapF_Tc_zero hε hk hω hh hTc_def⟩
    · have hcont : ContinuousOn (fun y ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc T y) (Icc 0 (Δ ^ 2)) :=
        fun y hy ↦ (hasDerivAt_gapF_snd_of_pos hε hk hN hU hTc hsmall
          hTpos hy.1).continuousAt.continuousWithinAt
      have hpos : 0 < gapF ε kB ωD hPlanck N₀ U₀ Tc T 0 :=
        gapF_Ioo_zero_pos hε hk hω hh hN hU hTc_def hsmall ⟨hTpos, hTlt⟩
      have hneg : gapF ε kB ωD hPlanck N₀ U₀ Tc T (Δ ^ 2) < 0 :=
        gapF_Ioc_deltaGap_sq_neg hε hk hω hh hN hU hTc hsmall ⟨hTpos, hTlt.le⟩
      obtain ⟨y, hy_mem, hy_eq⟩ :=
        intermediate_value_Ioo' (sq_nonneg Δ) hcont ⟨hneg, hpos⟩
      exact ⟨y, hy_mem.1.le, hy_mem.2.trans hΔ_bound, hy_eq⟩

private lemma gapRoot_spec {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Icc 0 Tc) :
    0 ≤ gapRoot ε kB ωD hPlanck N₀ U₀ Tc T ∧
      gapRoot ε kB ωD hPlanck N₀ U₀ Tc T < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 ∧
      gapF ε kB ωD hPlanck N₀ U₀ Tc T (gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) = 0 := by
  have hex := exists_gapRoot_spec hε hk hω hh hN hU hTc_def hsmall hT
  rw [gapRoot, ite_eq_left_of_eq_true _ _ (eq_true hT)]
  exact Classical.epsilon_spec hex

/-- Nonnegativity of `gapRoot` on `[0, T_c]`. -/
theorem gapRoot_nonneg {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Icc 0 Tc) :
    0 ≤ gapRoot ε kB ωD hPlanck N₀ U₀ Tc T :=
  (gapRoot_spec hε hk hω hh hN hU hTc_def hsmall hT).1

/-- Upper bound `gapRoot ... T < 2 \Delta_0^2` on `[0, T_c]`. -/
theorem gapRoot_lt_two_deltaZero_sq {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Icc 0 Tc) :
    gapRoot ε kB ωD hPlanck N₀ U₀ Tc T < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 :=
  (gapRoot_spec hε hk hω hh hN hU hTc_def hsmall hT).2.1

/-- `gapRoot` solves the gap equation `F(T, f(T)) = 0` for all `T \in [0, T_c]`. -/
theorem gapF_gapRoot {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Icc 0 Tc) :
    gapF ε kB ωD hPlanck N₀ U₀ Tc T (gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) = 0 :=
  (gapRoot_spec hε hk hω hh hN hU hTc_def hsmall hT).2.2

/-- Uniqueness of the nonnegative root of `y \mapsto F(T, y)` for any `T \in [0, T_c]`. -/
theorem gapRoot_eq_of_solve {ε kB ωD hPlanck N₀ U₀ Tc T y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Icc 0 Tc) (hy : 0 ≤ y) (hsolve : gapF ε kB ωD hPlanck N₀ U₀ Tc T y = 0) :
    y = gapRoot ε kB ωD hPlanck N₀ U₀ Tc T := by
  have hanti := strictAntiOn_gapF_snd_Ici hε hk hN hU hTc_def.1 hsmall hT.1
  have hf := gapF_gapRoot hε hk hω hh hN hU hTc_def hsmall hT
  have hf_nn := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT
  exact hanti.injOn hy hf_nn (hsolve.trans hf.symm)

/-- Boundary value `f(0) = \Delta^2`. -/
theorem gapRoot_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    gapRoot ε kB ωD hPlanck N₀ U₀ Tc 0 = deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2 := by
  have hTc : 0 < Tc := hTc_def.1
  exact (gapRoot_eq_of_solve hε hk hω hh hN hU hTc_def hsmall (left_mem_Icc.mpr hTc.le)
    (sq_nonneg _) (gapF_zero_eq_zero hε hk hω hh hN hU hTc hsmall)).symm

/-- Boundary value `f(T_c) = 0`. -/
theorem gapRoot_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    gapRoot ε kB ωD hPlanck N₀ U₀ Tc Tc = 0 := by
  have hTc : 0 < Tc := hTc_def.1
  exact (gapRoot_eq_of_solve hε hk hω hh hN hU hTc_def hsmall (right_mem_Icc.mpr hTc.le)
    le_rfl (gapF_Tc_zero hε hk hω hh hTc_def)).symm

/-- Strict positivity `0 < f(T)` for `T \in (0, T_c)`. -/
theorem gapRoot_pos {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Ioo 0 Tc) :
    0 < gapRoot ε kB ωD hPlanck N₀ U₀ Tc T := by
  have hT_icc : T ∈ Icc 0 Tc := ⟨hT.1.le, hT.2.le⟩
  have hnn := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT_icc
  refine lt_of_le_of_ne hnn ?_
  intro heq
  have hf := gapF_gapRoot hε hk hω hh hN hU hTc_def hsmall hT_icc
  rw [← heq] at hf
  exact (gapF_Ioo_zero_pos hε hk hω hh hN hU hTc_def hsmall hT).ne' hf

/-- Strict upper bound `f(T) < \Delta^2` for `T \in (0, T_c]`. -/
theorem gapRoot_lt_deltaGap_sq {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Ioc 0 Tc) :
    gapRoot ε kB ωD hPlanck N₀ U₀ Tc T < deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2 := by
  have hT_icc : T ∈ Icc 0 Tc := ⟨hT.1.le, hT.2⟩
  have hanti := strictAntiOn_gapF_snd_Ici hε hk hN hU hTc_def.1 hsmall hT.1.le
  have hlt : gapF ε kB ωD hPlanck N₀ U₀ Tc T (deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2) <
      gapF ε kB ωD hPlanck N₀ U₀ Tc T (gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) := by
    rw [gapF_gapRoot hε hk hω hh hN hU hTc_def hsmall hT_icc]
    exact gapF_Ioc_deltaGap_sq_neg hε hk hω hh hN hU hTc_def.1 hsmall hT
  by_contra! hge
  exact absurd hlt (not_lt_of_ge (hanti.antitoneOn (sq_nonneg _)
    (gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT_icc) hge))

/-- Closed upper bound `f(T) \leq \Delta^2` for `T \in [0, T_c]`. -/
theorem gapRoot_le_deltaGap_sq {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Icc 0 Tc) :
    gapRoot ε kB ωD hPlanck N₀ U₀ Tc T ≤ deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2 := by
  rcases eq_or_lt_of_le hT.1 with rfl | hTpos
  · rw [gapRoot_zero hε hk hω hh hN hU hTc_def hsmall]
  · exact (gapRoot_lt_deltaGap_sq hε hk hω hh hN hU hTc_def hsmall ⟨hTpos, hT.2⟩).le

/-- Graph points `(T, f(T))` lie in `W` for all `T \in [0, T_c]`. -/
theorem pair_gapRoot_mem_domainW {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Icc 0 Tc) :
    (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) ∈ domainW ωD hPlanck N₀ U₀ Tc := by
  have hTc : 0 < Tc := hTc_def.1
  have hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀ := deltaZero_pos hω hh hN hU
  rw [mem_domainW_iff hTc hΔ₀]
  rcases eq_or_lt_of_le hT.1 with rfl | hTpos
  · refine Or.inr ⟨rfl, ?_, ?_⟩
    · rw [gapRoot_zero hε hk hω hh hN hU hTc_def hsmall]
      exact sq_pos_of_pos (deltaGap_pos hε hk hN hU hTc hsmall)
    · exact gapRoot_lt_two_deltaZero_sq hε hk hω hh hN hU hTc_def hsmall hT
  · exact Or.inl ⟨hTpos, hT.2, gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT,
      gapRoot_lt_two_deltaZero_sq hε hk hω hh hN hU hTc_def hsmall hT⟩

/-- Graph points `(T, f(T))` lie in the open interior `W_1` for all `T \in (0, T_c)`. -/
theorem pair_gapRoot_mem_domainW₁ {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Ioo 0 Tc) :
    (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) ∈ domainW₁ ωD hPlanck N₀ U₀ Tc := by
  have hT_icc : T ∈ Icc 0 Tc := ⟨hT.1.le, hT.2.le⟩
  rw [mem_domainW₁]
  exact ⟨hT.1, hT.2, gapRoot_pos hε hk hω hh hN hU hTc_def hsmall hT,
    gapRoot_lt_two_deltaZero_sq hε hk hω hh hN hU hTc_def hsmall hT_icc⟩

/-! ### 2. Continuity on `[0, T_c]` and packaged Lemma 5.2 -/

/-- Lemma 5.2 (continuity): `gapRoot` is continuous on `[0, T_c]`. -/
theorem continuousOn_gapRoot {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) := by
  have hTc : 0 < Tc := hTc_def.1
  have hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀ := deltaZero_pos hω hh hN hU
  have hF_cont := continuousOn_gapF_W hε hk hω hh hN hU hTc hsmall
  let f : ℝ → ℝ := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  intro T hT
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro η hη
  have hy₀_nn : 0 ≤ f T := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT
  have hy₀_lt : f T < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 :=
    gapRoot_lt_two_deltaZero_sq hε hk hω hh hN hU hTc_def hsmall hT
  have hy₀_eq : gapF ε kB ωD hPlanck N₀ U₀ Tc T (f T) = 0 :=
    gapF_gapRoot hε hk hω hh hN hU hTc_def hsmall hT
  have h_upper : ∀ᶠ T' in 𝓝[Icc 0 Tc] T, f T' < f T + η := by
    let y₂ : ℝ := min (f T + η / 2) ((f T + 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) / 2)
    have hy₂_gt : f T < y₂ := lt_min (by linarith) (by linarith)
    have hy₂_pos : 0 < y₂ := lt_of_le_of_lt hy₀_nn hy₂_gt
    have hy₂_lt : y₂ < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hF_neg : gapF ε kB ωD hPlanck N₀ U₀ Tc T y₂ < 0 := by
      have hanti := strictAntiOn_gapF_snd_Ici hε hk hN hU hTc hsmall hT.1
      simpa [hy₀_eq] using hanti hy₀_nn hy₂_pos.le hy₂_gt
    have hcont_y₂ : ContinuousWithinAt (fun t ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc t y₂)
        (Icc 0 Tc) T :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun t (ht : t ∈ Icc 0 Tc) ↦ mem_domainW_of_Icc_of_pos hTc hΔ₀ ht hy₂_pos hy₂_lt) T hT
    filter_upwards [hcont_y₂.eventually (Iio_mem_nhds hF_neg), self_mem_nhdsWithin] with T' hFT' hT'
    have hanti' := strictAntiOn_gapF_snd_Ici hε hk hN hU hTc hsmall hT'.1
    have hFT'_eq : gapF ε kB ωD hPlanck N₀ U₀ Tc T' (f T') = 0 :=
      gapF_gapRoot hε hk hω hh hN hU hTc_def hsmall hT'
    have hfT'_lt : f T' < y₂ := by
      by_contra! hge
      have hle := hanti'.antitoneOn hy₂_pos.le
        (gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT') hge
      rw [hFT'_eq] at hle
      linarith [mem_Iio.mp hFT']
    exact lt_of_lt_of_le hfT'_lt ((min_le_left _ _).trans (by linarith))
  have h_lower : ∀ᶠ T' in 𝓝[Icc 0 Tc] T, f T - η < f T' := by
    rcases eq_or_lt_of_le hy₀_nn with hy₀_zero | hy₀_pos
    · filter_upwards [self_mem_nhdsWithin] with T' hT'
      have hnn := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT'
      linarith
    · let y₁ : ℝ := max (f T / 2) (f T - η / 2)
      have hy₁_pos : 0 < y₁ := lt_of_lt_of_le (half_pos hy₀_pos) (le_max_left _ _)
      have hy₁_lt : y₁ < f T := max_lt (half_lt_self hy₀_pos) (by linarith)
      have hy₁_lt2 : y₁ < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 := hy₁_lt.trans hy₀_lt
      have hF_pos : 0 < gapF ε kB ωD hPlanck N₀ U₀ Tc T y₁ := by
        have hanti := strictAntiOn_gapF_snd_Ici hε hk hN hU hTc hsmall hT.1
        simpa [hy₀_eq] using hanti hy₁_pos.le hy₀_nn hy₁_lt
      have hcont_y₁ : ContinuousWithinAt (fun t ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc t y₁)
          (Icc 0 Tc) T :=
        (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun t (ht : t ∈ Icc 0 Tc) ↦ mem_domainW_of_Icc_of_pos hTc hΔ₀ ht hy₁_pos hy₁_lt2) T hT
      filter_upwards [hcont_y₁.eventually (Ioi_mem_nhds hF_pos), self_mem_nhdsWithin] with
        T' hFT' hT'
      have hanti' := strictAntiOn_gapF_snd_Ici hε hk hN hU hTc hsmall hT'.1
      have hFT'_eq : gapF ε kB ωD hPlanck N₀ U₀ Tc T' (f T') = 0 :=
        gapF_gapRoot hε hk hω hh hN hU hTc_def hsmall hT'
      have hy₁_lt_fT' : y₁ < f T' := by
        by_contra! hle
        have hge := hanti'.antitoneOn (gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT')
          hy₁_pos.le hle
        rw [hFT'_eq] at hge
        linarith [mem_Ioi.mp hFT']
      have hle_y₁ : f T - η < y₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact lt_trans hle_y₁ hy₁_lt_fT'
  filter_upwards [h_lower, h_upper] with T' hlo hhi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Lemma 5.2: there exists a unique nonnegative continuous solution `f` on `[0, T_c]`
to `F(T, f(T)) = 0` (indeed unique among all nonnegative solutions), satisfying `f(0) = \Delta^2`
and `f(T_c) = 0`. -/
theorem existsUnique_continuousOn_gapRoot {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ∃ f : ℝ → ℝ,
      ContinuousOn f (Icc 0 Tc) ∧
      (∀ T ∈ Icc 0 Tc, 0 ≤ f T ∧ f T < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 ∧
        gapF ε kB ωD hPlanck N₀ U₀ Tc T (f T) = 0) ∧
      f 0 = deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2 ∧
      f Tc = 0 ∧
      ∀ g : ℝ → ℝ, (∀ T ∈ Icc 0 Tc, 0 ≤ g T ∧ gapF ε kB ωD hPlanck N₀ U₀ Tc T (g T) = 0) →
        EqOn g f (Icc 0 Tc) :=
  ⟨gapRoot ε kB ωD hPlanck N₀ U₀ Tc,
    continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall,
    fun _ hT ↦ ⟨gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT,
      gapRoot_lt_two_deltaZero_sq hε hk hω hh hN hU hTc_def hsmall hT,
      gapF_gapRoot hε hk hω hh hN hU hTc_def hsmall hT⟩,
    gapRoot_zero hε hk hω hh hN hU hTc_def hsmall,
    gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall,
    fun _ hg T hT ↦ gapRoot_eq_of_solve hε hk hω hh hN hU hTc_def hsmall hT (hg T hT).1
      (hg T hT).2⟩

/-! ### 3. `C^1` regularity, derivative formulas (Lemma 5.3), and monotonicity -/

private lemma hasDerivAt_of_eq_zero_planar {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F Ω) {f : ℝ → ℝ} {T : ℝ}
    (hf_cont : ContinuousAt f T) (hf_mem : ∀ᶠ t in 𝓝 T, (t, f t) ∈ Ω)
    (hf_zero : ∀ᶠ t in 𝓝 T, F (t, f t) = 0)
    (hFY : partialSnd F (T, f T) ≠ 0) :
    HasDerivAt f (-partialFst F (T, f T) / partialSnd F (T, f T)) T := by
  set F_T : ℝ := partialFst F (T, f T)
  set F_Y : ℝ := partialSnd F (T, f T)
  have hT_mem : (T, f T) ∈ Ω := hf_mem.self_of_nhds
  have hT_zero : F (T, f T) = 0 := hf_zero.self_of_nhds
  have hF_fd := hasFDerivAt_of_partial_real hF hΩ hT_mem
  have h_little : (fun q : ℝ × ℝ ↦
      F q - F (T, f T) - (F_T • ContinuousLinearMap.fst ℝ ℝ ℝ +
        F_Y • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - (T, f T))) =o[𝓝 (T, f T)]
      fun q : ℝ × ℝ ↦ q - (T, f T) :=
    hF_fd.isLittleO
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  have hFY_pos : 0 < |F_Y| := abs_pos.mpr hFY
  let C : ℝ := 2 * |F_T| / |F_Y| + 1
  have hC_pos : 0 < 1 + C := by positivity
  let δ₀ : ℝ := min (|F_Y| / 2) (η * |F_Y| / (1 + C))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hFY_pos) (div_pos (mul_pos hη hFY_pos) hC_pos)
  have hbound_nhds := (Asymptotics.isLittleO_iff.mp h_little) hδ₀
  have htend : Tendsto (fun t : ℝ ↦ (t, f t)) (𝓝 T) (𝓝 (T, f T)) :=
    (continuous_id.continuousAt.prodMk hf_cont).tendsto
  filter_upwards [htend.eventually hbound_nhds, hf_zero] with t hbd htz
  have hnorm_prod : ‖(t, f t) - (T, f T)‖ ≤ |t - T| + |f t - f T| := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · simp only [Prod.fst_sub, Real.norm_eq_abs]
      linarith [abs_nonneg (f t - f T)]
    · simp only [Prod.snd_sub, Real.norm_eq_abs]
      linarith [abs_nonneg (t - T)]
  have hL_eq :
      (F_T • ContinuousLinearMap.fst ℝ ℝ ℝ + F_Y • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((t, f t) - (T, f T)) = F_T * (t - T) + F_Y * (f t - f T) := by
    simp [smul_eq_mul]
  have h_err : |F_T * (t - T) + F_Y * (f t - f T)| ≤ δ₀ * (|t - T| + |f t - f T|) := by
    have h0 : ‖F (t, f t) - F (T, f T) -
        (F_T • ContinuousLinearMap.fst ℝ ℝ ℝ + F_Y • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((t, f t) - (T, f T))‖ ≤ δ₀ * ‖(t, f t) - (T, f T)‖ := hbd
    rw [htz, hT_zero, hL_eq, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left hnorm_prod hδ₀.le)
  have h_tri : |F_Y| * |f t - f T| - |F_T| * |t - T| ≤
      |F_T * (t - T) + F_Y * (f t - f T)| := by
    have hsub : |F_Y * (f t - f T)| - |F_T * (t - T)| ≤
        |F_T * (t - T) + F_Y * (f t - f T)| := by
      have h1 := abs_sub_abs_le_abs_sub (F_Y * (f t - f T)) (-(F_T * (t - T)))
      simpa [sub_neg_eq_add, add_comm] using h1
    simpa [abs_mul] using hsub
  have h_half : (|F_Y| / 2) * |f t - f T| ≤ (|F_T| + |F_Y| / 2) * |t - T| := by
    have h1 : (|F_Y| - δ₀) * |f t - f T| ≤ (|F_T| + δ₀) * |t - T| := by linarith
    have h2 : (|F_Y| / 2) * |f t - f T| ≤ (|F_Y| - δ₀) * |f t - f T| :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left (|F_Y| / 2) (η * |F_Y| / (1 + C))])
        (abs_nonneg _)
    have h3 : (|F_T| + δ₀) * |t - T| ≤ (|F_T| + |F_Y| / 2) * |t - T| :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left (|F_Y| / 2) (η * |F_Y| / (1 + C))])
        (abs_nonneg _)
    exact h2.trans (h1.trans h3)
  have h_lip : |f t - f T| ≤ C * |t - T| := by
    have h_eq1 : (|F_Y| / 2) * (C * |t - T|) = (|F_T| + |F_Y| / 2) * |t - T| := by
      dsimp [C]; field_simp [hFY_pos.ne']
    exact le_of_mul_le_mul_left (h_half.trans h_eq1.symm.le) (half_pos hFY_pos)
  have h_final : |F_Y| * |f t - f T - (t - T) * (-F_T / F_Y)| ≤ η * |F_Y| * |t - T| := by
    have heq : |F_Y| * |f t - f T - (t - T) * (-F_T / F_Y)| =
        |F_T * (t - T) + F_Y * (f t - f T)| := by
      rw [← abs_mul]
      congr 1
      field_simp [hFY]
      ring
    have hδ_le : δ₀ ≤ η * |F_Y| / (1 + C) := min_le_right _ _
    calc |F_Y| * |f t - f T - (t - T) * (-F_T / F_Y)|
        = |F_T * (t - T) + F_Y * (f t - f T)| := heq
      _ ≤ δ₀ * (|t - T| + |f t - f T|) := h_err
      _ ≤ δ₀ * ((1 + C) * |t - T|) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ₀.le
      _ = (δ₀ * (1 + C)) * |t - T| := by ring
      _ ≤ (η * |F_Y|) * |t - T| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact (le_div_iff₀ hC_pos).mp hδ_le
      _ = η * |F_Y| * |t - T| := by ring
  have h_div : |f t - f T - (t - T) * (-F_T / F_Y)| ≤ η * |t - T| :=
    le_of_mul_le_mul_left (by simpa [mul_assoc, mul_left_comm] using h_final) hFY_pos
  simpa [Real.norm_eq_abs, smul_eq_mul] using h_div

/-- Interior differentiability of `gapRoot` on `(0, T_c)` with derivative
`-F_T(T, f(T)) / F_Y(T, f(T))` (Eq. (5.2)). -/
theorem hasDerivAt_gapRoot_Ioo {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt (gapRoot ε kB ωD hPlanck N₀ U₀ Tc)
      (-partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
          (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) /
        partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
          (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)) T := by
  have hTc : 0 < Tc := hTc_def.1
  have hW₁_open : IsOpen (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
    have heq : domainW₁ ωD hPlanck N₀ U₀ Tc =
        { p : ℝ × ℝ | (0 < p.1 ∧ p.1 < Tc) ∧
          (0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) } := by
      ext p; rw [mem_domainW₁]; simp [and_assoc]
    rw [heq]
    exact ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hcont_at : ContinuousAt (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T :=
    (continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall).continuousAt
      (Icc_mem_nhds hT.1 hT.2)
  have hIoo_mem : Ioo 0 Tc ∈ 𝓝 T := isOpen_Ioo.mem_nhds hT
  refine hasDerivAt_of_eq_zero_planar hW₁_open
    (contDiffOn_one_gapF_W₁ hε hk hN hU hTc hsmall) hcont_at ?_ ?_ ?_
  · filter_upwards [hIoo_mem] with t ht
    exact pair_gapRoot_mem_domainW₁ hε hk hω hh hN hU hTc_def hsmall ht
  · filter_upwards [hIoo_mem] with t ht
    exact gapF_gapRoot hε hk hω hh hN hU hTc_def hsmall ⟨ht.1.le, ht.2.le⟩
  · exact (partialSnd_gapF_neg hε hk hN hU hTc hsmall hT.1
      (gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ⟨hT.1.le, hT.2.le⟩)).ne

/-- Explicit derivative formula Eq. (5.2) on `(0, T_c)`:
`f'(T) = -F_T(T, f(T)) / F_Y(T, f(T))`. -/
theorem gapRoot_deriv_formula {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Ioo 0 Tc) :
    deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T =
      -partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
          (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) /
        partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
          (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) :=
  (hasDerivAt_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall hT).deriv

/-- Strict negativity `f'(T) < 0` on `(0, T_c)`. -/
theorem gapRoot_deriv_neg_Ioo {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Ioo 0 Tc) :
    deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T < 0 := by
  rw [gapRoot_deriv_formula hε hk hω hh hN hU hTc_def hsmall hT]
  have hT_icc : T ∈ Icc 0 Tc := ⟨hT.1.le, hT.2.le⟩
  have hnn := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT_icc
  have h1 := partialFst_gapF_neg hε hk hN hU hTc_def.1 hsmall hT.1 hnn
  have h2 := partialSnd_gapF_neg hε hk hN hU hTc_def.1 hsmall hT.1 hnn
  exact div_neg_of_pos_of_neg (neg_pos.mpr h1) h2

private lemma partialSnd_gapRoot_neg_Icc {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Icc 0 Tc) :
    partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
      (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) < 0 := by
  rcases eq_or_lt_of_le hT.1 with rfl | hTpos
  · rw [gapRoot_zero hε hk hω hh hN hU hTc_def hsmall]
    exact partialSnd_gapF_zero_neg hε hk hN hU hTc_def.1 hsmall
      (sq_pos_of_pos (deltaGap_pos hε hk hN hU hTc_def.1 hsmall))
  · exact partialSnd_gapF_neg hε hk hN hU hTc_def.1 hsmall hTpos
      (gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT)

private noncomputable def gapRootDerivExt (ε kB ωD hPlanck N₀ U₀ Tc T : ℝ) : ℝ :=
  -(if T = 0 then 0 else
      partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
        (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)) /
    partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
      (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)

private lemma continuousOn_gapRootDerivExt {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (gapRootDerivExt ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) := by
  have hTc : 0 < Tc := hTc_def.1
  have hpair : ContinuousOn (fun T ↦ (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)) (Icc 0 Tc) :=
    continuousOn_id.prodMk (continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall)
  have hnum : ContinuousOn (fun T ↦ -(if T = 0 then 0 else
      partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
        (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T))) (Icc 0 Tc) := by
    refine ContinuousOn.neg ?_
    exact (continuousOn_partialFst_gapF_W hε hk hω hh hN hU hTc hsmall).comp hpair
      fun T hT ↦ pair_gapRoot_mem_domainW hε hk hω hh hN hU hTc_def hsmall hT
  have hden : ContinuousOn (fun T ↦
      partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
        (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)) (Icc 0 Tc) :=
    (continuousOn_partialSnd_gapF_W hε hk hω hh hN hU hTc hsmall).comp hpair
      fun T hT ↦ pair_gapRoot_mem_domainW hε hk hω hh hN hU hTc_def hsmall hT
  exact hnum.div hden fun T hT ↦ (partialSnd_gapRoot_neg_Icc hε hk hω hh hN hU hTc_def hsmall hT).ne

/-- Right-hand derivative `f'(0) = 0` at `T = 0` (`HasDerivWithinAt` on `Ici 0`,
Lemma 5.3). -/
theorem hasDerivWithinAt_gapRoot_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    HasDerivWithinAt (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) 0 (Ici 0) 0 := by
  have hTc : 0 < Tc := hTc_def.1
  have hcont : ContinuousWithinAt (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Ioo 0 Tc) 0 :=
    ((continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall) 0
      (left_mem_Icc.mpr hTc.le)).mono Ioo_subset_Icc_self
  have hlim : Tendsto (fun t ↦ deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) t) (𝓝[>] 0) (𝓝 0) := by
    have hcont_ext : Tendsto (gapRootDerivExt ε kB ωD hPlanck N₀ U₀ Tc) (𝓝[>] 0) (𝓝 0) := by
      have hc := (continuousOn_gapRootDerivExt hε hk hω hh hN hU hTc_def hsmall 0
        (left_mem_Icc.mpr hTc.le)).mono Ioo_subset_Icc_self
      have heq0 : gapRootDerivExt ε kB ωD hPlanck N₀ U₀ Tc 0 = 0 := by
        simp [gapRootDerivExt]
      rw [ContinuousWithinAt, heq0] at hc
      exact hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsGT hTc)))
    refine hcont_ext.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hTc] with t ht
    have hfm := gapRoot_deriv_formula hε hk hω hh hN hU hTc_def hsmall ht
    dsimp [gapRootDerivExt]
    rw [ite_eq_right_of_eq_false _ _ (eq_false ht.1.ne'), ← hfm]
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun t ht ↦ (hasDerivAt_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall
      ht).differentiableAt.differentiableWithinAt)
    hcont (Ioo_mem_nhdsGT hTc) hlim

/-- Right-hand derivative value `derivWithin (gapRoot ...) (Ici 0) 0 = 0`. -/
theorem gapRoot_deriv_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Ici 0) 0 = 0 :=
  (hasDerivWithinAt_gapRoot_zero hε hk hω hh hN hU hTc_def hsmall).derivWithin
    (uniqueDiffWithinAt_Ici 0)

/-- Closed-interval endpoint derivative `derivWithin (gapRoot ...) (Icc 0 Tc) 0 = 0`. -/
theorem gapRoot_derivWithin_Icc_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) 0 = 0 :=
  ((hasDerivWithinAt_gapRoot_zero hε hk hω hh hN hU hTc_def hsmall).mono
    Icc_subset_Ici_self).derivWithin
    ((uniqueDiffOn_Icc hTc_def.1) 0 (left_mem_Icc.mpr hTc_def.1.le))

private lemma intervalIntegral_scale_sqrt_sq_add_zero {ε kB ωD hPlanck Tc : ℝ}
    (hkTc : 0 < 2 * kB * Tc) (hε : 0 ≤ ε) (hab : 2 * kB * Tc * ε ≤ hbar hPlanck * ωD)
    (φ : ℝ → ℝ) :
    ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        φ (Real.sqrt (ξ ^ 2 + 0) / (2 * kB * Tc)) =
      (2 * kB * Tc) * ∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), φ η := by
  have hcongr : ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
      φ (Real.sqrt (ξ ^ 2 + 0) / (2 * kB * Tc)) =
      ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), φ (ξ / (2 * kB * Tc)) := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hab] at hξ
    have hξ_nn : 0 ≤ ξ := le_trans (mul_nonneg hkTc.le hε) hξ.1
    rw [add_zero, Real.sqrt_sq hξ_nn]
  rw [hcongr]
  have hlb : (2 * kB * Tc) * ε = 2 * kB * Tc * ε := by ring
  have hub : (2 * kB * Tc) * (hbar hPlanck * ωD / (2 * kB * Tc)) = hbar hPlanck * ωD :=
    mul_div_cancel₀ (hbar hPlanck * ωD) hkTc.ne'
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun ξ ↦ φ (ξ / (2 * kB * Tc)))
    (a := ε) (b := hbar hPlanck * ωD / (2 * kB * Tc)) hkTc.ne'
  rw [hlb, hub, smul_eq_mul] at hsub
  have hsimp : ∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)),
      φ (2 * kB * Tc * η / (2 * kB * Tc)) =
      ∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), φ η := by
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    have harg : 2 * kB * Tc * η / (2 * kB * Tc) = η := mul_div_cancel_left₀ η hkTc.ne'
    rw [harg]
  rw [hsimp] at hsub
  rw [hsub, ← mul_assoc, mul_inv_cancel₀ hkTc.ne', one_mul]

private lemma gapRootDerivExt_Tc_eq {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    gapRootDerivExt ε kB ωD hPlanck N₀ U₀ Tc Tc =
      8 * kB ^ 2 * Tc *
        (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), 1 / Real.cosh η ^ 2) /
        (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η) := by
  have hTc : 0 < Tc := hTc_def.1
  have hkTc : 0 < 2 * kB * Tc := by positivity
  have hab : 2 * kB * Tc * ε < hbar hPlanck * ωD :=
    aux_interval_bounds hε hk hN hU hTc hsmall
  have hu₀ : ε < hbar hPlanck * ωD / (2 * kB * Tc) :=
    (lt_div_iff₀ hkTc).mpr (by linarith)
  have hI1 := intervalIntegral_scale_sqrt_sq_add_zero hkTc hε.le hab.le
    (fun η ↦ 1 / Real.cosh η ^ 2)
  have hI2 := intervalIntegral_scale_sqrt_sq_add_zero hkTc hε.le hab.le auxG
  have hIg_neg : ∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η < 0 := by
    rw [← neg_pos, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_pos hu₀ contDiff_auxG.continuous.neg.continuousOn
      (fun η _ ↦ neg_nonneg.mpr (auxG_neg η).le)
      ⟨ε, left_mem_Icc.mpr hu₀.le, neg_pos.mpr (auxG_neg ε)⟩
  dsimp [gapRootDerivExt]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hTc.ne'),
    gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall,
    partialFst_gapF_of_mem hε hk hN hU hTc hsmall hTc le_rfl,
    partialSnd_gapF_of_mem hε hk hN hU hTc hsmall hTc le_rfl, hI1, hI2]
  field_simp [hk.ne', hTc.ne', hIg_neg.ne]
  ring

/-- Left-hand derivative at `T = T_c` (`HasDerivWithinAt` on `Iic T_c`, Lemma 5.3). -/
theorem hasDerivWithinAt_gapRoot_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    HasDerivWithinAt (gapRoot ε kB ωD hPlanck N₀ U₀ Tc)
      (8 * kB ^ 2 * Tc *
        (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), 1 / Real.cosh η ^ 2) /
        (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η)) (Iic Tc) Tc := by
  have hTc : 0 < Tc := hTc_def.1
  have hcont : ContinuousWithinAt (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Ioo 0 Tc) Tc :=
    ((continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall) Tc
      (right_mem_Icc.mpr hTc.le)).mono Ioo_subset_Icc_self
  rw [← gapRootDerivExt_Tc_eq hε hk hω hh hN hU hTc_def hsmall]
  have hlim : Tendsto (fun t ↦ deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) t) (𝓝[<] Tc)
      (𝓝 (gapRootDerivExt ε kB ωD hPlanck N₀ U₀ Tc Tc)) := by
    have hcont_ext : Tendsto (gapRootDerivExt ε kB ωD hPlanck N₀ U₀ Tc) (𝓝[<] Tc)
        (𝓝 (gapRootDerivExt ε kB ωD hPlanck N₀ U₀ Tc Tc)) := by
      have hc := (continuousOn_gapRootDerivExt hε hk hω hh hN hU hTc_def hsmall Tc
        (right_mem_Icc.mpr hTc.le)).mono Ioo_subset_Icc_self
      exact hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsLT hTc)))
    refine hcont_ext.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hTc] with t ht
    have hfm := gapRoot_deriv_formula hε hk hω hh hN hU hTc_def hsmall ht
    dsimp [gapRootDerivExt]
    rw [ite_eq_right_of_eq_false _ _ (eq_false ht.1.ne'), ← hfm]
  exact hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun t ht ↦ (hasDerivAt_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall
      ht).differentiableAt.differentiableWithinAt)
    hcont (Ioo_mem_nhdsLT hTc) hlim

/-- Left-hand derivative formula for `f'(T_c)` on `Iic T_c` (Lemma 5.3). -/
theorem gapRoot_deriv_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Iic Tc) Tc =
      8 * kB ^ 2 * Tc *
        (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), 1 / Real.cosh η ^ 2) /
        (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η) :=
  (hasDerivWithinAt_gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall).derivWithin
    (uniqueDiffWithinAt_Iic Tc)

/-- Closed-interval endpoint derivative formula for `f'(T_c)` on `Icc 0 T_c`. -/
theorem gapRoot_derivWithin_Icc_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) Tc =
      8 * kB ^ 2 * Tc *
        (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), 1 / Real.cosh η ^ 2) /
        (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η) :=
  ((hasDerivWithinAt_gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall).mono
    Icc_subset_Iic_self).derivWithin
    ((uniqueDiffOn_Icc hTc_def.1) Tc (right_mem_Icc.mpr hTc_def.1.le))

/-- Strict negativity `f'(T_c) < 0` of the critical derivative formula. -/
theorem gapRoot_deriv_Tc_neg {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    8 * kB ^ 2 * Tc *
        (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), 1 / Real.cosh η ^ 2) /
        (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η) < 0 := by
  rw [← gapRootDerivExt_Tc_eq hε hk hω hh hN hU hTc_def hsmall]
  have hTc : 0 < Tc := hTc_def.1
  dsimp [gapRootDerivExt]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hTc.ne'),
    gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall]
  have h1 := partialFst_gapF_neg hε hk hN hU hTc hsmall hTc le_rfl
  have h2 := partialSnd_gapF_neg hε hk hN hU hTc hsmall hTc le_rfl
  exact div_neg_of_pos_of_neg (neg_pos.mpr h1) h2

/-- Lemma 5.3: `gapRoot` is of class `C^1` on `[0, T_c]`. -/
theorem contDiffOn_one_gapRoot {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContDiffOn ℝ 1 (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) := by
  let f : ℝ → ℝ := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  let f' : ℝ → ℝ := gapRootDerivExt ε kB ωD hPlanck N₀ U₀ Tc
  let J : ℕ → ℝ → ℝ := fun j ↦ match j with | 0 => f | _ => f'
  refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (eqOn_refl _ _) ?_ ?_
  · intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall
    · exact continuousOn_gapRootDerivExt hε hk hω hh hN hU hTc_def hsmall
  · intro j hj t ht
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    change HasDerivAt f (gapRootDerivExt ε kB ωD hPlanck N₀ U₀ Tc t) t
    dsimp [gapRootDerivExt]
    rw [ite_eq_right_of_eq_false _ _ (eq_false ht.1.ne')]
    exact hasDerivAt_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall ht

/-- Section 5 monotonicity lemma: `gapRoot` is strictly decreasing on `[0, T_c]`, so in
particular `\Delta^2 = f(0) > f(T_1) > f(T_2) > f(T_c) = 0` for `0 < T_1 < T_2 < T_c`. -/
theorem strictAntiOn_gapRoot {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    StrictAntiOn (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun T ↦ deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T)
    (convex_Icc 0 Tc) (continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall) ?_ ?_
  · intro T hT
    rw [interior_Icc] at hT
    rw [gapRoot_deriv_formula hε hk hω hh hN hU hTc_def hsmall hT]
    exact (hasDerivAt_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall hT).hasDerivWithinAt
  · intro T hT
    rw [interior_Icc] at hT
    exact gapRoot_deriv_neg_Ioo hε hk hω hh hN hU hTc_def hsmall hT

end Papers.arxiv_0808_3438
