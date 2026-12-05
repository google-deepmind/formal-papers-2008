/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_0808_3438.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_0808_3438.AuxiliaryHyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Zero-Cutoff Squared Gap Function (`\varepsilon = 0`)

This module constructs and analyzes the zero-cutoff (`\varepsilon = 0`) BCS-Bogoliubov squared
gap function `f_0` on `(0, T_c]` and its critical slope `f_0'(T_c)` needed for Proposition
2.4 of Shuji Watanabe's paper *A mathematical proof that the transition to a
superconducting state is a second-order phase transition* (`arXiv:0808.3438v1`,
`main.tex`).

## Main declarations

* `Papers.«arxiv-0808.3438».criticalDerivZero`, `criticalDerivZero_def`,
  `criticalDerivZero_neg`: explicit critical slope `f_0'(T_c) < 0` at `\varepsilon = 0`.
* `Papers.«arxiv-0808.3438».gapRootZero`, `gapRootZero_nonneg`, `gapF_gapRootZero`,
  `gapRootZero_eq_of_solve`, `gapRootZero_Tc`, `gapRootZero_pos`, `continuousOn_gapRootZero`:
  existence, uniqueness, positivity, and continuity of `f_0` on `(0, T_c]`.
* `Papers.«arxiv-0808.3438».hasDerivAt_gapRootZero_Ioo`,
  `Papers.«arxiv-0808.3438».continuousAt_deriv_gapRootZero_Ioo`,
  `Papers.«arxiv-0808.3438».tendsto_deriv_gapRootZero_Tc`,
  `Papers.«arxiv-0808.3438».hasDerivWithinAt_gapRootZero_Tc`: interior `C^1` regularity and
  left-hand critical derivative of `f_0` at `T_c`.

## Source correspondence

* `main.tex` §2 (Proposition 2.4).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_0808_3438

/-! ### 1. Critical slope and analytic helpers -/

/-- Exact critical slope `f_0'(T_c)` for the `\varepsilon = 0` BCS squared gap function
(Proposition 2.4). -/
@[expose] noncomputable def criticalDerivZero (kB ωD hPlanck Tc : ℝ) : ℝ :=
  8 * kB ^ 2 * Tc *
      (∫ η in (0 : ℝ)..(hbar hPlanck * ωD / (2 * kB * Tc)), 1 / Real.cosh η ^ 2) /
    (∫ η in (0 : ℝ)..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η)

/-- Definitional unfolding of `criticalDerivZero`. -/
theorem criticalDerivZero_def (kB ωD hPlanck Tc : ℝ) :
    criticalDerivZero kB ωD hPlanck Tc =
      8 * kB ^ 2 * Tc *
          (∫ η in (0 : ℝ)..(hbar hPlanck * ωD / (2 * kB * Tc)), 1 / Real.cosh η ^ 2) /
        (∫ η in (0 : ℝ)..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η) :=
  rfl

private lemma cosh_sq_ge_one (x : ℝ) : 1 ≤ Real.cosh x ^ 2 := by
  simpa using sq_le_sq' (by linarith [Real.one_le_cosh x]) (Real.one_le_cosh x)

private lemma exists_bound_auxG_zero : ∃ M : ℝ, 0 ≤ M ∧ ∀ η ≥ 0, |auxG η| ≤ M := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_nhds.mp tendsto_auxG_atTop)
    (Ioo (-1) 1) isOpen_Ioo (by simp))
  let M₀ : ℝ := max 1 (max R 0)
  have hM₀ : 0 ≤ M₀ := le_trans (le_max_right R 0) (le_max_right 1 _)
  obtain ⟨η₀, _, hη₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_refl 0, hM₀⟩ : (Icc 0 M₀).Nonempty) contDiff_auxG.continuous.abs.continuousOn
  refine ⟨max 1 |auxG η₀|, by positivity, fun η hη ↦ ?_⟩
  by_cases hle : η ≤ M₀
  · exact (hη₀ ⟨hη, hle⟩).trans (le_max_right 1 _)
  · push Not at hle
    have hmem := hR η ((le_trans (le_max_left R 0) (le_max_right 1 _)).trans hle.le)
    exact (abs_lt.mpr ⟨hmem.1, hmem.2⟩).le.trans (le_max_left 1 _)

private lemma cont_sqrt_add (c : ℝ) : Continuous (fun ξ : ℝ ↦ Real.sqrt (ξ ^ 2 + c)) :=
  ((continuous_pow 2).add continuous_const).sqrt

private lemma contAt_eta {kB ξ : ℝ} (hk : 0 < kB) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) p :=
  (continuousAt_const.add continuousAt_snd).sqrt.div
    (continuousAt_const.mul continuousAt_fst) (mul_ne_zero (by positivity) hp.ne')

private lemma tendsto_integral_zero_b {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {b : ℝ} {Φ : ι → ℝ → ℝ} {φ : ℝ → ℝ} (M : ℝ)
    (hΦ : ∀ᶠ t in l, ContinuousOn (Φ t) (uIcc 0 b))
    (hbd : ∀ᶠ t in l, ∀ ξ ∈ Ι 0 b, |Φ t ξ| ≤ M)
    (hlim : ∀ ξ ∈ Ι 0 b, Tendsto (fun t ↦ Φ t ξ) l (𝓝 (φ ξ))) :
    Tendsto (fun t ↦ ∫ ξ in (0 : ℝ)..b, Φ t ξ) l (𝓝 (∫ ξ in (0 : ℝ)..b, φ ξ)) :=
  intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (bound := fun _ ↦ M)
    (hΦ.mono fun _ h ↦ (h.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hbd.mono fun _ h ↦ Filter.Eventually.of_forall fun ξ hξ ↦ by
      rw [Real.norm_eq_abs]; exact h ξ hξ)
    intervalIntegrable_const (Filter.Eventually.of_forall hlim)

private lemma hasDerivAt_integral_zero_b {b T : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 T) (hTs : T ∈ s)
    {Φ Φ' : ℝ → ℝ → ℝ} (M : ℝ)
    (hΦ : ∀ t ∈ s, ContinuousOn (Φ t) (uIcc 0 b))
    (hΦ' : ContinuousOn (Φ' T) (uIcc 0 b))
    (hbd : ∀ ξ ∈ Ι 0 b, ∀ t ∈ s, |Φ' t ξ| ≤ M)
    (hd : ∀ ξ ∈ Ι 0 b, ∀ t ∈ s, HasDerivAt (fun τ ↦ Φ τ ξ) (Φ' t ξ) t) :
    HasDerivAt (fun t ↦ ∫ ξ in (0 : ℝ)..b, Φ t ξ) (∫ ξ in (0 : ℝ)..b, Φ' T ξ) T :=
  (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := b) hs
    (Filter.eventually_of_mem hs fun t ht ↦
      ((hΦ t ht).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hΦ T hTs).intervalIntegrable
    ((hΦ'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun ξ hξ t ht ↦ by rw [Real.norm_eq_abs]; exact hbd ξ hξ t ht)
    intervalIntegrable_const (Filter.Eventually.of_forall hd)).2

/-- Strict negativity `criticalDerivZero kB ωD hPlanck Tc < 0` for positive parameters. -/
theorem criticalDerivZero_neg {kB ωD hPlanck Tc : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hTc : 0 < Tc) :
    criticalDerivZero kB ωD hPlanck Tc < 0 := by
  rw [criticalDerivZero_def]
  set u : ℝ := hbar hPlanck * ωD / (2 * kB * Tc)
  have hu : 0 < u := div_pos (mul_pos (hbar_pos hh) hω) (by positivity)
  have hnum_int : 0 < ∫ η in (0 : ℝ)..u, 1 / Real.cosh η ^ 2 := by
    refine intervalIntegral.integral_pos hu ?_ (fun η _ ↦ by positivity)
      ⟨0, left_mem_Icc.mpr hu.le, by positivity⟩
    exact (continuous_const.div (Real.continuous_cosh.pow 2)
      fun η ↦ pow_ne_zero 2 (Real.cosh_pos η).ne').continuousOn
  have hden_int : ∫ η in (0 : ℝ)..u, auxG η < 0 := by
    rw [← neg_pos, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_pos hu contDiff_auxG.continuous.neg.continuousOn
      (fun η _ ↦ neg_nonneg.mpr (auxG_neg η).le)
      ⟨0, left_mem_Icc.mpr hu.le, neg_pos.mpr (auxG_neg 0)⟩
  exact div_neg_of_pos_of_neg (mul_pos (by positivity) hnum_int) hden_int

/-! ### 2. Smooth zero-cutoff gap representation and partial derivatives -/

private noncomputable def gapKernelZero (kB T Y ξ : ℝ) : ℝ :=
  (1 / (2 * kB * T)) * tanhDiv (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T))

private noncomputable def gapFZeroFst (kB ωD hPlanck T Y : ℝ) : ℝ :=
  -(1 / (2 * kB * T ^ 2)) *
    ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
      1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2

private noncomputable def gapFZeroSnd (kB ωD hPlanck T Y : ℝ) : ℝ :=
  (1 / (2 * (2 * kB * T) ^ 3)) *
    ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
      auxG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T))

private lemma bcsIntegrand_eq_gapKernelZero {kB T Y ξ : ℝ}
    (hk : 0 < kB) (hT : 0 < T) (hξ : 0 < ξ) (hY : 0 ≤ Y) :
    bcsIntegrand kB T Y ξ = gapKernelZero kB T Y ξ := by
  have hr : 0 < Real.sqrt (ξ ^ 2 + Y) := Real.sqrt_pos.mpr (by positivity)
  have hη : Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T) ≠ 0 := div_ne_zero hr.ne' (by positivity)
  rw [bcsIntegrand_of_ne_zero kB hT.ne', gapKernelZero, tanhDiv_of_ne_zero hη]
  field_simp [hr.ne', hk.ne', hT.ne']

private lemma gapF_zero_eq_gapKernelZero {kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T) (hY : 0 ≤ Y) :
    gapF 0 kB ωD hPlanck N₀ U₀ Tc T Y =
      (∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD), gapKernelZero kB T Y ξ) - 1 / (U₀ * N₀) := by
  have hb : 0 ≤ hbar hPlanck * ωD := (mul_pos (hbar_pos hh) hω).le
  rw [gapF_def, mul_zero]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
  rw [uIoc_of_le hb] at hξ
  exact bcsIntegrand_eq_gapKernelZero hk hT hξ.1 hY

private lemma gapF_zero_Tc_zero {kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) :
    gapF 0 kB ωD hPlanck N₀ U₀ Tc Tc 0 = 0 := by
  rcases hTc_def with ⟨hTc, hdef⟩
  have hb : 0 < hbar hPlanck * ωD := mul_pos (hbar_pos hh) hω
  have hkTc : 0 < 2 * kB * Tc := by positivity
  rw [gapF_zero_eq_gapKernelZero hk hω hh hTc le_rfl]
  have hint1 : ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD), gapKernelZero kB Tc 0 ξ =
      (1 / (2 * kB * Tc)) * ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD), tanhDiv (ξ / (2 * kB * Tc)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ξ hξ ↦ ?_)
    rw [uIoc_of_le hb.le] at hξ
    rw [gapKernelZero, add_zero, Real.sqrt_sq hξ.1.le]
  have hcomp := intervalIntegral.integral_comp_div
    (a := (0 : ℝ)) (b := hbar hPlanck * ωD) tanhDiv hkTc.ne'
  rw [zero_div, smul_eq_mul] at hcomp
  have hint2 : ∫ η in (0 : ℝ)..(hbar hPlanck * ωD / (2 * kB * Tc)), tanhDiv η = 1 / (U₀ * N₀) := by
    rw [hdef]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun η hη ↦ ?_)
    rw [uIoc_of_le (div_pos hb hkTc).le] at hη
    exact tanhDiv_of_ne_zero hη.1.ne'
  rw [hint1, hcomp, ← mul_assoc, one_div, inv_mul_cancel₀ hkTc.ne', one_mul, hint2, sub_self]

private lemma hasDerivAt_gapFZero_fst {kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T) (hY : 0 ≤ Y) :
    HasDerivAt (fun t ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc t Y)
      (gapFZeroFst kB ωD hPlanck T Y) T := by
  set b : ℝ := hbar hPlanck * ωD
  have hb : 0 < b := mul_pos (hbar_pos hh) hω
  set s : Set ℝ := Ioo (T / 2) (2 * T)
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ gapKernelZero kB t Y ξ
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    -(1 / (2 * kB * t ^ 2)) / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2
  have hmain := hasDerivAt_integral_zero_b (b := b) (T := T) (s := s) (Φ := Φ) (Φ' := Φ')
    (isOpen_Ioo.mem_nhds ⟨half_lt_self hT, by linarith⟩) ⟨half_lt_self hT, by linarith⟩
    (1 / (2 * kB * (T / 2) ^ 2))
    (fun t _ ↦ (continuous_const.mul (contDiff_tanhDiv.continuous.comp
      ((cont_sqrt_add Y).div_const (2 * kB * t)))).continuousOn)
    (continuous_const.div ((Real.continuous_cosh.comp
      ((cont_sqrt_add Y).div_const (2 * kB * T))).pow 2)
      fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').continuousOn
    (fun ξ _ t ht ↦ by
      have ht0 : T / 2 < t := ht.1
      dsimp [Φ']; rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
      exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one (cosh_sq_ge_one _)).trans
        (by rw [div_one]; gcongr))
    (fun ξ hξ t ht ↦ by
      rw [uIoc_of_le hb.le] at hξ
      have hξ0 : 0 < ξ := hξ.1
      have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
      have hr : 0 < Real.sqrt (ξ ^ 2 + Y) := Real.sqrt_pos.mpr (by positivity)
      have hcongr : (fun τ ↦ Φ τ ξ) =ᶠ[𝓝 t] fun τ ↦
          (1 / Real.sqrt (ξ ^ 2 + Y)) * Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * τ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht0] with τ hτ
        have hτ0 : 0 < τ := hτ
        dsimp [Φ, gapKernelZero]
        rw [tanhDiv_of_ne_zero (div_ne_zero hr.ne' (by positivity))]
        field_simp [hr.ne', hk.ne', hτ0.ne']
      have hd_arg : HasDerivAt (fun τ ↦ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * τ))
          (-(Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t ^ 2))) t := by
        convert (hasDerivAt_inv ht0.ne').const_mul (Real.sqrt (ξ ^ 2 + Y) / (2 * kB)) using 1 <;>
          [ext τ; skip] <;> ring
      refine (((Real.hasDerivAt_tanh _).comp t hd_arg).const_mul
        (1 / Real.sqrt (ξ ^ 2 + Y))).congr_of_eventuallyEq hcongr |>.congr_deriv ?_
      dsimp [Φ']; field_simp [hr.ne', hk.ne', ht0.ne'])
  have hint_eq : ∫ ξ in (0 : ℝ)..b, Φ' T ξ = gapFZeroFst kB ωD hPlanck T Y := by
    rw [gapFZeroFst, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp [Φ']; ring
  have hcongr_gap : (fun t ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc t Y) =ᶠ[𝓝 T]
      fun t ↦ (∫ ξ in (0 : ℝ)..b, Φ t ξ) - 1 / (U₀ * N₀) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hT) fun t ht ↦
      gapF_zero_eq_gapKernelZero hk hω hh ht hY
  exact ((hmain.sub_const (1 / (U₀ * N₀))).congr_of_eventuallyEq hcongr_gap).congr_deriv hint_eq

private lemma hasDerivAt_gapFZero_snd {kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T) (hY : 0 < Y) :
    HasDerivAt (fun y ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc T y)
      (gapFZeroSnd kB ωD hPlanck T Y) Y := by
  set b : ℝ := hbar hPlanck * ωD
  set s : Set ℝ := Ioo (Y / 2) (2 * Y)
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_auxG_zero
  let Φ : ℝ → ℝ → ℝ := fun y ξ ↦ gapKernelZero kB T y ξ
  let Φ' : ℝ → ℝ → ℝ := fun y ξ ↦
    (1 / (2 * (2 * kB * T) ^ 3)) * auxG (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T))
  have hmain := hasDerivAt_integral_zero_b (b := b) (T := Y) (s := s) (Φ := Φ) (Φ' := Φ')
    (isOpen_Ioo.mem_nhds ⟨half_lt_self hY, by linarith⟩) ⟨half_lt_self hY, by linarith⟩
    ((1 / (2 * (2 * kB * T) ^ 3)) * M₀)
    (fun y _ ↦ (continuous_const.mul (contDiff_tanhDiv.continuous.comp
      ((cont_sqrt_add y).div_const (2 * kB * T)))).continuousOn)
    (continuous_const.mul (contDiff_auxG.continuous.comp
      ((cont_sqrt_add Y).div_const (2 * kB * T)))).continuousOn
    (fun ξ _ y _ ↦ by
      dsimp [Φ']; rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (2 * kB * T) ^ 3))]
      exact mul_le_mul_of_nonneg_left (hM₀ _ (by positivity)) (by positivity))
    (fun ξ _ y hy ↦ by
      have hy0 : 0 < y := lt_trans (half_pos hY) hy.1
      have hrad : 0 < ξ ^ 2 + y := by positivity
      have hr : 0 < Real.sqrt (ξ ^ 2 + y) := Real.sqrt_pos.mpr hrad
      let η : ℝ := Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)
      have hη_ne : η ≠ 0 := div_ne_zero hr.ne' (by positivity)
      have hd_eta : HasDerivAt (fun w ↦ Real.sqrt (ξ ^ 2 + w) / (2 * kB * T))
          (1 / (2 * Real.sqrt (ξ ^ 2 + y)) / (2 * kB * T)) y :=
        (((hasDerivAt_id y).const_add (ξ ^ 2)).sqrt hrad.ne').div_const (2 * kB * T)
      have hd_tanhDiv : HasDerivAt tanhDiv (η * auxG η) η := by
        have h0 := (contDiff_tanhDiv.differentiable (by simp) η).hasDerivAt
        rwa [(show deriv tanhDiv η = η * auxG η by
          rw [auxG_eq_dslope, dslope_of_ne _ hη_ne, slope_def_field, deriv_tanhDiv_zero, sub_zero,
            sub_zero, mul_div_cancel₀ _ hη_ne])] at h0
      refine ((hd_tanhDiv.comp y hd_eta).const_mul (1 / (2 * kB * T))).congr_deriv ?_
      dsimp [Φ', η]; field_simp [hr.ne', hk.ne', hT.ne'])
  have hint_eq : ∫ ξ in (0 : ℝ)..b, Φ' Y ξ = gapFZeroSnd kB ωD hPlanck T Y := by
    rw [gapFZeroSnd, ← intervalIntegral.integral_const_mul]
  have hcongr_gap : (fun y ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc T y) =ᶠ[𝓝 Y]
      fun y ↦ (∫ ξ in (0 : ℝ)..b, Φ y ξ) - 1 / (U₀ * N₀) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hY) fun y hy ↦
      gapF_zero_eq_gapKernelZero hk hω hh hT hy.le
  exact ((hmain.sub_const (1 / (U₀ * N₀))).congr_of_eventuallyEq hcongr_gap).congr_deriv hint_eq

private lemma gapFZeroFst_neg {kB ωD hPlanck T Y : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T) :
    gapFZeroFst kB ωD hPlanck T Y < 0 := by
  have hb : 0 < hbar hPlanck * ωD := mul_pos (hbar_pos hh) hω
  rw [gapFZeroFst]
  refine mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity))
    (intervalIntegral.integral_pos hb ?_ (fun _ _ ↦ by positivity)
      ⟨0, left_mem_Icc.mpr hb.le, by positivity⟩)
  exact (continuous_const.div ((Real.continuous_cosh.comp
    ((cont_sqrt_add Y).div_const (2 * kB * T))).pow 2)
    fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').continuousOn

private lemma gapFZeroSnd_neg {kB ωD hPlanck T Y : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T) :
    gapFZeroSnd kB ωD hPlanck T Y < 0 := by
  have hb : 0 < hbar hPlanck * ωD := mul_pos (hbar_pos hh) hω
  rw [gapFZeroSnd]
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  rw [← neg_pos, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos hb ?_ (fun _ _ ↦ neg_nonneg.mpr (auxG_neg _).le)
    ⟨0, left_mem_Icc.mpr hb.le, neg_pos.mpr (auxG_neg _)⟩
  exact (contDiff_auxG.continuous.neg.comp ((cont_sqrt_add Y).div_const (2 * kB * T))).continuousOn

private lemma continuousOn_gapFZero {kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
  set b : ℝ := hbar hPlanck * ωD
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  have hs : { q : ℝ × ℝ | p.1 / 2 < q.1 } ∈ 𝓝[{ q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 }] p :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds (half_lt_self hp1))
  have h_lim : Tendsto (fun q : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..b, gapKernelZero kB q.1 q.2 ξ)
      (𝓝[{ q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 }] p)
      (𝓝 (∫ ξ in (0 : ℝ)..b, gapKernelZero kB p.1 p.2 ξ)) := by
    refine tendsto_integral_zero_b (1 / (2 * kB * (p.1 / 2))) ?_ ?_ ?_
    · filter_upwards [hs] with q _
      exact (continuous_const.mul (contDiff_tanhDiv.continuous.comp
        ((cont_sqrt_add q.2).div_const (2 * kB * q.1)))).continuousOn
    · filter_upwards [hs] with q hq ξ _
      have hq1 : 0 < q.1 := lt_trans (half_pos hp1) hq
      rw [gapKernelZero, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * kB * q.1)),
        abs_of_pos (tanhDiv_pos _)]
      exact (mul_le_mul_of_nonneg_left (tanhDiv_le_one _) (by positivity)).trans
        (by rw [mul_one]; gcongr)
    · intro ξ _
      exact tendsto_nhdsWithin_of_tendsto_nhds
        ((continuousAt_const.div (continuousAt_const.mul continuousAt_fst)
          (mul_ne_zero (by positivity) hp1.ne')).mul
          (contDiff_tanhDiv.continuous.continuousAt.comp (contAt_eta hk hp1))).tendsto
  have hcongr : (fun q : ℝ × ℝ ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc q.1 q.2) =ᶠ[
        𝓝[{ q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 }] p]
      fun q ↦ (∫ ξ in (0 : ℝ)..b, gapKernelZero kB q.1 q.2 ξ) - 1 / (U₀ * N₀) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun q hq ↦
      gapF_zero_eq_gapKernelZero hk hω hh hq.1 hq.2
  rw [ContinuousWithinAt, gapF_zero_eq_gapKernelZero hk hω hh hp.1 hp.2]
  exact (h_lim.sub_const (1 / (U₀ * N₀))).congr' hcongr.symm

private lemma continuousOn_gapFZeroFst (kB ωD hPlanck : ℝ) (hk : 0 < kB) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gapFZeroFst kB ωD hPlanck p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
  set b : ℝ := hbar hPlanck * ωD
  have hI_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ ξ in (0 : ℝ)..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)) ^ 2)
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := fun p hp ↦
    tendsto_integral_zero_b 1 (Filter.Eventually.of_forall fun q ↦ (continuous_const.div
      ((Real.continuous_cosh.comp ((cont_sqrt_add q.2).div_const (2 * kB * q.1))).pow 2)
      fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne').continuousOn)
      (Filter.Eventually.of_forall fun q ξ _ ↦ by
        rw [abs_of_pos (by positivity)]
        exact (div_le_one (by positivity)).mpr (cosh_sq_ge_one _))
      (fun ξ _ ↦ tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_const.div
        ((Real.continuous_cosh.continuousAt.comp (contAt_eta hk hp.1)).pow 2)
        (pow_ne_zero 2 (Real.cosh_pos _).ne')).tendsto)
  have hcoef : ContinuousOn (fun p : ℝ × ℝ ↦ -(1 / (2 * kB * p.1 ^ 2)))
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } :=
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_fst.pow 2))
      fun p (hp : p ∈ { q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 }) ↦
        mul_ne_zero (by positivity) (pow_ne_zero 2 hp.1.ne')).neg
  exact (hcoef.mul hI_cont).congr fun _ _ ↦ rfl

private lemma continuousOn_gapFZeroSnd (kB ωD hPlanck : ℝ) (hk : 0 < kB) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gapFZeroSnd kB ωD hPlanck p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
  set b : ℝ := hbar hPlanck * ωD
  obtain ⟨M, _, hM⟩ := exists_bound_auxG_zero
  have hI_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ ξ in (0 : ℝ)..b, auxG (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)))
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := fun p hp ↦
    tendsto_integral_zero_b M (Filter.Eventually.of_forall fun q ↦
      (contDiff_auxG.continuous.comp ((cont_sqrt_add q.2).div_const (2 * kB * q.1))).continuousOn)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq ξ _ ↦
        hM _ (by have hq1 : 0 < q.1 := hq.1; positivity))
      (fun ξ _ ↦ tendsto_nhdsWithin_of_tendsto_nhds
        (contDiff_auxG.continuous.continuousAt.comp (contAt_eta hk hp.1)).tendsto)
  have hcoef : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / (2 * (2 * kB * p.1) ^ 3))
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } :=
    continuousOn_const.div
      (continuousOn_const.mul ((continuousOn_const.mul continuousOn_fst).pow 3))
      fun p (hp : p ∈ { q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 }) ↦
        mul_ne_zero two_ne_zero (pow_ne_zero 3 (mul_ne_zero (by positivity) hp.1.ne'))
  exact (hcoef.mul hI_cont).congr fun _ _ ↦ rfl

/-! ### 3. Zero-cutoff squared gap function `gapRootZero` on `(0, T_c]` -/

/-- The `\varepsilon = 0` squared gap function `f_0(T)` solving `F_0(T, f_0(T)) = 0` on
`(0, T_c]`, extended by `0` outside `(0, T_c]`. -/
noncomputable def gapRootZero (kB ωD hPlanck N₀ U₀ Tc T : ℝ) : ℝ :=
  if T ∈ Ioc 0 Tc then
    Classical.epsilon fun y ↦ 0 ≤ y ∧ gapF 0 kB ωD hPlanck N₀ U₀ Tc T y = 0
  else 0

private lemma strictAntiOn_gapFZero_snd_Ici {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T) :
    StrictAntiOn (fun y ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc T y) (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := gapFZeroSnd kB ωD hPlanck T)
    (convex_Ici 0) ?_ ?_ (fun _ _ ↦ gapFZeroSnd_neg hk hω hh hT)
  · exact (continuousOn_gapFZero (N₀ := N₀) (U₀ := U₀) (Tc := Tc) hk hω hh).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hw ↦ ⟨hT, hw⟩
  · intro y hy; rw [interior_Ici] at hy
    exact (hasDerivAt_gapFZero_snd hk hω hh hT hy).hasDerivWithinAt

private lemma gapFZero_Ioo_zero_pos {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc)
    (hT : T ∈ Ioo 0 Tc) :
    0 < gapF 0 kB ωD hPlanck N₀ U₀ Tc T 0 := by
  have hanti : StrictAntiOn (fun t ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc t 0) (Ioi 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun t ↦ gapFZeroFst kB ωD hPlanck t 0) (convex_Ioi 0)
      (fun t ht ↦ (hasDerivAt_gapFZero_fst hk hω hh ht le_rfl).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht
        exact (hasDerivAt_gapFZero_fst hk hω hh ht le_rfl).hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Ioi] at ht; exact gapFZeroFst_neg hk hω hh ht)
  have hlt := hanti hT.1 hTc_def.1 hT.2
  dsimp only at hlt
  rwa [gapF_zero_Tc_zero hk hω hh hTc_def] at hlt

private lemma gapFZero_large_neg {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀) (hT : 0 < T) :
    gapF 0 kB ωD hPlanck N₀ U₀ Tc T ((hbar hPlanck * ωD * U₀ * N₀ + 1) ^ 2) < 0 := by
  set b : ℝ := hbar hPlanck * ωD
  set Y₀ : ℝ := (b * U₀ * N₀ + 1) ^ 2
  have hb : 0 < b := mul_pos (hbar_pos hh) hω
  have hY₀_rt : 0 < b * U₀ * N₀ + 1 := by positivity
  have hY₀ : 0 < Y₀ := sq_pos_of_pos hY₀_rt
  have hsqrt_Y₀ : Real.sqrt Y₀ = b * U₀ * N₀ + 1 := Real.sqrt_sq hY₀_rt.le
  rw [gapF_def, mul_zero]
  have hcont : ContinuousOn (fun ξ ↦ bcsIntegrand kB T Y₀ ξ) (uIcc 0 b) :=
    ((continuous_const.div (cont_sqrt_add Y₀)
      fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne').mul
      (Real.continuous_tanh.comp ((cont_sqrt_add Y₀).div_const (2 * kB * T)))).continuousOn.congr
      fun ξ _ ↦ bcsIntegrand_of_ne_zero kB hT.ne' Y₀ ξ
  have hint_le : ∫ ξ in (0 : ℝ)..b, bcsIntegrand kB T Y₀ ξ ≤
      ∫ _ in (0 : ℝ)..b, (1 / (b * U₀ * N₀ + 1) : ℝ) := by
    refine intervalIntegral.integral_mono_on hb.le hcont.intervalIntegrable
      intervalIntegrable_const fun ξ _ ↦ ?_
    rw [bcsIntegrand_of_ne_zero kB hT.ne' Y₀ ξ]
    have hinv : 1 / Real.sqrt (ξ ^ 2 + Y₀) ≤ 1 / (b * U₀ * N₀ + 1) := by
      rw [← hsqrt_Y₀]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hY₀)
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ]))
    calc (1 / Real.sqrt (ξ ^ 2 + Y₀)) * Real.tanh (Real.sqrt (ξ ^ 2 + Y₀) / (2 * kB * T))
        ≤ (1 / Real.sqrt (ξ ^ 2 + Y₀)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.tanh_lt_one _).le (by positivity)
      _ ≤ 1 / (b * U₀ * N₀ + 1) := by rwa [mul_one]
  have hconst : ∫ _ in (0 : ℝ)..b, (1 / (b * U₀ * N₀ + 1) : ℝ) = b / (b * U₀ * N₀ + 1) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  have hlt : b / (b * U₀ * N₀ + 1) < 1 / (U₀ * N₀) := by
    rw [div_lt_div_iff₀ hY₀_rt (mul_pos hU hN)]; nlinarith
  linarith [hint_le.trans_eq hconst]

private lemma gapRootZero_spec {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioc 0 Tc) :
    0 ≤ gapRootZero kB ωD hPlanck N₀ U₀ Tc T ∧
      gapF 0 kB ωD hPlanck N₀ U₀ Tc T (gapRootZero kB ωD hPlanck N₀ U₀ Tc T) = 0 := by
  have hex : ∃ y : ℝ, 0 ≤ y ∧ gapF 0 kB ωD hPlanck N₀ U₀ Tc T y = 0 := by
    rcases eq_or_lt_of_le hT.2 with rfl | hTlt
    · exact ⟨0, le_rfl, gapF_zero_Tc_zero hk hω hh hTc_def⟩
    · set Y₀ : ℝ := (hbar hPlanck * ωD * U₀ * N₀ + 1) ^ 2
      have hcont : ContinuousOn (fun y ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc T y) (Icc 0 Y₀) :=
        (continuousOn_gapFZero (N₀ := N₀) (U₀ := U₀) (Tc := Tc) hk hω hh).comp
          (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hT.1, hy.1⟩
      obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Ioo' (sq_nonneg _) hcont
        ⟨gapFZero_large_neg hω hh hN hU hT.1, gapFZero_Ioo_zero_pos hk hω hh hTc_def ⟨hT.1, hTlt⟩⟩
      exact ⟨y, hy_mem.1.le, hy_eq⟩
  rw [gapRootZero, ite_eq_left_iff.mpr fun h ↦ absurd hT h]
  exact Classical.epsilon_spec hex

/-- Nonnegativity of `gapRootZero` on `(0, T_c]`. -/
theorem gapRootZero_nonneg {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioc 0 Tc) :
    0 ≤ gapRootZero kB ωD hPlanck N₀ U₀ Tc T :=
  (gapRootZero_spec hk hω hh hN hU hTc_def hT).1

/-- `gapRootZero` solves the zero-cutoff gap equation `F_0(T, f_0(T)) = 0` on `(0, T_c]`. -/
theorem gapF_gapRootZero {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioc 0 Tc) :
    gapF 0 kB ωD hPlanck N₀ U₀ Tc T (gapRootZero kB ωD hPlanck N₀ U₀ Tc T) = 0 :=
  (gapRootZero_spec hk hω hh hN hU hTc_def hT).2

/-- Uniqueness of the nonnegative root of `y \mapsto F_0(T, y)` on `(0, T_c]`. -/
theorem gapRootZero_eq_of_solve {kB ωD hPlanck N₀ U₀ Tc T y : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioc 0 Tc)
    (hy : 0 ≤ y) (hsolve : gapF 0 kB ωD hPlanck N₀ U₀ Tc T y = 0) :
    y = gapRootZero kB ωD hPlanck N₀ U₀ Tc T :=
  (strictAntiOn_gapFZero_snd_Ici (N₀ := N₀) (U₀ := U₀) (Tc := Tc) hk hω hh hT.1).injOn
    hy (gapRootZero_nonneg hk hω hh hN hU hTc_def hT)
    (hsolve.trans (gapF_gapRootZero hk hω hh hN hU hTc_def hT).symm)

/-- Critical boundary value `f_0(T_c) = 0`. -/
theorem gapRootZero_Tc {kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) :
    gapRootZero kB ωD hPlanck N₀ U₀ Tc Tc = 0 :=
  (gapRootZero_eq_of_solve hk hω hh hN hU hTc_def (right_mem_Ioc.mpr hTc_def.1)
    le_rfl (gapF_zero_Tc_zero hk hω hh hTc_def)).symm

/-- Strict positivity `0 < f_0(T)` for `T \in (0, T_c)`. -/
theorem gapRootZero_pos {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    0 < gapRootZero kB ωD hPlanck N₀ U₀ Tc T := by
  refine lt_of_le_of_ne (gapRootZero_nonneg hk hω hh hN hU hTc_def ⟨hT.1, hT.2.le⟩) fun heq ↦ ?_
  have hf := gapF_gapRootZero hk hω hh hN hU hTc_def ⟨hT.1, hT.2.le⟩
  rw [← heq] at hf
  exact (gapFZero_Ioo_zero_pos hk hω hh hTc_def hT).ne' hf

/-- Continuity of `gapRootZero` on `(0, T_c]`. -/
theorem continuousOn_gapRootZero {kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (gapRootZero kB ωD hPlanck N₀ U₀ Tc) (Ioc 0 Tc) := by
  have hF_cont := continuousOn_gapFZero (N₀ := N₀) (U₀ := U₀) (Tc := Tc) hk hω hh
  let f₀ : ℝ → ℝ := gapRootZero kB ωD hPlanck N₀ U₀ Tc
  intro T hT
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro η hη
  have hy₀_nn : 0 ≤ f₀ T := gapRootZero_nonneg hk hω hh hN hU hTc_def hT
  have hy₀_eq : gapF 0 kB ωD hPlanck N₀ U₀ Tc T (f₀ T) = 0 :=
    gapF_gapRootZero hk hω hh hN hU hTc_def hT
  have h_upper : ∀ᶠ T' in 𝓝[Ioc 0 Tc] T, f₀ T' < f₀ T + η := by
    let y₂ : ℝ := f₀ T + η / 2
    have hy₂_nn : 0 ≤ y₂ := le_trans hy₀_nn (by dsimp [y₂]; linarith)
    have hF_neg : gapF 0 kB ωD hPlanck N₀ U₀ Tc T y₂ < 0 := by
      have hanti := strictAntiOn_gapFZero_snd_Ici (N₀ := N₀) (U₀ := U₀) (Tc := Tc) hk hω hh hT.1
      simpa [hy₀_eq] using hanti hy₀_nn hy₂_nn (by dsimp [y₂]; linarith)
    have hcont_y₂ : ContinuousWithinAt
        (fun t ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc t y₂) (Ioc 0 Tc) T :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ (ht : _ ∈ Ioc 0 Tc) ↦ ⟨ht.1, hy₂_nn⟩) T hT
    filter_upwards [hcont_y₂.eventually (Iio_mem_nhds hF_neg), self_mem_nhdsWithin] with T' hFT' hT'
    have hanti' := strictAntiOn_gapFZero_snd_Ici (N₀ := N₀) (U₀ := U₀) (Tc := Tc) hk hω hh hT'.1
    have hfT'_lt : f₀ T' < y₂ := by
      by_contra! hge
      have hle := hanti'.antitoneOn hy₂_nn (gapRootZero_nonneg hk hω hh hN hU hTc_def hT') hge
      rw [gapF_gapRootZero hk hω hh hN hU hTc_def hT'] at hle
      linarith [mem_Iio.mp hFT']
    exact lt_trans hfT'_lt (by dsimp [y₂]; linarith)
  have h_lower : ∀ᶠ T' in 𝓝[Ioc 0 Tc] T, f₀ T - η < f₀ T' := by
    rcases eq_or_lt_of_le hy₀_nn with hy₀_zero | hy₀_pos
    · filter_upwards [self_mem_nhdsWithin] with T' hT'
      linarith [gapRootZero_nonneg hk hω hh hN hU hTc_def hT']
    · let y₁ : ℝ := max (f₀ T / 2) (f₀ T - η / 2)
      have hy₁_pos : 0 < y₁ := lt_of_lt_of_le (half_pos hy₀_pos) (le_max_left _ _)
      have hF_pos : 0 < gapF 0 kB ωD hPlanck N₀ U₀ Tc T y₁ := by
        have hanti := strictAntiOn_gapFZero_snd_Ici (N₀ := N₀) (U₀ := U₀) (Tc := Tc) hk hω hh hT.1
        simpa [hy₀_eq] using hanti hy₁_pos.le hy₀_nn (max_lt (half_lt_self hy₀_pos) (by linarith))
      have hcont_y₁ : ContinuousWithinAt
          (fun t ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc t y₁) (Ioc 0 Tc) T :=
        (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ (ht : _ ∈ Ioc 0 Tc) ↦ ⟨ht.1, hy₁_pos.le⟩) T hT
      filter_upwards [hcont_y₁.eventually (Ioi_mem_nhds hF_pos), self_mem_nhdsWithin] with
        T' hFT' hT'
      have hanti' := strictAntiOn_gapFZero_snd_Ici (N₀ := N₀) (U₀ := U₀) (Tc := Tc) hk hω hh hT'.1
      have hy₁_lt_fT' : y₁ < f₀ T' := by
        by_contra! hle
        have hge := hanti'.antitoneOn (gapRootZero_nonneg hk hω hh hN hU hTc_def hT')
          hy₁_pos.le hle
        rw [gapF_gapRootZero hk hω hh hN hU hTc_def hT'] at hge
        linarith [mem_Ioi.mp hFT']
      exact lt_trans (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hy₁_lt_fT'
  filter_upwards [h_lower, h_upper] with T' hlo hhi
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_of_eq_zero_of_hasFDerivAt {F : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {T F_T F_Y : ℝ}
    (hf_cont : ContinuousAt f T)
    (hF_fd : HasFDerivAt F
      (F_T • ContinuousLinearMap.fst ℝ ℝ ℝ + F_Y • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, f T))
    (hf_zero : ∀ᶠ t in 𝓝 T, F (t, f t) = 0) (hFY : F_Y ≠ 0) :
    HasDerivAt f (-F_T / F_Y) T := by
  have hT_zero : F (T, f T) = 0 := hf_zero.self_of_nhds
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  have hFY_pos : 0 < |F_Y| := abs_pos.mpr hFY
  let C : ℝ := 2 * |F_T| / |F_Y| + 1
  have hC_pos : 0 < 1 + C := by positivity
  let δ₀ : ℝ := min (|F_Y| / 2) (η * |F_Y| / (1 + C))
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hFY_pos) (div_pos (mul_pos hη hFY_pos) hC_pos)
  have hbound := ((continuous_id.continuousAt.prodMk hf_cont).tendsto).eventually
    ((Asymptotics.isLittleO_iff.mp hF_fd.isLittleO) hδ₀)
  filter_upwards [hbound, hf_zero] with t hbd htz
  have hnorm_prod : ‖(t, f t) - (T, f T)‖ ≤ |t - T| + |f t - f T| := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by simp only [Prod.fst_sub, Real.norm_eq_abs]; linarith [abs_nonneg (f t - f T)],
      by simp only [Prod.snd_sub, Real.norm_eq_abs]; linarith [abs_nonneg (t - T)]⟩
  have h_err : |F_T * (t - T) + F_Y * (f t - f T)| ≤ δ₀ * (|t - T| + |f t - f T|) := by
    have h0 := hbd
    simp only [id_eq, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.fst_sub, Prod.snd_sub, htz, hT_zero,
      sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left hnorm_prod hδ₀.le)
  have h_tri : |F_Y| * |f t - f T| - |F_T| * |t - T| ≤ |F_T * (t - T) + F_Y * (f t - f T)| := by
    simpa [abs_mul, sub_neg_eq_add, add_comm] using
      abs_sub_abs_le_abs_sub (F_Y * (f t - f T)) (-(F_T * (t - T)))
  have hδ_le1 : δ₀ ≤ |F_Y| / 2 := min_le_left _ _
  have h_half : (|F_Y| / 2) * |f t - f T| ≤ (|F_T| + |F_Y| / 2) * |t - T| := by
    have h1 : (|F_Y| - δ₀) * |f t - f T| ≤ (|F_T| + δ₀) * |t - T| := by linarith
    exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans
      (h1.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  have h_lip : |f t - f T| ≤ C * |t - T| := by
    have h_eq1 : (|F_Y| / 2) * (C * |t - T|) = (|F_T| + |F_Y| / 2) * |t - T| := by
      dsimp [C]; field_simp [hFY_pos.ne']
    exact le_of_mul_le_mul_left (h_half.trans h_eq1.symm.le) (half_pos hFY_pos)
  have heq : |F_Y| * |f t - f T - (t - T) * (-F_T / F_Y)| =
      |F_T * (t - T) + F_Y * (f t - f T)| := by rw [← abs_mul]; congr 1; field_simp [hFY]; ring
  have h_final : |F_Y| * |f t - f T - (t - T) * (-F_T / F_Y)| ≤ |F_Y| * (η * |t - T|) := by
    calc |F_Y| * |f t - f T - (t - T) * (-F_T / F_Y)|
        = |F_T * (t - T) + F_Y * (f t - f T)| := heq
      _ ≤ δ₀ * ((1 + C) * |t - T|) := h_err.trans (mul_le_mul_of_nonneg_left (by linarith) hδ₀.le)
      _ = (δ₀ * (1 + C)) * |t - T| := by ring
      _ ≤ (η * |F_Y|) * |t - T| :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ hC_pos).mp (min_le_right _ _)) (abs_nonneg _)
      _ = |F_Y| * (η * |t - T|) := by ring
  simp only [Real.norm_eq_abs, smul_eq_mul]
  exact le_of_mul_le_mul_left h_final hFY_pos

private noncomputable def gapRootZeroDeriv (kB ωD hPlanck N₀ U₀ Tc T : ℝ) : ℝ :=
  -gapFZeroFst kB ωD hPlanck T (gapRootZero kB ωD hPlanck N₀ U₀ Tc T) /
    gapFZeroSnd kB ωD hPlanck T (gapRootZero kB ωD hPlanck N₀ U₀ Tc T)

private lemma hasDerivAt_gapRootZero_Ioo_aux {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt (gapRootZero kB ωD hPlanck N₀ U₀ Tc)
      (gapRootZeroDeriv kB ωD hPlanck N₀ U₀ Tc T) T := by
  let U : Set (ℝ × ℝ) := Ioo 0 Tc ×ˢ Ioi (0 : ℝ)
  have hU_sub : U ⊆ { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := fun _ hp ↦ ⟨hp.1.1, hp.2.le⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ gapF 0 kB ωD hPlanck N₀ U₀ Tc p.1 p.2
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ gapFZeroFst kB ωD hPlanck p.1 p.2
  let F₂ : ℝ × ℝ → ℝ := fun p ↦ gapFZeroSnd kB ωD hPlanck p.1 p.2
  let f₀ : ℝ → ℝ := gapRootZero kB ωD hPlanck N₀ U₀ Tc
  have hF_fd : HasFDerivAt F
      (F₁ (T, f₀ T) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        F₂ (T, f₀ T) • ContinuousLinearMap.snd ℝ ℝ ℝ) (T, f₀ T) :=
    @hasFDerivAt_of_continuous_partials F F₁ F₂ U (isOpen_Ioo.prod isOpen_Ioi)
      ((continuousOn_gapFZeroFst kB ωD hPlanck hk).mono hU_sub)
      ((continuousOn_gapFZeroSnd kB ωD hPlanck hk).mono hU_sub)
      (fun p hp ↦ hasDerivAt_gapFZero_fst hk hω hh hp.1.1 hp.2.le)
      (fun p hp ↦ hasDerivAt_gapFZero_snd hk hω hh hp.1.1 hp.2)
      (T, f₀ T) ⟨hT, gapRootZero_pos hk hω hh hN hU hTc_def hT⟩
  have hcont_at : ContinuousAt f₀ T :=
    (continuousOn_gapRootZero hk hω hh hN hU hTc_def).continuousAt (Ioc_mem_nhds hT.1 hT.2)
  have hzero : ∀ᶠ t in 𝓝 T, F (t, f₀ t) = 0 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hT) fun t ht ↦
      gapF_gapRootZero hk hω hh hN hU hTc_def ⟨ht.1, ht.2.le⟩
  exact hasDerivAt_of_eq_zero_of_hasFDerivAt hcont_at hF_fd hzero
    (gapFZeroSnd_neg hk hω hh hT.1).ne

private lemma continuousOn_gapRootZeroDeriv {kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (gapRootZeroDeriv kB ωD hPlanck N₀ U₀ Tc) (Ioc 0 Tc) := by
  let f₀ : ℝ → ℝ := gapRootZero kB ωD hPlanck N₀ U₀ Tc
  have hpair : ContinuousOn (fun T ↦ (T, f₀ T)) (Ioc 0 Tc) :=
    continuousOn_id.prodMk (continuousOn_gapRootZero hk hω hh hN hU hTc_def)
  have hsub : ∀ T ∈ Ioc 0 Tc, (T, f₀ T) ∈ { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } :=
    fun T hT ↦ ⟨hT.1, gapRootZero_nonneg hk hω hh hN hU hTc_def hT⟩
  have hnum := ((continuousOn_gapFZeroFst kB ωD hPlanck hk).comp hpair hsub).neg
  have hden := (continuousOn_gapFZeroSnd kB ωD hPlanck hk).comp hpair hsub
  exact (hnum.div hden fun T hT ↦ (gapFZeroSnd_neg hk hω hh hT.1).ne).congr fun T _ ↦ by
    simp [gapRootZeroDeriv, f₀]

private lemma gapRootZeroDeriv_Tc_eq {kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) :
    gapRootZeroDeriv kB ωD hPlanck N₀ U₀ Tc Tc = criticalDerivZero kB ωD hPlanck Tc := by
  have hTc : 0 < Tc := hTc_def.1
  have hkTc : 0 < 2 * kB * Tc := by positivity
  have hb : 0 < hbar hPlanck * ωD := mul_pos (hbar_pos hh) hω
  have hscale : ∀ φ : ℝ → ℝ,
      ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD), φ (Real.sqrt (ξ ^ 2 + 0) / (2 * kB * Tc)) =
        (2 * kB * Tc) * ∫ η in (0 : ℝ)..(hbar hPlanck * ωD / (2 * kB * Tc)), φ η := by
    intro φ
    have h1 : ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
          φ (Real.sqrt (ξ ^ 2 + 0) / (2 * kB * Tc)) =
        ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD), φ (ξ / (2 * kB * Tc)) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hb.le] at hξ
      rw [add_zero, Real.sqrt_sq hξ.1]
    have h2 := intervalIntegral.integral_comp_div
      (a := (0 : ℝ)) (b := hbar hPlanck * ωD) φ hkTc.ne'
    rw [zero_div, smul_eq_mul] at h2
    exact h1.trans h2
  have hu : 0 < hbar hPlanck * ωD / (2 * kB * Tc) := div_pos hb hkTc
  have hIg_neg : ∫ η in (0 : ℝ)..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η < 0 := by
    rw [← neg_pos, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_pos hu contDiff_auxG.continuous.neg.continuousOn
      (fun η _ ↦ neg_nonneg.mpr (auxG_neg η).le)
      ⟨0, left_mem_Icc.mpr hu.le, neg_pos.mpr (auxG_neg 0)⟩
  rw [gapRootZeroDeriv, criticalDerivZero_def, gapRootZero_Tc hk hω hh hN hU hTc_def,
    gapFZeroFst, gapFZeroSnd, hscale (fun η ↦ 1 / Real.cosh η ^ 2), hscale auxG]
  field_simp [hk.ne', hTc.ne', hIg_neg.ne]; ring

/-- Interior differentiability of `gapRootZero` on `(0, T_c)`. -/
theorem hasDerivAt_gapRootZero_Ioo {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt (gapRootZero kB ωD hPlanck N₀ U₀ Tc)
      (deriv (gapRootZero kB ωD hPlanck N₀ U₀ Tc) T) T := by
  have hd := hasDerivAt_gapRootZero_Ioo_aux hk hω hh hN hU hTc_def hT
  rwa [← hd.deriv] at hd

/-- Continuity of `deriv (gapRootZero ...)` at every interior point `T \in (0, T_c)`. -/
theorem continuousAt_deriv_gapRootZero_Ioo {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    ContinuousAt (deriv (gapRootZero kB ωD hPlanck N₀ U₀ Tc)) T := by
  have hc : ContinuousAt (gapRootZeroDeriv kB ωD hPlanck N₀ U₀ Tc) T :=
    (continuousOn_gapRootZeroDeriv hk hω hh hN hU hTc_def).continuousAt (Ioc_mem_nhds hT.1 hT.2)
  refine hc.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hT] with t ht
  exact (hasDerivAt_gapRootZero_Ioo_aux hk hω hh hN hU hTc_def ht).deriv.symm

/-- Left-hand limit `\lim_{T \uparrow T_c} f_0'(T) = criticalDerivZero ...`. -/
theorem tendsto_deriv_gapRootZero_Tc {kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) :
    Tendsto (deriv (gapRootZero kB ωD hPlanck N₀ U₀ Tc)) (𝓝[<] Tc)
      (𝓝 (criticalDerivZero kB ωD hPlanck Tc)) := by
  have hTc : 0 < Tc := hTc_def.1
  have hc : Tendsto (gapRootZeroDeriv kB ωD hPlanck N₀ U₀ Tc) (𝓝[<] Tc)
      (𝓝 (gapRootZeroDeriv kB ωD hPlanck N₀ U₀ Tc Tc)) :=
    ((continuousOn_gapRootZeroDeriv hk hω hh hN hU hTc_def Tc
      (right_mem_Ioc.mpr hTc)).mono Ioo_subset_Ioc_self).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsLT hTc)))
  rw [gapRootZeroDeriv_Tc_eq hk hω hh hN hU hTc_def] at hc
  refine hc.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hTc] with t ht
  exact (hasDerivAt_gapRootZero_Ioo_aux hk hω hh hN hU hTc_def ht).deriv.symm

/-- Left-hand critical derivative `HasDerivWithinAt f_0 (criticalDerivZero ...) (Iic T_c) T_c`. -/
theorem hasDerivWithinAt_gapRootZero_Tc {kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) :
    HasDerivWithinAt (gapRootZero kB ωD hPlanck N₀ U₀ Tc)
      (criticalDerivZero kB ωD hPlanck Tc) (Iic Tc) Tc := by
  have hTc : 0 < Tc := hTc_def.1
  have hcont : ContinuousWithinAt (gapRootZero kB ωD hPlanck N₀ U₀ Tc) (Ioo 0 Tc) Tc :=
    ((continuousOn_gapRootZero hk hω hh hN hU hTc_def) Tc (right_mem_Ioc.mpr hTc)).mono
      Ioo_subset_Ioc_self
  exact hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun t ht ↦ (hasDerivAt_gapRootZero_Ioo hk hω hh hN hU hTc_def
      ht).differentiableAt.differentiableWithinAt)
    hcont (Ioo_mem_nhdsLT hTc) (tendsto_deriv_gapRootZero_Tc hk hω hh hN hU hTc_def)

end Papers.arxiv_0808_3438
