/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_0808_3438.Defs
public import Papers.arxiv_0808_3438.GapExistence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_0808_3438.AuxiliaryHyperbolic
import Papers.arxiv_0808_3438.FirstPartials
import Papers.arxiv_0808_3438.PotentialReg
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Regularity of `\delta`, Continuity of `\Omega`, and Second-Order Phase Transition

This module formalizes Lemma 6.3, Lemma 6.4, and Theorem 2.3
of Shuji Watanabe's paper *A mathematical proof that the transition to a superconducting state is a
second-order phase transition* (`arXiv:0808.3438v1`, `main.tex`).

## Main declarations

* `Papers.«arxiv-0808.3438».gapPotentialDiff_Tc`,
  `Papers.«arxiv-0808.3438».gapPotentialDiff_deriv_gap_term_eq_zero`,
  `Papers.«arxiv-0808.3438».hasDerivAt_gapPotentialDiff_Ioo`,
  `Papers.«arxiv-0808.3438».hasDerivWithinAt_gapPotentialDiff_Tc`,
  `Papers.«arxiv-0808.3438».derivWithin_gapPotentialDiff_Ioc_Tc`,
  `Papers.«arxiv-0808.3438».hasDerivAt_deriv_gapPotentialDiff_Ioo`,
  `Papers.«arxiv-0808.3438».contDiffOn_two_gapPotentialDiff`,
  `Papers.«arxiv-0808.3438».tendsto_deriv2_gapPotentialDiff_Tc`,
  `Papers.«arxiv-0808.3438».deriv2_gapPotentialDiff_Tc_eq`:
  Lemma 6.3 (`\delta \in C^2((0, T_c])` with exact first and second derivatives and
  boundary values at `T_c`).
* `Papers.«arxiv-0808.3438».contDiffOn_one_thermodynamicalPotential`,
  `Papers.«arxiv-0808.3438».continuousOn_deriv2_thermodynamicalPotential`,
  `Papers.«arxiv-0808.3438».tendsto_deriv2_thermodynamicalPotential_left`,
  `Papers.«arxiv-0808.3438».tendsto_deriv2_thermodynamicalPotential_right`,
  `Papers.«arxiv-0808.3438».thermodynamicalPotential_deriv2_jump`:
  Lemma 6.4 (`\Omega \in C^1((0, \infty))`, `\Omega''` continuous off `T_c`, and exact jump
  of `\Omega''` across `T_c`).
* `Papers.«arxiv-0808.3438».not_continuousAt_deriv2_thermodynamicalPotential_Tc`,
  `Papers.«arxiv-0808.3438».theorem_phasetransition`:
  Theorem 2.3 (the transition at `T_c` is a second-order phase transition with
  the exact jump identity).

## Source correspondence

* `main.tex` §2 (Theorem 2.3) and §6 (Lemma 6.3,
  Lemma 6.4).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_0808_3438

/-! ### 1. Elementary algebraic, continuity, and parametric-integral helpers -/

private lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u :=
  add_pos zero_lt_one (Real.exp_pos u)

private lemma abs_log_one_add_exp_neg_div_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.log ((1 + Real.exp (-u)) / (1 + Real.exp (-v)))| ≤ Real.log 2 := by
  have ha0 : 0 ≤ Real.log (1 + Real.exp (-u)) := Real.log_nonneg (by linarith [Real.exp_pos (-u)])
  have hb0 : 0 ≤ Real.log (1 + Real.exp (-v)) := Real.log_nonneg (by linarith [Real.exp_pos (-v)])
  have ha2 : Real.log (1 + Real.exp (-u)) ≤ Real.log 2 :=
    Real.log_le_log (one_add_exp_pos _) (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)])
  have hb2 : Real.log (1 + Real.exp (-v)) ≤ Real.log 2 :=
    Real.log_le_log (one_add_exp_pos _) (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)])
  rw [Real.log_div (one_add_exp_pos _).ne' (one_add_exp_pos _).ne', abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma exp_div_one_add_exp_sq_le_one (u : ℝ) :
    Real.exp u / (1 + Real.exp u) ^ 2 ≤ 1 := by
  rw [div_le_one (sq_pos_of_pos (one_add_exp_pos u))]; nlinarith [Real.exp_pos u]

private lemma div_one_add_exp_abs_le (x u : ℝ) : |x / (1 + Real.exp u)| ≤ |x| := by
  rw [abs_div, abs_of_pos (one_add_exp_pos u)]
  exact div_le_self (abs_nonneg x) (by linarith [Real.exp_pos u])

private lemma abs_div_le_of_nonneg_of_pos {x A y B : ℝ}
    (hA : 0 ≤ A) (hx : |x| ≤ A) (hB : 0 < B) (hy : B ≤ y) : |x / y| ≤ A / B := by
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hB hy)]; exact div_le_div₀ hA hx hB hy

private lemma abs_sub_sub_le (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| := by
  linarith [abs_sub (x - y) z, abs_sub x y]

private lemma one_sub_two_div_one_add_exp (x : ℝ) :
    1 - 2 / (1 + Real.exp (2 * x)) = Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, two_mul, Real.exp_add]
  have he : 0 < Real.exp x := Real.exp_pos x
  have h1 : 0 < 1 + Real.exp x * Real.exp x := by positivity
  have h2 : 0 < (Real.exp x + (Real.exp x)⁻¹) / 2 := by positivity
  field_simp [he.ne', h1.ne', h2.ne']; ring

private lemma continuous_sqrt_sq_add (c : ℝ) : Continuous (fun ξ : ℝ ↦ Real.sqrt (ξ ^ 2 + c)) :=
  ((continuous_pow 2).fun_add continuous_const).sqrt

private lemma continuous_div_one_add_exp_comp {g f : ℝ → ℝ}
    (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun ξ ↦ g ξ / (1 + Real.exp (f ξ))) :=
  hg.div (continuous_const.add (Real.continuous_exp.comp hf))
    fun ξ ↦ (one_add_exp_pos (f ξ)).ne'

private lemma continuous_exp_div_one_add_exp_sq_comp {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun ξ ↦ Real.exp (f ξ) / (1 + Real.exp (f ξ)) ^ 2) :=
  (Real.continuous_exp.comp hf).div ((continuous_const.add (Real.continuous_exp.comp hf)).pow 2)
    fun ξ ↦ (sq_pos_of_pos (one_add_exp_pos (f ξ))).ne'

private lemma continuous_sq_mul_exp_div_one_add_exp_sq (c : ℝ) :
    Continuous (fun ξ : ℝ ↦ ξ ^ 2 * Real.exp (ξ / c) / (1 + Real.exp (ξ / c)) ^ 2) :=
  ((continuous_pow 2).fun_mul
    (continuous_exp_div_one_add_exp_sq_comp (continuous_id'.div_const c))).congr fun _ ↦ by ring

private lemma continuous_log_one_add_exp_div {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun ξ ↦ Real.log ((1 + Real.exp (f ξ)) / (1 + Real.exp (g ξ)))) :=
  ((continuous_const.add (Real.continuous_exp.comp hf)).div
    (continuous_const.add (Real.continuous_exp.comp hg))
    fun ξ ↦ (one_add_exp_pos (g ξ)).ne').log
    fun ξ ↦ div_ne_zero (one_add_exp_pos (f ξ)).ne' (one_add_exp_pos (g ξ)).ne'

private lemma hasDerivAt_log_one_add_exp_neg {u : ℝ → ℝ} {u' T : ℝ} (hu : HasDerivAt u u' T) :
    HasDerivAt (fun t ↦ Real.log (1 + Real.exp (-u t))) (-u' / (1 + Real.exp (u T))) T := by
  refine (((hu.fun_neg.exp).const_add 1).log (one_add_exp_pos _).ne').congr_deriv ?_
  have h1 := one_add_exp_pos (-u T); have h2 := one_add_exp_pos (u T)
  rw [Real.exp_neg]; field_simp [(Real.exp_pos (u T)).ne', h1.ne', h2.ne']; ring

private lemma hasDerivAt_div_one_add_exp_div_mul {v : ℝ → ℝ} {v' kB T : ℝ}
    (hk : kB ≠ 0) (hT : T ≠ 0) (hv : HasDerivAt v v' T) :
    HasDerivAt (fun t ↦ v t / (1 + Real.exp (v t / (kB * t))))
      (v' / (1 + Real.exp (v T / (kB * T))) -
        (Real.exp (v T / (kB * T)) / (1 + Real.exp (v T / (kB * T))) ^ 2) *
          (v' * v T / (kB * T) - v T ^ 2 / (kB * T ^ 2))) T := by
  have hden : HasDerivAt (fun t : ℝ ↦ kB * t) kB T := by
    simpa using (hasDerivAt_id T).const_mul kB
  have hq := hv.div hden (mul_ne_zero hk hT)
  have hinv : HasDerivAt (fun t ↦ 1 / (1 + Real.exp (v t / (kB * t))))
      (-(Real.exp (v T / (kB * T)) * ((v' * (kB * T) - v T * kB) / (kB * T) ^ 2)) /
        (1 + Real.exp (v T / (kB * T))) ^ 2) T := by
    simpa [one_div] using ((hq.exp).const_add 1).fun_inv (one_add_exp_pos _).ne'
  refine ((hv.fun_mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (mul_one_div _ _).symm)).congr_deriv ?_
  field_simp [hk, hT, (one_add_exp_pos (v T / (kB * T))).ne']; ring

private lemma continuousOn_intervalIntegral_Ioc {a b Tc : ℝ} {G : ℝ → ℝ → ℝ}
    (hG_ξ : ∀ t ∈ Ioc 0 Tc, ContinuousOn (G t) (uIcc a b))
    (hG_bd : ∃ C : ℝ, ∀ t ∈ Ioc 0 Tc, ∀ ξ ∈ uIcc a b, |G t ξ| ≤ C)
    (hG_t : ∀ ξ ∈ uIcc a b, ContinuousOn (fun t ↦ G t ξ) (Ioc 0 Tc)) :
    ContinuousOn (fun t ↦ ∫ ξ in a..b, G t ξ) (Ioc 0 Tc) := by
  obtain ⟨C, hC⟩ := hG_bd
  intro T hT
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (bound := fun _ ↦ C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((hG_ξ t ht).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with ξ hξ; rw [Real.norm_eq_abs]; exact hC t ht ξ (uIoc_subset_uIcc hξ)
  · filter_upwards with ξ hξ; exact hG_t ξ (uIoc_subset_uIcc hξ) T hT

private lemma hasDerivAt_intervalIntegral_Ioo {a b Tc T : ℝ} {Φ Φ' : ℝ → ℝ → ℝ}
    (hT : T ∈ Ioo 0 Tc) (hΦ_ξ : ∀ t ∈ Ioo 0 Tc, ContinuousOn (Φ t) (uIcc a b))
    (hΦ'_ξ : ContinuousOn (Φ' T) (uIcc a b))
    (h_bd : ∃ M : ℝ, ∀ t ∈ Ioo (T / 2) ((T + Tc) / 2), ∀ ξ ∈ uIcc a b, |Φ' t ξ| ≤ M)
    (h_diff : ∀ t ∈ Ioo (T / 2) ((T + Tc) / 2), ∀ ξ ∈ uIcc a b,
      HasDerivAt (fun τ ↦ Φ τ ξ) (Φ' t ξ) t) :
    HasDerivAt (fun t ↦ ∫ ξ in a..b, Φ t ξ) (∫ ξ in a..b, Φ' T ξ) T := by
  obtain ⟨M, hM⟩ := h_bd
  set s : Set ℝ := Ioo (T / 2) ((T + Tc) / 2)
  have hs : s ∈ 𝓝 T := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hT.1, by linarith [hT.2]⟩
  have hs_sub : s ⊆ Ioo 0 Tc := fun t ht ↦ ⟨lt_trans (half_pos hT.1) ht.1, by linarith [ht.2, hT.2]⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) (bound := fun _ ↦ M) hs ?_ (hΦ_ξ T hT).intervalIntegrable
    ((hΦ'_ξ.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with t ht
    exact ((hΦ_ξ t (hs_sub ht)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards with ξ hξ t ht; rw [Real.norm_eq_abs]; exact hM t ht ξ (uIoc_subset_uIcc hξ)
  · filter_upwards with ξ hξ t ht; exact h_diff t ht ξ (uIoc_subset_uIcc hξ)

private lemma gapRoot_derivWithin_bound {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ∃ Mf : ℝ, 0 ≤ Mf ∧
      ∀ t ∈ Icc 0 Tc, |derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) t| ≤ Mf := by
  have hTc : 0 < Tc := hTc_def.1
  have hcd := (contDiffOn_one_gapRoot hε hk hω hh hN hU hTc_def hsmall).continuousOn_derivWithin
    (uniqueDiffOn_Icc hTc) le_rfl
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hTc.le⟩ hcd.abs
  exact ⟨|derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) t₀|, abs_nonneg _,
    fun t ht ↦ ht₀ ht⟩

private lemma deriv_gapRoot_eq_derivWithin_Icc {ε kB ωD hPlanck N₀ U₀ Tc t : ℝ}
    (ht : t ∈ Ioo 0 Tc) :
    deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) t =
      derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) t :=
  (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm

private lemma sqrt_sq_add_gapRoot_bounds {ε kB ωD hPlanck N₀ U₀ Tc t ξ : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (ht : t ∈ Icc 0 Tc)
    (hξ : ξ ∈ uIcc (2 * kB * Tc * ε) (hbar hPlanck * ωD)) :
    2 * kB * Tc * ε ≤ Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc t) ∧
      Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc t) ≤
        Real.sqrt ((hbar hPlanck * ωD) ^ 2 + 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) := by
  have hTc : 0 < Tc := hTc_def.1
  rw [uIcc_of_le (aux_interval_bounds hε hk hN hU hTc hsmall).le] at hξ
  have ha0 : 0 ≤ 2 * kB * Tc * ε := by positivity
  have hf_nn := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ht
  have hf_lt := gapRoot_lt_two_deltaZero_sq hε hk hω hh hN hU hTc_def hsmall ht
  refine ⟨?_, Real.sqrt_le_sqrt (by nlinarith [hξ.2, le_trans ha0 hξ.1])⟩
  simpa [Real.sqrt_sq ha0] using Real.sqrt_le_sqrt (show (2 * kB * Tc * ε) ^ 2 ≤
    ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc t by nlinarith [hξ.1])

private lemma hasDerivAt_sqrt_sq_add_gapRoot {ε kB ωD hPlanck N₀ U₀ Tc t ξ : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (ht : t ∈ Ioo 0 Tc)
    (hξ : ξ ∈ uIcc (2 * kB * Tc * ε) (hbar hPlanck * ωD)) :
    HasDerivAt (fun τ ↦ Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc τ))
      (deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) t /
        (2 * Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc t))) t := by
  have hf : HasDerivAt (gapRoot ε kB ωD hPlanck N₀ U₀ Tc)
      (deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) t) t := by
    have h := hasDerivAt_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall ht; rwa [h.deriv]
  have hrad := integrand_arg_pos hε hk hTc_def.1 hξ
    (gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ⟨ht.1.le, ht.2.le⟩)
    (aux_interval_bounds hε hk hN hU hTc_def.1 hsmall).le
  refine ((hf.const_add (ξ ^ 2)).sqrt hrad.ne').congr_deriv (by ring)

private lemma intervalIntegrable_inv_sqrt_one_add_exp {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    IntervalIntegrable
      (fun ξ ↦ 1 / (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (kB * T)))))
      volume (2 * kB * Tc * ε) (hbar hPlanck * ωD) := by
  have hTc : 0 < Tc := hTc_def.1
  have ha : 0 < 2 * kB * Tc * ε := by positivity
  have hE := continuous_sqrt_sq_add (gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)
  refine ContinuousOn.intervalIntegrable (continuousOn_const.div (hE.fun_mul
    (continuous_const.add (Real.continuous_exp.comp (hE.div_const (kB * T))))).continuousOn
    fun ξ hξ ↦ ?_)
  have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall ⟨hT.1.le, hT.2.le⟩ hξ).1
  exact (mul_pos (lt_of_lt_of_le ha hEa) (one_add_exp_pos _)).ne'

/-! ### 2. Lemma 6.3: regularity and derivatives of `\delta` on `(0, T_c]` -/

/-- At `T = T_c`, `\delta(T_c) = 0` (Eq. (6.1)). -/
theorem gapPotentialDiff_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) Tc = 0 := by
  have hTc := hTc_def.1
  have hab := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  rw [gapPotentialDiff_def, gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall]
  have h1 : ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), Real.sqrt (ξ ^ 2 + 0) - ξ = 0 := by
    refine (intervalIntegral.integral_congr fun ξ hξ ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hab] at hξ
    rw [add_zero, Real.sqrt_sq (le_trans (by positivity) hξ.1), sub_self]
  have h2 : ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
      Real.log ((1 + Real.exp (-Real.sqrt (ξ ^ 2 + 0) / (kB * Tc))) /
        (1 + Real.exp (-ξ / (kB * Tc)))) = 0 := by
    refine (intervalIntegral.integral_congr fun ξ hξ ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hab] at hξ
    rw [add_zero, Real.sqrt_sq (le_trans (by positivity) hξ.1),
      div_self (one_add_exp_pos _).ne', Real.log_one]
  rw [h1, h2]; ring

/-- Vanishing of the `f'(T)` coefficient in `\partial \delta / \partial T` via the gap equation
`F(T, f(T)) = 0` (`main.tex` lines 819–831). -/
theorem gapPotentialDiff_deriv_gap_term_eq_zero {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioc 0 Tc) :
    1 / U₀ -
        N₀ *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            (1 / Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)) *
              Real.tanh (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (2 * kB * T))) =
      0 := by
  have hsolve := gapF_gapRoot hε hk hω hh hN hU hTc_def hsmall ⟨hT.1.le, hT.2⟩
  rw [gapF_def] at hsolve
  have hint : ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
      bcsIntegrand kB T (gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) ξ =
      ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        (1 / Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)) *
          Real.tanh (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (2 * kB * T)) :=
    intervalIntegral.integral_congr fun ξ _ ↦ bcsIntegrand_of_ne_zero kB hT.1.ne' _ ξ
  rw [hint] at hsolve
  have heq : 1 / U₀ - N₀ * (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          (1 / Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)) *
            Real.tanh (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (2 * kB * T))) =
      -N₀ * ((∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            (1 / Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)) *
              Real.tanh (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (2 * kB * T))) -
          1 / (U₀ * N₀)) := by
    field_simp [hN.ne', hU.ne']; ring
  rw [heq, hsolve, mul_zero]

private noncomputable def deltaLogIntegral (ε kB ωD hPlanck N₀ U₀ Tc T : ℝ) : ℝ :=
  ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
    Real.log
      ((1 + Real.exp (-Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (kB * T))) /
        (1 + Real.exp (-ξ / (kB * T))))

private noncomputable def deltaFermiIntegral (ε kB ωD hPlanck N₀ U₀ Tc T : ℝ) : ℝ :=
  ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
    (ξ / (1 + Real.exp (ξ / (kB * T))) -
      Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) /
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (kB * T))))

private noncomputable def deltaDerivExpr (ε kB ωD hPlanck N₀ U₀ Tc T : ℝ) : ℝ :=
  -4 * N₀ * kB * deltaLogIntegral ε kB ωD hPlanck N₀ U₀ Tc T +
    (4 * N₀ / T) * deltaFermiIntegral ε kB ωD hPlanck N₀ U₀ Tc T

private noncomputable def deltaDeriv2Expr (ε kB ωD hPlanck N₀ U₀ Tc T : ℝ) : ℝ :=
  (4 * N₀ / (kB * T ^ 3)) *
      (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        ξ ^ 2 * Real.exp (ξ / (kB * T)) / (1 + Real.exp (ξ / (kB * T))) ^ 2) -
    (4 * N₀ / (kB * T ^ 3)) *
      (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (kB * T)) /
          (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (kB * T))) ^ 2 *
          (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T -
            T * derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) T / 2))

private lemma hasDerivAt_deltaSqrtIntegral {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt
      (fun t ↦ ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc t) - ξ)
      ((deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T / 2) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          1 / Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T)) T := by
  let f := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  have hTc := hTc_def.1
  have ha : 0 < 2 * kB * Tc * ε := by positivity
  obtain ⟨Mf, hMf_nn, hMf⟩ := gapRoot_derivWithin_bound hε hk hω hh hN hU hTc_def hsmall
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ Real.sqrt (ξ ^ 2 + f t) - ξ
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦ deriv f t / (2 * Real.sqrt (ξ ^ 2 + f t))
  have hmain := hasDerivAt_intervalIntegral_Ioo (a := 2 * kB * Tc * ε) (b := hbar hPlanck * ωD)
    (Tc := Tc) (Φ := Φ) (Φ' := Φ') hT
    (fun t _ ↦ ((continuous_sqrt_sq_add (f t)).fun_sub continuous_id').continuousOn) ?_ ?_ ?_
  · refine hmain.congr_deriv ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp [Φ']; ring
  · refine continuousOn_const.div (continuous_const.mul (continuous_sqrt_sq_add (f T))).continuousOn
      fun ξ hξ ↦ ?_
    have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
      ⟨hT.1.le, hT.2.le⟩ hξ).1
    exact (mul_pos zero_lt_two (lt_of_lt_of_le ha hEa)).ne'
  · refine ⟨Mf / (2 * (2 * kB * Tc * ε)), fun t ht ξ hξ ↦ ?_⟩
    have ht_ioo : t ∈ Ioo 0 Tc := ⟨lt_trans (half_pos hT.1) ht.1, by linarith [ht.2, hT.2]⟩
    have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
      ⟨ht_ioo.1.le, ht_ioo.2.le⟩ hξ).1
    have hder : |deriv f t| ≤ Mf := by
      rw [deriv_gapRoot_eq_derivWithin_Icc ht_ioo]; exact hMf t ⟨ht_ioo.1.le, ht_ioo.2.le⟩
    exact abs_div_le_of_nonneg_of_pos hMf_nn hder (by positivity) (by gcongr)
  · intro t ht ξ hξ
    have ht_ioo : t ∈ Ioo 0 Tc := ⟨lt_trans (half_pos hT.1) ht.1, by linarith [ht.2, hT.2]⟩
    exact (hasDerivAt_sqrt_sq_add_gapRoot hε hk hω hh hN hU hTc_def hsmall ht_ioo hξ).sub_const ξ

private lemma hasDerivAt_deltaLogIntegral {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt (deltaLogIntegral ε kB ωD hPlanck N₀ U₀ Tc)
      ((-(1 / (kB * T ^ 2))) * deltaFermiIntegral ε kB ωD hPlanck N₀ U₀ Tc T -
        (deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T / (2 * kB * T)) *
          ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            1 / (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
              (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) /
                (kB * T))))) T := by
  have hTc := hTc_def.1
  have ha : 0 < 2 * kB * Tc * ε := by positivity
  have hab := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  obtain ⟨Mf, hMf_nn, hMf⟩ := gapRoot_derivWithin_bound hε hk hω hh hN hU hTc_def hsmall
  let f := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  let E0 : ℝ := Real.sqrt ((hbar hPlanck * ωD) ^ 2 + 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2)
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦
    Real.log ((1 + Real.exp (-Real.sqrt (ξ ^ 2 + f t) / (kB * t))) /
      (1 + Real.exp (-ξ / (kB * t))))
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    -((deriv f t / (2 * Real.sqrt (ξ ^ 2 + f t) * (kB * t)) -
        Real.sqrt (ξ ^ 2 + f t) / (kB * t ^ 2)) /
      (1 + Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t)))) -
      (ξ / (kB * t ^ 2)) / (1 + Real.exp (ξ / (kB * t)))
  have hmain := hasDerivAt_intervalIntegral_Ioo (a := 2 * kB * Tc * ε) (b := hbar hPlanck * ωD)
    (Tc := Tc) (Φ := Φ) (Φ' := Φ') hT (fun t _ ↦ (continuous_log_one_add_exp_div
      ((continuous_sqrt_sq_add (f t)).fun_neg.div_const (kB * t))
      (continuous_id'.fun_neg.div_const (kB * t))).continuousOn) ?_ ?_ ?_
  · refine hmain.congr_deriv ?_
    have hE := continuous_sqrt_sq_add (f T)
    have hc1 : IntervalIntegrable (fun ξ ↦ ξ / (1 + Real.exp (ξ / (kB * T))) -
        Real.sqrt (ξ ^ 2 + f T) / (1 + Real.exp (Real.sqrt (ξ ^ 2 + f T) / (kB * T))))
        volume (2 * kB * Tc * ε) (hbar hPlanck * ωD) :=
      ((continuous_div_one_add_exp_comp continuous_id' (continuous_id'.div_const (kB * T))).fun_sub
        (continuous_div_one_add_exp_comp hE
          (hE.div_const (kB * T)))).continuousOn.intervalIntegrable
    have hc2 := intervalIntegrable_inv_sqrt_one_add_exp hε hk hω hh hN hU hTc_def hsmall hT
    symm; dsimp [deltaFermiIntegral]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hc1.const_mul _) (hc2.const_mul _)]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
      ⟨hT.1.le, hT.2.le⟩ hξ).1
    have hEs : 0 < Real.sqrt (ξ ^ 2 + f T) := lt_of_lt_of_le ha hEa
    have hd1 := one_add_exp_pos (Real.sqrt (ξ ^ 2 + f T) / (kB * T))
    have hd2 := one_add_exp_pos (ξ / (kB * T))
    dsimp [Φ', f] at hd1 hEs ⊢
    field_simp [hk.ne', hT.1.ne', hEs.ne', hd1.ne', hd2.ne']; ring
  · have hE := continuous_sqrt_sq_add (f T)
    have hnum : ContinuousOn (fun ξ ↦ deriv f T / (2 * Real.sqrt (ξ ^ 2 + f T) * (kB * T)) -
        Real.sqrt (ξ ^ 2 + f T) / (kB * T ^ 2)) (uIcc (2 * kB * Tc * ε) (hbar hPlanck * ωD)) := by
      refine (continuousOn_const.div ((continuous_const.mul hE).mul_const (kB * T)).continuousOn
        fun ξ hξ ↦ ?_).fun_sub (hE.div_const (kB * T ^ 2)).continuousOn
      have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
        ⟨hT.1.le, hT.2.le⟩ hξ).1
      have hT0 := hT.1
      exact (mul_pos (mul_pos zero_lt_two (lt_of_lt_of_le ha hEa)) (by positivity)).ne'
    exact (hnum.div (continuous_const.add (Real.continuous_exp.comp
      (hE.div_const (kB * T)))).continuousOn fun _ _ ↦ (one_add_exp_pos _).ne').neg.fun_sub
      (continuous_div_one_add_exp_comp (continuous_id'.div_const (kB * T ^ 2))
        (continuous_id'.div_const (kB * T))).continuousOn
  · refine ⟨Mf / (2 * (2 * kB * Tc * ε) * (kB * (T / 2))) + E0 / (kB * (T / 2) ^ 2) +
        (hbar hPlanck * ωD) / (kB * (T / 2) ^ 2), fun t ht ξ hξu ↦ ?_⟩
    have ht_ioo : t ∈ Ioo 0 Tc := ⟨lt_trans (half_pos hT.1) ht.1, by linarith [ht.2, hT.2]⟩
    have hE := sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
      ⟨ht_ioo.1.le, ht_ioo.2.le⟩ hξu
    have hξ_ab : 2 * kB * Tc * ε ≤ ξ ∧ ξ ≤ hbar hPlanck * ωD := by rwa [uIcc_of_le hab] at hξu
    have hder : |deriv f t| ≤ Mf := by
      rw [deriv_gapRoot_eq_derivWithin_Icc ht_ioo]; exact hMf t ⟨ht_ioo.1.le, ht_ioo.2.le⟩
    have hT0 := hT.1
    have ht1 : |deriv f t / (2 * Real.sqrt (ξ ^ 2 + f t) * (kB * t))| ≤
        Mf / (2 * (2 * kB * Tc * ε) * (kB * (T / 2))) :=
      abs_div_le_of_nonneg_of_pos hMf_nn hder
        (by positivity) (by gcongr <;> [exact hE.1; exact ht.1.le])
    have ht2 : |Real.sqrt (ξ ^ 2 + f t) / (kB * t ^ 2)| ≤ E0 / (kB * (T / 2) ^ 2) :=
      abs_div_le_of_nonneg_of_pos (Real.sqrt_nonneg _)
        (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hE.2)
        (by positivity) (by gcongr; exact ht.1.le)
    have ht3 : |ξ / (kB * t ^ 2)| ≤ (hbar hPlanck * ωD) / (kB * (T / 2) ^ 2) :=
      abs_div_le_of_nonneg_of_pos (ha.le.trans hab)
        (by rw [abs_of_nonneg (ha.le.trans hξ_ab.1)]; exact hξ_ab.2)
        (by positivity) (by gcongr; exact ht.1.le)
    have hp1 : |((deriv f t / (2 * Real.sqrt (ξ ^ 2 + f t) * (kB * t)) -
          Real.sqrt (ξ ^ 2 + f t) / (kB * t ^ 2)) /
          (1 + Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t))))| ≤
        Mf / (2 * (2 * kB * Tc * ε) * (kB * (T / 2))) + E0 / (kB * (T / 2) ^ 2) :=
      (div_one_add_exp_abs_le _ _).trans ((abs_sub _ _).trans (add_le_add ht1 ht2))
    have hp2 : |(ξ / (kB * t ^ 2)) / (1 + Real.exp (ξ / (kB * t)))| ≤
        (hbar hPlanck * ωD) / (kB * (T / 2) ^ 2) :=
      (div_one_add_exp_abs_le _ _).trans ht3
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact hp1) hp2)
  · intro t ht ξ hξu
    have ht_ioo : t ∈ Ioo 0 Tc := ⟨lt_trans (half_pos hT.1) ht.1, by linarith [ht.2, hT.2]⟩
    have ht0 := ht_ioo.1
    have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
      ⟨ht0.le, ht_ioo.2.le⟩ hξu).1
    have hEs : 0 < Real.sqrt (ξ ^ 2 + f t) := lt_of_lt_of_le ha hEa
    have hden : HasDerivAt (fun τ : ℝ ↦ kB * τ) kB t := by
      simpa using (hasDerivAt_id t).const_mul kB
    have hu1 : HasDerivAt (fun τ ↦ Real.sqrt (ξ ^ 2 + f τ) / (kB * τ))
        (deriv f t / (2 * Real.sqrt (ξ ^ 2 + f t) * (kB * t)) -
          Real.sqrt (ξ ^ 2 + f t) / (kB * t ^ 2)) t := by
      refine ((hasDerivAt_sqrt_sq_add_gapRoot hε hk hω hh hN hU hTc_def hsmall ht_ioo hξu).div
        hden (mul_ne_zero hk.ne' ht0.ne')).congr_deriv ?_
      change (deriv f t / (2 * Real.sqrt (ξ ^ 2 + f t)) * (kB * t) -
        Real.sqrt (ξ ^ 2 + f t) * kB) / (kB * t) ^ 2 = _
      field_simp [hk.ne', ht0.ne', hEs.ne']
    have hu2 : HasDerivAt (fun τ ↦ ξ / (kB * τ)) (-(ξ / (kB * t ^ 2))) t := by
      refine ((hasDerivAt_const t ξ).div hden (mul_ne_zero hk.ne' ht0.ne')).congr_deriv ?_
      field_simp [hk.ne', ht0.ne']; ring
    have hcongr : (fun τ ↦ Φ τ ξ) = fun τ ↦
        Real.log (1 + Real.exp (-(Real.sqrt (ξ ^ 2 + f τ) / (kB * τ)))) -
          Real.log (1 + Real.exp (-(ξ / (kB * τ)))) := by
      ext τ; dsimp [Φ]
      rw [Real.log_div (one_add_exp_pos _).ne' (one_add_exp_pos _).ne', neg_div, neg_div]
    rw [hcongr]
    exact ((hasDerivAt_log_one_add_exp_neg hu1).sub
      (hasDerivAt_log_one_add_exp_neg hu2)).congr_deriv (by dsimp [Φ']; ring)

/-- First derivative of `\delta(T)` on `(0, T_c)` (`main.tex` lines 819–830, with the gap-equation
coefficient of `f'(T)` eliminated). -/
theorem hasDerivAt_gapPotentialDiff_Ioo {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt
      (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc))
      (-4 * N₀ * kB *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            Real.log
              ((1 + Real.exp
                  (-Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (kB * T))) /
                (1 + Real.exp (-ξ / (kB * T))))) +
        (4 * N₀ / T) *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            (ξ / (1 + Real.exp (ξ / (kB * T))) -
              Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) /
                (1 + Real.exp
                  (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (kB * T)))))) T := by
  let f := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  have hTc := hTc_def.1
  have ha : 0 < 2 * kB * Tc * ε := by positivity
  have hf : HasDerivAt f (deriv f T) T := by
    have h := hasDerivAt_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall hT; rwa [h.deriv]
  have h1 : HasDerivAt (fun t ↦ f t / U₀) (deriv f T / U₀) T := hf.div_const U₀
  have h2 := (hasDerivAt_deltaSqrtIntegral hε hk hω hh hN hU hTc_def hsmall hT).const_mul (2 * N₀)
  have hlin : HasDerivAt (fun t : ℝ ↦ 4 * N₀ * kB * t) (4 * N₀ * kB) T := by
    simpa using (hasDerivAt_id T).const_mul (4 * N₀ * kB)
  have hδ := (h1.sub h2).sub (hlin.fun_mul (hasDerivAt_deltaLogIntegral hε hk hω hh hN hU hTc_def
    hsmall hT))
  have hcongr : gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc f = fun t ↦
      f t / U₀ - 2 * N₀ * (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        Real.sqrt (ξ ^ 2 + f t) - ξ) -
        4 * N₀ * kB * t * deltaLogIntegral ε kB ωD hPlanck N₀ U₀ Tc t := by
    ext t; exact gapPotentialDiff_def ε kB ωD hPlanck N₀ U₀ Tc f t
  rw [hcongr]; refine hδ.congr_deriv ?_
  have hcA : IntervalIntegrable (fun ξ ↦ 1 / Real.sqrt (ξ ^ 2 + f T)) volume
      (2 * kB * Tc * ε) (hbar hPlanck * ωD) := by
    refine ContinuousOn.intervalIntegrable
      (continuousOn_const.div (continuous_sqrt_sq_add (f T)).continuousOn fun ξ hξ ↦ ?_)
    have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
      ⟨hT.1.le, hT.2.le⟩ hξ).1
    exact (lt_of_lt_of_le ha hEa).ne'
  have hcB := intervalIntegrable_inv_sqrt_one_add_exp hε hk hω hh hN hU hTc_def hsmall hT
  have hc_tanh :
      (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), 1 / Real.sqrt (ξ ^ 2 + f T)) -
        2 * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), 1 / (Real.sqrt (ξ ^ 2 + f T) *
          (1 + Real.exp (Real.sqrt (ξ ^ 2 + f T) / (kB * T)))) =
      ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), (1 / Real.sqrt (ξ ^ 2 + f T)) *
        Real.tanh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hcA (hcB.const_mul 2)]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
      ⟨hT.1.le, hT.2.le⟩ hξ).1
    have hEs : 0 < Real.sqrt (ξ ^ 2 + f T) := lt_of_lt_of_le ha hEa
    have harg : Real.sqrt (ξ ^ 2 + f T) / (kB * T) =
        2 * (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) := by ring
    rw [← one_sub_two_div_one_add_exp (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)), ← harg]
    have hd := one_add_exp_pos (Real.sqrt (ξ ^ 2 + f T) / (kB * T))
    dsimp [f] at hd ⊢; field_simp [hEs.ne', hd.ne']
  have hgap0 := gapPotentialDiff_deriv_gap_term_eq_zero hε hk hω hh hN hU hTc_def hsmall
    ⟨hT.1, hT.2.le⟩
  change _ = deltaDerivExpr ε kB ωD hPlanck N₀ U₀ Tc T
  calc deriv f T / U₀ - 2 * N₀ * (deriv f T / 2 * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        1 / Real.sqrt (ξ ^ 2 + f T)) -
      (4 * N₀ * kB * deltaLogIntegral ε kB ωD hPlanck N₀ U₀ Tc T +
        4 * N₀ * kB * T *
          (-(1 / (kB * T ^ 2)) * deltaFermiIntegral ε kB ωD hPlanck N₀ U₀ Tc T -
            deriv f T / (2 * kB * T) * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
              1 / (Real.sqrt (ξ ^ 2 + f T) *
                (1 + Real.exp (Real.sqrt (ξ ^ 2 + f T) / (kB * T))))))
      = deriv f T * (1 / U₀ - N₀ * ((∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            1 / Real.sqrt (ξ ^ 2 + f T)) -
          2 * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            1 / (Real.sqrt (ξ ^ 2 + f T) *
              (1 + Real.exp (Real.sqrt (ξ ^ 2 + f T) / (kB * T)))))) +
        deltaDerivExpr ε kB ωD hPlanck N₀ U₀ Tc T := by
          dsimp [deltaDerivExpr]; field_simp [hk.ne', hT.1.ne', hU.ne']; ring
    _ = deltaDerivExpr ε kB ωD hPlanck N₀ U₀ Tc T := by rw [hc_tanh, hgap0, mul_zero, zero_add]

private lemma continuousOn_deltaLogIntegral {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (deltaLogIntegral ε kB ωD hPlanck N₀ U₀ Tc) (Ioc 0 Tc) := by
  have hTc := hTc_def.1
  have hab := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have hf_cont : ContinuousOn (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Ioc 0 Tc) :=
    (continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall).mono Ioc_subset_Icc_self
  refine continuousOn_intervalIntegral_Ioc
    (fun t _ ↦ (continuous_log_one_add_exp_div
      ((continuous_sqrt_sq_add (gapRoot ε kB ωD hPlanck N₀ U₀ Tc t)).fun_neg.div_const (kB * t))
      (continuous_id'.fun_neg.div_const (kB * t))).continuousOn)
    ⟨Real.log 2, fun t ht ξ hξu ↦ ?_⟩ (fun ξ _ T hT ↦ ?_)
  · have ht0 := ht.1; rw [uIcc_of_le hab] at hξu; have ha0 : 0 ≤ 2 * kB * Tc * ε := by positivity
    have hu : 0 ≤ Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc t) / (kB * t) := by
      positivity
    simpa [neg_div] using abs_log_one_add_exp_neg_div_le hu
      (div_nonneg (ha0.trans hξu.1) (mul_pos hk ht0).le)
  · have hden : kB * T ≠ 0 := (mul_pos hk hT.1).ne'
    have h1 : ContinuousWithinAt (fun t ↦ 1 + Real.exp (-Real.sqrt (ξ ^ 2 +
        gapRoot ε kB ωD hPlanck N₀ U₀ Tc t) / (kB * t))) (Ioc 0 Tc) T :=
      continuousWithinAt_const.add (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        ((((continuousWithinAt_const (b := ξ ^ 2).add (hf_cont T hT)).sqrt).neg).div
          (continuousWithinAt_const.mul continuousWithinAt_id) hden))
    have h2 : ContinuousWithinAt (fun t ↦ 1 + Real.exp (-ξ / (kB * t))) (Ioc 0 Tc) T :=
      continuousWithinAt_const.add (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.div (continuousWithinAt_const.mul continuousWithinAt_id) hden))
    exact (h1.div h2 (one_add_exp_pos _).ne').log
      (div_ne_zero (one_add_exp_pos _).ne' (one_add_exp_pos _).ne')

private lemma continuousOn_deltaFermiIntegral {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (deltaFermiIntegral ε kB ωD hPlanck N₀ U₀ Tc) (Ioc 0 Tc) := by
  set b : ℝ := hbar hPlanck * ωD
  have hTc := hTc_def.1; have ha0 : 0 ≤ 2 * kB * Tc * ε := by positivity
  have hab := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have hf_cont : ContinuousOn (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Ioc 0 Tc) :=
    (continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall).mono Ioc_subset_Icc_self
  refine continuousOn_intervalIntegral_Ioc (fun t _ ↦ ((continuous_div_one_add_exp_comp
      continuous_id' (continuous_id'.div_const (kB * t))).fun_sub (continuous_div_one_add_exp_comp
      (continuous_sqrt_sq_add _) ((continuous_sqrt_sq_add _).div_const (kB * t)))).continuousOn)
    ⟨b + Real.sqrt (b ^ 2 + 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2), fun t ht ξ hξu ↦ ?_⟩
    (fun ξ _ T hT ↦ ?_)
  · have hE := sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall ⟨ht.1.le, ht.2⟩ hξu
    rw [uIcc_of_le hab] at hξu
    have hle1 : |ξ / (1 + Real.exp (ξ / (kB * t)))| ≤ b :=
      (div_one_add_exp_abs_le _ _).trans (by rw [abs_of_nonneg (ha0.trans hξu.1)]; exact hξu.2)
    have hle2 : |Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc t) /
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc t) / (kB * t)))| ≤
        Real.sqrt (b ^ 2 + 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) :=
      (div_one_add_exp_abs_le _ _).trans (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hE.2)
    exact (abs_sub _ _).trans (add_le_add hle1 hle2)
  · have hden : kB * T ≠ 0 := (mul_pos hk hT.1).ne'
    have h1 : ContinuousWithinAt (fun t ↦ ξ / (1 + Real.exp (ξ / (kB * t)))) (Ioc 0 Tc) T :=
      continuousWithinAt_const.div (continuousWithinAt_const.add
        (Real.continuous_exp.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.div (continuousWithinAt_const.mul continuousWithinAt_id)
            hden))) (one_add_exp_pos _).ne'
    have hE_cont := (continuousWithinAt_const (b := ξ ^ 2).add (hf_cont T hT)).sqrt
    exact h1.sub (hE_cont.div (continuousWithinAt_const.add
      (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        (hE_cont.div (continuousWithinAt_const.mul continuousWithinAt_id) hden)))
      (one_add_exp_pos _).ne')

private lemma continuousOn_gapPotentialDiff_Ioc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc))
      (Ioc 0 Tc) := by
  set b : ℝ := hbar hPlanck * ωD
  let f := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  have hTc := hTc_def.1; have ha0 : 0 ≤ 2 * kB * Tc * ε := by positivity
  have hab := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have hf_cont : ContinuousOn f (Ioc 0 Tc) :=
    (continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall).mono Ioc_subset_Icc_self
  have hI1_cont : ContinuousOn (fun t ↦ ∫ ξ in (2 * kB * Tc * ε)..b,
      Real.sqrt (ξ ^ 2 + f t) - ξ) (Ioc 0 Tc) := by
    refine continuousOn_intervalIntegral_Ioc
      (fun t _ ↦ ((continuous_sqrt_sq_add (f t)).fun_sub continuous_id').continuousOn)
      ⟨Real.sqrt (b ^ 2 + 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) + b, fun t ht ξ hξu ↦ ?_⟩
      (fun ξ _ T hT ↦ (continuousWithinAt_const (b := ξ ^ 2).add (hf_cont T hT)).sqrt.sub
        continuousWithinAt_const)
    have hE := sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall ⟨ht.1.le, ht.2⟩ hξu
    rw [uIcc_of_le hab] at hξu
    calc |Real.sqrt (ξ ^ 2 + f t) - ξ| ≤ |Real.sqrt (ξ ^ 2 + f t)| + |ξ| := abs_sub _ _
      _ ≤ Real.sqrt (b ^ 2 + 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) + b := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (ha0.trans hξu.1)]
          exact add_le_add hE.2 hξu.2
  have heq : gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc f = fun t ↦
      f t / U₀ - 2 * N₀ * (∫ ξ in (2 * kB * Tc * ε)..b, Real.sqrt (ξ ^ 2 + f t) - ξ) -
        4 * N₀ * kB * t * deltaLogIntegral ε kB ωD hPlanck N₀ U₀ Tc t := by
    ext t; exact gapPotentialDiff_def ε kB ωD hPlanck N₀ U₀ Tc f t
  rw [heq]
  exact (((hf_cont.div_const U₀).sub (continuousOn_const.mul hI1_cont)).sub
    ((continuousOn_const.mul continuousOn_id).mul
      (continuousOn_deltaLogIntegral hε hk hω hh hN hU hTc_def hsmall)))

private lemma continuousOn_deltaDerivExpr_Ioc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (deltaDerivExpr ε kB ωD hPlanck N₀ U₀ Tc) (Ioc 0 Tc) :=
  (continuousOn_const.mul (continuousOn_deltaLogIntegral hε hk hω hh hN hU hTc_def hsmall)).add
    ((continuousOn_const.div (continuousOn_id (s := Ioc 0 Tc)) fun _ ht ↦ ht.1.ne').mul
      (continuousOn_deltaFermiIntegral hε hk hω hh hN hU hTc_def hsmall))

private lemma deltaDerivExpr_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    deltaDerivExpr ε kB ωD hPlanck N₀ U₀ Tc Tc = 0 := by
  have hTc := hTc_def.1
  have hab := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have hTc_f := gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall
  have h1 : deltaLogIntegral ε kB ωD hPlanck N₀ U₀ Tc Tc = 0 := by
    dsimp [deltaLogIntegral]; rw [hTc_f]
    refine (intervalIntegral.integral_congr fun ξ hξ ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hab] at hξ
    rw [add_zero, Real.sqrt_sq (le_trans (by positivity) hξ.1),
      div_self (one_add_exp_pos _).ne', Real.log_one]
  have h2 : deltaFermiIntegral ε kB ωD hPlanck N₀ U₀ Tc Tc = 0 := by
    dsimp [deltaFermiIntegral]; rw [hTc_f]
    refine (intervalIntegral.integral_congr fun ξ hξ ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hab] at hξ
    rw [add_zero, Real.sqrt_sq (le_trans (by positivity) hξ.1), sub_self]
  simp [deltaDerivExpr, h1, h2]

/-- Left-hand first derivative `\partial\delta/\partial T(T_c) = 0` on `Iic T_c`
(Eq. (6.2)). -/
theorem hasDerivWithinAt_gapPotentialDiff_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    HasDerivWithinAt
      (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc))
      0 (Iic Tc) Tc := by
  have hTc := hTc_def.1
  have hcont : ContinuousWithinAt
      (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc))
      (Ioo 0 Tc) Tc :=
    ((continuousOn_gapPotentialDiff_Ioc hε hk hω hh hN hU hTc_def hsmall) Tc
      (right_mem_Ioc.mpr hTc)).mono Ioo_subset_Ioc_self
  have hlim : Tendsto
      (deriv (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc)))
      (𝓝[<] Tc) (𝓝 0) := by
    have hcont_ext : Tendsto (deltaDerivExpr ε kB ωD hPlanck N₀ U₀ Tc) (𝓝[<] Tc) (𝓝 0) := by
      have hc := (continuousOn_deltaDerivExpr_Ioc hε hk hω hh hN hU hTc_def hsmall Tc
        (right_mem_Ioc.mpr hTc)).mono Ioo_subset_Ioc_self
      rw [ContinuousWithinAt, deltaDerivExpr_Tc hε hk hω hh hN hU hTc_def hsmall] at hc
      exact hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsLT hTc)))
    refine hcont_ext.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hTc] with t ht
    exact (hasDerivAt_gapPotentialDiff_Ioo hε hk hω hh hN hU hTc_def hsmall ht).deriv.symm
  exact hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun t ht ↦ (hasDerivAt_gapPotentialDiff_Ioo hε hk hω hh hN
      hU hTc_def hsmall ht).differentiableAt.differentiableWithinAt)
    hcont (Ioo_mem_nhdsLT hTc) hlim

/-- Endpoint derivative `derivWithin \delta (Ioc 0 T_c) T_c = 0`. -/
theorem derivWithin_gapPotentialDiff_Ioc_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    derivWithin
        (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc))
        (Ioc 0 Tc) Tc =
      0 :=
  ((hasDerivWithinAt_gapPotentialDiff_Tc hε hk hω hh hN hU hTc_def hsmall).mono
    Ioc_subset_Iic_self).derivWithin ((uniqueDiffOn_Ioc 0 Tc) Tc (right_mem_Ioc.mpr hTc_def.1))

private lemma hasDerivAt_deltaFermiIntegral {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt (deltaFermiIntegral ε kB ωD hPlanck N₀ U₀ Tc)
      ((1 / (kB * T ^ 2)) *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            ξ ^ 2 * Real.exp (ξ / (kB * T)) / (1 + Real.exp (ξ / (kB * T))) ^ 2) -
        (deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T / 2) *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            1 / (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
              (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) /
                (kB * T))))) -
        (1 / (kB * T ^ 2)) *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (kB * T)) /
              (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) /
                (kB * T))) ^ 2 *
              (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T -
                T * deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T / 2))) T := by
  let f := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  have hTc := hTc_def.1; have ha : 0 < 2 * kB * Tc * ε := by positivity
  have hab := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  obtain ⟨Mf, hMf_nn, hMf⟩ := gapRoot_derivWithin_bound hε hk hω hh hN hU hTc_def hsmall
  let B : ℝ := 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦
    ξ / (1 + Real.exp (ξ / (kB * t))) -
      Real.sqrt (ξ ^ 2 + f t) / (1 + Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t)))
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    ξ ^ 2 * (Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2) / (kB * t ^ 2) -
      deriv f t / (2 * Real.sqrt (ξ ^ 2 + f t) *
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t)))) -
      (Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t)) /
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t))) ^ 2) *
        (ξ ^ 2 + f t - t * deriv f t / 2) / (kB * t ^ 2)
  have hmain := hasDerivAt_intervalIntegral_Ioo (a := 2 * kB * Tc * ε) (b := hbar hPlanck * ωD)
    (Tc := Tc) (Φ := Φ) (Φ' := Φ') hT (fun t _ ↦ ((continuous_div_one_add_exp_comp continuous_id'
      (continuous_id'.div_const (kB * t))).fun_sub (continuous_div_one_add_exp_comp
      (continuous_sqrt_sq_add (f t))
      ((continuous_sqrt_sq_add (f t)).div_const (kB * t)))).continuousOn) ?_ ?_ ?_
  · refine hmain.congr_deriv ?_
    have hE := continuous_sqrt_sq_add (f T)
    have hc1 : IntervalIntegrable (fun ξ ↦
        ξ ^ 2 * Real.exp (ξ / (kB * T)) / (1 + Real.exp (ξ / (kB * T))) ^ 2)
        volume (2 * kB * Tc * ε) (hbar hPlanck * ωD) :=
      (continuous_sq_mul_exp_div_one_add_exp_sq (kB * T)).continuousOn.intervalIntegrable
    have hc2 := intervalIntegrable_inv_sqrt_one_add_exp hε hk hω hh hN hU hTc_def hsmall hT
    have hc3 : IntervalIntegrable (fun ξ ↦
        Real.exp (Real.sqrt (ξ ^ 2 + f T) / (kB * T)) /
          (1 + Real.exp (Real.sqrt (ξ ^ 2 + f T) / (kB * T))) ^ 2 *
          (ξ ^ 2 + f T - T * deriv f T / 2)) volume (2 * kB * Tc * ε) (hbar hPlanck * ωD) :=
      ((continuous_exp_div_one_add_exp_sq_comp (hE.div_const (kB * T))).fun_mul
        (((continuous_pow 2).fun_add continuous_const).fun_sub
          continuous_const)).continuousOn.intervalIntegrable
    symm
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hc1.const_mul _) (hc2.const_mul _),
      ← intervalIntegral.integral_sub ((hc1.const_mul _).sub (hc2.const_mul _)) (hc3.const_mul _)]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
      ⟨hT.1.le, hT.2.le⟩ hξ).1
    have hEs : 0 < Real.sqrt (ξ ^ 2 + f T) := lt_of_lt_of_le ha hEa
    have hd1 := one_add_exp_pos (ξ / (kB * T))
    have hd2 := one_add_exp_pos (Real.sqrt (ξ ^ 2 + f T) / (kB * T))
    dsimp [Φ', f] at hd2 ⊢; field_simp [hk.ne', hT.1.ne', hEs.ne', hd1.ne', hd2.ne']
  · have hE := continuous_sqrt_sq_add (f T)
    have h1 : Continuous (fun ξ ↦ ξ ^ 2 * (Real.exp (ξ / (kB * T)) /
        (1 + Real.exp (ξ / (kB * T))) ^ 2) / (kB * T ^ 2)) :=
      ((continuous_sq_mul_exp_div_one_add_exp_sq (kB * T)).div_const (kB * T ^ 2)).congr
        fun _ ↦ by ring
    have h2 : ContinuousOn (fun ξ ↦ deriv f T / (2 * Real.sqrt (ξ ^ 2 + f T) *
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f T) / (kB * T)))))
        (uIcc (2 * kB * Tc * ε) (hbar hPlanck * ωD)) :=
      continuousOn_const.div ((continuous_const.mul hE).fun_mul (continuous_const.add
        (Real.continuous_exp.comp (hE.div_const (kB * T))))).continuousOn fun ξ hξ ↦ by
        have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
          ⟨hT.1.le, hT.2.le⟩ hξ).1
        exact (mul_pos (mul_pos zero_lt_two (lt_of_lt_of_le ha hEa))
          (one_add_exp_pos _)).ne'
    have h3 := ((continuous_exp_div_one_add_exp_sq_comp (hE.div_const (kB * T))).fun_mul
      (((continuous_pow 2).fun_add (continuous_const (y := f T))).fun_sub
        (continuous_const (y := T * deriv f T / 2)))).div_const (kB * T ^ 2)
    exact (h1.continuousOn.sub h2).sub h3.continuousOn
  · refine ⟨(hbar hPlanck * ωD) ^ 2 / (kB * (T / 2) ^ 2) + Mf / (2 * (2 * kB * Tc * ε)) +
        ((hbar hPlanck * ωD) ^ 2 + B + Tc * Mf / 2) / (kB * (T / 2) ^ 2), fun t ht ξ hξu ↦ ?_⟩
    have ht_ioo : t ∈ Ioo 0 Tc := ⟨lt_trans (half_pos hT.1) ht.1, by linarith [ht.2, hT.2]⟩
    have ht0 := ht_ioo.1
    have hE := sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
      ⟨ht0.le, ht_ioo.2.le⟩ hξu
    rw [uIcc_of_le hab] at hξu
    have ha0 : 0 ≤ 2 * kB * Tc * ε := by positivity
    have hξ2 : ξ ^ 2 ≤ (hbar hPlanck * ωD) ^ 2 := by nlinarith [hξu.1, hξu.2]
    have hder : |deriv f t| ≤ Mf := by
      rw [deriv_gapRoot_eq_derivWithin_Icc ht_ioo]; exact hMf t ⟨ht0.le, ht_ioo.2.le⟩
    have hf_nn := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ⟨ht0.le, ht_ioo.2.le⟩
    have hf_le : f t ≤ B :=
      (gapRoot_lt_two_deltaZero_sq hε hk hω hh hN hU hTc_def hsmall ⟨ht0.le, ht_ioo.2.le⟩).le
    have hT0 := hT.1
    have hkT : 0 < kB * (T / 2) ^ 2 := by positivity
    have hp1 : |ξ ^ 2 * (Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2) /
        (kB * t ^ 2)| ≤ (hbar hPlanck * ωD) ^ 2 / (kB * (T / 2) ^ 2) :=
      abs_div_le_of_nonneg_of_pos (by positivity)
        (by rw [abs_of_nonneg (by positivity)]
            exact (mul_le_mul hξ2 (exp_div_one_add_exp_sq_le_one _)
              (by positivity) (by positivity)).trans_eq (mul_one _))
        hkT (by gcongr; exact ht.1.le)
    have hp2 : |deriv f t / (2 * Real.sqrt (ξ ^ 2 + f t) *
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t))))| ≤ Mf / (2 * (2 * kB * Tc * ε)) := by
      refine abs_div_le_of_nonneg_of_pos hMf_nn hder (by positivity) ?_
      have hd1 : 1 ≤ 1 + Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t)) := by
        linarith [Real.exp_pos (Real.sqrt (ξ ^ 2 + f t) / (kB * t))]
      calc 2 * (2 * kB * Tc * ε) = 2 * (2 * kB * Tc * ε) * 1 := (mul_one _).symm
        _ ≤ 2 * Real.sqrt (ξ ^ 2 + f t) * (1 + Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t))) :=
          by gcongr; exact hE.1
    have hp3 : |(Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t)) /
          (1 + Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t))) ^ 2) *
          (ξ ^ 2 + f t - t * deriv f t / 2) / (kB * t ^ 2)| ≤
        ((hbar hPlanck * ωD) ^ 2 + B + Tc * Mf / 2) / (kB * (T / 2) ^ 2) := by
      have hmid : |ξ ^ 2 + f t - t * deriv f t / 2| ≤
          (hbar hPlanck * ωD) ^ 2 + B + Tc * Mf / 2 := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (by positivity)]; exact add_le_add hξ2 hf_le
        · rw [abs_div, abs_mul, abs_of_pos ht0, abs_two]
          exact div_le_div_of_nonneg_right (mul_le_mul ht_ioo.2.le hder (abs_nonneg _) hTc.le)
            zero_le_two
      refine abs_div_le_of_nonneg_of_pos (by positivity) ?_ hkT (by gcongr; exact ht.1.le)
      rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_pos (one_add_exp_pos _)))]
      exact (mul_le_mul (exp_div_one_add_exp_sq_le_one _) hmid (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    exact (abs_sub_sub_le _ _ _).trans (add_le_add (add_le_add hp1 hp2) hp3)
  · intro t ht ξ hξu
    have ht_ioo : t ∈ Ioo 0 Tc := ⟨lt_trans (half_pos hT.1) ht.1, by linarith [ht.2, hT.2]⟩
    have ht0 := ht_ioo.1
    have hEa := (sqrt_sq_add_gapRoot_bounds hε hk hω hh hN hU hTc_def hsmall
      ⟨ht0.le, ht_ioo.2.le⟩ hξu).1
    have hEs : 0 < Real.sqrt (ξ ^ 2 + f t) := lt_of_lt_of_le ha hEa
    have hd1 := hasDerivAt_div_one_add_exp_div_mul hk.ne' ht0.ne' (hasDerivAt_const t ξ)
    have hd2 := hasDerivAt_div_one_add_exp_div_mul hk.ne' ht0.ne'
      (hasDerivAt_sqrt_sq_add_gapRoot hε hk hω hh hN hU hTc_def hsmall ht_ioo hξu)
    refine (hd1.sub hd2).congr_deriv ?_
    have hf_nn := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ⟨ht0.le, ht_ioo.2.le⟩
    have hsq : Real.sqrt (ξ ^ 2 + f t) ^ 2 = ξ ^ 2 + f t :=
      Real.sq_sqrt (add_nonneg (sq_nonneg ξ) hf_nn)
    have he1 := one_add_exp_pos (ξ / (kB * t))
    have he2 := one_add_exp_pos (Real.sqrt (ξ ^ 2 + f t) / (kB * t))
    dsimp [Φ', f] at hd2 he2 hsq hEs ⊢
    field_simp [hk.ne', ht0.ne', hEs.ne', he1.ne', he2.ne']; rw [hsq]; ring

private lemma deltaDerivExpr_eventuallyEq_deriv {ε kB ωD hPlanck N₀ U₀ Tc t : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (ht : t ∈ Ioo 0 Tc) :
    deltaDerivExpr ε kB ωD hPlanck N₀ U₀ Tc =ᶠ[𝓝 t]
      deriv (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc)) := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
  exact (hasDerivAt_gapPotentialDiff_Ioo hε hk hω hh hN hU hTc_def hsmall hτ).deriv.symm

/-- Second derivative of `\delta(T)` on `(0, T_c)` (`main.tex` lines 840–849). -/
theorem hasDerivAt_deriv_gapPotentialDiff_Ioo {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt
      (deriv (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc)))
      ((4 * N₀ / (kB * T ^ 3)) *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            ξ ^ 2 * Real.exp (ξ / (kB * T)) / (1 + Real.exp (ξ / (kB * T))) ^ 2) -
        (4 * N₀ / (kB * T ^ 3)) *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (kB * T)) /
              (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) /
                (kB * T))) ^ 2 *
              (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T -
                T * deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T / 2))) T := by
  have h1 := (hasDerivAt_deltaLogIntegral hε hk hω hh hN hU hTc_def hsmall hT).const_mul
    (-4 * N₀ * kB)
  have hd_inv : HasDerivAt (fun t : ℝ ↦ 4 * N₀ / t) (-(4 * N₀ / T ^ 2)) T := by
    convert (hasDerivAt_inv hT.1.ne').const_mul (4 * N₀) using 1 <;> [ext t; skip] <;> ring
  have h2 := hd_inv.fun_mul (hasDerivAt_deltaFermiIntegral hε hk hω hh hN hU hTc_def hsmall hT)
  refine ((h1.add h2).congr_of_eventuallyEq
    (deltaDerivExpr_eventuallyEq_deriv hε hk hω hh hN hU hTc_def hsmall hT).symm).congr_deriv ?_
  field_simp [hk.ne', hT.1.ne']; ring

private lemma continuousOn_deltaDeriv2Expr_Ioc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (deltaDeriv2Expr ε kB ωD hPlanck N₀ U₀ Tc) (Ioc 0 Tc) := by
  set a : ℝ := 2 * kB * Tc * ε; set b : ℝ := hbar hPlanck * ωD
  let f := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  have hTc := hTc_def.1; have ha0 : 0 ≤ a := by positivity
  have hab := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have hf_cont : ContinuousOn f (Ioc 0 Tc) :=
    (continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall).mono Ioc_subset_Icc_self
  have hfd_cont : ContinuousOn (derivWithin f (Icc 0 Tc)) (Ioc 0 Tc) :=
    ((contDiffOn_one_gapRoot hε hk hω hh hN hU hTc_def hsmall).continuousOn_derivWithin
      (uniqueDiffOn_Icc hTc) le_rfl).mono Ioc_subset_Icc_self
  obtain ⟨Mf, hMf_nn, hMf⟩ := gapRoot_derivWithin_bound hε hk hω hh hN hU hTc_def hsmall
  let B : ℝ := 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2
  have hI1 : ContinuousOn (fun t ↦ ∫ ξ in a..b,
      ξ ^ 2 * Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2) (Ioc 0 Tc) := by
    refine continuousOn_intervalIntegral_Ioc
      (fun t _ ↦ (continuous_sq_mul_exp_div_one_add_exp_sq (kB * t)).continuousOn)
      ⟨b ^ 2, fun t _ ξ hξu ↦ ?_⟩ (fun ξ _ T hT ↦ ?_)
    · rw [uIcc_of_le hab] at hξu
      have heq : ξ ^ 2 * Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2 =
          ξ ^ 2 * (Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2) := by ring
      rw [heq, abs_of_nonneg (by positivity)]
      exact (mul_le_mul (by nlinarith [hξu.1, hξu.2]) (exp_div_one_add_exp_sq_le_one _)
        (by positivity) (by positivity)).trans_eq (mul_one _)
    · have harg : ContinuousWithinAt (fun t ↦ ξ / (kB * t)) (Ioc 0 Tc) T :=
        continuousWithinAt_const.div (continuousWithinAt_const.mul continuousWithinAt_id)
          (mul_pos hk hT.1).ne'
      exact (continuousWithinAt_const.mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt
        harg)).div ((continuousWithinAt_const.add
        (Real.continuous_exp.continuousAt.comp_continuousWithinAt harg)).pow 2)
        (sq_pos_of_pos (one_add_exp_pos _)).ne'
  have hI2 : ContinuousOn (fun t ↦ ∫ ξ in a..b,
      Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t)) /
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f t) / (kB * t))) ^ 2 *
        (ξ ^ 2 + f t - t * derivWithin f (Icc 0 Tc) t / 2)) (Ioc 0 Tc) := by
    refine continuousOn_intervalIntegral_Ioc (fun t _ ↦
      ((continuous_exp_div_one_add_exp_sq_comp ((continuous_sqrt_sq_add (f t)).div_const (kB * t)))
        |>.fun_mul (((continuous_pow 2).fun_add continuous_const).fun_sub
          continuous_const)).continuousOn)
      ⟨b ^ 2 + B + Tc * Mf / 2, fun t ht ξ hξu ↦ ?_⟩ (fun ξ _ T hT ↦ ?_)
    · rw [uIcc_of_le hab] at hξu; have ht_icc : t ∈ Icc 0 Tc := ⟨ht.1.le, ht.2⟩
      have hf_nn := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ht_icc
      have hf_le := (gapRoot_lt_two_deltaZero_sq hε hk hω hh hN hU hTc_def hsmall ht_icc).le
      have hmid : |ξ ^ 2 + f t - t * derivWithin f (Icc 0 Tc) t / 2| ≤
          b ^ 2 + B + Tc * Mf / 2 := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (by positivity)]; exact add_le_add (by nlinarith [hξu.1, hξu.2]) hf_le
        · rw [abs_div, abs_mul, abs_of_pos ht.1, abs_two]
          exact div_le_div_of_nonneg_right
            (mul_le_mul ht.2 (hMf t ht_icc) (abs_nonneg _) hTc.le) zero_le_two
      rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_pos (one_add_exp_pos _)))]
      exact (mul_le_mul (exp_div_one_add_exp_sq_le_one _) hmid (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · have hE_cont := (continuousWithinAt_const (b := ξ ^ 2).add (hf_cont T hT)).sqrt
      have harg := hE_cont.div (continuousWithinAt_const.mul continuousWithinAt_id)
        (mul_pos hk hT.1).ne'
      have hfrac := (Real.continuous_exp.continuousAt.comp_continuousWithinAt harg).div
        ((continuousWithinAt_const.add
          (Real.continuous_exp.continuousAt.comp_continuousWithinAt harg)).pow 2)
        (sq_pos_of_pos (one_add_exp_pos _)).ne'
      exact hfrac.mul ((continuousWithinAt_const.add (hf_cont T hT)).sub
        ((continuousWithinAt_id.mul (hfd_cont T hT)).div_const 2))
  have hcoef : ContinuousOn (fun t : ℝ ↦ 4 * N₀ / (kB * t ^ 3)) (Ioc 0 Tc) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 3))
      fun _ ht ↦ mul_ne_zero hk.ne' (pow_ne_zero 3 ht.1.ne')
  exact (hcoef.mul hI1).sub (hcoef.mul hI2)

private lemma deltaDeriv2Expr_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    deltaDeriv2Expr ε kB ωD hPlanck N₀ U₀ Tc Tc =
      (2 * N₀ * derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) Tc / Tc) *
        (1 / (1 + Real.exp (2 * ε)) - 1 / (1 + Real.exp (hbar hPlanck * ωD / (kB * Tc)))) := by
  set a : ℝ := 2 * kB * Tc * ε; set b : ℝ := hbar hPlanck * ωD
  let f := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  have hTc := hTc_def.1; have hab := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have hTc_f : f Tc = 0 := gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall
  let C : ℝ := Tc * derivWithin f (Icc 0 Tc) Tc / 2
  have hc1 : IntervalIntegrable (fun ξ ↦
      ξ ^ 2 * Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2) volume a b :=
    (continuous_sq_mul_exp_div_one_add_exp_sq (kB * Tc)).continuousOn.intervalIntegrable
  have hc2 : IntervalIntegrable (fun ξ ↦
      Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2 * C) volume a b :=
    ((continuous_exp_div_one_add_exp_sq_comp
      (continuous_id'.div_const (kB * Tc))).mul_const C).continuousOn.intervalIntegrable
  have hcongr2 : ∫ ξ in a..b,
      Real.exp (Real.sqrt (ξ ^ 2 + f Tc) / (kB * Tc)) /
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f Tc) / (kB * Tc))) ^ 2 * (ξ ^ 2 + f Tc - C) =
      ∫ ξ in a..b,
        (ξ ^ 2 * Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2 -
          Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2 * C) := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hab] at hξ
    rw [hTc_f, add_zero, Real.sqrt_sq (le_trans (by positivity) hξ.1)]; ring
  have hftc : ∫ ξ in a..b, Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2 =
      kB * Tc * (1 / (1 + Real.exp (2 * ε)) -
        1 / (1 + Real.exp (hbar hPlanck * ωD / (kB * Tc)))) := by
    let F : ℝ → ℝ := fun ξ ↦ -(kB * Tc) / (1 + Real.exp (ξ / (kB * Tc)))
    have hF_deriv : ∀ ξ ∈ uIcc a b, HasDerivAt F
        (Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2) ξ := by
      intro ξ _
      have harg : HasDerivAt (fun x ↦ x / (kB * Tc)) (1 / (kB * Tc)) ξ := by
        simpa using (hasDerivAt_id ξ).div_const (kB * Tc)
      have hinv : HasDerivAt (fun x ↦ 1 / (1 + Real.exp (x / (kB * Tc))))
          (-(Real.exp (ξ / (kB * Tc)) * (1 / (kB * Tc))) /
            (1 + Real.exp (ξ / (kB * Tc))) ^ 2) ξ := by
        simpa [one_div] using ((harg.exp).const_add 1).fun_inv (one_add_exp_pos _).ne'
      refine (hinv.const_mul (-(kB * Tc))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by dsimp [F]; ring) |>.congr_deriv ?_
      field_simp [hk.ne', hTc.ne']
    have hint : IntervalIntegrable
        (fun ξ ↦ Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2) volume a b :=
      (continuous_exp_div_one_add_exp_sq_comp
        (continuous_id'.div_const (kB * Tc))).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
    dsimp [F]
    have ha_arg : a / (kB * Tc) = 2 * ε := by dsimp [a]; field_simp [hk.ne', hTc.ne']
    rw [ha_arg]; ring
  dsimp [deltaDeriv2Expr, C, f, a, b] at hc1 hc2 hcongr2 hftc ⊢
  rw [hcongr2, intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_mul_const, hftc]
  have hd1 := one_add_exp_pos (2 * ε)
  have hd2 := one_add_exp_pos (hbar hPlanck * ωD / (kB * Tc))
  field_simp [hk.ne', hTc.ne', hd1.ne', hd2.ne']; ring

/-- Lemma 6.3: `\delta` is of class `C^2` on `(0, T_c]`. -/
theorem contDiffOn_two_gapPotentialDiff {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContDiffOn ℝ 2
      (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc))
      (Ioc 0 Tc) := by
  let δ := gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc)
  intro T hT
  have hIcc_sub : Icc (T / 2) Tc ⊆ Ioc 0 Tc :=
    fun _ ht ↦ ⟨lt_of_lt_of_le (half_pos hT.1) ht.1, ht.2⟩
  let J : ℕ → ℝ → ℝ := fun j ↦ match j with
    | 0 => δ | 1 => deltaDerivExpr ε kB ωD hPlanck N₀ U₀ Tc
    | _ => deltaDeriv2Expr ε kB ωD hPlanck N₀ U₀ Tc
  have hcd_Icc : ContDiffOn ℝ 2 δ (Icc (T / 2) Tc) := by
    refine TauCeti.contDiffOn_Icc_of_continuous_jet (n := 2) (J := J) (eqOn_refl _ _) ?_ ?_
    · intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · exact (continuousOn_gapPotentialDiff_Ioc hε hk hω hh hN hU hTc_def hsmall).mono hIcc_sub
      · exact (continuousOn_deltaDerivExpr_Ioc hε hk hω hh hN hU hTc_def hsmall).mono hIcc_sub
      · exact (continuousOn_deltaDeriv2Expr_Ioc hε hk hω hh hN hU hTc_def hsmall).mono hIcc_sub
    · intro j hj t ht
      have ht_ioo : t ∈ Ioo 0 Tc := ⟨lt_trans (half_pos hT.1) ht.1, ht.2⟩
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact hasDerivAt_gapPotentialDiff_Ioo hε hk hω hh hN hU hTc_def hsmall ht_ioo
      · have hd := (hasDerivAt_deriv_gapPotentialDiff_Ioo hε hk hω hh hN hU hTc_def hsmall
          ht_ioo).congr_of_eventuallyEq
          (deltaDerivExpr_eventuallyEq_deriv hε hk hω hh hN hU hTc_def hsmall ht_ioo)
        rwa [deriv_gapRoot_eq_derivWithin_Icc ht_ioo] at hd
  have hmem_nhds : Icc (T / 2) Tc ∈ 𝓝[Ioc 0 Tc] T := by
    rw [mem_nhdsWithin]
    exact ⟨Ioi (T / 2), isOpen_Ioi, mem_Ioi.mpr (half_lt_self hT.1),
      fun _ ⟨ht1, ht2⟩ ↦ ⟨ht1.le, ht2.2⟩⟩
  exact (hcd_Icc T ⟨(half_lt_self hT.1).le, hT.2⟩).mono_of_mem_nhdsWithin hmem_nhds

/-- Left-hand limit `\lim_{T \uparrow T_c} \delta''(T)` (Eq. (6.3)). -/
theorem tendsto_deriv2_gapPotentialDiff_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    Tendsto
      (iteratedDeriv 2
        (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc)))
      (𝓝[<] Tc)
      (𝓝 ((2 * N₀ * derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) Tc / Tc) *
        (1 / (1 + Real.exp (2 * ε)) - 1 / (1 + Real.exp (hbar hPlanck * ωD / (kB * Tc)))))) := by
  have hTc := hTc_def.1
  rw [← deltaDeriv2Expr_Tc hε hk hω hh hN hU hTc_def hsmall]
  have hlim : Tendsto (deltaDeriv2Expr ε kB ωD hPlanck N₀ U₀ Tc) (𝓝[<] Tc)
      (𝓝 (deltaDeriv2Expr ε kB ωD hPlanck N₀ U₀ Tc Tc)) :=
    ((continuousOn_deltaDeriv2Expr_Ioc hε hk hω hh hN hU hTc_def hsmall Tc
      (right_mem_Ioc.mpr hTc)).mono Ioo_subset_Ioc_self).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsLT hTc)))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hTc] with t ht
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_gapPotentialDiff_Ioo hε hk hω hh hN hU hTc_def hsmall ht).deriv,
    deriv_gapRoot_eq_derivWithin_Icc ht]; rfl

/-- Endpoint second derivative `iteratedDerivWithin 2 \delta (Ioc 0 T_c) T_c`
(Eq. (6.3)). -/
theorem deriv2_gapPotentialDiff_Tc_eq {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    iteratedDerivWithin 2
        (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc))
        (Ioc 0 Tc) Tc =
      (2 * N₀ * derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) Tc / Tc) *
        (1 / (1 + Real.exp (2 * ε)) - 1 / (1 + Real.exp (hbar hPlanck * ωD / (kB * Tc)))) := by
  have hTc := hTc_def.1
  have hcd := contDiffOn_two_gapPotentialDiff hε hk hω hh hN hU hTc_def hsmall
  have hcont := (hcd.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Ioc 0 Tc) Tc
    (right_mem_Ioc.mpr hTc)).mono Ioo_subset_Ioc_self
  have hlim1 : Tendsto
      (iteratedDeriv 2
        (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc)))
      (𝓝[<] Tc)
      (𝓝 (iteratedDerivWithin 2
        (gapPotentialDiff ε kB ωD hPlanck N₀ U₀ Tc (gapRoot ε kB ωD hPlanck N₀ U₀ Tc))
        (Ioc 0 Tc) Tc)) := by
    refine (hcont.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Ioo_mem_nhdsLT hTc)))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hTc] with t ht
    have hca := (hcd t (Ioo_subset_Ioc_self ht)).contDiffAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ioc_self)
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc 0 Tc) hca (Ioo_subset_Ioc_self ht)
  exact tendsto_nhds_unique hlim1
    (tendsto_deriv2_gapPotentialDiff_Tc hε hk hω hh hN hU hTc_def hsmall)

/-! ### 3. Lemma 6.4: `C^1` regularity and second-derivative jump of `\Omega` -/

/-- Lemma 6.4 (i): `\Omega(T)` is of class `C^1` on `(0, \infty)`. -/
theorem contDiffOn_one_thermodynamicalPotential {ε kB ωD hPlanck μ U₀ Tc : ℝ} {N : ℝ → ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hU : 0 < U₀)
    (hN : IsAdmissibleDOS ωD hPlanck μ N)
    (hTc_def : IsTransitionTemperature ε kB ωD hPlanck (N 0) U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck (N 0) U₀ Tc) :
    ContDiffOn ℝ 1
      (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
        (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)) (Ioi 0) := by
  let δ := gapPotentialDiff ε kB ωD hPlanck (N 0) U₀ Tc (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)
  let δ_ext : ℝ → ℝ := fun T ↦ if T ≤ Tc then δ T else 0
  let δ'_ext : ℝ → ℝ := fun T ↦ if T ≤ Tc then deltaDerivExpr ε kB ωD hPlanck (N 0) U₀ Tc T else 0
  have hTc := hTc_def.1; have hN0 := hN.2.1
  have h_le : ∀ t ≤ Tc, δ_ext t = δ t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht).elim
  have h_gt : ∀ t > Tc, δ_ext t = 0 := fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ (ht.not_ge h).elim
  have h'_le : ∀ t ≤ Tc, δ'_ext t = deltaDerivExpr ε kB ωD hPlanck (N 0) U₀ Tc t :=
    fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht).elim
  have h'_gt : ∀ t > Tc, δ'_ext t = 0 := fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ (ht.not_ge h).elim
  have hδTc : δ Tc = 0 := gapPotentialDiff_Tc hε hk hω hh hN0 hU hTc_def hsmall
  have hδ'Tc : deltaDerivExpr ε kB ωD hPlanck (N 0) U₀ Tc Tc = 0 :=
    deltaDerivExpr_Tc hε hk hω hh hN0 hU hTc_def hsmall
  have hδ_deriv : ∀ T ∈ Ioi (0 : ℝ), HasDerivAt δ_ext (δ'_ext T) T := by
    intro T hT
    rcases lt_trichotomy T Tc with hlt | hEq | hgt
    · have hcongr : δ_ext =ᶠ[𝓝 T] δ := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht; exact h_le t ht.le
      rw [h'_le T hlt.le]
      exact (hasDerivAt_gapPotentialDiff_Ioo hε hk hω hh hN0 hU hTc_def hsmall
        ⟨hT, hlt⟩).congr_of_eventuallyEq hcongr
    · subst T
      have h_left := (hasDerivWithinAt_gapPotentialDiff_Tc hε hk hω hh hN0 hU hTc_def hsmall).congr
        h_le (h_le Tc le_rfl)
      have h_right : HasDerivWithinAt δ_ext 0 (Ici Tc) Tc :=
        (hasDerivWithinAt_const Tc (Ici Tc) 0).congr (fun t ht ↦ by
          rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
          · rw [h_le Tc le_rfl, hδTc]
          · exact h_gt t hgt) (by rw [h_le Tc le_rfl, hδTc])
      have hunion := h_left.union h_right
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion; rwa [h'_le Tc le_rfl, hδ'Tc]
    · have hcongr : δ_ext =ᶠ[𝓝 T] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht; exact h_gt t ht
      rw [h'_gt T hgt]; exact (hasDerivAt_const T (0 : ℝ)).congr_of_eventuallyEq hcongr
  have hδ'_cont : ContinuousOn δ'_ext (Ioi 0) := by
    intro T hT
    rcases lt_trichotomy T Tc with hlt | hEq | hgt
    · have hc := ((continuousOn_deltaDerivExpr_Ioc hε hk hω hh hN0 hU hTc_def hsmall T
        ⟨hT, hlt.le⟩).mono Ioo_subset_Ioc_self).continuousAt (isOpen_Ioo.mem_nhds ⟨hT, hlt⟩)
      have hcongr : δ'_ext =ᶠ[𝓝 T] deltaDerivExpr ε kB ωD hPlanck (N 0) U₀ Tc := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht; exact h'_le t ht.le
      exact (hc.congr hcongr.symm).continuousWithinAt
    · subst T
      have hleft : ContinuousWithinAt δ'_ext (Iio Tc) Tc := by
        have hc := (continuousOn_deltaDerivExpr_Ioc hε hk hω hh hN0 hU hTc_def hsmall Tc
          (right_mem_Ioc.mpr hTc)).mono Ioo_subset_Ioc_self
        rw [ContinuousWithinAt, hδ'Tc] at hc
        have hnhds : 𝓝[Ioo 0 Tc] Tc = 𝓝[<] Tc :=
          le_antisymm (nhdsWithin_mono Tc fun _ ht ↦ ht.2)
            (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsLT hTc)))
        rw [ContinuousWithinAt, h'_le Tc le_rfl, hδ'Tc, ← hnhds]
        refine hc.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht; exact (h'_le t ht.2.le).symm
      have hright : ContinuousWithinAt δ'_ext (Ici Tc) Tc :=
        (continuousWithinAt_const (b := (0 : ℝ))).congr (fun t ht ↦ by
          rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
          · rw [h'_le Tc le_rfl, hδ'Tc]
          · exact h'_gt t hgt) (by rw [h'_le Tc le_rfl, hδ'Tc])
      have hunion := hleft.union hright
      rw [Iio_union_Ici, continuousWithinAt_univ] at hunion; exact hunion.continuousWithinAt
    · have hcongr : δ'_ext =ᶠ[𝓝 T] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht; exact h'_gt t ht
      exact (continuousAt_const.congr hcongr.symm).continuousWithinAt
  have hδ_ext : ContDiffOn ℝ 1 δ_ext (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun T hT ↦ (hδ_deriv T hT).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hδ'_cont.congr fun T hT ↦ (hδ_deriv T hT).deriv)⟩
  refine (((contDiffOn_two_normalPotential (ε := ε) (Tc := Tc) hk hω hh hN).of_le
    (by simp)).add hδ_ext).congr fun T _ ↦ ?_
  by_cases hT : T ≤ Tc
  · rw [thermodynamicalPotential_of_le hT, superPotential_def, h_le T hT]
  · rw [thermodynamicalPotential_of_gt (lt_of_not_ge hT), h_gt T (lt_of_not_ge hT), add_zero]

private lemma iteratedDeriv_two_thermodynamicalPotential_Ioo {ε kB ωD hPlanck μ U₀ Tc T : ℝ}
    {N : ℝ → ℝ} (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hU : 0 < U₀)
    (hN : IsAdmissibleDOS ωD hPlanck μ N)
    (hTc_def : IsTransitionTemperature ε kB ωD hPlanck (N 0) U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck (N 0) U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    iteratedDeriv 2
        (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
          (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)) T =
      iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc) T +
        iteratedDeriv 2
          (gapPotentialDiff ε kB ωD hPlanck (N 0) U₀ Tc
            (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)) T := by
  let Ω := thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
    (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)
  let Ω_N := normalPotential ε kB ωD hPlanck μ N Tc
  let δ := gapPotentialDiff ε kB ωD hPlanck (N 0) U₀ Tc (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)
  have hN0 := hN.2.1
  have hderiv_eq : deriv Ω =ᶠ[𝓝 T] fun t ↦ deriv Ω_N t + deriv δ t := by
    filter_upwards [isOpen_Ioo.mem_nhds hT] with t ht
    have hΩ_eq : Ω =ᶠ[𝓝 t] fun τ ↦ Ω_N τ + δ τ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      exact (thermodynamicalPotential_of_le hτ.2.le).trans (superPotential_def _ _ _ _ _ _ _ _ _ _)
    have hdN := hasDerivAt_normalPotential (ε := ε) (Tc := Tc) hk hω hh ht.1 hN
    have hdδ := hasDerivAt_gapPotentialDiff_Ioo hε hk hω hh hN0 hU hTc_def hsmall ht
    rw [hdN.deriv, hdδ.deriv]; exact ((hdN.add hdδ).congr_of_eventuallyEq hΩ_eq).deriv
  have hd2N : HasDerivAt (deriv Ω_N) (iteratedDeriv 2 Ω_N T) T := by
    have h := hasDerivAt_deriv_normalPotential (ε := ε) (Tc := Tc) hk hω hh hT.1 hN
    rwa [iteratedDeriv_two_normalPotential hk hω hh hT.1 hN]
  have hd2δ : HasDerivAt (deriv δ) (iteratedDeriv 2 δ T) T := by
    have h := hasDerivAt_deriv_gapPotentialDiff_Ioo hε hk hω hh hN0 hU hTc_def hsmall hT
    change HasDerivAt (deriv δ) _ T at h; rwa [iteratedDeriv_succ, iteratedDeriv_one, h.deriv]
  change iteratedDeriv 2 Ω T = iteratedDeriv 2 Ω_N T + iteratedDeriv 2 δ T
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hd2N.add hd2δ).congr_of_eventuallyEq hderiv_eq).deriv

private lemma iteratedDeriv_two_thermodynamicalPotential_gt {ε kB ωD hPlanck μ U₀ Tc T : ℝ}
    {N : ℝ → ℝ} (hT : Tc < T) :
    iteratedDeriv 2
        (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
          (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)) T =
      iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc) T := by
  have hΩ_eq :
      thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
          (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc) =ᶠ[𝓝 T]
        normalPotential ε kB ωD hPlanck μ N Tc := by
    filter_upwards [isOpen_Ioi.mem_nhds hT] with t ht
    exact thermodynamicalPotential_of_gt ht
  exact hΩ_eq.iteratedDeriv_eq 2

/-- Lemma 6.4 (ii): `\partial^2 \Omega / \partial T^2` is continuous on
`(0, \infty) \setminus \{T_c\}`. -/
theorem continuousOn_deriv2_thermodynamicalPotential {ε kB ωD hPlanck μ U₀ Tc : ℝ} {N : ℝ → ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hU : 0 < U₀)
    (hN : IsAdmissibleDOS ωD hPlanck μ N)
    (hTc_def : IsTransitionTemperature ε kB ωD hPlanck (N 0) U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck (N 0) U₀ Tc) :
    ContinuousOn
      (iteratedDeriv 2
        (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
          (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)))
      (Ioi 0 \ {Tc}) := by
  let Ω := thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
    (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)
  let Ω_N := normalPotential ε kB ωD hPlanck μ N Tc
  have hN0 := hN.2.1
  have hcontN := continuousOn_deriv2_normalPotential (ε := ε) (Tc := Tc) hk hω hh hN
  intro T hT
  have hcN : ContinuousAt (iteratedDeriv 2 Ω_N) T :=
    hcontN.continuousAt (isOpen_Ioi.mem_nhds hT.1)
  rcases lt_or_gt_of_ne (mem_sdiff_singleton.mp hT).2 with hlt | hgt
  · have hT_ioo : T ∈ Ioo 0 Tc := ⟨hT.1, hlt⟩
    have hc2_ext := (continuousOn_deltaDeriv2Expr_Ioc hε hk hω hh hN0 hU hTc_def hsmall)
      |>.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hT_ioo) Ioo_subset_Ioc_self)
    have hcongr : iteratedDeriv 2 Ω =ᶠ[𝓝 T]
        fun t ↦ iteratedDeriv 2 Ω_N t + deltaDeriv2Expr ε kB ωD hPlanck (N 0) U₀ Tc t := by
      filter_upwards [isOpen_Ioo.mem_nhds hT_ioo] with t ht
      rw [iteratedDeriv_two_thermodynamicalPotential_Ioo hε hk hω hh hU hN hTc_def hsmall ht]
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      rw [(hasDerivAt_deriv_gapPotentialDiff_Ioo hε hk hω hh hN0 hU hTc_def hsmall ht).deriv,
        deriv_gapRoot_eq_derivWithin_Icc ht]; rfl
    exact ((hcN.add hc2_ext).congr hcongr.symm).continuousWithinAt
  · have hcongr : iteratedDeriv 2 Ω =ᶠ[𝓝 T] iteratedDeriv 2 Ω_N := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      exact iteratedDeriv_two_thermodynamicalPotential_gt ht
    exact (hcN.congr hcongr.symm).continuousWithinAt

/-- Left-hand limit `\lim_{T \uparrow T_c} \Omega''(T)`. -/
theorem tendsto_deriv2_thermodynamicalPotential_left {ε kB ωD hPlanck μ U₀ Tc : ℝ} {N : ℝ → ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hU : 0 < U₀)
    (hN : IsAdmissibleDOS ωD hPlanck μ N)
    (hTc_def : IsTransitionTemperature ε kB ωD hPlanck (N 0) U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck (N 0) U₀ Tc) :
    Tendsto
      (iteratedDeriv 2
        (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
          (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)))
      (𝓝[<] Tc)
      (𝓝 (iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc) Tc +
        (2 * N 0 * derivWithin (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc) (Icc 0 Tc) Tc / Tc) *
          (1 / (1 + Real.exp (2 * ε)) - 1 / (1 + Real.exp (hbar hPlanck * ωD / (kB * Tc)))))) := by
  have hTc := hTc_def.1
  have h1 : Tendsto (iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc)) (𝓝[<] Tc)
      (𝓝 (iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc) Tc)) :=
    ((continuousOn_deriv2_normalPotential hk hω hh hN).continuousAt
      (isOpen_Ioi.mem_nhds hTc)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_deriv2_gapPotentialDiff_Tc hε hk hω hh hN.2.1 hU hTc_def hsmall
  refine (h1.add h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hTc] with t ht
  exact (iteratedDeriv_two_thermodynamicalPotential_Ioo hε hk hω hh hU hN hTc_def hsmall ht).symm

/-- Right-hand limit `\lim_{T \downarrow T_c} \Omega''(T) = \Omega_N''(T_c)`. -/
theorem tendsto_deriv2_thermodynamicalPotential_right {ε kB ωD hPlanck μ U₀ Tc : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : IsAdmissibleDOS ωD hPlanck μ N)
    (hTc_def : IsTransitionTemperature ε kB ωD hPlanck (N 0) U₀ Tc) :
    Tendsto
      (iteratedDeriv 2
        (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
          (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)))
      (𝓝[>] Tc)
      (𝓝 (iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc) Tc)) := by
  have h1 : Tendsto (iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc)) (𝓝[>] Tc)
      (𝓝 (iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc) Tc)) :=
    ((continuousOn_deriv2_normalPotential hk hω hh hN).continuousAt
      (isOpen_Ioi.mem_nhds hTc_def.1)).tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (iteratedDeriv_two_thermodynamicalPotential_gt ht).symm

/-- Lemma 6.4 (iii): jump of `\partial^2 \Omega / \partial T^2` across `T_c`. -/
theorem thermodynamicalPotential_deriv2_jump {ε kB ωD hPlanck μ U₀ Tc : ℝ} {N : ℝ → ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hU : 0 < U₀)
    (hN : IsAdmissibleDOS ωD hPlanck μ N)
    (hTc_def : IsTransitionTemperature ε kB ωD hPlanck (N 0) U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck (N 0) U₀ Tc) :
    ∃ L_left L_right : ℝ,
      Tendsto
        (iteratedDeriv 2
          (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
            (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)))
        (𝓝[<] Tc) (𝓝 L_left) ∧
      Tendsto
        (iteratedDeriv 2
          (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
            (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)))
        (𝓝[>] Tc) (𝓝 L_right) ∧
      L_left - L_right =
        (2 * N 0 * derivWithin (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc) (Icc 0 Tc) Tc / Tc) *
          (1 / (1 + Real.exp (2 * ε)) -
            1 / (1 + Real.exp (hbar hPlanck * ωD / (kB * Tc)))) :=
  ⟨_, _,
    tendsto_deriv2_thermodynamicalPotential_left hε hk hω hh hU hN hTc_def hsmall,
    tendsto_deriv2_thermodynamicalPotential_right hk hω hh hN hTc_def,
    add_sub_cancel_left _ _⟩

/-! ### 4. Theorem 2.3: Second-order phase transition -/

/-- Discontinuity of `\partial^2 \Omega / \partial T^2` at `T = T_c`. -/
theorem not_continuousAt_deriv2_thermodynamicalPotential_Tc {ε kB ωD hPlanck μ U₀ Tc : ℝ}
    {N : ℝ → ℝ} (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hU : 0 < U₀)
    (hN : IsAdmissibleDOS ωD hPlanck μ N)
    (hTc_def : IsTransitionTemperature ε kB ωD hPlanck (N 0) U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck (N 0) U₀ Tc) :
    ¬ ContinuousAt
      (iteratedDeriv 2
        (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
          (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc))) Tc := by
  have hTc := hTc_def.1; have hN0 := hN.2.1
  obtain ⟨L_left, L_right, hL, hR, hdiff⟩ :=
    thermodynamicalPotential_deriv2_jump hε hk hω hh hU hN hTc_def hsmall
  intro hcont
  have hL_eq := tendsto_nhds_unique hL (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hR_eq := tendsto_nhds_unique hR (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hlt_exp : 2 * ε < hbar hPlanck * ωD / (kB * Tc) := by
    have hab := aux_interval_bounds hε hk hN0 hU hTc hsmall
    rw [lt_div_iff₀ (mul_pos hk hTc)]; linarith
  have hpos_factor : 0 < 1 / (1 + Real.exp (2 * ε)) -
      1 / (1 + Real.exp (hbar hPlanck * ωD / (kB * Tc))) := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt (one_add_exp_pos _) (by gcongr)
  have hf'_neg : derivWithin (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc) (Icc 0 Tc) Tc < 0 := by
    rw [gapRoot_derivWithin_Icc_Tc hε hk hω hh hN0 hU hTc_def hsmall]
    exact gapRoot_deriv_Tc_neg hε hk hω hh hN0 hU hTc_def hsmall
  have hneg_factor :
      2 * N 0 * derivWithin (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc) (Icc 0 Tc) Tc / Tc < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hf'_neg) hTc
  have hneg_diff : L_left - L_right < 0 := by
    rw [hdiff]; exact mul_neg_of_neg_of_pos hneg_factor hpos_factor
  linarith

/-- Theorem 2.3: the superconducting transition at `T_c` is a second-order
phase transition, with the exact jump of `\partial^2\Omega/\partial T^2` across `T_c` expressed
in terms of `f'(T_c)` from Proposition 2.2. -/
theorem theorem_phasetransition {ε kB ωD hPlanck μ U₀ Tc : ℝ} {N : ℝ → ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hU : 0 < U₀)
    (hN : IsAdmissibleDOS ωD hPlanck μ N)
    (hTc_def : IsTransitionTemperature ε kB ωD hPlanck (N 0) U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck (N 0) U₀ Tc) :
    IsSecondOrderPhaseTransition Tc
        (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
          (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)) ∧
      ∃ L_left L_right : ℝ,
        Tendsto
          (iteratedDeriv 2
            (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
              (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)))
          (𝓝[<] Tc) (𝓝 L_left) ∧
        Tendsto
          (iteratedDeriv 2
            (thermodynamicalPotential ε kB ωD hPlanck μ N U₀ Tc
              (gapRoot ε kB ωD hPlanck (N 0) U₀ Tc)))
          (𝓝[>] Tc) (𝓝 L_right) ∧
        L_left - L_right =
          (2 * N 0 *
              (8 * kB ^ 2 * Tc *
                (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), 1 / Real.cosh η ^ 2) /
                (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η)) /
              Tc) *
            (1 / (1 + Real.exp (2 * ε)) -
              1 / (1 + Real.exp (hbar hPlanck * ωD / (kB * Tc)))) := by
  refine ⟨⟨contDiffOn_one_thermodynamicalPotential hε hk hω hh hU hN hTc_def hsmall,
      continuousOn_deriv2_thermodynamicalPotential hε hk hω hh hU hN hTc_def hsmall,
      not_continuousAt_deriv2_thermodynamicalPotential_Tc hε hk hω hh hU hN hTc_def hsmall⟩, ?_⟩
  obtain ⟨L_left, L_right, hL, hR, hdiff⟩ :=
    thermodynamicalPotential_deriv2_jump hε hk hω hh hU hN hTc_def hsmall
  rw [gapRoot_derivWithin_Icc_Tc hε hk hω hh hN.2.1 hU hTc_def hsmall] at hdiff
  exact ⟨L_left, L_right, hL, hR, hdiff⟩

end Papers.arxiv_0808_3438
