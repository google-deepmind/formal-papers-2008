/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_0808_3438.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Auxiliary Hyperbolic Functions `g`, `G`, and Integrals for BCS Theory

This module establishes the regularity, derivative identities, signs, asymptotic limits, and global
bounds for the auxiliary hyperbolic functions `g` (`auxG`, Eq. (2.3)) and `G` (`auxBigG`,
Eq. (4.1)) on `[0, \infty)`, together with basic identities for `\tanh(\eta)/\eta` and
the zero-temperature gap integral `\int (ξ^2 + Y)^{-1/2} dξ`.

## Main declarations

* `Papers.«arxiv-0808.3438».tanhDiv`: the smooth extension of `\eta \mapsto \tanh(\eta)/\eta`
  by `1` at `\eta = 0` (equal to `dslope Real.tanh 0`).
* `Papers.«arxiv-0808.3438».analyticAt_auxG`, `Papers.«arxiv-0808.3438».contDiff_auxG`:
  `auxG` is real-analytic (and `C^\infty`) on `\mathbb{R}` (Lemma 3.1).
* `Papers.«arxiv-0808.3438».auxG_neg`, `Papers.«arxiv-0808.3438».deriv_auxG_zero`,
  `Papers.«arxiv-0808.3438».tendsto_auxG_atTop`,
  `Papers.«arxiv-0808.3438».tendsto_deriv_auxG_atTop`:
  strict negativity, zero derivative at `0`, and vanishing at `+\infty` (Lemma 3.1).
* `Papers.«arxiv-0808.3438».analyticAt_auxBigG`, `Papers.«arxiv-0808.3438».contDiff_auxBigG`,
  `Papers.«arxiv-0808.3438».deriv_auxG_eq`, `Papers.«arxiv-0808.3438».deriv_auxBigG_zero`,
  `Papers.«arxiv-0808.3438».tendsto_auxBigG_atTop`,
  `Papers.«arxiv-0808.3438».tendsto_deriv_auxBigG_atTop`:
  regularity, `g'(\eta) = -\eta G(\eta)`, `G'(0) = 0`, and limits at `+\infty`
  (Lemma 4.1).
* `Papers.«arxiv-0808.3438».exists_bound_deriv_auxG`,
  `Papers.«arxiv-0808.3438».exists_bound_auxBigG`,
  `Papers.«arxiv-0808.3438».exists_bound_deriv_auxBigG`:
  uniform bounds on `[0, \infty)` used in Lipschitz estimates across Sections 3–5.
* `Papers.«arxiv-0808.3438».gapF_zero_eq_zero`, `Papers.«arxiv-0808.3438».deltaGap_lt_deltaZero`:
  properties of `\Delta`, `\Delta_0`, and `F(0, \Delta^2) = 0` (Eq. (2.2),
  Eq. (5.1)).

## Source correspondence

* `main.tex` §§2–5 (Eq. (2.2), Eq. (2.3), Lemma 3.1,
  Eq. (4.1), Lemma 4.1, Eq. (5.1)).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_0808_3438

/-! ### 1. Analyticity and properties of `tanhDiv` -/

/-- Smooth extension of `\eta \mapsto \tanh \eta / \eta` by `1` at `0`. -/
@[expose] noncomputable def tanhDiv (η : ℝ) : ℝ :=
  if η = 0 then 1 else Real.tanh η / η

/-- Definitional unfolding of `tanhDiv`. -/
theorem tanhDiv_def (η : ℝ) :
    tanhDiv η = if η = 0 then 1 else Real.tanh η / η := rfl

@[simp, grind =]
theorem tanhDiv_zero : tanhDiv 0 = 1 := by
  simp [tanhDiv_def]

theorem tanhDiv_of_ne_zero {η : ℝ} (hη : η ≠ 0) :
    tanhDiv η = Real.tanh η / η := by
  simp [tanhDiv_def, hη]

theorem tanhDiv_neg (η : ℝ) : tanhDiv (-η) = tanhDiv η := by
  by_cases h : η = 0
  · subst h; simp
  · simp [tanhDiv_of_ne_zero, h, neg_ne_zero.mpr h, Real.tanh_neg, neg_div_neg_eq]

theorem mul_tanhDiv_eq_tanh (η : ℝ) : η * tanhDiv η = Real.tanh η := by
  by_cases h : η = 0
  · subst h; simp
  · rw [tanhDiv_of_ne_zero h, mul_div_cancel₀ _ h]

theorem tanhDiv_pos (η : ℝ) : 0 < tanhDiv η := by
  rcases lt_trichotomy η 0 with hlt | rfl | hgt
  · rw [← tanhDiv_neg, tanhDiv_of_ne_zero (neg_pos.mpr hlt).ne']
    have ht : 0 < Real.tanh (-η) := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono (neg_pos.mpr hlt)
    exact div_pos ht (neg_pos.mpr hlt)
  · simp
  · rw [tanhDiv_of_ne_zero hgt.ne']
    have ht : 0 < Real.tanh η := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono hgt
    exact div_pos ht hgt

theorem tanhDiv_le_one (η : ℝ) : tanhDiv η ≤ 1 := by
  suffices hpos : ∀ x > 0, Real.tanh x ≤ x by
    rcases lt_trichotomy η 0 with hlt | rfl | hgt
    · rw [← tanhDiv_neg, tanhDiv_of_ne_zero (neg_pos.mpr hlt).ne']
      exact (div_le_one (neg_pos.mpr hlt)).mpr (hpos (-η) (neg_pos.mpr hlt))
    · simp
    · rw [tanhDiv_of_ne_zero hgt.ne']
      exact (div_le_one hgt).mpr (hpos η hgt)
  intro x hx
  have hdiff : ∀ t, HasDerivAt (fun s ↦ s - Real.tanh s) (1 - 1 / Real.cosh t ^ 2) t := fun t ↦
    (hasDerivAt_id t).sub (Real.hasDerivAt_tanh t)
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 - 1 / Real.cosh t ^ 2 := fun t _ ↦ by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos (Real.cosh_pos t))]
    exact one_le_pow₀ (Real.one_le_cosh t)
  have hmono : MonotoneOn (fun s ↦ s - Real.tanh s) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_tanh).continuousOn
      (fun t _ ↦ (hdiff t).hasDerivWithinAt)
      (fun t ht ↦ hnonneg t (by simpa [interior_Ici] using ht))
  have hle : (0 : ℝ) - Real.tanh 0 ≤ x - Real.tanh x := hmono (by simp) hx.le hx.le
  simp only [sub_zero, Real.tanh_zero] at hle
  linarith

/-- `Real.tanh` is real-analytic at every point of `ℝ`. -/
theorem analyticAt_tanh (x : ℝ) : AnalyticAt ℝ Real.tanh x := by
  have heq : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.analyticAt_sinh.div Real.analyticAt_cosh (Real.cosh_pos x).ne'

/-- `tanhDiv` agrees everywhere with `dslope Real.tanh 0`. -/
theorem tanhDiv_eq_dslope : tanhDiv = dslope Real.tanh 0 := by
  ext η
  by_cases h : η = 0
  · subst h
    rw [tanhDiv_zero, dslope_same, Real.deriv_tanh]
    simp
  · rw [tanhDiv_of_ne_zero h, dslope_of_ne _ h, slope_def_field]
    simp [Real.tanh_zero]

/-- `tanhDiv` is real-analytic everywhere on `ℝ`. -/
theorem analyticAt_tanhDiv (x : ℝ) : AnalyticAt ℝ tanhDiv x := by
  rw [tanhDiv_eq_dslope]
  exact (analyticAt_tanh x).dslope 0

/-- `tanhDiv` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_tanhDiv : ContDiff ℝ ∞ tanhDiv :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (analyticAt_tanhDiv x).contDiffAt

theorem deriv_tanhDiv_zero : deriv tanhDiv 0 = 0 := by
  have hd : HasDerivAt tanhDiv (deriv tanhDiv 0) 0 :=
    (contDiff_tanhDiv.differentiable (by simp) 0).hasDerivAt
  have hdc : HasDerivAt (fun x ↦ tanhDiv (-x)) (-(deriv tanhDiv 0)) 0 := by
    have h0 : HasDerivAt tanhDiv (deriv tanhDiv (-0)) (-0) := by simpa using hd
    have hcomp : HasDerivAt (tanhDiv ∘ fun x : ℝ ↦ -x) (deriv tanhDiv (-0) * (-1)) 0 :=
      HasDerivAt.comp (0 : ℝ) h0 (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using hcomp
  have heq : (fun x ↦ tanhDiv (-x)) = tanhDiv := funext tanhDiv_neg
  rw [heq] at hdc
  have h0 : deriv tanhDiv 0 = -(deriv tanhDiv 0) := hd.unique hdc
  linarith

/-! ### 2. Relating `auxG` and `auxBigG` to `dslope` and `iteratedDeriv` -/

private lemma iteratedDeriv_tanh_zero_aux :
    iteratedDeriv 1 Real.tanh 0 = 1 ∧
      iteratedDeriv 2 Real.tanh 0 = 0 ∧
      iteratedDeriv 3 Real.tanh 0 = -2 ∧
      iteratedDeriv 4 Real.tanh 0 = 0 ∧
      iteratedDeriv 5 Real.tanh 0 = 16 := by
  have hd1 : deriv Real.tanh = fun x ↦ 1 - Real.tanh x ^ 2 := by
    ext x
    rw [Real.deriv_tanh, Real.one_sub_tanh_sq]
  have hd2 : deriv^[2] Real.tanh = fun x ↦ -2 * Real.tanh x * (1 - Real.tanh x ^ 2) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1]
    ext x
    have h : HasDerivAt (fun y ↦ 1 - Real.tanh y ^ 2)
        (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
      have h1 := ((Real.hasDerivAt_tanh x).fun_pow 2).const_sub 1
      convert h1 using 1
      rw [← Real.one_sub_tanh_sq x]
      ring
    exact h.deriv
  have hd3 : deriv^[3] Real.tanh =
      fun x ↦ -2 * (1 - Real.tanh x ^ 2) ^ 2 + 4 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2) := by
    rw [Function.iterate_succ_apply', hd2]
    ext x
    have ht := Real.hasDerivAt_tanh x
    have h : HasDerivAt (fun y ↦ -2 * Real.tanh y * (1 - Real.tanh y ^ 2))
        (-2 * (1 - Real.tanh x ^ 2) ^ 2 + 4 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2)) x := by
      have hsub : HasDerivAt (fun y ↦ 1 - Real.tanh y ^ 2)
          (-2 * Real.tanh x * (1 / Real.cosh x ^ 2)) x := by
        convert ((ht.fun_pow 2).const_sub 1) using 1; ring
      convert ((ht.const_mul (-2)).mul hsub) using 1
      rw [← Real.one_sub_tanh_sq x]
      ring
    exact h.deriv
  have hd4 : deriv^[4] Real.tanh = fun x ↦
      16 * Real.tanh x * (1 - Real.tanh x ^ 2) ^ 2 -
        8 * Real.tanh x ^ 3 * (1 - Real.tanh x ^ 2) := by
    rw [Function.iterate_succ_apply', hd3]
    ext x
    have ht := Real.hasDerivAt_tanh x
    have hs1 : HasDerivAt (fun y ↦ 1 - Real.tanh y ^ 2)
        (-2 * Real.tanh x * (1 / Real.cosh x ^ 2)) x := by
      convert ((ht.fun_pow 2).const_sub 1) using 1; ring
    have h1 : HasDerivAt (fun y ↦ -2 * (1 - Real.tanh y ^ 2) ^ 2)
        (8 * Real.tanh x * (1 - Real.tanh x ^ 2) * (1 / Real.cosh x ^ 2)) x := by
      convert ((hs1.fun_pow 2).const_mul (-2)) using 1; ring
    have h2 : HasDerivAt (fun y ↦ 4 * Real.tanh y ^ 2 * (1 - Real.tanh y ^ 2))
        ((8 * Real.tanh x * (1 - Real.tanh x ^ 2) - 8 * Real.tanh x ^ 3) *
          (1 / Real.cosh x ^ 2)) x := by
      have hp : HasDerivAt (fun y ↦ 4 * Real.tanh y ^ 2)
          (8 * Real.tanh x * (1 / Real.cosh x ^ 2)) x := by
        convert (ht.fun_pow 2).const_mul 4 using 1; ring
      convert hp.mul hs1 using 1
      rw [← Real.one_sub_tanh_sq x]
      ring
    convert (h1.add h2).deriv using 1
    rw [← Real.one_sub_tanh_sq x]
    ring
  have hd5 : deriv^[5] Real.tanh = fun x ↦
      16 * (1 - Real.tanh x ^ 2) ^ 3 - 88 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2) ^ 2 +
        16 * Real.tanh x ^ 4 * (1 - Real.tanh x ^ 2) := by
    rw [Function.iterate_succ_apply', hd4]
    ext x
    have ht := Real.hasDerivAt_tanh x
    have hs1 : HasDerivAt (fun y ↦ 1 - Real.tanh y ^ 2)
        (-2 * Real.tanh x * (1 / Real.cosh x ^ 2)) x := by
      convert ((ht.fun_pow 2).const_sub 1) using 1; ring
    have hs2 : HasDerivAt (fun y ↦ (1 - Real.tanh y ^ 2) ^ 2)
        (-4 * Real.tanh x * (1 - Real.tanh x ^ 2) * (1 / Real.cosh x ^ 2)) x := by
      convert hs1.fun_pow 2 using 1; ring
    have h1 : HasDerivAt (fun y ↦ 16 * Real.tanh y * (1 - Real.tanh y ^ 2) ^ 2)
        ((16 * (1 - Real.tanh x ^ 2) ^ 2 - 64 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2)) *
          (1 / Real.cosh x ^ 2)) x := by
      convert (ht.const_mul 16).mul hs2 using 1
      rw [← Real.one_sub_tanh_sq x]
      ring
    have h2 : HasDerivAt (fun y ↦ 8 * Real.tanh y ^ 3 * (1 - Real.tanh y ^ 2))
        ((24 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2) - 16 * Real.tanh x ^ 4) *
          (1 / Real.cosh x ^ 2)) x := by
      have hp : HasDerivAt (fun y ↦ 8 * Real.tanh y ^ 3)
          (24 * Real.tanh x ^ 2 * (1 / Real.cosh x ^ 2)) x := by
        convert (ht.fun_pow 3).const_mul 8 using 1; ring
      convert hp.mul hs1 using 1
      rw [← Real.one_sub_tanh_sq x]
      ring
    convert (h1.sub h2).deriv using 1
    rw [← Real.one_sub_tanh_sq x]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [iteratedDeriv_one]
  · rw [iteratedDeriv_eq_iterate, hd2]; simp
  · rw [iteratedDeriv_eq_iterate, hd3]; simp
  · rw [iteratedDeriv_eq_iterate, hd4]; simp
  · rw [iteratedDeriv_eq_iterate, hd5]; simp

private lemma iteratedDeriv_mul_id_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv (k + 1) (fun x ↦ x * f x) 0 = (k + 1 : ℝ) * iteratedDeriv k f 0 := by
  have hid : ContDiffAt ℝ (k + 1 : ℕ) (id : ℝ → ℝ) 0 := contDiff_id.contDiffAt
  have hfat : ContDiffAt ℝ (k + 1 : ℕ) f 0 := hf.contDiffAt.of_le (by simp)
  have hmul := iteratedDeriv_mul (x := (0 : ℝ)) (n := k + 1) hid hfat
  have heq : (id * f) = fun x ↦ x * f x := rfl
  rw [← heq, hmul, Finset.sum_range_succ']
  have hzero : iteratedDeriv 0 (id : ℝ → ℝ) 0 = 0 := by simp
  have hrest : ∑ i ∈ Finset.range (k + 1),
      ((k + 1).choose (i + 1) : ℝ) *
        iteratedDeriv (i + 1) (id : ℝ → ℝ) 0 * iteratedDeriv (k + 1 - (i + 1)) f 0 =
      ((k + 1).choose 1 : ℝ) * iteratedDeriv 1 (id : ℝ → ℝ) 0 * iteratedDeriv k f 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [iteratedDeriv_id, hb]
    · intro hk
      simp at hk
  rw [hrest, hzero]
  simp

/-- `auxG` agrees everywhere with `dslope (deriv tanhDiv) 0`. -/
theorem auxG_eq_dslope : auxG = dslope (deriv tanhDiv) 0 := by
  ext η
  by_cases h : η = 0
  · subst h
    have hd_succ : iteratedDeriv 3 Real.tanh 0 = 3 * iteratedDeriv 2 tanhDiv 0 := by
      have heq : Real.tanh = fun x ↦ x * tanhDiv x := funext fun x ↦ (mul_tanhDiv_eq_tanh x).symm
      rw [heq]
      convert iteratedDeriv_mul_id_zero contDiff_tanhDiv 2 using 2
      norm_num
    have ht3 := iteratedDeriv_tanh_zero_aux.2.2.1
    rw [hd_succ] at ht3
    have hval : iteratedDeriv 2 tanhDiv 0 = -(2 / 3 : ℝ) := by linarith
    have hds : dslope (deriv tanhDiv) 0 0 = iteratedDeriv 2 tanhDiv 0 := by
      rw [dslope_same, ← iteratedDeriv_one, ← iteratedDeriv_succ']
    rw [auxG_zero, hds, hval]
  · have hmul : Real.tanh = fun x ↦ x * tanhDiv x := funext fun x ↦ (mul_tanhDiv_eq_tanh x).symm
    have hd_prod : HasDerivAt (fun x ↦ x * tanhDiv x)
        (1 * tanhDiv η + η * deriv tanhDiv η) η :=
      (hasDerivAt_id η).mul (contDiff_tanhDiv.differentiable (by simp) η).hasDerivAt
    have hd_tanh : HasDerivAt Real.tanh (1 / Real.cosh η ^ 2) η := Real.hasDerivAt_tanh η
    rw [← hmul] at hd_prod
    have heq_d : 1 / Real.cosh η ^ 2 = tanhDiv η + η * deriv tanhDiv η := by
      simpa using hd_tanh.unique hd_prod
    rw [auxG_of_ne_zero h, dslope_of_ne _ h, slope_def_field, deriv_tanhDiv_zero, sub_zero,
      ← tanhDiv_of_ne_zero h, heq_d]
    have hsq : η ^ 2 ≠ 0 := pow_ne_zero 2 h
    field_simp
    ring

/-- `auxG` is real-analytic everywhere on `ℝ`. -/
theorem analyticAt_auxG (x : ℝ) : AnalyticAt ℝ auxG x := by
  rw [auxG_eq_dslope]
  exact ((analyticAt_tanhDiv x).deriv).dslope 0

/-- `auxG` is smooth (`C^∞`) on `ℝ` (in particular `C¹` on `[0, ∞)`, Lemma 3.1). -/
theorem contDiff_auxG : ContDiff ℝ ∞ auxG :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (analyticAt_auxG x).contDiffAt

theorem auxG_neg_arg (η : ℝ) : auxG (-η) = auxG η := by
  by_cases h : η = 0
  · subst h; simp
  · simp [auxG_of_ne_zero h, auxG_of_ne_zero (neg_ne_zero.mpr h), Real.tanh_neg, neg_div_neg_eq]

/-- `g'(0) = 0` (Lemma 3.1). -/
theorem deriv_auxG_zero : deriv auxG 0 = 0 := by
  have hd : HasDerivAt auxG (deriv auxG 0) 0 :=
    (contDiff_auxG.differentiable (by simp) 0).hasDerivAt
  have hdc : HasDerivAt (fun x ↦ auxG (-x)) (-(deriv auxG 0)) 0 := by
    have h0 : HasDerivAt auxG (deriv auxG (-0)) (-0) := by simpa using hd
    have hcomp : HasDerivAt (auxG ∘ fun x : ℝ ↦ -x) (deriv auxG (-0) * (-1)) 0 :=
      HasDerivAt.comp (0 : ℝ) h0 (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using hcomp
  have heq : (fun x ↦ auxG (-x)) = auxG := funext auxG_neg_arg
  rw [heq] at hdc
  have h0 : deriv auxG 0 = -(deriv auxG 0) := hd.unique hdc
  linarith

/-- Strict negativity `g(η) < 0` on `ℝ`, and in particular on `[0, ∞)` (Lemma 3.1). -/
theorem auxG_neg (η : ℝ) : auxG η < 0 := by
  suffices hpos : ∀ x > 0, auxG x < 0 by
    rcases lt_trichotomy η 0 with hlt | rfl | hgt
    · rw [← auxG_neg_arg]; exact hpos (-η) (neg_pos.mpr hlt)
    · norm_num [auxG_zero]
    · exact hpos η hgt
  intro x hx
  rw [auxG_of_ne_zero hx.ne']
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hx)
  rw [sub_neg, Real.tanh_eq_sinh_div_cosh]
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hmono : ∀ t > 0, t < Real.sinh t * Real.cosh t := by
    intro t ht
    let φ : ℝ → ℝ := fun s ↦ Real.sinh s * Real.cosh s - s
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφd : ∀ s, HasDerivAt φ (Real.cosh s ^ 2 + Real.sinh s ^ 2 - 1) s := fun s ↦ by
      have hd : HasDerivAt (fun y ↦ Real.sinh y * Real.cosh y - y)
          (Real.cosh s * Real.cosh s + Real.sinh s * Real.sinh s - 1) s :=
        ((Real.hasDerivAt_sinh s).mul (Real.hasDerivAt_cosh s)).sub (hasDerivAt_id s)
      convert hd using 1
      ring
    have hφpos : ∀ s ∈ Ioi (0 : ℝ), 0 < Real.cosh s ^ 2 + Real.sinh s ^ 2 - 1 := fun s hs ↦ by
      have h1 : 1 < Real.cosh s := by
        rw [← Real.cosh_zero]
        exact Real.cosh_strictMonoOn (le_refl 0) hs.le hs
      nlinarith [sq_nonneg (Real.sinh s)]
    have hs_mono : StrictMonoOn φ (Ici 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos
        (f' := fun s ↦ Real.cosh s ^ 2 + Real.sinh s ^ 2 - 1) (convex_Ici 0) ?_ ?_ ?_
      · exact ((Real.continuous_sinh.mul Real.continuous_cosh).sub continuous_id).continuousOn
      · intro s _; exact (hφd s).hasDerivWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        exact hφpos s hs
    have hlt : φ 0 < φ t := hs_mono (by simp) ht.le ht
    rw [hφ0] at hlt
    dsimp [φ] at hlt
    linarith
  have hlt := hmono x hx
  rw [div_div, div_lt_div_iff₀ (sq_pos_of_pos hcx) (mul_pos hcx hx)]
  nlinarith [hcx]

/-- `auxBigG` agrees everywhere with `- dslope (deriv auxG) 0`. -/
theorem auxBigG_eq_neg_dslope : auxBigG = fun η ↦ -dslope (deriv auxG) 0 η := by
  ext η
  by_cases h : η = 0
  · subst h
    have heq1 : deriv tanhDiv = fun x ↦ x * auxG x := by
      ext x
      by_cases hx : x = 0
      · subst hx; simp [deriv_tanhDiv_zero]
      · rw [auxG_eq_dslope, dslope_of_ne _ hx, slope_def_field, deriv_tanhDiv_zero, sub_zero,
          sub_zero, mul_div_cancel₀ _ hx]
    have hd_tanhDiv : iteratedDeriv 4 tanhDiv 0 = 3 * iteratedDeriv 2 auxG 0 := by
      have h3 : iteratedDeriv 3 (deriv tanhDiv) 0 = 3 * iteratedDeriv 2 auxG 0 := by
        rw [heq1]
        convert iteratedDeriv_mul_id_zero contDiff_auxG 2 using 2
        norm_num
      rwa [← iteratedDeriv_succ'] at h3
    have ht5 : iteratedDeriv 5 Real.tanh 0 = 5 * iteratedDeriv 4 tanhDiv 0 := by
      have heq : Real.tanh = fun x ↦ x * tanhDiv x := funext fun x ↦ (mul_tanhDiv_eq_tanh x).symm
      rw [heq]
      convert iteratedDeriv_mul_id_zero contDiff_tanhDiv 4 using 2
      norm_num
    have ht5val := iteratedDeriv_tanh_zero_aux.2.2.2.2
    rw [ht5, hd_tanhDiv] at ht5val
    have hval : iteratedDeriv 2 auxG 0 = 16 / 15 := by linarith
    have hds : dslope (deriv auxG) 0 0 = iteratedDeriv 2 auxG 0 := by
      rw [dslope_same, ← iteratedDeriv_one, ← iteratedDeriv_succ']
    rw [auxBigG_zero, hds, hval]
  · have hmul : (fun x : ℝ ↦ 1 / Real.cosh x ^ 2 - tanhDiv x) =
        fun x ↦ x ^ 2 * auxG x := by
      ext x
      by_cases hx : x = 0
      · subst hx; simp
      · rw [auxG_of_ne_zero hx, tanhDiv_of_ne_zero hx]
        have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
        field_simp
    have hdL : HasDerivAt (fun x ↦ x ^ 2 * auxG x)
        (2 * η * auxG η + η ^ 2 * deriv auxG η) η := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * η) η := by
        simpa using (hasDerivAt_id η).fun_pow 2
      exact hd1.mul (contDiff_auxG.differentiable (by simp) η).hasDerivAt
    have hdR : HasDerivAt (fun x ↦ 1 / Real.cosh x ^ 2 - tanhDiv x)
        (-2 * Real.tanh η / Real.cosh η ^ 2 - deriv tanhDiv η) η := by
      have hcosh : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
      have hd_sech : HasDerivAt (fun x ↦ 1 / Real.cosh x ^ 2)
          (-2 * Real.tanh η / Real.cosh η ^ 2) η := by
        have hp : HasDerivAt (fun x ↦ Real.cosh x ^ 2) (2 * Real.cosh η * Real.sinh η) η := by
          simpa [pow_one] using (Real.hasDerivAt_cosh η).fun_pow 2
        have h1 : HasDerivAt (fun x ↦ (Real.cosh x ^ 2)⁻¹)
            (-(2 * Real.cosh η * Real.sinh η) / (Real.cosh η ^ 2) ^ 2) η :=
          hp.inv (pow_ne_zero 2 hcosh)
        have h1' : HasDerivAt (fun x ↦ 1 / Real.cosh x ^ 2)
            (-(2 * Real.cosh η * Real.sinh η) / (Real.cosh η ^ 2) ^ 2) η := by
          simpa only [one_div] using h1
        convert h1' using 1
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp
      exact hd_sech.sub (contDiff_tanhDiv.differentiable (by simp) η).hasDerivAt
    rw [hmul] at hdR
    have heq_d := hdL.unique hdR
    have htd : deriv tanhDiv η = η * auxG η := by
      rw [auxG_eq_dslope, dslope_of_ne _ h, slope_def_field, deriv_tanhDiv_zero, sub_zero,
        sub_zero, mul_div_cancel₀ _ h]
    rw [htd] at heq_d
    rw [auxBigG_of_ne_zero h, dslope_of_ne _ h, slope_def_field, deriv_auxG_zero, sub_zero,
      sub_zero]
    have hsq : η ^ 2 ≠ 0 := pow_ne_zero 2 h
    have hcb : η ^ 3 ≠ 0 := pow_ne_zero 3 h
    have hcosh2 : Real.cosh η ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos η).ne'
    have heq2 : η ^ 2 * deriv auxG η =
        -3 * η * auxG η - 2 * Real.tanh η / Real.cosh η ^ 2 := by
      calc η ^ 2 * deriv auxG η
          = (2 * η * auxG η + η ^ 2 * deriv auxG η) - 2 * η * auxG η := by ring
        _ = (-2 * Real.tanh η / Real.cosh η ^ 2 - η * auxG η) - 2 * η * auxG η := by rw [heq_d]
        _ = -3 * η * auxG η - 2 * Real.tanh η / Real.cosh η ^ 2 := by ring
    field_simp
    calc 3 * auxG η * η * Real.cosh η ^ 2 + 2 * Real.tanh η
        = -Real.cosh η ^ 2 * (-3 * η * auxG η - 2 * Real.tanh η / Real.cosh η ^ 2) := by
            field_simp; ring
      _ = -Real.cosh η ^ 2 * (η ^ 2 * deriv auxG η) := by rw [← heq2]
      _ = -(η ^ 2 * Real.cosh η ^ 2 * deriv auxG η) := by ring

/-- `auxBigG` is real-analytic everywhere on `ℝ`. -/
theorem analyticAt_auxBigG (x : ℝ) : AnalyticAt ℝ auxBigG x := by
  rw [auxBigG_eq_neg_dslope]
  exact (((analyticAt_auxG x).deriv).dslope 0).neg

/-- `auxBigG` is smooth (`C^∞`) on `ℝ` (in particular `C¹` on `[0, ∞)`, Lemma 4.1). -/
theorem contDiff_auxBigG : ContDiff ℝ ∞ auxBigG :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (analyticAt_auxBigG x).contDiffAt

theorem auxBigG_neg_arg (η : ℝ) : auxBigG (-η) = auxBigG η := by
  by_cases h : η = 0
  · subst h; simp
  · have hneg : -η ≠ 0 := neg_ne_zero.mpr h
    simp [auxBigG_of_ne_zero h, auxBigG_of_ne_zero hneg, auxG_neg_arg, Real.tanh_neg,
      neg_div_neg_eq]

/-- `G'(0) = 0` (Lemma 4.1). -/
theorem deriv_auxBigG_zero : deriv auxBigG 0 = 0 := by
  have hd : HasDerivAt auxBigG (deriv auxBigG 0) 0 :=
    (contDiff_auxBigG.differentiable (by simp) 0).hasDerivAt
  have hdc : HasDerivAt (fun x ↦ auxBigG (-x)) (-(deriv auxBigG 0)) 0 := by
    have h0 : HasDerivAt auxBigG (deriv auxBigG (-0)) (-0) := by simpa using hd
    have hcomp : HasDerivAt (auxBigG ∘ fun x : ℝ ↦ -x) (deriv auxBigG (-0) * (-1)) 0 :=
      HasDerivAt.comp (0 : ℝ) h0 (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using hcomp
  have heq : (fun x ↦ auxBigG (-x)) = auxBigG := funext auxBigG_neg_arg
  rw [heq] at hdc
  have h0 : deriv auxBigG 0 = -(deriv auxBigG 0) := hd.unique hdc
  linarith

/-- `g'(\eta) = -\eta G(\eta)` for all `\eta \in \mathbb{R}` (Lemma 4.1). -/
theorem deriv_auxG_eq (η : ℝ) : deriv auxG η = -η * auxBigG η := by
  by_cases h : η = 0
  · subst h; simp [deriv_auxG_zero]
  · have hbg : auxBigG η = -dslope (deriv auxG) 0 η := congrFun auxBigG_eq_neg_dslope η
    rw [hbg, dslope_of_ne _ h, slope_def_field, deriv_auxG_zero, sub_zero, sub_zero,
      mul_neg, neg_mul, neg_neg, mul_div_cancel₀ _ h]

/-- `HasDerivAt auxG (-η * auxBigG η) η` for all `η : ℝ`. -/
theorem hasDerivAt_auxG (η : ℝ) : HasDerivAt auxG (-η * auxBigG η) η := by
  rw [← deriv_auxG_eq η]
  exact (contDiff_auxG.differentiable (by simp) η).hasDerivAt

/-! ### 3. Asymptotics at `+∞` and global bounds on `[0, ∞)` -/

private lemma tendsto_inv_cosh_sq_atTop :
    Tendsto (fun η : ℝ ↦ 1 / Real.cosh η ^ 2) atTop (𝓝 0) := by
  have hsq : Tendsto (fun η : ℝ ↦ Real.cosh η ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_cosh_atTop
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsq

private lemma tendsto_tanh_div_atTop :
    Tendsto (fun η : ℝ ↦ Real.tanh η / η) atTop (𝓝 0) := by
  have h := Real.tendsto_tanh_atTop.mul tendsto_inv_atTop_zero
  simpa [div_eq_mul_inv] using h

/-- `\lim_{\eta \to \infty} g(\eta) = 0` (Lemma 3.1). -/
theorem tendsto_auxG_atTop : Tendsto auxG atTop (𝓝 0) := by
  have hlim : Tendsto (fun η : ℝ ↦ (1 / Real.cosh η ^ 2 - Real.tanh η / η) / η ^ 2)
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun η : ℝ ↦ 1 / Real.cosh η ^ 2 - Real.tanh η / η) atTop (𝓝 0) := by
      simpa using tendsto_inv_cosh_sq_atTop.sub tendsto_tanh_div_atTop
    have hden : Tendsto (fun η : ℝ ↦ (η ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [div_eq_mul_inv] using hnum.mul hden
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  exact (auxG_of_ne_zero hη.ne').symm

/-- `\lim_{\eta \to \infty} g'(\eta) = 0` (Lemma 3.1). -/
theorem tendsto_deriv_auxG_atTop : Tendsto (deriv auxG) atTop (𝓝 0) := by
  have h1 : Tendsto (fun η : ℝ ↦ 3 * auxG η) atTop (𝓝 0) := by
    simpa using tendsto_auxG_atTop.const_mul 3
  have h2 : Tendsto (fun η : ℝ ↦ 2 * (Real.tanh η / (η * Real.cosh η ^ 2))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun η : ℝ ↦ (Real.tanh η / η) * (1 / Real.cosh η ^ 2))
        atTop (𝓝 0) := by
      simpa using tendsto_tanh_div_atTop.mul tendsto_inv_cosh_sq_atTop
    simpa [div_mul_eq_div_mul_one_div, mul_comm, mul_assoc] using (hprod.const_mul 2)
  have hnum : Tendsto (fun η : ℝ ↦ -(3 * auxG η + 2 * (Real.tanh η / (η * Real.cosh η ^ 2))))
      atTop (𝓝 0) := by
    simpa using (h1.add h2).neg
  have hlim : Tendsto (fun η : ℝ ↦
      -(3 * auxG η + 2 * (Real.tanh η / (η * Real.cosh η ^ 2))) * η⁻¹) atTop (𝓝 0) := by
    simpa using hnum.mul tendsto_inv_atTop_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [deriv_auxG_eq η, auxBigG_of_ne_zero hη.ne']
  have hη0 : η ≠ 0 := hη.ne'
  field_simp

/-- `\lim_{\eta \to \infty} G(\eta) = 0` (Lemma 4.1). -/
theorem tendsto_auxBigG_atTop : Tendsto auxBigG atTop (𝓝 0) := by
  have h1 : Tendsto (fun η : ℝ ↦ 3 * auxG η) atTop (𝓝 0) := by
    simpa using tendsto_auxG_atTop.const_mul 3
  have h2 : Tendsto (fun η : ℝ ↦ 2 * (Real.tanh η / (η * Real.cosh η ^ 2))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun η : ℝ ↦ (Real.tanh η / η) * (1 / Real.cosh η ^ 2))
        atTop (𝓝 0) := by
      simpa using tendsto_tanh_div_atTop.mul tendsto_inv_cosh_sq_atTop
    simpa [div_mul_eq_div_mul_one_div, mul_comm, mul_assoc] using (hprod.const_mul 2)
  have hden : Tendsto (fun η : ℝ ↦ (η ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hlim : Tendsto (fun η : ℝ ↦
      (3 * auxG η + 2 * (Real.tanh η / (η * Real.cosh η ^ 2))) / η ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (h1.add h2).mul hden
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  exact (auxBigG_of_ne_zero hη.ne').symm

/-- `\lim_{\eta \to \infty} G'(\eta) = 0` (Lemma 4.1). -/
theorem tendsto_deriv_auxBigG_atTop : Tendsto (deriv auxBigG) atTop (𝓝 0) := by
  -- Differentiating `η^2 G(η) = 3 g(η) + 2 tanh(η) / (η cosh²(η))` for `η > 0` yields an
  -- explicit rational combination of `G(η)`, `tanh(η)`, `1/cosh²(η)`, and `1/η` tending to `0`.
  have hformula : ∀ᶠ η in atTop, deriv auxBigG η =
      (-5 * auxBigG η) / η +
        2 / (η ^ 3 * Real.cosh η ^ 4) -
        2 * Real.tanh η / (η ^ 4 * Real.cosh η ^ 2) -
        4 * Real.tanh η ^ 2 / (η ^ 3 * Real.cosh η ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with η hη
    have hη0 : η ≠ 0 := hη.ne'
    have hcosh : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
    have heq_fn : (fun x : ℝ ↦ 3 * auxG x + 2 * Real.tanh x / (x * Real.cosh x ^ 2)) =ᶠ[𝓝 η]
        fun x ↦ x ^ 2 * auxBigG x := by
      filter_upwards [isOpen_ne.mem_nhds hη0] with x hx
      rw [auxBigG_of_ne_zero hx]
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      field_simp
    have hdL : HasDerivAt (fun x ↦ x ^ 2 * auxBigG x)
        (2 * η * auxBigG η + η ^ 2 * deriv auxBigG η) η := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * η) η := by
        simpa using (hasDerivAt_id η).fun_pow 2
      exact hp.mul (contDiff_auxBigG.differentiable (by simp) η).hasDerivAt
    have hd_num : HasDerivAt (fun x ↦ 2 * Real.tanh x) (2 / Real.cosh η ^ 2) η := by
      convert (Real.hasDerivAt_tanh η).const_mul 2 using 1
      ring
    have hd_den : HasDerivAt (fun x ↦ x * Real.cosh x ^ 2)
        (Real.cosh η ^ 2 + 2 * η * Real.cosh η * Real.sinh η) η := by
      have hp : HasDerivAt (fun x ↦ Real.cosh x ^ 2) (2 * Real.cosh η * Real.sinh η) η := by
        simpa [pow_one] using (Real.hasDerivAt_cosh η).fun_pow 2
      have hprod := (hasDerivAt_id η).mul hp
      have hid1 : (id * fun x ↦ Real.cosh x ^ 2) = fun x ↦ x * Real.cosh x ^ 2 := rfl
      rw [hid1] at hprod
      convert hprod using 1
      simp; ring
    have hd_quot : HasDerivAt (fun x ↦ 2 * Real.tanh x / (x * Real.cosh x ^ 2))
        ((2 / Real.cosh η ^ 2 * (η * Real.cosh η ^ 2) -
            2 * Real.tanh η * (Real.cosh η ^ 2 + 2 * η * Real.cosh η * Real.sinh η)) /
          (η * Real.cosh η ^ 2) ^ 2) η :=
      hd_num.div hd_den (mul_ne_zero hη0 (pow_ne_zero 2 hcosh))
    have hdR : HasDerivAt (fun x ↦ 3 * auxG x + 2 * Real.tanh x / (x * Real.cosh x ^ 2))
        (3 * (-η * auxBigG η) +
          (2 / Real.cosh η ^ 2 * (η * Real.cosh η ^ 2) -
              2 * Real.tanh η * (Real.cosh η ^ 2 + 2 * η * Real.cosh η * Real.sinh η)) /
            (η * Real.cosh η ^ 2) ^ 2) η :=
      ((hasDerivAt_auxG η).const_mul 3).add hd_quot
    have heq_d := hdL.unique (hdR.congr_of_eventuallyEq heq_fn.symm)
    have hη4 : η ^ 4 ≠ 0 := pow_ne_zero 4 hη0
    have hc4 : Real.cosh η ^ 4 ≠ 0 := pow_ne_zero 4 hcosh
    rw [Real.tanh_eq_sinh_div_cosh] at heq_d ⊢
    field_simp at heq_d ⊢
    calc η ^ 4 * deriv auxBigG η * Real.cosh η ^ 4
        = η ^ 3 * (2 * auxBigG η + η * deriv auxBigG η) * Real.cosh η ^ 4 -
            2 * η ^ 3 * auxBigG η * Real.cosh η ^ 4 := by ring
      _ = -(η ^ 3 * auxBigG η * 3 * Real.cosh η ^ 4) +
            2 * (η - Real.sinh η * (Real.cosh η + 2 * η * Real.sinh η)) -
            2 * η ^ 3 * auxBigG η * Real.cosh η ^ 4 := by rw [heq_d]
      _ = η * (-(η ^ 2 * auxBigG η * Real.cosh η ^ 4 * 5) + 2) -
            2 * Real.cosh η * Real.sinh η - η * Real.sinh η ^ 2 * 4 := by ring
  have ht1 : Tendsto (fun η : ℝ ↦ (-5 * auxBigG η) / η) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_auxBigG_atTop.const_mul (-5)).mul tendsto_inv_atTop_zero
  have ht2 : Tendsto (fun η : ℝ ↦ 2 / (η ^ 3 * Real.cosh η ^ 4)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun η : ℝ ↦ (η ^ 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    have hc4 : Tendsto (fun η : ℝ ↦ (Real.cosh η ^ 4)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp Real.tendsto_cosh_atTop)
    have hprod := (tendsto_const_nhds (x := (2 : ℝ))).mul (h2.mul hc4)
    simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_assoc] using hprod
  have ht3 : Tendsto (fun η : ℝ ↦ 2 * Real.tanh η / (η ^ 4 * Real.cosh η ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ ↦ 2 * Real.tanh η) atTop (𝓝 2) := by
      simpa using Real.tendsto_tanh_atTop.const_mul 2
    have h2 : Tendsto (fun η : ℝ ↦ (η ^ 4)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 4 ≠ 0))
    have hprod := h1.mul (h2.mul tendsto_inv_cosh_sq_atTop)
    simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_assoc] using hprod
  have ht4 : Tendsto (fun η : ℝ ↦ 4 * Real.tanh η ^ 2 / (η ^ 3 * Real.cosh η ^ 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ ↦ 4 * Real.tanh η ^ 2) atTop (𝓝 4) := by
      simpa using ((Real.tendsto_tanh_atTop.pow 2).const_mul 4)
    have h2 : Tendsto (fun η : ℝ ↦ (η ^ 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    have hprod := h1.mul (h2.mul tendsto_inv_cosh_sq_atTop)
    simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_assoc] using hprod
  have hsum : Tendsto (fun η : ℝ ↦
      (-5 * auxBigG η) / η + 2 / (η ^ 3 * Real.cosh η ^ 4) -
        2 * Real.tanh η / (η ^ 4 * Real.cosh η ^ 2) -
        4 * Real.tanh η ^ 2 / (η ^ 3 * Real.cosh η ^ 2)) atTop (𝓝 0) := by
    simpa using (((ht1.add ht2).sub ht3).sub ht4)
  exact hsum.congr' (hformula.mono fun _ h ↦ h.symm)

private lemma exists_bound_Ici_zero_of_tendsto_zero {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_lim : Tendsto f atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ≥ 0, |f η| ≤ C := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_nhds.mp hf_lim) (Ioo (-1) 1) isOpen_Ioo (by simp))
  let M : ℝ := max 1 (max R 0)
  have hM0 : 0 ≤ M := le_trans (le_max_right R 0) (le_max_right 1 _)
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (⟨0, le_refl 0, hM0⟩ : (Icc 0 M).Nonempty)
    (hf_cont.abs.continuousOn)
  refine ⟨max 1 |f x₀|, by positivity, fun η hη ↦ ?_⟩
  by_cases hle : η ≤ M
  · exact (hx₀ ⟨hη, hle⟩).trans (le_max_right 1 _)
  · push Not at hle
    have hRη : R ≤ η := (le_trans (le_max_left R 0) (le_max_right 1 _)).trans hle.le
    have hmem := hR η hRη
    exact (abs_lt.mpr ⟨hmem.1, hmem.2⟩).le.trans (le_max_left 1 _)

/-- Global bound on `|g'(η)|` for `η ≥ 0`. -/
theorem exists_bound_deriv_auxG : ∃ C : ℝ, 0 ≤ C ∧ ∀ η ≥ 0, |deriv auxG η| ≤ C :=
  exists_bound_Ici_zero_of_tendsto_zero
    (contDiff_auxG.continuous_deriv (by simp)) tendsto_deriv_auxG_atTop

/-- Global bound on `|G(η)|` for `η ≥ 0`. -/
theorem exists_bound_auxBigG : ∃ C : ℝ, 0 ≤ C ∧ ∀ η ≥ 0, |auxBigG η| ≤ C :=
  exists_bound_Ici_zero_of_tendsto_zero contDiff_auxBigG.continuous tendsto_auxBigG_atTop

/-- Global bound on `|G'(η)|` for `η ≥ 0`. -/
theorem exists_bound_deriv_auxBigG : ∃ C : ℝ, 0 ≤ C ∧ ∀ η ≥ 0, |deriv auxBigG η| ≤ C :=
  exists_bound_Ici_zero_of_tendsto_zero
    (contDiff_auxBigG.continuous_deriv (by simp)) tendsto_deriv_auxBigG_atTop

/-! ### 4. Zero-temperature gap integral and `\Delta < \Delta_0` (Eq. (2.2)) -/

/-- Exact value of `\int_a^b (ξ^2 + Y)^{-1/2} dξ = \mathrm{arsinh}(b / \sqrt{Y}) -
\mathrm{arsinh}(a / \sqrt{Y})` for `Y > 0`. -/
theorem integral_inv_sqrt_sq_add {Y : ℝ} (hY : 0 < Y) (a b : ℝ) :
    ∫ ξ in a..b, 1 / Real.sqrt (ξ ^ 2 + Y) =
      Real.arsinh (b / Real.sqrt Y) - Real.arsinh (a / Real.sqrt Y) := by
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hd : ∀ ξ ∈ uIcc a b,
      HasDerivAt (fun x ↦ Real.arsinh (x / Real.sqrt Y)) (1 / Real.sqrt (ξ ^ 2 + Y)) ξ := by
    intro ξ _
    have hcomp : HasDerivAt (fun x ↦ Real.arsinh (x / Real.sqrt Y))
        ((Real.sqrt (1 + (ξ / Real.sqrt Y) ^ 2))⁻¹ * (1 / Real.sqrt Y)) ξ := by
      simpa [smul_eq_mul, div_eq_mul_inv] using ((hasDerivAt_id ξ).div_const (Real.sqrt Y)).arsinh
    convert hcomp using 1
    have hpos : 0 < 1 + (ξ / Real.sqrt Y) ^ 2 := by positivity
    have hmul_sq :
        Real.sqrt (1 + (ξ / Real.sqrt Y) ^ 2) * Real.sqrt Y = Real.sqrt (ξ ^ 2 + Y) := by
      rw [← Real.sqrt_mul hpos.le Y, add_mul, one_mul, div_pow, Real.sq_sqrt hY.le,
        div_mul_cancel₀ _ hY.ne', add_comm]
    rw [one_div, ← hmul_sq, mul_inv, ← one_div, ← one_div]
  have hcont : ContinuousOn (fun ξ ↦ 1 / Real.sqrt (ξ ^ 2 + Y)) (uIcc a b) := by
    refine Continuous.continuousOn ?_
    refine continuous_const.div ?_ (fun ξ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    exact ((continuous_pow 2).add continuous_const).sqrt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable

theorem deltaZero_pos {ωD hPlanck N₀ U₀ : ℝ}
    (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀) :
    0 < deltaZero ωD hPlanck N₀ U₀ := by
  rw [deltaZero_def]
  exact div_pos (mul_pos (hbar_pos hh) hω) (Real.sinh_pos_iff.mpr (by positivity))

theorem deltaGap_pos {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    0 < deltaGap ε kB ωD hPlanck N₀ U₀ Tc := by
  rw [deltaGap_def]
  have h1 : 0 < hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (1 / (U₀ * N₀)) :=
    sub_pos.mpr hsmall
  have hexp : Real.exp (-(1 / (U₀ * N₀))) < Real.exp (1 / (U₀ * N₀)) := by
    refine Real.exp_lt_exp.mpr ?_
    have hpos : 0 < 1 / (U₀ * N₀) := by positivity
    linarith
  have h2 : 0 < hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (-(1 / (U₀ * N₀))) := by
    have ha : 0 < 2 * kB * Tc * ε := by positivity
    nlinarith
  exact div_pos (Real.sqrt_pos.mpr (mul_pos h1 h2)) (Real.sinh_pos_iff.mpr (by positivity))

/-- Inequality `\Delta < \Delta_0` from Section 2 (line 188). -/
theorem deltaGap_lt_deltaZero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    deltaGap ε kB ωD hPlanck N₀ U₀ Tc < deltaZero ωD hPlanck N₀ U₀ := by
  rw [deltaGap_def, deltaZero_def]
  have hsinh : 0 < Real.sinh (1 / (U₀ * N₀)) := Real.sinh_pos_iff.mpr (by positivity)
  refine div_lt_div_of_pos_right ?_ hsinh
  have hb : 0 < hbar hPlanck * ωD := mul_pos (hbar_pos hh) hω
  have ha : 0 < 2 * kB * Tc * ε := by positivity
  have hp : 0 < Real.exp (1 / (U₀ * N₀)) := Real.exp_pos _
  have hq : 0 < Real.exp (-(1 / (U₀ * N₀))) := Real.exp_pos _
  have hf1 : hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (1 / (U₀ * N₀)) <
      hbar hPlanck * ωD := by linarith [mul_pos ha hp]
  have hf2 : hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (-(1 / (U₀ * N₀))) <
      hbar hPlanck * ωD := by linarith [mul_pos ha hq]
  have hf1_pos : 0 < hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (1 / (U₀ * N₀)) :=
    sub_pos.mpr hsmall
  have hf2_pos : 0 < hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (-(1 / (U₀ * N₀))) := by
    have : Real.exp (-(1 / (U₀ * N₀))) < Real.exp (1 / (U₀ * N₀)) := by
      refine Real.exp_lt_exp.mpr ?_
      have hpos : 0 < 1 / (U₀ * N₀) := by positivity
      linarith
    nlinarith
  calc Real.sqrt
        ((hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (1 / (U₀ * N₀))) *
          (hbar hPlanck * ωD - 2 * kB * Tc * ε * Real.exp (-(1 / (U₀ * N₀)))))
      < Real.sqrt ((hbar hPlanck * ωD) * (hbar hPlanck * ωD)) :=
        Real.sqrt_lt_sqrt (mul_pos hf1_pos hf2_pos).le (mul_lt_mul'' hf1 hf2 hf1_pos.le hf2_pos.le)
    _ = hbar hPlanck * ωD := Real.sqrt_mul_self hb.le

/-- Boundary zero `F(0, \Delta^2) = 0` (Eq. (5.1)). -/
theorem gapF_zero_eq_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    gapF ε kB ωD hPlanck N₀ U₀ Tc 0 (deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2) = 0 := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  set u : ℝ := 1 / (U₀ * N₀)
  set Δ : ℝ := deltaGap ε kB ωD hPlanck N₀ U₀ Tc
  have hΔ : 0 < Δ := deltaGap_pos hε hk hN hU hTc hsmall
  have hu : 0 < u := by positivity
  have hs : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hΔ2 : Δ ^ 2 = (b - a * Real.exp u) * (b - a * Real.exp (-u)) / Real.sinh u ^ 2 := by
    rw [show Δ = Real.sqrt ((b - a * Real.exp u) * (b - a * Real.exp (-u))) / Real.sinh u from
      rfl]
    rw [div_pow, Real.sq_sqrt]
    have h1 : 0 < b - a * Real.exp u := sub_pos.mpr hsmall
    have h2 : 0 < b - a * Real.exp (-u) := by
      have : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
      have ha : 0 < a := by positivity
      nlinarith
    exact (mul_pos h1 h2).le
  have hcosh_eq : Real.cosh u = (Real.exp u + Real.exp (-u)) / 2 := Real.cosh_eq u
  have hsinh_eq : Real.sinh u = (Real.exp u - Real.exp (-u)) / 2 := Real.sinh_eq u
  have hexp_prod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hb_gt_cosh : a * Real.cosh u < b := by
    have h1 : Real.cosh u < Real.exp u := by
      rw [hcosh_eq]
      have : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have ha : 0 < a := by positivity
    have hsm : a * Real.exp u < b := hsmall
    nlinarith
  have hsq_b : Real.sqrt (b ^ 2 + Δ ^ 2) = (b * Real.cosh u - a) / Real.sinh u := by
    have hval : b ^ 2 + Δ ^ 2 = ((b * Real.cosh u - a) / Real.sinh u) ^ 2 := by
      rw [hΔ2, div_pow]
      have hid1 : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
      have hid2 : Real.exp u + Real.exp (-u) = 2 * Real.cosh u := by linarith [hcosh_eq]
      field_simp
      calc (b ^ 2 * Real.sinh u ^ 2 + (b - a * Real.exp u) * (b - a * Real.exp (-u)))
          = b ^ 2 * (Real.sinh u ^ 2 + 1) - a * b * (Real.exp u + Real.exp (-u)) +
              a ^ 2 * (Real.exp u * Real.exp (-u)) := by ring
        _ = b ^ 2 * Real.cosh u ^ 2 - 2 * a * b * Real.cosh u + a ^ 2 := by
            rw [← hid1, hid2, hexp_prod]; ring
        _ = (b * Real.cosh u - a) ^ 2 := by ring
    rw [hval, Real.sqrt_sq]
    refine div_nonneg ?_ hs.le
    have hc : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have ha : 0 ≤ a := by positivity
    have hb_pos : 0 < b := mul_pos (hbar_pos hh) hω
    nlinarith [hb_gt_cosh]
  have hsq_a : Real.sqrt (a ^ 2 + Δ ^ 2) = (b - a * Real.cosh u) / Real.sinh u := by
    have hval : a ^ 2 + Δ ^ 2 = ((b - a * Real.cosh u) / Real.sinh u) ^ 2 := by
      rw [hΔ2, div_pow]
      have hid1 : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
      have hid2 : Real.exp u + Real.exp (-u) = 2 * Real.cosh u := by linarith [hcosh_eq]
      field_simp
      calc (a ^ 2 * Real.sinh u ^ 2 + (b - a * Real.exp u) * (b - a * Real.exp (-u)))
          = a ^ 2 * (Real.sinh u ^ 2 + Real.exp u * Real.exp (-u)) -
              a * b * (Real.exp u + Real.exp (-u)) + b ^ 2 := by ring
        _ = a ^ 2 * Real.cosh u ^ 2 - 2 * a * b * Real.cosh u + b ^ 2 := by
            rw [hexp_prod, ← hid1, hid2]; ring
        _ = (b - a * Real.cosh u) ^ 2 := by ring
    rw [hval, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hb_gt_cosh.le) hs.le)]
  have hnum_b :
      b + Real.sqrt (b ^ 2 + Δ ^ 2) = Real.exp u * (b - a * Real.exp (-u)) / Real.sinh u := by
    rw [hsq_b]
    have hcs : Real.sinh u + Real.cosh u = Real.exp u := by rw [hsinh_eq, hcosh_eq]; ring
    field_simp
    calc b * Real.sinh u + (b * Real.cosh u - a)
        = b * (Real.sinh u + Real.cosh u) - a := by ring
      _ = b * Real.exp u - a * (Real.exp u * Real.exp (-u)) := by rw [hcs, hexp_prod]; ring
      _ = Real.exp u * (b - a * Real.exp (-u)) := by ring
  have hden_a : a + Real.sqrt (a ^ 2 + Δ ^ 2) = (b - a * Real.exp (-u)) / Real.sinh u := by
    rw [hsq_a]
    have hcs : Real.sinh u - Real.cosh u = -Real.exp (-u) := by rw [hsinh_eq, hcosh_eq]; ring
    field_simp
    calc a * Real.sinh u + (b - a * Real.cosh u)
        = b + a * (Real.sinh u - Real.cosh u) := by ring
      _ = b - a * Real.exp (-u) := by rw [hcs]; ring
  rw [gapF_def]
  have hint_eq : ∫ ξ in a..b, bcsIntegrand kB 0 (Δ ^ 2) ξ =
      ∫ ξ in a..b, 1 / Real.sqrt (ξ ^ 2 + Δ ^ 2) := by
    refine intervalIntegral.integral_congr fun ξ _ ↦ bcsIntegrand_zero kB (Δ ^ 2) ξ
  rw [hint_eq, integral_inv_sqrt_sq_add (sq_pos_of_pos hΔ) a b]
  have hars_b : Real.arsinh (b / Real.sqrt (Δ ^ 2)) =
      Real.log ((b + Real.sqrt (b ^ 2 + Δ ^ 2)) / Δ) := by
    rw [Real.arsinh, Real.sqrt_sq hΔ.le]
    congr 1
    have harg : 1 + (b / Δ) ^ 2 = (b ^ 2 + Δ ^ 2) / Δ ^ 2 := by field_simp; ring
    have hsq : Real.sqrt (1 + (b / Δ) ^ 2) = Real.sqrt (b ^ 2 + Δ ^ 2) / Δ := by
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq hΔ.le]
    rw [hsq, add_div]
  have hars_a : Real.arsinh (a / Real.sqrt (Δ ^ 2)) =
      Real.log ((a + Real.sqrt (a ^ 2 + Δ ^ 2)) / Δ) := by
    rw [Real.arsinh, Real.sqrt_sq hΔ.le]
    congr 1
    have harg : 1 + (a / Δ) ^ 2 = (a ^ 2 + Δ ^ 2) / Δ ^ 2 := by field_simp; ring
    have hsq : Real.sqrt (1 + (a / Δ) ^ 2) = Real.sqrt (a ^ 2 + Δ ^ 2) / Δ := by
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq hΔ.le]
    rw [hsq, add_div]
  rw [hars_b, hars_a]
  have hba_pos : 0 < b - a * Real.exp (-u) := by
    have : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
    have ha : 0 < a := by positivity
    nlinarith [hsmall]
  have hpos1 : 0 < (b + Real.sqrt (b ^ 2 + Δ ^ 2)) / Δ :=
    div_pos (add_pos (mul_pos (hbar_pos hh) hω) (Real.sqrt_pos.mpr (by positivity))) hΔ
  have hpos2 : 0 < (a + Real.sqrt (a ^ 2 + Δ ^ 2)) / Δ :=
    div_pos (add_pos_of_nonneg_of_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))) hΔ
  rw [← Real.log_div hpos1.ne' hpos2.ne']
  have hquot : ((b + Real.sqrt (b ^ 2 + Δ ^ 2)) / Δ) / ((a + Real.sqrt (a ^ 2 + Δ ^ 2)) / Δ) =
      Real.exp u := by
    rw [div_div_div_cancel_right₀ hΔ.ne', hnum_b, hden_a]
    field_simp [hs.ne', hba_pos.ne']
  rw [hquot, Real.log_exp]
  exact sub_self u

end Papers.arxiv_0808_3438
