/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_0808_3438.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Regularity of `V(T)` and the Normal-State Potential `\Omega_N(T)`

This module formalizes Remark 1.3, Lemma 6.1, and Lemma 6.2 of Shuji Watanabe's
paper *A mathematical proof that the transition to a superconducting state is a second-order
phase transition* (`arXiv:0808.3438v1`, `main.tex`).

## Main declarations

* `Papers.«arxiv-0808.3438».integrableOn_dos_mul_pow_exp_neg`: exponential-decay integrability of
  `\xi^k |N(\xi)| e^{-c\xi}` on `[a, \infty)` under `N(\xi) = O(\sqrt{\xi})`.
* `Papers.«arxiv-0808.3438».potentialV_integrable`: Remark 1.3, establishing that
  `\int_{\hbar\omega_D}^{\infty} N(\xi)\ln(1 + e^{-\xi/(k_B T)})\,d\xi` is well defined for `T > 0`.
* `Papers.«arxiv-0808.3438».hasDerivAt_potentialV`,
  `Papers.«arxiv-0808.3438».deriv_potentialV`,
  `Papers.«arxiv-0808.3438».deriv_potentialV_abs`,
  `Papers.«arxiv-0808.3438».hasDerivAt_deriv_potentialV`,
  `Papers.«arxiv-0808.3438».iteratedDeriv_two_potentialV`,
  `Papers.«arxiv-0808.3438».continuousOn_deriv2_potentialV`,
  `Papers.«arxiv-0808.3438».contDiffOn_two_potentialV`: Lemma 6.1, proving `V \in C^2(0, \infty)`
  together with the exact formulas for `V'(T)` and `V''(T)`.
* `Papers.«arxiv-0808.3438».hasDerivAt_normalPotential`,
  `Papers.«arxiv-0808.3438».deriv_normalPotential`,
  `Papers.«arxiv-0808.3438».hasDerivAt_deriv_normalPotential`,
  `Papers.«arxiv-0808.3438».iteratedDeriv_two_normalPotential`,
  `Papers.«arxiv-0808.3438».continuousOn_deriv2_normalPotential`,
  `Papers.«arxiv-0808.3438».contDiffOn_two_normalPotential`: Lemma 6.2, proving
  `\Omega_N \in C^2(0, \infty)` together with the exact formulas for `\Omega_N'(T)` and
  `\Omega_N''(T)`.

## Source correspondence

* `main.tex` §1 (Eq. (1.2), Eq. (1.4), Remark 1.3) and §6 (Lemma 6.1,
  Lemma 6.2).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_0808_3438

/-! ### 1. Elementary Fermi-kernel identities, bounds, continuity, and derivatives -/

private lemma log_one_add_exp_nonneg (u : ℝ) : 0 ≤ Real.log (1 + Real.exp u) :=
  Real.log_nonneg (by linarith [Real.exp_pos u])

private lemma log_one_add_exp_le_exp (u : ℝ) : Real.log (1 + Real.exp u) ≤ Real.exp u := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp u by positivity)
  linarith

private lemma exp_div_one_add_exp_eq (u : ℝ) :
    Real.exp u / (1 + Real.exp u) = 1 / (1 + Real.exp (-u)) := by
  have h1 : 0 < 1 + Real.exp u := by positivity
  have h2 : 0 < 1 + Real.exp (-u) := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne', Real.exp_neg]
  field_simp [(Real.exp_pos u).ne']; ring

private lemma exp_div_one_add_exp_sq_neg (u : ℝ) :
    Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 = Real.exp u / (1 + Real.exp u) ^ 2 := by
  have h1 : 0 < 1 + Real.exp (-u) := by positivity
  have h2 : 0 < 1 + Real.exp u := by positivity
  rw [div_eq_div_iff (pow_ne_zero 2 h1.ne') (pow_ne_zero 2 h2.ne'), Real.exp_neg]
  field_simp [(Real.exp_pos u).ne']; ring

private lemma exp_div_one_add_exp_sq_abs (u : ℝ) :
    Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 = Real.exp |u| / (1 + Real.exp |u|) ^ 2 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, exp_div_one_add_exp_sq_neg]
  · rw [abs_of_nonpos hu]

private lemma one_div_one_add_exp_le_one (u : ℝ) : 1 / (1 + Real.exp u) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [Real.exp_pos u]

private lemma one_div_one_add_exp_le_exp_neg (u : ℝ) :
    1 / (1 + Real.exp u) ≤ Real.exp (-u) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos u) (by linarith)

private lemma exp_div_one_add_exp_sq_le_one (u : ℝ) :
    Real.exp u / (1 + Real.exp u) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith [Real.exp_pos u]

private lemma exp_div_one_add_exp_sq_le_exp_neg (u : ℝ) :
    Real.exp u / (1 + Real.exp u) ^ 2 ≤ Real.exp (-u) := by
  have he : 0 < Real.exp u := Real.exp_pos u
  calc Real.exp u / (1 + Real.exp u) ^ 2
      ≤ Real.exp u / Real.exp u ^ 2 :=
        div_le_div_of_nonneg_left he.le (sq_pos_of_pos he) (by nlinarith)
    _ = Real.exp (-u) := by
      rw [Real.exp_neg, sq, div_mul_eq_div_div, div_self he.ne', one_div]

private lemma continuous_log_one_add_exp_comp {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun ξ ↦ Real.log (1 + Real.exp (f ξ))) :=
  Continuous.log (continuous_const.add (Real.continuous_exp.comp hf))
    fun ξ ↦ (show 0 < 1 + Real.exp (f ξ) by positivity).ne'

private lemma continuous_div_one_add_exp_comp {g f : ℝ → ℝ}
    (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun ξ ↦ g ξ / (1 + Real.exp (f ξ))) :=
  hg.div (continuous_const.add (Real.continuous_exp.comp hf))
    fun ξ ↦ (show 0 < 1 + Real.exp (f ξ) by positivity).ne'

private lemma continuous_exp_div_one_add_exp_sq_comp {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun ξ ↦ Real.exp (f ξ) / (1 + Real.exp (f ξ)) ^ 2) :=
  (Real.continuous_exp.comp hf).div ((continuous_const.add (Real.continuous_exp.comp hf)).pow 2)
    fun ξ ↦ (show 0 < (1 + Real.exp (f ξ)) ^ 2 by positivity).ne'

private lemma abs_le_max_abs_of_mem_uIcc {a b ξ : ℝ} (hξ : ξ ∈ uIcc a b) :
    |ξ| ≤ max |a| |b| := by
  rcases mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  · exact abs_le.mpr ⟨by linarith [neg_abs_le b, le_max_right |a| |b|],
      by linarith [le_abs_self a, le_max_left |a| |b|]⟩

private lemma aestronglyMeasurable_uIoc_of_intervalIntegrable {a b : ℝ} {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) :
    AEStronglyMeasurable w (volume.restrict (Ι a b)) := by
  rcases le_total a b with h | h
  · rw [uIoc_of_le h]; exact hw.1.aestronglyMeasurable
  · rw [uIoc_of_ge h]; exact hw.2.aestronglyMeasurable

private lemma exp_neg_div_le_exp_neg_half {kB T t ξ : ℝ}
    (hk : 0 < kB) (ht0 : 0 < t) (ht2 : t ≤ 2 * T) (hξ : 0 ≤ ξ) :
    Real.exp (-(ξ / (kB * t))) ≤ Real.exp (-(1 / (2 * kB * T) * ξ)) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have hdiv : 1 / (2 * kB * T) * ξ = ξ / (kB * (2 * T)) := by ring
  rw [hdiv]; gcongr

private lemma hasDerivAt_log_one_add_exp_div (α : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t ↦ Real.log (1 + Real.exp (α / t)))
      (-(α / T ^ 2) / (1 + Real.exp (-(α / T)))) T := by
  have hdiv : HasDerivAt (fun t ↦ α / t) (-(α / T ^ 2)) T := by
    convert (hasDerivAt_inv hT.ne').const_mul α using 1 <;> [ext t; skip] <;> ring
  refine (((hdiv.exp).const_add 1).log (by positivity)).congr_deriv ?_
  calc Real.exp (α / T) * -(α / T ^ 2) / (1 + Real.exp (α / T))
      = -(α / T ^ 2) * (Real.exp (α / T) / (1 + Real.exp (α / T))) := by ring
    _ = -(α / T ^ 2) * (1 / (1 + Real.exp (-(α / T)))) := by rw [exp_div_one_add_exp_eq]
    _ = -(α / T ^ 2) / (1 + Real.exp (-(α / T))) := by ring

private lemma hasDerivAt_inv_one_add_exp_neg_div (α : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t ↦ 1 / (1 + Real.exp (-(α / t))))
      (-(α / T ^ 2) * (Real.exp (-(α / T)) / (1 + Real.exp (-(α / T))) ^ 2)) T := by
  have hdiv : HasDerivAt (fun t ↦ -(α / t)) (α / T ^ 2) T := by
    convert ((hasDerivAt_inv hT.ne').const_mul α).neg using 1
    · ext t; simp [Pi.neg_apply]; ring
    · ring
  have hinv : HasDerivAt (fun t ↦ 1 / (1 + Real.exp (-(α / t))))
      (-(Real.exp (-(α / T)) * (α / T ^ 2)) / (1 + Real.exp (-(α / T))) ^ 2) T := by
    simpa [one_div] using ((hdiv.exp).const_add 1).fun_inv (by positivity)
  exact hinv.congr_deriv (by ring)

private lemma contDiffOn_two_Ioi_of_hasDerivAt {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ T ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' T) T)
    (h2 : ∀ T ∈ Ioi (0 : ℝ), HasDerivAt φ' (φ'' T) T)
    (hcont : ContinuousOn φ'' (Ioi 0)) :
    ContDiffOn ℝ 2 φ (Ioi 0) := by
  have hcd1 : ContDiffOn ℝ 1 φ' (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun T hT ↦ (h2 T hT).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hcont.congr fun T hT ↦ (h2 T hT).deriv)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun T hT ↦ (h1 T hT).differentiableAt.differentiableWithinAt, by simp,
    hcd1.congr fun T hT ↦ (h1 T hT).deriv⟩

/-! ### 2. Exponential-decay integrability for the density of states (Remark 1.3) -/

/-- Under local integrability on `[a, \infty)` and `N(\xi) = O(\sqrt{\xi})` as `\xi \to \infty`,
`\xi^k |N(\xi)| e^{-c\xi}` is integrable on `[a, \infty)` for every `a > 0`, `c > 0`,
`k : \mathbb{N}`. -/
theorem integrableOn_dos_mul_pow_exp_neg {a c : ℝ} {N : ℝ → ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hloc : LocallyIntegrableOn N (Ici a) volume)
    (hO : N =O[atTop] Real.sqrt) (k : ℕ) :
    IntegrableOn (fun ξ ↦ ξ ^ k * |N ξ| * Real.exp (-(c * ξ))) (Ici a) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hC
  let R : ℝ := max a (max R₀ 1)
  have haR : a ≤ R := le_max_left a _
  have hR₀R : R₀ ≤ R := le_trans (le_max_left R₀ 1) (le_max_right a _)
  have h1R : 1 ≤ R := le_trans (le_max_right R₀ 1) (le_max_right a _)
  have hmeas_f : AEStronglyMeasurable
      (fun ξ ↦ ξ ^ k * |N ξ| * Real.exp (-(c * ξ))) (volume.restrict (Ici a)) :=
    (((continuous_pow k).aestronglyMeasurable.mul hloc.aestronglyMeasurable.norm).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
  have hIcc : IntegrableOn (fun ξ ↦ ξ ^ k * |N ξ| * Real.exp (-(c * ξ))) (Icc a R) := by
    have hN_Icc : IntegrableOn N (Icc a R) :=
      (hloc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
    have hcont : ContinuousOn (fun ξ : ℝ ↦ ξ ^ k * Real.exp (-(c * ξ))) (Icc a R) :=
      ((continuous_pow k).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn
    obtain ⟨ξ₀, _, hξ₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr haR⟩ hcont
    let M : ℝ := max (ξ₀ ^ k * Real.exp (-(c * ξ₀))) 0
    refine (hN_Icc.norm.const_mul M).mono' (hmeas_f.mono_set Icc_subset_Ici_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    have hξ0 : 0 ≤ ξ := le_trans ha.le hξ.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
    calc ξ ^ k * |N ξ| * Real.exp (-(c * ξ))
        = (ξ ^ k * Real.exp (-(c * ξ))) * |N ξ| := by ring
      _ ≤ M * |N ξ| :=
        mul_le_mul_of_nonneg_right ((hξ₀ hξ).trans (le_max_left _ 0)) (abs_nonneg _)
  have hIoi : IntegrableOn (fun ξ ↦ ξ ^ k * |N ξ| * Real.exp (-(c * ξ))) (Ioi R) := by
    have hdom : IntegrableOn
        (fun ξ : ℝ ↦ max C 0 * (ξ ^ (k + 1) * Real.exp (-(c * ξ)))) (Ioi R) :=
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k + 1) hc).mono_set
        (Ioi_subset_Ioi (by linarith))).const_mul (max C 0)
    refine hdom.mono' (hmeas_f.mono_set (Ioi_subset_Ici haR)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ1 : 1 ≤ ξ := le_trans h1R hξ.le
    have hξ0 : 0 ≤ ξ := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hNle : |N ξ| ≤ max C 0 * ξ := by
      have h1 := hR₀ ξ (hR₀R.trans hξ.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ξ)] at h1
      have hsqrt_le : Real.sqrt ξ ≤ ξ :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self hξ0)
      calc |N ξ| ≤ C * Real.sqrt ξ := h1
        _ ≤ max C 0 * Real.sqrt ξ :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
        _ ≤ max C 0 * ξ := mul_le_mul_of_nonneg_left hsqrt_le (le_max_right C 0)
    calc ξ ^ k * |N ξ| * Real.exp (-(c * ξ))
        ≤ ξ ^ k * (max C 0 * ξ) * Real.exp (-(c * ξ)) := by gcongr
      _ = max C 0 * (ξ ^ (k + 1) * Real.exp (-(c * ξ))) := by rw [pow_succ]; ring
  rw [← Icc_union_Ioi_eq_Ici haR]
  exact hIcc.union hIoi

/-- Remark 1.3: since `N(\xi) = O(\sqrt{\xi})` as `\xi \to \infty`, the improper integral
`\int_{\hbar\omega_D}^{\infty} N(\xi) \ln(1 + e^{-\xi/(k_B T)})\,d\xi` is well defined for
every `T > 0`. -/
theorem potentialV_integrable {kB ωD hPlanck μ T : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    IntegrableOn
      (fun ξ ↦ N ξ * Real.log (1 + Real.exp (-ξ / (kB * T))))
      (Ici (hbar hPlanck * ωD)) := by
  have ha : 0 < hbar hPlanck * ωD := mul_pos (hbar_pos hh) hω
  have hdom := integrableOn_dos_mul_pow_exp_neg ha (show 0 < 1 / (kB * T) by positivity)
    hN.2.2.2.1 hN.2.2.2.2 0
  have hmeas := continuous_log_one_add_exp_comp (continuous_neg.div_const (kB * T))
  refine hdom.mono' (hN.2.2.2.1.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (log_one_add_exp_nonneg _), pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_left
    ((log_one_add_exp_le_exp _).trans_eq (by congr 1; ring)) (abs_nonneg _)

/-! ### 3. Parametric differentiation for finite-interval Fermi integrals -/

private lemma hasDerivAt_intervalIntegral_log {a b kB σ T : ℝ} {w : ℝ → ℝ}
    (hk : 0 < kB) (hT : 0 < T) (hw : IntervalIntegrable w volume a b) :
    HasDerivAt
      (fun t ↦ ∫ ξ in a..b, w ξ * Real.log (1 + Real.exp (σ * ξ / (kB * t))))
      (-(σ / (kB * T ^ 2)) *
        ∫ ξ in a..b, w ξ * (ξ / (1 + Real.exp (-(σ * ξ / (kB * T)))))) T := by
  set s : Set ℝ := Ioo (T / 2) (2 * T)
  have hs : s ∈ 𝓝 T := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hT, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ w ξ * Real.log (1 + Real.exp (σ * ξ / (kB * t)))
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    w ξ * (-(σ * ξ / (kB * t ^ 2)) / (1 + Real.exp (-(σ * ξ / (kB * t)))))
  have hw_m := aestronglyMeasurable_uIoc_of_intervalIntegrable hw
  have hΦ_meas : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (Φ t) (volume.restrict (Ι a b)) := by
    filter_upwards [hs] with t _
    exact hw_m.mul (continuous_log_one_add_exp_comp
      ((continuous_const.mul continuous_id).div_const (kB * t))).aestronglyMeasurable
  have hΦ_int : IntervalIntegrable (Φ T) volume a b :=
    hw.mul_continuousOn (continuous_log_one_add_exp_comp
      ((continuous_const.mul continuous_id).div_const (kB * T))).continuousOn
  have hΦ'_meas : AEStronglyMeasurable (Φ' T) (volume.restrict (Ι a b)) :=
    hw_m.mul (continuous_div_one_add_exp_comp
      (((continuous_const.mul continuous_id).div_const (kB * T ^ 2)).neg)
      (((continuous_const.mul continuous_id).div_const (kB * T)).neg)).aestronglyMeasurable
  let R : ℝ := max |a| |b|
  let M : ℝ := |σ| * R / (kB * (T / 2) ^ 2)
  have h_bound : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ t ∈ s, ‖Φ' t ξ‖ ≤ M * |w ξ| := by
    filter_upwards with ξ hξ t ht
    have hξ_le : |ξ| ≤ R := abs_le_max_abs_of_mem_uIcc (uIoc_subset_uIcc hξ)
    have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
    dsimp [Φ']
    rw [abs_mul, abs_div, abs_neg, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < kB * t ^ 2),
      abs_of_pos (by positivity : 0 < 1 + Real.exp (-(σ * ξ / (kB * t))))]
    have hfrac : |σ| * |ξ| / (kB * t ^ 2) / (1 + Real.exp (-(σ * ξ / (kB * t)))) ≤ M := by
      calc |σ| * |ξ| / (kB * t ^ 2) / (1 + Real.exp (-(σ * ξ / (kB * t))))
          = (|σ| * |ξ| / (kB * t ^ 2)) * (1 / (1 + Real.exp (-(σ * ξ / (kB * t))))) := by ring
        _ ≤ (|σ| * |ξ| / (kB * t ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (one_div_one_add_exp_le_one _) (by positivity)
        _ = |σ| * |ξ| / (kB * t ^ 2) := mul_one _
        _ ≤ |σ| * R / (kB * (T / 2) ^ 2) := by gcongr; exact ht.1.le
    calc |w ξ| * (|σ| * |ξ| / (kB * t ^ 2) / (1 + Real.exp (-(σ * ξ / (kB * t)))))
        ≤ |w ξ| * M := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ = M * |w ξ| := mul_comm _ _
  have hdiff : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ t ∈ s, HasDerivAt (fun τ ↦ Φ τ ξ) (Φ' t ξ) t := by
    filter_upwards with ξ _ t ht
    have hd := (hasDerivAt_log_one_add_exp_div (σ * ξ / kB) (lt_trans (half_pos hT) ht.1)).const_mul
      (w ξ)
    convert hd using 1
    · ext τ; dsimp [Φ]; rw [div_div]
    · dsimp [Φ']; rw [div_div, div_div]
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) hs hΦ_meas hΦ_int hΦ'_meas h_bound (hw.abs.const_mul M) hdiff
  convert hmain.2 using 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp [Φ']; ring

private lemma hasDerivAt_intervalIntegral_fermi {a b kB σ T : ℝ} {w : ℝ → ℝ}
    (hk : 0 < kB) (hT : 0 < T) (hw : IntervalIntegrable w volume a b) :
    HasDerivAt
      (fun t ↦ ∫ ξ in a..b, w ξ * (ξ / (1 + Real.exp (-(σ * ξ / (kB * t))))))
      (-(σ / (kB * T ^ 2)) *
        ∫ ξ in a..b, w ξ * (ξ ^ 2 *
          (Real.exp (-(σ * ξ / (kB * T))) / (1 + Real.exp (-(σ * ξ / (kB * T)))) ^ 2))) T := by
  set s : Set ℝ := Ioo (T / 2) (2 * T)
  have hs : s ∈ 𝓝 T := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hT, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ w ξ * (ξ / (1 + Real.exp (-(σ * ξ / (kB * t)))))
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    w ξ * (-(σ / (kB * t ^ 2)) * (ξ ^ 2 *
      (Real.exp (-(σ * ξ / (kB * t))) / (1 + Real.exp (-(σ * ξ / (kB * t)))) ^ 2)))
  have hw_m := aestronglyMeasurable_uIoc_of_intervalIntegrable hw
  have hΦ_meas : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (Φ t) (volume.restrict (Ι a b)) := by
    filter_upwards [hs] with t _
    exact hw_m.mul (continuous_div_one_add_exp_comp continuous_id
      (((continuous_const.mul continuous_id).div_const (kB * t)).neg)).aestronglyMeasurable
  have hΦ_int : IntervalIntegrable (Φ T) volume a b :=
    hw.mul_continuousOn (continuous_div_one_add_exp_comp continuous_id
      (((continuous_const.mul continuous_id).div_const (kB * T)).neg)).continuousOn
  have hΦ'_meas : AEStronglyMeasurable (Φ' T) (volume.restrict (Ι a b)) :=
    hw_m.mul (continuous_const.mul ((continuous_pow 2).mul
      (continuous_exp_div_one_add_exp_sq_comp
        (((continuous_const.mul continuous_id).div_const (kB * T)).neg)))).aestronglyMeasurable
  let R : ℝ := max |a| |b|
  let M : ℝ := |σ| * R ^ 2 / (kB * (T / 2) ^ 2)
  have h_bound : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ t ∈ s, ‖Φ' t ξ‖ ≤ M * |w ξ| := by
    filter_upwards with ξ hξ t ht
    have hξ2 : ξ ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_max_abs_of_mem_uIcc (uIoc_subset_uIcc hξ)) 2
    have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
    dsimp [Φ']
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < kB * t ^ 2),
      abs_mul, abs_of_nonneg (sq_nonneg ξ),
      abs_of_pos (by positivity : 0 < Real.exp (-(σ * ξ / (kB * t))) /
        (1 + Real.exp (-(σ * ξ / (kB * t)))) ^ 2)]
    have hfrac : |σ| / (kB * t ^ 2) * (ξ ^ 2 *
        (Real.exp (-(σ * ξ / (kB * t))) / (1 + Real.exp (-(σ * ξ / (kB * t)))) ^ 2)) ≤ M := by
      calc |σ| / (kB * t ^ 2) * (ξ ^ 2 *
            (Real.exp (-(σ * ξ / (kB * t))) / (1 + Real.exp (-(σ * ξ / (kB * t)))) ^ 2))
          ≤ |σ| / (kB * t ^ 2) * (ξ ^ 2 * 1) := by gcongr; exact exp_div_one_add_exp_sq_le_one _
        _ = |σ| * ξ ^ 2 / (kB * t ^ 2) := by ring
        _ ≤ |σ| * R ^ 2 / (kB * (T / 2) ^ 2) := by gcongr; exact ht.1.le
    calc |w ξ| * (|σ| / (kB * t ^ 2) * (ξ ^ 2 *
          (Real.exp (-(σ * ξ / (kB * t))) / (1 + Real.exp (-(σ * ξ / (kB * t)))) ^ 2)))
        ≤ |w ξ| * M := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ = M * |w ξ| := mul_comm _ _
  have hdiff : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ t ∈ s, HasDerivAt (fun τ ↦ Φ τ ξ) (Φ' t ξ) t := by
    filter_upwards with ξ _ t ht
    have hd := ((hasDerivAt_inv_one_add_exp_neg_div (σ * ξ / kB)
      (lt_trans (half_pos hT) ht.1)).const_mul ξ).const_mul (w ξ)
    convert hd using 1
    · ext τ; dsimp [Φ]; rw [mul_one_div, div_div]
    · dsimp [Φ']; rw [div_div, div_div]; ring
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) hs hΦ_meas hΦ_int hΦ'_meas h_bound (hw.abs.const_mul M) hdiff
  convert hmain.2 using 1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp [Φ']; ring

private lemma continuousOn_intervalIntegral_fermiDeriv {a b kB σ : ℝ} {w : ℝ → ℝ}
    (hk : 0 < kB) (hw : IntervalIntegrable w volume a b) :
    ContinuousOn
      (fun t ↦ ∫ ξ in a..b, w ξ * (ξ ^ 2 *
        (Real.exp (-(σ * ξ / (kB * t))) / (1 + Real.exp (-(σ * ξ / (kB * t)))) ^ 2)))
      (Ioi 0) := by
  intro T hT
  have hTpos : 0 < T := hT
  refine ContinuousAt.continuousWithinAt ?_
  change Tendsto _ (𝓝 T) (𝓝 _)
  let R : ℝ := max |a| |b|
  have hw_m := aestronglyMeasurable_uIoc_of_intervalIntegrable hw
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (bound := fun ξ ↦ R ^ 2 * |w ξ|) ?_ ?_ (hw.abs.const_mul (R ^ 2)) ?_
  · filter_upwards [IsOpen.mem_nhds isOpen_Ioi hTpos] with t _
    exact hw_m.mul ((continuous_pow 2).mul (continuous_exp_div_one_add_exp_sq_comp
      (((continuous_const.mul continuous_id).div_const (kB * t)).neg))).aestronglyMeasurable
  · filter_upwards [IsOpen.mem_nhds isOpen_Ioi hTpos] with t _
    filter_upwards with ξ hξ
    have hξ2 : ξ ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_max_abs_of_mem_uIcc (uIoc_subset_uIcc hξ)) 2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ξ),
      abs_of_pos (by positivity : 0 < Real.exp (-(σ * ξ / (kB * t))) /
        (1 + Real.exp (-(σ * ξ / (kB * t)))) ^ 2)]
    calc |w ξ| * (ξ ^ 2 * (Real.exp (-(σ * ξ / (kB * t))) /
          (1 + Real.exp (-(σ * ξ / (kB * t)))) ^ 2))
        ≤ |w ξ| * (ξ ^ 2 * 1) := by gcongr; exact exp_div_one_add_exp_sq_le_one _
      _ ≤ |w ξ| * R ^ 2 := by rw [mul_one]; gcongr
      _ = R ^ 2 * |w ξ| := mul_comm _ _
  · filter_upwards with ξ _
    refine ContinuousAt.tendsto (continuousAt_const.mul (continuousAt_const.mul ?_))
    have harg : ContinuousAt (fun t ↦ -(σ * ξ / (kB * t))) T :=
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero hk.ne' hTpos.ne')).neg
    exact (Real.continuous_exp.continuousAt.comp harg).div
      ((continuousAt_const.add (Real.continuous_exp.continuousAt.comp harg)).pow 2)
      (by positivity)

/-! ### 4. Parametric differentiation for the semi-infinite Fermi integral -/

private lemma hasDerivAt_setIntegral_log {a kB T : ℝ} {N : ℝ → ℝ}
    (ha : 0 < a) (hk : 0 < kB) (hT : 0 < T)
    (hloc : LocallyIntegrableOn N (Ici a) volume)
    (hO : N =O[atTop] Real.sqrt) :
    HasDerivAt
      (fun t ↦ ∫ ξ in Ici a, N ξ * Real.log (1 + Real.exp (-ξ / (kB * t))))
      ((1 / (kB * T ^ 2)) *
        ∫ ξ in Ici a, N ξ * (ξ / (1 + Real.exp (ξ / (kB * T))))) T := by
  set s : Set ℝ := Ioo (T / 2) (2 * T)
  have hs : s ∈ 𝓝 T := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hT, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ N ξ * Real.log (1 + Real.exp (-ξ / (kB * t)))
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    N ξ * ((ξ / (kB * t ^ 2)) / (1 + Real.exp (ξ / (kB * t))))
  have hΦ_meas : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (Φ t) (volume.restrict (Ici a)) := by
    filter_upwards [hs] with t _
    exact hloc.aestronglyMeasurable.mul (continuous_log_one_add_exp_comp
      (continuous_neg.div_const (kB * t))).aestronglyMeasurable
  have hΦ_int : Integrable (Φ T) (volume.restrict (Ici a)) := by
    have hdom := integrableOn_dos_mul_pow_exp_neg ha (show 0 < 1 / (kB * T) by positivity) hloc hO 0
    refine hdom.mono' (hloc.aestronglyMeasurable.mul (continuous_log_one_add_exp_comp
      (continuous_neg.div_const (kB * T))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ _
    dsimp [Φ]
    rw [abs_mul, abs_of_nonneg (log_one_add_exp_nonneg _), pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((log_one_add_exp_le_exp _).trans_eq (by congr 1; ring)) (abs_nonneg _)
  have hΦ'_meas : AEStronglyMeasurable (Φ' T) (volume.restrict (Ici a)) :=
    hloc.aestronglyMeasurable.mul
      (continuous_div_one_add_exp_comp (continuous_id.div_const (kB * T ^ 2))
        (continuous_id.div_const (kB * T))).aestronglyMeasurable
  let c : ℝ := 1 / (2 * kB * T)
  let M : ℝ := 1 / (kB * (T / 2) ^ 2)
  have hbound_int : Integrable
      (fun ξ ↦ M * (ξ ^ 1 * |N ξ| * Real.exp (-(c * ξ)))) (volume.restrict (Ici a)) :=
    (integrableOn_dos_mul_pow_exp_neg ha (by positivity) hloc hO 1).const_mul M
  have h_bound : ∀ᵐ ξ ∂(volume.restrict (Ici a)), ∀ t ∈ s,
      ‖Φ' t ξ‖ ≤ M * (ξ ^ 1 * |N ξ| * Real.exp (-(c * ξ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ t ht
    have hξ0 : 0 ≤ ξ := le_trans ha.le hξ
    have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
    dsimp [Φ']
    rw [abs_mul, abs_div, abs_div, abs_of_nonneg hξ0,
      abs_of_pos (by positivity : 0 < kB * t ^ 2),
      abs_of_pos (by positivity : 0 < 1 + Real.exp (ξ / (kB * t))), pow_one]
    have h1 : 1 / (1 + Real.exp (ξ / (kB * t))) ≤ Real.exp (-(c * ξ)) :=
      (one_div_one_add_exp_le_exp_neg _).trans (exp_neg_div_le_exp_neg_half hk ht0 ht.2.le hξ0)
    have h2 : 1 / (kB * t ^ 2) ≤ M := by dsimp [M]; gcongr; exact ht.1.le
    calc |N ξ| * (ξ / (kB * t ^ 2) / (1 + Real.exp (ξ / (kB * t))))
        = (1 / (kB * t ^ 2)) * (ξ * |N ξ| * (1 / (1 + Real.exp (ξ / (kB * t))))) := by ring
      _ ≤ M * (ξ * |N ξ| * Real.exp (-(c * ξ))) := by gcongr
  have hdiff : ∀ᵐ ξ ∂(volume.restrict (Ici a)), ∀ t ∈ s, HasDerivAt (fun τ ↦ Φ τ ξ) (Φ' t ξ) t := by
    filter_upwards with ξ t ht
    have hd := (hasDerivAt_log_one_add_exp_div (-ξ / kB) (lt_trans (half_pos hT) ht.1)).const_mul
      (N ξ)
    convert hd using 1
    · ext τ; dsimp [Φ]; rw [div_div]
    · dsimp [Φ']; rw [show -(-ξ / kB / t) = ξ / (kB * t) by ring]; ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hΦ_meas hΦ_int hΦ'_meas
    h_bound hbound_int hdiff
  convert hmain.2 using 1
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp [Φ']; ring)

private lemma hasDerivAt_setIntegral_fermi {a kB T : ℝ} {N : ℝ → ℝ}
    (ha : 0 < a) (hk : 0 < kB) (hT : 0 < T)
    (hloc : LocallyIntegrableOn N (Ici a) volume)
    (hO : N =O[atTop] Real.sqrt) :
    HasDerivAt
      (fun t ↦ ∫ ξ in Ici a, N ξ * (ξ / (1 + Real.exp (ξ / (kB * t)))))
      ((1 / (kB * T ^ 2)) *
        ∫ ξ in Ici a, N ξ * (ξ ^ 2 *
          (Real.exp (ξ / (kB * T)) / (1 + Real.exp (ξ / (kB * T))) ^ 2))) T := by
  set s : Set ℝ := Ioo (T / 2) (2 * T)
  have hs : s ∈ 𝓝 T := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hT, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ N ξ * (ξ / (1 + Real.exp (ξ / (kB * t))))
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    N ξ * ((1 / (kB * t ^ 2)) * (ξ ^ 2 *
      (Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2)))
  have hΦ_meas : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (Φ t) (volume.restrict (Ici a)) := by
    filter_upwards [hs] with t _
    exact hloc.aestronglyMeasurable.mul (continuous_div_one_add_exp_comp continuous_id
      (continuous_id.div_const (kB * t))).aestronglyMeasurable
  have hΦ_int : Integrable (Φ T) (volume.restrict (Ici a)) := by
    have hdom := integrableOn_dos_mul_pow_exp_neg ha (show 0 < 1 / (kB * T) by positivity) hloc hO 1
    refine hdom.mono' (hloc.aestronglyMeasurable.mul (continuous_div_one_add_exp_comp continuous_id
      (continuous_id.div_const (kB * T))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ
    have hξ0 : 0 ≤ ξ := le_trans ha.le hξ
    dsimp [Φ]
    rw [abs_mul, abs_div, abs_of_nonneg hξ0,
      abs_of_pos (by positivity : 0 < 1 + Real.exp (ξ / (kB * T))), pow_one]
    have hle : 1 / (1 + Real.exp (ξ / (kB * T))) ≤ Real.exp (-(1 / (kB * T) * ξ)) :=
      (one_div_one_add_exp_le_exp_neg _).trans_eq (by congr 1; ring)
    calc |N ξ| * (ξ / (1 + Real.exp (ξ / (kB * T))))
        = ξ * |N ξ| * (1 / (1 + Real.exp (ξ / (kB * T)))) := by ring
      _ ≤ ξ * |N ξ| * Real.exp (-(1 / (kB * T) * ξ)) := by gcongr
  have hΦ'_meas : AEStronglyMeasurable (Φ' T) (volume.restrict (Ici a)) :=
    hloc.aestronglyMeasurable.mul (continuous_const.mul ((continuous_pow 2).mul
      (continuous_exp_div_one_add_exp_sq_comp
        (continuous_id.div_const (kB * T))))).aestronglyMeasurable
  let c : ℝ := 1 / (2 * kB * T)
  let M : ℝ := 1 / (kB * (T / 2) ^ 2)
  have hbound_int : Integrable
      (fun ξ ↦ M * (ξ ^ 2 * |N ξ| * Real.exp (-(c * ξ)))) (volume.restrict (Ici a)) :=
    (integrableOn_dos_mul_pow_exp_neg ha (by positivity) hloc hO 2).const_mul M
  have h_bound : ∀ᵐ ξ ∂(volume.restrict (Ici a)), ∀ t ∈ s,
      ‖Φ' t ξ‖ ≤ M * (ξ ^ 2 * |N ξ| * Real.exp (-(c * ξ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ t ht
    have hξ0 : 0 ≤ ξ := le_trans ha.le hξ
    have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
    dsimp [Φ']
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (kB * t ^ 2)),
      abs_mul, abs_of_nonneg (sq_nonneg ξ),
      abs_of_pos (by positivity : 0 < Real.exp (ξ / (kB * t)) /
        (1 + Real.exp (ξ / (kB * t))) ^ 2)]
    have h1 : Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2 ≤
        Real.exp (-(c * ξ)) :=
      (exp_div_one_add_exp_sq_le_exp_neg _).trans (exp_neg_div_le_exp_neg_half hk ht0 ht.2.le hξ0)
    have h2 : 1 / (kB * t ^ 2) ≤ M := by dsimp [M]; gcongr; exact ht.1.le
    calc |N ξ| * (1 / (kB * t ^ 2) *
          (ξ ^ 2 * (Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2)))
        = (1 / (kB * t ^ 2)) * (ξ ^ 2 * |N ξ| *
          (Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2)) := by ring
      _ ≤ M * (ξ ^ 2 * |N ξ| * Real.exp (-(c * ξ))) := by gcongr
  have hdiff : ∀ᵐ ξ ∂(volume.restrict (Ici a)), ∀ t ∈ s, HasDerivAt (fun τ ↦ Φ τ ξ) (Φ' t ξ) t := by
    filter_upwards with ξ t ht
    have hd := ((hasDerivAt_inv_one_add_exp_neg_div (-ξ / kB)
      (lt_trans (half_pos hT) ht.1)).const_mul ξ).const_mul (N ξ)
    convert hd using 1
    · ext τ; dsimp [Φ]; rw [mul_one_div, show -(-ξ / kB / τ) = ξ / (kB * τ) by ring]
    · dsimp [Φ']; rw [show -(-ξ / kB / t) = ξ / (kB * t) by ring]; ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hΦ_meas hΦ_int hΦ'_meas
    h_bound hbound_int hdiff
  convert hmain.2 using 1
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp [Φ']; ring)

private lemma continuousOn_setIntegral_fermiDeriv {a kB : ℝ} {N : ℝ → ℝ}
    (ha : 0 < a) (hk : 0 < kB)
    (hloc : LocallyIntegrableOn N (Ici a) volume)
    (hO : N =O[atTop] Real.sqrt) :
    ContinuousOn
      (fun t ↦ ∫ ξ in Ici a, N ξ * (ξ ^ 2 *
        (Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2)))
      (Ioi 0) := by
  intro T hT
  have hTpos : 0 < T := hT
  refine ContinuousAt.continuousWithinAt ?_
  change Tendsto _ (𝓝 T) (𝓝 _)
  let c : ℝ := 1 / (2 * kB * T)
  set s : Set ℝ := Ioo (T / 2) (2 * T)
  have hs : s ∈ 𝓝 T := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hTpos, by linarith⟩
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun ξ ↦ ξ ^ 2 * |N ξ| * Real.exp (-(c * ξ))) ?_ ?_
    (integrableOn_dos_mul_pow_exp_neg ha (by positivity) hloc hO 2) ?_
  · filter_upwards [hs] with t _
    exact hloc.aestronglyMeasurable.mul ((continuous_pow 2).mul
      (continuous_exp_div_one_add_exp_sq_comp
        (continuous_id.div_const (kB * t)))).aestronglyMeasurable
  · filter_upwards [hs] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ξ hξ
    have hξ0 : 0 ≤ ξ := le_trans ha.le hξ
    have ht0 : 0 < t := lt_trans (half_pos hTpos) ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ξ),
      abs_of_pos (by positivity : 0 < Real.exp (ξ / (kB * t)) /
        (1 + Real.exp (ξ / (kB * t))) ^ 2)]
    have h1 : Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2 ≤
        Real.exp (-(c * ξ)) :=
      (exp_div_one_add_exp_sq_le_exp_neg _).trans (exp_neg_div_le_exp_neg_half hk ht0 ht.2.le hξ0)
    calc |N ξ| * (ξ ^ 2 * (Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2))
        = ξ ^ 2 * |N ξ| * (Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2) := by ring
      _ ≤ ξ ^ 2 * |N ξ| * Real.exp (-(c * ξ)) := by gcongr
  · filter_upwards with ξ
    refine ContinuousAt.tendsto (continuousAt_const.mul (continuousAt_const.mul ?_))
    have harg : ContinuousAt (fun t ↦ ξ / (kB * t)) T :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero hk.ne' hTpos.ne')
    exact (Real.continuous_exp.continuousAt.comp harg).div
      ((continuousAt_const.add (Real.continuous_exp.continuousAt.comp harg)).pow 2)
      (by positivity)

/-! ### 5. Lemma 6.1: `V(T)` is of class `C^2` on `(0, \infty)` -/

/-- First derivative of `V(T)` for `T > 0` (proof of Lemma 6.1, lines 751–758). -/
theorem hasDerivAt_potentialV {kB ωD hPlanck μ T : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    HasDerivAt (potentialV kB ωD hPlanck μ N)
      (-2 * kB *
          (∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
            N ξ * Real.log (1 + Real.exp (ξ / (kB * T)))) +
        (2 / T) *
          (∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
            N ξ * (ξ / (1 + Real.exp (-ξ / (kB * T))))) -
        2 * kB *
          (∫ ξ in Ici (hbar hPlanck * ωD),
            N ξ * Real.log (1 + Real.exp (-ξ / (kB * T)))) -
        (2 / T) *
          (∫ ξ in Ici (hbar hPlanck * ωD),
            N ξ * (ξ / (1 + Real.exp (ξ / (kB * T)))))) T := by
  have ha : 0 < hbar hPlanck * ωD := mul_pos (hbar_pos hh) hω
  have hI₀ : HasDerivAt
      (fun t ↦ ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
        N ξ * Real.log (1 + Real.exp (ξ / (kB * t))))
      (-(1 / (kB * T ^ 2)) * ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
        N ξ * (ξ / (1 + Real.exp (-ξ / (kB * T))))) T := by
    simpa [one_mul, neg_div] using hasDerivAt_intervalIntegral_log (σ := 1) hk hT hN.2.2.1
  have hJ₀ := hasDerivAt_setIntegral_log ha hk hT hN.2.2.2.1 hN.2.2.2.2
  have hc1 : 2 * kB * T * -(1 / (kB * T ^ 2)) = -(2 / T) := by field_simp [hk.ne', hT.ne']
  have hc2 : 2 * kB * T * (1 / (kB * T ^ 2)) = 2 / T := by field_simp [hk.ne', hT.ne']
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * kB * t) (2 * kB) T := by
    simpa using (hasDerivAt_id T).const_mul (2 * kB)
  have hterm1 := (hlin.fun_mul hI₀).congr_deriv (by rw [← mul_assoc, hc1])
  have hterm2 := (hlin.fun_mul hJ₀).congr_deriv (by rw [← mul_assoc, hc2])
  have hV := ((hasDerivAt_const T (2 * ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)), ξ * N ξ)).sub
    hterm1).sub hterm2
  convert hV using 1
  · ext t; exact (potentialV_def kB ωD hPlanck μ N t).symm
  · ring

/-- Exact formula for `deriv (potentialV kB ωD hPlanck μ N) T` for `T > 0`. -/
theorem deriv_potentialV {kB ωD hPlanck μ T : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    deriv (potentialV kB ωD hPlanck μ N) T =
      -2 * kB *
          (∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
            N ξ * Real.log (1 + Real.exp (ξ / (kB * T)))) +
        (2 / T) *
          (∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
            N ξ * (ξ / (1 + Real.exp (-ξ / (kB * T))))) -
        2 * kB *
          (∫ ξ in Ici (hbar hPlanck * ωD),
            N ξ * Real.log (1 + Real.exp (-ξ / (kB * T)))) -
        (2 / T) *
          (∫ ξ in Ici (hbar hPlanck * ωD),
            N ξ * (ξ / (1 + Real.exp (ξ / (kB * T))))) :=
  (hasDerivAt_potentialV hk hω hh hT hN).deriv

/-- When `\hbar \omega_D \leq \mu`, `V'(T)` takes the symmetric `|\xi|` form of `main.tex`
lines 751–758. -/
theorem deriv_potentialV_abs {kB ωD hPlanck μ T : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T)
    (hμ : hbar hPlanck * ωD ≤ μ) (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    deriv (potentialV kB ωD hPlanck μ N) T =
      -2 * kB *
          ((∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
            N ξ * Real.log (1 + Real.exp (-|ξ| / (kB * T)))) +
           (∫ ξ in Ici (hbar hPlanck * ωD),
            N ξ * Real.log (1 + Real.exp (-|ξ| / (kB * T))))) -
        (2 / T) *
          ((∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
            N ξ * (|ξ| / (1 + Real.exp (|ξ| / (kB * T))))) +
           (∫ ξ in Ici (hbar hPlanck * ωD),
            N ξ * (|ξ| / (1 + Real.exp (|ξ| / (kB * T)))))) := by
  have ha : 0 < hbar hPlanck * ωD := mul_pos (hbar_pos hh) hω
  have hle : -μ ≤ -(hbar hPlanck * ωD) := neg_le_neg hμ
  rw [deriv_potentialV hk hω hh hT hN]
  have h1 : ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
      N ξ * Real.log (1 + Real.exp (ξ / (kB * T))) =
      ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
        N ξ * Real.log (1 + Real.exp (-|ξ| / (kB * T))) :=
    intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le hle] at hξ
      rw [abs_of_nonpos (hξ.2.trans (by linarith)), neg_neg]
  have h2 : ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
      N ξ * (ξ / (1 + Real.exp (-ξ / (kB * T)))) =
      -(∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
        N ξ * (|ξ| / (1 + Real.exp (|ξ| / (kB * T))))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hle] at hξ
    rw [abs_of_nonpos (hξ.2.trans (by linarith))]; ring
  have h3 : ∫ ξ in Ici (hbar hPlanck * ωD),
      N ξ * Real.log (1 + Real.exp (-ξ / (kB * T))) =
      ∫ ξ in Ici (hbar hPlanck * ωD),
        N ξ * Real.log (1 + Real.exp (-|ξ| / (kB * T))) :=
    setIntegral_congr_fun measurableSet_Ici fun ξ hξ ↦ by rw [abs_of_nonneg (ha.le.trans hξ)]
  have h4 : ∫ ξ in Ici (hbar hPlanck * ωD),
      N ξ * (ξ / (1 + Real.exp (ξ / (kB * T)))) =
      ∫ ξ in Ici (hbar hPlanck * ωD),
        N ξ * (|ξ| / (1 + Real.exp (|ξ| / (kB * T)))) :=
    setIntegral_congr_fun measurableSet_Ici fun ξ hξ ↦ by rw [abs_of_nonneg (ha.le.trans hξ)]
  rw [h1, h2, h3, h4]; ring

private lemma fermi_integrand_abs_eq {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (ξ : ℝ) :
    ξ ^ 2 * (Real.exp (-ξ / (kB * T)) / (1 + Real.exp (-ξ / (kB * T))) ^ 2) =
      |ξ| ^ 2 * Real.exp (|ξ| / (kB * T)) / (1 + Real.exp (|ξ| / (kB * T))) ^ 2 := by
  have h1 := exp_div_one_add_exp_sq_abs (ξ / (kB * T))
  rw [abs_div, abs_of_pos (mul_pos hk hT)] at h1
  rw [neg_div, h1, sq_abs, mul_div_assoc]

/-- Second derivative of `V(T)` for `T > 0` (proof of Lemma 6.1, lines 770–774). -/
theorem hasDerivAt_deriv_potentialV {kB ωD hPlanck μ T : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    HasDerivAt (deriv (potentialV kB ωD hPlanck μ N))
      (-(2 / (kB * T ^ 3)) *
        ((∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
          N ξ * (|ξ| ^ 2 * Real.exp (|ξ| / (kB * T)) /
            (1 + Real.exp (|ξ| / (kB * T))) ^ 2)) +
         (∫ ξ in Ici (hbar hPlanck * ωD),
          N ξ * (|ξ| ^ 2 * Real.exp (|ξ| / (kB * T)) /
            (1 + Real.exp (|ξ| / (kB * T))) ^ 2)))) T := by
  have ha : 0 < hbar hPlanck * ωD := mul_pos (hbar_pos hh) hω
  have hcongr : deriv (potentialV kB ωD hPlanck μ N) =ᶠ[𝓝 T] fun t ↦
      -2 * kB * (∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
          N ξ * Real.log (1 + Real.exp (ξ / (kB * t)))) +
        (2 / t) * (∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
          N ξ * (ξ / (1 + Real.exp (-ξ / (kB * t))))) -
        2 * kB * (∫ ξ in Ici (hbar hPlanck * ωD),
          N ξ * Real.log (1 + Real.exp (-ξ / (kB * t)))) -
        (2 / t) * (∫ ξ in Ici (hbar hPlanck * ωD),
          N ξ * (ξ / (1 + Real.exp (ξ / (kB * t))))) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hT] with t ht
    exact deriv_potentialV hk hω hh ht hN
  have hI₀ : HasDerivAt
      (fun t ↦ ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
        N ξ * Real.log (1 + Real.exp (ξ / (kB * t))))
      (-(1 / (kB * T ^ 2)) * ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
        N ξ * (ξ / (1 + Real.exp (-ξ / (kB * T))))) T := by
    simpa [one_mul, neg_div] using hasDerivAt_intervalIntegral_log (σ := 1) hk hT hN.2.2.1
  have hI₁ : HasDerivAt
      (fun t ↦ ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
        N ξ * (ξ / (1 + Real.exp (-ξ / (kB * t)))))
      (-(1 / (kB * T ^ 2)) * ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
        N ξ * (ξ ^ 2 * (Real.exp (-ξ / (kB * T)) / (1 + Real.exp (-ξ / (kB * T))) ^ 2))) T := by
    simpa [one_mul, neg_div] using hasDerivAt_intervalIntegral_fermi (σ := 1) hk hT hN.2.2.1
  have hJ₀ := hasDerivAt_setIntegral_log ha hk hT hN.2.2.2.1 hN.2.2.2.2
  have hJ₁ := hasDerivAt_setIntegral_fermi ha hk hT hN.2.2.2.1 hN.2.2.2.2
  have hd_inv : HasDerivAt (fun t ↦ 2 / t) (-(2 / T ^ 2)) T := by
    convert (hasDerivAt_inv hT.ne').const_mul 2 using 1 <;> [ext t; skip] <;> ring
  have hV' := (((hI₀.const_mul (-2 * kB)).add (hd_inv.fun_mul hI₁)).sub
    (hJ₀.const_mul (2 * kB))).sub (hd_inv.fun_mul hJ₁)
  refine (hV'.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have heqI : ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
      N ξ * (ξ ^ 2 * (Real.exp (-ξ / (kB * T)) / (1 + Real.exp (-ξ / (kB * T))) ^ 2)) =
      ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
        N ξ * (|ξ| ^ 2 * Real.exp (|ξ| / (kB * T)) /
          (1 + Real.exp (|ξ| / (kB * T))) ^ 2) :=
    intervalIntegral.integral_congr fun ξ _ ↦ by rw [fermi_integrand_abs_eq hk hT ξ]
  have heqJ : ∫ ξ in Ici (hbar hPlanck * ωD),
      N ξ * (ξ ^ 2 * (Real.exp (ξ / (kB * T)) / (1 + Real.exp (ξ / (kB * T))) ^ 2)) =
      ∫ ξ in Ici (hbar hPlanck * ωD),
        N ξ * (|ξ| ^ 2 * Real.exp (|ξ| / (kB * T)) /
          (1 + Real.exp (|ξ| / (kB * T))) ^ 2) :=
    setIntegral_congr_fun measurableSet_Ici fun ξ hξ ↦ by
      rw [abs_of_nonneg (ha.le.trans hξ), mul_div_assoc]
  rw [heqI, heqJ]
  have hc1 : -2 * kB * -(1 / (kB * T ^ 2)) = 2 / T ^ 2 := by field_simp [hk.ne', hT.ne']
  have hc2 : 2 * kB * (1 / (kB * T ^ 2)) = 2 / T ^ 2 := by field_simp [hk.ne', hT.ne']
  have hc3 : 2 / T * -(1 / (kB * T ^ 2)) = -(2 / (kB * T ^ 3)) := by field_simp [hk.ne', hT.ne']
  have hc4 : 2 / T * (1 / (kB * T ^ 2)) = 2 / (kB * T ^ 3) := by field_simp [hk.ne', hT.ne']
  rw [← mul_assoc (-2 * kB), hc1, ← mul_assoc (2 / T), hc3, ← mul_assoc (2 * kB), hc2,
    ← mul_assoc (2 / T), hc4]
  ring

/-- Exact formula for `iteratedDeriv 2 (potentialV kB ωD hPlanck μ N) T` for `T > 0`. -/
theorem iteratedDeriv_two_potentialV {kB ωD hPlanck μ T : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    iteratedDeriv 2 (potentialV kB ωD hPlanck μ N) T =
      -(2 / (kB * T ^ 3)) *
        ((∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
          N ξ * (|ξ| ^ 2 * Real.exp (|ξ| / (kB * T)) /
            (1 + Real.exp (|ξ| / (kB * T))) ^ 2)) +
         (∫ ξ in Ici (hbar hPlanck * ωD),
          N ξ * (|ξ| ^ 2 * Real.exp (|ξ| / (kB * T)) /
            (1 + Real.exp (|ξ| / (kB * T))) ^ 2))) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_potentialV hk hω hh hT hN).deriv

/-- Continuity of `V''` on `(0, \infty)` (Lemma 6.1, line 775). -/
theorem continuousOn_deriv2_potentialV {kB ωD hPlanck μ : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    ContinuousOn (iteratedDeriv 2 (potentialV kB ωD hPlanck μ N)) (Ioi 0) := by
  have ha : 0 < hbar hPlanck * ωD := mul_pos (hbar_pos hh) hω
  have hI : ContinuousOn
      (fun t ↦ ∫ ξ in (-μ)..(-(hbar hPlanck * ωD)),
        N ξ * (ξ ^ 2 * (Real.exp (-ξ / (kB * t)) / (1 + Real.exp (-ξ / (kB * t))) ^ 2)))
      (Ioi 0) := by
    simpa [one_mul, neg_div] using
      continuousOn_intervalIntegral_fermiDeriv (σ := 1) hk hN.2.2.1
  have hJ := continuousOn_setIntegral_fermiDeriv ha hk hN.2.2.2.1 hN.2.2.2.2
  have hcoef : ContinuousOn (fun t : ℝ ↦ -(2 / (kB * t ^ 3))) (Ioi 0) :=
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 3))
      fun t ht ↦ mul_ne_zero hk.ne' (pow_ne_zero 3 (mem_Ioi.mp ht).ne')).neg
  refine (hcoef.mul (hI.add hJ)).congr fun T hT ↦ ?_
  have hTpos : 0 < T := hT
  rw [iteratedDeriv_two_potentialV hk hω hh hTpos hN]
  congr 1; congr 1
  · exact intervalIntegral.integral_congr fun ξ _ ↦ by rw [fermi_integrand_abs_eq hk hTpos ξ]
  · exact setIntegral_congr_fun measurableSet_Ici fun ξ hξ ↦ by
      rw [abs_of_nonneg (ha.le.trans hξ), mul_div_assoc]

/-- Lemma 6.1: `V(T)` is of class `C^2` on `(0, \infty)`. -/
theorem contDiffOn_two_potentialV {kB ωD hPlanck μ : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    ContDiffOn ℝ 2 (potentialV kB ωD hPlanck μ N) (Ioi 0) := by
  refine contDiffOn_two_Ioi_of_hasDerivAt
    (φ' := deriv (potentialV kB ωD hPlanck μ N))
    (φ'' := iteratedDeriv 2 (potentialV kB ωD hPlanck μ N)) ?_ ?_
    (continuousOn_deriv2_potentialV hk hω hh hN)
  · intro T hT; have h := hasDerivAt_potentialV hk hω hh hT hN; rwa [h.deriv]
  · intro T hT; have h := hasDerivAt_deriv_potentialV hk hω hh hT hN
    rwa [iteratedDeriv_two_potentialV hk hω hh hT hN]

/-! ### 6. Lemma 6.2: `\Omega_N(T)` is of class `C^2` on `(0, \infty)` -/

/-- First derivative of `\Omega_N(T)` for `T > 0` (proof of Lemma 6.2, lines 788–792). -/
theorem hasDerivAt_normalPotential {ε kB ωD hPlanck μ Tc T : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    HasDerivAt (normalPotential ε kB ωD hPlanck μ N Tc)
      (-4 * N 0 * kB *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            Real.log (1 + Real.exp (-ξ / (kB * T)))) -
        (4 * N 0 / T) *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            ξ / (1 + Real.exp (ξ / (kB * T)))) +
        deriv (potentialV kB ωD hPlanck μ N) T) T := by
  have hI₀ : HasDerivAt
      (fun t ↦ ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        Real.log (1 + Real.exp (-ξ / (kB * t))))
      ((1 / (kB * T ^ 2)) * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        ξ / (1 + Real.exp (ξ / (kB * T)))) T := by
    simpa [neg_div] using hasDerivAt_intervalIntegral_log
      (a := 2 * kB * Tc * ε) (b := hbar hPlanck * ωD)
      (w := fun _ ↦ (1 : ℝ)) (σ := -1) hk hT intervalIntegrable_const
  have hc : 4 * N 0 * kB * T * (1 / (kB * T ^ 2)) = 4 * N 0 / T := by field_simp [hk.ne', hT.ne']
  have hlin : HasDerivAt (fun t : ℝ ↦ 4 * N 0 * kB * t) (4 * N 0 * kB) T := by
    simpa using (hasDerivAt_id T).const_mul (4 * N 0 * kB)
  have hterm := (hlin.fun_mul hI₀).congr_deriv (by rw [← mul_assoc, hc])
  have hV : HasDerivAt (potentialV kB ωD hPlanck μ N)
      (deriv (potentialV kB ωD hPlanck μ N) T) T := by
    have h := hasDerivAt_potentialV hk hω hh hT hN; rwa [h.deriv]
  have hΩ := ((hasDerivAt_const T
    (-2 * N 0 * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), ξ)).sub hterm).add hV
  convert hΩ using 1
  · ext t; exact (normalPotential_def ε kB ωD hPlanck μ N Tc t).symm
  · ring

/-- Exact formula for `deriv (normalPotential ε kB ωD hPlanck μ N Tc) T` for `T > 0`. -/
theorem deriv_normalPotential {ε kB ωD hPlanck μ Tc T : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    deriv (normalPotential ε kB ωD hPlanck μ N Tc) T =
      -4 * N 0 * kB *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            Real.log (1 + Real.exp (-ξ / (kB * T)))) -
        (4 * N 0 / T) *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            ξ / (1 + Real.exp (ξ / (kB * T)))) +
        deriv (potentialV kB ωD hPlanck μ N) T :=
  (hasDerivAt_normalPotential hk hω hh hT hN).deriv

/-- Second derivative of `\Omega_N(T)` for `T > 0` (proof of Lemma 6.2, lines 793–798). -/
theorem hasDerivAt_deriv_normalPotential {ε kB ωD hPlanck μ Tc T : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    HasDerivAt (deriv (normalPotential ε kB ωD hPlanck μ N Tc))
      (-(4 * N 0 / (kB * T ^ 3)) *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            ξ ^ 2 * Real.exp (ξ / (kB * T)) /
              (1 + Real.exp (ξ / (kB * T))) ^ 2) +
        iteratedDeriv 2 (potentialV kB ωD hPlanck μ N) T) T := by
  have hcongr : deriv (normalPotential ε kB ωD hPlanck μ N Tc) =ᶠ[𝓝 T] fun t ↦
      -4 * N 0 * kB * (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          Real.log (1 + Real.exp (-ξ / (kB * t)))) -
        (4 * N 0 / t) * (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          ξ / (1 + Real.exp (ξ / (kB * t)))) +
        deriv (potentialV kB ωD hPlanck μ N) t := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hT] with t ht
    exact deriv_normalPotential hk hω hh ht hN
  have hI₀ : HasDerivAt
      (fun t ↦ ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        Real.log (1 + Real.exp (-ξ / (kB * t))))
      ((1 / (kB * T ^ 2)) * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        ξ / (1 + Real.exp (ξ / (kB * T)))) T := by
    simpa [neg_div] using hasDerivAt_intervalIntegral_log
      (a := 2 * kB * Tc * ε) (b := hbar hPlanck * ωD)
      (w := fun _ ↦ (1 : ℝ)) (σ := -1) hk hT intervalIntegrable_const
  have hI₁ : HasDerivAt
      (fun t ↦ ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        ξ / (1 + Real.exp (ξ / (kB * t))))
      ((1 / (kB * T ^ 2)) * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        ξ ^ 2 * Real.exp (ξ / (kB * T)) / (1 + Real.exp (ξ / (kB * T))) ^ 2) T := by
    simpa [neg_div, mul_div_assoc] using hasDerivAt_intervalIntegral_fermi
      (a := 2 * kB * Tc * ε) (b := hbar hPlanck * ωD)
      (w := fun _ ↦ (1 : ℝ)) (σ := -1) hk hT intervalIntegrable_const
  have hd_inv : HasDerivAt (fun t ↦ 4 * N 0 / t) (-(4 * N 0 / T ^ 2)) T := by
    convert (hasDerivAt_inv hT.ne').const_mul (4 * N 0) using 1 <;> [ext t; skip] <;> ring
  have hV' : HasDerivAt (deriv (potentialV kB ωD hPlanck μ N))
      (iteratedDeriv 2 (potentialV kB ωD hPlanck μ N) T) T := by
    have h := hasDerivAt_deriv_potentialV hk hω hh hT hN
    rwa [iteratedDeriv_two_potentialV hk hω hh hT hN]
  have hΩ' := ((hI₀.const_mul (-4 * N 0 * kB)).sub (hd_inv.fun_mul hI₁)).add hV'
  refine (hΩ'.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hc1 : -4 * N 0 * kB * (1 / (kB * T ^ 2)) = -(4 * N 0 / T ^ 2) := by
    field_simp [hk.ne', hT.ne']
  have hc2 : 4 * N 0 / T * (1 / (kB * T ^ 2)) = 4 * N 0 / (kB * T ^ 3) := by
    field_simp [hk.ne', hT.ne']
  rw [← mul_assoc (-4 * N 0 * kB), hc1, ← mul_assoc (4 * N 0 / T), hc2]
  ring

/-- Exact formula for `iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc) T` for `T > 0`. -/
theorem iteratedDeriv_two_normalPotential {ε kB ωD hPlanck μ Tc T : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc) T =
      -(4 * N 0 / (kB * T ^ 3)) *
          (∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            ξ ^ 2 * Real.exp (ξ / (kB * T)) /
              (1 + Real.exp (ξ / (kB * T))) ^ 2) +
        iteratedDeriv 2 (potentialV kB ωD hPlanck μ N) T := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_normalPotential hk hω hh hT hN).deriv

/-- Continuity of `\Omega_N''` on `(0, \infty)` (Lemma 6.2). -/
theorem continuousOn_deriv2_normalPotential {ε kB ωD hPlanck μ Tc : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    ContinuousOn (iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc)) (Ioi 0) := by
  have hI : ContinuousOn
      (fun t ↦ ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        ξ ^ 2 * Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2)
      (Ioi 0) := by
    simpa [neg_div, mul_div_assoc] using continuousOn_intervalIntegral_fermiDeriv
      (a := 2 * kB * Tc * ε) (b := hbar hPlanck * ωD)
      (w := fun _ ↦ (1 : ℝ)) (σ := -1) hk intervalIntegrable_const
  have hcoef : ContinuousOn (fun t : ℝ ↦ -(4 * N 0 / (kB * t ^ 3))) (Ioi 0) :=
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 3))
      fun t ht ↦ mul_ne_zero hk.ne' (pow_ne_zero 3 (mem_Ioi.mp ht).ne')).neg
  refine ((hcoef.mul hI).add (continuousOn_deriv2_potentialV hk hω hh hN)).congr fun T hT ↦ ?_
  exact iteratedDeriv_two_normalPotential hk hω hh hT hN

/-- Lemma 6.2: `\Omega_N(T)` is of class `C^2` on `(0, \infty)`. -/
theorem contDiffOn_two_normalPotential {ε kB ωD hPlanck μ Tc : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : IsAdmissibleDOS ωD hPlanck μ N) :
    ContDiffOn ℝ 2 (normalPotential ε kB ωD hPlanck μ N Tc) (Ioi 0) := by
  refine contDiffOn_two_Ioi_of_hasDerivAt
    (φ' := deriv (normalPotential ε kB ωD hPlanck μ N Tc))
    (φ'' := iteratedDeriv 2 (normalPotential ε kB ωD hPlanck μ N Tc)) ?_ ?_
    (continuousOn_deriv2_normalPotential hk hω hh hN)
  · intro T hT
    have h := hasDerivAt_normalPotential (ε := ε) (Tc := Tc) hk hω hh hT hN
    rwa [h.deriv]
  · intro T hT
    have h := hasDerivAt_deriv_normalPotential (ε := ε) (Tc := Tc) hk hω hh hT hN
    rwa [iteratedDeriv_two_normalPotential hk hω hh hT hN]

end Papers.arxiv_0808_3438
