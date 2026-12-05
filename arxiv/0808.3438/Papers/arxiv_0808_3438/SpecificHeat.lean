/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_0808_3438.Defs
public import Papers.arxiv_0808_3438.ZeroCutoffGap

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_0808_3438.AuxiliaryHyperbolic
import Papers.arxiv_0808_3438.PotentialReg
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Specific Heat Jump at Zero Cutoff (`\varepsilon = 0`)

This module formalizes the zero-cutoff BCS-Bogoliubov specific heat jump formula
(Proposition 2.4, Eq. (2.4)) from Shuji Watanabe's paper *A mathematical proof that
the transition to a superconducting state is a second-order phase transition* (`arXiv:0808.3438v1`,
`main.tex`).

## Main declarations

* `Papers.«arxiv-0808.3438».specificHeat`, `specificHeat_def`: specific heat at constant volume
  `C_V(T) = -T (\partial^2 \Omega / \partial T^2)(T)`.
* `Papers.«arxiv-0808.3438».proposition_specificheat`: proof of Proposition 2.4
  (Eq. (2.4)) for the genuine `\varepsilon = 0` thermodynamical potential.
* `Papers.«arxiv-0808.3438».zero_cutoff_hypotheses_nonvacuous`: joint inhabitation witness for
  `IsTransitionTemperature 0` and `IsAdmissibleDOS`.

## Source correspondence

* `main.tex` (Proposition 2.4, Eq. (2.4)).
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_0808_3438

/-! ### 1. Specific heat definition and calculus helpers -/

/-- Specific heat at constant volume `C_V(T) = -T (\partial^2 \Omega / \partial T^2)(T)`. -/
@[expose] noncomputable def specificHeat (Ω : ℝ → ℝ) (T : ℝ) : ℝ :=
  -T * iteratedDeriv 2 Ω T

/-- Definitional unfolding of `specificHeat`. -/
theorem specificHeat_def (Ω : ℝ → ℝ) (T : ℝ) :
    specificHeat Ω T = -T * iteratedDeriv 2 Ω T :=
  rfl

private lemma one_sub_two_div_one_add_exp_two_mul (x : ℝ) :
    1 - 2 / (1 + Real.exp (2 * x)) = Real.tanh x := by
  have h1 : 0 < 1 + Real.exp (2 * x) := by positivity
  have h2 : 0 < Real.exp x + Real.exp (-x) := by positivity
  have hexp1 : Real.exp (2 * x) * Real.exp (-x) = Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp [h1.ne', h2.ne']; linarith

private lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u := by positivity

private lemma exp_div_sq_le_one (u : ℝ) : Real.exp u / (1 + Real.exp u) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith [Real.exp_pos u]

private lemma div_one_add_exp_abs_le (x u : ℝ) : |x / (1 + Real.exp u)| ≤ |x| := by
  rw [abs_div, abs_of_pos (one_add_exp_pos u)]
  exact div_le_self (abs_nonneg _) (by linarith [Real.exp_pos u])

private lemma cont_sqrt_add (c : ℝ) : Continuous (fun ξ : ℝ ↦ Real.sqrt (ξ ^ 2 + c)) :=
  ((continuous_pow 2).add continuous_const).sqrt

private lemma cont_div_one_add_exp {g f : ℝ → ℝ} (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun ξ ↦ g ξ / (1 + Real.exp (f ξ))) :=
  hg.div (continuous_const.add (Real.continuous_exp.comp hf)) fun _ ↦ (one_add_exp_pos _).ne'

private lemma cont_exp_div_sq {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun ξ ↦ Real.exp (f ξ) / (1 + Real.exp (f ξ)) ^ 2) :=
  (Real.continuous_exp.comp hf).div ((continuous_const.add (Real.continuous_exp.comp hf)).pow 2)
    fun _ ↦ pow_ne_zero 2 (one_add_exp_pos _).ne'

private lemma intervalIntegrable_inv_E_fermi {kB ωD hPlanck : ℝ} {f₀ : ℝ → ℝ} {T : ℝ}
    (hf : 0 < f₀ T) :
    IntervalIntegrable (fun ξ ↦ 1 / (Real.sqrt (ξ ^ 2 + f₀ T) *
      (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T))))) volume 0 (hbar hPlanck * ωD) :=
  (continuous_const.div ((cont_sqrt_add (f₀ T)).mul (continuous_const.add
    (Real.continuous_exp.comp ((cont_sqrt_add (f₀ T)).div_const (kB * T)))))
    fun _ ↦ mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
      (one_add_exp_pos _).ne').continuousOn.intervalIntegrable

private lemma intervalIntegrable_xi_exp_div_sq (kB ωD hPlanck T : ℝ) :
    IntervalIntegrable (fun ξ ↦
      ξ ^ 2 * Real.exp (ξ / (kB * T)) / (1 + Real.exp (ξ / (kB * T))) ^ 2)
      volume 0 (hbar hPlanck * ωD) :=
  (((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_id.div_const (kB * T)))).div
    ((continuous_const.add (Real.continuous_exp.comp (continuous_id.div_const (kB * T)))).pow 2)
    fun _ ↦ pow_ne_zero 2 (one_add_exp_pos _).ne').continuousOn.intervalIntegrable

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

private lemma hasDerivAt_log_one_add_exp_neg {u : ℝ → ℝ} {u' T : ℝ} (hu : HasDerivAt u u' T) :
    HasDerivAt (fun t ↦ Real.log (1 + Real.exp (-u t))) (-u' / (1 + Real.exp (u T))) T := by
  refine (((hu.fun_neg.exp).const_add 1).log (by positivity)).congr_deriv ?_
  have h1 := one_add_exp_pos (-u T)
  have h2 := one_add_exp_pos (u T)
  rw [Real.exp_neg]; field_simp [(Real.exp_pos (u T)).ne', h1.ne', h2.ne']; ring

private lemma hasDerivAt_div_one_add_exp_mul {v : ℝ → ℝ} {v' kB T : ℝ}
    (hk : kB ≠ 0) (hT : T ≠ 0) (hv : HasDerivAt v v' T) :
    HasDerivAt (fun t ↦ v t / (1 + Real.exp (v t / (kB * t))))
      (v' / (1 + Real.exp (v T / (kB * T))) -
        (Real.exp (v T / (kB * T)) / (1 + Real.exp (v T / (kB * T))) ^ 2) *
          (v' * v T / (kB * T) - v T ^ 2 / (kB * T ^ 2))) T := by
  have hden : HasDerivAt (fun t : ℝ ↦ kB * t) kB T := by simpa using (hasDerivAt_id T).const_mul kB
  have hq : HasDerivAt (fun t ↦ v t / (kB * t))
      ((v' * (kB * T) - v T * kB) / (kB * T) ^ 2) T := hv.div hden (mul_ne_zero hk hT)
  refine (hv.div ((hq.exp).const_add 1) (one_add_exp_pos _).ne').congr_deriv ?_
  field_simp [hk, hT, (one_add_exp_pos _).ne']

/-! ### 2. Zero-cutoff condensation potential derivatives and Proposition 2.4 -/

private lemma gapRootZero_local_bounds {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    ∃ r > 0, let s := Ioo (T - r) (T + r);
      s ⊆ Ioo 0 Tc ∧ (∀ t ∈ s, T / 2 < t) ∧
      (∀ t ∈ s, gapRootZero kB ωD hPlanck N₀ U₀ Tc T / 2 <
          gapRootZero kB ωD hPlanck N₀ U₀ Tc t ∧
        gapRootZero kB ωD hPlanck N₀ U₀ Tc t < gapRootZero kB ωD hPlanck N₀ U₀ Tc T + 1) ∧
      (∀ t ∈ s, |deriv (gapRootZero kB ωD hPlanck N₀ U₀ Tc) t| ≤
        |deriv (gapRootZero kB ωD hPlanck N₀ U₀ Tc) T| + 1) := by
  let f₀ := gapRootZero kB ωD hPlanck N₀ U₀ Tc
  have hcont_f : ContinuousAt f₀ T :=
    (continuousOn_gapRootZero hk hω hh hN hU hTc_def).continuousAt (Ioc_mem_nhds hT.1 hT.2)
  have hcont_d : ContinuousAt (deriv f₀) T :=
    continuousAt_deriv_gapRootZero_Ioo hk hω hh hN hU hTc_def hT
  have hev : ∀ᶠ t in 𝓝 T,
      t ∈ Ioo 0 Tc ∧ T / 2 < t ∧ f₀ T / 2 < f₀ t ∧ f₀ t < f₀ T + 1 ∧
        |deriv f₀ t| < |deriv f₀ T| + 1 := by
    have h1 : ∀ᶠ t in 𝓝 T, t ∈ Ioo 0 Tc := isOpen_Ioo.mem_nhds hT
    have h2 : ∀ᶠ t in 𝓝 T, T / 2 < t :=
      (isOpen_lt continuous_const continuous_id).mem_nhds (half_lt_self hT.1)
    have h3 : ∀ᶠ t in 𝓝 T, f₀ T / 2 < f₀ t :=
      hcont_f.tendsto.eventually
        (Ioi_mem_nhds (half_lt_self (gapRootZero_pos hk hω hh hN hU hTc_def hT)))
    have h4 : ∀ᶠ t in 𝓝 T, f₀ t < f₀ T + 1 :=
      hcont_f.tendsto.eventually (Iio_mem_nhds (lt_add_one (f₀ T)))
    have h5 : ∀ᶠ t in 𝓝 T, |deriv f₀ t| < |deriv f₀ T| + 1 :=
      hcont_d.abs.tendsto.eventually (Iio_mem_nhds (lt_add_one _))
    filter_upwards [h1, h2, h3, h4, h5] with t ht1 ht2 ht3 ht4 ht5
    exact ⟨ht1, ht2, ht3, ht4, ht5⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hmem (t : ℝ) (ht : t ∈ Ioo (T - r) (T + r)) := @hball t (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  exact ⟨r, hr, fun t ht ↦ (hmem t ht).1, fun t ht ↦ (hmem t ht).2.1,
    fun t ht ↦ ⟨(hmem t ht).2.2.1, (hmem t ht).2.2.2.1⟩, fun t ht ↦ (hmem t ht).2.2.2.2.le⟩

private lemma hasDerivAt_E_local {kB ωD hPlanck N₀ U₀ Tc t : ℝ} (ξ : ℝ)
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (ht : t ∈ Ioo 0 Tc) :
    HasDerivAt (fun τ ↦ Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc τ))
      (deriv (gapRootZero kB ωD hPlanck N₀ U₀ Tc) t /
        (2 * Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc t))) t := by
  have hd_f := hasDerivAt_gapRootZero_Ioo hk hω hh hN hU hTc_def ht
  have hf_pos := gapRootZero_pos hk hω hh hN hU hTc_def ht
  exact (hd_f.const_add (ξ ^ 2)).sqrt (by positivity)

private noncomputable def deltaLogZeroIntegral (kB ωD hPlanck : ℝ) (f₀ : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
    Real.log ((1 + Real.exp (-Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T))) /
      (1 + Real.exp (-ξ / (kB * T))))

private noncomputable def deltaFermiZeroIntegral (kB ωD hPlanck : ℝ) (f₀ : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
    ξ / (1 + Real.exp (ξ / (kB * T))) -
      Real.sqrt (ξ ^ 2 + f₀ T) / (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T)))

private noncomputable def deltaZeroDeriv (kB ωD hPlanck N₀ : ℝ) (f₀ : ℝ → ℝ) (T : ℝ) : ℝ :=
  -4 * N₀ * kB * deltaLogZeroIntegral kB ωD hPlanck f₀ T +
    (4 * N₀ / T) * deltaFermiZeroIntegral kB ωD hPlanck f₀ T

private noncomputable def deltaZeroSecondDeriv
    (kB ωD hPlanck N₀ : ℝ) (f₀ : ℝ → ℝ) (T : ℝ) : ℝ :=
  (4 * N₀ / (kB * T ^ 3)) *
      (∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
        ξ ^ 2 * Real.exp (ξ / (kB * T)) / (1 + Real.exp (ξ / (kB * T))) ^ 2) -
    (4 * N₀ / (kB * T ^ 3)) *
      (∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
        (Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T)) /
          (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T))) ^ 2) *
          (ξ ^ 2 + f₀ T - T * deriv f₀ T / 2))

private lemma hasDerivAt_deltaSqrtZeroIntegral {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt
      (fun t ↦ ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
        Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc t) - ξ)
      ((deriv (gapRootZero kB ωD hPlanck N₀ U₀ Tc) T / 2) *
        ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
          1 / Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc T)) T := by
  let f₀ := gapRootZero kB ωD hPlanck N₀ U₀ Tc
  set b : ℝ := hbar hPlanck * ωD
  obtain ⟨r, hr, hs_sub, _, hs_f, hs_d⟩ := gapRootZero_local_bounds hk hω hh hN hU hTc_def hT
  set s : Set ℝ := Ioo (T - r) (T + r)
  have hf_pos : 0 < f₀ T := gapRootZero_pos hk hω hh hN hU hTc_def hT
  have hm_pos : 0 < Real.sqrt (f₀ T / 2) := Real.sqrt_pos.mpr (half_pos hf_pos)
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ Real.sqrt (ξ ^ 2 + f₀ t) - ξ
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦ deriv f₀ t / (2 * Real.sqrt (ξ ^ 2 + f₀ t))
  have hmain := hasDerivAt_integral_zero_b (b := b) (T := T) (s := s) (Φ := Φ) (Φ' := Φ')
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩
    ((|deriv f₀ T| + 1) / (2 * Real.sqrt (f₀ T / 2)))
    (fun t _ ↦ ((cont_sqrt_add (f₀ t)).sub continuous_id).continuousOn)
    (continuous_const.div (continuous_const.mul (cont_sqrt_add (f₀ T)))
      fun _ ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn
    (fun ξ _ t ht ↦ by
      have hrt : Real.sqrt (f₀ T / 2) ≤ Real.sqrt (ξ ^ 2 + f₀ t) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ, (hs_f t ht).1])
      dsimp [Φ']; rw [abs_div, abs_of_pos (mul_pos zero_lt_two (hm_pos.trans_le hrt))]
      exact div_le_div₀ (by positivity) (hs_d t ht) (mul_pos zero_lt_two hm_pos) (by gcongr))
    (fun ξ _ t ht ↦ (hasDerivAt_E_local ξ hk hω hh hN hU hTc_def (hs_sub ht)).sub_const ξ)
  refine hmain.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp [Φ']; ring

private lemma hasDerivAt_deltaLogZeroIntegral {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt
      (deltaLogZeroIntegral kB ωD hPlanck (gapRootZero kB ωD hPlanck N₀ U₀ Tc))
      (-(1 / (kB * T ^ 2)) *
          deltaFermiZeroIntegral kB ωD hPlanck (gapRootZero kB ωD hPlanck N₀ U₀ Tc) T -
        (deriv (gapRootZero kB ωD hPlanck N₀ U₀ Tc) T / (2 * kB * T)) *
          ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
            1 / (Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc T) *
              (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc T) /
                (kB * T))))) T := by
  let f₀ := gapRootZero kB ωD hPlanck N₀ U₀ Tc
  set b : ℝ := hbar hPlanck * ωD
  have hb : 0 < b := mul_pos (hbar_pos hh) hω
  have hT0 : 0 < T := hT.1
  obtain ⟨r, hr, hs_sub, hs_T, hs_f, hs_d⟩ := gapRootZero_local_bounds hk hω hh hN hU hTc_def hT
  set s : Set ℝ := Ioo (T - r) (T + r)
  have hf_pos : 0 < f₀ T := gapRootZero_pos hk hω hh hN hU hTc_def hT
  have hm_pos : 0 < Real.sqrt (f₀ T / 2) := Real.sqrt_pos.mpr (half_pos hf_pos)
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦
    Real.log ((1 + Real.exp (-Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t))) /
      (1 + Real.exp (-ξ / (kB * t))))
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t ^ 2) -
      deriv f₀ t / (2 * Real.sqrt (ξ ^ 2 + f₀ t) * (kB * t))) /
      (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t))) -
    (ξ / (kB * t ^ 2)) / (1 + Real.exp (ξ / (kB * t)))
  have hmain := hasDerivAt_integral_zero_b (b := b) (T := T) (s := s) (Φ := Φ) (Φ' := Φ')
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩
    (Real.sqrt (b ^ 2 + (f₀ T + 1)) / (kB * (T / 2) ^ 2) +
      (|deriv f₀ T| + 1) / (2 * Real.sqrt (f₀ T / 2) * (kB * (T / 2))) + b / (kB * (T / 2) ^ 2))
    (fun t _ ↦ (((continuous_const.add (Real.continuous_exp.comp
      ((cont_sqrt_add (f₀ t)).neg.div_const (kB * t)))).div
      (continuous_const.add (Real.continuous_exp.comp (continuous_id.neg.div_const (kB * t))))
      fun _ ↦ (one_add_exp_pos _).ne').log
      fun _ ↦ div_ne_zero (one_add_exp_pos _).ne' (one_add_exp_pos _).ne').continuousOn)
    ((cont_div_one_add_exp (((cont_sqrt_add (f₀ T)).div_const (kB * T ^ 2)).sub
      (continuous_const.div ((continuous_const.mul (cont_sqrt_add (f₀ T))).mul_const (kB * T))
        fun _ ↦ mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
          (by positivity))) ((cont_sqrt_add (f₀ T)).div_const (kB * T))).sub
      (cont_div_one_add_exp (continuous_id.div_const (kB * T ^ 2))
        (continuous_id.div_const (kB * T)))).continuousOn
    (fun ξ hξ t ht ↦ by
      rw [uIoc_of_le hb.le] at hξ
      have ht_pos : T / 2 < t := hs_T t ht
      have ht0 : 0 < t := lt_trans (half_pos hT0) ht_pos
      have hrt_ge : Real.sqrt (f₀ T / 2) ≤ Real.sqrt (ξ ^ 2 + f₀ t) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ, (hs_f t ht).1])
      have hrt_le : Real.sqrt (ξ ^ 2 + f₀ t) ≤ Real.sqrt (b ^ 2 + (f₀ T + 1)) :=
        Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ.2, (hs_f t ht).2])
      have h1 : |Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t ^ 2)| ≤
          Real.sqrt (b ^ 2 + (f₀ T + 1)) / (kB * (T / 2) ^ 2) := by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div₀ (Real.sqrt_nonneg _) hrt_le (by positivity)
          (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) ht_pos.le) hk.le)
      have h2 : |deriv f₀ t / (2 * Real.sqrt (ξ ^ 2 + f₀ t) * (kB * t))| ≤
          (|deriv f₀ T| + 1) / (2 * Real.sqrt (f₀ T / 2) * (kB * (T / 2))) := by
        rw [abs_div, abs_of_pos (mul_pos (mul_pos zero_lt_two (hm_pos.trans_le hrt_ge))
          (by positivity))]
        exact div_le_div₀ (by positivity) (hs_d t ht)
          (mul_pos (mul_pos zero_lt_two hm_pos) (by positivity)) (by gcongr)
      have h3 : |ξ / (kB * t ^ 2)| ≤ b / (kB * (T / 2) ^ 2) := by
        have hξ0 : 0 ≤ ξ := hξ.1.le
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div₀ hb.le hξ.2 (by positivity)
          (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) ht_pos.le) hk.le)
      dsimp [Φ']
      exact (abs_sub _ _).trans (add_le_add
        ((div_one_add_exp_abs_le _ _).trans ((abs_sub _ _).trans (add_le_add h1 h2)))
        ((div_one_add_exp_abs_le _ _).trans h3)))
    (fun ξ _ t ht ↦ by
      have ht_mem := hs_sub ht
      have ht0 : 0 < t := ht_mem.1
      have hrad : 0 < ξ ^ 2 + f₀ t := by linarith [sq_nonneg ξ, half_pos hf_pos, (hs_f t ht).1]
      have hr_pos : 0 < Real.sqrt (ξ ^ 2 + f₀ t) := Real.sqrt_pos.mpr hrad
      have hd_E := hasDerivAt_E_local ξ hk hω hh hN hU hTc_def ht_mem
      change HasDerivAt (fun τ ↦ Real.sqrt (ξ ^ 2 + f₀ τ))
        (deriv f₀ t / (2 * Real.sqrt (ξ ^ 2 + f₀ t))) t at hd_E
      have hd_den : HasDerivAt (fun τ : ℝ ↦ kB * τ) kB t := by
        simpa using (hasDerivAt_id t).const_mul kB
      have hu1 : HasDerivAt (fun τ ↦ Real.sqrt (ξ ^ 2 + f₀ τ) / (kB * τ))
          (deriv f₀ t / (2 * Real.sqrt (ξ ^ 2 + f₀ t) * (kB * t)) -
            Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t ^ 2)) t := by
        refine (hd_E.div hd_den (mul_ne_zero hk.ne' ht0.ne')).congr_deriv ?_
        field_simp [hk.ne', ht0.ne', hr_pos.ne']
      have hu2 : HasDerivAt (fun τ ↦ ξ / (kB * τ)) (-(ξ / (kB * t ^ 2))) t := by
        refine ((hasDerivAt_const t ξ).div hd_den (mul_ne_zero hk.ne' ht0.ne')).congr_deriv ?_
        field_simp [hk.ne', ht0.ne']; ring
      have hcongr : (fun τ ↦ Φ τ ξ) = fun τ ↦
          Real.log (1 + Real.exp (-(Real.sqrt (ξ ^ 2 + f₀ τ) / (kB * τ)))) -
            Real.log (1 + Real.exp (-(ξ / (kB * τ)))) := by
        ext τ; dsimp [Φ]; rw [Real.log_div (by positivity) (by positivity), neg_div, neg_div]
      rw [hcongr]
      exact ((hasDerivAt_log_one_add_exp_neg hu1).sub
        (hasDerivAt_log_one_add_exp_neg hu2)).congr_deriv (by dsimp [Φ']; ring))
  refine hmain.congr_deriv ?_
  have hE := cont_sqrt_add (f₀ T)
  have hc1 : IntervalIntegrable (fun ξ ↦ ξ / (1 + Real.exp (ξ / (kB * T))) -
      Real.sqrt (ξ ^ 2 + f₀ T) / (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T))))
      volume 0 b :=
    ((cont_div_one_add_exp continuous_id (continuous_id.div_const (kB * T))).sub
      (cont_div_one_add_exp hE (hE.div_const (kB * T)))).continuousOn.intervalIntegrable
  have hc2 := intervalIntegrable_inv_E_fermi (kB := kB) (ωD := ωD) (hPlanck := hPlanck)
    (T := T) hf_pos
  dsimp [deltaFermiZeroIntegral]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hc1.const_mul _) (hc2.const_mul _)]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  have hr_pos : 0 < Real.sqrt (ξ ^ 2 + f₀ T) := Real.sqrt_pos.mpr (by positivity)
  dsimp [Φ']
  field_simp [hk.ne', hT0.ne', hr_pos.ne', (one_add_exp_pos _).ne', (one_add_exp_pos _).ne']
  ring

private lemma hasDerivAt_gapPotentialDiffZero {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt (gapPotentialDiff 0 kB ωD hPlanck N₀ U₀ Tc (gapRootZero kB ωD hPlanck N₀ U₀ Tc))
      (deltaZeroDeriv kB ωD hPlanck N₀ (gapRootZero kB ωD hPlanck N₀ U₀ Tc) T) T := by
  let f₀ := gapRootZero kB ωD hPlanck N₀ U₀ Tc
  set b : ℝ := hbar hPlanck * ωD
  have hT0 : 0 < T := hT.1
  have hf_pos : 0 < f₀ T := gapRootZero_pos hk hω hh hN hU hTc_def hT
  have hf_at : HasDerivAt f₀ (deriv f₀ T) T :=
    hasDerivAt_gapRootZero_Ioo hk hω hh hN hU hTc_def hT
  have hI_A := (hasDerivAt_deltaSqrtZeroIntegral hk hω hh hN hU hTc_def hT).const_mul (2 * N₀)
  have hI_B := hasDerivAt_deltaLogZeroIntegral hk hω hh hN hU hTc_def hT
  have hlin : HasDerivAt (fun t : ℝ ↦ 4 * N₀ * kB * t) (4 * N₀ * kB) T := by
    simpa using (hasDerivAt_id T).const_mul (4 * N₀ * kB)
  have hδ_at := ((hf_at.div_const U₀).fun_sub hI_A).fun_sub (hlin.fun_mul hI_B)
  have hcongr : gapPotentialDiff 0 kB ωD hPlanck N₀ U₀ Tc f₀ = fun t ↦
      f₀ t / U₀ - 2 * N₀ * (∫ ξ in (0 : ℝ)..b, Real.sqrt (ξ ^ 2 + f₀ t) - ξ) -
        4 * N₀ * kB * t * deltaLogZeroIntegral kB ωD hPlanck f₀ t := by
    ext t; rw [gapPotentialDiff_def, mul_zero]; rfl
  rw [hcongr]
  refine hδ_at.congr_deriv ?_
  have hgap : 1 / (U₀ * N₀) = ∫ ξ in (0 : ℝ)..b, bcsIntegrand kB T (f₀ T) ξ := by
    have h0 := gapF_gapRootZero hk hω hh hN hU hTc_def ⟨hT0, hT.2.le⟩
    rw [gapF_def, mul_zero] at h0; linarith
  have hi1 : IntervalIntegrable (fun ξ ↦ 1 / Real.sqrt (ξ ^ 2 + f₀ T)) volume 0 b :=
    (continuous_const.div (cont_sqrt_add (f₀ T))
      fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn.intervalIntegrable
  have hi2 := intervalIntegrable_inv_E_fermi (kB := kB) (ωD := ωD) (hPlanck := hPlanck)
    (T := T) hf_pos
  have hgap_split : ∫ ξ in (0 : ℝ)..b, bcsIntegrand kB T (f₀ T) ξ =
      (∫ ξ in (0 : ℝ)..b, 1 / Real.sqrt (ξ ^ 2 + f₀ T)) -
      2 * (∫ ξ in (0 : ℝ)..b, 1 / (Real.sqrt (ξ ^ 2 + f₀ T) *
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T))))) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 (hi2.const_mul 2)]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [bcsIntegrand_of_ne_zero kB hT0.ne' (f₀ T) ξ]
    have hx := one_sub_two_div_one_add_exp_two_mul (Real.sqrt (ξ ^ 2 + f₀ T) / (2 * kB * T))
    rw [show 2 * (Real.sqrt (ξ ^ 2 + f₀ T) / (2 * kB * T)) =
      Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T) by ring] at hx
    rw [← hx]
    have hr : 0 < Real.sqrt (ξ ^ 2 + f₀ T) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hr.ne', (one_add_exp_pos _).ne']
  have hU_eq : 1 / U₀ = N₀ * ((∫ ξ in (0 : ℝ)..b, 1 / Real.sqrt (ξ ^ 2 + f₀ T)) -
      2 * (∫ ξ in (0 : ℝ)..b, 1 / (Real.sqrt (ξ ^ 2 + f₀ T) *
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T)))))) := by
    rw [← hgap_split, ← hgap]; field_simp [hN.ne', hU.ne']
  rw [deltaZeroDeriv, show deriv f₀ T / U₀ = deriv f₀ T * (1 / U₀) from div_eq_mul_one_div _ _,
    hU_eq]
  field_simp [hk.ne', hT0.ne']; ring

private lemma hasDerivAt_integral_xi_fermi {kB ωD hPlanck T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hT : 0 < T) :
    HasDerivAt (fun t ↦ ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD), ξ / (1 + Real.exp (ξ / (kB * t))))
      ((1 / (kB * T ^ 2)) * ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
        ξ ^ 2 * Real.exp (ξ / (kB * T)) / (1 + Real.exp (ξ / (kB * T))) ^ 2) T := by
  set b : ℝ := hbar hPlanck * ωD
  have hb : 0 < b := mul_pos (hbar_pos hh) hω
  set s : Set ℝ := Ioo (T / 2) (2 * T)
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ ξ / (1 + Real.exp (ξ / (kB * t)))
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    (ξ ^ 2 * Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2) / (kB * t ^ 2)
  have hmain := hasDerivAt_integral_zero_b (b := b) (T := T) (s := s) (Φ := Φ) (Φ' := Φ')
    (isOpen_Ioo.mem_nhds ⟨half_lt_self hT, by linarith⟩) ⟨half_lt_self hT, by linarith⟩
    (b ^ 2 / (kB * (T / 2) ^ 2))
    (fun t _ ↦ (cont_div_one_add_exp continuous_id (continuous_id.div_const (kB * t))).continuousOn)
    ((((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_id.div_const (kB * T)))).div
      ((continuous_const.add (Real.continuous_exp.comp (continuous_id.div_const (kB * T)))).pow 2)
      fun _ ↦ pow_ne_zero 2 (one_add_exp_pos _).ne').div_const (kB * T ^ 2)).continuousOn
    (fun ξ hξ t ht ↦ by
      rw [uIoc_of_le hb.le] at hξ
      have ht_pos : T / 2 < t := ht.1
      have ht0 : 0 < t := lt_trans (half_pos hT) ht_pos
      have hξ0 : 0 ≤ ξ := hξ.1.le
      have hξ2 : ξ ^ 2 ≤ b ^ 2 := by nlinarith [hξ.1, hξ.2]
      dsimp [Φ']
      rw [show ξ ^ 2 * Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2 / (kB * t ^ 2)
        = (ξ ^ 2 * (Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2)) / (kB * t ^ 2)
        by ring, abs_of_nonneg (by positivity)]
      exact (div_le_div₀ (by positivity)
        (mul_le_mul hξ2 (exp_div_sq_le_one _) (by positivity) (by positivity))
        (by positivity)
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) ht_pos.le) hk.le)).trans_eq (by ring))
    (fun ξ _ t ht ↦ by
      have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
      refine (hasDerivAt_div_one_add_exp_mul hk.ne' ht0.ne'
        (hasDerivAt_const t ξ)).congr_deriv ?_
      dsimp [Φ']; ring)
  refine hmain.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by dsimp [Φ']; ring

private lemma hasDerivAt_integral_E_fermi {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt (fun t ↦ ∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
        Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc t) /
          (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc t) / (kB * t))))
      ((deriv (gapRootZero kB ωD hPlanck N₀ U₀ Tc) T / 2) *
          (∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
            1 / (Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc T) *
              (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc T) /
                (kB * T))))) +
        (1 / (kB * T ^ 2)) * (∫ ξ in (0 : ℝ)..(hbar hPlanck * ωD),
          (Real.exp (Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc T) / (kB * T)) /
            (1 + Real.exp (Real.sqrt (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc T) /
              (kB * T))) ^ 2) *
            (ξ ^ 2 + gapRootZero kB ωD hPlanck N₀ U₀ Tc T -
              T * deriv (gapRootZero kB ωD hPlanck N₀ U₀ Tc) T / 2))) T := by
  let f₀ := gapRootZero kB ωD hPlanck N₀ U₀ Tc
  set b : ℝ := hbar hPlanck * ωD
  have hb : 0 < b := mul_pos (hbar_pos hh) hω
  have hT0 : 0 < T := hT.1
  obtain ⟨r, hr, hs_sub, hs_T, hs_f, hs_d⟩ := gapRootZero_local_bounds hk hω hh hN hU hTc_def hT
  set s : Set ℝ := Ioo (T - r) (T + r)
  have hf_pos : 0 < f₀ T := gapRootZero_pos hk hω hh hN hU hTc_def hT
  have hm_pos : 0 < Real.sqrt (f₀ T / 2) := Real.sqrt_pos.mpr (half_pos hf_pos)
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦
    Real.sqrt (ξ ^ 2 + f₀ t) / (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t)))
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    deriv f₀ t / (2 * Real.sqrt (ξ ^ 2 + f₀ t) *
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t)))) +
      (Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t)) /
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t))) ^ 2) *
        ((ξ ^ 2 + f₀ t) / (kB * t ^ 2) - deriv f₀ t / (2 * kB * t))
  have hmain := hasDerivAt_integral_zero_b (b := b) (T := T) (s := s) (Φ := Φ) (Φ' := Φ')
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩
    ((|deriv f₀ T| + 1) / (2 * Real.sqrt (f₀ T / 2)) +
      ((b ^ 2 + (f₀ T + 1)) / (kB * (T / 2) ^ 2) +
        (|deriv f₀ T| + 1) / (2 * kB * (T / 2))))
    (fun t _ ↦ (cont_div_one_add_exp (cont_sqrt_add (f₀ t))
      ((cont_sqrt_add (f₀ t)).div_const (kB * t))).continuousOn)
    (by
      have hE := cont_sqrt_add (f₀ T)
      have h1 : Continuous (fun ξ ↦ deriv f₀ T / (2 * Real.sqrt (ξ ^ 2 + f₀ T) *
          (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T))))) :=
        continuous_const.div ((continuous_const.mul hE).mul (continuous_const.add
          (Real.continuous_exp.comp (hE.div_const (kB * T))))) fun _ ↦
          mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
            (one_add_exp_pos _).ne'
      have h2 : Continuous (fun ξ ↦
          (Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T)) /
            (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T))) ^ 2) *
          ((ξ ^ 2 + f₀ T) / (kB * T ^ 2) - deriv f₀ T / (2 * kB * T))) :=
        (cont_exp_div_sq (hE.div_const (kB * T))).mul
          ((((continuous_pow 2).add continuous_const).div_const (kB * T ^ 2)).sub continuous_const)
      exact (h1.add h2).continuousOn)
    (fun ξ hξ t ht ↦ by
      rw [uIoc_of_le hb.le] at hξ
      have ht_pos : T / 2 < t := hs_T t ht
      have ht0 : 0 < t := lt_trans (half_pos hT0) ht_pos
      have hrt_ge : Real.sqrt (f₀ T / 2) ≤ Real.sqrt (ξ ^ 2 + f₀ t) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ, (hs_f t ht).1])
      have hrad_le : ξ ^ 2 + f₀ t ≤ b ^ 2 + (f₀ T + 1) := by nlinarith [hξ.1, hξ.2, (hs_f t ht).2]
      have hrad_nn : 0 ≤ ξ ^ 2 + f₀ t := by linarith [sq_nonneg ξ, half_pos hf_pos, (hs_f t ht).1]
      have hp1 : |deriv f₀ t / (2 * Real.sqrt (ξ ^ 2 + f₀ t) *
          (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t))))| ≤
          (|deriv f₀ T| + 1) / (2 * Real.sqrt (f₀ T / 2)) := by
        have hden : 2 * Real.sqrt (f₀ T / 2) ≤ 2 * Real.sqrt (ξ ^ 2 + f₀ t) *
            (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t))) :=
          (mul_le_mul_of_nonneg_left hrt_ge zero_le_two).trans
            (le_mul_of_one_le_right (by positivity)
              (by linarith [Real.exp_pos (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t))]))
        rw [abs_div, abs_of_pos (mul_pos (mul_pos zero_lt_two (hm_pos.trans_le hrt_ge))
          (by positivity))]
        exact div_le_div₀ (by positivity) (hs_d t ht) (mul_pos zero_lt_two hm_pos) hden
      have hp2 : |(Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t)) /
            (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t))) ^ 2) *
            ((ξ ^ 2 + f₀ t) / (kB * t ^ 2) - deriv f₀ t / (2 * kB * t))| ≤
          (b ^ 2 + (f₀ T + 1)) / (kB * (T / 2) ^ 2) + (|deriv f₀ T| + 1) / (2 * kB * (T / 2)) := by
        have hmid : |(ξ ^ 2 + f₀ t) / (kB * t ^ 2) - deriv f₀ t / (2 * kB * t)| ≤
            (b ^ 2 + (f₀ T + 1)) / (kB * (T / 2) ^ 2) +
              (|deriv f₀ T| + 1) / (2 * kB * (T / 2)) := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_of_nonneg (by positivity)]
            exact div_le_div₀ (by positivity) hrad_le (by positivity)
              (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) ht_pos.le) hk.le)
          · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * kB * t)]
            exact div_le_div₀ (by positivity) (hs_d t ht) (by positivity) (by gcongr)
        rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (pow_pos (one_add_exp_pos _) 2))]
        exact (mul_le_mul (exp_div_sq_le_one _) hmid (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      exact (abs_add_le _ _).trans (add_le_add hp1 hp2))
    (fun ξ _ t ht ↦ by
      have ht_mem := hs_sub ht
      have ht0 : 0 < t := ht_mem.1
      have hrad : 0 < ξ ^ 2 + f₀ t := by linarith [sq_nonneg ξ, half_pos hf_pos, (hs_f t ht).1]
      have hr_pos : 0 < Real.sqrt (ξ ^ 2 + f₀ t) := Real.sqrt_pos.mpr hrad
      have hd_E := hasDerivAt_E_local ξ hk hω hh hN hU hTc_def ht_mem
      change HasDerivAt (fun τ ↦ Real.sqrt (ξ ^ 2 + f₀ τ))
        (deriv f₀ t / (2 * Real.sqrt (ξ ^ 2 + f₀ t))) t at hd_E
      refine (hasDerivAt_div_one_add_exp_mul hk.ne' ht0.ne' hd_E).congr_deriv ?_
      dsimp [Φ']; field_simp [hk.ne', ht0.ne', hr_pos.ne', (one_add_exp_pos _).ne']
      rw [Real.sq_sqrt hrad.le]; ring)
  refine hmain.congr_deriv ?_
  have hE := cont_sqrt_add (f₀ T)
  have hc2 := intervalIntegrable_inv_E_fermi (kB := kB) (ωD := ωD) (hPlanck := hPlanck)
    (T := T) hf_pos
  have hc3 : IntervalIntegrable (fun ξ ↦
      (Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T)) /
        (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ T) / (kB * T))) ^ 2) *
        (ξ ^ 2 + f₀ T - T * deriv f₀ T / 2)) volume 0 b :=
    ((cont_exp_div_sq (hE.div_const (kB * T))).mul
      (((continuous_pow 2).add continuous_const).sub
        continuous_const)).continuousOn.intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc2.const_mul _) (hc3.const_mul _)]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  have hr_pos : 0 < Real.sqrt (ξ ^ 2 + f₀ T) := Real.sqrt_pos.mpr (by positivity)
  dsimp [Φ']; field_simp [hk.ne', hT0.ne', hr_pos.ne']; ring

private lemma hasDerivAt_deriv_gapPotentialDiffZero {kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt
      (deriv (gapPotentialDiff 0 kB ωD hPlanck N₀ U₀ Tc (gapRootZero kB ωD hPlanck N₀ U₀ Tc)))
      (deltaZeroSecondDeriv kB ωD hPlanck N₀ (gapRootZero kB ωD hPlanck N₀ U₀ Tc) T) T := by
  let f₀ := gapRootZero kB ωD hPlanck N₀ U₀ Tc
  set b : ℝ := hbar hPlanck * ωD
  have h1 := (hasDerivAt_deltaLogZeroIntegral hk hω hh hN hU hTc_def hT).const_mul (-4 * N₀ * kB)
  have hd_inv : HasDerivAt (fun t ↦ 4 * N₀ / t) (-(4 * N₀ / T ^ 2)) T := by
    convert (hasDerivAt_inv hT.1.ne').const_mul (4 * N₀) using 1 <;> [ext t; skip] <;> ring
  have hJ1 := hasDerivAt_integral_xi_fermi (ωD := ωD) (hPlanck := hPlanck) hk hω hh hT.1
  have hJ2 := hasDerivAt_integral_E_fermi hk hω hh hN hU hTc_def hT
  have hJ : HasDerivAt (deltaFermiZeroIntegral kB ωD hPlanck f₀) _ T :=
    (hJ1.sub hJ2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      dsimp [deltaFermiZeroIntegral]
      have hE := cont_sqrt_add (f₀ t)
      exact intervalIntegral.integral_sub
        (cont_div_one_add_exp continuous_id
          (continuous_id.div_const (kB * t))).continuousOn.intervalIntegrable
        (cont_div_one_add_exp hE (hE.div_const (kB * t))).continuousOn.intervalIntegrable)
  have hcongr : deriv (gapPotentialDiff 0 kB ωD hPlanck N₀ U₀ Tc f₀) =ᶠ[𝓝 T]
      deltaZeroDeriv kB ωD hPlanck N₀ f₀ :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hT) fun t ht ↦
      (hasDerivAt_gapPotentialDiffZero hk hω hh hN hU hTc_def ht).deriv
  refine ((h1.fun_add (hd_inv.fun_mul hJ)).congr_of_eventuallyEq hcongr).congr_deriv ?_
  dsimp [deltaZeroSecondDeriv]
  field_simp [hk.ne', hT.1.ne']; ring

private lemma tendsto_deltaZeroSecondDeriv {kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hN : 0 < N₀) (hU : 0 < U₀)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck N₀ U₀ Tc) :
    Tendsto (deltaZeroSecondDeriv kB ωD hPlanck N₀ (gapRootZero kB ωD hPlanck N₀ U₀ Tc))
      (𝓝[<] Tc)
      (𝓝 ((N₀ * criticalDerivZero kB ωD hPlanck Tc / Tc) *
        Real.tanh (hbar hPlanck * ωD / (2 * kB * Tc)))) := by
  let f₀ := gapRootZero kB ωD hPlanck N₀ U₀ Tc
  set b : ℝ := hbar hPlanck * ωD
  have hb : 0 < b := mul_pos (hbar_pos hh) hω
  have hTc : 0 < Tc := hTc_def.1
  set f₀' := criticalDerivZero kB ωD hPlanck Tc
  have hT_lim : Tendsto (fun t : ℝ ↦ t) (𝓝[<] Tc) (𝓝 Tc) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hf_lim : Tendsto f₀ (𝓝[<] Tc) (𝓝 0) := by
    have hc := ((continuousOn_gapRootZero hk hω hh hN hU hTc_def) Tc
      (right_mem_Ioc.mpr hTc)).mono Ioo_subset_Ioc_self
    rw [ContinuousWithinAt, gapRootZero_Tc hk hω hh hN hU hTc_def] at hc
    exact hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ioo_mem_nhdsLT hTc)))
  have hd_lim : Tendsto (deriv f₀) (𝓝[<] Tc) (𝓝 f₀') :=
    tendsto_deriv_gapRootZero_Tc hk hω hh hN hU hTc_def
  have hs_ev : ∀ᶠ t in 𝓝[<] Tc, Tc / 2 < t ∧ t < Tc ∧ |f₀ t| ≤ 1 ∧ |deriv f₀ t| ≤ |f₀'| + 1 := by
    have h1 : ∀ᶠ t in 𝓝[<] Tc, Tc / 2 < t :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds (half_lt_self hTc))
    have h2 : ∀ᶠ t in 𝓝[<] Tc, t < Tc := self_mem_nhdsWithin
    have h3 : ∀ᶠ t in 𝓝[<] Tc, |f₀ t| < 1 := hf_lim.abs.eventually (Iio_mem_nhds (by simp))
    have h4 : ∀ᶠ t in 𝓝[<] Tc, |deriv f₀ t| < |f₀'| + 1 :=
      hd_lim.abs.eventually (Iio_mem_nhds (lt_add_one |f₀'|))
    filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
    exact ⟨ht1, ht2, ht3.le, ht4.le⟩
  have hI₁_lim : Tendsto (fun t ↦ ∫ ξ in (0 : ℝ)..b,
        ξ ^ 2 * Real.exp (ξ / (kB * t)) / (1 + Real.exp (ξ / (kB * t))) ^ 2) (𝓝[<] Tc)
      (𝓝 (∫ ξ in (0 : ℝ)..b,
        ξ ^ 2 * Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2)) := by
    refine tendsto_integral_zero_b (b ^ 2) ?_ ?_ ?_
    · filter_upwards [hs_ev] with t _
      exact (((continuous_pow 2).mul (Real.continuous_exp.comp
        (continuous_id.div_const (kB * t)))).div ((continuous_const.add
        (Real.continuous_exp.comp (continuous_id.div_const (kB * t)))).pow 2)
        fun _ ↦ pow_ne_zero 2 (one_add_exp_pos _).ne').continuousOn
    · filter_upwards [hs_ev] with t _ ξ hξ
      rw [uIoc_of_le hb.le] at hξ
      have hξ2 : ξ ^ 2 ≤ b ^ 2 := by nlinarith [hξ.1, hξ.2]
      rw [mul_div_assoc, abs_mul, abs_of_nonneg (sq_nonneg ξ), abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left (exp_div_sq_le_one _) (sq_nonneg _)).trans
        ((mul_one _).trans_le hξ2)
    · intro ξ _
      have harg : ContinuousAt (fun t ↦ ξ / (kB * t)) Tc :=
        continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero hk.ne' hTc.ne')
      exact tendsto_nhdsWithin_of_tendsto_nhds ((continuousAt_const.mul
        (Real.continuous_exp.continuousAt.comp harg)).div
        ((continuousAt_const.add (Real.continuous_exp.continuousAt.comp harg)).pow 2)
        (pow_ne_zero 2 (one_add_exp_pos _).ne')).tendsto
  have hI₂_lim : Tendsto (fun t ↦ ∫ ξ in (0 : ℝ)..b,
        (Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t)) /
          (1 + Real.exp (Real.sqrt (ξ ^ 2 + f₀ t) / (kB * t))) ^ 2) *
          (ξ ^ 2 + f₀ t - t * deriv f₀ t / 2)) (𝓝[<] Tc)
      (𝓝 (∫ ξ in (0 : ℝ)..b, (Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2) *
        (ξ ^ 2 - Tc * f₀' / 2))) := by
    refine tendsto_integral_zero_b (b ^ 2 + 1 + Tc * (|f₀'| + 1) / 2) ?_ ?_ ?_
    · filter_upwards [hs_ev] with t _
      exact ((cont_exp_div_sq ((cont_sqrt_add (f₀ t)).div_const (kB * t))).mul
        (((continuous_pow 2).add continuous_const).sub continuous_const)).continuousOn
    · filter_upwards [hs_ev] with t ht ξ hξ
      rw [uIoc_of_le hb.le] at hξ
      have ht0 : 0 < t := lt_trans (half_pos hTc) ht.1
      have hξ2 : ξ ^ 2 ≤ b ^ 2 := by nlinarith [hξ.1, hξ.2]
      have hfac : |ξ ^ 2 + f₀ t - t * deriv f₀ t / 2| ≤ b ^ 2 + 1 + Tc * (|f₀'| + 1) / 2 := by
        refine (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (sq_nonneg _)]; exact hξ2)
            ht.2.2.1)) ?_)
        rw [abs_div, abs_mul, abs_of_pos ht0, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (mul_le_mul ht.2.1.le ht.2.2.2 (abs_nonneg _) hTc.le)
          zero_le_two
      rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) (pow_pos (one_add_exp_pos _) 2))]
      exact (mul_le_mul_of_nonneg_right (exp_div_sq_le_one _) (abs_nonneg _)).trans
        ((one_mul _).trans_le hfac)
    · intro ξ hξ
      rw [uIoc_of_le hb.le] at hξ
      have hE : Tendsto (fun t ↦ Real.sqrt (ξ ^ 2 + f₀ t)) (𝓝[<] Tc) (𝓝 ξ) := by
        have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := ξ ^ 2)).add hf_lim)
        rwa [add_zero, Real.sqrt_sq hξ.1.le] at hsq
      have harg := hE.div (tendsto_const_nhds.mul hT_lim) (mul_ne_zero hk.ne' hTc.ne')
      have hker := (Real.continuous_exp.continuousAt.tendsto.comp harg).div
        (((tendsto_const_nhds (x := (1 : ℝ))).add
          (Real.continuous_exp.continuousAt.tendsto.comp harg)).pow 2)
        (pow_ne_zero 2 (one_add_exp_pos _).ne')
      have hpoly : Tendsto (fun t ↦ ξ ^ 2 + f₀ t - t * deriv f₀ t / 2) (𝓝[<] Tc)
          (𝓝 (ξ ^ 2 - Tc * f₀' / 2)) := by
        simpa using (tendsto_const_nhds.add hf_lim).sub ((hT_lim.mul hd_lim).div_const 2)
      exact hker.mul hpoly
  have hcoef_lim : Tendsto (fun t ↦ 4 * N₀ / (kB * t ^ 3)) (𝓝[<] Tc)
      (𝓝 (4 * N₀ / (kB * Tc ^ 3))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul (hT_lim.pow 3))
      (mul_ne_zero hk.ne' (pow_ne_zero 3 hTc.ne'))
  have hlim_raw := (hcoef_lim.mul hI₁_lim).sub (hcoef_lim.mul hI₂_lim)
  have hftc : ∫ ξ in (0 : ℝ)..b, Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2 =
      kB * Tc * (1 / 2 - 1 / (1 + Real.exp (b / (kB * Tc)))) := by
    have hd : ∀ ξ ∈ uIcc 0 b, HasDerivAt (fun x ↦ -(kB * Tc) / (1 + Real.exp (x / (kB * Tc))))
        (Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2) ξ := fun ξ _ ↦ by
      have hu : HasDerivAt (fun x ↦ x / (kB * Tc)) (1 / (kB * Tc)) ξ := by
        simpa using (hasDerivAt_id ξ).div_const (kB * Tc)
      refine (((hu.exp.const_add 1).fun_inv (one_add_exp_pos _).ne').const_mul
        (-(kB * Tc))).congr_deriv ?_
      field_simp [hk.ne', hTc.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (cont_exp_div_sq (continuous_id.div_const (kB * Tc))).continuousOn.intervalIntegrable]
    simp only [zero_div, Real.exp_zero]; ring
  have hi1 := intervalIntegrable_xi_exp_div_sq kB ωD hPlanck Tc
  have hi2 : IntervalIntegrable (fun ξ ↦
      (Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2) *
        (ξ ^ 2 - Tc * f₀' / 2)) volume 0 b :=
    ((cont_exp_div_sq (continuous_id.div_const (kB * Tc))).mul
      ((continuous_pow 2).sub continuous_const)).continuousOn.intervalIntegrable
  have heq_lim :
      (4 * N₀ / (kB * Tc ^ 3)) * (∫ ξ in (0 : ℝ)..b,
          ξ ^ 2 * Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2) -
        (4 * N₀ / (kB * Tc ^ 3)) * (∫ ξ in (0 : ℝ)..b,
          (Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2) *
            (ξ ^ 2 - Tc * f₀' / 2)) =
      (N₀ * f₀' / Tc) * Real.tanh (b / (2 * kB * Tc)) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
    have hdiff : ∫ ξ in (0 : ℝ)..b,
          (ξ ^ 2 * Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2 -
            (Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2) *
              (ξ ^ 2 - Tc * f₀' / 2)) =
        (Tc * f₀' / 2) * ∫ ξ in (0 : ℝ)..b,
          Real.exp (ξ / (kB * Tc)) / (1 + Real.exp (ξ / (kB * Tc))) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
    have htanh := one_sub_two_div_one_add_exp_two_mul (b / (2 * kB * Tc))
    rw [(show 2 * (b / (2 * kB * Tc)) = b / (kB * Tc) by field_simp [hk.ne', hTc.ne'])] at htanh
    have hhalf : 1 / 2 - 1 / (1 + Real.exp (b / (kB * Tc))) =
        (1 / 2) * Real.tanh (b / (2 * kB * Tc)) := by rw [← htanh]; ring
    rw [hdiff, hftc, hhalf]
    field_simp [hk.ne', hTc.ne']; ring
  rwa [heq_lim] at hlim_raw

/-- Proposition 2.4 (Eq. (2.4)): in the `\varepsilon = 0` BCS-Bogoliubov
model, `f_0'(T_c) < 0` and the specific heat jump at `T_c` satisfies
`C_left - C_right = -N_0 f_0'(T_c) \tanh(\hbar \omega_D / (2 k_B T_c)) > 0`. -/
theorem proposition_specificheat {kB ωD hPlanck μ U₀ Tc : ℝ} {N : ℝ → ℝ}
    (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck) (hU : 0 < U₀)
    (hN : IsAdmissibleDOS ωD hPlanck μ N)
    (hTc_def : IsTransitionTemperature 0 kB ωD hPlanck (N 0) U₀ Tc) :
    criticalDerivZero kB ωD hPlanck Tc < 0 ∧
      ∃ f₀ : ℝ → ℝ,
        (∀ T ∈ Ioc 0 Tc, 0 ≤ f₀ T ∧ gapF 0 kB ωD hPlanck (N 0) U₀ Tc T (f₀ T) = 0) ∧
        f₀ Tc = 0 ∧
        HasDerivWithinAt f₀ (criticalDerivZero kB ωD hPlanck Tc) (Iic Tc) Tc ∧
        ∃ C_left C_right : ℝ,
          Tendsto (specificHeat (thermodynamicalPotential 0 kB ωD hPlanck μ N U₀ Tc f₀))
            (𝓝[<] Tc) (𝓝 C_left) ∧
          Tendsto (specificHeat (thermodynamicalPotential 0 kB ωD hPlanck μ N U₀ Tc f₀))
            (𝓝[>] Tc) (𝓝 C_right) ∧
          C_left - C_right = -(N 0) * criticalDerivZero kB ωD hPlanck Tc *
            Real.tanh (hbar hPlanck * ωD / (2 * kB * Tc)) ∧
          0 < C_left - C_right := by
  have hN0 : 0 < N 0 := hN.2.1
  have hTc : 0 < Tc := hTc_def.1
  have hcrit_neg : criticalDerivZero kB ωD hPlanck Tc < 0 := criticalDerivZero_neg hk hω hh hTc
  let f₀ : ℝ → ℝ := gapRootZero kB ωD hPlanck (N 0) U₀ Tc
  let Ω₀ : ℝ → ℝ := thermodynamicalPotential 0 kB ωD hPlanck μ N U₀ Tc f₀
  let ΩN : ℝ → ℝ := normalPotential 0 kB ωD hPlanck μ N Tc
  let δ₀ : ℝ → ℝ := gapPotentialDiff 0 kB ωD hPlanck (N 0) U₀ Tc f₀
  let C_right : ℝ := -Tc * iteratedDeriv 2 ΩN Tc
  let C_left : ℝ := C_right - N 0 * criticalDerivZero kB ωD hPlanck Tc *
    Real.tanh (hbar hPlanck * ωD / (2 * kB * Tc))
  refine ⟨hcrit_neg, f₀, fun T hT ↦ ⟨gapRootZero_nonneg hk hω hh hN0 hU hTc_def hT,
    gapF_gapRootZero hk hω hh hN0 hU hTc_def hT⟩,
    gapRootZero_Tc hk hω hh hN0 hU hTc_def,
    hasDerivWithinAt_gapRootZero_Tc hk hω hh hN0 hU hTc_def, C_left, C_right, ?_, ?_, ?_, ?_⟩
  · have h_eq_left : ∀ T ∈ Ioo 0 Tc, specificHeat Ω₀ T =
        -T * (iteratedDeriv 2 ΩN T + deltaZeroSecondDeriv kB ωD hPlanck (N 0) f₀ T) := fun T hT ↦ by
      have hΩ₀_ev : Ω₀ =ᶠ[𝓝 T] fun t ↦ ΩN t + δ₀ t :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hT) fun t ht ↦ by
          dsimp [Ω₀, ΩN, δ₀]; rw [thermodynamicalPotential_of_le ht.2.le, superPotential_def]
      have hderiv_ev : deriv (fun τ ↦ ΩN τ + δ₀ τ) =ᶠ[𝓝 T] fun t ↦ deriv ΩN t + deriv δ₀ t :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hT) fun t ht ↦ by
          have hN_d := hasDerivAt_normalPotential (ε := 0) (Tc := Tc) hk hω hh ht.1 hN
          have hδ_d := hasDerivAt_gapPotentialDiffZero hk hω hh hN0 hU hTc_def ht
          rw [← hN_d.deriv] at hN_d; rw [← hδ_d.deriv] at hδ_d
          exact (hN_d.fun_add hδ_d).deriv
      have hN_dd := hasDerivAt_deriv_normalPotential (ε := 0) (Tc := Tc) hk hω hh hT.1 hN
      rw [← iteratedDeriv_two_normalPotential hk hω hh hT.1 hN] at hN_dd
      have hsum_dd := (hN_dd.fun_add
        (hasDerivAt_deriv_gapPotentialDiffZero hk hω hh hN0 hU hTc_def hT)).congr_of_eventuallyEq
        hderiv_ev
      rw [specificHeat_def, (hΩ₀_ev.iteratedDeriv 2).eq_of_nhds,
        iteratedDeriv_succ, iteratedDeriv_one, hsum_dd.deriv]
    have hΩN_lim : Tendsto (iteratedDeriv 2 ΩN) (𝓝[<] Tc) (𝓝 (iteratedDeriv 2 ΩN Tc)) :=
      ((continuousOn_deriv2_normalPotential hk hω hh hN).continuousAt
        (isOpen_Ioi.mem_nhds hTc)).tendsto.mono_left nhdsWithin_le_nhds
    have hT_lim : Tendsto (fun T : ℝ ↦ -T) (𝓝[<] Tc) (𝓝 (-Tc)) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_neg.continuousAt.tendsto
    have hprod := hT_lim.mul (hΩN_lim.add (tendsto_deltaZeroSecondDeriv hk hω hh hN0 hU hTc_def))
    have hC_eq : -Tc * (iteratedDeriv 2 ΩN Tc +
        (N 0 * criticalDerivZero kB ωD hPlanck Tc / Tc) *
          Real.tanh (hbar hPlanck * ωD / (2 * kB * Tc))) = C_left := by
      dsimp [C_left, C_right]; field_simp [hTc.ne']; ring
    rw [hC_eq] at hprod
    exact hprod.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hTc) fun T hT ↦
      (h_eq_left T hT).symm)
  · have h_eq_right : ∀ T ∈ Ioi Tc, specificHeat Ω₀ T = -T * iteratedDeriv 2 ΩN T := fun T hT ↦ by
      have hΩ₀_ev : Ω₀ =ᶠ[𝓝 T] ΩN :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hT) fun _ ht ↦
          thermodynamicalPotential_of_gt ht
      rw [specificHeat_def, (hΩ₀_ev.iteratedDeriv 2).eq_of_nhds]
    have hΩN_lim : Tendsto (iteratedDeriv 2 ΩN) (𝓝[>] Tc) (𝓝 (iteratedDeriv 2 ΩN Tc)) :=
      ((continuousOn_deriv2_normalPotential hk hω hh hN).continuousAt
        (isOpen_Ioi.mem_nhds hTc)).tendsto.mono_left nhdsWithin_le_nhds
    have hT_lim : Tendsto (fun T : ℝ ↦ -T) (𝓝[>] Tc) (𝓝 (-Tc)) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_neg.continuousAt.tendsto
    exact (hT_lim.mul hΩN_lim).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun T hT ↦ (h_eq_right T hT).symm)
  · dsimp [C_left, C_right]; ring
  · dsimp [C_left, C_right]
    have hb : 0 < hbar hPlanck * ωD / (2 * kB * Tc) :=
      div_pos (mul_pos (hbar_pos hh) hω) (by positivity)
    have htanh : 0 < Real.tanh (hbar hPlanck * ωD / (2 * kB * Tc)) := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono hb
    nlinarith [mul_pos hN0 htanh, neg_pos.mpr hcrit_neg]

/-! ### 3. Joint non-vacuity witness for `\varepsilon = 0` -/

private noncomputable def zeroWitnessIntegral : ℝ :=
  ∫ η in (0 : ℝ)..(1 / 2 : ℝ), Real.tanh η / η

private noncomputable def zeroWitnessDOS (ξ : ℝ) : ℝ :=
  1 + Real.sqrt (max ξ 0)

/-- Joint non-vacuity of the `\varepsilon = 0` hypotheses of Proposition 2.4:
there exist positive constants `k_B, \omega_D, h, \mu, U_0, T_c` and a non-constant admissible
density of states `N` satisfying `\hbar \omega_D \leq \mu`, `IsAdmissibleDOS \omega_D h \mu N`,
and `IsTransitionTemperature 0 k_B \omega_D h (N 0) U_0 T_c`. -/
theorem zero_cutoff_hypotheses_nonvacuous :
    ∃ (kB ωD hPlanck μ U₀ Tc : ℝ) (N : ℝ → ℝ),
      0 < kB ∧ 0 < ωD ∧ 0 < hPlanck ∧ 0 < μ ∧ 0 < U₀ ∧ 0 < Tc ∧
      hbar hPlanck * ωD ≤ μ ∧ IsAdmissibleDOS ωD hPlanck μ N ∧
      IsTransitionTemperature 0 kB ωD hPlanck (N 0) U₀ Tc := by
  have hint_eq : zeroWitnessIntegral = ∫ η in (0 : ℝ)..(1 / 2 : ℝ), tanhDiv η := by
    rw [zeroWitnessIntegral]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun η hη ↦ ?_)
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hη
    exact (tanhDiv_of_ne_zero hη.1.ne').symm
  have hint_pos : 0 < zeroWitnessIntegral := by
    rw [hint_eq]
    exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2)
      contDiff_tanhDiv.continuous.continuousOn (fun η _ ↦ (tanhDiv_pos η).le)
      ⟨0, left_mem_Icc.mpr (by norm_num), tanhDiv_pos 0⟩
  let U₀ : ℝ := 1 / zeroWitnessIntegral
  have hhbar : hbar (2 * Real.pi) = 1 := by
    rw [hbar_def, div_self (mul_pos zero_lt_two Real.pi_pos).ne']
  have hN0 : zeroWitnessDOS 0 = 1 := by simp [zeroWitnessDOS]
  have hN_cont : Continuous zeroWitnessDOS :=
    continuous_const.add ((continuous_id.max continuous_const).sqrt)
  have hN_bigO : zeroWitnessDOS =O[atTop] Real.sqrt := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
    have hsqrt_ge : 1 ≤ Real.sqrt ξ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hξ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, zeroWitnessDOS, max_eq_left (zero_le_one.trans hξ),
      abs_of_nonneg (by linarith [Real.sqrt_nonneg ξ]), abs_of_nonneg (Real.sqrt_nonneg ξ)]
    linarith
  have hN_adm : IsAdmissibleDOS 1 (2 * Real.pi) 2 zeroWitnessDOS := by
    rw [isAdmissibleDOS_def]
    exact ⟨fun ξ _ ↦ by dsimp [zeroWitnessDOS]; linarith [Real.sqrt_nonneg (max ξ 0)],
      by rw [hN0]; norm_num, hN_cont.intervalIntegrable _ _,
      hN_cont.locallyIntegrable.locallyIntegrableOn _, hN_bigO⟩
  have hTc_def : IsTransitionTemperature 0 1 1 (2 * Real.pi) (zeroWitnessDOS 0) U₀ 1 := by
    rw [isTransitionTemperature_def]
    exact ⟨by norm_num, by
      rw [hN0, mul_one, show U₀ = 1 / zeroWitnessIntegral from rfl, one_div_one_div, hhbar,
        show (1 : ℝ) * 1 / (2 * 1 * 1) = 1 / 2 by norm_num]; rfl⟩
  exact ⟨1, 1, 2 * Real.pi, 2, U₀, 1, zeroWitnessDOS, by norm_num, by norm_num,
    mul_pos zero_lt_two Real.pi_pos, by norm_num, div_pos one_pos hint_pos, by norm_num,
    by rw [hhbar]; norm_num, hN_adm, hTc_def⟩

end Papers.arxiv_0808_3438
