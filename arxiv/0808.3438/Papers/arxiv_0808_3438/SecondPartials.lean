/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_0808_3438.Defs
public import Papers.arxiv_0808_3438.AuxiliaryHyperbolic
public import Papers.arxiv_0808_3438.FirstPartials
public import Papers.arxiv_0808_3438.GapContinuity

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Second-Order Partial Derivatives and `C^2` Regularity of the BCS Gap Function `F`

This module formalizes Section 4 (Lemma 4.1, Lemma 4.2, Lemma 4.3) of Watanabe
(`arXiv:0808.3438v1`): properties of the auxiliary function `G`, existence and explicit integral
formulas for all four second-order partial derivatives of `F` on `W₁`, equality of the mixed
partials `\partial_Y \partial_T F = \partial_T \partial_Y F`, continuity of the second-order
partials on `W₁`, and `C^2` regularity of `F` on `W₁`.

## Main declarations

* `Papers.«arxiv-0808.3438».lemma_cgproperty`: packaged statement of Lemma 4.1.
* `Papers.«arxiv-0808.3438».hasDerivAt_partialFst_fst_gapF`,
  `Papers.«arxiv-0808.3438».partialFst_partialFst_gapF`: `\partial^2 F / \partial T^2`.
* `Papers.«arxiv-0808.3438».hasDerivAt_partialFst_snd_gapF`,
  `Papers.«arxiv-0808.3438».partialSnd_partialFst_gapF`: `\partial_Y (\partial_T F)`.
* `Papers.«arxiv-0808.3438».hasDerivAt_partialSnd_fst_gapF`,
  `Papers.«arxiv-0808.3438».partialFst_partialSnd_gapF`: `\partial_T (\partial_Y F)`.
* `Papers.«arxiv-0808.3438».partialSnd_partialFst_eq_partialFst_partialSnd_gapF`: equality of
  mixed second-order partial derivatives (Lemma 4.2).
* `Papers.«arxiv-0808.3438».hasDerivAt_partialSnd_snd_gapF`,
  `Papers.«arxiv-0808.3438».partialSnd_partialSnd_gapF`: `\partial^2 F / \partial Y^2`
  (Eq. (4.2), Lemma 4.2).
* `Papers.«arxiv-0808.3438».continuousOn_partialFst_partialFst_gapF_W₁`,
  `Papers.«arxiv-0808.3438».continuousOn_partialSnd_partialFst_gapF_W₁`,
  `Papers.«arxiv-0808.3438».continuousOn_partialFst_partialSnd_gapF_W₁`,
  `Papers.«arxiv-0808.3438».continuousOn_partialSnd_partialSnd_gapF_W₁`,
  `Papers.«arxiv-0808.3438».contDiffOn_two_gapF_W₁`: Lemma 4.3 (`F` is `C^2` on `W₁`).

## Source correspondence

* `main.tex` §4 (Lemma 4.1, Lemma 4.2, Eq. (4.2),
  Lemma 4.3).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_0808_3438

/-! ### 1. Auxiliary function `G` (Lemma 4.1) and private helpers -/

/-- Lemma 4.1: `G` (`auxBigG`) is `C^1` on `[0, \infty)` and satisfies
`g'(\eta) = -\eta G(\eta)`, `G'(0) = 0`, `\lim_{\eta \to \infty} G(\eta) = 0`, and
`\lim_{\eta \to \infty} G'(\eta) = 0`. -/
theorem lemma_cgproperty :
    ContDiffOn ℝ 1 auxBigG (Ici 0) ∧
      (∀ η, deriv auxG η = -η * auxBigG η) ∧
      deriv auxBigG 0 = 0 ∧
      Tendsto auxBigG atTop (𝓝 0) ∧
      Tendsto (deriv auxBigG) atTop (𝓝 0) :=
  ⟨contDiff_auxBigG.contDiffOn.of_le (by simp), deriv_auxG_eq, deriv_auxBigG_zero,
    tendsto_auxBigG_atTop, tendsto_deriv_auxBigG_atTop⟩

private lemma cosh_lower_bound {x : ℝ} : 1 ≤ Real.cosh x ^ 2 := by
  simpa using sq_le_sq' (by linarith [Real.one_le_cosh x]) (Real.one_le_cosh x)

private lemma hasDerivAt_inv_cosh_sq (x : ℝ) :
    HasDerivAt (fun u ↦ 1 / Real.cosh u ^ 2) (-2 * Real.tanh x / Real.cosh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hp : HasDerivAt (fun u ↦ Real.cosh u ^ 2) (2 * Real.cosh x * Real.sinh x) x := by
    simpa [pow_one] using (Real.hasDerivAt_cosh x).fun_pow 2
  have h1 : HasDerivAt (fun u ↦ 1 / Real.cosh u ^ 2)
      (-(2 * Real.cosh x * Real.sinh x) / (Real.cosh x ^ 2) ^ 2) x := by
    simpa only [one_div] using hp.fun_inv (pow_ne_zero 2 hcosh)
  refine h1.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh]

private lemma abs_mul_tanh_div_cosh_sq_le_one {u : ℝ} (hu : 0 ≤ u) :
    |u * Real.tanh u / Real.cosh u ^ 2| ≤ 1 := by
  have ht0 : 0 ≤ Real.tanh u := Real.tanh_nonneg hu
  have ht1 : Real.tanh u ≤ 1 := (Real.tanh_lt_one u).le
  have huc : u ≤ Real.cosh u := (Real.self_le_sinh_iff.mpr hu).trans (Real.sinh_lt_cosh u).le
  have hc1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
  have huc2 : u ≤ Real.cosh u ^ 2 := by
    calc u ≤ Real.cosh u := huc
      _ = Real.cosh u * 1 := (mul_one _).symm
      _ ≤ Real.cosh u * Real.cosh u := mul_le_mul_of_nonneg_left hc1 (Real.cosh_pos u).le
      _ = Real.cosh u ^ 2 := (sq _).symm
  rw [abs_of_nonneg (by positivity), div_le_one (sq_pos_of_pos (Real.cosh_pos u))]
  calc u * Real.tanh u ≤ u * 1 := mul_le_mul_of_nonneg_left ht1 hu
    _ = u := mul_one u
    _ ≤ Real.cosh u ^ 2 := huc2

private lemma abs_tanhDiv_div_cosh_sq_le_one (u : ℝ) :
    |tanhDiv u / Real.cosh u ^ 2| ≤ 1 := by
  have hpos : 0 < tanhDiv u := tanhDiv_pos u
  rw [abs_of_nonneg (by positivity)]
  calc tanhDiv u / Real.cosh u ^ 2
      ≤ tanhDiv u / 1 := div_le_div_of_nonneg_left hpos.le zero_lt_one cosh_lower_bound
    _ = tanhDiv u := div_one _
    _ ≤ 1 := tanhDiv_le_one u

private lemma isOpen_domainW₁ {ωD hPlanck N₀ U₀ Tc : ℝ} :
    IsOpen (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
  have heq : domainW₁ ωD hPlanck N₀ U₀ Tc =
      { p : ℝ × ℝ | (0 < p.1 ∧ p.1 < Tc) ∧
        (0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) } := by
    ext p; rw [mem_domainW₁]; simp [and_assoc]
  rw [heq]
  exact ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))

private lemma eta_continuous_xi {kB T Y : ℝ} :
    Continuous (fun ξ : ℝ ↦ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) :=
  (((continuous_pow 2).add continuous_const).sqrt).div_const (2 * kB * T)

private lemma eta_continuousAt_prod {kB ξ : ℝ} {p : ℝ × ℝ} (hk : 0 < kB) (hp1 : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) p :=
  (continuousAt_const.add continuous_snd.continuousAt).sqrt.div
    (continuousAt_const.mul continuous_fst.continuousAt) (by positivity)

private lemma cont_inv_cosh_sq_eta {kB T Y : ℝ} :
    Continuous (fun ξ : ℝ ↦ 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) :=
  continuous_const.div ((Real.continuous_cosh.comp eta_continuous_xi).pow 2)
    fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'

private lemma cont_eta_mul_tanh_div_cosh_sq {kB T Y : ℝ} :
    Continuous (fun ξ : ℝ ↦ (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
      Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
        Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) :=
  (eta_continuous_xi.mul (Real.continuous_tanh.comp eta_continuous_xi)).div
    ((Real.continuous_cosh.comp eta_continuous_xi).pow 2)
    fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'

private lemma cont_tanhDiv_div_cosh_sq_eta {kB T Y : ℝ} :
    Continuous (fun ξ : ℝ ↦ tanhDiv (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
      Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) :=
  (contDiff_tanhDiv.continuous.comp eta_continuous_xi).div
    ((Real.continuous_cosh.comp eta_continuous_xi).pow 2)
    fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'

/-! ### 2. Second-order partial derivatives (Lemma 4.2) -/

/-- Differentiability of `T ↦ \partial_T F(T, Y)` for `T > 0`, `Y ≥ 0` (Lemma 4.2). -/
theorem hasDerivAt_partialFst_fst_gapF {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 ≤ Y) :
    HasDerivAt
      (fun t ↦ partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (t, Y))
      ((1 / (kB * T ^ 3)) *
        ((∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) -
          ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
              Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
                Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2))
      T := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  set s : Set ℝ := Ioo (T / 2) (2 * T)
  have hs : s ∈ 𝓝 T := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hT, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    (2 / t) * ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) *
      Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) /
        Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2)
  have hdiff : ∀ t ∈ s, ∀ ξ ∈ uIcc a b, HasDerivAt (fun τ ↦ Φ τ ξ) (Φ' t ξ) t := by
    intro t ht ξ _
    have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
    have hd_arg : HasDerivAt (fun τ ↦ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * τ))
        (-(Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t ^ 2))) t := by
      convert ((hasDerivAt_inv ht0.ne').const_mul (Real.sqrt (ξ ^ 2 + Y) / (2 * kB))) using 1
      · ext τ; ring
      · ring
    refine ((hasDerivAt_inv_cosh_sq _).comp t hd_arg).congr_deriv ?_
    dsimp [Φ']
    have hcosh : Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hk.ne', ht0.ne', hcosh]
  have hΦ_meas : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (Φ t) (volume.restrict (Ι a b)) :=
    Filter.Eventually.of_forall fun _ ↦ cont_inv_cosh_sq_eta.aestronglyMeasurable
  have hΦ_int : IntervalIntegrable (Φ T) volume a b :=
    cont_inv_cosh_sq_eta.intervalIntegrable a b
  have hΦ'_meas : AEStronglyMeasurable (Φ' T) (volume.restrict (Ι a b)) :=
    (continuous_const.mul cont_eta_mul_tanh_div_cosh_sq).aestronglyMeasurable
  let M : ℝ := 2 / (T / 2)
  have h_bound : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ t ∈ s, ‖Φ' t ξ‖ ≤ M := by
    filter_upwards with ξ _ t ht
    have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
    have hη_nonneg : 0 ≤ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t) := by positivity
    change |(2 / t) * ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) *
      Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) /
        Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2)| ≤ M
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / t)]
    calc (2 / t) * |(Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) *
          Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) /
            Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2|
        ≤ (2 / t) * 1 :=
          mul_le_mul_of_nonneg_left (abs_mul_tanh_div_cosh_sq_le_one hη_nonneg) (by positivity)
      _ = 2 / t := mul_one _
      _ ≤ 2 / (T / 2) := by gcongr; exact ht.1.le
  have hI1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) hs hΦ_meas hΦ_int hΦ'_meas h_bound intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ hξ t ht ↦ hdiff t ht ξ (uIoc_subset_uIcc hξ))).2
  have hcoef : HasDerivAt (fun t : ℝ ↦ -(1 / (2 * kB * t ^ 2))) (1 / (kB * T ^ 3)) T := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * T) T := by
      simpa using (hasDerivAt_id T).fun_pow 2
    have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * T) / (T ^ 2) ^ 2) T :=
      hp.inv (pow_ne_zero 2 hT.ne')
    have hmul := hinv.const_mul (-(1 / (2 * kB)))
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · ring
    · field_simp [hk.ne', hT.ne']
  have hprod := hcoef.mul hI1
  have hcongr : (fun t ↦ partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (t, Y))
      =ᶠ[𝓝 T] fun t ↦ -(1 / (2 * kB * t ^ 2)) * ∫ ξ in a..b, Φ t ξ := by
    filter_upwards [hs] with t ht
    exact partialFst_gapF_of_mem hε hk hN hU hTc hsmall (lt_trans (half_pos hT) ht.1) hY
  refine hprod.congr_of_eventuallyEq hcongr |>.congr_deriv ?_
  have hint_eq : ∫ ξ in a..b, Φ' T ξ =
      (2 / T) * ∫ ξ in a..b,
        (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
          Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
            Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
  rw [hint_eq]
  set J₁ : ℝ := ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2
  set J₂ : ℝ := ∫ ξ in a..b,
    (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
      Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
        Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2
  change 1 / (kB * T ^ 3) * J₁ + -(1 / (2 * kB * T ^ 2)) * (2 / T * J₂) =
    1 / (kB * T ^ 3) * (J₁ - J₂)
  field_simp [hk.ne', hT.ne']
  ring

/-- Formula for `\partial^2 F / \partial T^2` at `T > 0`, `Y ≥ 0` (Lemma 4.2). -/
theorem partialFst_partialFst_gapF {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 ≤ Y) :
    partialFst (partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)) (T, Y) =
      (1 / (kB * T ^ 3)) *
        ((∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            1 / Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) -
          ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
            (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
              Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
                Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) :=
  (hasDerivAt_partialFst_fst_gapF hε hk hN hU hTc hsmall hT hY).deriv

/-- Differentiability of `Y ↦ \partial_T F(T, Y)` for `T > 0`, `Y > 0` (Lemma 4.2). -/
theorem hasDerivAt_partialFst_snd_gapF {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 < Y) :
    HasDerivAt
      (fun y ↦ partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (T, y))
      ((1 / ((2 * kB * T) ^ 3 * T)) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
            ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
              Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2))
      Y := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  set s : Set ℝ := Ioo (Y / 2) (2 * Y)
  have hs : s ∈ 𝓝 Y := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hY, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun y ξ ↦ 1 / Real.cosh (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) ^ 2
  let Φ' : ℝ → ℝ → ℝ := fun y ξ ↦
    -(1 / (2 * kB * T) ^ 2) *
      (tanhDiv (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) /
        Real.cosh (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) ^ 2)
  have hdiff : ∀ y ∈ s, ∀ ξ ∈ uIcc a b, HasDerivAt (fun w ↦ Φ w ξ) (Φ' y ξ) y := by
    intro y hy ξ _
    have hy0 : 0 < y := lt_trans (half_pos hY) hy.1
    have hrad : 0 < ξ ^ 2 + y := by positivity
    have hr : 0 < Real.sqrt (ξ ^ 2 + y) := Real.sqrt_pos.mpr hrad
    have hη_ne : Real.sqrt (ξ ^ 2 + y) / (2 * kB * T) ≠ 0 := div_ne_zero hr.ne' (by positivity)
    have hd_sum : HasDerivAt (fun w ↦ ξ ^ 2 + w) 1 y := by
      simpa using (hasDerivAt_id y).const_add (ξ ^ 2)
    have hd_eta : HasDerivAt (fun w ↦ Real.sqrt (ξ ^ 2 + w) / (2 * kB * T))
        (1 / (2 * Real.sqrt (ξ ^ 2 + y)) / (2 * kB * T)) y :=
      (hd_sum.sqrt hrad.ne').div_const (2 * kB * T)
    refine ((hasDerivAt_inv_cosh_sq _).comp y hd_eta).congr_deriv ?_
    dsimp [Φ']
    rw [tanhDiv_of_ne_zero hη_ne]
    have hcosh : Real.cosh (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hr.ne', hk.ne', hT.ne', hcosh]
  have hΦ_meas : ∀ᶠ y in 𝓝 Y, AEStronglyMeasurable (Φ y) (volume.restrict (Ι a b)) :=
    Filter.Eventually.of_forall fun _ ↦ cont_inv_cosh_sq_eta.aestronglyMeasurable
  have hΦ_int : IntervalIntegrable (Φ Y) volume a b :=
    cont_inv_cosh_sq_eta.intervalIntegrable a b
  have hΦ'_meas : AEStronglyMeasurable (Φ' Y) (volume.restrict (Ι a b)) :=
    (continuous_const.mul cont_tanhDiv_div_cosh_sq_eta).aestronglyMeasurable
  let M : ℝ := 1 / (2 * kB * T) ^ 2
  have h_bound : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ y ∈ s, ‖Φ' y ξ‖ ≤ M := by
    filter_upwards with ξ _ y _
    change |-(1 / (2 * kB * T) ^ 2) *
      (tanhDiv (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) /
        Real.cosh (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) ^ 2)| ≤ M
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * kB * T) ^ 2)]
    calc (1 / (2 * kB * T) ^ 2) *
          |tanhDiv (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) /
            Real.cosh (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T)) ^ 2|
        ≤ (1 / (2 * kB * T) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (abs_tanhDiv_div_cosh_sq_le_one _) (by positivity)
      _ = M := mul_one _
  have hI1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) hs hΦ_meas hΦ_int hΦ'_meas h_bound intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ hξ y hy ↦ hdiff y hy ξ (uIoc_subset_uIcc hξ))).2
  have hmul := hI1.const_mul (-(1 / (2 * kB * T ^ 2)))
  have hcongr : (fun y ↦ partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (T, y))
      =ᶠ[𝓝 Y] fun y ↦ -(1 / (2 * kB * T ^ 2)) * ∫ ξ in a..b, Φ y ξ := by
    filter_upwards [hs] with y hy
    exact partialFst_gapF_of_mem hε hk hN hU hTc hsmall hT (lt_trans (half_pos hY) hy.1).le
  refine hmul.congr_of_eventuallyEq hcongr |>.congr_deriv ?_
  have hint_eq : ∫ ξ in a..b, Φ' Y ξ =
      -(1 / (2 * kB * T) ^ 2) *
        ∫ ξ in a..b,
          Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
            ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
              Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    have hr : 0 < Real.sqrt (ξ ^ 2 + Y) :=
      Real.sqrt_pos.mpr (integrand_arg_pos hε hk hTc hξ hY.le hab)
    have hη_ne : Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T) ≠ 0 := div_ne_zero hr.ne' (by positivity)
    dsimp [Φ']
    rw [tanhDiv_of_ne_zero hη_ne, div_div]
  rw [hint_eq]
  set J : ℝ := ∫ ξ in a..b,
    Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
      ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
        Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2)
  change -(1 / (2 * kB * T ^ 2)) * (-(1 / (2 * kB * T) ^ 2) * J) =
    1 / ((2 * kB * T) ^ 3 * T) * J
  field_simp [hk.ne', hT.ne']

/-- Formula for `\partial_Y (\partial_T F)` at `T > 0`, `Y > 0` (Lemma 4.2). -/
theorem partialSnd_partialFst_gapF {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 < Y) :
    partialSnd (partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)) (T, Y) =
      (1 / ((2 * kB * T) ^ 3 * T)) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
            ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
              Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) :=
  (hasDerivAt_partialFst_snd_gapF hε hk hN hU hTc hsmall hT hY).deriv

/-- Differentiability of `T ↦ \partial_Y F(T, Y)` for `T > 0`, `Y ≥ 0` (Lemma 4.2). -/
theorem hasDerivAt_partialSnd_fst_gapF {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 ≤ Y) :
    HasDerivAt
      (fun t ↦ partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (t, Y))
      ((1 / ((2 * kB * T) ^ 3 * T)) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
            ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
              Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2))
      T := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have ha_pos : 0 < a := by positivity
  set s : Set ℝ := Ioo (T / 2) (2 * T)
  have hs : s ∈ 𝓝 T := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hT, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun t ξ ↦ auxG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t))
  let Φ' : ℝ → ℝ → ℝ := fun t ξ ↦
    (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) ^ 2 *
      auxBigG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)) / t
  have hdiff : ∀ t ∈ s, ∀ ξ ∈ uIcc a b, HasDerivAt (fun τ ↦ Φ τ ξ) (Φ' t ξ) t := by
    intro t ht ξ _
    have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
    have hd_arg : HasDerivAt (fun τ ↦ Real.sqrt (ξ ^ 2 + Y) / (2 * kB * τ))
        (-(Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t ^ 2))) t := by
      convert ((hasDerivAt_inv ht0.ne').const_mul (Real.sqrt (ξ ^ 2 + Y) / (2 * kB))) using 1
      · ext τ; ring
      · ring
    refine ((hasDerivAt_auxG _).comp t hd_arg).congr_deriv ?_
    dsimp [Φ']
    field_simp [hk.ne', ht0.ne']
  have hΦ_meas : ∀ᶠ t in 𝓝 T, AEStronglyMeasurable (Φ t) (volume.restrict (Ι a b)) :=
    Filter.Eventually.of_forall fun _ ↦
      (contDiff_auxG.continuous.comp eta_continuous_xi).aestronglyMeasurable
  have hΦ_int : IntervalIntegrable (Φ T) volume a b :=
    (contDiff_auxG.continuous.comp eta_continuous_xi).intervalIntegrable a b
  have hΦ'_meas : AEStronglyMeasurable (Φ' T) (volume.restrict (Ι a b)) :=
    (((eta_continuous_xi.pow 2).mul
      (contDiff_auxBigG.continuous.comp eta_continuous_xi)).div_const T).aestronglyMeasurable
  obtain ⟨C, _, hC⟩ := exists_bound_deriv_auxG
  let M : ℝ := (Real.sqrt (b ^ 2 + Y) / (2 * kB * (T / 2) ^ 2)) * C
  have h_bound : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ t ∈ s, ‖Φ' t ξ‖ ≤ M := by
    filter_upwards with ξ hξ t ht
    have ht0 : 0 < t := lt_trans (half_pos hT) ht.1
    have hξu : ξ ∈ uIcc a b := uIoc_subset_uIcc hξ
    rw [uIcc_of_le hab] at hξu
    have hξ_sq : ξ ^ 2 ≤ b ^ 2 := by nlinarith [ha_pos, hξu.1, hξu.2]
    set η : ℝ := Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t)
    have hη0 : 0 ≤ η := by positivity
    have hrew : Φ' t ξ = -(η / t) * deriv auxG η := by
      dsimp [Φ']; rw [deriv_auxG_eq η]; ring
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ η / t)]
    have hηt_le : η / t ≤ Real.sqrt (b ^ 2 + Y) / (2 * kB * (T / 2) ^ 2) := by
      have hsq_le : Real.sqrt (ξ ^ 2 + Y) ≤ Real.sqrt (b ^ 2 + Y) :=
        Real.sqrt_le_sqrt (by linarith)
      calc η / t = Real.sqrt (ξ ^ 2 + Y) / (2 * kB * t ^ 2) := by dsimp [η]; ring
        _ ≤ Real.sqrt (b ^ 2 + Y) / (2 * kB * (T / 2) ^ 2) := by gcongr; exact ht.1.le
    exact mul_le_mul hηt_le (hC η hη0) (abs_nonneg _) (by positivity)
  have hI2 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) hs hΦ_meas hΦ_int hΦ'_meas h_bound intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ hξ t ht ↦ hdiff t ht ξ (uIoc_subset_uIcc hξ))).2
  have hcoef : HasDerivAt (fun t : ℝ ↦ 1 / (2 * (2 * kB * t) ^ 3))
      (-(3 / (2 * (2 * kB * T) ^ 3 * T))) T := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * T ^ 2) T := by
      simpa using (hasDerivAt_id T).fun_pow 3
    have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 3)⁻¹) (-(3 * T ^ 2) / (T ^ 3) ^ 2) T :=
      hp.inv (pow_ne_zero 3 hT.ne')
    have hmul := hinv.const_mul (1 / (16 * kB ^ 3))
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · ring
    · field_simp [hk.ne', hT.ne']; ring
  have hprod := hcoef.mul hI2
  have hcongr : (fun t ↦ partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (t, Y))
      =ᶠ[𝓝 T] fun t ↦ (1 / (2 * (2 * kB * t) ^ 3)) * ∫ ξ in a..b, Φ t ξ := by
    filter_upwards [hs] with t ht
    exact partialSnd_gapF_of_mem hε hk hN hU hTc hsmall (lt_trans (half_pos hT) ht.1) hY
  refine hprod.congr_of_eventuallyEq hcongr |>.congr_deriv ?_
  have hint_td : IntervalIntegrable (fun ξ ↦
      Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
        ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
          Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2)) volume a b := by
    refine ((cont_tanhDiv_div_cosh_sq_eta (kB := kB) (T := T) (Y := Y)).continuousOn.congr
      fun ξ hξ ↦ ?_).intervalIntegrable
    have hr : 0 < Real.sqrt (ξ ^ 2 + Y) :=
      Real.sqrt_pos.mpr (integrand_arg_pos hε hk hTc hξ hY hab)
    have hη_ne : Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T) ≠ 0 := div_ne_zero hr.ne' (by positivity)
    rw [tanhDiv_of_ne_zero hη_ne, div_div]
  have hint_eq : ∫ ξ in a..b, Φ' T ξ =
      (3 / T) * (∫ ξ in a..b, Φ T ξ) +
        (2 / T) * ∫ ξ in a..b,
          Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
            ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
              Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hΦ_int.const_mul _) (hint_td.const_mul _)]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    have hr : 0 < Real.sqrt (ξ ^ 2 + Y) :=
      Real.sqrt_pos.mpr (integrand_arg_pos hε hk hTc hξ hY hab)
    have hη_ne : Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T) ≠ 0 := div_ne_zero hr.ne' (by positivity)
    dsimp [Φ, Φ']
    rw [auxBigG_of_ne_zero hη_ne]
    field_simp [hη_ne, hT.ne']
  rw [hint_eq]
  set J₁ : ℝ := ∫ ξ in a..b, Φ T ξ
  set J₂ : ℝ := ∫ ξ in a..b,
    Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
      ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
        Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2)
  change -(3 / (2 * (2 * kB * T) ^ 3 * T)) * J₁ +
      1 / (2 * (2 * kB * T) ^ 3) * (3 / T * J₁ + 2 / T * J₂) =
    1 / ((2 * kB * T) ^ 3 * T) * J₂
  field_simp [hk.ne', hT.ne']
  ring

/-- Formula for `\partial_T (\partial_Y F)` at `T > 0`, `Y ≥ 0` (Lemma 4.2). -/
theorem partialFst_partialSnd_gapF {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 ≤ Y) :
    partialFst (partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)) (T, Y) =
      (1 / ((2 * kB * T) ^ 3 * T)) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          Real.tanh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) /
            ((Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) *
              Real.cosh (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) ^ 2) :=
  (hasDerivAt_partialSnd_fst_gapF hε hk hN hU hTc hsmall hT hY).deriv

/-- Lemma 4.2 (mixed-partial symmetry):
`\partial_Y (\partial_T F) = \partial_T (\partial_Y F)` at every `(T, Y)` with `T > 0`, `Y > 0`
(in particular on `W₁`). -/
theorem partialSnd_partialFst_eq_partialFst_partialSnd_gapF {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 < Y) :
    partialSnd (partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)) (T, Y) =
      partialFst (partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)) (T, Y) := by
  rw [partialSnd_partialFst_gapF hε hk hN hU hTc hsmall hT hY,
    partialFst_partialSnd_gapF hε hk hN hU hTc hsmall hT hY.le]

/-- Differentiability of `Y ↦ \partial_Y F(T, Y)` for `T > 0`, `Y > 0` (Eq. (4.2),
Lemma 4.2). -/
theorem hasDerivAt_partialSnd_snd_gapF {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 < Y) :
    HasDerivAt
      (fun y ↦ partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (T, y))
      (-(1 / (4 * (2 * kB * T) ^ 5)) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          auxBigG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)))
      Y := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  set s : Set ℝ := Ioo (Y / 2) (2 * Y)
  have hs : s ∈ 𝓝 Y := IsOpen.mem_nhds isOpen_Ioo ⟨half_lt_self hY, by linarith⟩
  let Φ : ℝ → ℝ → ℝ := fun y ξ ↦ auxG (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T))
  let Φ' : ℝ → ℝ → ℝ := fun y ξ ↦
    -(1 / (2 * (2 * kB * T) ^ 2)) * auxBigG (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T))
  have hdiff : ∀ y ∈ s, ∀ ξ ∈ uIcc a b, HasDerivAt (fun w ↦ Φ w ξ) (Φ' y ξ) y := by
    intro y hy ξ _
    have hy0 : 0 < y := lt_trans (half_pos hY) hy.1
    have hrad : 0 < ξ ^ 2 + y := by positivity
    have hr : 0 < Real.sqrt (ξ ^ 2 + y) := Real.sqrt_pos.mpr hrad
    have hd_sum : HasDerivAt (fun w ↦ ξ ^ 2 + w) 1 y := by
      simpa using (hasDerivAt_id y).const_add (ξ ^ 2)
    have hd_eta : HasDerivAt (fun w ↦ Real.sqrt (ξ ^ 2 + w) / (2 * kB * T))
        (1 / (2 * Real.sqrt (ξ ^ 2 + y)) / (2 * kB * T)) y :=
      (hd_sum.sqrt hrad.ne').div_const (2 * kB * T)
    refine ((hasDerivAt_auxG _).comp y hd_eta).congr_deriv ?_
    dsimp [Φ']
    field_simp [hr.ne', hk.ne', hT.ne']
  have hΦ_meas : ∀ᶠ y in 𝓝 Y, AEStronglyMeasurable (Φ y) (volume.restrict (Ι a b)) :=
    Filter.Eventually.of_forall fun _ ↦
      (contDiff_auxG.continuous.comp eta_continuous_xi).aestronglyMeasurable
  have hΦ_int : IntervalIntegrable (Φ Y) volume a b :=
    (contDiff_auxG.continuous.comp eta_continuous_xi).intervalIntegrable a b
  have hΦ'_meas : AEStronglyMeasurable (Φ' Y) (volume.restrict (Ι a b)) :=
    (continuous_const.mul
      (contDiff_auxBigG.continuous.comp eta_continuous_xi)).aestronglyMeasurable
  obtain ⟨C, _, hC⟩ := exists_bound_auxBigG
  let M : ℝ := (1 / (2 * (2 * kB * T) ^ 2)) * C
  have h_bound : ∀ᵐ ξ ∂volume, ξ ∈ Ι a b → ∀ y ∈ s, ‖Φ' y ξ‖ ≤ M := by
    filter_upwards with ξ _ y _
    change |-(1 / (2 * (2 * kB * T) ^ 2)) * auxBigG (Real.sqrt (ξ ^ 2 + y) / (2 * kB * T))| ≤ M
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * (2 * kB * T) ^ 2))]
    exact mul_le_mul_of_nonneg_left (hC _ (by positivity)) (by positivity)
  have hI2 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) hs hΦ_meas hΦ_int hΦ'_meas h_bound intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ hξ y hy ↦ hdiff y hy ξ (uIoc_subset_uIcc hξ))).2
  have hmul := hI2.const_mul (1 / (2 * (2 * kB * T) ^ 3))
  have hcongr : (fun y ↦ partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2) (T, y))
      =ᶠ[𝓝 Y] fun y ↦ (1 / (2 * (2 * kB * T) ^ 3)) * ∫ ξ in a..b, Φ y ξ := by
    filter_upwards [hs] with y hy
    exact partialSnd_gapF_of_mem hε hk hN hU hTc hsmall hT (lt_trans (half_pos hY) hy.1).le
  refine hmul.congr_of_eventuallyEq hcongr |>.congr_deriv ?_
  have hint_eq : ∫ ξ in a..b, Φ' Y ξ =
      -(1 / (2 * (2 * kB * T) ^ 2)) *
        ∫ ξ in a..b, auxBigG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) := by
    rw [← intervalIntegral.integral_const_mul]
  rw [hint_eq]
  set J : ℝ := ∫ ξ in a..b, auxBigG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T))
  change 1 / (2 * (2 * kB * T) ^ 3) * (-(1 / (2 * (2 * kB * T) ^ 2)) * J) =
    -(1 / (4 * (2 * kB * T) ^ 5)) * J
  field_simp [hk.ne', hT.ne']
  ring

/-- Formula for `\partial^2 F / \partial Y^2` at `T > 0`, `Y > 0` (Eq. (4.2),
Lemma 4.2). -/
theorem partialSnd_partialSnd_gapF {ε kB ωD hPlanck N₀ U₀ Tc T Y : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    (hT : 0 < T) (hY : 0 < Y) :
    partialSnd (partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)) (T, Y) =
      -(1 / (4 * (2 * kB * T) ^ 5)) *
        ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
          auxBigG (Real.sqrt (ξ ^ 2 + Y) / (2 * kB * T)) :=
  (hasDerivAt_partialSnd_snd_gapF hε hk hN hU hTc hsmall hT hY).deriv

/-! ### 3. Continuity of second partials and `C^2` regularity on `W₁` (Lemma 4.3) -/

/-- Lemma 4.3 (part 1): `\partial^2 F / \partial T^2` is continuous on `W₁`. -/
theorem continuousOn_partialFst_partialFst_gapF_W₁ {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn
      (partialFst (partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)))
      (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hI1 : ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)) ^ 2)
      (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
    intro p hp
    rw [mem_domainW₁] at hp
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (bound := fun _ ↦ 1) ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun _ ↦ cont_inv_cosh_sq_eta.aestronglyMeasurable
    · filter_upwards with q
      filter_upwards with ξ _
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr cosh_lower_bound
    · filter_upwards with ξ _
      have hcont : ContinuousAt (fun q : ℝ × ℝ ↦
          1 / Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ^ 2) p :=
        continuousAt_const.div
          ((Real.continuous_cosh.continuousAt.comp (eta_continuousAt_prod hk hp.1)).pow 2)
          (pow_ne_zero 2 (Real.cosh_pos _).ne')
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hI_eta : ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ ξ in a..b, (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)) *
        Real.tanh (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)) /
          Real.cosh (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)) ^ 2)
      (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
    intro p hp
    rw [mem_domainW₁] at hp
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (bound := fun _ ↦ 1) ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun _ ↦ cont_eta_mul_tanh_div_cosh_sq.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with q hq
      filter_upwards with ξ _
      rw [mem_domainW₁] at hq
      have hq1 : 0 < q.1 := hq.1
      rw [Real.norm_eq_abs]
      exact abs_mul_tanh_div_cosh_sq_le_one (div_nonneg (Real.sqrt_nonneg _) (by positivity))
    · filter_upwards with ξ _
      have hη := eta_continuousAt_prod (ξ := ξ) hk hp.1
      have hcont : ContinuousAt (fun q : ℝ × ℝ ↦
          (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) *
            Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) /
              Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ^ 2) p :=
        (hη.mul (Real.continuous_tanh.continuousAt.comp hη)).div
          ((Real.continuous_cosh.continuousAt.comp hη).pow 2)
          (pow_ne_zero 2 (Real.cosh_pos _).ne')
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hcoef : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / (kB * p.1 ^ 3))
      (domainW₁ ωD hPlanck N₀ U₀ Tc) :=
    continuousOn_const.div (continuousOn_const.mul (continuous_fst.pow 3).continuousOn)
      fun p hp ↦ by rw [mem_domainW₁] at hp; have := hp.1; positivity
  refine (hcoef.mul (hI1.sub hI_eta)).congr fun p hp ↦ ?_
  rw [mem_domainW₁] at hp
  exact partialFst_partialFst_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1.le

/-- Lemma 4.3 (part 2): `\partial_Y (\partial_T F)` is continuous on `W₁`. -/
theorem continuousOn_partialSnd_partialFst_gapF_W₁ {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn
      (partialSnd (partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)))
      (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have hI : ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ ξ in a..b,
        tanhDiv (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)) /
          Real.cosh (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)) ^ 2)
      (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
    intro p hp
    rw [mem_domainW₁] at hp
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (bound := fun _ ↦ 1) ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun _ ↦ cont_tanhDiv_div_cosh_sq_eta.aestronglyMeasurable
    · filter_upwards with q
      filter_upwards with ξ _
      rw [Real.norm_eq_abs]
      exact abs_tanhDiv_div_cosh_sq_le_one _
    · filter_upwards with ξ _
      have hη := eta_continuousAt_prod (ξ := ξ) hk hp.1
      have hcont : ContinuousAt (fun q : ℝ × ℝ ↦
          tanhDiv (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) /
            Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ^ 2) p :=
        (contDiff_tanhDiv.continuous.continuousAt.comp hη).div
          ((Real.continuous_cosh.continuousAt.comp hη).pow 2)
          (pow_ne_zero 2 (Real.cosh_pos _).ne')
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hcoef : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / ((2 * kB * p.1) ^ 3 * p.1))
      (domainW₁ ωD hPlanck N₀ U₀ Tc) :=
    continuousOn_const.div
      (((continuousOn_const.mul continuous_fst.continuousOn).pow 3).mul continuous_fst.continuousOn)
      fun p hp ↦ by rw [mem_domainW₁] at hp; have := hp.1; positivity
  refine (hcoef.mul hI).congr fun p hp ↦ ?_
  rw [mem_domainW₁] at hp
  rw [partialSnd_partialFst_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1]
  congr 1
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  have hr : 0 < Real.sqrt (ξ ^ 2 + p.2) :=
    Real.sqrt_pos.mpr (integrand_arg_pos hε hk hTc hξ hp.2.2.1.le hab)
  have hη_ne : Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1) ≠ 0 :=
    div_ne_zero hr.ne' (by have := hp.1; positivity)
  rw [tanhDiv_of_ne_zero hη_ne, div_div]

/-- Lemma 4.3 (part 2'): `\partial_T (\partial_Y F)` is continuous on `W₁`. -/
theorem continuousOn_partialFst_partialSnd_gapF_W₁ {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn
      (partialFst (partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)))
      (domainW₁ ωD hPlanck N₀ U₀ Tc) :=
  (continuousOn_partialSnd_partialFst_gapF_W₁ hε hk hN hU hTc hsmall).congr fun p hp ↦ by
    rw [mem_domainW₁] at hp
    exact (partialSnd_partialFst_eq_partialFst_partialSnd_gapF
      hε hk hN hU hTc hsmall hp.1 hp.2.2.1).symm

/-- Lemma 4.3 (part 3): `\partial^2 F / \partial Y^2` is continuous on `W₁`. -/
theorem continuousOn_partialSnd_partialSnd_gapF_W₁ {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn
      (partialSnd (partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)))
      (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hI3 : ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ ξ in a..b, auxBigG (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)))
      (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
    intro p hp
    rw [mem_domainW₁] at hp
    obtain ⟨C, _, hC⟩ := exists_bound_auxBigG
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (bound := fun _ ↦ C) ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun _ ↦
        (contDiff_auxBigG.continuous.comp eta_continuous_xi).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with q hq
      filter_upwards with ξ _
      rw [mem_domainW₁] at hq
      rw [Real.norm_eq_abs]
      exact hC _ (div_nonneg (Real.sqrt_nonneg _) (by have := hq.1; positivity))
    · filter_upwards with ξ _
      have hcont : ContinuousAt (fun q : ℝ × ℝ ↦
          auxBigG (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))) p :=
        contDiff_auxBigG.continuous.continuousAt.comp (eta_continuousAt_prod hk hp.1)
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hcoef : ContinuousOn (fun p : ℝ × ℝ ↦ -(1 / (4 * (2 * kB * p.1) ^ 5)))
      (domainW₁ ωD hPlanck N₀ U₀ Tc) :=
    ContinuousOn.neg (continuousOn_const.div
      (continuousOn_const.mul ((continuousOn_const.mul continuous_fst.continuousOn).pow 5))
      fun p hp ↦ by rw [mem_domainW₁] at hp; have := hp.1; positivity)
  refine (hcoef.mul hI3).congr fun p hp ↦ ?_
  rw [mem_domainW₁] at hp
  exact partialSnd_partialSnd_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1

/-- Lemma 4.3 (part 4): `F` is of class `C^2` on `W₁`. -/
theorem contDiffOn_two_gapF_W₁ {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
      (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2
  let W₁ : Set (ℝ × ℝ) := domainW₁ ωD hPlanck N₀ U₀ Tc
  have hW₁_open : IsOpen W₁ := isOpen_domainW₁
  have hC1_F : ContDiffOn ℝ 1 F W₁ :=
    contDiffOn_one_gapF_W₁ hε hk hN hU hTc hsmall
  have hC1_F₁ : ContDiffOn ℝ 1 (partialFst F) W₁ :=
    contDiffOn_one_of_continuous_partials hW₁_open
      (continuousOn_partialFst_partialFst_gapF_W₁ hε hk hN hU hTc hsmall)
      (continuousOn_partialSnd_partialFst_gapF_W₁ hε hk hN hU hTc hsmall)
      (fun p hp ↦ by
        rw [mem_domainW₁] at hp
        rw [partialFst_partialFst_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1.le]
        exact hasDerivAt_partialFst_fst_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1.le)
      (fun p hp ↦ by
        rw [mem_domainW₁] at hp
        rw [partialSnd_partialFst_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1]
        exact hasDerivAt_partialFst_snd_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1)
  have hC1_F₂ : ContDiffOn ℝ 1 (partialSnd F) W₁ :=
    contDiffOn_one_of_continuous_partials hW₁_open
      (continuousOn_partialFst_partialSnd_gapF_W₁ hε hk hN hU hTc hsmall)
      (continuousOn_partialSnd_partialSnd_gapF_W₁ hε hk hN hU hTc hsmall)
      (fun p hp ↦ by
        rw [mem_domainW₁] at hp
        rw [partialFst_partialSnd_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1.le]
        exact hasDerivAt_partialSnd_fst_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1.le)
      (fun p hp ↦ by
        rw [mem_domainW₁] at hp
        rw [partialSnd_partialSnd_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1]
        exact hasDerivAt_partialSnd_snd_gapF hε hk hN hU hTc hsmall hp.1 hp.2.2.1)
  change ContDiffOn ℝ 2 F W₁
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_fderivWithin hW₁_open.uniqueDiffOn]
  refine ⟨hC1_F.differentiableOn one_ne_zero, fun h0 ↦ by simp at h0, ?_⟩
  have hL : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      partialFst F p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialSnd F p • ContinuousLinearMap.snd ℝ ℝ ℝ) W₁ :=
    (hC1_F₁.smul contDiffOn_const).add (hC1_F₂.smul contDiffOn_const)
  rw [Nat.cast_one]
  refine hL.congr fun p hp ↦ ?_
  exact (hasFDerivAt_of_partial_real hC1_F hW₁_open hp).hasFDerivWithinAt.fderivWithin
    (hW₁_open.uniqueDiffWithinAt hp)

end Papers.arxiv_0808_3438
