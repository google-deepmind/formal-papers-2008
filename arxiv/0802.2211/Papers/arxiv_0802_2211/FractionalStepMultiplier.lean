module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0802_2211.SobolevInterpolation
public import TauCeti.Analysis.Sobolev.Circle.Slobodeckij

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Sobolev.Circle.FractionalPrecomp
import TauCeti.Analysis.Sobolev.Circle.Multiplier

/-!
# Periodic Circle Sign Function and Fractional Sobolev Step Multiplier

This module formalizes the `2π`-periodic odd step function `circleSign` on `ℝ / 2πℤ`, its exact
Fourier series representation `sgnSobolev` in `H^{r,0}(𝕋)` for `r < 1/2`, and the boundedness of
pointwise multiplication by `circleSign` on the odd circle Sobolev subspace `H^s_o(𝕋)` for
`1/2 < s ≤ 1` (including the fractional Gagliardo–Slobodeckij estimate `(3.60)` for `1/2 < s < 1`
and the weak-derivative estimate at `s = 1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».circleSign`, `circleSign_latticeSpacing_mul`: `2π`-periodic odd step
  function on `ℝ` agreeing with `stepSeq` on interior and boundary lattice nodes `-N ≤ j ≤ N`.
* `Papers.«arxiv-0802.2211».evalPaper`: paper-normalized continuous point evaluation
  `(√(2π))⁻¹ * evalAnalytic`.
* `Papers.«arxiv-0802.2211».sgnFourierCoeff`, `sgnSobolev`, `integral_circleSign_mul_cexp`,
  `coeff_mulAnalytic_sgnSobolev`: Fourier coefficients and `H^{r,0}(𝕋)` element of `circleSign`
  for `r < 1/2`.
* `Papers.«arxiv-0802.2211».oddSignMul_one`, `oddSignMul`, `oddSignMulConst`,
  `evalAnalytic_oddSignMul`, `slobodeckijEnergy_oddSignMul_le`, `norm_oddSignMul_le`: bounded
  linear operator `u ↦ circleSign · oddProj u` on `AnalyticCircleSobolev s 0` for `1/2 < s ≤ 1`.

## Source correspondence

* Continuous step function `sgn(x)` from Section 3.3.
* Fractional Sobolev step-multiplier bound `(3.55)` and `H¹` step-multiplier argument in the proof
  of Lemma 3.6.

## Implementation notes

* `circleSign` formalizes the `2π`-periodic odd sign function (`1` on `(0, π)`, `-1` on `(-π, 0)`,
  and `0` at `0, ±π`). See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real DiscreteConvolution

namespace Papers.arxiv_0802_2211

open TauCeti (CircleSobolev)

/-! ### Periodic circle sign function and paper-normalized evaluation -/

/-- Periodic odd step/sign function on `ℝ / 2πℤ`, equal to `1` when `sin x > 0`, `-1` when
`sin x < 0`, and `0` when `sin x = 0`. -/
def circleSign (x : ℝ) : ℝ :=
  if 0 < Real.sin x then 1 else if Real.sin x < 0 then -1 else 0

theorem circleSign_def (x : ℝ) :
    circleSign x = if 0 < Real.sin x then 1 else if Real.sin x < 0 then -1 else 0 := by
  rfl

@[simp]
theorem circleSign_zero : circleSign 0 = 0 := by
  rw [circleSign_def, Real.sin_zero, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0)]

@[simp]
theorem circleSign_pi : circleSign Real.pi = 0 := by
  rw [circleSign_def, Real.sin_pi, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0)]

theorem circleSign_neg_pi : circleSign (-Real.pi) = 0 := by
  rw [circleSign_def, Real.sin_neg, Real.sin_pi, neg_zero, ite_eq_right (lt_irrefl 0),
    ite_eq_right (lt_irrefl 0)]

theorem circleSign_int_mul_pi (k : ℤ) : circleSign (k * Real.pi) = 0 := by
  rw [circleSign_def, Real.sin_int_mul_pi, ite_eq_right (lt_irrefl 0),
    ite_eq_right (lt_irrefl 0)]

theorem circleSign_periodic : Function.Periodic circleSign (2 * Real.pi) := fun x ↦ by
  rw [circleSign_def, circleSign_def, Real.sin_add_two_pi]

@[simp]
theorem circleSign_neg (x : ℝ) : circleSign (-x) = -circleSign x := by
  rw [circleSign_def, circleSign_def, Real.sin_neg]
  rcases lt_trichotomy (Real.sin x) 0 with h | h | h
  · have hpos : 0 < -Real.sin x := neg_pos.2 h
    rw [ite_eq_left hpos, ite_eq_right h.not_gt, ite_eq_left h]
    ring
  · rw [h, neg_zero, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0), neg_zero]
  · have hneg : -Real.sin x < 0 := neg_lt_zero.2 h
    rw [ite_eq_right hneg.not_gt, ite_eq_left hneg, ite_eq_left h]

theorem circleSign_of_mem_Ioo_pos {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) : circleSign x = 1 := by
  rw [circleSign_def, ite_eq_left (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)]

theorem circleSign_of_mem_Ioo_neg {x : ℝ} (hx : x ∈ Ioo (-Real.pi) 0) : circleSign x = -1 := by
  have hpos : -x ∈ Ioo 0 Real.pi := ⟨neg_pos.2 hx.2, neg_lt.1 hx.1⟩
  have h := circleSign_of_mem_Ioo_pos hpos
  rw [circleSign_neg] at h
  linarith

theorem abs_circleSign_le_one (x : ℝ) : |circleSign x| ≤ 1 := by
  rw [circleSign_def]
  split_ifs <;> norm_num

theorem circleSign_sq_of_sin_ne_zero {x : ℝ} (hx : Real.sin x ≠ 0) : circleSign x ^ 2 = 1 := by
  rw [circleSign_def]
  rcases hx.lt_or_gt with h | h
  · rw [ite_eq_right h.not_gt, ite_eq_left h]; norm_num
  · rw [ite_eq_left h]; norm_num

/-- On lattice nodes `-N ≤ j ≤ N`, `circleSign (μ j)` coincides with the discrete step sequence
`stepSeq j`. -/
theorem circleSign_latticeSpacing_mul (N : ℕ) {j : LatticeIdx N} (hj : -(N : ℤ) ≤ j.1) :
    circleSign (latticeSpacing N * j.1) = stepSeq j.1 := by
  have hj2 := j.2
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rcases lt_trichotomy j.1 0 with hlt | hzero | hgt
  · have hmem : latticeSpacing N * j.1 ∈ Ioo (-Real.pi) 0 := by
      rw [latticeSpacing_def]
      constructor
      · have hjle : (-(N : ℝ)) ≤ (j.1 : ℝ) := by exact_mod_cast hj
        rw [div_mul_eq_mul_div, lt_div_iff₀ hN1]
        nlinarith [Real.pi_pos]
      · exact mul_neg_of_pos_of_neg (by positivity) (by exact_mod_cast hlt)
    rw [circleSign_of_mem_Ioo_neg hmem, stepSeq_of_neg hlt]
  · rw [hzero, Int.cast_zero, mul_zero, circleSign_zero, stepSeq_zero]
  · have hmem : latticeSpacing N * j.1 ∈ Ioo 0 Real.pi := by
      rw [latticeSpacing_def]
      constructor
      · exact mul_pos (by positivity) (by exact_mod_cast hgt)
      · have hjle : (j.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj2.2
        rw [div_mul_eq_mul_div, div_lt_iff₀ hN1]
        nlinarith [Real.pi_pos]
    rw [circleSign_of_mem_Ioo_pos hmem, stepSeq_of_pos hgt]

/-- On any sequence vanishing at the Nyquist node `-(N + 1)`, `circleSign (μ j) * q_j²` agrees
with `stepSeq j * q_j²` across the entire periodic lattice `LatticeIdx N`. -/
theorem circleSign_latticeSpacing_mul_sq_eq_stepSeq (N : ℕ) {s σ : ℝ} {q : WeightedSeq N s σ}
    (hq : toSiteSeq q ⟨-(N : ℤ) - 1, by omega⟩ = 0) (j : LatticeIdx N) :
    circleSign (latticeSpacing N * j.1) * (toSiteSeq q j) ^ 2 =
      stepSeq j.1 * (toSiteSeq q j) ^ 2 := by
  have hj2 := j.2
  by_cases hj : -(N : ℤ) ≤ j.1
  · rw [circleSign_latticeSpacing_mul N hj]
  · have hjeq : j = ⟨-(N : ℤ) - 1, by omega⟩ := by ext; dsimp; omega
    rw [hjeq, hq]
    ring

/-- On any pair of sequences vanishing at the Nyquist node `-(N + 1)`,
`circleSign (μ j) * p_j * q_j` agrees with `stepSeq j * p_j * q_j` across `LatticeIdx N`. -/
theorem circleSign_latticeSpacing_mul_mul_eq_stepSeq (N : ℕ) {s σ : ℝ} {p q : WeightedSeq N s σ}
    (hp : toSiteSeq p ⟨-(N : ℤ) - 1, by omega⟩ = 0) (j : LatticeIdx N) :
    circleSign (latticeSpacing N * j.1) * toSiteSeq p j * toSiteSeq q j =
      stepSeq j.1 * toSiteSeq p j * toSiteSeq q j := by
  have hj2 := j.2
  by_cases hj : -(N : ℤ) ≤ j.1
  · rw [circleSign_latticeSpacing_mul N hj]
  · have hjeq : j = ⟨-(N : ℤ) - 1, by omega⟩ := by ext; dsimp; omega
    rw [hjeq, hp]
    ring

/-- Paper-normalized continuous point evaluation `(√(2π))⁻¹ * evalAnalytic`, matching the real
trigonometric basis expansion `(2.13)` and the grid operators `I` and `R`. -/
def evalPaper {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * evalAnalytic hs hσ u x

theorem evalPaper_def {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hs hσ u x = (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * evalAnalytic hs hσ u x := by
  rfl

@[simp]
theorem evalPaper_zero {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (x : ℝ) :
    evalPaper hs hσ (0 : AnalyticCircleSobolev s σ) x = 0 := by
  rw [evalPaper_def, evalAnalytic_zero, mul_zero]

@[simp]
theorem evalPaper_add {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (u v : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hs hσ (u + v) x = evalPaper hs hσ u x + evalPaper hs hσ v x := by
  rw [evalPaper_def, evalAnalytic_add, mul_add, evalPaper_def, evalPaper_def]

@[simp]
theorem evalPaper_smul {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (c : ℂ) (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper hs hσ (c • u) x = c * evalPaper hs hσ u x := by
  rw [evalPaper_def, evalAnalytic_smul, evalPaper_def]
  ring

@[simp]
theorem evalPaper_inclusion {t s τ σ : ℝ} (ht : 1 / 2 < t) (hs : t ≤ s)
    (hτ : 0 ≤ τ) (hσ : τ ≤ σ) (u : AnalyticCircleSobolev s σ) (x : ℝ) :
    evalPaper ht hτ (AnalyticCircleSobolev.inclusion hs hσ u) x =
      evalPaper (ht.trans_le hs) (hτ.trans hσ) u x := by
  rw [evalPaper_def, evalAnalytic_inclusion, evalPaper_def]

theorem evalPaper_neg_of_isOdd {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) (x : ℝ) :
    evalPaper hs hσ u (-x) = -evalPaper hs hσ u x := by
  rw [evalPaper_def, (isOddAnalytic_iff_evalAnalytic_neg hs hσ u).1 hu, mul_neg, evalPaper_def]

/-! ### Exact Fourier series and `H^{r,0}` membership of `circleSign` for `r < 1/2` -/

/-- Complex exponential Fourier coefficient `(2π)⁻¹ ∫_{-π}^π circleSign x * e^{-i k x} dx` of
`circleSign`. -/
def sgnFourierCoeff (k : ℤ) : ℂ :=
  if k = 0 then 0 else -Complex.I * (1 - (-1 : ℂ) ^ k.natAbs) / (Real.pi * k)

theorem sgnFourierCoeff_def (k : ℤ) :
    sgnFourierCoeff k =
      if k = 0 then 0 else -Complex.I * (1 - (-1 : ℂ) ^ k.natAbs) / (Real.pi * k) := by
  rfl

@[simp]
theorem sgnFourierCoeff_zero : sgnFourierCoeff 0 = 0 := by
  rw [sgnFourierCoeff_def, ite_eq_left rfl]

theorem sgnFourierCoeff_neg (k : ℤ) : sgnFourierCoeff (-k) = -sgnFourierCoeff k := by
  rw [sgnFourierCoeff_def, sgnFourierCoeff_def]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ite_eq_right (neg_ne_zero.2 hk), ite_eq_right hk, Int.natAbs_neg, Int.cast_neg]
    ring

theorem sgnFourierCoeff_of_even {k : ℤ} (hk : Even k) : sgnFourierCoeff k = 0 := by
  rw [sgnFourierCoeff_def]
  rcases eq_or_ne k 0 with rfl | hne
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right hne]
    have hev : Even k.natAbs := Int.natAbs_even.2 hk
    rw [hev.neg_one_pow, sub_self, mul_zero, zero_div]

theorem sgnFourierCoeff_of_odd {k : ℤ} (hk : Odd k) :
    sgnFourierCoeff k = -2 * Complex.I / (Real.pi * k) := by
  have hne : k ≠ 0 := by
    rintro rfl
    exact Int.not_even_iff_odd.2 hk Even.zero
  rw [sgnFourierCoeff_def, ite_eq_right hne]
  have hodd : Odd k.natAbs := Int.natAbs_odd.2 hk
  rw [hodd.neg_one_pow]
  ring

theorem norm_sgnFourierCoeff_le (k : ℤ) :
    ‖sgnFourierCoeff k‖ ≤ (2 / Real.pi) * modeBracket k ^ (-1 : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [sgnFourierCoeff_zero, norm_zero, modeBracket_zero, Real.one_rpow, mul_one]
    positivity
  · rw [sgnFourierCoeff_def, ite_eq_right hk, norm_div, norm_mul, norm_neg, Complex.norm_I,
      one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_intCast, modeBracket_eq_abs hk, Real.rpow_neg_one]
    have hnum : ‖(1 : ℂ) - (-1 : ℂ) ^ k.natAbs‖ ≤ 2 := by
      calc ‖(1 : ℂ) - (-1 : ℂ) ^ k.natAbs‖
          ≤ ‖(1 : ℂ)‖ + ‖(-1 : ℂ) ^ k.natAbs‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_neg, norm_one, one_pow]; norm_num
    have hden : 0 < Real.pi * |(k : ℝ)| :=
      mul_pos Real.pi_pos (abs_pos.2 (Int.cast_ne_zero.2 hk))
    calc ‖(1 : ℂ) - (-1 : ℂ) ^ k.natAbs‖ / (Real.pi * |(k : ℝ)|)
        ≤ 2 / (Real.pi * |(k : ℝ)|) := div_le_div_of_nonneg_right hnum hden.le
      _ = 2 / Real.pi * |(k : ℝ)|⁻¹ := by field_simp

private theorem cexp_I_mul_int_mul_pi (k : ℤ) :
    Complex.exp (Complex.I * k * Real.pi) = (-1 : ℂ) ^ k.natAbs := by
  have h1 : Complex.I * (k : ℂ) * Real.pi = (k : ℂ) * (Real.pi * Complex.I) := by ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rcases Int.natAbs_eq k with hk | hk
  · conv_lhs => rw [hk]
    exact zpow_natCast (-1 : ℂ) k.natAbs
  · conv_lhs => rw [hk]
    rw [zpow_neg, zpow_natCast]
    rcases Nat.even_or_odd k.natAbs with hev | hodd
    · rw [hev.neg_one_pow, inv_one]
    · rw [hodd.neg_one_pow]; norm_num

private theorem cexp_neg_I_mul_int_mul_pi (k : ℤ) :
    Complex.exp (-Complex.I * k * Real.pi) = (-1 : ℂ) ^ k.natAbs := by
  have h : -Complex.I * (k : ℂ) * Real.pi = Complex.I * ((-k : ℤ) : ℂ) * Real.pi := by
    push_cast; ring
  rw [h, cexp_I_mul_int_mul_pi, Int.natAbs_neg]

private theorem intervalIntegrable_circleSign_mul (a b : ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) :
    IntervalIntegrable (fun x : ℝ ↦ (circleSign x : ℂ) * f x) volume a b := by
  have hmeas : Measurable fun x : ℝ ↦ (circleSign x : ℂ) := by
    have h1 : MeasurableSet {x : ℝ | 0 < Real.sin x} :=
      (isOpen_lt continuous_const Real.continuous_sin).measurableSet
    have h2 : MeasurableSet {x : ℝ | Real.sin x < 0} :=
      (isOpen_lt Real.continuous_sin continuous_const).measurableSet
    have heq : (fun x : ℝ ↦ (circleSign x : ℂ)) =
        fun x : ℝ ↦ if 0 < Real.sin x then (1 : ℂ) else if Real.sin x < 0 then (-1 : ℂ) else 0 := by
      ext x; rw [circleSign_def]; split_ifs <;> simp
    rw [heq]
    exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)
  have hM : ∃ C : ℝ, ∀ x ∈ Set.uIcc a b, ‖f x‖ ≤ C :=
    isCompact_uIcc.bddAbove_image hf.norm.continuousOn |>.imp fun C hC x hx ↦ hC ⟨x, hx, rfl⟩
  obtain ⟨C, hC⟩ := hM
  refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
  have : IsFiniteMeasure (volume.restrict (Set.uIcc a b)) :=
    isFiniteMeasure_restrict.2 (by simp)
  refine MeasureTheory.MemLp.integrable (q := ⊤) le_top ?_
  refine memLp_top_of_bound (hmeas.mul hf.measurable).aestronglyMeasurable (max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |circleSign x| * ‖f x‖
      ≤ 1 * max C 0 := mul_le_mul (abs_circleSign_le_one x)
          ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _) zero_le_one
    _ = max C 0 := one_mul _

private theorem integral_circleSign_mul_neg_pi_zero (f : ℝ → ℂ) :
    (∫ x in (-Real.pi)..0, (circleSign x : ℂ) * f x) = -(∫ x in (-Real.pi)..0, f x) := by
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [hae] with x hx0 hxmem
  rw [Set.uIoc_of_le (neg_nonpos.2 Real.pi_pos.le)] at hxmem
  rw [circleSign_of_mem_Ioo_neg ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hx0⟩]
  simp

private theorem integral_circleSign_mul_zero_pi (f : ℝ → ℂ) :
    (∫ x in (0 : ℝ)..Real.pi, (circleSign x : ℂ) * f x) = ∫ x in (0 : ℝ)..Real.pi, f x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ Real.pi := compl_mem_ae_iff.2 (measure_singleton Real.pi)
  filter_upwards [hae] with x hxp hxmem
  rw [Set.uIoc_of_le Real.pi_pos.le] at hxmem
  rw [circleSign_of_mem_Ioo_pos ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hxp⟩]
  simp

/-- Exact Fourier integral identity
`(2π)⁻¹ ∫_{-π}^π circleSign x * e^{-i k x} dx = sgnFourierCoeff k`. -/
theorem integral_circleSign_mul_cexp (k : ℤ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ x in (-Real.pi)..Real.pi, (circleSign x : ℂ) * Complex.exp (-Complex.I * k * x)) =
      sgnFourierCoeff k := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hexp_cont : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * k * x) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_circleSign_mul (-Real.pi) 0 _ hexp_cont)
    (intervalIntegrable_circleSign_mul 0 Real.pi _ hexp_cont)
  rw [← hsplit, integral_circleSign_mul_neg_pi_zero, integral_circleSign_mul_zero_pi]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [sgnFourierCoeff_zero]
  · have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
    let F : ℝ → ℂ := fun x ↦ Complex.I * Complex.exp (-Complex.I * k * x) / k
    have hF : ∀ x : ℝ, HasDerivAt F (Complex.exp (-Complex.I * k * x)) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ -Complex.I * (k : ℂ) * y) (-Complex.I * k) x := by
        simpa using (hasDerivAt_id x).ofReal_comp.const_mul (-Complex.I * (k : ℂ))
      refine ((h1.cexp.const_mul Complex.I).div_const (k : ℂ)).congr_deriv ?_
      field_simp [hkc]
      ring_nf
      simp [Complex.I_sq]
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (hexp_cont.intervalIntegrable (-Real.pi) 0)
    have hi2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (hexp_cont.intervalIntegrable 0 Real.pi)
    rw [hi, hi2, sgnFourierCoeff_def, ite_eq_right hk]
    dsimp [F]
    have hexp_pos : Complex.exp (-Complex.I * (k : ℂ) * ↑(-Real.pi)) = (-1 : ℂ) ^ k.natAbs := by
      rw [Complex.ofReal_neg, show -Complex.I * (k : ℂ) * -↑Real.pi =
        Complex.I * k * Real.pi by ring, cexp_I_mul_int_mul_pi]
    simp only [mul_zero, Complex.exp_zero]
    rw [hexp_pos, cexp_neg_I_mul_int_mul_pi]
    field_simp [hpi, hkc]
    ring

/-- Interval Fourier coefficient of `circleSign` on `[-π, π]` equals `sgnFourierCoeff`. -/
theorem fourierCoeffOn_circleSign (k : ℤ) :
    fourierCoeffOn (neg_lt_self Real.pi_pos) (fun x : ℝ ↦ (circleSign x : ℂ)) k =
      sgnFourierCoeff k := by
  rw [fourierCoeffOn_eq_integral, sub_neg_eq_add, ← two_mul, ← integral_circleSign_mul_cexp k]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; ring
  rw [Complex.real_smul, h1]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑(2 * Real.pi)) =
      Complex.exp (-Complex.I * k * x) := by
    congr 1; push_cast; field_simp [hpi]
  rw [hexp, mul_comm]

private theorem sgnFourierCoeff_memℓp {r : ℝ} (hr : r < 1 / 2) :
    Memℓp (fun k ↦ analyticWeight r 0 k • sgnFourierCoeff k) 2 := by
  refine (AnalyticCircleSobolev.memℓp_iff _).2 ?_
  have hbase : Summable fun k : ℤ ↦ modeBracket k ^ (2 * r - 2) := by
    have hexp : 0 ≤ -(2 * r - 2) := by linarith
    refine Summable.of_nonneg_of_le
      (fun k ↦ Real.rpow_nonneg (modeBracket_pos k).le _) (fun k ↦ ?_)
      ((CircleSobolev.summable_weight (r := 2 * r - 2) (by linarith)).mul_left
        ((2 : ℝ) ^ (-(2 * r - 2))))
    have h := AnalyticCircleSobolev.analyticWeight_zero_le_circleWeight (2 * r - 2) k
    rw [analyticWeight_def, zero_mul, Real.exp_zero, mul_one, max_eq_left hexp] at h
    exact h
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (hbase.mul_left ((2 / Real.pi) ^ 2))
  have hle : analyticWeight r 0 k * ‖sgnFourierCoeff k‖ ≤
      (2 / Real.pi) * modeBracket k ^ (r - 1) := by
    calc analyticWeight r 0 k * ‖sgnFourierCoeff k‖
        ≤ modeBracket k ^ r * ((2 / Real.pi) * modeBracket k ^ (-1 : ℝ)) := by
          rw [analyticWeight_def, zero_mul, Real.exp_zero, mul_one]
          exact mul_le_mul_of_nonneg_left (norm_sgnFourierCoeff_le k)
            (Real.rpow_nonneg (modeBracket_pos k).le _)
      _ = (2 / Real.pi) * modeBracket k ^ (r - 1) := by
          rw [mul_left_comm, ← Real.rpow_add (modeBracket_pos k), sub_eq_add_neg]
  calc (analyticWeight r 0 k * ‖sgnFourierCoeff k‖) ^ 2
      ≤ ((2 / Real.pi) * modeBracket k ^ (r - 1)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (analyticWeight_nonneg _ _ _) (norm_nonneg _)) hle 2
    _ = (2 / Real.pi) ^ 2 * modeBracket k ^ (2 * r - 2) := by
        rw [mul_pow, ← Real.rpow_natCast (modeBracket k ^ (r - 1)),
          ← Real.rpow_mul (modeBracket_pos k).le]
        congr 2; push_cast; ring

/-- Circle Sobolev element `sgnSobolev hr : AnalyticCircleSobolev r 0` representing `circleSign`
for every Sobolev exponent `r < 1 / 2`. -/
def sgnSobolev {r : ℝ} (hr : r < 1 / 2) : AnalyticCircleSobolev r 0 where
  coeff := sgnFourierCoeff
  memℓp := sgnFourierCoeff_memℓp hr

@[simp]
theorem coeff_sgnSobolev {r : ℝ} (hr : r < 1 / 2) (k : ℤ) :
    (sgnSobolev hr).coeff k = sgnFourierCoeff k := by
  rfl

theorem isOddAnalytic_sgnSobolev {r : ℝ} (hr : r < 1 / 2) :
    IsOddAnalytic (sgnSobolev hr) := by
  rw [isOddAnalytic_def]
  intro k
  rw [coeff_sgnSobolev, coeff_sgnSobolev, sgnFourierCoeff_neg]

/-! ### `L²` sign multiplier, circle folding map, and Sobolev multiplier `oddSignMul` -/

private theorem sin_two_pi_periodic : Function.Periodic Real.sin (2 * Real.pi) :=
  fun x ↦ Real.sin_add_two_pi x

private def sinCircleMap : C(AddCircle (2 * Real.pi), ℝ) where
  toFun := sin_two_pi_periodic.lift
  continuous_toFun := continuous_coinduced_dom.2 Real.continuous_sin

private theorem sinCircleMap_coe (x : ℝ) :
    sinCircleMap (x : AddCircle (2 * Real.pi)) = Real.sin x :=
  Function.Periodic.lift_coe sin_two_pi_periodic x

private def circleSignLift (θ : AddCircle (2 * Real.pi)) : ℂ :=
  if 0 < sinCircleMap θ then 1 else if sinCircleMap θ < 0 then -1 else 0

private theorem circleSignLift_coe (x : ℝ) :
    circleSignLift (x : AddCircle (2 * Real.pi)) = (circleSign x : ℂ) := by
  dsimp [circleSignLift]
  rw [sinCircleMap_coe, circleSign_def]
  split_ifs <;> simp

private theorem measurable_circleSignLift : Measurable circleSignLift :=
  Measurable.ite (isOpen_lt continuous_const sinCircleMap.continuous).measurableSet
    measurable_const
    (Measurable.ite (isOpen_lt sinCircleMap.continuous continuous_const).measurableSet
      measurable_const measurable_const)

private theorem norm_circleSignLift_le (θ : AddCircle (2 * Real.pi)) :
    ‖circleSignLift θ‖ ≤ 1 := by
  dsimp [circleSignLift]
  split_ifs <;> norm_num

private theorem memLp_circleSignLift :
    MemLp circleSignLift ⊤ (have := fact_two_pi_pos; AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  have := fact_two_pi_pos
  memLp_top_of_bound measurable_circleSignLift.aestronglyMeasurable 1
    (Filter.Eventually.of_forall norm_circleSignLift_le)

private def sgnLpTop :
    Lp ℂ ⊤ (have := fact_two_pi_pos; AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  memLp_circleSignLift.toLp circleSignLift

private theorem norm_sgnLpTop_le : ‖sgnLpTop‖ ≤ 1 := by
  have := fact_two_pi_pos
  have he : eLpNorm sgnLpTop ⊤ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≤ 1 := by
    dsimp [sgnLpTop]
    rw [eLpNorm_congr_ae memLp_circleSignLift.coeFn_toLp]
    simpa using eLpNorm_le_of_ae_bound (p := ⊤) (μ := AddCircle.haarAddCircle (T := 2 * Real.pi))
      measurable_circleSignLift.aestronglyMeasurable
      (Filter.Eventually.of_forall norm_circleSignLift_le)
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top he).trans_eq ENNReal.toReal_one

private def signMulH0 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  have := fact_two_pi_pos
  CircleSobolev.multiplicationOperator sgnLpTop

private theorem norm_signMulH0_le (v : CircleSobolev 0 ℂ) : ‖signMulH0 v‖ ≤ ‖v‖ := by
  have := fact_two_pi_pos
  calc ‖signMulH0 v‖ ≤ ‖sgnLpTop‖ * ‖v‖ :=
        CircleSobolev.norm_multiplicationOperator_apply_le sgnLpTop v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right norm_sgnLpTop_le (norm_nonneg v)
    _ = ‖v‖ := one_mul _

private theorem coeff_signMulH0_inclusion {t : ℝ} (ht : 1 / 2 < t)
    (v : CircleSobolev t ℂ) (k : ℤ) :
    (signMulH0 (CircleSobolev.inclusion (by linarith) v)).coeff k =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ x in (-Real.pi)..Real.pi,
          (circleSign x : ℂ) *
            (have := fact_two_pi_pos
             CircleSobolev.toContinuousMap (2 * Real.pi) ht v (x : AddCircle (2 * Real.pi))) *
            Complex.exp (-Complex.I * k * x) := by
  have := fact_two_pi_pos
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  let μ := AddCircle.haarAddCircle (T := 2 * Real.pi)
  let F := CircleSobolev.toContinuousMap (2 * Real.pi) ht v
  have hae : CircleSobolev.toLpₗᵢ (2 * Real.pi)
      (signMulH0 (CircleSobolev.inclusion (by linarith) v)) =ᵐ[μ]
      fun θ ↦ circleSignLift θ * F θ := by
    filter_upwards [CircleSobolev.toLpₗᵢ_multiplicationOperator_ae sgnLpTop
        (CircleSobolev.inclusion (by linarith) v),
      memLp_circleSignLift.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) F] with θ h1 h2 h3
    dsimp [signMulH0, sgnLpTop] at h1 ⊢
    rw [h1, h2, CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * Real.pi) ht v, h3]
  rw [← CircleSobolev.fourierCoeff_toLpₗᵢ (2 * Real.pi), fourierCoeff_congr_ae hae,
    TauCeti.fourierCoeff_eq_fourierCoeffOn (-Real.pi) _ k, fourierCoeffOn_eq_integral]
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simp only [hend, sub_neg_eq_add, ← two_mul]
  have h1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; ring
  rw [Complex.real_smul, h1]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hsub : (-Real.pi + 2 * Real.pi - -Real.pi : ℝ) = 2 * Real.pi := by ring
  rw [smul_eq_mul, circleSignLift_coe, fourier_coe_apply, hsub]
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑(2 * Real.pi)) =
      Complex.exp (-Complex.I * k * x) := by
    congr 1; push_cast; field_simp [hpi]
  rw [hexp]
  dsimp [F]
  ring

/-- The `k`-th Fourier coefficient of `mulAnalytic ... (sgnSobolev hr) v` equals the Fourier
integral of `x ↦ circleSign x * evalAnalytic v x` whenever `0 ≤ r < 1/2 < t`. -/
theorem coeff_mulAnalytic_sgnSobolev {r t : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (ht : 1 / 2 < t) (v : AnalyticCircleSobolev t 0) (k : ℤ) :
    (mulAnalytic ht hr0 (hr.le.trans ht.le) le_rfl (sgnSobolev hr) v).coeff k =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ x in (-Real.pi)..Real.pi,
          (circleSign x : ℂ) * evalAnalytic ht le_rfl v x *
            Complex.exp (-Complex.I * k * x) := by
  have := fact_two_pi_pos
  let fCLM : CircleSobolev t ℂ →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM k).comp
      ((AnalyticCircleSobolev.toCircleSobolev le_rfl).comp
        ((mulAnalytic ht hr0 (hr.le.trans ht.le) le_rfl (sgnSobolev hr)).comp
          (AnalyticCircleSobolev.analyticZeroEquivCircleSobolev
            (s := t)).symm.toContinuousLinearMap))
  let gCLM : CircleSobolev t ℂ →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM k).comp
      (signMulH0.comp (CircleSobolev.inclusion (by linarith)))
  have heq : fCLM = gCLM := by
    refine CircleSobolev.continuousLinearMap_ext_single fun m c ↦ ?_
    simp only [fCLM, gCLM, ContinuousLinearMap.comp_apply, CircleSobolev.coeffCLM_apply,
      ContinuousLinearEquiv.coe_coe, AnalyticCircleSobolev.coeff_toCircleSobolev,
      coeff_mulAnalytic]
    rw [DiscreteConvolution.addConvolution_eq_tsum_sub,
      tsum_eq_single m (fun j hj ↦ by
        simp [AnalyticCircleSobolev.coeff_analyticZeroEquivCircleSobolev_symm, hj])]
    simp only [AnalyticCircleSobolev.coeff_analyticZeroEquivCircleSobolev_symm,
      CircleSobolev.coeff_single, Pi.single_eq_same, coeff_sgnSobolev]
    change sgnFourierCoeff (k - m) * c = _
    rw [coeff_signMulH0_inclusion ht (CircleSobolev.single m c) k]
    have hpt : ∀ x : ℝ,
        (circleSign x : ℂ) *
            CircleSobolev.toContinuousMap (2 * Real.pi) ht (CircleSobolev.single m c)
              (x : AddCircle (2 * Real.pi)) *
            Complex.exp (-Complex.I * k * x) =
          c * ((circleSign x : ℂ) * Complex.exp (-Complex.I * (k - m : ℤ) * x)) := fun x ↦ by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      simp only [CircleSobolev.toContinuousMap_single, smul_eq_mul, ContinuousMap.mul_apply,
        ContinuousMap.const_apply, fourier_coe_apply]
      have hexp1 : Complex.exp (2 * ↑Real.pi * Complex.I * ↑m * ↑x / ↑(2 * Real.pi)) =
          Complex.exp (Complex.I * m * x) := by
        congr 1; push_cast; field_simp [hpi]
      rw [hexp1, show (circleSign x : ℂ) * (Complex.exp (Complex.I * m * x) * c) *
          Complex.exp (-Complex.I * k * x) = c * ((circleSign x : ℂ) *
            (Complex.exp (Complex.I * m * x) * Complex.exp (-Complex.I * k * x))) by ring,
        ← Complex.exp_add]
      congr 3; push_cast; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [← integral_circleSign_mul_cexp (k - m)]
    ring
  have hv := congrArg (fun L : CircleSobolev t ℂ →L[ℂ] ℂ ↦
    L (AnalyticCircleSobolev.analyticZeroEquivCircleSobolev v)) heq
  simp only [fCLM, gCLM, ContinuousLinearMap.comp_apply, CircleSobolev.coeffCLM_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    AnalyticCircleSobolev.coeff_toCircleSobolev] at hv
  have hcoe : AnalyticCircleSobolev.analyticZeroEquivCircleSobolev v =
      AnalyticCircleSobolev.toCircleSobolev le_rfl v :=
    congrArg (fun L : AnalyticCircleSobolev t 0 →L[ℂ] CircleSobolev t ℂ ↦ L v)
      AnalyticCircleSobolev.coe_analyticZeroEquivCircleSobolev
  rw [hv, hcoe, coeff_signMulH0_inclusion ht]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [evalAnalytic_def ht le_rfl v x]

/-! #### Circle folding map `θ ↦ ‖θ‖` for fractional Gagliardo–Slobodeckij (`1/2 < s < 1`) -/

private def circleAbsMap (θ : AddCircle (2 * Real.pi)) : AddCircle (2 * Real.pi) :=
  (‖θ‖ : AddCircle (2 * Real.pi))

private theorem norm_coe_addCircle_le (r : ℝ) :
    ‖(r : AddCircle (2 * Real.pi))‖ ≤ ‖r‖ := by
  rw [QuotientAddGroup.norm_mk]
  exact (Metric.infDist_le_dist_of_mem (zero_mem _)).trans_eq (dist_zero_right r)

private theorem circleAbsMap_lipschitz : LipschitzWith 1 circleAbsMap := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  dsimp [circleAbsMap]
  rw [← QuotientAddGroup.mk_sub]
  exact (norm_coe_addCircle_le (‖x‖ - ‖y‖)).trans
    (by simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le x y)

private theorem circleAbsMap_eq_self_or_neg (θ : AddCircle (2 * Real.pi)) :
    circleAbsMap θ = θ ∨ circleAbsMap θ = -θ := by
  have := fact_two_pi_pos
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let x : ℝ := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ : ℝ)
  have hx_coe : (x : AddCircle (2 * Real.pi)) = θ := AddCircle.coe_equivIoc
  have hx_mem : x ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) θ).2
  have hnorm : ‖θ‖ = |x| := by
    rw [← hx_coe, (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) h2pi).2]
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_le]
    exact ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
  dsimp [circleAbsMap]
  rw [hnorm]
  rcases le_or_gt 0 x with hx0 | hx0
  · left; rw [abs_of_nonneg hx0, hx_coe]
  · right; rw [abs_of_neg hx0, QuotientAddGroup.mk_neg, hx_coe]

private theorem map_haarAddCircle_circleAbsMap :
    (have := fact_two_pi_pos; AddCircle.haarAddCircle (T := 2 * Real.pi)).map circleAbsMap ≤
      (2 : ℝ≥0∞) • (have := fact_two_pi_pos; AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  have := fact_two_pi_pos
  let μ := AddCircle.haarAddCircle (T := 2 * Real.pi)
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply circleAbsMap_lipschitz.continuous.measurable hs, smul_apply, smul_eq_mul]
  have hsub : circleAbsMap ⁻¹' s ⊆ s ∪ (Neg.neg ⁻¹' s) := fun θ hθ ↦ by
    rcases circleAbsMap_eq_self_or_neg θ with h | h
    · exact Or.inl (h ▸ hθ)
    · exact Or.inr (show -θ ∈ s by rwa [← h])
  have hneg : μ (Neg.neg ⁻¹' s) = μ s := by
    rw [← Measure.map_apply measurable_neg hs, Measure.map_neg_eq_self]
  calc μ (circleAbsMap ⁻¹' s)
      ≤ μ (s ∪ (Neg.neg ⁻¹' s)) := measure_mono hsub
    _ ≤ μ s + μ (Neg.neg ⁻¹' s) := measure_union_le _ _
    _ = 2 * μ s := by rw [hneg, ← two_mul]

private theorem apply_circleAbsMap_of_odd {F : AddCircle (2 * Real.pi) → ℂ}
    (hodd : ∀ x : ℝ, F (-x : AddCircle (2 * Real.pi)) = -F (x : AddCircle (2 * Real.pi)))
    (x : ℝ) :
    F (circleAbsMap (x : AddCircle (2 * Real.pi))) =
      circleSign x * F (x : AddCircle (2 * Real.pi)) := by
  have := fact_two_pi_pos
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let y : ℝ := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (x : AddCircle (2 * Real.pi)) : ℝ)
  have hy_coe : (y : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIoc
  have hy_mem : y ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (x : AddCircle (2 * Real.pi))).2
  have hsgn : circleSign y = circleSign x := by
    have h := congrArg Complex.re (show circleSignLift (y : AddCircle (2 * Real.pi)) =
        circleSignLift (x : AddCircle (2 * Real.pi)) by rw [hy_coe])
    simpa only [circleSignLift_coe, Complex.ofReal_re] using h
  rw [← hy_coe, ← hsgn]
  have hnorm : ‖(y : AddCircle (2 * Real.pi))‖ = |y| := by
    rw [(AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) h2pi).2]
    rw [abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_le]
    exact ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
  dsimp [circleAbsMap]
  rw [hnorm]
  rcases lt_trichotomy y 0 with hlt | hy0 | hgt
  · have hmem : y ∈ Ioo (-Real.pi) 0 := ⟨hy_mem.1, hlt⟩
    rw [abs_of_neg hlt, circleSign_of_mem_Ioo_neg hmem, QuotientAddGroup.mk_neg, hodd y,
      Complex.ofReal_neg, Complex.ofReal_one]
    ring
  · rw [hy0, abs_zero, circleSign_zero, Complex.ofReal_zero, zero_mul]
    have h0 := hodd 0
    simp only [QuotientAddGroup.mk_zero, neg_zero] at h0
    linear_combination (1 / 2 : ℂ) * h0
  · rcases (show y ≤ Real.pi by linarith [hy_mem.2]).lt_or_eq with hy_pi | hypi
    · rw [abs_of_pos hgt, circleSign_of_mem_Ioo_pos ⟨hgt, hy_pi⟩, Complex.ofReal_one, one_mul]
    · rw [hypi, abs_of_pos Real.pi_pos, circleSign_pi, Complex.ofReal_zero, zero_mul]
      have hper : ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          (Real.pi : AddCircle (2 * Real.pi)) := by
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        refine ⟨1, ?_⟩; simp; ring
      have hp' : F ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          -F (Real.pi : AddCircle (2 * Real.pi)) := by
        rw [QuotientAddGroup.mk_neg]
        exact hodd Real.pi
      rw [hper] at hp'
      linear_combination (1 / 2 : ℂ) * hp'

/-! #### `s = 1` multiplier (`oddSignMul_one`) via integration by parts on single modes -/

private theorem ibp_oddSign_deriv (u : AnalyticCircleSobolev 1 0) (k : ℤ) :
    (Complex.I * k) *
        (signMulH0 (AnalyticCircleSobolev.toCircleSobolev le_rfl
          (AnalyticCircleSobolev.inclusion zero_le_one le_rfl (oddProj u)))).coeff k =
      (signMulH0 (AnalyticCircleSobolev.toCircleSobolev le_rfl
        (AnalyticCircleSobolev.deriv (by norm_num : (0 : ℝ) + 1 ≤ 1) (oddProj u)))).coeff k := by
  have := fact_two_pi_pos
  let lhsCLM : CircleSobolev 1 ℂ →L[ℂ] ℂ :=
    (Complex.I * k : ℂ) •
      (CircleSobolev.coeffCLM k).comp
        (signMulH0.comp
          ((AnalyticCircleSobolev.toCircleSobolev le_rfl).comp
            ((AnalyticCircleSobolev.inclusion zero_le_one le_rfl).comp
              (oddProj.comp
                (AnalyticCircleSobolev.analyticZeroEquivCircleSobolev
                  (s := 1)).symm.toContinuousLinearMap))))
  let rhsCLM : CircleSobolev 1 ℂ →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM k).comp
      (signMulH0.comp
        ((AnalyticCircleSobolev.toCircleSobolev le_rfl).comp
          ((AnalyticCircleSobolev.deriv (by norm_num : (0 : ℝ) + 1 ≤ 1)).comp
            (oddProj.comp
              (AnalyticCircleSobolev.analyticZeroEquivCircleSobolev
                (s := 1)).symm.toContinuousLinearMap))))
  have heq : lhsCLM = rhsCLM := by
    refine CircleSobolev.continuousLinearMap_ext_single fun m c ↦ ?_
    let u2 : AnalyticCircleSobolev 2 0 :=
      oddProj ((AnalyticCircleSobolev.single m c : AnalyticCircleSobolev 2 0))
    have hu2_odd : IsOddAnalytic u2 := isOddAnalytic_oddProj _
    have hu1 : oddProj ((AnalyticCircleSobolev.analyticZeroEquivCircleSobolev (s := 1)).symm
        (CircleSobolev.single m c)) =
        AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) le_rfl u2 := by
      ext j
      simp [u2, AnalyticCircleSobolev.coeff_analyticZeroEquivCircleSobolev_symm]
    have hdu2 : AnalyticCircleSobolev.deriv (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) le_rfl u2) =
        AnalyticCircleSobolev.inclusion zero_le_one le_rfl
          (AnalyticCircleSobolev.deriv (by norm_num : (1 : ℝ) + 1 ≤ 2) u2) := by
      ext j; simp
    have hinc0 : AnalyticCircleSobolev.toCircleSobolev le_rfl
        (AnalyticCircleSobolev.inclusion zero_le_one le_rfl
          (AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) le_rfl u2)) =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)
          (AnalyticCircleSobolev.toCircleSobolev le_rfl u2) :=
      CircleSobolev.ext (funext fun j ↦ by simp)
    have hdinc0 : AnalyticCircleSobolev.toCircleSobolev le_rfl
        (AnalyticCircleSobolev.inclusion zero_le_one le_rfl
          (AnalyticCircleSobolev.deriv (by norm_num : (1 : ℝ) + 1 ≤ 2) u2)) =
        CircleSobolev.inclusion zero_le_one
          (AnalyticCircleSobolev.toCircleSobolev le_rfl
            (AnalyticCircleSobolev.deriv (by norm_num : (1 : ℝ) + 1 ≤ 2) u2)) :=
      CircleSobolev.ext (funext fun j ↦ by simp)
    simp only [lhsCLM, rhsCLM, smul_apply, ContinuousLinearMap.comp_apply,
      CircleSobolev.coeffCLM_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul, hu1, hdu2,
      hinc0, hdinc0]
    rw [coeff_signMulH0_inclusion (by norm_num : (1 : ℝ) / 2 < 2),
      coeff_signMulH0_inclusion (by norm_num : (1 : ℝ) / 2 < 1)]
    let f : ℝ → ℂ := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 2) le_rfl u2
    let f' : ℝ → ℂ := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 1) le_rfl
      (AnalyticCircleSobolev.deriv (by norm_num : (1 : ℝ) + 1 ≤ 2) u2)
    have hf_eq : ∀ x : ℝ,
        CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 2)
          (AnalyticCircleSobolev.toCircleSobolev le_rfl u2) (x : AddCircle (2 * Real.pi)) = f x :=
      fun x ↦ (evalAnalytic_def _ _ _ _).symm
    have hf'_eq : ∀ x : ℝ,
        CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
          (AnalyticCircleSobolev.toCircleSobolev le_rfl
            (AnalyticCircleSobolev.deriv (by norm_num : (1 : ℝ) + 1 ≤ 2) u2))
          (x : AddCircle (2 * Real.pi)) = f' x :=
      fun x ↦ (evalAnalytic_def _ _ _ _).symm
    simp_rw [hf_eq, hf'_eq]
    have hf_cont : Continuous f := continuous_evalAnalytic _ _ _
    have hf'_cont : Continuous f' := continuous_evalAnalytic _ _ _
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x :=
      hasDerivAt_evalAnalytic (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) + 1 ≤ 2) u2
    have hf0 : f 0 = 0 := evalAnalytic_zero_of_isOdd _ le_rfl hu2_odd
    have hfpi : f Real.pi = 0 := evalAnalytic_pi_of_isOdd _ le_rfl hu2_odd
    have hfnpi : f (-Real.pi) = 0 := by
      simpa using evalAnalytic_int_mul_pi_of_isOdd (by norm_num : (1 : ℝ) / 2 < 2) le_rfl
        hu2_odd (-1)
    let E : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * k * x)
    have hE_cont : Continuous E := by fun_prop
    have hprod_deriv : ∀ x : ℝ,
        HasDerivAt (fun y : ℝ ↦ f y * E y) (f' x * E x - Complex.I * k * (f x * E x)) x :=
      fun x ↦ by
        have hE : HasDerivAt E (-Complex.I * k * E x) x := by
          have h1 : HasDerivAt (fun y : ℝ ↦ -Complex.I * (k : ℂ) * y) (-Complex.I * k) x := by
            simpa using (hasDerivAt_id x).ofReal_comp.const_mul (-Complex.I * (k : ℂ))
          exact h1.cexp.congr_deriv (by dsimp [E]; ring)
        exact ((hf_deriv x).mul hE).congr_deriv (by ring)
    have hibp_int : ∀ (a b : ℝ), f a = 0 → f b = 0 →
        (Complex.I * k) * (∫ x in a..b, f x * E x) = ∫ x in a..b, f' x * E x :=
      fun a b ha hb ↦ by
        have hi1 : IntervalIntegrable (fun y ↦ f' y * E y) volume a b :=
          (show Continuous fun y ↦ f' y * E y by fun_prop).intervalIntegrable a b
        have hi2 : IntervalIntegrable (fun y ↦ Complex.I * k * (f y * E y)) volume a b :=
          (show Continuous fun y ↦ Complex.I * k * (f y * E y) by fun_prop).intervalIntegrable a b
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ hprod_deriv x) (hi1.sub hi2)
        rw [hb, ha, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul] at hftc
        linear_combination -hftc
    have hsplit_f := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_circleSign_mul (-Real.pi) 0 (fun x ↦ f x * E x) (hf_cont.mul hE_cont))
      (intervalIntegrable_circleSign_mul 0 Real.pi (fun x ↦ f x * E x) (hf_cont.mul hE_cont))
    have hsplit_f' := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_circleSign_mul (-Real.pi) 0 (fun x ↦ f' x * E x) (hf'_cont.mul hE_cont))
      (intervalIntegrable_circleSign_mul 0 Real.pi (fun x ↦ f' x * E x) (hf'_cont.mul hE_cont))
    have hassoc_f : ∀ x : ℝ,
        (circleSign x : ℂ) * f x * Complex.exp (-Complex.I * k * x) =
          (circleSign x : ℂ) * (f x * E x) := fun x ↦ mul_assoc _ _ _
    have hassoc_f' : ∀ x : ℝ,
        (circleSign x : ℂ) * f' x * Complex.exp (-Complex.I * k * x) =
          (circleSign x : ℂ) * (f' x * E x) := fun x ↦ mul_assoc _ _ _
    simp_rw [hassoc_f, hassoc_f']
    rw [← hsplit_f, ← hsplit_f', integral_circleSign_mul_neg_pi_zero,
      integral_circleSign_mul_zero_pi, integral_circleSign_mul_neg_pi_zero,
      integral_circleSign_mul_zero_pi]
    have hiL := hibp_int (-Real.pi) 0 hfnpi hf0
    have hiR := hibp_int 0 Real.pi hf0 hfpi
    linear_combination (2 * Real.pi : ℂ)⁻¹ * (-hiL + hiR)
  have hu := congrArg (fun L : CircleSobolev 1 ℂ →L[ℂ] ℂ ↦
    L (AnalyticCircleSobolev.analyticZeroEquivCircleSobolev u)) heq
  simpa only [lhsCLM, rhsCLM, smul_apply, ContinuousLinearMap.comp_apply,
    CircleSobolev.coeffCLM_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul] using hu

private theorem oddSignMul_one_bound (u : AnalyticCircleSobolev 1 0) :
    let g0 := signMulH0 (AnalyticCircleSobolev.toCircleSobolev le_rfl
      (AnalyticCircleSobolev.inclusion zero_le_one le_rfl (oddProj u)))
    Summable (fun k : ℤ ↦ (analyticWeight 1 0 k * ‖g0.coeff k‖) ^ 2) ∧
      ∑' k : ℤ, (analyticWeight 1 0 k * ‖g0.coeff k‖) ^ 2 ≤ 2 * ‖oddProj u‖ ^ 2 := by
  intro g0
  let h0 := signMulH0 (AnalyticCircleSobolev.toCircleSobolev le_rfl
    (AnalyticCircleSobolev.deriv (by norm_num : (0 : ℝ) + 1 ≤ 1) (oddProj u)))
  have hg0_sum := CircleSobolev.hasSum_sq_weight_mul_norm_coeff g0
  have hh0_sum := CircleSobolev.hasSum_sq_weight_mul_norm_coeff h0
  have hg0_norm : ‖g0‖ ≤ ‖oddProj u‖ := by
    calc ‖g0‖ ≤ ‖AnalyticCircleSobolev.toCircleSobolev le_rfl
            (AnalyticCircleSobolev.inclusion zero_le_one le_rfl (oddProj u))‖ :=
          norm_signMulH0_le _
      _ ≤ (2 : ℝ) ^ max (0 : ℝ) 0 *
            ‖AnalyticCircleSobolev.inclusion zero_le_one le_rfl (oddProj u)‖ :=
          AnalyticCircleSobolev.norm_toCircleSobolev_le le_rfl _
      _ ≤ 1 * ‖oddProj u‖ := by
          rw [max_self, Real.rpow_zero]
          exact mul_le_mul_of_nonneg_left
            (AnalyticCircleSobolev.norm_inclusion_le zero_le_one le_rfl _) zero_le_one
      _ = ‖oddProj u‖ := one_mul _
  have hh0_norm : ‖h0‖ ≤ ‖oddProj u‖ := by
    calc ‖h0‖ ≤ ‖AnalyticCircleSobolev.toCircleSobolev le_rfl
            (AnalyticCircleSobolev.deriv (by norm_num : (0 : ℝ) + 1 ≤ 1) (oddProj u))‖ :=
          norm_signMulH0_le _
      _ ≤ (2 : ℝ) ^ max (0 : ℝ) 0 *
            ‖AnalyticCircleSobolev.deriv (by norm_num : (0 : ℝ) + 1 ≤ 1) (oddProj u)‖ :=
          AnalyticCircleSobolev.norm_toCircleSobolev_le le_rfl _
      _ ≤ 1 * ‖oddProj u‖ := by
          rw [max_self, Real.rpow_zero]
          exact mul_le_mul_of_nonneg_left
            (AnalyticCircleSobolev.norm_deriv_le _ _) zero_le_one
      _ = ‖oddProj u‖ := one_mul _
  have hpt (k : ℤ) : (analyticWeight 1 0 k * ‖g0.coeff k‖) ^ 2 ≤
      (CircleSobolev.weight 0 k * ‖g0.coeff k‖) ^ 2 +
        (CircleSobolev.weight 0 k * ‖h0.coeff k‖) ^ 2 := by
    simp only [CircleSobolev.weight_def, Real.rpow_zero, one_mul]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [analyticWeight_def, modeBracket_zero, Real.one_rpow, zero_mul, Real.exp_zero, mul_one,
        one_mul]
      exact le_add_of_nonneg_right (sq_nonneg ‖h0.coeff 0‖)
    · have hibp := congrArg norm (ibp_oddSign_deriv u k)
      change ‖(Complex.I * k) * g0.coeff k‖ = ‖h0.coeff k‖ at hibp
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at hibp
      rw [analyticWeight_def, modeBracket_eq_abs hk, Real.rpow_one, zero_mul, Real.exp_zero,
        mul_one, hibp]
      exact le_add_of_nonneg_left (sq_nonneg ‖g0.coeff k‖)
  have hdom := hg0_sum.add hh0_sum
  have hsum := hdom.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt
  refine ⟨hsum, ?_⟩
  calc ∑' k : ℤ, (analyticWeight 1 0 k * ‖g0.coeff k‖) ^ 2
      ≤ ‖g0‖ ^ 2 + ‖h0‖ ^ 2 := (hsum.tsum_le_tsum hpt hdom.summable).trans_eq hdom.tsum_eq
    _ ≤ ‖oddProj u‖ ^ 2 + ‖oddProj u‖ ^ 2 := add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) hg0_norm 2)
        (pow_le_pow_left₀ (norm_nonneg _) hh0_norm 2)
    _ = 2 * ‖oddProj u‖ ^ 2 := by ring

private def oddSignMulOneAux (u : AnalyticCircleSobolev 1 0) : AnalyticCircleSobolev 1 0 where
  coeff := (signMulH0 (AnalyticCircleSobolev.toCircleSobolev le_rfl
    (AnalyticCircleSobolev.inclusion zero_le_one le_rfl (oddProj u)))).coeff
  memℓp := (AnalyticCircleSobolev.memℓp_iff _).2 (oddSignMul_one_bound u).1

/-- Continuous linear step-sign multiplier `u ↦ circleSign · oddProj u` on
`AnalyticCircleSobolev 1 0` with operator norm at most `√2`. -/
def oddSignMul_one : AnalyticCircleSobolev 1 0 →L[ℂ] AnalyticCircleSobolev 1 0 :=
  LinearMap.mkContinuous
    { toFun := oddSignMulOneAux
      map_add' u v := by ext k; simp [oddSignMulOneAux]
      map_smul' c u := by ext k; simp [oddSignMulOneAux] }
    (Real.sqrt 2) fun u ↦ by
      have hsq : ‖oddSignMulOneAux u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
        rw [← (AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff _).tsum_eq, mul_pow,
          Real.sq_sqrt zero_le_two]
        exact (oddSignMul_one_bound u).2.trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_oddProj_le u) 2) zero_le_two)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

theorem norm_oddSignMul_one_le (u : AnalyticCircleSobolev 1 0) :
    ‖oddSignMul_one u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : ‖oddSignMul_one u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [← (AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff _).tsum_eq, mul_pow,
      Real.sq_sqrt zero_le_two]
    exact (oddSignMul_one_bound u).2.trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_oddProj_le u) 2) zero_le_two)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

theorem evalAnalytic_oddSignMul_one (u : AnalyticCircleSobolev 1 0) (x : ℝ) :
    evalAnalytic (by norm_num : (1 : ℝ) / 2 < 1) le_rfl (oddSignMul_one u) x =
      circleSign x * evalAnalytic (by norm_num : (1 : ℝ) / 2 < 1) le_rfl (oddProj u) x := by
  have := fact_two_pi_pos
  have hhalf : (1 : ℝ) / 2 < 1 := by norm_num
  let F := CircleSobolev.toContinuousMap (2 * Real.pi) hhalf
    (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddProj u))
  let G : C(AddCircle (2 * Real.pi), ℂ) := F.comp ⟨circleAbsMap, circleAbsMap_lipschitz.continuous⟩
  have hodd : ∀ y : ℝ, F (-y : AddCircle (2 * Real.pi)) = -F (y : AddCircle (2 * Real.pi)) :=
    fun y ↦ by
      have hy := (isOddAnalytic_iff_evalAnalytic_neg hhalf le_rfl (oddProj u)).1
        (isOddAnalytic_oddProj u) y
      rw [evalAnalytic_def, evalAnalytic_def, QuotientAddGroup.mk_neg] at hy
      exact hy
  have hG_coe : ∀ y : ℝ, G (y : AddCircle (2 * Real.pi)) = circleSign y * F y :=
    fun y ↦ apply_circleAbsMap_of_odd hodd y
  have htoC : CircleSobolev.toContinuousMap (2 * Real.pi) hhalf
      (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddSignMul_one u)) = G := by
    refine (CircleSobolev.toContinuousMap_eq_iff (2 * Real.pi) hhalf _ G).2 fun k ↦ ?_
    have hcoeff : (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddSignMul_one u)).coeff k =
        (signMulH0 (AnalyticCircleSobolev.toCircleSobolev le_rfl
          (AnalyticCircleSobolev.inclusion zero_le_one le_rfl (oddProj u)))).coeff k := by
      rw [AnalyticCircleSobolev.coeff_toCircleSobolev]
      rfl
    rw [hcoeff]
    have hinc : AnalyticCircleSobolev.toCircleSobolev le_rfl
        (AnalyticCircleSobolev.inclusion zero_le_one le_rfl (oddProj u)) =
        CircleSobolev.inclusion zero_le_one
          (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddProj u)) :=
      CircleSobolev.ext (funext fun _ ↦ by simp)
    rw [hinc, coeff_signMulH0_inclusion hhalf,
      TauCeti.fourierCoeff_eq_fourierCoeffOn (-Real.pi) G k, fourierCoeffOn_eq_integral]
    have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
    simp only [hend, sub_neg_eq_add, ← two_mul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have h1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; ring
    rw [Complex.real_smul, h1]
    congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hsub : (-Real.pi + 2 * Real.pi - -Real.pi : ℝ) = 2 * Real.pi := by ring
    rw [smul_eq_mul, hG_coe y, fourier_coe_apply, hsub]
    have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑y / ↑(2 * Real.pi)) =
        Complex.exp (-Complex.I * k * y) := by
      congr 1; push_cast; field_simp [hpi]
    rw [hexp]; dsimp [F]; ring
  rw [evalAnalytic_def, evalAnalytic_def]
  exact (congrArg (fun H : C(AddCircle (2 * Real.pi), ℂ) ↦ H (x : AddCircle (2 * Real.pi)))
    htoC).trans (hG_coe x)

/-! #### Fractional & unified multiplier `oddSignMul` (`1/2 < s ≤ 1`) -/

private def oddSignMulFrac {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1) :
    AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev s 0 :=
  have := fact_two_pi_pos
  (AnalyticCircleSobolev.analyticZeroEquivCircleSobolev (s := s)).symm.toContinuousLinearMap.comp
    ((CircleSobolev.precompFractional (T := 2 * Real.pi) (by linarith : 0 < s) hs2
        circleAbsMap_lipschitz (by simp : (2 : ℝ≥0∞) ≠ ∞) map_haarAddCircle_circleAbsMap).comp
      ((AnalyticCircleSobolev.analyticZeroEquivCircleSobolev
          (s := s)).toContinuousLinearMap.comp oddProj))

private theorem toCircleSobolev_oddSignMulFrac {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1)
    (u : AnalyticCircleSobolev s 0) :
    AnalyticCircleSobolev.toCircleSobolev le_rfl (oddSignMulFrac hs1 hs2 u) =
      (have := fact_two_pi_pos
       CircleSobolev.precompFractional (T := 2 * Real.pi) (by linarith : 0 < s) hs2
         circleAbsMap_lipschitz (by simp : (2 : ℝ≥0∞) ≠ ∞) map_haarAddCircle_circleAbsMap
         (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddProj u))) := by
  have := fact_two_pi_pos
  rw [← AnalyticCircleSobolev.coe_analyticZeroEquivCircleSobolev]
  exact (AnalyticCircleSobolev.analyticZeroEquivCircleSobolev (s := s)).apply_symm_apply _

private def castSobolevEq {s t : ℝ} (h : s = t) :
    AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev t 0 := by
  subst h
  exact ContinuousLinearMap.id ℂ _

/-- Continuous linear step-sign multiplier `u ↦ circleSign · oddProj u` on
`AnalyticCircleSobolev s 0` for all `1 / 2 < s ≤ 1`. -/
def oddSignMul {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s ≤ 1) :
    AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev s 0 :=
  if hlt : s < 1 then
    oddSignMulFrac hs1 hlt
  else
    have heq : s = 1 := le_antisymm hs2 (not_lt.1 hlt)
    (castSobolevEq heq.symm).comp (oddSignMul_one.comp (castSobolevEq heq))

@[simp]
theorem oddSignMul_eq_one :
    oddSignMul (by norm_num : (1 : ℝ) / 2 < 1) le_rfl = oddSignMul_one := by
  dsimp only [oddSignMul]
  rw [dite_eq_right (lt_irrefl 1)]
  rfl

/-- Pointwise evaluation identity `evalAnalytic (oddSignMul u) x = circleSign x * (oddProj u)(x)`
for all `1 / 2 < s ≤ 1` and `x : ℝ`. -/
theorem evalAnalytic_oddSignMul {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s ≤ 1)
    (u : AnalyticCircleSobolev s 0) (x : ℝ) :
    evalAnalytic hs1 le_rfl (oddSignMul hs1 hs2 u) x =
      circleSign x * evalAnalytic hs1 le_rfl (oddProj u) x := by
  have := fact_two_pi_pos
  dsimp only [oddSignMul]
  by_cases hlt : s < 1
  · rw [dite_eq_left hlt]
    let a := AnalyticCircleSobolev.toCircleSobolev le_rfl (oddProj u)
    let F := CircleSobolev.toContinuousMap (2 * Real.pi) hs1 a
    let G : C(AddCircle (2 * Real.pi), ℂ) :=
      F.comp ⟨circleAbsMap, circleAbsMap_lipschitz.continuous⟩
    have hodd : ∀ y : ℝ, F (-y : AddCircle (2 * Real.pi)) = -F (y : AddCircle (2 * Real.pi)) :=
      fun y ↦ by
        have hy := (isOddAnalytic_iff_evalAnalytic_neg hs1 le_rfl (oddProj u)).1
          (isOddAnalytic_oddProj u) y
        rw [evalAnalytic_def, evalAnalytic_def, QuotientAddGroup.mk_neg] at hy
        exact hy
    have htoLp : CircleSobolev.toLpₗᵢ (2 * Real.pi)
        (CircleSobolev.inclusion (by linarith : 0 ≤ s)
          (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddSignMulFrac hs1 hlt u))) =
        ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ G := by
      rw [toCircleSobolev_oddSignMulFrac hs1 hlt u, CircleSobolev.inclusion_precompFractional,
        CircleSobolev.toLpₗᵢ_precomp_inclusion hs1 circleAbsMap_lipschitz.continuous]
    have htoC : CircleSobolev.toContinuousMap (2 * Real.pi) hs1
        (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddSignMulFrac hs1 hlt u)) = G := by
      refine (CircleSobolev.toContinuousMap_eq_iff (2 * Real.pi) hs1 _ G).2 fun k ↦ ?_
      have hfc : fourierCoeff
          (CircleSobolev.toLpₗᵢ (2 * Real.pi)
            (CircleSobolev.inclusion (by linarith : 0 ≤ s)
              (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddSignMulFrac hs1 hlt u)))) k =
          fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ G) k := by
        rw [htoLp]
      rw [CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * Real.pi) hs1,
        fourierCoeff_toLp, fourierCoeff_toLp, CircleSobolev.fourierCoeff_toContinuousMap] at hfc
      exact hfc.symm
    rw [evalAnalytic_def, evalAnalytic_def]
    exact (congrArg (fun H : C(AddCircle (2 * Real.pi), ℂ) ↦ H (x : AddCircle (2 * Real.pi)))
      htoC).trans (apply_circleAbsMap_of_odd hodd x)
  · have heq : s = 1 := le_antisymm hs2 (not_lt.1 hlt)
    subst heq
    rw [dite_eq_right (lt_irrefl 1)]
    exact evalAnalytic_oddSignMul_one u x

theorem evalPaper_oddSignMul {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s ≤ 1)
    (u : AnalyticCircleSobolev s 0) (x : ℝ) :
    evalPaper hs1 le_rfl (oddSignMul hs1 hs2 u) x =
      circleSign x * evalPaper hs1 le_rfl (oddProj u) x := by
  rw [evalPaper_def, evalAnalytic_oddSignMul, evalPaper_def]
  ring

/-- Fractional Gagliardo–Slobodeckij energy inequality `(3.60)` (`\label{holder}`) for
`1 / 2 < s < 1`: multiplying an odd Sobolev function by `circleSign` increases its circle
Gagliardo–Slobodeckij energy by at most a factor of `4`. -/
theorem slobodeckijEnergy_oddSignMul_le {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1)
    (u : AnalyticCircleSobolev s 0) :
    (have := fact_two_pi_pos
     CircleSobolev.slobodeckijEnergy (2 * Real.pi) s
       (CircleSobolev.inclusion (by linarith : 0 ≤ s)
         (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddSignMul hs1 hs2.le u)))) ≤
      4 *
        (have := fact_two_pi_pos
         CircleSobolev.slobodeckijEnergy (2 * Real.pi) s
           (CircleSobolev.inclusion (by linarith : 0 ≤ s)
             (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddProj u)))) := by
  have := fact_two_pi_pos
  dsimp only [oddSignMul]
  rw [dite_eq_left hs2, toCircleSobolev_oddSignMulFrac hs1 hs2 u,
    CircleSobolev.inclusion_precompFractional]
  have hle := CircleSobolev.slobodeckijEnergy_precomp_le (T := 2 * Real.pi)
    (by linarith : 0 ≤ 1 + 2 * s) circleAbsMap_lipschitz (by simp : (2 : ℝ≥0∞) ≠ ∞)
    map_haarAddCircle_circleAbsMap
    (CircleSobolev.inclusion (by linarith : 0 ≤ s)
      (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddProj u)))
  have h4 : ((2 : ℝ≥0∞) ^ 2) = 4 := by norm_num
  simpa only [NNReal.coe_one, Real.one_rpow, ENNReal.ofReal_one, mul_one, h4] using hle

/-- Positive operator-norm bound constant `C_sgn(s)` for `oddSignMul` on `1 / 2 < s ≤ 1`. -/
def oddSignMulConst (s : ℝ) : ℝ :=
  if h : 1 / 2 < s ∧ s < 1 then
    max (Real.sqrt 2) ‖oddSignMul h.1 h.2.le‖
  else
    Real.sqrt 2

theorem oddSignMulConst_def (s : ℝ) :
    oddSignMulConst s =
      if h : 1 / 2 < s ∧ s < 1 then
        max (Real.sqrt 2) ‖oddSignMul h.1 h.2.le‖
      else
        Real.sqrt 2 := by
  rfl

theorem oddSignMulConst_pos (s : ℝ) : 0 < oddSignMulConst s := by
  rw [oddSignMulConst_def]
  split_ifs
  · exact (Real.sqrt_pos.2 zero_lt_two).trans_le (le_max_left _ _)
  · exact Real.sqrt_pos.2 zero_lt_two

/-- Sobolev norm bound `‖oddSignMul u‖_{s,0} ≤ oddSignMulConst s * ‖u‖_{s,0}` for all
`1 / 2 < s ≤ 1`. -/
theorem norm_oddSignMul_le {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s ≤ 1)
    (u : AnalyticCircleSobolev s 0) :
    ‖oddSignMul hs1 hs2 u‖ ≤ oddSignMulConst s * ‖u‖ := by
  rw [oddSignMulConst_def]
  by_cases hlt : s < 1
  · rw [dite_eq_left ⟨hs1, hlt⟩]
    exact ((oddSignMul hs1 hs2).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))
  · have heq : s = 1 := le_antisymm hs2 (not_lt.1 hlt)
    subst heq
    rw [dite_eq_right (fun h ↦ lt_irrefl 1 h.2), oddSignMul_eq_one]
    exact norm_oddSignMul_one_le u

/-- `oddSignMul u` is an even Fourier series:
`(oddSignMul u).coeff (-k) = (oddSignMul u).coeff k`. -/
theorem coeff_oddSignMul_neg {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s ≤ 1)
    (u : AnalyticCircleSobolev s 0) (k : ℤ) :
    (oddSignMul hs1 hs2 u).coeff (-k) = (oddSignMul hs1 hs2 u).coeff k := by
  have := fact_two_pi_pos
  have heven : ∀ x : ℝ,
      evalAnalytic hs1 le_rfl (oddSignMul hs1 hs2 u) (-x) =
        evalAnalytic hs1 le_rfl (oddSignMul hs1 hs2 u) x := fun x ↦ by
    rw [evalAnalytic_oddSignMul, evalAnalytic_oddSignMul, circleSign_neg,
      (isOddAnalytic_iff_evalAnalytic_neg hs1 le_rfl (oddProj u)).1 (isOddAnalytic_oddProj u),
      Complex.ofReal_neg]
    ring
  let a := AnalyticCircleSobolev.toCircleSobolev le_rfl (oddSignMul hs1 hs2 u)
  have href : CircleSobolev.toContinuousMap (2 * Real.pi) hs1 (CircleSobolev.reflect a) =
      CircleSobolev.toContinuousMap (2 * Real.pi) hs1 a := by
    ext θ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [CircleSobolev.toContinuousMap_apply, CircleSobolev.toContinuousMap_apply,
      ← (Equiv.neg ℤ).tsum_eq]
    have hfour : ∀ c : ℤ, fourier (-c) (x : AddCircle (2 * Real.pi)) =
        fourier c ((-x : ℝ) : AddCircle (2 * Real.pi)) := fun c ↦ by
      simp only [fourier_coe_apply, Int.cast_neg, Complex.ofReal_neg]
      congr 1; ring
    simp only [Equiv.neg_apply, CircleSobolev.coeff_reflect, neg_neg, hfour,
      QuotientAddGroup.mk_neg]
    have hx := heven x
    rw [evalAnalytic_def, evalAnalytic_def, QuotientAddGroup.mk_neg,
      CircleSobolev.toContinuousMap_apply, CircleSobolev.toContinuousMap_apply] at hx
    exact hx
  have hseq := CircleSobolev.toContinuousMap_injective (2 * Real.pi) hs1 href
  have hcoeff := congrArg (fun b : CircleSobolev s ℂ ↦ b.coeff k) hseq
  simpa only [a, CircleSobolev.coeff_reflect, AnalyticCircleSobolev.coeff_toCircleSobolev]
    using hcoeff

/-- Compatibility of `oddSignMul` with `AnalyticCircleSobolev.inclusion` across
`1 / 2 < t ≤ s ≤ 1`. -/
theorem inclusion_oddSignMul {t s : ℝ} (ht1 : 1 / 2 < t) (hts : t ≤ s) (hs2 : s ≤ 1)
    (u : AnalyticCircleSobolev s 0) :
    AnalyticCircleSobolev.inclusion hts le_rfl (oddSignMul (ht1.trans_le hts) hs2 u) =
      oddSignMul ht1 (hts.trans hs2) (AnalyticCircleSobolev.inclusion hts le_rfl u) := by
  have := fact_two_pi_pos
  have heq : CircleSobolev.toContinuousMap (2 * Real.pi) ht1
      (AnalyticCircleSobolev.toCircleSobolev le_rfl
        (AnalyticCircleSobolev.inclusion hts le_rfl (oddSignMul (ht1.trans_le hts) hs2 u))) =
      CircleSobolev.toContinuousMap (2 * Real.pi) ht1
        (AnalyticCircleSobolev.toCircleSobolev le_rfl
          (oddSignMul ht1 (hts.trans hs2) (AnalyticCircleSobolev.inclusion hts le_rfl u))) := by
    ext θ
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [← evalAnalytic_def, ← evalAnalytic_def]
    have hodd_inc : oddProj (AnalyticCircleSobolev.inclusion hts le_rfl u) =
        AnalyticCircleSobolev.inclusion hts le_rfl (oddProj u) := by ext k; simp
    rw [evalAnalytic_inclusion, evalAnalytic_oddSignMul, evalAnalytic_oddSignMul, hodd_inc,
      evalAnalytic_inclusion]
  have hcs := CircleSobolev.toContinuousMap_injective (2 * Real.pi) ht1 heq
  ext k
  have hk := congrArg (fun b : CircleSobolev t ℂ ↦ b.coeff k) hcs
  simpa only [AnalyticCircleSobolev.coeff_toCircleSobolev] using hk

/-- Exact grid evaluation `evalPaper (interpSeq q) (μ j) = q_j` as a complex number. -/
theorem evalPaper_interpSeq (N : ℕ) {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ)
    (q : WeightedSeq N s σ) (j : LatticeIdx N) :
    evalPaper hs hσ (interpSeq N s σ q) (latticeSpacing N * j.1) = (toSiteSeq q j : ℂ) := by
  apply Complex.ext
  · rw [evalPaper_def, evalAnalytic_interpSeq N hs hσ q j, Complex.ofReal_re]
  · rw [evalPaper_def, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, evalAnalytic_interpSeq_im N hs hσ q, mul_zero, Complex.ofReal_im]

/-- Splitting of `∫_{-π}^π circleSign x * f x dx` into `(-π, 0)` and `(0, π)` for continuous `f`. -/
theorem integral_circleSign_mul_eq_sub (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ x in (-Real.pi)..Real.pi, (circleSign x : ℂ) * f x) =
      -(∫ x in (-Real.pi)..0, f x) + ∫ x in (0 : ℝ)..Real.pi, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_circleSign_mul (-Real.pi) 0 f hf)
      (intervalIntegrable_circleSign_mul 0 Real.pi f hf),
    integral_circleSign_mul_neg_pi_zero, integral_circleSign_mul_zero_pi]

/-- Integral representation of exponential Fourier coefficients of `AnalyticCircleSobolev t 0`
when `1 / 2 < t`. -/
theorem coeff_eq_integral_evalAnalytic {t : ℝ} (ht : 1 / 2 < t)
    (w : AnalyticCircleSobolev t 0) (k : ℤ) :
    w.coeff k =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ x in (-Real.pi)..Real.pi,
          evalAnalytic ht le_rfl w x * Complex.exp (-Complex.I * k * x) := by
  have := fact_two_pi_pos
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  let F := CircleSobolev.toContinuousMap (2 * Real.pi) ht
    (AnalyticCircleSobolev.toCircleSobolev le_rfl w)
  have hfc := CircleSobolev.fourierCoeff_toContinuousMap (2 * Real.pi) ht
    (AnalyticCircleSobolev.toCircleSobolev le_rfl w) k
  rw [AnalyticCircleSobolev.coeff_toCircleSobolev] at hfc
  rw [← hfc, TauCeti.fourierCoeff_eq_fourierCoeffOn (-Real.pi) F k, fourierCoeffOn_eq_integral]
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simp only [hend, sub_neg_eq_add, ← two_mul]
  have h1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; ring
  rw [Complex.real_smul, h1]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hsub : (-Real.pi + 2 * Real.pi - -Real.pi : ℝ) = 2 * Real.pi := by ring
  rw [smul_eq_mul, fourier_coe_apply, hsub]
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-k) * ↑x / ↑(2 * Real.pi)) =
      Complex.exp (-Complex.I * k * x) := by
    congr 1; push_cast; field_simp [hpi]
  rw [hexp, mul_comm]
  congr 1
  exact (evalAnalytic_def ht le_rfl w x).symm

/-- Integral representation of real-trigonometric Fourier coefficients `(trigToExpCoeff.symm v)_k`
in terms of `evalPaper` and `realTrigBasis` for `1 / 2 < s`. -/
theorem coeff_trigToExpCoeff_symm_eq_integral {s : ℝ} (hs1 : 1 / 2 < s)
    (v : AnalyticCircleSobolev s 0) (k : ℤ) :
    (trigToExpCoeff.symm v).coeff k =
      ∫ x in (-Real.pi)..Real.pi, evalPaper hs1 le_rfl v x * (realTrigBasis k x : ℂ) := by
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
  have h2pi : (Real.sqrt (2 * Real.pi) : ℂ) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul zero_le_two]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt zero_le_two
  have hsqpi : (Real.sqrt Real.pi : ℂ) ^ 2 = Real.pi := by
    norm_cast; exact Real.sq_sqrt Real.pi_pos.le
  have hvc : ∀ m : ℤ, v.coeff m =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        ∫ x in (-Real.pi)..Real.pi, evalPaper hs1 le_rfl v x * Complex.exp (-Complex.I * m * x) :=
    fun m ↦ by
      rw [coeff_eq_integral_evalAnalytic hs1 v m]
      have hfactor : (2 * Real.pi : ℂ)⁻¹ =
          (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ := by
        rw [h2pi]; field_simp [hs2, hpi]; rw [hsq2, hsqpi]
      rw [hfactor, mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [evalPaper_def]; ring
  have hint : ∀ m : ℤ, IntervalIntegrable
      (fun x : ℝ ↦ evalPaper hs1 le_rfl v x * Complex.exp (-Complex.I * m * x))
      volume (-Real.pi) Real.pi := fun m ↦ by
    have hv_cont : Continuous (evalPaper hs1 le_rfl v) := by
      rw [show evalPaper hs1 le_rfl v = fun x ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        evalAnalytic hs1 le_rfl v x from funext (evalPaper_def hs1 le_rfl v)]
      exact continuous_const.mul (continuous_evalAnalytic hs1 le_rfl v)
    exact (hv_cont.mul (by fun_prop)).intervalIntegrable _ _
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [coeff_trigToExpCoeff_symm_of_neg v hk, hvc k, hvc (-k),
      ← mul_add, ← intervalIntegral.integral_add (hint k) (hint (-k))]
    have hpull : (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        (∫ x in (-Real.pi)..Real.pi,
          evalPaper hs1 le_rfl v x * Complex.exp (-Complex.I * k * x) +
            evalPaper hs1 le_rfl v x * Complex.exp (-Complex.I * (-k : ℤ) * x)) / Real.sqrt 2 =
        ∫ x in (-Real.pi)..Real.pi,
          ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ / Real.sqrt 2) *
            (evalPaper hs1 le_rfl v x * Complex.exp (-Complex.I * k * x) +
              evalPaper hs1 le_rfl v x * Complex.exp (-Complex.I * (-k : ℤ) * x)) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hpull]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [realTrigBasis_of_neg hk, h2pi, Complex.ofReal_div, Complex.ofReal_cos, Complex.cos]
    push_cast
    have he1 : Complex.exp (-(k : ℂ) * x * Complex.I) = Complex.exp (-Complex.I * k * x) := by
      congr 1; ring
    have he2 : Complex.exp (-(-(k : ℂ) * x) * Complex.I) = Complex.exp (Complex.I * k * x) := by
      congr 1; ring
    have he3 : Complex.exp (-Complex.I * -(k : ℂ) * x) = Complex.exp (Complex.I * k * x) := by
      congr 1; ring
    rw [he1, he2, he3]
    field_simp [hs2, hpi]; rw [hsq2]; ring
  · rw [coeff_trigToExpCoeff_symm_zero, hvc 0, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [realTrigBasis_zero]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_div,
      Complex.ofReal_one]
    ring
  · rw [coeff_trigToExpCoeff_symm_of_pos v hk, hvc k, hvc (-k),
      ← mul_sub, ← intervalIntegral.integral_sub (hint k) (hint (-k))]
    have hpull : Complex.I * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
        (∫ x in (-Real.pi)..Real.pi,
          evalPaper hs1 le_rfl v x * Complex.exp (-Complex.I * k * x) -
            evalPaper hs1 le_rfl v x * Complex.exp (-Complex.I * (-k : ℤ) * x))) / Real.sqrt 2 =
        ∫ x in (-Real.pi)..Real.pi,
          (Complex.I * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ / Real.sqrt 2) *
            (evalPaper hs1 le_rfl v x * Complex.exp (-Complex.I * k * x) -
              evalPaper hs1 le_rfl v x * Complex.exp (-Complex.I * (-k : ℤ) * x)) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hpull]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [realTrigBasis_of_pos hk, h2pi, Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
    push_cast
    have he1 : Complex.exp (-((k : ℂ) * x) * Complex.I) = Complex.exp (-Complex.I * k * x) := by
      congr 1; ring
    have he2 : Complex.exp ((k : ℂ) * x * Complex.I) = Complex.exp (Complex.I * k * x) := by
      congr 1; ring
    have he3 : Complex.exp (-Complex.I * -(k : ℂ) * x) = Complex.exp (Complex.I * k * x) := by
      congr 1; ring
    rw [he1, he2, he3]
    field_simp [hs2, hpi]; rw [hsq2]; ring

end Papers.arxiv_0802_2211
