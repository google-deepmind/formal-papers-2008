module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Tang, Ruoheng Liu, Predrag
   Spasojevic, H. Vincent Poor, "Interference-Assisted Secret Communication", arXiv:0804.1382
   (v1), https://arxiv.org/abs/0804.1382, DOI: https://doi.org/10.1109/TIT.2011.2121450.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0804_1382.GaussianCode
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Density Ratios, Ball-Truncated Ensembles, and Threshold Decoders

Density-ratio calculus, sub-Gaussian quadratic concentration, ball-truncated Gaussian codebook
ensembles (`gBall`, `btG`, `gCode`, `ensM`), eavesdropper mutual-information density upper bound
(`mutualInfo_codeMessageEavesdropper_gCode_le`), and TIN/MAC threshold decoder error bounds
(`avgBlockError_tin_expectation_le`, `avgBlockError_mac_expectation_le`) for `arXiv:0804.1382v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Papers.arxiv_0804_1382
open InformationTheory MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_0804_1382

/-! ### Gaussian density ratios, concentration, ball truncation, and codebook ensembles -/

section GaussianRatiosAndBall

private lemma natPos {K : ℕ} [NeZero K] : (0 : ℝ) < K :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))

/-- Product of `n` i.i.d. centered Gaussian measures `N(0, v)` on `Fin n → ℝ`. -/
abbrev piG (n : ℕ) (v : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 v.toNNReal

/-- Product of shifted Gaussian measures `N(m_i, v)` on `Fin n → ℝ`. -/
abbrev piGM {n : ℕ} (m : Fin n → ℝ) (v : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n ↦ gaussianReal (m i) v.toNNReal

/-- Uniform probability measure on `Fin K`. -/
abbrev unifF (K : ℕ) [NeZero K] : Measure (Fin K) :=
  (PMF.uniformFintype (Fin K)).toMeasure

private abbrev chR {n : ℕ} (a : ℝ) (x₁ x₂ : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (x₁ i + √a * x₂ i) 1

/-- `n`-fold eavesdropper output law `N(√a x₁ + x₂, I)` given channel inputs `(x₁, x₂)`. -/
abbrev chE {n : ℕ} (a : ℝ) (x₁ x₂ : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (√a * x₁ i + x₂ i) 1

/-- Measurability of coordinatewise linear combinations `c₁ * f + c₂ * g` into `Fin n → ℝ`. -/
lemma mPiLin {α : Type*} [MeasurableSpace α] {n : ℕ} (c₁ c₂ : ℝ) {f g : α → Fin n → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x i ↦ c₁ * f x i + c₂ * g x i :=
  measurable_pi_iff.mpr fun i ↦ (measurable_const.mul ((measurable_pi_apply i).comp hf)).add
    (measurable_const.mul ((measurable_pi_apply i).comp hg))

private lemma mPiAddS {α : Type*} [MeasurableSpace α] {n : ℕ} (c : ℝ) {f g : α → Fin n → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x i ↦ f x i + c * g x i := by
  simpa only [one_mul] using mPiLin 1 c hf hg

/-- Measurability of `c * g` into `Fin n → ℝ`. -/
lemma mPiSmul {α : Type*} [MeasurableSpace α] {n : ℕ} (c : ℝ) {g : α → Fin n → ℝ}
    (hg : Measurable g) : Measurable fun x i ↦ c * g x i :=
  measurable_pi_iff.mpr fun i ↦ measurable_const.mul ((measurable_pi_apply i).comp hg)

/-- One-dimensional Gaussian density ratio `p_{N(m₁, v₁)}(y) / p_{N(m₂, v₂)}(y)`. -/
@[expose] def gRat1 (m₁ v₁ m₂ v₂ y : ℝ) : ℝ :=
  gaussianPDFReal m₁ v₁.toNNReal y / gaussianPDFReal m₂ v₂.toNNReal y

/-- Definitional unfolding of `gRat1`. -/
lemma gRat1_def (m₁ v₁ m₂ v₂ y : ℝ) :
    gRat1 m₁ v₁ m₂ v₂ y = gaussianPDFReal m₁ v₁.toNNReal y / gaussianPDFReal m₂ v₂.toNNReal y :=
  rfl

/-- `n`-fold product Gaussian density ratio `∏_i gRat1 (m₁ i) v₁ (m₂ i) v₂ (y i)`. -/
@[expose] def gRatN {n : ℕ} (m₁ m₂ : Fin n → ℝ) (v₁ v₂ : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gRat1 (m₁ i) v₁ (m₂ i) v₂ (y i)

/-- Definitional unfolding of `gRatN`. -/
lemma gRatN_def {n : ℕ} (m₁ m₂ : Fin n → ℝ) (v₁ v₂ : ℝ) (y : Fin n → ℝ) :
    gRatN m₁ m₂ v₁ v₂ y = ∏ i : Fin n, gRat1 (m₁ i) v₁ (m₂ i) v₂ (y i) := rfl

/-- Conversion of `0 < v` to `v.toNNReal ≠ 0`. -/
lemma toNNPos {v : ℝ} (hv : 0 < v) : v.toNNReal ≠ 0 :=
  ne_of_apply_ne NNReal.toReal (by simp [Real.coe_toNNReal _ hv.le, hv.ne'])

/-- Strict positivity of `gRat1` for positive variances. -/
lemma gRat1_pos {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (m₁ m₂ y : ℝ) :
    0 < gRat1 m₁ v₁ m₂ v₂ y :=
  div_pos (gaussianPDFReal_pos _ _ _ (toNNPos hv₁)) (gaussianPDFReal_pos _ _ _ (toNNPos hv₂))

/-- Strict positivity of `gRatN` for positive variances. -/
lemma gRatN_pos {n : ℕ} {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (m₁ m₂ y : Fin n → ℝ) :
    0 < gRatN m₁ m₂ v₁ v₂ y := Finset.prod_pos fun _ _ ↦ gRat1_pos hv₁ hv₂ _ _ _

private lemma mRat1 {α : Type*} [MeasurableSpace α] {v₁ v₂ : ℝ} {m₁ m₂ y : α → ℝ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) (hy : Measurable y) :
    Measurable fun x ↦ gRat1 (m₁ x) v₁ (m₂ x) v₂ (y x) :=
  (measurable_uncurry_gaussianPDFReal.comp (hm₁.prodMk (measurable_const.prodMk hy))).div
    (measurable_uncurry_gaussianPDFReal.comp (hm₂.prodMk (measurable_const.prodMk hy)))

/-- Measurability of `gRatN` in parameter/observation maps. -/
lemma mRatN {α : Type*} [MeasurableSpace α] {n : ℕ} (v₁ v₂ : ℝ) {m₁ m₂ y : α → Fin n → ℝ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) (hy : Measurable y) :
    Measurable fun x ↦ gRatN (m₁ x) (m₂ x) v₁ v₂ (y x) :=
  Finset.measurable_prod _ fun i _ ↦ mRat1 ((measurable_pi_apply i).comp hm₁)
    ((measurable_pi_apply i).comp hm₂) ((measurable_pi_apply i).comp hy)

/-- Measurability of `Real.log ∘ gRatN` in parameter/observation maps. -/
lemma mLogRatN {α : Type*} [MeasurableSpace α] {n : ℕ} (v₁ v₂ : ℝ)
    {m₁ m₂ y : α → Fin n → ℝ} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) (hy : Measurable y) :
    Measurable fun x ↦ Real.log (gRatN (m₁ x) (m₂ x) v₁ v₂ (y x)) :=
  Real.measurable_log.comp (mRatN v₁ v₂ hm₁ hm₂ hy)

private lemma log_gRat1 {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (m₁ m₂ y : ℝ) :
    Real.log (gRat1 m₁ v₁ m₂ v₂ y) =
      2⁻¹ * Real.log (v₂ / v₁) - (y - m₁) ^ 2 / (2 * v₁) + (y - m₂) ^ 2 / (2 * v₂) := by
  have hp₁ := gaussianPDFReal_pos m₁ v₁.toNNReal y (toNNPos hv₁)
  have hp₂ := gaussianPDFReal_pos m₂ v₂.toNNReal y (toNNPos hv₂)
  rw [gRat1, Real.log_div hp₁.ne' hp₂.ne', gaussianPDFReal, gaussianPDFReal,
    Real.coe_toNNReal _ hv₁.le, Real.coe_toNNReal _ hv₂.le, Real.log_mul (by positivity)
      (Real.exp_pos _).ne', Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_exp, Real.log_inv, Real.log_inv, Real.log_sqrt (by positivity),
    Real.log_sqrt (by positivity), Real.log_mul (by positivity) hv₁.ne',
    Real.log_mul (by positivity) hv₂.ne', Real.log_div hv₂.ne' hv₁.ne']; ring

/-- Log-sum expansion of `Real.log (gRatN m₁ m₂ v₁ v₂ y)`. -/
lemma log_gRatN {n : ℕ} {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (m₁ m₂ y : Fin n → ℝ) :
    Real.log (gRatN m₁ m₂ v₁ v₂ y) = ∑ i : Fin n, Real.log (gRat1 (m₁ i) v₁ (m₂ i) v₂ (y i)) :=
  Real.log_prod fun _ _ ↦ (gRat1_pos hv₁ hv₂ _ _ _).ne'

/-- Pointwise quadratic upper bound on `gRatN m₁ 0 v₁ v₂ y`. -/
lemma gRatN_zero_le {n : ℕ} {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (m₁ y : Fin n → ℝ) :
    gRatN m₁ 0 v₁ v₂ y ≤
      (v₂ / v₁) ^ ((n : ℝ) / 2) * Real.exp ((2 * v₂)⁻¹ * ∑ i : Fin n, (y i) ^ 2) := by
  have h1d (i : Fin n) :
      gRat1 (m₁ i) v₁ 0 v₂ (y i) ≤ Real.sqrt (v₂ / v₁) * Real.exp ((y i) ^ 2 / (2 * v₂)) := by
    rw [gRat1, gaussianPDFReal, gaussianPDFReal, Real.coe_toNNReal _ hv₁.le,
      Real.coe_toNNReal _ hv₂.le, sub_zero, div_eq_mul_inv, mul_inv, inv_inv]
    have h1 : Real.exp (-(y i - m₁ i) ^ 2 / (2 * v₁)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have h2 : (Real.exp (-((y i) ^ 2) / (2 * v₂)))⁻¹ = Real.exp ((y i) ^ 2 / (2 * v₂)) := by
      rw [← Real.exp_neg]; congr 1; ring
    have h3 : (Real.sqrt (2 * π * v₁))⁻¹ * Real.sqrt (2 * π * v₂) = Real.sqrt (v₂ / v₁) := by
      rw [← div_eq_inv_mul, ← Real.sqrt_div (by positivity)]; congr 1; field_simp
    calc _ ≤ (Real.sqrt (2 * π * v₁))⁻¹ * 1 *
          (Real.sqrt (2 * π * v₂) * (Real.exp (-((y i) ^ 2) / (2 * v₂)))⁻¹) := by gcongr
      _ = _ := by rw [mul_one, h2, ← mul_assoc, h3]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ (gRat1_pos hv₁ hv₂ _ _ _).le) fun i _ ↦
    h1d i).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Finset.sum_div, div_eq_inv_mul (∑ i, (y i) ^ 2)]; congr 2; ring

/-- Radon–Nikodym representation of `piGM m₁ v₁` with respect to `piGM m₂ v₂`. -/
lemma pi_gaussianReal_eq_withDensity_gRatN {n : ℕ} {v₁ v₂ : ℝ} (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (m₁ m₂ : Fin n → ℝ) : piGM m₁ v₁ =
      (piGM m₂ v₂).withDensity fun y ↦ ENNReal.ofReal (gRatN m₁ m₂ v₁ v₂ y) := by
  have h1d (i : Fin n) : (gaussianReal (m₁ i) v₁.toNNReal : Measure ℝ) =
      (gaussianReal (m₂ i) v₂.toNNReal).withDensity
        fun y ↦ ENNReal.ofReal (gRat1 (m₁ i) v₁ (m₂ i) v₂ y) := by
    rw [gaussianReal_of_var_ne_zero _ (toNNPos hv₁), gaussianPDF_def,
      gaussianReal_of_var_ne_zero _ (toNNPos hv₂), gaussianPDF_def,
      show (fun y ↦ ENNReal.ofReal (gRat1 (m₁ i) v₁ (m₂ i) v₂ y)) = fun y ↦ ENNReal.ofReal
        ((gaussianPDFReal (m₁ i) v₁.toNNReal / gaussianPDFReal (m₂ i) v₂.toNNReal) y) from rfl,
      ← withDensity_mul _ (measurable_gaussianPDFReal _ _).ennreal_ofReal
        ((measurable_gaussianPDFReal _ _).div (measurable_gaussianPDFReal _ _)).ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hp₂ := gaussianPDFReal_pos (m₂ i) v₂.toNNReal y (toNNPos hv₂)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hp₂.le, Pi.div_apply, mul_div_cancel₀ _ hp₂.ne']
  have hm (i : Fin n) : Measurable fun y : ℝ ↦ ENNReal.ofReal (gRat1 (m₁ i) v₁ (m₂ i) v₂ y) :=
    (mRat1 (v₁ := v₁) (v₂ := v₂) measurable_const measurable_const measurable_id
      (m₁ := fun _ ↦ m₁ i) (m₂ := fun _ ↦ m₂ i)).ennreal_ofReal
  have (i : Fin n) : IsProbabilityMeasure ((gaussianReal (m₂ i) v₂.toNNReal : Measure ℝ)
      |>.withDensity fun y ↦ ENNReal.ofReal (gRat1 (m₁ i) v₁ (m₂ i) v₂ y)) := by
    rw [← h1d i]; infer_instance
  rw [piGM, funext h1d, TauCeti.pi_withDensity _ hm]
  exact withDensity_congr_ae (ae_of_all _ fun y ↦ (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    (gRat1_pos hv₁ hv₂ (m₁ i) (m₂ i) (y i)).le).symm)

private lemma integral_gaussianPDFReal_comp_affine {v₁ Q : ℝ} (hv₁ : 0 < v₁) (hQ : 0 ≤ Q)
    (b c y : ℝ) : ∫ x, gaussianPDFReal (b + c * x) v₁.toNNReal y ∂(gaussianReal 0 Q.toNNReal) =
      gaussianPDFReal b (v₁ + c ^ 2 * Q).toNNReal y := by
  rcases hQ.eq_or_lt with rfl | hQpos; · simp
  rcases eq_or_ne c 0 with rfl | hc; · simp [gaussianPDFReal, integral_const, probReal_univ]
  set V := v₁ + c ^ 2 * Q; have hV : 0 < V := by positivity
  set v' := v₁ * Q / V; have hv' : 0 < v' := by positivity
  set m' := c * Q * (y - b) / V
  have heq (x : ℝ) : gaussianPDFReal 0 Q.toNNReal x • gaussianPDFReal (b + c * x) v₁.toNNReal y =
      gaussianPDFReal b V.toNNReal y * gaussianPDFReal m' v'.toNNReal x := by
    simp only [smul_eq_mul, gaussianPDFReal, sub_zero, Real.coe_toNNReal _ hQpos.le,
      Real.coe_toNNReal _ hv₁.le, Real.coe_toNNReal _ hV.le, Real.coe_toNNReal _ hv'.le]
    have halg : -x ^ 2 / (2 * Q) + -(y - (b + c * x)) ^ 2 / (2 * v₁) =
        -(y - b) ^ 2 / (2 * V) + -(x - m') ^ 2 / (2 * v') := by
      dsimp only [V, v', m']; field_simp [hv₁.ne', hQpos.ne', hV.ne']; ring
    have hpref : (Real.sqrt (2 * π * Q))⁻¹ * (Real.sqrt (2 * π * v₁))⁻¹ =
        (Real.sqrt (2 * π * V))⁻¹ * (Real.sqrt (2 * π * v'))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2; dsimp only [V, v']; field_simp [hV.ne']
    calc _ = ((Real.sqrt (2 * π * Q))⁻¹ * (Real.sqrt (2 * π * v₁))⁻¹) * (Real.exp (-x ^ 2 /
          (2 * Q)) * Real.exp (-(y - (b + c * x)) ^ 2 / (2 * v₁))) := by ring
      _ = _ := by rw [hpref, ← Real.exp_add, halg, Real.exp_add]; ring
  rw [integral_gaussianReal_eq_integral_smul (toNNPos hQpos), funext heq, integral_const_mul,
    integral_gaussianPDFReal_eq_one m' (toNNPos hv'), mul_one]

/-- Expectation of `gRatN (b + c x) m₂ v₁ v₂ y` over `x ~ N(0, Q I)`. -/
lemma lintegral_gRatN_affine {n : ℕ} {v₁ v₂ Q : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hQ : 0 ≤ Q) (b m₂ y : Fin n → ℝ) (c : ℝ) :
    ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (gRatN (fun i ↦ b i + c * x i) m₂ v₁ v₂ y) ∂piG n Q =
      ENNReal.ofReal (gRatN b m₂ (v₁ + c ^ 2 * Q) v₂ y) := by
  let f i t := ENNReal.ofReal (gRat1 (b i + c * t) v₁ (m₂ i) v₂ (y i))
  have hf (i) : Measurable (f i) := (mRat1 (measurable_const.add
    (measurable_const.mul measurable_id)) measurable_const measurable_const).ennreal_ofReal
  rw [show (fun x : Fin n → ℝ ↦ ENNReal.ofReal (gRatN (fun i ↦ b i + c * x i) m₂ v₁ v₂ y)) =
      fun x ↦ ∏ i, f i (x i) from funext fun _ ↦ ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        (gRat1_pos hv₁ hv₂ _ _ _).le, TauCeti.lintegral_fintype_prod_eq_prod _ hf]
  have h1d (i : Fin n) : ∫⁻ x, f i x ∂(gaussianReal 0 Q.toNNReal) =
      ENNReal.ofReal (gRat1 (b i) (v₁ + c ^ 2 * Q) (m₂ i) v₂ (y i)) := by
    have hm_g : Measurable fun x : ℝ ↦ gaussianPDFReal (b i + c * x) v₁.toNNReal (y i) :=
      measurable_uncurry_gaussianPDFReal.comp ((measurable_const.add
        (measurable_const.mul measurable_id)).prodMk (measurable_const.prodMk measurable_const))
    have hint : Integrable (fun x ↦ gRat1 (b i + c * x) v₁ (m₂ i) v₂ (y i))
        (gaussianReal 0 Q.toNNReal) := by
      simp_rw [gRat1, div_eq_mul_inv]
      refine (Integrable.of_bound hm_g.aestronglyMeasurable (Real.sqrt (2 * π * v₁))⁻¹
        (ae_of_all _ fun x ↦ ?_)).mul_const _
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal,
        Real.coe_toNNReal _ hv₁.le]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦
      (gRat1_pos hv₁ hv₂ _ _ _).le)]
    simp_rw [gRat1, div_eq_mul_inv, integral_mul_const,
      integral_gaussianPDFReal_comp_affine hv₁ hQ (b i) c (y i)]
  simp_rw [h1d]
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (gRat1_pos (by positivity) hv₂ _ _ _).le).symm

/-- Joint Gaussian expectation normalization for `gRatN (c₁ x₁ + c₂ x₂) 0 v₁ V y`. -/
lemma lintegral_gRatN_prod_eq_one {n : ℕ} {v₁ Q₁ Q₂ : ℝ} (hv₁ : 0 < v₁) (hQ₁ : 0 ≤ Q₁)
    (hQ₂ : 0 ≤ Q₂) (c₁ c₂ : ℝ) (y : Fin n → ℝ) :
    ∫⁻ p : (Fin n → ℝ) × (Fin n → ℝ), ENNReal.ofReal (gRatN (fun i ↦ c₁ * p.1 i + c₂ * p.2 i) 0
      v₁ (v₁ + c₁ ^ 2 * Q₁ + c₂ ^ 2 * Q₂) y) ∂((piG n Q₁).prod (piG n Q₂)) = 1 := by
  set V := v₁ + c₁ ^ 2 * Q₁ + c₂ ^ 2 * Q₂; have hV : 0 < V := by positivity
  rw [lintegral_prod _ (mRatN v₁ V (mPiLin c₁ c₂ measurable_fst measurable_snd) measurable_const
    measurable_const).ennreal_ofReal.aemeasurable]
  simp_rw [fun x₁ : Fin n → ℝ ↦ lintegral_gRatN_affine (n := n) hv₁ hV hQ₂ (fun i ↦ c₁ * x₁ i) 0
    y c₂]
  have houter := lintegral_gRatN_affine (n := n) (by positivity : 0 < v₁ + c₂ ^ 2 * Q₂) hV hQ₁
    (0 : Fin n → ℝ) 0 y c₁
  simp only [Pi.zero_apply, zero_add, show v₁ + c₂ ^ 2 * Q₂ + c₁ ^ 2 * Q₁ = V by dsimp [V]; ring]
    at houter
  rw [houter, show gRatN (0 : Fin n → ℝ) 0 V V y = 1 by simp [gRatN, gRat1,
    div_self (gaussianPDFReal_pos _ _ _ (toNNPos hV)).ne'], ENNReal.ofReal_one]

/-- Marginal evaluation integral over a product probability measure. -/
lemma integral_pi_eval {n : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (i : Fin n) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫ ω : Fin n → α, f (ω i) ∂(Measure.pi fun _ ↦ μ) = ∫ t, f t ∂μ := by
  have hm : (Measure.pi fun _ : Fin n ↦ μ).map (fun ω ↦ ω i) = μ :=
    (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
  have hf' : AEStronglyMeasurable f ((Measure.pi fun _ : Fin n ↦ μ).map (fun ω ↦ ω i)) := by
    rw [hm]; exact hf
  exact (integral_map (measurable_pi_apply i).aemeasurable hf').symm.trans (by rw [hm])

/-- Single-letter Gaussian channel law `(X₁, X₂, Z)` with `X₁ ~ N(0, Q₁)`, `X₂ ~ N(0, Q₂)`,
`Z ~ N(0, 1)`. -/
abbrev γ₃ (Q₁ Q₂ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (gaussianReal 0 Q₁.toNNReal).prod ((gaussianReal 0 Q₂.toNNReal).prod (gaussianReal 0 1))

/-- Probability-measure instance for `γ₃ Q₁ Q₂`. -/
private instance instIsProbabilityMeasureGamma3 (Q₁ Q₂ : ℝ) :
    IsProbabilityMeasure (γ₃ Q₁ Q₂) := by
  dsimp [γ₃]; infer_instance

/-- Square of an `L⁴` function lies in `L²`. -/
lemma memLp_sq_of_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 4 μ) : MemLp (fun x ↦ f x ^ 2) 2 μ := by
  change MemLp (f ^ 2) 2 μ; rw [memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2),
    show (fun x ↦ (f ^ 2) x ^ 2) = fun x ↦ ‖f x‖ ^ (4 : ℝ) from funext fun x ↦ by
      rw [Pi.pow_apply, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← sq_abs (f x)]; ring]
  exact hf.integrable_norm_rpow (by norm_num) (by norm_num)

/-- Linear Gaussian combination `d₁ X₁ + d₂ X₂ + Z` belongs to `L⁴(γ₃ Q₁ Q₂)`. -/
lemma memLp_four_lin_γ₃ (Q₁ Q₂ d₁ d₂ : ℝ) :
    MemLp (fun t : ℝ × ℝ × ℝ ↦ d₁ * t.1 + d₂ * t.2.1 + t.2.2) 4 (γ₃ Q₁ Q₂) :=
  (((memLp_id_gaussianReal 4).comp_measurePreserving measurePreserving_fst).const_mul d₁ |>.add
    (((memLp_id_gaussianReal 4).comp_measurePreserving
      measurePreserving_fst).comp_measurePreserving measurePreserving_snd |>.const_mul d₂)).add
    (((memLp_id_gaussianReal 4).comp_measurePreserving
      measurePreserving_snd).comp_measurePreserving measurePreserving_snd)

private lemma integral_affine_sq_gaussianReal (c a : ℝ) (v : ℝ≥0) :
    ∫ x, (c + a * x) ^ 2 ∂(gaussianReal 0 v) = c ^ 2 + a ^ 2 * v := by
  rw [← integral_map (by fun_prop : Measurable fun x : ℝ ↦ c + a * x).aemeasurable
    (by fun_prop : Measurable fun y : ℝ ↦ y ^ 2).aestronglyMeasurable,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero,
    TauCeti.Probability.integral_sq_gaussianReal]; simp [add_comm]

private lemma integral_lin_sq_γ₃ (Q₁ Q₂ : ℝ) (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) (u₁ u₂ : ℝ) :
    ∫ t : ℝ × ℝ × ℝ, (u₁ * t.1 + u₂ * t.2.1 + t.2.2) ^ 2 ∂(γ₃ Q₁ Q₂) =
      u₁ ^ 2 * Q₁ + u₂ ^ 2 * Q₂ + 1 := by
  have hint := (memLp_sq_of_four (memLp_four_lin_γ₃ Q₁ Q₂ u₁ u₂)).integrable one_le_two
  have hmid (x₁ : ℝ) : ∫ p : ℝ × ℝ, (u₁ * x₁ + u₂ * p.1 + p.2) ^ 2
      ∂((gaussianReal 0 Q₂.toNNReal).prod (gaussianReal 0 1)) =
      (u₁ * x₁) ^ 2 + (u₂ ^ 2 * Q₂ + 1) := by
    have hi2 : Integrable (fun p : ℝ × ℝ ↦ (u₁ * x₁ + u₂ * p.1 + p.2) ^ 2)
        ((gaussianReal 0 Q₂.toNNReal).prod (gaussianReal 0 1)) :=
      (((memLp_const (u₁ * x₁)).add ((memLp_id_gaussianReal 2).comp_measurePreserving
        measurePreserving_fst |>.const_mul u₂)).add
        ((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_snd)).integrable_sq
    have hi1 : Integrable (fun p₁ : ℝ ↦ (u₁ * x₁ + u₂ * p₁) ^ 2) (gaussianReal 0 Q₂.toNNReal) :=
      ((memLp_const (u₁ * x₁)).add
        ((memLp_id_gaussianReal (v := Q₂.toNNReal) 2).const_mul u₂)).integrable_sq
    rw [integral_prod _ hi2]
    simp_rw [fun p₁ : ℝ ↦ by simpa using integral_affine_sq_gaussianReal (u₁ * x₁ + u₂ * p₁) 1 1]
    rw [integral_add hi1 (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_affine_sq_gaussianReal, Real.coe_toNNReal _ hQ₂]; ring
  have hi0 : Integrable (fun x₁ : ℝ ↦ (u₁ * x₁) ^ 2) (gaussianReal 0 Q₁.toNNReal) :=
    ((memLp_id_gaussianReal (v := Q₁.toNNReal) 2).const_mul u₁).integrable_sq
  rw [integral_prod _ hint]; simp_rw [hmid]
  rw [integral_add hi0 (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    show (fun x₁ : ℝ ↦ (u₁ * x₁) ^ 2) = fun x₁ ↦ (0 + u₁ * x₁) ^ 2 by ext; ring,
    integral_affine_sq_gaussianReal, Real.coe_toNNReal _ hQ₁]; ring

/-- `L²` integrability and exact expectation of single-letter Gaussian log-density ratios on
`γ₃ Q₁ Q₂`. -/
lemma integral_log_gRat1_γ₃ {Q₁ Q₂ v₁ v₂ : ℝ} (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (c₁ c₂ α₁ α₂ β₁ β₂ : ℝ) :
    let f : ℝ × ℝ × ℝ → ℝ := fun t ↦ Real.log (gRat1 (α₁ * t.1 + α₂ * t.2.1) v₁
      (β₁ * t.1 + β₂ * t.2.1) v₂ (c₁ * t.1 + c₂ * t.2.1 + t.2.2))
    MemLp f 2 (γ₃ Q₁ Q₂) ∧ ∫ t, f t ∂(γ₃ Q₁ Q₂) = 2⁻¹ * Real.log (v₂ / v₁) -
      ((c₁ - α₁) ^ 2 * Q₁ + (c₂ - α₂) ^ 2 * Q₂ + 1) / (2 * v₁) +
      ((c₁ - β₁) ^ 2 * Q₁ + (c₂ - β₂) ^ 2 * Q₂ + 1) / (2 * v₂) := by
  intro f
  have h1 := memLp_sq_of_four (memLp_four_lin_γ₃ Q₁ Q₂ (c₁ - α₁) (c₂ - α₂))
  have h2 := memLp_sq_of_four (memLp_four_lin_γ₃ Q₁ Q₂ (c₁ - β₁) (c₂ - β₂))
  have hf : f = fun t ↦ 2⁻¹ * Real.log (v₂ / v₁) - (2 * v₁)⁻¹ * ((c₁ - α₁) * t.1 + (c₂ - α₂) *
      t.2.1 + t.2.2) ^ 2 + (2 * v₂)⁻¹ * ((c₁ - β₁) * t.1 + (c₂ - β₂) * t.2.1 + t.2.2) ^ 2 := by
    ext t; simp only [f, log_gRat1 hv₁ hv₂]; ring
  refine ⟨hf ▸ ((memLp_const _).sub (h1.const_mul _)).add (h2.const_mul _), ?_⟩
  have h1i := (h1.integrable one_le_two).const_mul (2 * v₁)⁻¹
  have h2i := (h2.integrable one_le_two).const_mul (2 * v₂)⁻¹
  rw [hf]; dsimp only
  have hadd := integral_add ((integrable_const (2⁻¹ * Real.log (v₂ / v₁))).sub h1i) h2i
  have hsub := integral_sub (integrable_const (2⁻¹ * Real.log (v₂ / v₁))) h1i
  simp only [Pi.sub_apply, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_lin_sq_γ₃ Q₁ Q₂ hQ₁ hQ₂] at hadd hsub
  rw [hadd, hsub]; ring

private lemma measurable_pi_γ₃_map (n : ℕ) (c₁ c₂ : ℝ) :
    Measurable (fun ω : Fin n → ℝ × ℝ × ℝ ↦ ((fun i ↦ (ω i).1, fun i ↦ (ω i).2.1),
      fun i ↦ c₁ * (ω i).1 + c₂ * (ω i).2.1 + (ω i).2.2)) := by fun_prop

/-- Identification of the joint Gaussian input–output block law as a pushforward of `(γ₃ Q₁ Q₂)^n`.
-/
lemma channel_prod_eq_map_pi_γ₃ (n : ℕ) (Q₁ Q₂ c₁ c₂ : ℝ) :
    let κ : Kernel ((Fin n → ℝ) × (Fin n → ℝ)) (Fin n → ℝ) :=
      { toFun := fun z ↦ Measure.pi fun i ↦ gaussianReal (c₁ * z.1 i + c₂ * z.2 i) 1
        measurable' := measurable_pi_gaussianReal n _ (mPiLin c₁ c₂ measurable_fst
          measurable_snd) }
    (((piG n Q₁).prod (piG n Q₂)) ⊗ₘ κ) = (Measure.pi fun _ : Fin n ↦ γ₃ Q₁ Q₂).map
      (fun ω : Fin n → ℝ × ℝ × ℝ ↦ ((fun i ↦ (ω i).1, fun i ↦ (ω i).2.1),
        fun i ↦ c₁ * (ω i).1 + c₂ * (ω i).2.1 + (ω i).2.2)) := by
  intro κ; have : IsMarkovKernel κ := ⟨fun z ↦ by dsimp [κ]; infer_instance⟩
  have hpi : (((piG n Q₁).prod (piG n Q₂)).prod (piG n 1)) =
      (Measure.pi fun _ : Fin n ↦ γ₃ Q₁ Q₂).map (fun ω : Fin n → ℝ × ℝ × ℝ ↦
        ((fun i ↦ (ω i).1, fun i ↦ (ω i).2.1), fun i ↦ (ω i).2.2)) := by
    rw [show piG n 1 = Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ) by simp [piG]]
    exact (((measurePreserving_prodAssoc (piG n Q₁) (piG n Q₂) _).symm.comp
      ((MeasurePreserving.id _).prod (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (fun _ ↦ gaussianReal 0 Q₂.toNNReal) (fun _ ↦ gaussianReal 0 1)))).comp
      (measurePreserving_arrowProdEquivProdArrow ℝ (ℝ × ℝ) (Fin n)
        (fun _ ↦ gaussianReal 0 Q₁.toNNReal)
        (fun _ ↦ (gaussianReal 0 Q₂.toNNReal).prod (gaussianReal 0 1)))).map_eq.symm
  ext s hs
  have hrow (z : (Fin n → ℝ) × (Fin n → ℝ)) : κ z (Prod.mk z ⁻¹' s) = (piG n 1)
      ((fun η : Fin n → ℝ ↦ fun i ↦ c₁ * z.1 i + c₂ * z.2 i + η i) ⁻¹' (Prod.mk z ⁻¹' s)) := by
    have hκz : κ z = (piG n 1).map (fun η i ↦ c₁ * z.1 i + c₂ * z.2 i + η i) := by
      dsimp only [κ]; rw [piG, Real.toNNReal_one]; exact pi_gaussianReal_eq_map_add _
    have hm_add : Measurable fun η : Fin n → ℝ ↦ fun i ↦ c₁ * z.1 i + c₂ * z.2 i + η i :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_pi_apply i)
    rw [hκz, Measure.map_apply hm_add (hs.preimage measurable_prodMk_left)]
  let g : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) →
      ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) :=
    fun q ↦ (q.1, fun i ↦ c₁ * q.1.1 i + c₂ * q.1.2 i + q.2 i)
  have hg : Measurable g := measurable_fst.prodMk ((mPiLin c₁ c₂
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)).add measurable_snd)
  have hcomp_s := Measure.compProd_apply (μ := (piG n Q₁).prod (piG n Q₂)) (κ := κ) hs
  simp_rw [hrow, show ∀ z, (fun η i ↦ c₁ * z.1 i + c₂ * z.2 i + η i) ⁻¹' (Prod.mk z ⁻¹' s) =
      Prod.mk z ⁻¹' (g ⁻¹' s) from fun _ ↦ rfl] at hcomp_s
  rw [hcomp_s, ← Measure.prod_apply (hg hs), ← Measure.map_apply hg hs, hpi,
    Measure.map_map hg (by fun_prop)]; rfl

/-- Chebyshev tail bound for empirical sums of i.i.d. `L²` observables on product measures. -/
lemma pi_quad_tail_le {n : ℕ} (hn : 0 < n) {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (f : α → ℝ) (hf : MemLp f 2 ν) {μ δ : ℝ}
    (hμ : μ = ∫ t, f t ∂ν) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ ν) {ω | δ * (n : ℝ) ≤ |∑ i : Fin n, f (ω i) - (n : ℝ) * μ|} ≤
      ENNReal.ofReal (variance f ν / ((n : ℝ) * δ ^ 2)) := by
  let P := Measure.pi fun _ : Fin n ↦ ν; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hX (i : Fin n) := hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ ν) i)
  have hsum_eq : (fun ω : Fin n → α ↦ ∑ i : Fin n, f (ω i)) = ∑ i : Fin n, (fun ω ↦ f (ω i)) := by
    ext; simp
  have hmean : P[fun ω ↦ ∑ i : Fin n, f (ω i)] = (n : ℝ) * μ := by
    change ∫ ω : Fin n → α, ∑ i : Fin n, f (ω i) ∂P = (n : ℝ) * μ
    rw [integral_finsetSum Finset.univ (f := fun i (ω : Fin n → α) ↦ f (ω i)) fun i _ ↦
        (hX i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ ↦ (integral_pi_eval ν i hf.aestronglyMeasurable).trans hμ.symm]
    simp
  have hcheb := meas_ge_le_variance_div_sq
    (hsum_eq ▸ memLp_finsetSum' Finset.univ fun i _ ↦ hX i) (mul_pos hδ hn_pos)
  rw [hmean, hsum_eq, variance_sum_pi (X := fun _ : Fin n ↦ f) (fun _ ↦ hf)] at hcheb
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcheb
  exact hcheb.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [hn_pos.ne', hδ.ne'])))

/-- Cauchy–Schwarz bound `(∑_{i : Fin n} f i)^2 ≤ n ∑_{i : Fin n} f i ^ 2`. -/
lemma fin_sq_sum_le {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, f i ^ 2 := by
  have h : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith [show 2 * (∑ i : Fin n, f i) ^ 2 = 2 * ((∑ i, f i) * ∑ j, f j) by ring]

/-- Euclidean power-ball `{x : Fin n → ℝ | ∑ i, (x i)^2 ≤ n * P}`. -/
@[expose] def gBall (n : ℕ) (P : ℝ) : Set (Fin n → ℝ) := {x | ∑ i : Fin n, (x i) ^ 2 ≤ (n : ℝ) * P}

/-- Measurability of `gBall n P`. -/
lemma mSet_gBall (n : ℕ) (P : ℝ) : MeasurableSet (gBall n P) :=
  measurableSet_le (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2)
    measurable_const

/-- Ball-truncated Gaussian product measure `piG n Q` conditioned on `gBall n P`. -/
@[expose] def btG (n : ℕ) (Q P : ℝ) : Measure (Fin n → ℝ) :=
  (piG n Q (gBall n P))⁻¹ • (piG n Q).restrict (gBall n P)

/-- Almost-everywhere vanishing under `piG n 0`. -/
lemma piG_zero_ae (n : ℕ) : ∀ᵐ x ∂(piG n 0), x = 0 := by
  rw [ae_iff]
  have hc : {x : Fin n → ℝ | x ≠ 0} ⊆ ⋃ i : Fin n, Function.eval i ⁻¹' ({0}ᶜ : Set ℝ) := by
    intro x hx; by_contra h; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, not_exists, not_not] at h; exact hx (funext h)
  exact measure_mono_null hc (measure_iUnion_null fun i ↦ by
    rw [piG, Real.toNNReal_zero, (measurePreserving_eval (fun _ : Fin n ↦
      (gaussianReal 0 0 : Measure ℝ)) i).measure_preimage
        (measurableSet_singleton 0).compl.nullMeasurableSet, gaussianReal_zero_var]; simp)

/-- Full probability of `gBall n P` under `piG n 0` for `P ≥ 0`. -/
lemma ball_measure_ge_half_of_zero (n : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    piG n 0 (gBall n P) = 1 := by
  have h1 : piG n 0 (gBall n P)ᶜ = 0 := measure_mono_null (fun x hx ↦ by
    rintro rfl; simp [gBall, mul_nonneg (Nat.cast_nonneg n) hP] at hx) (ae_iff.mp (piG_zero_ae n))
  have hadd := measure_add_measure_compl (μ := piG n 0) (mSet_gBall n P)
  rwa [h1, add_zero, measure_univ] at hadd

/-- Lower bound `1/2 ≤ piG n Q (gBall n P)` for `0 ≤ Q < P` above the Chebyshev threshold. -/
lemma ball_measure_ge_half (n : ℕ) {Q P : ℝ} (hQ : 0 ≤ Q) (hQP : Q < P)
    (hn : Nat.ceil (2 * variance (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 Q.toNNReal) /
      (P - Q) ^ 2) + 1 ≤ n) : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q (gBall n P) := by
  have hn_pos : 0 < n := by omega
  have hmean : Q = ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 Q.toNNReal) := by
    rw [TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ hQ]; ring
  have hsub : (gBall n P)ᶜ ⊆ {x : Fin n → ℝ | (P - Q) * (n : ℝ) ≤
      |∑ i : Fin n, (x i) ^ 2 - (n : ℝ) * Q|} := fun x hx ↦ by
    rw [Set.mem_compl_iff, gBall, Set.mem_ofPred_eq, not_le] at hx
    exact Set.mem_ofPred_eq.mpr ((by linarith : (P - Q) * (n : ℝ) ≤ _).trans (le_abs_self _))
  have hcheb := (measure_mono hsub).trans (pi_quad_tail_le hn_pos (gaussianReal 0 Q.toNNReal)
    (fun t ↦ t ^ 2) (memLp_sq_of_four (memLp_id_gaussianReal 4)) hmean (sub_pos.mpr hQP))
  have hle_half : variance (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 Q.toNNReal) /
      ((n : ℝ) * (P - Q) ^ 2) ≤ 1 / 2 := by
    have hceil : (Nat.ceil (2 * variance (fun t : ℝ ↦ t ^ 2)
        (gaussianReal 0 Q.toNNReal) / (P - Q) ^ 2) : ℝ) ≤ n := by
      exact_mod_cast (by omega : Nat.ceil (2 * variance (fun t : ℝ ↦ t ^ 2)
        (gaussianReal 0 Q.toNNReal) / (P - Q) ^ 2) ≤ n)
    have hmul := (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hQP))).mp ((Nat.le_ceil _).trans hceil)
    rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn_pos) (sq_pos_of_pos (sub_pos.mpr hQP)))]; linarith
  have hadd := measure_add_measure_compl (μ := piG n Q) (mSet_gBall n P)
  rw [measure_univ] at hadd
  have hsub2 := tsub_le_iff_right.mpr (by rw [← hadd]; exact add_le_add le_rfl (hcheb.trans
    ((ENNReal.ofReal_le_ofReal hle_half).trans_eq (by simp))) :
    1 ≤ piG n Q (gBall n P) + (2 : ℝ≥0∞)⁻¹)
  rwa [ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm] at hsub2

/-- Probability-measure witness for `btG n Q P` when `1/2 ≤ piG n Q (gBall n P)`. -/
lemma isProb_btG {n : ℕ} {Q P : ℝ} (hpos : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q (gBall n P)) :
    IsProbabilityMeasure (btG n Q P) :=
  ⟨by rw [btG, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact ENNReal.inv_mul_cancel (ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 2⁻¹).trans_le hpos))
        (measure_ne_top _ _)⟩

/-- Radon–Nikodym dominance `btG n Q P ≤ 2 • piG n Q` when `1/2 ≤ piG n Q (gBall n P)`. -/
lemma btG_le_two_smul {n : ℕ} {Q P : ℝ} (hpos : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q (gBall n P)) :
    btG n Q P ≤ (2 : ℝ≥0∞) • piG n Q :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [btG, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply hs]
    exact mul_le_mul' (by simpa using ENNReal.inv_le_inv.mpr hpos)
      (measure_mono Set.inter_subset_left)

/-- Product dominance from marginal factor bounds `μ₁ ≤ 2 • ν₁`, `μ₂ ≤ 2 • ν₂`. -/
lemma prod_two_smul_le_four_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β} [SFinite ν₂]
    (h₁ : μ₁ ≤ (2 : ℝ≥0∞) • ν₁) (h₂ : μ₂ ≤ (2 : ℝ≥0∞) • ν₂) :
    μ₁.prod μ₂ ≤ (4 : ℝ≥0∞) • (ν₁.prod ν₂) := by
  refine (Measure.prod_mono h₁ h₂).trans_eq ?_; ext s hs
  rw [Measure.prod_apply hs, lintegral_smul_measure, smul_apply, Measure.prod_apply hs, smul_eq_mul]
  simp_rw [smul_apply, smul_eq_mul, lintegral_const_mul _ (measurable_measure_prodMk_left hs),
    ← mul_assoc]; norm_num

/-- Almost-everywhere membership of `gBall n P` under `btG n Q P`. -/
lemma btG_ae_mem_ball {n : ℕ} {Q P : ℝ} : ∀ᵐ x ∂(btG n Q P), x ∈ gBall n P := by
  rw [ae_iff, btG, smul_apply, smul_eq_mul]
  change _ * (piG n Q).restrict (gBall n P) (gBall n P)ᶜ = 0
  rw [Measure.restrict_apply (mSet_gBall n P).compl, Set.compl_inter_self]; simp

private lemma measurable_ch_comp {α : Type*} [MeasurableSpace α] {n : ℕ} {m : α → Fin n → ℝ}
    (hm : Measurable m) {S : Set (α × (Fin n → ℝ))} (hS : MeasurableSet S) :
    Measurable fun x ↦ (Measure.pi fun i ↦ gaussianReal (m x i) 1) (Prod.mk x ⁻¹' S) :=
  let κ : Kernel α (Fin n → ℝ) :=
    ⟨fun x ↦ Measure.pi fun i ↦ gaussianReal (m x i) 1, measurable_pi_gaussianReal n m hm⟩
  have : IsMarkovKernel κ := ⟨fun _ ↦ by dsimp [κ]; infer_instance⟩
  Kernel.measurable_kernel_prodMk_left (κ := κ) hS

private lemma measurable_receiverKernel_comp {α : Type*} [MeasurableSpace α] {n : ℕ} (a : ℝ)
    {f g : α → Fin n → ℝ} (hf : Measurable f) (hg : Measurable g) {S : Set (α × (Fin n → ℝ))}
    (hS : MeasurableSet S) : Measurable fun x ↦ chR a (f x) (g x) (Prod.mk x ⁻¹' S) :=
  measurable_ch_comp (mPiAddS √a hf hg) hS

private lemma measurable_chR_real {α : Type*} [MeasurableSpace α] {n : ℕ} (a : ℝ)
    {f g : α → Fin n → ℝ} (hf : Measurable f) (hg : Measurable g) {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) : Measurable fun x ↦ (chR a (f x) (g x)).real s :=
  (measurable_receiverKernel_comp a hf hg (hs.preimage measurable_snd)).ennreal_toReal

/-- Gaussian WT-HI block code built from codebooks `c₁`, `c₂` and measurable decoder `dec`. -/
@[expose] def gCode {n M_s M_d M₂ : ℕ} [NeZero M_d] [NeZero M₂]
    (c₁ : Fin M_s × Fin M_d → (Fin n → ℝ)) (c₂ : Fin M₂ → (Fin n → ℝ))
    (dec : (Fin n → ℝ) → Fin M_s) (hdec : Measurable dec) : GaussianWTHICode n M_s where
  encoder₁ w := (unifF M_d).map (fun d ↦ c₁ (w, d))
  encoder₁Prob _ := (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    inferInstance
  encoder₂ := (unifF M₂).map c₂
  encoder₂Prob := (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    inferInstance
  decoder := dec; decoderMeasurable := hdec

private lemma integral_map_unifF {K : ℕ} [NeZero K] {α : Type*} [MeasurableSpace α]
    (g : Fin K → α) (f : α → ℝ) (hf : Measurable f) :
    ∫ x, f x ∂((unifF K).map g) = (K : ℝ)⁻¹ * ∑ i : Fin K, f (g i) := by
  rw [integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp_rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum]

/-- Ball membership of all codewords in `(c₁, c₂)` guarantees `SatisfiesPowerConstraint`. -/
lemma satisfiesPowerConstraint_gCode {n M_s M_d M₂ : ℕ} [NeZero M_d] [NeZero M₂]
    {Pbar₁ Pbar₂ : ℝ} (hP₁ : 0 ≤ Pbar₁) (hP₂ : 0 ≤ Pbar₂)
    (c₁ : Fin M_s × Fin M_d → (Fin n → ℝ)) (c₂ : Fin M₂ → (Fin n → ℝ))
    (hc₁ : ∀ w d, c₁ (w, d) ∈ gBall n Pbar₁) (hc₂ : ∀ k, c₂ k ∈ gBall n Pbar₂)
    (dec : (Fin n → ℝ) → Fin M_s) (hdec : Measurable dec) :
    SatisfiesPowerConstraint (gCode c₁ c₂ dec hdec) Pbar₁ Pbar₂ := by
  rw [satisfiesPowerConstraint_iff]
  have hf_int {K : ℕ} [NeZero K] (g : Fin K → (Fin n → ℝ)) (j : Fin n) :
      Integrable (fun x : Fin n → ℝ ↦ (x j) ^ 2) ((unifF K).map g) :=
    (integrable_map_measure ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mpr Integrable.of_finite
  have havg {K : ℕ} [NeZero K] (P : ℝ) (hP : 0 ≤ P) (g : Fin K → Fin n → ℝ)
      (hg : ∀ k, g k ∈ gBall n P) :
      (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ x, (x j) ^ 2 ∂((unifF K).map g) ≤ P := by
    simp_rw [fun j ↦ integral_map_unifF g (fun x : Fin n → ℝ ↦ (x j) ^ 2)
      ((measurable_pi_apply j).pow_const 2), ← Finset.mul_sum]; rw [Finset.sum_comm]
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [hP]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hg k)
      (by positivity)) (by positivity)).trans_eq
      (by simp [(natPos (K := K)).ne', (Nat.cast_pos.mpr hn).ne'])
  refine ⟨fun w j ↦ hf_int _ j, fun j ↦ hf_int _ j, ?_, havg Pbar₂ hP₂ c₂ hc₂⟩
  rcases Nat.eq_zero_or_pos M_s with rfl | hMs; · simp [hP₁]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ havg Pbar₁ hP₁ _ (hc₁ w))
    (by positivity)).trans_eq (by simp [(Nat.cast_pos.mpr hMs).ne'])

private lemma avgBlockError_gCode_eq {n M_s M_d M₂ : ℕ} [NeZero M_d] [NeZero M₂]
    (a : ℝ) (c₁ : Fin M_s × Fin M_d → (Fin n → ℝ)) (c₂ : Fin M₂ → (Fin n → ℝ))
    (dec : (Fin n → ℝ) → Fin M_s) (hdec : Measurable dec) :
    avgBlockErrorGaussianWTHI a (gCode c₁ c₂ dec hdec) =
      (M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ w : Fin M_s, ∑ d : Fin M_d, ∑ k : Fin M₂,
        (chR a (c₁ (w, d)) (c₂ k)).real {y₁ | dec y₁ ≠ w} := by
  rw [avgBlockErrorGaussianWTHI_def]
  have hterm (w : Fin M_s) : ∫ x₁, ∫ x₂, (chR a x₁ x₂).real {y₁ | dec y₁ ≠ w}
      ∂((unifF M₂).map c₂) ∂((unifF M_d).map (fun d ↦ c₁ (w, d))) = (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ *
        ∑ d : Fin M_d, ∑ k : Fin M₂, (chR a (c₁ (w, d)) (c₂ k)).real {y₁ | dec y₁ ≠ w} := by
    have hsw := (measurableSet_singleton w).compl.preimage hdec
    have hm₂ : Measurable fun x₁ : Fin n → ℝ ↦
        (M₂ : ℝ)⁻¹ * ∑ k : Fin M₂, (chR a x₁ (c₂ k)).real {y₁ | dec y₁ ≠ w} :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_chR_real a measurable_id (measurable_const (a := c₂ k)) hsw)
    simp_rw [fun x₁ ↦ integral_map_unifF c₂ (fun x₂ ↦ (chR a x₁ x₂).real {y₁ | dec y₁ ≠ w})
      (measurable_chR_real a measurable_const measurable_id hsw)]
    rw [integral_map_unifF (fun d ↦ c₁ (w, d)) (fun x₁ : Fin n → ℝ ↦
        (M₂ : ℝ)⁻¹ * ∑ k : Fin M₂, (chR a x₁ (c₂ k)).real {y₁ | dec y₁ ≠ w}) hm₂,
      ← Finset.mul_sum]; ring
  simp_rw [gCode, hterm, ← Finset.mul_sum]; ring

/-- Average eavesdropper output density ratio relative to `N(0, v₂ I)` for message `w`. -/
@[expose] def rhoE {n M_s M_d M₂ : ℕ} (a v₂ : ℝ) (c₁ : Fin M_s × Fin M_d → (Fin n → ℝ))
    (c₂ : Fin M₂ → (Fin n → ℝ)) (w : Fin M_s) (y₂ : Fin n → ℝ) : ℝ :=
  (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d' : Fin M_d, ∑ k' : Fin M₂,
    gRatN (fun i ↦ √a * c₁ (w, d') i + c₂ k' i) 0 1 v₂ y₂

/-- Definitional unfolding of `rhoE`. -/
lemma rhoE_def {n M_s M_d M₂ : ℕ} (a v₂ : ℝ) (c₁ : Fin M_s × Fin M_d → (Fin n → ℝ))
    (c₂ : Fin M₂ → (Fin n → ℝ)) (w : Fin M_s) (y₂ : Fin n → ℝ) :
    rhoE a v₂ c₁ c₂ w y₂ = (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d' : Fin M_d, ∑ k' : Fin M₂,
      gRatN (fun i ↦ √a * c₁ (w, d') i + c₂ k' i) 0 1 v₂ y₂ := rfl

/-- Strict positivity of `rhoE` for positive variance `v₂`. -/
lemma rhoE_pos {n M_s M_d M₂ : ℕ} [NeZero M_d] [NeZero M₂] {a v₂ : ℝ} (hv₂ : 0 < v₂)
    (c₁ : Fin M_s × Fin M_d → (Fin n → ℝ)) (c₂ : Fin M₂ → (Fin n → ℝ)) (w : Fin M_s)
    (y₂ : Fin n → ℝ) : 0 < rhoE a v₂ c₁ c₂ w y₂ :=
  mul_pos (mul_pos (inv_pos.mpr natPos) (inv_pos.mpr natPos)) (Finset.sum_pos (fun _ _ ↦
    Finset.sum_pos (fun _ _ ↦ gRatN_pos one_pos hv₂ _ _ _) Finset.univ_nonempty)
    Finset.univ_nonempty)

/-- Integrability of quadratically bounded observables under shifted unit-variance Gaussian product
laws. -/
lemma gaussianEavesdropper_log_integrable {n : ℕ} (m : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f) {C₀ C₁ C₂ : ℝ} (hbd : ∀ y : Fin n → ℝ, |f y| ≤ C₀ +
      C₁ * ∑ i : Fin n, (y i) ^ 2 + C₂ * ∑ i : Fin n, (y i - m i) ^ 2) :
    Integrable f (Measure.pi fun i : Fin n ↦ gaussianReal (m i) 1) :=
  (((integrable_const C₀).add ((integrable_finsetSum Finset.univ fun i _ ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval _ i)).integrable_sq).const_mul C₁)).add
    ((integrable_finsetSum Finset.univ fun i _ ↦ ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval _ i) |>.sub (memLp_const (m i))).integrable_sq).const_mul C₂)).mono'
    hf_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hbd y))

private lemma codeMessageEavesdropper_gCode_eq_withDensity {n M_s M_d M₂ : ℕ}
    [NeZero M_d] [NeZero M₂] {a v₂ : ℝ} (hv₂ : 0 < v₂)
    (c₁ : Fin M_s × Fin M_d → (Fin n → ℝ)) (c₂ : Fin M₂ → (Fin n → ℝ))
    (dec : (Fin n → ℝ) → Fin M_s) (hdec : Measurable dec) (w : Fin M_s) :
    codeMessageEavesdropperKernel a (gCode c₁ c₂ dec hdec) w =
      (piG n v₂).withDensity (fun y₂ ↦ ENNReal.ofReal (rhoE a v₂ c₁ c₂ w y₂)) := by
  ext s hs; let m (d : Fin M_d) (k : Fin M₂) (i : Fin n) := √a * c₁ (w, d) i + c₂ k i
  rw [codeMessageEavesdropperKernel_apply, Measure.bind_apply hs (Kernel.aemeasurable _),
    withDensity_apply _ hs]
  have hprod : ((gCode c₁ c₂ dec hdec).encoder₁ w).prod (gCode c₁ c₂ dec hdec).encoder₂ =
      ((unifF M_d).prod (unifF M₂)).map (fun p ↦ (c₁ (w, p.1), c₂ p.2)) := by
    dsimp only [gCode]; rw [Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [hprod, lintegral_map (Kernel.measurable_coe _ hs) Measurable.of_discrete,
    lintegral_prod _ Measurable.of_discrete.aemeasurable]
  simp_rw [lintegral_fintype, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_fin]
  have hr (d k) : gaussianEavesdropperKernelN n a (c₁ (w, d), c₂ k) s =
      ∫⁻ y₂ in s, ENNReal.ofReal (gRatN (m d k) 0 1 v₂ y₂) ∂piG n v₂ := by
    rw [gaussianEavesdropperKernelN_apply, ← Real.toNNReal_one]
    exact (congr_arg (fun μ ↦ μ s) (pi_gaussianReal_eq_withDensity_gRatN one_pos hv₂
      (m d k) 0)).trans (withDensity_apply _ hs)
  have hm (d k) : Measurable fun y₂ ↦ ENNReal.ofReal (gRatN (m d k) 0 1 v₂ y₂) :=
    (mRatN 1 v₂ measurable_const measurable_const measurable_id).ennreal_ofReal
  have hswap_d (d : Fin M_d) :
      (∑ k : Fin M₂, ∫⁻ y₂ in s, ENNReal.ofReal (gRatN (m d k) 0 1 v₂ y₂) ∂piG n v₂) =
        ∫⁻ y₂ in s, ∑ k : Fin M₂, ENNReal.ofReal (gRatN (m d k) 0 1 v₂ y₂) ∂piG n v₂ :=
    (lintegral_finsetSum' _ fun k _ ↦ (hm d k).aemeasurable).symm
  simp_rw [hr, mul_comm _ (M₂ : ℝ≥0∞)⁻¹, ← Finset.mul_sum, mul_comm _ (M_d : ℝ≥0∞)⁻¹,
    ← Finset.mul_sum, hswap_d]
  rw [← lintegral_finsetSum' _ fun d _ ↦ (Finset.measurable_sum _ fun k _ ↦ hm d k).aemeasurable]
  have hsum : Measurable fun y₂ ↦ ∑ d : Fin M_d, ∑ k : Fin M₂,
      ENNReal.ofReal (gRatN (m d k) 0 1 v₂ y₂) :=
    Finset.measurable_sum _ fun d _ ↦ Finset.measurable_sum _ fun k _ ↦ hm d k
  rw [← lintegral_const_mul _ hsum, ← lintegral_const_mul _ (hsum.const_mul _)]
  refine lintegral_congr fun y₂ ↦ ?_; dsimp only [rhoE]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (gRatN_pos one_pos hv₂ _ _ _).le]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ ↦ Finset.sum_nonneg fun k _ ↦
      (gRatN_pos one_pos hv₂ _ _ _).le), ← ENNReal.ofReal_natCast M_d,
    ← ENNReal.ofReal_natCast M₂, ← ENNReal.ofReal_inv_of_pos natPos,
    ← ENNReal.ofReal_inv_of_pos natPos, ← ENNReal.ofReal_mul (inv_nonneg.mpr natPos.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr natPos.le), ← mul_assoc]

/-- Quadratic pointwise bound on `|Real.log (rhoE a v₂ c₁ c₂ w y₂)|`. -/
lemma eavesdropper_rho_log_abs_le {n M_s M_d M₂ : ℕ} [NeZero M_d] [NeZero M₂] {a v₂ : ℝ}
    (hv₂ : 1 ≤ v₂) (c₁ : Fin M_s × Fin M_d → (Fin n → ℝ)) (c₂ : Fin M₂ → (Fin n → ℝ))
    (w : Fin M_s) (d : Fin M_d) (k : Fin M₂) (y₂ : Fin n → ℝ) :
    |Real.log (rhoE a v₂ c₁ c₂ w y₂)| ≤ (|Real.log (M_d * M₂ : ℝ)| + (n : ℝ) / 2 * Real.log v₂) +
      (2 * v₂)⁻¹ * ∑ i : Fin n, (y₂ i) ^ 2 +
      2⁻¹ * ∑ i : Fin n, (y₂ i - (√a * c₁ (w, d) i + c₂ k i)) ^ 2 := by
  have hv₂_pos : 0 < v₂ := by linarith
  have hMd := natPos (K := M_d); have hM₂ := natPos (K := M₂)
  let m (i : Fin n) := √a * c₁ (w, d) i + c₂ k i
  have hlow : (M_d * M₂ : ℝ)⁻¹ * gRatN m 0 1 v₂ y₂ ≤ rhoE a v₂ c₁ c₂ w y₂ := by
    rw [mul_inv]; exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun k' ↦ gRatN
      (fun i ↦ √a * c₁ (w, d) i + c₂ k' i) 0 1 v₂ y₂) (fun _ _ ↦ (gRatN_pos one_pos hv₂_pos _ _
      _).le) (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun d' ↦ ∑ k' : Fin M₂,
      gRatN (fun i ↦ √a * c₁ (w, d') i + c₂ k' i) 0 1 v₂ y₂) (fun _ _ ↦ Finset.sum_nonneg
      fun _ _ ↦ (gRatN_pos one_pos hv₂_pos _ _ _).le) (Finset.mem_univ d))) (by positivity)
  have hup : rhoE a v₂ c₁ c₂ w y₂ ≤
      v₂ ^ ((n : ℝ) / 2) * Real.exp ((2 * v₂)⁻¹ * ∑ i : Fin n, (y₂ i) ^ 2) :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d' _ ↦ Finset.sum_le_sum fun k' _ ↦ by
      simpa using gRatN_zero_le one_pos hv₂_pos (fun i ↦ √a * c₁ (w, d') i + c₂ k' i) y₂)
      (by positivity)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hMd.ne',
        hM₂.ne'])
  have hlog_low : -Real.log (M_d * M₂ : ℝ) + (n : ℝ) / 2 * Real.log v₂ -
      2⁻¹ * ∑ i : Fin n, (y₂ i - m i) ^ 2 ≤ Real.log (rhoE a v₂ c₁ c₂ w y₂) := by
    have h1 := Real.log_le_log (mul_pos (inv_pos.mpr (mul_pos hMd hM₂))
      (gRatN_pos one_pos hv₂_pos _ _ _)) hlow
    rw [Real.log_mul (inv_ne_zero (mul_pos hMd hM₂).ne') (gRatN_pos one_pos hv₂_pos _ _ _).ne',
      Real.log_inv, log_gRatN one_pos hv₂_pos] at h1
    simp_rw [Pi.zero_apply, fun i : Fin n ↦ show Real.log (gRat1 (m i) 1 0 v₂ (y₂ i)) =
        2⁻¹ * Real.log v₂ - (y₂ i - m i) ^ 2 / 2 + (y₂ i) ^ 2 / (2 * v₂) by
          rw [log_gRat1 one_pos hv₂_pos, div_one, mul_one, sub_zero],
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div] at h1
    have : 0 ≤ (∑ i : Fin n, (y₂ i) ^ 2) / (2 * v₂) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    linarith [show (∑ i : Fin n, (y₂ i - m i) ^ 2) / 2 = 2⁻¹ * ∑ i : Fin n, (y₂ i - m i) ^ 2 by
      ring, show (n : ℝ) * (2⁻¹ * Real.log v₂) = (n : ℝ) / 2 * Real.log v₂ by ring]
  have hlog_up : Real.log (rhoE a v₂ c₁ c₂ w y₂) ≤
      (n : ℝ) / 2 * Real.log v₂ + (2 * v₂)⁻¹ * ∑ i : Fin n, (y₂ i) ^ 2 := by
    have h2 := Real.log_le_log (rhoE_pos hv₂_pos c₁ c₂ w y₂) hup
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow hv₂_pos,
      Real.log_exp] at h2
  have : 0 ≤ (n : ℝ) / 2 * Real.log v₂ := mul_nonneg (by positivity) (Real.log_nonneg hv₂)
  have : 0 ≤ (2 * v₂)⁻¹ * ∑ i : Fin n, (y₂ i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have : 0 ≤ 2⁻¹ * ∑ i : Fin n, (y₂ i - m i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [abs_le]; constructor <;> linarith [neg_le_neg (le_abs_self (Real.log (M_d * M₂ : ℝ))),
    abs_nonneg (Real.log (M_d * M₂ : ℝ))]

private lemma lintegral_unifF_ofReal {K : ℕ} [NeZero K] {f : Fin K → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∫⁻ i, ENNReal.ofReal (f i) ∂unifF K) = ENNReal.ofReal ((K : ℝ)⁻¹ * ∑ i : Fin K, f i) := by
  have ht (i : Fin K) : ENNReal.ofReal (f i) * unifF K {i} = ENNReal.ofReal ((K : ℝ)⁻¹ * f i) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), PMF.uniformFintype_apply,
      Fintype.card_fin, mul_comm, ← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_inv_of_pos natPos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr natPos.le)]
  rw [lintegral_fintype]; simp_rw [ht, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (inv_nonneg.mpr natPos.le) (hf i), ← Finset.mul_sum]

/-- Golden-formula upper bound on `(mutualInfo (codeMessageEavesdropperGaussianMeasure a C)).toReal`
for `gCode c₁ c₂ dec hdec` via `rhoE`. -/
lemma mutualInfo_codeMessageEavesdropper_gCode_le {n M_s M_d M₂ : ℕ}
    [NeZero M_s] [NeZero M_d] [NeZero M₂] {a v₂ : ℝ} (hv₂ : 1 ≤ v₂)
    (c₁ : Fin M_s × Fin M_d → (Fin n → ℝ)) (c₂ : Fin M₂ → (Fin n → ℝ))
    (dec : (Fin n → ℝ) → Fin M_s) (hdec : Measurable dec) :
    let I_ub := (M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ w : Fin M_s, ∑ d : Fin M_d,
      ∑ k : Fin M₂, ∫ y₂, Real.log (rhoE a v₂ c₁ c₂ w y₂) ∂(chE a (c₁ (w, d)) (c₂ k))
    (mutualInfo (codeMessageEavesdropperGaussianMeasure a (gCode c₁ c₂ dec hdec))).toReal ≤ I_ub ∧
      0 ≤ I_ub := by
  intro I_ub; have hv₂_pos : 0 < v₂ := by linarith
  let C := gCode c₁ c₂ dec hdec
  let I_w (w : Fin M_s) :=
    ∫ y₂, Real.log (rhoE a v₂ c₁ c₂ w y₂) ∂(codeMessageEavesdropperKernel a C w)
  have hmeas_g (m : Fin n → ℝ) : Measurable fun y₂ : Fin n → ℝ ↦ gRatN m 0 1 v₂ y₂ :=
    mRatN 1 v₂ measurable_const measurable_const measurable_id
  have hρ_meas (w) : Measurable (rhoE a v₂ c₁ c₂ w) := measurable_const.mul
    (Finset.measurable_sum _ fun d' _ ↦ Finset.measurable_sum _ fun k' _ ↦ hmeas_g _)
  have hkl_w (w : Fin M_s) : 0 ≤ I_w w ∧ I_w w = (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d : Fin M_d,
      ∑ k : Fin M₂, ∫ y₂, Real.log (rhoE a v₂ c₁ c₂ w y₂) ∂(chE a (c₁ (w, d)) (c₂ k)) ∧
      klDiv (codeMessageEavesdropperKernel a C w) (piG n v₂) = ENNReal.ofReal (I_w w) := by
    have hwd := codeMessageEavesdropper_gCode_eq_withDensity (a := a) hv₂_pos c₁ c₂ dec hdec w
    have hac : codeMessageEavesdropperKernel a C w ≪ piG n v₂ :=
      hwd ▸ withDensity_absolutelyContinuous _ _
    have hllr : llr (codeMessageEavesdropperKernel a C w) (piG n v₂) =ᵐ[
        codeMessageEavesdropperKernel a C w] fun y₂ ↦ Real.log (rhoE a v₂ c₁ c₂ w y₂) := by
      filter_upwards [hac.ae_le (hwd ▸ Measure.rnDeriv_withDensity _
        (hρ_meas w).ennreal_ofReal)] with y₂ hy₂
      dsimp only [llr_def]; rw [hy₂, ENNReal.toReal_ofReal (rhoE_pos hv₂_pos c₁ c₂ w y₂).le]
    have hdk_eq (d k) : chE a (c₁ (w, d)) (c₂ k) = (piG n v₂).withDensity fun y₂ ↦
        ENNReal.ofReal (gRatN (fun i ↦ √a * c₁ (w, d) i + c₂ k i) 0 1 v₂ y₂) := by
      rw [chE, ← Real.toNNReal_one]; exact pi_gaussianReal_eq_withDensity_gRatN one_pos hv₂_pos _ 0
    have hint_dk (d k) : Integrable (fun y₂ ↦ gRatN (fun i ↦ √a * c₁ (w, d) i + c₂ k i)
        0 1 v₂ y₂ * Real.log (rhoE a v₂ c₁ c₂ w y₂)) (piG n v₂) := by
      have hdk : Integrable (fun y₂ ↦ Real.log (rhoE a v₂ c₁ c₂ w y₂))
          (chE a (c₁ (w, d)) (c₂ k)) := gaussianEavesdropper_log_integrable _
        (Real.measurable_log.comp (hρ_meas w)) (eavesdropper_rho_log_abs_le hv₂ c₁ c₂ w d k)
      rw [hdk_eq d k, integrable_withDensity_iff_integrable_smul' ((hmeas_g _).ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hdk
      exact hdk.congr (ae_of_all _ fun y₂ ↦ by
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (gRatN_pos one_pos hv₂_pos _ _ _).le])
    have heq_fun : (fun y₂ ↦ (ENNReal.ofReal (rhoE a v₂ c₁ c₂ w y₂)).toReal •
          Real.log (rhoE a v₂ c₁ c₂ w y₂)) = fun y₂ ↦ (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ d : Fin M_d,
          ∑ k : Fin M₂, gRatN (fun i ↦ √a * c₁ (w, d) i + c₂ k i) 0 1 v₂ y₂ *
            Real.log (rhoE a v₂ c₁ c₂ w y₂) := by
      ext y₂; rw [ENNReal.toReal_ofReal (rhoE_pos hv₂_pos c₁ c₂ w y₂).le, smul_eq_mul]
      dsimp only [rhoE]; rw [mul_assoc, Finset.sum_mul]; simp_rw [Finset.sum_mul]
    have hint_llr := Integrable.congr ((hwd ▸ integrable_withDensity_iff_integrable_smul'
      (hρ_meas w).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr (heq_fun ▸
        (integrable_finsetSum Finset.univ fun d _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ hint_dk d k).const_mul _)) hllr.symm
    have hnn := integral_llr_add_sub_measure_univ_nonneg hac hint_llr
    rw [measureReal_def, measureReal_def, measure_univ, measure_univ, add_sub_cancel_right,
      integral_congr_ae hllr] at hnn
    refine ⟨hnn, ?_, ?_⟩
    · dsimp only [I_w]; rw [hwd, integral_withDensity_eq_integral_toReal_smul
        (hρ_meas w).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), heq_fun,
        integral_const_mul, integral_finsetSum Finset.univ fun d _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint_dk d k]
      refine congrArg _ (Finset.sum_congr rfl fun d _ ↦ ?_)
      rw [integral_finsetSum Finset.univ fun k _ ↦ hint_dk d k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hdk_eq d k, integral_withDensity_eq_integral_toReal_smul ((hmeas_g _).ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun y₂ ↦ by
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (gRatN_pos one_pos hv₂_pos _ _ _).le])
    · rw [klDiv_of_ac_of_integrable hac hint_llr, measureReal_def, measureReal_def,
        measure_univ, measure_univ, add_sub_cancel_right, integral_congr_ae hllr]
  have hmi_le : mutualInfo (codeMessageEavesdropperGaussianMeasure a C) ≤
      ENNReal.ofReal ((M_s : ℝ)⁻¹ * ∑ w : Fin M_s, I_w w) := by
    rw [codeMessageEavesdropperGaussianMeasure_def]
    refine (mutualInfo_le_klDiv_fst_prod _ (piG n v₂)).trans ?_
    rw [Measure.fst_compProd, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    simp_rw [Kernel.const_apply, fun w ↦ (hkl_w w).2.2]
    exact (lintegral_unifF_ofReal fun w ↦ (hkl_w w).1).le
  have hI_eq : I_ub = (M_s : ℝ)⁻¹ * ∑ w : Fin M_s, I_w w := by
    dsimp only [I_ub]; simp_rw [fun w ↦ (hkl_w w).2.1, ← Finset.mul_sum]; ring
  have hI_nn : 0 ≤ I_ub := hI_eq ▸ mul_nonneg (inv_nonneg.mpr (natPos (K := M_s)).le)
    (Finset.sum_nonneg fun w _ ↦ (hkl_w w).1)
  exact ⟨(ENNReal.toReal_le_of_le_ofReal (hI_eq ▸ hI_nn) hmi_le).trans_eq hI_eq.symm, hI_nn⟩

end GaussianRatiosAndBall

/-! ### Threshold TIN and MAC decoders over ball-truncated ensembles -/

section ThresholdDecoders

/-- Triple-averaged Bochner integral bound and integrability over `Fin K₁ × Fin K₂ × Fin K₃`. -/
lemma avg3_integral_le {α : Type*} [MeasurableSpace α] {P : Measure α}
    {K₁ K₂ K₃ : ℕ} [NeZero K₁] [NeZero K₂] [NeZero K₃] {f : Fin K₁ → Fin K₂ → Fin K₃ → α → ℝ}
    {B : ℝ} (h : ∀ i j k, Integrable (f i j k) P ∧ ∫ p, f i j k p ∂P ≤ B) :
    Integrable (fun p ↦ (K₁ : ℝ)⁻¹ * (K₂ : ℝ)⁻¹ * (K₃ : ℝ)⁻¹ * ∑ i, ∑ j, ∑ k, f i j k p) P ∧
    ∫ p, (K₁ : ℝ)⁻¹ * (K₂ : ℝ)⁻¹ * (K₃ : ℝ)⁻¹ * ∑ i, ∑ j, ∑ k, f i j k p ∂P ≤ B := by
  have hi2 (i j) := integrable_finsetSum Finset.univ fun k _ ↦ (h i j k).1
  have hi1 (i) := integrable_finsetSum Finset.univ fun j _ ↦ hi2 i j
  refine ⟨(integrable_finsetSum Finset.univ fun i _ ↦ hi1 i).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hi1 i]
  have h1 (i j) : ∫ p, ∑ k, f i j k p ∂P ≤ (K₃ : ℝ) * B := by
    rw [integral_finsetSum _ fun k _ ↦ (h i j k).1]
    exact (Finset.sum_le_card_nsmul _ _ B fun k _ ↦ (h i j k).2).trans_eq
      (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have h2 (i) : ∫ p, ∑ j, ∑ k, f i j k p ∂P ≤ (K₂ : ℝ) * ((K₃ : ℝ) * B) := by
    rw [integral_finsetSum _ fun j _ ↦ hi2 i j]
    exact (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ h1 i j).trans_eq
      (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have h3 : ∑ i : Fin K₁, ∫ a, ∑ j, ∑ k, f i j k a ∂P ≤ (K₁ : ℝ) * ((K₂ : ℝ) * ((K₃ : ℝ) * B)) :=
    (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ h2 i).trans_eq
      (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq
    (by field_simp [(natPos (K := K₁)).ne', (natPos (K := K₂)).ne', (natPos (K := K₃)).ne'])

private lemma sum_erase_le_ennreal {K : ℕ} (x : Fin K) {f : Fin K → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ y, y ≠ x → f y ≤ C) : ∑ y ∈ Finset.univ.erase x, f y ≤ (K : ℝ≥0∞) * C :=
  (Finset.sum_le_sum fun y hy ↦ h y (Finset.mem_erase.mp hy).1).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul' (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin K)))
      le_rfl)

/-- Product codebook space `(c₁, c₂)` on `Fin n → ℝ`. -/
abbrev CodeSp (n M_s M_d M₂ : ℕ) := (Fin M_s × Fin M_d → Fin n → ℝ) × (Fin M₂ → Fin n → ℝ)

private def umDec {α : Type*} {M_s : ℕ} [NeZero M_s] (mw : Fin M_s → α → Prop) (y : α) :
    Fin M_s := by
  classical
  exact (List.finRange M_s).foldr (fun u r ↦ if mw u y then u else r) 0

private lemma m_umDec {α : Type*} [MeasurableSpace α] {M_s : ℕ} [NeZero M_s]
    (mw : Fin M_s → α → Prop) (hm : ∀ w, MeasurableSet {y | mw w y}) : Measurable (umDec mw) := by
  classical
  let rec hl : ∀ L : List (Fin M_s),
      Measurable fun y ↦ L.foldr (fun u r ↦ if mw u y then u else r) (0 : Fin M_s)
    | [] => measurable_const
    | u :: t => Measurable.ite (hm u) measurable_const (hl t)
  unfold umDec; convert hl (List.finRange M_s)

private lemma umDec_ne_sub {α : Type*} {M_s : ℕ} [NeZero M_s] (mw : Fin M_s → α → Prop)
    (w : Fin M_s) :
    {y | umDec mw y ≠ w} ⊆ {y | ¬ mw w y} ∪ ⋃ u ∈ Finset.univ.erase w, {y | mw u y} := by
  classical
  intro y hy; rw [Set.mem_ofPred_eq] at hy; by_contra h
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_not, not_exists,
    Finset.mem_erase, Finset.mem_univ, and_true] at h
  let rec hl : ∀ L : List (Fin M_s), w ∈ L →
      L.foldr (fun u r ↦ if mw u y then u else r) 0 = w
    | [], hw => by cases hw
    | u :: t, hw => by
      simp only [List.foldr_cons]; split_ifs with hu
      · by_contra hne; exact h.2 u hne hu
      · exact hl t ((List.mem_cons.mp hw).resolve_left fun hwu ↦ hu (hwu ▸ h.1))
  exact hy (hl (List.finRange M_s) (List.mem_finRange w))

/-- Measurable splitting equivalence isolating one coordinate `idx` from `(ι → β)`. -/
@[expose] def splitPiAt {ι β : Type*} [DecidableEq ι] [MeasurableSpace β] (idx : ι) :
    (ι → β) ≃ᵐ β × ({j : ι // j ≠ idx} → β) where
  toFun c := (c idx, fun j ↦ c j.1); invFun p j := if h : j = idx then p.1 else p.2 ⟨j, h⟩
  left_inv c := funext fun j ↦ by by_cases h : j = idx <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])
  measurable_toFun :=
    (measurable_pi_apply idx).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
    by_cases h : j = idx
    · simpa [h] using measurable_fst
    · have hfn :
          (fun x : β × ({k : ι // k ≠ idx} → β) ↦ if h' : j = idx then x.1 else x.2 ⟨j, h'⟩) =
            fun x ↦ x.2 ⟨j, h⟩ := funext fun x ↦ dite_eq_right (fun h' ↦ absurd h' h)
      change Measurable fun x : β × ({k : ι // k ≠ idx} → β) ↦
        if h' : j = idx then x.1 else x.2 ⟨j, h'⟩
      rw [hfn]; exact (measurable_pi_apply (⟨j, h⟩ : {k : ι // k ≠ idx})).comp measurable_snd

/-- Evaluation of `(splitPiAt idx).symm (x, r)` at the split index `idx`. -/
lemma splitPiAt_symm_self {ι β : Type*} [DecidableEq ι] [MeasurableSpace β] (idx : ι)
    (x : β) (r : {j : ι // j ≠ idx} → β) : (splitPiAt idx).symm (x, r) idx = x := by
  simp [splitPiAt]

/-- Evaluation of `(splitPiAt idx).symm (x, r)` off the split index `idx`. -/
lemma splitPiAt_symm_of_ne {ι β : Type*} [DecidableEq ι] [MeasurableSpace β] (idx : ι)
    (x : β) (r : {j : ι // j ≠ idx} → β) {j : ι} (hj : j ≠ idx) :
    (splitPiAt idx).symm (x, r) j = r ⟨j, hj⟩ := by simp [splitPiAt, hj]

/-- Measure-preserving property of `splitPiAt` on i.i.d. product probability measures. -/
lemma mp_splitPiAt {ι β : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace β] (idx : ι)
    (μ : Measure β) [IsProbabilityMeasure μ] : MeasurePreserving (splitPiAt idx)
      (Measure.pi fun _ : ι ↦ μ) (μ.prod (Measure.pi fun _ : {j : ι // j ≠ idx} ↦ μ)) := by
  set e := (splitPiAt (β := β) idx).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.pi Set.univ s = s idx ×ˢ Set.pi Set.univ fun j ↦ s j.1 := by
    ext ⟨x, r⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_prod, e]
    refine ⟨fun h ↦ ⟨by simpa [splitPiAt] using h idx, fun j ↦ by
      simpa [splitPiAt, j.2] using h j.1⟩, fun ⟨hx, hr⟩ j ↦ ?_⟩
    by_cases hj : j = idx; · subst hj; simpa [splitPiAt] using hx
    · simpa [splitPiAt, hj] using hr ⟨j, hj⟩
  have heq : (∏ j : {j : ι // j ≠ idx}, μ (s j.1)) = ∏ j ∈ Finset.univ.erase idx, μ (s j) := by
    rw [← Finset.prod_coe_sort (Finset.univ.erase idx)]
    exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
  rw [e.map_apply, hpre, Measure.prod_prod, Measure.pi_pi, heq,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ μ (s j)) (Finset.mem_univ idx)]

/-- Measurable regrouping equivalence `(α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ)`. -/
@[expose] def splitEnsEquiv {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2)); invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl; right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

/-- Measure-preserving property of `splitEnsEquiv` for four probability measures. -/
lemma mp_splitEnsEquiv {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μa : Measure α) (μb : Measure β) (μc : Measure γ)
    (μd : Measure δ) [IsProbabilityMeasure μa] [IsProbabilityMeasure μb]
    [IsProbabilityMeasure μc] [IsProbabilityMeasure μd] :
    MeasurePreserving (splitEnsEquiv (α := α) (β := β) (γ := γ) (δ := δ))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) :=
  ((measurePreserving_prodAssoc μa μc (μb.prod μd)).symm.comp
    ((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd))).comp
    (((MeasurePreserving.id μa).prod ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod
      (MeasurePreserving.id μd))).comp (((MeasurePreserving.id μa).prod
      (measurePreserving_prodAssoc μb μc μd).symm).comp (measurePreserving_prodAssoc μa μb _)))

/-- Product ball-truncated random coding ensemble distribution on `CodeSp n M_s M_d M₂`. -/
abbrev ensM (n M_s M_d M₂ : ℕ) (Q₁ Pbar₁ Q₂ Pbar₂ : ℝ) : Measure (CodeSp n M_s M_d M₂) :=
  (Measure.pi fun _ : Fin M_s × Fin M_d ↦ btG n Q₁ Pbar₁).prod
    (Measure.pi fun _ : Fin M₂ ↦ btG n Q₂ Pbar₂)

/-- Almost-everywhere ball membership of all codewords drawn from `ensM`. -/
lemma ensM_ae_ball (n M_s M_d M₂ : ℕ) {Q₁ Pbar₁ Q₂ Pbar₂ : ℝ}
    (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂)) :
    ∀ᵐ p ∂(ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂),
      (∀ wd, p.1 wd ∈ gBall n Pbar₁) ∧ (∀ k, p.2 k ∈ gBall n Pbar₂) := by
  have := isProb_btG hB₁; have := isProb_btG hB₂
  exact (measurePreserving_fst.quasiMeasurePreserving.ae (ae_all_iff.mpr fun wd ↦
    (measurePreserving_eval _ wd).quasiMeasurePreserving.ae btG_ae_mem_ball)).and
    (measurePreserving_snd.quasiMeasurePreserving.ae (ae_all_iff.mpr fun k ↦
      (measurePreserving_eval _ k).quasiMeasurePreserving.ae btG_ae_mem_ball))

private lemma ensM_eval_pair_le (n M_s M_d M₂ : ℕ) {Q₁ Pbar₁ Q₂ Pbar₂ : ℝ}
    (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂)) (wd : Fin M_s × Fin M_d) (k : Fin M₂) :
    (ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂).map (fun p ↦ (p.1 wd, p.2 k)) ≤
      (4 : ℝ≥0∞) • ((piG n Q₁).prod (piG n Q₂)) := by
  have := isProb_btG hB₁; have := isProb_btG hB₂
  rw [ensM, show (fun p : CodeSp n M_s M_d M₂ ↦ (p.1 wd, p.2 k)) =
      Prod.map (Function.eval wd) (Function.eval k) from rfl,
    ← Measure.map_prod_map _ _ (measurable_pi_apply wd) (measurable_pi_apply k),
    (measurePreserving_eval _ wd).map_eq, (measurePreserving_eval _ k).map_eq]
  exact prod_two_smul_le_four_smul (btG_le_two_smul hB₁) (btG_le_two_smul hB₂)

private lemma missedDetect_le {n M_s M_d M₂ : ℕ} (hn : 0 < n) {a Q₁ Pbar₁ Q₂ Pbar₂ : ℝ}
    (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂)) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (α₁ α₂ β₁ β₂ θ : ℝ) (hθ : θ < 2⁻¹ * Real.log (v₂ / v₁) -
      ((1 - α₁) ^ 2 * Q₁ + (√a - α₂) ^ 2 * Q₂ + 1) / (2 * v₁) +
      ((1 - β₁) ^ 2 * Q₁ + (√a - β₂) ^ 2 * Q₂ + 1) / (2 * v₂))
    (wd : Fin M_s × Fin M_d) (k : Fin M₂) :
    let P_ens := ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂
    let f : ℝ × ℝ × ℝ → ℝ := fun t ↦ Real.log (gRat1 (α₁ * t.1 + α₂ * t.2.1) v₁
      (β₁ * t.1 + β₂ * t.2.1) v₂ (1 * t.1 + √a * t.2.1 + t.2.2))
    (∫⁻ p, chR a (p.1 wd) (p.2 k) {y₁ | Real.log (gRatN (fun i ↦ α₁ * p.1 wd i +
      α₂ * p.2 k i) (fun i ↦ β₁ * p.1 wd i + β₂ * p.2 k i) v₁ v₂ y₁) < (n : ℝ) * θ} ∂P_ens) ≤
      4 * ENNReal.ofReal (variance f (γ₃ Q₁ Q₂) / ((n : ℝ) *
        (2⁻¹ * Real.log (v₂ / v₁) - ((1 - α₁) ^ 2 * Q₁ + (√a - α₂) ^ 2 * Q₂ + 1) / (2 * v₁) +
        ((1 - β₁) ^ 2 * Q₁ + (√a - β₂) ^ 2 * Q₂ + 1) / (2 * v₂) - θ) ^ 2)) := by
  intro P_ens f; have := isProb_btG hB₁; have := isProb_btG hB₂
  let s : Set (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) := {q | Real.log (gRatN
    (fun i ↦ α₁ * q.1.1 i + α₂ * q.1.2 i) (fun i ↦ β₁ * q.1.1 i + β₂ * q.1.2 i) v₁ v₂ q.2) <
    (n : ℝ) * θ}
  have hs : MeasurableSet s := measurableSet_lt (mLogRatN v₁ v₂
    (mPiLin α₁ α₂ (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst))
    (mPiLin β₁ β₂ (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst))
    measurable_snd) measurable_const
  let κ : Kernel ((Fin n → ℝ) × (Fin n → ℝ)) (Fin n → ℝ) :=
    ⟨fun z ↦ Measure.pi fun i ↦ gaussianReal (1 * z.1 i + √a * z.2 i) 1,
      measurable_pi_gaussianReal n _ (mPiLin 1 √a measurable_fst measurable_snd)⟩
  have : IsMarkovKernel κ := ⟨fun z ↦ by dsimp [κ]; infer_instance⟩
  have hrow (p : CodeSp n M_s M_d M₂) : chR a (p.1 wd) (p.2 k)
      {y₁ | Real.log (gRatN (fun i ↦ α₁ * p.1 wd i + α₂ * p.2 k i)
        (fun i ↦ β₁ * p.1 wd i + β₂ * p.2 k i) v₁ v₂ y₁) < (n : ℝ) * θ} =
      κ (p.1 wd, p.2 k) (Prod.mk (p.1 wd, p.2 k) ⁻¹' s) := by simp only [κ, one_mul]; rfl
  simp_rw [hrow]; rw [← lintegral_map (Kernel.measurable_kernel_prodMk_left hs)
    (((measurable_pi_apply wd).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd))]
  have hle_smul : (∫⁻ z, κ z (Prod.mk z ⁻¹' s) ∂(P_ens.map (fun p ↦ (p.1 wd, p.2 k)))) ≤
      4 * (((piG n Q₁).prod (piG n Q₂)) ⊗ₘ κ) s :=
    (lintegral_mono' (ensM_eval_pair_le n M_s M_d M₂ hB₁ hB₂ wd k) fun _ ↦ le_rfl).trans_eq
      (by rw [lintegral_smul_measure, ← Measure.compProd_apply hs]; rfl)
  rw [channel_prod_eq_map_pi_γ₃ n Q₁ Q₂ 1 √a,
    Measure.map_apply (measurable_pi_γ₃_map n 1 √a) hs] at hle_smul
  have hint := integral_log_gRat1_γ₃ hQ₁ hQ₂ hv₁ hv₂ 1 √a α₁ α₂ β₁ β₂
  refine hle_smul.trans (mul_le_mul_of_nonneg_left ((measure_mono fun ω hω ↦ ?_).trans
    (pi_quad_tail_le hn (γ₃ Q₁ Q₂) f hint.1 hint.2.symm (sub_pos.mpr hθ))) (by positivity))
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, s, log_gRatN hv₁ hv₂] at hω ⊢
  exact le_abs.mpr (Or.inr (by nlinarith [show (∑ i : Fin n, Real.log (gRat1
    (α₁ * (ω i).1 + α₂ * (ω i).2.1) v₁ (β₁ * (ω i).1 + β₂ * (ω i).2.1) v₂
    (1 * (ω i).1 + √a * (ω i).2.1 + (ω i).2.2))) = ∑ i : Fin n, f (ω i) from rfl]))

private lemma falseAlarm_split_le {n : ℕ} {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure α} {μb νb : Measure β} {Pr : Measure γ}
    [IsProbabilityMeasure μb] [IsProbabilityMeasure Pr] {C : ℝ≥0∞} (hμb : μb ≤ C • νb)
    (e : α ≃ᵐ β × γ) (he : MeasurePreserving e P (μb.prod Pr)) {v₁ v₂ : ℝ} (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (θ : ℝ) (m_ch : α → Fin n → ℝ) (hm_ch : Measurable m_ch)
    (m_ch' : γ → Fin n → ℝ) (hm_ch_eq : ∀ b r, m_ch (e.symm (b, r)) = m_ch' r)
    (m₁ m₂ : β × γ → Fin n → ℝ) (m₁' m₂' : α → Fin n → ℝ) (hm₁' : Measurable m₁')
    (hm₂' : Measurable m₂') (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hm_eq : ∀ b r, m₁' (e.symm (b, r)) = m₁ (b, r) ∧ m₂' (e.symm (b, r)) = m₂ (b, r))
    (hint : ∀ r y₁, ∫⁻ b, ENNReal.ofReal (gRatN (m₁ (b, r)) (m₂ (b, r)) v₁ v₂ y₁) ∂νb = 1) :
    ∫⁻ p, (Measure.pi fun i ↦ gaussianReal (m_ch p i) 1)
      {y₁ | (n : ℝ) * θ ≤ Real.log (gRatN (m₁' p) (m₂' p) v₁ v₂ y₁)} ∂P ≤
      C * ENNReal.ofReal (Real.exp (-((n : ℝ) * θ))) := by
  let S : Set (α × (Fin n → ℝ)) :=
    {(p, y₁) | (n : ℝ) * θ ≤ Real.log (gRatN (m₁' p) (m₂' p) v₁ v₂ y₁)}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (mLogRatN v₁ v₂ (hm₁'.comp measurable_fst) (hm₂'.comp measurable_fst) measurable_snd)
  let g_lhs : α → ℝ≥0∞ := fun p ↦ (Measure.pi fun i ↦ gaussianReal (m_ch p i) 1) (Prod.mk p ⁻¹' S)
  change ∫⁻ p, g_lhs p ∂P ≤ _
  rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding g_lhs, lintegral_prod_symm
    (fun z ↦ g_lhs (e.symm z)) ((measurable_ch_comp hm_ch hS).comp e.symm.measurable).aemeasurable]
  refine (lintegral_mono (g := fun _ ↦ C * ENNReal.ofReal (Real.exp (-((n : ℝ) * θ))))
    fun r ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  let T : Set (β × (Fin n → ℝ)) :=
    {(b, y₁) | (n : ℝ) * θ ≤ Real.log (gRatN (m₁ (b, r)) (m₂ (b, r)) v₁ v₂ y₁)}
  have hT : MeasurableSet T := measurableSet_le measurable_const (mLogRatN v₁ v₂
    (hm₁.comp (measurable_fst.prodMk measurable_const))
    (hm₂.comp (measurable_fst.prodMk measurable_const)) measurable_snd)
  have hswap (b : β) : g_lhs (e.symm (b, r)) =
      ∫⁻ y₁, T.indicator 1 (b, y₁) ∂(Measure.pi fun i ↦ gaussianReal (m_ch' r i) 1) := by
    change _ = ∫⁻ y₁, (Prod.mk b ⁻¹' T).indicator (fun _ ↦ 1) y₁
      ∂(Measure.pi fun i ↦ gaussianReal (m_ch' r i) 1)
    dsimp only [g_lhs]; rw [lintegral_indicator (hT.preimage measurable_prodMk_left),
      lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul,
      hm_ch_eq b r]
    congr 1; ext y₁; simp [S, T, (hm_eq b r).1, (hm_eq b r).2]
  simp_rw [hswap]; rw [lintegral_lintegral_swap (f := fun b y₁ ↦ T.indicator 1 (b, y₁))
    (measurable_const.indicator hT).aemeasurable]
  refine (lintegral_mono (g := fun _ ↦ C * ENNReal.ofReal (Real.exp (-((n : ℝ) * θ))))
    fun y₁ ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  calc (∫⁻ b, T.indicator 1 (b, y₁) ∂μb) ≤ ∫⁻ b, T.indicator 1 (b, y₁) ∂(C • νb) :=
        lintegral_mono' hμb fun _ ↦ le_rfl
    _ = C * ∫⁻ b, T.indicator 1 (b, y₁) ∂νb := lintegral_smul_measure _ _
    _ ≤ C * ∫⁻ b, ENNReal.ofReal (Real.exp (-((n : ℝ) * θ)) *
          gRatN (m₁ (b, r)) (m₂ (b, r)) v₁ v₂ y₁) ∂νb := mul_le_mul' le_rfl
        (lintegral_mono fun b ↦ by
          by_cases hm : (b, y₁) ∈ T
          · rw [Set.indicator_of_mem hm, Pi.one_apply, ← ENNReal.ofReal_one, Real.exp_neg]
            have hle := Real.exp_le_exp.mpr hm
            rw [Real.exp_log (gRatN_pos hv₁ hv₂ _ _ _)] at hle
            exact ENNReal.ofReal_le_ofReal
              (by rw [← inv_mul_cancel₀ (Real.exp_pos _).ne']; gcongr)
          · rw [Set.indicator_of_notMem hm]; exact bot_le)
    _ = C * ENNReal.ofReal (Real.exp (-((n : ℝ) * θ))) := by
        have hm_r : Measurable fun b : β ↦
            ENNReal.ofReal (gRatN (m₁ (b, r)) (m₂ (b, r)) v₁ v₂ y₁) :=
          (mRatN v₁ v₂ (hm₁.comp (measurable_id.prodMk measurable_const))
            (hm₂.comp (measurable_id.prodMk measurable_const)) measurable_const).ennreal_ofReal
        simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [lintegral_const_mul _ hm_r, hint r y₁, mul_one]

private lemma falseAlarm_x1_le {n M_s M_d M₂ : ℕ} {a Q₁ Pbar₁ Q₂ Pbar₂ : ℝ} (hQ₁ : 0 ≤ Q₁)
    (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂)) {v₁ : ℝ} (hv₁ : 0 < v₁) (α₂ θ : ℝ)
    (idx₁ idx₀ : Fin M_s × Fin M_d) (hne : idx₁ ≠ idx₀) (k : Fin M₂) :
    (∫⁻ p, chR a (p.1 idx₀) (p.2 k) {y₁ | (n : ℝ) * θ ≤ Real.log (gRatN
      (fun i ↦ p.1 idx₁ i + α₂ * p.2 k i) (fun i ↦ α₂ * p.2 k i) v₁ (v₁ + Q₁) y₁)}
      ∂ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂) ≤ 2 * ENNReal.ofReal (Real.exp (-((n : ℝ) * θ))) := by
  have hv₂ : 0 < v₁ + Q₁ := by linarith
  have := isProb_btG hB₁; have := isProb_btG hB₂; let μ₁ := btG n Q₁ Pbar₁
  let e := ((splitPiAt (β := Fin n → ℝ) idx₁).prodCongr
    (MeasurableEquiv.refl (Fin M₂ → Fin n → ℝ))).trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂) (μ₁.prod _) :=
    (measurePreserving_prodAssoc μ₁ _ _).comp
      ((mp_splitPiAt idx₁ μ₁).prod (MeasurePreserving.id _))
  refine falseAlarm_split_le (btG_le_two_smul hB₁) e he hv₁ hv₂ θ
    (fun p i ↦ p.1 idx₀ i + √a * p.2 k i)
    (mPiAddS √a ((measurable_pi_apply idx₀).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_snd))
    (fun r i ↦ r.1 ⟨idx₀, hne.symm⟩ i + √a * r.2 k i)
    (fun b r ↦ funext fun i ↦ splitPiAt_symm_of_ne idx₁ b r.1 hne.symm ▸ rfl)
    (fun z i ↦ α₂ * z.2.2 k i + 1 * z.1 i) (fun z i ↦ α₂ * z.2.2 k i)
    (fun p i ↦ p.1 idx₁ i + α₂ * p.2 k i) (fun p i ↦ α₂ * p.2 k i)
    (mPiAddS α₂ ((measurable_pi_apply idx₁).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_snd))
    (mPiSmul α₂ ((measurable_pi_apply k).comp measurable_snd))
    (mPiAddS 1 (mPiSmul α₂ ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))
      measurable_fst)
    (mPiSmul α₂ ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))
    (fun b r ↦ ⟨funext fun i ↦ by
      change (splitPiAt idx₁).symm (b, r.1) idx₁ i + α₂ * r.2 k i = _
      rw [splitPiAt_symm_self]; ring, rfl⟩)
    fun r y₁ ↦ by
      dsimp only; rw [lintegral_gRatN_affine hv₁ hv₂ hQ₁ _ _ y₁ 1, one_pow, one_mul,
        show gRatN (fun i ↦ α₂ * r.2 k i) (fun i ↦ α₂ * r.2 k i) (v₁ + Q₁) (v₁ + Q₁) y₁ = 1 by
          simp [gRatN, gRat1, div_self (gaussianPDFReal_pos _ _ _ (toNNPos hv₂)).ne'],
        ENNReal.ofReal_one]

private lemma falseAlarm_x1x2_le {n M_s M_d M₂ : ℕ} {a Q₁ Pbar₁ Q₂ Pbar₂ : ℝ} (ha : 0 ≤ a)
    (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂) (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂)) (θ : ℝ)
    (idx₁ idx₀ : Fin M_s × Fin M_d) (hne₁ : idx₁ ≠ idx₀) (k₁ k₀ : Fin M₂) (hne₂ : k₁ ≠ k₀) :
    (∫⁻ p, chR a (p.1 idx₀) (p.2 k₀) {y₁ | (n : ℝ) * θ ≤ Real.log (gRatN
      (fun i ↦ p.1 idx₁ i + √a * p.2 k₁ i) 0 1 (1 + Q₁ + a * Q₂) y₁)}
      ∂ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂) ≤ 4 * ENNReal.ofReal (Real.exp (-((n : ℝ) * θ))) := by
  have hv₂ : 0 < 1 + Q₁ + a * Q₂ := by positivity
  have := isProb_btG hB₁; have := isProb_btG hB₂; let μ₁ := btG n Q₁ Pbar₁; let μ₂ := btG n Q₂ Pbar₂
  let e := ((splitPiAt (β := Fin n → ℝ) idx₁).prodCongr (splitPiAt (β := Fin n → ℝ) k₁)).trans
    splitEnsEquiv
  have he : MeasurePreserving e (ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂) ((μ₁.prod μ₂).prod _) :=
    (mp_splitEnsEquiv μ₁ _ μ₂ _).comp ((mp_splitPiAt idx₁ μ₁).prod (mp_splitPiAt k₁ μ₂))
  refine falseAlarm_split_le (prod_two_smul_le_four_smul (btG_le_two_smul hB₁)
      (btG_le_two_smul hB₂)) e he one_pos hv₂ θ (fun p i ↦ p.1 idx₀ i + √a * p.2 k₀ i)
    (mPiAddS √a ((measurable_pi_apply idx₀).comp measurable_fst)
      ((measurable_pi_apply k₀).comp measurable_snd))
    (fun r i ↦ r.1 ⟨idx₀, hne₁.symm⟩ i + √a * r.2 ⟨k₀, hne₂.symm⟩ i)
    (fun z r ↦ funext fun i ↦ by
      change (splitPiAt idx₁).symm (z.1, r.1) idx₀ i + √a * (splitPiAt k₁).symm (z.2, r.2) k₀ i = _
      rw [splitPiAt_symm_of_ne idx₁ _ _ hne₁.symm, splitPiAt_symm_of_ne k₁ _ _ hne₂.symm])
    (fun q i ↦ 1 * q.1.1 i + √a * q.1.2 i) (fun _ ↦ 0)
    (fun p i ↦ p.1 idx₁ i + √a * p.2 k₁ i) (fun _ ↦ 0)
    (mPiAddS √a ((measurable_pi_apply idx₁).comp measurable_fst)
      ((measurable_pi_apply k₁).comp measurable_snd)) measurable_const
    (mPiLin 1 √a (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst))
    measurable_const
    (fun z r ↦ ⟨funext fun i ↦ by
      change (splitPiAt idx₁).symm (z.1, r.1) idx₁ i + √a * (splitPiAt k₁).symm (z.2, r.2) k₁ i = _
      rw [splitPiAt_symm_self, splitPiAt_symm_self]; ring, rfl⟩)
    fun _ y₁ ↦ by
      simpa only [one_pow, one_mul, Real.sq_sqrt ha] using
        lintegral_gRatN_prod_eq_one one_pos hQ₁ hQ₂ 1 √a y₁

private lemma mChR_set {n M_s M_d M₂ : ℕ} (a : ℝ) (w : Fin M_s) (d : Fin M_d) (k : Fin M₂)
    {S : Set (CodeSp n M_s M_d M₂ × (Fin n → ℝ))} (hS : MeasurableSet S) :
    Measurable fun p : CodeSp n M_s M_d M₂ ↦ chR a (p.1 (w, d)) (p.2 k) (Prod.mk p ⁻¹' S) :=
  measurable_receiverKernel_comp a ((measurable_pi_apply (w, d)).comp measurable_fst)
    ((measurable_pi_apply k).comp measurable_snd) hS

private lemma avgErr_um_le {n M_s M_d M₂ : ℕ} [NeZero M_s] [NeZero M_d] [NeZero M₂]
    {a Q₁ Pbar₁ Q₂ Pbar₂ : ℝ} (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂))
    (mw : Fin M_s → (CodeSp n M_s M_d M₂ × (Fin n → ℝ)) → Prop)
    (hm_set : ∀ w : Fin M_s, MeasurableSet {q | mw w q}) {B : ℝ} (hB_nn : 0 ≤ B)
    (hwd_k : ∀ w d k, (∫⁻ p, chR a (p.1 (w, d)) (p.2 k) {y₁ | ¬ mw w (p, y₁)}
        ∂ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂) + ∑ u ∈ Finset.univ.erase w,
        (∫⁻ p, chR a (p.1 (w, d)) (p.2 k) {y₁ | mw u (p, y₁)}
          ∂ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂) ≤ ENNReal.ofReal B) :
    let P_ens := ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂
    let dec : CodeSp n M_s M_d M₂ → (Fin n → ℝ) → Fin M_s := fun p ↦ umDec fun w y ↦ mw w (p, y)
    ∃ hdec : ∀ p, Measurable (dec p),
      Integrable (fun p ↦ avgBlockErrorGaussianWTHI a (gCode p.1 p.2 (dec p) (hdec p))) P_ens ∧
      ∫ p, avgBlockErrorGaussianWTHI a (gCode p.1 p.2 (dec p) (hdec p)) ∂P_ens ≤ B := by
  intro P_ens dec
  have hdec : ∀ p, Measurable (dec p) :=
    fun p ↦ m_umDec _ fun w ↦ (hm_set w).preimage (measurable_const.prodMk measurable_id)
  have := isProb_btG hB₁; have := isProb_btG hB₂
  let S_err (w : Fin M_s) : Set (CodeSp n M_s M_d M₂ × (Fin n → ℝ)) := {q | umDec mw q ≠ w}
  have hm_raw (w d k) := mChR_set a w d k
    (show MeasurableSet (S_err w) from
      (measurableSet_singleton w).compl.preimage (m_umDec mw hm_set))
  have hint (w d k) :
      Integrable (fun p ↦ (chR a (p.1 (w, d)) (p.2 k)).real {y₁ | dec p y₁ ≠ w}) P_ens :=
    Integrable.of_bound (hm_raw w d k).ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun p ↦
      (Real.norm_of_nonneg measureReal_nonneg).trans_le
        ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ))
  have hle (w d k) : ∫ p, (chR a (p.1 (w, d)) (p.2 k)).real {y₁ | dec p y₁ ≠ w} ∂P_ens ≤ B := by
    change ∫ p, (chR a (p.1 (w, d)) (p.2 k) (Prod.mk p ⁻¹' S_err w)).toReal ∂P_ens ≤ B
    rw [integral_toReal (hm_raw w d k).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    refine ENNReal.toReal_le_of_le_ofReal hB_nn (le_trans (lintegral_mono fun p ↦
      (measure_mono (umDec_ne_sub (fun u y ↦ mw u (p, y)) w)).trans ((measure_union_le _ _).trans
        (add_le_add le_rfl (measure_biUnion_finset_le _ _)))) ?_)
    change ∫⁻ p, chR a (p.1 (w, d)) (p.2 k) (Prod.mk p ⁻¹' {q | mw w q}ᶜ) +
        ∑ u ∈ Finset.univ.erase w, chR a (p.1 (w, d)) (p.2 k) (Prod.mk p ⁻¹' {q | mw u q}) ∂P_ens ≤
      ENNReal.ofReal B
    rw [lintegral_add_left (mChR_set a w d k (hm_set w).compl), lintegral_finsetSum' _ fun u _ ↦
      (mChR_set a w d k (hm_set u)).aemeasurable]
    exact hwd_k w d k
  refine ⟨hdec, ?_⟩
  simpa only [avgBlockError_gCode_eq a _ _ (dec _) (hdec _)] using
    avg3_integral_le (P := P_ens) fun w d k ↦ ⟨hint w d k, hle w d k⟩

private lemma ofReal_nat2_exp (M_s M_d : ℕ) (c : ℝ) :
    (M_s : ℝ≥0∞) * ((M_d : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp c))) =
      ENNReal.ofReal ((M_s : ℝ) * (M_d : ℝ) * 2 * Real.exp c) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp [mul_assoc]

private lemma ofReal_nat3_exp (M_s M_d M₂ : ℕ) (c : ℝ) :
    (M_s : ℝ≥0∞) * ((M_d : ℝ≥0∞) * ((M₂ : ℝ≥0∞) * (4 * ENNReal.ofReal (Real.exp c)))) =
      ENNReal.ofReal ((M_s : ℝ) * (M_d : ℝ) * (M₂ : ℝ) * 4 * Real.exp c) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp [mul_assoc]

/-- Ensemble average block error bound for the treating-interference-as-noise (TIN) threshold
decoder over `ensM`. -/
lemma avgBlockError_tin_expectation_le {n M_s M_d M₂ : ℕ} (hn : 0 < n)
    [NeZero M_s] [NeZero M_d] [NeZero M₂] {a Q₁ Pbar₁ Q₂ Pbar₂ : ℝ} (ha : 0 ≤ a) (hQ₁ : 0 ≤ Q₁)
    (hQ₂ : 0 ≤ Q₂) (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂)) (θ : ℝ)
    (hθ : θ < 2⁻¹ * Real.log (1 + Q₁ / (1 + a * Q₂))) :
    let v₁ := 1 + a * Q₂; let v₂ := 1 + Q₁ + a * Q₂
    let f : ℝ × ℝ × ℝ → ℝ := fun t ↦ Real.log (gRat1 t.1 v₁ 0 v₂ (t.1 + √a * t.2.1 + t.2.2))
    let B := 4 * variance f (γ₃ Q₁ Q₂) /
      ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁ / (1 + a * Q₂)) - θ) ^ 2) +
      (M_s : ℝ) * (M_d : ℝ) * 2 * Real.exp (-((n : ℝ) * θ))
    let P_ens := ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂
    ∃ (dec : CodeSp n M_s M_d M₂ → (Fin n → ℝ) → Fin M_s) (hdec : ∀ p, Measurable (dec p)),
      Integrable (fun p ↦ avgBlockErrorGaussianWTHI a (gCode p.1 p.2 (dec p) (hdec p))) P_ens ∧
      ∫ p, avgBlockErrorGaussianWTHI a (gCode p.1 p.2 (dec p) (hdec p)) ∂P_ens ≤ B := by
  intro v₁ v₂ f B P_ens
  have hv₁ : 0 < v₁ := by positivity
  have hv₂ : 0 < v₂ := by positivity
  have hv₂_eq : v₁ + Q₁ = v₂ := by dsimp only [v₁, v₂]; ring
  have hμ_eq : 2⁻¹ * Real.log (v₂ / v₁) - ((1 - 1) ^ 2 * Q₁ + (√a - 0) ^ 2 * Q₂ + 1) / (2 * v₁) +
      ((1 - 0) ^ 2 * Q₁ + (√a - 0) ^ 2 * Q₂ + 1) / (2 * v₂) =
      2⁻¹ * Real.log (1 + Q₁ / (1 + a * Q₂)) := by
    rw [show v₂ / v₁ = 1 + Q₁ / (1 + a * Q₂) by dsimp only [v₁, v₂]; field_simp [hv₁.ne']; ring,
      sub_self, zero_pow two_ne_zero, zero_mul, zero_add, sub_zero, Real.sq_sqrt ha]
    dsimp only [v₁, v₂]; field_simp [hv₁.ne', hv₂.ne']; ring
  have hv_nn : 0 ≤ 4 * variance f (γ₃ Q₁ Q₂) /
      ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁ / (1 + a * Q₂)) - θ) ^ 2) :=
    div_nonneg (mul_nonneg (by norm_num) (variance_nonneg f (γ₃ Q₁ Q₂))) (by positivity)
  let mw (w : Fin M_s) (q : CodeSp n M_s M_d M₂ × (Fin n → ℝ)) : Prop :=
    ∃ d : Fin M_d, (n : ℝ) * θ ≤ Real.log (gRatN (q.1.1 (w, d)) 0 v₁ v₂ q.2)
  have hm_set (w : Fin M_s) : MeasurableSet {q | mw w q} := by
    rw [show {q | mw w q} = ⋃ d : Fin M_d,
      {q | (n : ℝ) * θ ≤ Real.log (gRatN (q.1.1 (w, d)) 0 v₁ v₂ q.2)} from by ext; simp [mw]]
    exact MeasurableSet.iUnion fun d ↦ measurableSet_le measurable_const (mLogRatN v₁ v₂
      ((measurable_pi_apply (w, d)).comp (measurable_fst.comp measurable_fst)) measurable_const
      measurable_snd)
  refine ⟨_, avgErr_um_le hB₁ hB₂ mw hm_set (add_nonneg hv_nn (by positivity)) fun w d k ↦ ?_⟩
  have hmiss := missedDetect_le (M_s := M_s) (M_d := M_d) (M₂ := M₂) hn hQ₁ hQ₂ hB₁ hB₂
    hv₁ hv₂ 1 0 0 0 θ (hμ_eq.symm ▸ hθ) (w, d) k
  simp only [one_mul, zero_mul, add_zero, hμ_eq] at hmiss
  have hmiss' : (∫⁻ p, chR a (p.1 (w, d)) (p.2 k) {y₁ | ¬ mw w (p, y₁)} ∂P_ens) ≤
      ENNReal.ofReal (4 * variance f (γ₃ Q₁ Q₂) /
        ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁ / (1 + a * Q₂)) - θ) ^ 2)) :=
    (lintegral_mono fun p ↦ measure_mono fun y₁ hy₁ ↦ by
      simp only [Set.mem_ofPred_eq, mw, not_exists, not_le] at hy₁ ⊢; exact hy₁ d).trans
      (hmiss.trans_eq (by rw [show (fun t : ℝ × ℝ × ℝ ↦ Real.log (gRat1 t.1 v₁ 0 v₂
        (t.1 + √a * t.2.1 + t.2.2))) = f from rfl, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc']))
  have hq_u (u d') : Measurable fun q : CodeSp n M_s M_d M₂ × (Fin n → ℝ) ↦ q.1.1 (u, d') :=
    (measurable_pi_apply (u, d')).comp (measurable_fst.comp measurable_fst)
  have hq_k : Measurable fun q : CodeSp n M_s M_d M₂ × (Fin n → ℝ) ↦ q.1.2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
  have hfa (u : Fin M_s) (hne : u ≠ w) : (∫⁻ p, chR a (p.1 (w, d)) (p.2 k)
      {y₁ | mw u (p, y₁)} ∂P_ens) ≤
        (M_d : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-((n : ℝ) * θ)))) := by
    let S (d' : Fin M_d) : Set (CodeSp n M_s M_d M₂ × (Fin n → ℝ)) :=
      {q | (n : ℝ) * θ ≤ Real.log (gRatN (fun i ↦ q.1.1 (u, d') i + 0 * q.1.2 k i)
        (fun i ↦ 0 * q.1.2 k i) v₁ (v₁ + Q₁) q.2)}
    have hmS (d') : MeasurableSet (S d') := measurableSet_le measurable_const (mLogRatN v₁ (v₁ + Q₁)
      (mPiAddS 0 (hq_u u d') hq_k) (mPiSmul 0 hq_k) measurable_snd)
    calc _ ≤ ∫⁻ p, ∑ d' : Fin M_d, chR a (p.1 (w, d)) (p.2 k) (Prod.mk p ⁻¹' S d') ∂P_ens :=
          lintegral_mono fun p ↦ (measure_mono (t := ⋃ d' ∈ Finset.univ, Prod.mk p ⁻¹' S d') <| by
            rintro y₁ ⟨d', hd'⟩; refine Set.mem_iUnion₂.mpr ⟨d', Finset.mem_univ _, ?_⟩
            simpa only [S, Set.mem_preimage, Set.mem_ofPred_eq, zero_mul, add_zero, hv₂_eq]
              using show (n : ℝ) * θ ≤ Real.log (gRatN (fun i ↦ p.1 (u, d') i)
                (fun _ ↦ 0) v₁ v₂ y₁) from hd').trans (measure_biUnion_finset_le _ _)
      _ = ∑ d' : Fin M_d, ∫⁻ p, chR a (p.1 (w, d)) (p.2 k) (Prod.mk p ⁻¹' S d') ∂P_ens :=
          lintegral_finsetSum' _ fun d' _ ↦ (mChR_set a w d k (hmS d')).aemeasurable
      _ ≤ _ := (Finset.sum_le_sum fun d' _ ↦ falseAlarm_x1_le hQ₁ hB₁ hB₂ hv₁ 0 θ (u, d') (w, d)
          (fun h ↦ hne (congr_arg Prod.fst h)) k).trans_eq (by simp)
  refine (add_le_add hmiss' (sum_erase_le_ennreal w hfa)).trans_eq ?_
  dsimp only [B]; rw [ENNReal.ofReal_add hv_nn (by positivity), ofReal_nat2_exp]

/-- Ensemble average block error bound for the joint MAC threshold decoder over `ensM`. -/
lemma avgBlockError_mac_expectation_le {n M_s M_d M₂ : ℕ} (hn : 0 < n)
    [NeZero M_s] [NeZero M_d] [NeZero M₂] {a Q₁ Pbar₁ Q₂ Pbar₂ : ℝ} (ha : 0 ≤ a) (hQ₁ : 0 ≤ Q₁)
    (hQ₂ : 0 ≤ Q₂) (hB₁ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₁ (gBall n Pbar₁))
    (hB₂ : (2 : ℝ≥0∞)⁻¹ ≤ piG n Q₂ (gBall n Pbar₂)) (θ₁ θ₁₂ : ℝ)
    (hθ₁ : θ₁ < 2⁻¹ * Real.log (1 + Q₁)) (hθ₁₂ : θ₁₂ < 2⁻¹ * Real.log (1 + Q₁ + a * Q₂)) :
    let v₁ := 1 + Q₁; let v₁₂ := 1 + Q₁ + a * Q₂
    let f₁ : ℝ × ℝ × ℝ → ℝ :=
      fun t ↦ Real.log (gRat1 (t.1 + √a * t.2.1) 1 (√a * t.2.1) v₁ (t.1 + √a * t.2.1 + t.2.2))
    let f₁₂ : ℝ × ℝ × ℝ → ℝ :=
      fun t ↦ Real.log (gRat1 (t.1 + √a * t.2.1) 1 0 v₁₂ (t.1 + √a * t.2.1 + t.2.2))
    let B := 4 * variance f₁ (γ₃ Q₁ Q₂) / ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁) - θ₁) ^ 2) +
      4 * variance f₁₂ (γ₃ Q₁ Q₂) / ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁ + a * Q₂) - θ₁₂) ^ 2) +
      (M_s : ℝ) * (M_d : ℝ) * 2 * Real.exp (-((n : ℝ) * θ₁)) +
      (M_s : ℝ) * (M_d : ℝ) * (M₂ : ℝ) * 4 * Real.exp (-((n : ℝ) * θ₁₂))
    let P_ens := ensM n M_s M_d M₂ Q₁ Pbar₁ Q₂ Pbar₂
    ∃ (dec : CodeSp n M_s M_d M₂ → (Fin n → ℝ) → Fin M_s) (hdec : ∀ p, Measurable (dec p)),
      Integrable (fun p ↦ avgBlockErrorGaussianWTHI a (gCode p.1 p.2 (dec p) (hdec p))) P_ens ∧
      ∫ p, avgBlockErrorGaussianWTHI a (gCode p.1 p.2 (dec p) (hdec p)) ∂P_ens ≤ B := by
  intro v₁ v₁₂ f₁ f₁₂ B P_ens
  have hv₁ : 0 < v₁ := by positivity
  have hv₁₂ : 0 < v₁₂ := by positivity
  have hμ₁ : 2⁻¹ * Real.log (v₁ / 1) - ((1 - 1) ^ 2 * Q₁ + (√a - √a) ^ 2 * Q₂ + 1) / (2 * 1) +
      ((1 - 0) ^ 2 * Q₁ + (√a - √a) ^ 2 * Q₂ + 1) / (2 * v₁) = 2⁻¹ * Real.log (1 + Q₁) := by
    rw [div_one, sub_self, zero_pow two_ne_zero, zero_mul, zero_add, sub_zero, one_pow, one_mul]
    dsimp only [v₁]; field_simp [hv₁.ne']; ring
  have hμ₁₂ : 2⁻¹ * Real.log (v₁₂ / 1) - ((1 - 1) ^ 2 * Q₁ + (√a - √a) ^ 2 * Q₂ + 1) / (2 * 1) +
      ((1 - 0) ^ 2 * Q₁ + (√a - 0) ^ 2 * Q₂ + 1) / (2 * v₁₂) =
      2⁻¹ * Real.log (1 + Q₁ + a * Q₂) := by
    simp only [div_one, sub_self, zero_pow two_ne_zero, zero_mul, zero_add, sub_zero, one_pow,
      one_mul, Real.sq_sqrt ha]; dsimp only [v₁₂]; field_simp [hv₁₂.ne']; ring
  have hv1 : 0 ≤ 4 * variance f₁ (γ₃ Q₁ Q₂) / ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁) - θ₁) ^ 2) :=
    div_nonneg (mul_nonneg (by norm_num) (variance_nonneg f₁ (γ₃ Q₁ Q₂))) (by positivity)
  have hv12 : 0 ≤ 4 * variance f₁₂ (γ₃ Q₁ Q₂) /
      ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁ + a * Q₂) - θ₁₂) ^ 2) :=
    div_nonneg (mul_nonneg (by norm_num) (variance_nonneg f₁₂ (γ₃ Q₁ Q₂))) (by positivity)
  let mw (w : Fin M_s) (q : CodeSp n M_s M_d M₂ × (Fin n → ℝ)) : Prop :=
    ∃ d k, (n : ℝ) * θ₁ ≤ Real.log (gRatN (fun i ↦ q.1.1 (w, d) i + √a * q.1.2 k i)
      (fun i ↦ √a * q.1.2 k i) 1 v₁ q.2) ∧
      (n : ℝ) * θ₁₂ ≤ Real.log (gRatN (fun i ↦ q.1.1 (w, d) i + √a * q.1.2 k i) 0 1 v₁₂ q.2)
  have hq_u (u d') : Measurable fun q : CodeSp n M_s M_d M₂ × (Fin n → ℝ) ↦ q.1.1 (u, d') :=
    (measurable_pi_apply (u, d')).comp (measurable_fst.comp measurable_fst)
  have hq_k (k') : Measurable fun q : CodeSp n M_s M_d M₂ × (Fin n → ℝ) ↦ q.1.2 k' :=
    (measurable_pi_apply k').comp (measurable_snd.comp measurable_fst)
  have hm_set (w : Fin M_s) : MeasurableSet {q | mw w q} := by
    rw [show {q | mw w q} = ⋃ d, ⋃ k, {q | (n : ℝ) * θ₁ ≤ Real.log (gRatN (fun i ↦
      q.1.1 (w, d) i + √a * q.1.2 k i) (fun i ↦ √a * q.1.2 k i) 1 v₁ q.2) ∧ (n : ℝ) * θ₁₂ ≤
      Real.log (gRatN (fun i ↦ q.1.1 (w, d) i + √a * q.1.2 k i) 0 1 v₁₂ q.2)} from by
        ext; simp [mw]]
    exact MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun k ↦
      (measurableSet_le measurable_const (mLogRatN 1 v₁ (mPiAddS √a (hq_u w d) (hq_k k))
        (mPiSmul √a (hq_k k)) measurable_snd)).inter (measurableSet_le measurable_const
        (mLogRatN 1 v₁₂ (mPiAddS √a (hq_u w d) (hq_k k)) measurable_const measurable_snd))
  refine ⟨_, avgErr_um_le hB₁ hB₂ mw hm_set (add_nonneg (add_nonneg (add_nonneg hv1 hv12)
    (by positivity)) (by positivity)) fun w d k ↦ ?_⟩
  have hm1 := missedDetect_le (M_s := M_s) (M_d := M_d) (M₂ := M₂) hn hQ₁ hQ₂ hB₁ hB₂
    one_pos hv₁ 1 √a 0 √a θ₁ (hμ₁.symm ▸ hθ₁) (w, d) k
  have hm12 := missedDetect_le (M_s := M_s) (M_d := M_d) (M₂ := M₂) hn hQ₁ hQ₂ hB₁ hB₂
    one_pos hv₁₂ 1 √a 0 0 θ₁₂ (hμ₁₂.symm ▸ hθ₁₂) (w, d) k
  simp only [one_mul, zero_mul, zero_add, hμ₁, hμ₁₂] at hm1 hm12
  let S_m1 : Set (CodeSp n M_s M_d M₂ × (Fin n → ℝ)) := {q | Real.log (gRatN (fun i ↦
    q.1.1 (w, d) i + √a * q.1.2 k i) (fun i ↦ √a * q.1.2 k i) 1 v₁ q.2) < (n : ℝ) * θ₁}
  have hS_m1 : MeasurableSet S_m1 := measurableSet_lt (mLogRatN 1 v₁
    (mPiAddS √a (hq_u w d) (hq_k k)) (mPiSmul √a (hq_k k)) measurable_snd) measurable_const
  have hmiss : (∫⁻ p, chR a (p.1 (w, d)) (p.2 k) {y₁ | ¬ mw w (p, y₁)} ∂P_ens) ≤
      ENNReal.ofReal (4 * variance f₁ (γ₃ Q₁ Q₂) / ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁) - θ₁) ^ 2)) +
      ENNReal.ofReal (4 * variance f₁₂ (γ₃ Q₁ Q₂) /
        ((n : ℝ) * (2⁻¹ * Real.log (1 + Q₁ + a * Q₂) - θ₁₂) ^ 2)) := by
    calc _ ≤ ∫⁻ p, (chR a (p.1 (w, d)) (p.2 k) (Prod.mk p ⁻¹' S_m1) + chR a (p.1 (w, d)) (p.2 k)
            {y₁ | Real.log (gRatN (fun i ↦ p.1 (w, d) i + √a * p.2 k i) 0 1 v₁₂ y₁) <
              (n : ℝ) * θ₁₂}) ∂P_ens :=
          lintegral_mono fun p ↦ (measure_mono fun y₁ hy₁ ↦ by
            simp only [Set.mem_ofPred_eq, mw, not_exists, not_and, not_le] at hy₁
            by_cases h1 : y₁ ∈ Prod.mk p ⁻¹' S_m1; · exact Or.inl h1
            exact Or.inr (hy₁ d k (not_lt.mp h1))).trans (measure_union_le _ _)
      _ = _ := lintegral_add_left (mChR_set a w d k hS_m1) _
      _ ≤ _ := add_le_add (hm1.trans_eq (by rw [← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc'])) (hm12.trans_eq (by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc']))
  let S_u1 (u d') : Set (CodeSp n M_s M_d M₂ × (Fin n → ℝ)) := {q | (n : ℝ) * θ₁ ≤ Real.log
    (gRatN (fun i ↦ q.1.1 (u, d') i + √a * q.1.2 k i) (fun i ↦ √a * q.1.2 k i) 1 v₁ q.2)}
  let S_u12 (u d' k') : Set (CodeSp n M_s M_d M₂ × (Fin n → ℝ)) := {q | (n : ℝ) * θ₁₂ ≤
    Real.log (gRatN (fun i ↦ q.1.1 (u, d') i + √a * q.1.2 k' i) 0 1 v₁₂ q.2)}
  have hS_u1 (u d') : MeasurableSet (S_u1 u d') := measurableSet_le measurable_const
    (mLogRatN 1 v₁ (mPiAddS √a (hq_u u d') (hq_k k)) (mPiSmul √a (hq_k k)) measurable_snd)
  have hS_u12 (u d' k') : MeasurableSet (S_u12 u d' k') := measurableSet_le measurable_const
    (mLogRatN 1 v₁₂ (mPiAddS √a (hq_u u d') (hq_k k')) measurable_const measurable_snd)
  have hfa (u : Fin M_s) (hne : u ≠ w) :
      (∫⁻ p, chR a (p.1 (w, d)) (p.2 k) {y₁ | mw u (p, y₁)} ∂P_ens) ≤
        (M_d : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-((n : ℝ) * θ₁)))) +
        (M_d : ℝ≥0∞) * ((M₂ : ℝ≥0∞) * (4 * ENNReal.ofReal (Real.exp (-((n : ℝ) * θ₁₂))))) := by
    refine (lintegral_mono fun p ↦ (measure_mono (t := (⋃ d' ∈ Finset.univ, Prod.mk p ⁻¹'
        S_u1 u d') ∪ (⋃ d' ∈ Finset.univ, ⋃ k' ∈ Finset.univ.erase k, Prod.mk p ⁻¹'
        S_u12 u d' k')) <| by
      rintro y₁ ⟨d', k', hk1, hk12⟩
      by_cases hk : k' = k
      · subst hk; exact Or.inl (Set.mem_iUnion₂.mpr ⟨d', Finset.mem_univ _, hk1⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨d', Finset.mem_univ _, Set.mem_iUnion₂.mpr
          ⟨k', Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, hk12⟩⟩)).trans ((measure_union_le _
        _).trans (add_le_add (measure_biUnion_finset_le _ _) ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _))))).trans ?_
    rw [lintegral_add_left (Finset.measurable_sum _ fun d' _ ↦ mChR_set a w d k (hS_u1 u d')) _,
      lintegral_finsetSum' _ fun d' _ ↦ (mChR_set a w d k (hS_u1 u d')).aemeasurable,
      lintegral_finsetSum' _ fun d' _ ↦ (Finset.measurable_sum _ fun k' _ ↦
        mChR_set a w d k (hS_u12 u d' k')).aemeasurable]
    have hsum_d (d' : Fin M_d) : ∫⁻ p, ∑ k' ∈ Finset.univ.erase k, chR a (p.1 (w, d)) (p.2 k)
        (Prod.mk p ⁻¹' S_u12 u d' k') ∂P_ens ≤
        (M₂ : ℝ≥0∞) * (4 * ENNReal.ofReal (Real.exp (-((n : ℝ) * θ₁₂)))) := by
      rw [lintegral_finsetSum' _ fun k' _ ↦ (mChR_set a w d k (hS_u12 u d' k')).aemeasurable]
      exact sum_erase_le_ennreal k fun k' hk' ↦ falseAlarm_x1x2_le ha hQ₁ hQ₂ hB₁ hB₂ θ₁₂
        (u, d') (w, d) (fun h ↦ hne (congr_arg Prod.fst h)) k' k hk'
    refine add_le_add ((Finset.sum_le_sum fun d' _ ↦ falseAlarm_x1_le hQ₁ hB₁ hB₂ one_pos (√a) θ₁
      (u, d') (w, d) (fun h ↦ hne (congr_arg Prod.fst h)) k).trans_eq (by simp))
      ((Finset.sum_le_sum fun d' _ ↦ hsum_d d').trans_eq (by simp))
  refine (add_le_add hmiss ((sum_erase_le_ennreal w hfa).trans_eq (mul_add _ _ _))).trans_eq ?_
  dsimp only [B]; rw [add_assoc (4 * variance f₁ (γ₃ Q₁ Q₂) / _ + _),
    ENNReal.ofReal_add (add_nonneg hv1 hv12) (by positivity), ENNReal.ofReal_add hv1 hv12,
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_nat2_exp, ofReal_nat3_exp]

end ThresholdDecoders

end Papers.arxiv_0804_1382

end
