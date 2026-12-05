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

public import Papers.arxiv_0804_1382.GeometricInterpretations
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Symmetric Gaussian WT-HI Channel, Closed-Form Mutual Informations, and Rate Formula

Formalization of Section V-A of `arXiv:0804.1382v1`: symmetric Gaussian
WT-HI Markov kernels (Eq. (15), Fig. 5), `gaussianRateGain`, closed-form
evaluations of all eight Gaussian mutual informations under `N(0, P₁)` and `N(0, P₂)`,
`gaussianSecrecyRate` (Theorem 2), exact equality with `regionSecrecyRate`,
wiretap comparison (Eq. (17), Remark 2, including `a = 1`), and Remark 3 regimes.

## Main declarations & source correspondence (`IASC_v10.tex`)

- Section V (Eq. (15), Fig. 5, lines 465–497):
  `gaussianReceiverKernel`, `gaussianEavesdropperKernel`, `symmetricGaussianWTHIKernel`,
  `gaussianReceiverMarginalKernel`, `gaussianEavesdropperMarginalKernel`.
- Closed-form Gaussian MIs: `gaussianRateGain`, `gaussianKernelMutualInfoBits`,
  `gaussian{CondMutualInfo₁,CondMutualInfo₂,JointMutualInfo,MarginalMutualInfo}{Receiver,
  Eavesdropper}_eq`.
- Section V-A Theorem 2 (lines 508–534): `gaussianSecrecyRate`,
  `regionSecrecyRate_gaussian_eq_gaussianSecrecyRate`,
  `gaussianChannelRegionSecrecyRate_eq_gaussianSecrecyRate`.
- Remark 2 (Eq. (17), lines 541–558): `gaussianWiretapCapacity`,
  `gaussianWiretapCapacity_pos_iff`, `gaussianWiretapCapacity_le_gaussianSecrecyRate`,
  `gaussianSecrecyRate_pos_iff`, `exists_pos_gaussianSecrecyRate_of_ne_one`,
  `gaussianSecrecyRate_at_one`.
- Remark 3 (lines 560–564): `veryStrongInterference_gaussian_iff`,
  `strongInterference_gaussian_iff`, `weakInterference_gaussian_iff`,
  `strictWeakInterference_gaussian_iff`.

## Boundary and side-condition notes

- Remark 2 (`IASC_v10.tex:553-556`) states that a positive secrecy rate is achieved whenever
  `a < 1 + P₂` (and for any `a > 0` with large `P₂`), omitting `a ≠ 1` (and `P₁ < P₂` for
  `a > 1`). `gaussianSecrecyRate_at_one` and `gaussianReceiverKernel_at_one` show `R_s = 0` at
  `a = 1` for all `P₁ ≥ 0, P₂` (matching Fig. 7 and Section VI), while
  `exists_pos_gaussianSecrecyRate_of_ne_one` establishes positivity for `a ≥ 0, a ≠ 1`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Papers.arxiv_0804_1382
open InformationTheory MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_0804_1382

/-! ### Symmetric Gaussian WT-HI Markov kernels and rate-gain function -/

section GaussianKernels

/-- Intended-receiver transition kernel `Y₁ | (X₁, X₂) = (x₁, x₂) ~ N(x₁ + √a x₂, 1)`. -/
def gaussianReceiverKernel (a : ℝ) : Kernel (ℝ × ℝ) ℝ where
  toFun z := gaussianReal (z.1 + √a * z.2) 1
  measurable' := measurable_gaussianReal.comp
    ((measurable_fst.add (measurable_const.mul measurable_snd)).prodMk measurable_const)
theorem gaussianReceiverKernel_def (a : ℝ) : gaussianReceiverKernel a =
    { toFun := fun z ↦ gaussianReal (z.1 + √a * z.2) 1
      measurable' := measurable_gaussianReal.comp
        ((measurable_fst.add (measurable_const.mul measurable_snd)).prodMk measurable_const) } :=
  by rfl
@[simp, grind =] theorem gaussianReceiverKernel_apply (a : ℝ) (z : ℝ × ℝ) :
    gaussianReceiverKernel a z = gaussianReal (z.1 + √a * z.2) 1 := by rfl
/-- `gaussianReceiverKernel a` is a Markov kernel. -/
scoped instance instIsMarkovKernelGaussianReceiverKernel (a : ℝ) :
    IsMarkovKernel (gaussianReceiverKernel a) :=
  ⟨fun z ↦ by rw [gaussianReceiverKernel_apply]; infer_instance⟩

/-- Passive-eavesdropper transition kernel `Y₂ | (X₁, X₂) = (x₁, x₂) ~ N(√a x₁ + x₂, 1)`. -/
def gaussianEavesdropperKernel (a : ℝ) : Kernel (ℝ × ℝ) ℝ where
  toFun z := gaussianReal (√a * z.1 + z.2) 1
  measurable' := measurable_gaussianReal.comp
    (((measurable_const.mul measurable_fst).add measurable_snd).prodMk measurable_const)
theorem gaussianEavesdropperKernel_def (a : ℝ) : gaussianEavesdropperKernel a =
    { toFun := fun z ↦ gaussianReal (√a * z.1 + z.2) 1
      measurable' := measurable_gaussianReal.comp
        (((measurable_const.mul measurable_fst).add measurable_snd).prodMk measurable_const) } :=
  by rfl
@[simp, grind =] theorem gaussianEavesdropperKernel_apply (a : ℝ) (z : ℝ × ℝ) :
    gaussianEavesdropperKernel a z = gaussianReal (√a * z.1 + z.2) 1 := by rfl
/-- `gaussianEavesdropperKernel a` is a Markov kernel. -/
scoped instance instIsMarkovKernelGaussianEavesdropperKernel (a : ℝ) :
    IsMarkovKernel (gaussianEavesdropperKernel a) :=
  ⟨fun z ↦ by rw [gaussianEavesdropperKernel_apply]; infer_instance⟩

/-- Joint transition kernel `(Y₁, Y₂) | (X₁, X₂)` of the symmetric Gaussian WT-HI. -/
def symmetricGaussianWTHIKernel (a : ℝ) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  Kernel.prod (gaussianReceiverKernel a) (gaussianEavesdropperKernel a)
theorem symmetricGaussianWTHIKernel_def (a : ℝ) : symmetricGaussianWTHIKernel a =
    Kernel.prod (gaussianReceiverKernel a) (gaussianEavesdropperKernel a) := by rfl
@[simp, grind =] theorem symmetricGaussianWTHIKernel_apply (a : ℝ) (z : ℝ × ℝ) :
    symmetricGaussianWTHIKernel a z =
      (gaussianReal (z.1 + √a * z.2) 1).prod (gaussianReal (√a * z.1 + z.2) 1) := by
  rw [symmetricGaussianWTHIKernel_def, Kernel.prod_apply,
    gaussianReceiverKernel_apply, gaussianEavesdropperKernel_apply]
/-- `symmetricGaussianWTHIKernel a` is a Markov kernel. -/
scoped instance instIsMarkovKernelSymmetricGaussianWTHIKernel (a : ℝ) :
    IsMarkovKernel (symmetricGaussianWTHIKernel a) := by
  rw [symmetricGaussianWTHIKernel_def]; infer_instance
@[simp, grind =] theorem fst_symmetricGaussianWTHIKernel (a : ℝ) :
    Kernel.fst (symmetricGaussianWTHIKernel a) = gaussianReceiverKernel a := by
  rw [symmetricGaussianWTHIKernel_def, Kernel.fst_prod]
@[simp, grind =] theorem snd_symmetricGaussianWTHIKernel (a : ℝ) :
    Kernel.snd (symmetricGaussianWTHIKernel a) = gaussianEavesdropperKernel a := by
  rw [symmetricGaussianWTHIKernel_def, Kernel.snd_prod]

private lemma gaussian_comp_eq_map_conv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (κ : Kernel α ℝ) (f : α → ℝ)
    (hf : Measurable f) (v₀ : ℝ≥0) (hκ : ∀ x, κ x = gaussianReal (f x) v₀) :
    κ ∘ₘ μ = (μ.map f) ∗ gaussianReal 0 v₀ := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs),
    lintegral_map (measurable_measure_prodMk_left (measurable_add hs)) hf]
  refine lintegral_congr fun x ↦ ?_
  have hrow : κ x = (gaussianReal 0 v₀).map (f x + ·) := by
    rw [hκ x, gaussianReal_map_const_add, zero_add]
  rw [hrow, Measure.map_apply (measurable_const_add (f x)) hs]; rfl

private lemma comp_id_prod_const_apply (κ : Kernel (ℝ × ℝ) ℝ)
    (ν₂ : Measure ℝ) [SFinite ν₂] (x₁ : ℝ) :
    (κ ∘ₖ Kernel.prod Kernel.id (Kernel.const ℝ ν₂)) x₁ =
      Kernel.comap κ (x₁, ·) (measurable_const.prodMk measurable_id) ∘ₘ ν₂ := by
  ext s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    lintegral_prod _ (κ.measurable_coe hs).aemeasurable,
    lintegral_dirac' _ ((κ.measurable_coe hs).lintegral_prod_right'),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp_rw [Kernel.comap_apply]

private lemma nnreal_mk_sq_sqrt (a : ℝ) (h : 0 ≤ √a ^ 2) : NNReal.mk (√a ^ 2) h = a.toNNReal := by
  apply NNReal.coe_injective; rw [NNReal.coe_mk, Real.coe_toNNReal']
  rcases le_or_gt 0 a with ha | ha
  · rw [Real.sq_sqrt ha, max_eq_left ha]
  · rw [Real.sqrt_eq_zero_of_nonpos ha.le, sq, mul_zero, max_eq_right ha.le]

/-- Marginal receiver channel `X₁ ↦ Y₁` integrating out `X₂ ~ N(0, P₂.toNNReal)`. -/
def gaussianReceiverMarginalKernel (P₂ a : ℝ) : Kernel ℝ ℝ :=
  gaussianReceiverKernel a ∘ₖ Kernel.prod Kernel.id (Kernel.const ℝ (gaussianReal 0 P₂.toNNReal))
theorem gaussianReceiverMarginalKernel_def (P₂ a : ℝ) :
    gaussianReceiverMarginalKernel P₂ a = gaussianReceiverKernel a ∘ₖ
      Kernel.prod Kernel.id (Kernel.const ℝ (gaussianReal 0 P₂.toNNReal)) := by rfl
@[simp, grind =] theorem gaussianReceiverMarginalKernel_apply (P₂ a x₁ : ℝ) :
    gaussianReceiverMarginalKernel P₂ a x₁ = gaussianReal x₁ (1 + a.toNNReal * P₂.toNNReal) := by
  rw [gaussianReceiverMarginalKernel_def,
    comp_id_prod_const_apply (gaussianReceiverKernel a) (gaussianReal 0 P₂.toNNReal) x₁,
    gaussian_comp_eq_map_conv (gaussianReal 0 P₂.toNNReal) _ (fun x₂ ↦ x₁ + √a * x₂)
      (measurable_const.add (measurable_const.mul measurable_id)) 1
      (fun x₂ ↦ by rw [Kernel.comap_apply, gaussianReceiverKernel_apply]),
    TauCeti.Probability.gaussianReal_map_const_add_const_mul,
    mul_zero, add_zero, gaussianReal_conv_gaussianReal, add_zero, nnreal_mk_sq_sqrt, add_comm 1]
/-- `gaussianReceiverMarginalKernel P₂ a` is a Markov kernel. -/
scoped instance instIsMarkovKernelGaussianReceiverMarginalKernel (P₂ a : ℝ) :
    IsMarkovKernel (gaussianReceiverMarginalKernel P₂ a) := by
  rw [gaussianReceiverMarginalKernel_def]; infer_instance

/-- Marginal eavesdropper channel `X₁ ↦ Y₂` integrating out `X₂ ~ N(0, P₂.toNNReal)`. -/
def gaussianEavesdropperMarginalKernel (P₂ a : ℝ) : Kernel ℝ ℝ :=
  gaussianEavesdropperKernel a ∘ₖ
    Kernel.prod Kernel.id (Kernel.const ℝ (gaussianReal 0 P₂.toNNReal))
theorem gaussianEavesdropperMarginalKernel_def (P₂ a : ℝ) :
    gaussianEavesdropperMarginalKernel P₂ a = gaussianEavesdropperKernel a ∘ₖ
      Kernel.prod Kernel.id (Kernel.const ℝ (gaussianReal 0 P₂.toNNReal)) := by rfl
@[simp, grind =] theorem gaussianEavesdropperMarginalKernel_apply (P₂ a x₁ : ℝ) :
    gaussianEavesdropperMarginalKernel P₂ a x₁ = gaussianReal (√a * x₁) (1 + P₂.toNNReal) := by
  rw [gaussianEavesdropperMarginalKernel_def,
    comp_id_prod_const_apply (gaussianEavesdropperKernel a) (gaussianReal 0 P₂.toNNReal) x₁,
    gaussian_comp_eq_map_conv (gaussianReal 0 P₂.toNNReal) _ (fun x₂ ↦ √a * x₁ + 1 * x₂)
      (measurable_const.add (measurable_const.mul measurable_id)) 1
      (fun x₂ ↦ by rw [Kernel.comap_apply, gaussianEavesdropperKernel_apply, one_mul]),
    TauCeti.Probability.gaussianReal_map_const_add_const_mul,
    mul_zero, add_zero, gaussianReal_conv_gaussianReal, add_zero]
  congr 1; apply NNReal.coe_injective; simp [add_comm]
/-- `gaussianEavesdropperMarginalKernel P₂ a` is a Markov kernel. -/
scoped instance instIsMarkovKernelGaussianEavesdropperMarginalKernel (P₂ a : ℝ) :
    IsMarkovKernel (gaussianEavesdropperMarginalKernel P₂ a) := by
  rw [gaussianEavesdropperMarginalKernel_def]; infer_instance

/-- Gaussian AWGN rate-gain function `g(x) = (1 / 2) * log₂(1 + x)` in bits per channel use. -/
def gaussianRateGain (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.logb 2 (1 + x)
theorem gaussianRateGain_def (x : ℝ) :
    gaussianRateGain x = (1 / 2 : ℝ) * Real.logb 2 (1 + x) := by rfl
/-- Representation of `gaussianRateGain x` via natural logarithms. -/
theorem gaussianRateGain_eq_div_log_two (x : ℝ) :
    gaussianRateGain x = (2⁻¹ * Real.log (1 + x)) / Real.log 2 := by
  rw [gaussianRateGain_def, Real.logb, one_div]; ring
@[simp, grind =] theorem gaussianRateGain_zero : gaussianRateGain 0 = 0 := by
  simp [gaussianRateGain_def]
/-- `gaussianRateGain x` is nonnegative for `0 ≤ x`. -/
theorem gaussianRateGain_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gaussianRateGain x :=
  gaussianRateGain_def x ▸ mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by linarith))
/-- `gaussianRateGain x` is strictly positive for `0 < x`. -/
theorem gaussianRateGain_pos {x : ℝ} (hx : 0 < x) : 0 < gaussianRateGain x :=
  gaussianRateGain_def x ▸ mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by linarith))
/-- `gaussianRateGain` is strictly increasing on `(-1, ∞)`. -/
theorem gaussianRateGain_strictMonoOn : StrictMonoOn gaussianRateGain (Set.Ioi (-1 : ℝ)) := by
  intro x hx y _ hxy; rw [gaussianRateGain_def, gaussianRateGain_def]
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb (by norm_num) (by linarith [Set.mem_Ioi.mp hx]) (by linarith))
    (by norm_num)
theorem gaussianRateGain_le_iff {x y : ℝ} (hx : -1 < x) (hy : -1 < y) :
    gaussianRateGain x ≤ gaussianRateGain y ↔ x ≤ y :=
  gaussianRateGain_strictMonoOn.le_iff_le hx hy
theorem gaussianRateGain_lt_iff {x y : ℝ} (hx : -1 < x) (hy : -1 < y) :
    gaussianRateGain x < gaussianRateGain y ↔ x < y :=
  gaussianRateGain_strictMonoOn.lt_iff_lt hx hy
/-- Difference identity `g(x) - g(y) = (1 / 2) * log₂((1 + x) / (1 + y))` on `(-1, ∞)`. -/
theorem gaussianRateGain_sub_eq {x y : ℝ} (hx : -1 < x) (hy : -1 < y) :
    gaussianRateGain x - gaussianRateGain y = (1 / 2 : ℝ) * Real.logb 2 ((1 + x) / (1 + y)) := by
  rw [gaussianRateGain_def, gaussianRateGain_def, ← mul_sub,
    ← Real.logb_div (by linarith) (by linarith)]
/-- Additive ratio identity `g(x / (1 + y)) + g(y) = g(x + y)` for `-1 < y`, `-1 < x + y`. -/
theorem gaussianRateGain_div_add_gaussianRateGain {x y : ℝ} (hy : -1 < y) (hx : -1 < x + y) :
    gaussianRateGain (x / (1 + y)) + gaussianRateGain y = gaussianRateGain (x + y) := by
  have hy1 : 0 < 1 + y := by linarith
  have hxy : 0 < 1 + x / (1 + y) := by
    calc 0 < (1 + x + y) / (1 + y) := div_pos (by linarith) hy1
      _ = 1 + x / (1 + y) := by field_simp [hy1.ne']; ring
  rw [gaussianRateGain_def, gaussianRateGain_def, gaussianRateGain_def, ← mul_add,
    ← Real.logb_mul hxy.ne' hy1.ne']
  congr 2; field_simp [hy1.ne']; ring

private lemma gain_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gaussianRateGain x ≤ gaussianRateGain y :=
  (gaussianRateGain_le_iff (by linarith) (by linarith)).mpr hxy
private lemma gain_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    gaussianRateGain x < gaussianRateGain y :=
  (gaussianRateGain_lt_iff (by linarith) (by linarith)).mpr hxy

end GaussianKernels

/-! ### Closed-form Gaussian mutual informations under Gaussian codebooks -/

section GaussianMutualInformations

/-- Base-`2` mutual information `(I(μ ⊗ₘ κ)).toReal / log 2` in bits. -/
def gaussianKernelMutualInfoBits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) : ℝ := (mutualInfo (μ ⊗ₘ κ)).toReal / Real.log 2
theorem gaussianKernelMutualInfoBits_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) :
    gaussianKernelMutualInfoBits μ κ = (mutualInfo (μ ⊗ₘ κ)).toReal / Real.log 2 := by rfl
/-- `gaussianKernelMutualInfoBits μ κ` is nonnegative. -/
theorem gaussianKernelMutualInfoBits_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) : 0 ≤ gaussianKernelMutualInfoBits μ κ :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le

private lemma gaussianReal_prod_map_linear (v₁ v₂ : ℝ≥0) (c₁ c₂ : ℝ) :
    ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map (fun p : ℝ × ℝ ↦ c₁ * p.1 + c₂ * p.2) =
      gaussianReal 0 ((c₁ ^ 2).toNNReal * v₁ + (c₂ ^ 2).toNNReal * v₂) := by
  have hmap : ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).map
      (fun p : ℝ × ℝ ↦ c₁ * p.1 + c₂ * p.2) = ((gaussianReal 0 v₁).map (fun x ↦ c₁ * x)) ∗
        ((gaussianReal 0 v₂).map (fun y ↦ c₂ * y)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap, gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero,
    gaussianReal_conv_gaussianReal, zero_add]
  congr 1; apply NNReal.coe_injective; simp [Real.coe_toNNReal _ (sq_nonneg _)]

private lemma mutualInfo_gaussian_kernel {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountableOrCountablyGenerated α ℝ]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α ℝ) [IsMarkovKernel κ]
    (f : α → ℝ) (hf : Measurable f) (m : ℝ) (w v₀ : ℝ≥0) (hv₀ : v₀ ≠ 0)
    (hκ : ∀ x, κ x = gaussianReal (f x) v₀) (hmap : μ.map f = gaussianReal m w) :
    mutualInfo (μ ⊗ₘ κ) = ENNReal.ofReal (2⁻¹ * Real.log (1 + (w : ℝ) / (v₀ : ℝ))) := by
  have hcomp : κ ∘ₘ μ = gaussianReal m (w + v₀) := by
    rw [gaussian_comp_eq_map_conv μ κ f hf v₀ hκ, hmap, gaussianReal_conv_gaussianReal, add_zero]
  have hvw : w + v₀ ≠ 0 := add_ne_zero.mpr (Or.inr hv₀)
  have hv₀_pos : (0 : ℝ) < (v₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀)
  have hvw_pos : (0 : ℝ) < (w : ℝ) + (v₀ : ℝ) := by positivity
  have hmi : mutualInfo (μ ⊗ₘ κ) = ∫⁻ x, klDiv (κ x) (gaussianReal m (w + v₀)) ∂μ := by
    rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd, hcomp,
      ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    simp_rw [Kernel.const_apply]
  let g : ℝ → ℝ := fun y ↦
    2⁻¹ * (Real.log (((w : ℝ) + v₀) / v₀) + ((v₀ : ℝ) + (y - m) ^ 2) / ((w : ℝ) + v₀) - 1)
  have hg_kl : ∀ x, klDiv (κ x) (gaussianReal m (w + v₀)) = ENNReal.ofReal (g (f x)) := fun x ↦ by
    rw [hκ x, klDiv_gaussianReal (f x) m hv₀ hvw]; simp only [g, NNReal.coe_add]
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    have hkl : (klDiv (gaussianReal y v₀) (gaussianReal m (w + v₀))).toReal = g y := by
      rw [toReal_klDiv_gaussianReal y m hv₀ hvw]; simp only [g, NNReal.coe_add]
    exact hkl ▸ ENNReal.toReal_nonneg
  have hsub_int : Integrable (fun y : ℝ ↦ (y - m) ^ 2) (gaussianReal m w) :=
    integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) m
  have hlin_int : Integrable (fun y : ℝ ↦ ((v₀ : ℝ) + (y - m) ^ 2) / ((w : ℝ) + v₀))
      (gaussianReal m w) := ((integrable_const _).add hsub_int).div_const _
  have hsum_int : Integrable (fun y : ℝ ↦ Real.log (((w : ℝ) + v₀) / v₀) +
      ((v₀ : ℝ) + (y - m) ^ 2) / ((w : ℝ) + v₀)) (gaussianReal m w) :=
    (integrable_const _).add hlin_int
  have hg_int : Integrable g (gaussianReal m w) := (hsum_int.sub (integrable_const _)).const_mul _
  have hg_aem : AEStronglyMeasurable g (μ.map f) := hmap.symm ▸ hg_int.aestronglyMeasurable
  have hgf_int : Integrable (fun x ↦ g (f x)) μ :=
    (integrable_map_measure hg_aem hf.aemeasurable).mp (hmap.symm ▸ hg_int)
  have hsq_int : ∫ y, (y - m) ^ 2 ∂(gaussianReal m w) = w := by
    rw [integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) m,
      variance_id_gaussianReal, integral_id_gaussianReal, sub_self, sq, mul_zero, add_zero]
  have hg_integral : ∫ x, g (f x) ∂μ = 2⁻¹ * Real.log (1 + (w : ℝ) / (v₀ : ℝ)) := by
    rw [← integral_map hf.aemeasurable hg_aem, hmap]; dsimp only [g]
    rw [integral_const_mul, integral_sub hsum_int (integrable_const _),
      integral_add (integrable_const _) hlin_int, integral_div,
      integral_add (integrable_const _) hsub_int, integral_const, integral_const, integral_const,
      probReal_univ, hsq_int]
    simp only [one_smul]
    rw [add_comm (v₀ : ℝ) (w : ℝ), div_self hvw_pos.ne', add_div, div_self hv₀_pos.ne',
      add_comm ((w : ℝ) / v₀)]
    ring
  rw [hmi]; simp_rw [hg_kl]
  rw [← ofReal_integral_eq_lintegral_ofReal hgf_int (ae_of_all _ fun x ↦ hg_nn (f x)),
    hg_integral]

private lemma mutualInfo_affine_unitNoise {P : ℝ} (hP : 0 ≤ P) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (b c : ℝ) (hκ : ∀ x, κ x = gaussianReal (b + c * x) 1) :
    mutualInfo (gaussianReal 0 P.toNNReal ⊗ₘ κ) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + c ^ 2 * P)) := by
  have h := mutualInfo_gaussian_kernel (gaussianReal 0 P.toNNReal) κ (fun x ↦ b + c * x)
    (measurable_const.add (measurable_const.mul measurable_id)) b ((c ^ 2).toNNReal * P.toNNReal)
    1 one_ne_zero hκ (by
      rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
      congr 1; apply NNReal.coe_injective; simp [Real.coe_toNNReal _ (sq_nonneg _)])
  simpa [Real.coe_toNNReal _ (sq_nonneg c), Real.coe_toNNReal _ hP] using h

private lemma mutualInfo_prod_unitNoise {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (κ : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel κ] (c₁ c₂ : ℝ)
    (hκ : ∀ z, κ z = gaussianReal (c₁ * z.1 + c₂ * z.2) 1) :
    mutualInfo (((gaussianReal 0 P₁.toNNReal).prod (gaussianReal 0 P₂.toNNReal)) ⊗ₘ κ) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (c₁ ^ 2 * P₁ + c₂ ^ 2 * P₂))) := by
  have h := mutualInfo_gaussian_kernel
    ((gaussianReal 0 P₁.toNNReal).prod (gaussianReal 0 P₂.toNNReal)) κ
    (fun z : ℝ × ℝ ↦ c₁ * z.1 + c₂ * z.2)
    ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
    0 ((c₁ ^ 2).toNNReal * P₁.toNNReal + (c₂ ^ 2).toNNReal * P₂.toNNReal) 1 one_ne_zero hκ
    (gaussianReal_prod_map_linear P₁.toNNReal P₂.toNNReal c₁ c₂)
  simpa [Real.coe_toNNReal _ (sq_nonneg c₁), Real.coe_toNNReal _ (sq_nonneg c₂),
    Real.coe_toNNReal _ hP₁, Real.coe_toNNReal _ hP₂] using h

private lemma bits_of_nats {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {κ : Kernel α β} {s : ℝ} (hs : 0 ≤ s)
    (h : mutualInfo (μ ⊗ₘ κ) = ENNReal.ofReal (2⁻¹ * Real.log (1 + s))) :
    gaussianKernelMutualInfoBits μ κ = gaussianRateGain s := by
  rw [gaussianKernelMutualInfoBits_def, h,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))),
    gaussianRateGain_eq_div_log_two]

private lemma condMI_const_bits (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) (κ : ℝ → Kernel ℝ ℝ)
    (h : ∀ x, mutualInfo (μ ⊗ₘ κ x) = ENNReal.ofReal (2⁻¹ * Real.log (1 + s))) :
    (∫ x, gaussianKernelMutualInfoBits μ (κ x) ∂ν) = gaussianRateGain s := by
  simp_rw [fun x ↦ bits_of_nats hs (h x), integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Gaussian receiver conditional mutual information `I(X₁; Y₁ | X₂)` in bits. -/
def gaussianCondMutualInfo₁Receiver (P₁ P₂ a : ℝ) : ℝ :=
  ∫ x₂, gaussianKernelMutualInfoBits (gaussianReal 0 P₁.toNNReal)
    (Kernel.comap (gaussianReceiverKernel a) (·, x₂) (measurable_id.prodMk measurable_const))
    ∂(gaussianReal 0 P₂.toNNReal)
theorem gaussianCondMutualInfo₁Receiver_def (P₁ P₂ a : ℝ) :
    gaussianCondMutualInfo₁Receiver P₁ P₂ a = ∫ x₂, gaussianKernelMutualInfoBits
      (gaussianReal 0 P₁.toNNReal) (Kernel.comap (gaussianReceiverKernel a) (·, x₂)
        (measurable_id.prodMk measurable_const)) ∂(gaussianReal 0 P₂.toNNReal) := by rfl

/-- Gaussian receiver conditional mutual information `I(X₂; Y₁ | X₁)` in bits. -/
def gaussianCondMutualInfo₂Receiver (P₁ P₂ a : ℝ) : ℝ :=
  ∫ x₁, gaussianKernelMutualInfoBits (gaussianReal 0 P₂.toNNReal)
    (Kernel.comap (gaussianReceiverKernel a) (x₁, ·) (measurable_const.prodMk measurable_id))
    ∂(gaussianReal 0 P₁.toNNReal)
theorem gaussianCondMutualInfo₂Receiver_def (P₁ P₂ a : ℝ) :
    gaussianCondMutualInfo₂Receiver P₁ P₂ a = ∫ x₁, gaussianKernelMutualInfoBits
      (gaussianReal 0 P₂.toNNReal) (Kernel.comap (gaussianReceiverKernel a) (x₁, ·)
        (measurable_const.prodMk measurable_id)) ∂(gaussianReal 0 P₁.toNNReal) := by rfl

/-- Gaussian receiver joint mutual information `I(X₁, X₂; Y₁)` in bits. -/
def gaussianJointMutualInfoReceiver (P₁ P₂ a : ℝ) : ℝ :=
  gaussianKernelMutualInfoBits
    ((gaussianReal 0 P₁.toNNReal).prod (gaussianReal 0 P₂.toNNReal)) (gaussianReceiverKernel a)
theorem gaussianJointMutualInfoReceiver_def (P₁ P₂ a : ℝ) :
    gaussianJointMutualInfoReceiver P₁ P₂ a = gaussianKernelMutualInfoBits
      ((gaussianReal 0 P₁.toNNReal).prod (gaussianReal 0 P₂.toNNReal))
      (gaussianReceiverKernel a) := by rfl

/-- Gaussian receiver marginal mutual information `I(X₁; Y₁)` in bits. -/
def gaussianMarginalMutualInfoReceiver (P₁ P₂ a : ℝ) : ℝ :=
  gaussianKernelMutualInfoBits (gaussianReal 0 P₁.toNNReal) (gaussianReceiverMarginalKernel P₂ a)
theorem gaussianMarginalMutualInfoReceiver_def (P₁ P₂ a : ℝ) :
    gaussianMarginalMutualInfoReceiver P₁ P₂ a = gaussianKernelMutualInfoBits
      (gaussianReal 0 P₁.toNNReal) (gaussianReceiverMarginalKernel P₂ a) := by rfl

/-- Gaussian eavesdropper conditional mutual information `I(X₁; Y₂ | X₂)` in bits. -/
def gaussianCondMutualInfo₁Eavesdropper (P₁ P₂ a : ℝ) : ℝ :=
  ∫ x₂, gaussianKernelMutualInfoBits (gaussianReal 0 P₁.toNNReal)
    (Kernel.comap (gaussianEavesdropperKernel a) (·, x₂) (measurable_id.prodMk measurable_const))
    ∂(gaussianReal 0 P₂.toNNReal)
theorem gaussianCondMutualInfo₁Eavesdropper_def (P₁ P₂ a : ℝ) :
    gaussianCondMutualInfo₁Eavesdropper P₁ P₂ a = ∫ x₂, gaussianKernelMutualInfoBits
      (gaussianReal 0 P₁.toNNReal) (Kernel.comap (gaussianEavesdropperKernel a) (·, x₂)
        (measurable_id.prodMk measurable_const)) ∂(gaussianReal 0 P₂.toNNReal) := by rfl

/-- Gaussian eavesdropper conditional mutual information `I(X₂; Y₂ | X₁)` in bits. -/
def gaussianCondMutualInfo₂Eavesdropper (P₁ P₂ a : ℝ) : ℝ :=
  ∫ x₁, gaussianKernelMutualInfoBits (gaussianReal 0 P₂.toNNReal)
    (Kernel.comap (gaussianEavesdropperKernel a) (x₁, ·) (measurable_const.prodMk measurable_id))
    ∂(gaussianReal 0 P₁.toNNReal)
theorem gaussianCondMutualInfo₂Eavesdropper_def (P₁ P₂ a : ℝ) :
    gaussianCondMutualInfo₂Eavesdropper P₁ P₂ a = ∫ x₁, gaussianKernelMutualInfoBits
      (gaussianReal 0 P₂.toNNReal) (Kernel.comap (gaussianEavesdropperKernel a) (x₁, ·)
        (measurable_const.prodMk measurable_id)) ∂(gaussianReal 0 P₁.toNNReal) := by rfl

/-- Gaussian eavesdropper joint mutual information `I(X₁, X₂; Y₂)` in bits. -/
def gaussianJointMutualInfoEavesdropper (P₁ P₂ a : ℝ) : ℝ :=
  gaussianKernelMutualInfoBits
    ((gaussianReal 0 P₁.toNNReal).prod (gaussianReal 0 P₂.toNNReal))
    (gaussianEavesdropperKernel a)
theorem gaussianJointMutualInfoEavesdropper_def (P₁ P₂ a : ℝ) :
    gaussianJointMutualInfoEavesdropper P₁ P₂ a = gaussianKernelMutualInfoBits
      ((gaussianReal 0 P₁.toNNReal).prod (gaussianReal 0 P₂.toNNReal))
      (gaussianEavesdropperKernel a) := by rfl

/-- Gaussian eavesdropper marginal mutual information `I(X₁; Y₂)` in bits. -/
def gaussianMarginalMutualInfoEavesdropper (P₁ P₂ a : ℝ) : ℝ :=
  gaussianKernelMutualInfoBits (gaussianReal 0 P₁.toNNReal)
    (gaussianEavesdropperMarginalKernel P₂ a)
theorem gaussianMarginalMutualInfoEavesdropper_def (P₁ P₂ a : ℝ) :
    gaussianMarginalMutualInfoEavesdropper P₁ P₂ a = gaussianKernelMutualInfoBits
      (gaussianReal 0 P₁.toNNReal) (gaussianEavesdropperMarginalKernel P₂ a) := by rfl

/-- Closed-form receiver conditional mutual information `I(X₁; Y₁ | X₂) = g(P₁)`. -/
theorem gaussianCondMutualInfo₁Receiver_eq {P₁ : ℝ} (hP₁ : 0 ≤ P₁) (P₂ a : ℝ) :
    gaussianCondMutualInfo₁Receiver P₁ P₂ a = gaussianRateGain P₁ :=
  gaussianCondMutualInfo₁Receiver_def P₁ P₂ a ▸ condMI_const_bits _ _ hP₁ _ fun x₂ ↦ by
    simpa using mutualInfo_affine_unitNoise hP₁ _ (√a * x₂) 1
      (fun x₁ ↦ by rw [Kernel.comap_apply, gaussianReceiverKernel_apply, one_mul, add_comm])

/-- Closed-form receiver conditional mutual information `I(X₂; Y₁ | X₁) = g(a P₂)`. -/
theorem gaussianCondMutualInfo₂Receiver_eq (P₁ : ℝ) {P₂ a : ℝ} (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    gaussianCondMutualInfo₂Receiver P₁ P₂ a = gaussianRateGain (a * P₂) :=
  gaussianCondMutualInfo₂Receiver_def P₁ P₂ a ▸
    condMI_const_bits _ _ (mul_nonneg ha hP₂) _ fun x₁ ↦ by
      simpa [Real.sq_sqrt ha] using mutualInfo_affine_unitNoise hP₂ _ x₁ (√a)
        (fun x₂ ↦ by rw [Kernel.comap_apply, gaussianReceiverKernel_apply])

/-- Closed-form receiver joint mutual information `I(X₁, X₂; Y₁) = 2⁻¹ log(1 + P₁ + a P₂)`. -/
theorem mutualInfo_gaussianReceiverKernel {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    mutualInfo (((gaussianReal 0 P₁.toNNReal).prod (gaussianReal 0 P₂.toNNReal)) ⊗ₘ
        gaussianReceiverKernel a) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (P₁ + a * P₂))) := by
  simpa [Real.sq_sqrt ha] using mutualInfo_prod_unitNoise hP₁ hP₂ (gaussianReceiverKernel a)
    1 (√a) (fun z ↦ by rw [gaussianReceiverKernel_apply, one_mul])

/-- Closed-form receiver joint mutual information `I(X₁, X₂; Y₁) = g(P₁ + a P₂)`. -/
theorem gaussianJointMutualInfoReceiver_eq {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    gaussianJointMutualInfoReceiver P₁ P₂ a = gaussianRateGain (P₁ + a * P₂) :=
  gaussianJointMutualInfoReceiver_def P₁ P₂ a ▸ bits_of_nats
    (add_nonneg hP₁ (mul_nonneg ha hP₂)) (mutualInfo_gaussianReceiverKernel hP₁ hP₂ ha)

/-- Closed-form receiver marginal mutual information `I(X₁; Y₁)` in nats. -/
theorem mutualInfo_gaussianReceiverMarginalKernel {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    mutualInfo (gaussianReal 0 P₁.toNNReal ⊗ₘ gaussianReceiverMarginalKernel P₂ a) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + P₁ / (1 + a * P₂))) := by
  have h := mutualInfo_gaussian_kernel (gaussianReal 0 P₁.toNNReal)
    (gaussianReceiverMarginalKernel P₂ a) id measurable_id 0 P₁.toNNReal
    (1 + a.toNNReal * P₂.toNNReal) (by positivity)
    (fun x₁ ↦ by rw [gaussianReceiverMarginalKernel_apply, id_eq]) (by rw [Measure.map_id])
  simpa [Real.coe_toNNReal _ hP₁, Real.coe_toNNReal _ hP₂, Real.coe_toNNReal _ ha] using h

/-- Closed-form receiver marginal mutual information `I(X₁; Y₁) = g(P₁ / (1 + a P₂))`. -/
theorem gaussianMarginalMutualInfoReceiver_eq {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    gaussianMarginalMutualInfoReceiver P₁ P₂ a = gaussianRateGain (P₁ / (1 + a * P₂)) :=
  gaussianMarginalMutualInfoReceiver_def P₁ P₂ a ▸
    bits_of_nats (div_nonneg hP₁ (by linarith [mul_nonneg ha hP₂]))
      (mutualInfo_gaussianReceiverMarginalKernel hP₁ hP₂ ha)

/-- Closed-form eavesdropper conditional mutual information `I(X₁; Y₂ | X₂) = g(a P₁)`. -/
theorem gaussianCondMutualInfo₁Eavesdropper_eq {P₁ : ℝ} (hP₁ : 0 ≤ P₁) (P₂ : ℝ) {a : ℝ}
    (ha : 0 ≤ a) : gaussianCondMutualInfo₁Eavesdropper P₁ P₂ a = gaussianRateGain (a * P₁) :=
  gaussianCondMutualInfo₁Eavesdropper_def P₁ P₂ a ▸
    condMI_const_bits _ _ (mul_nonneg ha hP₁) _ fun x₂ ↦ by
      simpa [Real.sq_sqrt ha] using mutualInfo_affine_unitNoise hP₁ _ x₂ (√a)
        (fun x₁ ↦ by rw [Kernel.comap_apply, gaussianEavesdropperKernel_apply, add_comm])

/-- Closed-form eavesdropper conditional mutual information `I(X₂; Y₂ | X₁) = g(P₂)`. -/
theorem gaussianCondMutualInfo₂Eavesdropper_eq (P₁ : ℝ) {P₂ : ℝ} (hP₂ : 0 ≤ P₂) (a : ℝ) :
    gaussianCondMutualInfo₂Eavesdropper P₁ P₂ a = gaussianRateGain P₂ :=
  gaussianCondMutualInfo₂Eavesdropper_def P₁ P₂ a ▸ condMI_const_bits _ _ hP₂ _ fun x₁ ↦ by
    simpa using mutualInfo_affine_unitNoise hP₂ _ (√a * x₁) 1
      (fun x₂ ↦ by rw [Kernel.comap_apply, gaussianEavesdropperKernel_apply, one_mul])

/-- Closed-form eavesdropper joint mutual information `I(X₁, X₂; Y₂)` in nats. -/
theorem mutualInfo_gaussianEavesdropperKernel {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    mutualInfo (((gaussianReal 0 P₁.toNNReal).prod (gaussianReal 0 P₂.toNNReal)) ⊗ₘ
        gaussianEavesdropperKernel a) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (a * P₁ + P₂))) := by
  simpa [Real.sq_sqrt ha] using mutualInfo_prod_unitNoise hP₁ hP₂ (gaussianEavesdropperKernel a)
    (√a) 1 (fun z ↦ by rw [gaussianEavesdropperKernel_apply, one_mul])

/-- Closed-form eavesdropper joint mutual information `I(X₁, X₂; Y₂) = g(a P₁ + P₂)`. -/
theorem gaussianJointMutualInfoEavesdropper_eq {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    gaussianJointMutualInfoEavesdropper P₁ P₂ a = gaussianRateGain (a * P₁ + P₂) :=
  gaussianJointMutualInfoEavesdropper_def P₁ P₂ a ▸ bits_of_nats
    (add_nonneg (mul_nonneg ha hP₁) hP₂) (mutualInfo_gaussianEavesdropperKernel hP₁ hP₂ ha)

/-- Closed-form eavesdropper marginal mutual information `I(X₁; Y₂)` in nats. -/
theorem mutualInfo_gaussianEavesdropperMarginalKernel {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    mutualInfo (gaussianReal 0 P₁.toNNReal ⊗ₘ gaussianEavesdropperMarginalKernel P₂ a) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + a * P₁ / (1 + P₂))) := by
  have h := mutualInfo_gaussian_kernel (gaussianReal 0 P₁.toNNReal)
    (gaussianEavesdropperMarginalKernel P₂ a) (fun x₁ ↦ √a * x₁)
    (measurable_const.mul measurable_id) 0 (a.toNNReal * P₁.toNNReal) (1 + P₂.toNNReal)
    (by positivity) (fun x₁ ↦ gaussianEavesdropperMarginalKernel_apply P₂ a x₁)
    (by rw [gaussianReal_map_const_mul, mul_zero, nnreal_mk_sq_sqrt])
  simpa [Real.coe_toNNReal _ hP₁, Real.coe_toNNReal _ hP₂, Real.coe_toNNReal _ ha] using h

/-- Closed-form eavesdropper marginal mutual information `I(X₁; Y₂) = g(a P₁ / (1 + P₂))`. -/
theorem gaussianMarginalMutualInfoEavesdropper_eq {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    gaussianMarginalMutualInfoEavesdropper P₁ P₂ a = gaussianRateGain (a * P₁ / (1 + P₂)) :=
  gaussianMarginalMutualInfoEavesdropper_def P₁ P₂ a ▸
    bits_of_nats (div_nonneg (mul_nonneg ha hP₁) (by linarith))
      (mutualInfo_gaussianEavesdropperMarginalKernel hP₁ hP₂ ha)

end GaussianMutualInformations

/-! ### Closed-form Gaussian secrecy rate and region equivalence -/

section GaussianSecrecyRate

/-- Piecewise Gaussian secrecy rate `R_s(P₁, P₂)` (Theorem 2, cases (i)–(iii)).
-/
def gaussianSecrecyRate (P₁ P₂ a : ℝ) : ℝ :=
  if 1 + P₂ ≤ a then 0
  else if 1 ≤ a then
    if P₁ < P₂ then
      if 1 + P₁ < a then gaussianRateGain P₁ - gaussianRateGain (a * P₁ / (1 + P₂))
      else gaussianRateGain (P₁ + a * P₂) - gaussianRateGain (a * P₁ + P₂)
    else 0
  else if P₂ < P₁ then
    gaussianRateGain (P₁ / (1 + a * P₂)) - gaussianRateGain (a * P₁ / (1 + P₂))
  else gaussianRateGain P₁ - gaussianRateGain (a * P₁)

theorem gaussianSecrecyRate_def (P₁ P₂ a : ℝ) : gaussianSecrecyRate P₁ P₂ a =
    if 1 + P₂ ≤ a then 0
    else if 1 ≤ a then
      if P₁ < P₂ then
        if 1 + P₁ < a then gaussianRateGain P₁ - gaussianRateGain (a * P₁ / (1 + P₂))
        else gaussianRateGain (P₁ + a * P₂) - gaussianRateGain (a * P₁ + P₂)
      else 0
    else if P₂ < P₁ then
      gaussianRateGain (P₁ / (1 + a * P₂)) - gaussianRateGain (a * P₁ / (1 + P₂))
    else gaussianRateGain P₁ - gaussianRateGain (a * P₁) := by rfl

/-- Under very strong interference `1 + P₂ ≤ a`, `gaussianSecrecyRate P₁ P₂ a = 0`. -/
theorem gaussianSecrecyRate_of_veryStrong {P₁ P₂ a : ℝ} (h : 1 + P₂ ≤ a) :
    gaussianSecrecyRate P₁ P₂ a = 0 := by
  rw [gaussianSecrecyRate_def, ite_eq_left_iff.mpr fun nh ↦ absurd h nh]

/-- Under strong interference `1 ≤ a` with `P₂ ≤ P₁`, `gaussianSecrecyRate P₁ P₂ a = 0`. -/
theorem gaussianSecrecyRate_eq_zero_of_le {P₁ P₂ a : ℝ} (ha : 1 ≤ a) (hle : P₂ ≤ P₁) :
    gaussianSecrecyRate P₁ P₂ a = 0 := by
  rw [gaussianSecrecyRate_def]; split_ifs <;> first | rfl | exfalso; linarith

private lemma gaussianSecrecyRate_of_strong_lt_gt {P₁ P₂ a : ℝ} (hvs : a < 1 + P₂)
    (ha1 : 1 ≤ a) (h12 : P₁ < P₂) (h1a : 1 + P₁ < a) :
    gaussianSecrecyRate P₁ P₂ a = gaussianRateGain P₁ - gaussianRateGain (a * P₁ / (1 + P₂)) := by
  rw [gaussianSecrecyRate_def]; split_ifs <;> first | rfl | exfalso; linarith
private lemma gaussianSecrecyRate_of_strong_lt_le {P₁ P₂ a : ℝ} (hvs : a < 1 + P₂)
    (ha1 : 1 ≤ a) (h12 : P₁ < P₂) (h1a : a ≤ 1 + P₁) : gaussianSecrecyRate P₁ P₂ a =
      gaussianRateGain (P₁ + a * P₂) - gaussianRateGain (a * P₁ + P₂) := by
  rw [gaussianSecrecyRate_def]; split_ifs <;> first | rfl | exfalso; linarith
private lemma gaussianSecrecyRate_of_weak_gt {P₁ P₂ a : ℝ} (hP₂ : 0 ≤ P₂) (ha1 : a < 1)
    (h21 : P₂ < P₁) : gaussianSecrecyRate P₁ P₂ a =
      gaussianRateGain (P₁ / (1 + a * P₂)) - gaussianRateGain (a * P₁ / (1 + P₂)) := by
  rw [gaussianSecrecyRate_def]; split_ifs <;> first | rfl | exfalso; linarith
private lemma gaussianSecrecyRate_of_weak_le {P₁ P₂ a : ℝ} (hP₂ : 0 ≤ P₂) (ha1 : a < 1)
    (h12 : P₁ ≤ P₂) :
    gaussianSecrecyRate P₁ P₂ a = gaussianRateGain P₁ - gaussianRateGain (a * P₁) := by
  rw [gaussianSecrecyRate_def]; split_ifs <;> first | rfl | exfalso; linarith

private lemma weak_ratio_ineq {P₁ P₂ a : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a)
    (ha1 : a < 1) : a * P₁ / (1 + P₂) ≤ P₁ / (1 + a * P₂) := by
  rw [div_le_div_iff₀ (by linarith : 0 < 1 + P₂) (by positivity)]
  nlinarith [mul_le_of_le_one_left (by positivity : 0 ≤ 1 + a * P₂) ha1.le,
    mul_le_of_le_one_left hP₂ ha1.le]

/-- Nonnegativity of `gaussianSecrecyRate P₁ P₂ a` for `0 ≤ P₁, 0 ≤ P₂, 0 ≤ a`. -/
theorem gaussianSecrecyRate_nonneg {P₁ P₂ a : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    0 ≤ gaussianSecrecyRate P₁ P₂ a := by
  by_cases hvs : 1 + P₂ ≤ a
  · rw [gaussianSecrecyRate_of_veryStrong hvs]
  by_cases ha1 : 1 ≤ a
  · by_cases h12 : P₁ < P₂
    · by_cases h1a : 1 + P₁ < a
      · rw [gaussianSecrecyRate_of_strong_lt_gt (not_le.mp hvs) ha1 h12 h1a]
        linarith [gain_le (by positivity) ((div_le_iff₀ (by linarith : 0 < 1 + P₂)).mpr
          (by nlinarith) : a * P₁ / (1 + P₂) ≤ P₁)]
      · rw [gaussianSecrecyRate_of_strong_lt_le (not_le.mp hvs) ha1 h12 (not_lt.mp h1a)]
        linarith [gain_le (by positivity) (by nlinarith : a * P₁ + P₂ ≤ P₁ + a * P₂)]
    · rw [gaussianSecrecyRate_eq_zero_of_le ha1 (not_lt.mp h12)]
  · by_cases h21 : P₂ < P₁
    · rw [gaussianSecrecyRate_of_weak_gt hP₂ (not_le.mp ha1) h21]
      linarith [gain_le (by positivity) (weak_ratio_ineq hP₁ hP₂ ha (not_le.mp ha1))]
    · rw [gaussianSecrecyRate_of_weak_le hP₂ (not_le.mp ha1) (not_lt.mp h21)]
      linarith [gain_le (by positivity) (by nlinarith : a * P₁ ≤ P₁)]

private lemma rateGain_diff_le {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (h : (1 + x) * (1 + w) ≤ (1 + z) * (1 + y)) :
    gaussianRateGain x - gaussianRateGain y ≤ gaussianRateGain z - gaussianRateGain w := by
  have hy1 : 0 < 1 + y := by linarith
  have hw1 : 0 < 1 + w := by linarith
  rw [gaussianRateGain_sub_eq (by linarith) (by linarith),
    gaussianRateGain_sub_eq (by linarith) (by linarith)]
  refine mul_le_mul_of_nonneg_left ((Real.logb_le_logb (by norm_num)
    (div_pos (by linarith) hy1) (div_pos (by linarith) hw1)).mpr ?_) (by norm_num)
  rwa [div_le_div_iff₀ hy1 hw1]

private lemma one_add_div {x y : ℝ} (hy : y ≠ 0) : 1 + x / y = (y + x) / y := by field_simp [hy]

private lemma strong_branch_poly (P₁ P₂ a : ℝ) :
    (1 + P₁) * (1 + (a * P₁ + P₂)) * (1 + P₂) - (1 + (P₁ + a * P₂)) * (1 + P₂ + a * P₁) =
      (1 + a * P₁ + P₂) * P₂ * (1 + P₁ - a) := by ring

private lemma strong_branch_cmp_le {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) (h1a : 1 + P₁ < a) :
    gaussianRateGain P₁ - gaussianRateGain (a * P₁ / (1 + P₂)) ≤
      gaussianRateGain (P₁ + a * P₂) - gaussianRateGain (a * P₁ + P₂) := by
  have hden : 0 < 1 + P₂ := by linarith
  refine rateGain_diff_le hP₁ (by positivity) (by positivity) (by positivity) ?_
  have hneg := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (1 + a * P₁ + P₂) * P₂)
    (by linarith : 1 + P₁ - a ≤ 0)
  rw [one_add_div hden.ne', mul_div_assoc']
  exact (le_div_iff₀ hden).mpr (by linarith [strong_branch_poly P₁ P₂ a])

private lemma strong_branch_cmp_ge {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) (h1a : a ≤ 1 + P₁) :
    gaussianRateGain (P₁ + a * P₂) - gaussianRateGain (a * P₁ + P₂) ≤
      gaussianRateGain P₁ - gaussianRateGain (a * P₁ / (1 + P₂)) := by
  have hden : 0 < 1 + P₂ := by linarith
  refine rateGain_diff_le (by positivity) (by positivity) hP₁ (by positivity) ?_
  have hpos := mul_nonneg (by positivity : 0 ≤ (1 + a * P₁ + P₂) * P₂)
    (by linarith : 0 ≤ 1 + P₁ - a)
  rw [one_add_div hden.ne', mul_div_assoc']
  exact (div_le_iff₀ hden).mpr (by linarith [strong_branch_poly P₁ P₂ a])

private lemma weak_branch_poly (P₁ P₂ a : ℝ) :
    (1 + a * P₂ + P₁) * (1 + P₂) * (1 + a * P₁) - (1 + a * P₂) * (1 + P₂ + a * P₁) * (1 + P₁) =
      a * (1 - a) * P₁ * P₂ * (P₁ - P₂) := by ring

private lemma weak_branch_cmp_ge {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) (ha1 : a < 1) (h21 : P₂ ≤ P₁) :
    gaussianRateGain P₁ - gaussianRateGain (a * P₁) ≤
      gaussianRateGain (P₁ / (1 + a * P₂)) - gaussianRateGain (a * P₁ / (1 + P₂)) := by
  have h1 : 0 < 1 + a * P₂ := by positivity
  have h2 : 0 < 1 + P₂ := by linarith
  refine rateGain_diff_le hP₁ (by positivity) (by positivity) (by positivity) ?_
  have hpos : 0 ≤ a * (1 - a) * P₁ * P₂ * (P₁ - P₂) := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg ha (by linarith : 0 ≤ 1 - a)) hP₁) hP₂) (by linarith : 0 ≤ P₁ - P₂)
  rw [one_add_div h1.ne', one_add_div h2.ne', mul_div_assoc', div_mul_eq_mul_div,
    div_le_div_iff₀ h2 h1]
  linarith [weak_branch_poly P₁ P₂ a]

private lemma weak_branch_cmp_le {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) (ha1 : a < 1) (h12 : P₁ ≤ P₂) :
    gaussianRateGain (P₁ / (1 + a * P₂)) - gaussianRateGain (a * P₁ / (1 + P₂)) ≤
      gaussianRateGain P₁ - gaussianRateGain (a * P₁) := by
  have h1 : 0 < 1 + a * P₂ := by positivity
  have h2 : 0 < 1 + P₂ := by linarith
  refine rateGain_diff_le (by positivity) (by positivity) hP₁ (by positivity) ?_
  have hneg : a * (1 - a) * P₁ * P₂ * (P₁ - P₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (mul_nonneg ha (by linarith : 0 ≤ 1 - a)) hP₁) hP₂)
    (by linarith : P₁ - P₂ ≤ 0)
  rw [one_add_div h1.ne', one_add_div h2.ne', div_mul_eq_mul_div, mul_div_assoc',
    div_le_div_iff₀ h1 h2]
  linarith [weak_branch_poly P₁ P₂ a]

/-- Equivalence of `regionSecrecyRate` over the Gaussian MAC + TIN regions with
`gaussianSecrecyRate P₁ P₂ a` for all `P₁, P₂, a ≥ 0`. -/
theorem regionSecrecyRate_gaussian_eq_gaussianSecrecyRate {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    regionSecrecyRate
        (closedMacRegion (gaussianRateGain P₁) (gaussianRateGain (a * P₂))
            (gaussianRateGain (P₁ + a * P₂)) ∪
          closedSingleRegion (gaussianRateGain (P₁ / (1 + a * P₂))) (gaussianRateGain (a * P₂)))
        (openMacRegion (gaussianRateGain (a * P₁)) (gaussianRateGain P₂)
            (gaussianRateGain (a * P₁ + P₂)) ∪
          openSingleRegion (gaussianRateGain (a * P₁ / (1 + P₂))) (gaussianRateGain P₂)) =
      gaussianSecrecyRate P₁ P₂ a := by
  have haP₁ : 0 ≤ a * P₁ := mul_nonneg ha hP₁
  have haP₂ : 0 ≤ a * P₂ := mul_nonneg ha hP₂
  have hden₁ : 0 < 1 + a * P₂ := by positivity
  have hden₂ : 0 < 1 + P₂ := by linarith
  have hchain₁ := gain_le (div_nonneg hP₁ hden₁.le) (div_le_self hP₁ (by linarith))
  have hchain₂ := gain_le (div_nonneg haP₁ hden₂.le) (div_le_self haP₁ (by linarith))
  have hsum₁ := (gaussianRateGain_div_add_gaussianRateGain
    (by linarith : -1 < a * P₂) (by linarith : -1 < P₁ + a * P₂)).symm
  have hsum₂ := (gaussianRateGain_div_add_gaussianRateGain
    (by linarith : -1 < P₂) (by linarith : -1 < a * P₁ + P₂)).symm
  have hcorner := gain_le hP₁ (by linarith : P₁ ≤ P₁ + a * P₂)
  by_cases hvs : 1 + P₂ ≤ a
  · rw [gaussianSecrecyRate_of_veryStrong hvs]
    exact regionSecrecyRate_eq_zero_of_veryStrong _ _ _ _ _ _ _ _ hchain₁ hchain₂ hsum₂
      (gain_le hP₁ ((le_div_iff₀ hden₂).mpr (by nlinarith : P₁ * (1 + P₂) ≤ a * P₁)))
  by_cases ha1 : 1 ≤ a
  · rw [regionSecrecyRate_eq_strongInterference _ _ _ _ _ _ _ _ (gaussianRateGain_nonneg hP₁)
      (gaussianRateGain_nonneg (div_nonneg haP₁ hden₂.le)) hchain₁ hsum₁ hsum₂
      (gain_le hP₁ (by nlinarith)) (gain_le hP₂ (by nlinarith)) hcorner,
      strongInterferenceClosedForm_def]
    by_cases h12 : P₁ < P₂
    · by_cases h1a : 1 + P₁ < a
      · rw [gaussianSecrecyRate_of_strong_lt_gt (not_le.mp hvs) ha1 h12 h1a,
          min_eq_right (strong_branch_cmp_le hP₁ hP₂ ha h1a), max_eq_left]
        linarith [gain_le (by positivity)
          ((div_le_iff₀ hden₂).mpr (by nlinarith) : a * P₁ / (1 + P₂) ≤ P₁)]
      · rw [gaussianSecrecyRate_of_strong_lt_le (not_le.mp hvs) ha1 h12 (not_lt.mp h1a),
          min_eq_left (strong_branch_cmp_ge hP₁ hP₂ ha (not_lt.mp h1a)), max_eq_left]
        linarith [gain_le (by positivity) (by nlinarith : a * P₁ + P₂ ≤ P₁ + a * P₂)]
    · rw [gaussianSecrecyRate_eq_zero_of_le ha1 (not_lt.mp h12)]
      have hle := gain_le (by positivity) (by nlinarith : P₁ + a * P₂ ≤ a * P₁ + P₂)
      exact max_eq_right ((min_le_left _ _).trans (by linarith))
  · rw [regionSecrecyRate_eq_weakInterference _ _ _ _ _ _ _ _ (gaussianRateGain_nonneg hP₁)
      (gaussianRateGain_nonneg haP₂) (gaussianRateGain_nonneg (div_nonneg hP₁ hden₁.le))
      (gaussianRateGain_nonneg haP₁) (gaussianRateGain_nonneg (div_nonneg haP₁ hden₂.le))
      hchain₁ hsum₁ hchain₂ hsum₂ (gain_le haP₁ (by nlinarith)) (gain_le haP₂ (by nlinarith))
      hcorner, weakInterferenceClosedForm_def]
    by_cases h21 : P₂ < P₁
    · rw [gaussianSecrecyRate_of_weak_gt hP₂ (not_le.mp ha1) h21,
        max_eq_right (weak_branch_cmp_ge hP₁ hP₂ ha (not_le.mp ha1) h21.le)]
    · rw [gaussianSecrecyRate_of_weak_le hP₂ (not_le.mp ha1) (not_lt.mp h21),
        max_eq_left (weak_branch_cmp_le hP₁ hP₂ ha (not_le.mp ha1) (not_lt.mp h21))]

/-- Direct evaluation of `regionSecrecyRate` on the eight Gaussian mutual informations under
independent Gaussian codebooks `N(0, P₁)` and `N(0, P₂)`, equating it to `gaussianSecrecyRate`. -/
theorem gaussianChannelRegionSecrecyRate_eq_gaussianSecrecyRate {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    regionSecrecyRate
        (closedMacRegion (gaussianCondMutualInfo₁Receiver P₁ P₂ a)
            (gaussianCondMutualInfo₂Receiver P₁ P₂ a) (gaussianJointMutualInfoReceiver P₁ P₂ a) ∪
          closedSingleRegion (gaussianMarginalMutualInfoReceiver P₁ P₂ a)
            (gaussianCondMutualInfo₂Receiver P₁ P₂ a))
        (openMacRegion (gaussianCondMutualInfo₁Eavesdropper P₁ P₂ a)
            (gaussianCondMutualInfo₂Eavesdropper P₁ P₂ a)
            (gaussianJointMutualInfoEavesdropper P₁ P₂ a) ∪
          openSingleRegion (gaussianMarginalMutualInfoEavesdropper P₁ P₂ a)
            (gaussianCondMutualInfo₂Eavesdropper P₁ P₂ a)) =
      gaussianSecrecyRate P₁ P₂ a := by
  rw [gaussianCondMutualInfo₁Receiver_eq hP₁ P₂ a, gaussianCondMutualInfo₂Receiver_eq P₁ hP₂ ha,
    gaussianJointMutualInfoReceiver_eq hP₁ hP₂ ha,
    gaussianMarginalMutualInfoReceiver_eq hP₁ hP₂ ha,
    gaussianCondMutualInfo₁Eavesdropper_eq hP₁ P₂ ha,
    gaussianCondMutualInfo₂Eavesdropper_eq P₁ hP₂ a,
    gaussianJointMutualInfoEavesdropper_eq hP₁ hP₂ ha,
    gaussianMarginalMutualInfoEavesdropper_eq hP₁ hP₂ ha]
  exact regionSecrecyRate_gaussian_eq_gaussianSecrecyRate hP₁ hP₂ ha

end GaussianSecrecyRate

/-! ### Comparison with the Gaussian wiretap channel and interference regimes -/

section Remarks

/-- Secrecy capacity `R_s^WT(P₁)` of the Gaussian wiretap channel without a helping interferer
(Eq. (17), Remark 2). -/
def gaussianWiretapCapacity (P₁ a : ℝ) : ℝ :=
  if a < 1 then gaussianRateGain P₁ - gaussianRateGain (a * P₁) else 0
theorem gaussianWiretapCapacity_def (P₁ a : ℝ) : gaussianWiretapCapacity P₁ a =
    if a < 1 then gaussianRateGain P₁ - gaussianRateGain (a * P₁) else 0 := by rfl

/-- Nonnegativity of `gaussianWiretapCapacity P₁ a` for `0 ≤ P₁` and `0 ≤ a`. -/
theorem gaussianWiretapCapacity_nonneg {P₁ a : ℝ} (hP₁ : 0 ≤ P₁) (ha : 0 ≤ a) :
    0 ≤ gaussianWiretapCapacity P₁ a := by
  rw [gaussianWiretapCapacity_def]; split_ifs
  · linarith [gain_le (mul_nonneg ha hP₁) (by nlinarith : a * P₁ ≤ P₁)]
  · exact le_rfl

/-- `0 < gaussianWiretapCapacity P₁ a ↔ a < 1` for `0 < P₁` and `0 ≤ a`. -/
theorem gaussianWiretapCapacity_pos_iff {P₁ a : ℝ} (hP₁ : 0 < P₁) (ha : 0 ≤ a) :
    0 < gaussianWiretapCapacity P₁ a ↔ a < 1 := by
  rw [gaussianWiretapCapacity_def]; split_ifs with h
  · exact iff_of_true
      (by linarith [gain_lt (mul_nonneg ha hP₁.le) (by nlinarith : a * P₁ < P₁)]) h
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun hlt ↦ absurd hlt h⟩

/-- The symmetric Gaussian WT-HI secrecy rate dominates `R_s^WT(P₁) ≤ R_s(P₁, P₂)`. -/
theorem gaussianWiretapCapacity_le_gaussianSecrecyRate {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    gaussianWiretapCapacity P₁ a ≤ gaussianSecrecyRate P₁ P₂ a := by
  rw [gaussianWiretapCapacity_def]; split_ifs with ha1
  · by_cases h21 : P₂ < P₁
    · rw [gaussianSecrecyRate_of_weak_gt hP₂ ha1 h21]
      exact weak_branch_cmp_ge hP₁ hP₂ ha ha1 h21.le
    · rw [gaussianSecrecyRate_of_weak_le hP₂ ha1 (not_lt.mp h21)]
  · exact gaussianSecrecyRate_nonneg hP₁ hP₂ ha

/-- At `a = 1`, the receiver and eavesdropper Gaussian channels coincide identically. -/
theorem gaussianReceiverKernel_at_one :
    gaussianReceiverKernel 1 = gaussianEavesdropperKernel 1 := by
  ext z : 1; simp [gaussianReceiverKernel_apply, gaussianEavesdropperKernel_apply]

/-- At `a = 1`, `gaussianSecrecyRate P₁ P₂ 1 = 0` for all `0 ≤ P₁` and all `P₂` (disproving the
unqualified boundary claim `a < 1 + P₂` at `a = 1` in Remark 2). -/
theorem gaussianSecrecyRate_at_one {P₁ : ℝ} (hP₁ : 0 ≤ P₁) (P₂ : ℝ) :
    gaussianSecrecyRate P₁ P₂ 1 = 0 := by
  rw [gaussianSecrecyRate_def]
  split_ifs <;> first | rfl | (simp [add_comm P₁ P₂]; done) | (exfalso; linarith)

/-- Exact positivity characterization of `gaussianSecrecyRate P₁ P₂ a` for `0 < P₁`, `0 ≤ P₂`,
and `0 ≤ a`: `0 < gaussianSecrecyRate P₁ P₂ a ↔ a < 1 ∨ (1 < a ∧ a < 1 + P₂ ∧ P₁ < P₂)`. -/
theorem gaussianSecrecyRate_pos_iff {P₁ P₂ a : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    0 < gaussianSecrecyRate P₁ P₂ a ↔ a < 1 ∨ (1 < a ∧ a < 1 + P₂ ∧ P₁ < P₂) := by
  by_cases ha_one : a = 1
  · subst ha_one; simp [gaussianSecrecyRate_at_one hP₁.le P₂]
  by_cases hvs : 1 + P₂ ≤ a
  · rw [gaussianSecrecyRate_of_veryStrong hvs]
    exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), by rintro (h | ⟨_, h, _⟩) <;> linarith⟩
  have hvs' : a < 1 + P₂ := not_le.mp hvs
  by_cases ha1 : 1 ≤ a
  · have ha_gt : 1 < a := lt_of_le_of_ne ha1 (Ne.symm ha_one)
    by_cases h12 : P₁ < P₂
    · refine iff_of_true ?_ (Or.inr ⟨ha_gt, hvs', h12⟩)
      by_cases h1a : 1 + P₁ < a
      · rw [gaussianSecrecyRate_of_strong_lt_gt hvs' ha1 h12 h1a]
        linarith [gain_lt (by positivity) ((div_lt_iff₀ (by linarith : 0 < 1 + P₂)).mpr
          (by nlinarith) : a * P₁ / (1 + P₂) < P₁)]
      · rw [gaussianSecrecyRate_of_strong_lt_le hvs' ha1 h12 (not_lt.mp h1a)]
        linarith [gain_lt (by positivity) (by nlinarith : a * P₁ + P₂ < P₁ + a * P₂)]
    · rw [gaussianSecrecyRate_eq_zero_of_le ha1 (not_lt.mp h12)]
      exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), by rintro (h | ⟨_, _, h⟩) <;> linarith⟩
  · have ha_lt : a < 1 := not_le.mp ha1
    refine iff_of_true ?_ (Or.inl ha_lt)
    by_cases h21 : P₂ < P₁
    · rw [gaussianSecrecyRate_of_weak_gt hP₂ ha_lt h21]
      have hcross : a * (1 + a * P₂) < 1 + P₂ := by
        nlinarith [mul_lt_of_lt_one_left (by positivity : 0 < 1 + a * P₂) ha_lt,
          mul_le_of_le_one_left hP₂ ha_lt.le]
      have hlt : a * P₁ / (1 + P₂) < P₁ / (1 + a * P₂) := by
        rw [div_lt_div_iff₀ (by linarith : 0 < 1 + P₂) (by positivity)]; nlinarith
      linarith [gain_lt (by positivity) hlt]
    · rw [gaussianSecrecyRate_of_weak_le hP₂ ha_lt (not_lt.mp h21)]
      linarith [gain_lt (by positivity) (by nlinarith : a * P₁ < P₁)]

/-- Positive secrecy rate under `0 < P₁`, `P₁ < P₂`, `0 ≤ a < 1 + P₂`, and `a ≠ 1`. -/
theorem gaussianSecrecyRate_pos_of_lt {P₁ P₂ a : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂)
    (h12 : P₁ < P₂) (ha0 : 0 ≤ a) (ha1 : a ≠ 1) (ha2 : a < 1 + P₂) :
    0 < gaussianSecrecyRate P₁ P₂ a :=
  (gaussianSecrecyRate_pos_iff hP₁ hP₂ ha0).mpr (ha1.lt_or_gt.imp id fun h ↦ ⟨h, ha2, h12⟩)

/-- For any `P₁ > 0` and any `a ≥ 0` with `a ≠ 1`, sufficiently large `P₂ ≥ 0` gives `R_s > 0`. -/
theorem exists_pos_gaussianSecrecyRate_of_ne_one {P₁ a : ℝ} (hP₁ : 0 < P₁)
    (ha0 : 0 ≤ a) (ha1 : a ≠ 1) : ∃ P₂ : ℝ, 0 ≤ P₂ ∧ 0 < gaussianSecrecyRate P₁ P₂ a :=
  ⟨max P₁ a + 1, by linarith [le_max_left P₁ a],
    gaussianSecrecyRate_pos_of_lt hP₁ (by linarith [le_max_left P₁ a])
      (by linarith [le_max_left P₁ a]) ha0 ha1 (by linarith [le_max_right P₁ a])⟩

/-- Very strong interference equivalence (Remark 3): `I(X₁; Y₁ | X₂) ≤ I(X₁; Y₂) ↔ 1 + P₂ ≤ a`. -/
theorem veryStrongInterference_gaussian_iff {P₁ P₂ a : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    gaussianCondMutualInfo₁Receiver P₁ P₂ a ≤ gaussianMarginalMutualInfoEavesdropper P₁ P₂ a ↔
      1 + P₂ ≤ a := by
  have haP₁ : 0 ≤ a * P₁ / (1 + P₂) := by positivity
  rw [gaussianCondMutualInfo₁Receiver_eq hP₁.le P₂ a,
    gaussianMarginalMutualInfoEavesdropper_eq hP₁.le hP₂ ha,
    gaussianRateGain_le_iff (by linarith) (by linarith), le_div_iff₀ (by linarith : 0 < 1 + P₂)]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Strong interference equivalence (Remark 3): strong interference with
`I(X₁; Y₂) < I(X₁; Y₁ | X₂)` holds iff `1 ≤ a ∧ a < 1 + P₂`. -/
theorem strongInterference_gaussian_iff {P₁ P₂ a : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) :
    (gaussianCondMutualInfo₁Receiver P₁ P₂ a ≤ gaussianCondMutualInfo₁Eavesdropper P₁ P₂ a ∧
      gaussianCondMutualInfo₂Eavesdropper P₁ P₂ a ≤ gaussianCondMutualInfo₂Receiver P₁ P₂ a ∧
      gaussianMarginalMutualInfoEavesdropper P₁ P₂ a < gaussianCondMutualInfo₁Receiver P₁ P₂ a) ↔
      1 ≤ a ∧ a < 1 + P₂ := by
  have haP₁ : 0 ≤ a * P₁ / (1 + P₂) := by positivity
  rw [gaussianCondMutualInfo₁Receiver_eq hP₁.le P₂ a,
    gaussianCondMutualInfo₁Eavesdropper_eq hP₁.le P₂ ha,
    gaussianCondMutualInfo₂Eavesdropper_eq P₁ hP₂ a, gaussianCondMutualInfo₂Receiver_eq P₁ hP₂ ha,
    gaussianMarginalMutualInfoEavesdropper_eq hP₁.le hP₂ ha,
    gaussianRateGain_le_iff (by linarith) (by linarith [mul_nonneg ha hP₁.le]),
    gaussianRateGain_le_iff (by linarith) (by linarith [mul_nonneg ha hP₂]),
    gaussianRateGain_lt_iff (by linarith) (by linarith), div_lt_iff₀ (by linarith : 0 < 1 + P₂)]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
    fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩

/-- Weak interference equivalence (closed boundary) for `0 ≤ P₁`, `0 ≤ P₂`, `0 ≤ a`,
and `0 < P₁ ∨ 0 < P₂`: weak interference holds iff `a ≤ 1`. -/
theorem weakInterference_gaussian_iff {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) (hpos : 0 < P₁ ∨ 0 < P₂) :
    (gaussianCondMutualInfo₁Eavesdropper P₁ P₂ a ≤ gaussianCondMutualInfo₁Receiver P₁ P₂ a ∧
      gaussianCondMutualInfo₂Receiver P₁ P₂ a ≤ gaussianCondMutualInfo₂Eavesdropper P₁ P₂ a) ↔
      a ≤ 1 := by
  rw [gaussianCondMutualInfo₁Eavesdropper_eq hP₁ P₂ ha,
    gaussianCondMutualInfo₁Receiver_eq hP₁ P₂ a, gaussianCondMutualInfo₂Receiver_eq P₁ hP₂ ha,
    gaussianCondMutualInfo₂Eavesdropper_eq P₁ hP₂ a,
    gaussianRateGain_le_iff (by linarith [mul_nonneg ha hP₁]) (by linarith),
    gaussianRateGain_le_iff (by linarith [mul_nonneg ha hP₂]) (by linarith)]
  exact ⟨fun ⟨h1, h2⟩ ↦ by rcases hpos with h1pos | h2pos <;> nlinarith,
    fun _ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Strict weak interference equivalence (Remark 3) for `0 ≤ P₁`, `0 ≤ P₂`, `0 ≤ a`,
and `0 < P₁ ∨ 0 < P₂`: strict weak interference holds iff `a < 1`. -/
theorem strictWeakInterference_gaussian_iff {P₁ P₂ a : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) (hpos : 0 < P₁ ∨ 0 < P₂) :
    (gaussianCondMutualInfo₁Eavesdropper P₁ P₂ a < gaussianCondMutualInfo₁Receiver P₁ P₂ a ∨
      gaussianCondMutualInfo₂Receiver P₁ P₂ a < gaussianCondMutualInfo₂Eavesdropper P₁ P₂ a) ↔
      a < 1 := by
  rw [gaussianCondMutualInfo₁Eavesdropper_eq hP₁ P₂ ha,
    gaussianCondMutualInfo₁Receiver_eq hP₁ P₂ a, gaussianCondMutualInfo₂Receiver_eq P₁ hP₂ ha,
    gaussianCondMutualInfo₂Eavesdropper_eq P₁ hP₂ a,
    gaussianRateGain_lt_iff (by linarith [mul_nonneg ha hP₁]) (by linarith),
    gaussianRateGain_lt_iff (by linarith [mul_nonneg ha hP₂]) (by linarith)]
  exact ⟨by rintro (h1 | h2) <;> nlinarith,
    fun _ ↦ hpos.elim (fun _ ↦ Or.inl (by nlinarith)) (fun _ ↦ Or.inr (by nlinarith))⟩

end Remarks

end Papers.arxiv_0804_1382

end
