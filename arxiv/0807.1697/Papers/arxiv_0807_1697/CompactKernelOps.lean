module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Aliev, A. M. Aliev, "Investigation of
   solutions of boundary value problems for a composite type equation with non-local boundary
   conditions", arXiv:0807.1697 (v1), https://arxiv.org/abs/0807.1697. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.CompactKernel
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Complex `L¹`-Continuous Kernel Operators and `2 × 2` Block Compact Systems

Complex-valued `IsComplexL1ContinuousKernel` operators on `C(Ω, ℂ)` and `2 × 2` block systems on
`C(Ω, ℂ) × C(Ω, ℂ)`, with compactness (`MeasureTheory.isCompactOperator_l1ContinuousKernelCLM`)
and Riesz–Schauder Fredholm index zero (`TauCeti.isFredholm_one_add`,
`ContinuousLinearMap.index_one_add_eq_zero`) for `1 + block2ComplexKernelCLM ...`.

* `arXiv:0807.1697v1`, Regularization and Fredholm alternative (Theorem 4); see
  `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex MeasureTheory

namespace Papers.arxiv_0807_1697

section ComplexKernelPred

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]

/-- A complex-valued kernel `K : Ω → Ω → ℂ` on `(Ω, μ)` is `L¹`-continuous when both its real
and imaginary parts satisfy `MeasureTheory.IsL1ContinuousKernel`. -/
def IsComplexL1ContinuousKernel (μ : Measure Ω) (K : Ω → Ω → ℂ) : Prop :=
  MeasureTheory.IsL1ContinuousKernel μ (fun x y ↦ (K x y).re) ∧
    MeasureTheory.IsL1ContinuousKernel μ (fun x y ↦ (K x y).im)

/-- Definitional expansion of `IsComplexL1ContinuousKernel`. -/
theorem isComplexL1ContinuousKernel_def (μ : Measure Ω) (K : Ω → Ω → ℂ) :
    IsComplexL1ContinuousKernel μ K =
      (MeasureTheory.IsL1ContinuousKernel μ (fun x y ↦ (K x y).re) ∧
        MeasureTheory.IsL1ContinuousKernel μ (fun x y ↦ (K x y).im)) := by rfl

@[simp]
theorem isComplexL1ContinuousKernel_iff {μ : Measure Ω} {K : Ω → Ω → ℂ} :
    IsComplexL1ContinuousKernel μ K ↔
      MeasureTheory.IsL1ContinuousKernel μ (fun x y ↦ (K x y).re) ∧
        MeasureTheory.IsL1ContinuousKernel μ (fun x y ↦ (K x y).im) := by rfl

/-- The real part of a complex `L¹`-continuous kernel is `L¹`-continuous. -/
theorem IsComplexL1ContinuousKernel.re {μ : Measure Ω} {K : Ω → Ω → ℂ}
    (hK : IsComplexL1ContinuousKernel μ K) :
    MeasureTheory.IsL1ContinuousKernel μ (fun x y ↦ (K x y).re) := hK.1

/-- The imaginary part of a complex `L¹`-continuous kernel is `L¹`-continuous. -/
theorem IsComplexL1ContinuousKernel.im {μ : Measure Ω} {K : Ω → Ω → ℂ}
    (hK : IsComplexL1ContinuousKernel μ K) :
    MeasureTheory.IsL1ContinuousKernel μ (fun x y ↦ (K x y).im) := hK.2

/-- Every slice `K x` of a complex `L¹`-continuous kernel is `μ`-integrable. -/
theorem IsComplexL1ContinuousKernel.integrable {μ : Measure Ω} {K : Ω → Ω → ℂ}
    (hK : IsComplexL1ContinuousKernel μ K) (x : Ω) : Integrable (K x) μ := by
  have hre := Complex.ofRealCLM.integrable_comp (hK.re.integrable x)
  have him := (Complex.ofRealCLM.integrable_comp (hK.im.integrable x)).const_mul Complex.I
  refine (hre.add him).congr (.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, Complex.ofRealCLM_apply]
  rw [mul_comm Complex.I _, Complex.re_add_im]

section CompactDomain

variable [CompactSpace Ω]

/-- The zero complex kernel is `L¹`-continuous on a compact metric measure space. -/
theorem IsComplexL1ContinuousKernel.zero (μ : Measure Ω) :
    IsComplexL1ContinuousKernel μ (fun _ _ ↦ (0 : ℂ)) :=
  ⟨by simpa using MeasureTheory.IsL1ContinuousKernel.zero μ,
    by simpa using MeasureTheory.IsL1ContinuousKernel.zero μ⟩

/-- Negation preserves complex `L¹`-continuity of kernels. -/
theorem IsComplexL1ContinuousKernel.neg {μ : Measure Ω} {K : Ω → Ω → ℂ}
    (hK : IsComplexL1ContinuousKernel μ K) : IsComplexL1ContinuousKernel μ (fun x y ↦ -K x y) :=
  ⟨by simpa only [Complex.neg_re] using hK.re.neg,
    by simpa only [Complex.neg_im] using hK.im.neg⟩

/-- Addition preserves complex `L¹`-continuity of kernels. -/
theorem IsComplexL1ContinuousKernel.add {μ : Measure Ω} {K₁ K₂ : Ω → Ω → ℂ}
    (hK₁ : IsComplexL1ContinuousKernel μ K₁) (hK₂ : IsComplexL1ContinuousKernel μ K₂) :
    IsComplexL1ContinuousKernel μ (fun x y ↦ K₁ x y + K₂ x y) :=
  ⟨by simpa only [Complex.add_re] using hK₁.re.add hK₂.re,
    by simpa only [Complex.add_im] using hK₁.im.add hK₂.im⟩

/-- Subtraction preserves complex `L¹`-continuity of kernels. -/
theorem IsComplexL1ContinuousKernel.sub {μ : Measure Ω} {K₁ K₂ : Ω → Ω → ℂ}
    (hK₁ : IsComplexL1ContinuousKernel μ K₁) (hK₂ : IsComplexL1ContinuousKernel μ K₂) :
    IsComplexL1ContinuousKernel μ (fun x y ↦ K₁ x y - K₂ x y) :=
  ⟨by simpa only [Complex.sub_re] using hK₁.re.sub hK₂.re,
    by simpa only [Complex.sub_im] using hK₁.im.sub hK₂.im⟩

/-- Left multiplication by a complex constant preserves `L¹`-continuity of kernels. -/
theorem IsComplexL1ContinuousKernel.const_mul {μ : Measure Ω} {K : Ω → Ω → ℂ} (c : ℂ)
    (hK : IsComplexL1ContinuousKernel μ K) :
    IsComplexL1ContinuousKernel μ (fun x y ↦ c * K x y) :=
  ⟨by simpa only [Complex.mul_re] using (hK.re.smul c.re).sub (hK.im.smul c.im),
    by simpa only [Complex.mul_im] using (hK.im.smul c.re).add (hK.re.smul c.im)⟩

/-- Sufficient condition for `IsComplexL1ContinuousKernel` on a compact metric measure space:
slicewise Bochner integrability and pointwise `L¹(μ)`-continuity in the first variable. -/
theorem isComplexL1ContinuousKernel_of_dom_ae {μ : Measure Ω} {K : Ω → Ω → ℂ}
    (hint : ∀ x, Integrable (K x) μ)
    (hcont : ∀ x₀ : Ω, ∀ ε > 0, ∃ δ > 0, ∀ x : Ω, dist x x₀ < δ →
      ∫ y, ‖K x y - K x₀ y‖ ∂μ < ε) :
    IsComplexL1ContinuousKernel μ K := by
  rw [isComplexL1ContinuousKernel_iff,
    MeasureTheory.isL1ContinuousKernel_iff_forall_continuous,
    MeasureTheory.isL1ContinuousKernel_iff_forall_continuous]
  have hint_re : ∀ x, Integrable (fun y ↦ (K x y).re) μ :=
    fun x ↦ Complex.reCLM.integrable_comp (hint x)
  have hint_im : ∀ x, Integrable (fun y ↦ (K x y).im) μ :=
    fun x ↦ Complex.imCLM.integrable_comp (hint x)
  refine ⟨⟨hint_re, fun x₀ ε hε ↦ ?_⟩, ⟨hint_im, fun x₀ ε hε ↦ ?_⟩⟩ <;>
    obtain ⟨δ, hδ, hb⟩ := hcont x₀ ε hε <;> refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  · refine (integral_mono ((hint_re x).sub (hint_re x₀)).abs ((hint x).sub (hint x₀)).norm
      fun y ↦ ?_).trans_lt (hb x hx)
    simp only [Pi.sub_apply, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  · refine (integral_mono ((hint_im x).sub (hint_im x₀)).abs ((hint x).sub (hint x₀)).norm
      fun y ↦ ?_).trans_lt (hb x hx)
    simp only [Pi.sub_apply, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _

end CompactDomain

end ComplexKernelPred

section ComplexKernelCLM

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

private lemma integrable_complexKernel_mul {μ : Measure Ω} {K : Ω → Ω → ℂ}
    (hK : IsComplexL1ContinuousKernel μ K) (u : C(Ω, ℂ)) (x : Ω) :
    Integrable (fun y ↦ K x y * u y) μ :=
  Integrable.mono' ((hK.integrable x).norm.mul_const ‖u‖)
    ((hK.integrable x).aestronglyMeasurable.mul u.continuous.measurable.aestronglyMeasurable)
    (.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm u y) (norm_nonneg _))

private lemma compLeftContinuous_eval {R α M M₂ : Type*} [TopologicalSpace α] [Semiring R]
    [TopologicalSpace M] [TopologicalSpace M₂] [AddCommMonoid M] [AddCommMonoid M₂]
    [ContinuousAdd M] [Module R M] [ContinuousConstSMul R M] [ContinuousAdd M₂] [Module R M₂]
    [ContinuousConstSMul R M₂] (g : M →L[R] M₂) (f : C(α, M)) (x : α) :
    g.compLeftContinuous R α f x = g (f x) := rfl

private def complexKernelRealCLM (μ : Measure Ω) (K : Ω → Ω → ℂ)
    (hK : IsComplexL1ContinuousKernel μ K) : C(Ω, ℂ) →L[ℝ] C(Ω, ℂ) :=
  let Tre := MeasureTheory.l1ContinuousKernelCLM μ (fun x y ↦ (K x y).re) hK.re
  let Tim := MeasureTheory.l1ContinuousKernelCLM μ (fun x y ↦ (K x y).im) hK.im
  let reMap := Complex.reCLM.compLeftContinuous ℝ Ω
  let imMap := Complex.imCLM.compLeftContinuous ℝ Ω
  let ofRealMap := Complex.ofRealCLM.compLeftContinuous ℝ Ω
  ofRealMap.comp (Tre.comp reMap - Tim.comp imMap) +
    Complex.I • ofRealMap.comp (Tre.comp imMap + Tim.comp reMap)

private lemma complexKernelRealCLM_apply (μ : Measure Ω) (K : Ω → Ω → ℂ)
    (hK : IsComplexL1ContinuousKernel μ K) (u : C(Ω, ℂ)) (x : Ω) :
    complexKernelRealCLM μ K hK u x = ∫ y, K x y * u y ∂μ := by
  let ure := Complex.reCLM.compLeftContinuous ℝ Ω u
  let uim := Complex.imCLM.compLeftContinuous ℝ Ω u
  have hint := integrable_complexKernel_mul hK u x
  apply Complex.ext
  · have hre_int : (∫ y, K x y * u y ∂μ).re =
        ∫ y, ((K x y).re * (u y).re - (K x y).im * (u y).im) ∂μ := by
      simpa only [Complex.reCLM_apply, Complex.mul_re] using
        (Complex.reCLM.integral_comp_comm hint).symm
    rw [hre_int]
    dsimp only [complexKernelRealCLM]
    simp only [add_apply, ContinuousMap.add_apply, smul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ContinuousLinearMap.comp_apply, compLeftContinuous_eval, sub_apply,
      ContinuousMap.sub_apply, MeasureTheory.l1ContinuousKernelCLM_apply, Complex.add_re,
      Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.reCLM_apply, Complex.imCLM_apply, mul_zero, zero_mul, sub_zero,
      add_zero]
    exact (integral_sub (hK.re.integrable_mul ure x) (hK.im.integrable_mul uim x)).symm
  · have him_int : (∫ y, K x y * u y ∂μ).im =
        ∫ y, ((K x y).re * (u y).im + (K x y).im * (u y).re) ∂μ := by
      simpa only [Complex.imCLM_apply, Complex.mul_im] using
        (Complex.imCLM.integral_comp_comm hint).symm
    rw [him_int]
    dsimp only [complexKernelRealCLM]
    simp only [add_apply, ContinuousMap.add_apply, smul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ContinuousLinearMap.comp_apply, compLeftContinuous_eval,
      MeasureTheory.l1ContinuousKernelCLM_apply, Complex.add_im, Complex.ofRealCLM_apply,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.reCLM_apply, Complex.imCLM_apply, zero_mul, one_mul, zero_add]
    exact (integral_add (hK.re.integrable_mul uim x) (hK.im.integrable_mul ure x)).symm

/-- The bounded `ℂ`-linear integral operator `u ↦ (x ↦ ∫ y, K x y * u y ∂μ)` on `C(Ω, ℂ)`
induced by a complex `L¹`-continuous kernel `K : Ω → Ω → ℂ`. -/
def complexKernelCLM (μ : Measure Ω) (K : Ω → Ω → ℂ) (hK : IsComplexL1ContinuousKernel μ K) :
    C(Ω, ℂ) →L[ℂ] C(Ω, ℂ) where
  toFun := complexKernelRealCLM μ K hK
  map_add' := (complexKernelRealCLM μ K hK).map_add
  map_smul' c u := by
    ext x
    simp only [complexKernelRealCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_left_comm (K x _) c]
    rw [integral_const_mul]
  cont := (complexKernelRealCLM μ K hK).continuous

/-- Definitional formula for `complexKernelCLM`. -/
theorem complexKernelCLM_def (μ : Measure Ω) (K : Ω → Ω → ℂ)
    (hK : IsComplexL1ContinuousKernel μ K) (u : C(Ω, ℂ)) :
    (complexKernelCLM μ K hK u : Ω → ℂ) = fun x ↦ ∫ y, K x y * u y ∂μ :=
  funext (complexKernelRealCLM_apply μ K hK u)

@[simp]
theorem complexKernelCLM_apply (μ : Measure Ω) (K : Ω → Ω → ℂ)
    (hK : IsComplexL1ContinuousKernel μ K) (u : C(Ω, ℂ)) (x : Ω) :
    complexKernelCLM μ K hK u x = ∫ y, K x y * u y ∂μ :=
  complexKernelRealCLM_apply μ K hK u x

/-- Compactness of `complexKernelCLM` via real/imaginary decomposition into
`MeasureTheory.l1ContinuousKernelCLM`. -/
theorem isCompactOperator_complexKernelCLM (μ : Measure Ω) (K : Ω → Ω → ℂ)
    (hK : IsComplexL1ContinuousKernel μ K) : IsCompactOperator (complexKernelCLM μ K hK) := by
  change IsCompactOperator (complexKernelRealCLM μ K hK : C(Ω, ℂ) → C(Ω, ℂ))
  let Tre := MeasureTheory.l1ContinuousKernelCLM μ (fun x y ↦ (K x y).re) hK.re
  let Tim := MeasureTheory.l1ContinuousKernelCLM μ (fun x y ↦ (K x y).im) hK.im
  let reMap : C(Ω, ℂ) →L[ℝ] C(Ω, ℝ) := Complex.reCLM.compLeftContinuous ℝ Ω
  let imMap : C(Ω, ℂ) →L[ℝ] C(Ω, ℝ) := Complex.imCLM.compLeftContinuous ℝ Ω
  let ofRealMap : C(Ω, ℝ) →L[ℝ] C(Ω, ℂ) := Complex.ofRealCLM.compLeftContinuous ℝ Ω
  have hTre : IsCompactOperator (Tre : C(Ω, ℝ) → C(Ω, ℝ)) :=
    MeasureTheory.isCompactOperator_l1ContinuousKernelCLM μ _ hK.re
  have hTim : IsCompactOperator (Tim : C(Ω, ℝ) → C(Ω, ℝ)) :=
    MeasureTheory.isCompactOperator_l1ContinuousKernelCLM μ _ hK.im
  have hReal : IsCompactOperator (ofRealMap.comp (Tre.comp reMap - Tim.comp imMap) :
      C(Ω, ℂ) → C(Ω, ℂ)) :=
    ((hTre.comp_clm reMap).sub (hTim.comp_clm imMap)).clm_comp ofRealMap
  have hImag : IsCompactOperator ((Complex.I • ofRealMap.comp (Tre.comp imMap + Tim.comp reMap)) :
      C(Ω, ℂ) → C(Ω, ℂ)) :=
    (((hTre.comp_clm imMap).add (hTim.comp_clm reMap)).clm_comp ofRealMap).smul Complex.I
  simpa only [complexKernelRealCLM, FunLike.coe_add, FunLike.coe_smul] using hReal.add hImag

end ComplexKernelCLM

section Block2ComplexKernelCLM

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

/-- The `2 × 2` block integral operator on `C(Ω, ℂ) × C(Ω, ℂ)` induced by four complex
`L¹`-continuous kernels `K₁₁, K₁₂, K₂₁, K₂₂`. -/
def block2ComplexKernelCLM (μ : Measure Ω) (K₁₁ K₁₂ K₂₁ K₂₂ : Ω → Ω → ℂ)
    (h₁₁ : IsComplexL1ContinuousKernel μ K₁₁) (h₁₂ : IsComplexL1ContinuousKernel μ K₁₂)
    (h₂₁ : IsComplexL1ContinuousKernel μ K₂₁) (h₂₂ : IsComplexL1ContinuousKernel μ K₂₂) :
    (C(Ω, ℂ) × C(Ω, ℂ)) →L[ℂ] (C(Ω, ℂ) × C(Ω, ℂ)) :=
  (((complexKernelCLM μ K₁₁ h₁₁).comp (ContinuousLinearMap.fst ℂ C(Ω, ℂ) C(Ω, ℂ))) +
      ((complexKernelCLM μ K₁₂ h₁₂).comp (ContinuousLinearMap.snd ℂ C(Ω, ℂ) C(Ω, ℂ)))).prod
    (((complexKernelCLM μ K₂₁ h₂₁).comp (ContinuousLinearMap.fst ℂ C(Ω, ℂ) C(Ω, ℂ))) +
      ((complexKernelCLM μ K₂₂ h₂₂).comp (ContinuousLinearMap.snd ℂ C(Ω, ℂ) C(Ω, ℂ))))

/-- Definitional formula for `block2ComplexKernelCLM`. -/
theorem block2ComplexKernelCLM_def (μ : Measure Ω) (K₁₁ K₁₂ K₂₁ K₂₂ : Ω → Ω → ℂ)
    (h₁₁ : IsComplexL1ContinuousKernel μ K₁₁) (h₁₂ : IsComplexL1ContinuousKernel μ K₁₂)
    (h₂₁ : IsComplexL1ContinuousKernel μ K₂₁) (h₂₂ : IsComplexL1ContinuousKernel μ K₂₂) :
    block2ComplexKernelCLM μ K₁₁ K₁₂ K₂₁ K₂₂ h₁₁ h₁₂ h₂₁ h₂₂ =
      (((complexKernelCLM μ K₁₁ h₁₁).comp (ContinuousLinearMap.fst ℂ C(Ω, ℂ) C(Ω, ℂ))) +
          ((complexKernelCLM μ K₁₂ h₁₂).comp (ContinuousLinearMap.snd ℂ C(Ω, ℂ) C(Ω, ℂ)))).prod
        (((complexKernelCLM μ K₂₁ h₂₁).comp (ContinuousLinearMap.fst ℂ C(Ω, ℂ) C(Ω, ℂ))) +
          ((complexKernelCLM μ K₂₂ h₂₂).comp
            (ContinuousLinearMap.snd ℂ C(Ω, ℂ) C(Ω, ℂ)))) := by rfl

@[simp]
theorem block2ComplexKernelCLM_apply_fst (μ : Measure Ω) (K₁₁ K₁₂ K₂₁ K₂₂ : Ω → Ω → ℂ)
    (h₁₁ : IsComplexL1ContinuousKernel μ K₁₁) (h₁₂ : IsComplexL1ContinuousKernel μ K₁₂)
    (h₂₁ : IsComplexL1ContinuousKernel μ K₂₁) (h₂₂ : IsComplexL1ContinuousKernel μ K₂₂)
    (u : C(Ω, ℂ) × C(Ω, ℂ)) :
    (block2ComplexKernelCLM μ K₁₁ K₁₂ K₂₁ K₂₂ h₁₁ h₁₂ h₂₁ h₂₂ u).1 =
      complexKernelCLM μ K₁₁ h₁₁ u.1 + complexKernelCLM μ K₁₂ h₁₂ u.2 := by rfl

@[simp]
theorem block2ComplexKernelCLM_apply_snd (μ : Measure Ω) (K₁₁ K₁₂ K₂₁ K₂₂ : Ω → Ω → ℂ)
    (h₁₁ : IsComplexL1ContinuousKernel μ K₁₁) (h₁₂ : IsComplexL1ContinuousKernel μ K₁₂)
    (h₂₁ : IsComplexL1ContinuousKernel μ K₂₁) (h₂₂ : IsComplexL1ContinuousKernel μ K₂₂)
    (u : C(Ω, ℂ) × C(Ω, ℂ)) :
    (block2ComplexKernelCLM μ K₁₁ K₁₂ K₂₁ K₂₂ h₁₁ h₁₂ h₂₁ h₂₂ u).2 =
      complexKernelCLM μ K₂₁ h₂₁ u.1 + complexKernelCLM μ K₂₂ h₂₂ u.2 := by rfl

/-- Compactness of the `2 × 2` block complex integral operator `block2ComplexKernelCLM`. -/
theorem isCompactOperator_block2ComplexKernelCLM (μ : Measure Ω) (K₁₁ K₁₂ K₂₁ K₂₂ : Ω → Ω → ℂ)
    (h₁₁ : IsComplexL1ContinuousKernel μ K₁₁) (h₁₂ : IsComplexL1ContinuousKernel μ K₁₂)
    (h₂₁ : IsComplexL1ContinuousKernel μ K₂₁) (h₂₂ : IsComplexL1ContinuousKernel μ K₂₂) :
    IsCompactOperator (block2ComplexKernelCLM μ K₁₁ K₁₂ K₂₁ K₂₂ h₁₁ h₁₂ h₂₁ h₂₂) := by
  let fst := ContinuousLinearMap.fst ℂ C(Ω, ℂ) C(Ω, ℂ)
  let snd := ContinuousLinearMap.snd ℂ C(Ω, ℂ) C(Ω, ℂ)
  let inl := ContinuousLinearMap.inl ℂ C(Ω, ℂ) C(Ω, ℂ)
  let inr := ContinuousLinearMap.inr ℂ C(Ω, ℂ) C(Ω, ℂ)
  let row1 := (complexKernelCLM μ K₁₁ h₁₁).comp fst + (complexKernelCLM μ K₁₂ h₁₂).comp snd
  let row2 := (complexKernelCLM μ K₂₁ h₂₁).comp fst + (complexKernelCLM μ K₂₂ h₂₂).comp snd
  have hrow1 : IsCompactOperator (row1 : C(Ω, ℂ) × C(Ω, ℂ) → C(Ω, ℂ)) :=
    ((isCompactOperator_complexKernelCLM μ K₁₁ h₁₁).comp_clm fst).add
      ((isCompactOperator_complexKernelCLM μ K₁₂ h₁₂).comp_clm snd)
  have hrow2 : IsCompactOperator (row2 : C(Ω, ℂ) × C(Ω, ℂ) → C(Ω, ℂ)) :=
    ((isCompactOperator_complexKernelCLM μ K₂₁ h₂₁).comp_clm fst).add
      ((isCompactOperator_complexKernelCLM μ K₂₂ h₂₂).comp_clm snd)
  have heq : (block2ComplexKernelCLM μ K₁₁ K₁₂ K₂₁ K₂₂ h₁₁ h₁₂ h₂₁ h₂₂ :
      C(Ω, ℂ) × C(Ω, ℂ) → C(Ω, ℂ) × C(Ω, ℂ)) = inl.comp row1 + inr.comp row2 := by
    ext u <;> simp [row1, row2, fst, snd, inl, inr]
  rw [heq]; exact (hrow1.clm_comp inl).add (hrow2.clm_comp inr)

/-- Riesz–Schauder theorem for `2 × 2` block complex `L¹`-continuous kernel systems:
`1 + block2ComplexKernelCLM ...` is a Fredholm operator on `C(Ω, ℂ) × C(Ω, ℂ)`. -/
theorem isFredholm_one_add_block2ComplexKernelCLM (μ : Measure Ω) (K₁₁ K₁₂ K₂₁ K₂₂ : Ω → Ω → ℂ)
    (h₁₁ : IsComplexL1ContinuousKernel μ K₁₁) (h₁₂ : IsComplexL1ContinuousKernel μ K₁₂)
    (h₂₁ : IsComplexL1ContinuousKernel μ K₂₁) (h₂₂ : IsComplexL1ContinuousKernel μ K₂₂) :
    ContinuousLinearMap.IsFredholm
      (1 + block2ComplexKernelCLM μ K₁₁ K₁₂ K₂₁ K₂₂ h₁₁ h₁₂ h₂₁ h₂₂) :=
  TauCeti.isFredholm_one_add
    (isCompactOperator_block2ComplexKernelCLM μ K₁₁ K₁₂ K₂₁ K₂₂ h₁₁ h₁₂ h₂₁ h₂₂)

/-- The Fredholm index of `1 + block2ComplexKernelCLM ...` on `C(Ω, ℂ) × C(Ω, ℂ)` is zero. -/
theorem index_one_add_block2ComplexKernelCLM (μ : Measure Ω) (K₁₁ K₁₂ K₂₁ K₂₂ : Ω → Ω → ℂ)
    (h₁₁ : IsComplexL1ContinuousKernel μ K₁₁) (h₁₂ : IsComplexL1ContinuousKernel μ K₁₂)
    (h₂₁ : IsComplexL1ContinuousKernel μ K₂₁) (h₂₂ : IsComplexL1ContinuousKernel μ K₂₂) :
    ContinuousLinearMap.index
      (1 + block2ComplexKernelCLM μ K₁₁ K₁₂ K₂₁ K₂₂ h₁₁ h₁₂ h₂₁ h₂₂) = 0 :=
  ContinuousLinearMap.index_one_add_eq_zero
    (isCompactOperator_block2ComplexKernelCLM μ K₁₁ K₁₂ K₂₁ K₂₂ h₁₁ h₁₂ h₂₁ h₂₂)

end Block2ComplexKernelCLM

end Papers.arxiv_0807_1697

end
