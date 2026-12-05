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

public import Papers.arxiv_0804_1382.GaussianChannel

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Operational Gaussian WT-HI Model, Power Constraints, and Fano Upper Bound

Operational code model, average block power constraints (Eq. (16)), average decoding error,
eavesdropper equivocation rate, operational achievability, zero-rate base case, and Fano upper
bound on achievable secrecy rates for the symmetric Gaussian WT-HI of `arXiv:0804.1382v1`.

## Main declarations & source correspondence (`IASC_v10.tex`)

- Section V (Eqs. (15)–(16), lines 483–497): `gaussianReceiverKernelN`,
  `gaussianEavesdropperKernelN`, `GaussianWTHICode`, `SatisfiesPowerConstraint`,
  `avgBlockErrorGaussianWTHI`, `avgBlockErrorGaussianWTHI_nonneg`,
  `codeMessageEavesdropperKernel`, `codeMessageEavesdropperGaussianMeasure`,
  `equivocationRateGaussianWTHI`, `IsAchievableGaussianSecrecyRate`,
  `isAchievableGaussianSecrecyRate_zero`, `bddAbove_isAchievableGaussianSecrecyRate`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Papers.arxiv_0804_1382
open InformationTheory MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_0804_1382

/-! ### Operational Gaussian WT-HI model, power constraints, and Fano upper bound -/

section GaussianOperational

private lemma natPos {K : ℕ} [NeZero K] : (0 : ℝ) < K :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))

private abbrev piG (n : ℕ) (v : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 v.toNNReal

private abbrev unifF (K : ℕ) [NeZero K] : Measure (Fin K) :=
  (PMF.uniformFintype (Fin K)).toMeasure

private lemma mPiLin {α : Type*} [MeasurableSpace α] {n : ℕ} (c₁ c₂ : ℝ) {f g : α → Fin n → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x i ↦ c₁ * f x i + c₂ * g x i :=
  measurable_pi_iff.mpr fun i ↦ (measurable_const.mul ((measurable_pi_apply i).comp hf)).add
    (measurable_const.mul ((measurable_pi_apply i).comp hg))

private lemma mPiAddS {α : Type*} [MeasurableSpace α] {n : ℕ} (c : ℝ) {f g : α → Fin n → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x i ↦ f x i + c * g x i := by
  simpa only [one_mul] using mPiLin 1 c hf hg

private lemma mPiMulA {α : Type*} [MeasurableSpace α] {n : ℕ} (c : ℝ) {f g : α → Fin n → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x i ↦ c * f x i + g x i := by
  simpa only [one_mul] using mPiLin c 1 hf hg

/-- Product of shifted unit-variance Gaussians equals additive shift of the zero-mean product. -/
lemma pi_gaussianReal_eq_map_add {n : ℕ} (m : Fin n → ℝ) :
    (Measure.pi fun i ↦ (gaussianReal (m i) 1 : Measure ℝ)) =
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)).map (fun η i ↦ m i + η i) := by
  rw [Measure.pi_map_pi fun _ ↦ (measurable_const_add _).aemeasurable]
  exact congr_arg Measure.pi (funext fun i ↦ by rw [gaussianReal_map_const_add, zero_add])

/-- Measurability of the shifted unit-variance product Gaussian measure map. -/
lemma measurable_pi_gaussianReal {α : Type*} [MeasurableSpace α] (n : ℕ)
    (m : α → Fin n → ℝ) (hm : Measurable m) :
    Measurable fun z : α ↦ Measure.pi fun i ↦ (gaussianReal (m z i) 1 : Measure ℝ) := by
  let κ := (Kernel.prod Kernel.id (Kernel.const α (piG n 1))).map (fun p i ↦ m p.1 i + p.2 i)
  have hf : Measurable fun p : α × (Fin n → ℝ) ↦ fun i ↦ m p.1 i + p.2 i :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp (hm.comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd)
  have heq : (fun z ↦ Measure.pi fun i ↦ (gaussianReal (m z i) 1 : Measure ℝ)) = κ := by
    ext z s hs
    have hm_add : Measurable fun η : Fin n → ℝ ↦ fun i ↦ m z i + η i :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_pi_apply i)
    rw [pi_gaussianReal_eq_map_add (m z), Measure.map_apply hm_add hs, Kernel.map_apply _ hf,
      Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.map_apply hf hs,
      Measure.prod_apply (hf hs), lintegral_dirac' _ (measurable_measure_prodMk_left (hf hs))]
    simp [piG]; rfl
  rw [heq]; exact κ.measurable

/-- `n`-fold memoryless intended-receiver Gaussian channel kernel `Y₁^n | (X₁^n, X₂^n)`. -/
def gaussianReceiverKernelN (n : ℕ) (a : ℝ) :
    Kernel ((Fin n → ℝ) × (Fin n → ℝ)) (Fin n → ℝ) where
  toFun z := Measure.pi fun i ↦ gaussianReal (z.1 i + √a * z.2 i) 1
  measurable' := measurable_pi_gaussianReal n _ (mPiAddS √a measurable_fst measurable_snd)

/-- Pointwise evaluation of `gaussianReceiverKernelN`. -/
@[simp, grind =] theorem gaussianReceiverKernelN_apply (n : ℕ) (a : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : gaussianReceiverKernelN n a z =
      Measure.pi fun i ↦ gaussianReal (z.1 i + √a * z.2 i) 1 := by rfl

/-- Definitional unfolding of `gaussianReceiverKernelN`. -/
theorem gaussianReceiverKernelN_def (n : ℕ) (a : ℝ) : gaussianReceiverKernelN n a =
    { toFun := fun z ↦ Measure.pi fun i ↦ gaussianReal (z.1 i + √a * z.2 i) 1
      measurable' := funext (gaussianReceiverKernelN_apply n a) ▸
        (gaussianReceiverKernelN n a).measurable } := by rfl

/-- `gaussianReceiverKernelN n a` is a Markov kernel. -/
scoped instance instIsMarkovKernelGaussianReceiverKernelN (n : ℕ) (a : ℝ) :
    IsMarkovKernel (gaussianReceiverKernelN n a) :=
  ⟨fun z ↦ by rw [gaussianReceiverKernelN_apply]; infer_instance⟩

/-- `n`-fold memoryless eavesdropper Gaussian channel kernel `Y₂^n | (X₁^n, X₂^n)`. -/
def gaussianEavesdropperKernelN (n : ℕ) (a : ℝ) :
    Kernel ((Fin n → ℝ) × (Fin n → ℝ)) (Fin n → ℝ) where
  toFun z := Measure.pi fun i ↦ gaussianReal (√a * z.1 i + z.2 i) 1
  measurable' := measurable_pi_gaussianReal n _ (mPiMulA √a measurable_fst measurable_snd)

/-- Pointwise evaluation of `gaussianEavesdropperKernelN`. -/
@[simp, grind =] theorem gaussianEavesdropperKernelN_apply (n : ℕ) (a : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : gaussianEavesdropperKernelN n a z =
      Measure.pi fun i ↦ gaussianReal (√a * z.1 i + z.2 i) 1 := by rfl

/-- Definitional unfolding of `gaussianEavesdropperKernelN`. -/
theorem gaussianEavesdropperKernelN_def (n : ℕ) (a : ℝ) : gaussianEavesdropperKernelN n a =
    { toFun := fun z ↦ Measure.pi fun i ↦ gaussianReal (√a * z.1 i + z.2 i) 1
      measurable' := funext (gaussianEavesdropperKernelN_apply n a) ▸
        (gaussianEavesdropperKernelN n a).measurable } := by rfl

/-- `gaussianEavesdropperKernelN n a` is a Markov kernel. -/
scoped instance instIsMarkovKernelGaussianEavesdropperKernelN (n : ℕ) (a : ℝ) :
    IsMarkovKernel (gaussianEavesdropperKernelN n a) :=
  ⟨fun z ↦ by rw [gaussianEavesdropperKernelN_apply]; infer_instance⟩

/-- Block code of blocklength `n` and message size `M` for the symmetric Gaussian WT-HI. -/
@[ext] structure GaussianWTHICode (n M : ℕ) where
  /-- Stochastic encoder distribution on `ℝ^n` for confidential message `w : Fin M`. -/
  encoder₁ : Fin M → Measure (Fin n → ℝ)
  /-- Each conditional encoder law is a probability measure. -/
  encoder₁Prob : ∀ w : Fin M, IsProbabilityMeasure (encoder₁ w)
  /-- Independent stochastic encoder distribution on `ℝ^n` of the helping interferer. -/
  encoder₂ : Measure (Fin n → ℝ)
  /-- The helper encoder law is a probability measure. -/
  encoder₂Prob : IsProbabilityMeasure encoder₂
  /-- Deterministic decoder mapping `Y₁^n` to `Fin M` at the intended receiver. -/
  decoder : (Fin n → ℝ) → Fin M
  /-- Borel measurability of the intended receiver's decoder. -/
  decoderMeasurable : Measurable decoder

/-- Conditional encoder laws of a `GaussianWTHICode` are probability measures. -/
scoped instance instIsProbabilityMeasureGaussianEncoder₁ {n M : ℕ} (C : GaussianWTHICode n M)
    (w : Fin M) : IsProbabilityMeasure (C.encoder₁ w) := C.encoder₁Prob w

/-- Helper encoder law of a `GaussianWTHICode` is a probability measure. -/
scoped instance instIsProbabilityMeasureGaussianEncoder₂ {n M : ℕ} (C : GaussianWTHICode n M) :
    IsProbabilityMeasure C.encoder₂ := C.encoder₂Prob

/-- Average block power constraints (Eq. (16)) for a Gaussian WT-HI code. -/
def SatisfiesPowerConstraint {n M : ℕ} (C : GaussianWTHICode n M) (Pbar₁ Pbar₂ : ℝ) : Prop :=
  (∀ w : Fin M, ∀ k : Fin n, Integrable (fun x₁ : Fin n → ℝ ↦ (x₁ k) ^ 2) (C.encoder₁ w)) ∧
  (∀ k : Fin n, Integrable (fun x₂ : Fin n → ℝ ↦ (x₂ k) ^ 2) C.encoder₂) ∧
  ((M : ℝ)⁻¹ * ∑ w : Fin M, (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ x₁, (x₁ k) ^ 2 ∂(C.encoder₁ w)) ≤
    Pbar₁ ∧ (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ x₂, (x₂ k) ^ 2 ∂C.encoder₂ ≤ Pbar₂

/-- Definitional unfolding of `SatisfiesPowerConstraint`. -/
theorem satisfiesPowerConstraint_def {n M : ℕ} (C : GaussianWTHICode n M) (Pbar₁ Pbar₂ : ℝ) :
    SatisfiesPowerConstraint C Pbar₁ Pbar₂ = ((∀ w : Fin M, ∀ k : Fin n,
      Integrable (fun x₁ : Fin n → ℝ ↦ (x₁ k) ^ 2) (C.encoder₁ w)) ∧
      (∀ k : Fin n, Integrable (fun x₂ : Fin n → ℝ ↦ (x₂ k) ^ 2) C.encoder₂) ∧
      ((M : ℝ)⁻¹ * ∑ w : Fin M, (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ x₁, (x₁ k) ^ 2 ∂(C.encoder₁ w)) ≤
        Pbar₁ ∧ (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ x₂, (x₂ k) ^ 2 ∂C.encoder₂ ≤ Pbar₂) := by rfl

/-- Equivalence characterization of `SatisfiesPowerConstraint`. -/
@[simp, grind =] theorem satisfiesPowerConstraint_iff {n M : ℕ} {C : GaussianWTHICode n M}
    {Pbar₁ Pbar₂ : ℝ} : SatisfiesPowerConstraint C Pbar₁ Pbar₂ ↔ (∀ w : Fin M, ∀ k : Fin n,
      Integrable (fun x₁ : Fin n → ℝ ↦ (x₁ k) ^ 2) (C.encoder₁ w)) ∧
      (∀ k : Fin n, Integrable (fun x₂ : Fin n → ℝ ↦ (x₂ k) ^ 2) C.encoder₂) ∧
      ((M : ℝ)⁻¹ * ∑ w : Fin M, (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ x₁, (x₁ k) ^ 2 ∂(C.encoder₁ w)) ≤
        Pbar₁ ∧ (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ x₂, (x₂ k) ^ 2 ∂C.encoder₂ ≤ Pbar₂ := Iff.rfl

/-- Average probability of decoding error `P_e = (1 / M) ∑_w Pr{g(Y₁^n) ≠ w | w sent}`. -/
def avgBlockErrorGaussianWTHI {n M : ℕ} (a : ℝ) (C : GaussianWTHICode n M) : ℝ :=
  (M : ℝ)⁻¹ * ∑ w : Fin M, ∫ x₁, ∫ x₂,
    (Measure.pi fun i ↦ gaussianReal (x₁ i + √a * x₂ i) 1).real {y₁ | C.decoder y₁ ≠ w}
    ∂C.encoder₂ ∂(C.encoder₁ w)

/-- Definitional unfolding of `avgBlockErrorGaussianWTHI`. -/
theorem avgBlockErrorGaussianWTHI_def {n M : ℕ} (a : ℝ) (C : GaussianWTHICode n M) :
    avgBlockErrorGaussianWTHI a C = (M : ℝ)⁻¹ * ∑ w : Fin M, ∫ x₁, ∫ x₂,
      (Measure.pi fun i ↦ gaussianReal (x₁ i + √a * x₂ i) 1).real {y₁ | C.decoder y₁ ≠ w}
      ∂C.encoder₂ ∂(C.encoder₁ w) := by rfl

/-- Nonnegativity of the average block error probability `avgBlockErrorGaussianWTHI a C`. -/
theorem avgBlockErrorGaussianWTHI_nonneg {n M : ℕ} (a : ℝ) (C : GaussianWTHICode n M) :
    0 ≤ avgBlockErrorGaussianWTHI a C :=
  avgBlockErrorGaussianWTHI_def a C ▸ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg)

/-- Eavesdropper channel output kernel `Y₂^n | W = w` induced by `C`. -/
def codeMessageEavesdropperKernel {n M : ℕ} (a : ℝ) (C : GaussianWTHICode n M) :
    Kernel (Fin M) (Fin n → ℝ) where
  toFun w := gaussianEavesdropperKernelN n a ∘ₘ ((C.encoder₁ w).prod C.encoder₂)
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `codeMessageEavesdropperKernel`. -/
theorem codeMessageEavesdropperKernel_def {n M : ℕ} (a : ℝ) (C : GaussianWTHICode n M) :
    codeMessageEavesdropperKernel a C =
      { toFun := fun w ↦ gaussianEavesdropperKernelN n a ∘ₘ ((C.encoder₁ w).prod C.encoder₂)
        measurable' := Measurable.of_discrete } := by rfl

/-- Pointwise evaluation of `codeMessageEavesdropperKernel`. -/
@[simp, grind =] theorem codeMessageEavesdropperKernel_apply {n M : ℕ} (a : ℝ)
    (C : GaussianWTHICode n M) (w : Fin M) : codeMessageEavesdropperKernel a C w =
      gaussianEavesdropperKernelN n a ∘ₘ ((C.encoder₁ w).prod C.encoder₂) := by rfl

/-- `codeMessageEavesdropperKernel a C` is a Markov kernel. -/
scoped instance instIsMarkovKernelCodeMessageEavesdropperKernel {n M : ℕ} (a : ℝ)
    (C : GaussianWTHICode n M) : IsMarkovKernel (codeMessageEavesdropperKernel a C) :=
  ⟨fun w ↦ by rw [codeMessageEavesdropperKernel_apply]; infer_instance⟩

/-- Joint law of `(W, Y₂^n)` induced by uniform confidential message `W` and code `C`. -/
def codeMessageEavesdropperGaussianMeasure {n M : ℕ} [NeZero M] (a : ℝ)
    (C : GaussianWTHICode n M) : Measure (Fin M × (Fin n → ℝ)) :=
  (PMF.uniformFintype (Fin M)).toMeasure ⊗ₘ codeMessageEavesdropperKernel a C

/-- Definitional unfolding of `codeMessageEavesdropperGaussianMeasure`. -/
theorem codeMessageEavesdropperGaussianMeasure_def {n M : ℕ} [NeZero M] (a : ℝ)
    (C : GaussianWTHICode n M) : codeMessageEavesdropperGaussianMeasure a C =
      (PMF.uniformFintype (Fin M)).toMeasure ⊗ₘ codeMessageEavesdropperKernel a C := by rfl

/-- `codeMessageEavesdropperGaussianMeasure a C` is a probability measure. -/
scoped instance instIsProbabilityMeasureCodeMessageEavesdropper {n M : ℕ} [NeZero M] (a : ℝ)
    (C : GaussianWTHICode n M) :
    IsProbabilityMeasure (codeMessageEavesdropperGaussianMeasure a C) := by
  rw [codeMessageEavesdropperGaussianMeasure_def]; infer_instance

/-- Equivocation rate `(1 / n) (log₂ M - I(W; Y₂^n) / log 2)` (in bits per channel use). -/
def equivocationRateGaussianWTHI {n M : ℕ} [NeZero M] (a : ℝ) (C : GaussianWTHICode n M) : ℝ :=
  (Real.logb 2 (M : ℝ) -
    (mutualInfo (codeMessageEavesdropperGaussianMeasure a C)).toReal / Real.log 2) / (n : ℝ)

/-- Definitional unfolding of `equivocationRateGaussianWTHI`. -/
theorem equivocationRateGaussianWTHI_def {n M : ℕ} [NeZero M] (a : ℝ)
    (C : GaussianWTHICode n M) : equivocationRateGaussianWTHI a C = (Real.logb 2 (M : ℝ) -
      (mutualInfo (codeMessageEavesdropperGaussianMeasure a C)).toReal / Real.log 2) /
        (n : ℝ) := by rfl

/-- Operational achievability of a secrecy rate `R_s ≥ 0` (in bits per channel use). -/
def IsAchievableGaussianSecrecyRate (a Pbar₁ Pbar₂ R_s : ℝ) : Prop :=
  0 ≤ R_s ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (M : ℕ) (_ : NeZero M) (C : GaussianWTHICode n M),
      SatisfiesPowerConstraint C Pbar₁ Pbar₂ ∧ (2 : ℝ) ^ ((n : ℝ) * R_s) ≤ (M : ℝ) ∧
      avgBlockErrorGaussianWTHI a C ≤ ε ∧ R_s - equivocationRateGaussianWTHI a C ≤ ε

/-- Definitional unfolding of `IsAchievableGaussianSecrecyRate`. -/
theorem isAchievableGaussianSecrecyRate_def (a Pbar₁ Pbar₂ R_s : ℝ) :
    IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ R_s = (0 ≤ R_s ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ (M : ℕ) (_ : NeZero M) (C : GaussianWTHICode n M),
        SatisfiesPowerConstraint C Pbar₁ Pbar₂ ∧ (2 : ℝ) ^ ((n : ℝ) * R_s) ≤ (M : ℝ) ∧
        avgBlockErrorGaussianWTHI a C ≤ ε ∧ R_s - equivocationRateGaussianWTHI a C ≤ ε) := by rfl

/-- Equivalence characterization of `IsAchievableGaussianSecrecyRate`. -/
@[simp, grind =] theorem isAchievableGaussianSecrecyRate_iff {a Pbar₁ Pbar₂ R_s : ℝ} :
    IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ R_s ↔ 0 ≤ R_s ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ (M : ℕ) (_ : NeZero M) (C : GaussianWTHICode n M),
        SatisfiesPowerConstraint C Pbar₁ Pbar₂ ∧ (2 : ℝ) ^ ((n : ℝ) * R_s) ≤ (M : ℝ) ∧
        avgBlockErrorGaussianWTHI a C ≤ ε ∧ R_s - equivocationRateGaussianWTHI a C ≤ ε := Iff.rfl

private lemma lintegral_unifF_ofReal {K : ℕ} [NeZero K] {f : Fin K → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∫⁻ i, ENNReal.ofReal (f i) ∂unifF K) = ENNReal.ofReal ((K : ℝ)⁻¹ * ∑ i : Fin K, f i) := by
  have ht (i : Fin K) : ENNReal.ofReal (f i) * unifF K {i} = ENNReal.ofReal ((K : ℝ)⁻¹ * f i) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), PMF.uniformFintype_apply,
      Fintype.card_fin, mul_comm, ← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_inv_of_pos natPos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr natPos.le)]
  rw [lintegral_fintype]; simp_rw [ht, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (inv_nonneg.mpr natPos.le) (hf i), ← Finset.mul_sum]

/-- Zero secrecy rate `R_s = 0` is achievable for every `a : ℝ`, `Pbar₁ ≥ 0`, `Pbar₂ ≥ 0`. -/
theorem isAchievableGaussianSecrecyRate_zero {a Pbar₁ Pbar₂ : ℝ}
    (hP₁ : 0 ≤ Pbar₁) (hP₂ : 0 ≤ Pbar₂) : IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ 0 := by
  refine ⟨le_rfl, fun ε hε ↦ ⟨1, fun n _ ↦ ?_⟩⟩
  let C : GaussianWTHICode n 1 := ⟨fun _ ↦ .dirac 0, fun _ ↦ inferInstance, .dirac 0,
    inferInstance, fun _ ↦ 0, measurable_const⟩
  have hmi : mutualInfo (codeMessageEavesdropperGaussianMeasure a C) = 0 := by
    rw [codeMessageEavesdropperGaussianMeasure_def, show codeMessageEavesdropperKernel a C =
      Kernel.const (Fin 1) (codeMessageEavesdropperKernel a C 0) from by ext w : 1; rw [
        Subsingleton.elim w 0, Kernel.const_apply], Measure.compProd_const]
    exact mutualInfo_prod _ _
  refine ⟨1, inferInstance, C, satisfiesPowerConstraint_iff.mpr ⟨fun _ _ ↦ integrable_dirac
    (by simp), fun _ ↦ integrable_dirac (by simp), by simp [C, hP₁], by simp [C, hP₂]⟩, by simp,
    by rw [avgBlockErrorGaussianWTHI_def]; simp [C, Subsingleton.elim _ (0 : Fin 1), hε.le],
    by rw [equivocationRateGaussianWTHI_def, hmi]; simp; linarith⟩

private def codeReceiverKernel {n M : ℕ} (a : ℝ) (C : GaussianWTHICode n M) :
    Kernel (Fin M) (Fin n → ℝ) :=
  ⟨fun w ↦ gaussianReceiverKernelN n a ∘ₘ ((C.encoder₁ w).prod C.encoder₂), Measurable.of_discrete⟩

private instance instIsMarkovKernelCodeReceiverKernel {n M : ℕ} (a : ℝ)
    (C : GaussianWTHICode n M) : IsMarkovKernel (codeReceiverKernel a C) :=
  ⟨fun _ ↦ by dsimp [codeReceiverKernel]; infer_instance⟩

private lemma gaussianReceiverCodeJoint_mutualInfo_le {n M : ℕ} [NeZero M] {a Pbar₁ Pbar₂ : ℝ}
    (ha : 0 ≤ a) (C : GaussianWTHICode n M) (hpow : SatisfiesPowerConstraint C Pbar₁ Pbar₂) :
    mutualInfo (unifF M ⊗ₘ codeReceiverKernel a C) ≤
      ENNReal.ofReal ((n : ℝ) * (Pbar₁ + a * Pbar₂)) := by
  let ν₀ := piG n 1
  have hle_kl : mutualInfo (unifF M ⊗ₘ codeReceiverKernel a C) ≤
      ∫⁻ w, klDiv (codeReceiverKernel a C w) ν₀ ∂unifF M := by
    refine (mutualInfo_le_klDiv_fst_prod _ ν₀).trans_eq ?_
    rw [Measure.fst_compProd, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    simp_rw [Kernel.const_apply]
  rw [satisfiesPowerConstraint_iff] at hpow; rcases hpow with ⟨hint₁, hint₂, hP₁, hP₂⟩
  have hbound (w : Fin M) : klDiv (codeReceiverKernel a C w) ν₀ ≤ ENNReal.ofReal (∑ i : Fin n,
      (∫ x₁, (x₁ i) ^ 2 ∂(C.encoder₁ w)) + a * ∑ i : Fin n, ∫ x₂, (x₂ i) ^ 2 ∂C.encoder₂) := by
    let μ₁₂ := (C.encoder₁ w).prod C.encoder₂
    let term (i : Fin n) (z : (Fin n → ℝ) × (Fin n → ℝ)) := (z.1 i) ^ 2 + a * (z.2 i) ^ 2
    have hi (i) : Integrable (term i) μ₁₂ :=
      ((hint₁ w i).comp_fst C.encoder₂).add (((hint₂ i).comp_snd (C.encoder₁ w)).const_mul a)
    have hterm (i) : ∫ z, term i z ∂μ₁₂ =
        (∫ x₁, (x₁ i) ^ 2 ∂(C.encoder₁ w)) + a * ∫ x₂, (x₂ i) ^ 2 ∂C.encoder₂ := by
      rw [integral_add ((hint₁ w i).comp_fst C.encoder₂) (((hint₂ i).comp_snd
          (C.encoder₁ w)).const_mul a), integral_prod _ ((hint₁ w i).comp_fst C.encoder₂),
        integral_prod_symm _ (((hint₂ i).comp_snd (C.encoder₁ w)).const_mul a)]
      simp [integral_const, probReal_univ, integral_const_mul]
    calc klDiv (codeReceiverKernel a C w) ν₀
        ≤ klDiv (μ₁₂ ⊗ₘ gaussianReceiverKernelN n a) (μ₁₂ ⊗ₘ Kernel.const _ ν₀) := by
          nth_rw 1 [show codeReceiverKernel a C w = (μ₁₂ ⊗ₘ gaussianReceiverKernelN n a).snd from
            by rw [Measure.snd_compProd]; rfl, show ν₀ = (μ₁₂ ⊗ₘ Kernel.const _ ν₀).snd from by
            rw [Measure.compProd_const, Measure.snd_prod]]
          exact klDiv_map_le _ _ measurable_snd
      _ = ∫⁻ z, klDiv (gaussianReceiverKernelN n a z) ν₀ ∂μ₁₂ := by
          rw [TauCeti.klDiv_compProd_right]; simp_rw [Kernel.const_apply]
      _ = ∫⁻ z, ENNReal.ofReal (2⁻¹ * ∑ i : Fin n, (z.1 i + √a * z.2 i) ^ 2) ∂μ₁₂ :=
          lintegral_congr fun z ↦ by
            rw [gaussianReceiverKernelN_apply, show ν₀ = Measure.pi fun _ : Fin n ↦
              (gaussianReal 0 1 : Measure ℝ) by simp [ν₀, piG], klDiv_pi_gaussianReal _ _
              (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)]; simp
      _ ≤ ∫⁻ z, ENNReal.ofReal (∑ i : Fin n, term i z) ∂μ₁₂ := lintegral_mono fun z ↦
          ENNReal.ofReal_le_ofReal (by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
            have : (√a * z.2 i) ^ 2 = a * (z.2 i) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha]
            dsimp [term]; nlinarith [sq_nonneg (z.1 i - √a * z.2 i)])
      _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ ↦ hi i)
            (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _)
              (mul_nonneg ha (sq_nonneg _))), integral_finsetSum (f := term) _ fun i _ ↦ hi i]
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine hle_kl.trans ((lintegral_mono hbound).trans (by
    rw [lintegral_unifF_ofReal fun _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg ha (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (M : ℝ)⁻¹ * ∑ w : Fin M, ∑ i : Fin n, ∫ x₁, (x₁ i) ^ 2 ∂(C.encoder₁ w) ≤
        (n : ℝ) * Pbar₁ := by
      rw [Finset.sum_congr rfl fun w _ ↦ show ∑ i, ∫ x₁, (x₁ i) ^ 2 ∂(C.encoder₁ w) = (n : ℝ) *
        ((n : ℝ)⁻¹ * ∑ i, ∫ x₁, (x₁ i) ^ 2 ∂(C.encoder₁ w)) from by field_simp [hn_pos.ne'],
        ← Finset.mul_sum]; nlinarith
    have hP₂' := mul_le_mul_of_nonneg_left hP₂ hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hP₂'
    rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (natPos (K := M)).ne', one_mul]
    nlinarith))

/-- The set of operationally achievable Gaussian secrecy rates is bounded above. -/
theorem bddAbove_isAchievableGaussianSecrecyRate {a Pbar₁ Pbar₂ : ℝ} (ha : 0 ≤ a)
    (hP₁ : 0 ≤ Pbar₁) (hP₂ : 0 ≤ Pbar₂) :
    BddAbove {R : ℝ | IsAchievableGaussianSecrecyRate a Pbar₁ Pbar₂ R} := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨max 0 ((4 / 3 : ℝ) * ((Pbar₁ + a * Pbar₂ + 1) / Real.log 2) + 1), fun R hR ↦ ?_⟩
  rcases le_or_gt R 0 with hR0 | hR_pos; · exact hR0.trans (le_max_left _ _)
  rw [Set.mem_ofPred_eq, isAchievableGaussianSecrecyRate_iff] at hR
  obtain ⟨N₀, hN₀⟩ := hR.2 (1 / 4) (by norm_num)
  set n : ℕ := max N₀ ⌈1 / R + 1⌉₊ + 1; have hn_pos : 0 < n := by omega
  obtain ⟨M, _, C, hpow, hMpow, herr, _⟩ := hN₀ n (by omega)
  have hnR_gt1 : 1 < (n : ℝ) * R := by
    have : 1 / R + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    nlinarith [mul_div_cancel₀ (1 : ℝ) hR_pos.ne']
  have hM2 : (2 : ℝ) ≤ M := by
    simpa [Real.rpow_one] using
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hnR_gt1).le.trans hMpow
  let ρ₁ := unifF M ⊗ₘ codeReceiverKernel a C; let ρ_dec := ρ₁.map (Prod.map id C.decoder)
  have hunif (w : Fin M) : ρ_dec.map Prod.fst {w} = (Fintype.card (Fin M) : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_map measurable_fst (measurable_id.prodMap C.decoderMeasurable),
      show Prod.fst ∘ Prod.map id C.decoder = Prod.fst from rfl, ← Measure.fst,
      Measure.fst_compProd, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w),
      PMF.uniformFintype_apply, Fintype.card_fin]
  have hfano := condEntropyRVReal_sub_log_two_le_mul_error (X := Fin M) (Y := Fin M)
    (P := ρ_dec) (by rw [Fintype.card_fin]; exact_mod_cast (by linarith : (2 : ℝ) ≤ M))
    measurable_fst.aemeasurable measurable_snd.aemeasurable (gHat := id) measurable_id
  have herr_eq : ρ_dec.real {z : Fin M × Fin M | z.2 ≠ z.1} = avgBlockErrorGaussianWTHI a C := by
    have hpre : (Prod.map id C.decoder) ⁻¹' {z : Fin M × Fin M | z.2 ≠ z.1} =
        {z : Fin M × (Fin n → ℝ) | C.decoder z.2 ≠ z.1} := by ext; simp
    rw [Measure.real, Measure.map_apply (measurable_id.prodMap C.decoderMeasurable)
      MeasurableSet.of_discrete, hpre, Measure.compProd_apply (hpre ▸
        MeasurableSet.of_discrete.preimage (measurable_id.prodMap C.decoderMeasurable)),
      avgBlockErrorGaussianWTHI_def, lintegral_fintype, ENNReal.toReal_sum fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w), PMF.uniformFintype_apply,
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]
    congr 1; have hmw := (measurableSet_singleton w).compl.preimage C.decoderMeasurable
    have hint_g : Integrable (fun z ↦ (gaussianReceiverKernelN n a z).real
        {y₁ | C.decoder y₁ ≠ w}) ((C.encoder₁ w).prod C.encoder₂) :=
      Integrable.of_bound (Kernel.measurable_coe _ hmw).ennreal_toReal.aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ (Real.norm_of_nonneg measureReal_nonneg).trans_le
          ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
    change ((gaussianReceiverKernelN n a ∘ₘ ((C.encoder₁ w).prod C.encoder₂))
      (C.decoder ⁻¹' {w}ᶜ)).toReal = _
    rw [Measure.bind_apply hmw (Kernel.aemeasurable _), ← integral_toReal
      (Kernel.measurable_coe _ hmw).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
    simp only [← measureReal_def]
    change ∫ z, (gaussianReceiverKernelN n a z).real {y₁ | C.decoder y₁ ≠ w}
      ∂((C.encoder₁ w).prod C.encoder₂) = _
    rw [integral_prod _ hint_g]
    simp_rw [gaussianReceiverKernelN_apply]
  have hmi_ub := gaussianReceiverCodeJoint_mutualInfo_le ha C hpow
  have hdpi : (mutualInfo ρ_dec).toReal ≤ (n : ℝ) * (Pbar₁ + a * Pbar₂) :=
    (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmi_ub)
      (mutualInfo_map_prodMap_le ρ₁ measurable_id C.decoderMeasurable)).trans
      (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg n)
        (add_nonneg hP₁ (mul_nonneg ha hP₂))) hmi_ub)
  have hsub := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    (U := (Prod.fst : Fin M × Fin M → Fin M)) (V := Prod.snd) (P := ρ_dec)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  rw [mutualInfoRV_def, show (fun z : Fin M × Fin M ↦ (z.1, z.2)) = id from rfl, Measure.map_id,
    shannonEntropyRVReal_def, (shannonEntropyReal_eq_log_card_iff (ρ_dec.map Prod.fst)).2 hunif,
    Fintype.card_fin] at hsub; simp only [id_eq] at hfano
  rw [show condEntropyRVReal (Prod.fst : Fin M × Fin M → Fin M) Prod.snd ρ_dec =
      Real.log (M : ℝ) - (mutualInfo ρ_dec).toReal by linarith,
    herr_eq, Fintype.card_fin] at hfano
  have hlogM_lb : (n : ℝ) * R * Real.log 2 ≤ Real.log (M : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hMpow
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have herr_mul : avgBlockErrorGaussianWTHI a C * Real.log ((M : ℝ) - 1) ≤
      (1 / 4 : ℝ) * Real.log (M : ℝ) :=
    (mul_le_mul_of_nonneg_right herr (Real.log_nonneg (by linarith))).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by norm_num))
  have hlt1 : Real.log 2 < 1 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num)
      (show (2 : ℝ) < Real.exp 1 by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have h_div : (3 / 4 : ℝ) * R ≤ (Pbar₁ + a * Pbar₂ + 1) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; nlinarith [hlt1.le.trans (by exact_mod_cast hn_pos : (1 : ℝ) ≤ n)]
  exact (by linarith : R ≤ (4 / 3 : ℝ) * ((Pbar₁ + a * Pbar₂ + 1) / Real.log 2) + 1).trans
    (le_max_right _ _)

end GaussianOperational

end Papers.arxiv_0804_1382

end
