module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Chung, S. Sridharan, S. Vishwanath, C.
   S. Hwang, "On the Capacity of Partially Cognitive Radios", arXiv:0812.4985 (v1),
   https://arxiv.org/abs/0812.4985. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_0812_4985.Defs

/-!
# Operational Gaussian Partially Cognitive Radio Channel Coding Model

Formalizes the operational Gaussian partially cognitive radio channel coding model of
Section II.B (`ISIT_ver.tex:79-95`) of G. Chung, S. Sridharan, S. Vishwanath, and C. S. Hwang,
*"On the Capacity of Partially Cognitive Radios"*, `arXiv:0812.4985v1`, under standard Lean axioms.

## Main declarations

- **Noise and code probability measures**: `gaussNoiseMeasure`, `gaussCodeMeasure`, and their
  `IsProbabilityMeasure` instances.
- **Channel random variables**: `gaussMsgW₀`, `gaussMsgW₀_def`, `gaussMsgW₁`, `gaussMsgW₁_def`,
  `gaussMsgW₂`, `gaussMsgW₂_def`, `gaussNoiseZ₁Vec`, `gaussNoiseZ₁Vec_def`, `gaussNoiseZ₂Vec`,
  `gaussNoiseZ₂Vec_def`, `gaussTxX₁Vec`, `gaussTxX₂Vec`, `gaussTxX₁`, `gaussTxX₂`, `gaussRxY₁Vec`,
  `gaussRxY₂Vec`, `gaussRxY₁`, `gaussRxY₂`.
- **Power constraints and error probabilities**: `HasGaussianCodePower`,
  `hasBoundedBlockPower_gaussTxX₁_iff`, `hasBoundedBlockPower_gaussTxX₂_iff`,
  `gaussErrProb₀`, `gaussErrProb₁`, `gaussErrProb₂`, `gaussErrProb₀_eq_avg`,
  `gaussErrProb₁_eq_avg`, `gaussErrProb₂_eq_avg`.
- **Operational achievability and capacity region**: `IsAchievableGaussianBaseRate`,
  `IsAchievableGaussianRate`, `gaussianBaseCapacityRegion`, `gaussianCapacityRegion`,
  `isClosed_gaussianBaseCapacityRegion`, `isClosed_gaussianCapacityRegion`,
  `isAchievableGaussianBaseRate_mono`, `gaussianCapacityRegion_eq_inter`,
  `zero_mem_gaussianBaseCapacityRegion`, `zero_mem_gaussianCapacityRegion`,
  `concatCode`, `convex_isAchievableGaussianBaseRate`, `convex_gaussianBaseCapacityRegion`,
  `convex_gaussianCapacityRegion`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0812_4985

/-! ### 1. Sample Space and Probability Measures -/

section GaussianMeasures

/-- Independent standard Gaussian noise measure $\mathcal{N}(0, 1)^{\otimes n}$ on
$\mathbb{R}^n$. -/
def gaussNoiseMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

theorem gaussNoiseMeasure_def (n : ℕ) :
    gaussNoiseMeasure n = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureGaussNoiseMeasure (n : ℕ) :
    IsProbabilityMeasure (gaussNoiseMeasure n) := by
  rw [gaussNoiseMeasure_def]; infer_instance

/-- Joint probability measure on uniform independent message triples $(W_0, W_1, W_2)$ and
independent i.i.d. $\mathcal{N}(0, 1)$ noise vectors $(Z_1^n, Z_2^n)$ for a Gaussian partially
cognitive block code of length $n$. -/
def gaussCodeMeasure (M₀ M₁ M₂ n : ℕ) [NeZero M₀] [NeZero M₁] [NeZero M₂] :
    Measure ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :=
  (PMF.uniformFintype (Fin M₀ × Fin M₁ × Fin M₂)).toMeasure.prod
    ((gaussNoiseMeasure n).prod (gaussNoiseMeasure n))

theorem gaussCodeMeasure_def (M₀ M₁ M₂ n : ℕ) [NeZero M₀] [NeZero M₁] [NeZero M₂] :
    gaussCodeMeasure M₀ M₁ M₂ n =
      (PMF.uniformFintype (Fin M₀ × Fin M₁ × Fin M₂)).toMeasure.prod
        ((gaussNoiseMeasure n).prod (gaussNoiseMeasure n)) := by rfl

instance instIsProbabilityMeasureGaussCodeMeasure (M₀ M₁ M₂ n : ℕ)
    [NeZero M₀] [NeZero M₁] [NeZero M₂] :
    IsProbabilityMeasure (gaussCodeMeasure M₀ M₁ M₂ n) := by
  rw [gaussCodeMeasure_def]; infer_instance

end GaussianMeasures

/-! ### 2. Channel Random Variables -/

section GaussianRandomVariables

variable {M₀ M₁ M₂ n : ℕ}

/-- Common message random variable $W_0$ on the Gaussian channel sample space. -/
def gaussMsgW₀ (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : Fin M₀ := ω.1.1
theorem gaussMsgW₀_def :
    gaussMsgW₀ (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) (n := n) = fun ω ↦ ω.1.1 := by rfl
@[simp, grind =] theorem gaussMsgW₀_apply
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : gaussMsgW₀ ω = ω.1.1 := by rfl

/-- Legitimate private message random variable $W_1$ on the Gaussian channel sample space. -/
def gaussMsgW₁ (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : Fin M₁ := ω.1.2.1
theorem gaussMsgW₁_def :
    gaussMsgW₁ (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) (n := n) = fun ω ↦ ω.1.2.1 := by rfl
@[simp, grind =] theorem gaussMsgW₁_apply
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : gaussMsgW₁ ω = ω.1.2.1 := by rfl

/-- Cognitive private message random variable $W_2$ on the Gaussian channel sample space. -/
def gaussMsgW₂ (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : Fin M₂ := ω.1.2.2
theorem gaussMsgW₂_def :
    gaussMsgW₂ (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) (n := n) = fun ω ↦ ω.1.2.2 := by rfl
@[simp, grind =] theorem gaussMsgW₂_apply
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : gaussMsgW₂ ω = ω.1.2.2 := by rfl

/-- Additive white Gaussian noise vector $Z_1^n$ at Receiver 1. -/
def gaussNoiseZ₁Vec (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    Fin n → ℝ := ω.2.1
theorem gaussNoiseZ₁Vec_def :
    gaussNoiseZ₁Vec (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) (n := n) = fun ω ↦ ω.2.1 := by rfl
@[simp, grind =] theorem gaussNoiseZ₁Vec_apply
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    gaussNoiseZ₁Vec ω = ω.2.1 := by rfl

/-- Additive white Gaussian noise vector $Z_2^n$ at Receiver 2. -/
def gaussNoiseZ₂Vec (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    Fin n → ℝ := ω.2.2
theorem gaussNoiseZ₂Vec_def :
    gaussNoiseZ₂Vec (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) (n := n) = fun ω ↦ ω.2.2 := by rfl
@[simp, grind =] theorem gaussNoiseZ₂Vec_apply
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    gaussNoiseZ₂Vec ω = ω.2.2 := by rfl

/-- Transmitter 1's encoded block codeword $X_1^n = \mathrm{enc}_1(W_0, W_1)$. -/
def gaussTxX₁Vec (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  C.enc₁ (ω.1.1, ω.1.2.1)
theorem gaussTxX₁Vec_def (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) :
    gaussTxX₁Vec C = fun ω ↦ C.enc₁ (ω.1.1, ω.1.2.1) := by rfl
@[simp, grind =] theorem gaussTxX₁Vec_apply (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    gaussTxX₁Vec C ω = C.enc₁ (ω.1.1, ω.1.2.1) := by rfl

/-- Transmitter 2's encoded block codeword $X_2^n = \mathrm{enc}_2(W_0, W_2)$. -/
def gaussTxX₂Vec (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  C.enc₂ (ω.1.1, ω.1.2.2)
theorem gaussTxX₂Vec_def (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) :
    gaussTxX₂Vec C = fun ω ↦ C.enc₂ (ω.1.1, ω.1.2.2) := by rfl
@[simp, grind =] theorem gaussTxX₂Vec_apply (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    gaussTxX₂Vec C ω = C.enc₂ (ω.1.1, ω.1.2.2) := by rfl

/-- Transmitter 1's $i$-th channel input $X_{1,i}$. -/
def gaussTxX₁ (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  C.enc₁ (ω.1.1, ω.1.2.1) i
theorem gaussTxX₁_def (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n) :
    gaussTxX₁ C i = fun ω ↦ C.enc₁ (ω.1.1, ω.1.2.1) i := by rfl
@[simp, grind =] theorem gaussTxX₁_apply (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    gaussTxX₁ C i ω = C.enc₁ (ω.1.1, ω.1.2.1) i := by rfl

/-- Transmitter 2's $i$-th channel input $X_{2,i}$. -/
def gaussTxX₂ (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  C.enc₂ (ω.1.1, ω.1.2.2) i
theorem gaussTxX₂_def (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n) :
    gaussTxX₂ C i = fun ω ↦ C.enc₂ (ω.1.1, ω.1.2.2) i := by rfl
@[simp, grind =] theorem gaussTxX₂_apply (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    gaussTxX₂ C i ω = C.enc₂ (ω.1.1, ω.1.2.2) i := by rfl

/-- Receiver 1's $n$-letter Gaussian channel output vector
$Y_{1,i} = X_{1,i} + b X_{2,i} + Z_{1,i}$. -/
def gaussRxY₁Vec (b : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ gaussianChannelY₁ b (gaussTxX₁ C i ω) (gaussTxX₂ C i ω) (ω.2.1 i)
theorem gaussRxY₁Vec_def (b : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    gaussRxY₁Vec b C ω =
      fun i ↦ gaussianChannelY₁ b (gaussTxX₁ C i ω) (gaussTxX₂ C i ω) (ω.2.1 i) := by rfl
@[simp, grind =] theorem gaussRxY₁Vec_apply (b : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    gaussRxY₁Vec b C ω i =
      gaussianChannelY₁ b (gaussTxX₁ C i ω) (gaussTxX₂ C i ω) (ω.2.1 i) := by rfl

/-- Receiver 2's $n$-letter Gaussian channel output vector
$Y_{2,i} = a X_{1,i} + X_{2,i} + Z_{2,i}$. -/
def gaussRxY₂Vec (a : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ gaussianChannelY₂ a (gaussTxX₁ C i ω) (gaussTxX₂ C i ω) (ω.2.2 i)
theorem gaussRxY₂Vec_def (a : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    gaussRxY₂Vec a C ω =
      fun i ↦ gaussianChannelY₂ a (gaussTxX₁ C i ω) (gaussTxX₂ C i ω) (ω.2.2 i) := by rfl
@[simp, grind =] theorem gaussRxY₂Vec_apply (a : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    gaussRxY₂Vec a C ω i =
      gaussianChannelY₂ a (gaussTxX₁ C i ω) (gaussTxX₂ C i ω) (ω.2.2 i) := by rfl

/-- Receiver 1's $i$-th channel output $Y_{1,i}$. -/
def gaussRxY₁ (b : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  gaussRxY₁Vec b C ω i
theorem gaussRxY₁_def (b : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n) :
    gaussRxY₁ b C i = fun ω ↦ gaussRxY₁Vec b C ω i := by rfl
@[simp, grind =] theorem gaussRxY₁_apply (b : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (i : Fin n) (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    gaussRxY₁ b C i ω = gaussRxY₁Vec b C ω i := by rfl

/-- Receiver 2's $i$-th channel output $Y_{2,i}$. -/
def gaussRxY₂ (a : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  gaussRxY₂Vec a C ω i
theorem gaussRxY₂_def (a : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n) :
    gaussRxY₂ a C i = fun ω ↦ gaussRxY₂Vec a C ω i := by rfl
@[simp, grind =] theorem gaussRxY₂_apply (a : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ)
    (i : Fin n) (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ)) :
    gaussRxY₂ a C i ω = gaussRxY₂Vec a C ω i := by rfl

end GaussianRandomVariables

/-! ### 3. Power Constraints and Error Probabilities -/

section PowerAndError

variable {M₀ M₁ M₂ n : ℕ}

/-- Combined average block power constraints for both transmitters of a Gaussian partially
cognitive code $C$. -/
def HasGaussianCodePower [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (P₁ P₂ : ℝ) : Prop :=
  HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₁ C) P₁ ∧
    HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₂ C) P₂

theorem hasGaussianCodePower_def [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (P₁ P₂ : ℝ) :
    HasGaussianCodePower C P₁ P₂ =
      (HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₁ C) P₁ ∧
        HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₂ C) P₂) := by rfl

@[simp, grind =]
theorem hasGaussianCodePower_iff [NeZero M₀] [NeZero M₁] [NeZero M₂]
    {C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ} {P₁ P₂ : ℝ} :
    HasGaussianCodePower C P₁ P₂ ↔
      HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₁ C) P₁ ∧
        HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₂ C) P₂ := by exact Iff.rfl

private theorem integral_msg_fn [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (f : Fin M₀ × Fin M₁ × Fin M₂ → ℝ) :
    ∫ ω, f ω.1 ∂(gaussCodeMeasure M₀ M₁ M₂ n) =
      ((M₀ * M₁ * M₂ : ℕ) : ℝ)⁻¹ * ∑ w : Fin M₀ × Fin M₁ × Fin M₂, f w := by
  have hfst : (gaussCodeMeasure M₀ M₁ M₂ n).map Prod.fst =
      (PMF.uniformFintype (Fin M₀ × Fin M₁ × Fin M₂)).toMeasure := by
    rw [gaussCodeMeasure_def, ← Measure.fst, Measure.fst_prod]
  have hmap : ∫ ω, f ω.1 ∂(gaussCodeMeasure M₀ M₁ M₂ n) =
      ∫ w, f w ∂((gaussCodeMeasure M₀ M₁ M₂ n).map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable (measurable_of_finite f).aestronglyMeasurable).symm
  rw [hmap, hfst, integral_fintype Integrable.of_finite]
  have hcard : Fintype.card (Fin M₀ × Fin M₁ × Fin M₂) = M₀ * M₁ * M₂ := by simp [mul_assoc]
  have hmeas : ∀ w : Fin M₀ × Fin M₁ × Fin M₂,
      (PMF.uniformFintype (Fin M₀ × Fin M₁ × Fin M₂)).toMeasure.real {w} =
        ((M₀ * M₁ * M₂ : ℕ) : ℝ)⁻¹ := fun w ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w),
      PMF.uniformFintype_apply, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [smul_eq_mul, hmeas, ← Finset.mul_sum]

/-- Explicit finite-average formula for Transmitter 1's $i$-th symbol second moment
$\mathbb{E}[X_{1,i}^2]$. -/
theorem integral_gaussTxX₁_sq [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n) :
    ∫ ω, (gaussTxX₁ C i ω) ^ 2 ∂(gaussCodeMeasure M₀ M₁ M₂ n) =
      (∑ w : Fin M₀ × Fin M₁, (C.enc₁ w i) ^ 2) / ((M₀ * M₁ : ℕ) : ℝ) := by
  have h := integral_msg_fn (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) (n := n)
    (fun w ↦ (C.enc₁ (w.1, w.2.1) i) ^ 2)
  change ∫ ω, (C.enc₁ (ω.1.1, ω.1.2.1) i) ^ 2 ∂(gaussCodeMeasure M₀ M₁ M₂ n) = _
  rw [h]
  have hsum : ∑ w : Fin M₀ × Fin M₁ × Fin M₂, (C.enc₁ (w.1, w.2.1) i) ^ 2 =
      (M₂ : ℝ) * ∑ w : Fin M₀ × Fin M₁, (C.enc₁ w i) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hM₂ : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₂)
  rw [hsum, Nat.cast_mul]; field_simp [hM₂]

/-- Explicit finite-average formula for Transmitter 2's $i$-th symbol second moment
$\mathbb{E}[X_{2,i}^2]$. -/
theorem integral_gaussTxX₂_sq [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (i : Fin n) :
    ∫ ω, (gaussTxX₂ C i ω) ^ 2 ∂(gaussCodeMeasure M₀ M₁ M₂ n) =
      (∑ w : Fin M₀ × Fin M₂, (C.enc₂ w i) ^ 2) / ((M₀ * M₂ : ℕ) : ℝ) := by
  have h := integral_msg_fn (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) (n := n)
    (fun w ↦ (C.enc₂ (w.1, w.2.2) i) ^ 2)
  change ∫ ω, (C.enc₂ (ω.1.1, ω.1.2.2) i) ^ 2 ∂(gaussCodeMeasure M₀ M₁ M₂ n) = _
  rw [h]
  have hsum : ∑ w : Fin M₀ × Fin M₁ × Fin M₂, (C.enc₂ (w.1, w.2.2) i) ^ 2 =
      (M₁ : ℝ) * ∑ w : Fin M₀ × Fin M₂, (C.enc₂ w i) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hM₁ : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
  rw [hsum, show ((M₀ * M₁ * M₂ : ℕ) : ℝ) = (M₁ : ℝ) * ((M₀ * M₂ : ℕ) : ℝ) by push_cast; ring]
  field_simp [hM₁]

/-- Explicit finite-average characterization of Transmitter 1's Gaussian block power constraint. -/
theorem hasBoundedBlockPower_gaussTxX₁_iff [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (P₁ : ℝ) :
    HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₁ C) P₁ ↔
      (∑ w : Fin M₀ × Fin M₁, ∑ i : Fin n, (C.enc₁ w i) ^ 2) /
        (((M₀ * M₁ : ℕ) : ℝ) * (n : ℝ)) ≤ P₁ := by
  rw [hasBoundedBlockPower_iff]
  simp_rw [integral_gaussTxX₁_sq, ← Finset.sum_div]
  rw [Finset.sum_comm, div_div]

/-- Explicit finite-average characterization of Transmitter 2's Gaussian block power constraint. -/
theorem hasBoundedBlockPower_gaussTxX₂_iff [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (P₂ : ℝ) :
    HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₂ C) P₂ ↔
      (∑ w : Fin M₀ × Fin M₂, ∑ i : Fin n, (C.enc₂ w i) ^ 2) /
        (((M₀ * M₂ : ℕ) : ℝ) * (n : ℝ)) ≤ P₂ := by
  rw [hasBoundedBlockPower_iff]
  simp_rw [integral_gaussTxX₂_sq, ← Finset.sum_div]
  rw [Finset.sum_comm, div_div]

/-- Average probability of decoding error $P_{e,0} = \mathbb{P}(\hat{W}_0 \neq W_0)$ at
Receiver 1 for the Gaussian partially cognitive channel. -/
def gaussErrProb₀ [NeZero M₀] [NeZero M₁] [NeZero M₂] (b : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) : ℝ :=
  (gaussCodeMeasure M₀ M₁ M₂ n).real {ω | (C.dec₁ (gaussRxY₁Vec b C ω)).1 ≠ gaussMsgW₀ ω}

theorem gaussErrProb₀_def [NeZero M₀] [NeZero M₁] [NeZero M₂] (b : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) :
    gaussErrProb₀ b C =
      (gaussCodeMeasure M₀ M₁ M₂ n).real
        {ω | (C.dec₁ (gaussRxY₁Vec b C ω)).1 ≠ gaussMsgW₀ ω} := by rfl

/-- Average probability of decoding error $P_{e,1} = \mathbb{P}(\hat{W}_1 \neq W_1)$ at
Receiver 1 for the Gaussian partially cognitive channel. -/
def gaussErrProb₁ [NeZero M₀] [NeZero M₁] [NeZero M₂] (b : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) : ℝ :=
  (gaussCodeMeasure M₀ M₁ M₂ n).real {ω | (C.dec₁ (gaussRxY₁Vec b C ω)).2 ≠ gaussMsgW₁ ω}

theorem gaussErrProb₁_def [NeZero M₀] [NeZero M₁] [NeZero M₂] (b : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) :
    gaussErrProb₁ b C =
      (gaussCodeMeasure M₀ M₁ M₂ n).real
        {ω | (C.dec₁ (gaussRxY₁Vec b C ω)).2 ≠ gaussMsgW₁ ω} := by rfl

/-- Average probability of decoding error $P_{e,2} = \mathbb{P}(\hat{W}_2 \neq W_2)$ at
Receiver 2 for the Gaussian partially cognitive channel. -/
def gaussErrProb₂ [NeZero M₀] [NeZero M₁] [NeZero M₂] (a : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) : ℝ :=
  (gaussCodeMeasure M₀ M₁ M₂ n).real {ω | C.dec₂ (gaussRxY₂Vec a C ω) ≠ gaussMsgW₂ ω}

theorem gaussErrProb₂_def [NeZero M₀] [NeZero M₁] [NeZero M₂] (a : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) :
    gaussErrProb₂ a C =
      (gaussCodeMeasure M₀ M₁ M₂ n).real
        {ω | C.dec₂ (gaussRxY₂Vec a C ω) ≠ gaussMsgW₂ ω} := by rfl

private theorem measurableSet_ne_discrete {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] [MeasurableSingletonClass β] {f g : α → β}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x ≠ g x} :=
  (hf.prodMk hg) (Set.to_countable {p : β × β | p.1 ≠ p.2}).measurableSet

private theorem measurable_gaussRxY₁Vec (b : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) :
    Measurable (gaussRxY₁Vec b C) := by
  refine Measurable.of_eval fun i ↦ ?_
  have h1 : Measurable (fun ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      C.enc₁ (ω.1.1, ω.1.2.1) i) :=
    (measurable_of_finite fun w : Fin M₀ × Fin M₁ × Fin M₂ ↦ C.enc₁ (w.1, w.2.1) i).comp
      measurable_fst
  have h2 : Measurable (fun ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      C.enc₂ (ω.1.1, ω.1.2.2) i) :=
    (measurable_of_finite fun w : Fin M₀ × Fin M₁ × Fin M₂ ↦ C.enc₂ (w.1, w.2.2) i).comp
      measurable_fst
  have h3 : Measurable (fun ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      ω.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  simp only [gaussRxY₁Vec_apply, gaussianChannelY₁_apply, gaussTxX₁_apply, gaussTxX₂_apply]
  fun_prop

private theorem measurable_gaussRxY₂Vec (a : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) :
    Measurable (gaussRxY₂Vec a C) := by
  refine Measurable.of_eval fun i ↦ ?_
  have h1 : Measurable (fun ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      C.enc₁ (ω.1.1, ω.1.2.1) i) :=
    (measurable_of_finite fun w : Fin M₀ × Fin M₁ × Fin M₂ ↦ C.enc₁ (w.1, w.2.1) i).comp
      measurable_fst
  have h2 : Measurable (fun ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      C.enc₂ (ω.1.1, ω.1.2.2) i) :=
    (measurable_of_finite fun w : Fin M₀ × Fin M₁ × Fin M₂ ↦ C.enc₂ (w.1, w.2.2) i).comp
      measurable_fst
  have h3 : Measurable (fun ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      ω.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  simp only [gaussRxY₂Vec_apply, gaussianChannelY₂_apply, gaussTxX₁_apply, gaussTxX₂_apply]
  fun_prop

private theorem gaussCodeMeasure_real_eq_avg [NeZero M₀] [NeZero M₁] [NeZero M₂]
    {S : Set ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ))} (hS : MeasurableSet S) :
    (gaussCodeMeasure M₀ M₁ M₂ n).real S =
      ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ *
        ∑ w : Fin M₀ × Fin M₁ × Fin M₂,
          ((gaussNoiseMeasure n).prod (gaussNoiseMeasure n)).real (Prod.mk w ⁻¹' S) := by
  rw [Measure.real, gaussCodeMeasure_def, Measure.prod_apply hS, lintegral_fintype]
  have hcard : Fintype.card (Fin M₀ × Fin M₁ × Fin M₂) = M₀ * M₁ * M₂ := by simp [mul_assoc]
  have hmeas : ∀ w : Fin M₀ × Fin M₁ × Fin M₂,
      (PMF.uniformFintype (Fin M₀ × Fin M₁ × Fin M₂)).toMeasure {w} =
        ((M₀ * M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹ := fun w ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w), PMF.uniformFintype_apply,
      hcard]
  simp_rw [hmeas, ← Finset.sum_mul, mul_comm _ (((M₀ * M₁ * M₂ : ℕ) : ℝ≥0∞)⁻¹)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun w _ ↦ measure_ne_top _ _), Nat.cast_mul, Nat.cast_mul]; rfl

/-- Explicit message-averaged formula for $P_{e,0}$. -/
theorem gaussErrProb₀_eq_avg [NeZero M₀] [NeZero M₁] [NeZero M₂] (b : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (hdec₁ : Measurable C.dec₁) :
    gaussErrProb₀ b C =
      ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ *
        ∑ w : Fin M₀ × Fin M₁ × Fin M₂,
          (gaussNoiseMeasure n).real
            {z₁ | (C.dec₁ fun i ↦
              gaussianChannelY₁ b (C.enc₁ (w.1, w.2.1) i) (C.enc₂ (w.1, w.2.2) i) (z₁ i)).1 ≠
              w.1} := by
  rw [gaussErrProb₀_def]
  have hS : MeasurableSet
      {ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) |
        (C.dec₁ (gaussRxY₁Vec b C ω)).1 ≠ gaussMsgW₀ ω} :=
    measurableSet_ne_discrete
      (measurable_fst.comp (hdec₁.comp (measurable_gaussRxY₁Vec b C)))
      (measurable_fst.comp measurable_fst)
  rw [gaussCodeMeasure_real_eq_avg hS]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hpre : Prod.mk w ⁻¹'
      {ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) |
        (C.dec₁ (gaussRxY₁Vec b C ω)).1 ≠ gaussMsgW₀ ω} =
      {z₁ : Fin n → ℝ | (C.dec₁ fun i ↦
        gaussianChannelY₁ b (C.enc₁ (w.1, w.2.1) i) (C.enc₂ (w.1, w.2.2) i) (z₁ i)).1 ≠ w.1} ×ˢ
        Set.univ := by ext ⟨z₁, z₂⟩; simp [gaussRxY₁Vec_def, gaussMsgW₀_apply]
  rw [hpre, Measure.real, Measure.prod_prod, measure_univ, mul_one, Measure.real]

/-- Explicit message-averaged formula for $P_{e,1}$. -/
theorem gaussErrProb₁_eq_avg [NeZero M₀] [NeZero M₁] [NeZero M₂] (b : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (hdec₁ : Measurable C.dec₁) :
    gaussErrProb₁ b C =
      ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ *
        ∑ w : Fin M₀ × Fin M₁ × Fin M₂,
          (gaussNoiseMeasure n).real
            {z₁ | (C.dec₁ fun i ↦
              gaussianChannelY₁ b (C.enc₁ (w.1, w.2.1) i) (C.enc₂ (w.1, w.2.2) i) (z₁ i)).2 ≠
              w.2.1} := by
  rw [gaussErrProb₁_def]
  have hS : MeasurableSet
      {ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) |
        (C.dec₁ (gaussRxY₁Vec b C ω)).2 ≠ gaussMsgW₁ ω} :=
    measurableSet_ne_discrete
      (measurable_snd.comp (hdec₁.comp (measurable_gaussRxY₁Vec b C)))
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  rw [gaussCodeMeasure_real_eq_avg hS]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hpre : Prod.mk w ⁻¹'
      {ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) |
        (C.dec₁ (gaussRxY₁Vec b C ω)).2 ≠ gaussMsgW₁ ω} =
      {z₁ : Fin n → ℝ | (C.dec₁ fun i ↦
        gaussianChannelY₁ b (C.enc₁ (w.1, w.2.1) i) (C.enc₂ (w.1, w.2.2) i) (z₁ i)).2 ≠ w.2.1} ×ˢ
        Set.univ := by ext ⟨z₁, z₂⟩; simp [gaussRxY₁Vec_def, gaussMsgW₁_apply]
  rw [hpre, Measure.real, Measure.prod_prod, measure_univ, mul_one, Measure.real]

/-- Explicit message-averaged formula for $P_{e,2}$. -/
theorem gaussErrProb₂_eq_avg [NeZero M₀] [NeZero M₁] [NeZero M₂] (a : ℝ)
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (hdec₂ : Measurable C.dec₂) :
    gaussErrProb₂ a C =
      ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ *
        ∑ w : Fin M₀ × Fin M₁ × Fin M₂,
          (gaussNoiseMeasure n).real
            {z₂ | C.dec₂ (fun i ↦
              gaussianChannelY₂ a (C.enc₁ (w.1, w.2.1) i) (C.enc₂ (w.1, w.2.2) i) (z₂ i)) ≠
              w.2.2} := by
  rw [gaussErrProb₂_def]
  have hS : MeasurableSet
      {ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) |
        C.dec₂ (gaussRxY₂Vec a C ω) ≠ gaussMsgW₂ ω} :=
    measurableSet_ne_discrete (hdec₂.comp (measurable_gaussRxY₂Vec a C))
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  rw [gaussCodeMeasure_real_eq_avg hS]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hpre : Prod.mk w ⁻¹'
      {ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → ℝ) × (Fin n → ℝ) |
        C.dec₂ (gaussRxY₂Vec a C ω) ≠ gaussMsgW₂ ω} =
      Set.univ ×ˢ {z₂ : Fin n → ℝ | C.dec₂ (fun i ↦
        gaussianChannelY₂ a (C.enc₁ (w.1, w.2.1) i) (C.enc₂ (w.1, w.2.2) i) (z₂ i)) ≠ w.2.2} := by
    ext ⟨z₁, z₂⟩; simp [gaussRxY₂Vec_def, gaussMsgW₂_apply]
  rw [hpre, Measure.real, Measure.prod_prod, measure_univ, one_mul, Measure.real]

end PowerAndError

/-! ### 4. Operational Achievability and Capacity Region -/

section OperationalCapacity

/-- Operational achievability of a rate triple $(R_0, R_1, R_2)$ for the Gaussian partially
cognitive radio channel (Section II.A–II.B, `ISIT_ver.tex:79-89`) without the $R_1 \ge \mu R_0$
constraint. -/
def IsAchievableGaussianBaseRate (P₁ P₂ a b : ℝ) (R : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, n ≥ 1 →
      ∃ (M₀ M₁ M₂ : ℕ) (_ : NeZero M₀) (_ : NeZero M₁) (_ : NeZero M₂)
        (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ),
        Measurable C.dec₁ ∧ Measurable C.dec₂ ∧
        HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₁ C) P₁ ∧
        HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₂ C) P₂ ∧
        R.1 - ε ≤ blockRate M₀ n ∧ R.2.1 - ε ≤ blockRate M₁ n ∧
        R.2.2 - ε ≤ blockRate M₂ n ∧
        gaussErrProb₀ b C ≤ ε ∧ gaussErrProb₁ b C ≤ ε ∧ gaussErrProb₂ a C ≤ ε

theorem isAchievableGaussianBaseRate_def (P₁ P₂ a b : ℝ) (R : ℝ × ℝ × ℝ) :
    IsAchievableGaussianBaseRate P₁ P₂ a b R =
      (0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
        ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, n ≥ 1 →
          ∃ (M₀ M₁ M₂ : ℕ) (_ : NeZero M₀) (_ : NeZero M₁) (_ : NeZero M₂)
            (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ),
            Measurable C.dec₁ ∧ Measurable C.dec₂ ∧
            HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₁ C) P₁ ∧
            HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₂ C) P₂ ∧
            R.1 - ε ≤ blockRate M₀ n ∧ R.2.1 - ε ≤ blockRate M₁ n ∧
            R.2.2 - ε ≤ blockRate M₂ n ∧
            gaussErrProb₀ b C ≤ ε ∧ gaussErrProb₁ b C ≤ ε ∧ gaussErrProb₂ a C ≤ ε) := by rfl

@[simp, grind =]
theorem isAchievableGaussianBaseRate_iff {P₁ P₂ a b : ℝ} {R : ℝ × ℝ × ℝ} :
    IsAchievableGaussianBaseRate P₁ P₂ a b R ↔
      0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
        ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, n ≥ 1 →
          ∃ (M₀ M₁ M₂ : ℕ) (_ : NeZero M₀) (_ : NeZero M₁) (_ : NeZero M₂)
            (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ),
            Measurable C.dec₁ ∧ Measurable C.dec₂ ∧
            HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₁ C) P₁ ∧
            HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ n) n (gaussTxX₂ C) P₂ ∧
            R.1 - ε ≤ blockRate M₀ n ∧ R.2.1 - ε ≤ blockRate M₁ n ∧
            R.2.2 - ε ≤ blockRate M₂ n ∧
            gaussErrProb₀ b C ≤ ε ∧ gaussErrProb₁ b C ≤ ε ∧ gaussErrProb₂ a C ≤ ε := by
  exact Iff.rfl

/-- Operational achievability with the rate-ratio restriction $R_1 \ge \mu R_0$. -/
def IsAchievableGaussianRate (P₁ P₂ a b μ : ℝ) (R : ℝ × ℝ × ℝ) : Prop :=
  IsAchievableGaussianBaseRate P₁ P₂ a b R ∧ R.2.1 ≥ μ * R.1

theorem isAchievableGaussianRate_def (P₁ P₂ a b μ : ℝ) (R : ℝ × ℝ × ℝ) :
    IsAchievableGaussianRate P₁ P₂ a b μ R =
      (IsAchievableGaussianBaseRate P₁ P₂ a b R ∧ R.2.1 ≥ μ * R.1) := by rfl

@[simp, grind =]
theorem isAchievableGaussianRate_iff {P₁ P₂ a b μ : ℝ} {R : ℝ × ℝ × ℝ} :
    IsAchievableGaussianRate P₁ P₂ a b μ R ↔
      IsAchievableGaussianBaseRate P₁ P₂ a b R ∧ R.2.1 ≥ μ * R.1 := by exact Iff.rfl

/-- Unconstrained operational capacity region of the Gaussian partially cognitive radio channel. -/
def gaussianBaseCapacityRegion (P₁ P₂ a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  closure {R | IsAchievableGaussianBaseRate P₁ P₂ a b R}

theorem gaussianBaseCapacityRegion_def (P₁ P₂ a b : ℝ) :
    gaussianBaseCapacityRegion P₁ P₂ a b =
      closure {R | IsAchievableGaussianBaseRate P₁ P₂ a b R} := by rfl

/-- Operational capacity region of the Gaussian partially cognitive radio channel under
$R_1 \ge \mu R_0$. -/
def gaussianCapacityRegion (P₁ P₂ a b μ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  closure {R | IsAchievableGaussianRate P₁ P₂ a b μ R}

theorem gaussianCapacityRegion_def (P₁ P₂ a b μ : ℝ) :
    gaussianCapacityRegion P₁ P₂ a b μ =
      closure {R | IsAchievableGaussianRate P₁ P₂ a b μ R} := by rfl

/-- `gaussianBaseCapacityRegion` is closed. -/
theorem isClosed_gaussianBaseCapacityRegion (P₁ P₂ a b : ℝ) :
    IsClosed (gaussianBaseCapacityRegion P₁ P₂ a b) := isClosed_closure

/-- `gaussianCapacityRegion` is closed. -/
theorem isClosed_gaussianCapacityRegion (P₁ P₂ a b μ : ℝ) :
    IsClosed (gaussianCapacityRegion P₁ P₂ a b μ) := isClosed_closure

/-- Downward monotonicity of `IsAchievableGaussianBaseRate` in the nonnegative orthant. -/
theorem isAchievableGaussianBaseRate_mono {P₁ P₂ a b : ℝ} {R R' : ℝ × ℝ × ℝ}
    (hR : IsAchievableGaussianBaseRate P₁ P₂ a b R)
    (h0 : 0 ≤ R'.1) (h1 : 0 ≤ R'.2.1) (h2 : 0 ≤ R'.2.2)
    (hle0 : R'.1 ≤ R.1) (hle1 : R'.2.1 ≤ R.2.1) (hle2 : R'.2.2 ≤ R.2.2) :
    IsAchievableGaussianBaseRate P₁ P₂ a b R' := by
  rw [isAchievableGaussianBaseRate_iff] at hR ⊢
  refine ⟨h0, h1, h2, fun ε hε ↦ ?_⟩
  rcases hR.2.2.2 ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn hn1 ↦ ?_⟩
  rcases hN₀ n hn hn1 with
    ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, C, hd₁, hd₂, hP₁, hP₂, hr₀, hr₁, hr₂, he₀, he₁, he₂⟩
  exact ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, C, hd₁, hd₂, hP₁, hP₂,
    by linarith, by linarith, by linarith, he₀, he₁, he₂⟩

/-- Every rate triple in `gaussianBaseCapacityRegion` has nonnegative coordinates. -/
theorem gaussianBaseCapacityRegion_nonneg {P₁ P₂ a b : ℝ} {R : ℝ × ℝ × ℝ}
    (hR : R ∈ gaussianBaseCapacityRegion P₁ P₂ a b) :
    0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 := by
  have hcl : IsClosed {r : ℝ × ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd)))
  have hsub : {r | IsAchievableGaussianBaseRate P₁ P₂ a b r} ⊆
      {r : ℝ × ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} :=
    fun _ hr ↦ ⟨hr.1, hr.2.1, hr.2.2.1⟩
  exact closure_minimal hsub hcl hR

/-- The constrained operational capacity region equals the unconstrained capacity region
intersected with the closed half-space $R_1 \ge \mu R_0$, for every $\mu \in \mathbb{R}$. -/
theorem gaussianCapacityRegion_eq_inter (P₁ P₂ a b μ : ℝ) :
    gaussianCapacityRegion P₁ P₂ a b μ =
      {R ∈ gaussianBaseCapacityRegion P₁ P₂ a b | R.2.1 ≥ μ * R.1} := by
  apply Set.Subset.antisymm
  · rw [gaussianCapacityRegion_def, gaussianBaseCapacityRegion_def]
    have hH : IsClosed {R : ℝ × ℝ × ℝ | R.2.1 ≥ μ * R.1} :=
      isClosed_le (continuous_const.mul continuous_fst) (continuous_fst.comp continuous_snd)
    exact closure_minimal (fun _ hR ↦ ⟨subset_closure hR.1, hR.2⟩) (isClosed_closure.inter hH)
  · rintro R ⟨hR, hμ⟩
    rw [gaussianBaseCapacityRegion_def, mem_closure_iff_seq_limit] at hR
    rcases hR with ⟨u, hu, hlim⟩
    rw [gaussianCapacityRegion_def, mem_closure_iff_seq_limit]
    by_cases hμ0 : μ ≤ 0
    · exact ⟨u, fun k ↦ ⟨hu k, by nlinarith [(hu k).1, (hu k).2.1]⟩, hlim⟩
    · push Not at hμ0
      refine ⟨fun k ↦ (min (u k).1 ((u k).2.1 / μ), (u k).2.1, (u k).2.2), fun k ↦ ?_, ?_⟩
      · have huk := hu k
        refine ⟨isAchievableGaussianBaseRate_mono huk
          (le_min huk.1 (div_nonneg huk.2.1 hμ0.le)) huk.2.1 huk.2.2.1
          (min_le_left _ _) le_rfl le_rfl, ?_⟩
        exact (le_div_iff₀' hμ0).mp (min_le_right _ _)
      · have h1 : Tendsto (fun k ↦ (u k).1) atTop (nhds R.1) :=
          (continuous_fst.tendsto R).comp hlim
        have h2 : Tendsto (fun k ↦ (u k).2.1) atTop (nhds R.2.1) :=
          ((continuous_fst.comp continuous_snd).tendsto R).comp hlim
        have h3 : Tendsto (fun k ↦ (u k).2.2) atTop (nhds R.2.2) :=
          ((continuous_snd.comp continuous_snd).tendsto R).comp hlim
        have hmin : min R.1 (R.2.1 / μ) = R.1 := min_eq_left ((le_div_iff₀' hμ0).mpr hμ)
        have h1' : Tendsto (fun k ↦ min (u k).1 ((u k).2.1 / μ)) atTop (nhds R.1) := by
          rw [← hmin]; exact h1.min (h2.div_const μ)
        exact h1'.prodMk_nhds (h2.prodMk_nhds h3)

/-- The zero rate triple $(0, 0, 0)$ is operationally achievable whenever $P_1, P_2 \ge 0$. -/
theorem zero_mem_isAchievableGaussianBaseRate {P₁ P₂ a b : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    IsAchievableGaussianBaseRate P₁ P₂ a b (0, 0, 0) := by
  rw [isAchievableGaussianBaseRate_iff]
  refine ⟨le_rfl, le_rfl, le_rfl, fun ε hε ↦ ⟨1, fun n _ _ ↦ ?_⟩⟩
  let C : PartiallyCognitiveCode 1 1 1 n ℝ ℝ ℝ ℝ :=
    { enc₁ := fun _ _ ↦ 0, enc₂ := fun _ _ ↦ 0, dec₁ := fun _ ↦ (0, 0), dec₂ := fun _ ↦ 0 }
  refine ⟨1, 1, 1, inferInstance, inferInstance, inferInstance, C,
    measurable_const, measurable_const, ?_, ?_, by simp [blockRate_one_left, hε.le],
    by simp [blockRate_one_left, hε.le], by simp [blockRate_one_left, hε.le], ?_, ?_, ?_⟩
  · rw [hasBoundedBlockPower_gaussTxX₁_iff]; simp [C, hP₁]
  · rw [hasBoundedBlockPower_gaussTxX₂_iff]; simp [C, hP₂]
  · rw [gaussErrProb₀_def, show {ω : (Fin 1 × Fin 1 × Fin 1) × (Fin n → ℝ) × (Fin n → ℝ) |
      (C.dec₁ (gaussRxY₁Vec b C ω)).1 ≠ gaussMsgW₀ ω} = ∅ from by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact Subsingleton.elim _ _]; simp [hε.le]
  · rw [gaussErrProb₁_def, show {ω : (Fin 1 × Fin 1 × Fin 1) × (Fin n → ℝ) × (Fin n → ℝ) |
      (C.dec₁ (gaussRxY₁Vec b C ω)).2 ≠ gaussMsgW₁ ω} = ∅ from by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact Subsingleton.elim _ _]; simp [hε.le]
  · rw [gaussErrProb₂_def, show {ω : (Fin 1 × Fin 1 × Fin 1) × (Fin n → ℝ) × (Fin n → ℝ) |
      C.dec₂ (gaussRxY₂Vec a C ω) ≠ gaussMsgW₂ ω} = ∅ from by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact Subsingleton.elim _ _]; simp [hε.le]

/-- The origin $(0, 0, 0)$ belongs to `gaussianBaseCapacityRegion` whenever $P_1, P_2 \ge 0$. -/
theorem zero_mem_gaussianBaseCapacityRegion {P₁ P₂ a b : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (0, 0, 0) ∈ gaussianBaseCapacityRegion P₁ P₂ a b :=
  subset_closure (zero_mem_isAchievableGaussianBaseRate hP₁ hP₂)

/-- The origin $(0, 0, 0)$ belongs to `gaussianCapacityRegion` whenever $P_1, P_2 \ge 0$. -/
theorem zero_mem_gaussianCapacityRegion {P₁ P₂ a b μ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (0, 0, 0) ∈ gaussianCapacityRegion P₁ P₂ a b μ := by
  rw [gaussianCapacityRegion_eq_inter]
  exact ⟨zero_mem_gaussianBaseCapacityRegion hP₁ hP₂, by simp⟩

end OperationalCapacity

/-! ### 5. Block Concatenation and Convexity via Time-Sharing -/

section TimeSharing

private def vecLeft {n₁ n₂ : ℕ} (y : Fin (n₁ + n₂) → ℝ) : Fin n₁ → ℝ :=
  fun i ↦ y (Fin.castAdd n₂ i)

private def vecRight {n₁ n₂ : ℕ} (y : Fin (n₁ + n₂) → ℝ) : Fin n₂ → ℝ :=
  fun j ↦ y (Fin.natAdd n₁ j)

private theorem measurable_vecLeft {n₁ n₂ : ℕ} : Measurable (vecLeft (n₁ := n₁) (n₂ := n₂)) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castAdd n₂ i)

private theorem measurable_vecRight {n₁ n₂ : ℕ} : Measurable (vecRight (n₁ := n₁) (n₂ := n₂)) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.natAdd n₁ j)

private theorem map_vecLeft_gaussNoiseMeasure (n₁ n₂ : ℕ) :
    (gaussNoiseMeasure (n₁ + n₂)).map (vecLeft (n₁ := n₁) (n₂ := n₂)) = gaussNoiseMeasure n₁ := by
  rw [gaussNoiseMeasure_def, gaussNoiseMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_vecLeft (MeasurableSet.univ_pi hs)]
  have hpre : vecLeft (n₁ := n₁) (n₂ := n₂) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Fin.append s (fun _ : Fin n₂ ↦ Set.univ)) := by
    ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, vecLeft]
    exact ⟨fun h k ↦ Fin.addCases (fun i ↦ by simpa [Fin.append_left] using h i)
      (fun j ↦ by simp [Fin.append_right]) k,
      fun h i ↦ by simpa [Fin.append_left] using h (Fin.castAdd n₂ i)⟩
  rw [hpre, Measure.pi_pi, Fin.prod_univ_add]; simp [Fin.append_left, Fin.append_right]

private theorem map_vecRight_gaussNoiseMeasure (n₁ n₂ : ℕ) :
    (gaussNoiseMeasure (n₁ + n₂)).map (vecRight (n₁ := n₁) (n₂ := n₂)) = gaussNoiseMeasure n₂ := by
  rw [gaussNoiseMeasure_def, gaussNoiseMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_vecRight (MeasurableSet.univ_pi hs)]
  have hpre : vecRight (n₁ := n₁) (n₂ := n₂) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Fin.append (fun _ : Fin n₁ ↦ Set.univ) s) := by
    ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, vecRight]
    exact ⟨fun h k ↦ Fin.addCases (fun i ↦ by simp [Fin.append_left])
      (fun j ↦ by simpa [Fin.append_right] using h j) k,
      fun h j ↦ by simpa [Fin.append_right] using h (Fin.natAdd n₁ j)⟩
  rw [hpre, Measure.pi_pi, Fin.prod_univ_add]; simp [Fin.append_left, Fin.append_right]

/-- Time-sharing concatenation of two partially cognitive block codes of lengths $n_1$ and $n_2$
into a single block code of length $n_1 + n_2$ with product message sets. -/
def concatCode {M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ n₁ n₂ : ℕ}
    (C₁ : PartiallyCognitiveCode M₀₁ M₁₁ M₂₁ n₁ ℝ ℝ ℝ ℝ)
    (C₂ : PartiallyCognitiveCode M₀₂ M₁₂ M₂₂ n₂ ℝ ℝ ℝ ℝ) :
    PartiallyCognitiveCode (M₀₁ * M₀₂) (M₁₁ * M₁₂) (M₂₁ * M₂₂) (n₁ + n₂) ℝ ℝ ℝ ℝ where
  enc₁ w :=
    let w₀ := finProdFinEquiv.symm w.1; let w₁ := finProdFinEquiv.symm w.2
    Fin.append (C₁.enc₁ (w₀.1, w₁.1)) (C₂.enc₁ (w₀.2, w₁.2))
  enc₂ w :=
    let w₀ := finProdFinEquiv.symm w.1; let w₂ := finProdFinEquiv.symm w.2
    Fin.append (C₁.enc₂ (w₀.1, w₂.1)) (C₂.enc₂ (w₀.2, w₂.2))
  dec₁ y :=
    let d₁ := C₁.dec₁ (vecLeft y); let d₂ := C₂.dec₁ (vecRight y)
    (finProdFinEquiv (d₁.1, d₂.1), finProdFinEquiv (d₁.2, d₂.2))
  dec₂ y := finProdFinEquiv (C₁.dec₂ (vecLeft y), C₂.dec₂ (vecRight y))

private theorem measurable_concatCode_dec₁ {M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ n₁ n₂ : ℕ}
    {C₁ : PartiallyCognitiveCode M₀₁ M₁₁ M₂₁ n₁ ℝ ℝ ℝ ℝ}
    {C₂ : PartiallyCognitiveCode M₀₂ M₁₂ M₂₂ n₂ ℝ ℝ ℝ ℝ}
    (h₁ : Measurable C₁.dec₁) (h₂ : Measurable C₂.dec₁) :
    Measurable (concatCode C₁ C₂).dec₁ :=
  ((measurable_of_finite finProdFinEquiv).comp
      ((measurable_fst.comp (h₁.comp measurable_vecLeft)).prodMk
        (measurable_fst.comp (h₂.comp measurable_vecRight)))).prodMk
    ((measurable_of_finite finProdFinEquiv).comp
      ((measurable_snd.comp (h₁.comp measurable_vecLeft)).prodMk
        (measurable_snd.comp (h₂.comp measurable_vecRight))))

private theorem measurable_concatCode_dec₂ {M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ n₁ n₂ : ℕ}
    {C₁ : PartiallyCognitiveCode M₀₁ M₁₁ M₂₁ n₁ ℝ ℝ ℝ ℝ}
    {C₂ : PartiallyCognitiveCode M₀₂ M₁₂ M₂₂ n₂ ℝ ℝ ℝ ℝ}
    (h₁ : Measurable C₁.dec₂) (h₂ : Measurable C₂.dec₂) :
    Measurable (concatCode C₁ C₂).dec₂ :=
  (measurable_of_finite finProdFinEquiv).comp
    ((h₁.comp measurable_vecLeft).prodMk (h₂.comp measurable_vecRight))

private theorem concat_power_aux {A₁ B₁ A₂ B₂ n₁ n₂ : ℕ}
    [NeZero A₁] [NeZero B₁] [NeZero A₂] [NeZero B₂]
    (e₁ : Fin A₁ × Fin B₁ → Fin n₁ → ℝ) (e₂ : Fin A₂ × Fin B₂ → Fin n₂ → ℝ) {P : ℝ}
    (h₁ : (∑ w : Fin A₁ × Fin B₁, ∑ i : Fin n₁, (e₁ w i) ^ 2) /
      (((A₁ * B₁ : ℕ) : ℝ) * (n₁ : ℝ)) ≤ P)
    (h₂ : (∑ w : Fin A₂ × Fin B₂, ∑ j : Fin n₂, (e₂ w j) ^ 2) /
      (((A₂ * B₂ : ℕ) : ℝ) * (n₂ : ℝ)) ≤ P) :
    (∑ w : Fin (A₁ * A₂) × Fin (B₁ * B₂), ∑ i : Fin (n₁ + n₂),
      (Fin.append (e₁ ((finProdFinEquiv.symm w.1).1, (finProdFinEquiv.symm w.2).1))
        (e₂ ((finProdFinEquiv.symm w.1).2, (finProdFinEquiv.symm w.2).2)) i) ^ 2) /
      (((A₁ * A₂ * (B₁ * B₂) : ℕ) : ℝ) * ((n₁ + n₂ : ℕ) : ℝ)) ≤ P := by
  let eqv : (Fin A₁ × Fin B₁) × (Fin A₂ × Fin B₂) ≃ Fin (A₁ * A₂) × Fin (B₁ * B₂) :=
    { toFun := fun p ↦ (finProdFinEquiv (p.1.1, p.2.1), finProdFinEquiv (p.1.2, p.2.2))
      invFun := fun q ↦
        (((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1),
         ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2))
      left_inv := fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦
        Prod.ext (finProdFinEquiv.apply_symm_apply a) (finProdFinEquiv.apply_symm_apply b) }
  have hsum :
      ∑ w : Fin (A₁ * A₂) × Fin (B₁ * B₂), ∑ i : Fin (n₁ + n₂),
        (Fin.append (e₁ ((finProdFinEquiv.symm w.1).1, (finProdFinEquiv.symm w.2).1))
          (e₂ ((finProdFinEquiv.symm w.1).2, (finProdFinEquiv.symm w.2).2)) i) ^ 2 =
      ((A₂ * B₂ : ℕ) : ℝ) * (∑ w₁ : Fin A₁ × Fin B₁, ∑ i : Fin n₁, (e₁ w₁ i) ^ 2) +
      ((A₁ * B₁ : ℕ) : ℝ) * (∑ w₂ : Fin A₂ × Fin B₂, ∑ j : Fin n₂, (e₂ w₂ j) ^ 2) := by
    rw [← Equiv.sum_comp eqv]
    simp only [eqv, Equiv.coe_fn_mk, Fin.sum_univ_add, Equiv.symm_apply_apply,
      Fin.append_left, Fin.append_right]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
    · rw [Fintype.sum_prod_type_right]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum]
  by_cases hn : n₁ + n₂ = 0
  · have hn1 : n₁ = 0 := by omega
    have hn2 : n₂ = 0 := by omega
    subst hn1; subst hn2
    simpa using h₁
  · have hM1 : (0 : ℝ) < ((A₁ * B₁ : ℕ) : ℝ) := by
      have := NeZero.pos A₁; have := NeZero.pos B₁; positivity
    have hM2 : (0 : ℝ) < ((A₂ * B₂ : ℕ) : ℝ) := by
      have := NeZero.pos A₂; have := NeZero.pos B₂; positivity
    have hn_pos : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hden : (0 : ℝ) < (((A₁ * A₂ * (B₁ * B₂) : ℕ) : ℝ) * ((n₁ + n₂ : ℕ) : ℝ)) := by
      rw [show ((A₁ * A₂ * (B₁ * B₂) : ℕ) : ℝ) = ((A₁ * B₁ : ℕ) : ℝ) * ((A₂ * B₂ : ℕ) : ℝ) by
        push_cast; ring]
      positivity
    have hS1 : ∑ w₁ : Fin A₁ × Fin B₁, ∑ i : Fin n₁, (e₁ w₁ i) ^ 2 ≤
        P * (((A₁ * B₁ : ℕ) : ℝ) * (n₁ : ℝ)) := by
      by_cases h10 : n₁ = 0
      · subst h10; simp
      · exact (div_le_iff₀ (by positivity)).mp h₁
    have hS2 : ∑ w₂ : Fin A₂ × Fin B₂, ∑ j : Fin n₂, (e₂ w₂ j) ^ 2 ≤
        P * (((A₂ * B₂ : ℕ) : ℝ) * (n₂ : ℝ)) := by
      by_cases h20 : n₂ = 0
      · subst h20; simp
      · exact (div_le_iff₀ (by positivity)).mp h₂
    rw [div_le_iff₀ hden, show (((A₁ * A₂ * (B₁ * B₂) : ℕ) : ℝ) * ((n₁ + n₂ : ℕ) : ℝ)) =
        ((A₂ * B₂ : ℕ) : ℝ) * (((A₁ * B₁ : ℕ) : ℝ) * (n₁ : ℝ)) +
        ((A₁ * B₁ : ℕ) : ℝ) * (((A₂ * B₂ : ℕ) : ℝ) * (n₂ : ℝ)) by push_cast; ring]
    nlinarith

private theorem concatCode_power₁ {M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ n₁ n₂ : ℕ}
    [NeZero M₀₁] [NeZero M₁₁] [NeZero M₂₁] [NeZero M₀₂] [NeZero M₁₂] [NeZero M₂₂]
    {C₁ : PartiallyCognitiveCode M₀₁ M₁₁ M₂₁ n₁ ℝ ℝ ℝ ℝ}
    {C₂ : PartiallyCognitiveCode M₀₂ M₁₂ M₂₂ n₂ ℝ ℝ ℝ ℝ} {P₁ : ℝ}
    (hP₁ : HasBoundedBlockPower (gaussCodeMeasure M₀₁ M₁₁ M₂₁ n₁) n₁ (gaussTxX₁ C₁) P₁)
    (hP₂ : HasBoundedBlockPower (gaussCodeMeasure M₀₂ M₁₂ M₂₂ n₂) n₂ (gaussTxX₁ C₂) P₁) :
    HasBoundedBlockPower
      (gaussCodeMeasure (M₀₁ * M₀₂) (M₁₁ * M₁₂) (M₂₁ * M₂₂) (n₁ + n₂))
      (n₁ + n₂) (gaussTxX₁ (concatCode C₁ C₂)) P₁ := by
  rw [hasBoundedBlockPower_gaussTxX₁_iff] at hP₁ hP₂ ⊢
  exact concat_power_aux C₁.enc₁ C₂.enc₁ hP₁ hP₂

private theorem concatCode_power₂ {M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ n₁ n₂ : ℕ}
    [NeZero M₀₁] [NeZero M₁₁] [NeZero M₂₁] [NeZero M₀₂] [NeZero M₁₂] [NeZero M₂₂]
    {C₁ : PartiallyCognitiveCode M₀₁ M₁₁ M₂₁ n₁ ℝ ℝ ℝ ℝ}
    {C₂ : PartiallyCognitiveCode M₀₂ M₁₂ M₂₂ n₂ ℝ ℝ ℝ ℝ} {P₂ : ℝ}
    (hP₁ : HasBoundedBlockPower (gaussCodeMeasure M₀₁ M₁₁ M₂₁ n₁) n₁ (gaussTxX₂ C₁) P₂)
    (hP₂ : HasBoundedBlockPower (gaussCodeMeasure M₀₂ M₁₂ M₂₂ n₂) n₂ (gaussTxX₂ C₂) P₂) :
    HasBoundedBlockPower
      (gaussCodeMeasure (M₀₁ * M₀₂) (M₁₁ * M₁₂) (M₂₁ * M₂₂) (n₁ + n₂))
      (n₁ + n₂) (gaussTxX₂ (concatCode C₁ C₂)) P₂ := by
  rw [hasBoundedBlockPower_gaussTxX₂_iff] at hP₁ hP₂ ⊢
  exact concat_power_aux C₁.enc₂ C₂.enc₂ hP₁ hP₂

private def msgTripleEquiv (M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ : ℕ) :
    (Fin M₀₁ × Fin M₁₁ × Fin M₂₁) × (Fin M₀₂ × Fin M₁₂ × Fin M₂₂) ≃
      Fin (M₀₁ * M₀₂) × Fin (M₁₁ * M₁₂) × Fin (M₂₁ * M₂₂) where
  toFun p :=
    (finProdFinEquiv (p.1.1, p.2.1),
     finProdFinEquiv (p.1.2.1, p.2.2.1),
     finProdFinEquiv (p.1.2.2, p.2.2.2))
  invFun q :=
    (((finProdFinEquiv.symm q.1).1,
      (finProdFinEquiv.symm q.2.1).1,
      (finProdFinEquiv.symm q.2.2).1),
     ((finProdFinEquiv.symm q.1).2,
      (finProdFinEquiv.symm q.2.1).2,
      (finProdFinEquiv.symm q.2.2).2))
  left_inv := fun ⟨⟨a₁, b₁, c₁⟩, ⟨a₂, b₂, c₂⟩⟩ ↦ by simp
  right_inv := fun ⟨a, b, c⟩ ↦
    Prod.ext (finProdFinEquiv.apply_symm_apply a)
      (Prod.ext (finProdFinEquiv.apply_symm_apply b) (finProdFinEquiv.apply_symm_apply c))

private theorem vecLeft_channelY₁ {n₁ n₂ : ℕ} (b : ℝ) (u₁ v₁ : Fin n₁ → ℝ) (u₂ v₂ : Fin n₂ → ℝ)
    (z : Fin (n₁ + n₂) → ℝ) :
    vecLeft (fun i ↦ gaussianChannelY₁ b (Fin.append u₁ u₂ i) (Fin.append v₁ v₂ i) (z i)) =
      fun i ↦ gaussianChannelY₁ b (u₁ i) (v₁ i) (vecLeft z i) := by
  ext i; simp [vecLeft, Fin.append_left]

private theorem vecRight_channelY₁ {n₁ n₂ : ℕ} (b : ℝ) (u₁ v₁ : Fin n₁ → ℝ) (u₂ v₂ : Fin n₂ → ℝ)
    (z : Fin (n₁ + n₂) → ℝ) :
    vecRight (fun i ↦ gaussianChannelY₁ b (Fin.append u₁ u₂ i) (Fin.append v₁ v₂ i) (z i)) =
      fun j ↦ gaussianChannelY₁ b (u₂ j) (v₂ j) (vecRight z j) := by
  ext j; simp [vecRight, Fin.append_right]

private theorem vecLeft_channelY₂ {n₁ n₂ : ℕ} (a : ℝ) (u₁ v₁ : Fin n₁ → ℝ) (u₂ v₂ : Fin n₂ → ℝ)
    (z : Fin (n₁ + n₂) → ℝ) :
    vecLeft (fun i ↦ gaussianChannelY₂ a (Fin.append u₁ u₂ i) (Fin.append v₁ v₂ i) (z i)) =
      fun i ↦ gaussianChannelY₂ a (u₁ i) (v₁ i) (vecLeft z i) := by
  ext i; simp [vecLeft, Fin.append_left]

private theorem vecRight_channelY₂ {n₁ n₂ : ℕ} (a : ℝ) (u₁ v₁ : Fin n₁ → ℝ) (u₂ v₂ : Fin n₂ → ℝ)
    (z : Fin (n₁ + n₂) → ℝ) :
    vecRight (fun i ↦ gaussianChannelY₂ a (Fin.append u₁ u₂ i) (Fin.append v₁ v₂ i) (z i)) =
      fun j ↦ gaussianChannelY₂ a (u₂ j) (v₂ j) (vecRight z j) := by
  ext j; simp [vecRight, Fin.append_right]

private theorem concat_avg_err_le {M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ n₁ n₂ : ℕ}
    [NeZero M₀₁] [NeZero M₁₁] [NeZero M₂₁] [NeZero M₀₂] [NeZero M₁₂] [NeZero M₂₂]
    {E : Fin (M₀₁ * M₀₂) × Fin (M₁₁ * M₁₂) × Fin (M₂₁ * M₂₂) → Set (Fin (n₁ + n₂) → ℝ)}
    {A : Fin M₀₁ × Fin M₁₁ × Fin M₂₁ → Set (Fin n₁ → ℝ)}
    {B : Fin M₀₂ × Fin M₁₂ × Fin M₂₂ → Set (Fin n₂ → ℝ)}
    (hA : ∀ w₁, MeasurableSet (A w₁)) (hB : ∀ w₂, MeasurableSet (B w₂))
    (hsub : ∀ p, E (msgTripleEquiv M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ p) =
      vecLeft ⁻¹' A p.1 ∪ vecRight ⁻¹' B p.2) :
    (((M₀₁ * M₀₂ : ℕ) : ℝ) * ((M₁₁ * M₁₂ : ℕ) : ℝ) * ((M₂₁ * M₂₂ : ℕ) : ℝ))⁻¹ *
      ∑ w, (gaussNoiseMeasure (n₁ + n₂)).real (E w) ≤
    ((M₀₁ : ℝ) * (M₁₁ : ℝ) * (M₂₁ : ℝ))⁻¹ * ∑ w₁, (gaussNoiseMeasure n₁).real (A w₁) +
    ((M₀₂ : ℝ) * (M₁₂ : ℝ) * (M₂₂ : ℝ))⁻¹ * ∑ w₂, (gaussNoiseMeasure n₂).real (B w₂) := by
  rw [← Equiv.sum_comp (msgTripleEquiv M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂)]
  have hterm : ∀ p, (gaussNoiseMeasure (n₁ + n₂)).real
      (E (msgTripleEquiv M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ p)) ≤
      (gaussNoiseMeasure n₁).real (A p.1) + (gaussNoiseMeasure n₂).real (B p.2) := fun p ↦ by
    rw [hsub p]
    refine (measureReal_union_le _ _).trans_eq ?_
    rw [Measure.real, Measure.real, Measure.real, Measure.real,
      ← map_vecLeft_gaussNoiseMeasure n₁ n₂, ← map_vecRight_gaussNoiseMeasure n₁ n₂,
      Measure.map_apply measurable_vecLeft (hA p.1), Measure.map_apply measurable_vecRight (hB p.2)]
  have hsum_le : ∑ p, (gaussNoiseMeasure (n₁ + n₂)).real
      (E (msgTripleEquiv M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ p)) ≤
      ((M₀₂ * M₁₂ * M₂₂ : ℕ) : ℝ) * ∑ w₁, (gaussNoiseMeasure n₁).real (A w₁) +
      ((M₀₁ * M₁₁ * M₂₁ : ℕ) : ℝ) * ∑ w₂, (gaussNoiseMeasure n₂).real (B w₂) := by
    refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, mul_assoc]
    · rw [Fintype.sum_prod_type_right]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, mul_assoc]
  set N₁ : ℝ := (M₀₁ : ℝ) * (M₁₁ : ℝ) * (M₂₁ : ℝ)
  set N₂ : ℝ := (M₀₂ : ℝ) * (M₁₂ : ℝ) * (M₂₂ : ℝ)
  have hN1 : 0 < N₁ := by
    have := NeZero.pos M₀₁; have := NeZero.pos M₁₁; have := NeZero.pos M₂₁; positivity
  have hN2 : 0 < N₂ := by
    have := NeZero.pos M₀₂; have := NeZero.pos M₁₂; have := NeZero.pos M₂₂; positivity
  have hcast : ((M₀₁ * M₀₂ : ℕ) : ℝ) * ((M₁₁ * M₁₂ : ℕ) : ℝ) * ((M₂₁ * M₂₂ : ℕ) : ℝ) = N₁ * N₂ := by
    simp only [N₁, N₂]; push_cast; ring
  have h1c : ((M₀₁ * M₁₁ * M₂₁ : ℕ) : ℝ) = N₁ := by simp only [N₁]; push_cast; rfl
  have h2c : ((M₀₂ * M₁₂ * M₂₂ : ℕ) : ℝ) = N₂ := by simp only [N₂]; push_cast; rfl
  rw [hcast]
  calc (N₁ * N₂)⁻¹ * _
      ≤ (N₁ * N₂)⁻¹ * _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = _ := by rw [h1c, h2c]; field_simp [hN1.ne', hN2.ne']

private theorem concatCode_errProb₀_le {M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ n₁ n₂ : ℕ}
    [NeZero M₀₁] [NeZero M₁₁] [NeZero M₂₁] [NeZero M₀₂] [NeZero M₁₂] [NeZero M₂₂]
    (b : ℝ) {C₁ : PartiallyCognitiveCode M₀₁ M₁₁ M₂₁ n₁ ℝ ℝ ℝ ℝ}
    {C₂ : PartiallyCognitiveCode M₀₂ M₁₂ M₂₂ n₂ ℝ ℝ ℝ ℝ}
    (hd₁ : Measurable C₁.dec₁) (hd₂ : Measurable C₂.dec₁) :
    gaussErrProb₀ b (concatCode C₁ C₂) ≤ gaussErrProb₀ b C₁ + gaussErrProb₀ b C₂ := by
  rw [gaussErrProb₀_eq_avg b _ (measurable_concatCode_dec₁ hd₁ hd₂),
    gaussErrProb₀_eq_avg b C₁ hd₁, gaussErrProb₀_eq_avg b C₂ hd₂]
  refine concat_avg_err_le (fun w₁ ↦ measurableSet_ne_discrete
      (measurable_fst.comp (hd₁.comp (Measurable.of_eval fun i ↦
        measurable_const.add (measurable_pi_apply i)))) measurable_const)
    (fun w₂ ↦ measurableSet_ne_discrete
      (measurable_fst.comp (hd₂.comp (Measurable.of_eval fun j ↦
        measurable_const.add (measurable_pi_apply j)))) measurable_const) fun p ↦ ?_
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, concatCode, msgTripleEquiv,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply, vecLeft_channelY₁, vecRight_channelY₁, ne_eq,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, not_and_or, vecLeft, vecRight]

private theorem concatCode_errProb₁_le {M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ n₁ n₂ : ℕ}
    [NeZero M₀₁] [NeZero M₁₁] [NeZero M₂₁] [NeZero M₀₂] [NeZero M₁₂] [NeZero M₂₂]
    (b : ℝ) {C₁ : PartiallyCognitiveCode M₀₁ M₁₁ M₂₁ n₁ ℝ ℝ ℝ ℝ}
    {C₂ : PartiallyCognitiveCode M₀₂ M₁₂ M₂₂ n₂ ℝ ℝ ℝ ℝ}
    (hd₁ : Measurable C₁.dec₁) (hd₂ : Measurable C₂.dec₁) :
    gaussErrProb₁ b (concatCode C₁ C₂) ≤ gaussErrProb₁ b C₁ + gaussErrProb₁ b C₂ := by
  rw [gaussErrProb₁_eq_avg b _ (measurable_concatCode_dec₁ hd₁ hd₂),
    gaussErrProb₁_eq_avg b C₁ hd₁, gaussErrProb₁_eq_avg b C₂ hd₂]
  refine concat_avg_err_le (fun w₁ ↦ measurableSet_ne_discrete
      (measurable_snd.comp (hd₁.comp (Measurable.of_eval fun i ↦
        measurable_const.add (measurable_pi_apply i)))) measurable_const)
    (fun w₂ ↦ measurableSet_ne_discrete
      (measurable_snd.comp (hd₂.comp (Measurable.of_eval fun j ↦
        measurable_const.add (measurable_pi_apply j)))) measurable_const) fun p ↦ ?_
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, concatCode, msgTripleEquiv,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply, vecLeft_channelY₁, vecRight_channelY₁, ne_eq,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, not_and_or, vecLeft, vecRight]

private theorem concatCode_errProb₂_le {M₀₁ M₁₁ M₂₁ M₀₂ M₁₂ M₂₂ n₁ n₂ : ℕ}
    [NeZero M₀₁] [NeZero M₁₁] [NeZero M₂₁] [NeZero M₀₂] [NeZero M₁₂] [NeZero M₂₂]
    (a : ℝ) {C₁ : PartiallyCognitiveCode M₀₁ M₁₁ M₂₁ n₁ ℝ ℝ ℝ ℝ}
    {C₂ : PartiallyCognitiveCode M₀₂ M₁₂ M₂₂ n₂ ℝ ℝ ℝ ℝ}
    (hd₁ : Measurable C₁.dec₂) (hd₂ : Measurable C₂.dec₂) :
    gaussErrProb₂ a (concatCode C₁ C₂) ≤ gaussErrProb₂ a C₁ + gaussErrProb₂ a C₂ := by
  rw [gaussErrProb₂_eq_avg a _ (measurable_concatCode_dec₂ hd₁ hd₂),
    gaussErrProb₂_eq_avg a C₁ hd₁, gaussErrProb₂_eq_avg a C₂ hd₂]
  refine concat_avg_err_le (fun w₁ ↦ measurableSet_ne_discrete
      (hd₁.comp (Measurable.of_eval fun i ↦ measurable_const.add (measurable_pi_apply i)))
      measurable_const)
    (fun w₂ ↦ measurableSet_ne_discrete
      (hd₂.comp (Measurable.of_eval fun j ↦ measurable_const.add (measurable_pi_apply j)))
      measurable_const) fun p ↦ ?_
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, concatCode, msgTripleEquiv,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply, vecLeft_channelY₂, vecRight_channelY₂, ne_eq,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, not_and_or, vecLeft, vecRight]

private theorem blockRate_mul_add {M₁ M₂ n₁ n₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    blockRate (M₁ * M₂) (n₁ + n₂) =
      ((n₁ : ℝ) * blockRate M₁ n₁ + (n₂ : ℝ) * blockRate M₂ n₂) / ((n₁ + n₂ : ℕ) : ℝ) := by
  rw [blockRate_def, blockRate_def, blockRate_def]
  have hM₁ : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
  have hM₂ : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₂)
  have hn₁' : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁
  have hn₂' : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂
  rw [Nat.cast_mul, Real.log_mul hM₁ hM₂, mul_div_cancel₀ _ hn₁', mul_div_cancel₀ _ hn₂']

private theorem timeShare_rate_le {M₁ M₂ n₁ n₂ n : ℕ} [NeZero M₁] [NeZero M₂]
    {u v r₁ r₂ ε B : ℝ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hsum : n₁ + n₂ = n)
    (huv : u + v = 1) (hr1 : 0 ≤ r₁) (hr2 : 0 ≤ r₂) (hrB : r₁ + r₂ ≤ B)
    (hn1_le : (n₁ : ℝ) ≤ u * (n : ℝ)) (hun_lt : u * (n : ℝ) < (n₁ : ℝ) + 1)
    (hB_le : B ≤ (ε / 2) * (n : ℝ))
    (h1 : r₁ - ε / 2 ≤ blockRate M₁ n₁) (h2 : r₂ - ε / 2 ≤ blockRate M₂ n₂) :
    (u * r₁ + v * r₂) - ε ≤ blockRate (M₁ * M₂) (n₁ + n₂) := by
  rw [blockRate_mul_add (by omega) (by omega)]
  have hn_cast : ((n₁ + n₂ : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hn12 : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  rw [hn_cast, le_div_iff₀ hn_pos]
  have hc1 : (n₁ : ℝ) * (r₁ - ε / 2) ≤ (n₁ : ℝ) * blockRate M₁ n₁ :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hc2 : (n₂ : ℝ) * (r₂ - ε / 2) ≤ (n₂ : ℝ) * blockRate M₂ n₂ :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hloss1 : (u * (n : ℝ) - (n₁ : ℝ)) * r₁ ≤ r₁ := by
    have : u * (n : ℝ) - (n₁ : ℝ) ≤ 1 := by linarith
    nlinarith
  have hloss2 : (v * (n : ℝ) - (n₂ : ℝ)) * r₂ ≤ 0 := by
    have : v * (n : ℝ) - (n₂ : ℝ) ≤ 0 := by
      have : v * (n : ℝ) = (n : ℝ) - u * (n : ℝ) := by rw [show v = 1 - u by linarith]; ring
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg this hr2
  have hstep : (u * r₁ + v * r₂ - ε) * (n : ℝ) ≤
      (n₁ : ℝ) * (r₁ - ε / 2) + (n₂ : ℝ) * (r₂ - ε / 2) := by
    have hid : (n₁ : ℝ) * (r₁ - ε / 2) + (n₂ : ℝ) * (r₂ - ε / 2) -
        (u * r₁ + v * r₂ - ε) * (n : ℝ) =
        ((ε / 2) * (n : ℝ) - (u * (n : ℝ) - (n₁ : ℝ)) * r₁ -
          (v * (n : ℝ) - (n₂ : ℝ)) * r₂) := by
      have : ((n₁ : ℝ) + (n₂ : ℝ)) * (ε / 2) = (n : ℝ) * (ε / 2) := by rw [hn12]
      linarith
    linarith
  linarith

/-- Convexity of the set of operationally achievable Gaussian base rate triples via block
time-sharing (`concatCode`). -/
theorem convex_isAchievableGaussianBaseRate (P₁ P₂ a b : ℝ) :
    Convex ℝ {R | IsAchievableGaussianBaseRate P₁ P₂ a b R} := by
  rintro R₁ hR₁ R₂ hR₂ u v hu hv huv
  by_cases hu0 : u = 0
  · subst hu0; have hv1 : v = 1 := by linarith
    subst hv1; simpa using hR₂
  by_cases hv0 : v = 0
  · subst hv0; have hu1 : u = 1 := by linarith
    subst hu1; simpa using hR₁
  have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  have hR₁' : IsAchievableGaussianBaseRate P₁ P₂ a b R₁ := hR₁
  have hR₂' : IsAchievableGaussianBaseRate P₁ P₂ a b R₂ := hR₂
  rw [Set.mem_ofPred_eq, isAchievableGaussianBaseRate_iff]
  refine ⟨by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact add_nonneg (mul_nonneg hu hR₁'.1) (mul_nonneg hv hR₂'.1),
    by
      simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact add_nonneg (mul_nonneg hu hR₁'.2.1) (mul_nonneg hv hR₂'.2.1),
    by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact add_nonneg (mul_nonneg hu hR₁'.2.2.1) (mul_nonneg hv hR₂'.2.2.1),
    fun ε hε ↦ ?_⟩
  rcases hR₁'.2.2.2 (ε / 2) (by linarith) with ⟨N₁, hN₁⟩
  rcases hR₂'.2.2.2 (ε / 2) (by linarith) with ⟨N₂, hN₂⟩
  set B : ℝ := R₁.1 + R₂.1 + R₁.2.1 + R₂.2.1 + R₁.2.2 + R₂.2.2 + 1
  let N₀ : ℕ := max (Nat.ceil (((max N₁ 1 : ℕ) + 1 : ℝ) / u))
    (max (Nat.ceil (((max N₂ 1 : ℕ) : ℝ) / v)) (Nat.ceil (2 * B / ε)))
  refine ⟨N₀, fun n hn _ ↦ ?_⟩
  let n₁ : ℕ := Nat.floor (u * (n : ℝ))
  have hn1_le_un : (n₁ : ℝ) ≤ u * (n : ℝ) := Nat.floor_le (by positivity)
  have hun_lt_hn1 : u * (n : ℝ) < (n₁ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle_n : n₁ ≤ n := by
    have : (n₁ : ℝ) ≤ (n : ℝ) := hn1_le_un.trans (by nlinarith)
    exact_mod_cast this
  let n₂ : ℕ := n - n₁
  have hsum_n : n₁ + n₂ = n := Nat.add_sub_of_le hle_n
  have hn1_ge : N₁ ≤ n₁ ∧ 1 ≤ n₁ := by
    have h1 : (((max N₁ 1 : ℕ) + 1 : ℝ) / u) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_left _ _) hn))
    have h2 : ((max N₁ 1 : ℕ) : ℝ) + 1 ≤ u * (n : ℝ) := by linarith [(div_le_iff₀ hu_pos).mp h1]
    have h4 : max N₁ 1 ≤ n₁ := by
      have : ((max N₁ 1 : ℕ) : ℝ) ≤ (n₁ : ℝ) := by linarith
      exact_mod_cast this
    exact ⟨(le_max_left _ _).trans h4, (le_max_right _ _).trans h4⟩
  have hn2_ge : N₂ ≤ n₂ ∧ 1 ≤ n₂ := by
    have h1 : (((max N₂ 1 : ℕ) : ℝ) / v) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn))
    have h2 : ((max N₂ 1 : ℕ) : ℝ) ≤ v * (n : ℝ) := by linarith [(div_le_iff₀ hv_pos).mp h1]
    have h3 : v * (n : ℝ) ≤ (n₂ : ℝ) := by
      have hcast : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hsum_n
      nlinarith
    have h4 : max N₂ 1 ≤ n₂ := by exact_mod_cast h2.trans h3
    exact ⟨(le_max_left _ _).trans h4, (le_max_right _ _).trans h4⟩
  have hB_le : B ≤ (ε / 2) * (n : ℝ) := by
    have h1 : 2 * B / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans
        (by exact_mod_cast (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn))
    linarith [(div_le_iff₀ hε).mp h1]
  rcases hN₁ n₁ hn1_ge.1 hn1_ge.2 with
    ⟨M₀₁, M₁₁, M₂₁, _, _, _, C₁, hd₁₁, hd₂₁, hP₁₁, hP₂₁, hr₀₁, hr₁₁, hr₂₁, he₀₁, he₁₁, he₂₁⟩
  rcases hN₂ n₂ hn2_ge.1 hn2_ge.2 with
    ⟨M₀₂, M₁₂, M₂₂, _, _, _, C₂, hd₁₂, hd₂₂, hP₁₂, hP₂₂, hr₀₂, hr₁₂, hr₂₂, he₀₂, he₁₂, he₂₂⟩
  have hex : ∃ (M₀ M₁ M₂ : ℕ) (_ : NeZero M₀) (_ : NeZero M₁) (_ : NeZero M₂)
      (C : PartiallyCognitiveCode M₀ M₁ M₂ (n₁ + n₂) ℝ ℝ ℝ ℝ),
      Measurable C.dec₁ ∧ Measurable C.dec₂ ∧
      HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ (n₁ + n₂)) (n₁ + n₂) (gaussTxX₁ C) P₁ ∧
      HasBoundedBlockPower (gaussCodeMeasure M₀ M₁ M₂ (n₁ + n₂)) (n₁ + n₂) (gaussTxX₂ C) P₂ ∧
      (u • R₁ + v • R₂).1 - ε ≤ blockRate M₀ (n₁ + n₂) ∧
      (u • R₁ + v • R₂).2.1 - ε ≤ blockRate M₁ (n₁ + n₂) ∧
      (u • R₁ + v • R₂).2.2 - ε ≤ blockRate M₂ (n₁ + n₂) ∧
      gaussErrProb₀ b C ≤ ε ∧ gaussErrProb₁ b C ≤ ε ∧ gaussErrProb₂ a C ≤ ε :=
    ⟨M₀₁ * M₀₂, M₁₁ * M₁₂, M₂₁ * M₂₂, inferInstance, inferInstance, inferInstance,
      concatCode C₁ C₂, measurable_concatCode_dec₁ hd₁₁ hd₁₂, measurable_concatCode_dec₂ hd₂₁ hd₂₂,
      concatCode_power₁ hP₁₁ hP₁₂, concatCode_power₂ hP₂₁ hP₂₂,
      by simpa [smul_eq_mul] using timeShare_rate_le hn1_ge.2 hn2_ge.2 hsum_n huv hR₁'.1 hR₂'.1
          (by linarith [hR₁'.2.1, hR₁'.2.2.1, hR₂'.2.1, hR₂'.2.2.1]) hn1_le_un hun_lt_hn1 hB_le
          hr₀₁ hr₀₂,
      by simpa [smul_eq_mul] using timeShare_rate_le hn1_ge.2 hn2_ge.2 hsum_n huv hR₁'.2.1
          hR₂'.2.1 (by linarith [hR₁'.1, hR₁'.2.2.1, hR₂'.1, hR₂'.2.2.1]) hn1_le_un hun_lt_hn1
          hB_le hr₁₁ hr₁₂,
      by simpa [smul_eq_mul] using timeShare_rate_le hn1_ge.2 hn2_ge.2 hsum_n huv hR₁'.2.2.1
          hR₂'.2.2.1 (by linarith [hR₁'.1, hR₁'.2.1, hR₂'.1, hR₂'.2.1]) hn1_le_un hun_lt_hn1 hB_le
          hr₂₁ hr₂₂,
      (concatCode_errProb₀_le b hd₁₁ hd₁₂).trans (by linarith),
      (concatCode_errProb₁_le b hd₁₁ hd₁₂).trans (by linarith),
      (concatCode_errProb₂_le a hd₂₁ hd₂₂).trans (by linarith)⟩
  rw [hsum_n] at hex; exact hex

/-- Convexity of the unconstrained operational Gaussian capacity region via time-sharing. -/
theorem convex_gaussianBaseCapacityRegion (P₁ P₂ a b : ℝ) :
    Convex ℝ (gaussianBaseCapacityRegion P₁ P₂ a b) := by
  rw [gaussianBaseCapacityRegion_def]
  exact (convex_isAchievableGaussianBaseRate P₁ P₂ a b).closure

/-- Convexity of the constrained operational Gaussian capacity region via time-sharing. -/
theorem convex_gaussianCapacityRegion (P₁ P₂ a b μ : ℝ) :
    Convex ℝ (gaussianCapacityRegion P₁ P₂ a b μ) := by
  rw [gaussianCapacityRegion_eq_inter]
  change Convex ℝ (gaussianBaseCapacityRegion P₁ P₂ a b ∩ {R : ℝ × ℝ × ℝ | R.2.1 ≥ μ * R.1})
  refine (convex_gaussianBaseCapacityRegion P₁ P₂ a b).inter ?_
  rintro ⟨r₀, r₁, r₂⟩ hr ⟨s₀, s₁, s₂⟩ hs u v hu hv _
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr hs ⊢
  nlinarith

end TimeSharing

end Papers.arxiv_0812_4985

end
