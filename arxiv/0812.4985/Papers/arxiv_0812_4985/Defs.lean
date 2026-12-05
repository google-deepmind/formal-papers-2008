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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.Convex.Hull

/-!
# System Model, Preliminaries, and Rate Region Definitions for Partially Cognitive Radios

Formalizes Section II (System Model and Preliminaries) and the rate-region definitions of
Section III.B (Definitions 1 and 2), Section IV (Definitions 3 and 4, and $\mathcal{R}_{in}$),
and Section V (weighted sum-rate optimality) of G. Chung, S. Sridharan, S. Vishwanath, and
C. S. Hwang, *"On the Capacity of Partially Cognitive Radios"*, `arXiv:0812.4985v1`.

## Main declarations

- **Section II & III.A — Discrete Markov chains and weak interference**:
  `IsDiscreteMarkovChain`, `IsCondDiscreteMarkovChain`, `IsWeakInterferenceDMC`.
- **Section II.A — Discrete memoryless partially cognitive radio channel and block codes**:
  `dmcExtend_apply_prod`, `PartiallyCognitiveCode`, `codeInputVec`, `codeJointPMF`, `codeMeasure`,
  `msgW₀`, `msgW₀_def`, `msgW₁`, `msgW₁_def`, `msgW₂`, `msgW₂_def`, `txX₁Vec`, `txX₂Vec`, `txX₁`,
  `txX₂`, `rxY₁Vec`, `rxY₁Vec_def`, `rxY₂Vec`, `rxY₂Vec_def`, `rxY₁`, `rxY₁_def`, `rxY₂`,
  `rxY₂_def`, `errProb₀`, `errProb₁`, `errProb₂`, `blockRate`, `IsRateErrorCode`,
  `IsAchievableDMCRate`, `dmcCapacityRegion`.
- **Section II.B, III.B, IV & V — Gaussian partially cognitive channel and rate regions**:
  `gaussianChannelY₁`, `gaussianChannelY₁_def`, `gaussianChannelY₂`, `gaussianChannelY₂_def`,
  `HasBoundedBlockPower`, `gaussianOuterR0Bound`, `gaussianOuterSumBound`, `gaussianOuterR2Bound`,
  `gaussianOuterR2BoundLiteral`, `gaussianOuterSliceRaw`, `gaussianOuterSlice` (Definition 1,
  $\mathcal{R}_{out}^{\alpha,\beta}$), `gaussianOuterRegion` (Definition 2, $\mathcal{R}_{out}$),
  `gaussianOuterSliceLiteral`, `gaussianOuterRegionLiteral`, `achievableR1LegitBound`,
  `achievableR1CogBound`, `gaussianInnerSliceRaw`, `gaussianInnerSlice` (Definition 3,
  $\mathcal{R}_i^{\alpha,\beta}$), `gaussianInnerBaseRegion` (Definition 4, $\mathcal{R}_i$),
  `gaussianAchievableRegion` (Theorem 3, $\mathcal{R}_{in}$), `weightedSumRate`,
  `IsSumOptimalRegion`.

## Source correspondence

- `ISIT_ver.tex` (`arXiv:0812.4985v1`):
  Section II (`ISIT_ver.tex:65-96`), Section III.A (`ISIT_ver.tex:100-105`),
  Section III.B (`ISIT_ver.tex:239-257`, Definitions 1 and 2),
  Section IV (`ISIT_ver.tex:353-378`, Definitions 3 and 4, `\label{eqn : achievable region}`),
  and Section V (`ISIT_ver.tex:439-443`).

## Formalization notes

- In Definition 1 (`ISIT_ver.tex:245`), the display equation omits the prefactor $\frac{1}{2}$ on
  the $R_2$ constraint, writing $R_2 \le \log(\alpha P_2 + 1)$, whereas the proof of Theorem 2
  (`ISIT_ver.tex:273, 277`), Definition 3 (`ISIT_ver.tex:360`), and Section V (`ISIT_ver.tex:468,
  513`) all use $R_2 \le \frac{1}{2}\log(1 + \alpha P_2)$. Both bounds (`gaussianOuterR2Bound` and
  `gaussianOuterR2BoundLiteral`) and their induced outer regions are formalized, with
  `gaussianOuterR2Bound P₂ α ≤ gaussianOuterR2BoundLiteral P₂ α` for $\alpha, P_2 \ge 0$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0812_4985

/-! ### 1. Discrete Markov Chains and Weak Interference Condition (Section II & III.A) -/

section DiscreteMarkovChain

variable {Ω α β γ δ : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
  [Fintype γ] [MeasurableSpace γ] [Fintype δ] [MeasurableSpace δ]

/-- Discrete Markov chain $X \Rightarrow Y \Rightarrow Z$ under measure $P$:
$X$ and $Z$ are conditionally independent given $Y$, characterized by vanishing conditional mutual
information $I(X; Z \mid Y) = 0$. -/
def IsDiscreteMarkovChain (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : Prop :=
  condMutualInfoRVReal X Z Y P = 0

theorem isDiscreteMarkovChain_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    IsDiscreteMarkovChain X Y Z P = (condMutualInfoRVReal X Z Y P = 0) := rfl

@[simp, grind =]
theorem isDiscreteMarkovChain_iff {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} :
    IsDiscreteMarkovChain X Y Z P ↔ condMutualInfoRVReal X Z Y P = 0 := Iff.rfl

/-- Symmetry of the discrete Markov chain predicate: $X \Rightarrow Y \Rightarrow Z$ holds iff
$Z \Rightarrow Y \Rightarrow X$. -/
theorem isDiscreteMarkovChain_comm [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    IsDiscreteMarkovChain X Y Z P ↔ IsDiscreteMarkovChain Z Y X P := by
  rw [isDiscreteMarkovChain_iff, isDiscreteMarkovChain_iff, condMutualInfoRVReal_comm hX hZ hY]

/-- A discrete Markov chain $X \Rightarrow Y \Rightarrow Z$ satisfies the conditional entropy
invariance $H(Z \mid X, Y) = H(Z \mid Y)$. -/
theorem IsDiscreteMarkovChain.condEntropyRVReal_eq [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (h : IsDiscreteMarkovChain X Y Z P) :
    condEntropyRVReal Z (fun ω ↦ (X ω, Y ω)) P = condEntropyRVReal Z Y P := by
  have h0 : condMutualInfoRVReal Z X Y P = 0 := by rwa [condMutualInfoRVReal_comm hZ hX hY]
  linarith [condMutualInfoRVReal_eq_cond_sub hZ hX hY]

/-- Conditional discrete Markov chain $X \mid C \Rightarrow Y \mid C \Rightarrow Z \mid C$ under
measure $P$: $X$ and $Z$ are conditionally independent given $(Y, C)$. -/
def IsCondDiscreteMarkovChain (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (C : Ω → δ)
    (P : Measure Ω) : Prop :=
  condMutualInfoRVReal X Z (fun ω ↦ (Y ω, C ω)) P = 0

theorem isCondDiscreteMarkovChain_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (C : Ω → δ)
    (P : Measure Ω) :
    IsCondDiscreteMarkovChain X Y Z C P =
      (condMutualInfoRVReal X Z (fun ω ↦ (Y ω, C ω)) P = 0) := rfl

@[simp, grind =]
theorem isCondDiscreteMarkovChain_iff {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {C : Ω → δ}
    {P : Measure Ω} :
    IsCondDiscreteMarkovChain X Y Z C P ↔
      condMutualInfoRVReal X Z (fun ω ↦ (Y ω, C ω)) P = 0 := Iff.rfl

/-- Weak interference condition (Eq. (2) of Section III.A):
$X_2 \mid X_1 \Rightarrow Y_1 \mid X_1 \Rightarrow Y_2 \mid X_1$, i.e., given $X_1$, $X_2$ and $Y_2$
are conditionally independent given $Y_1$. -/
def IsWeakInterferenceDMC (X₁ : Ω → α) (X₂ : Ω → β) (Y₁ : Ω → γ) (Y₂ : Ω → δ)
    (P : Measure Ω) : Prop :=
  IsCondDiscreteMarkovChain X₂ Y₁ Y₂ X₁ P

theorem isWeakInterferenceDMC_def (X₁ : Ω → α) (X₂ : Ω → β) (Y₁ : Ω → γ) (Y₂ : Ω → δ)
    (P : Measure Ω) :
    IsWeakInterferenceDMC X₁ X₂ Y₁ Y₂ P = IsCondDiscreteMarkovChain X₂ Y₁ Y₂ X₁ P := rfl

@[simp, grind =]
theorem isWeakInterferenceDMC_iff {X₁ : Ω → α} {X₂ : Ω → β} {Y₁ : Ω → γ} {Y₂ : Ω → δ}
    {P : Measure Ω} :
    IsWeakInterferenceDMC X₁ X₂ Y₁ Y₂ P ↔
      condMutualInfoRVReal X₂ Y₂ (fun ω ↦ (Y₁ ω, X₁ ω)) P = 0 := Iff.rfl

end DiscreteMarkovChain

/-! ### 2. Discrete Memoryless Partially Cognitive Radio Channel and Block Codes (Section II.A) -/

section DiscreteMemorylessCognitiveChannel

variable {X₁ X₂ Y₁ Y₂ : Type*} {M₀ M₁ M₂ n : ℕ}

/-- Memoryless $n$-fold product transition probability (Section II.A):
$p(y_1^n, y_2^n \mid x_1^n, x_2^n) = \prod_{i=1}^n p(y_{1,i}, y_{2,i} \mid x_{1,i}, x_{2,i})$. -/
theorem dmcExtend_apply_prod (n : ℕ) (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (x : Fin n → X₁ × X₂) (y : Fin n → Y₁ × Y₂) :
    dmcExtend n W x y = ∏ i : Fin n, W (x i) (y i) := by
  rw [dmcExtend_apply, PMF.pi_apply]

/-- Block code of length $n$ and message cardinalities $(M_0, M_1, M_2)$ for a two-user partially
cognitive radio channel (Fig. 1, Section II.A), where $W_0$ is known to both transmitters. -/
@[ext]
structure PartiallyCognitiveCode (M₀ M₁ M₂ n : ℕ) (X₁ X₂ Y₁ Y₂ : Type*) where
  /-- Legitimate transmitter's encoding map $(W_0, W_1) \mapsto X_1^n$. -/
  enc₁ : Fin M₀ × Fin M₁ → (Fin n → X₁)
  /-- Partially cognitive transmitter's encoding map $(W_0, W_2) \mapsto X_2^n$. -/
  enc₂ : Fin M₀ × Fin M₂ → (Fin n → X₂)
  /-- Legitimate receiver's decoding map $Y_1^n \mapsto (\hat{W}_0, \hat{W}_1)$. -/
  dec₁ : (Fin n → Y₁) → Fin M₀ × Fin M₁
  /-- Cognitive receiver's decoding map $Y_2^n \mapsto \hat{W}_2$. -/
  dec₂ : (Fin n → Y₂) → Fin M₂

/-- Combined $n$-letter channel input $(X_{1,i}, X_{2,i})_{i=1}^n$ generated by messages
$(w_0, w_1, w_2)$ under a partially cognitive code $C$. -/
def codeInputVec (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂)
    (w : Fin M₀ × Fin M₁ × Fin M₂) : Fin n → X₁ × X₂ :=
  fun i ↦ (C.enc₁ (w.1, w.2.1) i, C.enc₂ (w.1, w.2.2) i)

theorem codeInputVec_def (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂)
    (w : Fin M₀ × Fin M₁ × Fin M₂) :
    codeInputVec C w = fun i ↦ (C.enc₁ (w.1, w.2.1) i, C.enc₂ (w.1, w.2.2) i) := rfl

@[simp, grind =]
theorem codeInputVec_apply (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂)
    (w : Fin M₀ × Fin M₁ × Fin M₂) (i : Fin n) :
    codeInputVec C w i = (C.enc₁ (w.1, w.2.1) i, C.enc₂ (w.1, w.2.2) i) := rfl

/-- Induced joint PMF on message triples $(W_0, W_1, W_2)$ and $n$-letter channel outputs
$(Y_1^n, Y_2^n)$ under uniform independent messages and memoryless channel $W^n$. -/
def codeJointPMF [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    PMF ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :=
  channelJointPMF (PMF.uniformFintype (Fin M₀ × Fin M₁ × Fin M₂))
    (fun w ↦ dmcExtend n W (codeInputVec C w))

theorem codeJointPMF_def [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    codeJointPMF W C =
      channelJointPMF (PMF.uniformFintype (Fin M₀ × Fin M₁ × Fin M₂))
        (fun w ↦ dmcExtend n W (codeInputVec C w)) := rfl

@[simp, grind =]
theorem codeJointPMF_apply [NeZero M₀] [NeZero M₁] [NeZero M₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂)
    (z : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    codeJointPMF W C z =
      (Fintype.card (Fin M₀ × Fin M₁ × Fin M₂) : ℝ≥0∞)⁻¹ *
        ∏ i : Fin n, W (C.enc₁ (z.1.1, z.1.2.1) i, C.enc₂ (z.1.1, z.1.2.2) i) (z.2 i) := by
  rw [codeJointPMF_def, channelJointPMF_apply, PMF.uniformFintype_apply, dmcExtend_apply_prod,
    codeInputVec_def]

/-- Probability measure on message-output sample space induced by `codeJointPMF W C`. -/
def codeMeasure [NeZero M₀] [NeZero M₁] [NeZero M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    Measure ((Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :=
  (codeJointPMF W C).toMeasure

theorem codeMeasure_def [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    codeMeasure W C = (codeJointPMF W C).toMeasure := rfl

instance instIsProbabilityMeasureCodeMeasure [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    IsProbabilityMeasure (codeMeasure W C) := by
  rw [codeMeasure_def]; infer_instance

/-- Common message random variable $W_0$ known to both transmitters. -/
def msgW₀ (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : Fin M₀ := ω.1.1
theorem msgW₀_def (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : msgW₀ ω = ω.1.1 := rfl

/-- Private message random variable $W_1$ of legitimate Transmitter 1. -/
def msgW₁ (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : Fin M₁ := ω.1.2.1
theorem msgW₁_def (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : msgW₁ ω = ω.1.2.1 := rfl

/-- Private message random variable $W_2$ of partially cognitive Transmitter 2. -/
def msgW₂ (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : Fin M₂ := ω.1.2.2
theorem msgW₂_def (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : msgW₂ ω = ω.1.2.2 := rfl

/-- Transmitter 1's $n$-letter codeword vector $X_1^n = \mathrm{enc}_1(W_0, W_1)$. -/
def txX₁Vec (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : Fin n → X₁ :=
  C.enc₁ (ω.1.1, ω.1.2.1)
theorem txX₁Vec_def (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    txX₁Vec C ω = C.enc₁ (ω.1.1, ω.1.2.1) := rfl

/-- Transmitter 2's $n$-letter codeword vector $X_2^n = \mathrm{enc}_2(W_0, W_2)$. -/
def txX₂Vec (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : Fin n → X₂ :=
  C.enc₂ (ω.1.1, ω.1.2.2)
theorem txX₂Vec_def (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    txX₂Vec C ω = C.enc₂ (ω.1.1, ω.1.2.2) := rfl

/-- Transmitter 1's $i$-th symbol $X_{1,i}$. -/
def txX₁ (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : X₁ :=
  C.enc₁ (ω.1.1, ω.1.2.1) i
theorem txX₁_def (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    txX₁ C i ω = C.enc₁ (ω.1.1, ω.1.2.1) i := rfl

/-- Transmitter 2's $i$-th symbol $X_{2,i}$. -/
def txX₂ (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : X₂ :=
  C.enc₂ (ω.1.1, ω.1.2.2) i
theorem txX₂_def (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n)
    (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    txX₂ C i ω = C.enc₂ (ω.1.1, ω.1.2.2) i := rfl

/-- Receiver 1's $n$-letter output vector $Y_1^n$. -/
def rxY₁Vec (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : Fin n → Y₁ :=
  fun i ↦ (ω.2 i).1
theorem rxY₁Vec_def (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    rxY₁Vec ω = fun i ↦ (ω.2 i).1 := rfl

/-- Receiver 2's $n$-letter output vector $Y_2^n$. -/
def rxY₂Vec (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : Fin n → Y₂ :=
  fun i ↦ (ω.2 i).2
theorem rxY₂Vec_def (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    rxY₂Vec ω = fun i ↦ (ω.2 i).2 := rfl

/-- Receiver 1's $i$-th output symbol $Y_{1,i}$. -/
def rxY₁ (i : Fin n) (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : Y₁ := (ω.2 i).1
theorem rxY₁_def (i : Fin n) (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    rxY₁ i ω = (ω.2 i).1 := rfl

/-- Receiver 2's $i$-th output symbol $Y_{2,i}$. -/
def rxY₂ (i : Fin n) (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) : Y₂ := (ω.2 i).2
theorem rxY₂_def (i : Fin n) (ω : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    rxY₂ i ω = (ω.2 i).2 := rfl

/-- Average probability of decoding error $P_{e,0} = \mathbb{P}(\hat{W}_0 \neq W_0)$ at
Receiver 1 for message $W_0$. -/
def errProb₀ [NeZero M₀] [NeZero M₁] [NeZero M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) : ℝ :=
  (codeMeasure W C).real {ω | (C.dec₁ (rxY₁Vec ω)).1 ≠ msgW₀ ω}
theorem errProb₀_def [NeZero M₀] [NeZero M₁] [NeZero M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    errProb₀ W C = (codeMeasure W C).real {ω | (C.dec₁ (rxY₁Vec ω)).1 ≠ msgW₀ ω} := rfl

/-- Average probability of decoding error $P_{e,1} = \mathbb{P}(\hat{W}_1 \neq W_1)$ at
Receiver 1 for message $W_1$. -/
def errProb₁ [NeZero M₀] [NeZero M₁] [NeZero M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) : ℝ :=
  (codeMeasure W C).real {ω | (C.dec₁ (rxY₁Vec ω)).2 ≠ msgW₁ ω}
theorem errProb₁_def [NeZero M₀] [NeZero M₁] [NeZero M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    errProb₁ W C = (codeMeasure W C).real {ω | (C.dec₁ (rxY₁Vec ω)).2 ≠ msgW₁ ω} := rfl

/-- Average probability of decoding error $P_{e,2} = \mathbb{P}(\hat{W}_2 \neq W_2)$ at
Receiver 2 for message $W_2$. -/
def errProb₂ [NeZero M₀] [NeZero M₁] [NeZero M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) : ℝ :=
  (codeMeasure W C).real {ω | C.dec₂ (rxY₂Vec ω) ≠ msgW₂ ω}
theorem errProb₂_def [NeZero M₀] [NeZero M₁] [NeZero M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    errProb₂ W C = (codeMeasure W C).real {ω | C.dec₂ (rxY₂Vec ω) ≠ msgW₂ ω} := rfl

/-- Block code rate $R_t = \log(M_t) / n$ for message cardinality $M_t$ and block length $n$. -/
def blockRate (M n : ℕ) : ℝ := Real.log (M : ℝ) / (n : ℝ)
theorem blockRate_def (M n : ℕ) : blockRate M n = Real.log (M : ℝ) / (n : ℝ) := rfl

@[simp, grind =]
theorem blockRate_one_left (n : ℕ) : blockRate 1 n = 0 := by simp [blockRate_def]

/-- Predicate for an $(R_0, R_1, R_2, n, P_{e,0}, P_{e,1}, P_{e,2})$ code (Section II.A, line 79):
$R_t = \log(M_t) / n$ and the average decoding error probabilities are at most $P_{e,t}$ for
$t = 0, 1, 2$. -/
def IsRateErrorCode [NeZero M₀] [NeZero M₁] [NeZero M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (R₀ R₁ R₂ Pe₀ Pe₁ Pe₂ : ℝ) : Prop :=
  blockRate M₀ n = R₀ ∧ blockRate M₁ n = R₁ ∧ blockRate M₂ n = R₂ ∧
    errProb₀ W C ≤ Pe₀ ∧ errProb₁ W C ≤ Pe₁ ∧ errProb₂ W C ≤ Pe₂

theorem isRateErrorCode_def [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (R₀ R₁ R₂ Pe₀ Pe₁ Pe₂ : ℝ) :
    IsRateErrorCode W C R₀ R₁ R₂ Pe₀ Pe₁ Pe₂ =
      (blockRate M₀ n = R₀ ∧ blockRate M₁ n = R₁ ∧ blockRate M₂ n = R₂ ∧
        errProb₀ W C ≤ Pe₀ ∧ errProb₁ W C ≤ Pe₁ ∧ errProb₂ W C ≤ Pe₂) := rfl

@[simp, grind =]
theorem isRateErrorCode_iff [NeZero M₀] [NeZero M₁] [NeZero M₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)}
    {C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂} {R₀ R₁ R₂ Pe₀ Pe₁ Pe₂ : ℝ} :
    IsRateErrorCode W C R₀ R₁ R₂ Pe₀ Pe₁ Pe₂ ↔
      blockRate M₀ n = R₀ ∧ blockRate M₁ n = R₁ ∧ blockRate M₂ n = R₂ ∧
        errProb₀ W C ≤ Pe₀ ∧ errProb₁ W C ≤ Pe₁ ∧ errProb₂ W C ≤ Pe₂ := Iff.rfl

/-- A rate triple $(R_0, R_1, R_2)$ is achievable for the discrete memoryless partially cognitive
radio channel $W$ with rate-ratio parameter $\mu$ if $R_0, R_1, R_2 \ge 0$, $R_1 \ge \mu R_0$, and
for every $\varepsilon > 0$ there exists a positive block length $n \ge 1$ and a code whose rates
are within $\varepsilon$ of $(R_0, R_1, R_2)$ and whose error probabilities satisfy
$P_{e,t} \le \varepsilon$ for $t = 0, 1, 2$. -/
def IsAchievableDMCRate [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (μ : ℝ) (R : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧ R.2.1 ≥ μ * R.1 ∧
    ∀ ε > 0, ∃ (n M₀ M₁ M₂ : ℕ) (_ : NeZero n) (_ : NeZero M₀) (_ : NeZero M₁) (_ : NeZero M₂)
      (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂),
      R.1 - ε ≤ blockRate M₀ n ∧ R.2.1 - ε ≤ blockRate M₁ n ∧ R.2.2 - ε ≤ blockRate M₂ n ∧
        errProb₀ W C ≤ ε ∧ errProb₁ W C ≤ ε ∧ errProb₂ W C ≤ ε

theorem isAchievableDMCRate_def [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (μ : ℝ) (R : ℝ × ℝ × ℝ) :
    IsAchievableDMCRate W μ R =
      (0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧ R.2.1 ≥ μ * R.1 ∧
        ∀ ε > 0, ∃ (n M₀ M₁ M₂ : ℕ) (_ : NeZero n) (_ : NeZero M₀) (_ : NeZero M₁)
          (_ : NeZero M₂) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂),
          R.1 - ε ≤ blockRate M₀ n ∧ R.2.1 - ε ≤ blockRate M₁ n ∧
            R.2.2 - ε ≤ blockRate M₂ n ∧
            errProb₀ W C ≤ ε ∧ errProb₁ W C ≤ ε ∧ errProb₂ W C ≤ ε) := rfl

/-- The capacity region of the discrete memoryless partially cognitive radio channel $W$ with
rate-ratio restriction $R_1 \ge \mu R_0$: the topological closure of the set of all achievable
rate triples $(R_0, R_1, R_2)$ (Section II.A, line 79). -/
def dmcCapacityRegion [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (μ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  closure {R | IsAchievableDMCRate W μ R}

theorem dmcCapacityRegion_def [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (μ : ℝ) :
    dmcCapacityRegion W μ = closure {R | IsAchievableDMCRate W μ R} := rfl

end DiscreteMemorylessCognitiveChannel

/-! ### 3. Gaussian Partially Cognitive Radio Channel and Rate Regions
(Sections II.B, III.B, IV, V) -/

section GaussianCognitiveChannel

/-- Legitimate receiver signal equation $Y_1 = X_1 + b X_2 + Z_1$ in Eq. (1)
(`\label{eqn : channel}`). -/
def gaussianChannelY₁ (b x₁ x₂ z₁ : ℝ) : ℝ := x₁ + b * x₂ + z₁
theorem gaussianChannelY₁_def (b x₁ x₂ z₁ : ℝ) : gaussianChannelY₁ b x₁ x₂ z₁ = x₁ + b * x₂ + z₁ :=
  rfl
@[simp, grind =]
theorem gaussianChannelY₁_apply (b x₁ x₂ z₁ : ℝ) :
    gaussianChannelY₁ b x₁ x₂ z₁ = x₁ + b * x₂ + z₁ := rfl

/-- Cognitive receiver signal equation $Y_2 = a X_1 + X_2 + Z_2$ in Eq. (1)
(`\label{eqn : channel}`). -/
def gaussianChannelY₂ (a x₁ x₂ z₂ : ℝ) : ℝ := a * x₁ + x₂ + z₂
theorem gaussianChannelY₂_def (a x₁ x₂ z₂ : ℝ) : gaussianChannelY₂ a x₁ x₂ z₂ = a * x₁ + x₂ + z₂ :=
  rfl
@[simp, grind =]
theorem gaussianChannelY₂_apply (a x₁ x₂ z₂ : ℝ) :
    gaussianChannelY₂ a x₁ x₂ z₂ = a * x₁ + x₂ + z₂ := rfl

/-- Average block power constraint $\frac{1}{n} \sum_{i=1}^n \mathbb{E}[X_{t,i}^2] \le P_t$
for transmitter $t$ over $n$ channel uses (Section II.B, line 88). -/
def HasBoundedBlockPower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : Fin n → Ω → ℝ) (Pt : ℝ) : Prop :=
  (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂P) / (n : ℝ) ≤ Pt

theorem hasBoundedBlockPower_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : Fin n → Ω → ℝ) (Pt : ℝ) :
    HasBoundedBlockPower P n X Pt = ((∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂P) / (n : ℝ) ≤ Pt) := rfl

@[simp, grind =]
theorem hasBoundedBlockPower_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {Pt : ℝ} :
    HasBoundedBlockPower P n X Pt ↔ (∑ i : Fin n, ∫ ω, (X i ω) ^ 2 ∂P) / (n : ℝ) ≤ Pt := Iff.rfl

/-- Upper bound on $R_0$ in $\mathcal{R}_{out}^{\alpha,\beta}$ (Definition 1, Eq. (10)) and
$\mathcal{R}_i^{\alpha,\beta}$ (Definition 3, Eq. (25)). -/
def gaussianOuterR0Bound (P₁ P₂ b α β : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 + (β * P₁ + b ^ 2 * (1 - α) * P₂ +
    2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) / (1 + b ^ 2 * α * P₂))

theorem gaussianOuterR0Bound_def (P₁ P₂ b α β : ℝ) :
    gaussianOuterR0Bound P₁ P₂ b α β =
      2⁻¹ * Real.log (1 + (β * P₁ + b ^ 2 * (1 - α) * P₂ +
        2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) / (1 + b ^ 2 * α * P₂)) := rfl

/-- Upper bound on $R_0 + R_1$ in $\mathcal{R}_{out}^{\alpha,\beta}$ (Definition 1, Eq. (10)). -/
def gaussianOuterSumBound (P₁ P₂ b α β : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 + (P₁ + b ^ 2 * (1 - α) * P₂ +
    2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) / (1 + b ^ 2 * α * P₂))

theorem gaussianOuterSumBound_def (P₁ P₂ b α β : ℝ) :
    gaussianOuterSumBound P₁ P₂ b α β =
      2⁻¹ * Real.log (1 + (P₁ + b ^ 2 * (1 - α) * P₂ +
        2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) / (1 + b ^ 2 * α * P₂)) := rfl

/-- Upper bound $\frac{1}{2}\log(1 + \alpha P_2)$ on $R_2$ derived in Theorem 2
(`ISIT_ver.tex:273, 277`), Definition 3 (`ISIT_ver.tex:360`), and Section V (`ISIT_ver.tex:468,
513`). -/
def gaussianOuterR2Bound (P₂ α : ℝ) : ℝ := 2⁻¹ * Real.log (1 + α * P₂)
theorem gaussianOuterR2Bound_def (P₂ α : ℝ) :
    gaussianOuterR2Bound P₂ α = 2⁻¹ * Real.log (1 + α * P₂) := rfl

/-- Literal display expression $\log(\alpha P_2 + 1)$ printed in Definition 1
(`ISIT_ver.tex:245`, where the prefactor $\frac{1}{2}$ was omitted). -/
def gaussianOuterR2BoundLiteral (P₂ α : ℝ) : ℝ := Real.log (α * P₂ + 1)
theorem gaussianOuterR2BoundLiteral_def (P₂ α : ℝ) :
    gaussianOuterR2BoundLiteral P₂ α = Real.log (α * P₂ + 1) := rfl

/-- For $\alpha, P_2 \ge 0$, $\frac{1}{2}\log(1 + \alpha P_2) \le \log(\alpha P_2 + 1)$. -/
theorem gaussianOuterR2Bound_le_literal {P₂ α : ℝ} (hP₂ : 0 ≤ P₂) (hα : 0 ≤ α) :
    gaussianOuterR2Bound P₂ α ≤ gaussianOuterR2BoundLiteral P₂ α := by
  rw [gaussianOuterR2Bound_def, gaussianOuterR2BoundLiteral_def, add_comm (α * P₂) 1]
  have hlog : 0 ≤ Real.log (1 + α * P₂) := Real.log_nonneg (by nlinarith)
  linarith

/-- Polytope of non-negative rate triples $(R_0, R_1, R_2)$ satisfying the four inequalities of
Definition 1 (`ISIT_ver.tex:240-250`) for fixed power-split parameters $(\alpha, \beta)$. -/
def gaussianOuterSliceRaw (P₁ P₂ b μ α β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
    R.1 ≤ gaussianOuterR0Bound P₁ P₂ b α β ∧
    R.1 + R.2.1 ≤ gaussianOuterSumBound P₁ P₂ b α β ∧
    R.2.2 ≤ gaussianOuterR2Bound P₂ α ∧
    R.2.1 ≥ μ * R.1}

theorem gaussianOuterSliceRaw_def (P₁ P₂ b μ α β : ℝ) :
    gaussianOuterSliceRaw P₁ P₂ b μ α β =
      {R | 0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
        R.1 ≤ gaussianOuterR0Bound P₁ P₂ b α β ∧
        R.1 + R.2.1 ≤ gaussianOuterSumBound P₁ P₂ b α β ∧
        R.2.2 ≤ gaussianOuterR2Bound P₂ α ∧
        R.2.1 ≥ μ * R.1} := rfl

@[simp, grind =]
theorem mem_gaussianOuterSliceRaw_iff {P₁ P₂ b μ α β : ℝ} {R : ℝ × ℝ × ℝ} :
    R ∈ gaussianOuterSliceRaw P₁ P₂ b μ α β ↔
      0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
        R.1 ≤ gaussianOuterR0Bound P₁ P₂ b α β ∧
        R.1 + R.2.1 ≤ gaussianOuterSumBound P₁ P₂ b α β ∧
        R.2.2 ≤ gaussianOuterR2Bound P₂ α ∧
        R.2.1 ≥ μ * R.1 := Iff.rfl

/-- `gaussianOuterSliceRaw` is convex because it is defined by linear half-space inequalities. -/
theorem convex_gaussianOuterSliceRaw (P₁ P₂ b μ α β : ℝ) :
    Convex ℝ (gaussianOuterSliceRaw P₁ P₂ b μ α β) := by
  rintro ⟨r₀, r₁, r₂⟩ hr ⟨s₀, s₁, s₂⟩ hs u v hu hv huv
  simp only [mem_gaussianOuterSliceRaw_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr hs ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, by nlinarith⟩
  · calc u * r₀ + v * s₀
        ≤ u * gaussianOuterR0Bound P₁ P₂ b α β + v * gaussianOuterR0Bound P₁ P₂ b α β := by
          nlinarith
      _ = (u + v) * gaussianOuterR0Bound P₁ P₂ b α β := by ring
      _ = gaussianOuterR0Bound P₁ P₂ b α β := by rw [huv, one_mul]
  · calc (u * r₀ + v * s₀) + (u * r₁ + v * s₁)
        = u * (r₀ + r₁) + v * (s₀ + s₁) := by ring
      _ ≤ u * gaussianOuterSumBound P₁ P₂ b α β + v * gaussianOuterSumBound P₁ P₂ b α β := by
          nlinarith
      _ = (u + v) * gaussianOuterSumBound P₁ P₂ b α β := by ring
      _ = gaussianOuterSumBound P₁ P₂ b α β := by rw [huv, one_mul]
  · calc u * r₂ + v * s₂
        ≤ u * gaussianOuterR2Bound P₂ α + v * gaussianOuterR2Bound P₂ α := by nlinarith
      _ = (u + v) * gaussianOuterR2Bound P₂ α := by ring
      _ = gaussianOuterR2Bound P₂ α := by rw [huv, one_mul]

/-- **Definition 1** (`ISIT_ver.tex:239-250`): rate region $\mathcal{R}_{out}^{\alpha,\beta}$
defined as the convex hull of all rate triples $(R_0, R_1, R_2)$ satisfying Eq. (10). -/
def gaussianOuterSlice (P₁ P₂ b μ α β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ (gaussianOuterSliceRaw P₁ P₂ b μ α β)

theorem gaussianOuterSlice_def (P₁ P₂ b μ α β : ℝ) :
    gaussianOuterSlice P₁ P₂ b μ α β = convexHull ℝ (gaussianOuterSliceRaw P₁ P₂ b μ α β) := rfl

theorem gaussianOuterSlice_eq_raw (P₁ P₂ b μ α β : ℝ) :
    gaussianOuterSlice P₁ P₂ b μ α β = gaussianOuterSliceRaw P₁ P₂ b μ α β :=
  (convex_gaussianOuterSliceRaw P₁ P₂ b μ α β).convexHull_eq

@[simp, grind =]
theorem mem_gaussianOuterSlice_iff {P₁ P₂ b μ α β : ℝ} {R : ℝ × ℝ × ℝ} :
    R ∈ gaussianOuterSlice P₁ P₂ b μ α β ↔
      0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
        R.1 ≤ gaussianOuterR0Bound P₁ P₂ b α β ∧
        R.1 + R.2.1 ≤ gaussianOuterSumBound P₁ P₂ b α β ∧
        R.2.2 ≤ gaussianOuterR2Bound P₂ α ∧
        R.2.1 ≥ μ * R.1 := by
  rw [gaussianOuterSlice_eq_raw, mem_gaussianOuterSliceRaw_iff]

/-- **Definition 2** (`ISIT_ver.tex:252-257`): outer-bound rate region
$\mathcal{R}_{out} =
\overline{\bigcup_{0 \le \alpha, \beta \le 1} \mathcal{R}_{out}^{\alpha,\beta}}$. -/
def gaussianOuterRegion (P₁ P₂ b μ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ (⋃ α ∈ Set.Icc (0 : ℝ) 1, ⋃ β ∈ Set.Icc (0 : ℝ) 1,
    gaussianOuterSlice P₁ P₂ b μ α β)

theorem gaussianOuterRegion_def (P₁ P₂ b μ : ℝ) :
    gaussianOuterRegion P₁ P₂ b μ =
      convexHull ℝ (⋃ α ∈ Set.Icc (0 : ℝ) 1, ⋃ β ∈ Set.Icc (0 : ℝ) 1,
        gaussianOuterSlice P₁ P₂ b μ α β) := rfl

/-- Variant of $\mathcal{R}_{out}^{\alpha,\beta}$ using the literal display formula
$R_2 \le \log(\alpha P_2 + 1)$ from Definition 1 (`ISIT_ver.tex:245`). -/
def gaussianOuterSliceLiteral (P₁ P₂ b μ α β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
    R.1 ≤ gaussianOuterR0Bound P₁ P₂ b α β ∧
    R.1 + R.2.1 ≤ gaussianOuterSumBound P₁ P₂ b α β ∧
    R.2.2 ≤ gaussianOuterR2BoundLiteral P₂ α ∧
    R.2.1 ≥ μ * R.1}

theorem gaussianOuterSliceLiteral_def (P₁ P₂ b μ α β : ℝ) :
    gaussianOuterSliceLiteral P₁ P₂ b μ α β =
      {R | 0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
        R.1 ≤ gaussianOuterR0Bound P₁ P₂ b α β ∧
        R.1 + R.2.1 ≤ gaussianOuterSumBound P₁ P₂ b α β ∧
        R.2.2 ≤ gaussianOuterR2BoundLiteral P₂ α ∧
        R.2.1 ≥ μ * R.1} := rfl

/-- Variant of $\mathcal{R}_{out}$ using `gaussianOuterSliceLiteral`. -/
def gaussianOuterRegionLiteral (P₁ P₂ b μ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ (⋃ α ∈ Set.Icc (0 : ℝ) 1, ⋃ β ∈ Set.Icc (0 : ℝ) 1,
    gaussianOuterSliceLiteral P₁ P₂ b μ α β)

theorem gaussianOuterRegionLiteral_def (P₁ P₂ b μ : ℝ) :
    gaussianOuterRegionLiteral P₁ P₂ b μ =
      convexHull ℝ (⋃ α ∈ Set.Icc (0 : ℝ) 1, ⋃ β ∈ Set.Icc (0 : ℝ) 1,
        gaussianOuterSliceLiteral P₁ P₂ b μ α β) := rfl

/-- Legitimate receiver's first-stage decoding upper bound on $R_1$ in Definition 3
(`ISIT_ver.tex:358` and `\label{eqn : constraint 1 on R_1}`, `ISIT_ver.tex:404`). -/
def achievableR1LegitBound (P₁ P₂ b α β : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 + (1 - β) * P₁ /
    (1 + β * P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)))

theorem achievableR1LegitBound_def (P₁ P₂ b α β : ℝ) :
    achievableR1LegitBound P₁ P₂ b α β =
      2⁻¹ * Real.log (1 + (1 - β) * P₁ /
        (1 + β * P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂))) := rfl

/-- Cognitive receiver's first-stage decoding upper bound on $R_1$ in Definition 3
(`ISIT_ver.tex:359` and `\label{eqn : constraint 2 on R_1}`, `ISIT_ver.tex:417`). -/
def achievableR1CogBound (P₁ P₂ a α β : ℝ) : ℝ :=
  2⁻¹ * Real.log (1 + a ^ 2 * (1 - β) * P₁ /
    (1 + a ^ 2 * β * P₁ + P₂ + 2 * a * Real.sqrt (β * (1 - α) * P₁ * P₂)))

theorem achievableR1CogBound_def (P₁ P₂ a α β : ℝ) :
    achievableR1CogBound P₁ P₂ a α β =
      2⁻¹ * Real.log (1 + a ^ 2 * (1 - β) * P₁ /
        (1 + a ^ 2 * β * P₁ + P₂ + 2 * a * Real.sqrt (β * (1 - α) * P₁ * P₂))) := rfl

/-- Polytope of non-negative rate triples $(R_0, R_1, R_2)$ satisfying the four inequalities of
Definition 3 (`ISIT_ver.tex:356-362`) for fixed power-split parameters $(\alpha, \beta)$. -/
def gaussianInnerSliceRaw (P₁ P₂ a b α β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
    R.1 ≤ gaussianOuterR0Bound P₁ P₂ b α β ∧
    R.2.1 ≤ achievableR1LegitBound P₁ P₂ b α β ∧
    R.2.1 ≤ achievableR1CogBound P₁ P₂ a α β ∧
    R.2.2 ≤ gaussianOuterR2Bound P₂ α}

theorem gaussianInnerSliceRaw_def (P₁ P₂ a b α β : ℝ) :
    gaussianInnerSliceRaw P₁ P₂ a b α β =
      {R | 0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
        R.1 ≤ gaussianOuterR0Bound P₁ P₂ b α β ∧
        R.2.1 ≤ achievableR1LegitBound P₁ P₂ b α β ∧
        R.2.1 ≤ achievableR1CogBound P₁ P₂ a α β ∧
        R.2.2 ≤ gaussianOuterR2Bound P₂ α} := rfl

@[simp, grind =]
theorem mem_gaussianInnerSliceRaw_iff {P₁ P₂ a b α β : ℝ} {R : ℝ × ℝ × ℝ} :
    R ∈ gaussianInnerSliceRaw P₁ P₂ a b α β ↔
      0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
        R.1 ≤ gaussianOuterR0Bound P₁ P₂ b α β ∧
        R.2.1 ≤ achievableR1LegitBound P₁ P₂ b α β ∧
        R.2.1 ≤ achievableR1CogBound P₁ P₂ a α β ∧
        R.2.2 ≤ gaussianOuterR2Bound P₂ α := Iff.rfl

/-- `gaussianInnerSliceRaw` is a convex box in $\mathbb{R}^3$. -/
theorem convex_gaussianInnerSliceRaw (P₁ P₂ a b α β : ℝ) :
    Convex ℝ (gaussianInnerSliceRaw P₁ P₂ a b α β) := by
  rintro ⟨r₀, r₁, r₂⟩ hr ⟨s₀, s₁, s₂⟩ hs u v hu hv huv
  simp only [mem_gaussianInnerSliceRaw_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr hs ⊢
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
  · calc u * r₀ + v * s₀
        ≤ u * gaussianOuterR0Bound P₁ P₂ b α β + v * gaussianOuterR0Bound P₁ P₂ b α β := by
          nlinarith
      _ = (u + v) * gaussianOuterR0Bound P₁ P₂ b α β := by ring
      _ = gaussianOuterR0Bound P₁ P₂ b α β := by rw [huv, one_mul]
  · calc u * r₁ + v * s₁
        ≤ u * achievableR1LegitBound P₁ P₂ b α β + v * achievableR1LegitBound P₁ P₂ b α β := by
          nlinarith
      _ = (u + v) * achievableR1LegitBound P₁ P₂ b α β := by ring
      _ = achievableR1LegitBound P₁ P₂ b α β := by rw [huv, one_mul]
  · calc u * r₁ + v * s₁
        ≤ u * achievableR1CogBound P₁ P₂ a α β + v * achievableR1CogBound P₁ P₂ a α β := by
          nlinarith
      _ = (u + v) * achievableR1CogBound P₁ P₂ a α β := by ring
      _ = achievableR1CogBound P₁ P₂ a α β := by rw [huv, one_mul]
  · calc u * r₂ + v * s₂
        ≤ u * gaussianOuterR2Bound P₂ α + v * gaussianOuterR2Bound P₂ α := by nlinarith
      _ = (u + v) * gaussianOuterR2Bound P₂ α := by ring
      _ = gaussianOuterR2Bound P₂ α := by rw [huv, one_mul]

/-- **Definition 3** (`ISIT_ver.tex:353-364`): rate region $\mathcal{R}_i^{\alpha,\beta}$ defined
as the convex hull of all rate triples $(R_0, R_1, R_2)$ satisfying Eq. (25). -/
def gaussianInnerSlice (P₁ P₂ a b α β : ℝ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ (gaussianInnerSliceRaw P₁ P₂ a b α β)

theorem gaussianInnerSlice_def (P₁ P₂ a b α β : ℝ) :
    gaussianInnerSlice P₁ P₂ a b α β = convexHull ℝ (gaussianInnerSliceRaw P₁ P₂ a b α β) := rfl

theorem gaussianInnerSlice_eq_raw (P₁ P₂ a b α β : ℝ) :
    gaussianInnerSlice P₁ P₂ a b α β = gaussianInnerSliceRaw P₁ P₂ a b α β :=
  (convex_gaussianInnerSliceRaw P₁ P₂ a b α β).convexHull_eq

@[simp, grind =]
theorem mem_gaussianInnerSlice_iff {P₁ P₂ a b α β : ℝ} {R : ℝ × ℝ × ℝ} :
    R ∈ gaussianInnerSlice P₁ P₂ a b α β ↔
      0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧ 0 ≤ R.2.2 ∧
        R.1 ≤ gaussianOuterR0Bound P₁ P₂ b α β ∧
        R.2.1 ≤ achievableR1LegitBound P₁ P₂ b α β ∧
        R.2.1 ≤ achievableR1CogBound P₁ P₂ a α β ∧
        R.2.2 ≤ gaussianOuterR2Bound P₂ α := by
  rw [gaussianInnerSlice_eq_raw, mem_gaussianInnerSliceRaw_iff]

/-- **Definition 4** (`ISIT_ver.tex:366-371`): rate region
$\mathcal{R}_i = \overline{\bigcup_{0 \le \alpha, \beta \le 1} \mathcal{R}_i^{\alpha,\beta}}$. -/
def gaussianInnerBaseRegion (P₁ P₂ a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  convexHull ℝ (⋃ α ∈ Set.Icc (0 : ℝ) 1, ⋃ β ∈ Set.Icc (0 : ℝ) 1,
    gaussianInnerSlice P₁ P₂ a b α β)

theorem gaussianInnerBaseRegion_def (P₁ P₂ a b : ℝ) :
    gaussianInnerBaseRegion P₁ P₂ a b =
      convexHull ℝ (⋃ α ∈ Set.Icc (0 : ℝ) 1, ⋃ β ∈ Set.Icc (0 : ℝ) 1,
        gaussianInnerSlice P₁ P₂ a b α β) := rfl

/-- **Theorem 3 region** (`\label{eqn : achievable region}`, `ISIT_ver.tex:373-378`):
$\mathcal{R}_{in} = \{(R_0, R_1, R_2) \in \mathcal{R}_i : R_1 \ge \mu R_0\}$. -/
def gaussianAchievableRegion (P₁ P₂ a b μ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {R ∈ gaussianInnerBaseRegion P₁ P₂ a b | R.2.1 ≥ μ * R.1}

theorem gaussianAchievableRegion_def (P₁ P₂ a b μ : ℝ) :
    gaussianAchievableRegion P₁ P₂ a b μ =
      {R ∈ gaussianInnerBaseRegion P₁ P₂ a b | R.2.1 ≥ μ * R.1} := rfl

@[simp, grind =]
theorem mem_gaussianAchievableRegion_iff {P₁ P₂ a b μ : ℝ} {R : ℝ × ℝ × ℝ} :
    R ∈ gaussianAchievableRegion P₁ P₂ a b μ ↔
      R ∈ gaussianInnerBaseRegion P₁ P₂ a b ∧ R.2.1 ≥ μ * R.1 := Iff.rfl

/-- Weighted sum rate $\mu_0 R_0 + \mu_1 R_1 + \mu_2 R_2$ maximized by the legitimate and
cognitive users (Section II.A, `ISIT_ver.tex:79`; Section V, `ISIT_ver.tex:441-443`). -/
def weightedSumRate (μ₀ μ₁ μ₂ : ℝ) (R : ℝ × ℝ × ℝ) : ℝ :=
  μ₀ * R.1 + μ₁ * R.2.1 + μ₂ * R.2.2

theorem weightedSumRate_def (μ₀ μ₁ μ₂ : ℝ) (R : ℝ × ℝ × ℝ) :
    weightedSumRate μ₀ μ₁ μ₂ R = μ₀ * R.1 + μ₁ * R.2.1 + μ₂ * R.2.2 := rfl

@[simp, grind =]
theorem weightedSumRate_apply (μ₀ μ₁ μ₂ r₀ r₁ r₂ : ℝ) :
    weightedSumRate μ₀ μ₁ μ₂ (r₀, r₁, r₂) = μ₀ * r₀ + μ₁ * r₁ + μ₂ * r₂ := rfl

/-- The achievable region $\mathcal{R}_{in}$ is $(\mu_0, \mu_1, \mu_2)$-sum optimal with respect
to the outer bound $\mathcal{R}_{out}$ (Section V, Eq. (33), `ISIT_ver.tex:439-443`) if the
supremum of $\mu_0 R_0 + \mu_1 R_1 + \mu_2 R_2$ over $\mathcal{R}_{in}$ equals its supremum over
$\mathcal{R}_{out}$. -/
def IsSumOptimalRegion (P₁ P₂ a b μ μ₀ μ₁ μ₂ : ℝ) : Prop :=
  sSup (weightedSumRate μ₀ μ₁ μ₂ '' gaussianAchievableRegion P₁ P₂ a b μ) =
    sSup (weightedSumRate μ₀ μ₁ μ₂ '' gaussianOuterRegion P₁ P₂ b μ)

theorem isSumOptimalRegion_def (P₁ P₂ a b μ μ₀ μ₁ μ₂ : ℝ) :
    IsSumOptimalRegion P₁ P₂ a b μ μ₀ μ₁ μ₂ =
      (sSup (weightedSumRate μ₀ μ₁ μ₂ '' gaussianAchievableRegion P₁ P₂ a b μ) =
        sSup (weightedSumRate μ₀ μ₁ μ₂ '' gaussianOuterRegion P₁ P₂ b μ)) := rfl

@[simp, grind =]
theorem isSumOptimalRegion_iff {P₁ P₂ a b μ μ₀ μ₁ μ₂ : ℝ} :
    IsSumOptimalRegion P₁ P₂ a b μ μ₀ μ₁ μ₂ ↔
      sSup (weightedSumRate μ₀ μ₁ μ₂ '' gaussianAchievableRegion P₁ P₂ a b μ) =
        sSup (weightedSumRate μ₀ μ₁ μ₂ '' gaussianOuterRegion P₁ P₂ b μ) := Iff.rfl

end GaussianCognitiveChannel

end Papers.arxiv_0812_4985

end
