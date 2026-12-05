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

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_0812_4985.Defs

/-! # Achievable Region and Conditions of Optimality for the Gaussian Channel

Formalizes Section IV (superposition + Costa dirty-paper coding algebra: `superpositionTx₁_def`,
`superpositionTx₂_def`, `legitTxPowerSplit_add`, `cognitiveTxPowerSplit_add`,
`gaussianChannelY₁_superposition`, `gaussianChannelY₂_superposition`, structural and consistency
properties of $\mathcal{R}_{in}$ including `gaussianInnerSlice_inter_subset_achievableRegion` and
`gaussianAchievableRegion_subset_gaussianOuterRegion`, and Remark 1; the operational achievability
proof $\mathcal{R}_{in} \subseteq \mathcal{C}_{\mathrm{Gauss}}$ for Theorem 3 lives in
`GaussianAchievability.lean`) and Section V (Conditions of Optimality of Achievable Region:
Lemmas 5, 6, and 7) of G. Chung, S. Sridharan, S. Vishwanath, and C. S. Hwang,
*"On the Capacity of Partially Cognitive Radios"*, `arXiv:0812.4985v1`
(`ISIT_ver.tex`, lines 350–521).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0812_4985

/-! ### 1. Superposition + Costa Dirty-Paper Coding Scheme (Section IV, lines 380–425) -/

/-- Legitimate transmitter superposition $X_1 = X_{10} + X_{11}$ (`ISIT_ver.tex:384`). -/
def superpositionTx₁ (x₁₀ x₁₁ : ℝ) : ℝ := x₁₀ + x₁₁
theorem superpositionTx₁_def (x₁₀ x₁₁ : ℝ) : superpositionTx₁ x₁₀ x₁₁ = x₁₀ + x₁₁ := rfl
/-- Cognitive transmitter superposition $X_2 = X_{20} + X_{22}$ (`ISIT_ver.tex:393`). -/
def superpositionTx₂ (x₂₀ x₂₂ : ℝ) : ℝ := x₂₀ + x₂₂
theorem superpositionTx₂_def (x₂₀ x₂₂ : ℝ) : superpositionTx₂ x₂₀ x₂₂ = x₂₀ + x₂₂ := rfl
/-- Legitimate transmitter power allocation $\beta P_1 + (1 - \beta) P_1 = P_1$. -/
theorem legitTxPowerSplit_add (P₁ β : ℝ) : β * P₁ + (1 - β) * P₁ = P₁ := by ring
/-- Cognitive transmitter power allocation $(1 - \alpha) P_2 + \alpha P_2 = P_2$. -/
theorem cognitiveTxPowerSplit_add (P₂ α : ℝ) : (1 - α) * P₂ + α * P₂ = P₂ := by ring
/-- Cognitive transmitter scaling factor $\sqrt{(1-\alpha)P_2 / (\beta P_1)}$. -/
def cognitiveCommonScale (P₁ P₂ α β : ℝ) : ℝ := Real.sqrt ((1 - α) * P₂ / (β * P₁))
theorem cognitiveCommonScale_def (P₁ P₂ α β : ℝ) :
    cognitiveCommonScale P₁ P₂ α β = Real.sqrt ((1 - α) * P₂ / (β * P₁)) := rfl
/-- Cognitive transmitter common-message signal $X_{20}$ (`ISIT_ver.tex:389`). -/
def cognitiveCommonSignal (P₁ P₂ α β x₁₀ : ℝ) : ℝ := cognitiveCommonScale P₁ P₂ α β * x₁₀
theorem cognitiveCommonSignal_def (P₁ P₂ α β x₁₀ : ℝ) :
    cognitiveCommonSignal P₁ P₂ α β x₁₀ = cognitiveCommonScale P₁ P₂ α β * x₁₀ := rfl
/-- Non-causally known interference state $S = a X_{10} + X_{20}$ (`ISIT_ver.tex:391`). -/
def dirtyPaperInterference (a x₁₀ x₂₀ : ℝ) : ℝ := a * x₁₀ + x₂₀
theorem dirtyPaperInterference_def (a x₁₀ x₂₀ : ℝ) :
    dirtyPaperInterference a x₁₀ x₂₀ = a * x₁₀ + x₂₀ := rfl
/-- Scaling $X_{10}$ (variance $\beta P_1 > 0$) yields variance $(1 - \alpha) P_2$ for $X_{20}$. -/
theorem cognitiveCommonScale_sq_mul {P₁ P₂ α β : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (hα : α ≤ 1)
    (hβ : 0 < β) : (cognitiveCommonScale P₁ P₂ α β) ^ 2 * (β * P₁) = (1 - α) * P₂ := by
  rw [cognitiveCommonScale_def]; have hβP₁ : 0 < β * P₁ := mul_pos hβ hP₁
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg (sub_nonneg.mpr hα) hP₂) hβP₁.le),
    div_mul_cancel₀ _ hβP₁.ne']
/-- Cross-correlation $\mathbb{E}[X_{10} X_{20}] = \sqrt{\beta(1-\alpha)P_1 P_2}$. -/
theorem cognitiveCommonCrossCorr_eq {P₁ P₂ α β : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) (hα : α ≤ 1)
    (hβ : 0 < β) :
    cognitiveCommonScale P₁ P₂ α β * (β * P₁) = Real.sqrt (β * (1 - α) * P₁ * P₂) := by
  have hβP₁ : 0 < β * P₁ := mul_pos hβ hP₁
  rw [← Real.sqrt_sq (mul_nonneg (by rw [cognitiveCommonScale_def]; positivity) hβP₁.le), mul_pow,
    sq (β * P₁), ← mul_assoc, cognitiveCommonScale_sq_mul hP₁ hP₂ hα hβ]; ring_nf
/-- Legitimate receiver output decomposition $Y_1 = X_{10} + X_{11} + b X_{20} + b X_{22} + Z_1$. -/
theorem gaussianChannelY₁_superposition (b x₁₀ x₁₁ x₂₀ x₂₂ z₁ : ℝ) :
    gaussianChannelY₁ b (superpositionTx₁ x₁₀ x₁₁) (superpositionTx₂ x₂₀ x₂₂) z₁ =
      x₁₀ + x₁₁ + b * x₂₀ + b * x₂₂ + z₁ := by
  rw [gaussianChannelY₁_def, superpositionTx₁_def, superpositionTx₂_def]; ring
/-- Cognitive receiver output decomposition $Y_2 = a X_{10} + a X_{11} + X_{20} + X_{22} + Z_2$. -/
theorem gaussianChannelY₂_superposition (a x₁₀ x₁₁ x₂₀ x₂₂ z₂ : ℝ) :
    gaussianChannelY₂ a (superpositionTx₁ x₁₀ x₁₁) (superpositionTx₂ x₂₀ x₂₂) z₂ =
      a * x₁₀ + a * x₁₁ + x₂₀ + x₂₂ + z₂ := by
  rw [gaussianChannelY₂_def, superpositionTx₁_def, superpositionTx₂_def]; ring
/-- Stage 1 effective noise-plus-interference variance at Receiver 1 (`ISIT_ver.tex:404`). -/
def legitStage1NoiseVar (P₁ P₂ b α β : ℝ) : ℝ :=
  1 + β * P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)
theorem legitStage1NoiseVar_def (P₁ P₂ b α β : ℝ) : legitStage1NoiseVar P₁ P₂ b α β =
    1 + β * P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂) := rfl
/-- Stage 1 SINR at Receiver 1 for decoding $W_1$ (`ISIT_ver.tex:404`). -/
def legitStage1SINR (P₁ P₂ b α β : ℝ) : ℝ := (1 - β) * P₁ / legitStage1NoiseVar P₁ P₂ b α β
theorem legitStage1SINR_def (P₁ P₂ b α β : ℝ) :
    legitStage1SINR P₁ P₂ b α β = (1 - β) * P₁ / legitStage1NoiseVar P₁ P₂ b α β := rfl
/-- Stage 1 rate bound $\frac{1}{2}\log(1 + \mathrm{SINR}_{1,1})$ (Eq. (28), `ISIT_ver.tex:404`). -/
theorem half_log_one_add_legitStage1SINR (P₁ P₂ b α β : ℝ) :
    2⁻¹ * Real.log (1 + legitStage1SINR P₁ P₂ b α β) = achievableR1LegitBound P₁ P₂ b α β := by
  rw [achievableR1LegitBound_def, legitStage1SINR_def, legitStage1NoiseVar_def]
/-- Coherent common-message signal variance of $X_{10} + b X_{20}$ at Receiver 1. -/
def legitStage2SignalVar (P₁ P₂ b α β : ℝ) : ℝ :=
  β * P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)
theorem legitStage2SignalVar_def (P₁ P₂ b α β : ℝ) : legitStage2SignalVar P₁ P₂ b α β =
    β * P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂) := rfl
/-- Residual noise variance $1 + b^2 \alpha P_2$ of $b X_{22} + Z_1$ at Receiver 1 in Stage 2. -/
def legitStage2NoiseVar (P₂ b α : ℝ) : ℝ := 1 + b ^ 2 * α * P₂
theorem legitStage2NoiseVar_def (P₂ b α : ℝ) :
    legitStage2NoiseVar P₂ b α = 1 + b ^ 2 * α * P₂ := rfl
/-- Stage 1 noise variance equals Stage 2 residual noise variance plus Stage 2 signal variance. -/
theorem legitStage2NoiseVar_add_signalVar (P₁ P₂ b α β : ℝ) :
    legitStage2NoiseVar P₂ b α + legitStage2SignalVar P₁ P₂ b α β =
      legitStage1NoiseVar P₁ P₂ b α β := by
  rw [legitStage2NoiseVar_def, legitStage2SignalVar_def, legitStage1NoiseVar_def]; ring
/-- Stage 2 SINR at Receiver 1 for decoding $W_0$ after canceling $X_{11}$ (`ISIT_ver.tex:408`). -/
def legitStage2SINR (P₁ P₂ b α β : ℝ) : ℝ :=
  legitStage2SignalVar P₁ P₂ b α β / legitStage2NoiseVar P₂ b α
theorem legitStage2SINR_def (P₁ P₂ b α β : ℝ) : legitStage2SINR P₁ P₂ b α β =
    legitStage2SignalVar P₁ P₂ b α β / legitStage2NoiseVar P₂ b α := rfl
/-- Stage 2 rate bound $\frac{1}{2}\log(1 + \mathrm{SINR}_{1,0})$ (Eq. (29), `ISIT_ver.tex:408`). -/
theorem half_log_one_add_legitStage2SINR (P₁ P₂ b α β : ℝ) :
    2⁻¹ * Real.log (1 + legitStage2SINR P₁ P₂ b α β) = gaussianOuterR0Bound P₁ P₂ b α β := by
  rw [gaussianOuterR0Bound_def, legitStage2SINR_def, legitStage2SignalVar_def,
    legitStage2NoiseVar_def]
/-- Telescopic chain-rule identity at Receiver 1 (`ISIT_ver.tex:404-408`). -/
theorem gaussianOuterR0Bound_add_achievableR1LegitBound {P₁ P₂ b α β : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) :
    gaussianOuterR0Bound P₁ P₂ b α β + achievableR1LegitBound P₁ P₂ b α β =
      gaussianOuterSumBound P₁ P₂ b α β := by
  rw [gaussianOuterR0Bound_def, achievableR1LegitBound_def, gaussianOuterSumBound_def]
  set s := Real.sqrt (β * (1 - α) * P₁ * P₂); have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hN0 : 0 < 1 + b ^ 2 * α * P₂ := (by positivity)
  have hN1 : 0 < 1 + β * P₁ + b ^ 2 * P₂ + 2 * b * s := (by positivity)
  have hNs : 0 < 1 + P₁ + b ^ 2 * P₂ + 2 * b * s := (by positivity)
  rw [one_add_div hN0.ne', one_add_div hN1.ne', one_add_div hN0.ne',
    show 1 + b ^ 2 * α * P₂ + (β * P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * s) =
      1 + β * P₁ + b ^ 2 * P₂ + 2 * b * s by ring,
    show 1 + β * P₁ + b ^ 2 * P₂ + 2 * b * s + (1 - β) * P₁ =
      1 + P₁ + b ^ 2 * P₂ + 2 * b * s by ring,
    show 1 + b ^ 2 * α * P₂ + (P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * s) =
      1 + P₁ + b ^ 2 * P₂ + 2 * b * s by ring,
    ← mul_add, ← Real.log_mul (div_pos hN1 hN0).ne' (div_pos hNs hN1).ne']
  congr 2; rw [mul_comm, div_mul_div_cancel₀ hN1.ne']
/-- Stage 1 effective noise-plus-interference variance at Receiver 2 (`ISIT_ver.tex:417`). -/
def cogStage1NoiseVar (P₁ P₂ a α β : ℝ) : ℝ :=
  1 + a ^ 2 * β * P₁ + P₂ + 2 * a * Real.sqrt (β * (1 - α) * P₁ * P₂)
theorem cogStage1NoiseVar_def (P₁ P₂ a α β : ℝ) : cogStage1NoiseVar P₁ P₂ a α β =
    1 + a ^ 2 * β * P₁ + P₂ + 2 * a * Real.sqrt (β * (1 - α) * P₁ * P₂) := rfl
/-- Stage 1 SINR at Receiver 2 for decoding $W_1$ (`ISIT_ver.tex:417`). -/
def cogStage1SINR (P₁ P₂ a α β : ℝ) : ℝ := a ^ 2 * (1 - β) * P₁ / cogStage1NoiseVar P₁ P₂ a α β
theorem cogStage1SINR_def (P₁ P₂ a α β : ℝ) :
    cogStage1SINR P₁ P₂ a α β = a ^ 2 * (1 - β) * P₁ / cogStage1NoiseVar P₁ P₂ a α β := rfl
/-- Stage 1 rate bound $\frac{1}{2}\log(1 + \mathrm{SINR}_{2,1})$ (Eq. (30), `ISIT_ver.tex:417`). -/
theorem half_log_one_add_cogStage1SINR (P₁ P₂ a α β : ℝ) :
    2⁻¹ * Real.log (1 + cogStage1SINR P₁ P₂ a α β) = achievableR1CogBound P₁ P₂ a α β := by
  rw [achievableR1CogBound_def, cogStage1SINR_def, cogStage1NoiseVar_def]

/-! ### 2. Structural Properties of $\mathcal{R}_{in}$ and Remark 1 (Section IV, lines 373–432) -/

/-- Every slice $\mathcal{R}_i^{\alpha,\beta}$ ($\alpha,\beta \in [0,1]$) is in $\mathcal{R}_i$. -/
theorem gaussianInnerSlice_subset_innerBaseRegion {P₁ P₂ a b α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    gaussianInnerSlice P₁ P₂ a b α β ⊆ gaussianInnerBaseRegion P₁ P₂ a b := by
  rw [gaussianInnerBaseRegion_def]
  exact fun _ hr ↦ subset_convexHull ℝ _ (Set.mem_biUnion hα (Set.mem_biUnion hβ hr))
/-- Every slice $\mathcal{R}_{out}^{\alpha,\beta}$ is in $\mathcal{R}_{out}$. -/
theorem gaussianOuterSlice_subset_outerRegion {P₁ P₂ b μ α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    gaussianOuterSlice P₁ P₂ b μ α β ⊆ gaussianOuterRegion P₁ P₂ b μ := by
  rw [gaussianOuterRegion_def]
  exact fun _ hr ↦ subset_convexHull ℝ _ (Set.mem_biUnion hα (Set.mem_biUnion hβ hr))
/-- Structural slice inclusion for $\mathcal{R}_{in}$ (`ISIT_ver.tex:373-378`); the operational
achievability proof $\mathcal{R}_{in} \subseteq \mathcal{C}_{\mathrm{Gauss}}$ (Theorem 3) lives in
`GaussianAchievability.lean`. -/
theorem gaussianInnerSlice_inter_subset_achievableRegion {P₁ P₂ a b μ α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    gaussianInnerSlice P₁ P₂ a b α β ∩ {R | R.2.1 ≥ μ * R.1} ⊆
      gaussianAchievableRegion P₁ P₂ a b μ :=
  fun _ ⟨hR, hμ⟩ ↦ ⟨gaussianInnerSlice_subset_innerBaseRegion hα hβ hR, hμ⟩
/-- Structural slice consistency: $\mathcal{R}_i^{\alpha,\beta} \cap \{R_1 \ge \mu R_0\}
\subseteq \mathcal{R}_{out}^{\alpha,\beta}$. -/
theorem gaussianInnerSlice_inter_subset_outerSlice {P₁ P₂ a b μ α β : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    gaussianInnerSlice P₁ P₂ a b α β ∩ {R | R.2.1 ≥ μ * R.1} ⊆
      gaussianOuterSlice P₁ P₂ b μ α β := by
  rintro R ⟨hR, hμ⟩; rw [mem_gaussianInnerSlice_iff] at hR; rw [mem_gaussianOuterSlice_iff]
  rcases hR with ⟨h0, h1, h2, hR0, hR1L, _, hR2⟩
  exact ⟨h0, h1, h2, hR0, (add_le_add hR0 hR1L).trans_eq
    (gaussianOuterR0Bound_add_achievableR1LegitBound hP₁ hP₂ hb hα.1 hβ.1), hR2, hμ⟩
/-- The achievable region $\mathcal{R}_{in}$ is convex. -/
theorem convex_gaussianAchievableRegion (P₁ P₂ a b μ : ℝ) :
    Convex ℝ (gaussianAchievableRegion P₁ P₂ a b μ) := by
  rw [gaussianAchievableRegion_def, gaussianInnerBaseRegion_def]
  rintro ⟨r₀, r₁, r₂⟩ ⟨hr, hμr⟩ ⟨s₀, s₁, s₂⟩ ⟨hs, hμs⟩ u v hu hv huv
  refine ⟨(convex_convexHull ℝ _) hr hs hu hv huv, ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hμr hμs ⊢; nlinarith
/-- **Remark 1** (`ISIT_ver.tex:427-432`, Eq. (32)): Eq. (28) is at most Eq. (30) iff Eq. (32). -/
theorem remark1_legit_more_binding_iff {P₁ P₂ a b α β : ℝ} (hP₁ : 0 ≤ P₁) (hβ : β ≤ 1)
    (hL : 0 < 1 + β * P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂))
    (hC : 0 < 1 + a ^ 2 * β * P₁ + P₂ + 2 * a * Real.sqrt (β * (1 - α) * P₁ * P₂)) :
    achievableR1LegitBound P₁ P₂ b α β ≤ achievableR1CogBound P₁ P₂ a α β ↔
      (1 - β) * P₁ / (1 + β * P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) ≤
      a ^ 2 * (1 - β) * P₁ /
        (1 + a ^ 2 * β * P₁ + P₂ + 2 * a * Real.sqrt (β * (1 - α) * P₁ * P₂)) := by
  rw [achievableR1LegitBound_def, achievableR1CogBound_def]; have : 0 ≤ 1 - β := sub_nonneg.mpr hβ
  have h1 : 0 < 1 + (1 - β) * P₁ /
      (1 + β * P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) := by positivity
  have h2 : 0 < 1 + a ^ 2 * (1 - β) * P₁ /
      (1 + a ^ 2 * β * P₁ + P₂ + 2 * a * Real.sqrt (β * (1 - α) * P₁ * P₂)) := by positivity
  exact ⟨fun h ↦ by linarith [(Real.log_le_log_iff h1 h2).mp (by linarith)],
    fun h ↦ by linarith [(Real.log_le_log_iff h1 h2).mpr (by linarith)]⟩

/-! ### 3. Section V: Lemma 5 and Outer-Bound Monotonicity in $\beta$ (lines 434–461) -/

/-- `gaussianOuterR0Bound` is monotonically nondecreasing in $\beta \ge 0$ ($\alpha \in [0, 1]$). -/
theorem gaussianOuterR0Bound_mono_beta {P₁ P₂ b α β₁ β₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) :
    gaussianOuterR0Bound P₁ P₂ b α β₁ ≤ gaussianOuterR0Bound P₁ P₂ b α β₂ := by
  rw [gaussianOuterR0Bound_def, gaussianOuterR0Bound_def]
  have : 0 ≤ 1 - α := sub_nonneg.mpr hα.2; have : 0 ≤ α := hα.1; gcongr
/-- `gaussianOuterSumBound` is monotonically nondecreasing in $\beta$ for $\alpha \in [0, 1]$. -/
theorem gaussianOuterSumBound_mono_beta {P₁ P₂ b α β₁ β₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β₁ ≤ β₂) :
    gaussianOuterSumBound P₁ P₂ b α β₁ ≤ gaussianOuterSumBound P₁ P₂ b α β₂ := by
  rw [gaussianOuterSumBound_def, gaussianOuterSumBound_def]
  have : 0 ≤ 1 - α := sub_nonneg.mpr hα.2; have : 0 ≤ α := hα.1; gcongr
/-- At $\beta = 1$, `gaussianOuterR0Bound` equals `gaussianOuterSumBound`. -/
theorem gaussianOuterR0Bound_beta_one_eq_sumBound (P₁ P₂ b α : ℝ) :
    gaussianOuterR0Bound P₁ P₂ b α 1 = gaussianOuterSumBound P₁ P₂ b α 1 := by
  rw [gaussianOuterR0Bound_def, gaussianOuterSumBound_def, one_mul]
/-- **Lemma 5 (Slice inclusion)** (`ISIT_ver.tex:459-461`): $\mathcal{R}_{out}^{\alpha,\beta}
\subseteq \mathcal{R}_{out}^{\alpha,1}$. -/
theorem lemma5_outerSlice_subset_beta_one {P₁ P₂ b μ α β : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    gaussianOuterSlice P₁ P₂ b μ α β ⊆ gaussianOuterSlice P₁ P₂ b μ α 1 := by
  intro R hR; rw [mem_gaussianOuterSlice_iff] at hR ⊢
  rcases hR with ⟨h0, h1, h2, hR0, hRs, hR2, hμ⟩
  exact ⟨h0, h1, h2, hR0.trans (gaussianOuterR0Bound_mono_beta hP₁ hP₂ hb hα hβ.1 hβ.2),
    hRs.trans (gaussianOuterSumBound_mono_beta hP₁ hP₂ hb hα hβ.2), hR2, hμ⟩
private theorem half_log_one_add_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (2⁻¹ : ℝ) * Real.log (1 + x) :=
  mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
private theorem continuousOn_half_log_one_add_div {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (hf0 : ∀ β ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f β) (hg0 : ∀ β ∈ Set.Icc (0 : ℝ) 1, 0 < g β) :
    ContinuousOn (fun β ↦ (2⁻¹ : ℝ) * Real.log (1 + f β / g β)) (Set.Icc 0 1) :=
  continuousOn_const.mul (ContinuousOn.log
    (continuousOn_const.add (hf.div hg fun β hβ ↦ (hg0 β hβ).ne'))
    fun β hβ ↦ by have := div_nonneg (hf0 β hβ) (hg0 β hβ).le; linarith)
/-- Nonnegativity of `gaussianOuterR0Bound`. -/
theorem gaussianOuterR0Bound_nonneg {P₁ P₂ b α β : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 ≤ β) : 0 ≤ gaussianOuterR0Bound P₁ P₂ b α β := by
  rw [gaussianOuterR0Bound_def]; have := sub_nonneg.mpr hα.2; have := hα.1
  exact half_log_one_add_nonneg (by positivity)
/-- Nonnegativity of `gaussianOuterSumBound`. -/
theorem gaussianOuterSumBound_nonneg {P₁ P₂ b α β : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ gaussianOuterSumBound P₁ P₂ b α β := by
  rw [gaussianOuterSumBound_def]; have := sub_nonneg.mpr hα.2; have := hα.1
  exact half_log_one_add_nonneg (by positivity)
/-- Nonnegativity of `gaussianOuterR2Bound` for $P_2, \alpha \ge 0$. -/
theorem gaussianOuterR2Bound_nonneg {P₂ α : ℝ} (hP₂ : 0 ≤ P₂) (hα : 0 ≤ α) :
    0 ≤ gaussianOuterR2Bound P₂ α := by
  rw [gaussianOuterR2Bound_def]; exact half_log_one_add_nonneg (by positivity)
/-- Nonnegativity of `achievableR1LegitBound` for $P_1, P_2, b \ge 0$, $\beta \in [0, 1]$. -/
theorem achievableR1LegitBound_nonneg {P₁ P₂ b α β : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : 0 ≤ achievableR1LegitBound P₁ P₂ b α β := by
  rw [achievableR1LegitBound_def]; have := sub_nonneg.mpr hβ1
  exact half_log_one_add_nonneg (by positivity)
/-- Nonnegativity of `achievableR1CogBound` for $P_1, P_2, a \ge 0$, $\beta \in [0, 1]$. -/
theorem achievableR1CogBound_nonneg {P₁ P₂ a α β : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : 0 ≤ achievableR1CogBound P₁ P₂ a α β := by
  rw [achievableR1CogBound_def]; have := sub_nonneg.mpr hβ1
  exact half_log_one_add_nonneg (by positivity)
/-- The origin $(0, 0, 0)$ belongs to $\mathcal{R}_{out}^{\alpha,\beta}$. -/
theorem zero_mem_gaussianOuterSlice {P₁ P₂ b μ α β : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 ≤ β) : (0, 0, 0) ∈ gaussianOuterSlice P₁ P₂ b μ α β := by
  rw [mem_gaussianOuterSlice_iff]
  exact ⟨le_rfl, le_rfl, le_rfl, gaussianOuterR0Bound_nonneg hP₁ hP₂ hb hα hβ,
    by simpa using gaussianOuterSumBound_nonneg hP₁ hP₂ hb hα,
    gaussianOuterR2Bound_nonneg hP₂ hα.1, by simp⟩
/-- The origin $(0, 0, 0)$ belongs to $\mathcal{R}_{in}$. -/
theorem zero_mem_gaussianAchievableRegion {P₁ P₂ a b μ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (0, 0, 0) ∈ gaussianAchievableRegion P₁ P₂ a b μ := by
  refine ⟨gaussianInnerSlice_subset_innerBaseRegion (α := 0) (β := 0) ⟨le_rfl, zero_le_one⟩
    ⟨le_rfl, zero_le_one⟩ ?_, by simp⟩
  rw [mem_gaussianInnerSlice_iff]
  exact ⟨le_rfl, le_rfl, le_rfl,
    gaussianOuterR0Bound_nonneg hP₁ hP₂ hb ⟨le_rfl, zero_le_one⟩ le_rfl,
    achievableR1LegitBound_nonneg hP₁ hP₂ hb le_rfl zero_le_one,
    achievableR1CogBound_nonneg hP₁ hP₂ ha le_rfl zero_le_one,
    gaussianOuterR2Bound_nonneg hP₂ le_rfl⟩
/-- Structural consistency of $\mathcal{R}_{in}$ with the outer bound:
$\mathcal{R}_{in} \subseteq \mathcal{R}_{out}$ (operational achievability
$\mathcal{R}_{in} \subseteq \mathcal{C}_{\mathrm{Gauss}}$ for Theorem 3 lives in
`GaussianAchievability.lean`). -/
theorem gaussianAchievableRegion_subset_gaussianOuterRegion {P₁ P₂ a b μ : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b) :
    gaussianAchievableRegion P₁ P₂ a b μ ⊆ gaussianOuterRegion P₁ P₂ b μ := by
  have hRay {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) (hμuv : v ≥ μ * u) :
      ∀ R ∈ gaussianInnerBaseRegion P₁ P₂ a b, 0 ≤ R.1 ∧ 0 ≤ R.2.1 ∧
        (u * (R.1 + R.2.1), v * (R.1 + R.2.1), R.2.2) ∈ gaussianOuterRegion P₁ P₂ b μ := by
    let S : Set (ℝ × ℝ × ℝ) := {r | 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧
      (u * (r.1 + r.2.1), v * (r.1 + r.2.1), r.2.2) ∈ gaussianOuterRegion P₁ P₂ b μ}
    have hS_conv : Convex ℝ S := by
      rintro ⟨r₀, r₁, r₂⟩ ⟨hr0, hr1, hr⟩ ⟨s₀, s₁, s₂⟩ ⟨hs0, hs1, hs⟩ c d hc hd hcd
      dsimp only at hr0 hr1 hr hs0 hs1 hs
      simp only [S, Set.mem_ofPred, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      refine ⟨by positivity, by positivity, ?_⟩
      have hlin : (u * (c * r₀ + d * s₀ + (c * r₁ + d * s₁)),
          v * (c * r₀ + d * s₀ + (c * r₁ + d * s₁)), c * r₂ + d * s₂) =
          c • (u * (r₀ + r₁), v * (r₀ + r₁), r₂) +
            d • (u * (s₀ + s₁), v * (s₀ + s₁), s₂) := by ext <;> simp [smul_eq_mul] <;> ring
      rw [gaussianOuterRegion_def] at hr hs; rw [hlin, gaussianOuterRegion_def]
      exact (convex_convexHull ℝ _) hr hs hc hd hcd
    rw [gaussianInnerBaseRegion_def]; refine convexHull_min ?_ hS_conv
    rintro r hr; rcases Set.mem_iUnion₂.mp hr with ⟨α, hα, hrα⟩
    rcases Set.mem_iUnion₂.mp hrα with ⟨β, hβ, hrβ⟩; rw [mem_gaussianInnerSlice_iff] at hrβ
    rcases hrβ with ⟨h0, h1, h2, hR0, hR1L, _, hR2⟩
    have hsum := ((add_le_add hR0 hR1L).trans_eq
      (gaussianOuterR0Bound_add_achievableR1LegitBound hP₁ hP₂ hb hα.1 hβ.1)).trans
      (gaussianOuterSumBound_mono_beta hP₁ hP₂ hb hα hβ.2)
    refine ⟨h0, h1, gaussianOuterSlice_subset_outerRegion hα ⟨zero_le_one, le_rfl⟩ ?_⟩
    rw [mem_gaussianOuterSlice_iff]; have hr01 : 0 ≤ r.1 + r.2.1 := add_nonneg h0 h1
    refine ⟨mul_nonneg hu hr01, mul_nonneg hv hr01, h2, ?_, by nlinarith, hR2, by nlinarith⟩
    rw [gaussianOuterR0Bound_beta_one_eq_sumBound]; nlinarith
  rintro ⟨r₀, r₁, r₂⟩ ⟨hR, hμ⟩
  rcases hRay le_rfl zero_le_one (zero_add (1 : ℝ)) (by simp) (r₀, r₁, r₂) hR with ⟨hr₀, hr₁, h01⟩
  by_cases hpos : r₀ + r₁ = 0
  · have hr₀0 : r₀ = 0 := (by linarith); have hr₁0 : r₁ = 0 := (by linarith)
    simpa [hr₀0, hr₁0] using h01
  · have hs : 0 < r₀ + r₁ := lt_of_le_of_ne (add_nonneg hr₀ hr₁) (Ne.symm hpos)
    have huv : r₀ / (r₀ + r₁) + r₁ / (r₀ + r₁) = 1 := (by rw [← add_div, div_self hs.ne'])
    have hμuv : r₁ / (r₀ + r₁) ≥ μ * (r₀ / (r₀ + r₁)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hμ hs.le
    have hmem := (hRay (div_nonneg hr₀ hs.le) (div_nonneg hr₁ hs.le) huv hμuv (r₀, r₁, r₂) hR).2.2
    have hEq : (r₀ / (r₀ + r₁) * (r₀ + r₁), r₁ / (r₀ + r₁) * (r₀ + r₁), r₂) = (r₀, r₁, r₂) := by
      ext <;> simp [div_mul_cancel₀ _ hs.ne']
    rwa [hEq] at hmem
/-- `weightedSumRate` is bounded above on every slice $\mathcal{R}_{out}^{\alpha,\beta}$. -/
theorem bddAbove_weightedSumRate_outerSlice (P₁ P₂ b μ μ₀ μ₁ μ₂ α β : ℝ) :
    BddAbove (weightedSumRate μ₀ μ₁ μ₂ '' gaussianOuterSlice P₁ P₂ b μ α β) := by
  have hmul {m x B : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B) : m * x ≤ |m| * |B| := (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg hx0]
      exact mul_le_mul_of_nonneg_left (hxB.trans (le_abs_self _)) (abs_nonneg _))
  refine ⟨|μ₀| * |gaussianOuterR0Bound P₁ P₂ b α β| +
    |μ₁| * |gaussianOuterSumBound P₁ P₂ b α β| + |μ₂| * |gaussianOuterR2Bound P₂ α|, ?_⟩
  rintro _ ⟨R, hR, rfl⟩; rw [mem_gaussianOuterSlice_iff] at hR
  rcases hR with ⟨h0, h1, h2, hR0, hRs, hR2, _⟩; rw [weightedSumRate_def]
  have h1' : R.2.1 ≤ gaussianOuterSumBound P₁ P₂ b α β := (by linarith)
  linarith [hmul (m := μ₀) h0 hR0, hmul (m := μ₁) h1 h1', hmul (m := μ₂) h2 hR2]
/-- **Lemma 5** (`ISIT_ver.tex:459-461`): $\beta^o = 1$ maximizes `weightedSumRate` over
$\mathcal{R}_{out}^{\alpha,\beta}$ and characterizes $\mathcal{R}_{out}$. -/
theorem lemma5_beta_one_maximizes_outerSlice {P₁ P₂ b μ μ₀ μ₁ μ₂ α β : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    sSup (weightedSumRate μ₀ μ₁ μ₂ '' gaussianOuterSlice P₁ P₂ b μ α β) ≤
      sSup (weightedSumRate μ₀ μ₁ μ₂ '' gaussianOuterSlice P₁ P₂ b μ α 1) ∧
    gaussianOuterRegion P₁ P₂ b μ =
      convexHull ℝ (⋃ α' ∈ Set.Icc (0 : ℝ) 1, gaussianOuterSlice P₁ P₂ b μ α' 1) := by
  refine ⟨csSup_le_csSup (bddAbove_weightedSumRate_outerSlice P₁ P₂ b μ μ₀ μ₁ μ₂ α 1)
    ⟨_, ⟨(0, 0, 0), zero_mem_gaussianOuterSlice hP₁ hP₂ hb hα hβ.1, rfl⟩⟩
    (Set.image_mono (lemma5_outerSlice_subset_beta_one hP₁ hP₂ hb hα hβ)), ?_⟩
  rw [gaussianOuterRegion_def]; congr 1; ext R; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨α', hα', β', hβ', hR⟩ ↦
      ⟨α', hα', lemma5_outerSlice_subset_beta_one hP₁ hP₂ hb hα' hβ' hR⟩,
    fun ⟨α', hα', hR⟩ ↦ ⟨α', hα', 1, ⟨zero_le_one, le_rfl⟩, hR⟩⟩

/-! ### 4. Section V: Case $\mu_0 \ge \mu_1$ and Lemma 6 (lines 463–506) -/

private theorem convex_halfspace_le (c₀ c₁ c₂ B : ℝ) :
    Convex ℝ {r : ℝ × ℝ × ℝ | c₀ * r.1 + c₁ * r.2.1 + c₂ * r.2.2 ≤ B} := by
  rintro ⟨r₀, r₁, r₂⟩ hr ⟨s₀, s₁, s₂⟩ hs u v hu hv huv
  simp only [Set.mem_ofPred, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr hs ⊢
  have h1 := mul_le_mul_of_nonneg_left hr hu; have h2 := mul_le_mul_of_nonneg_left hs hv
  have h3 : u * B + v * B = B := (by rw [← add_mul, huv, one_mul]); linarith
private theorem linear_le_on_innerBaseRegion {P₁ P₂ a b c₀ c₁ c₂ B : ℝ}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∀ r ∈ gaussianInnerSlice P₁ P₂ a b α β, c₀ * r.1 + c₁ * r.2.1 + c₂ * r.2.2 ≤ B) :
    ∀ R ∈ gaussianInnerBaseRegion P₁ P₂ a b, c₀ * R.1 + c₁ * R.2.1 + c₂ * R.2.2 ≤ B := by
  intro R hR; rw [gaussianInnerBaseRegion_def] at hR
  refine convexHull_min (fun r hr ↦ ?_) (convex_halfspace_le c₀ c₁ c₂ B) hR
  rcases Set.mem_iUnion₂.mp hr with ⟨α, hα, hrα⟩; rcases Set.mem_iUnion₂.mp hrα with ⟨β, hβ, hrβ⟩
  exact h α hα β hβ r hrβ
private theorem csSup_achievableRegion_le {P₁ P₂ a b μ μ₀ μ₁ μ₂ B : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ R ∈ gaussianAchievableRegion P₁ P₂ a b μ, weightedSumRate μ₀ μ₁ μ₂ R ≤ B) :
    sSup (weightedSumRate μ₀ μ₁ μ₂ '' gaussianAchievableRegion P₁ P₂ a b μ) ≤ B :=
  csSup_le ⟨_, ⟨(0, 0, 0), zero_mem_gaussianAchievableRegion hP₁ hP₂ ha hb, rfl⟩⟩
    (by rintro _ ⟨R, hR, rfl⟩; exact h R hR)
private theorem weightedSumRate_le_on_outerRegion {P₁ P₂ b μ μ₀ μ₁ μ₂ B : ℝ}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∀ r ∈ gaussianOuterSlice P₁ P₂ b μ α β, weightedSumRate μ₀ μ₁ μ₂ r ≤ B) :
    ∀ R ∈ gaussianOuterRegion P₁ P₂ b μ, weightedSumRate μ₀ μ₁ μ₂ R ≤ B := by
  intro R hR; rw [gaussianOuterRegion_def] at hR
  have hmem := convexHull_min ?_ (convex_halfspace_le μ₀ μ₁ μ₂ B) hR
  · simpa [weightedSumRate_def] using hmem
  rintro r hr; rcases Set.mem_iUnion₂.mp hr with ⟨α, hα, hrα⟩
  rcases Set.mem_iUnion₂.mp hrα with ⟨β, hβ, hrβ⟩
  simpa [weightedSumRate_def] using h α hα β hβ r hrβ
private theorem le_csSup_outerRegion_of_slice_bound {P₁ P₂ b μ μ₀ μ₁ μ₂ : ℝ} (B : ℝ)
    {R₀ : ℝ × ℝ × ℝ} (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∀ r ∈ gaussianOuterSlice P₁ P₂ b μ α β, weightedSumRate μ₀ μ₁ μ₂ r ≤ B)
    (hR₀ : R₀ ∈ gaussianOuterRegion P₁ P₂ b μ) : weightedSumRate μ₀ μ₁ μ₂ R₀ ≤
      sSup (weightedSumRate μ₀ μ₁ μ₂ '' gaussianOuterRegion P₁ P₂ b μ) :=
  le_csSup ⟨B, by rintro _ ⟨R, hR, rfl⟩; exact weightedSumRate_le_on_outerRegion h R hR⟩
    ⟨R₀, hR₀, rfl⟩
/-- Corner point $(R_0^o, R_1^o, R_2^o)$ of $\mathcal{R}_{out}^{\alpha,\beta}$ (Eq. (36)). -/
def outerOptPointGe (P₁ P₂ b μ α β : ℝ) : ℝ × ℝ × ℝ := (gaussianOuterSumBound P₁ P₂ b α β / (1 + μ),
   μ * gaussianOuterSumBound P₁ P₂ b α β / (1 + μ), gaussianOuterR2Bound P₂ α)
theorem outerOptPointGe_def (P₁ P₂ b μ α β : ℝ) : outerOptPointGe P₁ P₂ b μ α β =
    (gaussianOuterSumBound P₁ P₂ b α β / (1 + μ),
     μ * gaussianOuterSumBound P₁ P₂ b α β / (1 + μ), gaussianOuterR2Bound P₂ α) := rfl
/-- Eq. (36) identities (`ISIT_ver.tex:465-469`) for `outerOptPointGe`. -/
theorem outerOptPointGe_eqns {P₁ P₂ b μ α β : ℝ} (hμ : 1 + μ ≠ 0) :
    (outerOptPointGe P₁ P₂ b μ α β).1 + (outerOptPointGe P₁ P₂ b μ α β).2.1 =
      gaussianOuterSumBound P₁ P₂ b α β ∧
    (outerOptPointGe P₁ P₂ b μ α β).2.1 = μ * (outerOptPointGe P₁ P₂ b μ α β).1 ∧
    (outerOptPointGe P₁ P₂ b μ α β).2.2 = gaussianOuterR2Bound P₂ α := by
  rw [outerOptPointGe_def]; refine ⟨?_, by ring, rfl⟩
  dsimp only; rw [← add_div, ← one_add_mul μ, mul_div_cancel_left₀ _ hμ]
/-- When $\mu_0 \ge \mu_1 \ge 0$, $\mu_2 \ge 0$, $\mu > 0$, and $\mathrm{gaussianOuterSumBound} \le
(1 + \mu)\,\mathrm{gaussianOuterR0Bound}$, `outerOptPointGe` belongs to
$\mathcal{R}_{out}^{\alpha,\beta}$ and maximizes `weightedSumRate μ₀ μ₁ μ₂` over it. -/
theorem outerOptPointGe_isGreatest_on_slice {P₁ P₂ b μ μ₀ μ₁ μ₂ α β : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : 0 < μ) (hμ₁ : 0 ≤ μ₁)
    (hμ₀₁ : μ₁ ≤ μ₀) (hμ₂ : 0 ≤ μ₂)
    (hR0 : gaussianOuterSumBound P₁ P₂ b α β ≤ (1 + μ) * gaussianOuterR0Bound P₁ P₂ b α β) :
    outerOptPointGe P₁ P₂ b μ α β ∈ gaussianOuterSlice P₁ P₂ b μ α β ∧
    ∀ R ∈ gaussianOuterSlice P₁ P₂ b μ α β,
      weightedSumRate μ₀ μ₁ μ₂ R ≤ weightedSumRate μ₀ μ₁ μ₂ (outerOptPointGe P₁ P₂ b μ α β) := by
  have h1μ : 0 < 1 + μ := (by linarith)
  have hS := gaussianOuterSumBound_nonneg hP₁ hP₂ hb hα (β := β)
  have hR2 := gaussianOuterR2Bound_nonneg hP₂ hα.1
  have hsum : gaussianOuterSumBound P₁ P₂ b α β / (1 + μ) +
      μ * gaussianOuterSumBound P₁ P₂ b α β / (1 + μ) = gaussianOuterSumBound P₁ P₂ b α β :=
    (outerOptPointGe_eqns h1μ.ne').1
  refine ⟨?_, fun R hR ↦ ?_⟩
  · rw [mem_gaussianOuterSlice_iff, outerOptPointGe_def]
    refine ⟨div_nonneg hS h1μ.le, div_nonneg (mul_nonneg hμ.le hS) h1μ.le, hR2, ?_, hsum.le,
      le_rfl, le_of_eq (by dsimp only; ring)⟩
    dsimp only; rw [div_le_iff₀ h1μ]; linarith
  · rw [mem_gaussianOuterSlice_iff] at hR; rcases hR with ⟨_, _, _, _, hRs, hRr2, hRμ⟩
    rw [weightedSumRate_def, weightedSumRate_def, outerOptPointGe_def]
    have hr0 : R.1 ≤ gaussianOuterSumBound P₁ P₂ b α β / (1 + μ) :=
      (le_div_iff₀ h1μ).mpr (by linarith)
    nlinarith
/-- At $\beta = 1$, `achievableR1LegitBound` vanishes identically. -/
@[simp, grind =]
theorem achievableR1LegitBound_beta_one (P₁ P₂ b α : ℝ) :
    achievableR1LegitBound P₁ P₂ b α 1 = 0 := by rw [achievableR1LegitBound_def]; simp
/-- When $\beta = 1$ and $\mu > 0$, any $R \in \mathcal{R}_i^{\alpha,1}$ with $R_1 \ge \mu R_0$ has
$R_0 = R_1 = 0$. -/
theorem innerSlice_beta_one_rates_zero {P₁ P₂ a b μ α : ℝ} {R : ℝ × ℝ × ℝ} (hμ : 0 < μ)
    (hR : R ∈ gaussianInnerSlice P₁ P₂ a b α 1) (hRμ : R.2.1 ≥ μ * R.1) : R.1 = 0 ∧ R.2.1 = 0 := by
  rw [mem_gaussianInnerSlice_iff, achievableR1LegitBound_beta_one] at hR
  rcases hR with ⟨h0, h1, _, _, h10, _, _⟩; exact ⟨by nlinarith, le_antisymm h10 h1⟩
private theorem sumBound_counterexample_le {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    gaussianOuterSumBound 1 1 (1 / 2) α β ≤ (2⁻¹ : ℝ) * Real.log (13 / 4) := by
  rw [gaussianOuterSumBound_def]; have := hα.1; have := sub_nonneg.mpr hα.2; have := hβ.1
  have hd : 0 < 1 + (1 / 2 : ℝ) ^ 2 * α * 1 := (by positivity)
  have : Real.sqrt (β * (1 - α) * 1 * 1) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hα.2, hβ.2])
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (by rw [one_add_div hd.ne', div_le_iff₀ hd]; nlinarith)) (by positivity)
private theorem innerBase_bound_counterexample6 {R : ℝ × ℝ × ℝ}
    (hR : R ∈ gaussianInnerBaseRegion 1 1 2 (1 / 2)) :
    3 * R.1 + 4 * R.2.1 ≤ (3 / 2 : ℝ) * Real.log (13 / 4) := by
  rw [← add_zero (3 * R.1 + 4 * R.2.1), ← zero_mul R.2.2]
  refine linear_le_on_innerBaseRegion (fun α hα β hβ r hr ↦ ?_) R hR
  rw [mem_gaussianInnerSlice_iff] at hr; rcases hr with ⟨_, _, _, hR0, hR1, _, _⟩
  have hα0 : 0 ≤ α := hα.1; have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hβ0 : 0 ≤ β := hβ.1; have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  set t := Real.sqrt (β * (1 - α) * 1 * 1); have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = β * (1 - α) * 1 * 1 := Real.sq_sqrt (by positivity)
  have ht_le_β : t ^ 2 ≤ β := (by nlinarith); have ht1 : t ≤ 1 := (by nlinarith [hβ.2])
  have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have htele := gaussianOuterR0Bound_add_achievableR1LegitBound (P₁ := 1) (P₂ := 1) (b := 1 / 2)
    zero_le_one zero_le_one (by norm_num) hα0 hβ0
  simp only [gaussianOuterSumBound_def, achievableR1LegitBound_def] at htele hR1
  have hd0 : 0 < 1 + (1 / 2 : ℝ) ^ 2 * α * 1 := (by positivity)
  have hd1 : 0 < 1 + β * 1 + (1 / 2 : ℝ) ^ 2 * 1 + 2 * (1 / 2) * t := (by positivity)
  have hd2 : 0 < 5 / 4 + t + t ^ 2 := (by positivity); have h94_pos : 0 < 9 / 4 + t := by positivity
  have hlogS : Real.log (1 + (1 + (1 / 2 : ℝ) ^ 2 * (1 - α) * 1 + 2 * (1 / 2) * t) /
      (1 + (1 / 2 : ℝ) ^ 2 * α * 1)) ≤ Real.log (9 / 4 + t) :=
    Real.log_le_log (by positivity) (by rw [one_add_div hd0.ne', div_le_iff₀ hd0]; nlinarith)
  have hlogB1 : Real.log (1 + (1 - β) * 1 / (1 + β * 1 + (1 / 2 : ℝ) ^ 2 * 1 + 2 * (1 / 2) * t)) ≤
      Real.log ((9 / 4 + t) / (5 / 4 + t + t ^ 2)) :=
    Real.log_le_log (by positivity)
      (by rw [one_add_div hd1.ne', div_le_div_iff₀ hd1 hd2]; nlinarith [ht_le_β])
  have hlog_comb : 3 * Real.log (9 / 4 + t) + Real.log ((9 / 4 + t) / (5 / 4 + t + t ^ 2)) ≤
      3 * Real.log (13 / 4) := by
    rw [show 3 * Real.log (9 / 4 + t) + Real.log ((9 / 4 + t) / (5 / 4 + t + t ^ 2)) =
        Real.log ((9 / 4 + t) ^ 3 * ((9 / 4 + t) / (5 / 4 + t + t ^ 2))) by
      rw [Real.log_mul (pow_pos h94_pos 3).ne' (div_pos h94_pos hd2).ne', Real.log_pow,
        Nat.cast_ofNat],
      show 3 * Real.log (13 / 4) = Real.log ((13 / 4 : ℝ) ^ 3) by rw [Real.log_pow, Nat.cast_ofNat]]
    refine Real.log_le_log (by positivity) ?_; rw [mul_div_assoc', div_le_iff₀ hd2]
    have hid : (13 / 4 : ℝ) ^ 3 * (5 / 4 + t + t ^ 2) - (9 / 4 + t) ^ 4 =
        (1 - t) * (338 + 1859 * t + 768 * (1 - t) ^ 2 + 64 * (1 - t) ^ 2 * t) / 64 := by ring
    have : 0 ≤ (1 - t) * (338 + 1859 * t + 768 * (1 - t) ^ 2 + 64 * (1 - t) ^ 2 * t) / 64 := by
      positivity
    linarith
  linarith
/-- **Lemma 6 Counterexample** (`ISIT_ver.tex:472-483`): at $P_1 = 1, P_2 = 1, b = 1/2, a = 2, \mu =
1/2, (\mu_0, \mu_1, \mu_2) = (3, 2, 0)$, $(\alpha^o, \beta^o) = (0, 1)$ genuinely maximizes
$3 R_0 + 2 R_1$ over all outer slices and $\mathcal{R}_{out}$, Eqs. (37)–(38) hold strictly,
yet $\sup_{\mathcal{R}_{in}} (3 R_0 + 2 R_1) < \sup_{\mathcal{R}_{out}} (3 R_0 + 2 R_1)$. -/
theorem lemma6_beta_one_counterexample :
    (1 : ℝ) / (1 + 1 * 1 + (1 / 2) ^ 2 * 1 + 2 * (1 / 2) * Real.sqrt (1 * (1 - 0) * 1 * 1)) <
      2 ^ 2 / (1 + 2 ^ 2 * 1 * 1 + 1 + 2 * 2 * Real.sqrt ((1 - 0) * 1 * 1)) ∧
    (1 / 2 : ℝ) * Real.log (1 + (1 / 2) ^ 2 * (1 - 0) * 1 / (1 + (1 / 2) ^ 2 * 0 * 1)) <
      Real.log (1 + 1 / (1 + (1 / 2) ^ 2 * 1)) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∀ R ∈ gaussianOuterSlice 1 1 (1 / 2) (1 / 2) α β,
        weightedSumRate 3 2 0 R ≤
          weightedSumRate 3 2 0 (outerOptPointGe 1 1 (1 / 2) (1 / 2) 0 1)) ∧
    outerOptPointGe 1 1 (1 / 2) (1 / 2) 0 1 ∈ gaussianOuterSlice 1 1 (1 / 2) (1 / 2) 0 1 ∧
    (∀ R ∈ gaussianOuterRegion 1 1 (1 / 2) (1 / 2),
      weightedSumRate 3 2 0 R ≤
        weightedSumRate 3 2 0 (outerOptPointGe 1 1 (1 / 2) (1 / 2) 0 1)) ∧
    sSup (weightedSumRate 3 2 0 '' gaussianAchievableRegion 1 1 2 (1 / 2) (1 / 2)) <
      sSup (weightedSumRate 3 2 0 '' gaussianOuterRegion 1 1 (1 / 2) (1 / 2)) ∧
    ¬ IsSumOptimalRegion 1 1 2 (1 / 2) (1 / 2) 3 2 0 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have := Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4)
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (5 / 4 : ℝ) < 9 / 5)
    rw [show (1 : ℝ) + (1 / 2) ^ 2 * (1 - 0) * 1 / (1 + (1 / 2) ^ 2 * 0 * 1) = 5 / 4 by norm_num,
      show (1 : ℝ) + 1 / (1 + (1 / 2) ^ 2 * 1) = 9 / 5 by norm_num]; linarith
  · have h_in_le := csSup_achievableRegion_le (a := 2) (b := 1 / 2) (μ := 1 / 2)
      (μ₀ := 3) (μ₁ := 2) (μ₂ := 0) (B := (6 / 5 : ℝ) * Real.log (13 / 4))
      zero_le_one zero_le_one (by norm_num) (by norm_num) (fun R hR ↦ by
        rw [weightedSumRate_def]; linarith [innerBase_bound_counterexample6 hR.1, hR.2])
    have h_pt_slice : outerOptPointGe 1 1 (1 / 2) (1 / 2) 0 1 ∈
        gaussianOuterSlice 1 1 (1 / 2) (1 / 2) 0 1 :=
      (outerOptPointGe_isGreatest_on_slice (P₁ := 1) (P₂ := 1) (b := 1 / 2)
        (μ := 1 / 2) (μ₀ := 3) (μ₁ := 2) (μ₂ := 0) (α := 0) (β := 1)
        zero_le_one zero_le_one (by norm_num) ⟨le_rfl, zero_le_one⟩ (by norm_num) (by norm_num)
        (by norm_num) le_rfl (by
          rw [gaussianOuterR0Bound_beta_one_eq_sumBound]
          linarith [gaussianOuterSumBound_nonneg (P₁ := 1) (P₂ := 1) (b := 1 / 2) (α := 0) (β := 1)
            zero_le_one zero_le_one (by norm_num) ⟨le_rfl, zero_le_one⟩])).1
    have h_pt_mem := gaussianOuterSlice_subset_outerRegion ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩ h_pt_slice
    have h_pt_val : weightedSumRate 3 2 0 (outerOptPointGe 1 1 (1 / 2) (1 / 2) 0 1) =
        (4 / 3 : ℝ) * Real.log (13 / 4) := by
      rw [weightedSumRate_def, outerOptPointGe_def, gaussianOuterSumBound_def,
        show Real.sqrt (1 * (1 - 0) * 1 * 1) = 1 by norm_num]; norm_num; ring
    have h_slice_max : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        ∀ R ∈ gaussianOuterSlice 1 1 (1 / 2) (1 / 2) α β,
          weightedSumRate 3 2 0 R ≤
            weightedSumRate 3 2 0 (outerOptPointGe 1 1 (1 / 2) (1 / 2) 0 1) := by
      intro α hα β hβ r hr; rw [mem_gaussianOuterSlice_iff] at hr
      rcases hr with ⟨_, _, _, _, hRs, _, hRμ⟩
      rw [h_pt_val, weightedSumRate_def]; linarith [sumBound_counterexample_le hα hβ]
    have h_out_ge : (4 / 3 : ℝ) * Real.log (13 / 4) ≤
        sSup (weightedSumRate 3 2 0 '' gaussianOuterRegion 1 1 (1 / 2) (1 / 2)) := by
      rw [← h_pt_val]
      exact le_csSup_outerRegion_of_slice_bound _ h_slice_max h_pt_mem
    have hlog13 : 0 < Real.log (13 / 4) := Real.log_pos (by norm_num)
    have h_strict : sSup (weightedSumRate 3 2 0 '' gaussianAchievableRegion 1 1 2 (1 / 2) (1 / 2)) <
        sSup (weightedSumRate 3 2 0 '' gaussianOuterRegion 1 1 (1 / 2) (1 / 2)) := by linarith
    exact ⟨h_slice_max, h_pt_slice, weightedSumRate_le_on_outerRegion h_slice_max, h_strict,
      by rw [isSumOptimalRegion_iff]; exact h_strict.ne⟩
/-- Achievable corner point $(R_0^i, R_1^i, R_2^i)$ of $\mathcal{R}_i^{\alpha,\beta}$. -/
def innerCornerPoint (P₁ P₂ b α β : ℝ) : ℝ × ℝ × ℝ :=
  (gaussianOuterR0Bound P₁ P₂ b α β, achievableR1LegitBound P₁ P₂ b α β, gaussianOuterR2Bound P₂ α)
theorem innerCornerPoint_def (P₁ P₂ b α β : ℝ) : innerCornerPoint P₁ P₂ b α β =
    (gaussianOuterR0Bound P₁ P₂ b α β, achievableR1LegitBound P₁ P₂ b α β,
     gaussianOuterR2Bound P₂ α) := rfl
/-- **Repaired Lemma 6 (Slice Optimality via IVT)** (`ISIT_ver.tex:472-506`). -/
theorem lemma6_repaired_slice_optimality {P₁ P₂ a b μ μ₀ μ₁ μ₂ α : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : 0 < μ) (hμ₁ : 0 ≤ μ₁)
    (hμ₀₁ : μ₁ ≤ μ₀) (hμ₂ : 0 ≤ μ₂)
    (hCond29 : μ * Real.log (1 + b ^ 2 * (1 - α) * P₂ / (1 + b ^ 2 * α * P₂)) ≤
      Real.log (1 + P₁ / (1 + b ^ 2 * P₂)))
    (hCond28 : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      achievableR1LegitBound P₁ P₂ b α β ≤ achievableR1CogBound P₁ P₂ a α β) :
    ∃ βs ∈ Set.Icc (0 : ℝ) 1,
      achievableR1LegitBound P₁ P₂ b α βs = μ * gaussianOuterR0Bound P₁ P₂ b α βs ∧
      innerCornerPoint P₁ P₂ b α βs = outerOptPointGe P₁ P₂ b μ α βs ∧
      innerCornerPoint P₁ P₂ b α βs ∈ gaussianAchievableRegion P₁ P₂ a b μ ∧
      innerCornerPoint P₁ P₂ b α βs ∈ gaussianOuterSlice P₁ P₂ b μ α βs ∧
      ∀ R ∈ gaussianOuterSlice P₁ P₂ b μ α βs,
        weightedSumRate μ₀ μ₁ μ₂ R ≤ weightedSumRate μ₀ μ₁ μ₂ (innerCornerPoint P₁ P₂ b α βs) := by
  let g : ℝ → ℝ := fun β ↦ achievableR1LegitBound P₁ P₂ b α β - μ * gaussianOuterR0Bound P₁ P₂ b α β
  have hα0 : 0 ≤ α := hα.1; have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    simp only [g, achievableR1LegitBound_def, gaussianOuterR0Bound_def]
    exact (continuousOn_half_log_one_add_div (by fun_prop) (by fun_prop)
      (fun β hβ ↦ mul_nonneg (sub_nonneg.mpr hβ.2) hP₁)
      (fun β hβ ↦ by have : 0 ≤ β := hβ.1; positivity)).sub
      (continuousOn_const.mul (continuousOn_half_log_one_add_div (by fun_prop) continuousOn_const
        (fun β hβ ↦ by have : 0 ≤ β := hβ.1; positivity) (fun _ _ ↦ by positivity)))
  have hg0 : 0 ≤ g 0 := by
    simp only [g, achievableR1LegitBound_def, gaussianOuterR0Bound_def, zero_mul, zero_add,
      sub_zero, one_mul, Real.sqrt_zero, mul_zero, add_zero]; linarith
  have hg1 : g 1 ≤ 0 := by
    simp only [g, achievableR1LegitBound_beta_one, zero_sub, neg_nonpos]
    exact mul_nonneg hμ.le (gaussianOuterR0Bound_nonneg hP₁ hP₂ hb hα zero_le_one)
  rcases intermediate_value_Icc' zero_le_one hg_cont ⟨hg1, hg0⟩ with ⟨βs, hβs, hgβs⟩
  have h_eq : achievableR1LegitBound P₁ P₂ b α βs = μ * gaussianOuterR0Bound P₁ P₂ b α βs := by
    linarith
  have h_tele := gaussianOuterR0Bound_add_achievableR1LegitBound hP₁ hP₂ hb hα.1 hβs.1
  have h_sum_eq : (1 + μ) * gaussianOuterR0Bound P₁ P₂ b α βs =
      gaussianOuterSumBound P₁ P₂ b α βs := (by linarith); have h1μ : 0 < 1 + μ := by linarith
  have h_pt_eq : innerCornerPoint P₁ P₂ b α βs = outerOptPointGe P₁ P₂ b μ α βs := by
    rw [innerCornerPoint_def, outerOptPointGe_def, ← h_sum_eq, h_eq]
    refine Prod.ext (mul_div_cancel_left₀ _ h1μ.ne').symm (Prod.ext ?_ rfl)
    dsimp only; rw [← mul_assoc, mul_comm μ (1 + μ), mul_assoc, mul_div_cancel_left₀ _ h1μ.ne']
  have h_ach : innerCornerPoint P₁ P₂ b α βs ∈ gaussianAchievableRegion P₁ P₂ a b μ := by
    refine gaussianInnerSlice_inter_subset_achievableRegion hα hβs ⟨?_, ?_⟩
    · rw [mem_gaussianInnerSlice_iff, innerCornerPoint_def]
      exact ⟨gaussianOuterR0Bound_nonneg hP₁ hP₂ hb hα hβs.1,
        achievableR1LegitBound_nonneg hP₁ hP₂ hb hβs.1 hβs.2,
        gaussianOuterR2Bound_nonneg hP₂ hα.1, le_rfl, le_rfl, hCond28 βs hβs, le_rfl⟩
    · rw [innerCornerPoint_def]; exact h_eq.ge
  have h_great := outerOptPointGe_isGreatest_on_slice (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂)
    hP₁ hP₂ hb hα hμ hμ₁ hμ₀₁ hμ₂ h_sum_eq.symm.le
  rw [← h_pt_eq] at h_great; exact ⟨βs, hβs, h_eq, h_pt_eq, h_ach, h_great.1, h_great.2⟩
/-- **Repaired Lemma 6 (Full Outer-Slice Optimality when $b(1 - \alpha^o)P_1 P_2 = 0$)**. -/
theorem lemma6_repaired_global_optimality {P₁ P₂ a b μ μ₀ μ₁ μ₂ α : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : 0 < μ) (hμ₁ : 0 ≤ μ₁)
    (hμ₀₁ : μ₁ ≤ μ₀) (hμ₂ : 0 ≤ μ₂)
    (hCond29 : μ * Real.log (1 + b ^ 2 * (1 - α) * P₂ / (1 + b ^ 2 * α * P₂)) ≤
      Real.log (1 + P₁ / (1 + b ^ 2 * P₂)))
    (hCond28 : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      achievableR1LegitBound P₁ P₂ b α β ≤ achievableR1CogBound P₁ P₂ a α β)
    (hcross : b * (1 - α) * P₁ * P₂ = 0) : ∃ βs ∈ Set.Icc (0 : ℝ) 1,
      gaussianOuterSlice P₁ P₂ b μ α βs = gaussianOuterSlice P₁ P₂ b μ α 1 ∧
      innerCornerPoint P₁ P₂ b α βs ∈ gaussianAchievableRegion P₁ P₂ a b μ ∧
      innerCornerPoint P₁ P₂ b α βs ∈ gaussianOuterSlice P₁ P₂ b μ α 1 ∧
      ∀ R ∈ gaussianOuterSlice P₁ P₂ b μ α 1,
        weightedSumRate μ₀ μ₁ μ₂ R ≤ weightedSumRate μ₀ μ₁ μ₂ (innerCornerPoint P₁ P₂ b α βs) := by
  rcases lemma6_repaired_slice_optimality hP₁ hP₂ hb hα hμ hμ₁ hμ₀₁ hμ₂ hCond29 hCond28 with
    ⟨βs, hβs, h_eq, _, h_ach, h_mem, h_max⟩
  have h_cross_β (β : ℝ) : 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂) = 0 := by
    rcases mul_eq_zero.mp (by linear_combination hcross : b * ((1 - α) * (P₁ * P₂)) = 0) with h | h
      <;> simp [mul_assoc, h]
  have h_sum_const : gaussianOuterSumBound P₁ P₂ b α βs = gaussianOuterSumBound P₁ P₂ b α 1 := by
    rw [gaussianOuterSumBound_def, gaussianOuterSumBound_def, h_cross_β βs, h_cross_β 1]
  have h_tele := gaussianOuterR0Bound_add_achievableR1LegitBound hP₁ hP₂ hb hα.1 hβs.1
  have h_slice_eq : gaussianOuterSlice P₁ P₂ b μ α βs = gaussianOuterSlice P₁ P₂ b μ α 1 := by
    apply Set.Subset.antisymm (lemma5_outerSlice_subset_beta_one hP₁ hP₂ hb hα hβs)
    intro R hR; rw [mem_gaussianOuterSlice_iff] at hR ⊢
    rcases hR with ⟨h0, h1, h2, _, hRs, hR2, hRμ⟩
    refine ⟨h0, h1, h2, ?_, by rwa [h_sum_const], hR2, hRμ⟩
    exact le_of_mul_le_mul_left (a := 1 + μ) (by linarith) (by linarith)
  exact ⟨βs, hβs, h_slice_eq, h_ach, h_slice_eq ▸ h_mem, h_slice_eq ▸ h_max⟩
/-- Non-vacuity witness for `lemma6_repaired_slice_optimality` and
`lemma6_repaired_global_optimality` at $(P_1, P_2, b, \alpha, \mu, \mu_0, \mu_1, \mu_2) =
(1, 1, 1/2, 0, 1/2, 3, 2, 0)$ ($a = 2$) and $(1, 1, 0, 0, 1/2, 3, 2, 0)$ ($a = 3$). -/
theorem lemma6_repaired_nonvacuous_witness :
    ((0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3 ∧ (0 : ℝ) ≤ 0 ∧
      (1 / 2 : ℝ) * Real.log (1 + (1 / 2) ^ 2 * (1 - 0) * 1 / (1 + (1 / 2) ^ 2 * 0 * 1)) ≤
        Real.log (1 + 1 / (1 + (1 / 2) ^ 2 * 1)) ∧
      (∀ β ∈ Set.Icc (0 : ℝ) 1,
        achievableR1LegitBound 1 1 (1 / 2) 0 β ≤ achievableR1CogBound 1 1 2 0 β) ∧
      ∃ βs ∈ Set.Icc (0 : ℝ) 1,
        achievableR1LegitBound 1 1 (1 / 2) 0 βs =
          (1 / 2 : ℝ) * gaussianOuterR0Bound 1 1 (1 / 2) 0 βs ∧
        innerCornerPoint 1 1 (1 / 2) 0 βs = outerOptPointGe 1 1 (1 / 2) (1 / 2) 0 βs ∧
        innerCornerPoint 1 1 (1 / 2) 0 βs ∈ gaussianAchievableRegion 1 1 2 (1 / 2) (1 / 2) ∧
        innerCornerPoint 1 1 (1 / 2) 0 βs ∈ gaussianOuterSlice 1 1 (1 / 2) (1 / 2) 0 βs ∧
        ∀ R ∈ gaussianOuterSlice 1 1 (1 / 2) (1 / 2) 0 βs,
          weightedSumRate 3 2 0 R ≤ weightedSumRate 3 2 0 (innerCornerPoint 1 1 (1 / 2) 0 βs)) ∧
    ((0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3 ∧ (0 : ℝ) ≤ 0 ∧
      (1 / 2 : ℝ) * Real.log (1 + (0 : ℝ) ^ 2 * (1 - 0) * 1 / (1 + (0 : ℝ) ^ 2 * 0 * 1)) ≤
        Real.log (1 + 1 / (1 + (0 : ℝ) ^ 2 * 1)) ∧
      (∀ β ∈ Set.Icc (0 : ℝ) 1,
        achievableR1LegitBound 1 1 0 0 β ≤ achievableR1CogBound 1 1 3 0 β) ∧
      (0 : ℝ) * (1 - 0) * 1 * 1 = 0 ∧
      ∃ βs ∈ Set.Icc (0 : ℝ) 1,
        gaussianOuterSlice 1 1 0 (1 / 2) 0 βs = gaussianOuterSlice 1 1 0 (1 / 2) 0 1 ∧
        innerCornerPoint 1 1 0 0 βs ∈ gaussianAchievableRegion 1 1 3 0 (1 / 2) ∧
        innerCornerPoint 1 1 0 0 βs ∈ gaussianOuterSlice 1 1 0 (1 / 2) 0 1 ∧
        ∀ R ∈ gaussianOuterSlice 1 1 0 (1 / 2) 0 1,
          weightedSumRate 3 2 0 R ≤ weightedSumRate 3 2 0 (innerCornerPoint 1 1 0 0 βs)) := by
  have h1 := lemma6_beta_one_counterexample.2.1.le
  have h2 : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      achievableR1LegitBound 1 1 (1 / 2) 0 β ≤ achievableR1CogBound 1 1 2 0 β := fun β hβ ↦ by
    rw [achievableR1LegitBound_def, achievableR1CogBound_def]
    have hβ0 := hβ.1; have h1β := sub_nonneg.mpr hβ.2
    have hs := Real.sqrt_nonneg (β * (1 - 0) * 1 * 1)
    have hd1 : 0 < 1 + β * 1 + (1 / 2 : ℝ) ^ 2 * 1 +
        2 * (1 / 2) * Real.sqrt (β * (1 - 0) * 1 * 1) := by positivity
    have hd2 : 0 < 1 + (2 : ℝ) ^ 2 * β * 1 + 1 +
        2 * 2 * Real.sqrt (β * (1 - 0) * 1 * 1) := by positivity
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    rw [one_add_div hd1.ne', one_add_div hd2.ne', div_le_div_iff₀ hd1 hd2]; nlinarith
  have h3 : (1 / 2 : ℝ) * Real.log (1 + (0 : ℝ) ^ 2 * (1 - 0) * 1 / (1 + (0 : ℝ) ^ 2 * 0 * 1)) ≤
      Real.log (1 + 1 / (1 + (0 : ℝ) ^ 2 * 1)) := by norm_num; exact Real.log_nonneg (by norm_num)
  have h4 : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      achievableR1LegitBound 1 1 0 0 β ≤ achievableR1CogBound 1 1 3 0 β := fun β hβ ↦ by
    rw [achievableR1LegitBound_def, achievableR1CogBound_def]
    have hβ0 := hβ.1; have h1β := sub_nonneg.mpr hβ.2
    have hs0 := Real.sqrt_nonneg (β * (1 - 0) * 1 * 1)
    have hs1 : Real.sqrt (β * (1 - 0) * 1 * 1) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [hβ.1, hβ.2])
    have hd1 : 0 < 1 + β * 1 + (0 : ℝ) ^ 2 * 1 +
        2 * 0 * Real.sqrt (β * (1 - 0) * 1 * 1) := by positivity
    have hd2 : 0 < 1 + (3 : ℝ) ^ 2 * β * 1 + 1 +
        2 * 3 * Real.sqrt (β * (1 - 0) * 1 * 1) := by positivity
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    rw [one_add_div hd1.ne', one_add_div hd2.ne', div_le_div_iff₀ hd1 hd2]; nlinarith
  exact ⟨⟨zero_le_one, zero_le_one, by norm_num, ⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num,
      by norm_num, le_rfl, h1, h2, lemma6_repaired_slice_optimality zero_le_one zero_le_one
        (by norm_num) ⟨le_rfl, zero_le_one⟩ (by norm_num) (by norm_num) (by norm_num) le_rfl h1 h2⟩,
    ⟨zero_le_one, zero_le_one, le_rfl, ⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num, by norm_num,
      le_rfl, h3, h4, by norm_num, lemma6_repaired_global_optimality zero_le_one zero_le_one le_rfl
        ⟨le_rfl, zero_le_one⟩ (by norm_num) (by norm_num) (by norm_num) le_rfl h3 h4 (by norm_num)⟩⟩

/-! ### 5. Section V: Case $\mu_0 < \mu_1$ and Lemma 7 (lines 508–520) -/

/-- Corner point $(R_0^o, R_1^o, R_2^o)$ of $\mathcal{R}_{out}^{\alpha,1}$ (Eq. (39)). -/
def outerOptPointLt (P₁ P₂ b α : ℝ) : ℝ × ℝ × ℝ :=
  (0, gaussianOuterSumBound P₁ P₂ b α 1, gaussianOuterR2Bound P₂ α)
theorem outerOptPointLt_def (P₁ P₂ b α : ℝ) : outerOptPointLt P₁ P₂ b α =
    (0, gaussianOuterSumBound P₁ P₂ b α 1, gaussianOuterR2Bound P₂ α) := rfl
/-- `outerOptPointLt` maximizes `weightedSumRate` over $\mathcal{R}_{out}^{\alpha,1}$ for $0 \le
\mu_0 \le \mu_1$. -/
theorem outerOptPointLt_isGreatest_on_slice {P₁ P₂ b μ μ₀ μ₁ μ₂ α : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ₁ : 0 ≤ μ₁) (hμ₀₁ : μ₀ ≤ μ₁)
    (hμ₂ : 0 ≤ μ₂) : outerOptPointLt P₁ P₂ b α ∈ gaussianOuterSlice P₁ P₂ b μ α 1 ∧
    ∀ R ∈ gaussianOuterSlice P₁ P₂ b μ α 1,
      weightedSumRate μ₀ μ₁ μ₂ R ≤ weightedSumRate μ₀ μ₁ μ₂ (outerOptPointLt P₁ P₂ b α) := by
  have hS := gaussianOuterSumBound_nonneg hP₁ hP₂ hb hα (β := 1)
  have hR2 := gaussianOuterR2Bound_nonneg hP₂ hα.1; refine ⟨?_, fun R hR ↦ ?_⟩
  · rw [mem_gaussianOuterSlice_iff, outerOptPointLt_def]
    exact ⟨le_rfl, hS, hR2, gaussianOuterR0Bound_nonneg hP₁ hP₂ hb hα zero_le_one,
      by simp, le_rfl, by simp [hS]⟩
  · rw [mem_gaussianOuterSlice_iff] at hR; rcases hR with ⟨h0, _, _, _, hRs, hRr2, _⟩
    rw [weightedSumRate_def, weightedSumRate_def, outerOptPointLt_def]; nlinarith
/-- When $P_1, P_2, b, \mu_1 > 0$ and $\mu_2 \ge 0$, $\alpha = 1$ never maximizes the outer-bound
weighted sum rate on `outerOptPointLt`: setting $\alpha = 1 - t^2$ for small $t > 0$ produces a
$\Theta(t)$ coherent-combining gain in $R_1$ against only an $O(t^2)$ loss in $R_2$. -/
theorem lemma7_alpha_one_never_maximizes_of_pos {P₁ P₂ b μ₀ μ₁ μ₂ : ℝ} (hP₁ : 0 < P₁)
    (hP₂ : 0 < P₂) (hb : 0 < b) (hμ₁ : 0 < μ₁) (hμ₂ : 0 ≤ μ₂) :
    ∃ α ∈ Set.Ico (0 : ℝ) 1,
      weightedSumRate μ₀ μ₁ μ₂ (outerOptPointLt P₁ P₂ b 1) <
        weightedSumRate μ₀ μ₁ μ₂ (outerOptPointLt P₁ P₂ b α) := by
  set A : ℝ := 1 + P₁ + b ^ 2 * P₂; set B : ℝ := 1 + b ^ 2 * P₂
  set c : ℝ := 2 * b * Real.sqrt (P₁ * P₂)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hc : 0 < c := by positivity
  set t : ℝ := min (1 / 2) (μ₁ * c / (2 * (A + c) * (μ₂ * P₂ + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht1 : t ≤ 1 := by linarith
  have ht_small : t ≤ μ₁ * c / (2 * (A + c) * (μ₂ * P₂ + 1)) := min_le_right _ _
  refine ⟨1 - t ^ 2, ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [weightedSumRate_def, weightedSumRate_def, outerOptPointLt_def, outerOptPointLt_def,
    gaussianOuterSumBound_def, gaussianOuterSumBound_def, gaussianOuterR2Bound_def,
    gaussianOuterR2Bound_def]
  have hsqrt : Real.sqrt (1 * (1 - (1 - t ^ 2)) * P₁ * P₂) = t * Real.sqrt (P₁ * P₂) := by
    rw [show 1 * (1 - (1 - t ^ 2)) * P₁ * P₂ = t ^ 2 * (P₁ * P₂) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
  have ht_sq : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hD : 0 < 1 + b ^ 2 * (1 - t ^ 2) * P₂ := by positivity
  have hN : 1 + (P₁ + b ^ 2 * (1 - (1 - t ^ 2)) * P₂ + 2 * b * (t * Real.sqrt (P₁ * P₂))) /
      (1 + b ^ 2 * (1 - t ^ 2) * P₂) = (A + c * t) / (1 + b ^ 2 * (1 - t ^ 2) * P₂) := by
    rw [one_add_div hD.ne']; congr 1; simp only [A, c]; ring
  have hN1 : 1 + (P₁ + b ^ 2 * (1 - 1) * P₂ + 2 * b * Real.sqrt (1 * (1 - 1) * P₁ * P₂)) /
      (1 + b ^ 2 * 1 * P₂) = A / B := by
    simp only [sub_self, mul_zero, zero_mul, Real.sqrt_zero, add_zero, mul_one]
    rw [one_add_div hB.ne']; simp only [A, B]; ring
  have hlog1 : c * t / (A + c) ≤ Real.log ((A + c * t) / (1 + b ^ 2 * (1 - t ^ 2) * P₂)) -
      Real.log (A / B) := by
    rw [← Real.log_div (div_pos (by positivity) hD).ne' (div_pos hA hB).ne']
    have hrat : 1 + c * t / A ≤ (A + c * t) / (1 + b ^ 2 * (1 - t ^ 2) * P₂) / (A / B) := by
      have hDB : 1 + b ^ 2 * (1 - t ^ 2) * P₂ ≤ B := by
        have : 0 ≤ b ^ 2 * t ^ 2 * P₂ := by positivity
        simp only [B]; linarith
      have hone : (1 : ℝ) ≤ B / (1 + b ^ 2 * (1 - t ^ 2) * P₂) := (one_le_div hD).mpr hDB
      rw [one_add_div hA.ne', show (A + c * t) / (1 + b ^ 2 * (1 - t ^ 2) * P₂) / (A / B) =
          (A + c * t) / A * (B / (1 + b ^ 2 * (1 - t ^ 2) * P₂)) by field_simp]
      exact le_mul_of_one_le_right (by positivity) hone
    have hlow : c * t / (A + c) ≤ 1 - (1 + c * t / A)⁻¹ := by
      have h1 : 0 < 1 + c * t / A := by positivity
      rw [show 1 - (1 + c * t / A)⁻¹ = c * t / (A + c * t) by field_simp; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    exact hlow.trans ((Real.one_sub_inv_le_log_of_pos (by positivity)).trans
      (Real.log_le_log (by positivity) hrat))
  have hlog2 : Real.log (1 + 1 * P₂) - Real.log (1 + (1 - t ^ 2) * P₂) ≤ P₂ * t ^ 2 := by
    have hP2_pos : 0 < 1 + (1 - t ^ 2) * P₂ := by positivity
    rw [← Real.log_div (by positivity) hP2_pos.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hP2_pos.ne', div_le_iff₀ hP2_pos]
    have h1 : 0 ≤ (1 - t ^ 2) * P₂ := by positivity
    nlinarith [mul_nonneg (by positivity : 0 ≤ P₂ * t ^ 2) h1]
  have hgap : μ₂ * P₂ * t ^ 2 < μ₁ * (c * t / (A + c)) := by
    have hmul : t * (2 * (A + c) * (μ₂ * P₂ + 1)) ≤ μ₁ * c :=
      (le_div_iff₀ (by positivity)).mp ht_small
    have h2 : μ₂ * P₂ * t * (A + c) < μ₁ * c := by nlinarith
    have h3 : μ₂ * P₂ * t < μ₁ * c / (A + c) := (lt_div_iff₀ (by positivity)).mpr h2
    have h4 := mul_lt_mul_of_pos_right h3 ht0
    linarith [show μ₁ * (c * t / (A + c)) = μ₁ * c / (A + c) * t by ring]
  simp only [hsqrt, hN, hN1]; nlinarith
private theorem outerSlice_b_zero_wsr_le {α β : ℝ}
    {R : ℝ × ℝ × ℝ} (hR : R ∈ gaussianOuterSlice 1 1 0 (1 / 2) α β) :
    weightedSumRate 0 1 1 R ≤ (2⁻¹ : ℝ) * Real.log 2 + (2⁻¹ : ℝ) * Real.log (1 + α) := by
  rw [mem_gaussianOuterSlice_iff, gaussianOuterSumBound_def, gaussianOuterR2Bound_def] at hR
  rcases hR with ⟨h0, _, _, _, hRs, hR2, _⟩
  rw [weightedSumRate_def]
  simp only [sq, zero_mul, mul_zero, add_zero, div_one, mul_one] at hRs hR2
  linarith
/-- **Lemma 7 Counterexample** (`ISIT_ver.tex:518-520`): at $P_1 = 1, P_2 = 1, b = 0, a = 1/2, \mu
= 1/2, (\mu_0, \mu_1, \mu_2) = (0, 1, 1)$ (weak interference $0 \le b < 1$, $\mu_0 < \mu_1$),
$\alpha^o = 1$ uniquely maximizes $R_1 + R_2$ over all outer slices and $\mathcal{R}_{out}$, yet
$\frac{a^2}{1 + P_2} = \frac{1}{8} < 1 = \frac{1}{1 + b^2 P_2}$ and $\sup_{\mathcal{R}_{in}}
(R_1 + R_2) < \sup_{\mathcal{R}_{out}} (R_1 + R_2)$. -/
theorem lemma7_weak_cross_gain_counterexample :
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1) ∧
    (1 / 2 : ℝ) ^ 2 / (1 + 1) < 1 / (1 + 0 ^ 2 * 1) ∧
    outerOptPointLt 1 1 0 1 ∈ gaussianOuterSlice 1 1 0 (1 / 2) 1 1 ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∀ R ∈ gaussianOuterSlice 1 1 0 (1 / 2) α β,
        weightedSumRate 0 1 1 R ≤ weightedSumRate 0 1 1 (outerOptPointLt 1 1 0 1)) ∧
    (∀ α ∈ Set.Ico (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∀ R ∈ gaussianOuterSlice 1 1 0 (1 / 2) α β,
        weightedSumRate 0 1 1 R < weightedSumRate 0 1 1 (outerOptPointLt 1 1 0 1)) ∧
    outerOptPointLt 1 1 0 1 ∈ gaussianOuterRegion 1 1 0 (1 / 2) ∧
    outerOptPointLt 1 1 0 1 ∉ gaussianAchievableRegion 1 1 (1 / 2) 0 (1 / 2) ∧
    sSup (weightedSumRate 0 1 1 '' gaussianAchievableRegion 1 1 (1 / 2) 0 (1 / 2)) <
      sSup (weightedSumRate 0 1 1 '' gaussianOuterRegion 1 1 0 (1 / 2)) ∧
    ¬ IsSumOptimalRegion 1 1 (1 / 2) 0 (1 / 2) 0 1 1 := by
  have hval : weightedSumRate 0 1 1 (outerOptPointLt 1 1 0 1) =
      (2⁻¹ : ℝ) * Real.log 2 + (2⁻¹ : ℝ) * Real.log 2 := by
    rw [weightedSumRate_def, outerOptPointLt_def, gaussianOuterSumBound_def,
      gaussianOuterR2Bound_def]; norm_num
  have h_pt_slice : outerOptPointLt 1 1 0 1 ∈ gaussianOuterSlice 1 1 0 (1 / 2) 1 1 :=
    (outerOptPointLt_isGreatest_on_slice (P₁ := 1) (P₂ := 1) (b := 0) (μ := 1 / 2) (μ₀ := 0)
      (μ₁ := 1) (μ₂ := 1) (α := 1) zero_le_one zero_le_one le_rfl ⟨zero_le_one, le_rfl⟩
      zero_le_one zero_le_one zero_le_one).1
  have h_pt_out := gaussianOuterSlice_subset_outerRegion ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
    h_pt_slice
  have h_max : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∀ R ∈ gaussianOuterSlice 1 1 0 (1 / 2) α β,
        weightedSumRate 0 1 1 R ≤ weightedSumRate 0 1 1 (outerOptPointLt 1 1 0 1) := by
    intro α hα β _ R hR; rw [hval]; have := hα.1
    linarith [outerSlice_b_zero_wsr_le hR,
      Real.log_le_log (by positivity : (0 : ℝ) < 1 + α) (by linarith [hα.2] : 1 + α ≤ 2)]
  have h_uniq : ∀ α ∈ Set.Ico (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∀ R ∈ gaussianOuterSlice 1 1 0 (1 / 2) α β,
        weightedSumRate 0 1 1 R < weightedSumRate 0 1 1 (outerOptPointLt 1 1 0 1) := by
    intro α hα β _ R hR; rw [hval]; have := hα.1
    linarith [outerSlice_b_zero_wsr_le hR,
      Real.log_lt_log (by positivity : (0 : ℝ) < 1 + α) (by linarith [hα.2] : 1 + α < 2)]
  have h_inner_wsr : ∀ R ∈ gaussianInnerBaseRegion 1 1 (1 / 2) 0,
      weightedSumRate 0 1 1 R ≤ (2⁻¹ : ℝ) * Real.log (9 / 8) + (2⁻¹ : ℝ) * Real.log 2 := by
    intro R hR; rw [weightedSumRate_def]
    refine linear_le_on_innerBaseRegion (fun α hα β hβ r hr ↦ ?_) R hR
    rw [mem_gaussianInnerSlice_iff] at hr; rcases hr with ⟨_, _, _, _, _, hR1C, hR2⟩
    have : 0 ≤ β := hβ.1; have : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2; have := hα.1
    have hd : 0 < 1 + (1 / 2 : ℝ) ^ 2 * β * 1 + 1 +
        2 * (1 / 2) * Real.sqrt (β * (1 - α) * 1 * 1) := by positivity
    have h1 : achievableR1CogBound 1 1 (1 / 2) α β ≤ (2⁻¹ : ℝ) * Real.log (9 / 8) := by
      rw [achievableR1CogBound_def]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.log_le_log (by positivity); rw [one_add_div hd.ne', div_le_iff₀ hd]
      linarith [Real.sqrt_nonneg (β * (1 - α) * 1 * 1)]
    have h2 : gaussianOuterR2Bound 1 α ≤ (2⁻¹ : ℝ) * Real.log 2 := by
      rw [gaussianOuterR2Bound_def]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith [hα.2]))
        (by positivity)
    linarith
  have hlog_lt : Real.log (9 / 8) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have h_in_le := csSup_achievableRegion_le (a := 1 / 2) (b := 0) (μ := 1 / 2)
    (μ₀ := 0) (μ₁ := 1) (μ₂ := 1) zero_le_one zero_le_one (by norm_num) le_rfl
    (fun R hR ↦ h_inner_wsr R hR.1)
  have h_out_ge := le_csSup_outerRegion_of_slice_bound _ h_max h_pt_out
  have h_strict : sSup (weightedSumRate 0 1 1 '' gaussianAchievableRegion 1 1 (1 / 2) 0 (1 / 2)) <
      sSup (weightedSumRate 0 1 1 '' gaussianOuterRegion 1 1 0 (1 / 2)) := by linarith
  exact ⟨⟨le_rfl, zero_lt_one⟩, by norm_num, h_pt_slice, h_max, h_uniq, h_pt_out,
    fun hmem ↦ by linarith [h_inner_wsr _ hmem.1], h_strict,
    by rw [isSumOptimalRegion_iff]; exact h_strict.ne⟩
/-- **Repaired Lemma 7** (`ISIT_ver.tex:518-520`): when $0 \le \mu_0 \le \mu_1$, $\mu_2 \ge 0$, and
$\frac{P_1}{1 + b^2 P_2} \le \frac{a^2 P_1}{1 + P_2}$, setting $\alpha = 1, \beta = 0$ places
`outerOptPointLt P₁ P₂ b 1` in $\mathcal{R}_{in}$, achieving sum optimality when $\alpha^o = 1$. -/
theorem lemma7_repaired_sum_optimal {P₁ P₂ a b μ μ₀ μ₁ μ₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb : 0 ≤ b) (hμ₁ : 0 ≤ μ₁) (hμ₀₁ : μ₀ ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hStrong : P₁ / (1 + b ^ 2 * P₂) ≤ a ^ 2 * P₁ / (1 + P₂))
    (hα1_opt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      weightedSumRate μ₀ μ₁ μ₂ (outerOptPointLt P₁ P₂ b α) ≤
        weightedSumRate μ₀ μ₁ μ₂ (outerOptPointLt P₁ P₂ b 1)) :
    outerOptPointLt P₁ P₂ b 1 ∈ gaussianInnerSlice P₁ P₂ a b 1 0 ∧
    outerOptPointLt P₁ P₂ b 1 ∈ gaussianAchievableRegion P₁ P₂ a b μ ∧
    IsSumOptimalRegion P₁ P₂ a b μ μ₀ μ₁ μ₂ := by
  have hS := gaussianOuterSumBound_nonneg hP₁ hP₂ hb ⟨zero_le_one, le_rfl⟩ (β := 1)
  have hR2 := gaussianOuterR2Bound_nonneg hP₂ zero_le_one
  have h_sum_eq_legit : gaussianOuterSumBound P₁ P₂ b 1 1 = achievableR1LegitBound P₁ P₂ b 1 0 := by
    rw [gaussianOuterSumBound_def, achievableR1LegitBound_def]; simp [sub_self]
  have h_legit_le_cog : achievableR1LegitBound P₁ P₂ b 1 0 ≤ achievableR1CogBound P₁ P₂ a 1 0 := by
    rw [achievableR1LegitBound_def, achievableR1CogBound_def]
    simp only [sub_zero, one_mul, mul_one, zero_mul, sub_self, mul_zero, Real.sqrt_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by positivity)
  have h_in_slice : outerOptPointLt P₁ P₂ b 1 ∈ gaussianInnerSlice P₁ P₂ a b 1 0 := by
    rw [mem_gaussianInnerSlice_iff, outerOptPointLt_def]
    exact ⟨le_rfl, hS, hR2, gaussianOuterR0Bound_nonneg hP₁ hP₂ hb ⟨zero_le_one, le_rfl⟩ le_rfl,
      h_sum_eq_legit.le, h_sum_eq_legit.le.trans h_legit_le_cog, le_rfl⟩
  have h_ach : outerOptPointLt P₁ P₂ b 1 ∈ gaussianAchievableRegion P₁ P₂ a b μ :=
    gaussianInnerSlice_inter_subset_achievableRegion ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
      ⟨h_in_slice, by rw [outerOptPointLt_def]; simpa using hS⟩
  refine ⟨h_in_slice, h_ach, ?_⟩; rw [isSumOptimalRegion_iff]
  have h_out_upper := weightedSumRate_le_on_outerRegion (fun α hα _ hβ r hr ↦
    ((outerOptPointLt_isGreatest_on_slice (μ := μ) hP₁ hP₂ hb hα hμ₁ hμ₀₁ hμ₂).2 r
      (lemma5_outerSlice_subset_beta_one hP₁ hP₂ hb hα hβ hr)).trans (hα1_opt α hα))
  have h_out_bdd : BddAbove (weightedSumRate μ₀ μ₁ μ₂ '' gaussianOuterRegion P₁ P₂ b μ) :=
    ⟨_, by rintro _ ⟨R, hR, rfl⟩; exact h_out_upper R hR⟩
  have h_in_bdd := h_out_bdd.mono (Set.image_mono
    (gaussianAchievableRegion_subset_gaussianOuterRegion (a := a) hP₁ hP₂ hb))
  refine le_antisymm (csSup_le_csSup h_out_bdd ⟨_, ⟨_, h_ach, rfl⟩⟩
    (Set.image_mono (gaussianAchievableRegion_subset_gaussianOuterRegion (a := a) hP₁ hP₂ hb))) ?_
  apply le_trans _ (le_csSup h_in_bdd ⟨_, h_ach, rfl⟩)
  exact csSup_le ⟨_, ⟨_, gaussianAchievableRegion_subset_gaussianOuterRegion (a := a) hP₁ hP₂ hb
    h_ach, rfl⟩⟩ (by rintro _ ⟨R, hR, rfl⟩; exact h_out_upper R hR)
/-- Non-vacuity witness for `lemma7_repaired_sum_optimal` at $P_1 = 1, P_2 = 1, b = 0, a = 2,
\mu = 1/2, (\mu_0, \mu_1, \mu_2) = (0, 1, 1)$: all hypotheses hold jointly and
`IsSumOptimalRegion` holds. -/
theorem lemma7_repaired_nonvacuous_witness :
    (1 : ℝ) / (1 + 0 ^ 2 * 1) ≤ 2 ^ 2 * 1 / (1 + 1) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      weightedSumRate 0 1 1 (outerOptPointLt 1 1 0 α) ≤
        weightedSumRate 0 1 1 (outerOptPointLt 1 1 0 1)) ∧
    outerOptPointLt 1 1 0 1 ∈ gaussianInnerSlice 1 1 2 0 1 0 ∧
    outerOptPointLt 1 1 0 1 ∈ gaussianAchievableRegion 1 1 2 0 (1 / 2) ∧
    IsSumOptimalRegion 1 1 2 0 (1 / 2) 0 1 1 := by
  have hStrong : (1 : ℝ) / (1 + 0 ^ 2 * 1) ≤ 2 ^ 2 * 1 / (1 + 1) := by norm_num
  have hα1 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      weightedSumRate 0 1 1 (outerOptPointLt 1 1 0 α) ≤
        weightedSumRate 0 1 1 (outerOptPointLt 1 1 0 1) :=
    fun α hα ↦ lemma7_weak_cross_gain_counterexample.2.2.2.1 α hα 1 ⟨zero_le_one, le_rfl⟩ _
      (outerOptPointLt_isGreatest_on_slice zero_le_one zero_le_one le_rfl hα zero_le_one
        zero_le_one zero_le_one).1
  exact ⟨hStrong, hα1, lemma7_repaired_sum_optimal zero_le_one zero_le_one le_rfl zero_le_one
    zero_le_one zero_le_one hStrong hα1⟩

end Papers.arxiv_0812_4985

end
