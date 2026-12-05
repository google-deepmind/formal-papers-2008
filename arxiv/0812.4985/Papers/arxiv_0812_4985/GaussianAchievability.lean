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

public import Papers.arxiv_0812_4985.GaussianAchievabilityErrors
public import Papers.arxiv_0812_4985.AchievableRegion

/-!
# Operational Achievability of the Inner Rate Region (Theorem 3)

Formalizes **Theorem 3** (`\label{thm : achievable region}`, `ISIT_ver.tex:373-425`) of
G. Chung, S. Sridharan, S. Vishwanath, and C. S. Hwang, *"On the Capacity of Partially Cognitive
Radios"*, `arXiv:0812.4985v1`, showing that every rate triple in $\mathcal{R}_{in}$ is
operationally achievable in the Gaussian partially cognitive radio channel
(`gaussianCapacityRegion`) under standard Lean axioms.

## Main declarations

- **Single-slice operational achievability**:
  `gaussianInnerSlice_subset_gaussianBaseCapacityRegion`.
- **Full unconstrained inner region achievability**:
  `gaussianInnerBaseRegion_subset_gaussianBaseCapacityRegion`.
- **Theorem 3 (`ISIT_ver.tex:373-425`)**: `theorem3_gaussian_achievable_region`.
- **Non-vacuity witness**: `theorem3_nonvacuous_witness`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0812_4985

/-! ### 1. Parameterized Codebook Family on a Single Inner Slice -/

section SliceAchievability

private def sliceBaseParams (P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ) : CodeParams :=
  { P₁ := P₁, P₂ := P₂, a := a, b := b,
    s₁₀ := Real.sqrt ((1 - t) * β * P₁),
    s₁₁ := Real.sqrt ((1 - t) * (1 - β) * P₁),
    s₂₀ := Real.sqrt ((1 - t) * (1 - α) * P₂),
    Q := if r₂ = 0 then 0 else (1 - t) * α * P₂,
    r₀ := r₀, r₁ := r₁, r₂ := r₂, δ := t ^ 2, δ₀ := t ^ 2,
    A₁₁ := 0, B₁₁ := 0, A₁₀ := 0, B₁₀ := 0, A₂₁ := 0, B₂₁ := 0, A_u := 0, B_u := 0 }

private def sliceCodeParams (P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ) : CodeParams :=
  let p₀ := sliceBaseParams P₁ P₂ a b α β r₀ r₁ r₂ t
  { p₀ with
    A₁₁ := p₀.σ₁₁sq + (|p₀.g₀| + |b| + 1) ^ 2 * t ^ 2
    B₁₁ := p₀.V₁ - (|p₀.g₀| + |p₀.s₁₁| + |b| + 1) ^ 2 * t ^ 2
    A₁₀ := p₀.σ₁₀sq + (|b| + 1) ^ 2 * t ^ 2
    B₁₀ := p₀.σ₁₁sq - (|p₀.g₀| + |b| + 1) ^ 2 * t ^ 2
    A₂₁ := p₀.V_y + (|p₀.lam| + 2) ^ 2 * t ^ 2
    B₂₁ := p₀.V₂ - (|p₀.lam| + |a * p₀.s₁₁| + 2) ^ 2 * t ^ 2
    A_u := p₀.g_u + (|(1 - p₀.g_u * p₀.γ) * p₀.lam| + |1 - p₀.g_u| + 1) ^ 2 * t ^ 2
    B_u := p₀.V_y - (|p₀.lam| + 2) ^ 2 * t ^ 2 }

private theorem sliceCodeParams_Q_eq_zero {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ} (hr₂ : r₂ = 0) :
    (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).Q = 0 := by
  simp [sliceCodeParams, sliceBaseParams, hr₂]

private theorem sliceCodeParams_Q_pos {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₂ : 0 ≤ P₂) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr₂_nn : 0 ≤ r₂)
    (hR2 : r₂ ≤ gaussianOuterR2Bound P₂ α) (hr₂ : r₂ ≠ 0) (ht : t < 1) :
    0 < (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).Q := by
  have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_nn (Ne.symm hr₂)
  have hα_pos : 0 < α := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle hα.1, gaussianOuterR2Bound_def] at hR2
    simp only [zero_mul, add_zero, Real.log_one, mul_zero] at hR2; linarith
  have hP₂_pos : 0 < P₂ := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle hP₂, gaussianOuterR2Bound_def] at hR2
    simp only [mul_zero, add_zero, Real.log_one] at hR2; linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  dsimp only [sliceCodeParams, sliceBaseParams]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr₂]; positivity

private theorem sliceCodeParams_s₁₀_sq {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₁ : 0 ≤ P₁) (hβ : 0 ≤ β) (ht : t ≤ 1) :
    (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).s₁₀ ^ 2 = (1 - t) * β * P₁ := by
  have : 0 ≤ 1 - t := sub_nonneg.mpr ht; exact Real.sq_sqrt (by positivity)

private theorem sliceCodeParams_s₁₁_sq {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₁ : 0 ≤ P₁) (hβ : β ≤ 1) (ht : t ≤ 1) :
    (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).s₁₁ ^ 2 = (1 - t) * (1 - β) * P₁ := by
  have : 0 ≤ 1 - t := sub_nonneg.mpr ht; have : 0 ≤ 1 - β := sub_nonneg.mpr hβ
  exact Real.sq_sqrt (by positivity)

private theorem sliceCodeParams_s₂₀_sq {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₂ : 0 ≤ P₂) (hα : α ≤ 1) (ht : t ≤ 1) :
    (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).s₂₀ ^ 2 = (1 - t) * (1 - α) * P₂ := by
  have : 0 ≤ 1 - t := sub_nonneg.mpr ht; have : 0 ≤ 1 - α := sub_nonneg.mpr hα
  exact Real.sq_sqrt (by positivity)

private theorem sliceCodeParams_s₁₀_mul_s₂₀ {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₁ : 0 ≤ P₁) (hα : α ≤ 1) (hβ : 0 ≤ β) (ht : t ≤ 1) :
    (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).s₁₀ *
      (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).s₂₀ =
      (1 - t) * Real.sqrt (β * (1 - α) * P₁ * P₂) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht; have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  dsimp only [sliceCodeParams, sliceBaseParams]
  rw [← Real.sqrt_mul (by positivity),
    show (1 - t) * β * P₁ * ((1 - t) * (1 - α) * P₂) =
      (1 - t) ^ 2 * (β * (1 - α) * P₁ * P₂) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1t]

private theorem sliceCodeParams_g₀_sq {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hα : α ≤ 1) (hβ : 0 ≤ β) (ht : t ≤ 1) :
    (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).g₀ ^ 2 = (1 - t) * (β * P₁ + b ^ 2 * (1 - α) * P₂ +
      2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) := by
  set p := sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t
  have h1 : p.g₀ ^ 2 = p.s₁₀ ^ 2 + b ^ 2 * p.s₂₀ ^ 2 + 2 * b * (p.s₁₀ * p.s₂₀) := by
    rw [p.g₀_def]; change (p.s₁₀ + b * p.s₂₀) ^ 2 = _; ring
  rw [h1, sliceCodeParams_s₁₀_sq hP₁ hβ ht, sliceCodeParams_s₂₀_sq hP₂ hα ht,
    sliceCodeParams_s₁₀_mul_s₂₀ hP₁ hα hβ ht]; ring

private theorem sliceCodeParams_lam_sq {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hα : α ≤ 1) (hβ : 0 ≤ β) (ht : t ≤ 1) :
    (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).lam ^ 2 = (1 - t) * (a ^ 2 * β * P₁ + (1 - α) * P₂ +
      2 * a * Real.sqrt (β * (1 - α) * P₁ * P₂)) := by
  set p := sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t
  have h1 : p.lam ^ 2 = a ^ 2 * p.s₁₀ ^ 2 + p.s₂₀ ^ 2 + 2 * a * (p.s₁₀ * p.s₂₀) := by
    rw [p.lam_def]; change (a * p.s₁₀ + p.s₂₀) ^ 2 = _; ring
  rw [h1, sliceCodeParams_s₁₀_sq hP₁ hβ ht, sliceCodeParams_s₂₀_sq hP₂ hα ht,
    sliceCodeParams_s₁₀_mul_s₂₀ hP₁ hα hβ ht]; ring

private theorem sliceCodeParams_g₀_ne {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hα : α ≤ 1) (hβ : 0 ≤ β) (hr₀_nn : 0 ≤ r₀)
    (hR0 : r₀ ≤ gaussianOuterR0Bound P₁ P₂ b α β) (hr₀ : r₀ ≠ 0) (ht : t < 1) :
    (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).g₀ ≠ 0 := by
  intro hg0
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nn (Ne.symm hr₀)
  have hsq : (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).g₀ ^ 2 = 0 := by rw [hg0]; ring
  rw [sliceCodeParams_g₀_sq hP₁ hP₂ hα hβ ht.le] at hsq
  have hnum : β * P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂) = 0 :=
    (mul_eq_zero.mp hsq).resolve_left (sub_pos.mpr ht).ne'
  rw [gaussianOuterR0Bound_def, hnum] at hR0
  simp only [zero_div, add_zero, Real.log_one, mul_zero] at hR0; linarith

private theorem sliceCodeParams_a_s₁₁_ne {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₁ : 0 ≤ P₁) (hβ : β ≤ 1) (hr₁_nn : 0 ≤ r₁)
    (hR1C : r₁ ≤ achievableR1CogBound P₁ P₂ a α β) (hr₁ : r₁ ≠ 0) (ht : t < 1) :
    (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).a *
      (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).s₁₁ ≠ 0 := by
  intro has
  have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_nn (Ne.symm hr₁)
  have has' : a * (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).s₁₁ = 0 := has
  have hsq : a ^ 2 * (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).s₁₁ ^ 2 = 0 := by
    rw [show a ^ 2 * (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).s₁₁ ^ 2 =
      (a * (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).s₁₁) ^ 2 by ring, has']; ring
  rw [sliceCodeParams_s₁₁_sq hP₁ hβ ht.le] at hsq
  have hnum : a ^ 2 * (1 - β) * P₁ = 0 :=
    (mul_eq_zero.mp (by linear_combination hsq :
      (1 - t) * (a ^ 2 * (1 - β) * P₁) = 0)).resolve_left (sub_pos.mpr ht).ne'
  rw [achievableR1CogBound_def, hnum] at hR1C
  simp only [zero_div, add_zero, Real.log_one, mul_zero] at hR1C; linarith

private theorem sliceCodeParams_pow1 {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₁ : 0 ≤ P₁) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (ht0 : 0 ≤ t) (ht12 : t ≤ 1 / 2) :
    let p := sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t
    p.s₁₀ ^ 2 + p.s₁₁ ^ 2 + (|p.s₁₀| + |p.s₁₁|) ^ 2 * max p.δ p.δ₀ ≤ p.P₁ := by
  intro p
  have ht1 : t ≤ 1 := by linarith
  have hs10 := sliceCodeParams_s₁₀_sq (P₂ := P₂) (a := a) (b := b) (α := α) (r₀ := r₀)
    (r₁ := r₁) (r₂ := r₂) hP₁ hβ.1 ht1
  have hs11 := sliceCodeParams_s₁₁_sq (P₂ := P₂) (a := a) (b := b) (α := α) (r₀ := r₀)
    (r₁ := r₁) (r₂ := r₂) hP₁ hβ.2 ht1
  have habs : (|p.s₁₀| + |p.s₁₁|) ^ 2 ≤ 2 * (p.s₁₀ ^ 2 + p.s₁₁ ^ 2) := by
    nlinarith [sq_nonneg (|p.s₁₀| - |p.s₁₁|), sq_abs p.s₁₀, sq_abs p.s₁₁]
  have h2t : 2 * (1 - t) * t ^ 2 ≤ t := by nlinarith
  change p.s₁₀ ^ 2 + p.s₁₁ ^ 2 + (|p.s₁₀| + |p.s₁₁|) ^ 2 * max (t ^ 2) (t ^ 2) ≤ P₁
  rw [max_self]
  have hsum : p.s₁₀ ^ 2 + p.s₁₁ ^ 2 = (1 - t) * P₁ := by rw [hs10, hs11]; ring
  nlinarith [sq_nonneg t]

private theorem sliceCodeParams_pow2 {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₂ : 0 ≤ P₂) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr₂_nn : 0 ≤ r₂)
    (hR2 : r₂ ≤ gaussianOuterR2Bound P₂ α) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht_pow2 : P₂ ≠ 0 → t ≤ P₂ / (Real.sqrt P₂ + 1) ^ 2) :
    let p := sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t
    (p.r₂ = 0 ∧ p.s₂₀ = 0) ∨ p.s₂₀ ^ 2 + p.Q + (|p.s₂₀| + 1) ^ 2 * max p.δ p.δ₀ ≤ p.P₂ := by
  intro p
  by_cases hP20 : P₂ = 0
  · left
    have hr2_le0 : r₂ ≤ 0 := by simpa [hP20, gaussianOuterR2Bound_def] using hR2
    exact ⟨le_antisymm hr2_le0 hr₂_nn, by simp [p, sliceCodeParams, sliceBaseParams, hP20]⟩
  · right
    have hP2_pos : 0 < P₂ := lt_of_le_of_ne hP₂ (Ne.symm hP20)
    have hs20_nn : 0 ≤ p.s₂₀ := Real.sqrt_nonneg _
    have hs20_sq : p.s₂₀ ^ 2 = (1 - t) * (1 - α) * P₂ := sliceCodeParams_s₂₀_sq hP₂ hα.2 ht1
    have hQ_le : p.Q ≤ (1 - t) * α * P₂ := by
      dsimp only [p, sliceCodeParams, sliceBaseParams]; split_ifs
      · have : 0 ≤ 1 - t := sub_nonneg.mpr ht1; have := hα.1; positivity
      · exact le_rfl
    have hs20_le : p.s₂₀ ≤ Real.sqrt P₂ := by
      apply Real.sqrt_le_sqrt
      have hprod : (1 - t) * (1 - α) ≤ 1 * 1 :=
        mul_le_mul (by linarith) (by linarith [hα.1]) (sub_nonneg.mpr hα.2) zero_le_one
      nlinarith
    have habs1 : (|p.s₂₀| + 1) ^ 2 ≤ (Real.sqrt P₂ + 1) ^ 2 := by
      rw [abs_of_nonneg hs20_nn]; gcongr
    have hden_pos : 0 < (Real.sqrt P₂ + 1) ^ 2 := by positivity
    have ht_mul : (Real.sqrt P₂ + 1) ^ 2 * t ≤ P₂ := by
      rw [mul_comm]; exact (le_div_iff₀ hden_pos).mp (ht_pow2 hP20)
    have ht2_mul : (|p.s₂₀| + 1) ^ 2 * t ^ 2 ≤ t * P₂ := by
      calc (|p.s₂₀| + 1) ^ 2 * t ^ 2 ≤ (Real.sqrt P₂ + 1) ^ 2 * t ^ 2 := by gcongr
        _ = ((Real.sqrt P₂ + 1) ^ 2 * t) * t := by ring
        _ ≤ P₂ * t := by gcongr
        _ = t * P₂ := by ring
    change p.s₂₀ ^ 2 + p.Q + (|p.s₂₀| + 1) ^ 2 * max (t ^ 2) (t ^ 2) ≤ P₂
    rw [max_self]; linarith

private theorem lt_of_pos_of_half_log_div_pos {A B x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : 0 ≤ x) (hlt : x < 2⁻¹ * Real.log (B / A)) : A < B := by
  exact (one_lt_div hA).mp ((Real.log_pos_iff (div_pos hB hA).le).mp (by linarith))

private theorem sliceCodeParams_margins {P₁ P₂ a b α β r₀ r₁ r₂ t : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hr₀_nn : 0 ≤ r₀) (hr₁_nn : 0 ≤ r₁) (hr₂_nn : 0 ≤ r₂)
    (hR0 : r₀ ≤ gaussianOuterR0Bound P₁ P₂ b α β)
    (hR1C : r₁ ≤ achievableR1CogBound P₁ P₂ a α β)
    (hR2 : r₂ ≤ gaussianOuterR2Bound P₂ α)
    (ht0 : 0 < t) (ht12 : t ≤ 1 / 2)
    (ht_pow2 : P₂ ≠ 0 → t ≤ P₂ / (Real.sqrt P₂ + 1) ^ 2)
    (hB₁₁ : 0 < (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).B₁₁)
    (hB₁₀ : 0 < (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).B₁₀)
    (hB₂₁ : 0 < (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).B₂₁)
    (hB_u : r₂ ≠ 0 → 0 < (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).B_u)
    (hR₀_lt : r₀ ≠ 0 → r₀ < 2⁻¹ * Real.log ((sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).B₁₀ /
      (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).A₁₀))
    (hR₁_1_lt : r₁ ≠ 0 → r₁ < 2⁻¹ * Real.log ((sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).B₁₁ /
      (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).A₁₁))
    (hR₁_2_lt : r₁ ≠ 0 → r₁ < 2⁻¹ * Real.log ((sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).B₂₁ /
      (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).A₂₁))
    (hR₂_lt : r₂ ≠ 0 → r₂ + 2⁻¹ * Real.log ((sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).v_u /
        (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).Q) +
      costaCoverConst (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).Q
        (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).γ
        (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).lam *
        ((sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).δ +
          (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).δ₀) <
      2⁻¹ * Real.log ((sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).B_u /
        (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).A_u)) :
    (sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t).Margins := by
  set p₀ := sliceBaseParams P₁ P₂ a b α β r₀ r₁ r₂ t
  set p := sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t
  have ht1 : t < 1 := by linarith
  have hQ_nn : 0 ≤ p.Q := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]; split_ifs
    · exact le_rfl
    · have := hα.1; have := sub_pos.mpr ht1; positivity
  have hQ₀_nn : 0 ≤ p₀.Q := hQ_nn
  have hQpos : p.r₂ ≠ 0 → 0 < p.Q := fun hr2 ↦ sliceCodeParams_Q_pos hP₂ hα hr₂_nn hR2 hr2 ht1
  have hA11 : 0 < p.A₁₁ := by dsimp only [p, sliceCodeParams]; rw [CodeParams.σ₁₁sq_def]; positivity
  have hA10 : 0 < p.A₁₀ := by dsimp only [p, sliceCodeParams]; rw [CodeParams.σ₁₀sq_def]; positivity
  have hA21 : 0 < p.A₂₁ := by dsimp only [p, sliceCodeParams]; rw [CodeParams.V_y_def]; positivity
  have hAu : p.r₂ ≠ 0 → 0 < p.A_u := fun hr2 ↦ by
    have hQp₀ : 0 < p₀.Q := hQpos hr2
    have hgu₀ := (costa_mmse_identities (lam := p₀.lam) hQp₀).2.2.2.1
    rw [← p₀.γ_def, ← p₀.V_y_def, ← p₀.v_u_def, ← p₀.g_u_def] at hgu₀
    dsimp only [p, sliceCodeParams]; positivity
  exact
    { hP₁ := hP₁, hP₂ := hP₂, hs₁₀ := Real.sqrt_nonneg _, hs₁₁ := Real.sqrt_nonneg _,
      hs₂₀ := Real.sqrt_nonneg _, hQ := hQ_nn, hr₀ := hr₀_nn, hr₁ := hr₁_nn, hr₂ := hr₂_nn,
      hδ := sq_pos_of_pos ht0, hδ₀ := sq_pos_of_pos ht0, hQ0 := sliceCodeParams_Q_eq_zero,
      hQpos := hQpos,
      hs₁₁_pos := fun hr1 ↦
        right_ne_zero_of_mul (sliceCodeParams_a_s₁₁_ne hP₁ hβ.2 hr₁_nn hR1C hr1 ht1),
      ha_s₁₁_pos := fun hr1 ↦ sliceCodeParams_a_s₁₁_ne hP₁ hβ.2 hr₁_nn hR1C hr1 ht1,
      hg₀_ne := fun hr0 ↦ sliceCodeParams_g₀_ne hP₁ hP₂ hα.2 hβ.1 hr₀_nn hR0 hr0 ht1,
      hpow1 := sliceCodeParams_pow1 hP₁ hβ ht0.le ht12,
      hpow2 := sliceCodeParams_pow2 hP₂ hα hr₂_nn hR2 ht0.le ht1.le ht_pow2,
      hA₁₁ := hA11, hAB₁₁ :=
        fun hr1 ↦ lt_of_pos_of_half_log_div_pos hA11 hB₁₁ hr₁_nn (hR₁_1_lt hr1),
      hA₁₁_hi := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [CodeParams.σ₁₁sq_def, CodeParams.g₀_def, max_self]; exact le_rfl,
      hB₁₁_lo := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [CodeParams.V₁_def, CodeParams.σ₁₁sq_def, CodeParams.g₀_def,
          max_self]; exact le_rfl,
      hA₁₀ := hA10, hAB₁₀ := fun hr0 ↦ lt_of_pos_of_half_log_div_pos hA10 hB₁₀ hr₀_nn (hR₀_lt hr0),
      hA₁₀_hi := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [CodeParams.σ₁₀sq_def, max_self]; exact le_rfl,
      hB₁₀_lo := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [CodeParams.σ₁₁sq_def, CodeParams.g₀_def, max_self]; exact le_rfl,
      hA₂₁ := hA21, hAB₂₁ :=
        fun hr1 ↦ lt_of_pos_of_half_log_div_pos hA21 hB₂₁ hr₁_nn (hR₁_2_lt hr1),
      hA₂₁_hi := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [CodeParams.V_y_def, CodeParams.lam_def, max_self]; exact le_rfl,
      hB₂₁_lo := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [CodeParams.V₂_def, CodeParams.V_y_def, CodeParams.lam_def,
          max_self]; exact le_rfl,
      hA_u := hAu,
      hAB_u := fun hr2 ↦ by
        have hQp := hQpos hr2
        have hvu_ge : p.Q ≤ p.v_u := by
          rw [p.v_u_def]; linarith [mul_nonneg (sq_nonneg p.γ) (sq_nonneg p.lam)]
        have hlog_vu : 0 ≤ Real.log (p.v_u / p.Q) :=
          Real.log_nonneg ((one_le_div hQp).mpr hvu_ge)
        have hK_nn : 0 ≤ costaCoverConst p.Q p.γ p.lam * (p.δ + p.δ₀) := by
          dsimp only [p, sliceCodeParams, sliceBaseParams]
          exact mul_nonneg (costaCoverConst_pos hQp _ _).le (by positivity)
        exact lt_of_pos_of_half_log_div_pos (hAu hr2) (hB_u hr2) le_rfl (by linarith [hR₂_lt hr2]),
      hA_u_hi := fun _ ↦ by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [CodeParams.g_u_def, CodeParams.V_y_def, CodeParams.v_u_def,
          CodeParams.γ_def, CodeParams.lam_def, max_self]; exact le_rfl,
      hB_u_lo := fun _ ↦ by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [CodeParams.V_y_def, CodeParams.lam_def, max_self]; exact le_rfl }

private theorem half_log_one_add_div_le {num den₁ den₂ : ℝ} (hnum : 0 ≤ num)
    (hden₁ : 0 < den₁) (hle : den₁ ≤ den₂) :
    2⁻¹ * Real.log (1 + num / den₂) ≤ 2⁻¹ * Real.log ((den₁ + num) / den₁) := by
  have hden₂ : 0 < den₂ := hden₁.trans_le hle
  have hdiv : num / den₂ ≤ num / den₁ := div_le_div_of_nonneg_left hnum hden₁ hle
  have hrat : 1 + num / den₂ ≤ (den₁ + num) / den₁ := by rw [← one_add_div hden₁.ne']; linarith
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hrat) (by positivity)

private theorem eventually_rate_lt {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hA0 : 0 < A 0) (hB0 : 0 < B 0) {r bound : ℝ} (hr : r ≠ 0 → r < bound)
    (hle : bound ≤ 2⁻¹ * Real.log (B 0 / A 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), r ≠ 0 → r < 2⁻¹ * Real.log (B t / A t) := by
  by_cases h : r = 0
  · exact Eventually.of_forall fun _ h0 ↦ absurd h h0
  · exact ((continuous_const.continuousAt.mul ((hB.continuousAt.div hA.continuousAt hA0.ne').log
      (div_pos hB0 hA0).ne')).tendsto).eventually (Ioi_mem_nhds ((hr h).trans_le hle)) |>.mono
      fun _ hlt _ ↦ hlt

@[fun_prop]
private theorem continuous_sliceQ (P₂ α r₂ : ℝ) :
    Continuous (fun t : ℝ ↦ if r₂ = 0 then 0 else (1 - t) * α * P₂) := by
  by_cases h : r₂ = 0
  · simp only [h, ↓reduceIte]; exact continuous_const
  · simp only [h, ↓reduceIte]; fun_prop

private theorem exists_sliceCodeParams_achievable {P₁ P₂ a b α β r₀ r₁ r₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hr₀_nn : 0 ≤ r₀) (hr₁_nn : 0 ≤ r₁) (hr₂_nn : 0 ≤ r₂)
    (hR0 : r₀ ≠ 0 → r₀ < gaussianOuterR0Bound P₁ P₂ b α β)
    (hR1L : r₁ ≠ 0 → r₁ < achievableR1LegitBound P₁ P₂ b α β)
    (hR1C : r₁ ≠ 0 → r₁ < achievableR1CogBound P₁ P₂ a α β)
    (hR2 : r₂ ≠ 0 → r₂ < gaussianOuterR2Bound P₂ α) :
    IsAchievableGaussianBaseRate P₁ P₂ a b (r₀, r₁, r₂) := by
  let p : ℝ → CodeParams := fun t ↦ sliceCodeParams P₁ P₂ a b α β r₀ r₁ r₂ t
  have hg0_0 : (p 0).g₀ ^ 2 =
      β * P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂) := by
    rw [sliceCodeParams_g₀_sq hP₁ hP₂ hα.2 hβ.1 zero_le_one, sub_zero, one_mul]
  have hlam_0 : (p 0).lam ^ 2 =
      a ^ 2 * β * P₁ + (1 - α) * P₂ + 2 * a * Real.sqrt (β * (1 - α) * P₁ * P₂) := by
    rw [sliceCodeParams_lam_sq hP₁ hP₂ hα.2 hβ.1 zero_le_one, sub_zero, one_mul]
  have hs11_0 : (p 0).s₁₁ ^ 2 = (1 - β) * P₁ := by
    rw [sliceCodeParams_s₁₁_sq hP₁ hβ.2 zero_le_one, sub_zero, one_mul]
  have hR0_le : r₀ ≤ gaussianOuterR0Bound P₁ P₂ b α β := by
    by_cases h : r₀ = 0
    · rw [h, gaussianOuterR0Bound_def, ← hg0_0]; have := hα.1
      exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · exact (hR0 h).le
  have hR1C_le : r₁ ≤ achievableR1CogBound P₁ P₂ a α β := by
    by_cases h : r₁ = 0
    · rw [h, achievableR1CogBound_def]
      have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
      have hden_ge : 0 ≤ 1 + a ^ 2 * β * P₁ + P₂ + 2 * a * Real.sqrt (β * (1 - α) * P₁ * P₂) := by
        have := hα.1; nlinarith [sq_nonneg (p 0).lam, hlam_0]
      exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · exact (hR1C h).le
  have hR2_le : r₂ ≤ gaussianOuterR2Bound P₂ α := by
    by_cases h : r₂ = 0
    · rw [h, gaussianOuterR2Bound_def]; have := hα.1
      exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · exact (hR2 h).le
  have hA11 : Continuous (fun t ↦ (p t).A₁₁) := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.σ₁₁sq_def, CodeParams.g₀_def]; fun_prop
  have hB11 : Continuous (fun t ↦ (p t).B₁₁) := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.V₁_def, CodeParams.σ₁₁sq_def, CodeParams.g₀_def]; fun_prop
  have hA10 : Continuous (fun t ↦ (p t).A₁₀) := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]; simp only [CodeParams.σ₁₀sq_def]; fun_prop
  have hB10 : Continuous (fun t ↦ (p t).B₁₀) := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.σ₁₁sq_def, CodeParams.g₀_def]; fun_prop
  have hA21 : Continuous (fun t ↦ (p t).A₂₁) := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.V_y_def, CodeParams.lam_def]; fun_prop
  have hB21 : Continuous (fun t ↦ (p t).B₂₁) := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.V₂_def, CodeParams.V_y_def, CodeParams.lam_def]; fun_prop
  have hBu : Continuous (fun t ↦ (p t).B_u) := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.V_y_def, CodeParams.lam_def]; fun_prop
  have hQ0_nn : 0 ≤ (p 0).Q := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]; split_ifs
    · exact le_rfl
    · have := hα.1; positivity
  have hQ0_le : (p 0).Q ≤ α * P₂ := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]; split_ifs
    · exact mul_nonneg hα.1 hP₂
    · linarith
  have hA10_0_eq : (p 0).A₁₀ = 1 + b ^ 2 * (p 0).Q := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]; simp only [CodeParams.σ₁₀sq_def]; ring
  have hB10_0_eq : (p 0).B₁₀ = 1 + b ^ 2 * (p 0).Q + (p 0).g₀ ^ 2 := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.σ₁₁sq_def, CodeParams.g₀_def]; ring
  have hA11_0_eq : (p 0).A₁₁ = 1 + (p 0).g₀ ^ 2 + b ^ 2 * (p 0).Q := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.σ₁₁sq_def, CodeParams.g₀_def]; ring
  have hB11_0_eq : (p 0).B₁₁ = 1 + (p 0).g₀ ^ 2 + b ^ 2 * (p 0).Q + (p 0).s₁₁ ^ 2 := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.V₁_def, CodeParams.σ₁₁sq_def, CodeParams.g₀_def]; ring
  have hA21_0_eq : (p 0).A₂₁ = (p 0).Q + 1 + (p 0).lam ^ 2 := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.V_y_def, CodeParams.lam_def]; ring
  have hB21_0_eq : (p 0).B₂₁ = (p 0).Q + 1 + (p 0).lam ^ 2 + a ^ 2 * (p 0).s₁₁ ^ 2 := by
    dsimp only [p, sliceCodeParams, sliceBaseParams]
    simp only [CodeParams.V₂_def, CodeParams.V_y_def, CodeParams.lam_def]; ring
  have hA10_0_pos : 0 < (p 0).A₁₀ := by rw [hA10_0_eq]; positivity
  have hB10_0_pos : 0 < (p 0).B₁₀ := by rw [hB10_0_eq]; positivity
  have hA11_0_pos : 0 < (p 0).A₁₁ := by rw [hA11_0_eq]; positivity
  have hB11_0_pos : 0 < (p 0).B₁₁ := by rw [hB11_0_eq]; positivity
  have hA21_0_pos : 0 < (p 0).A₂₁ := by rw [hA21_0_eq]; positivity
  have hB21_0_pos : 0 < (p 0).B₂₁ := by rw [hB21_0_eq]; positivity
  have hEv_B10 := (hB10.tendsto 0).eventually (Ioi_mem_nhds hB10_0_pos)
  have hEv_B11 := (hB11.tendsto 0).eventually (Ioi_mem_nhds hB11_0_pos)
  have hEv_B21 := (hB21.tendsto 0).eventually (Ioi_mem_nhds hB21_0_pos)
  have hEv_R0 := eventually_rate_lt hA10 hB10 hA10_0_pos hB10_0_pos hR0 (by
    rw [gaussianOuterR0Bound_def, ← hg0_0, hB10_0_eq, hA10_0_eq]
    exact half_log_one_add_div_le (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg b]))
  have hEv_R1L := eventually_rate_lt hA11 hB11 hA11_0_pos hB11_0_pos hR1L (by
    rw [achievableR1LegitBound_def, hB11_0_eq, hA11_0_eq, hs11_0]
    exact half_log_one_add_div_le (mul_nonneg (sub_nonneg.mpr hβ.2) hP₁) (by positivity)
      (by rw [hg0_0]; nlinarith [sq_nonneg b]))
  have hEv_R1C := eventually_rate_lt hA21 hB21 hA21_0_pos hB21_0_pos hR1C (by
    rw [achievableR1CogBound_def, hB21_0_eq, hA21_0_eq, hs11_0, ← mul_assoc]
    exact half_log_one_add_div_le
      (mul_nonneg (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hβ.2)) hP₁) (by positivity)
      (by rw [hlam_0]; linarith))
  have hEv_R2 : ∀ᶠ t in 𝓝 (0 : ℝ), r₂ ≠ 0 → 0 < (p t).B_u ∧
      r₂ + 2⁻¹ * Real.log ((p t).v_u / (p t).Q) +
        costaCoverConst (p t).Q (p t).γ (p t).lam * ((p t).δ + (p t).δ₀) <
      2⁻¹ * Real.log ((p t).B_u / (p t).A_u) := by
    by_cases hr2 : r₂ = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hr2 h
    · have hQ0_pos : 0 < (p 0).Q := sliceCodeParams_Q_pos hP₂ hα hr₂_nn hR2_le hr2 zero_lt_one
      have hQ0_val : (p 0).Q = α * P₂ := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr2]; ring
      have hαP2_pos : 0 < (1 - (0 : ℝ)) * α * P₂ := by linarith
      have hvu_0_pos : 0 < (p 0).v_u := by rw [CodeParams.v_u_def]; positivity
      have hgu_0_pos : 0 < (p 0).g_u := by
        rw [CodeParams.g_u_def, CodeParams.V_y_def, CodeParams.v_u_def, CodeParams.γ_def]
        exact (costa_mmse_identities (lam := (p 0).lam) hQ0_pos).2.2.2.1
      have hAu_0_eq : (p 0).A_u = (p 0).g_u := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [CodeParams.g_u_def, CodeParams.V_y_def, CodeParams.v_u_def,
          CodeParams.γ_def, CodeParams.lam_def]; ring
      have hBu_0_eq : (p 0).B_u = (p 0).V_y := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [CodeParams.V_y_def, CodeParams.lam_def]; ring
      have hAu_0_pos : 0 < (p 0).A_u := by rw [hAu_0_eq]; exact hgu_0_pos
      have hBu_0_pos : 0 < (p 0).B_u := by rw [hBu_0_eq, CodeParams.V_y_def]; positivity
      have hAu_ca : ContinuousAt (fun t ↦ (p t).A_u) 0 := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [hr2, ↓reduceIte, CodeParams.g_u_def, CodeParams.V_y_def, CodeParams.v_u_def,
          CodeParams.γ_def, CodeParams.lam_def]
        fun_prop (disch := positivity)
      have hcov_ca : ContinuousAt (fun t ↦ costaCoverConst (p t).Q (p t).γ (p t).lam) 0 := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]
        simp only [hr2, ↓reduceIte, costaCoverConst_def, CodeParams.γ_def, CodeParams.lam_def]
        fun_prop (disch := positivity)
      have hcov_err_0 : costaCoverConst (p 0).Q (p 0).γ (p 0).lam * ((p 0).δ + (p 0).δ₀) = 0 := by
        dsimp only [p, sliceCodeParams, sliceBaseParams]; ring
      have hdiff_ca : ContinuousAt (fun t ↦ 2⁻¹ * Real.log ((p t).B_u / (p t).A_u) -
          2⁻¹ * Real.log ((p t).v_u / (p t).Q) -
          costaCoverConst (p t).Q (p t).γ (p t).lam * ((p t).δ + (p t).δ₀)) 0 := by
        have h1 : ContinuousAt (fun t ↦ 2⁻¹ * Real.log ((p t).B_u / (p t).A_u)) 0 :=
          continuous_const.continuousAt.mul
            ((hBu.continuousAt.div hAu_ca hAu_0_pos.ne').log (div_pos hBu_0_pos hAu_0_pos).ne')
        have h2 : ContinuousAt (fun t ↦ 2⁻¹ * Real.log ((p t).v_u / (p t).Q)) 0 := by
          dsimp only [p, sliceCodeParams, sliceBaseParams]
          simp only [hr2, ↓reduceIte, CodeParams.v_u_def, CodeParams.γ_def, CodeParams.lam_def]
          fun_prop (disch := positivity)
        have h3 : ContinuousAt
            (fun t ↦ costaCoverConst (p t).Q (p t).γ (p t).lam * ((p t).δ + (p t).δ₀)) 0 := by
          refine hcov_ca.mul ?_; dsimp only [p, sliceCodeParams, sliceBaseParams]; fun_prop
        exact (h1.sub h2).sub h3
      have hval0 : 2⁻¹ * Real.log ((p 0).B_u / (p 0).A_u) - 2⁻¹ * Real.log ((p 0).v_u / (p 0).Q) -
          costaCoverConst (p 0).Q (p 0).γ (p 0).lam * ((p 0).δ + (p 0).δ₀) =
          gaussianOuterR2Bound P₂ α := by
        rw [hcov_err_0, sub_zero, hBu_0_eq, hAu_0_eq,
          (p 0).g_u_def, (p 0).V_y_def, (p 0).v_u_def, (p 0).γ_def]
        have hmmse := (costa_mmse_identities (lam := (p 0).lam) hQ0_pos).2.2.2.2.2
        rw [hmmse, Real.log_mul (by positivity) (by positivity), hQ0_val, gaussianOuterR2Bound_def]
        ring
      exact ((hBu.tendsto 0).eventually (Ioi_mem_nhds hBu_0_pos)).and
        (hdiff_ca.tendsto.eventually (Ioi_mem_nhds (hval0 ▸ hR2 hr2))) |>.mono
        fun _ ⟨h1, h2⟩ _ ↦ ⟨h1, by linarith⟩
  have hEv := (hEv_B10.and (hEv_B11.and hEv_B21)).and
    (hEv_R0.and (hEv_R1L.and (hEv_R1C.and hEv_R2)))
  rcases Metric.mem_nhds_iff.mp hEv with ⟨δ, hδ_pos, hball⟩
  let T : ℝ := if P₂ = 0 then 1 / 2 else min (1 / 2) (P₂ / (Real.sqrt P₂ + 1) ^ 2)
  have hT_pos : 0 < T := by
    dsimp only [T]; split_ifs with h
    · norm_num
    · have hP2_pos : 0 < P₂ := lt_of_le_of_ne hP₂ (Ne.symm h)
      exact lt_min (by norm_num) (by positivity)
  let t : ℝ := min (δ / 2) (T / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  rcases hball ht_ball with ⟨⟨hB10_t, hB11_t, hB21_t⟩, hR0_t, hR1L_t, hR1C_t, hR2_t⟩
  have ht12 : t ≤ 1 / 2 := by
    have hT12 : T ≤ 1 / 2 := by
      dsimp only [T]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    linarith [min_le_right (δ / 2) (T / 2)]
  have ht_pow2 : P₂ ≠ 0 → t ≤ P₂ / (Real.sqrt P₂ + 1) ^ 2 := fun hP20 ↦ by
    have hT_pow2 : T ≤ P₂ / (Real.sqrt P₂ + 1) ^ 2 := by
      dsimp only [T]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hP20]; exact min_le_right _ _
    linarith [min_le_right (δ / 2) (T / 2)]
  have hM := sliceCodeParams_margins hP₁ hP₂ hα hβ hr₀_nn hr₁_nn hr₂_nn hR0_le hR1C_le hR2_le
    ht_pos ht12 ht_pow2 hB11_t hB10_t hB21_t (fun hr2 ↦ (hR2_t hr2).1)
    hR0_t hR1L_t hR1C_t (fun hr2 ↦ (hR2_t hr2).2)
  exact CodeParams.isAchievableGaussianBaseRate_of_codeParams (p t) hM
    hR0_t hR1L_t hR1C_t (fun hr2 ↦ (hR2_t hr2).2)

end SliceAchievability

/-! ### 2. Main Operational Achievability Theorems (Theorem 3) -/

section MainAchievability

/-- Single-slice operational achievability: for $P_1, P_2 \ge 0$ and $\alpha, \beta \in [0, 1]$,
every rate triple in $\mathcal{R}_i^{\alpha,\beta}$ belongs to
`gaussianBaseCapacityRegion P₁ P₂ a b`. -/
theorem gaussianInnerSlice_subset_gaussianBaseCapacityRegion {P₁ P₂ a b α β : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    gaussianInnerSlice P₁ P₂ a b α β ⊆ gaussianBaseCapacityRegion P₁ P₂ a b := by
  intro R hR
  rw [mem_gaussianInnerSlice_iff] at hR
  rcases hR with ⟨h0, h1, h2, hR0, hR1L, hR1C, hR2⟩
  rw [gaussianBaseCapacityRegion_def, mem_closure_iff_seq_limit]
  let c : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv : ((k : ℝ) + 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hk
    dsimp only [c]; linarith
  have hc_lt : ∀ k : ℕ, c k < 1 := fun k ↦ by
    have hinv : 0 < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    dsimp only [c]; linarith
  refine ⟨fun k ↦ (c k * R.1, c k * R.2.1, c k * R.2.2), fun k ↦ ?_, ?_⟩
  · refine exists_sliceCodeParams_achievable hP₁ hP₂ hα hβ
      (mul_nonneg (hc_pos k).le h0) (mul_nonneg (hc_pos k).le h1) (mul_nonneg (hc_pos k).le h2)
      (fun hne ↦ (mul_lt_of_lt_one_left (lt_of_le_of_ne h0 (right_ne_zero_of_mul hne).symm)
        (hc_lt k)).trans_le hR0)
      (fun hne ↦ (mul_lt_of_lt_one_left (lt_of_le_of_ne h1 (right_ne_zero_of_mul hne).symm)
        (hc_lt k)).trans_le hR1L)
      (fun hne ↦ (mul_lt_of_lt_one_left (lt_of_le_of_ne h1 (right_ne_zero_of_mul hne).symm)
        (hc_lt k)).trans_le hR1C)
      (fun hne ↦ (mul_lt_of_lt_one_left (lt_of_le_of_ne h2 (right_ne_zero_of_mul hne).symm)
        (hc_lt k)).trans_le hR2)
  · have hc_lim : Tendsto c atTop (nhds 1) := by
      have h0' : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [c] using tendsto_const_nhds.sub h0'
    have h1' : Tendsto (fun k ↦ c k * R.1) atTop (nhds R.1) := by simpa using hc_lim.mul_const R.1
    have h2' : Tendsto (fun k ↦ c k * R.2.1) atTop (nhds R.2.1) := by
      simpa using hc_lim.mul_const R.2.1
    have h3' : Tendsto (fun k ↦ c k * R.2.2) atTop (nhds R.2.2) := by
      simpa using hc_lim.mul_const R.2.2
    exact h1'.prodMk_nhds (h2'.prodMk_nhds h3')

/-- Full unconstrained inner region operational achievability: for $P_1, P_2 \ge 0$ and any
channel gains $a, b \in \mathbb{R}$, $\mathcal{R}_i \subseteq \mathcal{C}_{\mathrm{base}}$. -/
theorem gaussianInnerBaseRegion_subset_gaussianBaseCapacityRegion {P₁ P₂ a b : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    gaussianInnerBaseRegion P₁ P₂ a b ⊆ gaussianBaseCapacityRegion P₁ P₂ a b := by
  rw [gaussianInnerBaseRegion_def]
  refine convexHull_min (fun R hR ↦ ?_) (convex_gaussianBaseCapacityRegion P₁ P₂ a b)
  rcases Set.mem_iUnion₂.mp hR with ⟨α, hα, hRα⟩
  rcases Set.mem_iUnion₂.mp hRα with ⟨β, hβ, hRβ⟩
  exact gaussianInnerSlice_subset_gaussianBaseCapacityRegion hP₁ hP₂ hα hβ hRβ

/-- **Theorem 3** (`\label{thm : achievable region}`, `ISIT_ver.tex:373-425`):
For $P_1, P_2 \ge 0$ and any $a, b, \mu \in \mathbb{R}$, every rate triple in the inner
achievable region $\mathcal{R}_{in}$ is operationally achievable in the Gaussian partially
cognitive radio channel (`gaussianCapacityRegion`). -/
theorem theorem3_gaussian_achievable_region {P₁ P₂ a b μ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    gaussianAchievableRegion P₁ P₂ a b μ ⊆ gaussianCapacityRegion P₁ P₂ a b μ := by
  rw [gaussianCapacityRegion_eq_inter]
  rintro R ⟨hR, hμ⟩
  exact ⟨gaussianInnerBaseRegion_subset_gaussianBaseCapacityRegion hP₁ hP₂ hR, hμ⟩

/-- Unconditional non-vacuity witness for **Theorem 3** at
$(P_1, P_2, a, b, \mu) = (1, 1, 2, 1/2, 1/2)$: exhibits a strictly positive rate triple
$(r_0, r_1, r_2)$ lying in both `gaussianAchievableRegion` and `gaussianCapacityRegion`. -/
theorem theorem3_nonvacuous_witness :
    ∃ r₀ r₁ r₂ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧ 0 < r₂ ∧
      (r₀, r₁, r₂) ∈ gaussianAchievableRegion 1 1 2 (1 / 2) (1 / 2) ∧
      (r₀, r₁, r₂) ∈ gaussianCapacityRegion 1 1 2 (1 / 2) (1 / 2) := by
  let b₀ : ℝ := gaussianOuterR0Bound 1 1 (1 / 2) (1 / 2) (1 / 2)
  let b₁L : ℝ := achievableR1LegitBound 1 1 (1 / 2) (1 / 2) (1 / 2)
  let b₁C : ℝ := achievableR1CogBound 1 1 2 (1 / 2) (1 / 2)
  let b₂ : ℝ := gaussianOuterR2Bound 1 (1 / 2)
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2) * 1 * 1) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) * 1 * 1 =
      (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb₀ : 0 < b₀ := by
    dsimp only [b₀]; rw [gaussianOuterR0Bound_def,
      hsqrt]; norm_num; exact Real.log_pos (by norm_num)
  have hb₁L : 0 < b₁L := by
    dsimp only [b₁L]; rw [achievableR1LegitBound_def,
      hsqrt]; norm_num; exact Real.log_pos (by norm_num)
  have hb₁C : 0 < b₁C := by
    dsimp only [b₁C]; rw [achievableR1CogBound_def,
      hsqrt]; norm_num; exact Real.log_pos (by norm_num)
  have hb₂ : 0 < b₂ := by
    dsimp only [b₂]; rw [gaussianOuterR2Bound_def]; norm_num; exact Real.log_pos (by norm_num)
  let r : ℝ := min b₀ (min b₁L b₁C)
  have hr : 0 < r := lt_min hb₀ (lt_min hb₁L hb₁C)
  have hslice : (r, r, b₂) ∈ gaussianInnerSlice 1 1 2 (1 / 2) (1 / 2) (1 / 2) := by
    rw [mem_gaussianInnerSlice_iff]
    exact ⟨hr.le, hr.le, hb₂.le, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), le_rfl⟩
  have hach : (r, r, b₂) ∈ gaussianAchievableRegion 1 1 2 (1 / 2) (1 / 2) :=
    gaussianInnerSlice_inter_subset_achievableRegion ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨hslice, show r ≥ (1 / 2 : ℝ) * r by linarith⟩
  exact ⟨r, r, b₂, hr, hr, hb₂, hach,
    theorem3_gaussian_achievable_region zero_le_one zero_le_one hach⟩

end MainAchievability

end Papers.arxiv_0812_4985

end
