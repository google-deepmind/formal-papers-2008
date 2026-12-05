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

public import Papers.arxiv_0812_4985.GaussianAchievabilityDecode

/-!
# Expected Decoding Error Bounds and Random-Codebook Extraction for Theorem 3

Completes the ensemble average error-probability bounds for all three message streams
($P_{e,0}, P_{e,1}, P_{e,2}$) and deterministic codebook extraction for Theorem 3
(`ISIT_ver.tex:373-425`) of G. Chung, S. Sridharan, S. Vishwanath, and C. S. Hwang,
*"On the Capacity of Partially Cognitive Radios"*, `arXiv:0812.4985v1`, under standard Lean axioms.

## Main declarations

- **Asymptotic rate helpers**: `tendsto_exp_mul_rpow_zero`, `tendsto_costa_fail_zero`,
  `blockRate_floor_exp_ge`.
- **Expected error bounds**: `CodeParams.expected_errProb₁_le`, `CodeParams.expected_errProb₀_le`,
  `CodeParams.expected_errProb₂_le`.
- **Operational achievability from `CodeParams`**:
  `CodeParams.isAchievableGaussianBaseRate_of_codeParams`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0812_4985

/-! ### 1. Asymptotic Rate and Decay Helpers -/

section AsymptoticHelpers

/-- Exponential decay of `exp(n r) * (A / B)^(n / 2)` when `r < 2⁻¹ * log (B / A)`. -/
theorem tendsto_exp_mul_rpow_zero {r A B : ℝ} (hA : 0 < A) (hAB : A < B)
    (hr : r < 2⁻¹ * Real.log (B / A)) :
    Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * r) * (A / B) ^ ((n : ℝ) / 2)) atTop (nhds 0) := by
  have hB : 0 < B := hA.trans hAB
  have hAB_pos : 0 < A / B := div_pos hA hB
  have hlog : Real.log (A / B) = -Real.log (B / A) := by
    rw [Real.log_div hA.ne' hB.ne', Real.log_div hB.ne' hA.ne']; ring
  have hrew : ∀ n : ℕ, Real.exp ((n : ℝ) * r) * (A / B) ^ ((n : ℝ) / 2) =
      Real.exp ((n : ℝ) * (r - 2⁻¹ * Real.log (B / A))) := fun n ↦ by
    rw [Real.rpow_def_of_pos hAB_pos, ← Real.exp_add, hlog]
    congr 1; ring
  simp_rw [hrew]
  have hc : r - 2⁻¹ * Real.log (B / A) < 0 := sub_neg.mpr hr
  exact Real.tendsto_exp_atBot.comp
    (Tendsto.atTop_mul_const_of_neg hc tendsto_natCast_atTop_atTop)

/-- Double-exponential decay of the Costa bin covering failure probability when the bin rate
`rL` exceeds `2⁻¹ * log (v_u / Q) + K`. -/
theorem tendsto_costa_fail_zero {Q v_u K rL : ℝ} (hQ : 0 < Q) (hv : 0 < v_u) (hrL : 0 ≤ rL)
    (hr : 2⁻¹ * Real.log (v_u / Q) + K < rL) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(⌊Real.exp ((n : ℝ) * rL)⌋₊ : ℝ) *
      ((1 / 2 : ℝ) * (Q / v_u) ^ ((n : ℝ) / 2) * Real.exp (-K * (n : ℝ))))) atTop (nhds 0) := by
  set η : ℝ := rL - (2⁻¹ * Real.log (v_u / Q) + K)
  have hη : 0 < η := sub_pos.mpr hr
  have hQv : 0 < Q / v_u := div_pos hQ hv
  have hlog : Real.log (Q / v_u) = -Real.log (v_u / Q) := by
    rw [Real.log_div hQ.ne' hv.ne', Real.log_div hv.ne' hQ.ne']; ring
  have hbound : ∀ n : ℕ,
      Real.exp (-(⌊Real.exp ((n : ℝ) * rL)⌋₊ : ℝ) *
        ((1 / 2 : ℝ) * (Q / v_u) ^ ((n : ℝ) / 2) * Real.exp (-K * (n : ℝ)))) ≤
      Real.exp (-(1 / 4 : ℝ) * Real.exp ((n : ℝ) * η)) := fun n ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * rL) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hrL)
    have hfl_ge1 : (1 : ℝ) ≤ (⌊Real.exp ((n : ℝ) * rL)⌋₊ : ℝ) := by
      exact_mod_cast (Nat.le_floor (by simpa using hexp_ge1))
    have hfl_half : Real.exp ((n : ℝ) * rL) / 2 ≤ (⌊Real.exp ((n : ℝ) * rL)⌋₊ : ℝ) := by
      have hlt : Real.exp ((n : ℝ) * rL) < (⌊Real.exp ((n : ℝ) * rL)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith
    have hprod_eq : (Real.exp ((n : ℝ) * rL) / 2) *
        ((1 / 2 : ℝ) * (Q / v_u) ^ ((n : ℝ) / 2) * Real.exp (-K * (n : ℝ))) =
        (1 / 4 : ℝ) * Real.exp ((n : ℝ) * η) := by
      rw [Real.rpow_def_of_pos hQv, hlog]
      have : Real.exp ((n : ℝ) * rL) * Real.exp (-Real.log (v_u / Q) * ((n : ℝ) / 2)) *
          Real.exp (-K * (n : ℝ)) = Real.exp ((n : ℝ) * η) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [η]; ring
      linarith
    have hfac_nn : 0 ≤ (1 / 2 : ℝ) * (Q / v_u) ^ ((n : ℝ) / 2) * Real.exp (-K * (n : ℝ)) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hfl_half hfac_nn
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(1 / 4 : ℝ) * Real.exp ((n : ℝ) * η)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * η)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (Tendsto.atTop_mul_const hη tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ -(1 / 4 : ℝ) * Real.exp ((n : ℝ) * η)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 4 : ℝ) < 0) h1
    exact Real.tendsto_exp_atBot.comp h2
  exact squeeze_zero (fun n ↦ (Real.exp_pos _).le) hbound hlim

/-- Asymptotic block-rate lower bound for `M = ⌊exp (n r)⌋₊`. -/
theorem blockRate_floor_exp_ge {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, n ≥ 1 → r - ε ≤ blockRate ⌊Real.exp ((n : ℝ) * r)⌋₊ n := by
  refine ⟨Nat.ceil (Real.log 2 / ε) + 1, fun n hn hn1 ↦ ?_⟩
  rw [blockRate_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((n : ℝ) * r) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hr)
  have hfl_ge1 : (1 : ℝ) ≤ (⌊Real.exp ((n : ℝ) * r)⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor (by simpa using hexp_ge1))
  have hfl_half : Real.exp ((n : ℝ) * r) / 2 ≤ (⌊Real.exp ((n : ℝ) * r)⌋₊ : ℝ) := by
    have hlt : Real.exp ((n : ℝ) * r) < (⌊Real.exp ((n : ℝ) * r)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hlog_ge : (n : ℝ) * r - Real.log 2 ≤ Real.log (⌊Real.exp ((n : ℝ) * r)⌋₊ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hfl_half
    rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp] at h1
  have hdiv : r - Real.log 2 / (n : ℝ) ≤ Real.log (⌊Real.exp ((n : ℝ) * r)⌋₊ : ℝ) / (n : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hlog_ge hn_pos.le
    have h2 : ((n : ℝ) * r - Real.log 2) / (n : ℝ) = r - Real.log 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hlog2_le : Real.log 2 / (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hn_pos]
    have hceil : Real.log 2 / ε ≤ (n : ℝ) := by
      have h1 : Real.log 2 / ε ≤ (Nat.ceil (Real.log 2 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.log 2 / ε) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
      exact h1.trans h2
    exact (div_le_iff₀ hε).mp hceil |>.trans (by rw [mul_comm])
  linarith

end AsymptoticHelpers

/-! ### 2. Deterministic Good-Event Bounds and Wrong-Codeword Projections -/

namespace CodeParams

private theorem goodEvent_rx1_bounds {L n : ℕ} [NeZero L] {p : CodeParams} (hM : p.Margins)
    {c₀ c₁ : Fin n → ℝ} {uBin : Fin L → Fin n → ℝ} {z₁ : Fin n → ℝ}
    (hG : p.GoodEvent c₀ c₁ uBin z₁) :
    let y₁ : Fin n → ℝ := fun i ↦
      gaussianChannelY₁ p.b (p.enc₁Vec c₀ c₁ i) (p.enc₂Vec c₀ uBin i) (z₁ i)
    let y₁' : Fin n → ℝ := fun i ↦ y₁ i - p.s₁₁ * c₁ i
    ∑ i : Fin n, (y₁ i - p.s₁₁ * c₁ i) ^ 2 ≤ (n : ℝ) * p.A₁₁ ∧
      (n : ℝ) * p.B₁₁ ≤ ∑ i : Fin n, (y₁ i) ^ 2 ∧
      ∑ i : Fin n, (y₁' i - p.g₀ * c₀ i) ^ 2 ≤ (n : ℝ) * p.A₁₀ ∧
      (n : ℝ) * p.B₁₀ ≤ ∑ i : Fin n, (y₁' i) ^ 2 := by
  intro y₁ y₁'
  have henc := goodEvent_enc_eq hM hG
  have hx := p.goodEvent_costaX₂₂_props hM.hQ0 hM.hδ.le hG
  rw [goodEvent_iff] at hG
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy₁_eq : ∀ i : Fin n,
      y₁ i = p.g₀ * c₀ i + p.s₁₁ * c₁ i + p.b * p.costaX₂₂ c₀ uBin i + 1 * z₁ i := fun i ↦ by
    dsimp only [y₁]
    rw [henc.1, henc.2, gaussianChannelY₁_apply, enc₁Raw_apply, enc₂Raw_apply, p.g₀_def]; ring
  have hy₁'_eq : ∀ i : Fin n,
      y₁' i = p.g₀ * c₀ i + 0 * c₁ i + p.b * p.costaX₂₂ c₀ uBin i + 1 * z₁ i := fun i ↦ by
    dsimp only [y₁']; rw [hy₁_eq i]; ring
  have hy₁''_eq : ∀ i : Fin n,
      y₁' i - p.g₀ * c₀ i = 0 * c₀ i + 0 * c₁ i + p.b * p.costaX₂₂ c₀ uBin i + 1 * z₁ i :=
    fun i ↦ by rw [hy₁'_eq i]; ring
  have hdev_y₁ := sq_norm_linComb4_dev_le hM.hδ.le hG.1 hG.2.1 hx.1 hG.2.2.2.2.2.1
    hG.2.2.1 hx.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2
    p.g₀ p.s₁₁ p.b 1
  have hdev_y₁' := sq_norm_linComb4_dev_le hM.hδ.le hG.1 hG.2.1 hx.1 hG.2.2.2.2.2.1
    hG.2.2.1 hx.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2
    p.g₀ 0 p.b 1
  have hdev_y₁'' := sq_norm_linComb4_dev_le hM.hδ.le hG.1 hG.2.1 hx.1 hG.2.2.2.2.2.1
    hG.2.2.1 hx.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2
    0 0 p.b 1
  simp only [abs_one, one_pow, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero]
    at hdev_y₁ hdev_y₁' hdev_y₁''
  have hV1 : p.g₀ ^ 2 + p.s₁₁ ^ 2 + p.b ^ 2 * p.Q + 1 = p.V₁ := by
    rw [p.V₁_def, p.σ₁₁sq_def]; ring
  have hσ11 : p.g₀ ^ 2 + p.b ^ 2 * p.Q + 1 = p.σ₁₁sq := by rw [p.σ₁₁sq_def]; ring
  have hσ10 : p.b ^ 2 * p.Q + 1 = p.σ₁₀sq := by rw [p.σ₁₀sq_def]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := (abs_le.mp hdev_y₁').2
    rw [hσ11] at h1
    have h2 := mul_le_mul_of_nonneg_left hM.hA₁₁_hi hn
    have heq : ∑ i : Fin n, (y₁ i - p.s₁₁ * c₁ i) ^ 2 =
        ∑ i : Fin n, (p.g₀ * c₀ i + 0 * c₁ i + p.b * p.costaX₂₂ c₀ uBin i + 1 * z₁ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← hy₁'_eq i]
    rw [heq]; linarith
  · have h1 := (abs_le.mp hdev_y₁).1
    rw [hV1] at h1
    have h2 := mul_le_mul_of_nonneg_left hM.hB₁₁_lo hn
    have heq : ∑ i : Fin n, (y₁ i) ^ 2 =
        ∑ i : Fin n, (p.g₀ * c₀ i + p.s₁₁ * c₁ i + p.b * p.costaX₂₂ c₀ uBin i + 1 * z₁ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hy₁_eq i]
    rw [heq]; linarith
  · have h1 := (abs_le.mp hdev_y₁'').2
    rw [hσ10] at h1
    have h2 := mul_le_mul_of_nonneg_left hM.hA₁₀_hi hn
    have heq : ∑ i : Fin n, (y₁' i - p.g₀ * c₀ i) ^ 2 =
        ∑ i : Fin n, (0 * c₀ i + 0 * c₁ i + p.b * p.costaX₂₂ c₀ uBin i + 1 * z₁ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hy₁''_eq i]
    rw [heq]; linarith
  · have h1 := (abs_le.mp hdev_y₁').1
    rw [hσ11] at h1
    have h2 := mul_le_mul_of_nonneg_left hM.hB₁₀_lo hn
    have heq : ∑ i : Fin n, (y₁' i) ^ 2 =
        ∑ i : Fin n, (p.g₀ * c₀ i + 0 * c₁ i + p.b * p.costaX₂₂ c₀ uBin i + 1 * z₁ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hy₁'_eq i]
    rw [heq]; linarith

private theorem goodEvent_rx2_bounds {L n : ℕ} [NeZero L] {p : CodeParams} (hM : p.Margins)
    {c₀ c₁ : Fin n → ℝ} {uBin : Fin L → Fin n → ℝ} {z₂ : Fin n → ℝ}
    (hG : p.GoodEvent c₀ c₁ uBin z₂) :
    let y₂ : Fin n → ℝ := fun i ↦
      gaussianChannelY₂ p.a (p.enc₁Vec c₀ c₁ i) (p.enc₂Vec c₀ uBin i) (z₂ i)
    let y₂' : Fin n → ℝ := fun i ↦ y₂ i - (p.a * p.s₁₁) * c₁ i
    ∑ i : Fin n, (y₂ i - (p.a * p.s₁₁) * c₁ i) ^ 2 ≤ (n : ℝ) * p.A₂₁ ∧
      (n : ℝ) * p.B₂₁ ≤ ∑ i : Fin n, (y₂ i) ^ 2 ∧
      (p.r₂ ≠ 0 →
        ∑ i : Fin n, (y₂' i - p.g_u * uBin (p.costaPick c₀ uBin) i) ^ 2 ≤ (n : ℝ) * p.A_u ∧
        (n : ℝ) * p.B_u ≤ ∑ i : Fin n, (y₂' i) ^ 2) := by
  intro y₂ y₂'
  have henc := goodEvent_enc_eq hM hG
  have hx := p.goodEvent_costaX₂₂_props hM.hQ0 hM.hδ.le hG
  rw [goodEvent_iff] at hG
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy₂_eq : ∀ i : Fin n,
      y₂ i = p.lam * c₀ i + (p.a * p.s₁₁) * c₁ i + p.costaX₂₂ c₀ uBin i + z₂ i :=
    fun i ↦ by
      dsimp only [y₂]
      rw [henc.1, henc.2, gaussianChannelY₂_apply, enc₁Raw_apply, enc₂Raw_apply, p.lam_def]; ring
  have hy₂'_eq : ∀ i : Fin n,
      y₂' i = p.lam * c₀ i + 0 * c₁ i + p.costaX₂₂ c₀ uBin i + z₂ i := fun i ↦ by
    dsimp only [y₂']; rw [hy₂_eq i]; ring
  have hdev_y₂ := sq_norm_linComb4_dev_le hM.hδ.le hG.1 hG.2.1 hx.1 hG.2.2.2.2.2.1
    hG.2.2.1 hx.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2
    p.lam (p.a * p.s₁₁) 1 1
  have hdev_y₂' := sq_norm_linComb4_dev_le hM.hδ.le hG.1 hG.2.1 hx.1 hG.2.2.2.2.2.1
    hG.2.2.1 hx.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2
    p.lam 0 1 1
  simp only [abs_one, one_pow, one_mul, abs_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    at hdev_y₂ hdev_y₂'
  have hV2 : p.lam ^ 2 + (p.a * p.s₁₁) ^ 2 + p.Q + 1 = p.V₂ := by
    rw [p.V₂_def, p.V_y_def]; ring
  have hVy : p.lam ^ 2 + p.Q + 1 = p.V_y := by rw [p.V_y_def]; ring
  have h2a : |p.lam| + 1 + 1 = |p.lam| + 2 := by ring
  have h2b : |p.lam| + |p.a * p.s₁₁| + 1 + 1 = |p.lam| + |p.a * p.s₁₁| + 2 := by ring
  refine ⟨?_, ?_, fun hr₂ ↦ ⟨?_, ?_⟩⟩
  · have h1 := (abs_le.mp hdev_y₂').2
    rw [hVy, h2a] at h1
    have h2 := mul_le_mul_of_nonneg_left hM.hA₂₁_hi hn
    have heq : ∑ i : Fin n, (y₂ i - (p.a * p.s₁₁) * c₁ i) ^ 2 =
        ∑ i : Fin n, (p.lam * c₀ i + 0 * c₁ i + p.costaX₂₂ c₀ uBin i + z₂ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← hy₂'_eq i]
    rw [heq]; linarith
  · have h1 := (abs_le.mp hdev_y₂).1
    rw [hV2, h2b] at h1
    have h2 := mul_le_mul_of_nonneg_left hM.hB₂₁_lo hn
    have heq : ∑ i : Fin n, (y₂ i) ^ 2 =
        ∑ i : Fin n, (p.lam * c₀ i + (p.a * p.s₁₁) * c₁ i +
          p.costaX₂₂ c₀ uBin i + z₂ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hy₂_eq i]
    rw [heq]; linarith
  · have hx_eq := (hx.2.2 hr₂).2
    have hres : ∀ i : Fin n,
        y₂' i - p.g_u * uBin (p.costaPick c₀ uBin) i =
          ((1 - p.g_u * p.γ) * p.lam) * c₀ i + 0 * c₁ i +
            (1 - p.g_u) * p.costaX₂₂ c₀ uBin i + 1 * z₂ i := fun i ↦ by
      have hu : uBin (p.costaPick c₀ uBin) i =
          p.costaX₂₂ c₀ uBin i + p.γ * (p.lam * c₀ i) := by linarith [hx_eq i]
      rw [hy₂'_eq i, hu]; ring
    have hdev_u := sq_norm_linComb4_dev_le hM.hδ.le hG.1 hG.2.1 hx.1 hG.2.2.2.2.2.1
      hG.2.2.1 hx.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.2
      ((1 - p.g_u * p.γ) * p.lam) 0 (1 - p.g_u) 1
    simp only [abs_one, one_pow, abs_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hdev_u
    have hmmse := (costa_mmse_identities (lam := p.lam) (hM.hQpos hr₂)).2.2.2.2.1
    have hgu_eq : ((1 - p.g_u * p.γ) * p.lam) ^ 2 + (1 - p.g_u) ^ 2 * p.Q + 1 = p.g_u := by
      have hrew : ((1 - p.g_u * p.γ) * p.lam) ^ 2 + (1 - p.g_u) ^ 2 * p.Q + 1 =
          (1 - p.g_u) ^ 2 * p.Q + (1 - p.g_u * p.γ) ^ 2 * p.lam ^ 2 + 1 := by ring
      rw [hrew, p.g_u_def, p.V_y_def, p.v_u_def, p.γ_def]; exact hmmse
    have h1 := (abs_le.mp hdev_u).2
    rw [hgu_eq] at h1
    have h2 := mul_le_mul_of_nonneg_left (hM.hA_u_hi hr₂) hn
    have heq : ∑ i : Fin n, (y₂' i - p.g_u * uBin (p.costaPick c₀ uBin) i) ^ 2 =
        ∑ i : Fin n, (((1 - p.g_u * p.γ) * p.lam) * c₀ i + 0 * c₁ i +
          (1 - p.g_u) * p.costaX₂₂ c₀ uBin i + 1 * z₂ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hres i]
    rw [heq]; linarith
  · have h1 := (abs_le.mp hdev_y₂').1
    rw [hVy, h2a] at h1
    have h2 := mul_le_mul_of_nonneg_left (hM.hB_u_lo hr₂) hn
    have heq : ∑ i : Fin n, (y₂' i) ^ 2 =
        ∑ i : Fin n, (p.lam * c₀ i + 0 * c₁ i + p.costaX₂₂ c₀ uBin i + z₂ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hy₂'_eq i]
    rw [heq]; linarith

private theorem measurePreserving_swap_mid {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun x : (α × β) × γ ↦ ((x.1.1, x.2), x.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  have h1 : MeasurePreserving (fun x : (α × β) × γ ↦ (x.1.1, (x.1.2, x.2)))
      ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) :=
    measurePreserving_prodAssoc μ ν ρ
  have h2 : MeasurePreserving (fun x : α × (β × γ) ↦ (x.1, (x.2.2, x.2.1)))
      (μ.prod (ν.prod ρ)) (μ.prod (ρ.prod ν)) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ))
  have h3 : MeasurePreserving (fun x : α × (γ × β) ↦ ((x.1, x.2.1), x.2.2))
      (μ.prod (ρ.prod ν)) ((μ.prod ρ).prod ν) :=
    (measurePreserving_prodAssoc μ ρ ν).symm
  exact (h3.comp h2).comp h1

private theorem mp_wrong_gen {M₀ M₁ M₂ L n : ℕ} {α : Type*} [MeasurableSpace α]
    (p : CodeParams) (ν : Measure α) [IsProbabilityMeasure ν]
    {f : Codebook M₀ M₁ M₂ L n →
      ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × α}
    (hf : MeasurePreserving f (p.codebookMeasure M₀ M₁ M₂ L n)
      (((iidGaussianMeasure n 1).prod ((iidGaussianMeasure n 1).prod
        (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal))).prod ν)) :
    MeasurePreserving
      (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦ (((f q.1).1, q.2), (f q.1).2))
      ((p.codebookMeasure M₀ M₁ M₂ L n).prod (gaussNoiseMeasure n))
      ((((iidGaussianMeasure n 1).prod ((iidGaussianMeasure n 1).prod
        (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal))).prod
          (gaussNoiseMeasure n)).prod ν) := by
  exact (measurePreserving_swap_mid
    ((iidGaussianMeasure n 1).prod ((iidGaussianMeasure n 1).prod
      (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal)))
    ν (gaussNoiseMeasure n)).comp (hf.prod (MeasurePreserving.id (gaussNoiseMeasure n)))

private theorem mp_wrong_c1 {M₀ M₁ M₂ L n : ℕ} (p : CodeParams)
    (w : Fin M₀ × Fin M₁ × Fin M₂) {w₁' : Fin M₁} (hne : w₁' ≠ w.2.1) :
    MeasurePreserving
      (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦
        (((q.1.1 w.1, (q.1.2.1 w.2.1, q.1.2.2 w.2.2)), q.2), q.1.2.1 w₁'))
      ((p.codebookMeasure M₀ M₁ M₂ L n).prod (gaussNoiseMeasure n))
      ((((iidGaussianMeasure n 1).prod ((iidGaussianMeasure n 1).prod
        (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal))).prod
          (gaussNoiseMeasure n)).prod (iidGaussianMeasure n 1)) := by
  refine mp_wrong_gen (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) (L := L) (n := n)
    p (iidGaussianMeasure n 1)
    (f := fun cb ↦ ((cb.1 w.1, (cb.2.1 w.2.1, cb.2.2 w.2.2)), cb.2.1 w₁')) ?_
  rw [p.codebookMeasure_def]
  have h2 := (measurePreserving_swap_mid (iidGaussianMeasure n 1) (iidGaussianMeasure n 1)
    (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal)).comp
    ((measurePreserving_eval_pair (iidGaussianMeasure n 1) hne.symm).prod
      (measurePreserving_eval (fun _ : Fin M₂ ↦
        Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal) w.2.2))
  have h1 := (measurePreserving_eval (fun _ : Fin M₀ ↦ iidGaussianMeasure n 1) w.1).prod h2
  exact (measurePreserving_prodAssoc (iidGaussianMeasure n 1)
    ((iidGaussianMeasure n 1).prod
      (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal))
    (iidGaussianMeasure n 1)).symm.comp h1

private theorem mp_wrong_c0 {M₀ M₁ M₂ L n : ℕ} (p : CodeParams)
    (w : Fin M₀ × Fin M₁ × Fin M₂) {w₀' : Fin M₀} (hne : w₀' ≠ w.1) :
    MeasurePreserving
      (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦
        (((q.1.1 w.1, (q.1.2.1 w.2.1, q.1.2.2 w.2.2)), q.2), q.1.1 w₀'))
      ((p.codebookMeasure M₀ M₁ M₂ L n).prod (gaussNoiseMeasure n))
      ((((iidGaussianMeasure n 1).prod ((iidGaussianMeasure n 1).prod
        (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal))).prod
          (gaussNoiseMeasure n)).prod (iidGaussianMeasure n 1)) := by
  refine mp_wrong_gen (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) (L := L) (n := n)
    p (iidGaussianMeasure n 1)
    (f := fun cb ↦ ((cb.1 w.1, (cb.2.1 w.2.1, cb.2.2 w.2.2)), cb.1 w₀')) ?_
  rw [p.codebookMeasure_def]
  have h1 := (measurePreserving_eval_pair (iidGaussianMeasure n 1) hne.symm).prod
    ((measurePreserving_eval (fun _ : Fin M₁ ↦ iidGaussianMeasure n 1) w.2.1).prod
      (measurePreserving_eval (fun _ : Fin M₂ ↦
        Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal) w.2.2))
  exact (measurePreserving_swap_mid (iidGaussianMeasure n 1) (iidGaussianMeasure n 1)
    ((iidGaussianMeasure n 1).prod
      (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal))).comp h1

private theorem mp_wrong_u {M₀ M₁ M₂ L n : ℕ} (p : CodeParams)
    (w : Fin M₀ × Fin M₁ × Fin M₂) {w₂' : Fin M₂} (hne : w₂' ≠ w.2.2) (ℓ' : Fin L) :
    MeasurePreserving
      (fun q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) ↦
        (((q.1.1 w.1, (q.1.2.1 w.2.1, q.1.2.2 w.2.2)), q.2), q.1.2.2 w₂' ℓ'))
      ((p.codebookMeasure M₀ M₁ M₂ L n).prod (gaussNoiseMeasure n))
      ((((iidGaussianMeasure n 1).prod ((iidGaussianMeasure n 1).prod
        (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal))).prod
          (gaussNoiseMeasure n)).prod (iidGaussianMeasure n p.v_u.toNNReal)) := by
  refine mp_wrong_gen (M₀ := M₀) (M₁ := M₁) (M₂ := M₂) (L := L) (n := n)
    p (iidGaussianMeasure n p.v_u.toNNReal)
    (f := fun cb ↦ ((cb.1 w.1, (cb.2.1 w.2.1, cb.2.2 w.2.2)), cb.2.2 w₂' ℓ')) ?_
  rw [p.codebookMeasure_def]
  have hu := ((MeasurePreserving.id
      (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal)).prod
    (measurePreserving_eval (fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal) ℓ')).comp
    (measurePreserving_eval_pair
      (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal) hne.symm)
  have h2 := (measurePreserving_prodAssoc (iidGaussianMeasure n 1)
    (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal)
    (iidGaussianMeasure n p.v_u.toNNReal)).symm.comp
    ((measurePreserving_eval (fun _ : Fin M₁ ↦ iidGaussianMeasure n 1) w.2.1).prod hu)
  exact (measurePreserving_prodAssoc (iidGaussianMeasure n 1)
    ((iidGaussianMeasure n 1).prod
      (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n p.v_u.toNNReal))
    (iidGaussianMeasure n p.v_u.toNNReal)).symm.comp
    ((measurePreserving_eval (fun _ : Fin M₀ ↦ iidGaussianMeasure n 1) w.1).prod h2)

private def rawY₁ {L n : ℕ} [NeZero L] (p : CodeParams)
    (u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ gaussianChannelY₁ p.b
    (p.enc₁Vec u.1.1 u.1.2.1 i) (p.enc₂Vec u.1.1 u.1.2.2 i) (u.2 i)

private def rawY₁' {L n : ℕ} [NeZero L] (p : CodeParams)
    (u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ p.rawY₁ u i - p.s₁₁ * u.1.2.1 i

private def rawY₂ {L n : ℕ} [NeZero L] (p : CodeParams)
    (u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ gaussianChannelY₂ p.a
    (p.enc₁Vec u.1.1 u.1.2.1 i) (p.enc₂Vec u.1.1 u.1.2.2 i) (u.2 i)

private def rawY₂' {L n : ℕ} [NeZero L] (p : CodeParams)
    (u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ p.rawY₂ u i - (p.a * p.s₁₁) * u.1.2.1 i

private theorem measurable_rawY₁ {L n : ℕ} [NeZero L] (p : CodeParams) :
    Measurable (p.rawY₁ (L := L) (n := n)) := by
  have hfun : p.rawY₁ (L := L) (n := n) =
      fun u i ↦ p.enc₁Vec u.1.1 u.1.2.1 i + p.b * p.enc₂Vec u.1.1 u.1.2.2 i + u.2 i := by
    ext u i; exact gaussianChannelY₁_apply ..
  rw [hfun]
  have hc0 : Measurable
      (fun u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ) ↦ u.1.1) :=
    measurable_fst.comp measurable_fst
  have hc1 : Measurable
      (fun u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ) ↦ u.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hcu : Measurable
      (fun u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ) ↦ u.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have he1 := p.measurable_enc₁Vec.comp (hc0.prodMk hc1)
  have he2 := p.measurable_enc₂Vec.comp (hc0.prodMk hcu)
  exact Measurable.of_eval fun i ↦
    (((measurable_pi_apply i).comp he1).add
      (measurable_const.mul ((measurable_pi_apply i).comp he2))).add
      ((measurable_pi_apply i).comp measurable_snd)

private theorem measurable_rawY₁' {L n : ℕ} [NeZero L] (p : CodeParams) :
    Measurable (p.rawY₁' (L := L) (n := n)) := by
  have hy := p.measurable_rawY₁ (L := L) (n := n)
  have hc1 : Measurable
      (fun u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ) ↦ u.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  exact Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp hy).sub (measurable_const.mul ((measurable_pi_apply i).comp hc1))

private theorem measurable_rawY₂ {L n : ℕ} [NeZero L] (p : CodeParams) :
    Measurable (p.rawY₂ (L := L) (n := n)) := by
  have hfun : p.rawY₂ (L := L) (n := n) =
      fun u i ↦ p.a * p.enc₁Vec u.1.1 u.1.2.1 i + p.enc₂Vec u.1.1 u.1.2.2 i + u.2 i := by
    ext u i; exact gaussianChannelY₂_apply ..
  rw [hfun]
  have hc0 : Measurable
      (fun u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ) ↦ u.1.1) :=
    measurable_fst.comp measurable_fst
  have hc1 : Measurable
      (fun u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ) ↦ u.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hcu : Measurable
      (fun u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ) ↦ u.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have he1 := p.measurable_enc₁Vec.comp (hc0.prodMk hc1)
  have he2 := p.measurable_enc₂Vec.comp (hc0.prodMk hcu)
  exact Measurable.of_eval fun i ↦
    ((measurable_const.mul ((measurable_pi_apply i).comp he1)).add
      ((measurable_pi_apply i).comp he2)).add
      ((measurable_pi_apply i).comp measurable_snd)

private theorem measurable_rawY₂' {L n : ℕ} [NeZero L] (p : CodeParams) :
    Measurable (p.rawY₂' (L := L) (n := n)) := by
  have hy := p.measurable_rawY₂ (L := L) (n := n)
  have hc1 : Measurable
      (fun u : ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin L → Fin n → ℝ))) × (Fin n → ℝ) ↦ u.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  exact Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp hy).sub (measurable_const.mul ((measurable_pi_apply i).comp hc1))

private theorem zero_err_of_subsingleton {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    [Subsingleton β] (f g : α → β) :
    μ.real {ω | f ω ≠ g ω} = 0 := by
  have hemp : {ω : α | f ω ≠ g ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact Subsingleton.elim _ _
  rw [hemp, measureReal_empty]

private theorem card_msgTriple_real (M₀ M₁ M₂ : ℕ) :
    (Fintype.card (Fin M₀ × Fin M₁ × Fin M₂) : ℝ) = (M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by
  simp [Fintype.card_prod]; ring

/-! ### 3. Expected Decoding Error Bounds for All Three Message Streams -/

/-- Expected Receiver 1 private-message error probability $P_{e,1}$ over the random codebook
ensemble. -/
theorem expected_errProb₁_le {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero L]
    (p : CodeParams) (hM : p.Margins) (hn : 1 ≤ n)
    (hM₁ : p.r₁ = 0 → M₁ = 1)
    (hn_large : p.r₂ ≠ 0 → (2 * p.Q ^ 2 + p.Q * (1 + p.δ₀)) / ((n : ℝ) * p.δ ^ 2) ≤ 2⁻¹) :
    Integrable (fun cb : Codebook M₀ M₁ M₂ L n ↦ gaussErrProb₁ p.b (p.codeOf cb))
      (p.codebookMeasure M₀ M₁ M₂ L n) ∧
    ∫ cb, gaussErrProb₁ p.b (p.codeOf cb) ∂(p.codebookMeasure M₀ M₁ M₂ L n) ≤
      if p.r₁ = 0 then 0 else
        (6 + 3 * (1 + p.δ₀) + 2 * (p.Q + p.δ)) / ((n : ℝ) * p.δ₀ ^ 2) +
          (if p.r₂ = 0 then 0
            else Real.exp (-(L : ℝ) * ((1 / 2 : ℝ) * (p.Q / p.v_u) ^ ((n : ℝ) / 2) *
              Real.exp (-costaCoverConst p.Q p.γ p.lam * (n : ℝ) * (p.δ + p.δ₀))))) +
          (M₁ : ℝ) * (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) := by
  by_cases hr₁ : p.r₁ = 0
  · simp only [hr₁, ↓reduceIte]
    have h1 : M₁ = 1 := hM₁ hr₁
    have hsub : Subsingleton (Fin M₁) := by subst h1; infer_instance
    have hzero :
        (fun cb : Codebook M₀ M₁ M₂ L n ↦ gaussErrProb₁ p.b (p.codeOf cb)) = fun _ ↦ 0 := by
      ext cb; rw [gaussErrProb₁_def]; exact zero_err_of_subsingleton _ _
    rw [hzero]
    exact ⟨integrable_const 0, by simp⟩
  · simp only [hr₁, ↓reduceIte]
    let P := (p.codebookMeasure M₀ M₁ M₂ L n).prod (gaussNoiseMeasure n)
    refine integral_avg_fiber_le (ν := gaussNoiseMeasure n)
      (fun w ↦ p.measurableSet_err₁_joint w) (fun cb ↦ ?_) (fun w ↦ ?_)
    · rw [gaussErrProb₁_eq_avg p.b (p.codeOf cb) (p.measurable_codeOf_dec₁ cb),
        card_msgTriple_real]
      simp only [Set.mem_ofPred_eq]
    · set badG : Set (Codebook M₀ M₁ M₂ L n × (Fin n → ℝ)) :=
        {q | ¬ p.GoodEvent (q.1.1 w.1) (q.1.2.1 w.2.1) (q.1.2.2 w.2.2) q.2}
      set wrong : {w₁' : Fin M₁ // w₁' ≠ w.2.1} → Set (Codebook M₀ M₁ M₂ L n × (Fin n → ℝ)) :=
        fun w₁' ↦ {q |
          let y₁ := fun i ↦ gaussianChannelY₁ p.b
            (p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i)
            (p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i) (q.2 i)
          (n : ℝ) * p.B₁₁ ≤ ∑ i : Fin n, (y₁ i) ^ 2 ∧
            ∑ i : Fin n, (y₁ i - p.s₁₁ * q.1.2.1 w₁'.1 i) ^ 2 ≤ (n : ℝ) * p.A₁₁}
      have hsub : {q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) |
          ((p.codeOf q.1).dec₁ fun i ↦ gaussianChannelY₁ p.b
            ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i)).2 ≠
            w.2.1} ⊆ badG ∪ ⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong w₁' := by
        intro q hq
        by_cases hG : p.GoodEvent (q.1.1 w.1) (q.1.2.1 w.2.1) (q.1.2.2 w.2.2) q.2
        · right
          have hb := p.goodEvent_rx1_bounds hM hG
          by_contra hno
          simp only [Set.mem_iUnion, not_exists] at hno
          have hdec : p.dec₁Stage1 q.1.2.1 (fun i ↦ gaussianChannelY₁ p.b
              (p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i)
              (p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i) (q.2 i)) = w.2.1 :=
            p.dec₁Stage1_eq_of_unique hr₁ _ _ hb.1 fun w₁' hw₁' ↦ by
              by_contra hne; exact hno ⟨w₁', hne⟩ ⟨hb.2.1, hw₁'⟩
          refine hq ?_
          simp only [codeOf_dec₁, codeOf_enc₁, codeOf_enc₂]
          exact hdec
        · exact Or.inl hG
      have hwrong_le : ∀ w₁' : {x : Fin M₁ // x ≠ w.2.1},
          P.real (wrong w₁') ≤ (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) := fun w₁' ↦ by
        have hmp := p.mp_wrong_c1 (L := L) (n := n) w w₁'.2
        rw [show iidGaussianMeasure n 1 = iidGaussianMeasure n (1 : ℝ).toNNReal by simp] at hmp
        change P.real {q | (n : ℝ) * p.B₁₁ ≤ ∑ i : Fin n, (p.rawY₁
            ((q.1.1 w.1, (q.1.2.1 w.2.1, q.1.2.2 w.2.2)), q.2) i) ^ 2 ∧
          ∑ i : Fin n, (p.rawY₁ ((q.1.1 w.1, (q.1.2.1 w.2.1, q.1.2.2 w.2.2)), q.2) i -
            p.s₁₁ * q.1.2.1 w₁'.1 i) ^ 2 ≤ (n : ℝ) * p.A₁₁} ≤ (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2)
        exact probReal_wrongCodeword_ball_le (φ := p.rawY₁ (L := L) (n := n))
          hn zero_lt_one (hM.hs₁₁_pos hr₁) hM.hA₁₁ (hM.hAB₁₁ hr₁) hmp p.measurable_rawY₁
      have hcard_le : (Fintype.card {x : Fin M₁ // x ≠ w.2.1} : ℝ) ≤ (M₁ : ℝ) := by
        exact_mod_cast (Fintype.card_subtype_le fun x : Fin M₁ ↦ x ≠ w.2.1).trans_eq
          (Fintype.card_fin M₁)
      have hsum_w : P.real (⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong w₁') ≤
          (M₁ : ℝ) * (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) := by
        calc P.real (⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong w₁')
            ≤ ∑ w₁' : {x : Fin M₁ // x ≠ w.2.1}, P.real (wrong w₁') :=
              measureReal_iUnion_fintype_le wrong
          _ ≤ ∑ _ : {x : Fin M₁ // x ≠ w.2.1}, (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) :=
              Finset.sum_le_sum fun w₁' _ ↦ hwrong_le w₁'
          _ = (Fintype.card {x : Fin M₁ // x ≠ w.2.1} : ℝ) * (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) := by
              simp
          _ ≤ (M₁ : ℝ) * (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hcard_le
                (Real.rpow_nonneg (div_nonneg hM.hA₁₁.le (hM.hA₁₁.trans (hM.hAB₁₁ hr₁)).le) _)
      have hbad := p.probReal_not_goodEvent_le (L := L)
        hn hM.hQ hM.hQ0 hM.hQpos hM.hδ hM.hδ₀ hn_large w
      have hu := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le badG _)
      linarith

/-- Expected Receiver 1 common-message error probability $P_{e,0}$ over the random codebook
ensemble. -/
theorem expected_errProb₀_le {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero L]
    (p : CodeParams) (hM : p.Margins) (hn : 1 ≤ n)
    (hM₀ : p.r₀ = 0 → M₀ = 1) (hM₁ : p.r₁ = 0 → M₁ = 1)
    (hn_large : p.r₂ ≠ 0 → (2 * p.Q ^ 2 + p.Q * (1 + p.δ₀)) / ((n : ℝ) * p.δ ^ 2) ≤ 2⁻¹) :
    Integrable (fun cb : Codebook M₀ M₁ M₂ L n ↦ gaussErrProb₀ p.b (p.codeOf cb))
      (p.codebookMeasure M₀ M₁ M₂ L n) ∧
    ∫ cb, gaussErrProb₀ p.b (p.codeOf cb) ∂(p.codebookMeasure M₀ M₁ M₂ L n) ≤
      if p.r₀ = 0 then 0 else
        (6 + 3 * (1 + p.δ₀) + 2 * (p.Q + p.δ)) / ((n : ℝ) * p.δ₀ ^ 2) +
          (if p.r₂ = 0 then 0
            else Real.exp (-(L : ℝ) * ((1 / 2 : ℝ) * (p.Q / p.v_u) ^ ((n : ℝ) / 2) *
              Real.exp (-costaCoverConst p.Q p.γ p.lam * (n : ℝ) * (p.δ + p.δ₀))))) +
          (if p.r₁ = 0 then 0 else (M₁ : ℝ) * (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2)) +
          (M₀ : ℝ) * (p.A₁₀ / p.B₁₀) ^ ((n : ℝ) / 2) := by
  by_cases hr₀ : p.r₀ = 0
  · simp only [hr₀, ↓reduceIte]
    have h0 : M₀ = 1 := hM₀ hr₀
    have hsub : Subsingleton (Fin M₀) := by subst h0; infer_instance
    have hzero :
        (fun cb : Codebook M₀ M₁ M₂ L n ↦ gaussErrProb₀ p.b (p.codeOf cb)) = fun _ ↦ 0 := by
      ext cb; rw [gaussErrProb₀_def]; exact zero_err_of_subsingleton _ _
    rw [hzero]
    exact ⟨integrable_const 0, by simp⟩
  · simp only [hr₀, ↓reduceIte]
    let P := (p.codebookMeasure M₀ M₁ M₂ L n).prod (gaussNoiseMeasure n)
    refine integral_avg_fiber_le (ν := gaussNoiseMeasure n)
      (fun w ↦ p.measurableSet_err₀_joint w) (fun cb ↦ ?_) (fun w ↦ ?_)
    · rw [gaussErrProb₀_eq_avg p.b (p.codeOf cb) (p.measurable_codeOf_dec₁ cb),
        card_msgTriple_real]
      simp only [Set.mem_ofPred_eq]
    · set badG : Set (Codebook M₀ M₁ M₂ L n × (Fin n → ℝ)) :=
        {q | ¬ p.GoodEvent (q.1.1 w.1) (q.1.2.1 w.2.1) (q.1.2.2 w.2.2) q.2}
      set wrong1 : {w₁' : Fin M₁ // w₁' ≠ w.2.1} → Set (Codebook M₀ M₁ M₂ L n × (Fin n → ℝ)) :=
        fun w₁' ↦ {q | p.r₁ ≠ 0 ∧
          let y₁ := fun i ↦ gaussianChannelY₁ p.b
            (p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i)
            (p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i) (q.2 i)
          (n : ℝ) * p.B₁₁ ≤ ∑ i : Fin n, (y₁ i) ^ 2 ∧
            ∑ i : Fin n, (y₁ i - p.s₁₁ * q.1.2.1 w₁'.1 i) ^ 2 ≤ (n : ℝ) * p.A₁₁}
      set wrong0 : {w₀' : Fin M₀ // w₀' ≠ w.1} → Set (Codebook M₀ M₁ M₂ L n × (Fin n → ℝ)) :=
        fun w₀' ↦ {q |
          let y₁' := fun i ↦ gaussianChannelY₁ p.b
            (p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i)
            (p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i) (q.2 i) -
            p.s₁₁ * q.1.2.1 w.2.1 i
          (n : ℝ) * p.B₁₀ ≤ ∑ i : Fin n, (y₁' i) ^ 2 ∧
            ∑ i : Fin n, (y₁' i - p.g₀ * q.1.1 w₀'.1 i) ^ 2 ≤ (n : ℝ) * p.A₁₀}
      have hsub : {q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) |
          ((p.codeOf q.1).dec₁ fun i ↦ gaussianChannelY₁ p.b
            ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i)).1 ≠
            w.1} ⊆ badG ∪ (⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong1 w₁') ∪
              (⋃ w₀' : {x : Fin M₀ // x ≠ w.1}, wrong0 w₀') := by
        intro q hq
        by_cases hG : p.GoodEvent (q.1.1 w.1) (q.1.2.1 w.2.1) (q.1.2.2 w.2.2) q.2
        · have hb := p.goodEvent_rx1_bounds hM hG
          by_contra hno
          simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hno
          have hw1_eq : p.dec₁Stage1 q.1.2.1 (fun i ↦ gaussianChannelY₁ p.b
              (p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i)
              (p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i) (q.2 i)) = w.2.1 := by
            by_cases hr₁ : p.r₁ = 0
            · have h1 : M₁ = 1 := hM₁ hr₁
              have : Subsingleton (Fin M₁) := by subst h1; infer_instance
              exact Subsingleton.elim _ _
            · exact p.dec₁Stage1_eq_of_unique hr₁ _ _ hb.1 fun w₁' hw₁' ↦ by
                by_contra hne; exact hno.1.2 ⟨w₁', hne⟩ ⟨hr₁, hb.2.1, hw₁'⟩
          have hw0_eq : p.dec₁Stage2 q.1.1 (fun i ↦ gaussianChannelY₁ p.b
              (p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i)
              (p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i) (q.2 i) -
              p.s₁₁ * q.1.2.1 w.2.1 i) = w.1 :=
            p.dec₁Stage2_eq_of_unique hr₀ _ _ hb.2.2.1 fun w₀' hw₀' ↦ by
              by_contra hne; exact hno.2 ⟨w₀', hne⟩ ⟨hb.2.2.2, hw₀'⟩
          refine hq ?_
          simp only [codeOf_dec₁, codeOf_enc₁, codeOf_enc₂, hw1_eq]
          exact hw0_eq
        · exact Or.inl (Or.inl hG)
      have hsum_w1 : P.real (⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong1 w₁') ≤
          if p.r₁ = 0 then 0 else (M₁ : ℝ) * (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) := by
        by_cases hr₁ : p.r₁ = 0
        · simp only [hr₁, ↓reduceIte]
          have hemp : (⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong1 w₁') = ∅ := by
            ext q; simp [wrong1, hr₁]
          rw [hemp, measureReal_empty]
        · simp only [hr₁, ↓reduceIte]
          have hcard_le : (Fintype.card {x : Fin M₁ // x ≠ w.2.1} : ℝ) ≤ (M₁ : ℝ) := by
            exact_mod_cast (Fintype.card_subtype_le fun x : Fin M₁ ↦ x ≠ w.2.1).trans_eq
              (Fintype.card_fin M₁)
          have hw1_le : ∀ w₁' : {x : Fin M₁ // x ≠ w.2.1},
              P.real (wrong1 w₁') ≤ (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) := fun w₁' ↦ by
            have hmp := p.mp_wrong_c1 (L := L) (n := n) w w₁'.2
            rw [show iidGaussianMeasure n 1 = iidGaussianMeasure n (1 : ℝ).toNNReal by simp] at hmp
            have hball := probReal_wrongCodeword_ball_le (φ := p.rawY₁ (L := L) (n := n))
              hn zero_lt_one (hM.hs₁₁_pos hr₁) hM.hA₁₁ (hM.hAB₁₁ hr₁) hmp p.measurable_rawY₁
            refine (measureReal_mono (μ := P) ?_).trans hball
            intro q hq; exact hq.2
          calc P.real (⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong1 w₁')
              ≤ ∑ w₁' : {x : Fin M₁ // x ≠ w.2.1}, P.real (wrong1 w₁') :=
                measureReal_iUnion_fintype_le wrong1
            _ ≤ ∑ _ : {x : Fin M₁ // x ≠ w.2.1}, (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) :=
                Finset.sum_le_sum fun w₁' _ ↦ hw1_le w₁'
            _ = (Fintype.card {x : Fin M₁ // x ≠ w.2.1} : ℝ) *
                  (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) := by simp
            _ ≤ (M₁ : ℝ) * (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hcard_le
                  (Real.rpow_nonneg (div_nonneg hM.hA₁₁.le (hM.hA₁₁.trans (hM.hAB₁₁ hr₁)).le) _)
      have hsum_w0 : P.real (⋃ w₀' : {x : Fin M₀ // x ≠ w.1}, wrong0 w₀') ≤
          (M₀ : ℝ) * (p.A₁₀ / p.B₁₀) ^ ((n : ℝ) / 2) := by
        have hcard_le : (Fintype.card {x : Fin M₀ // x ≠ w.1} : ℝ) ≤ (M₀ : ℝ) := by
          exact_mod_cast (Fintype.card_subtype_le fun x : Fin M₀ ↦ x ≠ w.1).trans_eq
            (Fintype.card_fin M₀)
        have hw0_le : ∀ w₀' : {x : Fin M₀ // x ≠ w.1},
            P.real (wrong0 w₀') ≤ (p.A₁₀ / p.B₁₀) ^ ((n : ℝ) / 2) := fun w₀' ↦ by
          have hmp := p.mp_wrong_c0 (L := L) (n := n) w w₀'.2
          rw [show iidGaussianMeasure n 1 = iidGaussianMeasure n (1 : ℝ).toNNReal by simp] at hmp
          change P.real {q | (n : ℝ) * p.B₁₀ ≤ ∑ i : Fin n, (p.rawY₁'
              ((q.1.1 w.1, (q.1.2.1 w.2.1, q.1.2.2 w.2.2)), q.2) i) ^ 2 ∧
            ∑ i : Fin n, (p.rawY₁' ((q.1.1 w.1, (q.1.2.1 w.2.1, q.1.2.2 w.2.2)), q.2) i -
              p.g₀ * q.1.1 w₀'.1 i) ^ 2 ≤ (n : ℝ) * p.A₁₀} ≤ (p.A₁₀ / p.B₁₀) ^ ((n : ℝ) / 2)
          exact probReal_wrongCodeword_ball_le (φ := p.rawY₁' (L := L) (n := n))
            hn zero_lt_one (hM.hg₀_ne hr₀) hM.hA₁₀ (hM.hAB₁₀ hr₀) hmp p.measurable_rawY₁'
        calc P.real (⋃ w₀' : {x : Fin M₀ // x ≠ w.1}, wrong0 w₀')
            ≤ ∑ w₀' : {x : Fin M₀ // x ≠ w.1}, P.real (wrong0 w₀') :=
              measureReal_iUnion_fintype_le wrong0
          _ ≤ ∑ _ : {x : Fin M₀ // x ≠ w.1}, (p.A₁₀ / p.B₁₀) ^ ((n : ℝ) / 2) :=
              Finset.sum_le_sum fun w₀' _ ↦ hw0_le w₀'
          _ = (Fintype.card {x : Fin M₀ // x ≠ w.1} : ℝ) * (p.A₁₀ / p.B₁₀) ^ ((n : ℝ) / 2) := by
              simp
          _ ≤ (M₀ : ℝ) * (p.A₁₀ / p.B₁₀) ^ ((n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hcard_le
                (Real.rpow_nonneg (div_nonneg hM.hA₁₀.le (hM.hA₁₀.trans (hM.hAB₁₀ hr₀)).le) _)
      have hbad := p.probReal_not_goodEvent_le (L := L)
        hn hM.hQ hM.hQ0 hM.hQpos hM.hδ hM.hδ₀ hn_large w
      have hu1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
      have hu2 := measureReal_union_le (μ := P) badG (⋃ w₁', wrong1 w₁')
      linarith

/-- Expected Receiver 2 private-message error probability $P_{e,2}$ over the random codebook
ensemble. -/
theorem expected_errProb₂_le {M₀ M₁ M₂ L n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero L]
    (p : CodeParams) (hM : p.Margins) (hn : 1 ≤ n)
    (hM₁ : p.r₁ = 0 → M₁ = 1) (hM₂ : p.r₂ = 0 → M₂ = 1)
    (hn_large : p.r₂ ≠ 0 → (2 * p.Q ^ 2 + p.Q * (1 + p.δ₀)) / ((n : ℝ) * p.δ ^ 2) ≤ 2⁻¹) :
    Integrable (fun cb : Codebook M₀ M₁ M₂ L n ↦ gaussErrProb₂ p.a (p.codeOf cb))
      (p.codebookMeasure M₀ M₁ M₂ L n) ∧
    ∫ cb, gaussErrProb₂ p.a (p.codeOf cb) ∂(p.codebookMeasure M₀ M₁ M₂ L n) ≤
      if p.r₂ = 0 then 0 else
        (6 + 3 * (1 + p.δ₀) + 2 * (p.Q + p.δ)) / ((n : ℝ) * p.δ₀ ^ 2) +
          Real.exp (-(L : ℝ) * ((1 / 2 : ℝ) * (p.Q / p.v_u) ^ ((n : ℝ) / 2) *
            Real.exp (-costaCoverConst p.Q p.γ p.lam * (n : ℝ) * (p.δ + p.δ₀)))) +
          (if p.r₁ = 0 then 0 else (M₁ : ℝ) * (p.A₂₁ / p.B₂₁) ^ ((n : ℝ) / 2)) +
          ((M₂ : ℝ) * (L : ℝ)) * (p.A_u / p.B_u) ^ ((n : ℝ) / 2) := by
  by_cases hr₂ : p.r₂ = 0
  · simp only [hr₂, ↓reduceIte]
    have h2 : M₂ = 1 := hM₂ hr₂
    have hsub : Subsingleton (Fin M₂) := by subst h2; infer_instance
    have hzero :
        (fun cb : Codebook M₀ M₁ M₂ L n ↦ gaussErrProb₂ p.a (p.codeOf cb)) = fun _ ↦ 0 := by
      ext cb; rw [gaussErrProb₂_def]; exact zero_err_of_subsingleton _ _
    rw [hzero]
    exact ⟨integrable_const 0, by simp⟩
  · simp only [hr₂, ↓reduceIte]
    let P := (p.codebookMeasure M₀ M₁ M₂ L n).prod (gaussNoiseMeasure n)
    refine integral_avg_fiber_le (ν := gaussNoiseMeasure n)
      (fun w ↦ p.measurableSet_err₂_joint w) (fun cb ↦ ?_) (fun w ↦ ?_)
    · rw [gaussErrProb₂_eq_avg p.a (p.codeOf cb) (p.measurable_codeOf_dec₂ cb),
        card_msgTriple_real]
      simp only [Set.mem_ofPred_eq]
    · set badG : Set (Codebook M₀ M₁ M₂ L n × (Fin n → ℝ)) :=
        {q | ¬ p.GoodEvent (q.1.1 w.1) (q.1.2.1 w.2.1) (q.1.2.2 w.2.2) q.2}
      set wrong1 : {w₁' : Fin M₁ // w₁' ≠ w.2.1} → Set (Codebook M₀ M₁ M₂ L n × (Fin n → ℝ)) :=
        fun w₁' ↦ {q | p.r₁ ≠ 0 ∧
          let y₂ := fun i ↦ gaussianChannelY₂ p.a
            (p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i)
            (p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i) (q.2 i)
          (n : ℝ) * p.B₂₁ ≤ ∑ i : Fin n, (y₂ i) ^ 2 ∧
            ∑ i : Fin n, (y₂ i - (p.a * p.s₁₁) * q.1.2.1 w₁'.1 i) ^ 2 ≤ (n : ℝ) * p.A₂₁}
      set wrong2 : {w₂' : Fin M₂ // w₂' ≠ w.2.2} × Fin L →
          Set (Codebook M₀ M₁ M₂ L n × (Fin n → ℝ)) :=
        fun idx ↦ {q |
          let y₂' := fun i ↦ gaussianChannelY₂ p.a
            (p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i)
            (p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i) (q.2 i) -
            (p.a * p.s₁₁) * q.1.2.1 w.2.1 i
          (n : ℝ) * p.B_u ≤ ∑ i : Fin n, (y₂' i) ^ 2 ∧
            ∑ i : Fin n, (y₂' i - p.g_u * q.1.2.2 idx.1.1 idx.2 i) ^ 2 ≤ (n : ℝ) * p.A_u}
      have hsub : {q : Codebook M₀ M₁ M₂ L n × (Fin n → ℝ) |
          (p.codeOf q.1).dec₂ (fun i ↦ gaussianChannelY₂ p.a
            ((p.codeOf q.1).enc₁ (w.1, w.2.1) i) ((p.codeOf q.1).enc₂ (w.1, w.2.2) i) (q.2 i)) ≠
            w.2.2} ⊆ badG ∪ (⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong1 w₁') ∪
              (⋃ idx : {x : Fin M₂ // x ≠ w.2.2} × Fin L, wrong2 idx) := by
        intro q hq
        by_cases hG : p.GoodEvent (q.1.1 w.1) (q.1.2.1 w.2.1) (q.1.2.2 w.2.2) q.2
        · have hb := p.goodEvent_rx2_bounds hM hG
          have hb2 := hb.2.2 hr₂
          by_contra hno
          simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hno
          have hw1_eq : p.dec₂Stage1 q.1.2.1 (fun i ↦ gaussianChannelY₂ p.a
              (p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i)
              (p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i) (q.2 i)) = w.2.1 := by
            by_cases hr₁ : p.r₁ = 0
            · have h1 : M₁ = 1 := hM₁ hr₁
              have : Subsingleton (Fin M₁) := by subst h1; infer_instance
              exact Subsingleton.elim _ _
            · exact p.dec₂Stage1_eq_of_unique hr₁ _ _ hb.1 fun w₁' hw₁' ↦ by
                by_contra hne; exact hno.1.2 ⟨w₁', hne⟩ ⟨hr₁, hb.2.1, hw₁'⟩
          have hw2_eq : (p.dec₂Stage2 q.1.2.2 (fun i ↦ gaussianChannelY₂ p.a
              (p.enc₁Vec (q.1.1 w.1) (q.1.2.1 w.2.1) i)
              (p.enc₂Vec (q.1.1 w.1) (q.1.2.2 w.2.2) i) (q.2 i) -
              (p.a * p.s₁₁) * q.1.2.1 w.2.1 i)).1 = w.2.2 :=
            p.dec₂Stage2_fst_eq_of_unique hr₂ _ _ hb2.1 fun w₂' ℓ' hw₂' ↦ by
              by_contra hne; exact hno.2 (⟨w₂', hne⟩, ℓ') ⟨hb2.2, hw₂'⟩
          refine hq ?_
          simp only [codeOf_dec₂, codeOf_enc₁, codeOf_enc₂, hw1_eq]
          exact hw2_eq
        · exact Or.inl (Or.inl hG)
      have hsum_w1 : P.real (⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong1 w₁') ≤
          if p.r₁ = 0 then 0 else (M₁ : ℝ) * (p.A₂₁ / p.B₂₁) ^ ((n : ℝ) / 2) := by
        by_cases hr₁ : p.r₁ = 0
        · simp only [hr₁, ↓reduceIte]
          have hemp : (⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong1 w₁') = ∅ := by
            ext q; simp [wrong1, hr₁]
          rw [hemp, measureReal_empty]
        · simp only [hr₁, ↓reduceIte]
          have hcard_le : (Fintype.card {x : Fin M₁ // x ≠ w.2.1} : ℝ) ≤ (M₁ : ℝ) := by
            exact_mod_cast (Fintype.card_subtype_le fun x : Fin M₁ ↦ x ≠ w.2.1).trans_eq
              (Fintype.card_fin M₁)
          have hw1_le : ∀ w₁' : {x : Fin M₁ // x ≠ w.2.1},
              P.real (wrong1 w₁') ≤ (p.A₂₁ / p.B₂₁) ^ ((n : ℝ) / 2) := fun w₁' ↦ by
            have hmp := p.mp_wrong_c1 (L := L) (n := n) w w₁'.2
            rw [show iidGaussianMeasure n 1 = iidGaussianMeasure n (1 : ℝ).toNNReal by simp] at hmp
            have hball := probReal_wrongCodeword_ball_le (φ := p.rawY₂ (L := L) (n := n))
              hn zero_lt_one (hM.ha_s₁₁_pos hr₁) hM.hA₂₁ (hM.hAB₂₁ hr₁) hmp p.measurable_rawY₂
            refine (measureReal_mono (μ := P) ?_).trans hball
            intro q hq; exact hq.2
          calc P.real (⋃ w₁' : {x : Fin M₁ // x ≠ w.2.1}, wrong1 w₁')
              ≤ ∑ w₁' : {x : Fin M₁ // x ≠ w.2.1}, P.real (wrong1 w₁') :=
                measureReal_iUnion_fintype_le wrong1
            _ ≤ ∑ _ : {x : Fin M₁ // x ≠ w.2.1}, (p.A₂₁ / p.B₂₁) ^ ((n : ℝ) / 2) :=
                Finset.sum_le_sum fun w₁' _ ↦ hw1_le w₁'
            _ = (Fintype.card {x : Fin M₁ // x ≠ w.2.1} : ℝ) *
                  (p.A₂₁ / p.B₂₁) ^ ((n : ℝ) / 2) := by simp
            _ ≤ (M₁ : ℝ) * (p.A₂₁ / p.B₂₁) ^ ((n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hcard_le
                  (Real.rpow_nonneg (div_nonneg hM.hA₂₁.le (hM.hA₂₁.trans (hM.hAB₂₁ hr₁)).le) _)
      have hsum_w2 : P.real (⋃ idx : {x : Fin M₂ // x ≠ w.2.2} × Fin L, wrong2 idx) ≤
          ((M₂ : ℝ) * (L : ℝ)) * (p.A_u / p.B_u) ^ ((n : ℝ) / 2) := by
        have hmmse := costa_mmse_identities (lam := p.lam) (hM.hQpos hr₂)
        have hvu_pos : 0 < p.v_u := by rw [p.v_u_def, p.γ_def]; exact hmmse.2.1
        have hgu_pos : 0 < p.g_u := by
          rw [p.g_u_def, p.V_y_def, p.v_u_def, p.γ_def]; exact hmmse.2.2.2.1
        have hcard_le : (Fintype.card ({x : Fin M₂ // x ≠ w.2.2} × Fin L) : ℝ) ≤
            (M₂ : ℝ) * (L : ℝ) := by
          rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
          have hsub_le : (Fintype.card {x : Fin M₂ // x ≠ w.2.2} : ℝ) ≤ (M₂ : ℝ) := by
            exact_mod_cast (Fintype.card_subtype_le fun x : Fin M₂ ↦ x ≠ w.2.2).trans_eq
              (Fintype.card_fin M₂)
          exact mul_le_mul_of_nonneg_right hsub_le (Nat.cast_nonneg L)
        have hw2_le : ∀ idx : {x : Fin M₂ // x ≠ w.2.2} × Fin L,
            P.real (wrong2 idx) ≤ (p.A_u / p.B_u) ^ ((n : ℝ) / 2) := fun idx ↦ by
          change P.real {q | (n : ℝ) * p.B_u ≤ ∑ i : Fin n, (p.rawY₂'
              ((q.1.1 w.1, (q.1.2.1 w.2.1, q.1.2.2 w.2.2)), q.2) i) ^ 2 ∧
            ∑ i : Fin n, (p.rawY₂' ((q.1.1 w.1, (q.1.2.1 w.2.1, q.1.2.2 w.2.2)), q.2) i -
              p.g_u * q.1.2.2 idx.1.1 idx.2 i) ^ 2 ≤ (n : ℝ) * p.A_u} ≤
            (p.A_u / p.B_u) ^ ((n : ℝ) / 2)
          exact probReal_wrongCodeword_ball_le (φ := p.rawY₂' (L := L) (n := n))
            hn hvu_pos hgu_pos.ne' (hM.hA_u hr₂) (hM.hAB_u hr₂)
            (p.mp_wrong_u (L := L) (n := n) w idx.1.2 idx.2)
            p.measurable_rawY₂'
        calc P.real (⋃ idx : {x : Fin M₂ // x ≠ w.2.2} × Fin L, wrong2 idx)
            ≤ ∑ idx : {x : Fin M₂ // x ≠ w.2.2} × Fin L, P.real (wrong2 idx) :=
              measureReal_iUnion_fintype_le wrong2
          _ ≤ ∑ _ : {x : Fin M₂ // x ≠ w.2.2} × Fin L, (p.A_u / p.B_u) ^ ((n : ℝ) / 2) :=
              Finset.sum_le_sum fun idx _ ↦ hw2_le idx
          _ = (Fintype.card ({x : Fin M₂ // x ≠ w.2.2} × Fin L) : ℝ) *
                (p.A_u / p.B_u) ^ ((n : ℝ) / 2) := by simp
          _ ≤ ((M₂ : ℝ) * (L : ℝ)) * (p.A_u / p.B_u) ^ ((n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hcard_le
                (Real.rpow_nonneg
                  (div_nonneg (hM.hA_u hr₂).le ((hM.hA_u hr₂).trans (hM.hAB_u hr₂)).le) _)
      have hbad := p.probReal_not_goodEvent_le (L := L)
        hn hM.hQ hM.hQ0 hM.hQpos hM.hδ hM.hδ₀ hn_large w
      simp only [hr₂, ↓reduceIte] at hbad
      have hu1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
      have hu2 := measureReal_union_le (μ := P) badG (⋃ w₁', wrong1 w₁')
      linarith

/-! ### 4. Deterministic Code Extraction and Operational Achievability -/

/-- Any parameter tuple `p : CodeParams` satisfying `Margins` and strict random-coding rate
inequalities yields an operationally achievable Gaussian base rate triple `(p.r₀, p.r₁, p.r₂)`. -/
theorem isAchievableGaussianBaseRate_of_codeParams (p : CodeParams) (hM : p.Margins)
    (hR₀ : p.r₀ ≠ 0 → p.r₀ < 2⁻¹ * Real.log (p.B₁₀ / p.A₁₀))
    (hR₁_1 : p.r₁ ≠ 0 → p.r₁ < 2⁻¹ * Real.log (p.B₁₁ / p.A₁₁))
    (hR₁_2 : p.r₁ ≠ 0 → p.r₁ < 2⁻¹ * Real.log (p.B₂₁ / p.A₂₁))
    (hR₂ : p.r₂ ≠ 0 → p.r₂ + 2⁻¹ * Real.log (p.v_u / p.Q) +
      costaCoverConst p.Q p.γ p.lam * (p.δ + p.δ₀) < 2⁻¹ * Real.log (p.B_u / p.A_u)) :
    IsAchievableGaussianBaseRate p.P₁ p.P₂ p.a p.b (p.r₀, p.r₁, p.r₂) := by
  classical
  rw [isAchievableGaussianBaseRate_iff]
  refine ⟨hM.hr₀, hM.hr₁, hM.hr₂, fun ε hε ↦ ?_⟩
  let rL : ℝ := if p.r₂ = 0 then 0 else
    (2⁻¹ * Real.log (p.v_u / p.Q) + costaCoverConst p.Q p.γ p.lam * (p.δ + p.δ₀) +
      (2⁻¹ * Real.log (p.B_u / p.A_u) - p.r₂)) / 2
  have hrL_nn : 0 ≤ rL := by
    by_cases hr₂ : p.r₂ = 0
    · simp [rL, hr₂]
    · simp only [rL, hr₂, ↓reduceIte]
      have hQpos := hM.hQpos hr₂
      have hvu_ge : p.Q ≤ p.v_u := by
        rw [p.v_u_def]; linarith [mul_nonneg (sq_nonneg p.γ) (sq_nonneg p.lam)]
      have hlog_nn : 0 ≤ Real.log (p.v_u / p.Q) := Real.log_nonneg ((one_le_div hQpos).mpr hvu_ge)
      have hK_nn : 0 ≤ costaCoverConst p.Q p.γ p.lam * (p.δ + p.δ₀) :=
        mul_nonneg (costaCoverConst_pos hQpos p.γ p.lam).le (by linarith [hM.hδ, hM.hδ₀])
      linarith [hR₂ hr₂]
  let M₀ : ℕ → ℕ := fun n ↦ ⌊Real.exp ((n : ℝ) * p.r₀)⌋₊
  let M₁ : ℕ → ℕ := fun n ↦ ⌊Real.exp ((n : ℝ) * p.r₁)⌋₊
  let M₂ : ℕ → ℕ := fun n ↦ ⌊Real.exp ((n : ℝ) * p.r₂)⌋₊
  let L : ℕ → ℕ := fun n ↦ ⌊Real.exp ((n : ℝ) * rL)⌋₊
  let cCheb : ℝ := 6 + 3 * (1 + p.δ₀) + 2 * (p.Q + p.δ)
  let tCheb : ℕ → ℝ := fun n ↦ cCheb / ((n : ℝ) * p.δ₀ ^ 2)
  let tCov : ℕ → ℝ := fun n ↦ if p.r₂ = 0 then 0 else
    Real.exp (-(L n : ℝ) * ((1 / 2 : ℝ) * (p.Q / p.v_u) ^ ((n : ℝ) / 2) *
      Real.exp (-costaCoverConst p.Q p.γ p.lam * (n : ℝ) * (p.δ + p.δ₀))))
  let t11 : ℕ → ℝ := fun n ↦ if p.r₁ = 0 then 0 else (M₁ n : ℝ) * (p.A₁₁ / p.B₁₁) ^ ((n : ℝ) / 2)
  let t10 : ℕ → ℝ := fun n ↦ if p.r₀ = 0 then 0 else (M₀ n : ℝ) * (p.A₁₀ / p.B₁₀) ^ ((n : ℝ) / 2)
  let t21 : ℕ → ℝ := fun n ↦ if p.r₁ = 0 then 0 else (M₁ n : ℝ) * (p.A₂₁ / p.B₂₁) ^ ((n : ℝ) / 2)
  let t22 : ℕ → ℝ := fun n ↦ if p.r₂ = 0 then 0 else
    ((M₂ n : ℝ) * (L n : ℝ)) * (p.A_u / p.B_u) ^ ((n : ℝ) / 2)
  have htCheb : Tendsto tCheb atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (cCheb / p.δ₀ ^ 2) * ((n : ℝ))⁻¹) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := cCheb / p.δ₀ ^ 2)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rwa [mul_zero] at h
    refine h1.congr fun n ↦ ?_
    dsimp only [tCheb]; ring
  have htCov : Tendsto tCov atTop (nhds 0) := by
    by_cases hr₂ : p.r₂ = 0
    · simp [tCov, hr₂]
    · simp only [tCov, hr₂, ↓reduceIte]
      have hQpos := hM.hQpos hr₂
      have hvu_pos : 0 < p.v_u := by
        rw [p.v_u_def, p.γ_def]; exact (costa_mmse_identities (lam := p.lam) hQpos).2.1
      have hrL_gt : 2⁻¹ * Real.log (p.v_u / p.Q) +
          costaCoverConst p.Q p.γ p.lam * (p.δ + p.δ₀) < rL := by
        simp only [rL, hr₂, ↓reduceIte]; linarith [hR₂ hr₂]
      have hlim := tendsto_costa_fail_zero hQpos hvu_pos hrL_nn hrL_gt
      refine hlim.congr fun n ↦ ?_
      dsimp only [L]; congr 1; ring_nf
  have ht11 : Tendsto t11 atTop (nhds 0) := by
    by_cases hr₁ : p.r₁ = 0
    · simp [t11, hr₁]
    · simp only [t11, hr₁, ↓reduceIte]
      refine squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (div_nonneg hM.hA₁₁.le (hM.hA₁₁.trans (hM.hAB₁₁ hr₁)).le) _))
        (fun n ↦ mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le)
          (Real.rpow_nonneg (div_nonneg hM.hA₁₁.le (hM.hA₁₁.trans (hM.hAB₁₁ hr₁)).le) _))
        (tendsto_exp_mul_rpow_zero hM.hA₁₁ (hM.hAB₁₁ hr₁) (hR₁_1 hr₁))
  have ht10 : Tendsto t10 atTop (nhds 0) := by
    by_cases hr₀ : p.r₀ = 0
    · simp [t10, hr₀]
    · simp only [t10, hr₀, ↓reduceIte]
      refine squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (div_nonneg hM.hA₁₀.le (hM.hA₁₀.trans (hM.hAB₁₀ hr₀)).le) _))
        (fun n ↦ mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le)
          (Real.rpow_nonneg (div_nonneg hM.hA₁₀.le (hM.hA₁₀.trans (hM.hAB₁₀ hr₀)).le) _))
        (tendsto_exp_mul_rpow_zero hM.hA₁₀ (hM.hAB₁₀ hr₀) (hR₀ hr₀))
  have ht21 : Tendsto t21 atTop (nhds 0) := by
    by_cases hr₁ : p.r₁ = 0
    · simp [t21, hr₁]
    · simp only [t21, hr₁, ↓reduceIte]
      refine squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (div_nonneg hM.hA₂₁.le (hM.hA₂₁.trans (hM.hAB₂₁ hr₁)).le) _))
        (fun n ↦ mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le)
          (Real.rpow_nonneg (div_nonneg hM.hA₂₁.le (hM.hA₂₁.trans (hM.hAB₂₁ hr₁)).le) _))
        (tendsto_exp_mul_rpow_zero hM.hA₂₁ (hM.hAB₂₁ hr₁) (hR₁_2 hr₁))
  have ht22 : Tendsto t22 atTop (nhds 0) := by
    by_cases hr₂ : p.r₂ = 0
    · simp [t22, hr₂]
    · simp only [t22, hr₂, ↓reduceIte]
      have hA := hM.hA_u hr₂
      have hAB := hM.hAB_u hr₂
      have hr2L : p.r₂ + rL < 2⁻¹ * Real.log (p.B_u / p.A_u) := by
        simp only [rL, hr₂, ↓reduceIte]; linarith [hR₂ hr₂]
      refine squeeze_zero
        (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Real.rpow_nonneg (div_nonneg hA.le (hA.trans hAB).le) _))
        (fun n ↦ ?_)
        (tendsto_exp_mul_rpow_zero hA hAB hr2L)
      have hprod : (M₂ n : ℝ) * (L n : ℝ) ≤ Real.exp ((n : ℝ) * (p.r₂ + rL)) := by
        calc (M₂ n : ℝ) * (L n : ℝ)
            ≤ Real.exp ((n : ℝ) * p.r₂) * Real.exp ((n : ℝ) * rL) :=
              mul_le_mul (Nat.floor_le (Real.exp_pos _).le) (Nat.floor_le (Real.exp_pos _).le)
                (Nat.cast_nonneg _) (Real.exp_pos _).le
          _ = Real.exp ((n : ℝ) * (p.r₂ + rL)) := by rw [← Real.exp_add]; congr 1; ring
      exact mul_le_mul_of_nonneg_right hprod
        (Real.rpow_nonneg (div_nonneg hA.le (hA.trans hAB).le) _)
  let Btot : ℕ → ℝ := fun n ↦
    3 * tCheb n + 3 * tCov n + 2 * t11 n + t10 n + t21 n + t22 n
  have hBtot : Tendsto Btot atTop (nhds 0) := by
    have h0 : (0 : ℝ) = 3 * 0 + 3 * 0 + 2 * 0 + 0 + 0 + 0 := by norm_num
    rw [h0]
    exact (((((htCheb.const_mul 3).add (htCov.const_mul 3)).add (ht11.const_mul 2)).add
      ht10).add ht21).add ht22
  have hEv_err : ∀ᶠ n : ℕ in atTop, Btot n ≤ ε :=
    hBtot.eventually (Iic_mem_nhds hε)
  rcases Filter.eventually_atTop.mp hEv_err with ⟨N_err, hN_err⟩
  rcases blockRate_floor_exp_ge hM.hr₀ hε with ⟨N_r0, hN_r0⟩
  rcases blockRate_floor_exp_ge hM.hr₁ hε with ⟨N_r1, hN_r1⟩
  rcases blockRate_floor_exp_ge hM.hr₂ hε with ⟨N_r2, hN_r2⟩
  let N_cov : ℕ := Nat.ceil (2 * (2 * p.Q ^ 2 + p.Q * (1 + p.δ₀)) / p.δ ^ 2) + 1
  refine ⟨max (max (max N_err N_cov) (max N_r0 N_r1)) N_r2, fun n hn hn1 ↦ ?_⟩
  have hn_err : N_err ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn_cov : N_cov ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn_r0 : N_r0 ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hn_r1 : N_r1 ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hn_r2 : N_r2 ≤ n := le_trans (le_max_right _ _) hn
  have hM0_pos : 1 ≤ M₀ n :=
    Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hM.hr₀))
  have hM1_pos : 1 ≤ M₁ n :=
    Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hM.hr₁))
  have hM2_pos : 1 ≤ M₂ n :=
    Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hM.hr₂))
  have hL_pos : 1 ≤ L n :=
    Nat.le_floor (by simpa using Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hrL_nn))
  have : NeZero (M₀ n) := ⟨by omega⟩
  have : NeZero (M₁ n) := ⟨by omega⟩
  have : NeZero (M₂ n) := ⟨by omega⟩
  have : NeZero (L n) := ⟨by omega⟩
  have hM0_0 : p.r₀ = 0 → M₀ n = 1 := fun h ↦ by simp [M₀, h]
  have hM1_0 : p.r₁ = 0 → M₁ n = 1 := fun h ↦ by simp [M₁, h]
  have hM2_0 : p.r₂ = 0 → M₂ n = 1 := fun h ↦ by simp [M₂, h]
  have hn_large : p.r₂ ≠ 0 → (2 * p.Q ^ 2 + p.Q * (1 + p.δ₀)) / ((n : ℝ) * p.δ ^ 2) ≤ 2⁻¹ := by
    intro _
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hδsq : 0 < p.δ ^ 2 := sq_pos_of_pos hM.hδ
    rw [div_le_iff₀ (mul_pos hn_pos hδsq)]
    have hceil : 2 * (2 * p.Q ^ 2 + p.Q * (1 + p.δ₀)) / p.δ ^ 2 ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil (2 * (2 * p.Q ^ 2 + p.Q * (1 + p.δ₀)) / p.δ ^ 2)
      have h2 : (Nat.ceil (2 * (2 * p.Q ^ 2 + p.Q * (1 + p.δ₀)) / p.δ ^ 2) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by dsimp only [N_cov] at hn_cov; omega)
      exact h1.trans h2
    have hmul := (div_le_iff₀ hδsq).mp hceil
    linarith
  have he1 := p.expected_errProb₁_le (M₀ := M₀ n) (M₁ := M₁ n) (M₂ := M₂ n) (L := L n) (n := n)
    hM hn1 hM1_0 hn_large
  have he0 := p.expected_errProb₀_le (M₀ := M₀ n) (M₁ := M₁ n) (M₂ := M₂ n) (L := L n) (n := n)
    hM hn1 hM0_0 hM1_0 hn_large
  have he2 := p.expected_errProb₂_le (M₀ := M₀ n) (M₁ := M₁ n) (M₂ := M₂ n) (L := L n) (n := n)
    hM hn1 hM1_0 hM2_0 hn_large
  have htCheb_nn : 0 ≤ tCheb n := by
    dsimp only [tCheb, cCheb]
    have hQ := hM.hQ
    have hδ := hM.hδ
    have hδ₀ := hM.hδ₀
    positivity
  have htCov_nn : 0 ≤ tCov n := by
    dsimp only [tCov]; split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have ht11_nn : 0 ≤ t11 n := by
    dsimp only [t11]; split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (div_nonneg hM.hA₁₁.le (hM.hA₁₁.trans (hM.hAB₁₁ h)).le) _)
  have ht21_nn : 0 ≤ t21 n := by
    dsimp only [t21]; split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (div_nonneg hM.hA₂₁.le (hM.hA₂₁.trans (hM.hAB₂₁ h)).le) _)
  let μCB := p.codebookMeasure (M₀ n) (M₁ n) (M₂ n) (L n) n
  have h1_le : ∫ cb, gaussErrProb₁ p.b (p.codeOf cb) ∂μCB ≤ tCheb n + tCov n + t11 n := by
    refine he1.2.trans ?_
    by_cases hr₁ : p.r₁ = 0
    · simp only [hr₁, ↓reduceIte]; linarith
    · simp only [hr₁, ↓reduceIte, tCheb, cCheb, tCov, t11]; linarith
  have h0_le : ∫ cb, gaussErrProb₀ p.b (p.codeOf cb) ∂μCB ≤
      tCheb n + tCov n + t11 n + t10 n := by
    refine he0.2.trans ?_
    by_cases hr₀ : p.r₀ = 0
    · simp only [hr₀, ↓reduceIte, t10]; linarith
    · simp only [hr₀, ↓reduceIte, tCheb, cCheb, tCov, t11, t10]; linarith
  have h2_le : ∫ cb, gaussErrProb₂ p.a (p.codeOf cb) ∂μCB ≤
      tCheb n + tCov n + t21 n + t22 n := by
    refine he2.2.trans ?_
    by_cases hr₂ : p.r₂ = 0
    · simp only [hr₂, ↓reduceIte, t22]; linarith
    · simp only [hr₂, ↓reduceIte, tCheb, cCheb, tCov, t21, t22]; linarith
  have h01_int : Integrable (fun cb : Codebook (M₀ n) (M₁ n) (M₂ n) (L n) n ↦
      gaussErrProb₀ p.b (p.codeOf cb) + gaussErrProb₁ p.b (p.codeOf cb)) μCB :=
    he0.1.add he1.1
  have hsum_int : Integrable (fun cb : Codebook (M₀ n) (M₁ n) (M₂ n) (L n) n ↦
      gaussErrProb₀ p.b (p.codeOf cb) + gaussErrProb₁ p.b (p.codeOf cb) +
        gaussErrProb₂ p.a (p.codeOf cb)) μCB :=
    h01_int.add he2.1
  have hsum_le : ∫ cb, (gaussErrProb₀ p.b (p.codeOf cb) + gaussErrProb₁ p.b (p.codeOf cb) +
      gaussErrProb₂ p.a (p.codeOf cb)) ∂μCB ≤ ε := by
    rw [integral_add h01_int he2.1, integral_add he0.1 he1.1]
    have hB := hN_err n hn_err
    dsimp only [Btot] at hB
    linarith
  rcases exists_of_integral_le hsum_int hsum_le with ⟨cb, hcb⟩
  have hnn0 : 0 ≤ gaussErrProb₀ p.b (p.codeOf cb) := by
    rw [gaussErrProb₀_def]; exact measureReal_nonneg
  have hnn1 : 0 ≤ gaussErrProb₁ p.b (p.codeOf cb) := by
    rw [gaussErrProb₁_def]; exact measureReal_nonneg
  have hnn2 : 0 ≤ gaussErrProb₂ p.a (p.codeOf cb) := by
    rw [gaussErrProb₂_def]; exact measureReal_nonneg
  exact ⟨M₀ n, M₁ n, M₂ n, inferInstance, inferInstance, inferInstance, p.codeOf cb,
    p.measurable_codeOf_dec₁ cb, p.measurable_codeOf_dec₂ cb,
    p.power₁_codeOf hM.hP₁ hn1 cb, p.power₂_codeOf hM.hP₂ hn1 cb,
    hN_r0 n hn_r0 hn1, hN_r1 n hn_r1 hn1, hN_r2 n hn_r2 hn1,
    by linarith, by linarith, by linarith⟩

end CodeParams

end Papers.arxiv_0812_4985

end
