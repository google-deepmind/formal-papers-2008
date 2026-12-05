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

public import Papers.arxiv_0804_1382.DiscreteEnsemble

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete WT-HI Achievability (Theorem 1)

Operational achievability proof of Theorem 1 (Eqs. (4)–(9)) of `arXiv:0804.1382v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `isAchievableSecrecyRate_of_lt_singleLetterSecrecyRate` (Theorem 1),
- `isAchievableSecrecyRateApprox_singleLetterSecrecyRate`,
- `singleLetterSecrecyRate_le_secrecyCapacity`.

## Source correspondence
In `IASC_v10.tex` (`arXiv:0804.1382v1`):
- Section II (Eqs. (2)–(3), lines 233–245): `singleLetterSecrecyRate_le_secrecyCapacity`.
- Section III (Theorem 1, Eqs. (4)–(9), lines 248–319):
  `isAchievableSecrecyRate_of_lt_singleLetterSecrecyRate`,
  `isAchievableSecrecyRateApprox_singleLetterSecrecyRate`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0804_1382

/-! ### Operational discrete WT-HI achievability (Theorem 1) -/

section Theorem1DiscreteAchievability

private lemma rpow2_codebook_props (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    let M := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r))
    0 < M ∧ (2 : ℝ) ^ ((n : ℝ) * r) ≤ (M : ℝ) ∧ (M : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * r) ∧
      (M : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-(n : ℝ) * r) := by
  intro M
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hr)
  have hle : (2 : ℝ) ^ ((n : ℝ) * r) ≤ M := Nat.le_ceil _
  have hub : (M : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * r) :=
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hinv : (M : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-(n : ℝ) * r) := by
    rw [neg_mul, Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (by linarith) hle
  exact ⟨Nat.ceil_pos.mpr (by linarith), hle, hub, hinv⟩

private lemma two_rpow_neg_le_inv_mul (n : ℕ) (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    (2 : ℝ) ^ (-(n : ℝ) * η) ≤ ((n : ℝ) * (η * Real.log 2))⁻¹ := by
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    show Real.log 2 * (-(n : ℝ) * η) = -((n : ℝ) * (η * Real.log 2)) by ring, Real.exp_neg]
  exact inv_anti₀ (mul_pos hn' (mul_pos hη hlog2))
    (by linarith [Real.add_one_le_exp ((n : ℝ) * (η * Real.log 2))])

private lemma exists_good_binningCode {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) {n M_s M_d M₂ : ℕ} (hn : 1 ≤ n)
    (hMs : 0 < M_s) (hMd : 0 < M_d) (hM2 : 0 < M₂)
    (dec : (Fin M_s × Fin M_d → Fin n → 𝒳₁) → (Fin M₂ → Fin n → 𝒳₂) →
      (Fin n → 𝒴₁) → Fin M_s)
    {R_s ε : ℝ} (hε : 0 < ε) (hMs_lb : (2 : ℝ) ^ ((n : ℝ) * R_s) ≤ (M_s : ℝ))
    (herr_bd : (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin M₂ → Fin n → 𝒳₂,
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
          (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
          let _ : NeZero M_s := ⟨hMs.ne'⟩; let _ : NeZero M_d := ⟨hMd.ne'⟩
          let _ : NeZero M₂ := ⟨hM2.ne'⟩
          avgBlockErrorWTHI W (binningCode c₁ c₂ (dec c₁ c₂))) ≤ ε / 2)
    (hmi_bd : (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin M₂ → Fin n → 𝒳₂,
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
          (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
          let _ : NeZero M_s := ⟨hMs.ne'⟩; let _ : NeZero M_d := ⟨hMd.ne'⟩
          let _ : NeZero M₂ := ⟨hM2.ne'⟩
          let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
          (mutualInfo (codeMessageEavesdropperPMF W
            (binningCode c₁ c₂ (dec c₁ c₂))).toMeasure).toReal) ≤
        (n : ℝ) * Real.log 2 * ε / 2) :
    ∃ (M : ℕ) (_ : NeZero M) (C : WiretapHelperCode 𝒳₁ 𝒳₂ 𝒴₁ n M),
      (2 : ℝ) ^ ((n : ℝ) * R_s) ≤ (M : ℝ) ∧ avgBlockErrorWTHI W C ≤ ε ∧
        R_s - equivocationRateWTHI W C ≤ ε := by
  let _ : NeZero M_s := ⟨hMs.ne'⟩; let _ : NeZero M_d := ⟨hMd.ne'⟩
  let _ : NeZero M₂ := ⟨hM2.ne'⟩
  let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
  let p₁ₙ := PMF.pi fun _ : Fin n ↦ p₁; let p₂ₙ := PMF.pi fun _ : Fin n ↦ p₂
  let P₁ := PMF.pi fun _ : Fin M_s × Fin M_d ↦ p₁ₙ; let P₂ := PMF.pi fun _ : Fin M₂ ↦ p₂ₙ
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let err (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) (c₂ : Fin M₂ → Fin n → 𝒳₂) :=
    avgBlockErrorWTHI W (binningCode c₁ c₂ (dec c₁ c₂))
  let mi (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) (c₂ : Fin M₂ → Fin n → 𝒳₂) :=
    (mutualInfo (codeMessageEavesdropperPMF W (binningCode c₁ c₂ (dec c₁ c₂))).toMeasure).toReal
  let φ (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) (c₂ : Fin M₂ → Fin n → 𝒳₂) :=
    ε⁻¹ * err c₁ c₂ + ((n : ℝ) * Real.log 2 * ε)⁻¹ * mi c₁ c₂
  have hsum1 : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal) = 1 := by
    simp_rw [← Finset.mul_sum, P₂.sum_toReal_eq_one, mul_one]; exact P₁.sum_toReal_eq_one
  have hφ : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * φ c₁ c₂) ≤ 1 := by
    simp_rw [φ, mul_add, mul_left_comm ((P₁ _).toReal * (P₂ _).toReal), Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 : ε⁻¹ * (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * err c₁ c₂) ≤ 1 / 2 :=
      (inv_mul_le_iff₀ hε).mpr (herr_bd.trans_eq (by ring))
    have h2 : ((n : ℝ) * Real.log 2 * ε)⁻¹ *
        (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * mi c₁ c₂) ≤ 1 / 2 :=
      (inv_mul_le_iff₀ (by positivity : 0 < (n : ℝ) * Real.log 2 * ε)).mpr
        (hmi_bd.trans_eq (by ring))
    linarith
  have hex : ∃ c₁ c₂, φ c₁ c₂ ≤ 1 := by
    by_contra hnot
    push Not at hnot
    have hlt : 1 < ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * φ c₁ c₂ := by
      have hsub : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * (φ c₁ c₂ - 1)) =
          (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * φ c₁ c₂) - 1 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
      have hpos : 0 < ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * (φ c₁ c₂ - 1) := by
        obtain ⟨c₁₀, hc₁₀⟩ := P₁.support_nonempty
        obtain ⟨c₂₀, hc₂₀⟩ := P₂.support_nonempty
        have h10 : 0 < (P₁ c₁₀).toReal :=
          ENNReal.toReal_pos ((P₁.mem_support_iff c₁₀).mp hc₁₀) (P₁.apply_ne_top _)
        have h20 : 0 < (P₂ c₂₀).toReal :=
          ENNReal.toReal_pos ((P₂.mem_support_iff c₂₀).mp hc₂₀) (P₂.apply_ne_top _)
        have hm0 : 0 < (P₁ c₁₀).toReal * (P₂ c₂₀).toReal * (φ c₁₀ c₂₀ - 1) :=
          mul_pos (mul_pos h10 h20) (sub_pos.mpr (hnot c₁₀ c₂₀))
        refine lt_of_lt_of_le hm0 (Finset.single_le_sum (f := fun c₂ ↦ (P₁ c₁₀).toReal *
            (P₂ c₂).toReal * (φ c₁₀ c₂ - 1)) (fun _ _ ↦ mul_nonneg (by positivity)
              (sub_nonneg.mpr (hnot _ _).le)) (Finset.mem_univ c₂₀) |>.trans
          (Finset.single_le_sum (f := fun c₁ ↦ ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
            (φ c₁ c₂ - 1)) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
              (sub_nonneg.mpr (hnot _ _).le)) (Finset.mem_univ c₁₀)))
      linarith
    linarith
  obtain ⟨c₁, c₂, hc⟩ := hex
  have herr_nn : 0 ≤ err c₁ c₂ := by
    dsimp [err]; rw [avgBlockError_binningCode_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hmi_nn : 0 ≤ mi c₁ c₂ := ENNReal.toReal_nonneg
  have herr_le : err c₁ c₂ ≤ ε := by
    have := mul_nonneg (by positivity : 0 ≤ ((n : ℝ) * Real.log 2 * ε)⁻¹) hmi_nn
    exact ((inv_mul_le_iff₀ hε).mp (by dsimp [φ] at hc; linarith)).trans_eq (mul_one _)
  have hmi_le : mi c₁ c₂ ≤ (n : ℝ) * Real.log 2 * ε := by
    have := mul_nonneg (by positivity : 0 ≤ ε⁻¹) herr_nn
    exact ((inv_mul_le_iff₀ (by positivity : 0 < (n : ℝ) * Real.log 2 * ε)).mp
      (by dsimp [φ] at hc; linarith)).trans_eq (mul_one _)
  have heq_le : R_s - equivocationRateWTHI W (binningCode c₁ c₂ (dec c₁ c₂)) ≤ ε := by
    rw [equivocationRateWTHI_eq_logb_sub_mutualInfo, Real.logb]
    have hlogM : (n : ℝ) * R_s * Real.log 2 ≤ Real.log (M_s : ℝ) := by
      simpa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] using
        Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hMs_lb
    have hdiv : (n : ℝ) * Real.log 2 * (R_s - (Real.log (M_s : ℝ) / Real.log 2 / n -
        mi c₁ c₂ / (n * Real.log 2))) =
        (n : ℝ) * R_s * Real.log 2 - Real.log (M_s : ℝ) + mi c₁ c₂ := by
      field_simp [hn_pos.ne', hlog2.ne']; ring
    exact le_of_mul_le_mul_left (hdiv ▸ by linarith) (mul_pos hn_pos hlog2)
  exact ⟨M_s, inferInstance, binningCode c₁ c₂ (dec c₁ c₂), hMs_lb, herr_le, heq_le⟩

private lemma achievable_of_productSecrecyRate {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) {R_s rs r1 r2 r1d : ℝ} (hRs0 : 0 ≤ R_s) (hRs : R_s < rs)
    (hr1d : 0 ≤ r1d) (hrs : rs + r1d = r1)
    (hr1 : (r1, r2) ∈ closedMacRegion (condMutualInfo₁Receiver W p₁ p₂)
        (condMutualInfo₂Receiver W p₁ p₂) (jointMutualInfoReceiver W p₁ p₂) ∪
      closedSingleRegion (marginalMutualInfoReceiver W p₁ p₂)
        (condMutualInfo₂Receiver W p₁ p₂))
    (hr2 : (r1d, r2) ∉ openMacRegion (condMutualInfo₁Eavesdropper W p₁ p₂)
        (condMutualInfo₂Eavesdropper W p₁ p₂) (jointMutualInfoEavesdropper W p₁ p₂) ∪
      openSingleRegion (marginalMutualInfoEavesdropper W p₁ p₂)
        (condMutualInfo₂Eavesdropper W p₁ p₂)) :
    IsAchievableSecrecyRate W R_s := by
  let I1 := marginalMutualInfoReceiver W p₁ p₂
  let I1g2 := condMutualInfo₁Receiver W p₁ p₂
  let I2g1 := condMutualInfo₂Receiver W p₁ p₂
  let I12 := jointMutualInfoReceiver W p₁ p₂
  let J1 := marginalMutualInfoEavesdropper W p₁ p₂
  let J1g2 := condMutualInfo₁Eavesdropper W p₁ p₂
  let J2g1 := condMutualInfo₂Eavesdropper W p₁ p₂
  let J12 := jointMutualInfoEavesdropper W p₁ p₂
  let J2 := channelMutualInfo p₂ (fun x₂ ↦ p₁.bind fun x₁ ↦ eavesdropperChannel W x₁ x₂)
  have hr2_nn : 0 ≤ r2 := by
    rcases hr1 with hm | hs
    · exact (mem_closedMacRegion_iff.mp hm).2.1
    · exact (mem_closedSingleRegion_iff.mp hs).2.1
  have hr1_le : r1 ≤ I1g2 := by
    rcases hr1 with hm | hs
    · exact (mem_closedMacRegion_iff.mp hm).2.2.1
    · exact (mem_closedSingleRegion_iff.mp hs).2.2.1.trans
        (marginalMutualInfoReceiver_le_condMutualInfo₁ W p₁ p₂)
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hn_ceil_inv (K_exp C η ε : ℝ) (hK : 0 ≤ K_exp) (hC : 0 ≤ C) (hη : 0 < η) (hε : 0 < ε)
      (n : ℕ) (hn : Nat.ceil (2 * (C + K_exp / (η * Real.log 2)) / ε) + 1 ≤ n) :
      C / (n : ℝ) + K_exp * (2 : ℝ) ^ (-(n : ℝ) * η) ≤ ε / 2 := by
    have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h2 : K_exp * (2 : ℝ) ^ (-(n : ℝ) * η) ≤ (K_exp / (η * Real.log 2)) / (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (two_rpow_neg_le_inv_mul n hn1 hη) hK).trans_eq
        (by field_simp [hn'.ne', hη.ne', hlog2.ne'])
    have hc : (Nat.ceil (2 * (C + K_exp / (η * Real.log 2)) / ε) : ℝ) ≤ n := by
      exact_mod_cast Nat.le_of_succ_le hn
    have hdiv : (C + K_exp / (η * Real.log 2)) / n ≤ ε / 2 :=
      (div_le_iff₀ hn').mpr (by linarith [(div_le_iff₀ hε).mp ((Nat.le_ceil _).trans hc)])
    calc C / n + K_exp * (2 : ℝ) ^ (-(n : ℝ) * η)
        ≤ (C + K_exp / (η * Real.log 2)) / n := by rw [add_div]; exact add_le_add le_rfl h2
      _ ≤ ε / 2 := by linarith
  have hmi_n_bound (C_exp C_v η ε : ℝ) (hCe : 0 ≤ C_exp) (hCv : 0 ≤ C_v) (hη : 0 < η)
      (hε : 0 < ε) (n : ℕ)
      (hn : Nat.ceil (2 * (C_exp / (η * Real.log 2) + C_v) / (Real.log 2 * ε)) + 1 ≤ n) :
      C_exp * (2 : ℝ) ^ (-(n : ℝ) * η) + (n : ℝ) * C_v / (n : ℝ) ≤
        (n : ℝ) * Real.log 2 * ε / 2 := by
    have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h1 : C_exp * (2 : ℝ) ^ (-(n : ℝ) * η) ≤ C_exp / (η * Real.log 2) := by
      calc C_exp * (2 : ℝ) ^ (-(n : ℝ) * η)
          ≤ C_exp * ((n : ℝ) * (η * Real.log 2))⁻¹ :=
            mul_le_mul_of_nonneg_left (two_rpow_neg_le_inv_mul n hn1 hη) hCe
        _ = (n : ℝ)⁻¹ * (C_exp / (η * Real.log 2)) := by ring
        _ ≤ 1 * (C_exp / (η * Real.log 2)) :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn1))
              (div_nonneg hCe (mul_pos hη hlog2).le)
        _ = C_exp / (η * Real.log 2) := one_mul _
    have h2 : (n : ℝ) * C_v / (n : ℝ) = C_v := mul_div_cancel_left₀ C_v hn'.ne'
    have hc : (Nat.ceil (2 * (C_exp / (η * Real.log 2) + C_v) / (Real.log 2 * ε)) : ℝ) ≤ n := by
      exact_mod_cast Nat.le_of_succ_le hn
    have h3 := (div_le_iff₀ (mul_pos hlog2 hε)).mp ((Nat.le_ceil _).trans hc)
    nlinarith
  obtain ⟨p₁_min, hp1_pos, hp1_le1, hp1_min⟩ := min_support_pos p₁
  obtain ⟨p₂_min, hp2_pos, hp2_le1, hp2_min⟩ := min_support_pos p₂
  refine ⟨hRs0, fun ε hε ↦ ?_⟩
  by_cases hE1 : J1g2 ≤ r1d
  · let η := (rs - R_s) / 4; have hη : 0 < η := div_pos (sub_pos.mpr hRs) (by norm_num)
    let r_d' := r1d + η; let θ := R_s + r_d' + η; let δ_e := η / 2; let γ := J1g2 + δ_e
    have hθ : θ < I1g2 := by dsimp [θ, r_d', η]; linarith
    let δ_r := I1g2 - θ; have hδr : 0 < δ_r := sub_pos.mpr hθ
    let Wt_r : DiscreteChannel 𝒳₁ (𝒳₂ × 𝒴₁) :=
      fun x₁ ↦ p₂.bind fun x₂ ↦ (receiverChannel W x₁ x₂).map (Prod.mk x₂)
    let Wt_e : DiscreteChannel 𝒳₁ (𝒳₂ × 𝒴₂) :=
      fun x₁ ↦ p₂.bind fun x₂ ↦ (eavesdropperChannel W x₁ x₂).map (Prod.mk x₂)
    let C_err := channelInfoVariance p₁ Wt_r / δ_r ^ 2
    have hCerr : 0 ≤ C_err := div_nonneg (channelInfoVariance_nonneg _ _) (sq_nonneg _)
    let C_v := (Real.log 2 + Real.log (p₁_min⁻¹)) * (channelInfoVariance p₁ Wt_e / δ_e ^ 2)
    have hCv : 0 ≤ C_v := mul_nonneg (add_nonneg hlog2.le
      (Real.log_nonneg ((one_le_inv₀ hp1_pos).mpr hp1_le1)))
      (div_nonneg (channelInfoVariance_nonneg _ _) (sq_nonneg _))
    refine ⟨max (Nat.ceil (2 * (C_err + 4 / (η * Real.log 2)) / ε) + 1)
      (Nat.ceil (2 * (1 / (δ_e * Real.log 2) + C_v) / (Real.log 2 * ε)) + 1), fun n hn ↦ ?_⟩
    obtain ⟨hn_err, hn_mi⟩ := max_le_iff.mp hn
    have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hn_err
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    obtain ⟨hMs_pos, hMs_lb, hMs_ub, _⟩ := rpow2_codebook_props n hRs0
    obtain ⟨hMd_pos, _, hMd_ub, hMd_inv⟩ := rpow2_codebook_props n (add_nonneg hr1d hη.le)
    let M_s := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_s))
    let M_d := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_d'))
    have _ : NeZero M_s := ⟨hMs_pos.ne'⟩
    have _ : NeZero M_d := ⟨hMd_pos.ne'⟩
    obtain ⟨dec, hdec_bd⟩ := avgBlockError_condM1_binning_le W p₁ p₂ hn1 hMs_pos hMd_pos θ hθ
    have hsc_bd := softCovering_single_expectation_bound W p₁ p₂ hn1 hMs_pos hMd_pos
      (fun _ ↦ 0) (by positivity : 0 < δ_e) (rfl : γ = J1g2 + δ_e) hp1_pos hp1_le1 hp1_min
    have herr_final : (∑ c₁, ∑ c₂, (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
        avgBlockErrorWTHI W (binningCode c₁ c₂ (dec c₁ c₂))) ≤ ε / 2 := by
      refine hdec_bd.trans (le_trans (add_le_add ?_ ?_)
        (hn_ceil_inv 4 C_err η ε (by norm_num) hCerr hη hε n hn_err))
      · rw [div_div, mul_comm (n : ℝ), ← div_div]
      · have hexp : (2 : ℝ) ^ ((n : ℝ) * R_s) * (2 : ℝ) ^ ((n : ℝ) * r_d') *
            (2 : ℝ) ^ (-(n : ℝ) * θ) = (2 : ℝ) ^ (-(n : ℝ) * η) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; dsimp [θ]; ring
        calc (M_s * M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ)
            ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * R_s)) * (2 * (2 : ℝ) ^ ((n : ℝ) * r_d')) *
                (2 : ℝ) ^ (-(n : ℝ) * θ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hMs_ub hMd_ub (by positivity) (by positivity)) (by positivity)
          _ = 4 * ((2 : ℝ) ^ ((n : ℝ) * R_s) * (2 : ℝ) ^ ((n : ℝ) * r_d') *
                (2 : ℝ) ^ (-(n : ℝ) * θ)) := by ring
          _ = 4 * (2 : ℝ) ^ (-(n : ℝ) * η) := by rw [hexp]
    have hmi_final : (∑ c₁, ∑ c₂, (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
        let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
        (mutualInfo (codeMessageEavesdropperPMF W
          (binningCode c₁ c₂ (dec c₁ c₂))).toMeasure).toReal) ≤
        (n : ℝ) * Real.log 2 * ε / 2 := by
      have hconst (c₁ c₂) :
          codeMessageEavesdropperPMF W (binningCode c₁ c₂ (dec c₁ c₂)) =
          codeMessageEavesdropperPMF W (binningCode c₁ c₂ (fun _ ↦ 0)) := by
        simp [codeMessageEavesdropperPMF_def]
      simp_rw [hconst]
      refine hsc_bd.trans (le_trans (add_le_add ?_ ?_)
        (hmi_n_bound 1 C_v δ_e ε zero_le_one hCv (by positivity) hε n hn_mi))
      · have hexp : (2 : ℝ) ^ (-(n : ℝ) * r_d') * (2 : ℝ) ^ ((n : ℝ) * γ) ≤
            (2 : ℝ) ^ (-(n : ℝ) * δ_e) := by
          rw [← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [γ, r_d', δ_e]; nlinarith)
        calc (M_d : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ)
            ≤ (2 : ℝ) ^ (-(n : ℝ) * r_d') * (2 : ℝ) ^ ((n : ℝ) * γ) :=
              mul_le_mul_of_nonneg_right hMd_inv (by positivity)
          _ ≤ 1 * (2 : ℝ) ^ (-(n : ℝ) * δ_e) := by rw [one_mul]; exact hexp
      · have hlog_le : Real.log 2 + (n : ℝ) * Real.log (p₁_min⁻¹) ≤
            (n : ℝ) * (Real.log 2 + Real.log (p₁_min⁻¹)) := by
          rw [mul_add]; exact add_le_add
            (le_mul_of_one_le_left hlog2.le (Nat.one_le_cast.mpr hn1)) le_rfl
        have hv_nn : 0 ≤ channelInfoVariance p₁ Wt_e / ((n : ℝ) * δ_e ^ 2) :=
          div_nonneg (channelInfoVariance_nonneg _ _) (by positivity)
        refine (mul_le_mul_of_nonneg_right hlog_le hv_nn).trans_eq ?_
        dsimp [C_v, Wt_e]; field_simp [hn'.ne', (by positivity : δ_e ≠ 0)]
    exact exists_good_binningCode W p₁ p₂ hn1 hMs_pos hMd_pos Nat.one_pos dec hε hMs_lb
      herr_final hmi_final
  · have hr1d_lt : r1d < J1g2 := not_le.mp hE1
    have hJ_chain : J12 = J2 + J1g2 := jointMutualInfoEavesdropper_eq_marginal₂_add_cond₁ W p₁ p₂
    have hJ_chain1 : J12 = J1 + J2g1 := jointMutualInfoEavesdropper_eq_marginal_add_cond₂ W p₁ p₂
    have hJ1_le : J1 ≤ J1g2 := marginalMutualInfoEavesdropper_le_condMutualInfo₁ W p₁ p₂
    have hJ2_le : J2 ≤ J2g1 := by linarith
    have hE2 : J1 ≤ r1d ∧ J2 < r2 ∧ J12 ≤ r1d + r2 := by
      by_cases hr2_le : r2 ≤ J2g1
      · have hsum_ge : J12 ≤ r1d + r2 := by
          by_contra hlt; push Not at hlt
          exact hr2 (Or.inl (mem_openMacRegion_iff.mpr ⟨hr1d, hr2_nn, hr1d_lt, hr2_le, hlt⟩))
        exact ⟨by linarith, by linarith, hsum_ge⟩
      · have hr2_gt : J2g1 < r2 := not_le.mp hr2_le
        have hj1_le : J1 ≤ r1d := by
          by_contra hlt; push Not at hlt
          exact hr2 (Or.inr (mem_openSingleRegion_iff.mpr ⟨hr1d, hr2_nn, hlt, hr2_gt⟩))
        exact ⟨hj1_le, hJ2_le.trans_lt hr2_gt, by linarith⟩
    obtain ⟨hJ1, hJ2, hJ12⟩ := hE2
    let η := min ((rs - R_s) / 5) ((r2 - J2) / 5)
    have hη : 0 < η := lt_min (div_pos (sub_pos.mpr hRs) (by norm_num))
      (div_pos (sub_pos.mpr hJ2) (by norm_num))
    have hη1 : 5 * η ≤ rs - R_s :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (by ring)
    have hη2 : 5 * η ≤ r2 - J2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by ring)
    let δ_e := η / 2; let γ₁ := J1 + δ_e; let γ₂ := J2 + δ_e; let γ₁₂ := J12 + δ_e
    have hJ2_nn : 0 ≤ J2 := channelMutualInfo_nonneg _ _
    let r_d' := r1d + 2 * η; let r_2' := r2 - η
    have hr2'_nn : 0 ≤ r_2' := by dsimp [r_2']; linarith
    let W₂₁ : DiscreteChannel 𝒳₁ 𝒴₂ := fun x₁ ↦ p₂.bind fun x₂ ↦ eavesdropperChannel W x₁ x₂
    let W₂₂ : DiscreteChannel 𝒳₂ 𝒴₂ := fun x₂ ↦ p₁.bind fun x₁ ↦ eavesdropperChannel W x₁ x₂
    let W₂j : DiscreteChannel (𝒳₁ × 𝒳₂) 𝒴₂ := fun z ↦ eavesdropperChannel W z.1 z.2
    let Vsum := channelInfoVariance p₁ W₂₁ + channelInfoVariance p₂ W₂₂ +
      channelInfoVariance (prodInputPMF p₁ p₂) W₂j
    have hVsum : 0 ≤ Vsum :=
      add_nonneg (add_nonneg (channelInfoVariance_nonneg _ _) (channelInfoVariance_nonneg _ _))
        (channelInfoVariance_nonneg _ _)
    let C_v := (Real.log 4 + Real.log (p₁_min⁻¹) + Real.log (p₂_min⁻¹)) * (Vsum / δ_e ^ 2)
    have hCv : 0 ≤ C_v := mul_nonneg (add_nonneg (add_nonneg (Real.log_nonneg (by norm_num))
      (Real.log_nonneg ((one_le_inv₀ hp1_pos).mpr hp1_le1)))
      (Real.log_nonneg ((one_le_inv₀ hp2_pos).mpr hp2_le1))) (div_nonneg hVsum (sq_nonneg _))
    let N_mi := Nat.ceil (2 * (3 / (δ_e * Real.log 2) + C_v) / (Real.log 2 * ε)) + 1
    have hmi_from_n (n : ℕ) (hn_mi : N_mi ≤ n)
        (dec : (Fin (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_s))) ×
          Fin (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_d'))) → Fin n → 𝒳₁) →
          (Fin (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_2'))) → Fin n → 𝒳₂) → (Fin n → 𝒴₁) →
          Fin (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_s)))) :
        let M_s := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_s))
        let M_d := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_d'))
        let M₂ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_2'))
        let _ : NeZero M_s := ⟨(rpow2_codebook_props n hRs0).1.ne'⟩
        let _ : NeZero M_d := ⟨(rpow2_codebook_props n (by positivity : 0 ≤ r_d')).1.ne'⟩
        let _ : NeZero M₂ := ⟨(rpow2_codebook_props n hr2'_nn).1.ne'⟩
        let _ : MeasurableSpace (Fin M_s) := ⊤; let _ : MeasurableSpace (Fin n → 𝒴₂) := ⊤
        (∑ c₁, ∑ c₂, (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
          (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
          (mutualInfo (codeMessageEavesdropperPMF W
            (binningCode c₁ c₂ (dec c₁ c₂))).toMeasure).toReal) ≤
          (n : ℝ) * Real.log 2 * ε / 2 := by
      intro M_s M_d M₂ _ _ _ _ _
      have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hn_mi
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      obtain ⟨hMs_pos, _, _, _⟩ := rpow2_codebook_props n hRs0
      obtain ⟨hMd_pos, _, _, hMd_inv⟩ := rpow2_codebook_props n (by positivity : 0 ≤ r_d')
      obtain ⟨hM2_pos, _, _, hM2_inv⟩ := rpow2_codebook_props n hr2'_nn
      have hconst (c₁ c₂) : codeMessageEavesdropperPMF W (binningCode c₁ c₂ (dec c₁ c₂)) =
          codeMessageEavesdropperPMF W (binningCode c₁ c₂ (fun _ ↦ 0)) := by
        simp [codeMessageEavesdropperPMF_def]
      simp_rw [hconst]
      have hsc_bd := softCovering_joint_expectation_bound W p₁ p₂ hn1 hMs_pos hMd_pos hM2_pos
        (fun _ ↦ 0) (by positivity : 0 < δ_e) (rfl : γ₁ = J1 + δ_e) (rfl : γ₂ = J2 + δ_e)
        (rfl : γ₁₂ = J12 + δ_e) hp1_pos hp1_le1 hp1_min hp2_pos hp2_le1 hp2_min
      have ht12 : (M_d * M₂ : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ₁₂) ≤
          (2 : ℝ) ^ (-(n : ℝ) * δ_e) := by
        have hmul : (M_d * M₂ : ℝ)⁻¹ ≤
            (2 : ℝ) ^ (-(n : ℝ) * r_d') * (2 : ℝ) ^ (-(n : ℝ) * r_2') := by
          rw [mul_inv_rev, mul_comm]
          exact mul_le_mul hMd_inv hM2_inv (by positivity) (by positivity)
        have hexp : (2 : ℝ) ^ (-(n : ℝ) * r_d') * (2 : ℝ) ^ (-(n : ℝ) * r_2') *
            (2 : ℝ) ^ ((n : ℝ) * γ₁₂) ≤ (2 : ℝ) ^ (-(n : ℝ) * δ_e) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          have hlin : -r_d' + -r_2' + γ₁₂ ≤ -δ_e := by
            dsimp [γ₁₂, r_d', r_2', δ_e]; linarith
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          calc -(n : ℝ) * r_d' + -(n : ℝ) * r_2' + (n : ℝ) * γ₁₂
              = (n : ℝ) * (-r_d' + -r_2' + γ₁₂) := by ring
            _ ≤ (n : ℝ) * (-δ_e) := mul_le_mul_of_nonneg_left hlin hn'.le
            _ = -(n : ℝ) * δ_e := by ring
        exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans hexp
      have ht1 : (M_d : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ₁) ≤ (2 : ℝ) ^ (-(n : ℝ) * δ_e) := by
        have hexp : (2 : ℝ) ^ (-(n : ℝ) * r_d') * (2 : ℝ) ^ ((n : ℝ) * γ₁) ≤
            (2 : ℝ) ^ (-(n : ℝ) * δ_e) := by
          rw [← Real.rpow_add (by norm_num)]
          have hlin : -r_d' + γ₁ ≤ -δ_e := by dsimp [γ₁, r_d', δ_e]; linarith
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          calc -(n : ℝ) * r_d' + (n : ℝ) * γ₁ = (n : ℝ) * (-r_d' + γ₁) := by ring
            _ ≤ (n : ℝ) * (-δ_e) := mul_le_mul_of_nonneg_left hlin hn'.le
            _ = -(n : ℝ) * δ_e := by ring
        exact (mul_le_mul_of_nonneg_right hMd_inv (by positivity)).trans hexp
      have ht2 : (M₂ : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * γ₂) ≤ (2 : ℝ) ^ (-(n : ℝ) * δ_e) := by
        have hexp : (2 : ℝ) ^ (-(n : ℝ) * r_2') * (2 : ℝ) ^ ((n : ℝ) * γ₂) ≤
            (2 : ℝ) ^ (-(n : ℝ) * δ_e) := by
          rw [← Real.rpow_add (by norm_num)]
          have hlin : -r_2' + γ₂ ≤ -δ_e := by dsimp [γ₂, r_2', δ_e]; linarith
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          calc -(n : ℝ) * r_2' + (n : ℝ) * γ₂ = (n : ℝ) * (-r_2' + γ₂) := by ring
            _ ≤ (n : ℝ) * (-δ_e) := mul_le_mul_of_nonneg_left hlin hn'.le
            _ = -(n : ℝ) * δ_e := by ring
        exact (mul_le_mul_of_nonneg_right hM2_inv (by positivity)).trans hexp
      have hvar : (Real.log 4 + (n : ℝ) * Real.log (p₁_min⁻¹) + (n : ℝ) * Real.log (p₂_min⁻¹)) *
          (Vsum / ((n : ℝ) * δ_e ^ 2)) ≤ (n : ℝ) * C_v / (n : ℝ) := by
        have hlog4_le : Real.log 4 ≤ (n : ℝ) * Real.log 4 :=
          le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (Nat.one_le_cast.mpr hn1)
        have hmult : Real.log 4 + (n : ℝ) * Real.log (p₁_min⁻¹) + (n : ℝ) * Real.log (p₂_min⁻¹) ≤
            (n : ℝ) * (Real.log 4 + Real.log (p₁_min⁻¹) + Real.log (p₂_min⁻¹)) := by linarith
        refine (mul_le_mul_of_nonneg_right hmult (div_nonneg hVsum (by positivity))).trans_eq ?_
        dsimp [C_v]; field_simp [hn'.ne', (by positivity : δ_e ≠ 0)]
      exact hsc_bd.trans (le_trans (add_le_add (by linarith) hvar)
        ((by ring : 3 * (2 : ℝ) ^ (-(n : ℝ) * δ_e) + (n : ℝ) * C_v / (n : ℝ) =
          3 * (2 : ℝ) ^ (-(n : ℝ) * δ_e) + (n : ℝ) * C_v / (n : ℝ)) ▸
          hmi_n_bound 3 C_v δ_e ε (by norm_num) hCv (by positivity) hε n hn_mi))
    rcases hr1 with hmac | hsing
    · obtain ⟨_, _, _, hr2_le1, hsum_le1⟩ := mem_closedMacRegion_iff.mp hmac
      let θ₁ := R_s + r_d' + η; let θ₁₂ := R_s + r_d' + r_2' + η
      have hθ₁ : θ₁ < I1g2 := by dsimp [θ₁, r_d']; linarith
      have hθ₁₂ : θ₁₂ < I12 := by dsimp [θ₁₂, r_d', r_2']; linarith
      let δ₁ := I1g2 - θ₁; let δ₁₂ := I12 - θ₁₂
      let Wt_r : DiscreteChannel 𝒳₁ (𝒳₂ × 𝒴₁) :=
        fun x₁ ↦ p₂.bind fun x₂ ↦ (receiverChannel W x₁ x₂).map (Prod.mk x₂)
      let Wj_r : DiscreteChannel (𝒳₁ × 𝒳₂) 𝒴₁ := fun z ↦ receiverChannel W z.1 z.2
      let C_err := channelInfoVariance p₁ Wt_r / δ₁ ^ 2 +
        channelInfoVariance (prodInputPMF p₁ p₂) Wj_r / δ₁₂ ^ 2
      have hCerr : 0 ≤ C_err := add_nonneg
        (div_nonneg (channelInfoVariance_nonneg _ _) (sq_nonneg _))
        (div_nonneg (channelInfoVariance_nonneg _ _) (sq_nonneg _))
      refine ⟨max (Nat.ceil (2 * (C_err + 12 / (η * Real.log 2)) / ε) + 1) N_mi, fun n hn ↦ ?_⟩
      obtain ⟨hn_err, hn_mi⟩ := max_le_iff.mp hn
      have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hn_err
      obtain ⟨hMs_pos, hMs_lb, hMs_ub, _⟩ := rpow2_codebook_props n hRs0
      obtain ⟨hMd_pos, _, hMd_ub, _⟩ := rpow2_codebook_props n (by positivity : 0 ≤ r_d')
      obtain ⟨hM2_pos, _, hM2_ub, _⟩ := rpow2_codebook_props n hr2'_nn
      let M_s := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_s))
      let M_d := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_d'))
      let M₂ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_2'))
      have _ : NeZero M_s := ⟨hMs_pos.ne'⟩
      have _ : NeZero M_d := ⟨hMd_pos.ne'⟩
      have _ : NeZero M₂ := ⟨hM2_pos.ne'⟩
      obtain ⟨dec, hdec_bd⟩ := avgBlockError_mac_binning_le W p₁ p₂ hn1 hMs_pos hMd_pos hM2_pos
        θ₁ θ₁₂ hθ₁ hθ₁₂
      have herr_final : (∑ c₁, ∑ c₂, (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
          (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
          avgBlockErrorWTHI W (binningCode c₁ c₂ (dec c₁ c₂))) ≤ ε / 2 := by
        have h1 : (M_s * M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁) ≤ 4 * (2 : ℝ) ^ (-(n : ℝ) * η) := by
          have hexp : (2 : ℝ) ^ ((n : ℝ) * R_s) * (2 : ℝ) ^ ((n : ℝ) * r_d') *
              (2 : ℝ) ^ (-(n : ℝ) * θ₁) = (2 : ℝ) ^ (-(n : ℝ) * η) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; dsimp [θ₁]; ring
          calc (M_s * M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁)
              ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * R_s)) * (2 * (2 : ℝ) ^ ((n : ℝ) * r_d')) *
                  (2 : ℝ) ^ (-(n : ℝ) * θ₁) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hMs_ub hMd_ub (by positivity) (by positivity)) (by positivity)
            _ = 4 * (2 : ℝ) ^ (-(n : ℝ) * η) := by rw [← hexp]; ring
        have h2 : (M_s * M_d * M₂ : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁₂) ≤
            8 * (2 : ℝ) ^ (-(n : ℝ) * η) := by
          have hexp : (2 : ℝ) ^ ((n : ℝ) * R_s) * (2 : ℝ) ^ ((n : ℝ) * r_d') *
              (2 : ℝ) ^ ((n : ℝ) * r_2') * (2 : ℝ) ^ (-(n : ℝ) * θ₁₂) =
              (2 : ℝ) ^ (-(n : ℝ) * η) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1; dsimp [θ₁₂]; ring
          calc (M_s * M_d * M₂ : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁₂)
              ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * R_s)) * (2 * (2 : ℝ) ^ ((n : ℝ) * r_d')) *
                  (2 * (2 : ℝ) ^ ((n : ℝ) * r_2')) * (2 : ℝ) ^ (-(n : ℝ) * θ₁₂) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul hMs_ub hMd_ub (by positivity) (by positivity))
                    hM2_ub (by positivity) (by positivity)) (by positivity)
            _ = 8 * (2 : ℝ) ^ (-(n : ℝ) * η) := by rw [← hexp]; ring
        refine hdec_bd.trans (le_trans ?_
          (hn_ceil_inv 12 C_err η ε (by norm_num) hCerr hη hε n hn_err))
        have hc_eq : C_err / (n : ℝ) = channelInfoVariance p₁ Wt_r / ((n : ℝ) * δ₁ ^ 2) +
            channelInfoVariance (prodInputPMF p₁ p₂) Wj_r / ((n : ℝ) * δ₁₂ ^ 2) := by
          dsimp [C_err]; rw [add_div, div_div, mul_comm (δ₁ ^ 2), div_div, mul_comm (δ₁₂ ^ 2)]
        linarith
      exact exists_good_binningCode W p₁ p₂ hn1 hMs_pos hMd_pos hM2_pos dec hε hMs_lb
        herr_final (hmi_from_n n hn_mi dec)
    · obtain ⟨_, _, hr1_le1, _⟩ := mem_closedSingleRegion_iff.mp hsing
      let θ := R_s + r_d' + η; have hθ : θ < I1 := by dsimp [θ, r_d']; linarith
      let δ_r := I1 - θ
      let W₁₁ : DiscreteChannel 𝒳₁ 𝒴₁ := fun x₁ ↦ p₂.bind fun x₂ ↦ receiverChannel W x₁ x₂
      let C_err := channelInfoVariance p₁ W₁₁ / δ_r ^ 2
      have hCerr : 0 ≤ C_err := div_nonneg (channelInfoVariance_nonneg _ _) (sq_nonneg _)
      refine ⟨max (Nat.ceil (2 * (C_err + 4 / (η * Real.log 2)) / ε) + 1) N_mi, fun n hn ↦ ?_⟩
      obtain ⟨hn_err, hn_mi⟩ := max_le_iff.mp hn
      have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hn_err
      obtain ⟨hMs_pos, hMs_lb, hMs_ub, _⟩ := rpow2_codebook_props n hRs0
      obtain ⟨hMd_pos, _, hMd_ub, _⟩ := rpow2_codebook_props n (by positivity : 0 ≤ r_d')
      obtain ⟨hM2_pos, _, _, _⟩ := rpow2_codebook_props n hr2'_nn
      let M_s := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_s))
      let M_d := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_d'))
      let M₂ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r_2'))
      have _ : NeZero M_s := ⟨hMs_pos.ne'⟩
      have _ : NeZero M_d := ⟨hMd_pos.ne'⟩
      have _ : NeZero M₂ := ⟨hM2_pos.ne'⟩
      obtain ⟨dec, hdec_bd⟩ := avgBlockError_tin_binning_le W p₁ p₂ hn1 hMs_pos hMd_pos hM2_pos
        θ hθ
      have herr_final : (∑ c₁, ∑ c₂, (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
          (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
          avgBlockErrorWTHI W (binningCode c₁ c₂ (dec c₁ c₂))) ≤ ε / 2 := by
        refine hdec_bd.trans (le_trans (add_le_add ?_ ?_)
          (hn_ceil_inv 4 C_err η ε (by norm_num) hCerr hη hε n hn_err))
        · rw [div_div, mul_comm (n : ℝ), ← div_div]
        · have hexp : (2 : ℝ) ^ ((n : ℝ) * R_s) * (2 : ℝ) ^ ((n : ℝ) * r_d') *
              (2 : ℝ) ^ (-(n : ℝ) * θ) = (2 : ℝ) ^ (-(n : ℝ) * η) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; dsimp [θ]; ring
          calc (M_s * M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ)
              ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * R_s)) * (2 * (2 : ℝ) ^ ((n : ℝ) * r_d')) *
                  (2 : ℝ) ^ (-(n : ℝ) * θ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hMs_ub hMd_ub (by positivity) (by positivity)) (by positivity)
            _ = 4 * (2 : ℝ) ^ (-(n : ℝ) * η) := by rw [← hexp]; ring
      exact exists_good_binningCode W p₁ p₂ hn1 hMs_pos hMd_pos hM2_pos dec hε hMs_lb
        herr_final (hmi_from_n n hn_mi dec)

private lemma mem_upperBounds_productSecrecyRate_set {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    ∀ rs ∈ {rs : ℝ | ∃ r1 r2 r1d : ℝ, 0 ≤ rs ∧ 0 ≤ r1d ∧ rs + r1d = r1 ∧
      (r1, r2) ∈ closedMacRegion (condMutualInfo₁Receiver W p₁ p₂)
          (condMutualInfo₂Receiver W p₁ p₂) (jointMutualInfoReceiver W p₁ p₂) ∪
        closedSingleRegion (marginalMutualInfoReceiver W p₁ p₂)
          (condMutualInfo₂Receiver W p₁ p₂) ∧
      (r1d, r2) ∉ openMacRegion (condMutualInfo₁Eavesdropper W p₁ p₂)
          (condMutualInfo₂Eavesdropper W p₁ p₂) (jointMutualInfoEavesdropper W p₁ p₂) ∪
        openSingleRegion (marginalMutualInfoEavesdropper W p₁ p₂)
          (condMutualInfo₂Eavesdropper W p₁ p₂)},
      rs ≤ Real.logb 2 (Fintype.card 𝒳₁ : ℝ) := by
  rintro rs ⟨r1, r2, r1d, _, hr1d0, hrs, hr1_mem, _⟩
  have hr1_le : r1 ≤ condMutualInfo₁Receiver W p₁ p₂ := by
    rcases hr1_mem with hmac | hsing
    · exact (mem_closedMacRegion_iff.mp hmac).2.2.1
    · exact (mem_closedSingleRegion_iff.mp hsing).2.2.1.trans
        (marginalMutualInfoReceiver_le_condMutualInfo₁ W p₁ p₂)
  have hcond_le : condMutualInfo₁Receiver W p₁ p₂ ≤ Real.logb 2 (Fintype.card 𝒳₁ : ℝ) := by
    rw [condMutualInfo₁Receiver_def]
    calc ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ receiverChannel W x₁ x₂)
        ≤ ∑ x₂ : 𝒳₂, (p₂ x₂).toReal * Real.logb 2 (Fintype.card 𝒳₁ : ℝ) :=
          Finset.sum_le_sum fun x₂ _ ↦ mul_le_mul_of_nonneg_left
            (channelMutualInfo_le_logb_card_left p₁ _) ENNReal.toReal_nonneg
      _ = Real.logb 2 (Fintype.card 𝒳₁ : ℝ) := by
          rw [← Finset.sum_mul, p₂.sum_toReal_eq_one, one_mul]
  linarith

private lemma bddAbove_productSecrecyRate_set {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) :
    BddAbove {rs : ℝ | ∃ r1 r2 r1d : ℝ, 0 ≤ rs ∧ 0 ≤ r1d ∧ rs + r1d = r1 ∧
      (r1, r2) ∈ closedMacRegion (condMutualInfo₁Receiver W p₁ p₂)
          (condMutualInfo₂Receiver W p₁ p₂) (jointMutualInfoReceiver W p₁ p₂) ∪
        closedSingleRegion (marginalMutualInfoReceiver W p₁ p₂)
          (condMutualInfo₂Receiver W p₁ p₂) ∧
      (r1d, r2) ∉ openMacRegion (condMutualInfo₁Eavesdropper W p₁ p₂)
          (condMutualInfo₂Eavesdropper W p₁ p₂) (jointMutualInfoEavesdropper W p₁ p₂) ∪
        openSingleRegion (marginalMutualInfoEavesdropper W p₁ p₂)
          (condMutualInfo₂Eavesdropper W p₁ p₂)} :=
  ⟨Real.logb 2 (Fintype.card 𝒳₁ : ℝ), mem_upperBounds_productSecrecyRate_set W p₁ p₂⟩

private lemma bddAbove_productSecrecyRate {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    BddAbove (Set.range fun p : PMF 𝒳₁ × PMF 𝒳₂ ↦ productSecrecyRate W p.1 p.2) := by
  refine ⟨Real.logb 2 (Fintype.card 𝒳₁ : ℝ), ?_⟩
  rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
  dsimp only
  obtain ⟨x₁, _⟩ := p₁.support_nonempty
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card 𝒳₁ : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x₁⟩))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rw [productSecrecyRate_def, regionSecrecyRate_def]
  exact Real.sSup_le (mem_upperBounds_productSecrecyRate_set W p₁ p₂) hlog_nn

private lemma singleLetterSecrecyRate_nonneg {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    0 ≤ singleLetterSecrecyRate W := by
  rw [singleLetterSecrecyRate_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
  dsimp only
  rw [productSecrecyRate_def, regionSecrecyRate_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hrs0, _⟩ ↦ hrs0

/-- **Theorem 1 (Eqs. (4)–(9), `IASC_v10.tex:248-319`)**: every secrecy rate
`0 ≤ R_s < singleLetterSecrecyRate W` is operationally achievable for the discrete memoryless
WT-HI `W`. -/
theorem isAchievableSecrecyRate_of_lt_singleLetterSecrecyRate {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    {R_s : ℝ} (hRs0 : 0 ≤ R_s) (hRs : R_s < singleLetterSecrecyRate W) :
    IsAchievableSecrecyRate W R_s := by
  have hne_range :
      (Set.range fun p : PMF 𝒳₁ × PMF 𝒳₂ ↦ productSecrecyRate W p.1 p.2).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [singleLetterSecrecyRate_def, hemp, Real.sSup_empty] at hRs; linarith
  obtain ⟨_, ⟨⟨p₁, p₂⟩, hpeq⟩, hp⟩ :=
    (lt_csSup_iff (bddAbove_productSecrecyRate W) hne_range).mp
      (singleLetterSecrecyRate_def W ▸ hRs)
  dsimp only at hpeq; subst hpeq
  have hne_set : {rs : ℝ | ∃ r1 r2 r1d : ℝ, 0 ≤ rs ∧ 0 ≤ r1d ∧ rs + r1d = r1 ∧
      (r1, r2) ∈ closedMacRegion (condMutualInfo₁Receiver W p₁ p₂)
          (condMutualInfo₂Receiver W p₁ p₂) (jointMutualInfoReceiver W p₁ p₂) ∪
        closedSingleRegion (marginalMutualInfoReceiver W p₁ p₂)
          (condMutualInfo₂Receiver W p₁ p₂) ∧
      (r1d, r2) ∉ openMacRegion (condMutualInfo₁Eavesdropper W p₁ p₂)
          (condMutualInfo₂Eavesdropper W p₁ p₂) (jointMutualInfoEavesdropper W p₁ p₂) ∪
        openSingleRegion (marginalMutualInfoEavesdropper W p₁ p₂)
          (condMutualInfo₂Eavesdropper W p₁ p₂)}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [productSecrecyRate_def, regionSecrecyRate_def, hemp, Real.sSup_empty] at hp; linarith
  rw [productSecrecyRate_def, regionSecrecyRate_def] at hp
  obtain ⟨rs, ⟨r1, r2, r1d, _, hr1d0, hrs, hr1, hr2⟩, hlt⟩ :=
    (lt_csSup_iff (bddAbove_productSecrecyRate_set W p₁ p₂) hne_set).mp hp
  exact achievable_of_productSecrecyRate W p₁ p₂ hRs0 hlt hr1d0 hrs hr1 hr2

/-- Weak-approximation achievability of `singleLetterSecrecyRate W` itself on nonempty input
alphabets. -/
theorem isAchievableSecrecyRateApprox_singleLetterSecrecyRate {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂] [Nonempty 𝒳₁] [Nonempty 𝒳₂]
    (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    IsAchievableSecrecyRateApprox W (singleLetterSecrecyRate W) := by
  rw [isAchievableSecrecyRateApprox_iff]
  refine ⟨singleLetterSecrecyRate_nonneg W, fun ε hε ↦ ?_⟩
  by_cases hle : singleLetterSecrecyRate W ≤ ε / 2
  · obtain ⟨N₀, hN₀⟩ := (isAchievableSecrecyRateApprox_iff.mp
        (isAchievableSecrecyRate_zero W).isAchievableSecrecyRateApprox).2 (ε / 2) (half_pos hε)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨M, hMnz, C, hM, herr, heq⟩ := hN₀ n hn
    exact ⟨M, hMnz, C, by linarith, by linarith, by linarith⟩
  · have hlt : ε / 2 < singleLetterSecrecyRate W := not_le.mp hle
    obtain ⟨N₀, hN₀⟩ := (isAchievableSecrecyRateApprox_iff.mp
        (isAchievableSecrecyRate_of_lt_singleLetterSecrecyRate W
          (R_s := singleLetterSecrecyRate W - ε / 2) (by linarith) (by linarith)
        ).isAchievableSecrecyRateApprox).2 (ε / 2) (half_pos hε)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨M, hMnz, C, hM, herr, heq⟩ := hN₀ n hn
    exact ⟨M, hMnz, C, by linarith, by linarith, by linarith⟩

/-- Operational lower bound on discrete WT-HI secrecy capacity:
`singleLetterSecrecyRate W ≤ sSup {R : ℝ | IsAchievableSecrecyRate W R}`. -/
theorem singleLetterSecrecyRate_le_secrecyCapacity {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂) :
    singleLetterSecrecyRate W ≤ sSup {R : ℝ | IsAchievableSecrecyRate W R} := by
  by_cases hne : Nonempty 𝒳₁ ∧ Nonempty 𝒳₂
  · obtain ⟨_, _⟩ := hne
    have hbdd := bddAbove_isAchievableSecrecyRate W
    have h0_le : 0 ≤ sSup {R : ℝ | IsAchievableSecrecyRate W R} :=
      le_csSup hbdd (isAchievableSecrecyRate_zero W)
    by_contra! hlt
    have hle_sup := le_csSup hbdd (isAchievableSecrecyRate_of_lt_singleLetterSecrecyRate W
      (R_s := (sSup {R : ℝ | IsAchievableSecrecyRate W R} + singleLetterSecrecyRate W) / 2)
      (by linarith) (by linarith))
    linarith
  · have hrange_empty :
        (Set.range fun p : PMF 𝒳₁ × PMF 𝒳₂ ↦ productSecrecyRate W p.1 p.2) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨p₁, p₂⟩, rfl⟩
      obtain ⟨x₁, _⟩ := p₁.support_nonempty; obtain ⟨x₂, _⟩ := p₂.support_nonempty
      exact hne ⟨⟨x₁⟩, ⟨x₂⟩⟩
    have hach_empty : {R : ℝ | IsAchievableSecrecyRate W R} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro R hR
      obtain ⟨N₀, hN₀⟩ := hR.2 1 one_pos
      obtain ⟨M, _, C, _⟩ := hN₀ (max N₀ 1) (le_max_left _ _)
      obtain ⟨x₁, _⟩ := (C.encoder₁ 0).support_nonempty
      obtain ⟨x₂, _⟩ := C.encoder₂.support_nonempty
      exact hne ⟨⟨x₁ ⟨0, Nat.pos_of_ne_zero (by omega)⟩⟩,
        ⟨x₂ ⟨0, Nat.pos_of_ne_zero (by omega)⟩⟩⟩
    rw [singleLetterSecrecyRate_def, hrange_empty, hach_empty, Real.sSup_empty]

end Theorem1DiscreteAchievability

end Papers.arxiv_0804_1382

end
