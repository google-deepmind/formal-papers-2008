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

public import Papers.arxiv_0804_1382.Achievability

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Receiver Decoding Expectations for Discrete Binning Ensembles

Average receiver block-error expectation bounds over independent random binning codebooks
`(c₁, c₂)` for Theorem 1 (Eqs. (4)–(9)) of `arXiv:0804.1382v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- `avgBlockError_binningCode_eq`: explicit ensemble error formula for `binningCode c₁ c₂ g`,
- `avgBlockError_tin_binning_le`: treating-interference-as-noise threshold decoder bound,
- `avgBlockError_condM1_binning_le`: interference-known (`M₂ = 1`) threshold decoder bound,
- `avgBlockError_mac_binning_le`: joint 2-user MAC threshold decoder bound.

## Source correspondence
In `IASC_v10.tex` (`arXiv:0804.1382v1`):
- Section III (Theorem 1, lines 248–319): `avgBlockError_binningCode_eq`,
  `avgBlockError_tin_binning_le`, `avgBlockError_condM1_binning_le`,
  `avgBlockError_mac_binning_le`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_0804_1382

/-! ### Receiver decoding error expectation bounds over binning ensembles -/

section ReceiverDecodingExpectations

private lemma sum_map_unifFintype_mul {K : ℕ} [NeZero K] {α : Type*} [Fintype α]
    (c : Fin K → α) (h : α → ℝ) :
    (∑ x : α, (((PMF.uniformFintype (Fin K)).map c) x).toReal * h x) =
      (K : ℝ)⁻¹ * ∑ i : Fin K, h (c i) := by
  classical
  have hc (x : α) : (((PMF.uniformFintype (Fin K)).map c) x).toReal =
      ∑ i : Fin K, if x = c i then (K : ℝ)⁻¹ else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun i _ ↦ by
      split_ifs <;> simp [NeZero.ne K]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [PMF.uniformFintype_apply, Fintype.card_fin]
  simp_rw [hc, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum]

/-- Explicit average block-error expansion for a binning code `binningCode c₁ c₂ g`. -/
lemma avgBlockError_binningCode_eq {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] {n M_s M_d M₂ : ℕ}
    [NeZero M_d] [NeZero M₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (c₁ : Fin M_s × Fin M_d → (Fin n → 𝒳₁)) (c₂ : Fin M₂ → (Fin n → 𝒳₂))
    (g : (Fin n → 𝒴₁) → Fin M_s) :
    avgBlockErrorWTHI W (binningCode c₁ c₂ g) =
      (M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ w : Fin M_s, ∑ d : Fin M_d, ∑ k : Fin M₂,
        ∑ y₁ : Fin n → 𝒴₁, if g y₁ ≠ w then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal
        else 0 := by
  rw [avgBlockErrorWTHI_def, div_eq_inv_mul, mul_assoc (M_s : ℝ)⁻¹, mul_assoc (M_s : ℝ)⁻¹]
  refine congrArg ((M_s : ℝ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [codeMessageError_def]
  simp only [binningCode_encoder₁, binningCode_encoder₂]
  have hdec (x₁ : Fin n → 𝒳₁) (x₂ : Fin n → 𝒳₂) (y₁ : Fin n → 𝒴₁) :
      (if (binningCode c₁ c₂ g).decoder y₁ ≠ w then
        (((PMF.uniformFintype (Fin M_d)).map fun d ↦ c₁ (w, d)) x₁).toReal *
          (((PMF.uniformFintype (Fin M₂)).map c₂) x₂).toReal *
          (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) =
      if g y₁ ≠ w then
        (((PMF.uniformFintype (Fin M_d)).map fun d ↦ c₁ (w, d)) x₁).toReal *
          (((PMF.uniformFintype (Fin M₂)).map c₂) x₂).toReal *
          (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0 := by
    simp [binningCode_decoder]
  simp_rw [hdec]
  have he2 (x₁ : Fin n → 𝒳₁) :
      (∑ x₂ : Fin n → 𝒳₂, ∑ y₁ : Fin n → 𝒴₁, if g y₁ ≠ w then
        (((PMF.uniformFintype (Fin M_d)).map fun d ↦ c₁ (w, d)) x₁).toReal *
          (((PMF.uniformFintype (Fin M₂)).map c₂) x₂).toReal *
          (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) =
      (((PMF.uniformFintype (Fin M_d)).map fun d ↦ c₁ (w, d)) x₁).toReal *
        ((M₂ : ℝ)⁻¹ * ∑ k : Fin M₂, ∑ y₁ : Fin n → 𝒴₁, if g y₁ ≠ w then
          (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (c₂ k i)) y₁).toReal else 0) := by
    simp_rw [show ∀ x₂ : Fin n → 𝒳₂, (∑ y₁ : Fin n → 𝒴₁, if g y₁ ≠ w then
        (((PMF.uniformFintype (Fin M_d)).map fun d ↦ c₁ (w, d)) x₁).toReal *
          (((PMF.uniformFintype (Fin M₂)).map c₂) x₂).toReal *
          (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) =
        (((PMF.uniformFintype (Fin M_d)).map fun d ↦ c₁ (w, d)) x₁).toReal *
          ((((PMF.uniformFintype (Fin M₂)).map c₂) x₂).toReal *
            ∑ y₁ : Fin n → 𝒴₁, if g y₁ ≠ w then
              (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) from fun x₂ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      split_ifs <;> ring]
    rw [← Finset.mul_sum, sum_map_unifFintype_mul]
  simp_rw [he2]
  rw [sum_map_unifFintype_mul (fun d ↦ c₁ (w, d)), ← Finset.mul_sum, ← mul_assoc]

private def umDecDiscrete {α : Type*} {M_s : ℕ} [NeZero M_s] (mw : Fin M_s → α → Prop)
    (y : α) : Fin M_s := by
  classical
  exact (List.finRange M_s).foldr (fun u r ↦ if mw u y then u else r) 0

private lemma umDecDiscrete_ne_sub {α : Type*} {M_s : ℕ} [NeZero M_s] (mw : Fin M_s → α → Prop)
    (w : Fin M_s) (y : α) (hy : umDecDiscrete mw y ≠ w) :
    ¬ mw w y ∨ ∃ u ∈ Finset.univ.erase w, mw u y := by
  classical
  by_contra h
  simp only [not_or, not_not, not_exists, Finset.mem_erase, Finset.mem_univ, and_true,
    not_and] at h
  let rec hl : ∀ L : List (Fin M_s), w ∈ L →
      L.foldr (fun u r ↦ if mw u y then u else r) 0 = w
    | [], hw => by cases hw
    | u :: t, hw => by
      simp only [List.foldr_cons]; split_ifs with hu
      · by_contra hne; exact h.2 u hne hu
      · exact hl t ((List.mem_cons.mp hw).resolve_left fun hwu ↦ hu (hwu ▸ h.1))
  exact hy (hl (List.finRange M_s) (List.mem_finRange w))

private lemma avgErr_binningCode_um_le {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] {n M_s M_d M₂ : ℕ}
    [NeZero M_s] [NeZero M_d] [NeZero M₂] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂)
    (mw : Fin M_s → (Fin M_s × Fin M_d → Fin n → 𝒳₁) →
      (Fin M₂ → Fin n → 𝒳₂) → (Fin n → 𝒴₁) → Prop)
    [∀ w c₁ c₂ y₁, Decidable (mw w c₁ c₂ y₁)]
    {B : ℝ} (hB : ∀ (w : Fin M_s) (d : Fin M_d) (k : Fin M₂),
      (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin M₂ → Fin n → 𝒳₂,
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
          (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
          ∑ y₁ : Fin n → 𝒴₁, if ¬ mw w c₁ c₂ y₁ then
            (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal
          else 0) +
      ∑ u ∈ Finset.univ.erase w,
        (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin M₂ → Fin n → 𝒳₂,
          (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
            (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
            ∑ y₁ : Fin n → 𝒴₁, if mw u c₁ c₂ y₁ then
              (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal
            else 0) ≤ B) :
    let dec : (Fin M_s × Fin M_d → Fin n → 𝒳₁) → (Fin M₂ → Fin n → 𝒳₂) →
        (Fin n → 𝒴₁) → Fin M_s :=
      fun c₁ c₂ ↦ umDecDiscrete (fun w ↦ mw w c₁ c₂)
    (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin M₂ → Fin n → 𝒳₂,
      (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
        avgBlockErrorWTHI W (binningCode c₁ c₂ (dec c₁ c₂))) ≤ B := by
  intro dec
  let P₁ := PMF.pi fun _ : Fin M_s × Fin M_d ↦ PMF.pi fun _ : Fin n ↦ p₁
  let P₂ := PMF.pi fun _ : Fin M₂ ↦ PMF.pi fun _ : Fin n ↦ p₂
  have hpt (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) (c₂ : Fin M₂ → Fin n → 𝒳₂)
      (w : Fin M_s) (d : Fin M_d) (k : Fin M₂) (y₁ : Fin n → 𝒴₁) :
      (if dec c₁ c₂ y₁ ≠ w then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) ≤
        (if ¬ mw w c₁ c₂ y₁ then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) +
        ∑ u ∈ Finset.univ.erase w, if mw u c₁ c₂ y₁ then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 := by
    by_cases hy : dec c₁ c₂ y₁ ≠ w
    · rw [show (if dec c₁ c₂ y₁ ≠ w then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal by
        split_ifs; rfl]
      rcases umDecDiscrete_ne_sub (fun u ↦ mw u c₁ c₂) w y₁ hy with hnw | ⟨u, hu, hmu⟩
      · rw [show (if ¬ mw w c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal by
          split_ifs; rfl]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg)
      · refine le_add_of_nonneg_of_le
          (by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg) ?_
        have hmu_eq : (if mw u c₁ c₂ y₁ then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal := by
          split_ifs; rfl
        exact (Finset.single_le_sum (f := fun u' ↦ if mw u' c₁ c₂ y₁ then
              (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0)
            (fun _ _ ↦ by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg)
            hu).trans_eq' hmu_eq
    · rw [show (if dec c₁ c₂ y₁ ≠ w then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) = 0 by
        split_ifs; rfl]
      exact add_nonneg (by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg)
  simp_rw [avgBlockError_binningCode_eq]
  have hre :
      (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
        ((M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ w, ∑ d, ∑ k, ∑ y₁,
          if dec c₁ c₂ y₁ ≠ w then
            (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0)) =
      (M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ *
        ∑ w, ∑ d, ∑ k, ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
          ∑ y₁, if dec c₁ c₂ y₁ ≠ w then
            (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 := by
    have hinner (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) (c₂ : Fin M₂ → Fin n → 𝒳₂) :
        (P₁ c₁).toReal * (P₂ c₂).toReal *
          ((M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ w, ∑ d, ∑ k, ∑ y₁,
            if dec c₁ c₂ y₁ ≠ w then
              (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) =
          (M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹ * ∑ w, ∑ d, ∑ k,
            (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if dec c₁ c₂ y₁ ≠ w then
              (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 := by
      simp_rw [Finset.mul_sum, mul_left_comm ((P₁ c₁).toReal * (P₂ c₂).toReal)]
    simp_rw [hinner]
    simp_rw [← Finset.mul_sum (a := (M_s : ℝ)⁻¹ * (M_d : ℝ)⁻¹ * (M₂ : ℝ)⁻¹)]
    congr 1
    simp_rw [show ∀ c₁, (∑ c₂, ∑ w, ∑ d, ∑ k, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
        if dec c₁ c₂ y₁ ≠ w then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) =
        ∑ w, ∑ c₂, ∑ d, ∑ k, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if dec c₁ c₂ y₁ ≠ w then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 from
      fun _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [show ∀ c₁, (∑ c₂, ∑ d, ∑ k, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
        if dec c₁ c₂ y₁ ≠ w then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) =
        ∑ d, ∑ c₂, ∑ k, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if dec c₁ c₂ y₁ ≠ w then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 from
      fun _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [show ∀ c₁, (∑ c₂, ∑ k, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
        if dec c₁ c₂ y₁ ≠ w then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) =
        ∑ k, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if dec c₁ c₂ y₁ ≠ w then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 from
      fun _ ↦ Finset.sum_comm]
    exact Finset.sum_comm
  change (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * _) ≤ B
  rw [hre]
  have hterm (w : Fin M_s) (d : Fin M_d) (k : Fin M₂) :
      (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if dec c₁ c₂ y₁ ≠ w then
        (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) ≤ B := by
    have h1 :
        (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if dec c₁ c₂ y₁ ≠ w then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) ≤
        ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
          ((∑ y₁, if ¬ mw w c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) +
          ∑ u ∈ Finset.univ.erase w, ∑ y₁, if mw u c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) :=
      Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y₁ _ ↦ hpt c₁ c₂ w d k y₁).trans_eq
          (Finset.sum_add_distrib.trans (congrArg _ Finset.sum_comm)))
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simp_rw [mul_add, Finset.sum_add_distrib] at h1
    have hsw1 :
        (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ u ∈ Finset.univ.erase w,
          ∑ y₁, if mw u c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
        ∑ u ∈ Finset.univ.erase w, ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
          ∑ y₁, if mw u c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0 := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hsw1] at h1
    exact h1.trans (hB w d k)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun d _ ↦
    Finset.sum_le_sum fun k _ ↦ hterm w d k) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMs : (M_s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M_s)
  have hMd : (M_d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M_d)
  have hM2 : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₂)
  field_simp [hMs, hMd, hM2]

private lemma falseAlarm_prod_le {𝒳₁ 𝒳₂ 𝒴 : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴]
    {n : ℕ} (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) (θ : ℝ) :
    let W₁₁ : DiscreteChannel 𝒳₁ 𝒴 := fun x₁ ↦ p₂.bind fun x₂ ↦ Wxy x₁ x₂
    let Q := channelOutputPMF p₁ W₁₁
    (∑ x₁' : Fin n → 𝒳₁, ∑ x₁ : Fin n → 𝒳₁, ∑ x₂ : Fin n → 𝒳₂, ∑ y : Fin n → 𝒴,
      if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y).toReal <
          (PMF.pi (fun i ↦ W₁₁ (x₁' i)) y).toReal then
        (PMF.pi (fun _ ↦ p₁) x₁').toReal * (PMF.pi (fun _ ↦ p₁) x₁).toReal *
          (PMF.pi (fun _ ↦ p₂) x₂).toReal * (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal
      else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * θ) := by
  intro W₁₁ Q
  let p₁ₙ := PMF.pi fun _ : Fin n ↦ p₁
  let p₂ₙ := PMF.pi fun _ : Fin n ↦ p₂
  let Qₙ (y : Fin n → 𝒴) := (PMF.pi (fun _ : Fin n ↦ Q) y).toReal
  let W₁₁ₙ (x₁ : Fin n → 𝒳₁) (y : Fin n → 𝒴) := (PMF.pi (fun i ↦ W₁₁ (x₁ i)) y).toReal
  have hq (y : Fin n → 𝒴) : (∑ x₁, (p₁ₙ x₁).toReal * ∑ x₂, (p₂ₙ x₂).toReal *
      (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal) = Qₙ y := by
    have hx1 (x₁ : Fin n → 𝒳₁) :
        (∑ x₂, (p₂ₙ x₂).toReal * (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal) =
          (PMF.pi (fun i ↦ W₁₁ (x₁ i)) y).toReal :=
      sum_pi_mul_pi_channel p₂ (fun i x₂ ↦ Wxy (x₁ i) x₂) y
    simp_rw [hx1]
    exact (sum_pi_mul_pi_channel p₁ (fun _ ↦ W₁₁) y).trans (by simp [Qₙ, Q, channelOutputPMF_def])
  have hrow (x₁' : Fin n → 𝒳₁) :
      (∑ x₁, ∑ x₂, ∑ y, if (2 : ℝ) ^ ((n : ℝ) * θ) * Qₙ y < W₁₁ₙ x₁' y then
        (p₁ₙ x₁').toReal * (p₁ₙ x₁).toReal * (p₂ₙ x₂).toReal *
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal else 0) =
      (p₁ₙ x₁').toReal * ∑ y, if (2 : ℝ) ^ ((n : ℝ) * θ) * Qₙ y < W₁₁ₙ x₁' y then
        Qₙ y else 0 := by
    rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hlt
    · simp_rw [← hq y, Finset.mul_sum, mul_assoc]
    · simp
  change (∑ x₁', ∑ x₁, ∑ x₂, ∑ y, if (2 : ℝ) ^ ((n : ℝ) * θ) * Qₙ y < W₁₁ₙ x₁' y then
    (p₁ₙ x₁').toReal * (p₁ₙ x₁).toReal * (p₂ₙ x₂).toReal *
      (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal else 0) ≤ _
  simp_rw [hrow]
  have hy_bd (x₁' : Fin n → 𝒳₁) :
      (∑ y, if (2 : ℝ) ^ ((n : ℝ) * θ) * Qₙ y < W₁₁ₙ x₁' y then Qₙ y else 0) ≤
        (2 : ℝ) ^ (-(n : ℝ) * θ) := by
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (by
      rw [← Finset.mul_sum, (PMF.pi (fun i ↦ W₁₁ (x₁' i))).sum_toReal_eq_one, mul_one])
    split_ifs with hlt
    · have hpow : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * θ) := Real.rpow_pos_of_pos (by norm_num) _
      rw [neg_mul, Real.rpow_neg (by norm_num)]
      exact (le_inv_mul_iff₀ hpow).mpr hlt.le
    · positivity
  refine (Finset.sum_le_sum fun x₁' _ ↦
    mul_le_mul_of_nonneg_left (hy_bd x₁') ENNReal.toReal_nonneg).trans_eq ?_
  rw [← Finset.sum_mul, p₁ₙ.sum_toReal_eq_one, one_mul]

private lemma falseAlarm_cond_le {𝒳₁ 𝒳₂ 𝒴 : Type*} [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴]
    {n : ℕ} (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) (Wxy : 𝒳₁ → 𝒳₂ → PMF 𝒴) (θ : ℝ) :
    (∑ x₂ : Fin n → 𝒳₂, ∑ x₁' : Fin n → 𝒳₁, ∑ x₁ : Fin n → 𝒳₁, ∑ y : Fin n → 𝒴,
      if (2 : ℝ) ^ ((n : ℝ) * θ) *
          (PMF.pi (fun i ↦ p₁.bind fun a ↦ Wxy a (x₂ i)) y).toReal <
          (PMF.pi (fun i ↦ Wxy (x₁' i) (x₂ i)) y).toReal then
        (PMF.pi (fun _ ↦ p₂) x₂).toReal * (PMF.pi (fun _ ↦ p₁) x₁').toReal *
          (PMF.pi (fun _ ↦ p₁) x₁).toReal * (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal
      else 0) ≤ (2 : ℝ) ^ (-(n : ℝ) * θ) := by
  let p₁ₙ := PMF.pi fun _ : Fin n ↦ p₁
  let p₂ₙ := PMF.pi fun _ : Fin n ↦ p₂
  have hrow (x₂ : Fin n → 𝒳₂) (x₁' : Fin n → 𝒳₁) :
      (∑ x₁ : Fin n → 𝒳₁, ∑ y : Fin n → 𝒴, if (2 : ℝ) ^ ((n : ℝ) * θ) *
          (PMF.pi (fun i ↦ p₁.bind fun a ↦ Wxy a (x₂ i)) y).toReal <
          (PMF.pi (fun i ↦ Wxy (x₁' i) (x₂ i)) y).toReal then
        (p₂ₙ x₂).toReal * (p₁ₙ x₁').toReal * (p₁ₙ x₁).toReal *
          (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal else 0) ≤
      (p₂ₙ x₂).toReal * (p₁ₙ x₁').toReal * (2 : ℝ) ^ (-(n : ℝ) * θ) := by
    rw [Finset.sum_comm]
    let Qₓ (y : Fin n → 𝒴) := (PMF.pi (fun i ↦ p₁.bind fun a ↦ Wxy a (x₂ i)) y).toReal
    have h1 (y : Fin n → 𝒴) : (∑ x₁, if (2 : ℝ) ^ ((n : ℝ) * θ) * Qₓ y <
        (PMF.pi (fun i ↦ Wxy (x₁' i) (x₂ i)) y).toReal then (p₂ₙ x₂).toReal * (p₁ₙ x₁').toReal *
        (p₁ₙ x₁).toReal * (PMF.pi (fun i ↦ Wxy (x₁ i) (x₂ i)) y).toReal else 0) =
        (p₂ₙ x₂).toReal * (p₁ₙ x₁').toReal * if (2 : ℝ) ^ ((n : ℝ) * θ) * Qₓ y <
          (PMF.pi (fun i ↦ Wxy (x₁' i) (x₂ i)) y).toReal then Qₓ y else 0 := by
      split_ifs
      · simp_rw [mul_assoc, ← Finset.mul_sum]; congr 2
        exact sum_pi_mul_pi_channel p₁ (fun i a ↦ Wxy a (x₂ i)) y
      · simp
    simp_rw [show ∀ y, (PMF.pi (fun i ↦ p₁.bind fun a ↦ Wxy a (x₂ i)) y).toReal = Qₓ y from
      fun _ ↦ rfl]
    simp_rw [h1, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y _ ↦ ?_).trans (by
      rw [← Finset.mul_sum, (PMF.pi (fun i ↦ Wxy (x₁' i) (x₂ i))).sum_toReal_eq_one, mul_one]))
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    split_ifs with hlt
    · have hpow : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * θ) := Real.rpow_pos_of_pos (by norm_num) _
      rw [neg_mul, Real.rpow_neg (by norm_num)]
      exact (le_inv_mul_iff₀ hpow).mpr hlt.le
    · positivity
  change (∑ x₂, ∑ x₁', _) ≤ _
  refine (Finset.sum_le_sum fun x₂ _ ↦ Finset.sum_le_sum fun x₁' _ ↦ hrow x₂ x₁').trans_eq ?_
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, p₁ₙ.sum_toReal_eq_one, mul_one,
    p₂ₙ.sum_toReal_eq_one, one_mul]

/-- TIN threshold decoder error expectation bound over a binning ensemble. -/
lemma avgBlockError_tin_binning_le {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) {n M_s M_d M₂ : ℕ} (hn : 1 ≤ n)
    (hMs : 0 < M_s) (hMd : 0 < M_d) (hM2 : 0 < M₂) (θ : ℝ)
    (hθ : θ < marginalMutualInfoReceiver W p₁ p₂) :
    let _ : NeZero M_s := ⟨hMs.ne'⟩; let _ : NeZero M_d := ⟨hMd.ne'⟩
    let _ : NeZero M₂ := ⟨hM2.ne'⟩
    let W₁₁ : DiscreteChannel 𝒳₁ 𝒴₁ := fun x₁ ↦ p₂.bind fun x₂ ↦ receiverChannel W x₁ x₂
    let δ := marginalMutualInfoReceiver W p₁ p₂ - θ
    ∃ dec : (Fin M_s × Fin M_d → Fin n → 𝒳₁) → (Fin M₂ → Fin n → 𝒳₂) →
        (Fin n → 𝒴₁) → Fin M_s,
      (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin M₂ → Fin n → 𝒳₂,
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
          (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
          avgBlockErrorWTHI W (binningCode c₁ c₂ (dec c₁ c₂))) ≤
        channelInfoVariance p₁ W₁₁ / ((n : ℝ) * δ ^ 2) +
          (M_s * M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ) := by
  classical
  intro _ _ _ W₁₁ δ
  let p₁ₙ := PMF.pi fun _ : Fin n ↦ p₁; let p₂ₙ := PMF.pi fun _ : Fin n ↦ p₂
  let P₁ := PMF.pi fun _ : Fin M_s × Fin M_d ↦ p₁ₙ; let P₂ := PMF.pi fun _ : Fin M₂ ↦ p₂ₙ
  let Q := channelOutputPMF p₁ W₁₁
  let mw (w : Fin M_s) (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁)
      (_ : Fin M₂ → Fin n → 𝒳₂) (y₁ : Fin n → 𝒴₁) : Prop :=
    ∃ d : Fin M_d, (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
      (PMF.pi (fun i ↦ W₁₁ (c₁ (w, d) i)) y₁).toReal
  refine ⟨fun c₁ c₂ ↦ umDecDiscrete (fun w ↦ mw w c₁ c₂),
    avgErr_binningCode_um_le W p₁ p₂ mw fun w d k ↦ ?_⟩
  have hδ : 0 < δ := sub_pos.mpr hθ
  have hmiss : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
      ∑ y₁, if ¬ mw w c₁ c₂ y₁ then
        (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) ≤
      channelInfoVariance p₁ W₁₁ / ((n : ℝ) * δ ^ 2) := by
    have hsub (c₁ c₂ y₁) :
        (if ¬ mw w c₁ c₂ y₁ then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) ≤
        if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ W₁₁ (c₁ (w, d) i)) y₁).toReal) then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 := by
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
          (PMF.pi (fun i ↦ W₁₁ (c₁ (w, d) i)) y₁).toReal
      · have h1 : mw w c₁ c₂ y₁ := ⟨d, h2⟩
        rw [ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr h2)]
      · rw [ite_eq_left h2]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hstep1 :
        (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if ¬ mw w c₁ c₂ y₁ then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) ≤
        ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ W₁₁ (c₁ (w, d) i)) y₁).toReal) then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0 :=
      Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y₁ _ ↦ hsub c₁ c₂ y₁)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hrw1 : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
        if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ W₁₁ (c₁ (w, d) i)) y₁).toReal) then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
        ∑ x₁ : Fin n → 𝒳₁, ∑ x₂ : Fin n → 𝒳₂, ∑ y₁ : Fin n → 𝒴₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ W₁₁ (x₁ i)) y₁).toReal) then
            (p₁ₙ x₁).toReal * (p₂ₙ x₂).toReal *
              ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0 := by
      have hc1 (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) :
          (∑ c₂ : Fin M₂ → Fin n → 𝒳₂, (P₂ c₂).toReal * ∑ y₁,
            if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ W₁₁ (c₁ (w, d) i)) y₁).toReal) then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
          ∑ x₂ : Fin n → 𝒳₂, (p₂ₙ x₂).toReal * ∑ y₁ : Fin n → 𝒴₁,
            if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ W₁₁ (c₁ (w, d) i)) y₁).toReal) then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0 :=
        sum_pi_eval_mul' p₂ₙ (fun x₂ : Fin n → 𝒳₂ ↦ ∑ y₁ : Fin n → 𝒴₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ W₁₁ (c₁ (w, d) i)) y₁).toReal) then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0) k
      simp_rw [mul_assoc, ← Finset.mul_sum, hc1]
      rw [sum_pi_eval_mul' p₁ₙ (fun x₁ ↦ ∑ x₂, (p₂ₙ x₂).toReal * ∑ y₁,
        if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ W₁₁ (x₁ i)) y₁).toReal) then
          ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) (w, d)]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      split_ifs <;> ring
    have hcollapse : (∑ x₁ : Fin n → 𝒳₁, ∑ x₂ : Fin n → 𝒳₂, ∑ y₁ : Fin n → 𝒴₁,
        if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ W₁₁ (x₁ i)) y₁).toReal) then
          (p₁ₙ x₁).toReal * (p₂ₙ x₂).toReal *
            ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) =
        ∑ x₁ : Fin n → 𝒳₁, ∑ y₁ : Fin n → 𝒴₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ W₁₁ (x₁ i)) y₁).toReal) then
            (p₁ₙ x₁).toReal * (PMF.pi (fun i ↦ W₁₁ (x₁ i)) y₁).toReal else 0 := by
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      split_ifs
      · simp
      · simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        exact sum_pi_mul_pi_channel p₂ (fun i x₂ ↦ receiverChannel W (x₁ i) x₂) y₁
    refine hstep1.trans (hrw1 ▸ hcollapse ▸ ?_)
    have h0 := channelThresholdSet_compl_prob_le_chebyshev hn p₁ W₁₁ hδ
    rw [Fintype.sum_prod_type] at h0
    refine le_trans (Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun y₁ _ ↦ ?_) h0
    have hth : channelMutualInfo p₁ W₁₁ - δ = θ := by
      dsimp [δ, marginalMutualInfoReceiver_def, W₁₁]; ring
    by_cases hlt : (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
        (PMF.pi (fun i ↦ W₁₁ (x₁ i)) y₁).toReal
    · rw [ite_eq_right (not_not.mpr hlt)]
      exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
    · have hmem : (x₁, y₁) ∈ (channelThresholdSet n p₁ W₁₁ ((n : ℝ) *
          (channelMutualInfo p₁ W₁₁ - δ)))ᶜ := by
        simpa [Set.mem_compl_iff, mem_channelThresholdSet_iff, hth, dmcExtend_apply, Q] using hlt
      rw [ite_eq_left hlt, Set.indicator_of_mem hmem, channelJointPMF_apply, ENNReal.toReal_mul,
        dmcExtend_apply]
  have hfa (u : Fin M_s) (hne : u ≠ w) :
      (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if mw u c₁ c₂ y₁ then
        (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) ≤
      (M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ) := by
    have hsplit (c₁ c₂ y₁) :
        (if mw u c₁ c₂ y₁ then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) ≤
        ∑ d' : Fin M_d, if (2 : ℝ) ^ ((n : ℝ) * θ) *
            (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ W₁₁ (c₁ (u, d') i)) y₁).toReal then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 := by
      by_cases hm : mw u c₁ c₂ y₁
      · obtain ⟨d', hd'⟩ := hm
        have hmw : mw u c₁ c₂ y₁ := ⟨d', hd'⟩
        rw [show (if mw u c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal by
            split_ifs; rfl]
        refine le_trans ?_ (Finset.single_le_sum (f := fun d'' ↦ if (2 : ℝ) ^ ((n : ℝ) * θ) *
            (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ W₁₁ (c₁ (u, d'') i)) y₁).toReal then
            (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0)
          (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ d'))
        rw [show (if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ W₁₁ (c₁ (u, d') i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal by
            split_ifs; rfl]
      · rw [show (if mw u c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            0 by split_ifs; rfl]
        exact Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have h1 :
        (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if mw u c₁ c₂ y₁ then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) ≤
        ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ d' : Fin M_d, ∑ y₁,
          if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ W₁₁ (c₁ (u, d') i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0 :=
      Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y₁ _ ↦ hsplit c₁ c₂ y₁).trans_eq
          Finset.sum_comm) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have h1' : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ d' : Fin M_d, ∑ y₁,
        if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ W₁₁ (c₁ (u, d') i)) y₁).toReal then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
        ∑ d', ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
          if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ W₁₁ (c₁ (u, d') i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0 := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    refine (h1.trans_eq h1').trans ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ) ^ (-(n : ℝ) * θ))
      fun d' _ ↦ ?_).trans_eq (by simp))
    have hne' : (u, d') ≠ (w, d) := fun h ↦ hne (congr_arg Prod.fst h)
    have hrw1 : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
        if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ W₁₁ (c₁ (u, d') i)) y₁).toReal then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
        ∑ x₁', ∑ x₁, ∑ x₂, ∑ y₁,
          if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ W₁₁ (x₁' i)) y₁).toReal then
            (p₁ₙ x₁').toReal * (p₁ₙ x₁).toReal * (p₂ₙ x₂).toReal *
              ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0 := by
      have hc1 (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) :
          (∑ c₂ : Fin M₂ → Fin n → 𝒳₂, (P₂ c₂).toReal * ∑ y₁,
            if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ W₁₁ (c₁ (u, d') i)) y₁).toReal then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
          ∑ x₂, (p₂ₙ x₂).toReal * ∑ y₁,
            if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ W₁₁ (c₁ (u, d') i)) y₁).toReal then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0 :=
        sum_pi_eval_mul' p₂ₙ (fun x₂ : Fin n → 𝒳₂ ↦ ∑ y₁ : Fin n → 𝒴₁,
          if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ W₁₁ (c₁ (u, d') i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0) k
      simp_rw [mul_assoc, ← Finset.mul_sum, hc1]
      rw [sum_pi_pair_mul' p₁ₙ hne' fun x₁ x₁' ↦ ∑ x₂, (p₂ₙ x₂).toReal * ∑ y₁,
        if (2 : ℝ) ^ ((n : ℝ) * θ) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ W₁₁ (x₁' i)) y₁).toReal then
          ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁' _ ↦
        Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      split_ifs <;> ring
    exact hrw1 ▸ falseAlarm_prod_le p₁ p₂ (receiverChannel W) θ
  refine add_le_add hmiss ((Finset.sum_le_sum fun u hu ↦
    hfa u (Finset.mem_erase.mp hu).1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M_s)))
    (Nat.cast_nonneg _)) (by positivity)

/-- Single-helper (`M₂ = 1`) conditional threshold decoder error expectation bound. -/
lemma avgBlockError_condM1_binning_le {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) {n M_s M_d : ℕ} (hn : 1 ≤ n)
    (hMs : 0 < M_s) (hMd : 0 < M_d) (θ : ℝ) (hθ : θ < condMutualInfo₁Receiver W p₁ p₂) :
    let _ : NeZero M_s := ⟨hMs.ne'⟩; let _ : NeZero M_d := ⟨hMd.ne'⟩
    let Wt : DiscreteChannel 𝒳₁ (𝒳₂ × 𝒴₁) :=
      fun x₁ ↦ p₂.bind fun x₂ ↦ (receiverChannel W x₁ x₂).map (Prod.mk x₂)
    let δ := condMutualInfo₁Receiver W p₁ p₂ - θ
    ∃ dec : (Fin M_s × Fin M_d → Fin n → 𝒳₁) → (Fin 1 → Fin n → 𝒳₂) →
        (Fin n → 𝒴₁) → Fin M_s,
      (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin 1 → Fin n → 𝒳₂,
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
          (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
          avgBlockErrorWTHI W (binningCode c₁ c₂ (dec c₁ c₂))) ≤
        channelInfoVariance p₁ Wt / ((n : ℝ) * δ ^ 2) +
          (M_s * M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ) := by
  classical
  intro _ _ Wt δ
  let p₁ₙ := PMF.pi fun _ : Fin n ↦ p₁; let p₂ₙ := PMF.pi fun _ : Fin n ↦ p₂
  let P₁ := PMF.pi fun _ : Fin M_s × Fin M_d ↦ p₁ₙ; let P₂ := PMF.pi fun _ : Fin 1 ↦ p₂ₙ
  let W₁₂ (x₂ : Fin n → 𝒳₂) (y₁ : Fin n → 𝒴₁) :=
    (PMF.pi (fun i ↦ p₁.bind fun a ↦ receiverChannel W a (x₂ i)) y₁).toReal
  let mw (w : Fin M_s) (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁)
      (c₂ : Fin 1 → Fin n → 𝒳₂) (y₁ : Fin n → 𝒴₁) : Prop :=
    ∃ d : Fin M_d, (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
      (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal
  refine ⟨fun c₁ c₂ ↦ umDecDiscrete (fun w ↦ mw w c₁ c₂),
    avgErr_binningCode_um_le W p₁ p₂ mw fun w d k ↦ ?_⟩
  rw [Subsingleton.elim k 0]
  have hδ : 0 < δ := sub_pos.mpr hθ
  have hmiss : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
      ∑ y₁, if ¬ mw w c₁ c₂ y₁ then
        (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁ |>.toReal else 0) ≤
      channelInfoVariance p₁ Wt / ((n : ℝ) * δ ^ 2) := by
    have hsub (c₁ c₂ y₁) :
        (if ¬ mw w c₁ c₂ y₁ then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁ |>.toReal else 0) ≤
        if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal) then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁ |>.toReal else 0 := by
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
          (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal
      · have h1 : mw w c₁ c₂ y₁ := ⟨d, h2⟩
        rw [ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr h2)]
      · rw [ite_eq_left h2]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hstep1 :
        (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if ¬ mw w c₁ c₂ y₁ then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0) ≤
        ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal) then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0 :=
      Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y₁ _ ↦ hsub c₁ c₂ y₁)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hrw1 : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
        if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal) then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0) =
        ∑ x₂ : Fin n → 𝒳₂, ∑ x₁ : Fin n → 𝒳₁, ∑ y₁ : Fin n → 𝒴₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ x₂ y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal) then
            (p₂ₙ x₂).toReal * (p₁ₙ x₁).toReal *
              ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0 := by
      have hc1 (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) :
          (∑ c₂ : Fin 1 → Fin n → 𝒳₂, (P₂ c₂).toReal * ∑ y₁,
            if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal) then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0) =
          ∑ x₂ : Fin n → 𝒳₂, (p₂ₙ x₂).toReal * ∑ y₁ : Fin n → 𝒴₁,
            if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ x₂ y₁ <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal) then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0 :=
        sum_pi_eval_mul' p₂ₙ (fun x₂ : Fin n → 𝒳₂ ↦ ∑ y₁ : Fin n → 𝒴₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ x₂ y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal) then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0)
          (0 : Fin 1)
      simp_rw [mul_assoc, ← Finset.mul_sum, hc1]
      rw [sum_pi_eval_mul' p₁ₙ (fun x₁ ↦ ∑ x₂, (p₂ₙ x₂).toReal * ∑ y₁,
        if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ x₂ y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal) then
          ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) (w, d)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      split_ifs <;> ring
    have h0 := condChannel_lower_threshold_prob p₁ p₂ (receiverChannel W) hn hδ
    dsimp only at h0
    rw [show (∑ x₂ : 𝒳₂, (p₂ x₂).toReal * channelMutualInfo p₁ (fun x₁ ↦ receiverChannel W x₁ x₂)) -
      δ = θ by dsimp [δ]; rw [condMutualInfo₁Receiver_def]; ring] at h0
    exact hstep1.trans (hrw1 ▸ h0)
  have hfa (u : Fin M_s) (hne : u ≠ w) :
      (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if mw u c₁ c₂ y₁ then
        (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁ |>.toReal else 0) ≤
      (M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ) := by
    have hsplit (c₁ c₂ y₁) :
        (if mw u c₁ c₂ y₁ then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁ |>.toReal else 0) ≤
        ∑ d' : Fin M_d, if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ 0 i)) y₁).toReal then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁ |>.toReal else 0 := by
      by_cases hm : mw u c₁ c₂ y₁
      · obtain ⟨d', hd'⟩ := hm
        have hmw : mw u c₁ c₂ y₁ := ⟨d', hd'⟩
        rw [show (if mw u c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0) =
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal by
            split_ifs; rfl]
        refine le_trans ?_ (Finset.single_le_sum (f := fun d'' ↦ if (2 : ℝ) ^ ((n : ℝ) * θ) *
            W₁₂ (c₂ 0) y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d'') i) (c₂ 0 i)) y₁).toReal then
            (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁ |>.toReal else 0)
          (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ d'))
        rw [show (if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ 0 i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0) =
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal by
            split_ifs; rfl]
      · rw [show (if mw u c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0) =
            0 by split_ifs; rfl]
        exact Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have h1 :
        (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if mw u c₁ c₂ y₁ then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0) ≤
        ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ d' : Fin M_d, ∑ y₁,
          if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ 0 i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0 :=
      Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y₁ _ ↦ hsplit c₁ c₂ y₁).trans_eq
          Finset.sum_comm) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have h1' : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ d' : Fin M_d, ∑ y₁,
        if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ 0 i)) y₁).toReal then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0) =
        ∑ d', ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
          if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ 0 i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0 := by
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    refine (h1.trans_eq h1').trans ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ) ^ (-(n : ℝ) * θ))
      fun d' _ ↦ ?_).trans_eq (by simp))
    have hne' : (u, d') ≠ (w, d) := fun h ↦ hne (congr_arg Prod.fst h)
    have hrw1 : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
        if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ 0 i)) y₁).toReal then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0) =
        ∑ x₂, ∑ x₁', ∑ x₁, ∑ y₁, if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ x₂ y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (x₁' i) (x₂ i)) y₁).toReal then
          (p₂ₙ x₂).toReal * (p₁ₙ x₁').toReal * (p₁ₙ x₁).toReal *
            ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0 := by
      have hc1 (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) :
          (∑ c₂ : Fin 1 → Fin n → 𝒳₂, (P₂ c₂).toReal * ∑ y₁,
            if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ (c₂ 0) y₁ <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ 0 i)) y₁).toReal then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ 0 i)) y₁).toReal else 0) =
          ∑ x₂, (p₂ₙ x₂).toReal * ∑ y₁,
            if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ x₂ y₁ <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (x₂ i)) y₁).toReal then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0 :=
        sum_pi_eval_mul' p₂ₙ (fun x₂ : Fin n → 𝒳₂ ↦ ∑ y₁ : Fin n → 𝒴₁,
          if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ x₂ y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (x₂ i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0)
          (0 : Fin 1)
      simp_rw [mul_assoc, ← Finset.mul_sum, hc1]
      rw [sum_pi_pair_mul' p₁ₙ hne' fun x₁ x₁' ↦ ∑ x₂, (p₂ₙ x₂).toReal * ∑ y₁,
        if (2 : ℝ) ^ ((n : ℝ) * θ) * W₁₂ x₂ y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (x₁' i) (x₂ i)) y₁).toReal then
          ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0]
      simp_rw [Finset.mul_sum]
      rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁' _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
        Finset.sum_congr rfl fun y₁ _ ↦ ?_
      split_ifs <;> ring
    exact hrw1 ▸ falseAlarm_cond_le p₁ p₂ (receiverChannel W) θ
  refine add_le_add hmiss ((Finset.sum_le_sum fun u hu ↦
    hfa u (Finset.mem_erase.mp hu).1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M_s)))
    (Nat.cast_nonneg _)) (by positivity)

/-- Joint 2-user MAC threshold decoder error expectation bound over a binning ensemble. -/
lemma avgBlockError_mac_binning_le {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] (W : DiscreteWTHI 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂)
    (p₁ : PMF 𝒳₁) (p₂ : PMF 𝒳₂) {n M_s M_d M₂ : ℕ} (hn : 1 ≤ n)
    (hMs : 0 < M_s) (hMd : 0 < M_d) (hM2 : 0 < M₂) (θ₁ θ₁₂ : ℝ)
    (hθ₁ : θ₁ < condMutualInfo₁Receiver W p₁ p₂) (hθ₁₂ : θ₁₂ < jointMutualInfoReceiver W p₁ p₂) :
    let _ : NeZero M_s := ⟨hMs.ne'⟩; let _ : NeZero M_d := ⟨hMd.ne'⟩
    let _ : NeZero M₂ := ⟨hM2.ne'⟩
    let Wt : DiscreteChannel 𝒳₁ (𝒳₂ × 𝒴₁) :=
      fun x₁ ↦ p₂.bind fun x₂ ↦ (receiverChannel W x₁ x₂).map (Prod.mk x₂)
    let Wj : DiscreteChannel (𝒳₁ × 𝒳₂) 𝒴₁ := fun z ↦ receiverChannel W z.1 z.2
    let δ₁ := condMutualInfo₁Receiver W p₁ p₂ - θ₁
    let δ₁₂ := jointMutualInfoReceiver W p₁ p₂ - θ₁₂
    ∃ dec : (Fin M_s × Fin M_d → Fin n → 𝒳₁) → (Fin M₂ → Fin n → 𝒳₂) →
        (Fin n → 𝒴₁) → Fin M_s,
      (∑ c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁, ∑ c₂ : Fin M₂ → Fin n → 𝒳₂,
        (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₁) c₁).toReal *
          (PMF.pi (fun _ ↦ PMF.pi fun _ ↦ p₂) c₂).toReal *
          avgBlockErrorWTHI W (binningCode c₁ c₂ (dec c₁ c₂))) ≤
        channelInfoVariance p₁ Wt / ((n : ℝ) * δ₁ ^ 2) +
          channelInfoVariance (prodInputPMF p₁ p₂) Wj / ((n : ℝ) * δ₁₂ ^ 2) +
          (M_s * M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁) +
          (M_s * M_d * M₂ : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁₂) := by
  classical
  intro _ _ _ Wt Wj δ₁ δ₁₂
  let p₁ₙ := PMF.pi fun _ : Fin n ↦ p₁; let p₂ₙ := PMF.pi fun _ : Fin n ↦ p₂
  let P₁ := PMF.pi fun _ : Fin M_s × Fin M_d ↦ p₁ₙ; let P₂ := PMF.pi fun _ : Fin M₂ ↦ p₂ₙ
  let W₁₂ (x₂ : Fin n → 𝒳₂) (y₁ : Fin n → 𝒴₁) :=
    (PMF.pi (fun i ↦ p₁.bind fun a ↦ receiverChannel W a (x₂ i)) y₁).toReal
  let Q := channelOutputPMF (prodInputPMF p₁ p₂) Wj
  let mw (w : Fin M_s) (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁)
      (c₂ : Fin M₂ → Fin n → 𝒳₂) (y₁ : Fin n → 𝒴₁) : Prop :=
    ∃ d : Fin M_d, ∃ k : Fin M₂,
      (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
        (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal ∧
      (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
        (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal
  refine ⟨fun c₁ c₂ ↦ umDecDiscrete (fun w ↦ mw w c₁ c₂),
    avgErr_binningCode_um_le W p₁ p₂ mw fun w d k ↦ ?_⟩
  have hδ₁ : 0 < δ₁ := sub_pos.mpr hθ₁
  have hδ₁₂ : 0 < δ₁₂ := sub_pos.mpr hθ₁₂
  have hmiss : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
      ∑ y₁, if ¬ mw w c₁ c₂ y₁ then
        (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) ≤
      channelInfoVariance p₁ Wt / ((n : ℝ) * δ₁ ^ 2) +
        channelInfoVariance (prodInputPMF p₁ p₂) Wj / ((n : ℝ) * δ₁₂ ^ 2) := by
    have hsub (c₁ c₂ y₁) :
        (if ¬ mw w c₁ c₂ y₁ then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) ≤
        (if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal) then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) +
        (if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal) then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) := by
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
          (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal
      · by_cases h3 : (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal
        · have h1 : mw w c₁ c₂ y₁ := ⟨d, k, h2, h3⟩
          rw [ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr h2),
            ite_eq_right (not_not.mpr h3), add_zero]
        · rw [ite_eq_right (not_not.mpr h2), ite_eq_left h3, zero_add]
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      · rw [ite_eq_left h2]
        by_cases hm : mw w c₁ c₂ y₁
        · rw [ite_eq_right (not_not.mpr hm)]
          exact add_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity)
        · rw [ite_eq_left hm]
          exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    have hstep1 :
        (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if ¬ mw w c₁ c₂ y₁ then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) ≤
        ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
          ((∑ y₁, if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal) then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) +
          ∑ y₁, if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal) then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) :=
      Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y₁ _ ↦
          hsub c₁ c₂ y₁).trans_eq Finset.sum_add_distrib)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simp_rw [mul_add, Finset.sum_add_distrib] at hstep1
    refine hstep1.trans (add_le_add ?_ ?_)
    · have hrw1 : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal) then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
          ∑ x₂ : Fin n → 𝒳₂, ∑ x₁ : Fin n → 𝒳₁, ∑ y₁ : Fin n → 𝒴₁,
            if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ x₂ y₁ <
                (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal) then
              (p₂ₙ x₂).toReal * (p₁ₙ x₁).toReal *
                ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0 := by
        have hc1 (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) :
            (∑ c₂ : Fin M₂ → Fin n → 𝒳₂, (P₂ c₂).toReal * ∑ y₁,
              if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
                  (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal) then
                ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            ∑ x₂ : Fin n → 𝒳₂, (p₂ₙ x₂).toReal * ∑ y₁ : Fin n → 𝒴₁,
              if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ x₂ y₁ <
                  (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal) then
                ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0 :=
          sum_pi_eval_mul' p₂ₙ (fun x₂ : Fin n → 𝒳₂ ↦ ∑ y₁ : Fin n → 𝒴₁,
            if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ x₂ y₁ <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal) then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0) k
        simp_rw [mul_assoc, ← Finset.mul_sum, hc1]
        rw [sum_pi_eval_mul' p₁ₙ (fun x₁ ↦ ∑ x₂, (p₂ₙ x₂).toReal * ∑ y₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ x₂ y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal) then
            ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) (w, d)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        split_ifs <;> ring
      have h0 := condChannel_lower_threshold_prob p₁ p₂ (receiverChannel W) hn hδ₁
      dsimp only at h0
      rw [show (∑ x₂ : 𝒳₂, (p₂ x₂).toReal *
          channelMutualInfo p₁ (fun x₁ ↦ receiverChannel W x₁ x₂)) -
        δ₁ = θ₁ by dsimp [δ₁]; rw [condMutualInfo₁Receiver_def]; ring] at h0
      exact hrw1 ▸ h0
    · have hrw2 : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal) then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
          ∑ x₂ : Fin n → 𝒳₂, ∑ x₁ : Fin n → 𝒳₁, ∑ y₁ : Fin n → 𝒴₁,
            if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal) then
              (p₂ₙ x₂).toReal * (p₁ₙ x₁).toReal *
                ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0 := by
        have hc1 (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) :
            (∑ c₂ : Fin M₂ → Fin n → 𝒳₂, (P₂ c₂).toReal * ∑ y₁,
              if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                  (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal) then
                ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            ∑ x₂ : Fin n → 𝒳₂, (p₂ₙ x₂).toReal * ∑ y₁ : Fin n → 𝒴₁,
              if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                  (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal) then
                ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0 :=
          sum_pi_eval_mul' p₂ₙ (fun x₂ : Fin n → 𝒳₂ ↦ ∑ y₁ : Fin n → 𝒴₁,
            if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal) then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0) k
        simp_rw [mul_assoc, ← Finset.mul_sum, hc1]
        rw [sum_pi_eval_mul' p₁ₙ (fun x₁ ↦ ∑ x₂, (p₂ₙ x₂).toReal * ∑ y₁,
          if ¬ ((2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal) then
            ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) (w, d)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        split_ifs <;> ring
      have h0 := prodInput_lower_threshold_prob p₁ p₂ (receiverChannel W) hn hδ₁₂
      dsimp only at h0
      have hpi : prodInputPMF p₁ p₂ = p₁.bind fun x₁ ↦ PMF.map (fun x₂ ↦ (x₁, x₂)) p₂ := by
        ext ⟨x₁, x₂⟩
        rw [prodInputPMF_apply, PMF.bind_apply, tsum_eq_single x₁]
        · rw [PMF.map_apply, tsum_eq_single x₂] <;> simp +contextual [Prod.ext_iff, eq_comm]
        · exact fun _ hx ↦ by
            rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [Prod.ext_iff, hx.symm],
              mul_zero]
      rw [show channelMutualInfo (prodInputPMF p₁ p₂) Wj - δ₁₂ = θ₁₂ by
        dsimp [δ₁₂, Wj]; rw [jointMutualInfoReceiver_def, ← hpi]; ring] at h0
      exact hrw2 ▸ h0
  have hQ_eq : Q = channelOutputPMF p₁ (fun x₁ ↦ p₂.bind fun x₂ ↦ receiverChannel W x₁ x₂) :=
    (prodChannel_outputPMF_left p₁ p₂ (receiverChannel W)).symm
  have hfa (u : Fin M_s) (hne : u ≠ w) :
      (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if mw u c₁ c₂ y₁ then
        (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) ≤
      (M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁) +
        (M_d * M₂ : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁₂) := by
    have hsplit (c₁ c₂ y₁) :
        (if mw u c₁ c₂ y₁ then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) ≤
        (∑ d' : Fin M_d, if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
            (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k i)) y₁).toReal then
          (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) +
        (∑ d' : Fin M_d, ∑ k' ∈ Finset.univ.erase k,
          if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k' i)) y₁).toReal then
            (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) := by
      by_cases hm : mw u c₁ c₂ y₁
      · obtain ⟨d', k', hk1, hk12⟩ := hm
        have hmw : mw u c₁ c₂ y₁ := ⟨d', k', hk1, hk12⟩
        rw [show (if mw u c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal by
            split_ifs; rfl]
        by_cases hkk : k' = k
        · subst hkk
          refine le_add_of_le_of_nonneg (le_trans ?_ (Finset.single_le_sum (f := fun d'' ↦
            if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k') y₁ <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d'') i) (c₂ k' i)) y₁).toReal then
              (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k' i)) y₁ |>.toReal else 0)
            (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ d')))
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          rw [show (if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k') y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k' i)) y₁).toReal then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k' i)) y₁).toReal else 0) =
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k' i)) y₁).toReal by
              split_ifs; rfl]
        · refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) ?_
          refine le_trans (le_trans ?_ (Finset.single_le_sum
            (f := fun k'' ↦ if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k'' i)) y₁).toReal then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_erase.mpr ⟨hkk, Finset.mem_univ _⟩)))
            (Finset.single_le_sum
              (f := fun d'' ↦ ∑ k'' ∈ Finset.univ.erase k,
                if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                    (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d'') i) (c₂ k'' i)) y₁).toReal then
                  ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
              (Finset.mem_univ d'))
          rw [show (if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k' i)) y₁).toReal then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal by
              split_ifs; rfl]
      · rw [show (if mw u c₁ c₂ y₁ then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            0 by split_ifs; rfl]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    have h1 :
        (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, if mw u c₁ c₂ y₁ then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) ≤
        ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
          ((∑ y₁, ∑ d' : Fin M_d, if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) +
          ∑ y₁, ∑ d' : Fin M_d, ∑ k' ∈ Finset.univ.erase k,
            if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k' i)) y₁).toReal then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) :=
      Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y₁ _ ↦
          hsplit c₁ c₂ y₁).trans_eq Finset.sum_add_distrib)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    simp_rw [mul_add, Finset.sum_add_distrib] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · have hswap1 : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, ∑ d',
          if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k i)) y₁).toReal then
            (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) =
          ∑ d', ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
            if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k i)) y₁).toReal then
              (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 := by
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦
          Finset.sum_comm).trans ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
            Finset.sum_comm)
      rw [hswap1]
      refine (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ) ^ (-(n : ℝ) * θ₁))
        fun d' _ ↦ ?_).trans_eq (by simp)
      have hne' : (u, d') ≠ (w, d) := fun h ↦ hne (congr_arg Prod.fst h)
      have hrw1 : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
          if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k i)) y₁).toReal then
          ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
          ∑ x₂, ∑ x₁', ∑ x₁, ∑ y₁, if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ x₂ y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (x₁' i) (x₂ i)) y₁).toReal then
            (p₂ₙ x₂).toReal * (p₁ₙ x₁').toReal * (p₁ₙ x₁).toReal *
              ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0 := by
        have hc1 (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) :
            (∑ c₂ : Fin M₂ → Fin n → 𝒳₂, (P₂ c₂).toReal * ∑ y₁,
              if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ (c₂ k) y₁ <
                  (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k i)) y₁).toReal then
                ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            ∑ x₂, (p₂ₙ x₂).toReal * ∑ y₁,
              if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ x₂ y₁ <
                  (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (x₂ i)) y₁).toReal then
                ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0 :=
          sum_pi_eval_mul' p₂ₙ (fun x₂ : Fin n → 𝒳₂ ↦ ∑ y₁ : Fin n → 𝒴₁,
            if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ x₂ y₁ <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (x₂ i)) y₁).toReal then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0) k
        simp_rw [mul_assoc, ← Finset.mul_sum, hc1]
        rw [sum_pi_pair_mul' p₁ₙ hne' fun x₁ x₁' ↦ ∑ x₂, (p₂ₙ x₂).toReal * ∑ y₁,
          if (2 : ℝ) ^ ((n : ℝ) * θ₁) * W₁₂ x₂ y₁ <
              (PMF.pi (fun i ↦ receiverChannel W (x₁' i) (x₂ i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0]
        simp_rw [Finset.mul_sum]
        rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁' _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
          Finset.sum_congr rfl fun y₁ _ ↦ ?_
        split_ifs <;> ring
      exact hrw1 ▸ falseAlarm_cond_le p₁ p₂ (receiverChannel W) θ₁
    · have hswap2 :
          (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁, ∑ d', ∑ k' ∈ Finset.univ.erase k,
            if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k' i)) y₁).toReal then
              (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) =
          ∑ d', ∑ k' ∈ Finset.univ.erase k, ∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal *
            ∑ y₁, if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k' i)) y₁).toReal then
              (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 := by
        simp_rw [show ∀ (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) (c₂ : Fin M₂ → Fin n → 𝒳₂),
            (∑ y₁ : Fin n → 𝒴₁, ∑ d' : Fin M_d, ∑ k' ∈ Finset.univ.erase k,
              if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                  (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k' i)) y₁).toReal then
                (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0) =
            ∑ d' : Fin M_d, ∑ k' ∈ Finset.univ.erase k, ∑ y₁ : Fin n → 𝒴₁,
              if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                  (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k' i)) y₁).toReal then
                (PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁ |>.toReal else 0 from
          fun _ _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)]
        simp_rw [Finset.mul_sum]
        rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
        refine Finset.sum_congr rfl fun d' _ ↦ ?_
        exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      rw [hswap2]
      refine (Finset.sum_le_sum fun d' _ ↦ ?_).trans (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
      refine (Finset.sum_le_sum fun k' hk' ↦ ?_).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M₂)))
          (by positivity))
      have hne1 : (u, d') ≠ (w, d) := fun h ↦ hne (congr_arg Prod.fst h)
      have hne2 : k' ≠ k := (Finset.mem_erase.mp hk').1
      have hterm : (∑ c₁, ∑ c₂, (P₁ c₁).toReal * (P₂ c₂).toReal * ∑ y₁,
          if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k' i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
          ∑ x₁' : Fin n → 𝒳₁, ∑ x₂' : Fin n → 𝒳₂, ∑ x₁ : Fin n → 𝒳₁, ∑ x₂ : Fin n → 𝒳₂,
            ∑ y₁ : Fin n → 𝒴₁,
            if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ receiverChannel W (x₁' i) (x₂' i)) y₁).toReal then
              (p₁ₙ x₁').toReal * (p₂ₙ x₂').toReal * (p₁ₙ x₁).toReal * (p₂ₙ x₂).toReal *
                ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0 := by
        have hc1 (c₁ : Fin M_s × Fin M_d → Fin n → 𝒳₁) :
            (∑ c₂ : Fin M₂ → Fin n → 𝒳₂, (P₂ c₂).toReal * ∑ y₁,
              if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                  (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (c₂ k' i)) y₁).toReal then
                ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (c₂ k i)) y₁).toReal else 0) =
            ∑ x₂ : Fin n → 𝒳₂, ∑ x₂' : Fin n → 𝒳₂, (p₂ₙ x₂).toReal * (p₂ₙ x₂').toReal *
              ∑ y₁ : Fin n → 𝒴₁,
                if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                    (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (x₂' i)) y₁).toReal then
                  ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0 :=
          sum_pi_pair_mul' p₂ₙ hne2 fun x₂ x₂' : Fin n → 𝒳₂ ↦ ∑ y₁ : Fin n → 𝒴₁,
            if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ receiverChannel W (c₁ (u, d') i) (x₂' i)) y₁).toReal then
              ((PMF.pi fun i ↦ receiverChannel W (c₁ (w, d) i) (x₂ i)) y₁).toReal else 0
        simp_rw [mul_assoc, ← Finset.mul_sum, hc1]
        rw [sum_pi_pair_mul' p₁ₙ hne1 fun x₁ x₁' ↦ ∑ x₂, ∑ x₂', (p₂ₙ x₂).toReal * (p₂ₙ x₂').toReal *
          ∑ y₁, if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
              (PMF.pi (fun i ↦ receiverChannel W (x₁' i) (x₂' i)) y₁).toReal then
            ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁' _ ↦ ?_
        simp_rw [Finset.mul_sum]
        rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂' _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
          Finset.sum_congr rfl fun x₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        split_ifs <;> ring
      rw [hterm]
      have hsum12 (y₁ : Fin n → 𝒴₁) : (∑ x₁ : Fin n → 𝒳₁, ∑ x₂ : Fin n → 𝒳₂,
          (p₁ₙ x₁).toReal * (p₂ₙ x₂).toReal *
            ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal) =
          (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal := by
        have hx1 (x₁ : Fin n → 𝒳₁) : (∑ x₂, (p₂ₙ x₂).toReal *
            ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal) =
            ((PMF.pi fun i ↦ p₂.bind fun x₂ ↦ receiverChannel W (x₁ i) x₂) y₁).toReal :=
          sum_pi_mul_pi_channel p₂ (fun i x₂ ↦ receiverChannel W (x₁ i) x₂) y₁
        simp_rw [mul_assoc, ← Finset.mul_sum, hx1]
        exact (sum_pi_mul_pi_channel p₁ (fun _ x₁ ↦ p₂.bind fun x₂ ↦ receiverChannel W x₁ x₂)
          y₁).trans (by rw [hQ_eq, channelOutputPMF_def])
      have hrow (x₁' : Fin n → 𝒳₁) (x₂' : Fin n → 𝒳₂) :
          (∑ x₁, ∑ x₂, ∑ y₁,
            if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                (PMF.pi (fun i ↦ receiverChannel W (x₁' i) (x₂' i)) y₁).toReal then
              (p₁ₙ x₁').toReal * (p₂ₙ x₂').toReal * (p₁ₙ x₁).toReal * (p₂ₙ x₂).toReal *
                ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) ≤
          (p₁ₙ x₁').toReal * (p₂ₙ x₂').toReal * (2 : ℝ) ^ (-(n : ℝ) * θ₁₂) := by
        rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
        have hy (y₁ : Fin n → 𝒴₁) :
            (∑ x₁, ∑ x₂,
              if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                  (PMF.pi (fun i ↦ receiverChannel W (x₁' i) (x₂' i)) y₁).toReal then
                (p₁ₙ x₁').toReal * (p₂ₙ x₂').toReal * (p₁ₙ x₁).toReal * (p₂ₙ x₂).toReal *
                  ((PMF.pi fun i ↦ receiverChannel W (x₁ i) (x₂ i)) y₁).toReal else 0) =
            (p₁ₙ x₁').toReal * (p₂ₙ x₂').toReal *
              if (2 : ℝ) ^ ((n : ℝ) * θ₁₂) * (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal <
                  (PMF.pi (fun i ↦ receiverChannel W (x₁' i) (x₂' i)) y₁).toReal then
                (PMF.pi (fun _ : Fin n ↦ Q) y₁).toReal else 0 := by
          split_ifs
          · simp_rw [← hsum12 y₁, Finset.mul_sum, mul_assoc]
          · simp
        simp_rw [hy, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y₁ _ ↦ ?_).trans (by
          rw [← Finset.mul_sum,
            (PMF.pi (fun i ↦ receiverChannel W (x₁' i) (x₂' i))).sum_toReal_eq_one, mul_one]))
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        split_ifs with hlt
        · have hpow : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * θ₁₂) := Real.rpow_pos_of_pos (by norm_num) _
          rw [neg_mul, Real.rpow_neg (by norm_num)]
          exact (le_inv_mul_iff₀ hpow).mpr hlt.le
        · positivity
      refine (Finset.sum_le_sum fun x₁' _ ↦ Finset.sum_le_sum fun x₂' _ ↦
        hrow x₁' x₂').trans_eq ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have hp2 : (∑ x₂', (p₂ₙ x₂').toReal * (2 : ℝ) ^ (-(n : ℝ) * θ₁₂)) =
          (2 : ℝ) ^ (-(n : ℝ) * θ₁₂) := by
        rw [← Finset.sum_mul, p₂ₙ.sum_toReal_eq_one, one_mul]
      simp_rw [hp2]
      rw [← Finset.sum_mul, p₁ₙ.sum_toReal_eq_one, one_mul]
  rw [add_assoc (_ + _)]
  refine add_le_add hmiss ?_
  have hsum_er : (∑ u ∈ Finset.univ.erase w,
      ((M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁) + (M_d * M₂ : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁₂))) ≤
      (M_s * M_d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁) +
        (M_s * M_d * M₂ : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * θ₁₂) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc : ((Finset.univ.erase w).card : ℝ) ≤ M_s :=
      Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M_s))
    exact add_le_add (by rw [← mul_assoc]; gcongr)
      (by rw [← mul_assoc, ← mul_assoc]; gcongr)
  exact (Finset.sum_le_sum fun u hu ↦ hfa u (Finset.mem_erase.mp hu).1).trans hsum_er

end ReceiverDecodingExpectations

end Papers.arxiv_0804_1382

end
