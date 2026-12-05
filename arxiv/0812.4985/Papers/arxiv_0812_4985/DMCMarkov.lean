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

public import Papers.arxiv_0812_4985.Defs
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Memoryless Partially Cognitive Channel Markov Chains and Single-Letter Outer Region

Formalizes the first half of Section III.A (`ISIT_ver.tex:98-133`) of G. Chung, S. Sridharan,
S. Vishwanath, and C. S. Hwang, *"On the Capacity of Partially Cognitive Radios"*,
`arXiv:0812.4985v1`:
- Discrete conditional-independence, chain-rule (`condEntropyRVReal_pi_fin`), and Fano
  (`condEntropyRVReal_le_binEntropy_add_mul_log_card`) lemmas;
- Message uniformity, independence, and Shannon entropy identities under `codeMeasure W C`
  (`shannonEntropyRVReal_msgW₀`, `shannonEntropyRVReal_msgW₁`, `shannonEntropyRVReal_msgW₂`,
  `shannonEntropyRVReal_msgW₀_msgW₁`, `condEntropyRVReal_msgW₀_msgW₁`,
  `condEntropyRVReal_msgW₂_msgW₀`, `condMutualInfoRVReal_msgW₂_txX₁Vec_msgW₀`,
  `indepFun_msgW₁_txX₂`);
- **Lemma 1** (`\label{Lemma1}`, `ISIT_ver.tex:107-114`):
  $(W_0, W_t) \Rightarrow (W_0, X_t^n) \Rightarrow Y_t^n$ for $t = 1, 2$ and their single-letter
  specializations (`lemma1_markov_user1`, `lemma1_markov_user2`,
  `lemma1_markov_user1_singleLetter`, `lemma1_markov_user2_singleLetter`);
- **Theorem 1 single-letter outer-bound region definitions** (`\label{main}`,
  `ISIT_ver.tex:116-132`): `dmcR0Info`, `dmcSumRateInfo`, `dmcR2Info`, `IsDMCOuterAuxiliary`,
  `dmcOuterBoundRateSlice`, `dmcOuterBoundSlice`, `dmcOuterBoundBaseUnion`,
  `dmcOuterBoundRegion`.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0812_4985

universe u

/-! ### 1. General Conditional Independence, Chain Rule, and Fano Helpers -/

section Helpers

private lemma aem {Ω α : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace α] {f : Ω → α} {P : Measure Ω} : AEMeasurable f P :=
  Measurable.of_discrete.aemeasurable

/-- Real measure of a predicate set on a finite measurable space with singleton measurable sets
equals the sum of singleton measures over satisfying elements. -/
theorem measureReal_eq_sum_if {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (p : Ω → Prop) [DecidablePred p] :
    P.real {ω | p ω} = ∑ ω : Ω, if p ω then P.real {ω} else 0 := by
  classical
  have hset : ({ω : Ω | p ω} : Set Ω) = ((Finset.univ.filter p : Finset Ω) : Set Ω) := by
    ext ω; simp
  rw [hset, Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]; rfl

/-- Product-factorization criterion for vanishing conditional mutual information
$I(U; V \mid W) = 0$ on a finite probability space reindexed by `e : A × B × C ≃ Ω`. -/
theorem condMutualInfoRVReal_eq_zero_of_equiv_factor
    {Ω α β γ A B C : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [Finite A] [Finite B] [Fintype C] (e : A × B × C ≃ Ω)
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (Pw : γ → A → Prop) (Qw : γ → B → Prop) (uw : γ → A → α) (vw : γ → B → β)
    (fw : γ → A → ℝ) (gw : γ → B → ℝ)
    (hW_iff : ∀ w a b c, W (e (a, b, c)) = w ↔ Pw w a ∧ Qw w b)
    (hU_eq : ∀ w a b c, Pw w a → Qw w b → U (e (a, b, c)) = uw w a)
    (hV_eq : ∀ w a b c, Pw w a → Qw w b → V (e (a, b, c)) = vw w b)
    (hP_sum : ∀ w a b, Pw w a → Qw w b → (∑ c : C, P.real {e (a, b, c)}) = fw w a * gw w b) :
    condMutualInfoRVReal U V W P = 0 := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω; let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  rw [condMutualInfoRVReal_eq_zero_iff aem aem aem]; intro x y w
  have hrect : ∀ (R₁ : A → Prop) (R₂ : B → Prop), (∀ a, R₁ a → Pw w a) → (∀ b, R₂ b → Qw w b) →
      P.real {ω | R₁ (e.symm ω).1 ∧ R₂ (e.symm ω).2.1} =
        (∑ a : A, if R₁ a then fw w a else 0) * (∑ b : B, if R₂ b then gw w b else 0) := by
    intro R₁ R₂ hR₁ hR₂
    rw [measureReal_eq_sum_if, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : R₁ a
    · by_cases h2 : R₂ b
      · simp [h1, h2, hP_sum w a b (hR₁ a h1) (hR₂ b h2)]
      · simp [h1, h2]
    · simp [h1]
  have hset1 : U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w}) = {ω | (Pw w (e.symm ω).1 ∧
      uw w (e.symm ω).1 = x) ∧ (Qw w (e.symm ω).2.1 ∧ vw w (e.symm ω).2.1 = y)} := by
    ext ω; obtain ⟨⟨a, b, c⟩, rfl⟩ := e.surjective ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply, hW_iff]; grind
  have hset2 : W ⁻¹' {w} = {ω | Pw w (e.symm ω).1 ∧ Qw w (e.symm ω).2.1} := by
    ext ω; obtain ⟨⟨a, b, c⟩, rfl⟩ := e.surjective ω; simp [Equiv.symm_apply_apply, hW_iff]
  have hset3 : U ⁻¹' {x} ∩ W ⁻¹' {w} =
      {ω | (Pw w (e.symm ω).1 ∧ uw w (e.symm ω).1 = x) ∧ Qw w (e.symm ω).2.1} := by
    ext ω; obtain ⟨⟨a, b, c⟩, rfl⟩ := e.surjective ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply, hW_iff]; grind
  have hset4 : V ⁻¹' {y} ∩ W ⁻¹' {w} =
      {ω | Pw w (e.symm ω).1 ∧ (Qw w (e.symm ω).2.1 ∧ vw w (e.symm ω).2.1 = y)} := by
    ext ω; obtain ⟨⟨a, b, c⟩, rfl⟩ := e.surjective ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply, hW_iff]; grind
  rw [hset1, hset3, hset4, hset2,
    hrect (fun a ↦ Pw w a ∧ uw w a = x) (fun b ↦ Qw w b ∧ vw w b = y) (fun _ h ↦ h.1)
      (fun _ h ↦ h.1), hrect (Pw w) (Qw w) (fun _ h ↦ h) (fun _ h ↦ h),
    hrect (fun a ↦ Pw w a ∧ uw w a = x) (Qw w) (fun _ h ↦ h.1) (fun _ h ↦ h),
    hrect (Pw w) (fun b ↦ Qw w b ∧ vw w b = y) (fun _ h ↦ h) (fun _ h ↦ h.1)]; ring

private lemma indepFun_of_condMutualInfoRVReal_unit
    {Ω α β : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (h0 : condMutualInfoRVReal U V (fun _ : Ω ↦ ()) P = 0) :
    mutualInfoRV U V P = 0 ∧ U ⟂ᵢ[P] V := by
  have htr : (mutualInfoRV U V P).toReal = 0 := by
    rw [toReal_mutualInfoRV_eq_add_sub_joint aem aem, ← condEntropyRVReal_const_right () aem,
      ← condEntropyRVReal_const_right () aem, ← condEntropyRVReal_const_right () (aem.prodMk aem),
      ← condMutualInfoRVReal_def]; exact h0
  have hmi : mutualInfoRV U V P = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 htr).resolve_right (mutualInfoRV_ne_top_of_fintype U V P)
  exact ⟨hmi, (mutualInfoRV_eq_zero_iff_indepFun aem aem).1 hmi⟩

/-- Data-processing inequality on the conditioning argument of discrete conditional entropy:
if $Y_2 = h_1 \circ Y_1$, then $H(Z \mid Y_1) \le H(Z \mid Y_2)$. -/
theorem ce_le_factor {Ω α β₁ β₂ : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β₁] [MeasurableSpace β₁] [MeasurableSingletonClass β₁]
    [Fintype β₂] [MeasurableSpace β₂] [MeasurableSingletonClass β₂]
    (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) [IsProbabilityMeasure P]
    (h₁ : β₁ → β₂) (heq₁ : ∀ ω, Y₂ ω = h₁ (Y₁ ω)) :
    condEntropyRVReal Z Y₁ P ≤ condEntropyRVReal Z Y₂ P := by
  simpa [Function.comp_def, ← heq₁] using condEntropyRVReal_le_comp_right (U := Z) (V := Y₁)
    (h := h₁) aem aem Measurable.of_discrete

/-- Invariance of discrete conditional entropy $H(Z \mid Y)$ under mutual factorization of the
conditioning variable $Y_1 \leftrightarrow Y_2$. -/
theorem ce_congr {Ω α β₁ β₂ : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β₁] [MeasurableSpace β₁] [MeasurableSingletonClass β₁]
    [Fintype β₂] [MeasurableSpace β₂] [MeasurableSingletonClass β₂]
    (Z : Ω → α) (Y₁ : Ω → β₁) (Y₂ : Ω → β₂) (P : Measure Ω) [IsProbabilityMeasure P]
    (h₁ : β₁ → β₂) (h₂ : β₂ → β₁) (heq₁ : ∀ ω, Y₂ ω = h₁ (Y₁ ω)) (heq₂ : ∀ ω, Y₁ ω = h₂ (Y₂ ω)) :
    condEntropyRVReal Z Y₁ P = condEntropyRVReal Z Y₂ P :=
  le_antisymm (ce_le_factor Z Y₁ Y₂ P h₁ heq₁) (ce_le_factor Z Y₂ Y₁ P h₂ heq₂)

/-- Conditional $n$-variable additive chain rule for discrete Shannon entropy. -/
theorem condEntropyRVReal_pi_fin {Ω γ : Type*} [MeasurableSpace Ω]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {n : ℕ} {δ : Fin n → Type*} [∀ k, Fintype (δ k)] [∀ k, MeasurableSpace (δ k)]
    [∀ k, MeasurableSingletonClass (δ k)] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ∀ k : Fin n, Ω → δ k} {Z : Ω → γ}
    (hU : ∀ k, AEMeasurable (U k) P) (hZ : AEMeasurable Z P) :
    condEntropyRVReal (fun ω (k : Fin n) ↦ U k ω) Z P = ∑ k : Fin n, condEntropyRVReal (U k)
      (fun ω ↦ (fun (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω, Z ω)) P := by
  induction n with
  | zero =>
    have _ : Unique (∀ k : Fin 0, δ k) := inferInstance
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      show (fun ω (k : Fin 0) ↦ U k ω) = fun _ : Ω ↦ (default : ∀ k : Fin 0, δ k) by
        funext ω; exact Unique.eq_default _, condEntropyRVReal_const_left _ hZ]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), δ k) ≃ᵐ δ (Fin.last m) × (∀ j : Fin m, δ j.castSucc) :=
      ⟨(Fin.snocEquiv δ).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : condEntropyRVReal (fun ω (k : Fin (m + 1)) ↦ U k ω) Z P =
        condEntropyRVReal (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) Z P := by
      rw [show (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
          e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω by funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hU) hZ).symm
    rw [hcomp, condEntropyRVReal_prod_left (hU (Fin.last m))
      (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hZ,
      ih (fun j ↦ hU j.castSucc), Fin.sum_univ_castSucc]; rfl

/-- Fano conditional entropy bound for any non-zero message cardinality $M \ge 1$. -/
theorem condEntropyRVReal_le_binEntropy_add_mul_log_card {Ω β : Type*} [MeasurableSpace Ω]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {M : ℕ} [NeZero M]
    {U : Ω → Fin M} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {gHat : β → Fin M} (hg : Measurable gHat) :
    condEntropyRVReal U V P ≤ Real.binEntropy (P.real {ω | gHat (V ω) ≠ U ω}) +
      P.real {ω | gHat (V ω) ≠ U ω} * Real.log (M : ℝ) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos M)) with hM1 | hM2
  · subst hM1
    have hempty : ({ω : Ω | gHat (V ω) ≠ U ω} : Set Ω) = ∅ := by
      ext ω; simp [Subsingleton.elim (gHat (V ω)) (U ω)]
    have hconst : U = fun _ : Ω ↦ (0 : Fin 1) := by funext ω; exact Subsingleton.elim _ _
    rw [hempty, hconst, condEntropyRVReal_const_left _ hV, measureReal_empty,
      Real.binEntropy_zero, zero_mul, add_zero]
  · have hcard : 2 ≤ Fintype.card (Fin M) := by rw [Fintype.card_fin]; exact hM2
    refine (condEntropyRVReal_le_binEntropy_add_mul_log hcard hU hV hg).trans ?_
    rw [Fintype.card_fin]; have hM2_r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (by linarith)) (measureReal_nonneg (μ := P))) _

end Helpers

/-! ### 2. Message Uniformity, Independence, and Entropy under `codeMeasure W C` -/

section MessageEntropyAndIndependence

variable {X₁ X₂ Y₁ Y₂ : Type u} {M₀ M₁ M₂ n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂]
  [MeasurableSpace Y₁] [MeasurableSpace Y₂]

private lemma uniformFintype_map_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  ext b; rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro a ha; have hne : b ≠ e a := fun h ↦ ha (by simp [h]); simp [hne]

private lemma uniformFintype_map_fst {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype (α × β)).map Prod.fst = PMF.uniformFintype α := by
  classical
  ext a; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'.symm]) (by simp)]
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm (Fintype.card α : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

/-- Explicit singleton probability formula for `codeMeasure W C` in `ℝ`. -/
theorem codeMeasure_real_singleton [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂)
    (z : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂)) :
    (codeMeasure W C).real {z} = ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ *
      ∏ i : Fin n, (W (C.enc₁ (z.1.1, z.1.2.1) i, C.enc₂ (z.1.1, z.1.2.2) i) (z.2 i)).toReal := by
  rw [codeMeasure_def, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
    codeJointPMF_apply, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_prod, Nat.cast_mul,
    Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, mul_assoc]

omit [NeZero M₀] [NeZero M₁] [NeZero M₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂] in
private lemma sum_outputs_prod_channel_toReal [Finite Y₁] [Finite Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    let _ : Fintype Y₁ := Fintype.ofFinite Y₁; let _ : Fintype Y₂ := Fintype.ofFinite Y₂
    (∑ y : Fin n → Y₁ × Y₂, ∏ i : Fin n, (W (x₁ i, x₂ i) (y i)).toReal) = 1 := by
  let _ : Fintype Y₁ := Fintype.ofFinite Y₁; let _ : Fintype Y₂ := Fintype.ofFinite Y₂
  have heq : ∀ y : Fin n → Y₁ × Y₂, (∏ i : Fin n, (W (x₁ i, x₂ i) (y i)).toReal) =
      (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal := fun y ↦ by
    rw [dmcExtend_apply_prod, ENNReal.toReal_prod]
  simp_rw [heq]; exact PMF.sum_toReal_eq_one (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)))

private lemma shannonEntropyRVReal_of_equiv_fst
    {α β : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [Nonempty β] (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (e : Fin M₀ × Fin M₁ × Fin M₂ ≃ α × β)
    (U : (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) → α) (hU : ∀ ω, U ω = (e ω.1).1) :
    shannonEntropyRVReal U (codeMeasure W C) = Real.log (Fintype.card α) := by
  let _ : Fintype β := Fintype.ofFinite β
  have hmap_fst : (codeMeasure W C).map Prod.fst =
      (PMF.uniformFintype (Fin M₀ × Fin M₁ × Fin M₂)).toMeasure := by
    rw [codeMeasure_def, PMF.toMeasure_map _ _ measurable_fst, codeJointPMF_def,
      map_fst_channelJointPMF]
  have hmap : (codeMeasure W C).map U = (PMF.uniformFintype α).toMeasure := by
    rw [show U = (Prod.fst ∘ e) ∘ Prod.fst from funext hU,
      ← Measure.map_map Measurable.of_discrete measurable_fst, hmap_fst,
      PMF.toMeasure_map _ _ Measurable.of_discrete, ← PMF.map_comp,
      uniformFintype_map_equiv e, uniformFintype_map_fst]
  rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]

/-- Under `codeMeasure W C`, $H(W_0) = \log M_0$. -/
@[simp, grind =]
theorem shannonEntropyRVReal_msgW₀ (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    shannonEntropyRVReal msgW₀ (codeMeasure W C) = Real.log (M₀ : ℝ) := by
  simpa [Fintype.card_fin] using shannonEntropyRVReal_of_equiv_fst W C (Equiv.refl _) msgW₀
    (fun _ ↦ rfl)

/-- Under `codeMeasure W C`, $H(W_1) = \log M_1$. -/
@[simp, grind =]
theorem shannonEntropyRVReal_msgW₁ (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    shannonEntropyRVReal msgW₁ (codeMeasure W C) = Real.log (M₁ : ℝ) :=
  let e : Fin M₀ × Fin M₁ × Fin M₂ ≃ Fin M₁ × (Fin M₀ × Fin M₂) :=
    ⟨fun w ↦ (w.2.1, w.1, w.2.2), fun z ↦ (z.2.1, z.1, z.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  by simpa [Fintype.card_fin] using shannonEntropyRVReal_of_equiv_fst W C e msgW₁ (fun _ ↦ rfl)

/-- Under `codeMeasure W C`, $H(W_2) = \log M_2$. -/
@[simp, grind =]
theorem shannonEntropyRVReal_msgW₂ (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    shannonEntropyRVReal msgW₂ (codeMeasure W C) = Real.log (M₂ : ℝ) :=
  let e : Fin M₀ × Fin M₁ × Fin M₂ ≃ Fin M₂ × (Fin M₀ × Fin M₁) :=
    ⟨fun w ↦ (w.2.2, w.1, w.2.1), fun z ↦ (z.2.1, z.2.2, z.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  by simpa [Fintype.card_fin] using shannonEntropyRVReal_of_equiv_fst W C e msgW₂ (fun _ ↦ rfl)

/-- Under `codeMeasure W C`, $H(W_0, W_1) = \log(M_0 M_1)$ (`ISIT_ver.tex:165`). -/
@[simp, grind =]
theorem shannonEntropyRVReal_msgW₀_msgW₁ (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    shannonEntropyRVReal (fun ω ↦ (msgW₀ ω, msgW₁ ω)) (codeMeasure W C) =
      Real.log ((M₀ : ℝ) * (M₁ : ℝ)) :=
  let e : Fin M₀ × Fin M₁ × Fin M₂ ≃ (Fin M₀ × Fin M₁) × Fin M₂ :=
    ⟨fun w ↦ ((w.1, w.2.1), w.2.2), fun z ↦ (z.1.1, z.1.2, z.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  by simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
    shannonEntropyRVReal_of_equiv_fst W C e (fun ω ↦ (msgW₀ ω, msgW₁ ω)) (fun _ ↦ rfl)

/-- For positive block length $n \ge 1$, $H(W_0, W_1) = n (R_0 + R_1)$ (`ISIT_ver.tex:165`). -/
theorem shannonEntropyRVReal_msgW₀_msgW₁_eq_mul_blockRate [NeZero n]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    shannonEntropyRVReal (fun ω ↦ (msgW₀ ω, msgW₁ ω)) (codeMeasure W C) =
      (n : ℝ) * (blockRate M₀ n + blockRate M₁ n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [shannonEntropyRVReal_msgW₀_msgW₁, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne M₀))
    (Nat.cast_ne_zero.mpr (NeZero.ne M₁)), blockRate_def, blockRate_def]; field_simp

/-- Under `codeMeasure W C`, $H(W_0 \mid W_1) = \log M_0$ (`ISIT_ver.tex:136`). -/
@[simp, grind =]
theorem condEntropyRVReal_msgW₀_msgW₁ (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    condEntropyRVReal msgW₀ msgW₁ (codeMeasure W C) = Real.log (M₀ : ℝ) := by
  have hchain := shannonEntropyRVReal_prod_eq_right (P := codeMeasure W C) (U := msgW₀) (V := msgW₁)
    (measurable_fst.comp measurable_fst).aemeasurable
    ((measurable_fst.comp measurable_snd).comp measurable_fst).aemeasurable
  rw [shannonEntropyRVReal_msgW₀_msgW₁, shannonEntropyRVReal_msgW₁,
    Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne M₀))
      (Nat.cast_ne_zero.mpr (NeZero.ne M₁))] at hchain; linarith

/-- For positive block length $n \ge 1$, $H(W_0 \mid W_1) = n R_0$ (`ISIT_ver.tex:136`). -/
theorem condEntropyRVReal_msgW₀_msgW₁_eq_mul_blockRate [NeZero n]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    condEntropyRVReal msgW₀ msgW₁ (codeMeasure W C) = (n : ℝ) * blockRate M₀ n := by
  rw [condEntropyRVReal_msgW₀_msgW₁, blockRate_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- Under `codeMeasure W C`, $H(W_2 \mid W_0) = \log M_2$ (`ISIT_ver.tex:153`). -/
@[simp, grind =]
theorem condEntropyRVReal_msgW₂_msgW₀ (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    condEntropyRVReal msgW₂ msgW₀ (codeMeasure W C) = Real.log (M₂ : ℝ) := by
  let e : Fin M₀ × Fin M₁ × Fin M₂ ≃ (Fin M₂ × Fin M₀) × Fin M₁ :=
    ⟨fun w ↦ ((w.2.2, w.1), w.2.1), fun z ↦ (z.1.2, z.2, z.1.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hjoint : shannonEntropyRVReal (fun ω ↦ (msgW₂ ω, msgW₀ ω)) (codeMeasure W C) =
      Real.log ((M₂ : ℝ) * (M₀ : ℝ)) := by
    simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
      shannonEntropyRVReal_of_equiv_fst W C e (fun ω ↦ (msgW₂ ω, msgW₀ ω)) (fun _ ↦ rfl)
  have hchain := shannonEntropyRVReal_prod_eq_right (P := codeMeasure W C) (U := msgW₂) (V := msgW₀)
    ((measurable_snd.comp measurable_snd).comp measurable_fst).aemeasurable
    (measurable_fst.comp measurable_fst).aemeasurable
  rw [hjoint, shannonEntropyRVReal_msgW₀, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne M₂))
    (Nat.cast_ne_zero.mpr (NeZero.ne M₀))] at hchain; linarith

/-- For positive block length $n \ge 1$, $H(W_2 \mid W_0) = n R_2$ (`ISIT_ver.tex:153`). -/
theorem condEntropyRVReal_msgW₂_msgW₀_eq_mul_blockRate [NeZero n]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    condEntropyRVReal msgW₂ msgW₀ (codeMeasure W C) = (n : ℝ) * blockRate M₂ n := by
  rw [condEntropyRVReal_msgW₂_msgW₀, blockRate_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

private abbrev equivMsgOutputSplit :
    (Fin M₀ × Fin M₂) × Fin M₁ × (Fin n → Y₁ × Y₂) ≃
      (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) :=
  ⟨fun z ↦ ((z.1.1, z.2.1, z.1.2), z.2.2), fun ω ↦ ((ω.1.1, ω.1.2.2), ω.1.2.1, ω.2),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

variable [MeasurableSingletonClass Y₁] [MeasurableSingletonClass Y₂]

/-- Conditional independence of $W_2$ and $X_1^n$ given $W_0$:
$I(W_2; X_1^n \mid W_0) = 0$ (`ISIT_ver.tex:156, 162`). -/
@[simp, grind =]
theorem condMutualInfoRVReal_msgW₂_txX₁Vec_msgW₀
    [Fintype X₁] [MeasurableSpace X₁] [MeasurableSingletonClass X₁] [Finite Y₁] [Finite Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    condMutualInfoRVReal msgW₂ (txX₁Vec C) msgW₀ (codeMeasure W C) = 0 := by
  let _ : Fintype Y₁ := Fintype.ofFinite Y₁; let _ : Fintype Y₂ := Fintype.ofFinite Y₂
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor equivMsgOutputSplit
    (fun w a ↦ a.1 = w) (fun _ _ ↦ True) (fun _ a ↦ a.2) (fun w b ↦ C.enc₁ (w, b))
    (fun _ _ ↦ ((M₀ : ℝ) * (M₂ : ℝ))⁻¹) (fun _ _ ↦ (M₁ : ℝ)⁻¹)
    (fun w a b c ↦ by simp [msgW₀_def]) (fun _ _ _ _ _ _ ↦ rfl)
    (fun w a b c hp _ ↦ by simp [txX₁Vec_def, hp]) (fun w a b _ _ ↦ ?_)
  simp_rw [codeMeasure_real_singleton, Equiv.coe_fn_mk]
  rw [← Finset.mul_sum, sum_outputs_prod_channel_toReal, mul_one]; ring

/-- Conditional independence of $W_1$ and $X_{2,i}$ under `codeMeasure W C`. -/
theorem condMutualInfoRVReal_msgW₁_txX₂_unit
    [Fintype X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [Finite Y₁] [Finite Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    condMutualInfoRVReal msgW₁ (txX₂ C i) (fun _ ↦ ()) (codeMeasure W C) = 0 := by
  let _ : Fintype Y₁ := Fintype.ofFinite Y₁; let _ : Fintype Y₂ := Fintype.ofFinite Y₂
  rw [condMutualInfoRVReal_comm aem aem aem]
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor equivMsgOutputSplit
    (fun _ _ ↦ True) (fun _ _ ↦ True) (fun _ a ↦ C.enc₂ a i) (fun _ b ↦ b)
    (fun _ _ ↦ ((M₀ : ℝ) * (M₂ : ℝ))⁻¹) (fun _ _ ↦ (M₁ : ℝ)⁻¹)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) (fun _ a b _ _ ↦ ?_)
  simp_rw [codeMeasure_real_singleton, Equiv.coe_fn_mk]
  rw [← Finset.mul_sum, sum_outputs_prod_channel_toReal, mul_one]; ring

/-- For every symbol $i \in \mathrm{Fin}\,n$, $V_i = W_1$ and $X_{2,i} = \mathrm{enc}_2(W_0, W_2)_i$
have zero mutual information (`ISIT_ver.tex:127, 191`). -/
@[simp, grind =]
theorem mutualInfoRV_msgW₁_txX₂
    [Finite X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [Finite Y₁] [Finite Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    mutualInfoRV msgW₁ (txX₂ C i) (codeMeasure W C) = 0 := by
  let _ : Fintype X₂ := Fintype.ofFinite X₂
  exact (indepFun_of_condMutualInfoRVReal_unit (condMutualInfoRVReal_msgW₁_txX₂_unit W C i)).1

/-- For every symbol $i \in \mathrm{Fin}\,n$, $V_i = W_1$ and $X_{2,i} = \mathrm{enc}_2(W_0, W_2)_i$
are independent (`ISIT_ver.tex:127, 191`, Constraint 1 of Theorem 1). -/
theorem indepFun_msgW₁_txX₂
    [Finite X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [Finite Y₁] [Finite Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) (i : Fin n) :
    msgW₁ ⟂ᵢ[codeMeasure W C] txX₂ C i := by
  let _ : Fintype X₂ := Fintype.ofFinite X₂
  exact (indepFun_of_condMutualInfoRVReal_unit (condMutualInfoRVReal_msgW₁_txX₂_unit W C i)).2

end MessageEntropyAndIndependence

/-! ### 3. Lemma 1: Partially Cognitive Radio Channel Markov Chains (`ISIT_ver.tex:107-114`) -/

section Lemma1

variable {X₁ X₂ Y₁ Y₂ : Type u} {M₀ M₁ M₂ n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂]
  [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
  [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]

private abbrev equivUser1Split :
    (Fin M₀ × Fin M₁) × (Fin M₂ × (Fin n → Y₁ × Y₂)) × Unit ≃
      (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) :=
  ⟨fun z ↦ ((z.1.1, z.1.2, z.2.1.1), z.2.1.2),
    fun ω ↦ ((ω.1.1, ω.1.2.1), (ω.1.2.2, ω.2), ()), fun _ ↦ rfl, fun _ ↦ rfl⟩

private abbrev equivUser2Split :
    (Fin M₀ × Fin M₂) × (Fin M₁ × (Fin n → Y₁ × Y₂)) × Unit ≃
      (Fin M₀ × Fin M₁ × Fin M₂) × (Fin n → Y₁ × Y₂) :=
  ⟨fun z ↦ ((z.1.1, z.2.1.1, z.1.2), z.2.1.2),
    fun ω ↦ ((ω.1.1, ω.1.2.2), (ω.1.2.1, ω.2), ()), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Lemma 1 for User 1** (`\label{Lemma1}`, `ISIT_ver.tex:107-114`):
$(W_0, W_1) \Rightarrow (W_0, X_1^n) \Rightarrow Y_1^n$ forms a Markov chain under
`codeMeasure W C`. -/
theorem lemma1_markov_user1 [Fintype X₁] [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [Fintype Y₁] [Finite Y₂] (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    IsDiscreteMarkovChain (fun ω ↦ (msgW₀ ω, msgW₁ ω))
      (fun ω ↦ (msgW₀ ω, txX₁Vec C ω)) rxY₁Vec (codeMeasure W C) := by
  rw [isDiscreteMarkovChain_iff]
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor equivUser1Split
    (fun w a ↦ a.1 = w.1 ∧ C.enc₁ a = w.2) (fun _ _ ↦ True)
    (fun _ a ↦ a) (fun _ b ↦ fun i ↦ (b.2 i).1) (fun _ _ ↦ ((M₀ : ℝ) * (M₁ : ℝ))⁻¹)
    (fun w b ↦ (M₂ : ℝ)⁻¹ * ∏ i : Fin n, (W (w.2 i, C.enc₂ (w.1, b.1) i) (b.2 i)).toReal)
    (fun w a b c ↦ by simp [msgW₀_def, txX₁Vec_def, Prod.ext_iff])
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) (fun w a b ⟨hw₀, hx₁⟩ _ ↦ ?_)
  rw [Fintype.sum_unique, codeMeasure_real_singleton]; simp only [Equiv.coe_fn_mk, hw₀]
  have hprod : (∏ i : Fin n, (W (C.enc₁ (w.1, a.2) i, C.enc₂ (w.1, b.1) i) (b.2 i)).toReal) =
      ∏ i : Fin n, (W (w.2 i, C.enc₂ (w.1, b.1) i) (b.2 i)).toReal :=
    Finset.prod_congr rfl fun i _ ↦ by rw [show C.enc₁ (w.1, a.2) i = w.2 i by rw [← hw₀, hx₁]]
  rw [hprod]; ring

/-- Conditional entropy invariance from Lemma 1 (User 1) used at step (a) of `ISIT_ver.tex:168`:
$H(Y_1^n \mid W_0, W_1) = H(Y_1^n \mid W_0, X_1^n)$. -/
theorem condEntropyRVReal_rxY₁Vec_msgW₀_msgW₁
    [Fintype X₁] [MeasurableSpace X₁] [MeasurableSingletonClass X₁] [Fintype Y₁] [Finite Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    condEntropyRVReal rxY₁Vec (fun ω ↦ (msgW₀ ω, msgW₁ ω)) (codeMeasure W C) =
      condEntropyRVReal rxY₁Vec (fun ω ↦ (msgW₀ ω, txX₁Vec C ω)) (codeMeasure W C) := by
  refine (ce_congr rxY₁Vec (fun ω ↦ (msgW₀ ω, msgW₁ ω))
    (fun ω ↦ ((msgW₀ ω, msgW₁ ω), (msgW₀ ω, txX₁Vec C ω))) (codeMeasure W C)
    (fun w ↦ (w, (w.1, C.enc₁ w))) Prod.fst (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
  exact (lemma1_markov_user1 W C).condEntropyRVReal_eq aem aem aem

/-- **Lemma 1 for User 2** (`\label{Lemma1}`, `ISIT_ver.tex:107-114`):
$(W_0, W_2) \Rightarrow (W_0, X_2^n) \Rightarrow Y_2^n$ forms a Markov chain under
`codeMeasure W C`. -/
theorem lemma1_markov_user2 [Fintype X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [Finite Y₁] [Fintype Y₂] (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    IsDiscreteMarkovChain (fun ω ↦ (msgW₀ ω, msgW₂ ω))
      (fun ω ↦ (msgW₀ ω, txX₂Vec C ω)) rxY₂Vec (codeMeasure W C) := by
  rw [isDiscreteMarkovChain_iff]
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor equivUser2Split
    (fun w a ↦ a.1 = w.1 ∧ C.enc₂ a = w.2) (fun _ _ ↦ True)
    (fun _ a ↦ a) (fun _ b ↦ fun i ↦ (b.2 i).2) (fun _ _ ↦ ((M₀ : ℝ) * (M₂ : ℝ))⁻¹)
    (fun w b ↦ (M₁ : ℝ)⁻¹ * ∏ i : Fin n, (W (C.enc₁ (w.1, b.1) i, w.2 i) (b.2 i)).toReal)
    (fun w a b c ↦ by simp [msgW₀_def, txX₂Vec_def, Prod.ext_iff])
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) (fun w a b ⟨hw₀, hx₂⟩ _ ↦ ?_)
  rw [Fintype.sum_unique, codeMeasure_real_singleton]; simp only [Equiv.coe_fn_mk, hw₀]
  have hprod : (∏ i : Fin n, (W (C.enc₁ (w.1, b.1) i, C.enc₂ (w.1, a.2) i) (b.2 i)).toReal) =
      ∏ i : Fin n, (W (C.enc₁ (w.1, b.1) i, w.2 i) (b.2 i)).toReal :=
    Finset.prod_congr rfl fun i _ ↦ by rw [show C.enc₂ (w.1, a.2) i = w.2 i by rw [← hw₀, hx₂]]
  rw [hprod]; ring

/-- Strengthened Lemma 1 Markov chain for User 2 conditioned additionally on $X_1^n$:
$(W_0, W_2) \Rightarrow (X_1^n, W_0, X_2^n) \Rightarrow Y_2^n$. -/
theorem lemma1_markov_user2_given_txX₁Vec
    [Fintype X₁] [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [Fintype X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [Finite Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    IsDiscreteMarkovChain (fun ω ↦ (msgW₀ ω, msgW₂ ω))
      (fun ω ↦ (txX₁Vec C ω, msgW₀ ω, txX₂Vec C ω)) rxY₂Vec (codeMeasure W C) := by
  rw [isDiscreteMarkovChain_iff]
  refine condMutualInfoRVReal_eq_zero_of_equiv_factor equivUser2Split
    (fun w a ↦ a.1 = w.2.1 ∧ C.enc₂ a = w.2.2) (fun w b ↦ C.enc₁ (w.2.1, b.1) = w.1)
    (fun _ a ↦ a) (fun _ b ↦ fun i ↦ (b.2 i).2) (fun _ _ ↦ ((M₀ : ℝ) * (M₂ : ℝ))⁻¹)
    (fun w b ↦ (M₁ : ℝ)⁻¹ * ∏ i : Fin n, (W (w.1 i, w.2.2 i) (b.2 i)).toReal)
    (fun w a b c ↦ by
      simp only [Equiv.coe_fn_mk, msgW₀_def, txX₁Vec_def, txX₂Vec_def, Prod.ext_iff]; grind)
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) (fun w a b ⟨hw₀, hx₂⟩ hx₁ ↦ ?_)
  rw [Fintype.sum_unique, codeMeasure_real_singleton]; simp only [Equiv.coe_fn_mk, hw₀]
  have hprod : (∏ i : Fin n, (W (C.enc₁ (w.2.1, b.1) i, C.enc₂ (w.2.1, a.2) i) (b.2 i)).toReal) =
      ∏ i : Fin n, (W (w.1 i, w.2.2 i) (b.2 i)).toReal :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [show C.enc₁ (w.2.1, b.1) i = w.1 i by rw [hx₁],
        show C.enc₂ (w.2.1, a.2) i = w.2.2 i by rw [← hw₀, hx₂]]
  rw [hprod]; ring

/-- Conditional entropy invariance from Lemma 1 (User 2) used at step (b) of `ISIT_ver.tex:158`:
$H(Y_2^n \mid X_1^n, W_0, W_2) = H(Y_2^n \mid X_1^n, W_0, X_2^n)$. -/
theorem condEntropyRVReal_rxY₂Vec_txX₁Vec_msgW₀_msgW₂
    [Fintype X₁] [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [Fintype X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [Finite Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ n X₁ X₂ Y₁ Y₂) :
    condEntropyRVReal rxY₂Vec (fun ω ↦ (txX₁Vec C ω, msgW₀ ω, msgW₂ ω)) (codeMeasure W C) =
      condEntropyRVReal rxY₂Vec (fun ω ↦ (txX₁Vec C ω, msgW₀ ω, txX₂Vec C ω))
        (codeMeasure W C) := by
  refine (ce_congr rxY₂Vec (fun ω ↦ (txX₁Vec C ω, msgW₀ ω, msgW₂ ω))
    (fun ω ↦ ((msgW₀ ω, msgW₂ ω), (txX₁Vec C ω, msgW₀ ω, txX₂Vec C ω))) (codeMeasure W C)
    (fun z ↦ ((z.2.1, z.2.2), (z.1, z.2.1, C.enc₂ z.2)))
    (fun z ↦ (z.2.1, z.1.1, z.1.2)) (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
  exact (lemma1_markov_user2_given_txX₁Vec W C).condEntropyRVReal_eq aem aem aem

omit [NeZero M₀] [NeZero M₁] [NeZero M₂] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
  [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂] in
private lemma markov_singleLetter_of_vec {Ω α β γ : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {W₀ : Ω → Fin M₀} {Xv : Ω → Fin 1 → β} {Yv : Ω → Fin 1 → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hmk : IsDiscreteMarkovChain U (fun ω ↦ (W₀ ω, Xv ω)) Yv P) :
    IsDiscreteMarkovChain U (fun ω ↦ (W₀ ω, Xv ω 0)) (fun ω ↦ Yv ω 0) P := by
  rw [isDiscreteMarkovChain_iff, condMutualInfoRVReal_eq_cond_sub aem aem aem] at hmk ⊢
  have h1 := ce_congr U (fun ω ↦ (W₀ ω, Xv ω 0)) (fun ω ↦ (W₀ ω, Xv ω)) P
    (fun z ↦ (z.1, fun _ ↦ z.2)) (fun z ↦ (z.1, z.2 0))
    (fun _ ↦ by ext1 <;> [rfl; (funext i; rw [Subsingleton.elim i 0])]) (fun _ ↦ rfl)
  have h2 := ce_congr U (fun ω ↦ (Yv ω 0, (W₀ ω, Xv ω 0))) (fun ω ↦ (Yv ω, (W₀ ω, Xv ω))) P
    (fun z ↦ (fun _ ↦ z.1, (z.2.1, fun _ ↦ z.2.2))) (fun z ↦ (z.1 0, (z.2.1, z.2.2 0)))
    (fun _ ↦ by ext1 <;> [(funext i; rw [Subsingleton.elim i 0]);
      (ext1 <;> [rfl; (funext i; rw [Subsingleton.elim i 0])])]) (fun _ ↦ rfl)
  linarith

/-- Single-letter ($n = 1$) specialization of Lemma 1 for User 1 (`ISIT_ver.tex:111`). -/
theorem lemma1_markov_user1_singleLetter
    [Fintype X₁] [MeasurableSpace X₁] [MeasurableSingletonClass X₁] [Fintype Y₁] [Finite Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ 1 X₁ X₂ Y₁ Y₂) :
    IsDiscreteMarkovChain (fun ω ↦ (msgW₀ ω, msgW₁ ω))
      (fun ω ↦ (msgW₀ ω, txX₁ C 0 ω)) (rxY₁ 0) (codeMeasure W C) :=
  markov_singleLetter_of_vec (Xv := txX₁Vec C) (Yv := rxY₁Vec) (lemma1_markov_user1 W C)

/-- Single-letter ($n = 1$) specialization of Lemma 1 for User 2 (`ISIT_ver.tex:111`). -/
theorem lemma1_markov_user2_singleLetter
    [Fintype X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [Finite Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (C : PartiallyCognitiveCode M₀ M₁ M₂ 1 X₁ X₂ Y₁ Y₂) :
    IsDiscreteMarkovChain (fun ω ↦ (msgW₀ ω, msgW₂ ω))
      (fun ω ↦ (msgW₀ ω, txX₂ C 0 ω)) (rxY₂ 0) (codeMeasure W C) :=
  markov_singleLetter_of_vec (Xv := txX₂Vec C) (Yv := rxY₂Vec) (lemma1_markov_user2 W C)

end Lemma1

/-! ### 4. Theorem 1: Single-Letter Mutual Information & Outer Region (`ISIT_ver.tex:116-132`) -/

section Theorem1Defs

variable {X₁ X₂ Y₁ Y₂ : Type u} [MeasurableSpace X₁] [MeasurableSpace X₂]
  [MeasurableSpace Y₁] [MeasurableSpace Y₂]

/-- Single-letter mutual-information upper bound $I(U, X_1; Y_1 \mid V)$ on $R_0$ in Eq. (4) of
Theorem 1 (`ISIT_ver.tex:120`). -/
def dmcR0Info {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV] [Fintype X₁] [Fintype Y₁]
    (U : Ω → αU) (V : Ω → αV) (x₁ : Ω → X₁) (y₁ : Ω → Y₁) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal (fun ω ↦ (U ω, x₁ ω)) y₁ V P

theorem dmcR0Info_def {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV] [Fintype X₁] [Fintype Y₁]
    (U : Ω → αU) (V : Ω → αV) (x₁ : Ω → X₁) (y₁ : Ω → Y₁) (P : Measure Ω) :
    dmcR0Info U V x₁ y₁ P = condMutualInfoRVReal (fun ω ↦ (U ω, x₁ ω)) y₁ V P := rfl

theorem dmcR0Info_eq_sub {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [MeasurableSingletonClass αU]
    [Fintype αV] [MeasurableSpace αV] [MeasurableSingletonClass αV]
    [Fintype X₁] [MeasurableSingletonClass X₁] [Fintype Y₁] [MeasurableSingletonClass Y₁]
    {U : Ω → αU} {V : Ω → αV} {x₁ : Ω → X₁} {y₁ : Ω → Y₁} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hx₁ : AEMeasurable x₁ P) (hy₁ : AEMeasurable y₁ P) :
    dmcR0Info U V x₁ y₁ P =
      condEntropyRVReal y₁ V P - condEntropyRVReal y₁ (fun ω ↦ ((U ω, x₁ ω), V ω)) P := by
  rw [dmcR0Info_def, condMutualInfoRVReal_comm (hU.prodMk hx₁) hy₁ hV,
    condMutualInfoRVReal_eq_cond_sub hy₁ (hU.prodMk hx₁) hV]

/-- Single-letter mutual-information upper bound $I(U, X_1; Y_1)$ on $R_0 + R_1$ in Eq. (5) of
Theorem 1 (`ISIT_ver.tex:121`). -/
def dmcSumRateInfo {Ω αU : Type*} [MeasurableSpace Ω] [MeasurableSpace αU]
    (U : Ω → αU) (x₁ : Ω → X₁) (y₁ : Ω → Y₁) (P : Measure Ω) : ℝ :=
  (mutualInfoRV (fun ω ↦ (U ω, x₁ ω)) y₁ P).toReal

theorem dmcSumRateInfo_def {Ω αU : Type*} [MeasurableSpace Ω] [MeasurableSpace αU]
    (U : Ω → αU) (x₁ : Ω → X₁) (y₁ : Ω → Y₁) (P : Measure Ω) :
    dmcSumRateInfo U x₁ y₁ P = (mutualInfoRV (fun ω ↦ (U ω, x₁ ω)) y₁ P).toReal := rfl

theorem dmcSumRateInfo_eq_sub {Ω αU : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [MeasurableSingletonClass αU]
    [Fintype X₁] [MeasurableSingletonClass X₁] [Fintype Y₁] [MeasurableSingletonClass Y₁]
    {U : Ω → αU} {x₁ : Ω → X₁} {y₁ : Ω → Y₁} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hx₁ : AEMeasurable x₁ P) (hy₁ : AEMeasurable y₁ P) :
    dmcSumRateInfo U x₁ y₁ P =
      shannonEntropyRVReal y₁ P - condEntropyRVReal y₁ (fun ω ↦ (U ω, x₁ ω)) P := by
  rw [dmcSumRateInfo_def, mutualInfoRV_comm (hU.prodMk hx₁) hy₁,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hy₁ (hU.prodMk hx₁)]

/-- Single-letter mutual-information upper bound $I(X_2; Y_2 \mid U, X_1)$ on $R_2$ in Eq. (6) of
Theorem 1 (`ISIT_ver.tex:122`). -/
def dmcR2Info {Ω αU : Type*} [MeasurableSpace Ω] [Fintype αU] [MeasurableSpace αU]
    [Fintype X₁] [Fintype X₂] [Fintype Y₂]
    (U : Ω → αU) (x₁ : Ω → X₁) (x₂ : Ω → X₂) (y₂ : Ω → Y₂) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal x₂ y₂ (fun ω ↦ (U ω, x₁ ω)) P

theorem dmcR2Info_def {Ω αU : Type*} [MeasurableSpace Ω] [Fintype αU] [MeasurableSpace αU]
    [Fintype X₁] [Fintype X₂] [Fintype Y₂]
    (U : Ω → αU) (x₁ : Ω → X₁) (x₂ : Ω → X₂) (y₂ : Ω → Y₂) (P : Measure Ω) :
    dmcR2Info U x₁ x₂ y₂ P = condMutualInfoRVReal x₂ y₂ (fun ω ↦ (U ω, x₁ ω)) P := rfl

theorem dmcR2Info_eq_sub {Ω αU : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [MeasurableSingletonClass αU]
    [Fintype X₁] [MeasurableSingletonClass X₁] [Fintype X₂] [MeasurableSingletonClass X₂]
    [Fintype Y₂] [MeasurableSingletonClass Y₂]
    {U : Ω → αU} {x₁ : Ω → X₁} {x₂ : Ω → X₂} {y₂ : Ω → Y₂} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hx₁ : AEMeasurable x₁ P)
    (hx₂ : AEMeasurable x₂ P) (hy₂ : AEMeasurable y₂ P) :
    dmcR2Info U x₁ x₂ y₂ P =
      condEntropyRVReal y₂ (fun ω ↦ (U ω, x₁ ω)) P -
        condEntropyRVReal y₂ (fun ω ↦ (x₂ ω, (U ω, x₁ ω))) P := by
  rw [dmcR2Info_def, condMutualInfoRVReal_comm hx₂ hy₂ (hU.prodMk hx₁),
    condMutualInfoRVReal_eq_cond_sub hy₂ hx₂ (hU.prodMk hx₁)]

/-- Auxiliary random-variable constraints of Theorem 1 (`ISIT_ver.tex:125-131`) for
$(U, V, X_1, X_2, Y_1, Y_2)$ under probability measure $P$ and discrete channel $W$. -/
def IsDMCOuterAuxiliary {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (P : Measure Ω)
    (U : Ω → αU) (V : Ω → αV) (x₁ : Ω → X₁) (x₂ : Ω → X₂) (y₁ : Ω → Y₁) (y₂ : Ω → Y₂) : Prop :=
  V ⟂ᵢ[P] x₂ ∧ (∃ f : αU × αV → X₁, ∀ ω, x₁ ω = f (U ω, V ω)) ∧
    IsDiscreteMarkovChain (fun ω ↦ (U ω, V ω)) (fun ω ↦ (x₁ ω, x₂ ω)) (fun ω ↦ (y₁ ω, y₂ ω)) P ∧
    IsDiscreteMarkovChain V U x₂ P ∧
    ∀ a₁ a₂ b₁ b₂, P.real {ω | x₁ ω = a₁ ∧ x₂ ω = a₂ ∧ y₁ ω = b₁ ∧ y₂ ω = b₂} =
      P.real {ω | x₁ ω = a₁ ∧ x₂ ω = a₂} * (W (a₁, a₂) (b₁, b₂)).toReal

theorem isDMCOuterAuxiliary_def {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (P : Measure Ω)
    (U : Ω → αU) (V : Ω → αV) (x₁ : Ω → X₁) (x₂ : Ω → X₂) (y₁ : Ω → Y₁) (y₂ : Ω → Y₂) :
    IsDMCOuterAuxiliary W P U V x₁ x₂ y₁ y₂ =
      (V ⟂ᵢ[P] x₂ ∧ (∃ f : αU × αV → X₁, ∀ ω, x₁ ω = f (U ω, V ω)) ∧
        IsDiscreteMarkovChain (fun ω ↦ (U ω, V ω)) (fun ω ↦ (x₁ ω, x₂ ω))
          (fun ω ↦ (y₁ ω, y₂ ω)) P ∧
        IsDiscreteMarkovChain V U x₂ P ∧
        ∀ a₁ a₂ b₁ b₂, P.real {ω | x₁ ω = a₁ ∧ x₂ ω = a₂ ∧ y₁ ω = b₁ ∧ y₂ ω = b₂} =
          P.real {ω | x₁ ω = a₁ ∧ x₂ ω = a₂} * (W (a₁, a₂) (b₁, b₂)).toReal) := rfl

@[simp, grind =]
theorem isDMCOuterAuxiliary_iff {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} {P : Measure Ω}
    {U : Ω → αU} {V : Ω → αV} {x₁ : Ω → X₁} {x₂ : Ω → X₂} {y₁ : Ω → Y₁} {y₂ : Ω → Y₂} :
    IsDMCOuterAuxiliary W P U V x₁ x₂ y₁ y₂ ↔
      V ⟂ᵢ[P] x₂ ∧ (∃ f : αU × αV → X₁, ∀ ω, x₁ ω = f (U ω, V ω)) ∧
        IsDiscreteMarkovChain (fun ω ↦ (U ω, V ω)) (fun ω ↦ (x₁ ω, x₂ ω))
          (fun ω ↦ (y₁ ω, y₂ ω)) P ∧
        IsDiscreteMarkovChain V U x₂ P ∧
        ∀ a₁ a₂ b₁ b₂, P.real {ω | x₁ ω = a₁ ∧ x₂ ω = a₂ ∧ y₁ ω = b₁ ∧ y₂ ω = b₂} =
          P.real {ω | x₁ ω = a₁ ∧ x₂ ω = a₂} * (W (a₁, a₂) (b₁, b₂)).toReal := Iff.rfl

/-- Single-letter rate inequalities Eqs. (4)-(6) (`ISIT_ver.tex:120-122`). -/
def dmcOuterBoundRateSlice {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (U : Ω → αU) (V : Ω → αV) (x₁ : Ω → X₁) (x₂ : Ω → X₂)
    (y₁ : Ω → Y₁) (y₂ : Ω → Y₂) (P : Measure Ω) : Set (ℝ × ℝ × ℝ) :=
  {R | R.1 ≤ dmcR0Info U V x₁ y₁ P ∧
    R.1 + R.2.1 ≤ dmcSumRateInfo U x₁ y₁ P ∧ R.2.2 ≤ dmcR2Info U x₁ x₂ y₂ P}

theorem dmcOuterBoundRateSlice_def {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (U : Ω → αU) (V : Ω → αV) (x₁ : Ω → X₁) (x₂ : Ω → X₂)
    (y₁ : Ω → Y₁) (y₂ : Ω → Y₂) (P : Measure Ω) :
    dmcOuterBoundRateSlice U V x₁ x₂ y₁ y₂ P =
      {R | R.1 ≤ dmcR0Info U V x₁ y₁ P ∧
        R.1 + R.2.1 ≤ dmcSumRateInfo U x₁ y₁ P ∧ R.2.2 ≤ dmcR2Info U x₁ x₂ y₂ P} := rfl

@[simp, grind =]
theorem mem_dmcOuterBoundRateSlice_iff {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {U : Ω → αU} {V : Ω → αV} {x₁ : Ω → X₁} {x₂ : Ω → X₂}
    {y₁ : Ω → Y₁} {y₂ : Ω → Y₂} {P : Measure Ω} {R : ℝ × ℝ × ℝ} :
    R ∈ dmcOuterBoundRateSlice U V x₁ x₂ y₁ y₂ P ↔
      R.1 ≤ dmcR0Info U V x₁ y₁ P ∧
        R.1 + R.2.1 ≤ dmcSumRateInfo U x₁ y₁ P ∧ R.2.2 ≤ dmcR2Info U x₁ x₂ y₂ P := Iff.rfl

/-- Single-letter rate region slice of Theorem 1 (Eqs. (4)-(7), `ISIT_ver.tex:120-124`). -/
def dmcOuterBoundSlice {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (U : Ω → αU) (V : Ω → αV) (x₁ : Ω → X₁) (x₂ : Ω → X₂)
    (y₁ : Ω → Y₁) (y₂ : Ω → Y₂) (P : Measure Ω) (μ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {R ∈ dmcOuterBoundRateSlice U V x₁ x₂ y₁ y₂ P | R.2.1 ≥ μ * R.1}

theorem dmcOuterBoundSlice_def {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (U : Ω → αU) (V : Ω → αV) (x₁ : Ω → X₁) (x₂ : Ω → X₂)
    (y₁ : Ω → Y₁) (y₂ : Ω → Y₂) (P : Measure Ω) (μ : ℝ) :
    dmcOuterBoundSlice U V x₁ x₂ y₁ y₂ P μ =
      {R ∈ dmcOuterBoundRateSlice U V x₁ x₂ y₁ y₂ P | R.2.1 ≥ μ * R.1} := rfl

@[simp, grind =]
theorem mem_dmcOuterBoundSlice_iff {Ω αU αV : Type*} [MeasurableSpace Ω]
    [Fintype αU] [MeasurableSpace αU] [Fintype αV] [MeasurableSpace αV]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {U : Ω → αU} {V : Ω → αV} {x₁ : Ω → X₁} {x₂ : Ω → X₂}
    {y₁ : Ω → Y₁} {y₂ : Ω → Y₂} {P : Measure Ω} {μ : ℝ} {R : ℝ × ℝ × ℝ} :
    R ∈ dmcOuterBoundSlice U V x₁ x₂ y₁ y₂ P μ ↔
      R ∈ dmcOuterBoundRateSlice U V x₁ x₂ y₁ y₂ P ∧ R.2.1 ≥ μ * R.1 := Iff.rfl

/-- Union of single-letter rate slices Eqs. (4)-(6) over all finite probability spaces and
auxiliary tuples satisfying `IsDMCOuterAuxiliary`. -/
def dmcOuterBoundBaseUnion [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) : Set (ℝ × ℝ × ℝ) :=
  {R | ∃ (Ω αU : Type u) (αV : Type)
    (_ : Fintype Ω) (_ : MeasurableSpace Ω) (_ : MeasurableSingletonClass Ω)
    (_ : Fintype αU) (_ : MeasurableSpace αU) (_ : MeasurableSingletonClass αU)
    (_ : Fintype αV) (_ : MeasurableSpace αV) (_ : MeasurableSingletonClass αV)
    (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (U : Ω → αU) (V : Ω → αV) (x₁ : Ω → X₁) (x₂ : Ω → X₂) (y₁ : Ω → Y₁) (y₂ : Ω → Y₂),
    IsDMCOuterAuxiliary W P U V x₁ x₂ y₁ y₂ ∧ R ∈ dmcOuterBoundRateSlice U V x₁ x₂ y₁ y₂ P}

theorem dmcOuterBoundBaseUnion_def [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) :
    dmcOuterBoundBaseUnion W =
      {R | ∃ (Ω αU : Type u) (αV : Type)
        (_ : Fintype Ω) (_ : MeasurableSpace Ω) (_ : MeasurableSingletonClass Ω)
        (_ : Fintype αU) (_ : MeasurableSpace αU) (_ : MeasurableSingletonClass αU)
        (_ : Fintype αV) (_ : MeasurableSpace αV) (_ : MeasurableSingletonClass αV)
        (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (U : Ω → αU) (V : Ω → αV) (x₁ : Ω → X₁) (x₂ : Ω → X₂) (y₁ : Ω → Y₁) (y₂ : Ω → Y₂),
        IsDMCOuterAuxiliary W P U V x₁ x₂ y₁ y₂ ∧ R ∈ dmcOuterBoundRateSlice U V x₁ x₂ y₁ y₂ P} :=
  rfl

/-- **Theorem 1 outer-bound rate region** (`\label{main}`, `ISIT_ver.tex:116-132`): the convex
closure of the single-letter rate region Eqs. (4)-(7) over all auxiliary distributions satisfying
Constraints 1–3. -/
def dmcOuterBoundRegion [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (μ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {R ∈ closure (convexHull ℝ (dmcOuterBoundBaseUnion W)) | R.2.1 ≥ μ * R.1}

theorem dmcOuterBoundRegion_def [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (μ : ℝ) :
    dmcOuterBoundRegion W μ =
      {R ∈ closure (convexHull ℝ (dmcOuterBoundBaseUnion W)) | R.2.1 ≥ μ * R.1} := rfl

theorem isClosed_dmcOuterBoundRegion [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (μ : ℝ) :
    IsClosed (dmcOuterBoundRegion W μ) :=
  isClosed_closure.inter (isClosed_le (by fun_prop : Continuous fun R : ℝ × ℝ × ℝ ↦ μ * R.1)
    (by fun_prop : Continuous fun R : ℝ × ℝ × ℝ ↦ R.2.1))

theorem dmcOuterBoundSlice_subset_dmcOuterBoundRegion {Ω αU : Type u} {αV : Type}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype αU] [MeasurableSpace αU] [MeasurableSingletonClass αU]
    [Fintype αV] [MeasurableSpace αV] [MeasurableSingletonClass αV]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {W : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → αU} {V : Ω → αV} {x₁ : Ω → X₁} {x₂ : Ω → X₂} {y₁ : Ω → Y₁} {y₂ : Ω → Y₂}
    (haux : IsDMCOuterAuxiliary W P U V x₁ x₂ y₁ y₂) (μ : ℝ) :
    dmcOuterBoundSlice U V x₁ x₂ y₁ y₂ P μ ⊆ dmcOuterBoundRegion W μ := fun R ⟨hR, hμ⟩ ↦ by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  exact ⟨subset_closure (subset_convexHull ℝ _ ⟨Ω, αU, αV, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, P, inferInstance, U, V, x₁, x₂, y₁, y₂, haux, hR⟩), hμ⟩

end Theorem1Defs

end Papers.arxiv_0812_4985

end
