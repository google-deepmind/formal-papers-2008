module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Yijia Fan, Ioannis Krikidis,
   John S. Thompson, H. Vincent Poor, "Superposition-Coded Concurrent Decode-and-Forward
   Relaying", arXiv:0804.4701 (v1), https://arxiv.org/abs/0804.4701v1. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0804_4701.ChannelModel

import Mathlib.Probability.Independence.Basic
import Papers.arxiv_0804_4701.GammaTails
import Papers.arxiv_0804_4701.MatrixBounds

/-!
# Main Outage and Diversity-Multiplexing Tradeoff Theorems

This module establishes the explicit block-matrix characterization and the finite-SNR and
asymptotic diversity-multiplexing tradeoff (DMT) theorems for the superposition-coded concurrent
decode-and-forward (DF) relaying protocol under standard Lean axioms.

## Main declarations

- `channelMatrix_twoSource_entry`: explicit `(2 * L + 2) * N × (2 * L)` block-entry
  characterization of the two-source channel matrix for `1 ≤ L`.
- `subsetOutageProb_le`, `macOutageProb_le_eventually`: finite-SNR and high-SNR polynomial upper
  bounds on MAC subset and overall outage probabilities via Cauchy–Binet block-triangular minor
  bounds and Gamma negative-moment Markov inequalities.
- `det_one_add_smul_subsetGramSum_singleton_zero_le`, `macOutageProb_ge_eventually`: singleton
  gram upper bound and high-SNR polynomial lower bound on MAC outage probability.
- `msource_superposition_dmt`, `msource_superposition_dmt_of_pos`,
  `msource_superposition_dmt_zero`: general `M`-source DMT
  `d(r) = 3 * N * (1 - ((M * L + 2) / L) * r)` for arbitrary admissible scaling rate functions,
  logarithmic rate functions `r * log ρ`, and constant positive rate functions at `r = 0`.
- `twosource_superposition_dmt`, `twosource_superposition_dmt_of_pos`,
  `twosource_superposition_dmt_zero`: two-source (`M = 2`) DMT specializations.
- `witness_superposition_dmt_secIV`: active non-vacuity benchmark jointly instantiating the
  two-source, three-source, and single-source DMT limits.

## Source correspondence

- `ISIT08_Final_Submission.tex` (`arXiv:0804.4701v1`):
  - Two-source equivalent MIMO channel matrix (Eq. (3)).
  - Theorem 1 (Eq. (4)): two-source DMT `d(r) = 3N(1 - ((2L + 2) / L) r)`.
  - Corollary 1 (Eq. (9)): `M`-source DMT `d(r) = 3N(1 - ((ML + 2) / L) r)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_0804_4701

/-! ### 1. Two-Source Equivalent Channel Matrix Characterization -/

/-- Explicit entrywise characterization of the `(2 * L + 2) * N × (2 * L)` two-source
superposition-coded concurrent DF equivalent channel matrix for all `1 ≤ L`, all time slots
`t : Fin (2 * L + 2)`, receive antennas `a : Fin N`, and codewords `k : Fin (2 * L)`. -/
theorem channelMatrix_twoSource_entry {L N : ℕ} (hL : 1 ≤ L) (ω : ChannelSpace 2 N)
    (t : Fin (2 * L + 2)) (a : Fin N) (k : Fin (2 * L)) :
    channelMatrix 2 L N ω (finProdFinEquiv (t, a)) k =
      if t.val = 0 then
        if k.val = 0 then ω (Sum.inl 0) a else 0
      else if t.val = 1 then
        if k.val = 0 then (1 / Real.sqrt 2 : ℂ) * ω (Sum.inr 0) a
        else if k.val = 1 then (1 / Real.sqrt 2 : ℂ) * ω (Sum.inl 1) a
        else 0
      else if t.val ≤ 2 * L - 1 then
        if k.val = t.val then
          (1 / Real.sqrt 2 : ℂ) * ω (Sum.inl ⟨t.val % 2, Nat.mod_lt _ two_pos⟩) a
        else if k.val + 1 = t.val ∨ k.val + 2 = t.val then
          (1 / 2 : ℂ) * ω (Sum.inr ⟨(t.val - 1) % 2, Nat.mod_lt _ two_pos⟩) a
        else 0
      else if t.val = 2 * L then
        if k.val + 1 = 2 * L ∨ k.val + 2 = 2 * L then
          (1 / Real.sqrt 2 : ℂ) * ω (Sum.inr 1) a
        else 0
      else
        if k.val + 1 = 2 * L then ω (Sum.inr 0) a else 0 := by
  rw [channelMatrix_finProdFinEquiv]
  by_cases ht0 : t.val = 0
  · rw [ite_eq_left ht0]
    rw [ht0, slotCoeff_two_mul_zero]
    split_ifs with hk0
    · have htk : t.val = k.val := by omega
      rw [slotNode_eq_source htk]
      have h0 : (⟨k.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 := Fin.ext (by simp [hk0])
      simp [h0]
    · simp
  · rw [ite_eq_right ht0]
    by_cases ht1 : t.val = 1
    · rw [ite_eq_left ht1]
      rw [ht1, slotCoeff_two_mul_one hL]
      by_cases hk0 : k.val = 0
      · have htk : t.val = k.val + 1 := by omega
        rw [ite_eq_left hk0, ite_eq_left (Or.inl hk0), slotNode_eq_relay_of_eq_add_one htk, ht1]
        have h0 : (⟨(1 - 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 := Fin.ext rfl
        simp [h0]
      · rw [ite_eq_right hk0]
        by_cases hk1 : k.val = 1
        · have htk : t.val = k.val := by omega
          rw [ite_eq_left hk1, ite_eq_left (Or.inr hk1), slotNode_eq_source htk]
          have h1 : (⟨k.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
            Fin.ext (by dsimp; omega)
          simp [h1]
        · have hnot : ¬ (k.val = 0 ∨ k.val = 1) := by omega
          rw [ite_eq_right hk1, ite_eq_right hnot]
          simp
    · rw [ite_eq_right ht1]
      by_cases htmid : t.val ≤ 2 * L - 1
      · rw [ite_eq_left htmid]
        have h2t : 2 ≤ t.val := by omega
        rw [slotCoeff_two_mul_mid h2t htmid]
        by_cases hkt : k.val = t.val
        · rw [ite_eq_left hkt, slotNode_eq_source hkt.symm]
          simp [hkt]
        · rw [ite_eq_right hkt]
          by_cases hrel : k.val + 1 = t.val ∨ k.val + 2 = t.val
          · rw [ite_eq_left hrel]
            rcases hrel with h1 | h2
            · rw [slotNode_eq_relay_of_eq_add_one h1.symm]
              simp [hkt, h1]
            · rw [slotNode_eq_relay_of_eq_add_two h2.symm]
              simp [hkt, h2]
          · rw [ite_eq_right hrel]
            simp [hkt, hrel]
      · rw [ite_eq_right htmid]
        by_cases htpen : t.val = 2 * L
        · rw [ite_eq_left htpen]
          rw [htpen, slotCoeff_two_mul_penult hL]
          by_cases hrel : k.val + 1 = 2 * L ∨ k.val + 2 = 2 * L
          · rw [ite_eq_left hrel]
            rcases hrel with h1 | h2
            · rw [slotNode_eq_relay_of_eq_add_one (htpen.trans h1.symm), htpen]
              have h1' : (⟨(2 * L - 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
                Fin.ext (by dsimp; omega)
              simp [h1, h1']
            · rw [slotNode_eq_relay_of_eq_add_two (htpen.trans h2.symm), htpen]
              have h1' : (⟨(2 * L - 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
                Fin.ext (by dsimp; omega)
              simp [h2, h1']
          · rw [ite_eq_right hrel]
            simp [hrel]
        · rw [ite_eq_right htpen]
          have htlast : t.val = 2 * L + 1 := by omega
          rw [htlast, slotCoeff_two_mul_last hL]
          by_cases hk : k.val + 1 = 2 * L
          · rw [ite_eq_left hk, slotNode_eq_relay_of_eq_add_two (by omega), htlast]
            have h0' : (⟨(2 * L + 1 - 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 :=
              Fin.ext (by dsimp; omega)
            rw [h0']
            simp [hk]
          · rw [ite_eq_right hk]
            simp [hk]

/-! ### 2. Finite-SNR Subset Outage Upper Bound -/

private lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow ha0 (Finset.prod_nonneg hs0), ih hs0]

private def subsetModWeight {M L : ℕ} (S : Finset (Fin (M * L))) (i : Fin M) : ℕ :=
  (Finset.univ.filter fun j : Fin S.card ↦ (S.orderEmbOfFin rfl j).val % M = i.val).card

private lemma sum_subsetModWeight {M L : ℕ} (hM : 0 < M) (S : Finset (Fin (M * L))) :
    ∑ i : Fin M, subsetModWeight S i = S.card := by
  let ks := S.orderEmbOfFin rfl
  let g : Fin S.card → Fin M := fun j ↦ ⟨(ks j).val % M, Nat.mod_lt _ hM⟩
  have hpart : S.card = ∑ i : Fin M, (Finset.univ.filter (fun j : Fin S.card ↦ g j = i)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [subsetModWeight]
  rfl

private lemma subsetModWeight_le_card {M L : ℕ} (S : Finset (Fin (M * L))) (i : Fin M) :
    subsetModWeight S i ≤ S.card := by
  rw [subsetModWeight]
  simpa [Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin S.card))
      (fun j ↦ (S.orderEmbOfFin rfl j).val % M = i.val)

private lemma gram_ord_eq_submatrix {M L N : ℕ} (S : Finset (Fin (M * L)))
    (ω : ChannelSpace M N) :
    let ks := S.orderEmbOfFin rfl
    let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
    let H_ord : Matrix (Fin ((M * L + 2) * N)) (Fin S.card) ℂ :=
      (channelMatrix M L N ω).submatrix id ks
    H_ordᴴ * H_ord =
      ((channelSubmatrix M L N S ω)ᴴ * channelSubmatrix M L N S ω).submatrix e e := by
  intro ks e H_ord
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
    channelSubmatrix_apply, H_ord]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ks j₁ = (e j₁).val := (Finset.coe_orderIsoOfFin_apply S rfl j₁).symm
  have h2 : ks j₂ = (e j₂).val := (Finset.coe_orderIsoOfFin_apply S rfl j₂).symm
  rw [h1, h2]

private lemma det_one_add_smul_subsetGramSum_eq_ord {M L N : ℕ} (S : Finset (Fin (M * L)))
    (ρ : ℝ) (ω : ChannelSpace M N) :
    let ks := S.orderEmbOfFin rfl
    let H_ord : Matrix (Fin ((M * L + 2) * N)) (Fin S.card) ℂ :=
      (channelMatrix M L N ω).submatrix id ks
    (1 + (ρ : ℂ) • subsetGramSum M L N S ω).det = (1 + (ρ : ℂ) • (H_ordᴴ * H_ord)).det := by
  intro ks H_ord
  let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  have hgram :
      1 + (ρ : ℂ) • (H_ordᴴ * H_ord) =
        (1 + (ρ : ℂ) • ((channelSubmatrix M L N S ω)ᴴ * channelSubmatrix M L N S ω)).submatrix
          e e := by
    rw [gram_ord_eq_submatrix S ω]
    ext j₁ j₂
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      smul_eq_mul, e.apply_eq_iff_eq]
    rfl
  rw [det_one_add_smul_subsetGramSum_eq, hgram, Matrix.det_submatrix_equiv_self e]

private lemma source_diag_bound_ord {M L N : ℕ} (hM : 0 < M) (hML : 1 ≤ M * L)
    (S : Finset (Fin (M * L))) (ω : ChannelSpace M N) :
    let ks := S.orderEmbOfFin rfl
    let H_ord : Matrix (Fin ((M * L + 2) * N)) (Fin S.card) ℂ :=
      (channelMatrix M L N ω).submatrix id ks
    (1 / 4 : ℝ) ^ S.card * ∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ (subsetModWeight S i) ≤
      ((H_ordᴴ * H_ord).det).re := by
  intro ks H_ord
  have htri :
      ∀ p q : Fin S.card, p < q → ∀ a : Fin N,
        H_ord (finProdFinEquiv (rowBlock0 ks p, a)) q = 0 := by
    intro p q hpq a
    simp only [H_ord, Matrix.submatrix_apply, id_eq]
    refine channelMatrix_apply_eq_zero_of_not_mem ω ?_
    simp only [Equiv.symm_apply_apply]
    have hlt := rowBlock0_strict_lower ks p q hpq
    omega
  have hcb := prod_blockNormSq_le_det_gram_re_of_lowerTriangular H_ord (rowBlock0 ks) htri
  have hblock :
      ∀ j : Fin S.card,
        (1 / 4 : ℝ) * nodeNormSq (Sum.inl ⟨(ks j).val % M, Nat.mod_lt _ hM⟩) ω ≤
          ∑ a : Fin N, ‖H_ord (finProdFinEquiv (rowBlock0 ks j, a)) j‖ ^ 2 := by
    intro j
    have hslot : slotNode M L (rowBlock0 ks j) (ks j) =
        Sum.inl ⟨(ks j).val % M, Nat.mod_lt _ hM⟩ :=
      slotNode_eq_source (rowBlock0_val ks j)
    have hc : (1 / 2 : ℝ) ≤ slotCoeff (M * L) (rowBlock0 ks j).val (ks j).val := by
      rw [rowBlock0_val]
      exact half_le_slotCoeff_of_mem hML (ks j).isLt (Or.inl rfl)
    have hsum_eq :
        ∑ a : Fin N, ‖H_ord (finProdFinEquiv (rowBlock0 ks j, a)) j‖ ^ 2 =
          (slotCoeff (M * L) (rowBlock0 ks j).val (ks j).val) ^ 2 *
            nodeNormSq (Sum.inl ⟨(ks j).val % M, Nat.mod_lt _ hM⟩) ω := by
      rw [nodeNormSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [H_ord, Matrix.submatrix_apply, id_eq, channelMatrix_finProdFinEquiv, hslot]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    have hsq : (1 / 4 : ℝ) ≤ (slotCoeff (M * L) (rowBlock0 ks j).val (ks j).val) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hsq (nodeNormSq_nonneg _ _)
  let g : Fin S.card → Fin M := fun j ↦ ⟨(ks j).val % M, Nat.mod_lt _ hM⟩
  have hprod_ge :
      (1 / 4 : ℝ) ^ S.card * ∏ j : Fin S.card, nodeNormSq (Sum.inl (g j)) ω ≤
        ∏ j : Fin S.card, ∑ a : Fin N, ‖H_ord (finProdFinEquiv (rowBlock0 ks j, a)) j‖ ^ 2 := by
    calc (1 / 4 : ℝ) ^ S.card * ∏ j : Fin S.card, nodeNormSq (Sum.inl (g j)) ω
        = (∏ _j : Fin S.card, (1 / 4 : ℝ)) *
            ∏ j : Fin S.card, nodeNormSq (Sum.inl (g j)) ω := by simp
      _ = ∏ j : Fin S.card, ((1 / 4 : ℝ) * nodeNormSq (Sum.inl (g j)) ω) := by
          rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ j : Fin S.card, ∑ a : Fin N, ‖H_ord (finProdFinEquiv (rowBlock0 ks j, a)) j‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (by norm_num) (nodeNormSq_nonneg _ _))
            (fun j _ ↦ hblock j)
  have hfib :
      ∏ j : Fin S.card, nodeNormSq (Sum.inl (g j)) ω =
        ∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ (subsetModWeight S i) := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin M)))
      (g := g) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcon :
        ∏ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ g j = i), nodeNormSq (Sum.inl (g j)) ω =
          ∏ _j ∈ Finset.univ.filter (fun j : Fin S.card ↦ g j = i),
            nodeNormSq (Sum.inl i) ω := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    have hfilt :
        (Finset.univ.filter (fun j : Fin S.card ↦ g j = i)).card = subsetModWeight S i := by
      rw [subsetModWeight]
      congr 1
    rw [hcon, Finset.prod_const, hfilt]
  exact hfib ▸ hprod_ge.trans hcb

private lemma relay_parity_bound_ord {M L N : ℕ} (hML : 1 ≤ M * L)
    (S : Finset (Fin (M * L))) (want : Fin 2) (ω : ChannelSpace M N) :
    let ks := S.orderEmbOfFin rfl
    let H_ord : Matrix (Fin ((M * L + 2) * N)) (Fin S.card) ℂ :=
      (channelMatrix M L N ω).submatrix id ks
    let cnt := (Finset.univ.filter
      (fun j : Fin S.card ↦ ((rowBlockParity want ks j).val - 1) % 2 = want.val)).card
    (1 / 4 : ℝ) ^ S.card *
        ((nodeNormSq (Sum.inr want) ω) ^ cnt *
          (nodeNormSq (Sum.inr (1 - want)) ω) ^ (S.card - cnt)) ≤
      ((H_ordᴴ * H_ord).det).re := by
  intro ks H_ord cnt
  have htri :
      ∀ p q : Fin S.card, q < p → ∀ a : Fin N,
        H_ord (finProdFinEquiv (rowBlockParityEmb want ks p, a)) q = 0 := by
    intro p q hqp a
    simp only [H_ord, Matrix.submatrix_apply, id_eq]
    refine channelMatrix_apply_eq_zero_of_not_mem ω ?_
    simp only [Equiv.symm_apply_apply, rowBlockParityEmb_apply]
    have hlt := add_two_lt_rowBlockParity_of_lt want ks p q hqp
    omega
  have hcb :=
    prod_blockNormSq_le_det_gram_re_of_upperTriangular H_ord (rowBlockParityEmb want ks) htri
  let idx : Fin S.card → Fin 2 := fun j ↦
    ⟨((rowBlockParity want ks j).val - 1) % 2, Nat.mod_lt _ two_pos⟩
  have hblock :
      ∀ j : Fin S.card,
        (1 / 4 : ℝ) * nodeNormSq (Sum.inr (idx j)) ω ≤
          ∑ a : Fin N, ‖H_ord (finProdFinEquiv (rowBlockParityEmb want ks j, a)) j‖ ^ 2 := by
    intro j
    have hmem := rowBlockParity_mem want ks j
    have hslot : slotNode M L (rowBlockParity want ks j) (ks j) = Sum.inr (idx j) := by
      rcases hmem with h1 | h2
      · exact slotNode_eq_relay_of_eq_add_one h1
      · exact slotNode_eq_relay_of_eq_add_two h2
    have hc : (1 / 2 : ℝ) ≤ slotCoeff (M * L) (rowBlockParity want ks j).val (ks j).val := by
      rcases hmem with h1 | h2
      · exact half_le_slotCoeff_of_mem hML (ks j).isLt (Or.inr (Or.inl h1))
      · exact half_le_slotCoeff_of_mem hML (ks j).isLt (Or.inr (Or.inr h2))
    have hsum_eq :
        ∑ a : Fin N, ‖H_ord (finProdFinEquiv (rowBlockParityEmb want ks j, a)) j‖ ^ 2 =
          (slotCoeff (M * L) (rowBlockParity want ks j).val (ks j).val) ^ 2 *
            nodeNormSq (Sum.inr (idx j)) ω := by
      rw [nodeNormSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [H_ord, Matrix.submatrix_apply, id_eq, channelMatrix_finProdFinEquiv,
        rowBlockParityEmb_apply, hslot]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    have hsq : (1 / 4 : ℝ) ≤
        (slotCoeff (M * L) (rowBlockParity want ks j).val (ks j).val) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hsq (nodeNormSq_nonneg _ _)
  have hprod_ge :
      (1 / 4 : ℝ) ^ S.card * ∏ j : Fin S.card, nodeNormSq (Sum.inr (idx j)) ω ≤
        ∏ j : Fin S.card,
          ∑ a : Fin N, ‖H_ord (finProdFinEquiv (rowBlockParityEmb want ks j, a)) j‖ ^ 2 := by
    calc (1 / 4 : ℝ) ^ S.card * ∏ j : Fin S.card, nodeNormSq (Sum.inr (idx j)) ω
        = (∏ _j : Fin S.card, (1 / 4 : ℝ)) *
            ∏ j : Fin S.card, nodeNormSq (Sum.inr (idx j)) ω := by simp
      _ = ∏ j : Fin S.card, ((1 / 4 : ℝ) * nodeNormSq (Sum.inr (idx j)) ω) := by
          rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ j : Fin S.card,
          ∑ a : Fin N, ‖H_ord (finProdFinEquiv (rowBlockParityEmb want ks j, a)) j‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (by norm_num) (nodeNormSq_nonneg _ _))
            (fun j _ ↦ hblock j)
  have hfib :
      ∏ j : Fin S.card, nodeNormSq (Sum.inr (idx j)) ω =
        (nodeNormSq (Sum.inr want) ω) ^ cnt *
          (nodeNormSq (Sum.inr (1 - want)) ω) ^ (S.card - cnt) := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 2)))
      (g := idx) (fun _ _ ↦ Finset.mem_univ _)]
    have hval : ∀ b : Fin 2,
        ∏ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ idx j = b),
            nodeNormSq (Sum.inr (idx j)) ω =
          (nodeNormSq (Sum.inr b) ω) ^
            (Finset.univ.filter (fun j : Fin S.card ↦ idx j = b)).card := fun b ↦ by
      have hcon :
          ∏ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ idx j = b),
              nodeNormSq (Sum.inr (idx j)) ω =
            ∏ _j ∈ Finset.univ.filter (fun j : Fin S.card ↦ idx j = b),
              nodeNormSq (Sum.inr b) ω := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [hcon, Finset.prod_const]
    simp_rw [hval]
    have hsum_card :
        S.card = ∑ b : Fin 2, (Finset.univ.filter (fun j : Fin S.card ↦ idx j = b)).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (f := idx) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have hne : want ≠ 1 - want := by
      fin_cases want <;> decide
    have huniv2 : (Finset.univ : Finset (Fin 2)) = {want, 1 - want} := by
      ext b
      fin_cases want <;> fin_cases b <;> simp
    rw [huniv2, Finset.sum_pair hne] at hsum_card
    rw [huniv2, Finset.prod_pair hne]
    have hcnt_eq : (Finset.univ.filter (fun j : Fin S.card ↦ idx j = want)).card = cnt := by
      congr 1
    have hrem_eq :
        (Finset.univ.filter (fun j : Fin S.card ↦ idx j = 1 - want)).card = S.card - cnt := by
      omega
    rw [hcnt_eq, hrem_eq]
  exact hfib ▸ hprod_ge.trans hcb

private lemma relay_diag_bound_ord {M L N : ℕ} (hML : 1 ≤ M * L)
    (S : Finset (Fin (M * L))) (ω : ChannelSpace M N) :
    let ks := S.orderEmbOfFin rfl
    let H_ord : Matrix (Fin ((M * L + 2) * N)) (Fin S.card) ℂ :=
      (channelMatrix M L N ω).submatrix id ks
    (1 / 4 : ℝ) ^ S.card *
        (nodeNormSq (Sum.inr 0) ω * nodeNormSq (Sum.inr 1) ω) ^ ((S.card : ℝ) / 2) ≤
      ((H_ordᴴ * H_ord).det).re := by
  intro ks H_ord
  let x₀ := nodeNormSq (Sum.inr 0) ω
  let x₁ := nodeNormSq (Sum.inr 1) ω
  let c₀ := (Finset.univ.filter
    (fun j : Fin S.card ↦ ((rowBlockParity 0 ks j).val - 1) % 2 = (0 : Fin 2).val)).card
  let d₁ := (Finset.univ.filter
    (fun j : Fin S.card ↦ ((rowBlockParity 1 ks j).val - 1) % 2 = (1 : Fin 2).val)).card
  let D := ((H_ordᴴ * H_ord).det).re
  have hD_nn : 0 ≤ D := det_conjTranspose_mul_self_nonneg_re H_ord
  have hx₀ : 0 ≤ x₀ := nodeNormSq_nonneg _ _
  have hx₁ : 0 ≤ x₁ := nodeNormSq_nonneg _ _
  have hb0 : (1 / 4 : ℝ) ^ S.card * (x₀ ^ c₀ * x₁ ^ (S.card - c₀)) ≤ D := by
    simpa [ks, H_ord, x₀, x₁, c₀, D] using relay_parity_bound_ord hML S 0 ω
  have hb1 : (1 / 4 : ℝ) ^ S.card * (x₀ ^ (S.card - d₁) * x₁ ^ d₁) ≤ D := by
    have hraw := relay_parity_bound_ord hML S 1 ω
    have hsub : (1 - 1 : Fin 2) = 0 := rfl
    rw [hsub] at hraw
    simpa [ks, H_ord, x₀, x₁, d₁, D, mul_comm] using hraw
  have hc0_ge : S.card ≤ 2 * c₀ := card_filter_rowBlockParity_ge 0 ks
  have hd1_ge : S.card ≤ 2 * d₁ := card_filter_rowBlockParity_ge 1 ks
  have hc0_le : c₀ ≤ S.card := by
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin S.card)) _
  have hd1_le : d₁ ≤ S.card := by
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin S.card)) _
  have hmax_pow := pow_mul_pow_le_max_sq hc0_ge hc0_le hd1_ge hd1_le hx₀ hx₁
  have hb0_sq : ((1 / 4 : ℝ) ^ S.card) ^ 2 * (x₀ ^ c₀ * x₁ ^ (S.card - c₀)) ^ 2 ≤ D ^ 2 := by
    have hlhs : 0 ≤ (1 / 4 : ℝ) ^ S.card * (x₀ ^ c₀ * x₁ ^ (S.card - c₀)) := by positivity
    nlinarith [mul_pow ((1 / 4 : ℝ) ^ S.card) (x₀ ^ c₀ * x₁ ^ (S.card - c₀)) 2]
  have hb1_sq : ((1 / 4 : ℝ) ^ S.card) ^ 2 * (x₀ ^ (S.card - d₁) * x₁ ^ d₁) ^ 2 ≤ D ^ 2 := by
    have hlhs : 0 ≤ (1 / 4 : ℝ) ^ S.card * (x₀ ^ (S.card - d₁) * x₁ ^ d₁) := by positivity
    nlinarith [mul_pow ((1 / 4 : ℝ) ^ S.card) (x₀ ^ (S.card - d₁) * x₁ ^ d₁) 2]
  have hmax_le :
      ((1 / 4 : ℝ) ^ S.card) ^ 2 *
          max ((x₀ ^ c₀ * x₁ ^ (S.card - c₀)) ^ 2) ((x₀ ^ (S.card - d₁) * x₁ ^ d₁) ^ 2) ≤
        D ^ 2 := by
    rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
    exact max_le hb0_sq hb1_sq
  have hpow_sq : ((x₀ * x₁) ^ ((S.card : ℝ) / 2)) ^ 2 = (x₀ * x₁) ^ S.card := by
    rw [← Real.rpow_natCast ((x₀ * x₁) ^ ((S.card : ℝ) / 2)) 2,
      ← Real.rpow_mul (mul_nonneg hx₀ hx₁), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast]
  have hsq_le : ((1 / 4 : ℝ) ^ S.card * (x₀ * x₁) ^ ((S.card : ℝ) / 2)) ^ 2 ≤ D ^ 2 := by
    calc ((1 / 4 : ℝ) ^ S.card * (x₀ * x₁) ^ ((S.card : ℝ) / 2)) ^ 2
        = ((1 / 4 : ℝ) ^ S.card) ^ 2 * ((x₀ * x₁) ^ ((S.card : ℝ) / 2)) ^ 2 := by ring
      _ = ((1 / 4 : ℝ) ^ S.card) ^ 2 * (x₀ * x₁) ^ S.card := by rw [hpow_sq]
      _ ≤ ((1 / 4 : ℝ) ^ S.card) ^ 2 *
            max ((x₀ ^ c₀ * x₁ ^ (S.card - c₀)) ^ 2) ((x₀ ^ (S.card - d₁) * x₁ ^ d₁) ^ 2) :=
          mul_le_mul_of_nonneg_left hmax_pow (sq_nonneg _)
      _ ≤ D ^ 2 := hmax_le
  exact le_of_sq_le_sq hsq_le hD_nn

/-- Finite-SNR polynomial upper bound on the outage probability of any nonempty codeword subset
`S : Finset (Fin (M * L))` for any negative-moment exponent `0 < s < N`. -/
theorem subsetOutageProb_le {M L N : ℕ} (hM : 0 < M) (hL : 0 < L) (hN : 0 < N)
    {S : Finset (Fin (M * L))} (hS : S.Nonempty) {s : ℝ} (hs0 : 0 < s) (hsN : s < N) :
    ∃ C > 0, ∀ ρ R : ℝ, 0 < ρ →
      (rayleighChannelMeasure M N).real (subsetOutageEvent M L N S ρ R) ≤
        C * (Real.exp (((M * L + 2 : ℝ) / L) * R) / ρ) ^ (3 * s) := by
  let q : Fin M ⊕ Fin 2 → ℝ := fun u ↦ match u with
    | Sum.inl i => s * (subsetModWeight S i : ℝ) / (S.card : ℝ)
    | Sum.inr _ => s
  have hm_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hq : ∀ u : Fin M ⊕ Fin 2, 0 ≤ q u ∧ q u < N := by
    intro u
    rcases u with i | j
    · have hw_le : (subsetModWeight S i : ℝ) ≤ (S.card : ℝ) :=
        Nat.cast_le.mpr (subsetModWeight_le_card S i)
      refine ⟨by positivity, ?_⟩
      have hle_s : s * (subsetModWeight S i : ℝ) / (S.card : ℝ) ≤ s := by
        rw [div_le_iff₀ hm_pos]
        exact mul_le_mul_of_nonneg_left hw_le hs0.le
      exact hle_s.trans_lt hsN
    · exact ⟨hs0.le, hsN⟩
  have hG_pos : ∀ u : Fin M ⊕ Fin 2, 0 < Real.Gamma ((N : ℝ) - q u) / Real.Gamma (N : ℝ) :=
    fun u ↦ div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr (hq u).2))
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hN))
  let C : ℝ :=
    (∏ u : Fin M ⊕ Fin 2, Real.Gamma ((N : ℝ) - q u) / Real.Gamma (N : ℝ)) /
      (1 / 4 : ℝ) ^ (3 * s)
  have hC_pos : 0 < C :=
    div_pos (Finset.prod_pos fun u _ ↦ hG_pos u) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C, hC_pos, fun ρ R hρ ↦ ?_⟩
  let t : ℝ :=
    (1 / 4 : ℝ) ^ (3 * s) * (ρ / Real.exp (((M * L + 2 : ℝ) / L) * R)) ^ (3 * s)
  have ht_pos : 0 < t :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (div_pos hρ (Real.exp_pos _)) _)
  have hind : iIndepFun (fun u (ω : ChannelSpace M N) ↦ nodeNormSq u ω)
      (rayleighChannelMeasure M N) := by
    have heq : (fun u (ω : ChannelSpace M N) ↦ nodeNormSq u ω) =
        fun u ω ↦ (fun z : Fin N → ℂ ↦ ∑ a : Fin N, ‖z a‖ ^ 2) (ω u) := by
      funext u ω
      exact nodeNormSq_def u ω
    rw [heq]
    exact (iIndepFun_channelEval M N).comp (fun _ z ↦ ∑ a : Fin N, ‖z a‖ ^ 2)
      (fun _ ↦ by fun_prop)
  have hlaw : ∀ u : Fin M ⊕ Fin 2,
      HasLaw (nodeNormSq u) (gammaMeasure (N : ℝ) 1) (rayleighChannelMeasure M N) :=
    fun u ↦ hasLaw_nodeNormSq hN u
  have hmeas : ∀ u : Fin M ⊕ Fin 2,
      Measurable (nodeNormSq u : ChannelSpace M N → ℝ) := measurable_nodeNormSq
  have hML : 1 ≤ M * L := Nat.mul_pos hM hL
  have hbound :
      ∀ᵐ ω ∂rayleighChannelMeasure M N,
        ω ∈ subsetOutageEvent M L N S ρ R →
          (∀ u, 0 < nodeNormSq u ω) →
            t ≤ ∏ u : Fin M ⊕ Fin 2, (nodeNormSq u ω) ^ (-q u) := by
    refine Filter.Eventually.of_forall fun ω hE hpos ↦ ?_
    let ks := S.orderEmbOfFin rfl
    let H_ord : Matrix (Fin ((M * L + 2) * N)) (Fin S.card) ℂ :=
      (channelMatrix M L N ω).submatrix id ks
    have hdet_eq :
        (1 + (ρ : ℂ) • subsetGramSum M L N S ω).det =
          (1 + (ρ : ℂ) • (H_ordᴴ * H_ord)).det :=
      det_one_add_smul_subsetGramSum_eq_ord S ρ ω
    have hdet_ge1 : 1 ≤ ((1 + (ρ : ℂ) • (H_ordᴴ * H_ord)).det).re :=
      one_le_det_one_add_smul_conjTranspose_mul_self_re H_ord hρ.le
    have hlog_lt :
        Real.log ((1 + (ρ : ℂ) • (H_ordᴴ * H_ord)).det).re <
          (S.card : ℝ) * (((M * L + 2 : ℝ) / L) * R) := by
      rw [← hdet_eq]
      rw [subsetOutageEvent_def] at hE
      exact hE
    have hexp_lt :
        ((1 + (ρ : ℂ) • (H_ordᴴ * H_ord)).det).re <
          (Real.exp (((M * L + 2 : ℝ) / L) * R)) ^ S.card := by
      have h1 := (Real.log_lt_iff_lt_exp (by linarith)).mp hlog_lt
      rwa [Real.exp_nat_mul] at h1
    have hgram_lt :
        ((H_ordᴴ * H_ord).det).re < (Real.exp (((M * L + 2 : ℝ) / L) * R) / ρ) ^ S.card := by
      have hmul := pow_card_mul_det_gram_le_det_one_add_re H_ord hρ.le
      rw [Fintype.card_fin] at hmul
      have hρpow : 0 < ρ ^ S.card := pow_pos hρ _
      rw [div_pow]
      exact (lt_div_iff₀' hρpow).mpr (hmul.trans_lt hexp_lt)
    let Tval : ℝ := Real.exp (((M * L + 2 : ℝ) / L) * R) / ρ
    have hT_pos : 0 < Tval := div_pos (Real.exp_pos _) hρ
    have hsrc_le :
        (1 / 4 : ℝ) ^ S.card * ∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ (subsetModWeight S i) ≤
          Tval ^ S.card :=
      (source_diag_bound_ord hM hML S ω).trans hgram_lt.le
    have hrel_le :
        (1 / 4 : ℝ) ^ S.card *
            (nodeNormSq (Sum.inr 0) ω * nodeNormSq (Sum.inr 1) ω) ^ ((S.card : ℝ) / 2) ≤
          Tval ^ S.card :=
      (relay_diag_bound_ord hML S ω).trans hgram_lt.le
    have hsrc_nn :
        0 ≤ (1 / 4 : ℝ) ^ S.card *
          ∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ (subsetModWeight S i) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hpos _).le _)
    have hsrc_pow :
        (1 / 4 : ℝ) ^ s * ∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ q (Sum.inl i) ≤ Tval ^ s := by
      have hpow := Real.rpow_le_rpow hsrc_nn hsrc_le (div_pos hs0 hm_pos).le
      have hrhs : (Tval ^ S.card) ^ (s / (S.card : ℝ)) = Tval ^ s := by
        rw [← Real.rpow_natCast Tval S.card, ← Real.rpow_mul hT_pos.le,
          mul_div_cancel₀ _ hm_pos.ne']
      have hlhs1 : ((1 / 4 : ℝ) ^ S.card) ^ (s / (S.card : ℝ)) = (1 / 4 : ℝ) ^ s := by
        rw [← Real.rpow_natCast (1 / 4 : ℝ) S.card, ← Real.rpow_mul (by norm_num),
          mul_div_cancel₀ _ hm_pos.ne']
      have hlhs2 :
          (∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ (subsetModWeight S i)) ^ (s / (S.card : ℝ)) =
            ∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ q (Sum.inl i) := by
        rw [real_prod_rpow _ _ (fun i _ ↦ pow_nonneg (hpos _).le _)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_natCast (nodeNormSq (Sum.inl i) ω) (subsetModWeight S i),
          ← Real.rpow_mul (hpos _).le]
        congr 1
        simp only [q]
        ring
      rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hpos _).le _),
        hlhs1, hlhs2, hrhs] at hpow
      exact hpow
    have hrel_nn :
        0 ≤ (1 / 4 : ℝ) ^ S.card *
          (nodeNormSq (Sum.inr 0) ω * nodeNormSq (Sum.inr 1) ω) ^ ((S.card : ℝ) / 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (hpos _).le (hpos _).le) _)
    have hrel_pow :
        (1 / 4 : ℝ) ^ (2 * s) *
            ((nodeNormSq (Sum.inr 0) ω) ^ q (Sum.inr 0) *
              (nodeNormSq (Sum.inr 1) ω) ^ q (Sum.inr 1)) ≤
          Tval ^ (2 * s) := by
      have hpow := Real.rpow_le_rpow hrel_nn hrel_le (div_pos (mul_pos two_pos hs0) hm_pos).le
      have hrhs : (Tval ^ S.card) ^ (2 * s / (S.card : ℝ)) = Tval ^ (2 * s) := by
        rw [← Real.rpow_natCast Tval S.card, ← Real.rpow_mul hT_pos.le,
          mul_div_cancel₀ _ hm_pos.ne']
      have hlhs1 : ((1 / 4 : ℝ) ^ S.card) ^ (2 * s / (S.card : ℝ)) = (1 / 4 : ℝ) ^ (2 * s) := by
        rw [← Real.rpow_natCast (1 / 4 : ℝ) S.card, ← Real.rpow_mul (by norm_num),
          mul_div_cancel₀ _ hm_pos.ne']
      have hlhs2 :
          ((nodeNormSq (Sum.inr 0) ω * nodeNormSq (Sum.inr 1) ω) ^ ((S.card : ℝ) / 2)) ^
              (2 * s / (S.card : ℝ)) =
            (nodeNormSq (Sum.inr 0) ω) ^ q (Sum.inr 0) *
              (nodeNormSq (Sum.inr 1) ω) ^ q (Sum.inr 1) := by
        rw [← Real.rpow_mul (mul_nonneg (hpos _).le (hpos _).le)]
        have hexp : ((S.card : ℝ) / 2) * (2 * s / (S.card : ℝ)) = s := by
          field_simp [hm_pos.ne']
        rw [hexp, Real.mul_rpow (hpos _).le (hpos _).le]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (mul_nonneg (hpos _).le (hpos _).le) _),
        hlhs1, hlhs2, hrhs] at hpow
      exact hpow
    have hcomb :
        (1 / 4 : ℝ) ^ (3 * s) * ∏ u : Fin M ⊕ Fin 2, (nodeNormSq u ω) ^ (q u) ≤ Tval ^ (3 * s) := by
      have hsrc_pow_nn :
          0 ≤ (1 / 4 : ℝ) ^ s * ∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ q (Sum.inl i) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hpos _).le _)
      have hrel_pow_nn :
          0 ≤ (1 / 4 : ℝ) ^ (2 * s) *
            ((nodeNormSq (Sum.inr 0) ω) ^ q (Sum.inr 0) *
              (nodeNormSq (Sum.inr 1) ω) ^ q (Sum.inr 1)) :=
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (hpos _).le _)
          (Real.rpow_nonneg (hpos _).le _))
      have hmul := mul_le_mul hsrc_pow hrel_pow hrel_pow_nn (by positivity)
      have hfour : (1 / 4 : ℝ) ^ s * (1 / 4 : ℝ) ^ (2 * s) = (1 / 4 : ℝ) ^ (3 * s) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring
      have hT : Tval ^ s * Tval ^ (2 * s) = Tval ^ (3 * s) := by
        rw [← Real.rpow_add hT_pos]
        congr 1
        ring
      have hsum_prod :
          (∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ q (Sum.inl i)) *
              ((nodeNormSq (Sum.inr 0) ω) ^ q (Sum.inr 0) *
                (nodeNormSq (Sum.inr 1) ω) ^ q (Sum.inr 1)) =
            ∏ u : Fin M ⊕ Fin 2, (nodeNormSq u ω) ^ q u := by
        rw [Fintype.prod_sum_type, Fin.prod_univ_two]
      calc (1 / 4 : ℝ) ^ (3 * s) * ∏ u : Fin M ⊕ Fin 2, (nodeNormSq u ω) ^ (q u)
          = ((1 / 4 : ℝ) ^ s * (1 / 4 : ℝ) ^ (2 * s)) *
              ((∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ q (Sum.inl i)) *
                ((nodeNormSq (Sum.inr 0) ω) ^ q (Sum.inr 0) *
                  (nodeNormSq (Sum.inr 1) ω) ^ q (Sum.inr 1))) := by
            rw [hfour, hsum_prod]
        _ = ((1 / 4 : ℝ) ^ s * ∏ i : Fin M, (nodeNormSq (Sum.inl i) ω) ^ q (Sum.inl i)) *
              ((1 / 4 : ℝ) ^ (2 * s) *
                ((nodeNormSq (Sum.inr 0) ω) ^ q (Sum.inr 0) *
                  (nodeNormSq (Sum.inr 1) ω) ^ q (Sum.inr 1))) := by ring
        _ ≤ Tval ^ s * Tval ^ (2 * s) := hmul
        _ = Tval ^ (3 * s) := hT
    have hP_pos : 0 < ∏ u : Fin M ⊕ Fin 2, (nodeNormSq u ω) ^ (q u) :=
      Finset.prod_pos fun u _ ↦ Real.rpow_pos_of_pos (hpos u) _
    have hT3_pos : 0 < Tval ^ (3 * s) := Real.rpow_pos_of_pos hT_pos _
    have hinv :
        (1 / 4 : ℝ) ^ (3 * s) / Tval ^ (3 * s) ≤
          (∏ u : Fin M ⊕ Fin 2, (nodeNormSq u ω) ^ (q u))⁻¹ := by
      rw [div_le_iff₀ hT3_pos, le_inv_mul_iff₀ hP_pos]
      simpa [mul_comm] using hcomb
    have hinv_lhs :
        (1 / 4 : ℝ) ^ (3 * s) / Tval ^ (3 * s) = t := by
      calc (1 / 4 : ℝ) ^ (3 * s) / Tval ^ (3 * s)
          = (1 / 4 : ℝ) ^ (3 * s) * (Tval ^ (3 * s))⁻¹ := div_eq_mul_inv _ _
        _ = (1 / 4 : ℝ) ^ (3 * s) * (Tval⁻¹) ^ (3 * s) := by rw [Real.inv_rpow hT_pos.le]
        _ = t := by simp [t, Tval, inv_div]
    have hinv_rhs :
        (∏ u : Fin M ⊕ Fin 2, (nodeNormSq u ω) ^ (q u))⁻¹ =
          ∏ u : Fin M ⊕ Fin 2, (nodeNormSq u ω) ^ (-q u) := by
      calc (∏ u : Fin M ⊕ Fin 2, (nodeNormSq u ω) ^ (q u))⁻¹
          = ∏ u : Fin M ⊕ Fin 2, ((nodeNormSq u ω) ^ (q u))⁻¹ := by
            rw [Finset.prod_inv_distrib]
        _ = ∏ u : Fin M ⊕ Fin 2, (nodeNormSq u ω) ^ (-q u) := by
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            rw [Real.rpow_neg (hpos u).le]
    rwa [← hinv_lhs, ← hinv_rhs]
  have hmarkov :=
    measureReal_le_of_prod_rpow_neg_ge hind hN hlaw hmeas q hq
      (subsetOutageEvent M L N S ρ R) t ht_pos hbound
  have hrhs_eq :
      (∏ u : Fin M ⊕ Fin 2, Real.Gamma ((N : ℝ) - q u) / Real.Gamma (N : ℝ)) / t =
        C * (Real.exp (((M * L + 2 : ℝ) / L) * R) / ρ) ^ (3 * s) := by
    let base : ℝ := ρ / Real.exp (((M * L + 2 : ℝ) / L) * R)
    have hbase_nn : 0 ≤ base := (div_pos hρ (Real.exp_pos _)).le
    have hbase_inv : (base ^ (3 * s))⁻¹ = (base⁻¹) ^ (3 * s) := (Real.inv_rpow hbase_nn _).symm
    calc (∏ u : Fin M ⊕ Fin 2, Real.Gamma ((N : ℝ) - q u) / Real.Gamma (N : ℝ)) / t
        = C * (base ^ (3 * s))⁻¹ := by
          simp only [C, t, base]
          ring
      _ = C * (base⁻¹) ^ (3 * s) := by rw [hbase_inv]
      _ = C * (Real.exp (((M * L + 2 : ℝ) / L) * R) / ρ) ^ (3 * s) := by simp [base, inv_div]
  rwa [← hrhs_eq]

/-- High-SNR polynomial upper bound on `macOutageProb M L N ρ (R ρ)` for any rate function `R`
satisfying `R ρ / log ρ → r` with `r ≤ L / (M * L + 2)`. -/
theorem macOutageProb_le_eventually {M L N : ℕ} (hM : 0 < M) (hL : 0 < L) (hN : 0 < N)
    {R : ℝ → ℝ} {r : ℝ} (hr1 : r ≤ (L : ℝ) / (M * L + 2))
    (hR_lim : Tendsto (fun ρ ↦ R ρ / Real.log ρ) atTop (𝓝 r)) :
    ∀ ε > 0, ∃ C > 0, ∀ᶠ ρ in atTop,
      macOutageProb M L N ρ (R ρ) ≤
        C * ρ ^ (-(3 * (N : ℝ) * (1 - ((M * L + 2 : ℝ) / L) * r) - ε)) := by
  intro ε hε
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hML2_pos : (0 : ℝ) < (M * L + 2 : ℝ) := by positivity
  have hscale_pos : (0 : ℝ) < (M * L + 2 : ℝ) / L := div_pos hML2_pos hL_pos
  rcases hr1.eq_or_lt with rfl | hr1_lt
  · have hr'_eq : ((M * L + 2 : ℝ) / L) * ((L : ℝ) / (M * L + 2)) = 1 := by
      field_simp [hL_pos.ne', hML2_pos.ne']
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ h1
    rw [hr'_eq, sub_self, mul_zero, zero_sub, neg_neg, one_mul]
    exact (macOutageProb_le_one M L N ρ _).trans (Real.one_le_rpow h1 hε.le)
  · let r' : ℝ := ((M * L + 2 : ℝ) / L) * r
    have hr'_lt : r' < 1 := by
      calc r' = ((M * L + 2 : ℝ) / L) * r := rfl
        _ < ((M * L + 2 : ℝ) / L) * ((L : ℝ) / (M * L + 2)) :=
            mul_lt_mul_of_pos_left hr1_lt hscale_pos
        _ = 1 := by field_simp [hL_pos.ne', hML2_pos.ne']
    have h1r' : 0 < 1 - r' := sub_pos.mpr hr'_lt
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let δ : ℝ := min ((1 - r') / 2) (ε / (6 * N))
    have hδ_pos : 0 < δ := lt_min (half_pos h1r') (div_pos hε (by positivity))
    let s : ℝ := max ((N : ℝ) / 2) ((N : ℝ) - ε / (6 * (1 - r')))
    have hs_pos : 0 < s := lt_of_lt_of_le (half_pos hN_pos) (le_max_left _ _)
    have hs_lt : s < N := max_lt (half_lt_self hN_pos) (sub_lt_self _ (div_pos hε (by positivity)))
    have hchoose : ∀ S : Finset (Fin (M * L)), S.Nonempty →
        ∃ C > 0, ∀ ρ R₀ : ℝ, 0 < ρ →
          (rayleighChannelMeasure M N).real (subsetOutageEvent M L N S ρ R₀) ≤
            C * (Real.exp (((M * L + 2 : ℝ) / L) * R₀) / ρ) ^ (3 * s) :=
      fun S hS ↦ subsetOutageProb_le hM hL hN hS hs_pos hs_lt
    choose C_sub hC_sub_pos hC_sub_le using
      fun S (hS : S ∈ (Finset.univ : Finset (Finset (Fin (M * L)))).filter Finset.Nonempty) ↦
        hchoose S (Finset.mem_filter.mp hS).2
    let active := (Finset.univ : Finset (Finset (Fin (M * L)))).filter Finset.Nonempty
    have hact_ne : active.Nonempty := by
      refine ⟨{⟨0, Nat.mul_pos hM hL⟩}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact Finset.singleton_nonempty _
    let C₀ : ℝ := ∑ S ∈ active.attach, C_sub S.1 S.2
    have hC₀_pos : 0 < C₀ :=
      Finset.sum_pos (fun S _ ↦ hC_sub_pos S.1 S.2) (Finset.attach_nonempty_iff.mpr hact_ne)
    refine ⟨C₀, hC₀_pos, ?_⟩
    have hexp_ev := eventually_exp_le_rpow hscale_pos hR_lim δ hδ_pos
    filter_upwards [hexp_ev, eventually_gt_atTop (1 : ℝ)] with ρ hexp h1
    have hρ : 0 < ρ := zero_lt_one.trans h1
    have hsum_le :
        macOutageProb M L N ρ (R ρ) ≤
          C₀ * (Real.exp (((M * L + 2 : ℝ) / L) * R ρ) / ρ) ^ (3 * s) := by
      calc macOutageProb M L N ρ (R ρ)
          ≤ ∑ S ∈ active,
              (rayleighChannelMeasure M N).real (subsetOutageEvent M L N S ρ (R ρ)) :=
            macOutageProb_le_sum_subsetOutageProb M L N ρ (R ρ)
        _ = ∑ S ∈ active.attach,
              (rayleighChannelMeasure M N).real (subsetOutageEvent M L N S.1 ρ (R ρ)) :=
            (Finset.sum_attach active _).symm
        _ ≤ ∑ S ∈ active.attach,
              C_sub S.1 S.2 * (Real.exp (((M * L + 2 : ℝ) / L) * R ρ) / ρ) ^ (3 * s) :=
            Finset.sum_le_sum fun S _ ↦ hC_sub_le S.1 S.2 ρ (R ρ) hρ
        _ = C₀ * (Real.exp (((M * L + 2 : ℝ) / L) * R ρ) / ρ) ^ (3 * s) :=
            (Finset.sum_mul active.attach _ _).symm
    have hdiv_le :
        Real.exp (((M * L + 2 : ℝ) / L) * R ρ) / ρ ≤ ρ ^ (-(1 - r' - δ)) := by
      calc Real.exp (((M * L + 2 : ℝ) / L) * R ρ) / ρ
          ≤ ρ ^ (r' + δ) / ρ := div_le_div_of_nonneg_right hexp hρ.le
        _ = ρ ^ (r' + δ - 1) := by rw [Real.rpow_sub hρ, Real.rpow_one]
        _ = ρ ^ (-(1 - r' - δ)) := by congr 1; ring
    have hpow_le :
        (Real.exp (((M * L + 2 : ℝ) / L) * R ρ) / ρ) ^ (3 * s) ≤
          ρ ^ (-(3 * s * (1 - r' - δ))) := by
      calc (Real.exp (((M * L + 2 : ℝ) / L) * R ρ) / ρ) ^ (3 * s)
          ≤ (ρ ^ (-(1 - r' - δ))) ^ (3 * s) :=
            Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
        _ = ρ ^ (-(1 - r' - δ) * (3 * s)) := by rw [← Real.rpow_mul hρ.le]
        _ = ρ ^ (-(3 * s * (1 - r' - δ))) := by congr 1; ring
    have hδ_le1 : 3 * N * δ ≤ ε / 2 := by
      have h1' : δ ≤ ε / (6 * N) := min_le_right _ _
      calc 3 * (N : ℝ) * δ ≤ 3 * (N : ℝ) * (ε / (6 * N)) :=
            mul_le_mul_of_nonneg_left h1' (by positivity)
        _ = ε / 2 := by field_simp [hN_pos.ne']; ring
    have hs_gap : 3 * ((N : ℝ) - s) * (1 - r') ≤ ε / 2 := by
      have h1' : (N : ℝ) - ε / (6 * (1 - r')) ≤ s := le_max_right _ _
      have h2' : (N : ℝ) - s ≤ ε / (6 * (1 - r')) := by linarith
      calc 3 * ((N : ℝ) - s) * (1 - r')
          = 3 * (1 - r') * ((N : ℝ) - s) := by ring
        _ ≤ 3 * (1 - r') * (ε / (6 * (1 - r'))) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = ε / 2 := by field_simp [h1r'.ne']; ring
    have h3sδ : 3 * s * δ ≤ 3 * N * δ :=
      mul_le_mul_of_nonneg_right (by linarith [hs_lt]) hδ_pos.le
    have hexp_cmp :
        -(3 * s * (1 - r' - δ)) ≤ -(3 * (N : ℝ) * (1 - r') - ε) := by
      have hid : 3 * (N : ℝ) * (1 - r') - 3 * s * (1 - r' - δ) =
          3 * ((N : ℝ) - s) * (1 - r') + 3 * s * δ := by ring
      linarith
    have hrpow_cmp :
        ρ ^ (-(3 * s * (1 - r' - δ))) ≤ ρ ^ (-(3 * (N : ℝ) * (1 - r') - ε)) :=
      Real.rpow_le_rpow_of_exponent_le h1.le hexp_cmp
    exact hsum_le.trans (mul_le_mul_of_nonneg_left (hpow_le.trans hrpow_cmp) hC₀_pos.le)

/-! ### 3. Singleton Outage Lower Bound -/

/-- Upper bound on the determinant of `1 + ρ • subsetGramSum` for the singleton codeword `{0}`
in terms of the squared channel norms of source `0` and both relays. -/
theorem det_one_add_smul_subsetGramSum_singleton_zero_le {M L N : ℕ} (hM : 0 < M) (hL : 0 < L)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (ω : ChannelSpace M N) :
    ((1 + (ρ : ℂ) • subsetGramSum M L N {⟨0, Nat.mul_pos hM hL⟩} ω).det).re ≤
      1 + ρ * (nodeNormSq (Sum.inl ⟨0, hM⟩) ω +
        nodeNormSq (Sum.inr 0) ω + nodeNormSq (Sum.inr 1) ω) := by
  let hML := Nat.mul_pos hM hL
  let k₀ : Fin (M * L) := ⟨0, hML⟩
  let S₀ : Finset (Fin (M * L)) := {k₀}
  let e : Fin 1 ≃ S₀ :=
    ⟨fun _ ↦ ⟨k₀, Finset.mem_singleton_self k₀⟩, fun _ ↦ 0,
      fun i ↦ Subsingleton.elim 0 i,
      fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.property).symm⟩
  let v : Matrix (Fin ((M * L + 2) * N)) (Fin 1) ℂ :=
    (channelSubmatrix M L N S₀ ω).submatrix id e
  have hgram :
      1 + (ρ : ℂ) • (vᴴ * v) =
        (1 + (ρ : ℂ) • ((channelSubmatrix M L N S₀ ω)ᴴ * channelSubmatrix M L N S₀ ω)).submatrix
          e e := by
    ext j₁ j₂
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, smul_eq_mul, v, e.apply_eq_iff_eq]
  have hdet_eq :
      ((1 + (ρ : ℂ) • subsetGramSum M L N S₀ ω).det).re =
        1 + ρ * ∑ i : Fin ((M * L + 2) * N), ‖channelMatrix M L N ω i k₀‖ ^ 2 := by
    rw [det_one_add_smul_subsetGramSum_eq, ← Matrix.det_submatrix_equiv_self e, ← hgram,
      det_one_add_smul_gram_col_eq]
    congr 2
  rw [hdet_eq]
  have hsum_eq :
      ∑ i : Fin ((M * L + 2) * N), ‖channelMatrix M L N ω i k₀‖ ^ 2 =
        ∑ t : Fin (M * L + 2), ∑ a : Fin N,
          ‖channelMatrix M L N ω (finProdFinEquiv (t, a)) k₀‖ ^ 2 := by
    rw [← Fintype.sum_equiv
      (finProdFinEquiv : Fin (M * L + 2) × Fin N ≃ Fin ((M * L + 2) * N))
      (fun p ↦ ‖channelMatrix M L N ω (finProdFinEquiv p) k₀‖ ^ 2)
      (fun i ↦ ‖channelMatrix M L N ω i k₀‖ ^ 2) (fun _ ↦ rfl)]
    exact Fintype.sum_prod_type _
  let t₀ : Fin (M * L + 2) := ⟨0, by omega⟩
  let t₁ : Fin (M * L + 2) := ⟨1, by omega⟩
  let t₂ : Fin (M * L + 2) := ⟨2, by omega⟩
  have hsub_sum :
      ∑ t : Fin (M * L + 2), ∑ a : Fin N,
          ‖channelMatrix M L N ω (finProdFinEquiv (t, a)) k₀‖ ^ 2 =
        (∑ a : Fin N, ‖channelMatrix M L N ω (finProdFinEquiv (t₀, a)) k₀‖ ^ 2) +
          (∑ a : Fin N, ‖channelMatrix M L N ω (finProdFinEquiv (t₁, a)) k₀‖ ^ 2) +
          (∑ a : Fin N, ‖channelMatrix M L N ω (finProdFinEquiv (t₂, a)) k₀‖ ^ 2) := by
    let Tset : Finset (Fin (M * L + 2)) := {t₀, t₁, t₂}
    have h01 : t₀ ≠ t₁ := by simp [t₀, t₁]
    have h02 : t₀ ≠ t₂ := by simp [t₀, t₂]
    have h12 : t₁ ≠ t₂ := by simp [t₁, t₂]
    rw [← Finset.sum_subset (Finset.subset_univ Tset)]
    · have ht0_not : t₀ ∉ ({t₁, t₂} : Finset (Fin (M * L + 2))) := by simp [h01, h02]
      simp only [Tset, Finset.sum_insert ht0_not, Finset.sum_pair h12]
      ring
    · intro t _ ht_not
      simp only [Tset, Finset.mem_insert, Finset.mem_singleton, not_or] at ht_not
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hzero := channelMatrix_apply_eq_zero_of_not_mem ω (i := finProdFinEquiv (t, a)) (k := k₀)
        (by
          simp only [Equiv.symm_apply_apply]
          refine ⟨fun h ↦ ht_not.1 (Fin.ext h), fun h ↦ ht_not.2.1 (Fin.ext h),
            fun h ↦ ht_not.2.2 (Fin.ext h)⟩)
      rw [hzero, norm_zero, sq, mul_zero]
  have hterm_le :
      ∀ (t : Fin (M * L + 2)) (u : Fin M ⊕ Fin 2),
        slotNode M L t k₀ = u →
          ∑ a : Fin N, ‖channelMatrix M L N ω (finProdFinEquiv (t, a)) k₀‖ ^ 2 ≤
            nodeNormSq u ω := by
    intro t u hu
    rw [nodeNormSq_def]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [channelMatrix_finProdFinEquiv, hu, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (slotCoeff_nonneg _ _ _)]
    have hc1 : (slotCoeff (M * L) t.val k₀.val) ^ 2 ≤ 1 := by
      have hc_le := slotCoeff_le_one (M * L) t.val k₀.val
      have hc_nn := slotCoeff_nonneg (M * L) t.val k₀.val
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hc1
  have hb0 := hterm_le t₀ (Sum.inl ⟨0, hM⟩) (by rw [slotNode_eq_source rfl]; rfl)
  have hb1 := hterm_le t₁ (Sum.inr 0) (by rw [slotNode_eq_relay_of_eq_add_one rfl]; rfl)
  have hb2 := hterm_le t₂ (Sum.inr 1) (by rw [slotNode_eq_relay_of_eq_add_two rfl]; rfl)
  have hcol_le :
      ∑ i : Fin ((M * L + 2) * N), ‖channelMatrix M L N ω i k₀‖ ^ 2 ≤
        nodeNormSq (Sum.inl ⟨0, hM⟩) ω + nodeNormSq (Sum.inr 0) ω + nodeNormSq (Sum.inr 1) ω := by
    rw [hsum_eq, hsub_sum]
    linarith
  linarith [mul_le_mul_of_nonneg_left hcol_le hρ]

/-- High-SNR polynomial lower bound on `macOutageProb M L N ρ (R ρ)` via the singleton codeword
outage event `{0}` for any rate function `R` satisfying `R ρ ≥ c > 0` eventually and
`R ρ / log ρ → r` with `0 ≤ r ≤ L / (M * L + 2)`. -/
theorem macOutageProb_ge_eventually {M L N : ℕ} (hM : 0 < M) (hL : 0 < L) (hN : 0 < N)
    {R : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (L : ℝ) / (M * L + 2))
    (hR_pos : ∃ c > 0, ∀ᶠ ρ in atTop, c ≤ R ρ)
    (hR_lim : Tendsto (fun ρ ↦ R ρ / Real.log ρ) atTop (𝓝 r)) :
    ∀ ε > 0, ∃ c > 0, ∀ᶠ ρ in atTop,
      c * ρ ^ (-(3 * (N : ℝ) * (1 - ((M * L + 2 : ℝ) / L) * r) + ε)) ≤
        macOutageProb M L N ρ (R ρ) := by
  intro ε hε
  have hML : 0 < M * L := Nat.mul_pos hM hL
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hscale_pos : (0 : ℝ) < (M * L + 2 : ℝ) / L := by positivity
  let scale : ℝ := (M * L + 2 : ℝ) / L
  have hsr0 : 0 ≤ scale * r := mul_nonneg hscale_pos.le hr0
  have hsr1 : scale * r ≤ 1 := by
    calc scale * r ≤ ((M * L + 2 : ℝ) / L) * ((L : ℝ) / (M * L + 2)) :=
          mul_le_mul_of_nonneg_left hr1 hscale_pos.le
      _ = 1 := by field_simp [hL_pos.ne']
  let idx : Fin 3 → Fin M ⊕ Fin 2 := ![Sum.inl ⟨0, hM⟩, Sum.inr 0, Sum.inr 1]
  have hidx_inj : Function.Injective idx := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [idx] at h ⊢
  let X : Fin 3 → ChannelSpace M N → ℝ := fun j ω ↦ nodeNormSq (idx j) ω
  have hind : iIndepFun X (rayleighChannelMeasure M N) := by
    have heq : X = fun j ω ↦ (fun z : Fin N → ℂ ↦ ∑ a : Fin N, ‖z a‖ ^ 2) (ω (idx j)) := by
      funext j ω
      exact nodeNormSq_def (idx j) ω
    rw [heq]
    exact ((iIndepFun_channelEval M N).precomp hidx_inj).comp
      (fun _ z ↦ ∑ a : Fin N, ‖z a‖ ^ 2) (fun _ ↦ by fun_prop)
  have hlaw : ∀ j : Fin 3,
      HasLaw (X j) (gammaMeasure (N : ℝ) 1) (rayleighChannelMeasure M N) :=
    fun j ↦ hasLaw_nodeNormSq hN (idx j)
  let c₀ : ℝ := Real.exp (-1) / ((3 * (N : ℝ)) * Real.Gamma (3 * (N : ℝ)))
  have hc₀_pos : 0 < c₀ :=
    div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
  refine ⟨c₀, hc₀_pos, ?_⟩
  obtain ⟨cR, hcR_pos, hcR_ev⟩ := hR_pos
  have hmin_ev := eventually_rpow_le_min_outageThreshold hscale_pos hsr0 hsr1 ⟨cR, hcR_pos, hcR_ev⟩
    hR_lim (ε / (3 * N)) (div_pos hε (by positivity))
  filter_upwards [hmin_ev, hcR_ev, eventually_gt_atTop (0 : ℝ)] with ρ hmin hR_ge hρ
  have hR_nn : 0 ≤ R ρ := hcR_pos.le.trans hR_ge
  let u : ℝ := (Real.exp (scale * R ρ) - 1) / ρ
  have hu_nn : 0 ≤ u := by
    refine div_nonneg ?_ hρ.le
    rw [sub_nonneg, Real.one_le_exp_iff]
    exact mul_nonneg hscale_pos.le hR_nn
  have hsub_set :
      {ω : ChannelSpace M N | (∑ j : Fin 3, X j ω) < u} ⊆
        subsetOutageEvent M L N {⟨0, hML⟩} ρ (R ρ) := by
    intro ω hω
    rw [subsetOutageEvent_def, mem_ofPred_eq]
    have hsum3 :
        ∑ j : Fin 3, X j ω =
          nodeNormSq (Sum.inl ⟨0, hM⟩) ω + nodeNormSq (Sum.inr 0) ω + nodeNormSq (Sum.inr 1) ω := by
      simp [X, idx, Fin.sum_univ_three, add_assoc]
    have hdet_le := det_one_add_smul_subsetGramSum_singleton_zero_le hM hL hρ.le ω
    have hdet_pos : 0 < ((1 + (ρ : ℂ) • subsetGramSum M L N {⟨0, hML⟩} ω).det).re := by
      let A := channelSubmatrix M L N {⟨0, hML⟩} ω
      rw [det_one_add_smul_subsetGramSum_eq]
      exact lt_of_lt_of_le one_pos (one_le_det_one_add_smul_conjTranspose_mul_self_re A hρ.le)
    have hlt_exp :
        ((1 + (ρ : ℂ) • subsetGramSum M L N {⟨0, hML⟩} ω).det).re <
          Real.exp (scale * R ρ) := by
      have hω' : nodeNormSq (Sum.inl ⟨0, hM⟩) ω + nodeNormSq (Sum.inr 0) ω +
          nodeNormSq (Sum.inr 1) ω < u := hsum3 ▸ hω
      calc ((1 + (ρ : ℂ) • subsetGramSum M L N {⟨0, hML⟩} ω).det).re
          ≤ 1 + ρ * (nodeNormSq (Sum.inl ⟨0, hM⟩) ω +
              nodeNormSq (Sum.inr 0) ω + nodeNormSq (Sum.inr 1) ω) := hdet_le
        _ < 1 + ρ * u := by gcongr
        _ = Real.exp (scale * R ρ) := by
          simp only [u]
          field_simp [hρ.ne']
          ring
    have hlog := Real.log_lt_log hdet_pos hlt_exp
    rw [Real.log_exp] at hlog
    simpa [scale] using hlog
  have hgamma := measureReal_sum_gammaMeasure_lt_ge hind hN hlaw hu_nn
  have hcard3 : (Fintype.card (Fin 3) : ℝ) * N = 3 * (N : ℝ) := by simp
  rw [hcard3] at hgamma
  have hexp_min : Real.exp (-1) ≤ Real.exp (-min u 1) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_right u 1))
  have hc₀_le :
      c₀ * (min u 1) ^ (3 * (N : ℝ)) ≤
        Real.exp (-min u 1) / ((3 * (N : ℝ)) * Real.Gamma (3 * (N : ℝ))) *
          (min u 1) ^ (3 * (N : ℝ)) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_min hu_nn zero_le_one) _)
    exact div_le_div_of_nonneg_right hexp_min (mul_nonneg (by positivity)
      (Real.Gamma_pos_of_pos (by positivity)).le)
  have hrpow_le :
      ρ ^ (-(3 * (N : ℝ) * (1 - scale * r) + ε)) ≤ (min u 1) ^ (3 * (N : ℝ)) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hρ.le _) hmin (by positivity : (0 : ℝ) ≤ 3 * N)
    rw [← Real.rpow_mul hρ.le] at hpow
    have hexp_eq :
        (scale * r - 1 - ε / (3 * (N : ℝ))) * (3 * (N : ℝ)) =
          -(3 * (N : ℝ) * (1 - scale * r) + ε) := by
      field_simp [hN_pos.ne']
      ring
    rwa [hexp_eq] at hpow
  exact (mul_le_mul_of_nonneg_left hrpow_le hc₀_pos.le).trans
    (hc₀_le.trans (hgamma.trans ((measureReal_mono hsub_set).trans
      (singleton_outageProb_le_macOutageProb hML ρ (R ρ)))))

/-! ### 4. Main Diversity-Multiplexing Tradeoff Theorems -/

/-- Achievable diversity-multiplexing tradeoff for the `M`-source superposition-coded concurrent
decode-and-forward relaying protocol: for any rate schedule `R` bounded away from zero eventually
with multiplexing gain `R ρ / log ρ → r` (`0 ≤ r ≤ L / (M * L + 2)`), the high-SNR diversity gain
converges to `3 * N * (1 - ((M * L + 2) / L) * r)`. -/
theorem msource_superposition_dmt {M L N : ℕ} (hM : 0 < M) (hL : 0 < L) (hN : 0 < N)
    {R : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (L : ℝ) / (M * L + 2))
    (hR_pos : ∃ c > 0, ∀ᶠ ρ in atTop, c ≤ R ρ)
    (hR_lim : Tendsto (fun ρ ↦ R ρ / Real.log ρ) atTop (𝓝 r)) :
    Tendsto (fun ρ ↦ -Real.log (macOutageProb M L N ρ (R ρ)) / Real.log ρ) atTop
      (𝓝 (3 * (N : ℝ) * (1 - ((M * L + 2 : ℝ) / L) * r))) :=
  tendsto_neg_log_div_log_of_bounds
    (macOutageProb_le_eventually hM hL hN hr1 hR_lim)
    (macOutageProb_ge_eventually hM hL hN hr0 hr1 hR_pos hR_lim)

/-- `M`-source diversity-multiplexing tradeoff specialized to logarithmic rate scaling
`R ρ = r * log ρ` for strictly positive multiplexing gain `0 < r ≤ L / (M * L + 2)`. -/
theorem msource_superposition_dmt_of_pos {M L N : ℕ} (hM : 0 < M) (hL : 0 < L) (hN : 0 < N)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ (L : ℝ) / (M * L + 2)) :
    Tendsto (fun ρ ↦ -Real.log (macOutageProb M L N ρ (r * Real.log ρ)) / Real.log ρ) atTop
      (𝓝 (3 * (N : ℝ) * (1 - ((M * L + 2 : ℝ) / L) * r))) := by
  have hR_pos : ∃ c > 0, ∀ᶠ ρ in atTop, c ≤ r * Real.log ρ := by
    refine ⟨r * Real.log 2, mul_pos hr0 (Real.log_pos (by norm_num)), ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with ρ h2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h2) hr0.le
  have hR_lim : Tendsto (fun ρ ↦ (r * Real.log ρ) / Real.log ρ) atTop (𝓝 r) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ h1
    exact (mul_div_cancel_right₀ r (Real.log_pos h1).ne').symm
  exact msource_superposition_dmt hM hL hN hr0.le hr1 hR_pos hR_lim

/-- `M`-source diversity-multiplexing tradeoff at zero multiplexing gain (`r = 0`) for any fixed
positive target rate `R₀ > 0`, achieving maximal diversity gain `3 * N`. -/
theorem msource_superposition_dmt_zero {M L N : ℕ} (hM : 0 < M) (hL : 0 < L) (hN : 0 < N)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    Tendsto (fun ρ ↦ -Real.log (macOutageProb M L N ρ R₀) / Real.log ρ) atTop
      (𝓝 (3 * (N : ℝ))) := by
  have hr1 : (0 : ℝ) ≤ (L : ℝ) / (M * L + 2) := by positivity
  have hR_pos : ∃ c > 0, ∀ᶠ _ρ : ℝ in atTop, c ≤ R₀ :=
    ⟨R₀, hR₀, Eventually.of_forall fun _ ↦ le_rfl⟩
  have hR_lim : Tendsto (fun ρ ↦ R₀ / Real.log ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  simpa using msource_superposition_dmt hM hL hN le_rfl hr1 hR_pos hR_lim

/-- Achievable diversity-multiplexing tradeoff for the two-source (`M = 2`) superposition-coded
concurrent decode-and-forward relaying protocol: `d(r) = 3 * N * (1 - ((2 * L + 2) / L) * r)`. -/
theorem twosource_superposition_dmt {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    {R : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (L : ℝ) / (2 * L + 2))
    (hR_pos : ∃ c > 0, ∀ᶠ ρ in atTop, c ≤ R ρ)
    (hR_lim : Tendsto (fun ρ ↦ R ρ / Real.log ρ) atTop (𝓝 r)) :
    Tendsto (fun ρ ↦ -Real.log (macOutageProb 2 L N ρ (R ρ)) / Real.log ρ) atTop
      (𝓝 (3 * (N : ℝ) * (1 - ((2 * L + 2 : ℝ) / L) * r))) := by
  simpa [Nat.cast_ofNat] using
    msource_superposition_dmt (M := 2) (L := L) (N := N) two_pos hL hN hr0
      (by simpa [Nat.cast_ofNat] using hr1) hR_pos hR_lim

/-- Two-source (`M = 2`) diversity-multiplexing tradeoff specialized to logarithmic rate scaling
`R ρ = r * log ρ` for `0 < r ≤ L / (2 * L + 2)`. -/
theorem twosource_superposition_dmt_of_pos {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ (L : ℝ) / (2 * L + 2)) :
    Tendsto (fun ρ ↦ -Real.log (macOutageProb 2 L N ρ (r * Real.log ρ)) / Real.log ρ) atTop
      (𝓝 (3 * (N : ℝ) * (1 - ((2 * L + 2 : ℝ) / L) * r))) := by
  simpa [Nat.cast_ofNat] using
    msource_superposition_dmt_of_pos (M := 2) (L := L) (N := N) two_pos hL hN hr0
      (by simpa [Nat.cast_ofNat] using hr1)

/-- Two-source (`M = 2`) diversity-multiplexing tradeoff at zero multiplexing gain (`r = 0`) for any
fixed positive target rate `R₀ > 0`, achieving maximal diversity gain `3 * N`. -/
theorem twosource_superposition_dmt_zero {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    Tendsto (fun ρ ↦ -Real.log (macOutageProb 2 L N ρ R₀) / Real.log ρ) atTop
      (𝓝 (3 * (N : ℝ))) :=
  msource_superposition_dmt_zero (M := 2) (L := L) (N := N) two_pos hL hN hR₀

/-! ### 5. Active Non-Vacuity Witness -/

/-- Joint non-vacuity benchmark instantiating the two-source DMT at `(L, N, r) = (2, 2, 1 / 6)`,
the three-source DMT at `(M, L, N, r) = (3, 2, 2, 1 / 8)`, and the single-source fixed-rate DMT at
`(M, L, N, R₀) = (1, 2, 2, 1)`. -/
theorem witness_superposition_dmt_secIV :
    Tendsto (fun ρ ↦ -Real.log (macOutageProb 2 2 2 ρ ((1 / 6 : ℝ) * Real.log ρ)) / Real.log ρ)
        atTop (𝓝 3) ∧
      Tendsto (fun ρ ↦ -Real.log (macOutageProb 3 2 2 ρ ((1 / 8 : ℝ) * Real.log ρ)) / Real.log ρ)
        atTop (𝓝 3) ∧
      Tendsto (fun ρ ↦ -Real.log (macOutageProb 1 2 2 ρ 1) / Real.log ρ) atTop (𝓝 6) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := twosource_superposition_dmt_of_pos (L := 2) (N := 2) (r := 1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · have h := msource_superposition_dmt_of_pos (M := 3) (L := 2) (N := 2) (r := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · have h := msource_superposition_dmt_zero (M := 1) (L := 2) (N := 2) (R₀ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    exact h

end Papers.arxiv_0804_4701
