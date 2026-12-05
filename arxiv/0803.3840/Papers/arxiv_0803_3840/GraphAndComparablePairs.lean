module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Set families with a forbidden
   subposet", arXiv:0803.3840, https://arxiv.org/abs/0803.3840. Original paper copyright (c)
   2008 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ForbiddenSubposet
public import PaperLib.Order.Heyting.PosetComb
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Order.Chain.SymmetricChain
import PaperLib.Order.Extension.LinearExtension
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Perm

/-!
# Comparable Set Pairs, Tree Embeddings, and the Height-$2$ Subposet Case

This module formalizes the preliminary section ("Proof idea") of Boris Bukh,
*Set families with a forbidden subposet* (`arXiv:0803.3840v2`), establishing:

1. **Supersaturation of comparable pairs**: any family $\mathcal{F} \subseteq 2^{[n]}$ of size at
   least $(1 + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$ contains at least
   $\frac{1}{10} n \varepsilon |\mathcal{F}|$ strict inclusion pairs $F_1 \subset F_2$ in
   $\mathcal{F}$ (`Papers.«arxiv-0803.3840».le_card_strictSubsetPairs_of_card_ge`).
2. **Height-$2$ tree-poset embedding**: any finite poset $P$ of height $2$ whose Hasse diagram is a
   tree embeds as a weak subposet into every family $\mathcal{F} \subseteq 2^{[n]}$ ($n \ge 1$) of
   size at least $(1 + 20|P|/n)\binom{n}{\lfloor n / 2 \rfloor}$
   (`Papers.«arxiv-0803.3840».isWeakSubposet_of_posetDepth_eq_two`), proved via minimum-degree
   subgraph extraction in the comparability graph and greedy tree extension against linear
   extensions.
3. **Average-degree tree containment**: every finite tree $T$ admits an explicit average-degree
   threshold $d_0(T)$ above which every finite nonempty simple graph contains a copy of $T$
   (`Papers.«arxiv-0803.3840».exists_avgDegree_threshold_isContained`), proved by leaf induction
   without passing to minimum-degree subgraphs.

## Main declarations

- `Papers.«arxiv-0803.3840».le_card_strictSubsetPairs_of_card_ge`: supersaturation lower bound on
  strict inclusion pairs in $\mathcal{F} \subseteq \mathrm{Finset}\,(\mathrm{Fin}\,n)$.
- `Papers.«arxiv-0803.3840».isWeakSubposet_of_posetDepth_eq_two`: weak subposet embedding of any
  finite tree-Hasse poset of height $2$ into dense set families.
- `Papers.«arxiv-0803.3840».exists_avgDegree_threshold_isContained`: existence of an average-degree
  containment threshold $d_0(T)$ for every finite tree $T$.

## Source correspondence

From `treeposetturan.tex`:

- Lemma 2: `Papers.«arxiv-0803.3840».le_card_strictSubsetPairs_of_card_ge`.
- Proof of the $h(P) = 2$ case of Theorem 1:
  `Papers.«arxiv-0803.3840».isWeakSubposet_of_posetDepth_eq_two`.
- Proposition 3: `Papers.«arxiv-0803.3840».exists_avgDegree_threshold_isContained`.
-/

public section

namespace Papers.arxiv_0803_3840

open Finset
open scoped Nat SimpleGraph

/-! ### Part 1: Comparable pairs in dense set families (Lemma 2) -/

section ComparablePairs

private def finTwoPiOrderIsoFinset (n : ℕ) : (Fin n → Fin 2) ≃o Finset (Fin n) where
  toFun f := univ.filter fun i ↦ f i = 1
  invFun s i := if i ∈ s then 1 else 0
  left_inv f := funext fun i ↦ by
    change (if i ∈ univ.filter (fun j ↦ f j = 1) then (1 : Fin 2) else 0) = f i
    have hmem : (i ∈ univ.filter (fun j ↦ f j = 1)) ↔ f i = 1 := by simp
    rw [if_congr hmem rfl rfl]
    by_cases hf : f i = 1
    · simp [hf]
    · have hf0 : f i = 0 := by
        ext
        have hval : (f i).val ≠ 1 := fun h1 ↦ hf (Fin.ext h1)
        have hlt : (f i).val < 2 := (f i).isLt
        omega
      simp [hf0]
  right_inv s := by
    ext i
    change i ∈ univ.filter (fun j ↦ (if j ∈ s then (1 : Fin 2) else 0) = 1) ↔ i ∈ s
    rw [mem_filter, and_iff_right (mem_univ i)]
    by_cases hi : i ∈ s <;> simp [hi]
  map_rel_iff' {f g} := by
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · have hi : f i = 1 → g i = 1 := fun hf1 ↦
        (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i, hf1⟩))).2
      by_cases hf : f i = 0
      · rw [hf]; exact Fin.zero_le _
      · have hf1 : f i = 1 := by
          ext
          have hval : (f i).val ≠ 0 := fun h0 ↦ hf (Fin.ext h0)
          have hlt : (f i).val < 2 := (f i).isLt
          omega
        rw [hf1, hi hf1]
    · have hf1 : f i = 1 := (mem_filter.mp hi).2
      have hle : (1 : Fin 2) ≤ g i := hf1 ▸ h i
      have hg1 : g i = 1 := by
        ext
        have h1 : 1 ≤ (g i).val := Fin.le_def.mp hle
        have hlt : (g i).val < 2 := (g i).isLt
        omega
      exact mem_filter.mpr ⟨mem_univ i, hg1⟩

private lemma card_finTwoPiOrderIsoFinset {n : ℕ} (f : Fin n → Fin 2) :
    #(finTwoPiOrderIsoFinset n f) = Order.chainProdRank (fun _ : Fin n ↦ 1) f := by
  rw [Order.chainProdRank_def]
  have hdef : finTwoPiOrderIsoFinset n f = univ.filter (fun i : Fin n ↦ f i = 1) := rfl
  rw [hdef, card_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  obtain ⟨v, hv⟩ := f i
  have h01 : v = 0 ∨ v = 1 := by omega
  rcases h01 with rfl | rfl <;> rfl

private lemma exists_isSymmetricChainDecomp_finset (n : ℕ) :
    ∃ 𝒟 : Finset (Finset (Finset (Fin n))),
      Order.IsSymmetricChainDecomp Finset.card n 𝒟 := by
  obtain ⟨𝒞, h𝒞⟩ := Order.exists_isSymmetricChainDecomp_chainProd (fun _ : Fin n ↦ 1)
  have hsum : (∑ _i : Fin n, 1) = n := by simp
  rw [hsum] at h𝒞
  exact ⟨_, Order.OrderIso.isSymmetricChainDecomp_map (finTwoPiOrderIsoFinset n)
    card_finTwoPiOrderIsoFinset h𝒞⟩

private def permOrderIsoFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n) ≃o Finset (Fin n) where
  toFun s := s.map σ.toEmbedding
  invFun s := s.map σ.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv s := by ext x; simp
  map_rel_iff' {s t} := by simp [Finset.map_subset_map]

private lemma card_rankLayer_finset_card (n k : ℕ) :
    #(Order.rankLayer (Finset.card : Finset (Fin n) → ℕ) k) = n.choose k := by
  have heq : Order.rankLayer (Finset.card : Finset (Fin n) → ℕ) k =
      powersetCard k (univ : Finset (Fin n)) := by ext s; simp [Order.mem_rankLayer_iff]
  rw [heq, card_powersetCard, card_univ, Fintype.card_fin]

private lemma sum_choose_two_ge {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {m : ι → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hsum : (1 + ε) * (#s : ℝ) ≤ ((∑ i ∈ s, m i : ℕ) : ℝ)) :
    (1 / 2 : ℝ) * ε * ((∑ i ∈ s, m i : ℕ) : ℝ) ≤ ∑ i ∈ s, ((m i).choose 2 : ℝ) := by
  set M : ℕ := ∑ i ∈ s, m i
  set N : ℕ := #s
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hterm : ∀ k : ℕ, ((k : ℝ) * ((k : ℝ) - 1)) / 2 = (k.choose 2 : ℝ) := fun k ↦ by
    have heven : 2 ∣ k * (k - 1) := by
      rcases k with _ | k'
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_comm]; exact (Nat.even_mul_succ_self k').two_dvd
    rw [Nat.choose_two_right, Nat.cast_div heven (by norm_num)]
    rcases k with _ | k' <;> simp
  by_cases hε1 : ε < 1
  · have hpoint : ∀ k : ℕ, (k : ℝ) - 1 ≤ (k.choose 2 : ℝ) := fun k ↦ by
      rw [← hterm k]
      rcases k with _ | k'
      · norm_num
      · push_cast
        have hdiff : ((k' : ℝ) + 1) * ((k' : ℝ) + 1 - 1) / 2 - ((k' : ℝ) + 1 - 1) =
            (1 / 2 : ℝ) * (k' : ℝ) * ((k' : ℝ) - 1) := by ring
        have hnn : 0 ≤ (1 / 2 : ℝ) * (k' : ℝ) * ((k' : ℝ) - 1) := by
          rcases k' with _ | k''
          · norm_num
          · push_cast
            have hk'' : (0 : ℝ) ≤ (k'' : ℝ) := Nat.cast_nonneg k''
            nlinarith
        linarith
    have hsum_ge : (M : ℝ) - (N : ℝ) ≤ ∑ i ∈ s, ((m i).choose 2 : ℝ) := by
      calc (M : ℝ) - (N : ℝ) = (∑ i ∈ s, (m i : ℝ)) - ∑ _i ∈ s, (1 : ℝ) := by simp [M, N]
        _ = ∑ i ∈ s, ((m i : ℝ) - 1) := by rw [sum_sub_distrib]
        _ ≤ ∑ i ∈ s, ((m i).choose 2 : ℝ) := sum_le_sum fun i _ ↦ hpoint (m i)
    have hMN : ε * (M : ℝ) ≤ (1 + ε) * ((M : ℝ) - (N : ℝ)) := by nlinarith
    have hsub_nn : 0 ≤ (M : ℝ) - (N : ℝ) := by nlinarith
    nlinarith
  · push Not at hε1
    have hcs : (M : ℝ) ^ 2 ≤ (N : ℝ) * ∑ i ∈ s, (m i : ℝ) ^ 2 := by
      simpa [M, N] using (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ (m i : ℝ)))
    have hsum_eq : ∑ i ∈ s, ((m i).choose 2 : ℝ) =
        ((∑ i ∈ s, (m i : ℝ) ^ 2) - (M : ℝ)) / 2 := by
      calc ∑ i ∈ s, ((m i).choose 2 : ℝ)
          = ∑ i ∈ s, ((m i : ℝ) * ((m i : ℝ) - 1)) / 2 :=
            sum_congr rfl fun i _ ↦ (hterm (m i)).symm
        _ = ∑ i ∈ s, ((1 / 2 : ℝ) * ((m i : ℝ) ^ 2 - (m i : ℝ))) :=
            sum_congr rfl fun _ _ ↦ by ring
        _ = (1 / 2 : ℝ) * ∑ i ∈ s, ((m i : ℝ) ^ 2 - (m i : ℝ)) := by rw [← mul_sum]
        _ = ((∑ i ∈ s, (m i : ℝ) ^ 2) - (M : ℝ)) / 2 := by
            rw [sum_sub_distrib]; simp [M]; ring
    rw [hsum_eq]
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hdiv : (M : ℝ) * (1 + ε) ≤ ∑ i ∈ s, (m i : ℝ) ^ 2 := by nlinarith
    linarith

private lemma card_ssubset_eq_choose_two_of_isChain {α : Type*} [PartialOrder α]
    [DecidableLT α] {S : Finset α} (hS : IsChain (· ≤ ·) (S : Set α)) :
    #((S ×ˢ S).filter fun p ↦ p.1 < p.2) = S.card.choose 2 := by
  classical
  let L := (S ×ˢ S).filter fun p ↦ p.1 < p.2
  let R := (S ×ˢ S).filter fun p ↦ p.2 < p.1
  have hbij : #L = #R :=
    card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by rw [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun p hp ↦ ⟨(p.2, p.1), by
        rw [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
  have hdisj : Disjoint L R :=
    disjoint_left.mpr fun _ hp₁ hp₂ ↦ lt_asymm (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2
  have hunion : L ∪ R = S.offDiag := by
    ext ⟨x, y⟩; simp only [L, R, mem_union, mem_filter, mem_product, mem_offDiag]
    refine ⟨?_, fun ⟨hx, hy, hne⟩ ↦ ?_⟩
    · rintro (⟨⟨hx, hy⟩, hxy⟩ | ⟨⟨hx, hy⟩, hyx⟩)
      · exact ⟨hx, hy, hxy.ne⟩
      · exact ⟨hx, hy, hyx.ne'⟩
    · exact (hS hx hy hne).imp (fun h ↦ ⟨⟨hx, hy⟩, lt_of_le_of_ne h hne⟩)
        (fun h ↦ ⟨⟨hx, hy⟩, lt_of_le_of_ne h hne.symm⟩)
  have hcard_union : 2 * #L = #S * #S - #S := by
    have hc := congrArg card hunion
    rw [card_union_of_disjoint hdisj, ← hbij, offDiag_card] at hc
    omega
  dsimp only [L] at hcard_union
  rw [Nat.choose_two_right]
  have hmul : #S * (#S - 1) = #S * #S - #S := by
    rcases #S with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
  rw [hmul, ← hcard_union, Nat.mul_div_cancel_left _ (by omega)]

private lemma card_equiv_subtypes {α : Type*} [DecidableEq α] {U V : Finset α} {k : ℕ}
    (hU : #U = k) (hV : #V = k) :
    Fintype.card ({x : α // x ∈ U} ≃ {y : α // y ∈ V}) = k ! := by
  have eU : {x : α // x ∈ U} ≃ Fin k :=
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_coe, hU]))
  have eV : {y : α // y ∈ V} ≃ Fin k :=
    (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_coe, hV]))
  rw [Fintype.card_congr (Equiv.equivCongr eU eV),
    Fintype.card_congr (Equiv.refl (Fin k)).permCongr, Fintype.card_perm, Fintype.card_fin]

private lemma card_perm_mapping_nested_pair {n : ℕ} {X Y A B : Finset (Fin n)}
    (hXY : X ⊆ Y) (hAB : A ⊆ B) (hX : #X = #A) (hY : #Y = #B) :
    #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦
        X.map σ.toEmbedding = A ∧ Y.map σ.toEmbedding = B) =
      (#A)! * (#B - #A)! * (n - #B)! := by
  have hcard1 := card_equiv_subtypes hX rfl
  have hcard2 := card_equiv_subtypes (U := Y \ X) (V := B \ A)
    (by rw [card_sdiff_of_subset hXY, hX, hY]) (card_sdiff_of_subset hAB)
  have hcard3 := card_equiv_subtypes (U := Yᶜ) (V := Bᶜ)
    (by rw [card_compl, Fintype.card_fin, hY]) (by rw [card_compl, Fintype.card_fin])
  let P1 := {x : Fin n // x ∈ X} ≃ {y : Fin n // y ∈ A}
  let P2 := {x : Fin n // x ∈ Y \ X} ≃ {y : Fin n // y ∈ B \ A}
  let P3 := {x : Fin n // x ∈ Yᶜ} ≃ {y : Fin n // y ∈ Bᶜ}
  let S := (univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦
      X.map σ.toEmbedding = A ∧ Y.map σ.toEmbedding = B
  suffices hbij : S ≃ P1 × P2 × P3 by
    rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_prod, Fintype.card_prod,
      hcard1, hcard2, hcard3, Nat.mul_assoc]
  have hmem_map : ∀ (σ : Equiv.Perm (Fin n)) (U V : Finset (Fin n)),
      U.map σ.toEmbedding = V ↔ ∀ x, (x ∈ U ↔ σ x ∈ V) := fun σ U V ↦
    ⟨fun h x ↦ by
      rw [← h, mem_map]
      exact ⟨fun hx ↦ ⟨x, hx, by simp⟩,
        fun ⟨x', hx', heq⟩ ↦ σ.injective (by simpa using heq) ▸ hx'⟩,
     fun h ↦ by
      ext y; rw [mem_map]
      exact ⟨fun ⟨x, hx, heq⟩ ↦ (by simpa using heq : σ x = y) ▸ (h x).mp hx,
        fun hy ↦ ⟨σ.symm y, (h (σ.symm y)).mpr (by simpa using hy), by simp⟩⟩⟩
  refine
    { toFun := fun σ ↦
        have hXσ := (hmem_map σ.1 X A).mp (mem_filter.mp σ.2).2.1
        have hYσ := (hmem_map σ.1 Y B).mp (mem_filter.mp σ.2).2.2
        have hYXσ : ∀ x, x ∈ Y \ X ↔ σ.1 x ∈ B \ A := fun x ↦ by simp [mem_sdiff, hYσ x, hXσ x]
        have hYcσ : ∀ x, x ∈ Yᶜ ↔ σ.1 x ∈ Bᶜ := fun x ↦ by simp [mem_compl, hYσ x]
        ( { toFun := fun x ↦ ⟨σ.1 x.1, (hXσ x.1).mp x.2⟩
            invFun := fun y ↦ ⟨σ.1.symm y.1, (hXσ _).mpr (by simp)⟩
            left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) },
          { toFun := fun x ↦ ⟨σ.1 x.1, (hYXσ x.1).mp x.2⟩
            invFun := fun y ↦ ⟨σ.1.symm y.1, (hYXσ _).mpr (by simp)⟩
            left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) },
          { toFun := fun x ↦ ⟨σ.1 x.1, (hYcσ x.1).mp x.2⟩
            invFun := fun y ↦ ⟨σ.1.symm y.1, (hYcσ _).mpr (by simp)⟩
            left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) } )
      invFun := fun ⟨e1, e2, e3⟩ ↦
        let f : Fin n → Fin n := fun x ↦
          if hxX : x ∈ X then (e1 ⟨x, hxX⟩).1
          else if hxY : x ∈ Y then (e2 ⟨x, mem_sdiff.mpr ⟨hxY, hxX⟩⟩).1
          else (e3 ⟨x, mem_compl.mpr hxY⟩).1
        let g : Fin n → Fin n := fun y ↦
          if hyA : y ∈ A then (e1.symm ⟨y, hyA⟩).1
          else if hyB : y ∈ B then (e2.symm ⟨y, mem_sdiff.mpr ⟨hyB, hyA⟩⟩).1
          else (e3.symm ⟨y, mem_compl.mpr hyB⟩).1
        have hfg : ∀ x, g (f x) = x := fun x ↦ by
          by_cases hxX : x ∈ X
          · have hyA : (e1 ⟨x, hxX⟩).1 ∈ A := (e1 ⟨x, hxX⟩).2
            simp only [f, g, hxX, hyA, ↓reduceDIte, Subtype.coe_eta]
            exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, hxX⟩)
          · by_cases hxY : x ∈ Y
            · have hyBA := mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨hxY, hxX⟩⟩).2
              simp only [f, g, hxX, hxY, hyBA.1, hyBA.2, ↓reduceDIte, Subtype.coe_eta]
              exact congrArg Subtype.val (e2.symm_apply_apply ⟨x, mem_sdiff.mpr ⟨hxY, hxX⟩⟩)
            · have hyB := mem_compl.mp (e3 ⟨x, mem_compl.mpr hxY⟩).2
              have hyA : (e3 ⟨x, mem_compl.mpr hxY⟩).1 ∉ A := fun h ↦ hyB (hAB h)
              simp only [f, g, hxX, hxY, hyA, hyB, ↓reduceDIte, Subtype.coe_eta]
              exact congrArg Subtype.val (e3.symm_apply_apply ⟨x, mem_compl.mpr hxY⟩)
        have hgf : ∀ y, f (g y) = y := fun y ↦ by
          by_cases hyA : y ∈ A
          · have hxX := (e1.symm ⟨y, hyA⟩).2
            simp only [f, g, hyA, hxX, ↓reduceDIte, Subtype.coe_eta]
            exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hyA⟩)
          · by_cases hyB : y ∈ B
            · have hxYX := mem_sdiff.mp (e2.symm ⟨y, mem_sdiff.mpr ⟨hyB, hyA⟩⟩).2
              simp only [f, g, hyA, hyB, hxYX.1, hxYX.2, ↓reduceDIte, Subtype.coe_eta]
              exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, mem_sdiff.mpr ⟨hyB, hyA⟩⟩)
            · have hxY := mem_compl.mp (e3.symm ⟨y, mem_compl.mpr hyB⟩).2
              have hxX : (e3.symm ⟨y, mem_compl.mpr hyB⟩).1 ∉ X := fun h ↦ hxY (hXY h)
              simp only [f, g, hyA, hyB, hxX, hxY, ↓reduceDIte, Subtype.coe_eta]
              exact congrArg Subtype.val (e3.apply_symm_apply ⟨y, mem_compl.mpr hyB⟩)
        ⟨⟨f, g, hfg, hgf⟩, mem_filter.mpr ⟨mem_univ _,
          (hmem_map _ X A).mpr fun x ↦ by
            change x ∈ X ↔ f x ∈ A
            by_cases hxX : x ∈ X
            · simp [f, hxX, (e1 ⟨x, hxX⟩).2]
            · by_cases hxY : x ∈ Y
              · simp [f, hxX, hxY, (mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨hxY, hxX⟩⟩).2).2]
              · have hyB := mem_compl.mp (e3 ⟨x, mem_compl.mpr hxY⟩).2
                simp [f, hxX, hxY, show (e3 ⟨x, mem_compl.mpr hxY⟩).1 ∉ A from fun h ↦ hyB (hAB h)],
          (hmem_map _ Y B).mpr fun x ↦ by
            change x ∈ Y ↔ f x ∈ B
            by_cases hxX : x ∈ X
            · simp [f, hxX, hXY hxX, hAB (e1 ⟨x, hxX⟩).2]
            · by_cases hxY : x ∈ Y
              · simp [f, hxX, hxY, (mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨hxY, hxX⟩⟩).2).1]
              · simp [f, hxX, hxY, mem_compl.mp (e3 ⟨x, mem_compl.mpr hxY⟩).2]⟩⟩
      left_inv := fun σ ↦ by
        ext x
        simp only [Equiv.coe_fn_mk]
        split_ifs <;> rfl
      right_inv := fun ⟨e1, e2, e3⟩ ↦
        Prod.ext (Equiv.ext fun x ↦ Subtype.ext (by simp))
          (Prod.ext (Equiv.ext fun x ↦ Subtype.ext (by
              have hx := mem_sdiff.mp x.2; simp [hx.1, hx.2]))
            (Equiv.ext fun x ↦ Subtype.ext (by
              have hxY := mem_compl.mp x.2
              simp [show x.1 ∉ X from fun h ↦ hxY (hXY h), hxY]))) }

private lemma choose_mono_le_half (n : ℕ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n / 2) :
    n.choose j ≤ n.choose k := by
  obtain ⟨𝒟, h𝒟⟩ := exists_isSymmetricChainDecomp_finset n
  simpa only [card_rankLayer_finset_card] using h𝒟.card_rankLayer_mono_le_half hjk hk

private lemma choose_ge_self_of_between {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    m ≤ m.choose k := by
  calc m = m.choose 1 := (Nat.choose_one_right m).symm
    _ ≤ m.choose k := by
      by_cases hhalf : k ≤ m / 2
      · exact choose_mono_le_half m hk1 hhalf
      · rw [← Nat.choose_symm hkm.le]
        exact choose_mono_le_half m (by omega) (by omega)

private lemma weight_bound_nonextremal {n a b : ℕ} (hab : a < b) (hbn : b ≤ n)
    (hne : ¬(a = 0 ∧ b = n)) :
    n * (n.choose (min a (n - b)) * (a ! * (b - a)! * (n - b)!)) ≤ 2 * n ! := by
  by_cases hle : a ≤ n - b
  · rw [min_eq_left hle]
    have han : a ≤ n := by omega
    have hba : b - a ≤ n - a := by omega
    have hid : n.choose a * (a ! * (b - a)! * (n - b)!) * (n - a).choose (b - a) = n ! := by
      calc n.choose a * (a ! * (b - a)! * (n - b)!) * (n - a).choose (b - a)
          = n.choose a * a ! * ((n - a).choose (b - a) * (b - a)! * ((n - a) - (b - a))!) := by
            rw [show (n - a) - (b - a) = n - b by omega]; ring
        _ = n.choose a * a ! * (n - a)! := by rw [Nat.choose_mul_factorial_mul_factorial hba]
        _ = n ! := Nat.choose_mul_factorial_mul_factorial han
    have hch_bound : n ≤ 2 * (n - a).choose (b - a) := by
      rcases eq_or_lt_of_le (Nat.zero_le a) with ha0 | ha_pos
      · have ha_eq0 : a = 0 := ha0.symm
        subst ha_eq0
        have hb_lt : b < n := lt_of_le_of_ne hbn fun hb_eq ↦ hne ⟨rfl, hb_eq⟩
        simp only [Nat.sub_zero]
        have := choose_ge_self_of_between (m := n) (k := b) (by omega) hb_lt
        omega
      · have := choose_ge_self_of_between (m := n - a) (k := b - a) (by omega) (by omega)
        omega
    calc n * (n.choose a * (a ! * (b - a)! * (n - b)!))
        ≤ (2 * (n - a).choose (b - a)) * (n.choose a * (a ! * (b - a)! * (n - b)!)) :=
          Nat.mul_le_mul_right _ hch_bound
      _ = 2 * (n.choose a * (a ! * (b - a)! * (n - b)!) * (n - a).choose (b - a)) := by ring
      _ = 2 * n ! := by rw [hid]
  · have hlt : n - b < a := not_le.mp hle
    rw [min_eq_right hlt.le]
    have hid : n.choose (n - b) * (a ! * (b - a)! * (n - b)!) * b.choose (b - a) = n ! := by
      calc n.choose (n - b) * (a ! * (b - a)! * (n - b)!) * b.choose (b - a)
          = n.choose (n - b) * (n - b)! * (b.choose (b - a) * (b - a)! * (b - (b - a))!) := by
            rw [Nat.sub_sub_self hab.le]; ring
        _ = n.choose (n - b) * (n - b)! * (n - (n - b))! := by
            rw [Nat.choose_mul_factorial_mul_factorial (Nat.sub_le b a), Nat.sub_sub_self hbn]
        _ = n ! := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n b)
    have hch_bound : n ≤ 2 * b.choose (b - a) := by
      have := choose_ge_self_of_between (m := b) (k := b - a) (by omega) (by omega)
      omega
    calc n * (n.choose (n - b) * (a ! * (b - a)! * (n - b)!))
        ≤ (2 * b.choose (b - a)) * (n.choose (n - b) * (a ! * (b - a)! * (n - b)!)) :=
          Nat.mul_le_mul_right _ hch_bound
      _ = 2 * (n.choose (n - b) * (a ! * (b - a)! * (n - b)!) * b.choose (b - a)) := by ring
      _ = 2 * n ! := by rw [hid]

private lemma chain_perm_pair_count {n : ℕ} {𝒟 : Finset (Finset (Finset (Fin n)))}
    (h𝒟 : Order.IsSymmetricChainDecomp Finset.card n 𝒟)
    {A B : Finset (Fin n)} (hAB : A ⊂ B) :
    ∑ C ∈ 𝒟, #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦
        A ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
          B ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding) =
      n.choose (min #A (n - #B)) * ((#A)! * (#B - #A)! * (n - #B)!) := by
  let a := #A
  let b := #B
  have hab : a < b := card_lt_card hAB
  have hbn : b ≤ n := by simpa using B.card_le_univ
  let m := min a (n - b)
  let 𝒟_hit := 𝒟.filter fun C ↦ m ∈ C.image Finset.card
  have hcard_hit : #𝒟_hit = n.choose m := by
    rw [← h𝒟.card_rankLayer_eq_card_filter m, card_rankLayer_finset_card]
  have hterm_zero : ∀ C ∈ 𝒟, C ∉ 𝒟_hit →
      #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦
        A ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
          B ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding) = 0 := by
    intro C hC hnot
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro σ _ ⟨hA_mem, hB_mem⟩
    rw [mem_map] at hA_mem hB_mem
    rcases hA_mem with ⟨X, hXC, hXσ⟩; rcases hB_mem with ⟨Y, hYC, hYσ⟩
    have hX_card : #X = a := by simpa [a] using congrArg card hXσ
    have hY_card : #Y = b := by simpa [b] using congrArg card hYσ
    have hsym := h𝒟.isSymmetricChain hC
    have ha_img := hsym.mem_image_rank_iff.mp (mem_image.mpr ⟨X, hXC, hX_card⟩)
    have hb_img := hsym.mem_image_rank_iff.mp (mem_image.mpr ⟨Y, hYC, hY_card⟩)
    have h2 := hsym.two_mul_chainMinRank_le
    exact hnot (mem_filter.mpr ⟨hC, hsym.mem_image_rank_iff.mpr (by dsimp [m]; omega)⟩)
  have hterm_hit : ∀ C ∈ 𝒟_hit,
      #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦
        A ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
          B ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding) =
        a ! * (b - a)! * (n - b)! := by
    intro C hC_hit
    obtain ⟨hC, hm_img⟩ := mem_filter.mp hC_hit
    have hsym := h𝒟.isSymmetricChain hC
    have h2 := hsym.two_mul_chainMinRank_le
    have hm_bounds := hsym.mem_image_rank_iff.mp hm_img
    have hm_le_a : m ≤ a := min_le_left _ _
    have hm_le_nb : m ≤ n - b := min_le_right _ _
    obtain ⟨X, ⟨hXC, hX_card⟩, hX_uniq⟩ :=
      hsym.existsUnique_mem_rank (k := a) (by omega) (by omega)
    obtain ⟨Y, ⟨hYC, hY_card⟩, hY_uniq⟩ :=
      hsym.existsUnique_mem_rank (k := b) (by omega) (by omega)
    have hXY : X ⊆ Y := by
      rcases eq_or_ne X Y with rfl | hne
      · omega
      · exact (hsym.isChain hXC hYC hne).elim id fun hge ↦
          absurd (hsym.isSaturatedChain.lt_of_lt hYC hXC (lt_of_le_of_ne hge hne.symm)) (by omega)
    have hfilt_eq : ((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦
          A ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
            B ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding) =
        (univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦
          X.map σ.toEmbedding = A ∧ Y.map σ.toEmbedding = B := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, mem_map, RelEmbedding.coe_toEmbedding,
        mapEmbedding_apply]
      exact ⟨fun ⟨⟨X', hX'C, hX'σ⟩, ⟨Y', hY'C, hY'σ⟩⟩ ↦
        ⟨hX_uniq X' ⟨hX'C, by simpa [a] using congrArg card hX'σ⟩ ▸ hX'σ,
         hY_uniq Y' ⟨hY'C, by simpa [b] using congrArg card hY'σ⟩ ▸ hY'σ⟩,
        fun ⟨hXA, hYB⟩ ↦ ⟨⟨X, hXC, hXA⟩, ⟨Y, hYC, hYB⟩⟩⟩
    rw [hfilt_eq]
    exact card_perm_mapping_nested_pair hXY hAB.subset hX_card hY_card
  rw [← sum_subset (filter_subset _ 𝒟) hterm_zero, sum_congr rfl hterm_hit,
    sum_const, hcard_hit, smul_eq_mul]

private lemma perm_avg_identity {n : ℕ} {𝒟 : Finset (Finset (Finset (Fin n)))}
    (h𝒟 : Order.IsSymmetricChainDecomp Finset.card n 𝒟)
    (ℱ : Finset (Finset (Fin n))) :
    ∑ σ : Equiv.Perm (Fin n), ∑ C ∈ 𝒟,
        (#(ℱ ∩ C.map (mapEmbedding σ.toEmbedding).toEmbedding)).choose 2 =
      ∑ p ∈ (ℱ ×ˢ ℱ).filter (fun p ↦ p.1 ⊂ p.2),
        n.choose (min #p.1 (n - #p.2)) * ((#p.1)! * (#p.2 - #p.1)! * (n - #p.2)!) := by
  let P := (ℱ ×ˢ ℱ).filter (fun p ↦ p.1 ⊂ p.2)
  have hlhs : ∀ (σ : Equiv.Perm (Fin n)) (C : Finset (Finset (Fin n))), C ∈ 𝒟 →
      (#(ℱ ∩ C.map (mapEmbedding σ.toEmbedding).toEmbedding)).choose 2 =
        ∑ p ∈ P, if p.1 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
          p.2 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding then 1 else 0 := by
    intro σ C hC
    let Cσ := C.map (mapEmbedding σ.toEmbedding).toEmbedding
    have hCσ_sym : Order.IsSymmetricChain Finset.card n Cσ :=
      Order.OrderIso.isSymmetricChain_map (permOrderIsoFinset σ)
        (fun s ↦ by simp [permOrderIsoFinset]) (h𝒟.isSymmetricChain hC)
    have hS_chain : IsChain (· ≤ ·) ((ℱ ∩ Cσ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) :=
      hCσ_sym.isChain.mono fun _ hx ↦ (mem_inter.mp hx).2
    rw [← card_ssubset_eq_choose_two_of_isChain hS_chain, ← card_filter]
    congr 1; ext ⟨A, B⟩; simp only [mem_filter, mem_product, mem_inter, P, Cσ]; tauto
  calc ∑ σ : Equiv.Perm (Fin n), ∑ C ∈ 𝒟,
          (#(ℱ ∩ C.map (mapEmbedding σ.toEmbedding).toEmbedding)).choose 2
      = ∑ σ : Equiv.Perm (Fin n), ∑ C ∈ 𝒟, ∑ p ∈ P,
          if p.1 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
            p.2 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding then 1 else 0 :=
        sum_congr rfl fun σ _ ↦ sum_congr rfl fun C hC ↦ hlhs σ C hC
    _ = ∑ C ∈ 𝒟, ∑ σ : Equiv.Perm (Fin n), ∑ p ∈ P,
          if p.1 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
            p.2 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding then 1 else 0 := sum_comm
    _ = ∑ C ∈ 𝒟, ∑ p ∈ P, ∑ σ : Equiv.Perm (Fin n),
          if p.1 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
            p.2 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding then 1 else 0 :=
        sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ p ∈ P, ∑ C ∈ 𝒟, ∑ σ : Equiv.Perm (Fin n),
          if p.1 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
            p.2 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding then 1 else 0 := sum_comm
    _ = ∑ p ∈ P,
          n.choose (min #p.1 (n - #p.2)) * ((#p.1)! * (#p.2 - #p.1)! * (n - #p.2)!) := by
        refine sum_congr rfl fun p hp ↦ ?_
        have hinner : ∀ C ∈ 𝒟,
            (∑ σ : Equiv.Perm (Fin n),
              if p.1 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
                p.2 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding then 1 else 0) =
              #((univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦
                p.1 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding ∧
                  p.2 ∈ C.map (mapEmbedding σ.toEmbedding).toEmbedding) :=
          fun _ _ ↦ (card_filter _ _).symm
        rw [sum_congr rfl hinner, chain_perm_pair_count h𝒟 (mem_filter.mp hp).2]

private lemma card_strictSubsetPairs_ge_two_mul_sub_three {n : ℕ} (hn : 1 ≤ n)
    {ℱ : Finset (Finset (Fin n))} (hemp : ∅ ∈ ℱ) (huniv : univ ∈ ℱ) :
    2 * #ℱ ≤ #(((ℱ ×ˢ ℱ).filter fun p ↦ p.1 ⊂ p.2)) + 3 := by
  let P := (ℱ ×ˢ ℱ).filter fun p ↦ p.1 ⊂ p.2
  have huniv_ne_emp : (univ : Finset (Fin n)) ≠ ∅ :=
    nonempty_iff_ne_empty.mp (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
  have hemp_ssub_univ : (∅ : Finset (Fin n)) ⊂ univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, huniv_ne_emp.symm⟩
  let R := (ℱ.erase ∅).erase univ
  have hpos : 2 ≤ #ℱ := (card_pair huniv_ne_emp.symm).symm.trans_le <| card_le_card fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx
    · exact hemp
    · exact (mem_singleton.mp hx) ▸ huniv
  have hR_card : #R + 2 = #ℱ := by
    have h1 : #R = #(ℱ.erase ∅) - 1 := card_erase_of_mem (mem_erase.mpr ⟨huniv_ne_emp, huniv⟩)
    have h2 : #(ℱ.erase ∅) = #ℱ - 1 := card_erase_of_mem hemp
    omega
  let P₁ := R.image fun X ↦ ((∅ : Finset (Fin n)), X)
  let P₂ := R.image fun X ↦ (X, (univ : Finset (Fin n)))
  have hP₁_card : #P₁ = #R := card_image_of_injective R fun _ _ h ↦ (Prod.mk.inj h).2
  have hP₂_card : #P₂ = #R := card_image_of_injective R fun _ _ h ↦ (Prod.mk.inj h).1
  have hdisj12 : Disjoint P₁ P₂ := disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    obtain ⟨X, _, rfl⟩ := mem_image.mp hp₁; obtain ⟨Y, hY, heq⟩ := mem_image.mp hp₂
    exact (mem_erase.mp (mem_of_mem_erase hY)).1 (Prod.mk.inj heq).1
  have hnot_eu : ((∅ : Finset (Fin n)), (univ : Finset (Fin n))) ∉ P₁ ∪ P₂ := by
    rw [mem_union, not_or]
    exact ⟨fun h ↦ by obtain ⟨X, hX, heq⟩ := mem_image.mp h
                      exact (mem_erase.mp hX).1 (Prod.mk.inj heq).2,
           fun h ↦ by obtain ⟨X, hX, heq⟩ := mem_image.mp h
                      exact (mem_erase.mp (mem_of_mem_erase hX)).1 (Prod.mk.inj heq).1⟩
  have hsub : insert (∅, univ) (P₁ ∪ P₂) ⊆ P := fun p hp ↦ by
    rcases mem_insert.mp hp with rfl | hp_u
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨hemp, huniv⟩, hemp_ssub_univ⟩
    · rcases mem_union.mp hp_u with hp₁ | hp₂
      · obtain ⟨X, hX, rfl⟩ := mem_image.mp hp₁
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hemp, mem_of_mem_erase (mem_of_mem_erase hX)⟩,
          Finset.ssubset_iff_subset_ne.mpr
            ⟨empty_subset X, (mem_erase.mp (mem_of_mem_erase hX)).1.symm⟩⟩
      · obtain ⟨X, hX, rfl⟩ := mem_image.mp hp₂
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hX), huniv⟩,
          Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ X, (mem_erase.mp hX).1⟩⟩
  have hcard_le : #(insert (∅, univ) (P₁ ∪ P₂)) ≤ #P := card_le_card hsub
  rw [card_insert_of_notMem hnot_eu, card_union_of_disjoint hdisj12, hP₁_card, hP₂_card] at hcard_le
  dsimp only [P] at hcard_le
  omega

private lemma small_excess_both_extremes_bound {n : ℕ} (hn1 : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {ℱ : Finset (Finset (Fin n))}
    (hℱ : (1 + ε) * (n.choose (n / 2) : ℝ) ≤ (#ℱ : ℝ))
    (hemp : ∅ ∈ ℱ) (huniv : univ ∈ ℱ)
    (hsmall : (1 / 2 : ℝ) * ε * (#ℱ : ℝ) < 2) :
    (1 / 10 : ℝ) * (n : ℝ) * ε * (#ℱ : ℝ) ≤
      (#(((ℱ ×ˢ ℱ).filter fun p ↦ p.1 ⊂ p.2)) : ℝ) := by
  let P := (ℱ ×ˢ ℱ).filter fun p ↦ p.1 ⊂ p.2
  have hεM_lt : ε * (#ℱ : ℝ) < 4 := by linarith
  have hpairs_real : 2 * (#ℱ : ℝ) - 3 ≤ (#P : ℝ) := by
    have : 2 * (#ℱ : ℝ) ≤ (#P : ℝ) + 3 :=
      by exact_mod_cast card_strictSubsetPairs_ge_two_mul_sub_three hn1 hemp huniv
    linarith
  have hM_gt_ch : (n.choose (n / 2) : ℝ) < (#ℱ : ℝ) := by
    have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    nlinarith
  have hM_ge_succ : n.choose (n / 2) + 1 ≤ #ℱ := by
    have hlt_nat : n.choose (n / 2) < #ℱ := by exact_mod_cast hM_gt_ch
    omega
  rcases show n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega with rfl | rfl | rfl | hn4
  · have hMr : (2 : ℝ) ≤ (#ℱ : ℝ) := by exact_mod_cast (show 2 ≤ #ℱ by simpa using hM_ge_succ)
    push_cast; linarith
  · have hMr : (3 : ℝ) ≤ (#ℱ : ℝ) := by exact_mod_cast (show 3 ≤ #ℱ by simpa using hM_ge_succ)
    push_cast; linarith
  · have hMr : (4 : ℝ) ≤ (#ℱ : ℝ) := by exact_mod_cast (show 4 ≤ #ℱ by simpa using hM_ge_succ)
    push_cast; linarith
  · have hch_ge_2n : 2 * n - 2 ≤ n.choose (n / 2) := by
      rcases show n = 4 ∨ 5 ≤ n by omega with rfl | hn5
      · decide
      · have hch2 : n.choose 2 ≤ n.choose (n / 2) := choose_mono_le_half n (by omega) le_rfl
        have h2n : 2 * n - 2 ≤ n.choose 2 := by
          rw [Nat.choose_two_right]
          have hsub1 : 2 * (2 * n - 2) = 4 * n - 4 := by omega
          have hquad : 4 * n ≤ n * (n - 1) + 4 := by
            rcases n with _ | k
            · omega
            · simp only [Nat.add_sub_cancel]
              have hk4 : 4 ≤ k := by omega
              nlinarith
          omega
        exact h2n.trans hch2
    have hMr : 2 * (n : ℝ) - 1 ≤ (#ℱ : ℝ) := by
      have h1 : ((2 * n - 1 : ℕ) : ℝ) ≤ (#ℱ : ℝ) := by exact_mod_cast (show 2 * n - 1 ≤ #ℱ by omega)
      have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
      linarith
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    nlinarith

/-- Supersaturation of strict inclusion pairs in the Boolean lattice: if a family
$\mathcal{F} \subseteq \mathrm{Finset}\,(\mathrm{Fin}\,n)$ satisfies
$|\mathcal{F}| \ge (1 + \varepsilon)\binom{n}{\lfloor n / 2 \rfloor}$, then $\mathcal{F}$ contains
at least $\frac{1}{10} n \varepsilon |\mathcal{F}|$ ordered pairs $(F_1, F_2)$ with
$F_1 \subset F_2$. -/
theorem le_card_strictSubsetPairs_of_card_ge {n : ℕ} {ε : ℝ}
    {ℱ : Finset (Finset (Fin n))}
    (hℱ : (1 + ε) * (n.choose (n / 2) : ℝ) ≤ (#ℱ : ℝ)) :
    (1 / 10 : ℝ) * (n : ℝ) * ε * (#ℱ : ℝ) ≤
      (#(((ℱ ×ˢ ℱ).filter fun p ↦ p.1 ⊂ p.2)) : ℝ) := by
  let P := (ℱ ×ˢ ℱ).filter fun p ↦ p.1 ⊂ p.2
  have hP_nn : (0 : ℝ) ≤ (#P : ℝ) := Nat.cast_nonneg _
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  by_cases hε : ε ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hε) (Nat.cast_nonneg _)).trans hP_nn
  push Not at hε
  by_cases hM0 : #ℱ = 0
  · simp [hM0]
  obtain ⟨𝒟, h𝒟⟩ := exists_isSymmetricChainDecomp_finset n
  have h𝒟_card : #𝒟 = n.choose (n / 2) := by
    rw [h𝒟.card_eq_card_rankLayer_half, card_rankLayer_finset_card]
  have h𝒟_ne : 𝒟.Nonempty := card_pos.mp (h𝒟_card ▸ Nat.choose_pos (Nat.div_le_self n 2))
  have hper_σ : ∀ σ : Equiv.Perm (Fin n),
      (1 / 2 : ℝ) * ε * (#ℱ : ℝ) ≤
        ∑ C ∈ 𝒟, ((#(ℱ ∩ C.map (mapEmbedding σ.toEmbedding).toEmbedding)).choose 2 : ℝ) := by
    intro σ
    let 𝒟σ := 𝒟.map (mapEmbedding (permOrderIsoFinset σ).toEquiv.toEmbedding).toEmbedding
    have h𝒟σ : Order.IsSymmetricChainDecomp Finset.card n 𝒟σ :=
      Order.OrderIso.isSymmetricChainDecomp_map (permOrderIsoFinset σ)
        (fun _ ↦ by simp [permOrderIsoFinset]) h𝒟
    have hpart : ∑ C ∈ 𝒟, #(ℱ ∩ C.map (mapEmbedding σ.toEmbedding).toEmbedding) = #ℱ := by
      have hpart' : ∑ D ∈ 𝒟σ, #(ℱ ∩ D) = #ℱ := by
        have hbi : ℱ = 𝒟σ.biUnion fun D ↦ ℱ ∩ D := by
          ext X; simp only [mem_biUnion, mem_inter]
          refine ⟨fun hX ↦ ?_, fun ⟨_, _, hX, _⟩ ↦ hX⟩
          obtain ⟨D, ⟨hD, hXD⟩, _⟩ := h𝒟σ.existsUnique_mem X
          exact ⟨D, hD, hX, hXD⟩
        have hdisj : (𝒟σ : Set (Finset (Finset (Fin n)))).PairwiseDisjoint fun D ↦ ℱ ∩ D :=
          fun D₁ hD₁ D₂ hD₂ hne ↦
            (h𝒟σ.pairwiseDisjoint hD₁ hD₂ hne).mono inter_subset_right inter_subset_right
        conv_rhs => rw [hbi]
        exact (card_biUnion hdisj).symm
      rw [← hpart', sum_map]; rfl
    have hsum_ge := sum_choose_two_ge h𝒟_ne hε
      (m := fun C ↦ #(ℱ ∩ C.map (mapEmbedding σ.toEmbedding).toEmbedding))
      (by rw [hpart, h𝒟_card]; exact hℱ)
    rwa [hpart] at hsum_ge
  let w : Finset (Fin n) × Finset (Fin n) → ℕ := fun p ↦
    n.choose (min #p.1 (n - #p.2)) * ((#p.1)! * (#p.2 - #p.1)! * (n - #p.2)!)
  have hsum_all : ((n !) : ℝ) * ((1 / 2 : ℝ) * ε * (#ℱ : ℝ)) ≤ ∑ p ∈ P, (w p : ℝ) := by
    have hperm_card : Fintype.card (Equiv.Perm (Fin n)) = n ! := by
      rw [Fintype.card_perm, Fintype.card_fin]
    calc ((n !) : ℝ) * ((1 / 2 : ℝ) * ε * (#ℱ : ℝ))
        = ∑ _σ : Equiv.Perm (Fin n), ((1 / 2 : ℝ) * ε * (#ℱ : ℝ)) := by
          rw [sum_const, card_univ, hperm_card, nsmul_eq_mul]
      _ ≤ ∑ σ : Equiv.Perm (Fin n), ∑ C ∈ 𝒟,
            ((#(ℱ ∩ C.map (mapEmbedding σ.toEmbedding).toEmbedding)).choose 2 : ℝ) :=
          sum_le_sum fun σ _ ↦ hper_σ σ
      _ = ((∑ σ : Equiv.Perm (Fin n), ∑ C ∈ 𝒟,
            (#(ℱ ∩ C.map (mapEmbedding σ.toEmbedding).toEmbedding)).choose 2 : ℕ) : ℝ) := by
          push_cast; rfl
      _ = ((∑ p ∈ P, w p : ℕ) : ℝ) := by rw [perm_avg_identity h𝒟 ℱ]
      _ = ∑ p ∈ P, (w p : ℝ) := by push_cast; rfl
  have hw_nonext : ∀ p ∈ P, p ≠ (∅, univ) → n * w p ≤ 2 * n ! := fun p hp hne ↦ by
    have hsub := (mem_filter.mp hp).2
    refine weight_bound_nonextremal (card_lt_card hsub) (by simpa using p.2.card_le_univ) ?_
    rintro ⟨ha0, hbn_eq⟩
    exact hne (Prod.ext (card_eq_zero.mp ha0) (eq_univ_of_card p.2 (by simpa using hbn_eq)))
  by_cases hcase : ¬(∅ ∈ ℱ ∧ univ ∈ ℱ) ∨ 2 ≤ (1 / 2 : ℝ) * ε * (#ℱ : ℝ)
  · have hw_ext : w (∅, univ) = n ! := by simp [w]
    have hsum_w_bound : ((n : ℝ) * ∑ p ∈ P, (w p : ℝ)) ≤
        (if (∅, univ) ∈ P then (n : ℝ) * ((n !) : ℝ) else 0) + 2 * ((n !) : ℝ) * (#P : ℝ) := by
      by_cases heu : (∅, univ) ∈ P
      · simp only [heu, ↓reduceIte]
        have hsplit := (add_sum_erase P (fun p ↦ (w p : ℝ)) heu).symm
        have herase_le : (n : ℝ) * ∑ p ∈ P.erase (∅, univ), (w p : ℝ) ≤
            2 * ((n !) : ℝ) * (#(P.erase (∅, univ)) : ℝ) := by
          rw [mul_sum]
          refine (sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
          obtain ⟨hne, hpP⟩ := mem_erase.mp hp
          exact_mod_cast hw_nonext p hpP hne
        have herase_card : (#(P.erase (∅, univ)) : ℝ) ≤ (#P : ℝ) := by exact_mod_cast card_erase_le
        have hn_fac_nn : (0 : ℝ) ≤ ((n !) : ℝ) := Nat.cast_nonneg _
        rw [hsplit, mul_add, hw_ext]; nlinarith
      · simp only [heu, ↓reduceIte, zero_add]; rw [mul_sum]
        refine (sum_le_sum fun p hp ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
        exact_mod_cast hw_nonext p hp fun h ↦ heu (h ▸ hp)
    have hfac_pos : (0 : ℝ) < ((n !) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hpos_prod : 0 ≤ (n : ℝ) * ε * (#ℱ : ℝ) := by positivity
    rcases hcase with hnot_both | hbig
    · have heu : (∅, univ) ∉ P := fun h ↦ hnot_both (mem_product.mp (mem_filter.mp h).1)
      simp only [heu, ↓reduceIte, zero_add] at hsum_w_bound
      have h1 := (mul_le_mul_of_nonneg_left hsum_all hn_pos.le).trans hsum_w_bound
      nlinarith
    · by_cases heu : (∅, univ) ∈ P
      · simp only [heu, ↓reduceIte] at hsum_w_bound
        have h1 := (mul_le_mul_of_nonneg_left hsum_all hn_pos.le).trans hsum_w_bound
        have hnfac_pos : 0 ≤ (n : ℝ) * ((n !) : ℝ) := by positivity
        nlinarith
      · simp only [heu, ↓reduceIte, zero_add] at hsum_w_bound
        have h1 := (mul_le_mul_of_nonneg_left hsum_all hn_pos.le).trans hsum_w_bound
        nlinarith
  · push Not at hcase
    exact small_excess_both_extremes_bound hn1 hε hℱ hcase.1.1 hcase.1.2 hcase.2

end ComparablePairs

/-! ### Part 2: Height-$2$ tree-poset embedding (Theorem 1, $h(P) = 2$ case) -/

section HeightTwoCase

private lemma covBy_of_lt_of_posetDepth_le_two {P : Type*} [PartialOrder P] [Fintype P]
    (hh : Order.posetDepth P ≤ 2) {x y : P} (hxy : x < y) : x ⋖ y := by
  refine ⟨hxy, fun z hxz hzy ↦ ?_⟩
  let f : Fin 3 → P := ![x, z, y]
  have hf : StrictMono f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (lt_irrefl _) | exact absurd hij (by decide)
            | exact hxz | exact hxy | exact hzy
  have h3 : 3 ≤ Order.posetDepth P := by
    rw [Order.posetDepth_def]
    exact le_csSup (Order.posetDepth_set_bddAbove P) ⟨hf.card_le_fintype_card, f, hf⟩
  omega

private lemma exists_nonempty_min_comparable_degree_of_avg {α : Type*} [PartialOrder α]
    [DecidableLT α] :
    ∀ (c : ℕ) {ℱ : Finset α} {k : ℕ},
      ℱ.card = c → ℱ.Nonempty →
      2 * k * #ℱ ≤ 2 * #((ℱ ×ˢ ℱ).filter fun p ↦ p.1 < p.2) →
      ∃ S ⊆ ℱ, S.Nonempty ∧ ∀ x ∈ S, k ≤ #(S.filter fun y ↦ x < y ∨ y < x)
  | 0, _, _, hc, hne, _ => absurd hc hne.card_pos.ne'
  | c + 1, ℱ, k, hc, hne, havg => by
      classical
      by_cases hall : ∀ x ∈ ℱ, k ≤ #(ℱ.filter fun y ↦ x < y ∨ y < x)
      · exact ⟨ℱ, Subset.refl ℱ, hne, hall⟩
      · push Not at hall
        obtain ⟨x₀, hx₀, hx₀_deg⟩ := hall
        let ℱ' := ℱ.erase x₀
        have hc' : #ℱ' = c := by
          have her : #ℱ' = #ℱ - 1 := card_erase_of_mem hx₀
          omega
        let Pℱ := (ℱ ×ˢ ℱ).filter fun p ↦ p.1 < p.2
        let Pℱ' := (ℱ' ×ˢ ℱ').filter fun p ↦ p.1 < p.2
        let N_x₀ := ℱ.filter fun y ↦ x₀ < y ∨ y < x₀
        have hP'_sub : Pℱ' ⊆ Pℱ :=
          filter_subset_filter _ (product_subset_product (erase_subset _ _) (erase_subset _ _))
        have hdiff_le : #Pℱ - #Pℱ' ≤ #N_x₀ := by
          let Q₁ := (ℱ.filter fun y ↦ x₀ < y).image (fun y ↦ (x₀, y))
          let Q₂ := (ℱ.filter fun y ↦ y < x₀).image (fun y ↦ (y, x₀))
          have hsub' : Pℱ \ Pℱ' ⊆ Q₁ ∪ Q₂ := fun ⟨a, b⟩ hp ↦ by
            obtain ⟨hpℱ, hpnot⟩ := mem_sdiff.mp hp
            obtain ⟨hab_prod, hab_lt⟩ := mem_filter.mp hpℱ
            obtain ⟨haℱ, hbℱ⟩ := mem_product.mp hab_prod
            change a < b at hab_lt
            by_cases hax : a = x₀
            · subst hax
              exact mem_union_left _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨hbℱ, hab_lt⟩, rfl⟩)
            · by_cases hbx : b = x₀
              · subst hbx
                exact mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨haℱ, hab_lt⟩, rfl⟩)
              · exact absurd (mem_filter.mpr ⟨mem_product.mpr
                  ⟨mem_erase.mpr ⟨hax, haℱ⟩, mem_erase.mpr ⟨hbx, hbℱ⟩⟩, hab_lt⟩) hpnot
          have hQ₁ : #Q₁ = #(ℱ.filter fun y ↦ x₀ < y) :=
            card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
          have hQ₂ : #Q₂ = #(ℱ.filter fun y ↦ y < x₀) :=
            card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
          have hdisj_N : Disjoint (ℱ.filter fun y ↦ x₀ < y) (ℱ.filter fun y ↦ y < x₀) :=
            disjoint_left.mpr fun _ hy₁ hy₂ ↦ lt_asymm (mem_filter.mp hy₁).2 (mem_filter.mp hy₂).2
          have hunion_N : (ℱ.filter fun y ↦ x₀ < y) ∪ (ℱ.filter fun y ↦ y < x₀) = N_x₀ := by
            ext y; simp [N_x₀, mem_union, mem_filter, and_or_left]
          calc #Pℱ - #Pℱ' = #(Pℱ \ Pℱ') := (card_sdiff_of_subset hP'_sub).symm
            _ ≤ #(Q₁ ∪ Q₂) := card_le_card hsub'
            _ ≤ #Q₁ + #Q₂ := card_union_le _ _
            _ = #N_x₀ := by rw [hQ₁, hQ₂, ← card_union_of_disjoint hdisj_N, hunion_N]
        have hP_le : #Pℱ ≤ #Pℱ' + #N_x₀ := by have := card_le_card hP'_sub; omega
        have hNx_lt : #N_x₀ < k := hx₀_deg
        have havg_P : 2 * k * (c + 1) ≤ 2 * #Pℱ := by
          have hc_eq : #ℱ = c + 1 := hc
          have hmul : 2 * k * #ℱ = 2 * k * (c + 1) := by rw [hc_eq]
          dsimp only [Pℱ]
          omega
        have hc_pos : 1 ≤ c := by
          by_contra hc0
          have hc_eq0 : c = 0 := by omega
          have hcard1 : #ℱ = 1 := hc.trans (by omega)
          have hP_zero : #Pℱ = 0 := card_eq_zero.mpr <|
            filter_eq_empty_iff.mpr fun ⟨a, b⟩ hab hlt ↦ by
              obtain ⟨ha, hb⟩ := mem_product.mp hab
              exact (show a < b from hlt).ne (card_le_one.mp hcard1.le a ha b hb)
          have hk1 : 1 ≤ k := by omega
          have hP0_eq : 2 * #Pℱ = 0 := by rw [hP_zero]
          have hpos_lhs : 2 ≤ 2 * k * (c + 1) := by nlinarith
          omega
        have havg' : 2 * k * #ℱ' ≤ 2 * #Pℱ' := by
          have hmul_split : 2 * k * (c + 1) = 2 * k * c + 2 * k := by ring
          rw [hc']
          omega
        obtain ⟨S, hS_sub, hS_ne, hS_deg⟩ :=
          exists_nonempty_min_comparable_degree_of_avg c hc' (card_pos.mp (by omega)) havg'
        exact ⟨S, hS_sub.trans (erase_subset _ _), hS_ne, hS_deg⟩

private lemma isWeakSubposet_of_chain_card {P α : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder α] {s : Set α} {m : ℕ} (hm : Fintype.card P ≤ m)
    {g : Fin m → α} (hg_mem : ∀ i, g i ∈ s) (hg_mono : StrictMono g) :
    Order.IsWeakSubposet P s := by
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension P
  rw [Order.isWeakSubposet_iff]
  refine ⟨fun x ↦ ⟨g ⟨(e.symm x : ℕ), (e.symm x).isLt.trans_le hm⟩, hg_mem _⟩,
    fun x y hxy ↦
      e.symm.injective (Fin.ext (Fin.mk.inj (hg_mono.injective (congrArg Subtype.val hxy)))),
    fun x y hxy ↦ hg_mono.monotone (Fin.le_def.mp (he.symm_le_of_le hxy))⟩

private lemma strictAnti_snoc {α : Type*} [Preorder α] {k : ℕ} (hk_pos : 0 < k)
    {seq : Fin k → α} (hseq : StrictAnti seq) {y : α}
    (hy : y < seq ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩) :
    StrictAnti (Fin.snoc seq y) := by
  intro i j hij
  by_cases hj : (j : ℕ) = k
  · have hj_eq : j = Fin.last k := Fin.ext hj
    subst hj_eq
    have hi_lt : (i : ℕ) < k := hij
    let i' : Fin k := ⟨i.1, hi_lt⟩
    have hi_eq : i = i'.castSucc := rfl
    rw [hi_eq, Fin.snoc_last, Fin.snoc_castSucc]
    exact lt_of_lt_of_le hy (hseq.antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt hi_lt)))
  · have hj_lt : (j : ℕ) < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj
    have hi_lt : (i : ℕ) < k := lt_trans hij hj_lt
    let i' : Fin k := ⟨i.1, hi_lt⟩
    let j' : Fin k := ⟨j.1, hj_lt⟩
    have hi_eq : i = i'.castSucc := rfl
    have hj_eq : j = j'.castSucc := rfl
    rw [hi_eq, hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hseq (show i' < j' from hij)

private lemma walk_step_above {P α : Type*} [PartialOrder P] [PartialOrder α] [DecidableEq P]
    [DecidableLT α] {U : Finset P} {u v : P} (hu : u ∈ U) (hv : v ∉ U) (huv : u < v)
    (huniq : ∀ w ∈ U, (w ≤ v ∨ v ≤ w) → w = u)
    {S : Finset α} {d : ℕ} (hdeg : ∀ x ∈ S, 2 * d ≤ #(S.filter fun y ↦ x < y ∨ y < x))
    (hU_card : #U ≤ d)
    {τ₀ : P → α} (hτ₀_mem : ∀ w ∈ U, τ₀ w ∈ S)
    (hτ₀_inj : (U : Set P).InjOn τ₀)
    (hτ₀_mono : ∀ ⦃x y⦄, x ∈ U → y ∈ U → x ≤ y → τ₀ x ≤ τ₀ y) :
    ∀ k : ℕ, k ≤ d →
      (∃ π : P → α, (∀ w ∈ insert v U, π w ∈ S) ∧
        ((insert v U : Finset P) : Set P).InjOn π ∧
        (∀ ⦃x y⦄, x ∈ insert v U → y ∈ insert v U → x ≤ y → π x ≤ π y)) ∨
      ∃ (seq : Fin k → α) (τ : P → α),
        (∀ i, seq i ∈ S) ∧ StrictAnti seq ∧
        (∀ w ∈ U, τ w ∈ S) ∧ (U : Set P).InjOn τ ∧
        (∀ ⦃x y⦄, x ∈ U → y ∈ U → x ≤ y → τ x ≤ τ y) ∧
        (∀ i : Fin k, ∀ w ∈ U, w ≠ u → seq i ≠ τ w) ∧
        (∀ hk : 0 < k, τ u = seq ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) := by
  classical
  intro k hk
  induction k with
  | zero =>
      exact Or.inr ⟨Fin.elim0, τ₀, fun i ↦ i.elim0, fun i ↦ i.elim0,
        hτ₀_mem, hτ₀_inj, hτ₀_mono, fun i ↦ i.elim0, fun hk0 ↦ absurd hk0 (lt_irrefl 0)⟩
  | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with hext | ⟨seq, τ, hseq_S, hseq_anti,
          hτ_mem, hτ_inj, hτ_mono, hseq_disj, hseq_last⟩
      · exact Or.inl hext
      · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
        · exact Or.inr ⟨fun _ ↦ τ u, τ, fun _ ↦ hτ_mem u hu,
            fun i j hij ↦ by omega,
            hτ_mem, hτ_inj, hτ_mono,
            fun _ w hw hwu heq ↦ hwu (hτ_inj hu hw heq).symm, fun _ ↦ rfl⟩
        · let uk := τ u
          have huk_eq : uk = seq ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩ := hseq_last hk_pos
          let forb : Finset α := (U.erase u).image τ ∪ univ.image seq
          have hforb_card : #forb < 2 * d := by
            have h1 : #((U.erase u).image τ) ≤ d - 1 := by
              have := card_erase_of_mem hu; exact card_image_le.trans (by omega)
            have h2 : #(univ.image seq) ≤ k :=
              card_image_le.trans (by rw [card_univ, Fintype.card_fin])
            exact (card_union_le _ _).trans_lt (by omega)
          obtain ⟨y, hy_nb, hy_not_forb⟩ :=
            exists_mem_notMem_of_card_lt_card (hforb_card.trans_le (hdeg uk (hτ_mem u hu)))
          obtain ⟨hy_S, hy_comp⟩ := mem_filter.mp hy_nb
          have hy_not_U : ∀ w ∈ U, w ≠ u → y ≠ τ w := fun w hw hwu heq ↦
            hy_not_forb (mem_union_left _ (mem_image.mpr ⟨w, mem_erase.mpr ⟨hwu, hw⟩, heq.symm⟩))
          have hy_not_seq : ∀ i : Fin k, y ≠ seq i := fun i heq ↦
            hy_not_forb (mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, heq.symm⟩))
          have hy_ne_uk : y ≠ uk := huk_eq ▸ hy_not_seq ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩
          rcases hy_comp with hlt_up | hlt_down
          · left
            let π : P → α := Function.update τ v y
            have hπ_v : π v = y := Function.update_self v y τ
            have hπ_U : ∀ w ∈ U, π w = τ w := fun w hw ↦
              Function.update_of_ne (fun h : w = v ↦ hv (h ▸ hw)) y τ
            refine ⟨π, fun w hw ↦ ?_, fun a ha b hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
            · rcases mem_insert.mp hw with rfl | hwU <;>
                [exact hπ_v ▸ hy_S; exact hπ_U w hwU ▸ hτ_mem w hwU]
            · rw [mem_coe, mem_insert] at ha hb
              rcases ha with rfl | haU <;> rcases hb with rfl | hbU
              · rfl
              · rw [hπ_v, hπ_U b hbU] at hab
                rcases eq_or_ne b u with rfl | hbu
                · exact absurd hab hy_ne_uk
                · exact absurd hab (hy_not_U b hbU hbu)
              · rw [hπ_U a haU, hπ_v] at hab
                rcases eq_or_ne a u with rfl | hau
                · exact absurd hab.symm hy_ne_uk
                · exact absurd hab.symm (hy_not_U a haU hau)
              · rw [hπ_U a haU, hπ_U b hbU] at hab; exact hτ_inj haU hbU hab
            · rcases mem_insert.mp ha with rfl | haU <;> rcases mem_insert.mp hb with rfl | hbU
              · exact le_rfl
              · exact absurd (lt_of_lt_of_le huv (huniq b hbU (Or.inr hab) ▸ hab)) (lt_irrefl u)
              · have hau : a = u := huniq a haU (Or.inl hab)
                rw [hau, hπ_U u hu, hπ_v]; exact hlt_up.le
              · rw [hπ_U a haU, hπ_U b hbU]; exact hτ_mono haU hbU hab
          · right
            let seq' : Fin (k + 1) → α := Fin.snoc seq y
            let τ' : P → α := Function.update τ u y
            have hτ'_u : τ' u = y := Function.update_self u y τ
            have hτ'_ne : ∀ w, w ≠ u → τ' w = τ w := fun w hwu ↦ Function.update_of_ne hwu y τ
            refine ⟨seq', τ', ?_, strictAnti_snoc hk_pos hseq_anti (huk_eq ▸ hlt_down),
              ?_, ?_, ?_, ?_, ?_⟩
            · exact fun i ↦ Fin.lastCases (by simp [seq', hy_S])
                (fun i' ↦ by simp [seq', hseq_S i']) i
            · intro w hw
              rcases eq_or_ne w u with rfl | hwu <;>
                [exact hτ'_u ▸ hy_S; exact hτ'_ne w hwu ▸ hτ_mem w hw]
            · intro a ha b hb hab
              rw [mem_coe] at ha hb
              by_cases hau : a = u <;> by_cases hbu : b = u
              · exact hau.trans hbu.symm
              · rw [hau, hτ'_u, hτ'_ne b hbu] at hab; exact absurd hab (hy_not_U b hb hbu)
              · rw [hbu, hτ'_ne a hau, hτ'_u] at hab; exact absurd hab.symm (hy_not_U a ha hau)
              · rw [hτ'_ne a hau, hτ'_ne b hbu] at hab; exact hτ_inj ha hb hab
            · intro a b ha hb hab
              by_cases hau : a = u <;> by_cases hbu : b = u
              · rw [hau, hbu]
              · rw [hau, hτ'_u, hτ'_ne b hbu]
                exact hlt_down.le.trans (hτ_mono hu hb (hau ▸ hab))
              · exact absurd (huniq a ha (Or.inl ((hbu ▸ hab).trans huv.le))) hau
              · rw [hτ'_ne a hau, hτ'_ne b hbu]; exact hτ_mono ha hb hab
            · intro i w hw hwu
              rw [hτ'_ne w hwu]
              refine Fin.lastCases ?_ (fun i' ↦ ?_) i
              · dsimp only [seq']; rw [Fin.snoc_last]; exact hy_not_U w hw hwu
              · dsimp only [seq']; rw [Fin.snoc_castSucc]; exact hseq_disj i' w hw hwu
            · intro _
              have hlast_eq :
                  (⟨k + 1 - 1, Nat.sub_lt (Nat.succ_pos k) zero_lt_one⟩ : Fin (k + 1)) =
                    Fin.last k := Fin.ext (Nat.add_sub_cancel k 1)
              rw [hlast_eq, hτ'_u]; simp [seq']

private lemma extend_or_chain_step {P α : Type*} [PartialOrder P] [PartialOrder α] [DecidableEq P]
    [DecidableLT α] {U : Finset P} {u v : P} (hu : u ∈ U) (hv : v ∉ U)
    (huv : u < v ∨ v < u)
    (huniq : ∀ w ∈ U, (w ≤ v ∨ v ≤ w) → w = u)
    {S : Finset α} {d : ℕ}
    (hdeg : ∀ x ∈ S, 2 * d ≤ #(S.filter fun y ↦ x < y ∨ y < x))
    (hU_card : #U ≤ d)
    {τ₀ : P → α} (hτ₀_mem : ∀ w ∈ U, τ₀ w ∈ S)
    (hτ₀_inj : (U : Set P).InjOn τ₀)
    (hτ₀_mono : ∀ ⦃x y⦄, x ∈ U → y ∈ U → x ≤ y → τ₀ x ≤ τ₀ y) :
    (∃ π : P → α, (∀ w ∈ insert v U, π w ∈ S) ∧
      ((insert v U : Finset P) : Set P).InjOn π ∧
      (∀ ⦃x y⦄, x ∈ insert v U → y ∈ insert v U → x ≤ y → π x ≤ π y)) ∨
    ∃ g : Fin d → α, (∀ i, g i ∈ S) ∧ StrictMono g := by
  classical
  rcases huv with huv_lt | hvu_lt
  · rcases walk_step_above hu hv huv_lt huniq hdeg hU_card hτ₀_mem hτ₀_inj hτ₀_mono d le_rfl with
      hext | ⟨seq, _, hseq_S, hseq_anti, _, _, _, _, _⟩
    · exact Or.inl hext
    · exact Or.inr ⟨fun i ↦ seq i.rev, fun i ↦ hseq_S i.rev,
        fun _ _ hij ↦ hseq_anti (Fin.rev_lt_rev.mpr hij)⟩
  · let U' : Finset Pᵒᵈ := U.map OrderDual.toDual.toEmbedding
    let u' : Pᵒᵈ := OrderDual.toDual u
    let v' : Pᵒᵈ := OrderDual.toDual v
    let S' : Finset αᵒᵈ := S.map OrderDual.toDual.toEmbedding
    have hu' : u' ∈ U' := mem_map.mpr ⟨u, hu, rfl⟩
    have hv' : v' ∉ U' := fun h ↦ by
      obtain ⟨w, hw, hw_eq⟩ := mem_map.mp h
      exact hv (OrderDual.toDual.injective hw_eq ▸ hw)
    have huv' : u' < v' := OrderDual.toDual_lt_toDual.mpr hvu_lt
    have huniq' : ∀ w ∈ U', (w ≤ v' ∨ v' ≤ w) → w = u' := fun w hw hcomp ↦ by
      obtain ⟨w₀, hw₀, rfl⟩ := mem_map.mp hw
      exact congrArg OrderDual.toDual (huniq w₀ hw₀ hcomp.symm)
    have hdeg' : ∀ x ∈ S', 2 * d ≤ #(S'.filter fun y ↦ x < y ∨ y < x) := fun x hx ↦ by
      obtain ⟨x₀, hx₀, rfl⟩ := mem_map.mp hx
      have hbij : #(S'.filter fun y ↦ OrderDual.toDual.toEmbedding x₀ < y ∨
            y < OrderDual.toDual.toEmbedding x₀) =
          #(S.filter fun y ↦ x₀ < y ∨ y < x₀) :=
        card_bij (fun y _ ↦ OrderDual.ofDual y)
          (fun y hy ↦ by
            obtain ⟨hyS', hcomp⟩ := mem_filter.mp hy
            obtain ⟨y₀, hy₀, rfl⟩ := mem_map.mp hyS'
            exact mem_filter.mpr ⟨hy₀, hcomp.symm⟩)
          (fun _ _ _ _ h ↦ OrderDual.ofDual.injective h)
          (fun y hy ↦ by
            obtain ⟨hyS, hcomp⟩ := mem_filter.mp hy
            exact ⟨OrderDual.toDual y,
              mem_filter.mpr ⟨mem_map.mpr ⟨y, hyS, rfl⟩, hcomp.symm⟩, rfl⟩)
      rw [hbij]
      convert hdeg x₀ hx₀
    let τ₀' : Pᵒᵈ → αᵒᵈ := fun x ↦ OrderDual.toDual (τ₀ (OrderDual.ofDual x))
    have hτ₀'_mem : ∀ w ∈ U', τ₀' w ∈ S' := fun w hw ↦ by
      obtain ⟨w₀, hw₀, rfl⟩ := mem_map.mp hw
      exact mem_map.mpr ⟨τ₀ w₀, hτ₀_mem w₀ hw₀, rfl⟩
    have hτ₀'_inj : (U' : Set Pᵒᵈ).InjOn τ₀' := fun a ha b hb hab ↦ by
      rw [mem_coe, mem_map] at ha hb
      rcases ha with ⟨a₀, ha₀, rfl⟩; rcases hb with ⟨b₀, hb₀, rfl⟩
      exact congrArg OrderDual.toDual (hτ₀_inj ha₀ hb₀ (OrderDual.toDual.injective hab))
    have hτ₀'_mono : ∀ ⦃x y⦄, x ∈ U' → y ∈ U' → x ≤ y → τ₀' x ≤ τ₀' y := fun a b ha hb hab ↦ by
      rw [mem_map] at ha hb
      rcases ha with ⟨a₀, ha₀, rfl⟩; rcases hb with ⟨b₀, hb₀, rfl⟩
      exact OrderDual.toDual_le_toDual.mpr (hτ₀_mono hb₀ ha₀ hab)
    have hdeg'_inst : ∀ x ∈ S', 2 * d ≤ #(@Finset.filter αᵒᵈ (fun y ↦ x < y ∨ y < x) _ S') := by
      intro x hx
      convert hdeg' x hx
    rcases walk_step_above hu' hv' huv' huniq' hdeg'_inst ((card_map _).trans_le hU_card)
        hτ₀'_mem hτ₀'_inj hτ₀'_mono d le_rfl
      with ⟨π', hπ'_mem, hπ'_inj, hπ'_mono⟩ | ⟨seq', _, hseq'_S, hseq'_anti, _, _, _, _, _⟩
    · left
      let π : P → α := fun x ↦ OrderDual.ofDual (π' (OrderDual.toDual x))
      have hmem_ins : ∀ w ∈ insert v U, OrderDual.toDual w ∈ insert v' U' := fun w hw ↦ by
        rcases mem_insert.mp hw with rfl | hwU
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_map.mpr ⟨w, hwU, rfl⟩)
      refine ⟨π, fun w hw ↦ ?_, fun a ha b hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
      · obtain ⟨z, hz, hz_eq⟩ := mem_map.mp (hπ'_mem _ (hmem_ins w hw))
        have hval : π w = z := by simpa [π] using congrArg OrderDual.ofDual hz_eq.symm
        rwa [hval]
      · rw [mem_coe] at ha hb
        exact OrderDual.toDual.injective
          (hπ'_inj (mem_coe.mpr (hmem_ins a ha)) (mem_coe.mpr (hmem_ins b hb))
            (OrderDual.ofDual.injective hab))
      · exact OrderDual.toDual_le_toDual.mp
          (hπ'_mono (hmem_ins b hb) (hmem_ins a ha) (OrderDual.toDual_le_toDual.mpr hab))
    · right
      refine ⟨fun i ↦ OrderDual.ofDual (seq' i), fun i ↦ ?_,
        fun _ _ hij ↦ OrderDual.toDual_lt_toDual.mp (hseq'_anti hij)⟩
      obtain ⟨z, hz, hz_eq⟩ := mem_map.mp (hseq'_S i)
      have hval : OrderDual.ofDual (seq' i) = z := by
        simpa using congrArg OrderDual.ofDual hz_eq.symm
      dsimp only
      rwa [hval]

private lemma exists_next_tree_vertex {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hT : T.IsTree) {U : Finset W} (hU_ne : U.Nonempty)
    (hU_lt : #U < Fintype.card W) :
    ∃ u ∈ U, ∃ v ∉ U, T.Adj u v := by
  classical
  have hcompl_ne : Uᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
  obtain ⟨u₀, hu₀⟩ := hU_ne
  obtain ⟨v₀, hv₀⟩ := hcompl_ne
  obtain ⟨w, _⟩ := hT.connected.exists_isPath u₀ v₀
  obtain ⟨d, _, hd_fst, hd_snd⟩ :=
    w.exists_boundary_dart (U : Set W) (mem_coe.mpr hu₀)
      (fun h ↦ (mem_compl.mp hv₀) (mem_coe.mp h))
  exact ⟨d.fst, mem_coe.mp hd_fst, d.snd, fun h ↦ hd_snd (mem_coe.mpr h), d.adj⟩

private lemma unique_comparable_in_connected_subset_of_posetDepth_le_two
    {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hh : Order.posetDepth P ≤ 2)
    {U : Finset P} (hU_conn : ((SimpleGraph.hasse P).induce (U : Set P)).Preconnected)
    {u v : P} (hu : u ∈ U) (hv : v ∉ U) (huv_adj : (SimpleGraph.hasse P).Adj u v) :
    ∀ w ∈ U, (w ≤ v ∨ v ≤ w) → w = u := by
  classical
  intro w hw hcomp
  rcases eq_or_ne w v with rfl | hwv
  · exact absurd hw hv
  have hwv_adj : (SimpleGraph.hasse P).Adj w v :=
    SimpleGraph.hasse_adj.mpr <| hcomp.imp
      (fun hle ↦ covBy_of_lt_of_posetDepth_le_two hh (lt_of_le_of_ne hle hwv))
      (fun hge ↦ covBy_of_lt_of_posetDepth_le_two hh (lt_of_le_of_ne hge hwv.symm))
  by_contra hwu
  obtain ⟨p_ind⟩ := hU_conn ⟨u, mem_coe.mpr hu⟩ ⟨w, mem_coe.mpr hw⟩
  let pU : (SimpleGraph.hasse P).Walk u w :=
    p_ind.map (SimpleGraph.Embedding.induce (U : Set P)).toHom
  have hpU_supp : ∀ z ∈ pU.support, z ∈ U := fun z hz ↦ by
    obtain ⟨z', _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ p_ind ▸ hz)
    exact mem_coe.mp z'.2
  let q := pU.toPath
  have hv_not_q : v ∉ q.1.support := fun h ↦
    hv (hpU_supp v (SimpleGraph.Walk.support_toPath_subset_support pU h))
  have hp1 : (SimpleGraph.Walk.cons huv_adj.symm q.1).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff huv_adj.symm q.1).mpr ⟨q.2, hv_not_q⟩
  have hp2 : (SimpleGraph.Walk.cons hwv_adj.symm SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hwv.symm])
  have hlen := congrArg SimpleGraph.Walk.length ((htree.existsUnique_path v w).unique hp1 hp2)
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
  have hq0 : q.1.length = 0 := by omega
  exact hwu (SimpleGraph.Walk.Nil.eq (SimpleGraph.Walk.length_eq_zero_iff.mp hq0)).symm

/-- For any finite poset $P$ of height $2$ whose Hasse diagram is a tree and any $n \ge 1$, every
family $\mathcal{F} \subseteq \mathrm{Finset}\,(\mathrm{Fin}\,n)$ of cardinality at least
$(1 + 20|P|/n)\binom{n}{\lfloor n / 2 \rfloor}$ contains $P$ as a weak subposet. -/
theorem isWeakSubposet_of_posetDepth_eq_two {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hh : Order.posetDepth P = 2)
    {n : ℕ} (hn : 1 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : (1 + 20 * (Fintype.card P : ℝ) / (n : ℝ)) * (n.choose (n / 2) : ℝ) ≤ (#ℱ : ℝ)) :
    Order.IsWeakSubposet P (ℱ : Set (Finset (Fin n))) := by
  classical
  have hP_ne : Nonempty P := htree.connected.nonempty
  let d := Fintype.card P
  have hd_eq : Fintype.card P = d := rfl
  have hd_pos : 1 ≤ d := Fintype.card_pos
  have hℱ_ne : ℱ.Nonempty := card_pos.mp <| Nat.cast_pos (α := ℝ).mp <| by
    have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpos : (0 : ℝ) < (1 + 20 * (d : ℝ) / (n : ℝ)) * (n.choose (n / 2) : ℝ) := by positivity
    exact hpos.trans_le hℱ
  have hpairs_real := le_card_strictSubsetPairs_of_card_ge (ε := 20 * (d : ℝ) / (n : ℝ)) hℱ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlhs_simp : (1 / 10 : ℝ) * (n : ℝ) * (20 * (d : ℝ) / (n : ℝ)) * (#ℱ : ℝ) =
      2 * (d : ℝ) * (#ℱ : ℝ) := by field_simp; ring
  rw [hlhs_simp] at hpairs_real
  have hpairs_nat : 2 * (2 * d) * #ℱ ≤ 2 * #((ℱ ×ˢ ℱ).filter fun p ↦ p.1 ⊂ p.2) :=
    Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
  obtain ⟨S, hS_sub, hS_ne, hS_deg⟩ :=
    exists_nonempty_min_comparable_degree_of_avg #ℱ (k := 2 * d) rfl hℱ_ne hpairs_nat
  suffices hind : ∀ m : ℕ, 1 ≤ m → m ≤ d →
      (∃ g : Fin d → Finset (Fin n), (∀ i, g i ∈ S) ∧ StrictMono g) ∨
      ∃ U : Finset P, #U = m ∧
        ((SimpleGraph.hasse P).induce (U : Set P)).Preconnected ∧
        ∃ π : P → Finset (Fin n), (∀ w ∈ U, π w ∈ S) ∧
          (U : Set P).InjOn π ∧
          (∀ ⦃x y⦄, x ∈ U → y ∈ U → x ≤ y → π x ≤ π y) by
    rcases hind d hd_pos le_rfl with ⟨g, hg_S, hg_mono⟩ | ⟨U, hU_card, _, π, hπ_S, hπ_inj, hπ_mono⟩
    · exact isWeakSubposet_of_chain_card le_rfl (fun i ↦ mem_coe.mpr (hS_sub (hg_S i))) hg_mono
    · have hU_univ : U = univ := eq_univ_of_card U hU_card
      rw [Order.isWeakSubposet_iff]
      exact ⟨fun x ↦ ⟨π x, mem_coe.mpr (hS_sub (hπ_S x (hU_univ ▸ mem_univ x)))⟩,
        fun x y hxy ↦ hπ_inj (hU_univ ▸ mem_univ x) (hU_univ ▸ mem_univ y)
          (congrArg Subtype.val hxy),
        fun x y hxy ↦ hπ_mono (hU_univ ▸ mem_univ x) (hU_univ ▸ mem_univ y) hxy⟩
  intro m hm1 hmd
  induction m with
  | zero => omega
  | succ m' ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m') with rfl | hm'_pos
      · obtain ⟨p₀⟩ := hP_ne; obtain ⟨s₀, hs₀⟩ := hS_ne
        refine Or.inr ⟨{p₀}, card_singleton p₀, fun x y ↦ ?_,
          fun _ ↦ s₀, fun _ _ ↦ hs₀, fun a ha b hb _ ↦ ?_, fun _ _ _ _ _ ↦ le_rfl⟩
        · have hxy : x = y := Subtype.ext ((mem_singleton.mp (mem_coe.mp x.2)).trans
            (mem_singleton.mp (mem_coe.mp y.2)).symm)
          exact hxy ▸ SimpleGraph.Reachable.refl x
        · rw [coe_singleton] at ha hb; exact ha.trans hb.symm
      · rcases ih hm'_pos (Nat.le_of_succ_le hmd) with hchain |
            ⟨U, hU_card, hU_conn, τ, hτ_S, hτ_inj, hτ_mono⟩
        · exact Or.inl hchain
        · obtain ⟨u, hu, v, hv, huv_adj⟩ :=
            exists_next_tree_vertex htree (card_pos.mp (by omega))
              (show #U < Fintype.card P by dsimp only [d] at hmd; omega)
          have huv_comp : u < v ∨ v < u :=
            (SimpleGraph.hasse_adj.mp huv_adj).imp CovBy.lt CovBy.lt
          have huniq := unique_comparable_in_connected_subset_of_posetDepth_le_two
            htree hh.le hU_conn hu hv huv_adj
          rcases extend_or_chain_step hu hv huv_comp huniq hS_deg (by omega)
            hτ_S hτ_inj hτ_mono with ⟨π, hπ_S, hπ_inj, hπ_mono⟩ | hchain
          · refine Or.inr ⟨insert v U, by rw [card_insert_of_notMem hv, hU_card], fun a b ↦ ?_,
              π, hπ_S, hπ_inj, hπ_mono⟩
            let hinc_hom : ((SimpleGraph.hasse P).induce (U : Set P)) →g
                ((SimpleGraph.hasse P).induce ((insert v U : Finset P) : Set P)) :=
              ⟨fun z ↦ ⟨z.1, mem_coe.mpr (mem_insert_of_mem (mem_coe.mp z.2))⟩, fun h ↦ h⟩
            have hreach_u : ∀ x : {z : P // z ∈ ((insert v U : Finset P) : Set P)},
                ((SimpleGraph.hasse P).induce ((insert v U : Finset P) : Set P)).Reachable
                  ⟨u, mem_coe.mpr (mem_insert_of_mem hu)⟩ x := fun x ↦ by
              rcases mem_insert.mp (mem_coe.mp x.2) with hx_v | hx_U
              · have hxv_sub : x = ⟨v, mem_coe.mpr (mem_insert_self v U)⟩ := Subtype.ext hx_v
                rw [hxv_sub]
                exact SimpleGraph.Adj.reachable huv_adj
              · obtain ⟨w⟩ := hU_conn ⟨u, mem_coe.mpr hu⟩ ⟨x.1, mem_coe.mpr hx_U⟩
                exact ⟨w.map hinc_hom⟩
            exact (hreach_u a).symm.trans (hreach_u b)
          · exact Or.inl hchain

end HeightTwoCase

/-! ### Part 3: Average-degree tree containment (Proposition 3) -/

section TreeAvgDegree

private lemma two_mul_card_edgeFinset_induce_compl_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {B : Finset V}
    (hB : ∀ v ∈ B, G.degree v ≤ k) :
    2 * #G.edgeFinset ≤ 2 * #(G.induce ((Bᶜ : Finset V) : Set V)).edgeFinset + 2 * #B * k := by
  have hsumG : 2 * #G.edgeFinset = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
  have hsumG' : 2 * #(G.induce ((Bᶜ : Finset V) : Set V)).edgeFinset =
      ∑ v : {x : V // x ∈ ((Bᶜ : Finset V) : Set V)},
        (G.induce ((Bᶜ : Finset V) : Set V)).degree v :=
    (G.induce ((Bᶜ : Finset V) : Set V)).sum_degrees_eq_twice_card_edges.symm
  have hsplit : ∑ v : V, G.degree v = ∑ v ∈ B, G.degree v + ∑ v ∈ Bᶜ, G.degree v :=
    (sum_add_sum_compl B _).symm
  have hB_sum : ∑ v ∈ B, G.degree v ≤ #B * k :=
    (sum_le_sum hB).trans (by rw [sum_const, smul_eq_mul])
  have hdeg_split : ∀ u ∈ Bᶜ, G.degree u ≤
      #(Bᶜ.filter (G.Adj u)) + #(B.filter (G.Adj u)) := fun u _ ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    refine (card_le_card fun w hw ↦ ?_).trans (card_union_le _ _)
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases hwB : w ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨hwB, hw⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr hwB, hw⟩)
  have hind_deg : ∀ u : {x : V // x ∈ ((Bᶜ : Finset V) : Set V)},
      (G.induce ((Bᶜ : Finset V) : Set V)).degree u = #(Bᶜ.filter (G.Adj u.1)) := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hw
      exact mem_filter.mpr ⟨mem_coe.mp w.2, hw⟩
    · obtain ⟨hwBc, hwadj⟩ := mem_filter.mp hw
      exact ⟨⟨w, mem_coe.mpr hwBc⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hwadj, rfl⟩
  have hsum_ind : ∑ v ∈ Bᶜ, #(Bᶜ.filter (G.Adj v)) =
      ∑ u : {x : V // x ∈ ((Bᶜ : Finset V) : Set V)},
        (G.induce ((Bᶜ : Finset V) : Set V)).degree u := by
    rw [← sum_coe_sort Bᶜ]
    exact sum_congr rfl fun u _ ↦ (hind_deg u).symm
  have hcross : ∑ u ∈ Bᶜ, #(B.filter (G.Adj u)) ≤ ∑ w ∈ B, G.degree w := by
    calc ∑ u ∈ Bᶜ, #(B.filter (G.Adj u))
        = ∑ u ∈ Bᶜ, ∑ w ∈ B, if G.Adj u w then 1 else 0 := sum_congr rfl fun _ _ ↦ card_filter _ _
      _ = ∑ w ∈ B, ∑ u ∈ Bᶜ, if G.Adj u w then 1 else 0 := sum_comm
      _ ≤ ∑ w ∈ B, ∑ u : V, if G.Adj w u then 1 else 0 := sum_le_sum fun w _ ↦ by
          have h1 : (∑ u ∈ Bᶜ, if G.Adj u w then 1 else 0) =
              ∑ u ∈ Bᶜ, if G.Adj w u then 1 else 0 :=
            sum_congr rfl fun u _ ↦ by simp [SimpleGraph.adj_comm]
          rw [h1]
          exact sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = ∑ w ∈ B, G.degree w := sum_congr rfl fun w _ ↦ by
          rw [← card_filter, ← G.card_neighborFinset_eq_degree]
          congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  have hBc_sum : ∑ u ∈ Bᶜ, G.degree u ≤
      2 * #(G.induce ((Bᶜ : Finset V) : Set V)).edgeFinset + #B * k := by
    calc ∑ u ∈ Bᶜ, G.degree u
        ≤ ∑ u ∈ Bᶜ, (#(Bᶜ.filter (G.Adj u)) + #(B.filter (G.Adj u))) := sum_le_sum hdeg_split
      _ = ∑ u ∈ Bᶜ, #(Bᶜ.filter (G.Adj u)) + ∑ u ∈ Bᶜ, #(B.filter (G.Adj u)) := sum_add_distrib
      _ ≤ 2 * #(G.induce ((Bᶜ : Finset V) : Set V)).edgeFinset + #B * k := by
          rw [hsum_ind, ← hsumG']; exact Nat.add_le_add_left (hcross.trans hB_sum) _
  have hmul2 : 2 * #B * k = #B * k + #B * k := by ring
  omega

private lemma isContained_by_card_induction.{u, v} :
    ∀ (m : ℕ) {W : Type u} [Fintype W] {T : SimpleGraph W},
      Fintype.card W = m → T.IsTree →
      ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ((2 * m ^ 2 : ℕ) : ℝ) ≤ (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ) → T ⊑ G
  | 0, W, _, _, hm, hT, _, _, _, _, _, _ =>
      absurd hm (@Fintype.card_pos W _ hT.connected.nonempty).ne'
  | 1, W, _, _, hm, _, _, _, ⟨v₀⟩, _, _, _ => by
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hm.le
      exact ⟨⟨⟨fun _ ↦ v₀, fun {a b} hab ↦ absurd (hsub.elim a b) hab.ne⟩,
        fun a b _ ↦ hsub.elim a b⟩⟩
  | m + 2, W, _, T, hm, hT, V, _, _, G, _, hdeg => by
      classical
      have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, huv, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv_deg
      have huv_ne : u ≠ v := huv.ne.symm
      let W' := {x : W // x ≠ v}
      let T' : SimpleGraph W' := T.induce {x : W | x ≠ v}
      have hT'_tree : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv_deg, hT.isAcyclic.induce _⟩
      have hm' : Fintype.card W' = m + 1 := by
        rw [Fintype.card_subtype_compl (· = v), Fintype.card_subtype_eq, hm]; omega
      let B : Finset V := univ.filter fun x ↦ G.degree x ≤ m + 2
      have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have h1 : ((2 * (m + 2) ^ 2 : ℕ) : ℝ) * (Fintype.card V : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) :=
        (le_div_iff₀ hV_pos).mp hdeg
      have hB_lt : #B < Fintype.card V := by
        by_contra hge
        have hB_eq : B = univ := eq_univ_of_card B (le_antisymm (card_le_univ B) (not_lt.mp hge))
        have hall : ∀ x : V, G.degree x ≤ m + 2 := fun x ↦ by
          have hxB : x ∈ B := hB_eq ▸ mem_univ x
          exact (mem_filter.mp hxB).2
        have hsum_le : 2 * #G.edgeFinset ≤ Fintype.card V * (m + 2) := by
          rw [← G.sum_degrees_eq_twice_card_edges]
          exact (sum_le_sum fun x _ ↦ hall x).trans (by rw [sum_const, card_univ, smul_eq_mul])
        have h2 : 2 * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) * ((m + 2 : ℕ) : ℝ) := by
          exact_mod_cast hsum_le
        push_cast at h1 h2; nlinarith
      have hBc_ne : Bᶜ.Nonempty := card_pos.mp (by rw [card_compl]; omega)
      let V' := {x : V // x ∈ ((Bᶜ : Finset V) : Set V)}
      have hV'_nonempty : Nonempty V' := ⟨⟨hBc_ne.choose, mem_coe.mpr hBc_ne.choose_spec⟩⟩
      let G' : SimpleGraph V' := G.induce ((Bᶜ : Finset V) : Set V)
      have hG'_avg : ((2 * (m + 1) ^ 2 : ℕ) : ℝ) ≤
          (2 * (#G'.edgeFinset : ℝ)) / (Fintype.card V' : ℝ) := by
        have hV'_card : Fintype.card V' = Fintype.card V - #B := by
          change Fintype.card (Bᶜ : Finset V) = Fintype.card V - #B
          rw [Fintype.card_coe, card_compl]
        have hV'_pos : (0 : ℝ) < (Fintype.card V' : ℝ) := hV'_card ▸ Nat.cast_pos.mpr (by omega)
        rw [le_div_iff₀ hV'_pos]
        have hedg_real : 2 * (#G.edgeFinset : ℝ) ≤
            2 * (#G'.edgeFinset : ℝ) + 2 * (#B : ℝ) * ((m + 2 : ℕ) : ℝ) := by
          exact_mod_cast two_mul_card_edgeFinset_induce_compl_le G
            (B := B) (k := m + 2) (fun x hx ↦ (mem_filter.mp hx).2)
        have hcard_split : (Fintype.card V' : ℝ) + (#B : ℝ) = (Fintype.card V : ℝ) := by
          rw [hV'_card]; exact_mod_cast Nat.sub_add_cancel hB_lt.le
        have hB_nn : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        push_cast at h1 hedg_real ⊢; nlinarith
      obtain ⟨f'⟩ := isContained_by_card_induction (m + 1) hm' hT'_tree G' hG'_avg
      let y : V := (f' ⟨u, huv_ne⟩).1
      have hy_deg : m + 2 < G.degree y := by
        by_contra hle
        exact (mem_compl.mp (mem_coe.mp (f' ⟨u, huv_ne⟩).2))
          (mem_filter.mpr ⟨mem_univ y, not_lt.mp hle⟩)
      let img : Finset V := univ.image (fun x : W' ↦ (f' x).1)
      have himg_card : #img ≤ m + 1 := card_image_le.trans (by rw [card_univ, hm'])
      have hnb_card : #(G.neighborFinset y) = G.degree y := G.card_neighborFinset_eq_degree y
      obtain ⟨z, hz_nb, hz_not_img⟩ : ∃ z ∈ G.neighborFinset y, z ∉ img :=
        exists_mem_notMem_of_card_lt_card (by omega)
      have hyz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).mp hz_nb
      let f : W → V := fun x ↦ if hx : x = v then z else (f' ⟨x, hx⟩).1
      refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, fun a b hab ↦ ?_⟩⟩
      · by_cases ha : a = v <;> by_cases hb : b = v
        · exact absurd (ha.trans hb.symm) hab.ne
        · have hbu : b = u := hu_uniq b (ha ▸ hab)
          have hfa : f a = z := by simp [f, ha]
          have hfb : f b = y := by subst hbu; simp only [f, huv_ne, ↓reduceDIte, y]
          rw [hfa, hfb]; exact hyz.symm
        · have hau : a = u := hu_uniq a (hb ▸ hab.symm)
          have hfa : f a = y := by subst hau; simp only [f, huv_ne, ↓reduceDIte, y]
          have hfb : f b = z := by simp [f, hb]
          rw [hfa, hfb]; exact hyz
        · simp only [f, ha, hb, ↓reduceDIte]
          have hab' : T'.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
          exact f'.toHom.map_adj hab'
      · by_cases ha : a = v <;> by_cases hb : b = v
        · exact ha.trans hb.symm
        · change f a = f b at hab
          have hfa : f a = z := by simp [f, ha]
          have hfb : f b = (f' ⟨b, hb⟩).1 := by simp [f, hb]
          rw [hfa, hfb] at hab
          exact absurd (hab ▸ mem_image_of_mem _ (mem_univ (⟨b, hb⟩ : W'))) hz_not_img
        · change f a = f b at hab
          have hfa : f a = (f' ⟨a, ha⟩).1 := by simp [f, ha]
          have hfb : f b = z := by simp [f, hb]
          rw [hfa, hfb] at hab
          exact absurd (hab.symm ▸ mem_image_of_mem _ (mem_univ (⟨a, ha⟩ : W'))) hz_not_img
        · change f a = f b at hab
          have hfa : f a = (f' ⟨a, ha⟩).1 := by simp [f, ha]
          have hfb : f b = (f' ⟨b, hb⟩).1 := by simp [f, hb]
          rw [hfa, hfb] at hab
          exact congrArg Subtype.val (f'.injective (Subtype.ext hab))

/-- Every finite tree $T$ admits an average-degree threshold $d_0(T)$ such that every finite
nonempty simple graph $G$ of average degree $2|E(G)|/|V(G)| \ge d_0(T)$ contains a copy of $T$. -/
theorem exists_avgDegree_threshold_isContained.{u, v} {W : Type u} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) :
    ∃ d₀ : ℝ, ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      d₀ ≤ (2 * (#G.edgeFinset : ℝ)) / (Fintype.card V : ℝ) → T ⊑ G := by
  cases nonempty_fintype W
  exact ⟨((2 * Fintype.card W ^ 2 : ℕ) : ℝ),
    fun {V} _ _ G _ hdeg ↦ isContained_by_card_induction (Fintype.card W) rfl hT G hdeg⟩

end TreeAvgDegree

end Papers.arxiv_0803_3840
