module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Set families with a forbidden
   subposet", arXiv:0803.3840, https://arxiv.org/abs/0803.3840. Original paper copyright (c)
   2008 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0803_3840.TreePosetBasic

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Leaf-Interval Removal in Saturated Tree-Hasse Posets

This module formalizes the leaf-interval removal lemma and lower-leaf attachment API for saturated
finite posets whose Hasse diagram is a tree, following Boris Bukh, *Set families with a forbidden
subposet* (`arXiv:0803.3840v2`).

## Main declarations

- `Papers.«arxiv-0803.3840».IsLowerLeafInterval`: structured predicate capturing a lower leaf
  interval `(v, I, u)` in a finite poset `P` whose complement `P \ I` remains a saturated
  tree-Hasse poset of the same height `Order.posetDepth P`.
- `Papers.«arxiv-0803.3840».isLowerLeafInterval_def`,
  `Papers.«arxiv-0803.3840».isLowerLeafInterval_iff`: definitional API for `IsLowerLeafInterval`.
- `Papers.«arxiv-0803.3840».exists_lowerLeafInterval_or_dual`: every non-chain saturated finite
  tree-Hasse poset of height at least `2` admits a lower leaf interval in either `P` or `Pᵒᵈ`.
- `Papers.«arxiv-0803.3840».exists_leaf_interval_sdiff_saturated`: existence of a leaf `v` of
  `H(P)` and an interval `I` of cardinality at most `Order.posetDepth P - 1` containing `v` such
  that `P \ I` is saturated of the same height and has tree Hasse diagram.
- `Papers.«arxiv-0803.3840».isLowerLeafInterval_maximal_chain_split`: splitting a maximal chain of
  `P \ I` passing through the attachment `u` into its upper and lower segments of cardinalities
  `Order.posetDepth P - #I` and `#I`.

## Source correspondence

From `treeposetturan.tex`:

- Lemma 6 (lines 366–421):
  `Papers.«arxiv-0803.3840».exists_leaf_interval_sdiff_saturated` and its structured lower-leaf
  refinement `Papers.«arxiv-0803.3840».exists_lowerLeafInterval_or_dual`.
-/

public section

namespace Papers.arxiv_0803_3840

open Finset

/-! ### Part 1: Lower leaf-interval predicate and maximal-chain splitting -/

/-- A lower leaf-interval decomposition `(v, I, u)` of a finite poset `P`: `v ∈ I` is a leaf of
`H(P)`, `I` is a chain interval `[v, m]` with `1 ≤ #I ≤ Order.posetDepth P - 1`, `u ∉ I` is its
unique upper attachment in `P \ I` (so for every `x ∈ I` and `w ∉ I`, `¬ w ≤ x` and
`x ≤ w ↔ u ≤ w`), and `P \ I` is a saturated poset of the same height whose Hasse diagram is a
tree. -/
def IsLowerLeafInterval {P : Type*} [PartialOrder P] [Fintype P]
    (v : P) (I : Finset P) (u : P) : Prop :=
  let _ := Classical.decEq P
  v ∈ I ∧
  IsChain (· ≤ ·) (I : Set P) ∧
  (∃ m ∈ I, (I : Set P) = Set.Icc v m) ∧
  (∃! w : P, (SimpleGraph.hasse P).Adj v w) ∧
  #I ≤ Order.posetDepth P - 1 ∧
  u ∉ I ∧
  (∀ x ∈ I, ∀ w : P, w ∉ I → ¬ (w ≤ x) ∧ (x ≤ w ↔ u ≤ w)) ∧
  (SimpleGraph.hasse {x : P // x ∉ I}).IsTree ∧
  IsChainSaturated {x : P // x ∉ I} ∧
  Order.posetDepth {x : P // x ∉ I} = Order.posetDepth P

/-- Definitional unfolding of `IsLowerLeafInterval`. -/
theorem isLowerLeafInterval_def {P : Type*} [PartialOrder P] [Fintype P]
    (v : P) (I : Finset P) (u : P) :
    let _ := Classical.decEq P
    IsLowerLeafInterval v I u =
      (v ∈ I ∧
      IsChain (· ≤ ·) (I : Set P) ∧
      (∃ m ∈ I, (I : Set P) = Set.Icc v m) ∧
      (∃! w : P, (SimpleGraph.hasse P).Adj v w) ∧
      #I ≤ Order.posetDepth P - 1 ∧
      u ∉ I ∧
      (∀ x ∈ I, ∀ w : P, w ∉ I → ¬ (w ≤ x) ∧ (x ≤ w ↔ u ≤ w)) ∧
      (SimpleGraph.hasse {x : P // x ∉ I}).IsTree ∧
      IsChainSaturated {x : P // x ∉ I} ∧
      Order.posetDepth {x : P // x ∉ I} = Order.posetDepth P) := by
  rfl

/-- Characterization of `IsLowerLeafInterval`. -/
@[simp]
theorem isLowerLeafInterval_iff {P : Type*} [PartialOrder P] [Fintype P]
    {v : P} {I : Finset P} {u : P} :
    let _ := Classical.decEq P
    IsLowerLeafInterval v I u ↔
      v ∈ I ∧
      IsChain (· ≤ ·) (I : Set P) ∧
      (∃ m ∈ I, (I : Set P) = Set.Icc v m) ∧
      (∃! w : P, (SimpleGraph.hasse P).Adj v w) ∧
      #I ≤ Order.posetDepth P - 1 ∧
      u ∉ I ∧
      (∀ x ∈ I, ∀ w : P, w ∉ I → ¬ (w ≤ x) ∧ (x ≤ w ↔ u ≤ w)) ∧
      (SimpleGraph.hasse {x : P // x ∉ I}).IsTree ∧
      IsChainSaturated {x : P // x ∉ I} ∧
      Order.posetDepth {x : P // x ∉ I} = Order.posetDepth P := by
  rfl

/-- If `(v, I, u)` is a lower leaf-interval of a saturated finite poset `P`, and `C'` is any
maximal chain of `{x : P // x ∉ I}` containing `⟨u, hu⟩`, then the upper segment
`C'₊ = {w ∈ C' | u ≤ w.1}` has cardinality `Order.posetDepth P - #I`, the lower segment
`C'₋ = {w ∈ C' | w.1 < u}` has cardinality `#I`, and `I ∪ C'₊.image Subtype.val` is a maximal
chain of `P` of cardinality `Order.posetDepth P`. -/
theorem isLowerLeafInterval_maximal_chain_split {P : Type*} [PartialOrder P] [Fintype P]
    {v : P} {I : Finset P} {u : P}
    (hI : IsLowerLeafInterval v I u) (hsat : IsChainSaturated P)
    {C' : Finset {x : P // x ∉ I}}
    (hC'_max : Maximal (fun S : Finset {x : P // x ∉ I} ↦
      IsChain (· ≤ ·) (S : Set {x : P // x ∉ I})) C')
    (huC' : (⟨u, (isLowerLeafInterval_iff.mp hI).2.2.2.2.2.1⟩ : {x : P // x ∉ I}) ∈ C') :
    let _ := Classical.decEq P
    let _ := Classical.decRel (· ≤ · : P → P → Prop)
    let _ := Classical.decRel (· < · : P → P → Prop)
    #(C'.filter fun w ↦ u ≤ w.1) = Order.posetDepth P - #I ∧
    #(C'.filter fun w ↦ w.1 < u) = #I ∧
    Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P))
      (I ∪ (C'.filter fun w ↦ u ≤ w.1).map (Function.Embedding.subtype _)) := by
  classical
  rcases isLowerLeafInterval_iff.mp hI with
    ⟨hvI, hI_ch, _, _, hI_card, huI, hI_comp, _, hsub_sat, hsub_depth⟩
  set Cpos : Finset {x : P // x ∉ I} := C'.filter fun w ↦ u ≤ w.1
  set Cneg : Finset {x : P // x ∉ I} := C'.filter fun w ↦ w.1 < u
  set M : Finset P := I ∪ Cpos.map (Function.Embedding.subtype _)
  have hdisj : Disjoint I (Cpos.map (Function.Embedding.subtype _)) :=
    Finset.disjoint_left.mpr fun x hxI hxM ↦ by
      obtain ⟨w, _, rfl⟩ := mem_map.mp hxM; exact w.2 hxI
  have hM_ch : IsChain (· ≤ ·) (M : Set P) := by
    intro x hx y hy hxy
    simp only [M, mem_coe, mem_union, mem_map, Function.Embedding.coe_subtype] at hx hy
    rcases hx with hxI | ⟨wx, hwx, rfl⟩
    · rcases hy with hyI | ⟨wy, hwy, rfl⟩
      · exact hI_ch hxI hyI hxy
      · exact Or.inl ((hI_comp x hxI wy.1 wy.2).2.mpr (mem_filter.mp hwy).2)
    · rcases hy with hyI | ⟨wy, hwy, rfl⟩
      · exact Or.inr ((hI_comp y hyI wx.1 wx.2).2.mpr (mem_filter.mp hwx).2)
      · exact hC'_max.1 (mem_filter.mp hwx).1 (mem_filter.mp hwy).1
          (fun h ↦ hxy (congrArg Subtype.val h))
  have hM_max : Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) M := by
    refine ⟨hM_ch, fun D hD hMD z hzD ↦ ?_⟩
    by_cases hzI : z ∈ I
    · exact mem_union_left _ hzI
    · have huz : u ≤ z := by
        rcases hD (hMD (mem_union_left _ hvI)) hzD (fun h ↦ hzI (h ▸ hvI)) with hvz | hzv
        · exact (hI_comp v hvI z hzI).2.mp hvz
        · exact ((hI_comp v hvI z hzI).1 hzv).elim
      have hins_ch : IsChain (· ≤ ·)
          ((insert (⟨z, hzI⟩ : {x : P // x ∉ I}) C' : Finset {x : P // x ∉ I}) :
            Set {x : P // x ∉ I}) := by
        rw [coe_insert]
        refine hC'_max.1.insert fun b hbC hne ↦ ?_
        by_cases hbu : u ≤ b.1
        · exact (hD (hMD (mem_union_right _ (mem_map.mpr
            ⟨b, mem_filter.mpr ⟨hbC, hbu⟩, rfl⟩))) hzD (fun h ↦ hne (Subtype.ext h.symm))).symm
        · have hbu_le : b.1 ≤ u := by
            have hne' : b ≠ ⟨u, huI⟩ := fun h ↦ hbu (by rw [h])
            exact (hC'_max.1 hbC huC' hne').resolve_right hbu
          exact Or.inr (hbu_le.trans huz)
      have hzC' : (⟨z, hzI⟩ : {x : P // x ∉ I}) ∈ C' :=
        hC'_max.2 hins_ch (subset_insert _ _) (mem_insert_self _ _)
      exact mem_union_right _ (mem_map.mpr ⟨⟨z, hzI⟩, mem_filter.mpr ⟨hzC', huz⟩, rfl⟩)
  have hM_card : #M = Order.posetDepth P := isChainSaturated_iff.mp hsat M hM_max
  have hM_sum : #M = #I + #Cpos := by rw [card_union_of_disjoint hdisj, card_map]
  have hC'_part : C' = Cpos ∪ Cneg := by
    ext w
    simp only [Cpos, Cneg, mem_union, mem_filter]
    refine ⟨fun hw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases hwu : u ≤ w.1
    · exact Or.inl ⟨hw, hwu⟩
    · have hne : w ≠ ⟨u, huI⟩ := fun h ↦ hwu (by rw [h])
      have hle : w.1 ≤ u := (hC'_max.1 hw huC' hne).resolve_right hwu
      exact Or.inr ⟨hw, lt_of_le_of_ne hle (fun h ↦ hne (Subtype.ext h))⟩
  have hC'_disj : Disjoint Cpos Cneg :=
    Finset.disjoint_left.mpr fun w h1 h2 ↦ not_lt_of_ge (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hC'_card : #C' = Order.posetDepth P := by
    rw [isChainSaturated_iff.mp hsub_sat C' hC'_max, hsub_depth]
  have hC'_sum : #C' = #Cpos + #Cneg := by
    conv_lhs => rw [hC'_part]
    exact card_union_of_disjoint hC'_disj
  have hI_le : #I ≤ Order.posetDepth P := le_trans hI_card (Nat.sub_le _ _)
  have hCpos_eq : #Cpos = Order.posetDepth P - #I := by omega
  have hCneg_eq : #Cneg = #I := by omega
  exact ⟨hCpos_eq, hCneg_eq, hM_max⟩

/-! ### Part 2: Ascending and descending Hasse walks in tree-Hasse posets -/

section HasseWalks

/-- A walk in the Hasse diagram is ascending if every step is an upward covering relation. -/
private def IsAscWalk {P : Type*} [PartialOrder P] :
    ∀ {x y : P}, (SimpleGraph.hasse P).Walk x y → Prop
  | _, _, .nil => True
  | _, _, .cons (u := u) (v := v) _ q => u ⋖ v ∧ IsAscWalk q

/-- A walk in the Hasse diagram is descending if every step is a downward covering relation. -/
private def IsDescWalk {P : Type*} [PartialOrder P] :
    ∀ {x y : P}, (SimpleGraph.hasse P).Walk x y → Prop
  | _, _, .nil => True
  | _, _, .cons (u := u) (v := v) _ q => v ⋖ u ∧ IsDescWalk q

private lemma isAscWalk_le {P : Type*} [PartialOrder P] :
    ∀ {x y : P} {p : (SimpleGraph.hasse P).Walk x y}, IsAscWalk p → x ≤ y
  | _, _, .nil, _ => le_rfl
  | _, _, .cons _ _, h => h.1.le.trans (isAscWalk_le h.2)

private lemma isAscWalk_mem_support_le {P : Type*} [PartialOrder P] :
    ∀ {x y : P} {p : (SimpleGraph.hasse P).Walk x y},
      IsAscWalk p → ∀ z ∈ p.support, x ≤ z ∧ z ≤ y
  | _, _, .nil, _, z, hz => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ⟨le_rfl, le_rfl⟩
  | _, _, .cons _ q, h, z, hz => by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨le_rfl, h.1.le.trans (isAscWalk_le h.2)⟩
    · obtain ⟨h1, h2⟩ := isAscWalk_mem_support_le h.2 z hz'
      exact ⟨h.1.le.trans h1, h2⟩

private lemma isAscWalk_isPath {P : Type*} [PartialOrder P] :
    ∀ {x y : P} {p : (SimpleGraph.hasse P).Walk x y}, IsAscWalk p → p.IsPath
  | _, _, .nil, _ => SimpleGraph.Walk.IsPath.nil
  | _, _, .cons _ _, h =>
    (isAscWalk_isPath h.2).cons fun hu ↦
      not_lt_of_ge (isAscWalk_mem_support_le h.2 _ hu).1 h.1.lt

private lemma isAscWalk_append_iff {P : Type*} [PartialOrder P] :
    ∀ {x y z : P} {p : (SimpleGraph.hasse P).Walk x y} {q : (SimpleGraph.hasse P).Walk y z},
      IsAscWalk (p.append q) ↔ IsAscWalk p ∧ IsAscWalk q
  | _, _, _, .nil, _ => by simp [IsAscWalk]
  | _, _, _, .cons _ _, _ => by
    simp only [SimpleGraph.Walk.cons_append, IsAscWalk, isAscWalk_append_iff, and_assoc]

private lemma isDescWalk_append_iff {P : Type*} [PartialOrder P] :
    ∀ {x y z : P} {p : (SimpleGraph.hasse P).Walk x y} {q : (SimpleGraph.hasse P).Walk y z},
      IsDescWalk (p.append q) ↔ IsDescWalk p ∧ IsDescWalk q
  | _, _, _, .nil, _ => by simp [IsDescWalk]
  | _, _, _, .cons _ _, _ => by
    simp only [SimpleGraph.Walk.cons_append, IsDescWalk, isDescWalk_append_iff, and_assoc]

private lemma isAscWalk_concat {P : Type*} [PartialOrder P] {x y z : P}
    {p : (SimpleGraph.hasse P).Walk x y} (hp : IsAscWalk p)
    {h : (SimpleGraph.hasse P).Adj y z} (hcov : y ⋖ z) : IsAscWalk (p.concat h) := by
  rw [SimpleGraph.Walk.concat_eq_append, isAscWalk_append_iff]
  exact ⟨hp, hcov, trivial⟩

private lemma isAscWalk_reverse {P : Type*} [PartialOrder P] :
    ∀ {x y : P} {p : (SimpleGraph.hasse P).Walk x y}, IsAscWalk p → IsDescWalk p.reverse
  | _, _, .nil, _ => trivial
  | _, _, .cons _ _, h => by
    rw [SimpleGraph.Walk.reverse_cons, isDescWalk_append_iff]
    exact ⟨isAscWalk_reverse h.2, h.1, trivial⟩

private lemma isChain_support_of_isAscWalk {P : Type*} [PartialOrder P] :
    ∀ {x y : P} {p : (SimpleGraph.hasse P).Walk x y},
      IsAscWalk p → IsChain (· ≤ ·) {z : P | z ∈ p.support}
  | _, _, .nil, _ => fun _ ha _ hb hab ↦ by
    have ha' : _ = _ := List.mem_singleton.mp ha
    have hb' : _ = _ := List.mem_singleton.mp hb
    exact (hab (ha'.trans hb'.symm)).elim
  | _, _, .cons _ _, h => fun a ha b hb hab ↦ by
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact Or.inl (h.1.le.trans (isAscWalk_mem_support_le h.2 b hb').1)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr (h.1.le.trans (isAscWalk_mem_support_le h.2 a ha').1)
      · exact isChain_support_of_isAscWalk h.2 ha' hb' hab

private lemma exists_isAscWalk_of_le {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (hxy : x ≤ y) : ∃ p : (SimpleGraph.hasse P).Walk x y, IsAscWalk p := by
  classical
  cases nonempty_fintype P
  suffices ∀ n : ℕ, ∀ a b : P, a ≤ b →
      #(univ.filter fun z : P ↦ a ≤ z ∧ z ≤ b) ≤ n →
      ∃ p : (SimpleGraph.hasse P).Walk a b, IsAscWalk p from
    this (Fintype.card P) x y hxy (card_le_univ _)
  intro n
  induction n with
  | zero =>
    intro a b hab hcard
    have hpos : 0 < #(univ.filter fun z : P ↦ a ≤ z ∧ z ≤ b) :=
      card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, le_rfl, hab⟩⟩
    omega
  | succ n ih =>
    intro a b hab hcard
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨.nil, trivial⟩
    · by_cases hcov : a ⋖ b
      · exact ⟨.cons (SimpleGraph.hasse_adj.mpr (Or.inl hcov)) .nil, hcov, trivial⟩
      · have hnot : ¬ ∀ c : P, a < c → ¬ c < b := fun h ↦ hcov ⟨hlt, h⟩
        push Not at hnot
        obtain ⟨c, hac, hcb⟩ := hnot
        have hlt1 : #(univ.filter fun z : P ↦ a ≤ z ∧ z ≤ c) <
            #(univ.filter fun z : P ↦ a ≤ z ∧ z ≤ b) :=
          card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
            ⟨fun z hz ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1,
              (mem_filter.mp hz).2.2.trans hcb.le⟩, fun hEq ↦ by
              have hb : b ∈ univ.filter fun z : P ↦ a ≤ z ∧ z ≤ c :=
                hEq ▸ mem_filter.mpr ⟨mem_univ _, hab, le_rfl⟩
              exact not_lt_of_ge (mem_filter.mp hb).2.2 hcb⟩
        have hlt2 : #(univ.filter fun z : P ↦ c ≤ z ∧ z ≤ b) <
            #(univ.filter fun z : P ↦ a ≤ z ∧ z ≤ b) :=
          card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
            ⟨fun z hz ↦ mem_filter.mpr ⟨mem_univ _, hac.le.trans (mem_filter.mp hz).2.1,
              (mem_filter.mp hz).2.2⟩, fun hEq ↦ by
              have ha : a ∈ univ.filter fun z : P ↦ c ≤ z ∧ z ≤ b :=
                hEq ▸ mem_filter.mpr ⟨mem_univ _, le_rfl, hab⟩
              exact not_lt_of_ge (mem_filter.mp ha).2.1 hac⟩
        obtain ⟨p₁, hp₁⟩ := ih a c hac.le (by omega)
        obtain ⟨p₂, hp₂⟩ := ih c b hcb.le (by omega)
        exact ⟨p₁.append p₂, isAscWalk_append_iff.mpr ⟨hp₁, hp₂⟩⟩

private lemma isAscWalk_of_isPath_of_le {P : Type*} [PartialOrder P] [Finite P]
    (htree : (SimpleGraph.hasse P).IsTree) {x y : P} {p : (SimpleGraph.hasse P).Walk x y}
    (hp : p.IsPath) (hxy : x ≤ y) : IsAscWalk p := by
  obtain ⟨q, hq⟩ := exists_isAscWalk_of_le hxy
  have hpq : p = q := congrArg Subtype.val <|
    (htree.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ ⟨q, isAscWalk_isPath hq⟩
  exact hpq ▸ hq

private lemma isDescWalk_of_isPath_of_ge {P : Type*} [PartialOrder P] [Finite P]
    (htree : (SimpleGraph.hasse P).IsTree) {x y : P} {p : (SimpleGraph.hasse P).Walk x y}
    (hp : p.IsPath) (hyx : y ≤ x) : IsDescWalk p := by
  simpa using isAscWalk_reverse (isAscWalk_of_isPath_of_le htree hp.reverse hyx)

private lemma mem_Icc_iff_mem_support_of_isAscWalk {P : Type*} [PartialOrder P] [Finite P]
    (htree : (SimpleGraph.hasse P).IsTree) {x y : P} {p : (SimpleGraph.hasse P).Walk x y}
    (hp : IsAscWalk p) (z : P) : z ∈ Set.Icc x y ↔ z ∈ p.support := by
  refine ⟨fun ⟨hxz, hzy⟩ ↦ ?_, fun hz ↦ isAscWalk_mem_support_le hp z hz⟩
  obtain ⟨q₁, hq₁⟩ := exists_isAscWalk_of_le hxz
  obtain ⟨q₂, hq₂⟩ := exists_isAscWalk_of_le hzy
  have hq : IsAscWalk (q₁.append q₂) := isAscWalk_append_iff.mpr ⟨hq₁, hq₂⟩
  have hpq : p = q₁.append q₂ := congrArg Subtype.val <|
    (htree.isAcyclic.subsingleton_path x y).elim ⟨p, isAscWalk_isPath hp⟩ ⟨_, isAscWalk_isPath hq⟩
  rw [hpq]
  exact SimpleGraph.Walk.support_subset_support_append_right q₁ q₂ q₂.start_mem_support

private lemma isChain_Icc_of_hasse_isTree {P : Type*} [PartialOrder P] [Finite P]
    (htree : (SimpleGraph.hasse P).IsTree) {x y : P} (hxy : x ≤ y) :
    IsChain (· ≤ ·) (Set.Icc x y) := by
  obtain ⟨p, hp⟩ := exists_isAscWalk_of_le hxy
  have hEq : Set.Icc x y = {z : P | z ∈ p.support} :=
    Set.ext fun z ↦ mem_Icc_iff_mem_support_of_isAscWalk htree hp z
  exact hEq ▸ isChain_support_of_isAscWalk hp

private lemma incomparable_of_path_peak {P : Type*} [PartialOrder P] [Finite P]
    (htree : (SimpleGraph.hasse P).IsTree) {x y a c₁ c₂ : P}
    {p₁ : (SimpleGraph.hasse P).Walk x c₁} {p₂ : (SimpleGraph.hasse P).Walk c₂ y}
    {h₁ : (SimpleGraph.hasse P).Adj c₁ a} {h₂ : (SimpleGraph.hasse P).Adj a c₂}
    (hp : (p₁.append (.cons h₁ (.cons h₂ p₂))).IsPath)
    (hc₁ : a ⋖ c₁) (hc₂ : a ⋖ c₂) : ¬ (x ≤ y) ∧ ¬ (y ≤ x) :=
  ⟨fun hxy ↦
      lt_asymm hc₁.lt (isAscWalk_append_iff.mp (isAscWalk_of_isPath_of_le htree hp hxy)).2.1.lt,
   fun hyx ↦
      lt_asymm hc₂.lt (isDescWalk_append_iff.mp (isDescWalk_of_isPath_of_ge htree hp hyx)).2.2.1.lt⟩

end HasseWalks

/-! ### Part 3: Tree distance and leaf extraction in away-closed subsets -/

section TreeLeaves

private noncomputable def treePath {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (a b : V) :
    G.Walk a b :=
  (hT.existsUnique_path a b).choose

private lemma treePath_isPath {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (a b : V) :
    (treePath hT a b).IsPath :=
  (hT.existsUnique_path a b).choose_spec.1

private lemma treePath_eq_of_isPath {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) : p = treePath hT a b :=
  (hT.existsUnique_path a b).choose_spec.2 p hp

private lemma dist_eq_treePath_length {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (a b : V) :
    G.dist a b = (treePath hT a b).length := by
  obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist a b
  rw [← hp_len, treePath_eq_of_isPath hT hp_path]

private lemma treePath_concat_of_dist_succ {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {a x y : V} (hadj : G.Adj x y) (hdist : G.dist a y = G.dist a x + 1) :
    treePath hT a y = (treePath hT a x).concat hadj := by
  classical
  have hy_not_mem : y ∉ (treePath hT a x).support := by
    intro hy
    have hle := SimpleGraph.Walk.length_takeUntil_le_length (treePath hT a x) hy
    have hEq := treePath_eq_of_isPath hT ((treePath_isPath hT a x).takeUntil hy)
    rw [dist_eq_treePath_length hT, dist_eq_treePath_length hT, ← hEq] at hdist
    omega
  exact (treePath_eq_of_isPath hT ((treePath_isPath hT a x).concat hy_not_mem hadj)).symm

/-- In a finite tree rooted at `a`, any nonempty subset `S` not containing `a` that is closed under
stepping strictly away from `a` contains a leaf of the tree. -/
private lemma exists_leaf_in_away_closed {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) (a : V) (S : Finset V) (hS_ne : S.Nonempty) (haS : a ∉ S)
    (hclosed : ∀ x ∈ S, ∀ y : V, G.Adj x y → G.dist a y = G.dist a x + 1 → y ∈ S) :
    ∃ z ∈ S, ∃! w : V, G.Adj z w := by
  obtain ⟨z, hzS, hz_max⟩ := S.exists_max_image (fun x ↦ G.dist a x) hS_ne
  have hza : z ≠ a := fun h ↦ haS (h ▸ hzS)
  have hp_len : 0 < (treePath hT a z).length := by
    rw [← dist_eq_treePath_length hT]
    exact hT.connected.pos_dist_of_ne hza.symm
  have hp_not_nil : ¬ (treePath hT a z).Nil := fun hnil ↦ by
    have := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
    omega
  refine ⟨z, hzS, (treePath hT a z).penultimate, (SimpleGraph.Walk.adj_penultimate hp_not_nil).symm,
    fun w hzw ↦ ?_⟩
  rcases hT.dist_eq_dist_add_one_of_adj a hzw with hlt | hgt
  · have hcat := treePath_concat_of_dist_succ hT hzw.symm hlt
    have hpen : (treePath hT a z).penultimate = w := by
      rw [hcat, SimpleGraph.Walk.penultimate_concat]
    exact hpen.symm
  · have hle := hz_max w (hclosed z hzS w hzw hgt)
    omega

end TreeLeaves

/-! ### Part 4: Comparability graph, leaves, and `2 ≤ pdist` -/

section ComparabilityGraph

private def compGraph (P : Type*) [PartialOrder P] : SimpleGraph P where
  Adj x y := x < y ∨ y < x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ h.elim (lt_irrefl x) (lt_irrefl x)⟩

private lemma compGraph_adj {P : Type*} [PartialOrder P] {x y : P} :
    (compGraph P).Adj x y ↔ x < y ∨ y < x :=
  Iff.rfl

private lemma hasse_le_compGraph (P : Type*) [PartialOrder P] :
    SimpleGraph.hasse P ≤ compGraph P :=
  fun _ _ h ↦ compGraph_adj.mpr ((SimpleGraph.hasse_adj.mp h).imp CovBy.lt CovBy.lt)

private lemma compGraph_connected_of_hasse_isTree {P : Type*} [PartialOrder P]
    (htree : (SimpleGraph.hasse P).IsTree) : (compGraph P).Connected :=
  htree.connected.mono (hasse_le_compGraph P)

private def IsLeaf (P : Type*) [PartialOrder P] (v : P) : Prop :=
  ∃! w : P, (SimpleGraph.hasse P).Adj v w

private lemma isLeaf_iff_degree_eq_one {P : Type*} [PartialOrder P] (v : P)
    [Fintype ((SimpleGraph.hasse P).neighborSet v)] :
    IsLeaf P v ↔ (SimpleGraph.hasse P).degree v = 1 := by
  classical
  rw [IsLeaf, SimpleGraph.degree, Finset.card_eq_one]
  refine ⟨fun ⟨w, hw, huniq⟩ ↦ ⟨w, ?_⟩, fun ⟨w, hEq⟩ ↦ ⟨w, ?_, ?_⟩⟩
  · ext u
    simp only [SimpleGraph.mem_neighborFinset, mem_singleton]
    exact ⟨fun h ↦ huniq u h, fun h ↦ h ▸ hw⟩
  · exact (SimpleGraph.mem_neighborFinset _ _ _).mp (hEq ▸ mem_singleton_self w)
  · intro u hu
    have h := (SimpleGraph.mem_neighborFinset _ _ _).mpr hu
    rw [hEq, mem_singleton] at h
    exact h

private lemma isLeaf_dual_iff {P : Type*} [PartialOrder P] (v : P) :
    IsLeaf Pᵒᵈ (OrderDual.toDual v) ↔ IsLeaf P v :=
  ⟨fun ⟨w, hw, huniq⟩ ↦ ⟨OrderDual.ofDual w, SimpleGraph.hasseDualIso.map_rel_iff.mp hw,
    fun u hu ↦ congrArg OrderDual.ofDual
      (huniq (OrderDual.toDual u) (SimpleGraph.hasseDualIso.map_rel_iff.mpr hu))⟩,
   fun ⟨w, hw, huniq⟩ ↦ ⟨OrderDual.toDual w, SimpleGraph.hasseDualIso.map_rel_iff.mpr hw,
    fun u hu ↦ congrArg OrderDual.toDual
      (huniq (OrderDual.ofDual u) (SimpleGraph.hasseDualIso.map_rel_iff.mp hu))⟩⟩

private def compGraphDualIso (P : Type*) [PartialOrder P] : compGraph P ≃g compGraph Pᵒᵈ where
  toEquiv := OrderDual.toDual
  map_rel_iff' := by
    intro a b
    simp only [compGraph_adj, OrderDual.toDual_lt_toDual, or_comm]

private lemma compGraph_dist_dual {P : Type*} [PartialOrder P] (x y : P) :
    (compGraph Pᵒᵈ).dist (OrderDual.toDual x) (OrderDual.toDual y) = (compGraph P).dist x y :=
  (compGraphDualIso P).dist_eq x y

private lemma covBy_dual_iff {P : Type*} [PartialOrder P] {a b : P} :
    OrderDual.toDual a ⋖ OrderDual.toDual b ↔ b ⋖ a :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun c hbc hca ↦ h2 (c := OrderDual.toDual c) hca hbc⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun c hac hcb ↦ h2 (c := OrderDual.ofDual c) hcb hac⟩⟩

private lemma not_lt_of_leaf_covBy {P : Type*} [PartialOrder P] [Finite P]
    {v : P} (hmin : ∀ w : P, (SimpleGraph.hasse P).Adj v w → v ⋖ w)
    {x : P} : ¬ (x < v) := by
  intro hxv
  obtain ⟨p, hp⟩ := exists_isAscWalk_of_le hxv.le
  cases hrev : p.reverse with
  | nil => exact lt_irrefl _ hxv
  | cons hadj q =>
    have hdesc : IsDescWalk (SimpleGraph.Walk.cons hadj q) := hrev ▸ isAscWalk_reverse hp
    exact lt_asymm (hmin _ hadj).lt hdesc.1.lt

private lemma leaf_not_between {P : Type*} [PartialOrder P] [Finite P]
    {l₁ l₂ l₃ : P} (hl₂ : IsLeaf P l₂) (h12 : l₁ < l₂) (h23 : l₂ < l₃) : False := by
  obtain ⟨w, _, huniq⟩ := hl₂
  obtain ⟨p₁, hp₁⟩ := exists_isAscWalk_of_le h12.le
  obtain ⟨p₂, hp₂⟩ := exists_isAscWalk_of_le h23.le
  have hw_lt : w < l₂ := by
    cases hrev : p₁.reverse with
    | nil => exact (lt_irrefl _ h12).elim
    | cons hadj q =>
      have hdesc : IsDescWalk (SimpleGraph.Walk.cons hadj q) := hrev ▸ isAscWalk_reverse hp₁
      exact (huniq _ hadj) ▸ hdesc.1.lt
  have hl₂_lt : l₂ < w := by
    cases hp₂_eq : p₂ with
    | nil => exact (lt_irrefl _ h23).elim
    | cons hadj q =>
      have hasc : IsAscWalk (SimpleGraph.Walk.cons hadj q) := hp₂_eq ▸ hp₂
      exact (huniq _ hadj) ▸ hasc.1.lt
  exact lt_asymm hw_lt hl₂_lt

private lemma two_le_max_leaf_pdist {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hh : 2 ≤ Order.posetDepth P)
    (hnot : ¬ IsChain (· ≤ ·) (Set.univ : Set P))
    {v u : P} (hmax : ∀ v' u' : P, IsLeaf P v' → IsLeaf P u' →
      (compGraph P).dist v' u' ≤ (compGraph P).dist v u) :
    2 ≤ (compGraph P).dist v u := by
  classical
  by_contra hlt
  have hle1 : (compGraph P).dist v u ≤ 1 := by omega
  have hconn := compGraph_connected_of_hasse_isTree htree
  have hcardP : 2 ≤ Fintype.card P := hh.trans (Order.posetDepth_le_card P)
  have _ : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a₀, b₀, hab₀, ha₀_deg, hb₀_deg⟩ := htree.exists_ne_and_degree_eq_one
  have hcomp_leaves : ∀ x y : P, IsLeaf P x → IsLeaf P y → x ≤ y ∨ y ≤ x := by
    intro x y hx hy
    have hd : (compGraph P).dist x y ≤ 1 := (hmax x y hx hy).trans hle1
    rcases eq_or_ne x y with rfl | hne
    · exact Or.inl le_rfl
    · have hpos := hconn.pos_dist_of_ne hne
      have hd1 : (compGraph P).dist x y = 1 := by omega
      exact (compGraph_adj.mp (SimpleGraph.dist_eq_one_iff_adj.mp hd1)).imp le_of_lt le_of_lt
  -- Order the two distinct leaves as `a < b`.
  obtain ⟨a, b, hab_lt, ha_leaf, hb_leaf⟩ :
      ∃ a b : P, a < b ∧ IsLeaf P a ∧ IsLeaf P b := by
    have ha₀ := (isLeaf_iff_degree_eq_one a₀).mpr ha₀_deg
    have hb₀ := (isLeaf_iff_degree_eq_one b₀).mpr hb₀_deg
    rcases hcomp_leaves a₀ b₀ ha₀ hb₀ with h | h
    · exact ⟨a₀, b₀, lt_of_le_of_ne h hab₀, ha₀, hb₀⟩
    · exact ⟨b₀, a₀, lt_of_le_of_ne h hab₀.symm, hb₀, ha₀⟩
  have hleaf_eq : ∀ z : P, IsLeaf P z → z = a ∨ z = b := by
    intro z hz
    by_contra hne
    push Not at hne
    rcases hcomp_leaves z a hz ha_leaf with hza | haz
    · exact leaf_not_between ha_leaf (lt_of_le_of_ne hza hne.1) hab_lt
    · rcases hcomp_leaves z b hz hb_leaf with hzb | hbz
      · exact leaf_not_between hz (lt_of_le_of_ne haz hne.1.symm) (lt_of_le_of_ne hzb hne.2)
      · exact leaf_not_between hb_leaf hab_lt (lt_of_le_of_ne hbz hne.2.symm)
  set p := treePath htree a b
  have hsupp_all : ∀ x : P, x ∈ p.support := by
    by_contra hnot_all
    push Not at hnot_all
    set S : Finset P := univ.filter fun x : P ↦ x ∉ p.support
    obtain ⟨x₀, hx₀⟩ := hnot_all
    have haS : a ∉ S := fun h ↦ (mem_filter.mp h).2 p.start_mem_support
    have hclosed : ∀ x ∈ S, ∀ y : P, (SimpleGraph.hasse P).Adj x y →
        (SimpleGraph.hasse P).dist a y = (SimpleGraph.hasse P).dist a x + 1 → y ∈ S := by
      intro x hx y hxy hdist
      refine mem_filter.mpr ⟨mem_univ _, fun hy_supp ↦ ?_⟩
      have hcat := treePath_concat_of_dist_succ htree hxy hdist
      have hEq := treePath_eq_of_isPath htree ((treePath_isPath htree a b).takeUntil hy_supp)
      have hx_in : x ∈ (treePath htree a y).support := by
        rw [hcat]
        exact SimpleGraph.Walk.support_subset_support_concat _ _
          (treePath htree a x).end_mem_support
      rw [← hEq] at hx_in
      exact (mem_filter.mp hx).2 (SimpleGraph.Walk.support_takeUntil_subset_support p hy_supp hx_in)
    obtain ⟨z, hzS, hz_leaf⟩ :=
      exists_leaf_in_away_closed htree a S ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩ haS hclosed
    rcases hleaf_eq z hz_leaf with rfl | rfl
    · exact haS hzS
    · exact (mem_filter.mp hzS).2 p.end_mem_support
  apply hnot
  have hUniv_eq : (Set.univ : Set P) = {x : P | x ∈ p.support} :=
    Set.ext fun x ↦ by simp [hsupp_all x]
  rw [hUniv_eq]
  exact isChain_support_of_isAscWalk
    (isAscWalk_of_isPath_of_le htree (treePath_isPath htree a b) hab_lt.le)

end ComparabilityGraph

/-! ### Part 5: Single-bridge removal of a lower chain interval -/

section BridgeRemoval

private lemma walk_first_exit {V : Type*} {G : SimpleGraph V} {A : Set V} :
    ∀ {x y : V} (w : G.Walk x y), x ∈ A → y ∉ A →
      ∃ (u v : V) (hadj : G.Adj u v) (w₁ : G.Walk x u) (w₂ : G.Walk v y),
        u ∈ A ∧ v ∉ A ∧ w = w₁.append (.cons hadj w₂)
  | _, _, .nil, hx, hy => (hy hx).elim
  | _, _, .cons (v := z) hxz q, hx, hy => by
    classical
    by_cases hz : z ∈ A
    · obtain ⟨u, v, hadj, w₁, w₂, hu, hv, hq⟩ := walk_first_exit q hz hy
      exact ⟨u, v, hadj, .cons hxz w₁, w₂, hu, hv, by simp [hq]⟩
    · exact ⟨_, z, hxz, .nil, q, hx, hz, rfl⟩

private lemma hasse_walk_exit_bridge {P : Type*} [PartialOrder P]
    {I : Finset P} {m a : P}
    (hbridge : ∀ x ∈ I, ∀ y ∉ I, (SimpleGraph.hasse P).Adj x y → x = m ∧ y = a)
    {x y : P} (w : (SimpleGraph.hasse P).Walk x y) (hx : x ∈ I) (hy : y ∉ I) :
    ∃ (hadj : (SimpleGraph.hasse P).Adj m a)
      (w₁ : (SimpleGraph.hasse P).Walk x m) (w₂ : (SimpleGraph.hasse P).Walk a y),
      w = w₁.append (.cons hadj w₂) := by
  obtain ⟨u, v, hadj, w₁, w₂, hu, hv, hw⟩ := walk_first_exit (A := (I : Set P)) w hx hy
  obtain ⟨rfl, rfl⟩ := hbridge u hu v hv hadj
  exact ⟨hadj, w₁, w₂, hw⟩

private lemma bridge_comparability {P : Type*} [PartialOrder P] [Finite P]
    {I : Finset P} {m a : P} (hI_le : ∀ x ∈ I, x ≤ m) (hmacov : m ⋖ a)
    (hbridge : ∀ x ∈ I, ∀ y ∉ I, (SimpleGraph.hasse P).Adj x y → x = m ∧ y = a) :
    ∀ x ∈ I, ∀ w : P, w ∉ I → ¬ (w ≤ x) ∧ (x ≤ w ↔ a ≤ w) := by
  intro x hx w hw
  refine ⟨fun hwx ↦ ?_, fun hxw ↦ ?_, fun haw ↦ (hI_le x hx).trans (hmacov.le.trans haw)⟩
  · obtain ⟨p, hp⟩ := exists_isAscWalk_of_le hwx
    obtain ⟨hadj, w₁, w₂, hrev⟩ := hasse_walk_exit_bridge hbridge p.reverse hx hw
    have hdesc : IsDescWalk (w₁.append (.cons hadj w₂)) := hrev ▸ isAscWalk_reverse hp
    exact lt_asymm hmacov.lt (isDescWalk_append_iff.mp hdesc).2.1.lt
  · obtain ⟨p, hp⟩ := exists_isAscWalk_of_le hxw
    obtain ⟨hadj, w₁, w₂, hp_eq⟩ := hasse_walk_exit_bridge hbridge p hx hw
    have hasc : IsAscWalk (w₁.append (.cons hadj w₂)) := hp_eq ▸ hp
    exact isAscWalk_le (isAscWalk_append_iff.mp hasc).2.2

private lemma hasse_sdiff_eq_induce {P : Type*} [PartialOrder P]
    {I : Finset P} (hno_le : ∀ x ∈ I, ∀ w : P, w ∉ I → ¬ (w ≤ x)) :
    SimpleGraph.hasse {x : P // x ∉ I} = (SimpleGraph.hasse P).induce {x : P | x ∉ I} := by
  have hcov : ∀ x y : {x : P // x ∉ I}, x ⋖ y ↔ x.1 ⋖ y.1 := fun x y ↦
    ⟨fun ⟨hlt, hbet⟩ ↦ ⟨hlt, fun z hxz hzy ↦
      hbet (c := ⟨z, fun hz ↦ hno_le z hz x.1 x.2 hxz.le⟩) hxz hzy⟩,
     fun ⟨hlt, hbet⟩ ↦ ⟨hlt, fun z hxz hzy ↦ hbet hxz hzy⟩⟩
  ext x y
  simp only [SimpleGraph.hasse_adj, SimpleGraph.induce_adj, hcov]

private lemma hasse_sdiff_isTree_of_bridge {P : Type*} [PartialOrder P]
    (htree : (SimpleGraph.hasse P).IsTree) {I : Finset P} {m a : P} (haI : a ∉ I)
    (hbridge : ∀ x ∈ I, ∀ y ∉ I, (SimpleGraph.hasse P).Adj x y → x = m ∧ y = a)
    (hno_le : ∀ x ∈ I, ∀ w : P, w ∉ I → ¬ (w ≤ x)) :
    (SimpleGraph.hasse {x : P // x ∉ I}).IsTree := by
  classical
  rw [hasse_sdiff_eq_induce hno_le]
  have _ : Nonempty {x : P // x ∉ I} := ⟨⟨a, haI⟩⟩
  refine ⟨⟨fun x y ↦ ?_⟩, htree.isAcyclic.induce _⟩
  set p := treePath htree x.1 y.1
  have hp_out : ∀ z ∈ p.support, z ∉ I := by
    intro z hz hzI
    set q₁ := p.takeUntil z hz
    set q₂ := p.dropUntil z hz
    obtain ⟨_, _, _, hq₁⟩ := hasse_walk_exit_bridge hbridge q₁.reverse hzI x.2
    obtain ⟨_, _, _, hq₂⟩ := hasse_walk_exit_bridge hbridge q₂ hzI y.2
    have ha_q₁ : a ∈ q₁.support := by
      have hmem : a ∈ q₁.reverse.support := by
        rw [hq₁]
        exact SimpleGraph.Walk.support_subset_support_append_right _ _
          (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      simpa [SimpleGraph.Walk.support_reverse] using hmem
    have ha_q₂ : a ∈ q₂.support := by
      rw [hq₂]
      exact SimpleGraph.Walk.support_subset_support_append_right _ _
        (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
    have haz : a ≠ z := fun h ↦ haI (h ▸ hzI)
    have ha_tail : a ∈ q₂.support.tail := by
      cases hq₂_eq : q₂ with
      | nil =>
        rw [hq₂_eq, SimpleGraph.Walk.support_nil, List.mem_singleton] at ha_q₂
        exact (haz ha_q₂).elim
      | cons _ r =>
        rw [hq₂_eq, SimpleGraph.Walk.support_cons] at ha_q₂
        exact (List.mem_cons.mp ha_q₂).resolve_left haz
    have hnodup : (q₁.support ++ q₂.support.tail).Nodup := by
      rw [← SimpleGraph.Walk.support_append, SimpleGraph.Walk.take_spec p hz]
      exact (treePath_isPath htree x.1 y.1).support_nodup
    exact (List.nodup_append.mp hnodup).2.2 a ha_q₁ a ha_tail rfl
  exact ⟨p.induce {z : P | z ∉ I} hp_out⟩

end BridgeRemoval

/-! ### Part 6: Core construction for a minimal leaf in a maximum-`pdist` pair -/

section CoreConstruction

private lemma walk_snd_mem_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : p.snd ∈ p.support := by
  cases p with
  | nil => simp
  | cons _ q => simp [q.start_mem_support]

private lemma walk_penultimate_mem_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : p.penultimate ∈ p.support := by
  simp

private lemma three_le_degree_of_adj {V : Type*} {G : SimpleGraph V}
    {x a b c : V} [Fintype (G.neighborSet x)] (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ G.degree x := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset x := by
    intro t ht
    rw [SimpleGraph.mem_neighborFinset]
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  calc 3 = #({a, b, c} : Finset V) := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hbc]
        · simp [hab, hac]
    _ ≤ #(G.neighborFinset x) := card_le_card hsub
    _ = G.degree x := rfl

private lemma penultimate_covBy_of_isAscWalk {P : Type*} [PartialOrder P] {x y : P}
    {p : (SimpleGraph.hasse P).Walk x y} (hp : IsAscWalk p) (hnot : ¬ p.Nil) :
    p.penultimate ⋖ y := by
  cases hrev : p.reverse with
  | nil => exact (hnot (by simpa using congrArg SimpleGraph.Walk.reverse hrev)).elim
  | cons hadj q =>
    rename_i u
    have hdesc : IsDescWalk (SimpleGraph.Walk.cons hadj q) := hrev ▸ isAscWalk_reverse hp
    have hpen : p.penultimate = u := by
      have h1 := congrArg SimpleGraph.Walk.snd hrev
      simpa [SimpleGraph.Walk.penultimate_reverse] using h1
    exact hpen.symm ▸ hdesc.1

private lemma ascPath_bridge_of_deg_le_two {P : Type*} [PartialOrder P] [Finite P]
    [∀ x : P, Fintype ((SimpleGraph.hasse P).neighborSet x)]
    (htree : (SimpleGraph.hasse P).IsTree) {v m a : P}
    {I : Finset P} (hI_eq : (I : Set P) = Set.Icc v m) (hvm : v ≤ m)
    (hv_leaf : IsLeaf P v) (hdeg : ∀ x ∈ I, (SimpleGraph.hasse P).degree x ≤ 2)
    (haI : a ∉ I) (hmacov : m ⋖ a) :
    ∀ x ∈ I, ∀ y ∉ I, (SimpleGraph.hasse P).Adj x y → x = m ∧ y = a := by
  classical
  obtain ⟨p, hp⟩ := exists_isAscWalk_of_le hvm
  have hmem_I : ∀ z : P, z ∈ I ↔ z ∈ p.support := fun z ↦ by
    rw [← mem_coe, hI_eq]
    exact mem_Icc_iff_mem_support_of_isAscWalk htree hp z
  intro x hxI y hyI hxy
  have hxm : x = m := by
    by_contra hne
    by_cases hxv : x = v
    · subst hxv
      cases hp_eq : p with
      | nil => exact hne rfl
      | cons hadj q =>
        rename_i w
        have hw_mem : w ∈ I := (hmem_I w).mpr (by rw [hp_eq]; simp)
        obtain ⟨_, _, huniq⟩ := hv_leaf
        exact hyI (((huniq y hxy).trans (huniq w hadj).symm) ▸ hw_mem)
    · have hx_supp : x ∈ p.support := (hmem_I x).mp hxI
      set q₁ := p.takeUntil x hx_supp
      set q₂ := p.dropUntil x hx_supp
      have hq₁_ne : ¬ q₁.Nil := fun hnil ↦ hxv (SimpleGraph.Walk.Nil.eq hnil).symm
      have hq₂_ne : ¬ q₂.Nil := fun hnil ↦ hne (SimpleGraph.Walk.Nil.eq hnil)
      have hsplit : q₁.append q₂ = p := SimpleGraph.Walk.take_spec p hx_supp
      have hq₁_asc : IsAscWalk q₁ := (isAscWalk_append_iff.mp (hsplit.symm ▸ hp)).1
      have hq₂_asc : IsAscWalk q₂ := (isAscWalk_append_iff.mp (hsplit.symm ▸ hp)).2
      have hpred_in : q₁.penultimate ∈ I := (hmem_I _).mpr
        (SimpleGraph.Walk.support_takeUntil_subset_support p hx_supp
          (walk_penultimate_mem_support q₁))
      have hsucc_in : q₂.snd ∈ I := (hmem_I _).mpr
        (SimpleGraph.Walk.support_dropUntil_subset_support p hx_supp
          (walk_snd_mem_support q₂))
      have hpred_lt : q₁.penultimate < x := (penultimate_covBy_of_isAscWalk hq₁_asc hq₁_ne).lt
      have hsucc_gt : x < q₂.snd := by
        cases hq₂_eq : q₂ with
        | nil => exact (hq₂_ne (hq₂_eq ▸ SimpleGraph.Walk.Nil.nil)).elim
        | cons hadj r =>
          have hasc : IsAscWalk (SimpleGraph.Walk.cons hadj r) := hq₂_eq ▸ hq₂_asc
          simpa [hq₂_eq] using hasc.1.lt
      have h3 := three_le_degree_of_adj (SimpleGraph.Walk.adj_penultimate hq₁_ne).symm
        (SimpleGraph.Walk.adj_snd hq₂_ne) hxy (ne_of_lt (hpred_lt.trans hsucc_gt))
        (fun h ↦ hyI (h ▸ hpred_in)) (fun h ↦ hyI (h ▸ hsucc_in))
      have := hdeg x hxI
      omega
  refine ⟨hxm, ?_⟩
  rcases hxm with rfl
  by_contra hya
  by_cases hmv : x = v
  · subst hmv
    obtain ⟨_, _, huniq⟩ := hv_leaf
    exact hya ((huniq y hxy).trans (huniq a (SimpleGraph.hasse_adj.mpr (Or.inl hmacov))).symm)
  · have hp_ne : ¬ p.Nil := fun hnil ↦ hmv (SimpleGraph.Walk.Nil.eq hnil).symm
    have hpred_in : p.penultimate ∈ I := (hmem_I _).mpr (walk_penultimate_mem_support p)
    have h3 := three_le_degree_of_adj (SimpleGraph.Walk.adj_penultimate hp_ne).symm
      (SimpleGraph.hasse_adj.mpr (Or.inl hmacov)) hxy (fun h ↦ haI (h ▸ hpred_in))
      (fun h ↦ hyI (h ▸ hpred_in)) (Ne.symm hya)
    have := hdeg x hxI
    omega

/-- Core existence theorem when `v` is a minimal leaf in a maximum-`pdist` pair `(v, u)`. -/
private theorem exists_lowerLeafInterval_of_max_pdist_minimal
    {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hsat : IsChainSaturated P)
    (hh : 2 ≤ Order.posetDepth P) (hnot : ¬ IsChain (· ≤ ·) (Set.univ : Set P))
    (v u : P) (hv : IsLeaf P v) (hu : IsLeaf P u)
    (hmax : ∀ v' u' : P, IsLeaf P v' → IsLeaf P u' →
      (compGraph P).dist v' u' ≤ (compGraph P).dist v u)
    (hmin : ∀ w : P, (SimpleGraph.hasse P).Adj v w → v ⋖ w) :
    ∃ (I : Finset P) (a : P), IsLowerLeafInterval v I a := by
  classical
  set k := Order.posetDepth P
  have hpdist_ge : 2 ≤ (compGraph P).dist v u := two_le_max_leaf_pdist htree hh hnot hmax
  have hnot_vu : ¬ (v ≤ u) := by
    intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [SimpleGraph.dist_self] at hpdist_ge; omega
    · have : (compGraph P).dist v u = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (compGraph_adj.mpr (Or.inl hlt))
      omega
  -- Choose the longest interval `I₀ = [v, m₀]` all of whose elements have Hasse degree `≤ 2`.
  set S : Finset P := univ.filter fun m : P ↦
    v ≤ m ∧ ∀ x ∈ Set.Icc v m, (SimpleGraph.hasse P).degree x ≤ 2
  have hvS : v ∈ S := mem_filter.mpr ⟨mem_univ _, le_rfl, fun x hx ↦ by
    rw [le_antisymm hx.2 hx.1, (isLeaf_iff_degree_eq_one v).mp hv]; omega⟩
  let iccFin (m : P) : Finset P := univ.filter fun x : P ↦ v ≤ x ∧ x ≤ m
  have hiccFin_coe : ∀ m : P, (iccFin m : Set P) = Set.Icc v m := fun m ↦ by
    ext x; simp [iccFin, Set.mem_Icc]
  obtain ⟨m₀, hm₀S, hm₀_max⟩ := S.exists_max_image (fun m ↦ #(iccFin m)) ⟨v, hvS⟩
  obtain ⟨hvm₀, hdeg₀⟩ := (mem_filter.mp hm₀S).2
  set I₀ : Finset P := iccFin m₀
  have hI₀_coe : (I₀ : Set P) = Set.Icc v m₀ := hiccFin_coe m₀
  have hI₀_ch : IsChain (· ≤ ·) (I₀ : Set P) := hI₀_coe ▸ isChain_Icc_of_hasse_isTree htree hvm₀
  have hI₀_le_k : #I₀ ≤ k := card_le_posetDepth_of_isChain hI₀_ch
  -- Construct `(m, a, I)` uniformly in both cases `#I₀ = k` and `#I₀ < k`.
  have hdata : ∃ (m a : P) (I : Finset P),
      v ∈ I ∧ m ∈ I ∧ (I : Set P) = Set.Icc v m ∧
      #I ≤ k - 1 ∧ a ∉ I ∧ m ⋖ a ∧
      (∀ x ∈ I, (SimpleGraph.hasse P).degree x ≤ 2) ∧
      ((∀ w : P, ¬ a < w) ∨ 3 ≤ (SimpleGraph.hasse P).degree a) := by
    rcases eq_or_lt_of_le hI₀_le_k with hcard_eq | hcard_lt
    · -- Case 1: `#I₀ = k`. Set `a = m₀`, `I = I₀.erase m₀ = [v, prev]`.
      have hvm₀_lt : v < m₀ := by
        rcases eq_or_lt_of_le hvm₀ with rfl | hlt
        · have hEq : I₀ = {v} := by
            ext x
            simp only [I₀, iccFin, mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
          rw [hEq, card_singleton] at hcard_eq; omega
        · exact hlt
      obtain ⟨p₀, hp₀⟩ := exists_isAscWalk_of_le hvm₀
      have hp₀_ne : ¬ p₀.Nil := fun hnil ↦ (ne_of_lt hvm₀_lt) (SimpleGraph.Walk.Nil.eq hnil)
      set m := p₀.penultimate
      have hm_cov : m ⋖ m₀ := penultimate_covBy_of_isAscWalk hp₀ hp₀_ne
      have hvm : v ≤ m :=
        (isAscWalk_mem_support_le hp₀ m (walk_penultimate_mem_support p₀)).1
      set I := iccFin m
      have hI_eq_erase : I = I₀.erase m₀ := by
        ext x
        simp only [I, I₀, iccFin, mem_erase, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨hvx, hxm⟩ ↦
          ⟨ne_of_lt (lt_of_le_of_lt hxm hm_cov.lt), hvx, hxm.trans hm_cov.le⟩,
          fun ⟨hxm₀, hvx, hxm₀_le⟩ ↦ ⟨hvx, ?_⟩⟩
        rcases eq_or_ne x m with rfl | hne
        · exact le_rfl
        · have hx_in : x ∈ I₀ := mem_filter.mpr ⟨mem_univ _, hvx, hxm₀_le⟩
          have hm_in : m ∈ I₀ := mem_filter.mpr ⟨mem_univ _, hvm, hm_cov.le⟩
          exact (hI₀_ch hx_in hm_in hne).resolve_right fun h ↦
            hm_cov.2 (lt_of_le_of_ne h hne.symm) (lt_of_le_of_ne hxm₀_le hxm₀)
      have hm₀_in_I₀ : m₀ ∈ I₀ := mem_filter.mpr ⟨mem_univ _, hvm₀, le_rfl⟩
      have hI_card : #I ≤ k - 1 := by rw [hI_eq_erase, card_erase_of_mem hm₀_in_I₀, hcard_eq]
      have hm₀_max_P : ∀ w : P, ¬ m₀ < w := by
        intro w hm₀w
        have hI₀_max := maximal_isChain_of_card_eq_posetDepth hI₀_ch hcard_eq
        have hins_ch : IsChain (· ≤ ·) ((insert w I₀ : Finset P) : Set P) := by
          rw [coe_insert]
          exact hI₀_ch.insert fun y hy _ ↦ Or.inr (((mem_filter.mp hy).2.2).trans hm₀w.le)
        have hw_in : w ∈ I₀ := hI₀_max.2 hins_ch (subset_insert _ _) (mem_insert_self _ _)
        exact not_lt_of_ge (mem_filter.mp hw_in).2.2 hm₀w
      refine ⟨m, m₀, I, mem_filter.mpr ⟨mem_univ _, le_rfl, hvm⟩,
        mem_filter.mpr ⟨mem_univ _, hvm, le_rfl⟩, hiccFin_coe m, hI_card, by simp [hI_eq_erase],
        hm_cov, fun x hx ↦ hdeg₀ x ⟨(mem_filter.mp hx).2.1,
          (mem_filter.mp hx).2.2.trans hm_cov.le⟩, Or.inl hm₀_max_P⟩
    · -- Case 2: `#I₀ < k`. Set `I = I₀` and pick an upper cover `a` of `m₀`.
      obtain ⟨M, hI₀M, hM_max⟩ := exists_maximal_isChain_superset hI₀_ch
      have hM_card : #M = k := isChainSaturated_iff.mp hsat M hM_max
      obtain ⟨z, hzM, hzI₀⟩ : ∃ z ∈ M, z ∉ I₀ := by
        by_contra hall
        push Not at hall
        have hEq : I₀ = M := subset_antisymm hI₀M hall
        rw [hEq] at hcard_lt
        omega
      have hm₀z : m₀ < z := by
        have hm₀M : m₀ ∈ M := hI₀M (mem_filter.mpr ⟨mem_univ _, hvm₀, le_rfl⟩)
        have hne_zm₀ : z ≠ m₀ := fun h ↦ hzI₀ (h ▸ mem_filter.mpr ⟨mem_univ _, hvm₀, le_rfl⟩)
        rcases hM_max.1 hzM hm₀M hne_zm₀ with hle | hge
        · have hvM : v ∈ M := hI₀M (mem_filter.mpr ⟨mem_univ _, le_rfl, hvm₀⟩)
          have hne_zv : z ≠ v := fun h ↦ hzI₀ (h ▸ mem_filter.mpr ⟨mem_univ _, le_rfl, hvm₀⟩)
          rcases hM_max.1 hzM hvM hne_zv with hzv | hvz
          · exact (not_lt_of_leaf_covBy hmin (lt_of_le_of_ne hzv hne_zv)).elim
          · exact (hzI₀ (mem_filter.mpr ⟨mem_univ _, hvz, hle⟩)).elim
        · exact lt_of_le_of_ne hge hne_zm₀.symm
      obtain ⟨q, hq⟩ := exists_isAscWalk_of_le hm₀z.le
      cases hq_eq : q with
      | nil => exact (lt_irrefl m₀ hm₀z).elim
      | cons hadj r =>
        have hq' : IsAscWalk (SimpleGraph.Walk.cons hadj r) := hq_eq ▸ hq
        have ha_cov : m₀ ⋖ _ := hq'.1
        rename_i a
        have haI₀ : a ∉ I₀ := fun h ↦ not_lt_of_ge (mem_filter.mp h).2.2 ha_cov.lt
        have hdeg_a : 3 ≤ (SimpleGraph.hasse P).degree a := by
          by_contra hlt3
          have haS : a ∈ S := by
            refine mem_filter.mpr ⟨mem_univ _, hvm₀.trans ha_cov.le, fun x hx ↦ ?_⟩
            obtain ⟨p₀, hp₀⟩ := exists_isAscWalk_of_le hvm₀
            have hcat :=
              isAscWalk_concat hp₀ (h := SimpleGraph.hasse_adj.mpr (Or.inl ha_cov)) ha_cov
            have hx_supp := (mem_Icc_iff_mem_support_of_isAscWalk htree hcat x).mp hx
            rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx_supp
            rcases hx_supp with hx₀ | rfl
            · exact hdeg₀ x ((mem_Icc_iff_mem_support_of_isAscWalk htree hp₀ x).mpr hx₀)
            · omega
          have hsub : I₀ ⊂ iccFin a := Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1,
              (mem_filter.mp hx).2.2.trans ha_cov.le⟩,
             fun hEq ↦ haI₀ (hEq ▸ mem_filter.mpr ⟨mem_univ _, hvm₀.trans ha_cov.le, le_rfl⟩)⟩
          have hlt_card : #I₀ < #(iccFin a) := card_lt_card hsub
          have hle_max : #(iccFin a) ≤ #I₀ := hm₀_max a haS
          omega
        exact ⟨m₀, a, I₀, mem_filter.mpr ⟨mem_univ _, le_rfl, hvm₀⟩,
          mem_filter.mpr ⟨mem_univ _, hvm₀, le_rfl⟩, hI₀_coe, by omega, haI₀, ha_cov,
          fun x hx ↦ hdeg₀ x (mem_filter.mp hx).2, Or.inr hdeg_a⟩
  obtain ⟨m, a, I, hvI, hmI, hI_coe, hI_card, haI, hmacov, hdegI, hcase⟩ := hdata
  have hvm : v ≤ m := (hI_coe ▸ mem_coe.mpr hmI).1
  have hI_le : ∀ x ∈ I, x ≤ m := fun x hx ↦ (hI_coe ▸ mem_coe.mpr hx).2
  have hI_ge : ∀ x ∈ I, v ≤ x := fun x hx ↦ (hI_coe ▸ mem_coe.mpr hx).1
  have hI_ch : IsChain (· ≤ ·) (I : Set P) := hI_coe ▸ isChain_Icc_of_hasse_isTree htree hvm
  have hbridge := ascPath_bridge_of_deg_le_two htree hI_coe hvm hv hdegI haI hmacov
  have hcomp := bridge_comparability hI_le hmacov hbridge
  have hno_le : ∀ x ∈ I, ∀ w : P, w ∉ I → ¬ (w ≤ x) := fun x hx w hw ↦ (hcomp x hx w hw).1
  have hsub_tree := hasse_sdiff_isTree_of_bridge htree haI hbridge hno_le
  -- Prove that every maximal chain `C'` of `{x : P // x ∉ I}` has cardinality `k`.
  have hmax_chain_card : ∀ C' : Finset {x : P // x ∉ I},
      Maximal (fun S : Finset {x : P // x ∉ I} ↦
        IsChain (· ≤ ·) (S : Set {x : P // x ∉ I})) C' → #C' = k := by
    intro C' hC'_max
    set C : Finset P := C'.map (Function.Embedding.subtype _)
    have hC_ch : IsChain (· ≤ ·) (C : Set P) := by
      intro x hx y hy hxy
      obtain ⟨wx, hwx, rfl⟩ := mem_map.mp (mem_coe.mp hx)
      obtain ⟨wy, hwy, rfl⟩ := mem_map.mp (mem_coe.mp hy)
      exact hC'_max.1 hwx hwy (fun h ↦ hxy (congrArg Subtype.val h))
    by_cases hnot_all : ∃ w ∈ C, ¬ (a ≤ w)
    · obtain ⟨w, hwC, hna⟩ := hnot_all
      obtain ⟨ww, _, rfl⟩ := mem_map.mp hwC
      obtain ⟨M, hCM, hM_max⟩ := exists_maximal_isChain_superset hC_ch
      have hM_out : ∀ x ∈ M, x ∉ I := fun x hxM hxI ↦
        (hM_max.1 hxM (hCM hwC) (fun h ↦ ww.2 (by simpa [h] using hxI))).elim
          (fun hle ↦ hna ((hcomp x hxI ww.1 ww.2).2.mp hle))
          (fun hge ↦ (hcomp x hxI ww.1 ww.2).1 hge)
      set M' : Finset {x : P // x ∉ I} := univ.filter fun x ↦ x.1 ∈ M
      have hM'_ch : IsChain (· ≤ ·) (M' : Set {x : P // x ∉ I}) := fun x hx y hy hxy ↦
        hM_max.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 (fun h ↦ hxy (Subtype.ext h))
      have hC'M' : C' ⊆ M' := fun x hx ↦
        mem_filter.mpr ⟨mem_univ _, hCM (mem_map.mpr ⟨x, hx, rfl⟩)⟩
      have hM'_card : #M' = #M := by
        have hEq : M'.map (Function.Embedding.subtype _) = M := by
          ext x
          simp only [M', mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
          exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hM_out x hx⟩, hx, rfl⟩⟩
        rw [← hEq, card_map]
      rw [subset_antisymm hC'M' (hC'_max.2 hM'_ch hC'M'), hM'_card]
      exact isChainSaturated_iff.mp hsat M hM_max
    · push Not at hnot_all
      exfalso
      have hno_lt_a : ∀ w : P, w ∉ I → ¬ (w < a) := by
        intro w hwI hwa
        have hins_ch : IsChain (· ≤ ·)
            ((insert (⟨w, hwI⟩ : {x : P // x ∉ I}) C' : Finset {x : P // x ∉ I}) :
              Set {x : P // x ∉ I}) := by
          rw [coe_insert]
          exact hC'_max.1.insert fun y hyC _ ↦
            Or.inl (hwa.le.trans (hnot_all y.1 (mem_map.mpr ⟨y, hyC, rfl⟩)))
        have hwC' : (⟨w, hwI⟩ : {x : P // x ∉ I}) ∈ C' :=
          hC'_max.2 hins_ch (subset_insert _ _) (mem_insert_self _ _)
        exact not_lt_of_ge (hnot_all w (mem_map.mpr ⟨⟨w, hwI⟩, hwC', rfl⟩)) hwa
      rcases hcase with ha_max | hdeg_a
      · -- Case 1: `a` is maximal in `P`, forcing `P = insert a I`, a chain.
        have ha_uniq : ∀ w : P, (SimpleGraph.hasse P).Adj a w → w = m := fun w haw ↦ by
          rcases SimpleGraph.hasse_adj.mp haw with h1 | h2
          · exact (ha_max w h1.lt).elim
          · by_cases hwI : w ∈ I
            · exact (hbridge w hwI a haI (SimpleGraph.hasse_adj.mpr (Or.inl h2))).1
            · exact (hno_lt_a w hwI h2.lt).elim
        have hall_in : ∀ z : P, z ∈ insert a I := fun z ↦ by
          by_contra hz
          obtain ⟨w⟩ := htree.connected a z
          obtain ⟨x, y, hxy, _, _, hx_in, hy_out, _⟩ :=
            walk_first_exit (A := ((insert a I : Finset P) : Set P)) w
              (mem_coe.mpr (mem_insert_self _ _)) (by simpa using hz)
          simp only [mem_coe, mem_insert] at hx_in hy_out
          push Not at hy_out
          rcases hx_in with rfl | hxI
          · exact hy_out.2 ((ha_uniq y hxy) ▸ hmI)
          · exact hy_out.1 (hbridge x hxI y hy_out.2 hxy).2
        have hch_univ : IsChain (· ≤ ·) (Set.univ : Set P) := by
          have hEq : (Set.univ : Set P) = ((insert a I : Finset P) : Set P) :=
            Set.ext fun x ↦ by
              simp only [Set.mem_univ, mem_coe, true_iff]
              exact hall_in x
          rw [hEq, coe_insert]
          exact hI_ch.insert fun y hyI _ ↦ Or.inr ((hI_le y hyI).trans hmacov.le)
        exact hnot hch_univ
      · -- Case 2: `3 ≤ degree a`. Pick an upper cover `c₂ ≠ m, (treePath a u).snd` of `a`.
        have hadj_a_cov : ∀ c : P, (SimpleGraph.hasse P).Adj a c → c ≠ m → c ∉ I ∧ a ⋖ c := by
          intro c hac hcm
          have hcI : c ∉ I := fun hc ↦ hcm (hbridge c hc a haI hac.symm).1
          exact ⟨hcI, (SimpleGraph.hasse_adj.mp hac).resolve_right fun h ↦ hno_lt_a c hcI h.lt⟩
        have huI : u ∉ I := fun hu_in ↦ hnot_vu (hI_ge u hu_in)
        have hua : u ≠ a := fun h ↦ hnot_vu (h ▸ (hvm.trans hmacov.le))
        set p_au := treePath htree a u
        have hp_au_ne : ¬ p_au.Nil := fun hnil ↦ hua (SimpleGraph.Walk.Nil.eq hnil).symm
        set c_u := p_au.snd
        set N₂ : Finset P := (((SimpleGraph.hasse P).neighborFinset a).erase m).erase c_u
        have hN₂_ne : N₂.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hEmp
          have h1 : #(((SimpleGraph.hasse P).neighborFinset a).erase m) - 1 ≤ #N₂ :=
            pred_card_le_card_erase
          have h2 : (SimpleGraph.hasse P).degree a - 1 ≤
              #(((SimpleGraph.hasse P).neighborFinset a).erase m) := pred_card_le_card_erase
          rw [hEmp, card_empty] at h1
          omega
        obtain ⟨c₂, hc₂_mem⟩ := hN₂_ne
        have hc₂_ne_cu : c₂ ≠ c_u := (mem_erase.mp hc₂_mem).1
        have hc₂_ne_m : c₂ ≠ m := (mem_erase.mp (mem_erase.mp hc₂_mem).2).1
        have hc₂_adj : (SimpleGraph.hasse P).Adj a c₂ :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp (mem_erase.mp hc₂_mem).2).2
        obtain ⟨_, hc₂_cov⟩ := hadj_a_cov c₂ hc₂_adj hc₂_ne_m
        set U₂ : Finset P := univ.filter fun x : P ↦ c₂ ∈ (treePath htree a x).support
        have hc₂_U₂ : c₂ ∈ U₂ := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hpath1 : (SimpleGraph.Walk.cons hc₂_adj .nil).IsPath :=
            SimpleGraph.Walk.IsPath.nil.cons (by simp [hc₂_adj.ne])
          rw [← treePath_eq_of_isPath htree hpath1]
          simp
        have ha_not_U₂ : a ∉ U₂ := fun h ↦ by
          have hnil : treePath htree a a = .nil :=
            (treePath_eq_of_isPath htree SimpleGraph.Walk.IsPath.nil).symm
          have hmem := (mem_filter.mp h).2
          rw [hnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
          exact hc₂_adj.ne hmem.symm
        have hU₂_closed : ∀ x ∈ U₂, ∀ y : P, (SimpleGraph.hasse P).Adj x y →
            (SimpleGraph.hasse P).dist a y = (SimpleGraph.hasse P).dist a x + 1 → y ∈ U₂ := by
          intro x hx y hxy hdist
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [treePath_concat_of_dist_succ htree hxy hdist]
          exact SimpleGraph.Walk.support_subset_support_concat _ _ (mem_filter.mp hx).2
        obtain ⟨z, hz_U₂, hz_leaf⟩ :=
          exists_leaf_in_away_closed htree a U₂ ⟨c₂, hc₂_U₂⟩ ha_not_U₂ hU₂_closed
        have hu_not_U₂ : u ∉ U₂ := fun huU₂ ↦
          hc₂_ne_cu (htree.isAcyclic.eq_snd_of_adj_start (treePath_isPath htree a u) hc₂_adj
            (mem_filter.mp huU₂).2)
        set A : Set P := (U₂ : Set P) ∪ (I : Set P) ∪ {a}
        have hU₂_incomp : ∀ y ∈ U₂, ∀ w : P, w ∉ A → ¬ (compGraph P).Adj y w := by
          intro y hyU₂ w hwA hcomp_yw
          have hw_not_U₂ : w ∉ U₂ := fun h ↦ hwA (Or.inl (Or.inl h))
          have hwI : w ∉ I := fun h ↦ hwA (Or.inl (Or.inr h))
          have hwa : w ≠ a := fun h ↦ hwA (Or.inr h)
          set py := treePath htree a y
          set pw := treePath htree a w
          have hpy_snd : py.snd = c₂ :=
            (htree.isAcyclic.eq_snd_of_adj_start (treePath_isPath htree a y) hc₂_adj
              (mem_filter.mp hyU₂).2).symm
          have hya : y ≠ a := fun h ↦ ha_not_U₂ (h ▸ hyU₂)
          cases hpy_eq : py with
          | nil => exact hya rfl
          | cons hy₁ ry =>
            rename_i y₁
            have hy₁_eq : y₁ = c₂ := by simpa [hpy_eq] using hpy_snd
            rcases hy₁_eq with rfl
            cases hpw_eq : pw with
            | nil => exact hwa rfl
            | cons hc' rw_walk =>
              rename_i c'
              have hpy_cons : (SimpleGraph.Walk.cons hy₁ ry).IsPath :=
                hpy_eq ▸ treePath_isPath htree a y
              have hpw_cons : (SimpleGraph.Walk.cons hc' rw_walk).IsPath :=
                hpw_eq ▸ treePath_isPath htree a w
              have hc'_ne_c₂ : c' ≠ y₁ := fun h ↦
                hw_not_U₂ (mem_filter.mpr ⟨mem_univ _, by
                  rw [show treePath htree a w = pw from rfl, hpw_eq]
                  subst h
                  simp⟩)
              have hc'_ne_m : c' ≠ m := by
                intro hEq; subst hEq
                obtain ⟨_, _, _, hrw⟩ := hasse_walk_exit_bridge hbridge rw_walk hmI hwI
                have ha_in : a ∈ rw_walk.support := by
                  rw [hrw]
                  exact SimpleGraph.Walk.support_subset_support_append_right _ _
                    (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
                exact ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hpw_cons).2 ha_in
              have hc'_cov : a ⋖ c' := (hadj_a_cov c' hc' hc'_ne_m).2
              obtain ⟨hry_path, ha_not_ry⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hpy_cons
              obtain ⟨hrw_path, ha_not_rw⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hpw_cons
              have hdisj_supp : ∀ t ∈ ry.support, t ∉ rw_walk.support := by
                intro t ht_ry ht_rw
                have hq₁ : (SimpleGraph.Walk.cons hy₁ (ry.takeUntil t ht_ry)).IsPath :=
                  (hry_path.takeUntil ht_ry).cons fun ha_mem ↦
                    ha_not_ry (SimpleGraph.Walk.support_takeUntil_subset_support ry ht_ry ha_mem)
                have hq₂ : (SimpleGraph.Walk.cons hc' (rw_walk.takeUntil t ht_rw)).IsPath :=
                  (hrw_path.takeUntil ht_rw).cons fun ha_mem ↦
                    ha_not_rw
                      (SimpleGraph.Walk.support_takeUntil_subset_support rw_walk ht_rw ha_mem)
                have hEq := (htree.isAcyclic.subsingleton_path a t).elim
                  ⟨SimpleGraph.Walk.cons hy₁ (ry.takeUntil t ht_ry), hq₁⟩
                  ⟨SimpleGraph.Walk.cons hc' (rw_walk.takeUntil t ht_rw), hq₂⟩
                have hsnd := congrArg (fun p : (SimpleGraph.hasse P).Path a t ↦ p.1.snd) hEq.symm
                exact hc'_ne_c₂ (by simpa using hsnd)
              set r := ry.reverse.append (.cons hy₁.symm (.cons hc' rw_walk))
              have hr_path : r.IsPath := by
                rw [SimpleGraph.Walk.isPath_def]
                have hsupp : r.support = ry.reverse.support ++ (a :: rw_walk.support) := by
                  simp [r, SimpleGraph.Walk.support_append]
                rw [hsupp, List.nodup_append]
                refine ⟨hry_path.reverse.support_nodup, hpw_cons.support_nodup,
                  fun s hs t ht hst ↦ ?_⟩
                subst hst
                have hs_ry : s ∈ ry.support := by
                  simpa [SimpleGraph.Walk.support_reverse] using hs
                rcases List.mem_cons.mp ht with rfl | ht_rw
                · exact ha_not_ry hs_ry
                · exact hdisj_supp s hs_ry ht_rw
              have hincomp := incomparable_of_path_peak htree hr_path hc₂_cov hc'_cov
              exact (compGraph_adj.mp hcomp_yw).elim
                (fun h ↦ hincomp.1 h.le) (fun h ↦ hincomp.2 h.le)
        -- Shortcut a shortest comparability walk from `z` to `u` at its first exit from `A`.
        obtain ⟨q, hq_len⟩ :=
          (compGraph_connected_of_hasse_isTree htree).exists_walk_length_eq_dist z u
        have huA : u ∉ A := by rintro ((h | h) | h); exacts [hu_not_U₂ h, huI h, hua h]
        obtain ⟨w₁, w₂, hadj, q₁, q₂, hw₁A, hw₂A, hq_eq⟩ :=
          walk_first_exit (A := A) q (Or.inl (Or.inl hz_U₂)) huA
        have hw₁_not_U₂ : w₁ ∉ U₂ := fun h ↦ hU₂_incomp w₁ h w₂ hw₂A hadj
        have hw₁_Ia : w₁ ∈ I ∨ w₁ = a := by
          rcases hw₁A with (h | h) | h
          · exact (hw₁_not_U₂ h).elim
          · exact Or.inl h
          · exact Or.inr h
        have hq₁_pos : 1 ≤ q₁.length := by
          cases q₁ with
          | nil => exact (hw₁_not_U₂ hz_U₂).elim
          | cons _ _ => simp
        have hw₂I : w₂ ∉ I := fun h ↦ hw₂A (Or.inl (Or.inr h))
        have hw₂a : w₂ ≠ a := fun h ↦ hw₂A (Or.inr h)
        have ha_lt_w₂ : a < w₂ := by
          rcases hw₁_Ia with hw₁I | rfl
          · rcases compGraph_adj.mp hadj with hlt | hgt
            · exact lt_of_le_of_ne ((hcomp w₁ hw₁I w₂ hw₂I).2.mp hlt.le) hw₂a.symm
            · exact ((hcomp w₁ hw₁I w₂ hw₂I).1 hgt.le).elim
          · exact (compGraph_adj.mp hadj).resolve_right (hno_lt_a w₂ hw₂I)
        set q' : (compGraph P).Walk v u :=
          .cons (compGraph_adj.mpr (Or.inl ((hvm.trans hmacov.le).trans_lt ha_lt_w₂))) q₂
        have hle_vu : (compGraph P).dist v u ≤ q'.length := SimpleGraph.dist_le q'
        have hlt_len : q'.length < (compGraph P).dist z u := by
          rw [← hq_len, hq_eq, SimpleGraph.Walk.length_append]
          simp only [q', SimpleGraph.Walk.length_cons]
          omega
        have := hmax z u hz_leaf hu
        omega
  -- Deduce `Order.posetDepth {x : P // x ∉ I} = k` and `IsChainSaturated {x : P // x ∉ I}`.
  have hsub_depth : Order.posetDepth {x : P // x ∉ I} = k := by
    apply le_antisymm
    · obtain ⟨C₀, hC₀_ch, hC₀_card⟩ := exists_isChain_card_eq_posetDepth {x : P // x ∉ I}
      obtain ⟨C', hC₀C', hC'_max⟩ := exists_maximal_isChain_superset hC₀_ch
      calc Order.posetDepth {x : P // x ∉ I} = #C₀ := hC₀_card.symm
        _ ≤ #C' := card_le_card hC₀C'
        _ = k := hmax_chain_card C' hC'_max
    · obtain ⟨C', _, hC'_max⟩ :=
        exists_maximal_isChain_superset (C := (∅ : Finset {x : P // x ∉ I})) (by simp)
      rw [← hmax_chain_card C' hC'_max]
      exact card_le_posetDepth_of_isChain hC'_max.1
  have hsub_sat : IsChainSaturated {x : P // x ∉ I} :=
    isChainSaturated_iff.mpr fun C' hC'_max ↦ hsub_depth ▸ hmax_chain_card C' hC'_max
  exact ⟨I, a, isLowerLeafInterval_iff.mpr ⟨hvI, hI_ch, ⟨m, hmI, hI_coe⟩, hv, hI_card, haI, hcomp,
    hsub_tree, hsub_sat, hsub_depth⟩⟩

end CoreConstruction

/-! ### Part 7: Public existence theorems (Lemma 6) -/

/-- Every non-chain saturated finite poset `P` of height at least `2` whose Hasse diagram is a
tree admits a lower leaf-interval decomposition `(v, I, u)` either in `P` or in its order dual
`Pᵒᵈ`. -/
theorem exists_lowerLeafInterval_or_dual {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hsat : IsChainSaturated P)
    (hh : 2 ≤ Order.posetDepth P) (hnot : ¬ IsChain (· ≤ ·) (Set.univ : Set P)) :
    (∃ (v : P) (I : Finset P) (u : P), IsLowerLeafInterval v I u) ∨
    (∃ (v : Pᵒᵈ) (I : Finset Pᵒᵈ) (u : Pᵒᵈ), IsLowerLeafInterval v I u) := by
  classical
  have hcardP : 2 ≤ Fintype.card P := hh.trans (Order.posetDepth_le_card P)
  have _ : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  set leaves : Finset P := univ.filter fun x : P ↦ IsLeaf P x
  have hleaves_ne : leaves.Nonempty := by
    obtain ⟨a, _, _, ha_deg, _⟩ := htree.exists_ne_and_degree_eq_one
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, (isLeaf_iff_degree_eq_one a).mpr ha_deg⟩⟩
  obtain ⟨⟨v, u⟩, hvu_mem, hvu_max⟩ :=
    (leaves ×ˢ leaves).exists_max_image (fun p : P × P ↦ (compGraph P).dist p.1 p.2)
      (hleaves_ne.product hleaves_ne)
  have hv : IsLeaf P v := (mem_filter.mp (mem_product.mp hvu_mem).1).2
  have hu : IsLeaf P u := (mem_filter.mp (mem_product.mp hvu_mem).2).2
  have hmax : ∀ v' u' : P, IsLeaf P v' → IsLeaf P u' →
      (compGraph P).dist v' u' ≤ (compGraph P).dist v u := fun v' u' hv' hu' ↦
    hvu_max (v', u') (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv'⟩,
      mem_filter.mpr ⟨mem_univ _, hu'⟩⟩)
  have ⟨v', hv'_adj, hv'_uniq⟩ := hv
  rcases SimpleGraph.hasse_adj.mp hv'_adj with hv_cov | hv'_cov
  · obtain ⟨I, a, hI⟩ := exists_lowerLeafInterval_of_max_pdist_minimal htree hsat hh hnot
      v u hv hu hmax (fun w hw ↦ (hv'_uniq w hw) ▸ hv_cov)
    exact Or.inl ⟨v, I, a, hI⟩
  · have hnot_d : ¬ IsChain (· ≤ ·) (Set.univ : Set Pᵒᵈ) := fun hch ↦ hnot fun x _ y _ hxy ↦
      (hch (Set.mem_univ (OrderDual.toDual x)) (Set.mem_univ (OrderDual.toDual y))
        (by simpa using hxy)).symm
    have hmax_d : ∀ v' u' : Pᵒᵈ, IsLeaf Pᵒᵈ v' → IsLeaf Pᵒᵈ u' →
        (compGraph Pᵒᵈ).dist v' u' ≤
          (compGraph Pᵒᵈ).dist (OrderDual.toDual v) (OrderDual.toDual u) := by
      intro v' u' hv' hu'
      have h1 : (compGraph Pᵒᵈ).dist v' u' =
          (compGraph P).dist (OrderDual.ofDual v') (OrderDual.ofDual u') :=
        compGraph_dist_dual (OrderDual.ofDual v') (OrderDual.ofDual u')
      rw [h1, compGraph_dist_dual]
      exact hmax _ _ ((isLeaf_dual_iff _).mp hv') ((isLeaf_dual_iff _).mp hu')
    have hmin_d : ∀ w : Pᵒᵈ, (SimpleGraph.hasse Pᵒᵈ).Adj (OrderDual.toDual v) w →
        OrderDual.toDual v ⋖ w := by
      intro w hw
      have hw_eq : OrderDual.ofDual w = v' :=
        hv'_uniq (OrderDual.ofDual w) (SimpleGraph.hasseDualIso.map_rel_iff.mp hw)
      have hw' : w = OrderDual.toDual v' := congrArg OrderDual.toDual hw_eq
      exact hw' ▸ covBy_dual_iff.mpr hv'_cov
    obtain ⟨I, a, hI⟩ := exists_lowerLeafInterval_of_max_pdist_minimal
      ((hasse_isTree_dual_iff P).mpr htree) ((isChainSaturated_dual_iff P).mpr hsat)
      (by rwa [posetDepth_dual]) hnot_d (OrderDual.toDual v) (OrderDual.toDual u)
      ((isLeaf_dual_iff v).mpr hv) ((isLeaf_dual_iff u).mpr hu) hmax_d hmin_d
    exact Or.inr ⟨OrderDual.toDual v, I, a, hI⟩

/-- Bukh's leaf-interval removal lemma: every non-chain saturated finite poset `P` of height at
least `2` whose Hasse diagram is a tree contains a leaf `v` of `H(P)` and a closed interval `I`
with `v ∈ I` and `#I ≤ Order.posetDepth P - 1` such that `P \ I` is saturated of the same height
and has a tree Hasse diagram. -/
theorem exists_leaf_interval_sdiff_saturated {P : Type*} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hsat : IsChainSaturated P)
    (hh : 2 ≤ Order.posetDepth P) (hnot : ¬ IsChain (· ≤ ·) (Set.univ : Set P)) :
    let _ := Classical.decEq P
    ∃ (v a b : P) (I : Finset P),
      (∃! w : P, (SimpleGraph.hasse P).Adj v w) ∧
      v ∈ I ∧
      (I : Set P) = Set.Icc a b ∧
      #I ≤ Order.posetDepth P - 1 ∧
      (SimpleGraph.hasse {x : P // x ∉ I}).IsTree ∧
      IsChainSaturated {x : P // x ∉ I} ∧
      Order.posetDepth {x : P // x ∉ I} = Order.posetDepth P := by
  classical
  rcases exists_lowerLeafInterval_or_dual htree hsat hh hnot with
    ⟨v, I, u, hI⟩ | ⟨v, I, u, hI⟩
  · rcases isLowerLeafInterval_iff.mp hI with
      ⟨hvI, _, ⟨m, _, hI_eq⟩, hv_leaf, hI_card, _, _, hsub_tree, hsub_sat, hsub_dep⟩
    exact ⟨v, v, m, I, hv_leaf, hvI, hI_eq, hI_card, hsub_tree, hsub_sat, hsub_dep⟩
  · rcases isLowerLeafInterval_iff.mp hI with
      ⟨hvI, _, ⟨m, _, hI_eq⟩, hv_leaf, hI_card, _, _, hsub_tree, hsub_sat, hsub_dep⟩
    set I' : Finset P := I.map OrderDual.ofDual.toEmbedding
    have hmem_I' : ∀ x : P, x ∈ I' ↔ OrderDual.toDual x ∈ I := fun x ↦ by simp [I']
    have hI'_eq : (I' : Set P) = Set.Icc (OrderDual.ofDual m) (OrderDual.ofDual v) := by
      ext x
      have h1 : x ∈ I' ↔ OrderDual.toDual x ∈ (I : Set Pᵒᵈ) := hmem_I' x
      rw [mem_coe, h1, hI_eq]
      exact ⟨fun ⟨h2, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h2, h3⟩ ↦ ⟨h3, h2⟩⟩
    let e : {x : P // x ∉ I'} ≃o {x : Pᵒᵈ // x ∉ I}ᵒᵈ :=
      { toFun := fun x ↦ OrderDual.toDual ⟨OrderDual.toDual x.1, fun h ↦ x.2 ((hmem_I' _).mpr h)⟩
        invFun := fun y ↦ ⟨OrderDual.ofDual (OrderDual.ofDual y).1, fun h ↦
          (OrderDual.ofDual y).2 ((hmem_I' _).mp h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    refine ⟨OrderDual.ofDual v, OrderDual.ofDual m, OrderDual.ofDual v, I',
      (isLeaf_dual_iff (OrderDual.ofDual v)).mp hv_leaf, (hmem_I' _).mpr hvI, hI'_eq, ?_,
      (hasse_isTree_congr e).mpr ((hasse_isTree_dual_iff _).mpr hsub_tree),
      (isChainSaturated_congr e).mpr ((isChainSaturated_dual_iff _).mpr hsub_sat), ?_⟩
    · rw [card_map, ← posetDepth_dual P]; exact hI_card
    · calc Order.posetDepth {x : P // x ∉ I'}
          = Order.posetDepth {x : Pᵒᵈ // x ∉ I}ᵒᵈ := posetDepth_congr e
        _ = Order.posetDepth {x : Pᵒᵈ // x ∉ I} := posetDepth_dual _
        _ = Order.posetDepth Pᵒᵈ := hsub_dep
        _ = Order.posetDepth P := posetDepth_dual P

end Papers.arxiv_0803_3840
