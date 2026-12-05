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

/-!
# Saturation of Finite Posets with Tree Hasse Diagrams

This module formalizes Lemma 5 of Boris Bukh, *Set families with a forbidden
subposet* (`arXiv:0803.3840v2`): every finite poset whose Hasse diagram is a tree embeds as an
induced subposet into a chain-saturated finite poset of the same height whose Hasse diagram is
also a tree.

## Main declarations

- `Papers.«arxiv-0803.3840».exists_saturated_tree_poset_orderEmbedding`: Bukh's saturation
  embedding lemma for finite posets with tree Hasse diagrams.

## Source correspondence

From `treeposetturan.tex`:

- Lemma 5 (lines 322–365):
  `Papers.«arxiv-0803.3840».exists_saturated_tree_poset_orderEmbedding`.
-/

public section

namespace Papers.arxiv_0803_3840

open Finset

universe u

/-! ### Maximal chain count and basic bounds -/

private noncomputable def maxChains (P : Type u) [PartialOrder P] [Fintype P] :
    Finset (Finset P) := by
  classical
  exact Finset.univ.filter fun C : Finset P ↦
    Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C

private noncomputable def maxChainCount (P : Type u) [PartialOrder P] [Fintype P] : ℕ :=
  (maxChains P).card

private lemma mem_maxChains_iff {P : Type u} [PartialOrder P] [Fintype P] {C : Finset P} :
    C ∈ maxChains P ↔ Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) C := by
  classical
  simp [maxChains]

private lemma card_le_maxChainCount_mul_posetDepth (P : Type u) [PartialOrder P] [Fintype P] :
    Fintype.card P ≤ maxChainCount P * Order.posetDepth P := by
  classical
  have hsub : (Finset.univ : Finset P) ⊆ (maxChains P).biUnion id := by
    intro x _
    obtain ⟨M, hxM, hM⟩ := exists_maximal_isChain_superset (C := ({x} : Finset P)) (by simp)
    exact mem_biUnion.mpr ⟨M, mem_maxChains_iff.mpr hM, hxM (mem_singleton_self x)⟩
  calc
    Fintype.card P = (Finset.univ : Finset P).card := rfl
    _ ≤ ((maxChains P).biUnion id).card := card_le_card hsub
    _ ≤ ∑ M ∈ maxChains P, #M := card_biUnion_le
    _ ≤ ∑ _M ∈ maxChains P, Order.posetDepth P := by
      refine sum_le_sum fun M hM ↦ ?_
      exact card_le_posetDepth_of_isChain (mem_maxChains_iff.mp hM).1
    _ = maxChainCount P * Order.posetDepth P := by
      rw [sum_const, smul_eq_mul, maxChainCount]

private lemma posetDepth_le_of_orderEmbedding {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ↪o Q) :
    Order.posetDepth P ≤ Order.posetDepth Q := by
  obtain ⟨f, hf⟩ := exists_strictMono_posetDepth P
  exact le_posetDepth_of_strictMono (e.strictMono.comp hf)

private lemma natCard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card G.edgeSet = G.edgeFinset.card := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]

private lemma notMem_map_sym2_of_notMem_range {α β : Type*} (f : α ↪ β) {u v : β}
    (hu : ∀ x : α, f x ≠ u) (S : Finset (Sym2 α)) :
    s(u, v) ∉ S.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩ := by
  intro hmem
  obtain ⟨e, _, he⟩ := mem_map.mp hmem
  change Sym2.map f e = s(u, v) at he
  have h1 : u ∈ Sym2.map f e := by
    rw [he]
    exact Sym2.mem_mk_left u v
  obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp h1
  exact hu x hx

private lemma mem_map_sym2_iff {α β : Type*} (f : α ↪ β) {x y : α} (S : Finset (Sym2 α)) :
    s(f x, f y) ∈ S.map ⟨Sym2.map f, Sym2.map.injective f.injective⟩ ↔ s(x, y) ∈ S := by
  let g : Sym2 α ↪ Sym2 β := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
  have hg : g s(x, y) = s(f x, f y) := rfl
  rw [← hg]
  exact Finset.mem_map' g

/-! ### Below-minimum one-point extension -/

private structure BelowExt (P : Type u) (v₀ : P) : Type u where
  val : Option P

private def belowExtLe {P : Type u} [PartialOrder P] (v₀ : P) :
    BelowExt P v₀ → BelowExt P v₀ → Prop
  | ⟨none⟩, ⟨none⟩ => True
  | ⟨none⟩, ⟨some y⟩ => v₀ ≤ y
  | ⟨some _⟩, ⟨none⟩ => False
  | ⟨some x⟩, ⟨some y⟩ => x ≤ y

private instance instPartialOrderBelowExt {P : Type u} [PartialOrder P] {v₀ : P} :
    PartialOrder (BelowExt P v₀) where
  le := belowExtLe v₀
  le_refl a := by
    rcases a with ⟨_ | x⟩
    · trivial
    · exact le_rfl
  le_trans a b c hab hbc := by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩ <;> rcases c with ⟨_ | z⟩
    · trivial
    · exact hbc
    · exact False.elim hbc
    · exact hab.trans hbc
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hbc
    · exact hab.trans hbc
  le_antisymm a b hab hba := by
    rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩
    · rfl
    · exact False.elim hba
    · exact False.elim hab
    · exact congrArg (BelowExt.mk ∘ some) (le_antisymm hab hba)

private instance instFintypeBelowExt {P : Type u} [Fintype P] {v₀ : P} :
    Fintype (BelowExt P v₀) :=
  Fintype.ofEquiv (Option P)
    { toFun := BelowExt.mk
      invFun := BelowExt.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_belowExt {P : Type u} [Fintype P] (v₀ : P) :
    Fintype.card (BelowExt P v₀) = Fintype.card P + 1 := by
  have e : BelowExt P v₀ ≃ Option P :=
    { toFun := BelowExt.val
      invFun := BelowExt.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_option]

private def belowExtEmb {P : Type u} [PartialOrder P] (v₀ : P) : P ↪o BelowExt P v₀ where
  toFun x := ⟨some x⟩
  inj' _ _ h := Option.some.inj (congrArg BelowExt.val h)
  map_rel_iff' := Iff.rfl

private lemma belowExt_none_lt_some {P : Type u} [PartialOrder P] {v₀ y : P} :
    (⟨none⟩ : BelowExt P v₀) < ⟨some y⟩ ↔ v₀ ≤ y := by
  rw [lt_iff_le_not_ge]
  change (v₀ ≤ y ∧ ¬ False) ↔ v₀ ≤ y
  simp

private lemma belowExt_not_some_le_none {P : Type u} [PartialOrder P] {v₀ x : P} :
    ¬ ((⟨some x⟩ : BelowExt P v₀) ≤ ⟨none⟩) :=
  fun h ↦ h

private lemma belowExt_some_lt_some {P : Type u} [PartialOrder P] {v₀ x y : P} :
    (⟨some x⟩ : BelowExt P v₀) < ⟨some y⟩ ↔ x < y :=
  (belowExtEmb v₀).lt_iff_lt

private lemma belowExt_covBy_none_some {P : Type u} [PartialOrder P] {v₀ y : P} :
    (⟨none⟩ : BelowExt P v₀) ⋖ ⟨some y⟩ ↔ y = v₀ := by
  constructor
  · rintro ⟨hlt, hbet⟩
    have hv₀y : v₀ ≤ y := belowExt_none_lt_some.mp hlt
    by_contra hne
    have hlt' : v₀ < y := lt_of_le_of_ne hv₀y (Ne.symm hne)
    exact hbet (belowExt_none_lt_some.mpr le_rfl) (belowExt_some_lt_some.mpr hlt')
  · rintro rfl
    refine ⟨belowExt_none_lt_some.mpr le_rfl, fun z h1 h2 ↦ ?_⟩
    rcases z with ⟨_ | w⟩
    · exact lt_irrefl _ h1
    · exact (belowExt_some_lt_some.mp h2).not_ge (belowExt_none_lt_some.mp h1)

private lemma belowExt_covBy_some_some {P : Type u} [PartialOrder P] {v₀ x y : P} :
    (⟨some x⟩ : BelowExt P v₀) ⋖ ⟨some y⟩ ↔ x ⋖ y := by
  constructor
  · rintro ⟨hlt, hbet⟩
    refine ⟨belowExt_some_lt_some.mp hlt, fun w hxw hwy ↦ ?_⟩
    exact hbet (belowExt_some_lt_some.mpr hxw) (belowExt_some_lt_some.mpr hwy)
  · rintro ⟨hlt, hbet⟩
    refine ⟨belowExt_some_lt_some.mpr hlt, fun z h1 h2 ↦ ?_⟩
    rcases z with ⟨_ | w⟩
    · exact belowExt_not_some_le_none h1.le
    · exact hbet (belowExt_some_lt_some.mp h1) (belowExt_some_lt_some.mp h2)

private lemma belowExt_hasse_isTree {P : Type u} [PartialOrder P] [Finite P] {v₀ : P}
    (htree : (SimpleGraph.hasse P).IsTree) :
    (SimpleGraph.hasse (BelowExt P v₀)).IsTree := by
  classical
  cases nonempty_fintype P
  rw [SimpleGraph.isTree_iff_connected_and_card] at htree ⊢
  obtain ⟨hconn, hcard⟩ := htree
  have hadj_some : ∀ x y : P, (SimpleGraph.hasse P).Adj x y ↔
      (SimpleGraph.hasse (BelowExt P v₀)).Adj ⟨some x⟩ ⟨some y⟩ := by
    intro x y
    simp only [SimpleGraph.hasse_adj, belowExt_covBy_some_some]
  have hadj_none : ∀ y : P, (SimpleGraph.hasse (BelowExt P v₀)).Adj ⟨none⟩ ⟨some y⟩ ↔ y = v₀ := by
    intro y
    simp only [SimpleGraph.hasse_adj, belowExt_covBy_none_some]
    constructor
    · rintro (h | h)
      · exact h
      · exact False.elim (belowExt_not_some_le_none h.lt.le)
    · rintro rfl
      exact Or.inl rfl
  have hreach_some : ∀ x y : P,
      (SimpleGraph.hasse (BelowExt P v₀)).Reachable ⟨some x⟩ ⟨some y⟩ := by
    intro x y
    obtain ⟨w⟩ := hconn x y
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      exact SimpleGraph.Reachable.trans ((hadj_some _ _).mp hadj).reachable ih
  have hconn' : (SimpleGraph.hasse (BelowExt P v₀)).Connected := by
    have : Nonempty (BelowExt P v₀) := ⟨⟨none⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    have hnone_v₀ : (SimpleGraph.hasse (BelowExt P v₀)).Reachable ⟨none⟩ ⟨some v₀⟩ :=
      ((hadj_none v₀).mpr rfl).reachable
    rcases u with ⟨_ | x⟩ <;> rcases v with ⟨_ | y⟩
    · exact SimpleGraph.Reachable.refl _
    · exact hnone_v₀.trans (hreach_some v₀ y)
    · exact (hreach_some x v₀).trans hnone_v₀.symm
    · exact hreach_some x y
  refine ⟨hconn', ?_⟩
  let emb : P ↪ BelowExt P v₀ := (belowExtEmb v₀).toEmbedding
  let mapEdge : Sym2 P ↪ Sym2 (BelowExt P v₀) :=
    ⟨Sym2.map emb, Sym2.map.injective emb.injective⟩
  have hne_none : ∀ x : P, emb x ≠ ⟨none⟩ := fun _ h ↦ nomatch congrArg BelowExt.val h
  have hnotmem_none : ∀ u : BelowExt P v₀,
      s((⟨none⟩ : BelowExt P v₀), u) ∉ (SimpleGraph.hasse P).edgeFinset.map mapEdge :=
    fun _ ↦ notMem_map_sym2_of_notMem_range emb hne_none _
  have hedge_eq : (SimpleGraph.hasse (BelowExt P v₀)).edgeFinset =
      insert s((⟨none⟩ : BelowExt P v₀), ⟨some v₀⟩)
        ((SimpleGraph.hasse P).edgeFinset.map mapEdge) := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    rcases u with ⟨_ | x⟩ <;> rcases v with ⟨_ | y⟩
    · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_insert,
        hnotmem_none, or_false, Sym2.eq_iff]
      constructor
      · intro h
        exact False.elim ((SimpleGraph.hasse (BelowExt P v₀)).loopless.irrefl _ h)
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact nomatch congrArg BelowExt.val h
    · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_insert,
        hnotmem_none, or_false, Sym2.eq_iff, hadj_none]
      constructor
      · rintro rfl
        exact Or.inl ⟨trivial, rfl⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact Option.some.inj (congrArg BelowExt.val h)
        · exact nomatch congrArg BelowExt.val h
    · rw [Sym2.eq_swap]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_insert,
        hnotmem_none, or_false, Sym2.eq_iff, hadj_none]
      constructor
      · rintro rfl
        exact Or.inl ⟨trivial, rfl⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact Option.some.inj (congrArg BelowExt.val h)
        · exact nomatch congrArg BelowExt.val h
    · have hnot_ins : s((⟨some x⟩ : BelowExt P v₀), ⟨some y⟩) ≠ s(⟨none⟩, ⟨some v₀⟩) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch congrArg BelowExt.val h
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_insert,
        or_iff_right hnot_ins]
      change (SimpleGraph.hasse (BelowExt P v₀)).Adj ⟨some x⟩ ⟨some y⟩ ↔
        s(emb x, emb y) ∈ (SimpleGraph.hasse P).edgeFinset.map mapEdge
      rw [mem_map_sym2_iff emb, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hadj_some]
  rw [natCard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card] at hcard ⊢
  rw [hedge_eq, card_insert_of_notMem (hnotmem_none _), card_map, card_belowExt]
  omega

private lemma belowExt_maxChainCount {P : Type u} [PartialOrder P] [Fintype P] {v₀ : P}
    (hv₀ : ∀ x : P, ¬ x < v₀) :
    maxChainCount (BelowExt P v₀) = maxChainCount P := by
  classical
  let emb : P ↪ BelowExt P v₀ := (belowExtEmb v₀).toEmbedding
  have hemb : ∀ x : P, emb x = ⟨some x⟩ := fun _ ↦ rfl
  let lift : Finset P → Finset (BelowExt P v₀) := fun M ↦
    if v₀ ∈ M then insert ⟨none⟩ (M.map emb) else M.map emb
  let proj : Finset (BelowExt P v₀) → Finset P := fun N ↦
    Finset.univ.filter fun x : P ↦ (⟨some x⟩ : BelowExt P v₀) ∈ N
  have hproj_ch : ∀ {N : Finset (BelowExt P v₀)},
      IsChain (· ≤ ·) (N : Set (BelowExt P v₀)) → IsChain (· ≤ ·) (proj N : Set P) := by
    intro N hN x hx y hy hne
    have hx' : (⟨some x⟩ : BelowExt P v₀) ∈ (N : Set (BelowExt P v₀)) :=
      (mem_filter.mp (mem_coe.mp hx)).2
    have hy' : (⟨some y⟩ : BelowExt P v₀) ∈ (N : Set (BelowExt P v₀)) :=
      (mem_filter.mp (mem_coe.mp hy)).2
    have hne' : (⟨some x⟩ : BelowExt P v₀) ≠ ⟨some y⟩ := fun h ↦
      hne (Option.some.inj (congrArg BelowExt.val h))
    exact hN hx' hy' hne'
  have hmap_ch : ∀ {M : Finset P},
      IsChain (· ≤ ·) (M : Set P) →
        IsChain (· ≤ ·) ((M.map emb : Finset (BelowExt P v₀)) : Set (BelowExt P v₀)) := by
    intro M hM u hu v hv hne
    obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := mem_map.mp (mem_coe.mp hv)
    exact hM hx hy fun h ↦ hne (congrArg emb h)
  have hv₀_le_of_chain : ∀ {M : Finset P}, IsChain (· ≤ ·) (M : Set P) → v₀ ∈ M →
      ∀ x ∈ M, v₀ ≤ x := by
    intro M hM hv₀M x hx
    rcases eq_or_ne x v₀ with rfl | hne
    · exact le_rfl
    · rcases hM (mem_coe.mpr hv₀M) (mem_coe.mpr hx) (Ne.symm hne) with h | h
      · exact h
      · exact False.elim (hv₀ x (lt_of_le_of_ne h hne))
  have hproj_map : ∀ M : Finset P, proj (M.map emb) = M := by
    intro M
    ext x
    simp [proj, hemb]
  have hproj_insert : ∀ M : Finset P, proj (insert ⟨none⟩ (M.map emb)) = M := by
    intro M
    ext x
    simp [proj, hemb]
  have hproj_lift : ∀ M : Finset P, proj (lift M) = M := by
    intro M
    dsimp only [lift]
    split_ifs
    · exact hproj_insert M
    · exact hproj_map M
  have hlift_mem : ∀ M ∈ maxChains P, lift M ∈ maxChains (BelowExt P v₀) := by
    intro M hM
    rw [mem_maxChains_iff] at hM ⊢
    dsimp only [lift]
    split_ifs with hv₀M
    · have hch : IsChain (· ≤ ·)
          ((insert ⟨none⟩ (M.map emb) : Finset (BelowExt P v₀)) : Set (BelowExt P v₀)) := by
        rw [coe_insert]
        refine (hmap_ch hM.1).insert fun u hu _ ↦ ?_
        obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp hu)
        exact Or.inl (hv₀_le_of_chain hM.1 hv₀M x hx)
      refine ⟨hch, fun D hD hsub ↦ ?_⟩
      have hMD : M ⊆ proj D := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, hsub (mem_insert_of_mem (mem_map.mpr ⟨x, hx, rfl⟩))⟩
      have hDM : proj D ⊆ M := hM.2 (hproj_ch hD) hMD
      intro u hu
      rcases u with ⟨_ | x⟩
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_map.mpr ⟨x, hDM (mem_filter.mpr ⟨mem_univ _, hu⟩), rfl⟩)
    · refine ⟨hmap_ch hM.1, fun D hD hsub ↦ ?_⟩
      have hMD : M ⊆ proj D := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, hsub (mem_map.mpr ⟨x, hx, rfl⟩)⟩
      have hDM : proj D ⊆ M := hM.2 (hproj_ch hD) hMD
      have hnone_not : (⟨none⟩ : BelowExt P v₀) ∉ D := by
        intro hnone
        have hv₀_comp : ∀ x ∈ M, v₀ ≤ x ∨ x ≤ v₀ := by
          intro x hx
          have hxD : (⟨some x⟩ : BelowExt P v₀) ∈ D := hsub (mem_map.mpr ⟨x, hx, rfl⟩)
          rcases hD (mem_coe.mpr hnone) (mem_coe.mpr hxD) (by simp) with h | h
          · exact Or.inl h
          · exact False.elim (belowExt_not_some_le_none h)
        have hins_ch : IsChain (· ≤ ·) ((insert v₀ M : Finset P) : Set P) := by
          rw [coe_insert]
          exact hM.1.insert fun y hy _ ↦ hv₀_comp y (mem_coe.mp hy)
        exact hv₀M (hM.2 hins_ch (subset_insert v₀ M) (mem_insert_self v₀ M))
      intro u hu
      rcases u with ⟨_ | x⟩
      · exact False.elim (hnone_not hu)
      · exact mem_map.mpr ⟨x, hDM (mem_filter.mpr ⟨mem_univ _, hu⟩), rfl⟩
  have hproj_mem : ∀ N ∈ maxChains (BelowExt P v₀), proj N ∈ maxChains P ∧ lift (proj N) = N := by
    intro N hN
    rw [mem_maxChains_iff] at hN
    by_cases hnone : (⟨none⟩ : BelowExt P v₀) ∈ N
    · have hv₀_le : ∀ x ∈ proj N, v₀ ≤ x := by
        intro x hx
        have hxN : (⟨some x⟩ : BelowExt P v₀) ∈ N := (mem_filter.mp hx).2
        rcases hN.1 (mem_coe.mpr hnone) (mem_coe.mpr hxN) (by simp) with h | h
        · exact h
        · exact False.elim (belowExt_not_some_le_none h)
      have hv₀_in : v₀ ∈ proj N := by
        have hins_ch : IsChain (· ≤ ·)
            ((insert ⟨some v₀⟩ N : Finset (BelowExt P v₀)) : Set (BelowExt P v₀)) := by
          rw [coe_insert]
          refine hN.1.insert fun u hu _ ↦ ?_
          rcases u with ⟨_ | x⟩
          · exact Or.inr (le_rfl : v₀ ≤ v₀)
          · exact Or.inl (hv₀_le x (mem_filter.mpr ⟨mem_univ _, mem_coe.mp hu⟩))
        have hmem : (⟨some v₀⟩ : BelowExt P v₀) ∈ N :=
          hN.2 hins_ch (subset_insert _ N) (mem_insert_self _ N)
        exact mem_filter.mpr ⟨mem_univ _, hmem⟩
      have hN_eq : insert ⟨none⟩ ((proj N).map emb) = N := by
        ext u
        rcases u with ⟨_ | x⟩
        · simp [hnone, hemb]
        · simp [proj, hemb]
      have hmax : Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) (proj N) := by
        refine ⟨hproj_ch hN.1, fun D hD hsub ↦ ?_⟩
        have hD_ch : IsChain (· ≤ ·)
            ((insert ⟨none⟩ (D.map emb) : Finset (BelowExt P v₀)) : Set (BelowExt P v₀)) := by
          rw [coe_insert]
          refine (hmap_ch hD).insert fun u hu _ ↦ ?_
          obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp hu)
          exact Or.inl (hv₀_le_of_chain hD (hsub hv₀_in) x hx)
        have hND : N ⊆ insert ⟨none⟩ (D.map emb) := by
          rw [← hN_eq]
          exact insert_subset_insert _ (map_subset_map.mpr hsub)
        have hDN : insert ⟨none⟩ (D.map emb) ⊆ N := hN.2 hD_ch hND
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, hDN (mem_insert_of_mem (mem_map.mpr ⟨x, hx, rfl⟩))⟩
      refine ⟨mem_maxChains_iff.mpr hmax, ?_⟩
      simpa [lift, hv₀_in] using hN_eq
    · have hN_eq : (proj N).map emb = N := by
        ext u
        rcases u with ⟨_ | x⟩
        · simp [hnone, hemb]
        · simp [proj, hemb]
      have hv₀_not : v₀ ∉ proj N := by
        intro hv₀M
        have hins_ch : IsChain (· ≤ ·)
            ((insert ⟨none⟩ N : Finset (BelowExt P v₀)) : Set (BelowExt P v₀)) := by
          rw [coe_insert]
          refine hN.1.insert fun u hu _ ↦ ?_
          rcases u with ⟨_ | x⟩
          · exact Or.inl trivial
          · exact Or.inl (hv₀_le_of_chain (hproj_ch hN.1) hv₀M x
              (mem_filter.mpr ⟨mem_univ _, mem_coe.mp hu⟩))
        exact hnone (hN.2 hins_ch (subset_insert _ N) (mem_insert_self _ N))
      have hmax : Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) (proj N) := by
        refine ⟨hproj_ch hN.1, fun D hD hsub ↦ ?_⟩
        have hND : N ⊆ D.map emb := by
          rw [← hN_eq]
          exact map_subset_map.mpr hsub
        have hDN : D.map emb ⊆ N := hN.2 (hmap_ch hD) hND
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, hDN (mem_map.mpr ⟨x, hx, rfl⟩)⟩
      refine ⟨mem_maxChains_iff.mpr hmax, ?_⟩
      simpa [lift, hv₀_not] using hN_eq
  unfold maxChainCount
  symm
  refine Finset.card_bij (fun M _ ↦ lift M) hlift_mem ?_ ?_
  · intro M₁ _ M₂ _ heq
    have := congrArg proj heq
    rwa [hproj_lift, hproj_lift] at this
  · intro N hN
    exact ⟨proj N, (hproj_mem N hN).1, (hproj_mem N hN).2⟩

/-! ### Edge-subdivision one-point extension -/

private structure SubdivExt (P : Type u) [PartialOrder P] {a b : P} (hab : a ⋖ b) : Type u where
  val : Option P

private def subdivExtLe {P : Type u} [PartialOrder P] {a b : P} (hab : a ⋖ b) :
    SubdivExt P hab → SubdivExt P hab → Prop
  | ⟨none⟩, ⟨none⟩ => True
  | ⟨some x⟩, ⟨none⟩ => x ≤ a
  | ⟨none⟩, ⟨some y⟩ => b ≤ y
  | ⟨some x⟩, ⟨some y⟩ => x ≤ y

private instance instPartialOrderSubdivExt {P : Type u} [PartialOrder P] {a b : P}
    {hab : a ⋖ b} : PartialOrder (SubdivExt P hab) where
  le := subdivExtLe hab
  le_refl u := by
    rcases u with ⟨_ | x⟩
    · trivial
    · exact le_rfl
  le_trans u v w huv hvw := by
    rcases u with ⟨_ | x⟩ <;> rcases v with ⟨_ | y⟩ <;> rcases w with ⟨_ | z⟩
    · trivial
    · exact hvw
    · trivial
    · exact huv.trans hvw
    · exact huv
    · exact huv.trans (hab.lt.le.trans hvw)
    · exact huv.trans hvw
    · exact huv.trans hvw
  le_antisymm u v huv hvu := by
    rcases u with ⟨_ | x⟩ <;> rcases v with ⟨_ | y⟩
    · rfl
    · exact False.elim (hab.lt.not_ge (huv.trans hvu))
    · exact False.elim (hab.lt.not_ge (hvu.trans huv))
    · exact congrArg (SubdivExt.mk ∘ some) (le_antisymm huv hvu)

private instance instFintypeSubdivExt {P : Type u} [PartialOrder P] [Fintype P] {a b : P}
    {hab : a ⋖ b} : Fintype (SubdivExt P hab) :=
  Fintype.ofEquiv (Option P)
    { toFun := SubdivExt.mk
      invFun := SubdivExt.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_subdivExt {P : Type u} [PartialOrder P] [Fintype P] {a b : P}
    (hab : a ⋖ b) :
    Fintype.card (SubdivExt P hab) = Fintype.card P + 1 := by
  have e : SubdivExt P hab ≃ Option P :=
    { toFun := SubdivExt.val
      invFun := SubdivExt.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_option]

private def subdivExtEmb {P : Type u} [PartialOrder P] {a b : P} (hab : a ⋖ b) :
    P ↪o SubdivExt P hab where
  toFun x := ⟨some x⟩
  inj' _ _ h := Option.some.inj (congrArg SubdivExt.val h)
  map_rel_iff' := Iff.rfl

private lemma subdivExt_some_lt_none {P : Type u} [PartialOrder P] {a b : P} {hab : a ⋖ b}
    {x : P} : (⟨some x⟩ : SubdivExt P hab) < ⟨none⟩ ↔ x ≤ a := by
  rw [lt_iff_le_not_ge]
  change (x ≤ a ∧ ¬ b ≤ x) ↔ x ≤ a
  exact ⟨And.left, fun hx ↦ ⟨hx, fun hbx ↦ hab.lt.not_ge (hbx.trans hx)⟩⟩

private lemma subdivExt_none_lt_some {P : Type u} [PartialOrder P] {a b : P} {hab : a ⋖ b}
    {y : P} : (⟨none⟩ : SubdivExt P hab) < ⟨some y⟩ ↔ b ≤ y := by
  rw [lt_iff_le_not_ge]
  change (b ≤ y ∧ ¬ y ≤ a) ↔ b ≤ y
  exact ⟨And.left, fun hy ↦ ⟨hy, fun hya ↦ hab.lt.not_ge (hy.trans hya)⟩⟩

private lemma subdivExt_some_lt_some {P : Type u} [PartialOrder P] {a b : P} {hab : a ⋖ b}
    {x y : P} : (⟨some x⟩ : SubdivExt P hab) < ⟨some y⟩ ↔ x < y :=
  (subdivExtEmb hab).lt_iff_lt

private lemma subdivExt_covBy_some_none {P : Type u} [PartialOrder P] {a b : P} {hab : a ⋖ b}
    {x : P} : (⟨some x⟩ : SubdivExt P hab) ⋖ ⟨none⟩ ↔ x = a := by
  constructor
  · rintro ⟨hlt, hbet⟩
    have hxa : x ≤ a := subdivExt_some_lt_none.mp hlt
    by_contra hne
    exact hbet (subdivExt_some_lt_some.mpr (lt_of_le_of_ne hxa hne))
      (subdivExt_some_lt_none.mpr le_rfl)
  · rintro rfl
    refine ⟨subdivExt_some_lt_none.mpr le_rfl, fun z h1 h2 ↦ ?_⟩
    rcases z with ⟨_ | w⟩
    · exact lt_irrefl _ h2
    · exact (subdivExt_some_lt_some.mp h1).not_ge (subdivExt_some_lt_none.mp h2)

private lemma subdivExt_covBy_none_some {P : Type u} [PartialOrder P] {a b : P} {hab : a ⋖ b}
    {y : P} : (⟨none⟩ : SubdivExt P hab) ⋖ ⟨some y⟩ ↔ y = b := by
  constructor
  · rintro ⟨hlt, hbet⟩
    have hby : b ≤ y := subdivExt_none_lt_some.mp hlt
    by_contra hne
    exact hbet (subdivExt_none_lt_some.mpr le_rfl)
      (subdivExt_some_lt_some.mpr (lt_of_le_of_ne hby (Ne.symm hne)))
  · rintro rfl
    refine ⟨subdivExt_none_lt_some.mpr le_rfl, fun z h1 h2 ↦ ?_⟩
    rcases z with ⟨_ | w⟩
    · exact lt_irrefl _ h1
    · exact (subdivExt_some_lt_some.mp h2).not_ge (subdivExt_none_lt_some.mp h1)

private lemma subdivExt_covBy_some_some {P : Type u} [PartialOrder P] {a b : P} {hab : a ⋖ b}
    {x y : P} : (⟨some x⟩ : SubdivExt P hab) ⋖ ⟨some y⟩ ↔ x ⋖ y ∧ ¬ (x = a ∧ y = b) := by
  constructor
  · rintro ⟨hlt, hbet⟩
    refine ⟨⟨subdivExt_some_lt_some.mp hlt, fun w hxw hwy ↦
      hbet (subdivExt_some_lt_some.mpr hxw) (subdivExt_some_lt_some.mpr hwy)⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact hbet (subdivExt_some_lt_none.mpr le_rfl) (subdivExt_none_lt_some.mpr le_rfl)
  · rintro ⟨⟨hlt, hbet⟩, hne⟩
    refine ⟨subdivExt_some_lt_some.mpr hlt, fun z h1 h2 ↦ ?_⟩
    rcases z with ⟨_ | w⟩
    · have hxa : x ≤ a := subdivExt_some_lt_none.mp h1
      have hby : b ≤ y := subdivExt_none_lt_some.mp h2
      have hxe : x = a := by
        by_contra hne'
        exact hbet (lt_of_le_of_ne hxa hne') (lt_of_lt_of_le hab.lt hby)
      have hye : y = b := by
        by_contra hne'
        exact hbet (lt_of_le_of_lt hxa hab.lt) (lt_of_le_of_ne hby (Ne.symm hne'))
      exact hne ⟨hxe, hye⟩
    · exact hbet (subdivExt_some_lt_some.mp h1) (subdivExt_some_lt_some.mp h2)

private lemma subdivExt_hasse_isTree {P : Type u} [PartialOrder P] [Finite P] {a b : P}
    (hab : a ⋖ b) (htree : (SimpleGraph.hasse P).IsTree) :
    (SimpleGraph.hasse (SubdivExt P hab)).IsTree := by
  classical
  cases nonempty_fintype P
  rw [SimpleGraph.isTree_iff_connected_and_card] at htree ⊢
  obtain ⟨hconn, hcard⟩ := htree
  have hadj_none : ∀ y : P,
      (SimpleGraph.hasse (SubdivExt P hab)).Adj ⟨none⟩ ⟨some y⟩ ↔ y = a ∨ y = b := by
    intro y
    simp only [SimpleGraph.hasse_adj, subdivExt_covBy_none_some, subdivExt_covBy_some_none]
    exact or_comm
  have hadj_some : ∀ x y : P,
      (SimpleGraph.hasse (SubdivExt P hab)).Adj ⟨some x⟩ ⟨some y⟩ ↔
        (SimpleGraph.hasse P).Adj x y ∧ s(x, y) ≠ s(a, b) := by
    intro x y
    simp only [SimpleGraph.hasse_adj, subdivExt_covBy_some_some, ne_eq, Sym2.eq_iff]
    constructor
    · rintro (⟨hxy, hne⟩ | ⟨hyx, hne⟩)
      · refine ⟨Or.inl hxy, ?_⟩
        rintro (h | ⟨rfl, rfl⟩)
        · exact hne h
        · exact hab.lt.not_gt hxy.lt
      · refine ⟨Or.inr hyx, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
        · exact hab.lt.not_gt hyx.lt
        · exact hne ⟨h2, h1⟩
    · rintro ⟨hxy | hyx, hne⟩
      · exact Or.inl ⟨hxy, fun h ↦ hne (Or.inl h)⟩
      · exact Or.inr ⟨hyx, fun ⟨h1, h2⟩ ↦ hne (Or.inr ⟨h2, h1⟩)⟩
  have hnone_a : (SimpleGraph.hasse (SubdivExt P hab)).Adj ⟨none⟩ ⟨some a⟩ :=
    (hadj_none a).mpr (Or.inl rfl)
  have hnone_b : (SimpleGraph.hasse (SubdivExt P hab)).Adj ⟨none⟩ ⟨some b⟩ :=
    (hadj_none b).mpr (Or.inr rfl)
  have hreach_adj : ∀ x y : P, (SimpleGraph.hasse P).Adj x y →
      (SimpleGraph.hasse (SubdivExt P hab)).Reachable ⟨some x⟩ ⟨some y⟩ := by
    intro x y hxy
    by_cases h : s(x, y) = s(a, b)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnone_a.symm.reachable.trans hnone_b.reachable
      · exact hnone_b.symm.reachable.trans hnone_a.reachable
    · exact ((hadj_some x y).mpr ⟨hxy, h⟩).reachable
  have hreach_some : ∀ x y : P,
      (SimpleGraph.hasse (SubdivExt P hab)).Reachable ⟨some x⟩ ⟨some y⟩ := by
    intro x y
    obtain ⟨w⟩ := hconn x y
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hreach_adj _ _ hadj).trans ih
  have hconn' : (SimpleGraph.hasse (SubdivExt P hab)).Connected := by
    have : Nonempty (SubdivExt P hab) := ⟨⟨none⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    rcases u with ⟨_ | x⟩ <;> rcases v with ⟨_ | y⟩
    · exact SimpleGraph.Reachable.refl _
    · exact hnone_a.reachable.trans (hreach_some a y)
    · exact (hreach_some x a).trans hnone_a.symm.reachable
    · exact hreach_some x y
  refine ⟨hconn', ?_⟩
  let emb : P ↪ SubdivExt P hab := (subdivExtEmb hab).toEmbedding
  let mapEdge : Sym2 P ↪ Sym2 (SubdivExt P hab) :=
    ⟨Sym2.map emb, Sym2.map.injective emb.injective⟩
  have hne_none : ∀ x : P, emb x ≠ ⟨none⟩ :=
    fun _ h ↦ nomatch congrArg SubdivExt.val h
  have hnotmem_none : ∀ u : SubdivExt P hab,
      s((⟨none⟩ : SubdivExt P hab), u) ∉
        ((SimpleGraph.hasse P).edgeFinset.erase s(a, b)).map mapEdge :=
    fun _ ↦ notMem_map_sym2_of_notMem_range emb hne_none _
  have hedge_eq : (SimpleGraph.hasse (SubdivExt P hab)).edgeFinset =
      insert s((⟨none⟩ : SubdivExt P hab), ⟨some a⟩)
        (insert s((⟨none⟩ : SubdivExt P hab), ⟨some b⟩)
          (((SimpleGraph.hasse P).edgeFinset.erase s(a, b)).map mapEdge)) := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    rcases u with ⟨_ | x⟩ <;> rcases v with ⟨_ | y⟩
    · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_insert,
        hnotmem_none, or_false, Sym2.eq_iff]
      constructor
      · intro h
        exact False.elim ((SimpleGraph.hasse (SubdivExt P hab)).loopless.irrefl _ h)
      · rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)) <;>
          exact nomatch congrArg SubdivExt.val h
    · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_insert,
        hnotmem_none, or_false, Sym2.eq_iff, hadj_none]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl (Or.inl ⟨trivial, rfl⟩)
        · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩))
        · exact Or.inl (Option.some.inj (congrArg SubdivExt.val h))
        · exact nomatch congrArg SubdivExt.val h
        · exact Or.inr (Option.some.inj (congrArg SubdivExt.val h))
        · exact nomatch congrArg SubdivExt.val h
    · rw [Sym2.eq_swap]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_insert,
        hnotmem_none, or_false, Sym2.eq_iff, hadj_none]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl (Or.inl ⟨trivial, rfl⟩)
        · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩))
        · exact Or.inl (Option.some.inj (congrArg SubdivExt.val h))
        · exact nomatch congrArg SubdivExt.val h
        · exact Or.inr (Option.some.inj (congrArg SubdivExt.val h))
        · exact nomatch congrArg SubdivExt.val h
    · have hnot_a : s((⟨some x⟩ : SubdivExt P hab), ⟨some y⟩) ≠ s(⟨none⟩, ⟨some a⟩) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch congrArg SubdivExt.val h
      have hnot_b : s((⟨some x⟩ : SubdivExt P hab), ⟨some y⟩) ≠ s(⟨none⟩, ⟨some b⟩) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> exact nomatch congrArg SubdivExt.val h
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_insert,
        or_iff_right hnot_a, mem_insert, or_iff_right hnot_b]
      change (SimpleGraph.hasse (SubdivExt P hab)).Adj ⟨some x⟩ ⟨some y⟩ ↔
        s(emb x, emb y) ∈ ((SimpleGraph.hasse P).edgeFinset.erase s(a, b)).map mapEdge
      rw [mem_map_sym2_iff emb, mem_erase, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, hadj_some, and_comm]
  have hnotmem_a : s((⟨none⟩ : SubdivExt P hab), ⟨some a⟩) ∉
      insert s((⟨none⟩ : SubdivExt P hab), ⟨some b⟩)
        (((SimpleGraph.hasse P).edgeFinset.erase s(a, b)).map mapEdge) := by
    rw [mem_insert]
    rintro (h | h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hab.lt.ne (Option.some.inj (congrArg SubdivExt.val h2))
      · exact nomatch congrArg SubdivExt.val h1
    · exact hnotmem_none _ h
  have hab_mem : s(a, b) ∈ (SimpleGraph.hasse P).edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (Or.inl hab)
  have hpos : 1 ≤ (SimpleGraph.hasse P).edgeFinset.card :=
    Finset.card_pos.mpr ⟨s(a, b), hab_mem⟩
  rw [natCard_edgeSet_eq_card_edgeFinset, Nat.card_eq_fintype_card] at hcard ⊢
  rw [hedge_eq, card_insert_of_notMem hnotmem_a, card_insert_of_notMem (hnotmem_none _),
    card_map, card_erase_of_mem hab_mem, card_subdivExt]
  omega

private lemma subdivExt_maxChainCount {P : Type u} [PartialOrder P] [Fintype P] {a b : P}
    (hab : a ⋖ b) :
    maxChainCount (SubdivExt P hab) = maxChainCount P := by
  classical
  let emb : P ↪ SubdivExt P hab := (subdivExtEmb hab).toEmbedding
  have hemb : ∀ x : P, emb x = ⟨some x⟩ := fun _ ↦ rfl
  let lift : Finset P → Finset (SubdivExt P hab) := fun M ↦
    if a ∈ M ∧ b ∈ M then insert ⟨none⟩ (M.map emb) else M.map emb
  let proj : Finset (SubdivExt P hab) → Finset P := fun N ↦
    Finset.univ.filter fun x : P ↦ (⟨some x⟩ : SubdivExt P hab) ∈ N
  have hproj_ch : ∀ {N : Finset (SubdivExt P hab)},
      IsChain (· ≤ ·) (N : Set (SubdivExt P hab)) → IsChain (· ≤ ·) (proj N : Set P) := by
    intro N hN x hx y hy hne
    have hx' : (⟨some x⟩ : SubdivExt P hab) ∈ (N : Set (SubdivExt P hab)) :=
      (mem_filter.mp (mem_coe.mp hx)).2
    have hy' : (⟨some y⟩ : SubdivExt P hab) ∈ (N : Set (SubdivExt P hab)) :=
      (mem_filter.mp (mem_coe.mp hy)).2
    have hne' : (⟨some x⟩ : SubdivExt P hab) ≠ ⟨some y⟩ := fun h ↦
      hne (Option.some.inj (congrArg SubdivExt.val h))
    exact hN hx' hy' hne'
  have hmap_ch : ∀ {M : Finset P},
      IsChain (· ≤ ·) (M : Set P) →
        IsChain (· ≤ ·) ((M.map emb : Finset (SubdivExt P hab)) : Set (SubdivExt P hab)) := by
    intro M hM u hu v hv hne
    obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := mem_map.mp (mem_coe.mp hv)
    exact hM hx hy fun h ↦ hne (congrArg emb h)
  have hcomp_ab : ∀ {M : Finset P}, IsChain (· ≤ ·) (M : Set P) → a ∈ M → b ∈ M →
      ∀ x ∈ M, x ≤ a ∨ b ≤ x := by
    intro M hM haM hbM x hx
    by_cases hxa : x ≤ a
    · exact Or.inl hxa
    · have hax : a < x := by
        rcases eq_or_ne a x with rfl | hne
        · exact False.elim (hxa le_rfl)
        · rcases hM (mem_coe.mpr haM) (mem_coe.mpr hx) hne with h | h
          · exact lt_of_le_of_ne h hne
          · exact False.elim (hxa h)
      rcases eq_or_ne b x with rfl | hne
      · exact Or.inr le_rfl
      · rcases hM (mem_coe.mpr hbM) (mem_coe.mpr hx) hne with h | h
        · exact Or.inr h
        · exact False.elim (hab.2 hax (lt_of_le_of_ne h (Ne.symm hne)))
  have hproj_map : ∀ M : Finset P, proj (M.map emb) = M := by
    intro M
    ext x
    simp [proj, hemb]
  have hproj_insert : ∀ M : Finset P, proj (insert ⟨none⟩ (M.map emb)) = M := by
    intro M
    ext x
    simp [proj, hemb]
  have hproj_lift : ∀ M : Finset P, proj (lift M) = M := by
    intro M
    dsimp only [lift]
    split_ifs
    · exact hproj_insert M
    · exact hproj_map M
  have hlift_mem : ∀ M ∈ maxChains P, lift M ∈ maxChains (SubdivExt P hab) := by
    intro M hM
    rw [mem_maxChains_iff] at hM ⊢
    dsimp only [lift]
    split_ifs with habM
    · have hch : IsChain (· ≤ ·)
          ((insert ⟨none⟩ (M.map emb) : Finset (SubdivExt P hab)) : Set (SubdivExt P hab)) := by
        rw [coe_insert]
        refine (hmap_ch hM.1).insert fun u hu _ ↦ ?_
        obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp hu)
        exact (hcomp_ab hM.1 habM.1 habM.2 x hx).symm
      refine ⟨hch, fun D hD hsub ↦ ?_⟩
      have hMD : M ⊆ proj D := fun x hx ↦
        mem_filter.mpr ⟨mem_univ _, hsub (mem_insert_of_mem (mem_map.mpr ⟨x, hx, rfl⟩))⟩
      have hDM : proj D ⊆ M := hM.2 (hproj_ch hD) hMD
      intro u hu
      rcases u with ⟨_ | x⟩
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_map.mpr ⟨x, hDM (mem_filter.mpr ⟨mem_univ _, hu⟩), rfl⟩)
    · refine ⟨hmap_ch hM.1, fun D hD hsub ↦ ?_⟩
      have hMD : M ⊆ proj D := fun x hx ↦
        mem_filter.mpr ⟨mem_univ _, hsub (mem_map.mpr ⟨x, hx, rfl⟩)⟩
      have hDM : proj D ⊆ M := hM.2 (hproj_ch hD) hMD
      have hnone_not : (⟨none⟩ : SubdivExt P hab) ∉ D := by
        intro hnone
        have hcomp : ∀ x ∈ M, x ≤ a ∨ b ≤ x := by
          intro x hx
          have hxD : (⟨some x⟩ : SubdivExt P hab) ∈ D := hsub (mem_map.mpr ⟨x, hx, rfl⟩)
          exact (hD (mem_coe.mpr hnone) (mem_coe.mpr hxD) (by simp)).symm
        have haM : a ∈ M := by
          have hins : IsChain (· ≤ ·) ((insert a M : Finset P) : Set P) := by
            rw [coe_insert]
            refine hM.1.insert fun y hy _ ↦ ?_
            rcases hcomp y (mem_coe.mp hy) with h | h
            · exact Or.inr h
            · exact Or.inl (hab.lt.le.trans h)
          exact hM.2 hins (subset_insert a M) (mem_insert_self a M)
        have hbM : b ∈ M := by
          have hins : IsChain (· ≤ ·) ((insert b M : Finset P) : Set P) := by
            rw [coe_insert]
            refine hM.1.insert fun y hy _ ↦ ?_
            rcases hcomp y (mem_coe.mp hy) with h | h
            · exact Or.inr (h.trans hab.lt.le)
            · exact Or.inl h
          exact hM.2 hins (subset_insert b M) (mem_insert_self b M)
        exact habM ⟨haM, hbM⟩
      intro u hu
      rcases u with ⟨_ | x⟩
      · exact False.elim (hnone_not hu)
      · exact mem_map.mpr ⟨x, hDM (mem_filter.mpr ⟨mem_univ _, hu⟩), rfl⟩
  have hproj_mem : ∀ N ∈ maxChains (SubdivExt P hab),
      proj N ∈ maxChains P ∧ lift (proj N) = N := by
    intro N hN
    rw [mem_maxChains_iff] at hN
    by_cases hnone : (⟨none⟩ : SubdivExt P hab) ∈ N
    · have hcomp : ∀ x ∈ proj N, x ≤ a ∨ b ≤ x := by
        intro x hx
        have hxN : (⟨some x⟩ : SubdivExt P hab) ∈ N := (mem_filter.mp hx).2
        exact (hN.1 (mem_coe.mpr hnone) (mem_coe.mpr hxN) (by simp)).symm
      have ha_in : a ∈ proj N := by
        have hins : IsChain (· ≤ ·)
            ((insert ⟨some a⟩ N : Finset (SubdivExt P hab)) : Set (SubdivExt P hab)) := by
          rw [coe_insert]
          refine hN.1.insert fun u hu _ ↦ ?_
          rcases u with ⟨_ | x⟩
          · exact Or.inl (le_rfl : a ≤ a)
          · rcases hcomp x (mem_filter.mpr ⟨mem_univ _, mem_coe.mp hu⟩) with h | h
            · exact Or.inr h
            · exact Or.inl (hab.lt.le.trans h)
        exact mem_filter.mpr ⟨mem_univ _, hN.2 hins (subset_insert _ N) (mem_insert_self _ N)⟩
      have hb_in : b ∈ proj N := by
        have hins : IsChain (· ≤ ·)
            ((insert ⟨some b⟩ N : Finset (SubdivExt P hab)) : Set (SubdivExt P hab)) := by
          rw [coe_insert]
          refine hN.1.insert fun u hu _ ↦ ?_
          rcases u with ⟨_ | x⟩
          · exact Or.inr (le_rfl : b ≤ b)
          · rcases hcomp x (mem_filter.mpr ⟨mem_univ _, mem_coe.mp hu⟩) with h | h
            · exact Or.inr (h.trans hab.lt.le)
            · exact Or.inl h
        exact mem_filter.mpr ⟨mem_univ _, hN.2 hins (subset_insert _ N) (mem_insert_self _ N)⟩
      have hN_eq : insert ⟨none⟩ ((proj N).map emb) = N := by
        ext u
        rcases u with ⟨_ | x⟩
        · simp [hnone, hemb]
        · simp [proj, hemb]
      have hmax : Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) (proj N) := by
        refine ⟨hproj_ch hN.1, fun D hD hsub ↦ ?_⟩
        have hD_ch : IsChain (· ≤ ·)
            ((insert ⟨none⟩ (D.map emb) : Finset (SubdivExt P hab)) : Set (SubdivExt P hab)) := by
          rw [coe_insert]
          refine (hmap_ch hD).insert fun u hu _ ↦ ?_
          obtain ⟨x, hx, rfl⟩ := mem_map.mp (mem_coe.mp hu)
          exact (hcomp_ab hD (hsub ha_in) (hsub hb_in) x hx).symm
        have hND : N ⊆ insert ⟨none⟩ (D.map emb) := by
          rw [← hN_eq]
          exact insert_subset_insert _ (map_subset_map.mpr hsub)
        have hDN : insert ⟨none⟩ (D.map emb) ⊆ N := hN.2 hD_ch hND
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, hDN (mem_insert_of_mem (mem_map.mpr ⟨x, hx, rfl⟩))⟩
      refine ⟨mem_maxChains_iff.mpr hmax, ?_⟩
      simpa [lift, ha_in, hb_in] using hN_eq
    · have hN_eq : (proj N).map emb = N := by
        ext u
        rcases u with ⟨_ | x⟩
        · simp [hnone, hemb]
        · simp [proj, hemb]
      have hab_not : ¬ (a ∈ proj N ∧ b ∈ proj N) := by
        rintro ⟨haM, hbM⟩
        have hins : IsChain (· ≤ ·)
            ((insert ⟨none⟩ N : Finset (SubdivExt P hab)) : Set (SubdivExt P hab)) := by
          rw [coe_insert]
          refine hN.1.insert fun u hu _ ↦ ?_
          rcases u with ⟨_ | x⟩
          · exact Or.inl trivial
          · exact (hcomp_ab (hproj_ch hN.1) haM hbM x
              (mem_filter.mpr ⟨mem_univ _, mem_coe.mp hu⟩)).symm
        exact hnone (hN.2 hins (subset_insert _ N) (mem_insert_self _ N))
      have hmax : Maximal (fun S : Finset P ↦ IsChain (· ≤ ·) (S : Set P)) (proj N) := by
        refine ⟨hproj_ch hN.1, fun D hD hsub ↦ ?_⟩
        have hND : N ⊆ D.map emb := by
          rw [← hN_eq]
          exact map_subset_map.mpr hsub
        have hDN : D.map emb ⊆ N := hN.2 (hmap_ch hD) hND
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _, hDN (mem_map.mpr ⟨x, hx, rfl⟩)⟩
      refine ⟨mem_maxChains_iff.mpr hmax, ?_⟩
      simpa [lift, hab_not] using hN_eq
  unfold maxChainCount
  symm
  refine Finset.card_bij (fun M _ ↦ lift M) hlift_mem ?_ ?_
  · intro M₁ _ M₂ _ heq
    have := congrArg proj heq
    rwa [hproj_lift, hproj_lift] at this
  · intro N hN
    exact ⟨proj N, (hproj_mem N hN).1, (hproj_mem N hN).2⟩

/-! ### Bukh's height-preserving one-element extension step -/

private def HasGoodExtension (P : Type u) [PartialOrder P] [Fintype P] : Prop :=
  ∃ (Q : Type u) (_ : PartialOrder Q) (_ : Fintype Q),
    (SimpleGraph.hasse Q).IsTree ∧
    Order.posetDepth Q = Order.posetDepth P ∧
    maxChainCount Q = maxChainCount P ∧
    Fintype.card Q = Fintype.card P + 1 ∧
    Nonempty (P ↪o Q)

private lemma exists_goodExtension_of_not_saturated {P : Type u} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) (hnsat : ¬ IsChainSaturated P) :
    HasGoodExtension P := by
  classical
  have hneP : Nonempty P := htree.connected.nonempty
  set k : ℕ := Order.posetDepth P
  rw [isChainSaturated_iff] at hnsat
  push Not at hnsat
  obtain ⟨C, hC_max, hC_ne⟩ := hnsat
  have hC_lt : #C < k := lt_of_le_of_ne (card_le_posetDepth_of_isChain hC_max.1) hC_ne
  set t : ℕ := #C
  have ht_pos : 0 < t := by
    by_contra ht0
    have hC_empty : C = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨x₀⟩ := hneP
    have hsub : C ⊆ ({x₀} : Finset P) := hC_empty ▸ empty_subset _
    have hrev : ({x₀} : Finset P) ⊆ C := hC_max.2 (by simp) hsub
    have : x₀ ∈ (∅ : Finset P) := hC_empty ▸ hrev (mem_singleton_self x₀)
    exact notMem_empty x₀ this
  obtain ⟨v, hv_mono, hv_range⟩ := exists_strictMono_range_eq_of_isChain hC_max.1
  have hv_mem : ∀ i : Fin t, v i ∈ C := fun i ↦
    mem_coe.mp (hv_range ▸ Set.mem_range_self i)
  have hmem_v : ∀ x ∈ C, ∃ i : Fin t, v i = x := fun x hx ↦
    Set.mem_range.mp (hv_range.symm ▸ mem_coe.mpr hx)
  have hv_min : ∀ x : P, ¬ x < v ⟨0, ht_pos⟩ := by
    intro x hx
    have hins : IsChain (· ≤ ·) ((insert x C : Finset P) : Set P) := by
      rw [coe_insert]
      refine hC_max.1.insert fun y hy _ ↦ ?_
      obtain ⟨j, rfl⟩ := hmem_v y (mem_coe.mp hy)
      exact Or.inl (hx.le.trans (hv_mono.monotone (Nat.zero_le j.1)))
    have hxC : x ∈ C := hC_max.2 hins (subset_insert x C) (mem_insert_self x C)
    obtain ⟨j, rfl⟩ := hmem_v x hxC
    exact hx.not_ge (hv_mono.monotone (Nat.zero_le j.1))
  have hv_max : ∀ x : P, ¬ v ⟨t - 1, by omega⟩ < x := by
    intro x hx
    have hins : IsChain (· ≤ ·) ((insert x C : Finset P) : Set P) := by
      rw [coe_insert]
      refine hC_max.1.insert fun y hy _ ↦ ?_
      obtain ⟨j, rfl⟩ := hmem_v y (mem_coe.mp hy)
      have hj : j ≤ ⟨t - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      exact Or.inr ((hv_mono.monotone hj).trans hx.le)
    have hxC : x ∈ C := hC_max.2 hins (subset_insert x C) (mem_insert_self x C)
    obtain ⟨j, rfl⟩ := hmem_v x hxC
    have hj : j ≤ ⟨t - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    exact hx.not_ge (hv_mono.monotone hj)
  have hv_cov : ∀ (m : ℕ) (hm : m + 1 < t), v ⟨m, by omega⟩ ⋖ v ⟨m + 1, hm⟩ := by
    intro m hm
    refine ⟨hv_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)), fun x h1 h2 ↦ ?_⟩
    have hins : IsChain (· ≤ ·) ((insert x C : Finset P) : Set P) := by
      rw [coe_insert]
      refine hC_max.1.insert fun y hy _ ↦ ?_
      obtain ⟨j, rfl⟩ := hmem_v y (mem_coe.mp hy)
      by_cases hjm : j.1 ≤ m
      · exact Or.inr ((hv_mono.monotone (Fin.mk_le_mk.mpr hjm)).trans h1.le)
      · exact Or.inl (h2.le.trans (hv_mono.monotone (Fin.mk_le_mk.mpr (by omega))))
    have hxC : x ∈ C := hC_max.2 hins (subset_insert x C) (mem_insert_self x C)
    obtain ⟨j, rfl⟩ := hmem_v x hxC
    by_cases hjm : j.1 ≤ m
    · exact h1.not_ge (hv_mono.monotone (Fin.mk_le_mk.mpr hjm))
    · exact h2.not_ge (hv_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
  by_contra hno
  have hind : ∀ i : ℕ, (hi : i < t) →
      ∃ D : Finset P, IsChain (· ≤ ·) (D : Set P) ∧
        k - i ≤ #D ∧ v ⟨i, hi⟩ ∈ D ∧ ∀ y ∈ D, v ⟨i, hi⟩ ≤ y := by
    intro i
    induction i with
    | zero =>
      intro hi
      let v₀ := v ⟨0, hi⟩
      have hge : k ≤ Order.posetDepth (BelowExt P v₀) :=
        posetDepth_le_of_orderEmbedding (belowExtEmb v₀)
      have hne_eq : Order.posetDepth (BelowExt P v₀) ≠ k := by
        intro heq
        exact hno ⟨BelowExt P v₀, inferInstance, inferInstance,
          belowExt_hasse_isTree htree, heq, belowExt_maxChainCount hv_min,
          card_belowExt v₀, ⟨belowExtEmb v₀⟩⟩
      have hgt : k + 1 ≤ Order.posetDepth (BelowExt P v₀) := by omega
      obtain ⟨E, hE_ch, hE_card⟩ := exists_isChain_card_eq_posetDepth (BelowExt P v₀)
      let D₀ : Finset P := Finset.univ.filter fun x : P ↦ (⟨some x⟩ : BelowExt P v₀) ∈ E
      have hD₀_ch : IsChain (· ≤ ·) (D₀ : Set P) := by
        intro x hx y hy hne
        have hxE : (⟨some x⟩ : BelowExt P v₀) ∈ (E : Set (BelowExt P v₀)) :=
          (mem_filter.mp (mem_coe.mp hx)).2
        have hyE : (⟨some y⟩ : BelowExt P v₀) ∈ (E : Set (BelowExt P v₀)) :=
          (mem_filter.mp (mem_coe.mp hy)).2
        exact hE_ch hxE hyE fun h ↦ hne (Option.some.inj (congrArg BelowExt.val h))
      have hD₀_le : #D₀ ≤ k := card_le_posetDepth_of_isChain hD₀_ch
      have hE_sub : E ⊆ insert ⟨none⟩ (D₀.map (belowExtEmb v₀).toEmbedding) := by
        intro u hu
        rcases u with ⟨_ | x⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
      have hnone_in : (⟨none⟩ : BelowExt P v₀) ∈ E := by
        by_contra hnone
        have hsub' : E ⊆ D₀.map (belowExtEmb v₀).toEmbedding := by
          intro u hu
          rcases u with ⟨_ | x⟩
          · exact False.elim (hnone hu)
          · exact mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩
        have hle : #E ≤ #D₀ := (card_le_card hsub').trans (card_map _).le
        omega
      have hE_card_le : #E ≤ #D₀ + 1 :=
        (card_le_card hE_sub).trans ((card_insert_le _ _).trans (by rw [card_map]))
      have hD₀_ge : k ≤ #D₀ := by omega
      have hv₀_le : ∀ y ∈ D₀, v₀ ≤ y := by
        intro y hy
        have hyE : (⟨some y⟩ : BelowExt P v₀) ∈ E := (mem_filter.mp hy).2
        rcases hE_ch (mem_coe.mpr hnone_in) (mem_coe.mpr hyE) (by simp) with h | h
        · exact h
        · exact False.elim (belowExt_not_some_le_none h)
      refine ⟨insert v₀ D₀, ?_, ?_, mem_insert_self _ _, ?_⟩
      · rw [coe_insert]
        exact hD₀_ch.insert fun y hy _ ↦ Or.inl (hv₀_le y (mem_coe.mp hy))
      · have hle : #D₀ ≤ #(insert v₀ D₀) := card_le_card (subset_insert _ _)
        omega
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy'
        · exact le_rfl
        · exact hv₀_le y hy'
    | succ m ih =>
      intro hi
      have hm : m < t := by omega
      obtain ⟨Dm, hDm_ch, hDm_card, hvm_in, hvm_le⟩ := ih hm
      let a := v ⟨m, hm⟩
      let b := v ⟨m + 1, hi⟩
      have hab : a ⋖ b := hv_cov m hi
      have hge : k ≤ Order.posetDepth (SubdivExt P hab) :=
        posetDepth_le_of_orderEmbedding (subdivExtEmb hab)
      have hne_eq : Order.posetDepth (SubdivExt P hab) ≠ k := by
        intro heq
        exact hno ⟨SubdivExt P hab, inferInstance, inferInstance,
          subdivExt_hasse_isTree hab htree, heq, subdivExt_maxChainCount hab,
          card_subdivExt hab, ⟨subdivExtEmb hab⟩⟩
      have hgt : k + 1 ≤ Order.posetDepth (SubdivExt P hab) := by omega
      obtain ⟨E, hE_ch, hE_card⟩ := exists_isChain_card_eq_posetDepth (SubdivExt P hab)
      let EP : Finset P := Finset.univ.filter fun x : P ↦ (⟨some x⟩ : SubdivExt P hab) ∈ E
      have hEP_ch : IsChain (· ≤ ·) (EP : Set P) := by
        intro x hx y hy hne
        have hxE : (⟨some x⟩ : SubdivExt P hab) ∈ (E : Set (SubdivExt P hab)) :=
          (mem_filter.mp (mem_coe.mp hx)).2
        have hyE : (⟨some y⟩ : SubdivExt P hab) ∈ (E : Set (SubdivExt P hab)) :=
          (mem_filter.mp (mem_coe.mp hy)).2
        exact hE_ch hxE hyE fun h ↦ hne (Option.some.inj (congrArg SubdivExt.val h))
      have hEP_le : #EP ≤ k := card_le_posetDepth_of_isChain hEP_ch
      have hE_sub : E ⊆ insert ⟨none⟩ (EP.map (subdivExtEmb hab).toEmbedding) := by
        intro u hu
        rcases u with ⟨_ | x⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
      have hnone_in : (⟨none⟩ : SubdivExt P hab) ∈ E := by
        by_contra hnone
        have hsub' : E ⊆ EP.map (subdivExtEmb hab).toEmbedding := by
          intro u hu
          rcases u with ⟨_ | x⟩
          · exact False.elim (hnone hu)
          · exact mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩
        have hle : #E ≤ #EP := (card_le_card hsub').trans (card_map _).le
        omega
      have hE_card_le : #E ≤ #EP + 1 :=
        (card_le_card hE_sub).trans ((card_insert_le _ _).trans (by rw [card_map]))
      have hEP_ge : k ≤ #EP := by omega
      let L : Finset P := EP.filter fun x ↦ x ≤ a
      let R : Finset P := EP.filter fun x ↦ b ≤ x
      have hL_ch : IsChain (· ≤ ·) (L : Set P) :=
        hEP_ch.mono (coe_subset.mpr (filter_subset _ _))
      have hR_ch : IsChain (· ≤ ·) (R : Set P) :=
        hEP_ch.mono (coe_subset.mpr (filter_subset _ _))
      have hLDm_ch : IsChain (· ≤ ·) ((L ∪ Dm : Finset P) : Set P) := by
        intro x hx y hy hne
        rcases mem_union.mp (mem_coe.mp hx) with hxL | hxD <;>
        rcases mem_union.mp (mem_coe.mp hy) with hyL | hyD
        · exact hL_ch (mem_coe.mpr hxL) (mem_coe.mpr hyL) hne
        · exact Or.inl ((mem_filter.mp hxL).2.trans (hvm_le y hyD))
        · exact Or.inr ((mem_filter.mp hyL).2.trans (hvm_le x hxD))
        · exact hDm_ch (mem_coe.mpr hxD) (mem_coe.mpr hyD) hne
      have hLDm_union : #(L ∪ Dm) ≤ k := card_le_posetDepth_of_isChain hLDm_ch
      have hLDm_inter : #(L ∩ Dm) ≤ 1 := by
        have hsub : L ∩ Dm ⊆ {a} := by
          intro x hx
          rw [mem_inter] at hx
          exact mem_singleton.mpr (le_antisymm (mem_filter.mp hx.1).2 (hvm_le x hx.2))
        exact (card_le_card hsub).trans (by simp)
      have hL_le : #L ≤ m + 1 := by
        have hcard_eq := card_union_add_card_inter L Dm
        omega
      have hLR_disj : Disjoint L R := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        exact hab.lt.not_ge ((mem_filter.mp hxR).2.trans (mem_filter.mp hxL).2)
      have hEP_eq : EP = L ∪ R := by
        ext x
        simp only [L, R, mem_union, mem_filter]
        constructor
        · intro hxEP
          have hxE : (⟨some x⟩ : SubdivExt P hab) ∈ E := (mem_filter.mp hxEP).2
          rcases hE_ch (mem_coe.mpr hnone_in) (mem_coe.mpr hxE) (by simp) with h | h
          · exact Or.inr ⟨hxEP, h⟩
          · exact Or.inl ⟨hxEP, h⟩
        · rintro (⟨hxEP, _⟩ | ⟨hxEP, _⟩) <;> exact hxEP
      have hR_ge : k - (m + 1) ≤ #R := by
        have hsum : #EP = #L + #R := by
          rw [hEP_eq, card_union_of_disjoint hLR_disj]
        omega
      refine ⟨insert b R, ?_, ?_, mem_insert_self _ _, ?_⟩
      · rw [coe_insert]
        exact hR_ch.insert fun y hy _ ↦ Or.inl (mem_filter.mp (mem_coe.mp hy)).2
      · have hle : #R ≤ #(insert b R) := card_le_card (subset_insert _ _)
        omega
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy'
        · exact le_rfl
        · exact (mem_filter.mp hy').2
  obtain ⟨D, _, hD_card, hvt_in, hvt_le⟩ := hind (t - 1) (by omega)
  have hD_two : 2 ≤ #D := by omega
  have hD_erase : (D.erase (v ⟨t - 1, by omega⟩)).Nonempty := by
    rw [← card_pos, card_erase_of_mem hvt_in]
    omega
  obtain ⟨w, hw⟩ := hD_erase
  rw [mem_erase] at hw
  exact hv_max w (lt_of_le_of_ne (hvt_le w hw.2) (Ne.symm hw.1))

/-! ### Main theorem: Bukh's Lemma 5 -/

private lemma exists_saturated_tree_poset_aux (n : ℕ) :
    ∀ (P : Type u) [PartialOrder P] [Fintype P],
      (SimpleGraph.hasse P).IsTree →
      maxChainCount P * Order.posetDepth P - Fintype.card P ≤ n →
      ∃ (Q : Type u) (_ : PartialOrder Q) (_ : Fintype Q),
        IsChainSaturated Q ∧ (SimpleGraph.hasse Q).IsTree ∧
        Order.posetDepth Q = Order.posetDepth P ∧ Nonempty (P ↪o Q) := by
  induction n with
  | zero =>
    intro P _ _ htree hgap
    by_cases hsat : IsChainSaturated P
    · exact ⟨P, inferInstance, inferInstance, hsat, htree, rfl, ⟨RelEmbedding.refl (· ≤ ·)⟩⟩
    · obtain ⟨P', _, _, _, hdepth', hcount', hcard', _⟩ :=
        exists_goodExtension_of_not_saturated htree hsat
      have hbound := card_le_maxChainCount_mul_posetDepth P'
      rw [hcard', hcount', hdepth'] at hbound
      omega
  | succ m ih =>
    intro P _ _ htree hgap
    by_cases hsat : IsChainSaturated P
    · exact ⟨P, inferInstance, inferInstance, hsat, htree, rfl, ⟨RelEmbedding.refl (· ≤ ·)⟩⟩
    · obtain ⟨P', _, _, htree', hdepth', hcount', hcard', ⟨e₁⟩⟩ :=
        exists_goodExtension_of_not_saturated htree hsat
      have hgap' : maxChainCount P' * Order.posetDepth P' - Fintype.card P' ≤ m := by
        rw [hcount', hdepth', hcard']
        omega
      obtain ⟨Q, _, _, hsatQ, htreeQ, hdepthQ, ⟨e₂⟩⟩ := ih P' htree' hgap'
      exact ⟨Q, inferInstance, inferInstance, hsatQ, htreeQ,
        hdepthQ.trans hdepth', ⟨e₁.trans e₂⟩⟩

/-- Every finite poset $P$ whose Hasse diagram is a tree embeds as an induced subposet into a
chain-saturated finite poset $\tilde{P}$ of the same height whose Hasse diagram is also a tree. -/
theorem exists_saturated_tree_poset_orderEmbedding {P : Type u} [PartialOrder P] [Fintype P]
    (htree : (SimpleGraph.hasse P).IsTree) :
    ∃ (Q : Type u) (_ : PartialOrder Q) (_ : Fintype Q),
      IsChainSaturated Q ∧ (SimpleGraph.hasse Q).IsTree ∧
      Order.posetDepth Q = Order.posetDepth P ∧ Nonempty (P ↪o Q) :=
  exists_saturated_tree_poset_aux (maxChainCount P * Order.posetDepth P - Fintype.card P)
    P htree le_rfl

end Papers.arxiv_0803_3840
