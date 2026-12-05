module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylwia Cichacz, Dalibor Froncek, Wenjie Xu,
   "Super edge-graceful paths", arXiv:0804.3640v1, https://arxiv.org/abs/0804.3640. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SuperEdgeGraceful

import PaperLib.Combinatorics.OrderedGraph.Basic

/-!
# Basic Path Edge-Labeling Infrastructure for Super Edge-Graceful Paths

This module establishes foundational tools for constructing and verifying super edge-graceful
labelings of path graphs `SimpleGraph.pathGraph n` from explicit lists of edge labels, adapted
from Cichacz, Froncek, and Xu (`arXiv:0804.3640v1`).

## Main declarations

* `Papers.«arxiv-0804.3640».pathEdgeEquiv`, `Papers.«arxiv-0804.3640».pathEdgeEquiv_apply`,
  `Papers.«arxiv-0804.3640».pathEdgeEquiv_symm_apply`: canonical equivalence between `Fin (n - 1)`
  and `(SimpleGraph.pathGraph n).edgeSet` sending `i` to `{i, i + 1}`.
* `Papers.«arxiv-0804.3640».pathEdgeLabelingOfList`, `Papers.«arxiv-0804.3640».vertexLabelAt`,
  `Papers.«arxiv-0804.3640».vertexSumList`, `Papers.«arxiv-0804.3640».length_vertexSumList`,
  `Papers.«arxiv-0804.3640».inducedVertexLabel_pathEdgeLabelingOfList`,
  `Papers.«arxiv-0804.3640».vertexSumList_append_zero_append`,
  `Papers.«arxiv-0804.3640».vertexSumList_map_neg`: list-based edge labelings on
  `SimpleGraph.pathGraph (L.length + 1)`, induced vertex label formulas, zero-bridge joining,
  and negation equivariance.
* `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_of_list`,
  `Papers.«arxiv-0804.3640».IsHalfSymmetricTarget`,
  `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_of_inv_join`,
  `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_of_bridge_lists`: sufficient conditions for a
  list of edge labels (and its half-symmetric or zero-bridge doubling) to yield a super
  edge-graceful path graph.
* `Papers.«arxiv-0804.3640».IsInversePathLabeling`,
  `Papers.«arxiv-0804.3640».isInversePathLabeling_pathEdgeLabelingOfList_map_neg`: inverse edge
  labelings on path graphs.
* `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_six`,
  `Papers.«arxiv-0804.3640».isSuperEdgeGraceful_pathGraph_ten`: super edge-gracefulness of the
  6-vertex and 10-vertex path graphs.

## Source correspondence

Corresponds to `labeling.tex`:
* `labeling.tex` (definition of inverse path labelings): `IsInversePathLabeling`,
  `isInversePathLabeling_pathEdgeLabelingOfList_map_neg`.
* `labeling.tex` (small path witnesses for `P_6` and `P_{10}`):
  `isSuperEdgeGraceful_pathGraph_six`, `isSuperEdgeGraceful_pathGraph_ten`.
* `labeling.tex` (general zero-edge joining of inverse-labeled paths):
  `pathEdgeLabelingOfList`, `vertexSumList_append_zero_append`, `vertexSumList_map_neg`,
  `isSuperEdgeGraceful_pathGraph_of_list`, `IsHalfSymmetricTarget`,
  `isSuperEdgeGraceful_pathGraph_of_inv_join`.
-/

@[expose] public section

namespace Papers.arxiv_0804_3640

/-! ### 1. Path Edge Indexing -/

section PathEdgeEquiv

/-- Canonical equivalence between `Fin (n - 1)` and `(SimpleGraph.pathGraph n).edgeSet`, mapping
index `i` to the edge `{i, i + 1}`. -/
def pathEdgeEquiv (n : ℕ) : Fin (n - 1) ≃ (SimpleGraph.pathGraph n).edgeSet where
  toFun i :=
    ⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩),
      (SimpleGraph.pathGraph n).mem_edgeSet.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))⟩
  invFun e :=
    ⟨Sym2.lift ⟨fun u v : Fin n ↦ min u.val v.val, fun u v ↦ Nat.min_comm u.val v.val⟩ e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
        change min u.val v.val < n - 1
        omega⟩
  left_inv i := by
    apply Fin.ext
    change min i.val (i.val + 1) = i.val
    exact Nat.min_eq_left (Nat.le_succ i.val)
  right_inv e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      apply Subtype.ext
      have hadj : u.val + 1 = v.val ∨ v.val + 1 = u.val :=
        SimpleGraph.pathGraph_adj.mp ((SimpleGraph.pathGraph n).mem_edgeSet.mp he)
      rcases hadj with huv | hvu
      · have hmin : min u.val v.val = u.val := Nat.min_eq_left (by omega)
        change s(⟨min u.val v.val, _⟩, ⟨min u.val v.val + 1, _⟩) = s(u, v)
        congr 1
        · exact Fin.ext hmin
        · exact Fin.ext (by dsimp only; omega)
      · have hmin : min u.val v.val = v.val := Nat.min_eq_right (by omega)
        change s(⟨min u.val v.val, _⟩, ⟨min u.val v.val + 1, _⟩) = s(u, v)
        rw [Sym2.eq_swap]
        congr 1
        · exact Fin.ext (by dsimp only; omega)
        · exact Fin.ext hmin

@[simp]
lemma pathEdgeEquiv_apply (n : ℕ) (i : Fin (n - 1)) :
    pathEdgeEquiv n i =
      ⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩),
        (SimpleGraph.pathGraph n).mem_edgeSet.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))⟩ :=
  rfl

@[simp]
lemma pathEdgeEquiv_symm_apply (n : ℕ) {i : ℕ} {hi : i < n} {hi1 : i + 1 < n}
    (he : s((⟨i, hi⟩ : Fin n), ⟨i + 1, hi1⟩) ∈ (SimpleGraph.pathGraph n).edgeSet) :
    (pathEdgeEquiv n).symm ⟨s(⟨i, hi⟩, ⟨i + 1, hi1⟩), he⟩ = ⟨i, by omega⟩ := by
  apply (pathEdgeEquiv n).injective
  simp

end PathEdgeEquiv

/-! ### 2. Edge Labeling and Vertex Sums from Integer Lists -/

section ListLabeling

/-- Edge labeling of `SimpleGraph.pathGraph (L.length + 1)` assigning `L[i]` to the `i`-th edge
`{i, i + 1}` for each `i : Fin L.length`. -/
def pathEdgeLabelingOfList (L : List ℤ) :
    (SimpleGraph.pathGraph (L.length + 1)).edgeSet → ℤ :=
  fun e ↦ L[((pathEdgeEquiv (L.length + 1)).symm e).val]

lemma pathEdgeLabelingOfList_def (L : List ℤ)
    (e : (SimpleGraph.pathGraph (L.length + 1)).edgeSet) :
    pathEdgeLabelingOfList L e = L[((pathEdgeEquiv (L.length + 1)).symm e).val] := rfl

lemma pathEdgeLabelingOfList_apply_equiv (L : List ℤ) (i : Fin L.length) :
    pathEdgeLabelingOfList L (pathEdgeEquiv (L.length + 1) i) = L[i.val] := by
  simp [pathEdgeLabelingOfList]

/-- Induced vertex label at vertex `v : Fin (L.length + 1)` determined by the edge-label list
`L`, given by the sum of `L[v - 1]` (when `0 < v`) and `L[v]` (when `v < L.length`). -/
def vertexLabelAt (L : List ℤ) (v : Fin (L.length + 1)) : ℤ :=
  (if hv0 : 0 < v.val then L[v.val - 1] else 0) +
    (if hvn : v.val < L.length then L[v.val] else 0)

lemma vertexLabelAt_def (L : List ℤ) (v : Fin (L.length + 1)) :
    vertexLabelAt L v =
      (if hv0 : 0 < v.val then L[v.val - 1] else 0) +
        (if hvn : v.val < L.length then L[v.val] else 0) := rfl

/-- The list of induced vertex labels `(vertexLabelAt L 0, ..., vertexLabelAt L L.length)` along
`SimpleGraph.pathGraph (L.length + 1)`. -/
def vertexSumList (L : List ℤ) : List ℤ :=
  (List.finRange (L.length + 1)).map (vertexLabelAt L)

lemma vertexSumList_def (L : List ℤ) :
    vertexSumList L = (List.finRange (L.length + 1)).map (vertexLabelAt L) := rfl

@[simp]
lemma length_vertexSumList (L : List ℤ) : (vertexSumList L).length = L.length + 1 := by
  simp [vertexSumList]

@[simp]
lemma getElem_vertexSumList (L : List ℤ) (i : ℕ) (hi : i < (vertexSumList L).length) :
    (vertexSumList L)[i] = vertexLabelAt L ⟨i, by simpa using hi⟩ := by
  simp [vertexSumList]

private def leftPathNeighborFinset (n : ℕ) (v : Fin n) : Finset (Fin n) :=
  if hv : 0 < v.val then {⟨v.val - 1, by omega⟩} else ∅

private def rightPathNeighborFinset (n : ℕ) (v : Fin n) : Finset (Fin n) :=
  if hv : v.val + 1 < n then {⟨v.val + 1, hv⟩} else ∅

private lemma pathGraph_neighborFinset_eq_union (n : ℕ) (v : Fin n) :
    (SimpleGraph.pathGraph n).neighborFinset v =
      leftPathNeighborFinset n v ∪ rightPathNeighborFinset n v := by
  ext u
  dsimp only [leftPathNeighborFinset, rightPathNeighborFinset]
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_union]
  split_ifs with h0 hn <;> simp [Fin.ext_iff] <;> omega

private lemma disjoint_left_right_pathNeighborFinset (n : ℕ) (v : Fin n) :
    Disjoint (leftPathNeighborFinset n v) (rightPathNeighborFinset n v) := by
  rw [Finset.disjoint_left]
  intro u hu0 hun
  dsimp only [leftPathNeighborFinset, rightPathNeighborFinset] at hu0 hun
  split_ifs at hu0 hun with h0 hn
  · simp only [Finset.mem_singleton, Fin.ext_iff] at hu0 hun
    omega
  · simp at hun
  · simp at hu0
  · simp at hu0

/-- At every vertex `v` of `SimpleGraph.pathGraph (L.length + 1)`, the induced vertex label of
`pathEdgeLabelingOfList L` agrees with `vertexLabelAt L v`. -/
theorem inducedVertexLabel_pathEdgeLabelingOfList (L : List ℤ) (v : Fin (L.length + 1)) :
    (SimpleGraph.pathGraph (L.length + 1)).inducedVertexLabel (pathEdgeLabelingOfList L) v =
      vertexLabelAt L v := by
  rcases v with ⟨v, hv⟩
  let G := SimpleGraph.pathGraph (L.length + 1)
  let term : Fin (L.length + 1) → ℤ := fun u ↦
    if hu : G.Adj ⟨v, hv⟩ u then pathEdgeLabelingOfList L ⟨s(⟨v, hv⟩, u), G.mem_edgeSet.mpr hu⟩
    else 0
  have hsum : G.inducedVertexLabel (pathEdgeLabelingOfList L) ⟨v, hv⟩ =
      ∑ u ∈ G.neighborFinset ⟨v, hv⟩, term u := by
    rw [SimpleGraph.inducedVertexLabel_def,
      ← Finset.sum_attach (G.neighborFinset ⟨v, hv⟩) term]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu : G.Adj ⟨v, hv⟩ u.1 := (G.mem_neighborFinset ⟨v, hv⟩ u.1).mp u.2
    dsimp only [term]
    split_ifs
    rfl
  rw [hsum, pathGraph_neighborFinset_eq_union,
    Finset.sum_union (disjoint_left_right_pathNeighborFinset (L.length + 1) ⟨v, hv⟩),
    vertexLabelAt_def]
  congr 1
  · dsimp only [leftPathNeighborFinset]
    split_ifs with hv0
    · have hadj : G.Adj ⟨v, hv⟩ ⟨v - 1, by omega⟩ :=
        SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp only; omega))
      rw [Finset.sum_singleton]
      simp only [term, hadj, ↓reduceDIte]
      have hedge :
          (⟨s(⟨v, hv⟩, ⟨v - 1, by omega⟩), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) =
            ⟨s(⟨v - 1, by omega⟩, ⟨(v - 1) + 1, by omega⟩),
              G.mem_edgeSet.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))⟩ := by
        apply Subtype.ext
        exact Sym2.eq_swap.trans (congrArg₂ Sym2.mk rfl (Fin.ext (by dsimp only; omega)))
      refine (congrArg (pathEdgeLabelingOfList L) hedge).trans ?_
      dsimp only [pathEdgeLabelingOfList]
      congr 1
      rw [pathEdgeEquiv_symm_apply]
    · simp
  · dsimp only [rightPathNeighborFinset]
    split_ifs with hvn1 hvn
    · have hadj : G.Adj ⟨v, hv⟩ ⟨v + 1, hvn1⟩ :=
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      rw [Finset.sum_singleton]
      simp only [term, hadj, ↓reduceDIte, pathEdgeLabelingOfList]
      congr 1
      rw [pathEdgeEquiv_symm_apply]
    · omega
    · omega
    · simp

/-- Joining two edge-label lists `L₁` and `L₂` across a `0`-labeled bridge edge concatenates
their induced vertex-sum lists. -/
theorem vertexSumList_append_zero_append (L₁ L₂ : List ℤ) :
    vertexSumList (L₁ ++ [0] ++ L₂) = vertexSumList L₁ ++ vertexSumList L₂ := by
  refine List.ext_getElem (by simp [List.length_append]; omega) fun i hi1 hi2 ↦ ?_
  rw [getElem_vertexSumList]
  by_cases hiL1 : i < L₁.length + 1
  · rw [List.getElem_append_left (by simpa using hiL1), getElem_vertexSumList]
    simp only [vertexLabelAt_def, List.getElem_append, List.length_append, List.length_singleton]
    split_ifs <;> simp only [List.getElem_singleton, zero_add, add_zero, add_left_inj] <;> omega
  · rw [List.getElem_append_right (by simpa using hiL1), getElem_vertexSumList]
    simp only [vertexLabelAt_def, length_vertexSumList, List.getElem_append, List.length_append,
      List.length_singleton]
    split_ifs <;> simp only [List.getElem_singleton, zero_add, add_zero, add_left_inj] <;>
      (try congr 1) <;> omega

/-- Negating every entry of an edge-label list negates every entry of its induced vertex-sum
list. -/
theorem vertexSumList_map_neg (L : List ℤ) :
    vertexSumList (L.map (-·)) = (vertexSumList L).map (-·) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_map, getElem_vertexSumList, getElem_vertexSumList]
  simp only [vertexLabelAt_def, List.length_map]
  split_ifs with hv0 hvn <;> simp
  omega

end ListLabeling

/-! ### 3. List-Based Super Edge-Graceful Criteria -/

section Criteria

/-- If an integer list `L` has no duplicates, lands inside `T(L.length)`, and its induced
vertex-sum list `vertexSumList L` has no duplicates and lands inside `T(L.length + 1)`, then
`SimpleGraph.pathGraph (L.length + 1)` is super edge-graceful. -/
theorem isSuperEdgeGraceful_pathGraph_of_list {L : List ℤ}
    (he_nodup : L.Nodup)
    (he_mem : ∀ x ∈ L, x ∈ SimpleGraph.superEdgeGracefulTargetFinset L.length)
    (hv_nodup : (vertexSumList L).Nodup)
    (hv_mem : ∀ y ∈ vertexSumList L,
      y ∈ SimpleGraph.superEdgeGracefulTargetFinset (L.length + 1)) :
    (SimpleGraph.pathGraph (L.length + 1)).IsSuperEdgeGraceful := by
  refine ⟨pathEdgeLabelingOfList L, SimpleGraph.IsSuperEdgeGracefulLabeling.of_bijOn_finset
    ?_ ?_ ?_ ?_⟩
  · intro e
    rw [SimpleGraph.card_edgeFinset_pathGraph, Nat.add_sub_cancel]
    exact he_mem _ (List.getElem_mem _)
  · intro e₁ e₂ heq
    have hidx : ((pathEdgeEquiv (L.length + 1)).symm e₁).val =
        ((pathEdgeEquiv (L.length + 1)).symm e₂).val :=
      (he_nodup.getElem_inj_iff).mp heq
    exact (pathEdgeEquiv (L.length + 1)).symm.injective (Fin.ext hidx)
  · intro v
    rw [inducedVertexLabel_pathEdgeLabelingOfList, Fintype.card_fin]
    have hmem : (vertexSumList L)[v.val] ∈ vertexSumList L := List.getElem_mem _
    rw [getElem_vertexSumList] at hmem
    exact hv_mem _ hmem
  · intro u v huv
    rw [inducedVertexLabel_pathEdgeLabelingOfList,
      inducedVertexLabel_pathEdgeLabelingOfList] at huv
    have huv' : (vertexSumList L)[u.val] = (vertexSumList L)[v.val] := by
      simpa using huv
    exact Fin.ext ((hv_nodup.getElem_inj_iff).mp huv')

/-- A list `S` of integers is a *half-symmetric target* of size `k` if `S.length = k`, the
absolute values of its entries are pairwise distinct, and every entry `x ∈ S` satisfies
`1 ≤ |x| ≤ k`. In this case `S ++ S.map (-·)` enumerates `{±1, ..., ±k}` without duplicates. -/
def IsHalfSymmetricTarget (S : List ℤ) (k : ℕ) : Prop :=
  S.length = k ∧ (S.map Int.natAbs).Nodup ∧ ∀ x ∈ S, 1 ≤ x.natAbs ∧ x.natAbs ≤ k

lemma isHalfSymmetricTarget_def (S : List ℤ) (k : ℕ) :
    IsHalfSymmetricTarget S k =
      (S.length = k ∧ (S.map Int.natAbs).Nodup ∧ ∀ x ∈ S, 1 ≤ x.natAbs ∧ x.natAbs ≤ k) := rfl

@[simp, grind =]
lemma isHalfSymmetricTarget_iff {S : List ℤ} {k : ℕ} :
    IsHalfSymmetricTarget S k ↔
      S.length = k ∧ (S.map Int.natAbs).Nodup ∧ ∀ x ∈ S, 1 ≤ x.natAbs ∧ x.natAbs ≤ k := Iff.rfl

private lemma IsHalfSymmetricTarget.nodup {S : List ℤ} {k : ℕ}
    (hS : IsHalfSymmetricTarget S k) : S.Nodup :=
  hS.2.1.of_map Int.natAbs

private lemma IsHalfSymmetricTarget.disjoint_map_neg {S : List ℤ} {k : ℕ}
    (hS : IsHalfSymmetricTarget S k) : ∀ a ∈ S, ∀ b ∈ S.map (-·), a ≠ b := by
  intro y hy b hb heq
  subst heq
  rw [List.mem_map] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  have hbounds := hS.2.2 x hx
  have hne : -x ≠ x := by
    intro h
    have : x = 0 := by omega
    subst this
    simp at hbounds
  rw [List.mem_iff_getElem] at hy hx
  obtain ⟨i, hi, hyi⟩ := hy
  obtain ⟨j, hj, hxj⟩ := hx
  have hij : i ≠ j := by
    intro h
    simp only [h] at hyi
    exact hne (hyi.symm.trans hxj)
  have habs : (S.map Int.natAbs)[i]'(by simpa using hi) =
      (S.map Int.natAbs)[j]'(by simpa using hj) := by
    simp only [List.getElem_map, hyi, hxj, Int.natAbs_neg]
  exact hij ((hS.2.1.getElem_inj_iff).mp habs)

private lemma IsHalfSymmetricTarget.nodup_append_map_neg {S : List ℤ} {k : ℕ}
    (hS : IsHalfSymmetricTarget S k) : (S ++ S.map (-·)).Nodup :=
  List.nodup_append.mpr ⟨hS.nodup, hS.nodup.map neg_injective, hS.disjoint_map_neg⟩

private lemma IsHalfSymmetricTarget.zero_notMem {S : List ℤ} {k : ℕ}
    (hS : IsHalfSymmetricTarget S k) : (0 : ℤ) ∉ S := by
  intro h0
  have h := hS.2.2 0 h0
  simp at h

private lemma IsHalfSymmetricTarget.nodup_append_zero_append_map_neg {S : List ℤ} {k : ℕ}
    (hS : IsHalfSymmetricTarget S k) : (S ++ [0] ++ S.map (-·)).Nodup := by
  have h0_not_neg : (0 : ℤ) ∉ S.map (-·) := by
    rw [List.mem_map]
    rintro ⟨x, hx, hx0⟩
    have : x = 0 := by omega
    subst this
    exact hS.zero_notMem hx
  have hleft : (S ++ [0]).Nodup := by
    refine List.nodup_append.mpr ⟨hS.nodup, List.nodup_singleton 0, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    exact fun h ↦ hS.zero_notMem (h ▸ ha)
  refine List.nodup_append.mpr ⟨hleft, hS.nodup.map neg_injective, ?_⟩
  intro a ha b hb
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact hS.disjoint_map_neg a ha b hb
  · exact fun h ↦ h0_not_neg (h ▸ hb)

private lemma IsHalfSymmetricTarget.mem_target_two_mul {S : List ℤ} {k : ℕ}
    (hS : IsHalfSymmetricTarget S k) {z : ℤ} (hz : z ∈ S ++ S.map (-·)) :
    z ∈ SimpleGraph.superEdgeGracefulTargetFinset (2 * k) := by
  rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv]
  rw [List.mem_append, List.mem_map] at hz
  rcases hz with hz | ⟨x, hx, rfl⟩
  · obtain ⟨h1, h2⟩ := hS.2.2 z hz
    refine ⟨?_, ?_, Or.inr ?_⟩ <;> omega
  · obtain ⟨h1, h2⟩ := hS.2.2 x hx
    refine ⟨?_, ?_, Or.inr ?_⟩ <;> omega

private lemma IsHalfSymmetricTarget.mem_target_two_mul_add_one {S : List ℤ} {k : ℕ}
    (hS : IsHalfSymmetricTarget S k) {z : ℤ} (hz : z ∈ S ++ [0] ++ S.map (-·)) :
    z ∈ SimpleGraph.superEdgeGracefulTargetFinset (2 * k + 1) := by
  rw [SimpleGraph.mem_superEdgeGracefulTargetFinset_iff]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [hdiv]
  simp only [hodd, true_or, and_true]
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at hz
  rcases hz with (hz | rfl) | ⟨x, hx, rfl⟩
  · obtain ⟨_, h2⟩ := hS.2.2 z hz
    omega
  · omega
  · obtain ⟨_, h2⟩ := hS.2.2 x hx
    omega

/-- **Inverse-path zero-bridge join**: if an edge-label list `L` and its induced vertex-sum list
`vertexSumList L` are both half-symmetric targets (of sizes `L.length` and `L.length + 1`), then
joining `L` and `L.map (-·)` by a `0`-labeled bridge edge yields a super edge-graceful labeling
of `SimpleGraph.pathGraph (2 * (L.length + 1))`. -/
theorem isSuperEdgeGraceful_pathGraph_of_inv_join {L : List ℤ}
    (hL : IsHalfSymmetricTarget L L.length)
    (hV : IsHalfSymmetricTarget (vertexSumList L) (L.length + 1)) :
    (SimpleGraph.pathGraph (2 * (L.length + 1))).IsSuperEdgeGraceful := by
  let L' := L ++ [0] ++ L.map (-·)
  have hlen' : L'.length = 2 * L.length + 1 := by
    simp [L', List.length_append]
    omega
  have hlen : L'.length + 1 = 2 * (L.length + 1) := by omega
  rw [← hlen]
  refine isSuperEdgeGraceful_pathGraph_of_list
    hL.nodup_append_zero_append_map_neg
    (fun x hx ↦ hlen' ▸ hL.mem_target_two_mul_add_one hx)
    ?_ ?_
  · dsimp only [L']
    rw [vertexSumList_append_zero_append, vertexSumList_map_neg]
    exact hV.nodup_append_map_neg
  · intro y hy
    dsimp only [L'] at hy
    rw [vertexSumList_append_zero_append, vertexSumList_map_neg] at hy
    rw [hlen]
    exact hV.mem_target_two_mul hy

lemma nodup_of_toFinset_eq {L : List ℤ} {S : Finset ℤ}
    (hlen : L.length = S.card)
    (hsub : ∀ x ∈ L, x ∈ S)
    (hsurj : ∀ x ∈ S, x ∈ L) : L.Nodup := by
  classical
  have hfin : L.toFinset = S := by
    ext x
    simp only [List.mem_toFinset]
    exact ⟨hsub x, hsurj x⟩
  have hdedup : L.dedup.length = L.length := by
    rw [← List.card_toFinset, hfin, hlen]
  exact List.dedup_eq_self.mp ((List.dedup_sublist L).eq_of_length hdedup)

lemma mem_vertexSumList_iff {L : List ℤ} {y : ℤ} :
    y ∈ vertexSumList L ↔ ∃ (v : ℕ) (hv : v < L.length + 1), vertexLabelAt L ⟨v, hv⟩ = y := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [length_vertexSumList] at hv
    exact ⟨v, hv, (getElem_vertexSumList L v _).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, by rw [length_vertexSumList]; exact hv, ?_⟩
    rw [getElem_vertexSumList]

lemma mem_vertexSumList_of_label {L : List ℤ} (v : ℕ) (hv : v < L.length + 1)
    {y : ℤ} (hval : vertexLabelAt L ⟨v, hv⟩ = y) :
    y ∈ vertexSumList L :=
  mem_vertexSumList_iff.mpr ⟨v, hv, hval⟩

lemma vertexLabelAt_of_list {L : List ℤ} {m : ℕ} (hm : L.length = m)
    {f : ℕ → ℤ} (hf : ∀ (i : ℕ) (hi : i < m), L[i]'(hm ▸ hi) = f i)
    (v : ℕ) (hv : v < L.length + 1) :
    vertexLabelAt L ⟨v, hv⟩ =
      (if 0 < v then f (v - 1) else 0) + (if v < m then f v else 0) := by
  rw [vertexLabelAt_def]
  dsimp only
  congr 1
  · split_ifs with hv0
    · exact hf (v - 1) (by omega)
    · rfl
  · split_ifs with hvl hvm hvm
    · exact hf v hvm
    · omega
    · omega
    · rfl

/-- **Zero-bridge list join**: if `L₁` and `L₂` are edge-label lists of total length `2 * M`
whose entries cover `T(2 * M + 1) \ {0}` and whose induced vertex-sum lists cover `T(2 * M + 2)`,
then joining `L₁` and `L₂` across a `0`-labeled bridge edge yields a super edge-graceful labeling
of `SimpleGraph.pathGraph (2 * M + 2)`. -/
theorem isSuperEdgeGraceful_of_bridge_lists {L₁ L₂ : List ℤ} {M : ℕ}
    (hlenE : L₁.length + L₂.length = 2 * M)
    (he_sub : ∀ x ∈ L₁ ++ L₂, x ∈ SimpleGraph.superEdgeGracefulTargetFinset (2 * M + 1))
    (he_surj : ∀ x ∈ SimpleGraph.superEdgeGracefulTargetFinset (2 * M + 1),
      x = 0 ∨ x ∈ L₁ ∨ x ∈ L₂)
    (hv_sub : ∀ y ∈ vertexSumList L₁ ++ vertexSumList L₂,
      y ∈ SimpleGraph.superEdgeGracefulTargetFinset (2 * M + 2))
    (hv_surj : ∀ y ∈ SimpleGraph.superEdgeGracefulTargetFinset (2 * M + 2),
      y ∈ vertexSumList L₁ ∨ y ∈ vertexSumList L₂) :
    (SimpleGraph.pathGraph (2 * M + 2)).IsSuperEdgeGraceful := by
  let L := L₁ ++ [0] ++ L₂
  have hlen : L.length = 2 * M + 1 := by
    simp only [L, List.length_append, List.length_singleton]
    omega
  have hlen1 : L.length + 1 = 2 * M + 2 := by omega
  have he_mem : ∀ x ∈ L, x ∈ SimpleGraph.superEdgeGracefulTargetFinset L.length := by
    intro x hx
    rw [hlen]
    simp only [L, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx1 | rfl) | hx2
    · exact he_sub x (List.mem_append_left _ hx1)
    · exact SimpleGraph.zero_mem_superEdgeGracefulTargetFinset_iff.mpr ⟨M, rfl⟩
    · exact he_sub x (List.mem_append_right _ hx2)
  have he_nodup : L.Nodup := by
    refine nodup_of_toFinset_eq
      (hlen.trans (SimpleGraph.card_superEdgeGracefulTargetFinset (2 * M + 1)).symm)
      (fun x hx ↦ hlen ▸ he_mem x hx) fun x hx ↦ ?_
    simp only [L, List.mem_append, List.mem_singleton]
    rcases he_surj x hx with rfl | hx1 | hx2
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl hx1)
    · exact Or.inr hx2
  have hv_mem : ∀ y ∈ vertexSumList L,
      y ∈ SimpleGraph.superEdgeGracefulTargetFinset (L.length + 1) := by
    intro y hy
    rw [hlen1]
    dsimp only [L] at hy
    rw [vertexSumList_append_zero_append] at hy
    exact hv_sub y hy
  have hv_nodup : (vertexSumList L).Nodup := by
    dsimp only [L]
    rw [vertexSumList_append_zero_append]
    refine nodup_of_toFinset_eq ?_ hv_sub fun y hy ↦ ?_
    · simp only [List.length_append, length_vertexSumList,
        SimpleGraph.card_superEdgeGracefulTargetFinset]
      omega
    · rw [List.mem_append]
      exact hv_surj y hy
  rw [← hlen1]
  exact isSuperEdgeGraceful_pathGraph_of_list he_nodup he_mem hv_nodup hv_mem

end Criteria

/-! ### 4. Inverse Path Labelings -/

section InverseLabeling

/-- Two edge labelings `f, f'` of `SimpleGraph.pathGraph m` are *inverse* to each other if
`f e = -f' e` for every edge `e` of `SimpleGraph.pathGraph m`. -/
def IsInversePathLabeling (m : ℕ) (f f' : (SimpleGraph.pathGraph m).edgeSet → ℤ) : Prop :=
  ∀ e, f e = -f' e

lemma isInversePathLabeling_def (m : ℕ) (f f' : (SimpleGraph.pathGraph m).edgeSet → ℤ) :
    IsInversePathLabeling m f f' = ∀ e, f e = -f' e := rfl

@[simp, grind =]
lemma isInversePathLabeling_iff {m : ℕ} {f f' : (SimpleGraph.pathGraph m).edgeSet → ℤ} :
    IsInversePathLabeling m f f' ↔ ∀ e, f e = -f' e := Iff.rfl

lemma IsInversePathLabeling.symm {m : ℕ} {f f' : (SimpleGraph.pathGraph m).edgeSet → ℤ}
    (h : IsInversePathLabeling m f f') : IsInversePathLabeling m f' f :=
  fun e ↦ by rw [h e, neg_neg]

lemma IsInversePathLabeling.inducedVertexLabel {m : ℕ}
    {f f' : (SimpleGraph.pathGraph m).edgeSet → ℤ} (h : IsInversePathLabeling m f f')
    (v : Fin m) :
    (SimpleGraph.pathGraph m).inducedVertexLabel f v =
      -(SimpleGraph.pathGraph m).inducedVertexLabel f' v := by
  have hfn : f = -f' := funext h
  rw [hfn, SimpleGraph.inducedVertexLabel_neg]

private lemma pathEdgeLabelingOfList_transport {m : ℕ} (L' : List ℤ) (hm : m = L'.length)
    (e : (SimpleGraph.pathGraph (m + 1)).edgeSet) :
    pathEdgeLabelingOfList L' (by rw [← hm]; exact e) =
      L'[((pathEdgeEquiv (m + 1)).symm e).val]'(by
        rw [← hm]; exact ((pathEdgeEquiv (m + 1)).symm e).isLt) := by
  subst hm
  rfl

/-- Negating an edge-label list `L` produces an inverse edge labeling on
`SimpleGraph.pathGraph (L.length + 1)`. -/
theorem isInversePathLabeling_pathEdgeLabelingOfList_map_neg (L : List ℤ) :
    IsInversePathLabeling (L.length + 1)
      (fun e ↦ pathEdgeLabelingOfList (L.map (-·)) (by rw [List.length_map]; exact e))
      (pathEdgeLabelingOfList L) := by
  intro e
  dsimp only
  rw [pathEdgeLabelingOfList_transport (L.map (-·)) (List.length_map _).symm e,
    List.getElem_map]
  rfl

end InverseLabeling

/-! ### 5. Small Concrete Path Witnesses (`P_6` and `P_{10}`) -/

section SmallWitnesses

/-- The 6-vertex path graph `P_6` is super edge-graceful, witnessed by the edge-label sequence
`(1, 2, 0, -2, -1)`. -/
theorem isSuperEdgeGraceful_pathGraph_six : (SimpleGraph.pathGraph 6).IsSuperEdgeGraceful :=
  isSuperEdgeGraceful_pathGraph_of_list (L := [1, 2, 0, -2, -1])
    (by decide) (by decide) (by decide) (by decide)

/-- The 10-vertex path graph `P_{10}` is super edge-graceful, witnessed by the edge-label sequence
`(4, 1, -4, 0, 3, -1, 2, -3, -2)`. -/
theorem isSuperEdgeGraceful_pathGraph_ten : (SimpleGraph.pathGraph 10).IsSuperEdgeGraceful :=
  isSuperEdgeGraceful_pathGraph_of_list (L := [4, 1, -4, 0, 3, -1, 2, -3, -2])
    (by decide) (by decide) (by decide) (by decide)

end SmallWitnesses

end Papers.arxiv_0804_3640
