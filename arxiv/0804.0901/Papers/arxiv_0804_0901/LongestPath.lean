module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Pan and Li-Lu Zhao, "Clique numbers of graphs and irreducible exact m-covers of Z",
arXiv:0804.0901v3 (2008-04-06), https://arxiv.org/abs/0804.0901. Original paper copyright (c) 2008
the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Order.Lattice.Nat

/-!
# Longest Path Partition Theorem (Section 4)

Formalizes the negative partition result for the longest-path-length functional `l(G)` from
Section 4 (*A Further Remark*) of Hao Pan and Li-Lu Zhao, *Clique numbers of graphs and
irreducible exact $m$-covers of $\mathbb{Z}$* (`arXiv:0804.0901v3`),
`main.tex`:

- `longestSimplePathLen`: the maximum length (number of edges) of a simple path in `G`.
- `exists_partition_longestSimplePathLen_lt`: every finite simple graph `G` with at least one edge
  admits a bipartition `{V₁, V₂}` of its vertex set such that `V₂` is an independent set and
  `longestSimplePathLen (G.induce V₁) < longestSimplePathLen G`.
- `longestSimplePathLen_induce_eq_zero_of_isIndepSet`: the induced subgraph on an independent set
  has longest simple path length `0`.
- `exists_bipartition_both_longestSimplePathLen_lt`: every finite simple graph `G` with
  `1 ≤ longestSimplePathLen G` admits a bipartition into nonempty subsets on both of which the
  longest simple path length strictly decreases, answering the Section 4 partition problem
  negatively for `l(·)`.
- `exists_kPartition_forall_longestSimplePathLen_lt`: every finite simple graph `G` with
  `1 ≤ longestSimplePathLen G` and every `k ≥ 2` admits a `k`-partition `U : Fin k → Set V` on
  every part of which the longest simple path length strictly decreases.
- `exists_graph_longestSimplePathLen_eq`: non-vacuity witness constructing, for every `m : ℕ`, a
  simple graph on `Fin (m + 1)` whose longest simple path length equals `m`.

## Main declarations

- `Papers.«arxiv-0804.0901».longestSimplePathLen`
- `Papers.«arxiv-0804.0901».longestSimplePathLen_def`
- `Papers.«arxiv-0804.0901».longestSimplePathLen_bddAbove`
- `Papers.«arxiv-0804.0901».one_le_longestSimplePathLen_of_adj`
- `Papers.«arxiv-0804.0901».exists_partition_longestSimplePathLen_lt`
- `Papers.«arxiv-0804.0901».longestSimplePathLen_induce_eq_zero_of_isIndepSet`
- `Papers.«arxiv-0804.0901».exists_bipartition_both_longestSimplePathLen_lt`
- `Papers.«arxiv-0804.0901».exists_kPartition_forall_longestSimplePathLen_lt`
- `Papers.«arxiv-0804.0901».exists_graph_longestSimplePathLen_eq`

## Source correspondence

- `main.tex`, Section 4 (`\label{s4}`):
  - Definition of `l(G)`: `longestSimplePathLen`
  - Theorem in Section 4: `exists_partition_longestSimplePathLen_lt`
  - Independent-set induced path length `l(G[V₂]) = 0`:
    `longestSimplePathLen_induce_eq_zero_of_isIndepSet`
  - Negative answer to the Section 4 general partition problem for `l(·)`:
    `exists_bipartition_both_longestSimplePathLen_lt`
  - Negative answer to the Section 4 `k`-partition problem (`main.tex:446-453`) for `l(·)`:
    `exists_kPartition_forall_longestSimplePathLen_lt`
  - Non-vacuity witness for every prescribed longest simple path length `m`:
    `exists_graph_longestSimplePathLen_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_0804_0901

open Finset Function

/-- The maximum length (edge count) of a simple path in a simple graph `G`. -/
noncomputable def longestSimplePathLen {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = m}

/-- Definitional unfolding of `longestSimplePathLen`. -/
theorem longestSimplePathLen_def {V : Type*} (G : SimpleGraph V) :
    longestSimplePathLen G =
      sSup {m : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = m} := rfl

/-- On a finite vertex type, simple path lengths are bounded above by `Nat.card V`. -/
theorem longestSimplePathLen_bddAbove {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = m} := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro m ⟨u, v, p, hp, rfl⟩
  have hle : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
  have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  omega

/-- Any simple path `p` in a finite graph has `p.length ≤ longestSimplePathLen G`. -/
theorem isPath_length_le_longestSimplePathLen {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length ≤ longestSimplePathLen G :=
  le_csSup (longestSimplePathLen_bddAbove G) ⟨u, v, p, hp, rfl⟩

/-- If `G` has an edge, then `1 ≤ longestSimplePathLen G`. -/
theorem one_le_longestSimplePathLen_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) :
    1 ≤ longestSimplePathLen G := by
  have hp : (SimpleGraph.Walk.cons hadj .nil).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨SimpleGraph.Walk.IsPath.nil, fun hmem ↦ hadj.ne (by simpa using hmem)⟩
  simpa using isPath_length_le_longestSimplePathLen hp

/-- On an empty vertex type, `longestSimplePathLen G = 0`. -/
@[simp] theorem longestSimplePathLen_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    longestSimplePathLen G = 0 := by
  have hempty : {m : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = m} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro u
    exact isEmptyElim u
  rw [longestSimplePathLen, hempty, csSup_empty]
  rfl

private lemma exists_isPath_length_eq_longestSimplePathLen {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = longestSimplePathLen G := by
  let x₀ := Classical.arbitrary V
  have hne : {m : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = m}.Nonempty :=
    ⟨0, x₀, x₀, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  exact Nat.sSup_mem hne (longestSimplePathLen_bddAbove G)

/-- Let `G` be a finite simple graph having at least one edge. Then there exists a partition
`{V₁, V₂}` of its vertex set into nonempty subsets such that `V₂` is an independent set and
`longestSimplePathLen (G.induce V₁) < longestSimplePathLen G`. -/
theorem exists_partition_longestSimplePathLen_lt {V : Type*} [Finite V]
    (G : SimpleGraph V) (hedge : ∃ u v : V, G.Adj u v) :
    ∃ V₁ V₂ : Set V,
      V₁ ∪ V₂ = Set.univ ∧ Disjoint V₁ V₂ ∧ V₁.Nonempty ∧ V₂.Nonempty ∧
        G.IsIndepSet V₂ ∧ longestSimplePathLen (G.induce V₁) < longestSimplePathLen G := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, b, hab⟩ := hedge
  let indepSets : Finset (Finset V) := Finset.univ.filter (fun S ↦ G.IsIndepSet (S : Set V))
  have hne_indep : indepSets.Nonempty := ⟨∅, by simp [indepSets]⟩
  obtain ⟨V₂f, hV₂_mem, hV₂_max⟩ := Finset.exists_max_image indepSets Finset.card hne_indep
  have hV₂_indep : G.IsIndepSet (V₂f : Set V) := (Finset.mem_filter.mp hV₂_mem).2
  have hV₂_ne : V₂f.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hsing : ({a} : Finset V) ∈ indepSets := by
      simp [indepSets, SimpleGraph.isIndepSet_iff]
    have hle := hV₂_max {a} hsing
    simp [hE] at hle
  let V₂ : Set V := (V₂f : Set V)
  let V₁ : Set V := V₂ᶜ
  have hV₁_ne : V₁.Nonempty := by
    by_cases ha : a ∈ V₂f
    · refine ⟨b, fun hb ↦ ?_⟩
      exact hV₂_indep ha hb hab.ne hab
    · exact ⟨a, ha⟩
  refine ⟨V₁, V₂, Set.compl_union_self V₂, disjoint_compl_left, hV₁_ne, hV₂_ne, hV₂_indep, ?_⟩
  have h1le : 1 ≤ longestSimplePathLen G := one_le_longestSimplePathLen_of_adj hab
  by_cases hzero : longestSimplePathLen (G.induce V₁) = 0
  · omega
  · have hV₁_nonempty : Nonempty V₁ := hV₁_ne.to_subtype
    obtain ⟨u, v, p, hp, hplen⟩ := exists_isPath_length_eq_longestSimplePathLen (G.induce V₁)
    have hu_not_V₂ : u.1 ∉ V₂f := u.2
    have hnot_indep : ¬ G.IsIndepSet ((insert u.1 V₂f : Finset V) : Set V) := by
      intro hind
      have hmem : insert u.1 V₂f ∈ indepSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩
      have hcard := hV₂_max (insert u.1 V₂f) hmem
      rw [Finset.card_insert_of_notMem hu_not_V₂] at hcard
      omega
    obtain ⟨w, hw, hwu⟩ : ∃ w ∈ V₂f, G.Adj w u.1 := by
      by_contra! hno
      apply hnot_indep
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact hxy rfl
        · exact hno y hy hadj.symm
      · rcases hy with rfl | hy
        · exact hno x hx hadj
        · exact hV₂_indep hx hy hxy hadj
    let emb : G.induce V₁ ↪g G := SimpleGraph.Embedding.induce V₁
    let pG : G.Walk (emb.toHom u) (emb.toHom v) := p.map emb.toHom
    have hpG : pG.IsPath := hp.map emb.injective
    have hw_not_supp : w ∉ pG.support := by
      intro hmem
      have hsupp : pG.support = p.support.map emb.toHom := SimpleGraph.Walk.support_map emb.toHom p
      rw [hsupp, List.mem_map] at hmem
      obtain ⟨z, _, hz⟩ := hmem
      have hz' : z.1 = w := hz
      exact z.2 (hz' ▸ hw)
    have hwu' : G.Adj w (emb.toHom u) := hwu
    have hp_ext : (SimpleGraph.Walk.cons hwu' pG).IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨hpG, hw_not_supp⟩
    have hle := isPath_length_le_longestSimplePathLen hp_ext
    have hlen_ext : (SimpleGraph.Walk.cons hwu' pG).length =
        longestSimplePathLen (G.induce V₁) + 1 := by
      change (p.map emb.toHom).length + 1 = longestSimplePathLen (G.induce V₁) + 1
      rw [SimpleGraph.Walk.length_map, hplen]
    omega

/-- An induced subgraph on an independent set has no edges, so its longest simple path has
length `0`. -/
theorem longestSimplePathLen_induce_eq_zero_of_isIndepSet {V : Type*} (G : SimpleGraph V)
    {S : Set V} (hS : G.IsIndepSet S) :
    longestSimplePathLen (G.induce S) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [longestSimplePathLen]
  refine csSup_le' ?_
  rintro m ⟨u, v, p, _, rfl⟩
  cases p with
  | nil => exact le_rfl
  | @cons _ w _ hadj _ =>
    exact False.elim (hS u.2 w.2 (G.ne_of_adj hadj) hadj)

/-- Every finite simple graph `G` with `1 ≤ longestSimplePathLen G` admits a bipartition
`{V₁, V₂}` of its vertex set into nonempty subsets such that the longest simple path length
strictly decreases on both induced subgraphs. -/
theorem exists_bipartition_both_longestSimplePathLen_lt {V : Type*} [Finite V]
    (G : SimpleGraph V) (hm : 1 ≤ longestSimplePathLen G) :
    ∃ V₁ V₂ : Set V,
      V₁ ∪ V₂ = Set.univ ∧ Disjoint V₁ V₂ ∧ V₁.Nonempty ∧ V₂.Nonempty ∧
        longestSimplePathLen (G.induce V₁) < longestSimplePathLen G ∧
        longestSimplePathLen (G.induce V₂) < longestSimplePathLen G := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hz := longestSimplePathLen_of_isEmpty G
    omega
  obtain ⟨u, v, p, _, hplen⟩ := exists_isPath_length_eq_longestSimplePathLen G
  have hedge : ∃ a b : V, G.Adj a b := by
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.length_nil] at hplen
      omega
    | @cons _ w _ hadj _ =>
      exact ⟨u, w, hadj⟩
  obtain ⟨V₁, V₂, hunion, hdisj, hV₁, hV₂, hV₂_indep, hlt₁⟩ :=
    exists_partition_longestSimplePathLen_lt G hedge
  refine ⟨V₁, V₂, hunion, hdisj, hV₁, hV₂, hlt₁, ?_⟩
  rw [longestSimplePathLen_induce_eq_zero_of_isIndepSet G hV₂_indep]
  omega

/-- For every finite simple graph `G` with `1 ≤ longestSimplePathLen G` and every `k ≥ 2`,
there exists a `k`-partition `U : Fin k → Set V` of `V` such that
`longestSimplePathLen (G.induce (U t)) < longestSimplePathLen G` for every `t : Fin k`
(so `longestSimplePathLen G ∉ Set.range (fun t ↦ longestSimplePathLen (G.induce (U t)))`). -/
theorem exists_kPartition_forall_longestSimplePathLen_lt {V : Type*} [Finite V]
    (G : SimpleGraph V) (hm : 1 ≤ longestSimplePathLen G) (k : ℕ) (hk : 2 ≤ k) :
    ∃ U : Fin k → Set V,
      (⋃ t, U t) = Set.univ ∧ Pairwise (Disjoint on U) ∧
        ∀ t : Fin k, longestSimplePathLen (G.induce (U t)) < longestSimplePathLen G := by
  obtain ⟨V₁, V₂, hunion, hdisj, _, _, hlt₁, hlt₂⟩ :=
    exists_bipartition_both_longestSimplePathLen_lt G hm
  let U : Fin k → Set V := fun t ↦ if t.1 = 0 then V₁ else if t.1 = 1 then V₂ else ∅
  refine ⟨U, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ V₁ ∪ V₂ := hunion.symm ▸ Set.mem_univ x
    rcases hx with hx₁ | hx₂
    · exact ⟨⟨0, by omega⟩, by simp [U, hx₁]⟩
    · exact ⟨⟨1, by omega⟩, by simp [U, hx₂]⟩
  · intro i j hij
    change Disjoint (U i) (U j)
    by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · exact absurd (Fin.ext (by omega)) hij
      · by_cases hj1 : j.1 = 1
        · simpa [U, hi0, hj0, hj1] using hdisj
        · simp [U, hi0, hj0, hj1]
    · by_cases hi1 : i.1 = 1
      · by_cases hj0 : j.1 = 0
        · simpa [U, hi0, hi1, hj0] using hdisj.symm
        · by_cases hj1 : j.1 = 1
          · exact absurd (Fin.ext (by omega)) hij
          · simp [U, hi1, hj0, hj1]
      · simp [U, hi0, hi1]
  · intro t
    by_cases ht0 : t.1 = 0
    · have hU : U t = V₁ := by simp [U, ht0]
      rw [hU]
      exact hlt₁
    · by_cases ht1 : t.1 = 1
      · have hU : U t = V₂ := by simp [U, ht1]
        rw [hU]
        exact hlt₂
      · have hU : U t = ∅ := by simp [U, ht0, ht1]
        rw [hU]
        have : IsEmpty (∅ : Set V) := Set.isEmpty_coe_sort.mpr rfl
        rw [longestSimplePathLen_of_isEmpty]
        omega

private lemma exists_pathGraph_walk (m : ℕ) :
    ∀ d : ℕ, d ≤ m →
      let G : SimpleGraph (Fin (m + 1)) :=
        SimpleGraph.fromRel (fun i j : Fin (m + 1) ↦ i.1 + 1 = j.1)
      ∃ p : G.Walk ⟨m - d, by omega⟩ ⟨m, by omega⟩,
        p.IsPath ∧ p.length = d ∧ ∀ v ∈ p.support, m - d ≤ v.1 := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, ?_⟩
    intro v hv
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    subst hv
    dsimp
    omega
  | succ d ih =>
    intro hd
    obtain ⟨p, hp, hlen, hsupp⟩ := ih (by omega)
    let G : SimpleGraph (Fin (m + 1)) :=
      SimpleGraph.fromRel (fun i j : Fin (m + 1) ↦ i.1 + 1 = j.1)
    have hadj : G.Adj ⟨m - (d + 1), by omega⟩ ⟨m - d, by omega⟩ := by
      rw [SimpleGraph.fromRel_adj]
      refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, Or.inl ?_⟩
      dsimp
      omega
    refine ⟨SimpleGraph.Walk.cons hadj p, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨hp, fun hmem ↦ ?_⟩
      have := hsupp ⟨m - (d + 1), by omega⟩ hmem
      dsimp at this
      omega
    · simp only [SimpleGraph.Walk.length_cons, hlen]
    · intro v hv
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · dsimp
        omega
      · have := hsupp v hv
        omega

/-- For every natural number `m`, there exists a simple graph on `Fin (m + 1)` whose longest
simple path has length `m`. -/
theorem exists_graph_longestSimplePathLen_eq (m : ℕ) :
    ∃ G : SimpleGraph (Fin (m + 1)), longestSimplePathLen G = m := by
  let G : SimpleGraph (Fin (m + 1)) :=
    SimpleGraph.fromRel (fun i j : Fin (m + 1) ↦ i.1 + 1 = j.1)
  refine ⟨G, le_antisymm ?_ ?_⟩
  · rw [longestSimplePathLen]
    refine csSup_le' ?_
    rintro n ⟨u, v, p, hp, rfl⟩
    have hcard : p.support.length ≤ Fintype.card (Fin (m + 1)) := hp.support_nodup.length_le_card
    have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
    simp only [Fintype.card_fin] at hcard
    omega
  · obtain ⟨p, hp, hlen, _⟩ := exists_pathGraph_walk m m le_rfl
    exact le_trans hlen.ge (isPath_length_le_longestSimplePathLen hp)

end Papers.arxiv_0804_0901

