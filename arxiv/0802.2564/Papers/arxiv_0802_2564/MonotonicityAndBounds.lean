module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Wu, Yue-Jin Tan, Hong-Zhong Deng, Yong
   Li, Bin Liu, Xin Lv, "Spectral Measure of Robustness in Complex Networks", arXiv:0802.2564
   (v1), https://arxiv.org/abs/0802.2564. Original paper copyright (c) 2008 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0802_2564.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import PaperLib.Combinatorics.SimpleGraph.Energy
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Monotonicity, Spectral Enclosure, Extremal Bounds, and Asymptotics

This module formalizes the edge-addition walk-decomposition argument, strict subgraph and
edge-deletion monotonicity, spectral enclosure `λ_N ≤ λ̄ ≤ λ_1`, extremal spectra of the
empty and complete graphs, the global bounds Eq. (4) (`\label{bound}`), and the large-`N`
asymptotic behavior `≈ N - ln N` from Wu, Tan, Deng, Li, Liu, and Lv,
*"Spectral Measure of Robustness in Complex Networks"* (`arXiv:0802.2564v1`, lines 109–125),
under standard Lean axioms.

## Main declarations

- **Edge addition & walk decomposition**: `addEdge`, `addEdge_def`, `addEdge_adj`, `le_addEdge`,
  `lt_addEdge`, `closedWalkCountWithoutEdge`, `closedWalkCountWithoutEdge_def`,
  `closedWalkCountWithEdge`, `closedWalkCountWithEdge_def`, `closedWalkCount_addEdge_eq_add`,
  `closedWalkCountWithoutEdge_eq_closedWalkCount`, `closedWalkCountWithEdge_two_eq`,
  `closedWalkCount_addEdge_two`, `closedWalkCount_le_closedWalkCount_addEdge`,
  `redundancyIndex_add_one_le_addEdge`, `redundancyIndex_lt_addEdge`,
  `naturalConnectivity_lt_addEdge`.
- **Subgraph monotonicity & edge elimination**: `redundancyIndex_mono`,
  `redundancyIndex_strictMono`, `naturalConnectivity_mono`, `naturalConnectivity_strictMono`,
  `naturalConnectivity_eq_iff_eq_of_le`, `naturalConnectivity_deleteEdges_lt`,
  `strictAnti_naturalConnectivity_of_strictAnti`.
- **Spectral enclosure**: `maxAdjEigenvalue`, `maxAdjEigenvalue_def`, `minAdjEigenvalue`,
  `minAdjEigenvalue_def`, `minAdjEigenvalue_le_adjEigenvalues`,
  `adjEigenvalues_le_maxAdjEigenvalue`, `minAdjEigenvalue_le_naturalConnectivity`,
  `naturalConnectivity_le_maxAdjEigenvalue`.
- **Extremal spectra, Eq. (4) bounds, and asymptotics**: `adjEigenvalues_bot`,
  `adjEigenvalues_top_zero`, `adjEigenvalues_top_of_pos`, `redundancyIndex_top`,
  `naturalConnectivity_top`, `naturalConnectivity_nonneg`, `naturalConnectivity_pos_of_ne_bot`,
  `naturalConnectivity_eq_zero_iff`, `naturalConnectivity_le_top`,
  `naturalConnectivity_le_completeGraph`, `naturalConnectivity_eq_top_iff`,
  `tendsto_naturalConnectivity_completeGraph_sub`,
  `tendsto_naturalConnectivity_completeGraph_div`.
-/

public section

namespace Papers.arxiv_0802_2564

/-! ### 1. Edge Addition and Walk-Decomposition Monotonicity -/

section EdgeAddition

/-- Adding a single edge `s(u, v)` to a simple graph `G` (`G + e`). If `u = v` or `G.Adj u v`,
this leaves `G` unchanged. -/
def addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Definitional expansion of `addEdge`. -/
theorem addEdge_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    addEdge G u v = G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
  rfl

/-- Adjacency characterization in `addEdge G u v`. -/
@[simp]
theorem addEdge_adj {V : Type*} (G : SimpleGraph V) (u v a b : V) :
    (addEdge G u v).Adj a b ↔ G.Adj a b ∨ (s(a, b) = s(u, v) ∧ a ≠ b) := by
  rw [addEdge_def, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]

/-- Adding an edge produces a supergraph of `G`. -/
theorem le_addEdge {V : Type*} (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v := by
  rw [addEdge_def]
  exact le_sup_left

/-- Adding a non-edge `s(u, v)` (`u ≠ v` and `¬ G.Adj u v`) produces a strictly larger graph. -/
theorem lt_addEdge {V : Type*} {G : SimpleGraph V} {u v : V} (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    G < addEdge G u v := by
  refine lt_of_le_of_ne (le_addEdge G u v) fun h ↦ hnot ?_
  rw [h]
  exact (addEdge_adj G u v u v).mpr (Or.inr ⟨rfl, hne⟩)

private lemma mem_edgeSet_of_mem_addEdge_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    {e : Sym2 V} (he : e ∈ (addEdge G u v).edgeSet) (hne : e ≠ s(u, v)) :
    e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he ⊢
    exact ((addEdge_adj G u v a b).mp he).resolve_right fun ⟨heq, _⟩ ↦ hne heq

private lemma walk_transfer_congr {V : Type*} {G H : SimpleGraph V} {u v : V}
    {p₁ p₂ : G.Walk u v} (hp : p₁ = p₂) (h₁ : ∀ e ∈ p₁.edges, e ∈ H.edgeSet)
    (h₂ : ∀ e ∈ p₂.edges, e ∈ H.edgeSet) :
    p₁.transfer H h₁ = p₂.transfer H h₂ := by
  subst hp
  rfl

private lemma walk_mapLe_injective {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H) {u v : V} :
    Function.Injective (fun p : G.Walk u v ↦ p.mapLe hGH) := by
  intro p q hpq
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => cases hpq
  | cons hadj p ih =>
    cases q with
    | nil => cases hpq
    | cons hadj' q' =>
      simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons] at hpq
      injection hpq with _ hv _ hpq'
      change _ = _ at hv
      subst hv
      have hsub : p.mapLe hGH = q'.mapLe hGH := eq_of_heq hpq'
      rw [ih hsub]

private lemma walk_length_two_withEdge_unique {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : (addEdge G u v).Walk w w) (hlen : p.length = 2) (hmem : s(u, v) ∈ p.edges) :
    ∃ x : V, ∃ h1 : (addEdge G u v).Adj w x, ∃ h2 : (addEdge G u v).Adj x w,
      p = SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil) ∧
      ((w = u ∧ x = v) ∨ (w = v ∧ x = u)) := by
  cases p with
  | nil => simp at hlen
  | cons h1 p1 =>
    rename_i x
    cases p1 with
    | nil => simp at hlen
    | cons h2 p2 =>
      rename_i y
      cases p2 with
      | nil =>
        refine ⟨x, h1, h2, rfl, ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        have hsym : s(w, x) = s(u, v) := by
          rcases hmem with heq | heq
          · exact heq.symm
          · exact Sym2.eq_swap.trans heq.symm
        exact Sym2.eq_iff.mp hsym
      | cons _ _ =>
        simp at hlen

private lemma natCard_walkWithEdge_two_of_eq_left {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) :
    Nat.card {p : (addEdge G u v).Walk u u | p.length = 2 ∧ s(u, v) ∈ p.edges} = 1 := by
  have huv : (addEdge G u v).Adj u v := (addEdge_adj G u v u v).mpr (Or.inr ⟨rfl, hne⟩)
  let p₀ : {p : (addEdge G u v).Walk u u | p.length = 2 ∧ s(u, v) ∈ p.edges} :=
    ⟨SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil),
      by simp, by simp⟩
  have huniq : ∀ p : {p : (addEdge G u v).Walk u u | p.length = 2 ∧ s(u, v) ∈ p.edges},
      p = p₀ := by
    intro ⟨p, hlen, hmem⟩
    obtain ⟨x, h1, h2, rfl, hwx⟩ := walk_length_two_withEdge_unique p hlen hmem
    have hx : x = v := by
      rcases hwx with ⟨_, hxv⟩ | ⟨huv', _⟩
      · exact hxv
      · exact absurd huv' hne
    subst hx
    ext1
    rfl
  exact Nat.card_eq_one_iff_exists.mpr ⟨p₀, huniq⟩

private lemma natCard_walkWithEdge_two_of_eq_right {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) :
    Nat.card {p : (addEdge G u v).Walk v v | p.length = 2 ∧ s(u, v) ∈ p.edges} = 1 := by
  have hvu : (addEdge G u v).Adj v u :=
    (addEdge_adj G u v v u).mpr (Or.inr ⟨Sym2.eq_swap, hne.symm⟩)
  let p₀ : {p : (addEdge G u v).Walk v v | p.length = 2 ∧ s(u, v) ∈ p.edges} :=
    ⟨SimpleGraph.Walk.cons hvu (SimpleGraph.Walk.cons hvu.symm SimpleGraph.Walk.nil),
      by simp, by simp [Sym2.eq_swap]⟩
  have huniq : ∀ p : {p : (addEdge G u v).Walk v v | p.length = 2 ∧ s(u, v) ∈ p.edges},
      p = p₀ := by
    intro ⟨p, hlen, hmem⟩
    obtain ⟨x, h1, h2, rfl, hwx⟩ := walk_length_two_withEdge_unique p hlen hmem
    have hx : x = u := by
      rcases hwx with ⟨hvu', _⟩ | ⟨_, hxu⟩
      · exact absurd hvu'.symm hne
      · exact hxu
    subst hx
    ext1
    rfl
  exact Nat.card_eq_one_iff_exists.mpr ⟨p₀, huniq⟩

private lemma natCard_walkWithEdge_two_of_ne {V : Type*} {G : SimpleGraph V} {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    Nat.card {p : (addEdge G u v).Walk w w | p.length = 2 ∧ s(u, v) ∈ p.edges} = 0 := by
  have hempty :
      IsEmpty {p : (addEdge G u v).Walk w w | p.length = 2 ∧ s(u, v) ∈ p.edges} := by
    refine ⟨fun ⟨p, hlen, hmem⟩ ↦ ?_⟩
    obtain ⟨x, _, _, _, hwx⟩ := walk_length_two_withEdge_unique p hlen hmem
    rcases hwx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hwu h1
    · exact hwv h1
  simp

private noncomputable def walkSplitEquiv {V : Type*} {H : SimpleGraph V} (e : Sym2 V) (w : V)
    (k : ℕ) :
    {p : H.Walk w w | p.length = k} ≃
      {p : H.Walk w w | p.length = k ∧ e ∈ p.edges} ⊕
        {p : H.Walk w w | p.length = k ∧ e ∉ p.edges} where
  toFun p :=
    let := Classical.propDecidable (e ∈ p.1.edges)
    if h : e ∈ p.1.edges then Sum.inl ⟨p.1, p.2, h⟩ else Sum.inr ⟨p.1, p.2, h⟩
  invFun
    | Sum.inl p => ⟨p.1, p.2.1⟩
    | Sum.inr p => ⟨p.1, p.2.1⟩
  left_inv p := by
    dsimp only
    split_ifs <;> rfl
  right_inv
    | Sum.inl p => by
      dsimp only
      simp [p.2.2]
    | Sum.inr p => by
      dsimp only
      simp [p.2.2]

private def walkWithoutEdgeEquiv {V : Type*} {G : SimpleGraph V} {u v : V} (hnot : ¬ G.Adj u v)
    (w : V) (k : ℕ) :
    {p : (addEdge G u v).Walk w w | p.length = k ∧ s(u, v) ∉ p.edges} ≃
      {p : G.Walk w w | p.length = k} where
  toFun p :=
    ⟨p.1.transfer G fun e he ↦
      mem_edgeSet_of_mem_addEdge_of_ne (p.1.edges_subset_edgeSet he) fun heq ↦
        p.2.2 (heq ▸ he),
      by simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_transfer]; exact p.2.1⟩
  invFun q :=
    ⟨q.1.mapLe (le_addEdge G u v),
      by simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_mapLe]; exact q.2,
      fun hmem ↦ by
        rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hmem
        exact hnot ((SimpleGraph.mem_edgeSet G).mp (q.1.edges_subset_edgeSet hmem))⟩
  left_inv p := by
    ext1
    dsimp only
    have hmap :
        (p.1.transfer G fun e he ↦
          mem_edgeSet_of_mem_addEdge_of_ne (p.1.edges_subset_edgeSet he)
            fun heq ↦ p.2.2 (heq ▸ he)).mapLe (le_addEdge G u v) =
          (p.1.transfer G fun e he ↦
            mem_edgeSet_of_mem_addEdge_of_ne (p.1.edges_subset_edgeSet he)
              fun heq ↦ p.2.2 (heq ▸ he)).transfer (addEdge G u v)
            (fun e he ↦
              SimpleGraph.edgeSet_mono (le_addEdge G u v)
                (SimpleGraph.Walk.edges_subset_edgeSet _ he)) :=
      (SimpleGraph.Walk.transfer_eq_mapLe _ _ (le_addEdge G u v)).symm
    rw [hmap, SimpleGraph.Walk.transfer_transfer, SimpleGraph.Walk.transfer_self]
  right_inv q := by
    ext1
    dsimp only
    have hq :
        q.1.mapLe (le_addEdge G u v) =
          q.1.transfer (addEdge G u v)
            (fun e he ↦
              SimpleGraph.edgeSet_mono (le_addEdge G u v) (q.1.edges_subset_edgeSet he)) :=
      (SimpleGraph.Walk.transfer_eq_mapLe _ _ (le_addEdge G u v)).symm
    have hq_edges :
        ∀ e ∈ (q.1.transfer (addEdge G u v)
          (fun e he ↦
            SimpleGraph.edgeSet_mono (le_addEdge G u v) (q.1.edges_subset_edgeSet he))).edges,
          e ∈ G.edgeSet := by
      intro e he
      rw [SimpleGraph.Walk.edges_transfer] at he
      exact q.1.edges_subset_edgeSet he
    rw [walk_transfer_congr hq _ hq_edges, SimpleGraph.Walk.transfer_transfer,
      SimpleGraph.Walk.transfer_self]

variable {V : Type*} [Fintype V]

/-- Number of closed walks of length `k` in `addEdge G u v` that do not traverse `s(u, v)`. -/
noncomputable def closedWalkCountWithoutEdge (G : SimpleGraph V) (u v : V) (k : ℕ) : ℕ :=
  ∑ w : V, Nat.card {p : (addEdge G u v).Walk w w | p.length = k ∧ s(u, v) ∉ p.edges}

/-- Definitional expansion of `closedWalkCountWithoutEdge`. -/
theorem closedWalkCountWithoutEdge_def (G : SimpleGraph V) (u v : V) (k : ℕ) :
    closedWalkCountWithoutEdge G u v k =
      ∑ w : V, Nat.card {p : (addEdge G u v).Walk w w | p.length = k ∧ s(u, v) ∉ p.edges} := by
  rfl

/-- Number of closed walks of length `k` in `addEdge G u v` that traverse `s(u, v)` at least once.
-/
noncomputable def closedWalkCountWithEdge (G : SimpleGraph V) (u v : V) (k : ℕ) : ℕ :=
  ∑ w : V, Nat.card {p : (addEdge G u v).Walk w w | p.length = k ∧ s(u, v) ∈ p.edges}

/-- Definitional expansion of `closedWalkCountWithEdge`. -/
theorem closedWalkCountWithEdge_def (G : SimpleGraph V) (u v : V) (k : ℕ) :
    closedWalkCountWithEdge G u v k =
      ∑ w : V, Nat.card {p : (addEdge G u v).Walk w w | p.length = k ∧ s(u, v) ∈ p.edges} := by
  rfl

/-- Partition of closed walks of length `k` in `addEdge G u v` into those using `s(u, v)` and
those avoiding `s(u, v)`. -/
theorem closedWalkCount_addEdge_eq_add (G : SimpleGraph V) (u v : V) (k : ℕ) :
    closedWalkCount (addEdge G u v) k =
      closedWalkCountWithEdge G u v k + closedWalkCountWithoutEdge G u v k := by
  classical
  rw [closedWalkCount_def, closedWalkCountWithEdge_def, closedWalkCountWithoutEdge_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have : Finite {p : (addEdge G u v).Walk w w | p.length = k ∧ s(u, v) ∈ p.edges} :=
    Finite.of_injective
      (fun p : {p : (addEdge G u v).Walk w w | p.length = k ∧ s(u, v) ∈ p.edges} ↦
        (⟨p.1, p.2.1⟩ : {p : (addEdge G u v).Walk w w | p.length = k}))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have : Finite {p : (addEdge G u v).Walk w w | p.length = k ∧ s(u, v) ∉ p.edges} :=
    Finite.of_injective
      (fun p : {p : (addEdge G u v).Walk w w | p.length = k ∧ s(u, v) ∉ p.edges} ↦
        (⟨p.1, p.2.1⟩ : {p : (addEdge G u v).Walk w w | p.length = k}))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [Nat.card_congr (walkSplitEquiv (H := addEdge G u v) s(u, v) w k), Nat.card_sum]

/-- Closed walks of length `k` in `addEdge G u v` avoiding the added non-edge `s(u, v)` are in
bijection with closed walks of length `k` in `G` (note that `prl_wu.tex:109` swaps the primes
`\hat n'_k` and `\hat n''_k` in stating `\hat n'_k = n_k`). -/
theorem closedWalkCountWithoutEdge_eq_closedWalkCount {G : SimpleGraph V} {u v : V}
    (hnot : ¬ G.Adj u v) (k : ℕ) :
    closedWalkCountWithoutEdge G u v k = closedWalkCount G k := by
  rw [closedWalkCountWithoutEdge_def, closedWalkCount_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact Nat.card_congr (walkWithoutEdgeEquiv hnot w k)

/-- Exactly two closed walks of length `2` in `addEdge G u v` traverse the edge `s(u, v)` for
distinct vertices `u ≠ v`, namely `u → v → u` and `v → u → v`. -/
theorem closedWalkCountWithEdge_two_eq {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    closedWalkCountWithEdge G u v 2 = 2 := by
  classical
  rw [closedWalkCountWithEdge_def]
  have hsum :
      ∑ w : V, Nat.card {p : (addEdge G u v).Walk w w | p.length = 2 ∧ s(u, v) ∈ p.edges} =
        ∑ w : V, (if w = u ∨ w = v then 1 else 0) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwu : w = u
    · subst hwu
      simp [natCard_walkWithEdge_two_of_eq_left hne]
    · by_cases hwv : w = v
      · subst hwv
        simp [hwu, natCard_walkWithEdge_two_of_eq_right hne]
      · simp [hwu, hwv, natCard_walkWithEdge_two_of_ne hwu hwv]
  rw [hsum]
  have h2 :
      ∑ w : V, (if w = u ∨ w = v then (1 : ℕ) else 0) =
        ∑ _w ∈ ({u, v} : Finset V), 1 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext w
    simp
  rw [h2, Finset.sum_pair hne]

/-- Adding a non-edge increases the closed walk count of length `2` by `2`. -/
theorem closedWalkCount_addEdge_two {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    closedWalkCount (addEdge G u v) 2 = closedWalkCount G 2 + 2 := by
  rw [closedWalkCount_addEdge_eq_add, closedWalkCountWithEdge_two_eq hne,
    closedWalkCountWithoutEdge_eq_closedWalkCount hnot, add_comm]

/-- Closed walk counts of every length `k` do not decrease when adding an edge. -/
theorem closedWalkCount_le_closedWalkCount_addEdge (G : SimpleGraph V) (u v : V) (k : ℕ) :
    closedWalkCount G k ≤ closedWalkCount (addEdge G u v) k := by
  classical
  rw [closedWalkCount_def, closedWalkCount_def]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  have hinj :
      Function.Injective
        (fun p : {p : G.Walk w w | p.length = k} ↦
          (⟨p.1.mapLe (le_addEdge G u v),
            by simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.length_mapLe]; exact p.2⟩ :
            {p : (addEdge G u v).Walk w w | p.length = k})) := by
    intro p₁ p₂ h
    exact Subtype.ext (walk_mapLe_injective (le_addEdge G u v) (Subtype.mk.inj h))
  exact Nat.card_le_card_of_injective _ hinj

/-- Adding a non-edge increases the redundancy sum `S(G)` by at least `1`, proved directly from
the closed-walk factorial series and the `k = 2` jump `n₂(G + e) = n₂(G) + 2`. -/
theorem redundancyIndex_add_one_le_addEdge {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    redundancyIndex G + 1 ≤ redundancyIndex (addEdge G u v) := by
  have hdiff :
      HasSum
        (fun k : ℕ ↦
          (closedWalkCount (addEdge G u v) k : ℝ) / (k.factorial : ℝ) -
            (closedWalkCount G k : ℝ) / (k.factorial : ℝ))
        (redundancyIndex (addEdge G u v) - redundancyIndex G) :=
    (hasSum_closedWalkCount_div_factorial (addEdge G u v)).sub
      (hasSum_closedWalkCount_div_factorial G)
  have hnn :
      ∀ k : ℕ,
        0 ≤ (closedWalkCount (addEdge G u v) k : ℝ) / (k.factorial : ℝ) -
          (closedWalkCount G k : ℝ) / (k.factorial : ℝ) := fun k ↦
    sub_nonneg.mpr <| div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (closedWalkCount_le_closedWalkCount_addEdge G u v k))
      (Nat.cast_nonneg _)
  have h2 := le_hasSum hdiff 2 fun k _ ↦ hnn k
  rw [closedWalkCount_addEdge_two hne hnot] at h2
  norm_num [Nat.factorial] at h2
  linarith

/-- Adding a non-edge strictly increases the redundancy sum `S(G)`. -/
theorem redundancyIndex_lt_addEdge {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    redundancyIndex G < redundancyIndex (addEdge G u v) := by
  linarith [redundancyIndex_add_one_le_addEdge hne hnot]

/-- Adding a non-edge `s(u, v)` (`u ≠ v`, `¬ G.Adj u v`) strictly increases natural connectivity:
`λ̄(G + e) > λ̄(G)`. -/
theorem naturalConnectivity_lt_addEdge {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    naturalConnectivity G < naturalConnectivity (addEdge G u v) := by
  have : Nonempty V := ⟨u⟩
  exact (naturalConnectivity_lt_iff_redundancyIndex_lt G (addEdge G u v)).mpr
    (redundancyIndex_lt_addEdge hne hnot)

end EdgeAddition

/-! ### 2. General Subgraph Monotonicity, Edge Deletion, and Elimination Chains -/

section MonotonicityAndDeletion

variable {V : Type*} [Fintype V]

/-- Subgraph monotonicity of the redundancy sum: `G ≤ H` implies `S(G) ≤ S(H)`. -/
theorem redundancyIndex_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    redundancyIndex G ≤ redundancyIndex H := by
  classical
  rw [redundancyIndex_eq_estradaIndex, redundancyIndex_eq_estradaIndex]
  exact SimpleGraph.estradaIndex_mono hGH

/-- Strict subgraph monotonicity of the redundancy sum: `G < H` implies `S(G) < S(H)`. -/
theorem redundancyIndex_strictMono {G H : SimpleGraph V} (hGH : G < H) :
    redundancyIndex G < redundancyIndex H := by
  classical
  rw [redundancyIndex_eq_estradaIndex, redundancyIndex_eq_estradaIndex]
  exact SimpleGraph.estradaIndex_lt_of_lt hGH

/-- Subgraph monotonicity of natural connectivity: `G ≤ H` implies `λ̄(G) ≤ λ̄(H)`. -/
theorem naturalConnectivity_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    naturalConnectivity G ≤ naturalConnectivity H := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · exact (naturalConnectivity_le_iff_redundancyIndex_le G H).mpr (redundancyIndex_mono hGH)

/-- Strict subgraph monotonicity of natural connectivity: `G < H` implies `λ̄(G) < λ̄(H)`. -/
theorem naturalConnectivity_strictMono {G H : SimpleGraph V} (hGH : G < H) :
    naturalConnectivity G < naturalConnectivity H := by
  have hne : ∃ u v : V, H.Adj u v ∧ ¬ G.Adj u v := by
    by_contra! hno
    exact hGH.not_ge fun u v huv ↦ hno u v huv
  obtain ⟨u, v, huv, hnG⟩ := hne
  have hadd_le : addEdge G u v ≤ H := by
    intro a b hab
    rcases (addEdge_adj G u v a b).mp hab with hG | ⟨heq, _⟩
    · exact hGH.le hG
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
  exact (naturalConnectivity_lt_addEdge (H.ne_of_adj huv) hnG).trans_le
    (naturalConnectivity_mono hadd_le)

/-- For a subgraph `G ≤ H`, `λ̄(G) = λ̄(H)` holds if and only if `G = H`. -/
theorem naturalConnectivity_eq_iff_eq_of_le {G H : SimpleGraph V} (hGH : G ≤ H) :
    naturalConnectivity G = naturalConnectivity H ↔ G = H :=
  ⟨fun heq ↦ hGH.eq_or_lt.resolve_right fun hlt ↦ (naturalConnectivity_strictMono hlt).ne heq,
    fun heq ↦ by rw [heq]⟩

/-- Deleting an existing edge `s(u, v)` from `G` strictly decreases natural connectivity. -/
theorem naturalConnectivity_deleteEdges_lt {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    naturalConnectivity (G.deleteEdges {s(u, v)}) < naturalConnectivity G := by
  refine naturalConnectivity_strictMono ?_
  refine lt_of_le_of_ne (G.deleteEdges_le {s(u, v)}) fun heq ↦ ?_
  have hnot : ¬ (G.deleteEdges {s(u, v)}).Adj u v := by
    rw [SimpleGraph.deleteEdges_adj]
    simp
  rw [heq] at hnot
  exact hnot hadj

/-- Any strictly decreasing chain of graphs under edge deletion produces a strictly decreasing
sequence of natural connectivities. -/
theorem strictAnti_naturalConnectivity_of_strictAnti {ι : Type*} [Preorder ι]
    {f : ι → SimpleGraph V} (hf : StrictAnti f) :
    StrictAnti (fun i ↦ naturalConnectivity (f i)) :=
  fun _ _ hij ↦ naturalConnectivity_strictMono (hf hij)

end MonotonicityAndDeletion

/-! ### 3. Spectral Enclosure `λ_N ≤ λ̄ ≤ λ_1` -/

section SpectralEnclosure

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- Largest real adjacency eigenvalue `λ₁(G)` of a finite simple graph on a nonempty vertex set.
-/
noncomputable def maxAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.adjEigenvalues ⟨0, Fintype.card_pos⟩

/-- Definitional expansion of `maxAdjEigenvalue`. -/
theorem maxAdjEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxAdjEigenvalue G = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
  rfl

/-- Smallest real adjacency eigenvalue `λ_N(G)` of a finite simple graph on a nonempty vertex
set. -/
noncomputable def minAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional expansion of `minAdjEigenvalue`. -/
theorem minAdjEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    minAdjEigenvalue G =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rfl

/-- Every real adjacency eigenvalue of `G` is at least `minAdjEigenvalue G`. -/
theorem minAdjEigenvalue_le_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    minAdjEigenvalue G ≤ G.adjEigenvalues i := by
  rw [minAdjEigenvalue_def]
  exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))

/-- Every real adjacency eigenvalue of `G` is at most `maxAdjEigenvalue G`. -/
theorem adjEigenvalues_le_maxAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ≤ maxAdjEigenvalue G := by
  rw [maxAdjEigenvalue_def]
  exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- Spectral lower enclosure: `λ_N(G) ≤ λ̄(G)`. -/
theorem minAdjEigenvalue_le_naturalConnectivity (G : SimpleGraph V) [DecidableRel G.Adj] :
    minAdjEigenvalue G ≤ naturalConnectivity G := by
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      (Fintype.card V : ℝ) * Real.exp (minAdjEigenvalue G) ≤
        ∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i) := by
    calc
      (Fintype.card V : ℝ) * Real.exp (minAdjEigenvalue G)
          = ∑ _i : Fin (Fintype.card V), Real.exp (minAdjEigenvalue G) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i) :=
        Finset.sum_le_sum fun i _ ↦
          Real.exp_le_exp.mpr (minAdjEigenvalue_le_adjEigenvalues G i)
  have hdiv :
      Real.exp (minAdjEigenvalue G) ≤
        (∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i)) / (Fintype.card V : ℝ) :=
    (le_div_iff₀ hN).mpr (by linarith)
  rw [naturalConnectivity_eq_log_sum_exp_adjEigenvalues]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hdiv

/-- Spectral upper enclosure: `λ̄(G) ≤ λ_1(G)`. -/
theorem naturalConnectivity_le_maxAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] :
    naturalConnectivity G ≤ maxAdjEigenvalue G := by
  have hN : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      ∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i) ≤
        (Fintype.card V : ℝ) * Real.exp (maxAdjEigenvalue G) := by
    calc
      ∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i)
          ≤ ∑ _i : Fin (Fintype.card V), Real.exp (maxAdjEigenvalue G) :=
            Finset.sum_le_sum fun i _ ↦
              Real.exp_le_exp.mpr (adjEigenvalues_le_maxAdjEigenvalue G i)
      _ = (Fintype.card V : ℝ) * Real.exp (maxAdjEigenvalue G) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hdiv :
      (∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i)) / (Fintype.card V : ℝ) ≤
        Real.exp (maxAdjEigenvalue G) :=
    (div_le_iff₀ hN).mpr (by linarith)
  have hpos :
      0 < (∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i)) / (Fintype.card V : ℝ) :=
    div_pos (Finset.sum_pos (fun i _ ↦ Real.exp_pos _)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp Fintype.card_pos))) hN
  rw [naturalConnectivity_eq_log_sum_exp_adjEigenvalues]
  simpa only [Real.log_exp] using Real.log_le_log hpos hdiv

end SpectralEnclosure

/-! ### 4. Extremal Spectra, Eq. (4) Global Bounds, and Asymptotics -/

section ExtremalSpectraAndBounds

/-- Every adjacency eigenvalue of the edgeless graph `⊥` is `0`. -/
theorem adjEigenvalues_bot {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] (i : Fin (Fintype.card V)) :
    (⊥ : SimpleGraph V).adjEigenvalues i = 0 := by
  have hsum : ∑ j : Fin (Fintype.card V), |(⊥ : SimpleGraph V).adjEigenvalues j| = 0 := by
    rw [← SimpleGraph.energy_def, SimpleGraph.energy_bot]
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (Fintype.card V))),
      |(⊥ : SimpleGraph V).adjEigenvalues j| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum
  exact abs_eq_zero.mp (hzero i (Finset.mem_univ i))

private lemma charpoly_adjMatrix_top {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    ((⊤ : SimpleGraph V).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1)) *
        (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (Fintype.card V - 1) := by
  let ones : V → ℝ := fun _ ↦ 1
  let J : Matrix V V ℝ := Matrix.vecMulVec ones ones
  have hJchar : J.charpoly =
      Polynomial.X ^ (Fintype.card V - 1) * (Polynomial.X - Polynomial.C (Fintype.card V : ℝ)) := by
    have hvec := Matrix.charpoly_vecMulVec ones ones
    have hdot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by
      simp [ones, dotProduct]
    have hpow : (Polynomial.X : Polynomial ℝ) ^ Fintype.card V =
        Polynomial.X ^ (Fintype.card V - 1) * Polynomial.X := by
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    rw [hvec, hdot, Polynomial.smul_eq_C_mul, hpow]
    ring
  have hadj : (⊤ : SimpleGraph V).adjMatrix ℝ = J - (1 : ℝ) • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j <;>
      simp [J, ones, SimpleGraph.adjMatrix_apply, Matrix.vecMulVec_apply, hij]
  have hlin :
      ((⊤ : SimpleGraph V).adjMatrix ℝ).toLin' = J.toLin' - (1 : ℝ) • 1 := by
    rw [hadj]
    ext v i
    simp [Matrix.toLin'_apply]
  have hchar : ((⊤ : SimpleGraph V).adjMatrix ℝ).charpoly =
      J.charpoly.comp (Polynomial.X + Polynomial.C (1 : ℝ)) := by
    rw [← Matrix.charpoly_toLin', hlin, LinearMap.charpoly_sub_smul, Matrix.charpoly_toLin']
  rw [hchar, hJchar, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  have h1 : Polynomial.X + Polynomial.C (1 : ℝ) = Polynomial.X - Polynomial.C (-1 : ℝ) := by
    simp [sub_neg_eq_add]
  have h2 : Polynomial.X + Polynomial.C (1 : ℝ) - Polynomial.C (Fintype.card V : ℝ) =
      Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1) := by
    simp only [map_sub, map_one]
    ring
  rw [h2, h1, mul_comm]

private lemma list_ofFn_adjEigenvalues_top {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    List.ofFn (⊤ : SimpleGraph V).adjEigenvalues =
      ((Fintype.card V : ℝ) - 1) :: List.replicate (Fintype.card V - 1) (-1 : ℝ) := by
  have hroots :
      (((⊤ : SimpleGraph V).adjMatrix ℝ).charpoly).roots =
        ↑(((Fintype.card V : ℝ) - 1) :: List.replicate (Fintype.card V - 1) (-1 : ℝ)) := by
    rw [charpoly_adjMatrix_top]
    have hne1 : Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) - 1) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero _
    have hne2 : (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (Fintype.card V - 1) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.singleton_add, ← Multiset.coe_replicate]
    rfl
  have hmult :
      (List.ofFn (⊤ : SimpleGraph V).adjEigenvalues : Multiset ℝ) =
        ↑(((Fintype.card V : ℝ) - 1) :: List.replicate (Fintype.card V - 1) (-1 : ℝ)) := by
    rw [← hroots, SimpleGraph.roots_charpoly_adjMatrix_real]
    simp
  have hperm :
      List.Perm (List.ofFn (⊤ : SimpleGraph V).adjEigenvalues)
        (((Fintype.card V : ℝ) - 1) :: List.replicate (Fintype.card V - 1) (-1 : ℝ)) :=
    Multiset.coe_eq_coe.mp hmult
  have hge1 : List.Pairwise (· ≥ ·) (List.ofFn (⊤ : SimpleGraph V).adjEigenvalues) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact (⊤ : SimpleGraph V).adjEigenvalues_antitone hij.le
  have hge2 :
      List.Pairwise (· ≥ ·)
        (((Fintype.card V : ℝ) - 1) :: List.replicate (Fintype.card V - 1) (-1 : ℝ)) := by
    have hcard : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
    refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
    rw [List.mem_replicate.mp hy |>.2]
    linarith
  exact List.Perm.eq_of_pairwise' hge1 hge2 hperm

/-- The largest adjacency eigenvalue of the complete graph `⊤` on `V` is `|V| - 1`. -/
theorem adjEigenvalues_top_zero {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).adjEigenvalues ⟨0, Fintype.card_pos⟩ = (Fintype.card V : ℝ) - 1 := by
  have h := congrArg (fun l : List ℝ ↦ l[0]?) (list_ofFn_adjEigenvalues_top (V := V))
  simp only [List.getElem?_ofFn, Fintype.card_pos, ↓reduceDIte, List.getElem?_cons_zero,
    Option.some.injEq] at h
  exact h

/-- All remaining adjacency eigenvalues (`i > 0`) of the complete graph `⊤` on `V` equal `-1`. -/
theorem adjEigenvalues_top_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] {i : Fin (Fintype.card V)} (hi : 0 < i.1) :
    (⊤ : SimpleGraph V).adjEigenvalues i = -1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (hi.trans i.isLt)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hm_lt : m < Fintype.card V - 1 := by have := i.isLt; omega
  have h := congrArg (fun l : List ℝ ↦ l[i.1]?) (list_ofFn_adjEigenvalues_top (V := V))
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte] at h
  conv_rhs at h => rw [hm]
  simp only [List.getElem?_cons_succ, List.getElem?_replicate, hm_lt, ↓reduceIte,
    Option.some.injEq] at h
  exact h

/-- Closed-form redundancy sum of the complete graph `⊤ : SimpleGraph V`:
`S(K_V) = exp(|V| - 1) + (|V| - 1) * exp(-1)`. -/
theorem redundancyIndex_top {V : Type*} [Fintype V] :
    redundancyIndex (⊤ : SimpleGraph V) =
      Real.exp ((Fintype.card V : ℝ) - 1) + ((Fintype.card V : ℝ) - 1) * Real.exp (-1) := by
  classical
  rw [redundancyIndex_eq_estradaIndex, SimpleGraph.estradaIndex_top]

/-- Closed-form natural connectivity of the complete graph `⊤ : SimpleGraph V` (`|V| ≥ 1`):
`λ̄(K_V) = ln((|V| - 1) * exp(-1) + exp(|V| - 1)) - ln |V|`. -/
theorem naturalConnectivity_top {V : Type*} [Fintype V] [Nonempty V] :
    naturalConnectivity (⊤ : SimpleGraph V) =
      Real.log (((Fintype.card V : ℝ) - 1) * Real.exp (-1) +
        Real.exp ((Fintype.card V : ℝ) - 1)) - Real.log (Fintype.card V) := by
  have hcard1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hnum :
      ((Fintype.card V : ℝ) - 1) * Real.exp (-1) + Real.exp ((Fintype.card V : ℝ) - 1) ≠ 0 := by
    have h1 : 0 ≤ ((Fintype.card V : ℝ) - 1) * Real.exp (-1) :=
      mul_nonneg (sub_nonneg.mpr hcard1) (Real.exp_pos _).le
    have h2 : 0 < Real.exp ((Fintype.card V : ℝ) - 1) := Real.exp_pos _
    linarith
  rw [naturalConnectivity_def, redundancyIndex_top,
    add_comm (Real.exp ((Fintype.card V : ℝ) - 1)),
    Real.log_div hnum (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- **Eq. (4) lower bound**: natural connectivity is nonnegative for every finite simple graph. -/
theorem naturalConnectivity_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ naturalConnectivity G := by
  rw [← naturalConnectivity_bot (V := V)]
  exact naturalConnectivity_mono bot_le

/-- Any non-edgeless finite simple graph has strictly positive natural connectivity. -/
theorem naturalConnectivity_pos_of_ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) :
    0 < naturalConnectivity G := by
  rw [← naturalConnectivity_bot (V := V)]
  exact naturalConnectivity_strictMono (bot_lt_iff_ne_bot.mpr hG)

/-- Natural connectivity vanishes if and only if the graph is edgeless (`G = ⊥`). -/
theorem naturalConnectivity_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    naturalConnectivity G = 0 ↔ G = ⊥ := by
  rw [← naturalConnectivity_bot (V := V), eq_comm]
  exact (naturalConnectivity_eq_iff_eq_of_le (bot_le : (⊥ : SimpleGraph V) ≤ G)).trans eq_comm

/-- Natural connectivity of any graph on `V` is bounded above by that of the complete graph `⊤`.
-/
theorem naturalConnectivity_le_top {V : Type*} [Fintype V] (G : SimpleGraph V) :
    naturalConnectivity G ≤ naturalConnectivity (⊤ : SimpleGraph V) :=
  naturalConnectivity_mono le_top

/-- **Eq. (4) upper bound**:
`λ̄(G) ≤ ln((|V| - 1) * exp(-1) + exp(|V| - 1)) - ln |V|`. -/
theorem naturalConnectivity_le_completeGraph {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    naturalConnectivity G ≤
      Real.log (((Fintype.card V : ℝ) - 1) * Real.exp (-1) +
        Real.exp ((Fintype.card V : ℝ) - 1)) - Real.log (Fintype.card V) := by
  rw [← naturalConnectivity_top (V := V)]
  exact naturalConnectivity_le_top G

/-- Natural connectivity achieves the complete-graph upper bound if and only if `G = ⊤`. -/
theorem naturalConnectivity_eq_top_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    naturalConnectivity G = naturalConnectivity (⊤ : SimpleGraph V) ↔ G = ⊤ :=
  naturalConnectivity_eq_iff_eq_of_le le_top

/-- Quantitative asymptotic expansion of the complete-graph natural connectivity:
`λ̄(K_n) - (n - 1 - ln n) → 0` as `n → ∞`. -/
theorem tendsto_naturalConnectivity_completeGraph_sub :
    Filter.Tendsto
      (fun n : ℕ ↦
        naturalConnectivity (⊤ : SimpleGraph (Fin n)) - ((n : ℝ) - 1 - Real.log n))
      Filter.atTop (nhds 0) := by
  have hrew :
      ∀ᶠ n : ℕ in Filter.atTop,
        naturalConnectivity (⊤ : SimpleGraph (Fin n)) - ((n : ℝ) - 1 - Real.log n) =
          Real.log (1 + ((n : ℝ) - 1) * Real.exp (-(n : ℝ))) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hfac :
        ((n : ℝ) - 1) * Real.exp (-1) + Real.exp ((n : ℝ) - 1) =
          Real.exp ((n : ℝ) - 1) * (1 + ((n : ℝ) - 1) * Real.exp (-(n : ℝ))) := by
      have hexp : Real.exp ((n : ℝ) - 1) * Real.exp (-(n : ℝ)) = Real.exp (-1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        ((n : ℝ) - 1) * Real.exp (-1) + Real.exp ((n : ℝ) - 1)
            = Real.exp ((n : ℝ) - 1) + ((n : ℝ) - 1) *
                (Real.exp ((n : ℝ) - 1) * Real.exp (-(n : ℝ))) := by
              rw [hexp, add_comm]
        _ = Real.exp ((n : ℝ) - 1) * (1 + ((n : ℝ) - 1) * Real.exp (-(n : ℝ))) := by ring
    have hpos_rhs : 0 < 1 + ((n : ℝ) - 1) * Real.exp (-(n : ℝ)) := by
      have hnn : 0 ≤ ((n : ℝ) - 1) * Real.exp (-(n : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr h1n) (Real.exp_pos _).le
      linarith
    rw [naturalConnectivity_top, Fintype.card_fin, hfac,
      Real.log_mul (Real.exp_pos _).ne' hpos_rhs.ne', Real.log_exp]
    ring
  have hrem_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) * Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_natCast_atTop_atTop.const_div_atTop (2 : ℝ))
    · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_nonneg (sub_nonneg.mpr h1n) (Real.exp_pos _).le
    · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hexp_ge : (n : ℝ) ^ 2 / 2 ≤ Real.exp (n : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg hn_pos.le 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hsum
        linarith
      have hexp_pos : (0 : ℝ) < Real.exp (n : ℝ) := Real.exp_pos _
      rw [Real.exp_neg]
      calc
        ((n : ℝ) - 1) * (Real.exp (n : ℝ))⁻¹
            ≤ (n : ℝ) * (Real.exp (n : ℝ))⁻¹ := by
              refine mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hexp_pos.le)
        _ ≤ (n : ℝ) * ((n : ℝ) ^ 2 / 2)⁻¹ := by
              refine mul_le_mul_of_nonneg_left
                ((inv_le_inv₀ hexp_pos (by positivity)).mpr hexp_ge) hn_pos.le
        _ = 2 / (n : ℝ) := by field_simp
  have hlog :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + ((n : ℝ) - 1) * Real.exp (-(n : ℝ))))
        Filter.atTop (nhds 0) := by
    have h1 :
        Filter.Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) - 1) * Real.exp (-(n : ℝ)))
          Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hrem_tendsto
    rw [add_zero] at h1
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  exact hlog.congr' (hrew.mono fun _ h ↦ h.symm)

/-- Ratio asymptotic from Eq. (4) (`\label{bound}`):
`λ̄(K_n) / (n - ln n) → 1` as `n → ∞`. -/
theorem tendsto_naturalConnectivity_completeGraph_div :
    Filter.Tendsto
      (fun n : ℕ ↦ naturalConnectivity (⊤ : SimpleGraph (Fin n)) / ((n : ℝ) - Real.log n))
      Filter.atTop (nhds 1) := by
  have hlog_div :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsub_div :
      Filter.Tendsto
        (fun n : ℕ ↦
          (naturalConnectivity (⊤ : SimpleGraph (Fin n)) - ((n : ℝ) - 1 - Real.log n)) /
            (n : ℝ))
        Filter.atTop (nhds 0) := by
    simpa only [← div_eq_mul_inv, mul_zero] using
      tendsto_naturalConnectivity_completeGraph_sub.mul hinv
  have hnum :
      Filter.Tendsto
        (fun n : ℕ ↦
          (naturalConnectivity (⊤ : SimpleGraph (Fin n)) - ((n : ℝ) - 1 - Real.log n)) /
            (n : ℝ) + (1 - (n : ℝ)⁻¹ - Real.log (n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 1) := by
    have hc : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have h := hsub_div.add ((hc.sub hinv).sub hlog_div)
    simpa only [sub_zero, zero_add] using h
  have hden :
      Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - Real.log (n : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlog_div
  have hquot :
      Filter.Tendsto
        (fun n : ℕ ↦
          ((naturalConnectivity (⊤ : SimpleGraph (Fin n)) - ((n : ℝ) - 1 - Real.log n)) /
              (n : ℝ) + (1 - (n : ℝ)⁻¹ - Real.log (n : ℝ) / (n : ℝ))) /
            (1 - Real.log (n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 1) := by
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine hquot.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_lt : Real.log (n : ℝ) < (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans_lt (by linarith)
  have hden_ne : (1 : ℝ) - Real.log (n : ℝ) / (n : ℝ) ≠ 0 := by
    intro heq
    have h1 : Real.log (n : ℝ) / (n : ℝ) = 1 := by linarith
    rw [div_eq_one_iff_eq hn_pos.ne'] at h1
    linarith
  have hsub_ne : (n : ℝ) - Real.log (n : ℝ) ≠ 0 := sub_ne_zero.mpr hlog_lt.ne'
  field_simp [hn_pos.ne', hden_ne, hsub_ne]
  ring

end ExtremalSpectraAndBounds

end Papers.arxiv_0802_2564
