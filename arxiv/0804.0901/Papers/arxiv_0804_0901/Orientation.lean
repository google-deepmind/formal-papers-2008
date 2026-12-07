module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Pan and Li-Lu Zhao, "Clique numbers of graphs and irreducible exact m-covers of Z",
arXiv:0804.0901v3 (2008-04-06), https://arxiv.org/abs/0804.0901. Original paper copyright (c) 2008
the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation

import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirth
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Prod.Lex.Basic

/-!
# Acyclic Reachable Orientations, Triangle-Free Chromatic Graphs, and Level Decompositions

Formalizes the graph-orientation and triangle-free chromatic preliminaries from Section 2 of
Hao Pan and Li-Lu Zhao, *Clique numbers of graphs and irreducible exact $m$-covers of $\mathbb{Z}$*
(`arXiv:0804.0901v3`), `main.tex`:

1. **Reachable acyclic orientation** (`exists_acyclicOrientation_reachable`, `\label{Di}`):
   every finite connected simple graph with a distinguished root vertex admits an acyclic
   orientation in which every other vertex is reachable by a positive-length directed path from the
   root.
2. **Triangle-free graphs of arbitrary chromatic number**
   (`exists_cliqueFree_three_chromaticNumber_eq`,
   `exists_connected_cliqueFree_three_not_colorable`, `\label{My}`): for every `k ≥ 1` there exists
   a finite triangle-free graph with chromatic number `k`, and for every `k` there exists a finite
   connected triangle-free graph that is not `k`-colorable.
3. **Longest-path level decomposition** (`longestPathLen`, `levelSet`, `inNeighbors`,
   `inNeighbors_longestPathLen_lt`, `inNeighbors_subset_biUnion_levelSet`,
   `biUnion_inNeighbors_levelSet_subset`, `levelSet_nonempty_of_le`, `\label{Ai}`,
   `\label{Dj}`): properties of the directed longest-path layers from the root in a reachable
   acyclic orientation.

## Main declarations

- `Papers.«arxiv-0804.0901».exists_acyclicOrientation_reachable`
- `Papers.«arxiv-0804.0901».exists_cliqueFree_three_chromaticNumber_eq`
- `Papers.«arxiv-0804.0901».exists_connected_cliqueFree_three_not_colorable`
- `Papers.«arxiv-0804.0901».longestPathLen`, `Papers.«arxiv-0804.0901».longestPathLen_def`
- `Papers.«arxiv-0804.0901».maxPathLen`, `Papers.«arxiv-0804.0901».maxPathLen_def`
- `Papers.«arxiv-0804.0901».levelSet`, `Papers.«arxiv-0804.0901».levelSet_def`,
  `Papers.«arxiv-0804.0901».mem_levelSet_iff`
- `Papers.«arxiv-0804.0901».inNeighbors`, `Papers.«arxiv-0804.0901».inNeighbors_def`,
  `Papers.«arxiv-0804.0901».mem_inNeighbors_iff`
- `Papers.«arxiv-0804.0901».inNeighbors_longestPathLen_lt`
- `Papers.«arxiv-0804.0901».inNeighbors_subset_biUnion_levelSet`
- `Papers.«arxiv-0804.0901».biUnion_inNeighbors_levelSet_subset`
- `Papers.«arxiv-0804.0901».levelSet_nonempty_of_le`

## Source correspondence

- `main.tex`:
  - Lemma 2.1 (`\label{Di}`): `exists_acyclicOrientation_reachable`
  - Lemma 2.2 (`\label{My}`): `exists_cliqueFree_three_chromaticNumber_eq`,
    `exists_connected_cliqueFree_three_not_colorable`
  - Lemma 2.3 (`\label{Ai}`): `inNeighbors_longestPathLen_lt`,
    `inNeighbors_subset_biUnion_levelSet`, `biUnion_inNeighbors_levelSet_subset`
  - Lemma 2.4 (`\label{Dj}`): `levelSet_nonempty_of_le`

## Formalization Notes

- **Proof of Lemma 2.1 (`main.tex:157-172`)**: the inductive step
  applies the induction hypothesis to `G' = G[V \setminus \{v₀\}]` to produce a single oriented
  subgraph with every remaining vertex reachable from a neighbor `v₁` of `v₀`, which does not apply
  when `v₀` is a cut vertex (for example, `P₃` on `Fin 3` with `v₀ = 1`). The statement of
  Lemma 2.1 remains true (`exists_acyclicOrientation_reachable`, proved via BFS distance
  `G.dist v₀`); see `proofStep_cutVertex_counterexample` and `Papers/arxiv-0804.0901/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_0804_0901

open Finset Function Relation

section ReachableAcyclicOrientation

/-- Counterexample showing that deleting a cut vertex `v₀ = 1` from a finite connected graph can
disconnect the remainder: on the 3-vertex path `P₃ = 0 - 1 - 2` (`Fin 3`), `P₃` is connected
(`P3.Connected`), whereas deleting `1` leaves `{0, 2}` disconnected
(`¬ (P3.induce {0, 2}).Connected`), so no orientation of `P₃[{0, 2}]` admits a directed path from
vertex `0` to vertex `2`. See `Papers/arxiv-0804.0901/README.md` (`## Formalization Notes`). -/
theorem proofStep_cutVertex_counterexample :
    let P3 : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun a b : Fin 3 ↦
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
    P3.Connected ∧
      ¬ (P3.induce ({0, 2} : Set (Fin 3))).Connected ∧
      ∀ ρ : (P3.induce ({0, 2} : Set (Fin 3))).AcyclicOrientation,
        ¬ Relation.TransGen ρ.toDigraph.Adj
          ⟨0, Set.mem_insert 0 {2}⟩ ⟨2, Set.mem_insert_of_mem 0 rfl⟩ := by
  intro P3
  have hadj01 : P3.Adj 0 1 := ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  have hadj12 : P3.Adj 1 2 := ⟨by decide, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hnot02 : ¬ P3.Adj 0 2 := by
    rintro ⟨_, (⟨h0, h2⟩ | ⟨h0, h2⟩) | (⟨h0, h2⟩ | ⟨h0, h2⟩)⟩ <;> simp at h0 h2
  have hconn : P3.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact hadj01.reachable
    · exact hadj01.reachable.trans hadj12.reachable
    · exact hadj01.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact hadj12.reachable
    · exact hadj12.symm.reachable.trans hadj01.symm.reachable
    · exact hadj12.symm.reachable
    · exact SimpleGraph.Reachable.refl 2
  have hind_no_adj : ∀ x y : ({0, 2} : Set (Fin 3)),
      ¬ (P3.induce ({0, 2} : Set (Fin 3))).Adj x y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy.ne rfl
    · exact hnot02 hxy
    · exact hnot02 hxy.symm
    · exact hxy.ne rfl
  have hno_trans : ∀ (ρ : (P3.induce ({0, 2} : Set (Fin 3))).AcyclicOrientation)
      {a b : ({0, 2} : Set (Fin 3))}, ¬ Relation.TransGen ρ.toDigraph.Adj a b := by
    intro ρ a b hab
    obtain ⟨c, hac, _⟩ := Relation.TransGen.head'_iff.mp hab
    exact hind_no_adj a c (ρ.adj_of_toDigraph_adj hac)
  refine ⟨hconn, ?_, fun ρ ↦ hno_trans ρ⟩
  intro hind_conn
  obtain ⟨w⟩ := hind_conn.preconnected
    ⟨0, Set.mem_insert 0 {2}⟩ ⟨2, Set.mem_insert_of_mem 0 rfl⟩
  cases w with
  | @cons _ b _ hadj _ => exact hind_no_adj _ b hadj

/-- For every finite connected simple graph `G` and root vertex `v₀`, there exists an acyclic
orientation `ρ` of `G` such that every vertex `u ≠ v₀` is reachable from `v₀` by a positive-length
directed path in `ρ`. -/
theorem exists_acyclicOrientation_reachable {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) (v₀ : V) :
    ∃ ρ : G.AcyclicOrientation, ∀ u : V, u ≠ v₀ →
      Relation.TransGen ρ.toDigraph.Adj v₀ u := by
  classical
  have := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let key : V → ℕ ×ₗ Fin (Fintype.card V) := fun u ↦ toLex (G.dist v₀ u, e u)
  have hsep : ∀ ⦃u v : V⦄, G.Adj u v → key u < key v ∨ key v < key u := by
    intro u v huv
    apply lt_or_gt_of_ne
    intro hEq
    have heEq : e u = e v := congrArg (fun x ↦ (ofLex x).2) hEq
    exact huv.ne (e.injective heEq)
  let ρ : G.AcyclicOrientation := SimpleGraph.AcyclicOrientation.ofHeight G key hsep
  refine ⟨ρ, fun u hu ↦ ?_⟩
  have hmain : ∀ d : ℕ, ∀ w : V, G.dist v₀ w = d → w ≠ v₀ →
      Relation.TransGen ρ.toDigraph.Adj v₀ w := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro w hdist hwne
      rcases d with _ | d'
      · exfalso
        exact hwne (hconn.dist_eq_zero_iff.mp hdist).symm
      · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v₀ w
        have hlen : p.reverse.length = d' + 1 := by simp [hp, hdist]
        cases hprev : p.reverse with
        | nil => simp [hprev] at hlen
        | @cons _ z _ hzw q =>
          have hqlen : q.length = d' := by
            simp only [hprev, SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hlen
            exact hlen
          have hdist_z_le : G.dist v₀ z ≤ d' := by
            simpa [hqlen] using G.dist_le q.reverse
          have hkey_lt : key z < key w := by
            change Prod.Lex (· < ·) (· < ·) (G.dist v₀ z, e z) (G.dist v₀ w, e w)
            exact Prod.Lex.left _ _ (by omega)
          have hadj_zw : ρ.toDigraph.Adj z w := by
            change (SimpleGraph.AcyclicOrientation.ofHeight G key hsep).toDigraph.Adj z w
            rw [SimpleGraph.AcyclicOrientation.ofHeight_adj_iff]
            exact ⟨hzw.symm, hkey_lt⟩
          by_cases hz0 : z = v₀
          · subst hz0
            exact Relation.TransGen.single hadj_zw
          · have hlt_d : G.dist v₀ z < d' + 1 := by omega
            exact (ih (G.dist v₀ z) hlt_d z rfl hz0).tail hadj_zw
  exact hmain (G.dist v₀ u) u rfl hu

end ReachableAcyclicOrientation

section TriangleFreeChromatic

private lemma cliqueFree_three_comap {V W : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) (f : W ↪ V) : (G.comap f).CliqueFree 3 := by
  intro s hs
  apply hcf (s.map f)
  refine ⟨fun x hx y hy hxy ↦ ?_, by simp [hs.card_eq]⟩
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact hs.isClique hu hv (fun huv ↦ hxy (congrArg f huv))

private lemma cliqueFree_three_induce {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) (S : Set V) : (G.induce S).CliqueFree 3 :=
  cliqueFree_three_comap hcf (Function.Embedding.subtype (fun x ↦ x ∈ S))

private lemma chromaticNumber_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.chromaticNumber = H.chromaticNumber :=
  le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)

private lemma colorable_of_forall_component_colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hcomp : ∀ C : G.ConnectedComponent, C.toSimpleGraph.Colorable k) : G.Colorable k := by
  classical
  let φ : ∀ C : G.ConnectedComponent, C.toSimpleGraph.Coloring (Fin k) :=
    fun C ↦ Classical.choice (hcomp C)
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ φ (G.connectedComponentMk v) ⟨v, rfl⟩) ?_⟩
  intro u v huv
  have hcomp_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.eq.mpr huv.reachable
  have hv_mem : v ∈ G.connectedComponentMk u :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hcomp_eq.symm
  have hadj : (G.connectedComponentMk u).toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hv_mem⟩ := huv
  have hne := (φ (G.connectedComponentMk u)).valid hadj
  have heq : φ (G.connectedComponentMk u) ⟨v, hv_mem⟩ =
      φ (G.connectedComponentMk v) ⟨v, rfl⟩ := by
    have hmem : ∀ (C D : G.ConnectedComponent) (hCD : C = D) (hvC : v ∈ C) (hvD : v ∈ D),
        φ C ⟨v, hvC⟩ = φ D ⟨v, hvD⟩ := by
      rintro C _ rfl _ _; rfl
    exact hmem _ _ hcomp_eq hv_mem rfl
  exact heq ▸ hne

private lemma colorable_insert_of_colorable_erase {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {v : V} {m : ℕ}
    (hcol : (G.induce (S.erase v : Set V)).Colorable m) :
    (G.induce (S : Set V)).Colorable (m + 1) := by
  obtain ⟨c⟩ := hcol
  refine ⟨SimpleGraph.Coloring.mk
    (fun x ↦ if hx : x.1 = v then Fin.last m else Fin.castSucc (c ⟨x.1, by
      simp only [Finset.mem_coe, Finset.mem_erase]
      exact ⟨hx, x.2⟩⟩)) ?_⟩
  intro x y hxy
  by_cases hxv : x.1 = v
  · by_cases hyv : y.1 = v
    · exfalso
      exact hxy.ne (Subtype.ext (hxv.trans hyv.symm))
    · simp only [hxv, ↓reduceDIte, hyv, ne_eq]
      exact (Fin.castSucc_lt_last _).ne'
  · by_cases hyv : y.1 = v
    · simp only [hxv, ↓reduceDIte, hyv, ne_eq]
      exact (Fin.castSucc_lt_last _).ne
    · simp only [hxv, ↓reduceDIte, hyv, ne_eq, Fin.castSucc_inj]
      exact c.valid hxy

/-- For every `k ≥ 1`, there exists a finite triangle-free simple graph with chromatic number `k`.
-/
theorem exists_cliqueFree_three_chromaticNumber_eq (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n : ℕ) (K : SimpleGraph (Fin n)), K.CliqueFree 3 ∧ K.chromaticNumber = k := by
  classical
  obtain ⟨N, G, hcf, hchi⟩ := SimpleGraph.exists_cliqueFree_three_and_chromaticNumber_ge k
  let P : Finset (Fin N) → Prop := fun S ↦ (k : ℕ∞) ≤ (G.induce (S : Set (Fin N))).chromaticNumber
  have hUniv : P Finset.univ := by
    have he : G.induce ((Finset.univ : Finset (Fin N)) : Set (Fin N)) ≃g G :=
      { toFun := fun x ↦ x.1
        invFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    simpa [P, chromaticNumber_eq_of_iso he] using hchi
  let candidates : Finset (Finset (Fin N)) := Finset.univ.filter P
  have hcand_ne : candidates.Nonempty := ⟨Finset.univ, by simp [candidates, hUniv]⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image candidates Finset.card hcand_ne
  have hSP : (k : ℕ∞) ≤ (G.induce (S : Set (Fin N))).chromaticNumber :=
    (Finset.mem_filter.mp hS_mem).2
  have hcol_k : (G.induce (S : Set (Fin N))).Colorable k := by
    by_contra hnot
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hSE
      subst hSE
      have : IsEmpty (((∅ : Finset (Fin N)) : Set (Fin N))) :=
        ⟨fun x ↦ by have hx := x.2; simp at hx⟩
      have h0 : (G.induce ((∅ : Finset (Fin N)) : Set (Fin N))).chromaticNumber = 0 :=
        SimpleGraph.chromaticNumber_eq_zero_of_isEmpty
      rw [h0] at hSP
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.cast_le.mp hSP)
      omega
    obtain ⟨v, hv⟩ := hS_ne
    let S' := S.erase v
    have hcard_lt : S'.card < S.card := Finset.card_erase_lt_of_mem hv
    have hS'_not_mem : S' ∉ candidates := fun h ↦ Nat.not_lt_of_ge (hS_min S' h) hcard_lt
    have hS'_lt : (G.induce (S' : Set (Fin N))).chromaticNumber < k := by
      have : ¬ P S' := fun hp ↦ hS'_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      exact lt_of_not_ge this
    have hS'_col : (G.induce (S' : Set (Fin N))).Colorable (k - 1) := by
      rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
      have hsub : (G.induce (S' : Set (Fin N))).chromaticNumber + 1 ≤ k :=
        Order.add_one_le_of_lt hS'_lt
      rcases k with _ | k'
      · omega
      · simpa [Nat.cast_add, Nat.cast_one] using hsub
    have hS_col : (G.induce (S : Set (Fin N))).Colorable k := by
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
      rw [← hk_eq]
      exact colorable_insert_of_colorable_erase hS'_col
    exact hnot hS_col
  have hchi_eq : (G.induce (S : Set (Fin N))).chromaticNumber = k :=
    le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol_k) hSP
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let K : SimpleGraph (Fin (Fintype.card S)) := (G.induce (S : Set (Fin N))).comap e.symm
  let φ : K ≃g G.induce (S : Set (Fin N)) := SimpleGraph.Iso.comap e.symm _
  refine ⟨Fintype.card S, K,
    cliqueFree_three_comap (cliqueFree_three_induce hcf _) e.symm.toEmbedding, ?_⟩
  rw [chromaticNumber_eq_of_iso φ, hchi_eq]

/-- For every `k : ℕ`, there exists a nonempty finite connected triangle-free simple graph that is
not `k`-colorable. -/
theorem exists_connected_cliqueFree_three_not_colorable (k : ℕ) :
    ∃ (n : ℕ) (K : SimpleGraph (Fin n)),
      1 ≤ n ∧ K.Connected ∧ K.CliqueFree 3 ∧ ¬ K.Colorable k := by
  classical
  obtain ⟨N, G, hcf, hchi⟩ := SimpleGraph.exists_cliqueFree_three_and_chromaticNumber_ge (k + 1)
  have hnot_col : ¬ G.Colorable k := by
    intro hc
    have hle : G.chromaticNumber ≤ k := SimpleGraph.chromaticNumber_le_iff_colorable.mpr hc
    have hlt : (k : ℕ∞) < (k + 1 : ℕ) := Nat.cast_lt.mpr (Nat.lt_succ_self k)
    exact not_lt_of_ge (hchi.trans hle) hlt
  have hcomp_not : ∃ C : G.ConnectedComponent, ¬ C.toSimpleGraph.Colorable k := by
    by_contra! hall
    exact hnot_col (colorable_of_forall_component_colorable hall)
  obtain ⟨C, hC_not⟩ := hcomp_not
  let e : C.supp ≃ Fin (Fintype.card C.supp) := Fintype.equivFin C.supp
  let K : SimpleGraph (Fin (Fintype.card C.supp)) := C.toSimpleGraph.comap e.symm
  let φ : K ≃g C.toSimpleGraph := SimpleGraph.Iso.comap e.symm _
  have hne : Nonempty C.supp := C.nonempty_supp.to_subtype
  have hpos : 1 ≤ Fintype.card C.supp := Fintype.card_pos
  have hconn_ind : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  have hconn : K.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := hconn_ind.preconnected (e.symm u) (e.symm v)
    exact ⟨(w.map φ.symm.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)⟩
  refine ⟨Fintype.card C.supp, K, hpos, hconn,
    cliqueFree_three_comap (cliqueFree_three_induce hcf _) e.symm.toEmbedding, ?_⟩
  intro hKcol
  exact hC_not (hKcol.of_hom φ.symm.toHom)

end TriangleFreeChromatic

section LayeredDecomposition

variable {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation) (u₀ : Fin n)

/-- Length of the longest directed path from `u₀` to `u` in the acyclic orientation `ρ`. -/
noncomputable def longestPathLen (u : Fin n) : ℕ :=
  sSup {m : ℕ | ∃ p : TauCeti.ArrowWalk ρ.toDigraph.AdjHom u₀ u, p.length = m}

/-- Definitional unfolding of `longestPathLen`. -/
theorem longestPathLen_def (u : Fin n) :
    longestPathLen K ρ u₀ u =
      sSup {m : ℕ | ∃ p : TauCeti.ArrowWalk ρ.toDigraph.AdjHom u₀ u, p.length = m} := rfl

/-- Maximum longest-path length from `u₀` over all vertices of `K`. -/
noncomputable def maxPathLen : ℕ :=
  Finset.univ.sup (longestPathLen K ρ u₀)

/-- Definitional unfolding of `maxPathLen`. -/
theorem maxPathLen_def :
    maxPathLen K ρ u₀ = Finset.univ.sup (longestPathLen K ρ u₀) := rfl

/-- The `j`-th distance layer `D_j = {i | longestPathLen i = j}`. -/
noncomputable def levelSet (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ longestPathLen K ρ u₀ i = j)

/-- Definitional unfolding of `levelSet`. -/
theorem levelSet_def (j : ℕ) :
    levelSet K ρ u₀ j = Finset.univ.filter (fun i ↦ longestPathLen K ρ u₀ i = j) := rfl

/-- Membership characterization for `levelSet`. -/
@[simp, grind =] theorem mem_levelSet_iff (j : ℕ) (i : Fin n) :
    i ∈ levelSet K ρ u₀ j ↔ longestPathLen K ρ u₀ i = j := by
  simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The incoming neighborhood `A_i = {i' | ρ.toDigraph.Adj i' i}`. -/
noncomputable def inNeighbors (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i' ↦ ρ.toDigraph.Adj i' i)

/-- Definitional unfolding of `inNeighbors`. -/
theorem inNeighbors_def (i : Fin n) :
    inNeighbors K ρ i = by
      classical
      exact Finset.univ.filter (fun i' ↦ ρ.toDigraph.Adj i' i) := rfl

/-- Membership characterization for `inNeighbors`. -/
@[simp, grind =] theorem mem_inNeighbors_iff (i i' : Fin n) :
    i' ∈ inNeighbors K ρ i ↔ ρ.toDigraph.Adj i' i := by
  classical
  simp only [inNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma arrowWalk_length_lt_card {u v : Fin n}
    (p : TauCeti.ArrowWalk ρ.toDigraph.AdjHom u v) : p.length < n := by
  have hp : p.IsPath := ρ.isAcyclic.isPath_arrowWalk p
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have hle : p.vertices.length ≤ Fintype.card (Fin n) := hnodup.length_le_card
  have hvlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length (Fin n) ⟨ρ.toDigraph.AdjHom⟩ _ _ p
  simp only [Fintype.card_fin] at hle
  omega

/-- The set of directed walk lengths from `u₀` to `u` in `ρ` is bounded above by `n`. -/
theorem longestPathLen_bddAbove (u : Fin n) :
    BddAbove {m : ℕ | ∃ p : TauCeti.ArrowWalk ρ.toDigraph.AdjHom u₀ u, p.length = m} :=
  ⟨n, fun _ ⟨p, hp⟩ ↦ hp ▸ (arrowWalk_length_lt_card K ρ p).le⟩

/-- There exists a directed walk from `u₀` to `u` in `ρ` attaining `longestPathLen K ρ u₀ u`,
provided `u` is reachable from `u₀`. -/
theorem exists_arrowWalk_length_eq_longestPathLen {u : Fin n}
    (hreach : Relation.ReflTransGen ρ.toDigraph.Adj u₀ u) :
    ∃ p : TauCeti.ArrowWalk ρ.toDigraph.AdjHom u₀ u, p.length = longestPathLen K ρ u₀ u := by
  obtain ⟨p₀⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hreach
  have hne : {m : ℕ | ∃ p : TauCeti.ArrowWalk ρ.toDigraph.AdjHom u₀ u, p.length = m}.Nonempty :=
    ⟨p₀.length, p₀, rfl⟩
  exact Nat.sSup_mem hne (longestPathLen_bddAbove K ρ u₀ u)

/-- The root vertex `u₀` has longest-path length `0` in an acyclic orientation. -/
@[simp] theorem longestPathLen_root : longestPathLen K ρ u₀ u₀ = 0 := by
  have hsub : {m : ℕ | ∃ p : TauCeti.ArrowWalk ρ.toDigraph.AdjHom u₀ u₀, p.length = m} = {0} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      exact Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp ρ.isAcyclic u₀ p
    · rintro rfl
      exact ⟨TauCeti.ArrowWalk.nil u₀, rfl⟩
  rw [longestPathLen, hsub, csSup_singleton]

/-- Every vertex `u ≠ u₀` reachable from `u₀` has positive longest-path length. -/
theorem longestPathLen_pos_of_ne {u : Fin n}
    (htrans : Relation.TransGen ρ.toDigraph.Adj u₀ u) :
    0 < longestPathLen K ρ u₀ u := by
  obtain ⟨p, hp⟩ := exists_arrowWalk_length_eq_longestPathLen K ρ u₀ htrans.to_reflTransGen
  have hne : u₀ ≠ u := fun h ↦ ρ.isAcyclic.ne_of_transGen htrans h
  have harr := TauCeti.ArrowWalk.arrows_ne_nil p hne
  have hlen : p.arrows.length = p.length := TauCeti.ArrowWalk.length_arrows p
  have hpos : 0 < p.arrows.length := List.length_pos_of_ne_nil harr
  omega

/-- If `i' ∈ inNeighbors K ρ i` and `i'` is reachable from `u₀`, then
`longestPathLen K ρ u₀ i' < longestPathLen K ρ u₀ i`. -/
theorem inNeighbors_longestPathLen_lt
    {i i' : Fin n} (hreach : Relation.ReflTransGen ρ.toDigraph.Adj u₀ i')
    (hi' : i' ∈ inNeighbors K ρ i) :
    longestPathLen K ρ u₀ i' < longestPathLen K ρ u₀ i := by
  rw [mem_inNeighbors_iff] at hi'
  obtain ⟨p, hp⟩ := exists_arrowWalk_length_eq_longestPathLen K ρ u₀ hreach
  have hle : (p.cons ⟨hi'⟩).length ≤ longestPathLen K ρ u₀ i :=
    le_csSup (longestPathLen_bddAbove K ρ u₀ i) ⟨p.cons ⟨hi'⟩, rfl⟩
  have hlen : (p.cons ⟨hi'⟩).length = p.length + 1 :=
    @Quiver.Path.length_cons (Fin n) ⟨ρ.toDigraph.AdjHom⟩ _ _ _ p ⟨hi'⟩
  omega

/-- For every `j : ℕ`, when all vertices are reachable from `u₀`, every incoming neighbor of a
vertex in `levelSet K ρ u₀ j` belongs to `levelSet K ρ u₀ j'` for some `j' < j`. -/
theorem inNeighbors_subset_biUnion_levelSet
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {j : ℕ} {i i' : Fin n} (hi : i ∈ levelSet K ρ u₀ j) (hi' : i' ∈ inNeighbors K ρ i) :
    ∃ j' < j, i' ∈ levelSet K ρ u₀ j' := by
  rw [mem_levelSet_iff] at hi
  refine ⟨longestPathLen K ρ u₀ i', ?_, (mem_levelSet_iff K ρ u₀ _ _).mpr rfl⟩
  rw [← hi]
  exact inNeighbors_longestPathLen_lt K ρ u₀ (hreach _) hi'

/-- Finset-union form of Lemma 2.3 (`\label{Ai}`):
`⋃_{i ∈ levelSet j} inNeighbors i ⊆ ⋃_{j' < j} levelSet j'`. -/
theorem biUnion_inNeighbors_levelSet_subset
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u) (j : ℕ) :
    (levelSet K ρ u₀ j).biUnion (inNeighbors K ρ) ⊆
      (Finset.range j).biUnion (levelSet K ρ u₀) := by
  intro i' hi'
  rw [Finset.mem_biUnion] at hi' ⊢
  obtain ⟨i, hi, hi'i⟩ := hi'
  obtain ⟨j', hj', hj'mem⟩ := inNeighbors_subset_biUnion_levelSet K ρ u₀ hreach hi hi'i
  exact ⟨j', Finset.mem_range.mpr hj', hj'mem⟩

/-- The root vertex `u₀` has no incoming neighbors in an orientation reachable from `u₀`. -/
@[simp] theorem inNeighbors_root_eq_empty
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u) :
    inNeighbors K ρ u₀ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i' hi'
  have hlt := inNeighbors_longestPathLen_lt K ρ u₀ (hreach _) hi'
  simp at hlt

/-- Every vertex `i ≠ u₀` reachable from `u₀` has at least one incoming neighbor. -/
theorem inNeighbors_nonempty_of_ne {i : Fin n}
    (htrans : Relation.TransGen ρ.toDigraph.Adj u₀ i) :
    (inNeighbors K ρ i).Nonempty := by
  obtain ⟨j, _, hj⟩ := Relation.TransGen.tail'_iff.mp htrans
  exact ⟨j, (mem_inNeighbors_iff K ρ i j).mpr hj⟩

private lemma exists_split_quiverPath {V : Type*} [Quiver V] {a b : V}
    (q : Quiver.Path a b) (k : ℕ) (hk : k ≤ q.length) :
    ∃ c : V,
      (∃ q₁ : Quiver.Path a c, q₁.length = k) ∧
      (∃ q₂ : Quiver.Path c b, q₂.length = q.length - k) := by
  induction q with
  | nil =>
    simp only [Quiver.Path.length_nil, Nat.le_zero] at hk
    subst hk
    exact ⟨a, ⟨Quiver.Path.nil, rfl⟩, ⟨Quiver.Path.nil, rfl⟩⟩
  | @cons m z q' e ih =>
    rcases eq_or_lt_of_le hk with hkeq | hklt
    · subst hkeq
      exact ⟨z, ⟨q'.cons e, rfl⟩, ⟨Quiver.Path.nil, by simp⟩⟩
    · have hk' : k ≤ q'.length := by simp only [Quiver.Path.length_cons] at hklt; omega
      obtain ⟨c, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := ih hk'
      refine ⟨c, ⟨q₁, hq₁⟩, ⟨q₂.cons e, ?_⟩⟩
      simp only [Quiver.Path.length_cons]
      omega

/-- Every layer `levelSet K ρ u₀ j` (`0 ≤ j ≤ maxPathLen K ρ u₀`) is nonempty when every vertex
is reachable from `u₀`. -/
theorem levelSet_nonempty_of_le
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {j : ℕ} (hj : j ≤ maxPathLen K ρ u₀) :
    (levelSet K ρ u₀ j).Nonempty := by
  obtain ⟨u_max, _, hu_max⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨u₀, Finset.mem_univ u₀⟩ (longestPathLen K ρ u₀)
  have hmax_eq : maxPathLen K ρ u₀ = longestPathLen K ρ u₀ u_max := hu_max
  obtain ⟨p, hp⟩ := exists_arrowWalk_length_eq_longestPathLen K ρ u₀ (hreach u_max)
  have hjp : j ≤ p.length := by omega
  obtain ⟨c, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ :=
    @exists_split_quiverPath (Fin n) ⟨ρ.toDigraph.AdjHom⟩ _ _ p j hjp
  have hj_le : j ≤ longestPathLen K ρ u₀ c :=
    hq₁ ▸ le_csSup (longestPathLen_bddAbove K ρ u₀ c) ⟨q₁, rfl⟩
  have hle_j : longestPathLen K ρ u₀ c ≤ j := by
    obtain ⟨r, hr⟩ := exists_arrowWalk_length_eq_longestPathLen K ρ u₀ (hreach c)
    let rq : TauCeti.ArrowWalk ρ.toDigraph.AdjHom u₀ u_max := TauCeti.ArrowWalk.comp r q₂
    have hcomp : rq.length ≤ longestPathLen K ρ u₀ u_max :=
      le_csSup (longestPathLen_bddAbove K ρ u₀ u_max) ⟨rq, rfl⟩
    have hrlen : TauCeti.ArrowWalk.length rq = r.length + TauCeti.ArrowWalk.length q₂ :=
      @Quiver.Path.length_comp (Fin n) ⟨ρ.toDigraph.AdjHom⟩ _ _ r _ q₂
    have hq₂' : TauCeti.ArrowWalk.length q₂ = p.length - j := hq₂
    omega
  exact ⟨c, (mem_levelSet_iff K ρ u₀ j c).mpr (le_antisymm hle_j hj_le)⟩

end LayeredDecomposition

end Papers.arxiv_0804_0901
