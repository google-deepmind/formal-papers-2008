module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Pan and Li-Lu Zhao, "Clique numbers of graphs and irreducible exact m-covers of Z",
arXiv:0804.0901v1 (2008-04-06), https://arxiv.org/abs/0804.0901. Original paper copyright (c) 2008
the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_0804_0901.Orientation

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Pi

/-!
# Ramsey-Type Clique Partition Theorems (Sections 1 and 2)

Formalizes the main graph-theoretic construction and theorems from Sections 1 and 2 of Hao Pan and
Li-Lu Zhao, *Clique numbers of graphs and irreducible exact $m$-covers of $\mathbb{Z}$*
(`arXiv:0804.0901v1`), `main.tex`:

- `vertexLayerAt` / `vertexLayer` / `expandedGraph`: the recursive graph construction $G^{(m)}$
  built from a finite connected triangle-free non-`k`-colorable graph `K` with a reachable acyclic
  orientation `ρ` and a base graph `G` with `G.cliqueNum = m - 1` and the `k`-partition property.
- `exists_graph_cliqueNum_eq_partition` (`\label{t2}`): for every `m ≥ 1` and `k ≥ 2`, there
  exists a finite simple graph `G` with `G.cliqueNum = m` such that for every `k`-partition
  `V_ : Fin k → Set V` of its vertex set, `∃ i, (G.induce (V_ i)).cliqueNum = G.cliqueNum`
  (with equivalent `sup` form `exists_graph_cliqueNum_eq_partition_sup`).
- `exists_graph_cliqueNum_eq_bipartition_sum_gt` (`\label{t1}`): Zhang's theorem (Theorem 1.1),
  for every `m ≥ 1`, there exists a finite simple graph `G` with `G.cliqueNum = m` such that for
  every bipartition `{V₁, V₂}` into nonempty subsets,
  `(G.induce V₁).cliqueNum + (G.induce V₂).cliqueNum > G.cliqueNum`.

## Main declarations

- `Papers.«arxiv-0804.0901».vertexLayerAt`
- `Papers.«arxiv-0804.0901».vertexLayer`
- `Papers.«arxiv-0804.0901».expandedVertex`
- `Papers.«arxiv-0804.0901».expandedRoot`
- `Papers.«arxiv-0804.0901».expandedGraph`
- `Papers.«arxiv-0804.0901».expandedGraph_cliqueNum_eq`
- `Papers.«arxiv-0804.0901».expandedGraph_partition_property`
- `Papers.«arxiv-0804.0901».exists_graph_cliqueNum_eq_partition`
- `Papers.«arxiv-0804.0901».exists_graph_cliqueNum_eq_partition_sup`
- `Papers.«arxiv-0804.0901».exists_graph_cliqueNum_eq_bipartition_sum_gt`

## Source correspondence

- `main.tex`:
  - Construction of $H_i$ and $G^{(m)}$ (Section 2): `vertexLayerAt`, `vertexLayer`,
    `expandedVertex`, `expandedRoot`, `expandedGraph`
  - Theorem 1.1 (`\label{t1}`): `exists_graph_cliqueNum_eq_bipartition_sum_gt`
  - Theorem 1.2 (`\label{t2}`): `exists_graph_cliqueNum_eq_partition`,
    `exists_graph_cliqueNum_eq_partition_sup`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_0804_0901

open Finset Function

section Construction

/-- Layer-indexed vertex type family `vertexLayerAt K ρ u₀ W j i` for the graph `G^{(m)}`:
at layer `j = 0`, vertices exist only at the root `i = u₀` (as `Unit`, representing `{x₀}`);
at layer `j > 0`, vertices at `i` with `longestPathLen K ρ u₀ i = j` are pairs `(g, x)` where
`g` selects one vertex from each incoming neighbor `p : {i' // i' ∈ inNeighbors K ρ i}` whose
longest-path length is `< j`, and `x : W` selects a vertex in the `g`-th copy of `G^{(m-1)}`.
The structural `< j` guard matches `inNeighbors_longestPathLen_lt` when every vertex is reachable
from `u₀` and makes structural recursion over `j : ℕ` well-founded. -/
noncomputable def vertexLayerAt {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) : ℕ → Fin n → Type
  | 0, i => if i = u₀ then Unit else Empty
  | j' + 1, i =>
    if longestPathLen K ρ u₀ i = j' + 1 then
      (Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i ∧ longestPathLen K ρ u₀ i' < j' + 1},
        vertexLayerAt K ρ u₀ W (longestPathLen K ρ u₀ p.1) p.1) × W
    else Empty

/-- Base layer unfolding for `vertexLayerAt` at depth `0`. -/
theorem vertexLayerAt_zero {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) (i : Fin n) :
    vertexLayerAt K ρ u₀ W 0 i = (if i = u₀ then Unit else Empty) := by
  rw [vertexLayerAt]

/-- Inductive layer unfolding for `vertexLayerAt` at depth `j' + 1`. -/
theorem vertexLayerAt_succ {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) (j' : ℕ) (i : Fin n) :
    vertexLayerAt K ρ u₀ W (j' + 1) i =
      (if longestPathLen K ρ u₀ i = j' + 1 then
        (Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i ∧ longestPathLen K ρ u₀ i' < j' + 1},
          vertexLayerAt K ρ u₀ W (longestPathLen K ρ u₀ p.1) p.1) × W
      else Empty) := by
  rw [vertexLayerAt]

/-- The vertex type of `H_i` in the inductive construction of `G^{(m)}`. -/
abbrev vertexLayer {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation) (u₀ : Fin n)
    (W : Type) (i : Fin n) : Type :=
  vertexLayerAt K ρ u₀ W (longestPathLen K ρ u₀ i) i

/-- Total vertex type `V(G^{(m)}) = ∐ i, V(H_i)`. -/
abbrev expandedVertex {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation) (u₀ : Fin n)
    (W : Type) : Type :=
  Σ i : Fin n, vertexLayer K ρ u₀ W i

/-- The canonical root vertex `x₀ ∈ V(H_{u₀})`. -/
noncomputable def expandedRoot {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) : expandedVertex K ρ u₀ W :=
  ⟨u₀, by
    change vertexLayerAt K ρ u₀ W (longestPathLen K ρ u₀ u₀) u₀
    rw [longestPathLen_root, vertexLayerAt_zero]
    simp only [↓reduceIte]
    exact ()⟩

/-- Unfolding of `expandedRoot`: its first component is `u₀`. -/
@[simp, grind =] theorem expandedRoot_fst {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type) :
    (expandedRoot K ρ u₀ W).1 = u₀ := rfl

/-- The root layer `vertexLayer K ρ u₀ W u₀` is a subsingleton (`Unit`). -/
scoped instance instSubsingletonVertexLayerRoot {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type) :
    Subsingleton (vertexLayer K ρ u₀ W u₀) := by
  change Subsingleton (vertexLayerAt K ρ u₀ W (longestPathLen K ρ u₀ u₀) u₀)
  rw [longestPathLen_root, vertexLayerAt, ite_eq_left rfl]
  infer_instance

/-- Unpacks a vertex of `H_i` (`i ≠ u₀`, assuming every vertex of `K` is reachable from `u₀` via
`hreach`) as `(g, x)`, where `g` indexes the copies of the base graph via choices in all
incoming-neighbor layers `H_{i'}` (`i' ∈ inNeighbors K ρ i`) and `x : W` is the vertex inside that
copy. -/
noncomputable def vertexLayerNonRootEquiv {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀) :
    vertexLayer K ρ u₀ W i ≃
      (Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1) × W := by
  have htrans : Relation.TransGen ρ.toDigraph.Adj u₀ i :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp (hreach i)).resolve_left hi
  have hpos : 0 < longestPathLen K ρ u₀ i := longestPathLen_pos_of_ne K ρ u₀ htrans
  have hsucc : longestPathLen K ρ u₀ i = (longestPathLen K ρ u₀ i - 1) + 1 :=
    (Nat.sub_add_cancel hpos).symm
  let A_lt := {i' : Fin n //
    i' ∈ inNeighbors K ρ i ∧ longestPathLen K ρ u₀ i' < (longestPathLen K ρ u₀ i - 1) + 1}
  let A := {i' : Fin n // i' ∈ inNeighbors K ρ i}
  let fPi : (Π p : A_lt, vertexLayer K ρ u₀ W p.1) → (Π q : A, vertexLayer K ρ u₀ W q.1) :=
    fun g q ↦ g ⟨q.1, q.2, by
      have hlt := inNeighbors_longestPathLen_lt K ρ u₀ (hreach _) q.2
      omega⟩
  let gPi : (Π q : A, vertexLayer K ρ u₀ W q.1) → (Π p : A_lt, vertexLayer K ρ u₀ W p.1) :=
    fun g p ↦ g ⟨p.1, p.2.1⟩
  have hpi_eq : (Π p : A_lt, vertexLayer K ρ u₀ W p.1) ≃ (Π q : A, vertexLayer K ρ u₀ W q.1) :=
    { toFun := fPi
      invFun := gPi
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq :
      vertexLayer K ρ u₀ W i = ((Π p : A_lt, vertexLayer K ρ u₀ W p.1) × W) := by
    dsimp [vertexLayer]
    conv_lhs => rw [hsucc]
    rw [vertexLayerAt]
    simp only [hsucc.symm, ↓reduceIte, A_lt]
  exact (Equiv.cast heq).trans (Equiv.prodCongr hpi_eq (Equiv.refl W))

/-- Each layer-depth fiber `vertexLayerAt K ρ u₀ W j i` is finite whenever `W` is finite. -/
scoped instance instFiniteVertexLayerAt {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) [Finite W] :
    ∀ (j : ℕ) (i : Fin n), Finite (vertexLayerAt K ρ u₀ W j i) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro i
    cases j with
    | zero =>
      rw [vertexLayerAt]
      split_ifs <;> infer_instance
    | succ j' =>
      rw [vertexLayerAt]
      split_ifs with hlen
      · have : ∀ p : {i' : Fin n //
            i' ∈ inNeighbors K ρ i ∧ longestPathLen K ρ u₀ i' < j' + 1},
            Finite (vertexLayerAt K ρ u₀ W (longestPathLen K ρ u₀ p.1) p.1) :=
          fun p ↦ ih (longestPathLen K ρ u₀ p.1) p.2.2 p.1
        infer_instance
      · infer_instance

/-- Each layer vertex type `vertexLayer K ρ u₀ W i` is finite whenever `W` is finite. -/
scoped instance instFiniteVertexLayer {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) [Finite W] (i : Fin n) :
    Finite (vertexLayer K ρ u₀ W i) :=
  instFiniteVertexLayerAt K ρ u₀ W _ i

/-- The total vertex type `expandedVertex K ρ u₀ W` is finite whenever `W` is finite. -/
scoped instance instFiniteExpandedVertex {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type) [Finite W] :
    Finite (expandedVertex K ρ u₀ W) := by
  have : ∀ i : Fin n, Finite (vertexLayer K ρ u₀ W i) := instFiniteVertexLayer K ρ u₀ W
  infer_instance

/-- Copy-selector map for `i ≠ u₀` (under global reachability `hreach` from `u₀`): maps `v` in
`vertexLayer K ρ u₀ W i` to the first component of `vertexLayerNonRootEquiv`, indexing copies of
the base graph via choices on `inNeighbors K ρ i`. -/
noncomputable def layerCopyOf {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀) (v : vertexLayer K ρ u₀ W i) :
    Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1 :=
  (vertexLayerNonRootEquiv K ρ u₀ W hreach hi v).1

/-- Definitional unfolding of `layerCopyOf`. -/
theorem layerCopyOf_def {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀) (v : vertexLayer K ρ u₀ W i) :
    layerCopyOf K ρ u₀ W hreach hi v = (vertexLayerNonRootEquiv K ρ u₀ W hreach hi v).1 := rfl

/-- Vertex-in-copy map for `i ≠ u₀` (under global reachability `hreach` from `u₀`): returns the
coordinate `x : W` inside the selected copy at layer `i`. -/
noncomputable def layerCoordOf {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀) (v : vertexLayer K ρ u₀ W i) : W :=
  (vertexLayerNonRootEquiv K ρ u₀ W hreach hi v).2

/-- Definitional unfolding of `layerCoordOf`. -/
theorem layerCoordOf_def {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀) (v : vertexLayer K ρ u₀ W i) :
    layerCoordOf K ρ u₀ W hreach hi v = (vertexLayerNonRootEquiv K ρ u₀ W hreach hi v).2 := rfl

/-- Reconstructs a vertex of `vertexLayer K ρ u₀ W i` (`i ≠ u₀`, under global reachability `hreach`
from `u₀`) from copy selector `g` and coordinate `w : W`. -/
noncomputable def makeCopyVertex {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀)
    (g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1) (w : W) :
    vertexLayer K ρ u₀ W i :=
  (vertexLayerNonRootEquiv K ρ u₀ W hreach hi).symm (g, w)

/-- Definitional unfolding of `makeCopyVertex`. -/
theorem makeCopyVertex_def {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀)
    (g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1) (w : W) :
    makeCopyVertex K ρ u₀ W hreach hi g w =
      (vertexLayerNonRootEquiv K ρ u₀ W hreach hi).symm (g, w) := rfl

/-- Applying `vertexLayerNonRootEquiv` returns `(layerCopyOf ..., layerCoordOf ...)`. -/
@[simp, grind =] theorem vertexLayerNonRootEquiv_apply {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀) (v : vertexLayer K ρ u₀ W i) :
    vertexLayerNonRootEquiv K ρ u₀ W hreach hi v =
      (layerCopyOf K ρ u₀ W hreach hi v, layerCoordOf K ρ u₀ W hreach hi v) := rfl

/-- Evaluating `layerCopyOf` on `(vertexLayerNonRootEquiv ...).symm (g, w)` recovers `g`. -/
@[simp, grind =] theorem layerCopyOf_symm {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀)
    (g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1) (w : W) :
    layerCopyOf K ρ u₀ W hreach hi
      ((vertexLayerNonRootEquiv K ρ u₀ W hreach hi).symm (g, w)) = g := by
  simp [layerCopyOf]

/-- Evaluating `layerCoordOf` on `(vertexLayerNonRootEquiv ...).symm (g, w)` recovers `w`. -/
@[simp, grind =] theorem layerCoordOf_symm {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀)
    (g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1) (w : W) :
    layerCoordOf K ρ u₀ W hreach hi
      ((vertexLayerNonRootEquiv K ρ u₀ W hreach hi).symm (g, w)) = w := by
  simp [layerCoordOf]

/-- Evaluating `layerCopyOf` on `makeCopyVertex` recovers `g`. -/
@[simp] theorem layerCopyOf_makeCopyVertex {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀)
    (g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1) (w : W) :
    layerCopyOf K ρ u₀ W hreach hi (makeCopyVertex K ρ u₀ W hreach hi g w) = g := by
  rw [makeCopyVertex_def, layerCopyOf_symm]

/-- Evaluating `layerCoordOf` on `makeCopyVertex` recovers `w`. -/
@[simp] theorem layerCoordOf_makeCopyVertex {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {i : Fin n} (hi : i ≠ u₀)
    (g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1) (w : W) :
    layerCoordOf K ρ u₀ W hreach hi (makeCopyVertex K ρ u₀ W hreach hi g w) = w := by
  rw [makeCopyVertex_def, layerCoordOf_symm]

/-- Auxiliary asymmetric edge condition (under global reachability `hreach` from `u₀`): `x` lies
in `vertexLayer K ρ u₀ W i'` and `y` lies in `vertexLayer K ρ u₀ W i` with
`i' ∈ inNeighbors K ρ i` (so `i ≠ u₀`), and `x` matches the `i'`-th coordinate of `y`'s copy
selector. -/
def isLayerForwardAdj {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (x y : expandedVertex K ρ u₀ W) : Prop :=
  ∃ (hy : y.1 ≠ u₀) (hx : x.1 ∈ inNeighbors K ρ y.1),
    layerCopyOf K ρ u₀ W hreach hy y.2 ⟨x.1, hx⟩ = x.2

/-- Definitional unfolding of `isLayerForwardAdj`. -/
lemma isLayerForwardAdj_def {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (x y : expandedVertex K ρ u₀ W) :
    isLayerForwardAdj K ρ u₀ W hreach x y =
      (∃ (hy : y.1 ≠ u₀) (hx : x.1 ∈ inNeighbors K ρ y.1),
        layerCopyOf K ρ u₀ W hreach hy y.2 ⟨x.1, hx⟩ = x.2) := rfl

/-- Characterization of `isLayerForwardAdj`. -/
@[simp, grind =] lemma isLayerForwardAdj_iff {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (x y : expandedVertex K ρ u₀ W) :
    isLayerForwardAdj K ρ u₀ W hreach x y ↔
      ∃ (hy : y.1 ≠ u₀) (hx : x.1 ∈ inNeighbors K ρ y.1),
        layerCopyOf K ρ u₀ W hreach hy y.2 ⟨x.1, hx⟩ = x.2 := Iff.rfl

/-- Within-layer copy adjacency (under global reachability `hreach` from `u₀`): `u` and `v` lie
in the same copy of `G` inside `vertexLayer K ρ u₀ W i` (`i ≠ u₀`) and their `W`-coordinates are
adjacent in `G`. -/
def isLayerCopyAdj {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) {W : Type} (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (u v : expandedVertex K ρ u₀ W) : Prop :=
  ∃ (i : Fin n) (hi : i ≠ u₀) (x y : vertexLayer K ρ u₀ W i),
    u = ⟨i, x⟩ ∧ v = ⟨i, y⟩ ∧
      layerCopyOf K ρ u₀ W hreach hi x = layerCopyOf K ρ u₀ W hreach hi y ∧
      G.Adj (layerCoordOf K ρ u₀ W hreach hi x) (layerCoordOf K ρ u₀ W hreach hi y)

/-- Definitional unfolding of `isLayerCopyAdj`. -/
lemma isLayerCopyAdj_def {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) {W : Type} (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (u v : expandedVertex K ρ u₀ W) :
    isLayerCopyAdj K ρ u₀ G hreach u v =
      (∃ (i : Fin n) (hi : i ≠ u₀) (x y : vertexLayer K ρ u₀ W i),
        u = ⟨i, x⟩ ∧ v = ⟨i, y⟩ ∧
          layerCopyOf K ρ u₀ W hreach hi x = layerCopyOf K ρ u₀ W hreach hi y ∧
          G.Adj (layerCoordOf K ρ u₀ W hreach hi x)
            (layerCoordOf K ρ u₀ W hreach hi y)) := rfl

/-- Characterization of `isLayerCopyAdj`. -/
@[simp, grind =] lemma isLayerCopyAdj_iff {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) {W : Type} (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (u v : expandedVertex K ρ u₀ W) :
    isLayerCopyAdj K ρ u₀ G hreach u v ↔
      ∃ (i : Fin n) (hi : i ≠ u₀) (x y : vertexLayer K ρ u₀ W i),
        u = ⟨i, x⟩ ∧ v = ⟨i, y⟩ ∧
          layerCopyOf K ρ u₀ W hreach hi x = layerCopyOf K ρ u₀ W hreach hi y ∧
          G.Adj (layerCoordOf K ρ u₀ W hreach hi x)
            (layerCoordOf K ρ u₀ W hreach hi y) := Iff.rfl

/-- The recursive graph built on `expandedVertex K ρ u₀ W` from a simple graph `K : SimpleGraph
(Fin n)` with acyclic orientation `ρ` reachable from `u₀` (`hreach`) and a base graph `G` on `W`:
- Within each copy `g` of `G` inside `vertexLayer K ρ u₀ W i` (`i ≠ u₀`), adjacency is inherited
  from `G`.
- Between `vertexLayer K ρ u₀ W i'` and `vertexLayer K ρ u₀ W i` with `i' ∈ inNeighbors K ρ i`, a
  vertex `x` in layer `i'` is adjacent to all vertices `(g, y)` in copy `g` at layer `i` iff
  `g ⟨i', hi'⟩ = x`. -/
noncomputable def expandedGraph {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) {W : Type} (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u) :
    SimpleGraph (expandedVertex K ρ u₀ W) where
  Adj u v :=
    isLayerCopyAdj K ρ u₀ G hreach u v ∨
    isLayerForwardAdj K ρ u₀ W hreach u v ∨
    isLayerForwardAdj K ρ u₀ W hreach v u
  symm := ⟨by
    rintro u v (⟨i, hi, x, y, rfl, rfl, hcopy, hadj⟩ | hf | hb)
    · exact Or.inl ⟨i, hi, y, x, rfl, rfl, hcopy.symm, hadj.symm⟩
    · exact Or.inr (Or.inr hf)
    · exact Or.inr (Or.inl hb)⟩
  loopless := ⟨by
    intro v h
    rcases v with ⟨i, z⟩
    rcases h with ⟨j, _, x, y, hx, hy, _, hadj⟩ | ⟨_, hx, _⟩ | ⟨_, hx, _⟩
    · cases hx
      cases hy
      exact G.ne_of_adj hadj rfl
    · rw [mem_inNeighbors_iff] at hx
      exact ρ.isAcyclic.ne_of_transGen (Relation.TransGen.single hx) rfl
    · rw [mem_inNeighbors_iff] at hx
      exact ρ.isAcyclic.ne_of_transGen (Relation.TransGen.single hx) rfl⟩

/-- Adjacency characterization for `expandedGraph`. -/
@[simp, grind =] theorem expandedGraph_adj {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) {W : Type} (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {u v : expandedVertex K ρ u₀ W} :
    (expandedGraph K ρ u₀ G hreach).Adj u v ↔
      isLayerCopyAdj K ρ u₀ G hreach u v ∨
      isLayerForwardAdj K ρ u₀ W hreach u v ∨
      isLayerForwardAdj K ρ u₀ W hreach v u := Iff.rfl

end Construction

section Properties

private lemma vertexLayer_nonempty {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) (W : Type) [Nonempty W]
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u) :
    ∀ j (i : Fin n), longestPathLen K ρ u₀ i = j → Nonempty (vertexLayer K ρ u₀ W i) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro i hi
    by_cases hroot : i = u₀
    · subst hroot
      exact ⟨(expandedRoot K ρ i W).2⟩
    · refine ⟨(vertexLayerNonRootEquiv K ρ u₀ W hreach hroot).symm (fun p ↦ ?_,
        Classical.arbitrary W)⟩
      have hp_lt := inNeighbors_longestPathLen_lt K ρ u₀ (hreach _) p.2
      rw [hi] at hp_lt
      exact (ih (longestPathLen K ρ u₀ p.1) hp_lt p.1 rfl).some

private lemma adj_implies_eq_or_K_adj {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) {W : Type} (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {u v : expandedVertex K ρ u₀ W}
    (huv : (expandedGraph K ρ u₀ G hreach).Adj u v) :
    u.1 = v.1 ∨ K.Adj u.1 v.1 := by
  rcases huv with ⟨i, _, _, _, hu, hv, _, _⟩ | ⟨_, hx, _⟩ | ⟨_, hx, _⟩
  · left
    rw [hu, hv]
  · right
    rw [mem_inNeighbors_iff] at hx
    exact ρ.adj_of_toDigraph_adj hx
  · right
    rw [mem_inNeighbors_iff] at hx
    exact (ρ.adj_of_toDigraph_adj hx).symm

private lemma adj_of_ne_layer_forward {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) {W : Type} (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {u v : expandedVertex K ρ u₀ W} (hne : u.1 ≠ v.1)
    (huv : (expandedGraph K ρ u₀ G hreach).Adj u v) :
    isLayerForwardAdj K ρ u₀ W hreach u v ∨ isLayerForwardAdj K ρ u₀ W hreach v u := by
  rcases huv with ⟨i, _, _, _, hu, hv, _, _⟩ | hf | hb
  · exfalso
    apply hne
    rw [hu, hv]
  · exact Or.inl hf
  · exact Or.inr hb

private lemma same_layer_adj_coords {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) {W : Type} (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {b : Fin n} (hb0 : b ≠ u₀)
    {u v : expandedVertex K ρ u₀ W} (hu : u.1 = b) (hv : v.1 = b)
    (hadj : (expandedGraph K ρ u₀ G hreach).Adj u v) :
    G.Adj
      (layerCoordOf K ρ u₀ W hreach hb0 (hu ▸ u.2))
      (layerCoordOf K ρ u₀ W hreach hb0 (hv ▸ v.2)) := by
  rcases hadj with ⟨j, _, x, y, hx, hy, _, hGadj⟩ | ⟨_, hx, _⟩ | ⟨_, hx, _⟩
  · rcases u with ⟨a, xa⟩
    rcases v with ⟨c, yc⟩
    dsimp only at hu hv hx hy
    cases hu
    cases hv
    obtain rfl : j = b := congrArg Sigma.fst hx.symm
    obtain rfl : xa = x := eq_of_heq (Sigma.ext_iff.mp hx).2
    obtain rfl : yc = y := eq_of_heq (Sigma.ext_iff.mp hy).2
    exact hGadj
  · rw [mem_inNeighbors_iff, hu, hv] at hx
    exact (ρ.isAcyclic.ne_of_transGen (Relation.TransGen.single hx) rfl).elim
  · rw [mem_inNeighbors_iff, hu, hv] at hx
    exact (ρ.isAcyclic.ne_of_transGen (Relation.TransGen.single hx) rfl).elim

private lemma single_layer_clique_card_le {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) {W : Type} [Finite W] (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {b : Fin n} (hb0 : b ≠ u₀) {S : Finset (expandedVertex K ρ u₀ W)}
    (hS : (expandedGraph K ρ u₀ G hreach).IsClique (S : Set (expandedVertex K ρ u₀ W)))
    (hfst : ∀ u ∈ S, u.1 = b) :
    S.card ≤ G.cliqueNum := by
  classical
  have := Fintype.ofFinite W
  have := Fintype.ofFinite (expandedVertex K ρ u₀ W)
  let f : S → W := fun u ↦ layerCoordOf K ρ u₀ W hreach hb0 (hfst u.1 u.2 ▸ u.1.2)
  have hf_adj : ∀ u v : S, u ≠ v → G.Adj (f u) (f v) := by
    intro u v huv
    exact same_layer_adj_coords K ρ u₀ G hreach hb0 (hfst u.1 u.2) (hfst v.1 v.2)
      (hS u.2 v.2 (fun h ↦ huv (Subtype.ext h)))
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra hne
    exact G.ne_of_adj (hf_adj u v hne) huv
  let img : Finset W := Finset.univ.image f
  have hcard_eq : img.card = S.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
  have himg_clique : G.IsClique (img : Set W) := by
    intro w₁ hw₁ w₂ hw₂ hw12
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, img] at hw₁ hw₂
    obtain ⟨u, rfl⟩ := hw₁
    obtain ⟨v, rfl⟩ := hw₂
    exact hf_adj u v (fun h ↦ hw12 (congrArg f h))
  have hle := himg_clique.card_le_cliqueNum
  omega

private lemma directed_two_layer_clique_card_le {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) {W : Type} [Finite W] (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    {Ω Ωa Ωb : Finset (expandedVertex K ρ u₀ W)}
    (hΩ : (expandedGraph K ρ u₀ G hreach).IsClique (Ω : Set (expandedVertex K ρ u₀ W)))
    {a b : Fin n} (hab : a ≠ b) (hfa : ∀ x ∈ Ωa, x.1 = a) (hfb : ∀ y ∈ Ωb, y.1 = b)
    (hsubA : Ωa ⊆ Ω) (hsubB : Ωb ⊆ Ω) (hneA : Ωa.Nonempty) (hneB : Ωb.Nonempty)
    (hadj_ab : ρ.toDigraph.Adj a b) :
    Ωa.card + Ωb.card ≤ G.cliqueNum + 1 := by
  obtain ⟨y₀, hy₀⟩ := hneB
  have ha_in_N : a ∈ inNeighbors K ρ b := (mem_inNeighbors_iff K ρ b a).mpr hadj_ab
  have hb_ne_u0 : b ≠ u₀ := by
    intro hb0
    have ha_in_root : a ∈ inNeighbors K ρ u₀ := hb0 ▸ ha_in_N
    rw [inNeighbors_root_eq_empty K ρ u₀ hreach] at ha_in_root
    exact Finset.notMem_empty _ ha_in_root
  have hΩa_subsing : Ωa.card = 1 := by
    refine Finset.card_eq_one.mpr ?_
    obtain ⟨x₀, hx₀⟩ := hneA
    refine ⟨x₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ ?_⟩⟩
    by_contra hxne
    have hxy0 : (expandedGraph K ρ u₀ G hreach).Adj x y₀ :=
      hΩ (hsubA hx) (hsubB hy₀) (fun h ↦ hab ((hfa x hx).symm.trans (h ▸ hfb y₀ hy₀)))
    have hx0y0 : (expandedGraph K ρ u₀ G hreach).Adj x₀ y₀ :=
      hΩ (hsubA hx₀) (hsubB hy₀) (fun h ↦ hab ((hfa x₀ hx₀).symm.trans (h ▸ hfb y₀ hy₀)))
    have extract : ∀ z ∈ Ωa, (expandedGraph K ρ u₀ G hreach).Adj z y₀ →
        HEq (layerCopyOf K ρ u₀ W hreach hb_ne_u0
          (hfb y₀ hy₀ ▸ y₀.2) ⟨a, ha_in_N⟩) z.2 := by
      intro z hz hadj_zy
      rcases adj_of_ne_layer_forward K ρ u₀ G hreach
          (by rw [hfa z hz, hfb y₀ hy₀]; exact hab) hadj_zy with
        ⟨_, hzx, heq_copy⟩ | ⟨_, hyx, _⟩
      · have hzb : z.1 = a := hfa z hz
        have hyb : y₀.1 = b := hfb y₀ hy₀
        cases z with | mk za zx =>
        cases y₀ with | mk yb yy =>
        simp only at hzb hyb hzx heq_copy
        subst hzb
        subst hyb
        exact heq_of_eq heq_copy
      · rw [mem_inNeighbors_iff, hfb y₀ hy₀, hfa z hz] at hyx
        exact (ρ.isAcyclic.ne_of_transGen
          ((Relation.TransGen.single hadj_ab).tail hyx) rfl).elim
    exact hxne (Sigma.ext ((hfa x hx).trans (hfa x₀ hx₀).symm)
      ((extract x hx hxy0).symm.trans (extract x₀ hx₀ hx0y0)))
  have hΩb_le : Ωb.card ≤ G.cliqueNum :=
    single_layer_clique_card_le K ρ u₀ G hreach hb_ne_u0 (hΩ.subset hsubB) hfb
  omega

private lemma isClique_expandedGraph_card_le {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) {W : Type} [Finite W] (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (hcf : K.CliqueFree 3) {Ω : Finset (expandedVertex K ρ u₀ W)}
    (hΩ : (expandedGraph K ρ u₀ G hreach).IsClique (Ω : Set (expandedVertex K ρ u₀ W))) :
    Ω.card ≤ G.cliqueNum + 1 := by
  classical
  let supp : Finset (Fin n) := Ω.image Sigma.fst
  have hsupp_clique : K.IsClique (supp : Set (Fin n)) := by
    intro i hi j hj hij
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, supp] at hi hj
    obtain ⟨u, hu, rfl⟩ := hi
    obtain ⟨v, hv, rfl⟩ := hj
    have huv_ne : u ≠ v := fun heq ↦ hij (congrArg Sigma.fst heq)
    exact (adj_implies_eq_or_K_adj K ρ u₀ G hreach (hΩ hu hv huv_ne)).resolve_left hij
  have hsupp_card_le : supp.card ≤ 2 := by
    by_contra hgt
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ supp.card)
    exact hcf t ⟨hsupp_clique.subset ht_sub, ht_card⟩
  by_cases hcard1 : supp.card ≤ 1
  · rcases eq_or_lt_of_le (Nat.zero_le supp.card) with h0 | hpos
    · have hΩ_empty : Ω = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hmem : u.1 ∈ supp := Finset.mem_image_of_mem _ hu
        rw [Finset.card_eq_zero.mp h0.symm] at hmem
        exact Finset.notMem_empty _ hmem
      simp [hΩ_empty]
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (by omega : supp.card = 1)
      have all_fst : ∀ u ∈ Ω, u.1 = i := fun u hu ↦ by
        have hmem : u.1 ∈ supp := Finset.mem_image_of_mem _ hu
        rwa [hi_eq, Finset.mem_singleton] at hmem
      by_cases hi0 : i = u₀
      · subst hi0
        have hsubsing : (Ω : Set (expandedVertex K ρ i W)).Subsingleton := by
          rintro ⟨a, x⟩ ha ⟨b, y⟩ hb
          have ha' : a = i := all_fst ⟨a, x⟩ ha
          have hb' : b = i := all_fst ⟨b, y⟩ hb
          subst ha'
          subst hb'
          exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim x y))
        have hcard : Ω.card ≤ 1 := Finset.card_le_one.mpr hsubsing
        omega
      · exact (single_layer_clique_card_le K ρ u₀ G hreach hi0 hΩ all_fst).trans (Nat.le_succ _)
  · obtain ⟨i₁, i₂, hne12, hsupp_eq⟩ := Finset.card_eq_two.mp (by omega : supp.card = 2)
    let Ω₁ : Finset (expandedVertex K ρ u₀ W) := Ω.filter (fun u ↦ u.1 = i₁)
    let Ω₂ : Finset (expandedVertex K ρ u₀ W) := Ω.filter (fun u ↦ u.1 = i₂)
    have hdisj : Disjoint Ω₁ Ω₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      hne12 ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
    have hunion : Ω = Ω₁ ∪ Ω₂ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Ω₁, Ω₂]
      refine ⟨fun hu ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have hmem : u.1 ∈ supp := Finset.mem_image_of_mem _ hu
      rw [hsupp_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.imp (fun h1 ↦ ⟨hu, h1⟩) (fun h2 ↦ ⟨hu, h2⟩)
    have hΩ₁_ne : Ω₁.Nonempty := by
      have hi1 : i₁ ∈ supp := hsupp_eq ▸ Finset.mem_insert_self _ _
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi1
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
    have hΩ₂_ne : Ω₂.Nonempty := by
      have hi2 : i₂ ∈ supp := by rw [hsupp_eq]; simp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi2
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
    obtain ⟨u₁, hu₁⟩ := hΩ₁_ne
    obtain ⟨u₂, hu₂⟩ := hΩ₂_ne
    have hu₁_fst : u₁.1 = i₁ := (Finset.mem_filter.mp hu₁).2
    have hu₂_fst : u₂.1 = i₂ := (Finset.mem_filter.mp hu₂).2
    have hu12_ne : u₁ ≠ u₂ :=
      fun heq ↦ hne12 (hu₁_fst.symm.trans ((congrArg Sigma.fst heq).trans hu₂_fst))
    have hdir := adj_of_ne_layer_forward K ρ u₀ G hreach
      (by rw [hu₁_fst, hu₂_fst]; exact hne12)
      (hΩ (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 hu12_ne)
    have hcard_union : Ω.card = Ω₁.card + Ω₂.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    rcases hdir with ⟨_, hx, _⟩ | ⟨_, hx, _⟩
    · rw [mem_inNeighbors_iff, hu₁_fst, hu₂_fst] at hx
      have hbound := directed_two_layer_clique_card_le K ρ u₀ G hreach hΩ hne12
        (fun x hx' ↦ (Finset.mem_filter.mp hx').2) (fun y hy' ↦ (Finset.mem_filter.mp hy').2)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hx
      have hle1 : Ω₁.card + Ω₂.card ≤ G.cliqueNum + 1 := hbound
      omega
    · rw [mem_inNeighbors_iff, hu₁_fst, hu₂_fst] at hx
      have hbound := directed_two_layer_clique_card_le K ρ u₀ G hreach hΩ hne12.symm
        (fun x hx' ↦ (Finset.mem_filter.mp hx').2) (fun y hy' ↦ (Finset.mem_filter.mp hy').2)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) ⟨u₂, hu₂⟩ ⟨u₁, hu₁⟩ hx
      have hle2 : Ω₂.card + Ω₁.card ≤ G.cliqueNum + 1 := hbound
      omega

/-- The clique number of `expandedGraph K ρ u₀ G hreach` equals `G.cliqueNum + 1` whenever
`[Finite W]`, `[Nonempty W]`, every vertex of `K` is reachable from `u₀` in `ρ` (`hreach`),
`K.CliqueFree 3`, and `u₀` has at least one out-neighbor in `ρ` (`∃ i, u₀ ∈ inNeighbors K ρ i`). -/
theorem expandedGraph_cliqueNum_eq {n : ℕ} (K : SimpleGraph (Fin n)) (ρ : K.AcyclicOrientation)
    (u₀ : Fin n) {W : Type} [Finite W] [Nonempty W] (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (hcf : K.CliqueFree 3) (hD1 : ∃ i : Fin n, u₀ ∈ inNeighbors K ρ i) :
    (expandedGraph K ρ u₀ G hreach).cliqueNum = G.cliqueNum + 1 := by
  classical
  have := Fintype.ofFinite W
  have := Fintype.ofFinite (expandedVertex K ρ u₀ W)
  apply le_antisymm
  · obtain ⟨Ω, hΩ⟩ := (expandedGraph K ρ u₀ G hreach).exists_isNClique_cliqueNum
    rw [← hΩ.card_eq]
    exact isClique_expandedGraph_card_le K ρ u₀ G hreach hcf hΩ.isClique
  · obtain ⟨i₁, hi₁_mem⟩ := hD1
    have hi₁_ne : i₁ ≠ u₀ := by
      intro h
      have hi_root : u₀ ∈ inNeighbors K ρ u₀ := h ▸ hi₁_mem
      rw [inNeighbors_root_eq_empty K ρ u₀ hreach] at hi_root
      exact Finset.notMem_empty _ hi_root
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    let g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i₁}, vertexLayer K ρ u₀ W p.1 :=
      fun p ↦ (vertexLayer_nonempty K ρ u₀ W hreach _ p.1 rfl).some
    let rootV : expandedVertex K ρ u₀ W := ⟨u₀, (expandedRoot K ρ u₀ W).2⟩
    let mkV : W → expandedVertex K ρ u₀ W :=
      fun w ↦ ⟨i₁, makeCopyVertex K ρ u₀ W hreach hi₁_ne g w⟩
    have hmkV_inj : Function.Injective mkV := by
      intro w₁ w₂ heq
      have h2 := eq_of_heq (Sigma.ext_iff.mp heq).2
      have h3 := congrArg (layerCoordOf K ρ u₀ W hreach hi₁_ne) h2
      simpa [mkV, layerCoordOf_makeCopyVertex] using h3
    let img : Finset (expandedVertex K ρ u₀ W) := S.image mkV
    have hroot_not_img : rootV ∉ img := by
      intro hmem
      simp only [Finset.mem_image, img] at hmem
      obtain ⟨w, _, hw⟩ := hmem
      exact hi₁_ne (congrArg Sigma.fst hw)
    let Ω : Finset (expandedVertex K ρ u₀ W) := insert rootV img
    have hΩ_clique :
        (expandedGraph K ρ u₀ G hreach).IsClique (Ω : Set (expandedVertex K ρ u₀ W)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image,
        Ω, img] at hx hy
      rcases hx with rfl | ⟨w₁, hw₁, rfl⟩
      · rcases hy with rfl | ⟨w₂, hw₂, rfl⟩
        · exact (hxy rfl).elim
        · refine Or.inr (Or.inl ⟨hi₁_ne, hi₁_mem, ?_⟩)
          rw [layerCopyOf_makeCopyVertex]
          exact Subsingleton.elim _ _
      · rcases hy with rfl | ⟨w₂, hw₂, rfl⟩
        · refine Or.inr (Or.inr ⟨hi₁_ne, hi₁_mem, ?_⟩)
          rw [layerCopyOf_makeCopyVertex]
          exact Subsingleton.elim _ _
        · refine Or.inl ⟨i₁, hi₁_ne, makeCopyVertex K ρ u₀ W hreach hi₁_ne g w₁,
            makeCopyVertex K ρ u₀ W hreach hi₁_ne g w₂, rfl, rfl, ?_, ?_⟩
          · simp [layerCopyOf_makeCopyVertex]
          · simp only [layerCoordOf_makeCopyVertex]
            exact hS.isClique hw₁ hw₂ (fun heq ↦ hxy (by subst heq; rfl))
    have hcard : Ω.card = G.cliqueNum + 1 := by
      rw [Finset.card_insert_of_notMem hroot_not_img, Finset.card_image_of_injective _ hmkV_inj,
        hS.card_eq]
    simpa [hcard] using hΩ_clique.card_le_cliqueNum

private noncomputable def chosenVertexAt {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (copyWitness : ∀ (i : Fin n), i ≠ u₀ →
      (Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1) → W) :
    ∀ (j : ℕ) (i : Fin n), longestPathLen K ρ u₀ i = j → vertexLayer K ρ u₀ W i
  | j, i, hi =>
    if hroot : i = u₀ then
      hroot ▸ (expandedRoot K ρ u₀ W).2
    else
      let g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1 :=
        fun p ↦
          have hlt : longestPathLen K ρ u₀ p.1 < j := by
            rw [← hi]
            exact inNeighbors_longestPathLen_lt K ρ u₀ (hreach _) p.2
          chosenVertexAt K ρ u₀ W hreach copyWitness (longestPathLen K ρ u₀ p.1) p.1 rfl
      makeCopyVertex K ρ u₀ W hreach hroot g (copyWitness i hroot g)

private lemma chosenVertexAt_root {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (copyWitness : ∀ (i : Fin n), i ≠ u₀ →
      (Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1) → W)
    (j : ℕ) (hj : longestPathLen K ρ u₀ u₀ = j) :
    chosenVertexAt K ρ u₀ W hreach copyWitness j u₀ hj = (expandedRoot K ρ u₀ W).2 := by
  rw [chosenVertexAt]
  exact dite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma chosenVertexAt_ne_root {n : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) (W : Type)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (copyWitness : ∀ (i : Fin n), i ≠ u₀ →
      (Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1) → W)
    (j : ℕ) {i : Fin n} (hi : i ≠ u₀) (hj : longestPathLen K ρ u₀ i = j) :
    chosenVertexAt K ρ u₀ W hreach copyWitness j i hj =
      makeCopyVertex K ρ u₀ W hreach hi
        (fun p ↦ chosenVertexAt K ρ u₀ W hreach copyWitness
          (longestPathLen K ρ u₀ p.1) p.1 rfl)
        (copyWitness i hi fun p ↦ chosenVertexAt K ρ u₀ W hreach copyWitness
          (longestPathLen K ρ u₀ p.1) p.1 rfl) := by
  rw [chosenVertexAt]
  exact dite_eq_right hi

private lemma expandedGraph_induce_clique_lift {n k : ℕ} (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) {W : Type} [Finite W] (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (V : Fin k → Set (expandedVertex K ρ u₀ W))
    {x y : Fin n} (hadj_xy : ρ.toDigraph.Adj x y) (hy_ne_u0 : y ≠ u₀)
    {t : Fin k} (vx_y : vertexLayer K ρ u₀ W x)
    (hvx_mem : (⟨x, vx_y⟩ : expandedVertex K ρ u₀ W) ∈ V t)
    (g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ y}, vertexLayer K ρ u₀ W p.1)
    (hgx : g ⟨x, (mem_inNeighbors_iff K ρ y x).mpr hadj_xy⟩ = vx_y)
    (hU_eq : (G.induce {w : W | (⟨y, makeCopyVertex K ρ u₀ W hreach hy_ne_u0 g w⟩ :
      expandedVertex K ρ u₀ W) ∈ V t}).cliqueNum = G.cliqueNum) :
    G.cliqueNum + 1 ≤ ((expandedGraph K ρ u₀ G hreach).induce (V t)).cliqueNum := by
  classical
  have := Fintype.ofFinite W
  have := Fintype.ofFinite (expandedVertex K ρ u₀ W)
  have hx_in : x ∈ inNeighbors K ρ y := (mem_inNeighbors_iff K ρ y x).mpr hadj_xy
  let U : Set W := {w : W | (⟨y, makeCopyVertex K ρ u₀ W hreach hy_ne_u0 g w⟩ :
    expandedVertex K ρ u₀ W) ∈ V t}
  obtain ⟨S, hS⟩ := (G.induce U).exists_isNClique_cliqueNum
  have hS_card : S.card = G.cliqueNum := by rw [hS.card_eq, hU_eq]
  let mkVt : U → V t := fun w ↦
    ⟨⟨y, makeCopyVertex K ρ u₀ W hreach hy_ne_u0 g w.1⟩, w.2⟩
  have hmkVt_inj : Function.Injective mkVt := by
    intro w₁ w₂ heq
    have h2 := eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val heq)).2
    have h3 := congrArg (layerCoordOf K ρ u₀ W hreach hy_ne_u0) h2
    rw [layerCoordOf_makeCopyVertex, layerCoordOf_makeCopyVertex] at h3
    exact Subtype.ext h3
  let vxt : V t := ⟨⟨x, vx_y⟩, hvx_mem⟩
  have hvxt_not : vxt ∉ S.image mkVt := by
    intro hmem
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
    have hxy_eq : y = x := congrArg (fun z : V t ↦ z.1.1) hw
    exact ρ.isAcyclic.ne_of_transGen (Relation.TransGen.single hadj_xy) hxy_eq.symm
  let Ω : Finset (V t) := insert vxt (S.image mkVt)
  have hΩ_clique : ((expandedGraph K ρ u₀ G hreach).induce (V t)).IsClique (Ω : Set (V t)) := by
    intro u₁ hu₁ u₂ hu₂ hne12
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image,
      Ω] at hu₁ hu₂
    rcases hu₁ with rfl | ⟨w₁, hw₁, rfl⟩
    · rcases hu₂ with rfl | ⟨w₂, hw₂, rfl⟩
      · exact (hne12 rfl).elim
      · refine Or.inr (Or.inl ⟨hy_ne_u0, hx_in, ?_⟩)
        change layerCopyOf K ρ u₀ W hreach hy_ne_u0
          (makeCopyVertex K ρ u₀ W hreach hy_ne_u0 g w₂.1) ⟨x, hx_in⟩ = vx_y
        rw [layerCopyOf_makeCopyVertex, hgx]
    · rcases hu₂ with rfl | ⟨w₂, hw₂, rfl⟩
      · refine Or.inr (Or.inr ⟨hy_ne_u0, hx_in, ?_⟩)
        change layerCopyOf K ρ u₀ W hreach hy_ne_u0
          (makeCopyVertex K ρ u₀ W hreach hy_ne_u0 g w₁.1) ⟨x, hx_in⟩ = vx_y
        rw [layerCopyOf_makeCopyVertex, hgx]
      · refine Or.inl ⟨y, hy_ne_u0, makeCopyVertex K ρ u₀ W hreach hy_ne_u0 g w₁.1,
          makeCopyVertex K ρ u₀ W hreach hy_ne_u0 g w₂.1, rfl, rfl, ?_, ?_⟩
        · simp [layerCopyOf_makeCopyVertex]
        · simp only [layerCoordOf_makeCopyVertex]
          exact hS.isClique hw₁ hw₂ (fun heq ↦ hne12 (by subst heq; rfl))
  have hΩ_card : Ω.card = G.cliqueNum + 1 := by
    rw [Finset.card_insert_of_notMem hvxt_not, Finset.card_image_of_injective _ hmkVt_inj, hS_card]
  simpa [hΩ_card] using hΩ_clique.card_le_cliqueNum

/-- For `1 ≤ k`, `[Finite W]`, `[Nonempty W]`, a reachable acyclic orientation `ρ` from `u₀`
(`hreach`), `¬ K.Colorable k`, and a base graph `G` satisfying the `k`-partition clique-number
property (`hG_part`), every `k`-partition `V` of `expandedVertex K ρ u₀ W` has a part `V t`
containing a clique of size `G.cliqueNum + 1` in `expandedGraph K ρ u₀ G hreach`. -/
theorem expandedGraph_partition_property {n k : ℕ} (hk : 1 ≤ k) (K : SimpleGraph (Fin n))
    (ρ : K.AcyclicOrientation) (u₀ : Fin n) {W : Type} [Finite W] [Nonempty W]
    (G : SimpleGraph W)
    (hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u)
    (hK_notcol : ¬ K.Colorable k)
    (hG_part : ∀ U : Fin k → Set W, (⋃ t, U t) = Set.univ → Pairwise (Disjoint on U) →
      ∃ t : Fin k, (G.induce (U t)).cliqueNum = G.cliqueNum)
    (V : Fin k → Set (expandedVertex K ρ u₀ W))
    (hcover : (⋃ t, V t) = Set.univ) (hdisj : Pairwise (Disjoint on V)) :
    ∃ t : Fin k, G.cliqueNum + 1 ≤ ((expandedGraph K ρ u₀ G hreach).induce (V t)).cliqueNum := by
  classical
  have := Fintype.ofFinite W
  have := Fintype.ofFinite (expandedVertex K ρ u₀ W)
  have : NeZero k := ⟨by omega⟩
  have hG_pos : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  let sliceU : ∀ (i : Fin n) (_ : i ≠ u₀)
      (_ : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1),
      Fin k → Set W :=
    fun i hi g t ↦ {w : W | (⟨i, makeCopyVertex K ρ u₀ W hreach hi g w⟩ :
      expandedVertex K ρ u₀ W) ∈ V t}
  have hsliceU_cov : ∀ i hi g, (⋃ t, sliceU i hi g t) = Set.univ := by
    intro i hi g
    ext w
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, sliceU]
    simpa [Set.mem_iUnion] using (hcover ▸ Set.mem_univ _ :
      (⟨i, makeCopyVertex K ρ u₀ W hreach hi g w⟩ : expandedVertex K ρ u₀ W) ∈ ⋃ t, V t)
  have hsliceU_disj : ∀ i hi g, Pairwise (Disjoint on sliceU i hi g) := fun i hi g t₁ t₂ ht ↦
    Set.disjoint_left.mpr fun w hw1 hw2 ↦ Set.disjoint_left.mp (hdisj ht) hw1 hw2
  let copyColor : ∀ (i : Fin n) (_ : i ≠ u₀)
      (_ : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1), Fin k :=
    fun i hi g ↦
      Classical.choose (hG_part (sliceU i hi g) (hsliceU_cov i hi g) (hsliceU_disj i hi g))
  have hcopyColor_spec : ∀ (i : Fin n) (hi : i ≠ u₀)
      (g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1),
      (G.induce (sliceU i hi g (copyColor i hi g))).cliqueNum = G.cliqueNum :=
    fun i hi g ↦ Classical.choose_spec
      (hG_part (sliceU i hi g) (hsliceU_cov i hi g) (hsliceU_disj i hi g))
  have hcopyWitness_ex : ∀ (i : Fin n) (hi : i ≠ u₀)
      (g : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1),
      ∃ w : W, (⟨i, makeCopyVertex K ρ u₀ W hreach hi g w⟩ :
        expandedVertex K ρ u₀ W) ∈ V (copyColor i hi g) := by
    intro i hi g
    let U := sliceU i hi g (copyColor i hi g)
    have hne_zero : (G.induce U).cliqueNum ≠ 0 := by
      rw [hcopyColor_spec i hi g]
      exact Nat.ne_of_gt hG_pos
    by_contra hE
    push Not at hE
    have : IsEmpty U := ⟨fun x ↦ hE x.1 x.2⟩
    exact hne_zero (SimpleGraph.cliqueNum_of_isEmpty _)
  let copyWitness : ∀ (i : Fin n) (_ : i ≠ u₀)
      (_ : Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1), W :=
    fun i hi g ↦ Classical.choose (hcopyWitness_ex i hi g)
  have hroot_mem : ∃ t₀ : Fin k, expandedRoot K ρ u₀ W ∈ V t₀ := by
    simpa [Set.mem_iUnion] using (hcover ▸ Set.mem_univ _ : expandedRoot K ρ u₀ W ∈ ⋃ t, V t)
  let t₀ : Fin k := Classical.choose hroot_mem
  let chosenVertex : ∀ i : Fin n, vertexLayer K ρ u₀ W i :=
    fun i ↦ chosenVertexAt K ρ u₀ W hreach copyWitness (longestPathLen K ρ u₀ i) i rfl
  let chosenCopy : ∀ (i : Fin n) (_ : i ≠ u₀),
      Π p : {i' : Fin n // i' ∈ inNeighbors K ρ i}, vertexLayer K ρ u₀ W p.1 :=
    fun _ _ p ↦ chosenVertex p.1
  let chosenColor : Fin n → Fin k := fun i ↦
    if hroot : i = u₀ then t₀ else copyColor i hroot (chosenCopy i hroot)
  have hchosen_mem : ∀ i : Fin n,
      (⟨i, chosenVertex i⟩ : expandedVertex K ρ u₀ W) ∈ V (chosenColor i) := by
    intro i
    by_cases hroot : i = u₀
    · have hchosen_root : (⟨u₀, chosenVertex u₀⟩ : expandedVertex K ρ u₀ W) =
          expandedRoot K ρ u₀ W :=
        Sigma.ext rfl (heq_of_eq (chosenVertexAt_root K ρ u₀ W hreach copyWitness
          (longestPathLen K ρ u₀ u₀) rfl))
      rw [hroot, hchosen_root, show chosenColor u₀ = t₀ from dite_eq_left rfl]
      exact Classical.choose_spec hroot_mem
    · rw [show chosenVertex i = makeCopyVertex K ρ u₀ W hreach hroot (chosenCopy i hroot)
          (copyWitness i hroot (chosenCopy i hroot)) from
        chosenVertexAt_ne_root K ρ u₀ W hreach copyWitness (longestPathLen K ρ u₀ i) hroot rfl,
        show chosenColor i = copyColor i hroot (chosenCopy i hroot) from dite_eq_right hroot]
      exact Classical.choose_spec (hcopyWitness_ex i hroot (chosenCopy i hroot))
  obtain ⟨a, b, hab, hcol_eq⟩ :
      ∃ i i' : Fin n, K.Adj i i' ∧ chosenColor i = chosenColor i' := by
    by_contra hcol
    push Not at hcol
    exact hK_notcol ⟨SimpleGraph.Coloring.mk chosenColor (fun {_ _} ↦ hcol _ _)⟩
  have hwin : ∀ x y : Fin n, ρ.toDigraph.Adj x y → chosenColor x = chosenColor y →
      G.cliqueNum + 1 ≤ ((expandedGraph K ρ u₀ G hreach).induce (V (chosenColor y))).cliqueNum := by
    intro x y hadj_xy hcol_xy
    have hy_ne_u0 : y ≠ u₀ := fun hy0 ↦
      Finset.notMem_empty _ ((inNeighbors_root_eq_empty K ρ u₀ hreach) ▸
        (hy0 ▸ (mem_inNeighbors_iff K ρ y x).mpr hadj_xy))
    have hU_eq : (G.induce {w : W | (⟨y, makeCopyVertex K ρ u₀ W hreach hy_ne_u0
        (chosenCopy y hy_ne_u0) w⟩ : expandedVertex K ρ u₀ W) ∈ V (chosenColor y)}).cliqueNum =
        G.cliqueNum := by
      have ht_eq : chosenColor y = copyColor y hy_ne_u0 (chosenCopy y hy_ne_u0) :=
        dite_eq_right hy_ne_u0
      rw [ht_eq]
      exact hcopyColor_spec y hy_ne_u0 (chosenCopy y hy_ne_u0)
    exact expandedGraph_induce_clique_lift K ρ u₀ G hreach V hadj_xy hy_ne_u0 (chosenVertex x)
      (hcol_xy ▸ hchosen_mem x) (chosenCopy y hy_ne_u0) rfl hU_eq
  rcases (ρ.adj_iff_or_rev).mp hab with hadj | hadj
  · exact ⟨chosenColor b, hwin a b hadj hcol_eq⟩
  · exact ⟨chosenColor a, hwin b a hadj hcol_eq.symm⟩

end Properties

section MainTheorems

/-- For every `m ≥ 1` and `k ≥ 2`, there exists a finite simple graph `G` with `G.cliqueNum = m`
such that for any `k`-partition `U : Fin k → Set V` of its vertex set, some part `U t` has
`(G.induce (U t)).cliqueNum = G.cliqueNum`. -/
theorem exists_graph_cliqueNum_eq_partition (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.cliqueNum = m ∧
      ∀ U : Fin k → Set V, (⋃ t, U t) = Set.univ → Pairwise (Disjoint on U) →
        ∃ t : Fin k, (G.induce (U t)).cliqueNum = G.cliqueNum := by
  classical
  have hk_ge1 : 1 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  induction m with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      refine ⟨Unit, inferInstance, ⊥, SimpleGraph.cliqueNum_bot _, ?_⟩
      intro U hU_cov _
      have hmem : () ∈ ⋃ t, U t := hU_cov ▸ Set.mem_univ ()
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨t, ht⟩ := hmem
      have : Nonempty (U t) := ⟨⟨(), ht⟩⟩
      have heq1 : ((⊥ : SimpleGraph Unit).induce (U t)).cliqueNum = 1 := by
        have hbot : (⊥ : SimpleGraph Unit).induce (U t) = ⊥ := by
          ext ⟨x, _⟩ ⟨y, _⟩; simp
        rw [hbot]
        exact SimpleGraph.cliqueNum_bot _
      exact ⟨t, by rw [heq1, SimpleGraph.cliqueNum_bot Unit]⟩
    | succ m'' =>
      obtain ⟨W, hW_fin, G, hG_cliq, hG_part⟩ := ih (by omega)
      have hW_ne : Nonempty W := by
        by_contra hE
        rw [not_nonempty_iff] at hE
        have h0 : G.cliqueNum = 0 := SimpleGraph.cliqueNum_of_isEmpty G
        omega
      obtain ⟨n, K, hn_pos, hK_conn, hK_cf, hK_notcol⟩ :=
        exists_connected_cliqueFree_three_not_colorable k
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
      let u₀ : Fin n := ⟨0, hn_pos⟩
      obtain ⟨ρ, hρ⟩ := exists_acyclicOrientation_reachable K hK_conn u₀
      have hreach : ∀ u : Fin n, Relation.ReflTransGen ρ.toDigraph.Adj u₀ u := by
        intro u
        by_cases hu : u = u₀
        · subst hu; exact Relation.ReflTransGen.refl
        · exact (hρ u hu).to_reflTransGen
      have hD1 : ∃ i : Fin n, u₀ ∈ inNeighbors K ρ i := by
        have hn_gt1 : 1 < n := by
          by_contra hle
          have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
          have hk1 : K.Colorable 1 := by
            rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
            exact SimpleGraph.chromaticNumber_le_one_of_subsingleton K
          exact hK_notcol (hk1.mono (by omega))
        let u₁ : Fin n := ⟨1, hn_gt1⟩
        have hu₁_ne : u₁ ≠ u₀ := fun h ↦ by simp [u₀, u₁] at h
        obtain ⟨j, hj_adj, _⟩ := Relation.TransGen.head'_iff.mp (hρ u₁ hu₁_ne)
        exact ⟨j, (mem_inNeighbors_iff K ρ j u₀).mpr hj_adj⟩
      refine ⟨expandedVertex K ρ u₀ W, instFiniteExpandedVertex K ρ u₀ W,
        expandedGraph K ρ u₀ G hreach, ?_, ?_⟩
      · have hcliq := expandedGraph_cliqueNum_eq K ρ u₀ G hreach hK_cf hD1
        omega
      · intro U hU_cov hU_disj
        obtain ⟨t, ht⟩ := expandedGraph_partition_property hk_ge1 K ρ u₀ G hreach hK_notcol
          hG_part U hU_cov hU_disj
        have hcliq_eq : (expandedGraph K ρ u₀ G hreach).cliqueNum = G.cliqueNum + 1 :=
          expandedGraph_cliqueNum_eq K ρ u₀ G hreach hK_cf hD1
        have hle : ((expandedGraph K ρ u₀ G hreach).induce (U t)).cliqueNum ≤
            (expandedGraph K ρ u₀ G hreach).cliqueNum :=
          SimpleGraph.cliqueNum_induce_le _
        exact ⟨t, le_antisymm hle (by omega)⟩

/-- Supremum formulation of the `k`-partition clique-number theorem: for every `m ≥ 1` and
`k ≥ 2`, there exists a finite simple graph `G` with `G.cliqueNum = m` such that
`Finset.univ.sup (fun t : Fin k ↦ (G.induce (U t)).cliqueNum) = G.cliqueNum` for every
`k`-partition `U` of `V`. -/
theorem exists_graph_cliqueNum_eq_partition_sup (m k : ℕ) (hm : 1 ≤ m) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.cliqueNum = m ∧
      ∀ U : Fin k → Set V, (⋃ t, U t) = Set.univ → Pairwise (Disjoint on U) →
        Finset.univ.sup (fun t : Fin k ↦ (G.induce (U t)).cliqueNum) = G.cliqueNum := by
  obtain ⟨V, hfin, G, hm_eq, hpart⟩ := exists_graph_cliqueNum_eq_partition m k hm hk
  refine ⟨V, hfin, G, hm_eq, fun U hcov hdisj ↦ ?_⟩
  apply le_antisymm
  · refine Finset.sup_le fun t _ ↦ ?_
    exact SimpleGraph.cliqueNum_induce_le _
  · obtain ⟨t, ht⟩ := hpart U hcov hdisj
    rw [← ht]
    exact Finset.le_sup (f := fun s : Fin k ↦ (G.induce (U s)).cliqueNum) (Finset.mem_univ t)

/-- For every `m ≥ 1`, there exists a finite simple graph `G` with `G.cliqueNum = m` such that
for any partition of `V` into two nonempty subsets `V₁` and `V₂`,
`(G.induce V₁).cliqueNum + (G.induce V₂).cliqueNum > G.cliqueNum`. -/
theorem exists_graph_cliqueNum_eq_bipartition_sum_gt (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.cliqueNum = m ∧
      ∀ V₁ V₂ : Set V, V₁ ∪ V₂ = Set.univ → Disjoint V₁ V₂ → V₁.Nonempty → V₂.Nonempty →
        (G.induce V₁).cliqueNum + (G.induce V₂).cliqueNum > G.cliqueNum := by
  classical
  cases m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero =>
      refine ⟨Fin 2, inferInstance, ⊥, SimpleGraph.cliqueNum_bot _, ?_⟩
      intro V₁ V₂ _ _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
      have : Nonempty V₁ := ⟨⟨v₁, hv₁⟩⟩
      have : Nonempty V₂ := ⟨⟨v₂, hv₂⟩⟩
      have h1 : ((⊥ : SimpleGraph (Fin 2)).induce V₁).cliqueNum = 1 := by
        have hbot : (⊥ : SimpleGraph (Fin 2)).induce V₁ = ⊥ := by
          ext ⟨x, _⟩ ⟨y, _⟩; simp
        rw [hbot]; exact SimpleGraph.cliqueNum_bot _
      have h2 : ((⊥ : SimpleGraph (Fin 2)).induce V₂).cliqueNum = 1 := by
        have hbot : (⊥ : SimpleGraph (Fin 2)).induce V₂ = ⊥ := by
          ext ⟨x, _⟩ ⟨y, _⟩; simp
        rw [hbot]; exact SimpleGraph.cliqueNum_bot _
      rw [h1, h2, SimpleGraph.cliqueNum_bot _]
      omega
    | succ m'' =>
      obtain ⟨V, hfin, G, hm_eq, hpart⟩ :=
        exists_graph_cliqueNum_eq_partition (m'' + 2) 2 (by omega) le_rfl
      refine ⟨V, hfin, G, hm_eq, fun V₁ V₂ hcov hdisj hne₁ hne₂ ↦ ?_⟩
      let U : Fin 2 → Set V := ![V₁, V₂]
      have hU_cov : (⋃ t, U t) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Fin.exists_fin_two, U, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hx := Set.ext_iff.mp hcov x
        simpa [Set.mem_union] using hx
      have hU_disj : Pairwise (Disjoint on U) := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hdisj
        · exact hdisj.symm
        · exact (hij rfl).elim
      obtain ⟨t, ht⟩ := hpart U hU_cov hU_disj
      have : Nonempty V₁ := hne₁.to_subtype
      have : Nonempty V₂ := hne₂.to_subtype
      have hc1 : 1 ≤ (G.induce V₁).cliqueNum :=
        Nat.pos_of_ne_zero (SimpleGraph.cliqueNum_ne_zero_of_finite _)
      have hc2 : 1 ≤ (G.induce V₂).cliqueNum :=
        Nat.pos_of_ne_zero (SimpleGraph.cliqueNum_ne_zero_of_finite _)
      fin_cases t
      · have h_eq : (G.induce V₁).cliqueNum = G.cliqueNum := ht
        omega
      · have h_eq : (G.induce V₂).cliqueNum = G.cliqueNum := ht
        omega

end MainTheorems

end Papers.arxiv_0804_0901
