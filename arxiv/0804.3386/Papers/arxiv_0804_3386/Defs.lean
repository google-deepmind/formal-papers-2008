module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. V. Petrov, A. M. Vershik, "Uncountable
   Graphs and Invariant Measures on the Set of Universal Countable Graphs", arXiv:0804.3386v3,
   https://arxiv.org/abs/0804.3386. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.DeterministicGraphon
public import PaperLib.Combinatorics.DenseGraphLimits.PureGraphon
public import PaperLib.Combinatorics.SimpleGraph.CliqueFreeExtension
public import PaperLib.Combinatorics.SimpleGraph.DoubleCover
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Finite
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Infinite
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.Probability.Independence.InfinitePi

/-!
# Definitions for Borel, Measurable, Topological, and Generalized Continuous Graphs

Foundational definitions and canonical carrier bridges for F. V. Petrov and A. M. Vershik,
*Uncountable Graphs and Invariant Measures on the Set of Universal Countable Graphs*,
`arXiv:0804.3386v3` (manuscript dated `30.06.09`).

## Main declarations

- **Borel graphs**: `BorelGraph`, neighborhoods `BorelGraph.nbrs` / `BorelGraph.nonNbrs`,
  underlying simple graph `BorelGraph.toSimpleGraph`, purity `BorelGraph.IsPure`, countable
  subgraphs `BorelGraph.inducedGraph`, and group/shift invariance
  (`BorelGraph.IsLeftGroupInvariant`, `IsShiftInvariantRel`).
- **Measurable graphs and vertex randomization**: `MeasurableGraph`, Lebesgue-space isomorphism
  `MeasurableGraph.exists_mod0MeasureIso_unitInterval`, underlying graphon
  `MeasurableGraph.toGraphon`, vertex sampling map `vertexMap` and law
  `MeasurableGraph.vertexMeasure`, purity `MeasurableGraph.IsPure`, measurable universality
  (`MeasurableGraph.IsUniversal`, `MeasurableGraph.IsCliqueFreeUniversal`), and mod-0 isomorphism
  `MeasurableGraph.IsIso`.
- **Topological graphs**: `TopologicalGraph`, conversion to `BorelGraph` and `MeasurableGraph`
  (requiring atomless nondegenerate Borel probability measures), window sets
  `TopologicalGraph.commonWindow`, and topological universality
  (`TopologicalGraph.IsTopologicallyUniversal`,
  `TopologicalGraph.IsTopologicallyCliqueFreeUniversal`).
- **Generalized measurable graphs and double randomization**: `doubleRandomizationGraph`,
  `doubleRandomizationSource`, `doubleRandomization` (`M(X, m, ω)`), equality
  `doubleRandomization_eq_infiniteSampleLaw`, and `IsUniversalGeneralizedGraph`.

## Source correspondence

- `main.tex:345-359` (Definition 1, pure Borel graphs): `BorelGraph`, `BorelGraph.nbrs`,
  `BorelGraph.nonNbrs`, `BorelGraph.IsPure`, `BorelGraph.isPure_iff_isTwinFree`
- `main.tex:361-388` (Definitions 2–3, measurable and universal measurable graphs):
  `MeasurableGraph`, `MeasurableGraph.IsPure`, `MeasurableGraph.IsUniversal`,
  `MeasurableGraph.IsCliqueFreeUniversal`
- `main.tex:421-435` (randomization map `F` and measure `μ_{X,m,E}`): `vertexMap`,
  `MeasurableGraph.vertexMeasure`, `MeasurableGraph.vertexMeasure_eq_map_infinitePi`
- `main.tex:463-494` (topological graphs and Definition 4): `TopologicalGraph`,
  `TopologicalGraph.commonWindow`, `TopologicalGraph.IsTopologicallyUniversal`,
  `TopologicalGraph.IsTopologicallyCliqueFreeUniversal`
- `main.tex:549-559` (Remark 1, group invariance): `BorelGraph.IsLeftGroupInvariant`,
  `TopologicalGraph.IsLeftGroupInvariant`
- `main.tex:882-915, 963-969` (Definitions 5–6 and double randomization `M(X,m,ω)`):
  `Graphon` (reused from `TauCeti.DenseGraphLimits`), `doubleRandomization`,
  `doubleRandomization_eq_infiniteSampleLaw`, `IsUniversalGeneralizedGraph`

## Formalization notes

None in this module; see `ContinuousGraphs.lean` and `README.md` (`## Formalization Notes`) for the
atomlessness requirement in Theorem 4 and Corollary 1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_0804_3386

open TauCeti.DenseGraphLimits

/-! ### 1. Borel Graphs -/

section BorelGraphs

/-- A **Borel graph** `(X, E)` on a standard Borel space `X`: a Borel-measurable, symmetric,
irreflexive subset `E ⊆ X × X` (Definition 1). -/
@[ext]
structure BorelGraph (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] where
  /-- The edge relation `E ⊆ X × X`. -/
  edgeSet : Set (X × X)
  /-- `E` is Borel measurable in `X × X`. -/
  measurable_edgeSet : MeasurableSet edgeSet
  /-- Symmetry of `E`. -/
  symm : ∀ ⦃x y : X⦄, (x, y) ∈ edgeSet → (y, x) ∈ edgeSet
  /-- `E` is disjoint from the diagonal. -/
  loopless : ∀ x : X, (x, x) ∉ edgeSet

namespace BorelGraph

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- The open neighborhood `E_x = {y ∈ X | (x, y) ∈ E}` in a Borel graph. -/
def nbrs (B : BorelGraph X) (x : X) : Set X :=
  {y : X | (x, y) ∈ B.edgeSet}

/-- Definitional formula for `BorelGraph.nbrs`. -/
theorem nbrs_def (B : BorelGraph X) (x : X) :
    B.nbrs x = {y : X | (x, y) ∈ B.edgeSet} := by rfl

/-- Membership in `BorelGraph.nbrs`. -/
@[simp]
theorem mem_nbrs (B : BorelGraph X) (x y : X) :
    y ∈ B.nbrs x ↔ (x, y) ∈ B.edgeSet := Iff.rfl

/-- Every neighborhood `E_x` in a Borel graph is Borel measurable. -/
theorem measurableSet_nbrs (B : BorelGraph X) (x : X) :
    MeasurableSet (B.nbrs x) :=
  B.measurable_edgeSet.preimage (measurable_const.prodMk measurable_id)

/-- The non-neighborhood `E'_x = X \ E_x` in a Borel graph. -/
def nonNbrs (B : BorelGraph X) (x : X) : Set X :=
  (B.nbrs x)ᶜ

/-- Definitional formula for `BorelGraph.nonNbrs`. -/
theorem nonNbrs_def (B : BorelGraph X) (x : X) :
    B.nonNbrs x = (B.nbrs x)ᶜ := by rfl

/-- Complement description of `BorelGraph.nonNbrs`. -/
theorem nonNbrs_eq_compl (B : BorelGraph X) (x : X) :
    B.nonNbrs x = (B.nbrs x)ᶜ := by rfl

/-- Membership in `BorelGraph.nonNbrs`. -/
@[simp]
theorem mem_nonNbrs (B : BorelGraph X) (x y : X) :
    y ∈ B.nonNbrs x ↔ (x, y) ∉ B.edgeSet := Iff.rfl

/-- Every non-neighborhood `E'_x` in a Borel graph is Borel measurable. -/
theorem measurableSet_nonNbrs (B : BorelGraph X) (x : X) :
    MeasurableSet (B.nonNbrs x) :=
  (B.measurableSet_nbrs x).compl

/-- The `SimpleGraph X` determined by a Borel graph `B`. -/
def toSimpleGraph (B : BorelGraph X) : SimpleGraph X :=
  SimpleGraph.fromRel fun x y ↦ (x, y) ∈ B.edgeSet

/-- Definitional formula for `BorelGraph.toSimpleGraph`. -/
theorem toSimpleGraph_def (B : BorelGraph X) :
    B.toSimpleGraph = SimpleGraph.fromRel fun x y ↦ (x, y) ∈ B.edgeSet := by rfl

/-- Adjacency in `B.toSimpleGraph` coincides with membership in `B.edgeSet`. -/
@[simp]
theorem toSimpleGraph_adj (B : BorelGraph X) (x y : X) :
    B.toSimpleGraph.Adj x y ↔ (x, y) ∈ B.edgeSet := by
  rw [toSimpleGraph_def, SimpleGraph.fromRel_adj]
  refine ⟨?_, fun h ↦ ⟨fun heq ↦ B.loopless x (heq ▸ h), Or.inl h⟩⟩
  rintro ⟨-, h | h⟩
  · exact h
  · exact B.symm h

/-- The `SimpleGraph.neighborSet` of `B.toSimpleGraph` equals `B.nbrs`. -/
@[simp]
theorem toSimpleGraph_neighborSet (B : BorelGraph X) (x : X) :
    B.toSimpleGraph.neighborSet x = B.nbrs x := by
  ext y
  simp

/-- A Borel graph is **pure** if distinct vertices have distinct neighborhood sets (`E_x ≠ E_y`). -/
def IsPure (B : BorelGraph X) : Prop :=
  ∀ ⦃x y : X⦄, B.nbrs x = B.nbrs y → x = y

/-- Definitional formula for `BorelGraph.IsPure`. -/
theorem isPure_def (B : BorelGraph X) :
    B.IsPure = ∀ ⦃x y : X⦄, B.nbrs x = B.nbrs y → x = y := by rfl

/-- Logical characterization of `BorelGraph.IsPure`. -/
@[simp]
theorem isPure_iff (B : BorelGraph X) :
    B.IsPure ↔ ∀ ⦃x y : X⦄, B.nbrs x = B.nbrs y → x = y := Iff.rfl

/-- Purity of a Borel graph is equivalent to `SimpleGraph.IsTwinFree` on `B.toSimpleGraph`. -/
theorem isPure_iff_isTwinFree (B : BorelGraph X) :
    B.IsPure ↔ B.toSimpleGraph.IsTwinFree := by
  simp only [isPure_iff, SimpleGraph.isTwinFree_iff, toSimpleGraph_neighborSet]

/-- The countable simple graph on `ℕ` induced by a sequence `x : ℕ → X` in a Borel graph. -/
def inducedGraph (B : BorelGraph X) (x : ℕ → X) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ B.edgeSet

/-- Definitional formula for `BorelGraph.inducedGraph`. -/
theorem inducedGraph_def (B : BorelGraph X) (x : ℕ → X) :
    B.inducedGraph x = SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ B.edgeSet := by rfl

/-- Adjacency in `B.inducedGraph x`. -/
@[simp]
theorem inducedGraph_adj (B : BorelGraph X) (x : ℕ → X) (i j : ℕ) :
    (B.inducedGraph x).Adj i j ↔ i ≠ j ∧ (x i, x j) ∈ B.edgeSet := by
  rw [inducedGraph_def, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id (fun h' ↦ B.symm h'), Or.inl⟩

/-- `B.inducedGraph x` equals `B.toSimpleGraph.comap x`. -/
theorem inducedGraph_eq_comap (B : BorelGraph X) (x : ℕ → X) :
    B.inducedGraph x = B.toSimpleGraph.comap x := by
  ext i j
  simp only [inducedGraph_adj, SimpleGraph.comap_adj, toSimpleGraph_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hij ↦ B.loopless (x i) (hij ▸ h), h⟩⟩

/-- `BorelGraph.inducedGraph` is measurable from `ℕ → X` to `SimpleGraph ℕ`. -/
theorem measurable_inducedGraph (B : BorelGraph X) :
    Measurable B.inducedGraph := by
  have heq : B.inducedGraph = fun x ↦ SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ B.edgeSet :=
    funext B.inducedGraph_def
  rw [heq]
  exact SimpleGraph.measurable_fromRel_mem B.edgeSet B.measurable_edgeSet

/-- Left `G`-invariance of a Borel graph with respect to a group action on `X` (Remark 1). -/
def IsLeftGroupInvariant {G : Type*} [SMul G X] (B : BorelGraph X) : Prop :=
  ∀ (g : G) (x y : X), (g • x, g • y) ∈ B.edgeSet ↔ (x, y) ∈ B.edgeSet

/-- Definitional formula for `BorelGraph.IsLeftGroupInvariant`. -/
theorem isLeftGroupInvariant_def {G : Type*} [SMul G X] (B : BorelGraph X) :
    B.IsLeftGroupInvariant (G := G) =
      ∀ (g : G) (x y : X), (g • x, g • y) ∈ B.edgeSet ↔ (x, y) ∈ B.edgeSet := by rfl

/-- Logical characterization of `BorelGraph.IsLeftGroupInvariant`. -/
@[simp]
theorem isLeftGroupInvariant_iff {G : Type*} [SMul G X] (B : BorelGraph X) :
    B.IsLeftGroupInvariant (G := G) ↔
      ∀ (g : G) (x y : X), (g • x, g • y) ∈ B.edgeSet ↔ (x, y) ∈ B.edgeSet := Iff.rfl

end BorelGraph

/-- Shift invariance of a subset `E ⊆ ℝ × ℝ` in the form `E = {(x, y) | |x - y| ∈ Z}` for some
`Z ⊆ ℝ`. -/
def IsShiftInvariantRel (E : Set (ℝ × ℝ)) : Prop :=
  ∃ Z : Set ℝ, E = {p : ℝ × ℝ | |p.1 - p.2| ∈ Z}

/-- Definitional formula for `IsShiftInvariantRel`. -/
theorem isShiftInvariantRel_def (E : Set (ℝ × ℝ)) :
    IsShiftInvariantRel E = ∃ Z : Set ℝ, E = {p : ℝ × ℝ | |p.1 - p.2| ∈ Z} := by rfl

/-- Logical characterization of `IsShiftInvariantRel`. -/
@[simp]
theorem isShiftInvariantRel_iff (E : Set (ℝ × ℝ)) :
    IsShiftInvariantRel E ↔ ∃ Z : Set ℝ, E = {p : ℝ × ℝ | |p.1 - p.2| ∈ Z} := Iff.rfl

/-- Any shift-invariant relation `E = {(x, y) | |x - y| ∈ Z}` is invariant under additive
translations `(x + a, y + a)`. -/
theorem isShiftInvariantRel_vadd {E : Set (ℝ × ℝ)} (hE : IsShiftInvariantRel E)
    (a x y : ℝ) : (x + a, y + a) ∈ E ↔ (x, y) ∈ E := by
  rw [isShiftInvariantRel_iff] at hE
  obtain ⟨Z, rfl⟩ := hE
  simp [add_sub_add_right_eq_sub]

end BorelGraphs

/-! ### 2. Measurable Graphs and Vertex Randomization -/

section MeasurableGraphs

/-- Vertex-randomization map `F : (ℕ → X) → SimpleGraph ℕ` sending a sequence `(x_i)` to the
countable graph with edges `i ~ j ↔ i ≠ j ∧ (x_i, x_j) ∈ E` (Section 2.2, Theorem 3). -/
def vertexMap {X : Type*} (E : Set (X × X)) (x : ℕ → X) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ E

/-- Definitional formula for `vertexMap`. -/
theorem vertexMap_def {X : Type*} (E : Set (X × X)) (x : ℕ → X) :
    vertexMap E x = SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ E := by rfl

/-- Adjacency in `vertexMap E x` for a symmetric relation `E`. -/
@[simp]
theorem vertexMap_adj {X : Type*} {E : Set (X × X)}
    (hEs : ∀ ⦃a b : X⦄, (a, b) ∈ E → (b, a) ∈ E) (x : ℕ → X) (i j : ℕ) :
    (vertexMap E x).Adj i j ↔ i ≠ j ∧ (x i, x j) ∈ E := by
  rw [vertexMap_def, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id (fun h' ↦ hEs h'), Or.inl⟩

/-- Adjacency matrix entry of `vertexMap E x` when `E` is symmetric and `i ≠ j`. -/
theorem vertexMap_adjArray_eq {X : Type*} {E : Set (X × X)}
    (hEs : ∀ ⦃a b : X⦄, (a, b) ∈ E → (b, a) ∈ E) (x : ℕ → X) {i j : ℕ} (hij : i ≠ j) :
    ((vertexMap E x).adjArray (i, j) = true) ↔ (x i, x j) ∈ E := by
  classical
  rw [SimpleGraph.adjArray_apply, decide_eq_true_iff, vertexMap_adj hEs]
  simp [hij]

/-- Measurability of `vertexMap E` when `E` is measurable. -/
theorem measurable_vertexMap {X : Type*} [MeasurableSpace X] {E : Set (X × X)}
    (hEm : MeasurableSet E) : Measurable (vertexMap E) := by
  have heq : vertexMap E = fun x ↦ SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ E :=
    funext (vertexMap_def E)
  rw [heq]
  exact SimpleGraph.measurable_fromRel_mem E hEm

/-- Any Borel graph `(X, E)` lifts to `BorelGraph.inducedGraph` matching `vertexMap`. -/
theorem BorelGraph.inducedGraph_eq_vertexMap {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (B : BorelGraph X) (x : ℕ → X) :
    B.inducedGraph x = vertexMap B.edgeSet x := by
  rw [BorelGraph.inducedGraph_def, vertexMap_def]

/-- A **measurable graph** `(X, m, E)` (Definition 2): a standard Borel space `X` with an atomless
probability measure `m` (so `(X, m)` is a standard Lebesgue space with continuous normalized
measure) and a symmetric measurable edge set `E ⊆ X × X` of positive `(m × m)`-measure. -/
@[ext]
structure MeasurableGraph (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m] where
  /-- The symmetric measurable edge set `E ⊆ X × X`. -/
  edgeSet : Set (X × X)
  /-- `E` is measurable in `X × X`. -/
  measurable_edgeSet : MeasurableSet edgeSet
  /-- Symmetry of `E`. -/
  symm : ∀ ⦃x y : X⦄, (x, y) ∈ edgeSet → (y, x) ∈ edgeSet
  /-- `E` has positive `(m × m)`-measure. -/
  pos_measure : 0 < (m.prod m) edgeSet

namespace MeasurableGraph

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
variable {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]

/-- Every standard Lebesgue space `(X, m)` carrying a `MeasurableGraph` is measure-theoretically
isomorphic modulo null sets to `[0, 1]` with Lebesgue measure. -/
theorem exists_mod0MeasureIso_unitInterval
    (m' : Measure X) [IsProbabilityMeasure m'] [NullSingletonClass m'] :
    Nonempty (TauCeti.Mod0MeasureIso X I m' volume) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := Measure.exists_mpModNull_equiv_unitInterval m'
  exact ⟨⟨f, g, hf.measurable, hg.measurable, hf.map_eq, hg.map_eq, hgf, hfg⟩⟩

/-- The `x`-slice `E_x = {y ∈ X | (x, y) ∈ E}` in a measurable graph. -/
def nbrs (M : MeasurableGraph X m) (x : X) : Set X :=
  {y : X | (x, y) ∈ M.edgeSet}

/-- Definitional formula for `MeasurableGraph.nbrs`. -/
theorem nbrs_def (M : MeasurableGraph X m) (x : X) :
    M.nbrs x = {y : X | (x, y) ∈ M.edgeSet} := by rfl

/-- Membership in `MeasurableGraph.nbrs`. -/
@[simp]
theorem mem_nbrs (M : MeasurableGraph X m) (x y : X) :
    y ∈ M.nbrs x ↔ (x, y) ∈ M.edgeSet := Iff.rfl

/-- Every slice `M.nbrs x` is measurable. -/
theorem measurableSet_nbrs (M : MeasurableGraph X m) (x : X) :
    MeasurableSet (M.nbrs x) :=
  M.measurable_edgeSet.preimage (measurable_const.prodMk measurable_id)

/-- The non-neighborhood slice `E'_x = X \ E_x` in a measurable graph. -/
def nonNbrs (M : MeasurableGraph X m) (x : X) : Set X :=
  (M.nbrs x)ᶜ

/-- Definitional formula for `MeasurableGraph.nonNbrs`. -/
theorem nonNbrs_def (M : MeasurableGraph X m) (x : X) :
    M.nonNbrs x = (M.nbrs x)ᶜ := by rfl

/-- Membership in `MeasurableGraph.nonNbrs`. -/
@[simp]
theorem mem_nonNbrs (M : MeasurableGraph X m) (x y : X) :
    y ∈ M.nonNbrs x ↔ (x, y) ∉ M.edgeSet := Iff.rfl

/-- Every complement slice `M.nonNbrs x` is measurable. -/
theorem measurableSet_nonNbrs (M : MeasurableGraph X m) (x : X) :
    MeasurableSet (M.nonNbrs x) :=
  (M.measurableSet_nbrs x).compl

/-- The `0-1` graphon `Graphon.ofRel m M.edgeSet` associated to a measurable graph. -/
def toGraphon (M : MeasurableGraph X m) : Graphon X m :=
  Graphon.ofRel m M.edgeSet M.measurable_edgeSet M.symm

/-- Definitional formula for `MeasurableGraph.toGraphon`. -/
theorem toGraphon_def (M : MeasurableGraph X m) :
    M.toGraphon = Graphon.ofRel m M.edgeSet M.measurable_edgeSet M.symm := by rfl

/-- Pointwise value of `M.toGraphon`. -/
@[simp]
theorem toGraphon_apply (M : MeasurableGraph X m) (x y : X) :
    M.toGraphon x y = M.edgeSet.indicator (fun _ ↦ (1 : ℝ)) (x, y) := by
  rw [toGraphon_def, Graphon.ofRel_apply]

/-- `M.toGraphon` is deterministic (`0-1` valued). -/
theorem toGraphon_isDeterministic (M : MeasurableGraph X m) :
    M.toGraphon.IsDeterministic := by
  rw [toGraphon_def]
  exact Graphon.isDeterministic_ofRel m M.edgeSet M.measurable_edgeSet M.symm

/-- A measurable graph `(X, m, E)` is **pure** if the map `x ↦ E_x (mod 0)` is injective outside
a measurable `m`-null set, equivalently `M.toGraphon.IsPure`. -/
def IsPure (M : MeasurableGraph X m) : Prop :=
  M.toGraphon.IsPure

/-- Definitional formula for `MeasurableGraph.IsPure`. -/
theorem isPure_def (M : MeasurableGraph X m) :
    M.IsPure = M.toGraphon.IsPure := by rfl

/-- Characterization of `MeasurableGraph.IsPure` in terms of `M.nbrs` modulo `m`-null sets. -/
theorem isPure_iff_ae_nbrs (M : MeasurableGraph X m) :
    M.IsPure ↔ ∃ N : Set X, MeasurableSet N ∧ m N = 0 ∧
      ∀ x ∉ N, ∀ y ∉ N, (M.nbrs x =ᵐ[m] M.nbrs y) → x = y := by
  rw [isPure_def, Graphon.isPure_iff]
  refine exists_congr fun N ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ imp_congr ?_ Iff.rfl
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun z ↦ ?_)
  classical
  simp only [toGraphon_apply, Set.indicator_apply, mem_nbrs]
  by_cases hxz : (x, z) ∈ M.edgeSet <;> by_cases hyz : (y, z) ∈ M.edgeSet <;>
    simp [hxz, hyz]

/-- The measure `μ_{X, m, E}` on `SimpleGraph ℕ` obtained by vertex randomization of `(X, m, E)`
(Section 2.2, Theorem 3). -/
def vertexMeasure (M : MeasurableGraph X m) : Measure (SimpleGraph ℕ) :=
  infiniteSampleLaw M.toGraphon

/-- Definitional formula for `MeasurableGraph.vertexMeasure`. -/
theorem vertexMeasure_def (M : MeasurableGraph X m) :
    M.vertexMeasure = infiniteSampleLaw M.toGraphon := by rfl

/-- `M.vertexMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_vertexMeasure (M : MeasurableGraph X m) :
    IsProbabilityMeasure M.vertexMeasure := by
  rw [vertexMeasure_def]
  infer_instance

/-- `M.vertexMeasure` coincides with the pushforward `F^*(m^∞)` of `Measure.infinitePi (fun _ ↦ m)`
under `vertexMap M.edgeSet`. -/
theorem vertexMeasure_eq_map_infinitePi (M : MeasurableGraph X m) :
    M.vertexMeasure = (Measure.infinitePi fun _ : ℕ ↦ m).map (vertexMap M.edgeSet) := by
  rw [vertexMeasure_def, toGraphon_def, infiniteSampleLaw_ofRel_eq_map_infinitePi]
  rfl

/-- A measurable graph `(X, m, E)` is **universal** (Definition 3) if it is pure and for
`m^∞`-almost every vertex sequence `x : ℕ → X`, the induced countable graph `vertexMap E x` is
countably universal (`SimpleGraph.IsCountablyUniversal`). -/
def IsUniversal (M : MeasurableGraph X m) : Prop :=
  M.IsPure ∧ ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
    (vertexMap M.edgeSet x).IsCountablyUniversal

/-- Definitional formula for `MeasurableGraph.IsUniversal`. -/
theorem isUniversal_def (M : MeasurableGraph X m) :
    M.IsUniversal = (M.IsPure ∧ ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      (vertexMap M.edgeSet x).IsCountablyUniversal) := by rfl

/-- Logical characterization of `MeasurableGraph.IsUniversal`. -/
@[simp]
theorem isUniversal_iff (M : MeasurableGraph X m) :
    M.IsUniversal ↔ M.IsPure ∧ ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      (vertexMap M.edgeSet x).IsCountablyUniversal := Iff.rfl

/-- A measurable graph `(X, m, E)` is **`s`-clique-free universal** (Definition 3) if it is pure
and for `m^∞`-almost every vertex sequence `x : ℕ → X`, `vertexMap E x` is countably
`s`-clique-free universal (`SimpleGraph.IsCountablyUniversalCliqueFree s`). -/
def IsCliqueFreeUniversal (M : MeasurableGraph X m) (s : ℕ) : Prop :=
  M.IsPure ∧ ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
    (vertexMap M.edgeSet x).IsCountablyUniversalCliqueFree s

/-- Definitional formula for `MeasurableGraph.IsCliqueFreeUniversal`. -/
theorem isCliqueFreeUniversal_def (M : MeasurableGraph X m) (s : ℕ) :
    M.IsCliqueFreeUniversal s = (M.IsPure ∧ ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      (vertexMap M.edgeSet x).IsCountablyUniversalCliqueFree s) := by rfl

/-- Logical characterization of `MeasurableGraph.IsCliqueFreeUniversal`. -/
@[simp]
theorem isCliqueFreeUniversal_iff (M : MeasurableGraph X m) (s : ℕ) :
    M.IsCliqueFreeUniversal s ↔ M.IsPure ∧ ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      (vertexMap M.edgeSet x).IsCountablyUniversalCliqueFree s := Iff.rfl

/-- For `m^∞`-almost every `x : ℕ → X`, `vertexMap M.edgeSet x` is isomorphic to the induced
subgraph on the range `{x_k}` in `SimpleGraph.fromRel M.edgeSet`. -/
theorem ae_iso_induce_range (M : MeasurableGraph X m) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m),
      Nonempty (vertexMap M.edgeSet x ≃g
        (SimpleGraph.fromRel fun a b ↦ (a, b) ∈ M.edgeSet).induce (Set.range x)) := by
  have hinj : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m), Function.Injective x := by
    have hall : ∀ i j : ℕ, i ≠ j →
        ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ m), x i ≠ x j :=
      fun i j hij ↦ TauCeti.Probability.ae_eval_ne_eval_infinitePi (fun _ : ℕ ↦ m) hij
    have hcount := ae_all_iff.2 fun p : {q : ℕ × ℕ // q.1 ≠ q.2} ↦ hall p.1.1 p.1.2 p.2
    exact hcount.mono fun x hx i j hij ↦ by
      by_contra hne
      exact hx ⟨(i, j), hne⟩ hij
  refine hinj.mono fun x hx ↦ ?_
  let e : ℕ ≃ Set.range x := Equiv.ofInjective x hx
  refine ⟨⟨e, ?_⟩⟩
  intro i j
  change (SimpleGraph.fromRel fun a b ↦ (a, b) ∈ M.edgeSet).Adj (e i).1 (e j).1 ↔
    (vertexMap M.edgeSet x).Adj i j
  rw [SimpleGraph.fromRel_adj, vertexMap_adj M.symm]
  simp only [Equiv.ofInjective_apply, ne_eq, e]
  refine ⟨fun ⟨hxy, hmem⟩ ↦ ⟨fun hij ↦ hxy (congrArg x hij), hmem.elim id fun h ↦ M.symm h⟩,
    fun ⟨hne, hmem⟩ ↦ ⟨fun hxy ↦ hne (hx hxy), Or.inl hmem⟩⟩

/-- Isomorphism of measurable graphs modulo null sets (Section 4.1, Theorem 6): there is a mod-0
measure-preserving bijection `T : TauCeti.Mod0MeasureIso X₁ X₂ m₁ m₂` sending `E₁` to `E₂`
`(m₁ × m₁)`-almost everywhere. -/
def IsIso {X₁ X₂ : Type*} [MeasurableSpace X₁] [StandardBorelSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂] {m₁ : Measure X₁} {m₂ : Measure X₂}
    [IsProbabilityMeasure m₁] [NullSingletonClass m₁]
    [IsProbabilityMeasure m₂] [NullSingletonClass m₂]
    (M₁ : MeasurableGraph X₁ m₁) (M₂ : MeasurableGraph X₂ m₂) : Prop :=
  ∃ T : TauCeti.Mod0MeasureIso X₁ X₂ m₁ m₂,
    ∀ᵐ p ∂(m₁.prod m₁), (p.1, p.2) ∈ M₁.edgeSet ↔ (T.toFun p.1, T.toFun p.2) ∈ M₂.edgeSet

/-- Definitional formula for `MeasurableGraph.IsIso`. -/
theorem isIso_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [StandardBorelSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂] {m₁ : Measure X₁} {m₂ : Measure X₂}
    [IsProbabilityMeasure m₁] [NullSingletonClass m₁]
    [IsProbabilityMeasure m₂] [NullSingletonClass m₂]
    (M₁ : MeasurableGraph X₁ m₁) (M₂ : MeasurableGraph X₂ m₂) :
    M₁.IsIso M₂ = ∃ T : TauCeti.Mod0MeasureIso X₁ X₂ m₁ m₂,
      ∀ᵐ p ∂(m₁.prod m₁),
        (p.1, p.2) ∈ M₁.edgeSet ↔ (T.toFun p.1, T.toFun p.2) ∈ M₂.edgeSet := by rfl

/-- Logical characterization of `MeasurableGraph.IsIso`. -/
@[simp]
theorem isIso_iff {X₁ X₂ : Type*} [MeasurableSpace X₁] [StandardBorelSpace X₁]
    [MeasurableSpace X₂] [StandardBorelSpace X₂] {m₁ : Measure X₁} {m₂ : Measure X₂}
    [IsProbabilityMeasure m₁] [NullSingletonClass m₁]
    [IsProbabilityMeasure m₂] [NullSingletonClass m₂]
    (M₁ : MeasurableGraph X₁ m₁) (M₂ : MeasurableGraph X₂ m₂) :
    M₁.IsIso M₂ ↔ ∃ T : TauCeti.Mod0MeasureIso X₁ X₂ m₁ m₂,
      ∀ᵐ p ∂(m₁.prod m₁),
        (p.1, p.2) ∈ M₁.edgeSet ↔ (T.toFun p.1, T.toFun p.2) ∈ M₂.edgeSet := Iff.rfl

end MeasurableGraph

end MeasurableGraphs

/-! ### 3. Topological Graphs -/

section TopologicalGraphs

/-- A **topological graph** `(X, E)` (Section 2.3): a Polish space `X` equipped with a closed,
symmetric subset `E ⊆ X × X` that has nonempty interior and is disjoint from the diagonal. -/
@[ext]
structure TopologicalGraph (X : Type*) [TopologicalSpace X] [PolishSpace X] where
  /-- The edge set `E ⊆ X × X`. -/
  edgeSet : Set (X × X)
  /-- `E` is closed in `X × X`. -/
  isClosed_edgeSet : IsClosed edgeSet
  /-- `E` has nonempty interior in `X × X`. -/
  nonempty_interior : (interior edgeSet).Nonempty
  /-- Symmetry of `E`. -/
  symm : ∀ ⦃x y : X⦄, (x, y) ∈ edgeSet → (y, x) ∈ edgeSet
  /-- `E` is disjoint from the diagonal. -/
  loopless : ∀ x : X, (x, x) ∉ edgeSet

namespace TopologicalGraph

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]

/-- The neighborhood `E_x = {y ∈ X | (x, y) ∈ E}` in a topological graph. -/
def nbrs (T : TopologicalGraph X) (x : X) : Set X :=
  {y : X | (x, y) ∈ T.edgeSet}

/-- Definitional formula for `TopologicalGraph.nbrs`. -/
theorem nbrs_def (T : TopologicalGraph X) (x : X) :
    T.nbrs x = {y : X | (x, y) ∈ T.edgeSet} := by rfl

/-- Membership in `TopologicalGraph.nbrs`. -/
@[simp]
theorem mem_nbrs (T : TopologicalGraph X) (x y : X) :
    y ∈ T.nbrs x ↔ (x, y) ∈ T.edgeSet := Iff.rfl

/-- Every neighborhood `T.nbrs x` in a topological graph is closed. -/
theorem isClosed_nbrs (T : TopologicalGraph X) (x : X) :
    IsClosed (T.nbrs x) :=
  T.isClosed_edgeSet.preimage (continuous_const.prodMk continuous_id)

/-- The non-neighborhood `E'_x = X \ E_x` in a topological graph. -/
def nonNbrs (T : TopologicalGraph X) (x : X) : Set X :=
  (T.nbrs x)ᶜ

/-- Definitional formula for `TopologicalGraph.nonNbrs`. -/
theorem nonNbrs_def (T : TopologicalGraph X) (x : X) :
    T.nonNbrs x = (T.nbrs x)ᶜ := by rfl

/-- Membership in `TopologicalGraph.nonNbrs`. -/
@[simp]
theorem mem_nonNbrs (T : TopologicalGraph X) (x y : X) :
    y ∈ T.nonNbrs x ↔ (x, y) ∉ T.edgeSet := Iff.rfl

/-- Every non-neighborhood `T.nonNbrs x` in a topological graph is open. -/
theorem isOpen_nonNbrs (T : TopologicalGraph X) (x : X) :
    IsOpen (T.nonNbrs x) :=
  (T.isClosed_nbrs x).isOpen_compl

/-- The `SimpleGraph X` determined by a topological graph. -/
def toSimpleGraph (T : TopologicalGraph X) : SimpleGraph X :=
  SimpleGraph.fromRel fun x y ↦ (x, y) ∈ T.edgeSet

/-- Definitional formula for `TopologicalGraph.toSimpleGraph`. -/
theorem toSimpleGraph_def (T : TopologicalGraph X) :
    T.toSimpleGraph = SimpleGraph.fromRel fun x y ↦ (x, y) ∈ T.edgeSet := by rfl

/-- Adjacency in `T.toSimpleGraph` coincides with membership in `T.edgeSet`. -/
@[simp]
theorem toSimpleGraph_adj (T : TopologicalGraph X) (x y : X) :
    T.toSimpleGraph.Adj x y ↔ (x, y) ∈ T.edgeSet := by
  rw [toSimpleGraph_def, SimpleGraph.fromRel_adj]
  refine ⟨?_, fun h ↦ ⟨fun heq ↦ T.loopless x (heq ▸ h), Or.inl h⟩⟩
  rintro ⟨-, h | h⟩
  · exact h
  · exact T.symm h

/-- The `SimpleGraph.neighborSet` of `T.toSimpleGraph` equals `T.nbrs`. -/
@[simp]
theorem toSimpleGraph_neighborSet (T : TopologicalGraph X) (x : X) :
    T.toSimpleGraph.neighborSet x = T.nbrs x := by
  ext y
  simp

/-- A topological graph is **pure** if `E_x ≠ E_y` for all `x ≠ y`. -/
def IsPure (T : TopologicalGraph X) : Prop :=
  ∀ ⦃x y : X⦄, T.nbrs x = T.nbrs y → x = y

/-- Definitional formula for `TopologicalGraph.IsPure`. -/
theorem isPure_def (T : TopologicalGraph X) :
    T.IsPure = ∀ ⦃x y : X⦄, T.nbrs x = T.nbrs y → x = y := by rfl

/-- Logical characterization of `TopologicalGraph.IsPure`. -/
@[simp]
theorem isPure_iff (T : TopologicalGraph X) :
    T.IsPure ↔ ∀ ⦃x y : X⦄, T.nbrs x = T.nbrs y → x = y := Iff.rfl

/-- Purity of a topological graph is equivalent to `SimpleGraph.IsTwinFree` on `T.toSimpleGraph`.
-/
theorem isPure_iff_isTwinFree (T : TopologicalGraph X) :
    T.IsPure ↔ T.toSimpleGraph.IsTwinFree := by
  simp only [isPure_iff, SimpleGraph.isTwinFree_iff, toSimpleGraph_neighborSet]

/-- The common witness set `(⋂ x ∈ A, E_x) ∩ (⋂ y ∈ B, E'_y)` for finite `A, B ⊆ X`
(Definition 4). -/
def commonWindow (T : TopologicalGraph X) (A B : Finset X) : Set X :=
  (⋂ x ∈ A, T.nbrs x) ∩ (⋂ y ∈ B, T.nonNbrs y)

/-- Definitional formula for `TopologicalGraph.commonWindow`. -/
theorem commonWindow_def (T : TopologicalGraph X) (A B : Finset X) :
    T.commonWindow A B = (⋂ x ∈ A, T.nbrs x) ∩ (⋂ y ∈ B, T.nonNbrs y) := by rfl

/-- Membership in `TopologicalGraph.commonWindow`. -/
@[simp]
theorem mem_commonWindow (T : TopologicalGraph X) (A B : Finset X) (z : X) :
    z ∈ T.commonWindow A B ↔ (∀ x ∈ A, (x, z) ∈ T.edgeSet) ∧ ∀ y ∈ B, (y, z) ∉ T.edgeSet := by
  simp [commonWindow_def]

/-- Every `TopologicalGraph` determines a `BorelGraph` under the Borel sigma-algebra. -/
def toBorelGraph (T : TopologicalGraph X) [MeasurableSpace X] [BorelSpace X] : BorelGraph X where
  edgeSet := T.edgeSet
  measurable_edgeSet := T.isClosed_edgeSet.measurableSet
  symm := T.symm
  loopless := T.loopless

/-- Edge set of `T.toBorelGraph`. -/
@[simp]
theorem toBorelGraph_edgeSet (T : TopologicalGraph X) [MeasurableSpace X] [BorelSpace X] :
    T.toBorelGraph.edgeSet = T.edgeSet := by rfl

private lemma isOpenPosMeasure_prod_self {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (m : Measure Y) [Measure.IsOpenPosMeasure m] [SFinite m] :
    Measure.IsOpenPosMeasure (m.prod m) := by
  refine ⟨fun U hUo hUne ↦ ?_⟩
  obtain ⟨⟨a, b⟩, hab⟩ := hUne
  obtain ⟨u, v, huo, hvo, hau, hbv, huv⟩ := isOpen_prod_iff.1 hUo a b hab
  have hpos : 0 < (m.prod m) (u ×ˢ v) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (huo.measure_ne_zero m ⟨a, hau⟩) (hvo.measure_ne_zero m ⟨b, hbv⟩)
  exact ((hpos.trans_le (measure_mono huv))).ne'

/-- Given an atomless, nondegenerate (`IsOpenPosMeasure`) Borel probability measure `m` on `X`,
every topological graph `T` induces a `MeasurableGraph X m`. -/
def toMeasurableGraph (T : TopologicalGraph X) [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m] [Measure.IsOpenPosMeasure m] :
    MeasurableGraph X m where
  edgeSet := T.edgeSet
  measurable_edgeSet := T.isClosed_edgeSet.measurableSet
  symm := T.symm
  pos_measure := by
    let _ : Measure.IsOpenPosMeasure (m.prod m) := isOpenPosMeasure_prod_self m
    exact Measure.measure_pos_of_nonempty_interior (m.prod m) T.nonempty_interior

/-- Edge set of `T.toMeasurableGraph m`. -/
@[simp]
theorem toMeasurableGraph_edgeSet (T : TopologicalGraph X) [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsProbabilityMeasure m] [NullSingletonClass m] [Measure.IsOpenPosMeasure m] :
    (T.toMeasurableGraph m).edgeSet = T.edgeSet := by rfl

/-- A topological graph `(X, E)` is **topologically universal** (Definition 4.1) if it is pure
and for any two disjoint finite sets `A, B ⊆ X`, `T.commonWindow A B` has nonempty interior. -/
def IsTopologicallyUniversal (T : TopologicalGraph X) : Prop :=
  T.IsPure ∧ ∀ A B : Finset X, Disjoint A B → (interior (T.commonWindow A B)).Nonempty

/-- Definitional formula for `TopologicalGraph.IsTopologicallyUniversal`. -/
theorem isTopologicallyUniversal_def (T : TopologicalGraph X) :
    T.IsTopologicallyUniversal =
      (T.IsPure ∧ ∀ A B : Finset X, Disjoint A B →
        (interior (T.commonWindow A B)).Nonempty) := by rfl

/-- Logical characterization of `TopologicalGraph.IsTopologicallyUniversal`. -/
@[simp]
theorem isTopologicallyUniversal_iff (T : TopologicalGraph X) :
    T.IsTopologicallyUniversal ↔
      T.IsPure ∧ ∀ A B : Finset X, Disjoint A B →
        (interior (T.commonWindow A B)).Nonempty := Iff.rfl

/-- A topological graph `(X, E)` is **topologically `s`-clique-free universal** (Definition 4.2) if
`T.toSimpleGraph` is `s`-clique-free and for any two disjoint finite sets `A, B ⊆ X` whose
induced subgraph on `A` is `(s - 1)`-clique-free, `T.commonWindow A B` has nonempty interior. -/
def IsTopologicallyCliqueFreeUniversal (T : TopologicalGraph X) (s : ℕ) : Prop :=
  T.toSimpleGraph.CliqueFree s ∧
    ∀ A B : Finset X, Disjoint A B → (T.toSimpleGraph.induce A).CliqueFree (s - 1) →
      (interior (T.commonWindow A B)).Nonempty

/-- Definitional formula for `TopologicalGraph.IsTopologicallyCliqueFreeUniversal`. -/
theorem isTopologicallyCliqueFreeUniversal_def (T : TopologicalGraph X) (s : ℕ) :
    T.IsTopologicallyCliqueFreeUniversal s =
      (T.toSimpleGraph.CliqueFree s ∧
        ∀ A B : Finset X, Disjoint A B → (T.toSimpleGraph.induce A).CliqueFree (s - 1) →
          (interior (T.commonWindow A B)).Nonempty) := by rfl

/-- Logical characterization of `TopologicalGraph.IsTopologicallyCliqueFreeUniversal`. -/
@[simp]
theorem isTopologicallyCliqueFreeUniversal_iff (T : TopologicalGraph X) (s : ℕ) :
    T.IsTopologicallyCliqueFreeUniversal s ↔
      T.toSimpleGraph.CliqueFree s ∧
        ∀ A B : Finset X, Disjoint A B → (T.toSimpleGraph.induce A).CliqueFree (s - 1) →
          (interior (T.commonWindow A B)).Nonempty := Iff.rfl

/-- Every topologically `s`-clique-free universal graph (`s ≥ 3`) is automatically pure. -/
theorem IsTopologicallyCliqueFreeUniversal.isPure {T : TopologicalGraph X} {s : ℕ} (hs : 3 ≤ s)
    (hT : T.IsTopologicallyCliqueFreeUniversal s) : T.IsPure := by
  classical
  intro x y hxy
  by_contra hne
  have hcf : (T.toSimpleGraph.induce ({x} : Finset X)).CliqueFree (s - 1) :=
    SimpleGraph.cliqueFree_of_card_lt (by simp; omega : Fintype.card ({x} : Finset X) < s - 1)
  obtain ⟨z, hz⟩ := hT.2 {x} {y} (Finset.disjoint_singleton.2 hne) hcf
  have hmem : z ∈ T.commonWindow {x} {y} := interior_subset hz
  rw [mem_commonWindow] at hmem
  have hzx : z ∈ T.nbrs x := hmem.1 x (Finset.mem_singleton_self x)
  have hzy : z ∉ T.nbrs y := hmem.2 y (Finset.mem_singleton_self y)
  exact hzy (hxy ▸ hzx)

/-- Left `G`-invariance of a topological graph under a group action on `X` (Remark 1). -/
def IsLeftGroupInvariant {G : Type*} [SMul G X] (T : TopologicalGraph X) : Prop :=
  ∀ (g : G) (x y : X), (g • x, g • y) ∈ T.edgeSet ↔ (x, y) ∈ T.edgeSet

/-- Definitional formula for `TopologicalGraph.IsLeftGroupInvariant`. -/
theorem isLeftGroupInvariant_def {G : Type*} [SMul G X] (T : TopologicalGraph X) :
    T.IsLeftGroupInvariant (G := G) =
      ∀ (g : G) (x y : X), (g • x, g • y) ∈ T.edgeSet ↔ (x, y) ∈ T.edgeSet := by rfl

/-- Logical characterization of `TopologicalGraph.IsLeftGroupInvariant`. -/
@[simp]
theorem isLeftGroupInvariant_iff {G : Type*} [SMul G X] (T : TopologicalGraph X) :
    T.IsLeftGroupInvariant (G := G) ↔
      ∀ (g : G) (x y : X), (g • x, g • y) ∈ T.edgeSet ↔ (x, y) ∈ T.edgeSet := Iff.rfl

end TopologicalGraph

end TopologicalGraphs

/-! ### 4. Generalized Measurable Graphs and Double Randomization -/

section DoubleRandomization

/-- The countable simple graph on `ℕ` produced by two-step randomization from a generalized
measurable graph `ω` given vertex sequence `x : ℕ → X` and edge coins `u : Sym2 ℕ → ℝ`
(Section 4.2.1, Construction). -/
def doubleRandomizationGraph {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) (x : ℕ → X) (u : Sym2 ℕ → ℝ) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun i j ↦ u s(i, j) < ω (x i) (x j)

/-- Definitional formula for `doubleRandomizationGraph`. -/
theorem doubleRandomizationGraph_def {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) (x : ℕ → X) (u : Sym2 ℕ → ℝ) :
    doubleRandomizationGraph ω x u =
      SimpleGraph.fromRel fun i j ↦ u s(i, j) < ω (x i) (x j) := by rfl

/-- Adjacency in `doubleRandomizationGraph`. -/
@[simp]
theorem doubleRandomizationGraph_adj {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) (x : ℕ → X) (u : Sym2 ℕ → ℝ) (i j : ℕ) :
    (doubleRandomizationGraph ω x u).Adj i j ↔ i ≠ j ∧ u s(i, j) < ω (x i) (x j) := by
  rw [doubleRandomizationGraph_def, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ ?_
  rw [Sym2.eq_swap (a := j) (b := i), ω.symm (x j) (x i), or_self]

/-- The product probability space `(ℕ → X) × (Sym2 ℕ → ℝ)` carrying independent `m`-distributed
vertex coordinates and independent `[0, 1]`-uniform edge coins. -/
def doubleRandomizationSource {X : Type*} [MeasurableSpace X] (m : Measure X) :
    Measure ((ℕ → X) × (Sym2 ℕ → ℝ)) :=
  (Measure.infinitePi fun _ : ℕ ↦ m).prod
    (Measure.infinitePi fun _ : Sym2 ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)

/-- Definitional formula for `doubleRandomizationSource`. -/
theorem doubleRandomizationSource_def {X : Type*} [MeasurableSpace X] (m : Measure X) :
    doubleRandomizationSource m = (Measure.infinitePi fun _ : ℕ ↦ m).prod
      (Measure.infinitePi fun _ : Sym2 ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) := by rfl

/-- `doubleRandomizationSource m` is a probability measure. -/
instance instIsProbabilityMeasure_doubleRandomizationSource {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsProbabilityMeasure m] :
    IsProbabilityMeasure (doubleRandomizationSource m) := by
  rw [doubleRandomizationSource_def]
  infer_instance

/-- Measurability of `doubleRandomizationGraph ω` on `(ℕ → X) × (Sym2 ℕ → ℝ)`. -/
theorem measurable_doubleRandomizationGraph {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) :
    Measurable fun p : (ℕ → X) × (Sym2 ℕ → ℝ) ↦ doubleRandomizationGraph ω p.1 p.2 := by
  rw [SimpleGraph.measurable_iff_adj]
  intro i j
  refine measurableSet_setOfPred.mp ?_
  by_cases hij : i = j
  · simp [hij]
  · have hcoin : Measurable fun p : (ℕ → X) × (Sym2 ℕ → ℝ) ↦ p.2 s(i, j) :=
      (measurable_pi_apply _).comp measurable_snd
    have hpair : Measurable fun p : (ℕ → X) × (Sym2 ℕ → ℝ) ↦ (p.1 i, p.1 j) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_fst)
    have hval : Measurable fun p : (ℕ → X) × (Sym2 ℕ → ℝ) ↦ ω (p.1 i) (p.1 j) := by
      convert ω.measurable.comp hpair
      rfl
    simpa [hij] using measurableSet_lt hcoin hval

/-- The **double randomization measure** `M(X, m, ω)` on `SimpleGraph ℕ` associated to a
generalized measurable graph `(X, m, ω)` (Section 4.2.1, Construction). -/
def doubleRandomization {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) : Measure (SimpleGraph ℕ) :=
  (doubleRandomizationSource m).map fun p ↦ doubleRandomizationGraph ω p.1 p.2

/-- Definitional formula for `doubleRandomization`. -/
theorem doubleRandomization_def {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) :
    doubleRandomization ω =
      (doubleRandomizationSource m).map fun p ↦ doubleRandomizationGraph ω p.1 p.2 := by rfl

/-- `doubleRandomization ω` is a probability measure. -/
instance instIsProbabilityMeasure_doubleRandomization {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] (ω : Graphon X m) :
    IsProbabilityMeasure (doubleRandomization ω) := by
  rw [doubleRandomization_def]
  infer_instance

private lemma dr_restrictFin_eq_iff {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) (x : ℕ → X) (u : Sym2 ℕ → ℝ) {n : ℕ}
    (H : SimpleGraph (Fin n)) :
    SimpleGraph.restrictFin (doubleRandomizationGraph ω x u) n = H ↔
      ∀ a b : Fin n, a ≠ b → (u s((a : ℕ), (b : ℕ)) < ω (x a) (x b) ↔ H.Adj a b) := by
  rw [SimpleGraph.ext_iff, funext_iff]
  simp only [funext_iff, eq_iff_iff, SimpleGraph.restrictFin_adj, doubleRandomizationGraph_adj,
    ne_eq, Fin.val_inj]
  constructor
  · intro h a b hab
    rw [← h a b]
    simp [hab]
  · intro h a b
    by_cases hab : a = b
    · subst hab
      simp
    · rw [← h a b hab]
      simp [hab]

private lemma dr_window_coin_prob {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) (x : ℕ → X) {n : ℕ}
    (H : SimpleGraph (Fin n)) :
    (Measure.infinitePi fun _ : Sym2 ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)
        {u : Sym2 ℕ → ℝ | SimpleGraph.restrictFin (doubleRandomizationGraph ω x u) n = H} =
      ENNReal.ofReal (sampleIntegrand ω H fun i : Fin n ↦ x (i : ℕ)) := by
  classical
  let wp : Finset (Sym2 ℕ) :=
    Finset.image (Sym2.map (Fin.val : Fin n → ℕ)) (⊤ : SimpleGraph (Fin n)).edgeFinset
  let K : SimpleGraph ℕ := H.map Fin.valEmbedding
  let targ (e : Sym2 ℕ) : Set ℝ :=
    if e ∈ K.edgeSet then Set.Iio (edgeFactor ω x e) else Set.Ici (edgeFactor ω x e)
  have htarg_meas : ∀ e ∈ wp, MeasurableSet (targ e) := fun e _ ↦ by
    dsimp [targ]
    split_ifs
    · exact measurableSet_Iio
    · exact measurableSet_Ici
  have hK_adj (a b : Fin n) : s((a : ℕ), (b : ℕ)) ∈ K.edgeSet ↔ H.Adj a b := by
    rw [SimpleGraph.mem_edgeSet]
    exact SimpleGraph.map_adj_apply (f := Fin.valEmbedding)
  have hset :
      {u : Sym2 ℕ → ℝ | SimpleGraph.restrictFin (doubleRandomizationGraph ω x u) n = H} =
        Set.pi wp targ := by
    ext u
    rw [Set.mem_ofPred_eq, dr_restrictFin_eq_iff, Set.mem_pi]
    constructor
    · intro h e he
      rw [Finset.mem_coe, Finset.mem_image] at he
      obtain ⟨f, hf, rfl⟩ := he
      induction f using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa using hf
        dsimp [targ]
        rw [edgeFactor_mk]
        split_ifs with hmem
        · rw [Set.mem_Iio]
          exact (h a b hab).mpr ((hK_adj a b).mp hmem)
        · rw [Set.mem_Ici]
          exact not_lt.1 (mt (h a b hab).mp (mt (hK_adj a b).mpr hmem))
    · intro h a b hab
      have he : Sym2.map (Fin.val : Fin n → ℕ) s(a, b) ∈ wp :=
        Finset.mem_image_of_mem _ (by simpa using hab)
      have hu := h _ he
      dsimp [targ] at hu
      rw [edgeFactor_mk] at hu
      split_ifs at hu with hmem
      · rw [Set.mem_Iio] at hu
        exact iff_of_true hu ((hK_adj a b).mp hmem)
      · rw [Set.mem_Ici] at hu
        exact iff_of_false (not_lt.2 hu) (mt (hK_adj a b).mpr hmem)
  let y : Fin n → X := fun i : Fin n ↦ x (i : ℕ)
  have hnonneg : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      0 ≤ (if e ∈ H.edgeFinset then edgeFactor ω y e else 1 - edgeFactor ω y e) := by
    intro e _
    split_ifs
    · exact edgeFactor_nonneg ω y e
    · linarith [edgeFactor_le_one ω y e]
  have hfactor : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      TauCeti.Probability.uniformMeasure 0 1
          (targ (Sym2.map (Fin.val : Fin n → ℕ) e)) =
        ENNReal.ofReal (if e ∈ H.edgeFinset then edgeFactor ω y e else 1 - edgeFactor ω y e) := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      dsimp [targ]
      rw [edgeFactor_mk]
      by_cases hmem : s(a, b) ∈ H.edgeFinset
      · have hK : s((a : ℕ), (b : ℕ)) ∈ K.edgeSet :=
          (hK_adj a b).mpr (SimpleGraph.mem_edgeFinset.mp hmem)
        simp only [hK, ↓reduceIte, hmem]
        rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one (ω.le_one _ _)]
        simp [edgeFactor_mk, y]
      · have hnK : s((a : ℕ), (b : ℕ)) ∉ K.edgeSet := fun h' ↦
          hmem (SimpleGraph.mem_edgeFinset.mpr ((hK_adj a b).mp h'))
        simp only [hnK, ↓reduceIte, hmem]
        rw [TauCeti.Probability.uniformMeasure_Ici zero_lt_one (ω.nonneg _ _)]
        simp [edgeFactor_mk, y]
  rw [hset, Measure.infinitePi_pi _ htarg_meas, sampleIntegrand_eq_prod_edgeFinset_top,
    Finset.prod_image fun e _ f _ h ↦ Sym2.map.injective Fin.val_injective h,
    Finset.prod_congr rfl hfactor, ENNReal.ofReal_prod_of_nonneg hnonneg]

/-- **Agreement of double randomization with `infiniteSampleLaw`.** For every graphon
`ω : Graphon X m`, the two-step randomization measure `doubleRandomization ω` (`M(X, m, ω)`)
coincides with `TauCeti.DenseGraphLimits.infiniteSampleLaw ω`. -/
theorem doubleRandomization_eq_infiniteSampleLaw {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) :
    doubleRandomization ω = infiniteSampleLaw ω := by
  refine SimpleGraph.measure_ext_of_map_restrictFin fun n ↦ ?_
  rw [infiniteSampleLaw_map_restrictFin]
  refine Measure.ext_of_singleton fun H ↦ ?_
  have hfiber : MeasurableSet ((fun G : SimpleGraph ℕ ↦ SimpleGraph.restrictFin G n) ⁻¹' {H}) :=
    SimpleGraph.measurable_restrictFin n (measurableSet_singleton H)
  rw [Measure.map_apply (SimpleGraph.measurable_restrictFin n) (measurableSet_singleton H),
    doubleRandomization_def,
    Measure.map_apply (measurable_doubleRandomizationGraph ω) hfiber,
    doubleRandomizationSource_def,
    Measure.prod_apply ((measurable_doubleRandomizationGraph ω) hfiber),
    sampleGraph_singleton]
  have hslice : ∀ x : ℕ → X, (Prod.mk x) ⁻¹'
      ((fun p : (ℕ → X) × (Sym2 ℕ → ℝ) ↦ doubleRandomizationGraph ω p.1 p.2) ⁻¹'
        ((fun G : SimpleGraph ℕ ↦ SimpleGraph.restrictFin G n) ⁻¹' {H})) =
      {u : Sym2 ℕ → ℝ | SimpleGraph.restrictFin (doubleRandomizationGraph ω x u) n = H} :=
    fun _ ↦ rfl
  simp_rw [hslice, dr_window_coin_prob]
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ m).map (fun x (i : Fin n) ↦ x (i : ℕ)) =
      Measure.pi fun _ : Fin n ↦ m :=
    TauCeti.MeasureTheory.map_prefixProj_infinitePi_const
      (⟨m, inferInstance⟩ : ProbabilityMeasure X) n
  have hmeas : Measurable fun y : Fin n → X ↦ ENNReal.ofReal (sampleIntegrand ω H y) :=
    (measurable_sampleIntegrand ω H).ennreal_ofReal
  rw [← lintegral_map hmeas (by fun_prop), hmap,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_sampleIntegrand ω H)
      (Filter.Eventually.of_forall (sampleIntegrand_nonneg ω H)),
    sampleMass_def]

/-- When a generalized measurable graph comes from a deterministic `0-1` relation
`ω = Graphon.ofRel m E hEm hEs`, double randomization reduces to vertex randomization. -/
theorem doubleRandomization_ofRel_eq_vertexMeasure {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {m : Measure X} [IsProbabilityMeasure m] [NullSingletonClass m]
    (M : MeasurableGraph X m) :
    doubleRandomization M.toGraphon = M.vertexMeasure := by
  rw [doubleRandomization_eq_infiniteSampleLaw, MeasurableGraph.vertexMeasure_def]

/-- A generalized measurable graph `(X, m, ω)` is **universal** (Definition 6) if for all
`n, k : ℕ` and `(m^n × m^k)`-almost all tuples `x : Fin n → X`, `y : Fin k → X`, the set of
vertices `z` connected to all `x_i` with positive probability and to all `y_j` with probability
strictly below `1` has positive `m`-measure. -/
def IsUniversalGeneralizedGraph {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) : Prop :=
  ∀ n k : ℕ,
    ∀ᵐ p ∂((Measure.pi fun _ : Fin n ↦ m).prod (Measure.pi fun _ : Fin k ↦ m)),
      0 < m {z : X | (∀ i : Fin n, 0 < ω (p.1 i) z) ∧ ∀ j : Fin k, ω (p.2 j) z < 1}

/-- Definitional formula for `IsUniversalGeneralizedGraph`. -/
theorem isUniversalGeneralizedGraph_def {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) :
    IsUniversalGeneralizedGraph ω =
      (∀ n k : ℕ,
        ∀ᵐ p ∂((Measure.pi fun _ : Fin n ↦ m).prod (Measure.pi fun _ : Fin k ↦ m)),
          0 < m {z : X | (∀ i : Fin n, 0 < ω (p.1 i) z) ∧ ∀ j : Fin k, ω (p.2 j) z < 1}) := by
  rfl

/-- Logical characterization of `IsUniversalGeneralizedGraph`. -/
@[simp]
theorem isUniversalGeneralizedGraph_iff {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) :
    IsUniversalGeneralizedGraph ω ↔
      ∀ n k : ℕ,
        ∀ᵐ p ∂((Measure.pi fun _ : Fin n ↦ m).prod (Measure.pi fun _ : Fin k ↦ m)),
          0 < m {z : X | (∀ i : Fin n, 0 < ω (p.1 i) z) ∧ ∀ j : Fin k, ω (p.2 j) z < 1} :=
  Iff.rfl

/-- Product-form equivalence for `IsUniversalGeneralizedGraph` matching `main.tex:968`:
`∏ i, ω (x_i, z) * ∏ j, (1 - ω (y_j, z)) > 0`. -/
theorem isUniversalGeneralizedGraph_iff_prod_pos {X : Type*} [MeasurableSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (ω : Graphon X m) :
    IsUniversalGeneralizedGraph ω ↔
      ∀ n k : ℕ,
        ∀ᵐ p ∂((Measure.pi fun _ : Fin n ↦ m).prod (Measure.pi fun _ : Fin k ↦ m)),
          0 < m {z : X | 0 < (∏ i : Fin n, ω (p.1 i) z) * ∏ j : Fin k, (1 - ω (p.2 j) z)} := by
  refine forall₂_congr fun n k ↦ Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ ?_)
  have hset :
      {z : X | (∀ i : Fin n, 0 < ω (p.1 i) z) ∧ ∀ j : Fin k, ω (p.2 j) z < 1} =
        {z : X | 0 < (∏ i : Fin n, ω (p.1 i) z) * ∏ j : Fin k, (1 - ω (p.2 j) z)} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    have h1 : (∀ i : Fin n, 0 < ω (p.1 i) z) ↔ 0 < ∏ i : Fin n, ω (p.1 i) z := by
      refine ⟨fun h ↦ Finset.prod_pos fun i _ ↦ h i, fun h i ↦ ?_⟩
      by_contra hle
      have heq0 : ω (p.1 i) z = 0 := le_antisymm (not_lt.1 hle) (ω.nonneg _ _)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) heq0] at h
      exact lt_irrefl 0 h
    have h2 : (∀ j : Fin k, ω (p.2 j) z < 1) ↔ 0 < ∏ j : Fin k, (1 - ω (p.2 j) z) := by
      refine ⟨fun h ↦ Finset.prod_pos fun j _ ↦ sub_pos.2 (h j), fun h j ↦ ?_⟩
      by_contra hge
      have heq0 : 1 - ω (p.2 j) z = 0 :=
        le_antisymm (sub_nonpos.2 (not_lt.1 hge)) (sub_nonneg.2 (ω.le_one _ _))
      rw [Finset.prod_eq_zero (Finset.mem_univ j) heq0] at h
      exact lt_irrefl 0 h
    have hn1 : 0 ≤ ∏ i : Fin n, ω (p.1 i) z := Finset.prod_nonneg fun i _ ↦ ω.nonneg _ _
    have hn2 : 0 ≤ ∏ j : Fin k, (1 - ω (p.2 j) z) :=
      Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (ω.le_one _ _)
    rw [h1, h2]
    exact ⟨fun ⟨ha, hb⟩ ↦ mul_pos ha hb, fun h ↦ by
      refine ⟨lt_of_le_of_ne hn1 fun h0 ↦ ?_, lt_of_le_of_ne hn2 fun h0 ↦ ?_⟩
      · rw [← h0, zero_mul] at h
        exact lt_irrefl 0 h
      · rw [← h0, mul_zero] at h
        exact lt_irrefl 0 h⟩
  rw [hset]

end DoubleRandomization

end Papers.arxiv_0804_3386

end
end
