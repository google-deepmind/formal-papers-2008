module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Ren, Ni Cao, "Finding Short Cycles in
   an Embedded Graph in Polynomial Time", arXiv:0807.1620, https://arxiv.org/abs/0807.1620.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Logic.Relation

/-!
# Generalized Embedding Schemes, BFS Fundamental Cycles, and Cycle Families

This module sets up the core combinatorial definitions for Ren and Cao (`arXiv:0807.1620`):

1. **Generalized embedding schemes $\Pi = (\pi, \lambda)$ (`GeneralizedEmbeddingScheme`)**:
   a graph rotation system `IsGraphRotation G π` paired with a `ℤˣ`-valued edge signature
   `λ : Sym2 V → ℤˣ`, $\Pi$-twosided and $\Pi$-onesided simple cycles (`IsTwosided`,
   `IsOnesided`), local vertex switches (`localSwitch`), equivalence of embedding schemes
   (`EmbeddingSchemeEquiv`) preserving $\Pi$-twosidedness, and spanning-tree gauge normalization
   (`gaugeNormalization`, setting $\lambda = 1$ on every tree edge).
2. **BFS spanning trees and fundamental cycle families (`IsBfsTree`, `exists_isBfsTree`,
   `fundamentalSimpleCycle`, `fundamentalCycleSet`, `twoCycleXorSet`, `candidateCycleSet`)**:
   spanning trees `T ≤ G` preserving distances from a root `x : V`, the fundamental cycle
   collection $\mathcal{C}_1$, symmetric-difference pairs $\mathcal{C}_2$, and
   $\mathcal{C} = \mathcal{C}_1 \cup \mathcal{C}_2$.
3. **Isometric vs. non-isometric cycle conditions (`IsIsometricCycle`, `IsNonIsometricCycle`,
   `IsShortestTwosided`, `IsShortestEven`, `IsShortestCycle`, `SatisfiesThreePathCondition`)**:
   cycle metric `cycleDist`, distance conditions `(1)` and `(2)`, shortest-cycle predicates, and
   the 3-path-condition.

## Source correspondence

`main.tex` (`arXiv:0807.1620`, Sections 1 and 2):
* Definition of $\mathcal{C}_1$, $\mathcal{C}_2$, $\mathcal{C}$ (Section 1).
* Generalized embedding scheme $\Pi = (\pi, \lambda)$, $\Pi$-twosided / $\Pi$-onesided cycles,
  local changes, equivalence, and spanning-tree signature normalization (Section 2).
* Distance conditions `(1)` and `(2)` on cycles and 3-path-condition remark (Section 2).

## Formalization notes

None in definitions; see `README.md#formalization-notes` for Lemma 2.
-/

public section

namespace Papers.arxiv_0807_1620

open Equiv Equiv.Perm SimpleGraph
open scoped symmDiff

/-! ### 1. Generalized Embedding Schemes, Two-Sided Cycles, and Gauge Switching -/

section EmbeddingScheme

variable {V : Type*}

/-- Product of `ℤˣ`-valued edge signatures over a finite set of edges. -/
def edgeFinsetSign (sig : Sym2 V → ℤˣ) (s : Finset (Sym2 V)) : ℤˣ :=
  s.prod sig

lemma edgeFinsetSign_def (sig : Sym2 V → ℤˣ) (s : Finset (Sym2 V)) :
    edgeFinsetSign sig s = s.prod sig := by rfl

@[simp, grind =]
lemma edgeFinsetSign_empty (sig : Sym2 V → ℤˣ) : edgeFinsetSign sig ∅ = 1 :=
  Finset.prod_empty

@[simp, grind =]
lemma edgeFinsetSign_insert [DecidableEq V] (sig : Sym2 V → ℤˣ) {e : Sym2 V}
    {s : Finset (Sym2 V)} (he : e ∉ s) :
    edgeFinsetSign sig (insert e s) = sig e * edgeFinsetSign sig s :=
  Finset.prod_insert he

@[simp, grind =]
lemma edgeFinsetSign_singleton (sig : Sym2 V → ℤˣ) (e : Sym2 V) :
    edgeFinsetSign sig {e} = sig e :=
  Finset.prod_singleton sig e

/-- Signature product of a symmetric difference `s ∆ t` equals the product of the signature
products of `s` and `t`. -/
@[simp, grind =]
theorem edgeFinsetSign_symmDiff [DecidableEq V] (sig : Sym2 V → ℤˣ)
    (s t : Finset (Sym2 V)) :
    edgeFinsetSign sig (s ∆ t) = edgeFinsetSign sig s * edgeFinsetSign sig t := by
  rw [edgeFinsetSign_def, edgeFinsetSign_def, edgeFinsetSign_def, symmDiff_def]
  have hdisj : Disjoint (s \ t) (t \ s) := disjoint_sdiff_sdiff
  rw [Finset.prod_union hdisj]
  have hs : s = (s \ t) ∪ (s ∩ t) := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have ht : t = (t \ s) ∪ (s ∩ t) := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hds : Disjoint (s \ t) (s ∩ t) := Finset.disjoint_left.mpr fun e h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdt : Disjoint (t \ s) (s ∩ t) := Finset.disjoint_left.mpr fun e h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  conv_rhs => lhs; rw [hs, Finset.prod_union hds]
  conv_rhs => rhs; rw [ht, Finset.prod_union hdt]
  have hsq : (s ∩ t).prod sig * (s ∩ t).prod sig = 1 := Int.units_mul_self _
  calc (s \ t).prod sig * (t \ s).prod sig
      = (s \ t).prod sig * (t \ s).prod sig * ((s ∩ t).prod sig * (s ∩ t).prod sig) := by
          rw [hsq, mul_one]
    _ = (s \ t).prod sig * (s ∩ t).prod sig * ((t \ s).prod sig * (s ∩ t).prod sig) := by
          ac_rfl

/-- Product of `ℤˣ`-valued edge signatures along a walk's edge list. -/
def walkSign {G : SimpleGraph V} (sig : Sym2 V → ℤˣ) {u v : V} (p : G.Walk u v) : ℤˣ :=
  (p.edges.map sig).prod

lemma walkSign_def {G : SimpleGraph V} (sig : Sym2 V → ℤˣ) {u v : V} (p : G.Walk u v) :
    walkSign sig p = (p.edges.map sig).prod := by rfl

@[simp, grind =]
lemma walkSign_nil {G : SimpleGraph V} (sig : Sym2 V → ℤˣ) (u : V) :
    walkSign sig (Walk.nil : G.Walk u u) = 1 := by rfl

@[simp, grind =]
lemma walkSign_cons {G : SimpleGraph V} (sig : Sym2 V → ℤˣ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkSign sig (Walk.cons h p) = sig s(u, v) * walkSign sig p := by rfl

@[simp, grind =]
lemma walkSign_append {G : SimpleGraph V} (sig : Sym2 V → ℤˣ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkSign sig (p.append q) = walkSign sig p * walkSign sig q := by
  simp [walkSign_def]

@[simp, grind =]
lemma walkSign_reverse {G : SimpleGraph V} (sig : Sym2 V → ℤˣ) {u v : V} (p : G.Walk u v) :
    walkSign sig p.reverse = walkSign sig p := by
  induction p with
  | nil => rfl
  | @cons x y _ _ q ih =>
    simp only [Walk.reverse_cons, walkSign_append, walkSign_cons, walkSign_nil, one_mul,
      Sym2.eq_swap (a := y) (b := x), ih, mul_comm]

lemma walkSign_eq_edgeFinsetSign_of_isTrail [DecidableEq V] {G : SimpleGraph V}
    (sig : Sym2 V → ℤˣ) {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    walkSign sig p = edgeFinsetSign sig p.edges.toFinset := by
  rw [walkSign_def, edgeFinsetSign_def, List.prod_toFinset sig hp.edges_nodup]

/-- A **generalized embedding scheme** $\Pi = (\pi, \lambda)$ on a simple graph `G`: a rotation
system `rot : Perm G.Dart` satisfying `G.IsGraphRotation rot` (cyclically ordering incident darts
at each vertex) together with an edge signature `sig : Sym2 V → ℤˣ` assigning `±1` to edges. -/
@[ext]
structure GeneralizedEmbeddingScheme (G : SimpleGraph V) where
  /-- Local cyclic ordering (rotation) of incident darts at each vertex. -/
  rot : Perm G.Dart
  /-- Witness that `rot` partitions `G.Dart` by source vertex. -/
  isGraphRotation : G.IsGraphRotation rot
  /-- Edge signature `λ : E(G) → {-1, +1}` (totalized to `Sym2 V → ℤˣ`). -/
  sig : Sym2 V → ℤˣ

/-- A finite edge set `s` is **$\Pi$-twosided** under a generalized embedding scheme `scheme` if
the product of edge signatures along `s` equals `+1` (equivalently, `s` contains an even number of
edges with negative signature `-1`). -/
def GeneralizedEmbeddingScheme.IsTwosidedEdgeSet {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (s : Finset (Sym2 V)) : Prop :=
  edgeFinsetSign scheme.sig s = 1

lemma GeneralizedEmbeddingScheme.isTwosidedEdgeSet_def {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (s : Finset (Sym2 V)) :
    scheme.IsTwosidedEdgeSet s = (edgeFinsetSign scheme.sig s = 1) := by rfl

@[simp, grind =]
lemma GeneralizedEmbeddingScheme.isTwosidedEdgeSet_iff {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (s : Finset (Sym2 V)) :
    scheme.IsTwosidedEdgeSet s ↔ edgeFinsetSign scheme.sig s = 1 := by rfl

theorem GeneralizedEmbeddingScheme.isTwosidedEdgeSet_symmDiff [DecidableEq V]
    {G : SimpleGraph V} (scheme : GeneralizedEmbeddingScheme G) (s t : Finset (Sym2 V)) :
    scheme.IsTwosidedEdgeSet (s ∆ t) ↔
      (scheme.IsTwosidedEdgeSet s ↔ scheme.IsTwosidedEdgeSet t) := by
  simp only [isTwosidedEdgeSet_iff, edgeFinsetSign_symmDiff]
  rcases Int.units_eq_one_or (edgeFinsetSign scheme.sig s) with hs | hs <;>
    rcases Int.units_eq_one_or (edgeFinsetSign scheme.sig t) with ht | ht <;> simp [hs, ht]

/-- An unoriented simple cycle `γ` is **$\Pi$-twosided** if its edge set has total signature `+1`
(an even number of `-1` edges). -/
def GeneralizedEmbeddingScheme.IsTwosided {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (γ : SimpleCycle G) : Prop :=
  scheme.IsTwosidedEdgeSet γ.edges

lemma GeneralizedEmbeddingScheme.isTwosided_def {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (γ : SimpleCycle G) :
    scheme.IsTwosided γ = scheme.IsTwosidedEdgeSet γ.edges := by rfl

@[simp, grind =]
lemma GeneralizedEmbeddingScheme.isTwosided_iff {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (γ : SimpleCycle G) :
    scheme.IsTwosided γ ↔ edgeFinsetSign scheme.sig γ.edges = 1 := by rfl

/-- An unoriented simple cycle `γ` is **$\Pi$-onesided** if it is not $\Pi$-twosided (it contains
an odd number of negative-signature edges, so its edge signature product is `-1`). -/
def GeneralizedEmbeddingScheme.IsOnesided {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (γ : SimpleCycle G) : Prop :=
  ¬ scheme.IsTwosided γ

lemma GeneralizedEmbeddingScheme.isOnesided_def {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (γ : SimpleCycle G) :
    scheme.IsOnesided γ = ¬ scheme.IsTwosided γ := by rfl

@[simp, grind =]
lemma GeneralizedEmbeddingScheme.isOnesided_iff {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (γ : SimpleCycle G) :
    scheme.IsOnesided γ ↔ edgeFinsetSign scheme.sig γ.edges = -1 := by
  rw [GeneralizedEmbeddingScheme.isOnesided_def, GeneralizedEmbeddingScheme.isTwosided_iff]
  rcases Int.units_eq_one_or (edgeFinsetSign scheme.sig γ.edges) with h | h <;> simp [h]

/-- Equivalence between `scheme.IsTwosidedEdgeSet s` and having an even number of `-1` edges in
`s`. -/
theorem GeneralizedEmbeddingScheme.isTwosidedEdgeSet_iff_even_neg
    {G : SimpleGraph V} (scheme : GeneralizedEmbeddingScheme G) (s : Finset (Sym2 V)) :
    scheme.IsTwosidedEdgeSet s ↔ Even (s.filter fun e ↦ scheme.sig e = -1).card := by
  classical
  rw [isTwosidedEdgeSet_iff, edgeFinsetSign_def]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.filter_insert]
    rcases Int.units_eq_one_or (scheme.sig a) with h1 | h1
    · simp [h1, ih]
    · have haflt : a ∉ s.filter fun e ↦ scheme.sig e = -1 := by simp [Finset.mem_filter, ha]
      simp only [h1, neg_one_mul, ↓reduceIte, Finset.card_insert_of_notMem haflt]
      rcases Int.units_eq_one_or (s.prod scheme.sig) with hs | hs
      · have hev : Even (s.filter fun e ↦ scheme.sig e = -1).card := ih.mp (by rw [hs])
        constructor
        · intro h; exfalso; rw [hs] at h; exact absurd h (by decide)
        · intro h; exfalso; exact (Nat.even_add_one.mp h) hev
      · have hn : ¬ Even (s.filter fun e ↦ scheme.sig e = -1).card := by
          intro h; have h1' := ih.mpr h; rw [hs] at h1'; exact absurd h1' (by decide)
        constructor
        · intro _; exact Nat.even_add_one.mpr hn
        · intro _; rw [hs, neg_neg]

/-- Local vertex switch of a rotation system at `v`: inverts the cyclic permutation on darts
starting at `v` and leaves all other vertices' rotations unchanged. -/
def localSwitchRot {G : SimpleGraph V} (rot : Perm G.Dart) (hrot : G.IsGraphRotation rot)
    (v : V) [DecidableEq V] : Perm G.Dart where
  toFun d := if d.fst = v then rot⁻¹ d else rot d
  invFun d := if d.fst = v then rot d else rot⁻¹ d
  left_inv d := by
    by_cases h : d.fst = v
    · have hf : (rot⁻¹ d).fst = v := (hrot.fst_inv_apply d).trans h
      simp only [h, ↓reduceIte, hf]
      exact Equiv.apply_symm_apply rot d
    · have hf : (rot d).fst ≠ v := by rwa [hrot.fst_apply]
      simp only [h, ↓reduceIte, hf]
      exact Equiv.symm_apply_apply rot d
  right_inv d := by
    by_cases h : d.fst = v
    · have hf : (rot d).fst = v := (hrot.fst_apply d).trans h
      simp only [h, ↓reduceIte, hf]
      exact Equiv.symm_apply_apply rot d
    · have hf : (rot⁻¹ d).fst ≠ v := by rwa [hrot.fst_inv_apply]
      simp only [h, ↓reduceIte, hf]
      exact Equiv.apply_symm_apply rot d

@[simp, grind =]
lemma localSwitchRot_apply {G : SimpleGraph V} (rot : Perm G.Dart)
    (hrot : G.IsGraphRotation rot) (v : V) [DecidableEq V] (d : G.Dart) :
    localSwitchRot rot hrot v d = if d.fst = v then rot⁻¹ d else rot d := by rfl

private lemma localSwitchRot_inv_apply {G : SimpleGraph V} (rot : Perm G.Dart)
    (hrot : G.IsGraphRotation rot) (v : V) [DecidableEq V] (d : G.Dart) :
    (localSwitchRot rot hrot v)⁻¹ d = if d.fst = v then rot d else rot⁻¹ d := rfl

private lemma localSwitchRot_zpow {G : SimpleGraph V} (rot : Perm G.Dart)
    (hrot : G.IsGraphRotation rot) (v : V) [DecidableEq V] (k : ℤ) (d : G.Dart) :
    (localSwitchRot rot hrot v ^ k) d = if d.fst = v then (rot ^ (-k)) d else (rot ^ k) d := by
  refine Int.induction_on k ?_ ?_ ?_
  · simp
  · intro n ih
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih]
    by_cases h : d.fst = v
    · have hf : ((rot ^ (-(n : ℤ))) d).fst = v := by
        simpa [h] using (hrot ((rot ^ (-(n : ℤ))) d) d).mp ⟨(n : ℤ), by
          rw [← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]⟩
      simp only [h, ↓reduceIte, localSwitchRot_apply, hf]
      nth_rw 1 [← zpow_neg_one rot]
      rw [← Perm.mul_apply, ← zpow_add]
      congr 2; omega
    · have hf : ((rot ^ (n : ℤ)) d).fst ≠ v := by
        have h' := (hrot ((rot ^ (n : ℤ)) d) d).mp ⟨-(n : ℤ), by
          rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩
        rw [h']; exact h
      simp only [h, ↓reduceIte, localSwitchRot_apply, hf]
      nth_rw 1 [← zpow_one rot]
      rw [← Perm.mul_apply, ← zpow_add, add_comm]
  · intro n ih
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, ih]
    by_cases h : d.fst = v
    · have hf : ((rot ^ (n : ℤ)) d).fst = v := by
        simpa [h] using (hrot ((rot ^ (n : ℤ)) d) d).mp ⟨-(n : ℤ), by
          rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩
      simp only [h, ↓reduceIte, localSwitchRot_inv_apply, neg_neg, hf]
      nth_rw 1 [← zpow_one rot]
      rw [← Perm.mul_apply, ← zpow_add]
      congr 2; omega
    · have hf : ((rot ^ (-(n : ℤ))) d).fst ≠ v := by
        have h' := (hrot ((rot ^ (-(n : ℤ))) d) d).mp ⟨(n : ℤ), by
          rw [← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]⟩
        rw [h']; exact h
      simp only [h, ↓reduceIte, localSwitchRot_inv_apply, hf]
      nth_rw 1 [← zpow_neg_one rot]
      rw [← Perm.mul_apply, ← zpow_add]

lemma isGraphRotation_localSwitchRot {G : SimpleGraph V} (rot : Perm G.Dart)
    (hrot : G.IsGraphRotation rot) (v : V) [DecidableEq V] :
    G.IsGraphRotation (localSwitchRot rot hrot v) := by
  intro d₁ d₂
  constructor
  · rintro ⟨k, hk⟩
    rw [localSwitchRot_zpow] at hk
    by_cases h : d₁.fst = v
    · simp only [h, ↓reduceIte] at hk
      exact (hrot d₁ d₂).mp ⟨-k, hk⟩
    · simp only [h, ↓reduceIte] at hk
      exact (hrot d₁ d₂).mp ⟨k, hk⟩
  · intro hfst
    obtain ⟨k, hk⟩ := (hrot d₁ d₂).mpr hfst
    by_cases h : d₁.fst = v
    · refine ⟨-k, ?_⟩
      simp only [localSwitchRot_zpow, h, ↓reduceIte, neg_neg]
      exact hk
    · refine ⟨k, ?_⟩
      simp only [localSwitchRot_zpow, h, ↓reduceIte]
      exact hk

/-- Local vertex switch of a generalized embedding scheme `scheme` at vertex `v`: reverses the
clockwise rotation around `v` (`rot⁻¹`) and negates the edge signature on all edges incident to
`v`. -/
def GeneralizedEmbeddingScheme.localSwitch {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (v : V) [DecidableEq V] :
    GeneralizedEmbeddingScheme G where
  rot := localSwitchRot scheme.rot scheme.isGraphRotation v
  isGraphRotation := isGraphRotation_localSwitchRot scheme.rot scheme.isGraphRotation v
  sig e := if v ∈ e then -scheme.sig e else scheme.sig e

lemma GeneralizedEmbeddingScheme.localSwitch_sig {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (v : V) [DecidableEq V] (e : Sym2 V) :
    (scheme.localSwitch v).sig e = if v ∈ e then -scheme.sig e else scheme.sig e := by rfl

/-- Local vertex switching preserves the $\Pi$-twosidedness of every simple cycle `γ`. -/
theorem GeneralizedEmbeddingScheme.isTwosided_localSwitch_iff [DecidableEq V]
    {G : SimpleGraph V} (scheme : GeneralizedEmbeddingScheme G) (v : V) (γ : SimpleCycle G) :
    (scheme.localSwitch v).IsTwosided γ ↔ scheme.IsTwosided γ := by
  rw [isTwosided_iff, isTwosided_iff, edgeFinsetSign_def, edgeFinsetSign_def]
  have hprod : γ.edges.prod (scheme.localSwitch v).sig =
      (-1 : ℤˣ) ^ (γ.edges.filter fun e ↦ v ∈ e).card * γ.edges.prod scheme.sig := by
    have hsplit : (γ.edges.prod fun e ↦ if v ∈ e then (-1 : ℤˣ) else 1) =
        (-1 : ℤˣ) ^ (γ.edges.filter fun e ↦ v ∈ e).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not γ.edges (fun e ↦ v ∈ e)]
      have h1 : (γ.edges.filter (fun e ↦ v ∈ e)).prod
          (fun e ↦ if v ∈ e then (-1 : ℤˣ) else 1) =
          (-1 : ℤˣ) ^ (γ.edges.filter fun e ↦ v ∈ e).card := by
        rw [← Finset.prod_const (-1 : ℤˣ)]
        exact Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
      have h2 : (γ.edges.filter (fun e ↦ ¬ v ∈ e)).prod
          (fun e ↦ if v ∈ e then (-1 : ℤˣ) else 1) = 1 := by
        rw [← Finset.prod_const_one (s := γ.edges.filter fun e ↦ ¬ v ∈ e)]
        exact Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
      rw [h1, h2, mul_one]
    have hcongr : γ.edges.prod (scheme.localSwitch v).sig =
        γ.edges.prod (fun e ↦ (if v ∈ e then (-1 : ℤˣ) else 1) * scheme.sig e) :=
      Finset.prod_congr rfl fun e _ ↦ by
        rw [localSwitch_sig]; split_ifs <;> simp
    rw [hcongr, Finset.prod_mul_distrib, hsplit]
  rw [hprod]
  by_cases hv : ∃ e ∈ γ.edges, v ∈ e
  · have hcard : (γ.edges.filter fun e ↦ v ∈ e).card = 2 := γ.card_edges_incident_of_mem hv
    rw [hcard]
    simp
  · have hflt : (γ.edges.filter fun e ↦ v ∈ e) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun he hve ↦ hv ⟨e, he, hve⟩
    rw [hflt, Finset.card_empty, pow_zero, one_mul]

/-- Local vertex switching preserves $\Pi$-onesidedness of every simple cycle `γ`. -/
theorem GeneralizedEmbeddingScheme.isOnesided_localSwitch_iff [DecidableEq V]
    {G : SimpleGraph V} (scheme : GeneralizedEmbeddingScheme G) (v : V) (γ : SimpleCycle G) :
    (scheme.localSwitch v).IsOnesided γ ↔ scheme.IsOnesided γ := by
  rw [isOnesided_def, isOnesided_def, isTwosided_localSwitch_iff]

/-- Two generalized embedding schemes `scheme₁, scheme₂` on `G` are **equivalent**
(`EmbeddingSchemeEquiv`) if `scheme₂` can be obtained from `scheme₁` by a finite sequence of
local vertex switches. -/
def EmbeddingSchemeEquiv {G : SimpleGraph V} [DecidableEq V]
    (scheme₁ scheme₂ : GeneralizedEmbeddingScheme G) : Prop :=
  Relation.ReflTransGen
    (fun P Q : GeneralizedEmbeddingScheme G ↦ ∃ v : V, Q = P.localSwitch v)
    scheme₁ scheme₂

lemma embeddingSchemeEquiv_refl {G : SimpleGraph V} [DecidableEq V]
    (scheme : GeneralizedEmbeddingScheme G) : EmbeddingSchemeEquiv scheme scheme :=
  Relation.ReflTransGen.refl

lemma embeddingSchemeEquiv_trans {G : SimpleGraph V} [DecidableEq V]
    {scheme₁ scheme₂ scheme₃ : GeneralizedEmbeddingScheme G}
    (h₁₂ : EmbeddingSchemeEquiv scheme₁ scheme₂)
    (h₂₃ : EmbeddingSchemeEquiv scheme₂ scheme₃) :
    EmbeddingSchemeEquiv scheme₁ scheme₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Equivalent embedding schemes have the exact same $\Pi$-twosided simple cycles. -/
theorem EmbeddingSchemeEquiv.isTwosided_iff {G : SimpleGraph V} [DecidableEq V]
    {scheme₁ scheme₂ : GeneralizedEmbeddingScheme G}
    (heq : EmbeddingSchemeEquiv scheme₁ scheme₂) (γ : SimpleCycle G) :
    scheme₁.IsTwosided γ ↔ scheme₂.IsTwosided γ := by
  induction heq with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨v, rfl⟩ := hstep
    exact ih.trans (GeneralizedEmbeddingScheme.isTwosided_localSwitch_iff _ v γ).symm

/-- Equivalent embedding schemes have the exact same $\Pi$-onesided simple cycles. -/
theorem EmbeddingSchemeEquiv.isOnesided_iff {G : SimpleGraph V} [DecidableEq V]
    {scheme₁ scheme₂ : GeneralizedEmbeddingScheme G}
    (heq : EmbeddingSchemeEquiv scheme₁ scheme₂) (γ : SimpleCycle G) :
    scheme₁.IsOnesided γ ↔ scheme₂.IsOnesided γ := by
  rw [GeneralizedEmbeddingScheme.isOnesided_def, GeneralizedEmbeddingScheme.isOnesided_def,
    heq.isTwosided_iff]

private lemma exists_switch_finset [DecidableEq V] {G : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (S : Finset V) :
    ∃ scheme' : GeneralizedEmbeddingScheme G, EmbeddingSchemeEquiv scheme scheme' ∧
      ∀ e : Sym2 V, ¬ e.IsDiag →
        scheme'.sig e = scheme.sig e * ∏ v ∈ S, if v ∈ e then (-1 : ℤˣ) else 1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨scheme, embeddingSchemeEquiv_refl scheme, fun e _ ↦ by simp⟩
  | @insert a S ha ih =>
    obtain ⟨scheme₁, heq₁, hsig₁⟩ := ih
    refine ⟨scheme₁.localSwitch a, Relation.ReflTransGen.tail heq₁ ⟨a, rfl⟩, fun e hdiag ↦ ?_⟩
    rw [GeneralizedEmbeddingScheme.localSwitch_sig, hsig₁ e hdiag, Finset.prod_insert ha]
    split_ifs <;> simp

/-- **Spanning-Tree Signature Gauge Normalization**: for any generalized embedding scheme `scheme`
on a finite graph `G` and any spanning tree `T ≤ G` (`hT : T.IsTree`), there exists an equivalent
embedding scheme `scheme'` assigning signature `+1` to every edge of `T`. -/
theorem gaugeNormalization [Finite V] [DecidableEq V] {G T : SimpleGraph V}
    (scheme : GeneralizedEmbeddingScheme G) (hT : T.IsTree) :
    ∃ scheme' : GeneralizedEmbeddingScheme G,
      EmbeddingSchemeEquiv scheme scheme' ∧ ∀ e ∈ T.edgeSet, scheme'.sig e = 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨r⟩ := hT.nonempty
  let pot : V → ℤˣ := fun v ↦ walkSign scheme.sig (hT.uniquePath r v)
  let S : Finset V := Finset.univ.filter fun v ↦ pot v = -1
  obtain ⟨scheme', heq, hsig⟩ := exists_switch_finset scheme S
  refine ⟨scheme', heq, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : T.Adj u v := he
    have hne : u ≠ v := hadj.ne
    have hdiag : ¬ s(u, v).IsDiag := Sym2.mk_isDiag_iff.not.mpr hne
    rw [hsig s(u, v) hdiag]
    have hprod_S : (∏ w ∈ S, if w ∈ s(u, v) then (-1 : ℤˣ) else 1) =
        (if u ∈ S then (-1 : ℤˣ) else 1) * (if v ∈ S then (-1 : ℤˣ) else 1) := by
      have hpair : ∀ w ∈ S,
          (if w ∈ s(u, v) then (-1 : ℤˣ) else 1) =
          (if w = u then (-1 : ℤˣ) else 1) * (if w = v then (-1 : ℤˣ) else 1) := fun w _ ↦ by
        simp only [Sym2.mem_iff]
        by_cases hwu : w = u
        · subst hwu; simp [hne]
        · by_cases hwv : w = v
          · subst hwv; simp [hne.symm]
          · simp [hwu, hwv]
      rw [Finset.prod_congr rfl hpair, Finset.prod_mul_distrib]
      congr 1 <;> simp [Finset.prod_ite_eq']
    have hpot_edge : pot u * pot v = scheme.sig s(u, v) := by
      dsimp only [pot]
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hc | hc
      · have hp : (hT.uniquePath r u).concat hadj = hT.uniquePath r v := by
          refine hT.uniquePath_eq_of_isPath (p := (hT.uniquePath r u).concat hadj) ?_
          rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
          refine ⟨?_, (hT.uniquePath_isPath r u).support_nodup⟩
          intro hmem
          have hle := hT.vertexLength_le_of_isAncestor ((hT.isAncestor_def r v u).mpr hmem)
          have hchild := hc.vertexLength_eq
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle hchild
          omega
        rw [← hp, Walk.concat_eq_append, walkSign_append, walkSign_cons, walkSign_nil, mul_one]
        have hsq : walkSign scheme.sig (hT.uniquePath r u) *
            walkSign scheme.sig (hT.uniquePath r u) = 1 := Int.units_mul_self _
        calc walkSign scheme.sig (hT.uniquePath r u) *
              (walkSign scheme.sig (hT.uniquePath r u) * scheme.sig s(u, v))
            = (walkSign scheme.sig (hT.uniquePath r u) *
                walkSign scheme.sig (hT.uniquePath r u)) * scheme.sig s(u, v) := by ac_rfl
          _ = scheme.sig s(u, v) := by rw [hsq, one_mul]
      · have hp : (hT.uniquePath r v).concat hadj.symm = hT.uniquePath r u := by
          refine hT.uniquePath_eq_of_isPath (p := (hT.uniquePath r v).concat hadj.symm) ?_
          rw [Walk.isPath_def, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
          refine ⟨?_, (hT.uniquePath_isPath r v).support_nodup⟩
          intro hmem
          have hle := hT.vertexLength_le_of_isAncestor ((hT.isAncestor_def r u v).mpr hmem)
          have hchild := hc.vertexLength_eq
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle hchild
          omega
        rw [← hp, Walk.concat_eq_append, walkSign_append, walkSign_cons, walkSign_nil, mul_one,
          Sym2.eq_swap]
        have hsq : walkSign scheme.sig (hT.uniquePath r v) *
            walkSign scheme.sig (hT.uniquePath r v) = 1 := Int.units_mul_self _
        calc (walkSign scheme.sig (hT.uniquePath r v) * scheme.sig s(u, v)) *
              walkSign scheme.sig (hT.uniquePath r v)
            = (walkSign scheme.sig (hT.uniquePath r v) *
                walkSign scheme.sig (hT.uniquePath r v)) * scheme.sig s(u, v) := by ac_rfl
          _ = scheme.sig s(u, v) := by rw [hsq, one_mul]
    have hif_u : (if u ∈ S then (-1 : ℤˣ) else 1) = pot u := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Int.units_eq_one_or (pot u) with h1 | h1 <;> simp [h1]
    have hif_v : (if v ∈ S then (-1 : ℤˣ) else 1) = pot v := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Int.units_eq_one_or (pot v) with h1 | h1 <;> simp [h1]
    rw [hprod_S, hif_u, hif_v, hpot_edge, Int.units_mul_self]

end EmbeddingScheme

/-! ### 2. BFS Spanning Trees and Fundamental Cycle Families -/

section BfsAndCycleFamilies

variable {V : Type*}

/-- A subgraph `T` is a **breadth-first-search (BFS) spanning tree** of `G` rooted at `x` if
`T ≤ G`, `T` is a tree, and `T` preserves graph distances from `x` (`T.dist x v = G.dist x v` for
all `v : V`). -/
def IsBfsTree (G : SimpleGraph V) (x : V) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ v : V, T.dist x v = G.dist x v

lemma isBfsTree_def (G : SimpleGraph V) (x : V) (T : SimpleGraph V) :
    IsBfsTree G x T = (T ≤ G ∧ T.IsTree ∧ ∀ v : V, T.dist x v = G.dist x v) := by rfl

@[simp, grind =]
lemma isBfsTree_iff (G : SimpleGraph V) (x : V) (T : SimpleGraph V) :
    IsBfsTree G x T ↔ T ≤ G ∧ T.IsTree ∧ ∀ v : V, T.dist x v = G.dist x v := by rfl

lemma IsBfsTree.le {G : SimpleGraph V} {x : V} {T : SimpleGraph V} (h : IsBfsTree G x T) :
    T ≤ G := h.1

lemma IsBfsTree.isTree {G : SimpleGraph V} {x : V} {T : SimpleGraph V} (h : IsBfsTree G x T) :
    T.IsTree := h.2.1

lemma IsBfsTree.dist_eq {G : SimpleGraph V} {x : V} {T : SimpleGraph V} (h : IsBfsTree G x T)
    (v : V) : T.dist x v = G.dist x v := h.2.2 v

private lemma exists_adj_dist_pred_of_ne {G : SimpleGraph V} (hG : G.Connected) {x v : V}
    (hv : v ≠ x) : ∃ u : V, G.Adj u v ∧ G.dist x u + 1 = G.dist x v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x v
  cases hrev : p.reverse with
  | nil =>
    exfalso
    have hlen : p.length = 0 := by rw [← Walk.length_reverse, hrev, Walk.length_nil]
    exact hv (Walk.eq_of_length_eq_zero hlen).symm
  | @cons _ u _ hadj q =>
    have hlen : q.length + 1 = G.dist x v := by
      have := congrArg Walk.length hrev
      rw [Walk.length_reverse, hp, Walk.length_cons] at this
      exact this.symm
    have hle : G.dist x u ≤ q.length := by
      simpa using G.dist_le q.reverse
    have htri : G.dist x v ≤ G.dist x u + 1 := by
      have h1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      calc G.dist x v ≤ G.dist x u + G.dist u v := hG.dist_triangle
        _ = G.dist x u + 1 := by rw [h1]
    exact ⟨u, hadj.symm, by omega⟩

/-- Every connected simple graph admits a BFS spanning tree rooted at any vertex `x`. -/
theorem exists_isBfsTree {G : SimpleGraph V} (hG : G.Connected) (x : V) :
    ∃ T : SimpleGraph V, IsBfsTree G x T := by
  classical
  choose par hpar_adj hpar_dist using fun v (hv : v ≠ x) ↦ exists_adj_dist_pred_of_ne hG hv
  let p : V → V := fun v ↦ if hv : v = x then x else par v hv
  have hp_dist : ∀ {v : V}, v ≠ x → G.dist x (p v) + 1 = G.dist x v := fun {v} hv ↦ by
    dsimp only [p]; split_ifs with h
    · exact (hv h).elim
    · exact hpar_dist v hv
  let T : SimpleGraph V :=
    { Adj := fun u v ↦ (u ≠ x ∧ p u = v) ∨ (v ≠ x ∧ p v = u)
      symm := ⟨fun _ _ h ↦ by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩
      loopless := ⟨fun v h ↦ by
        rcases h with ⟨hv, hpeq⟩ | ⟨hv, hpeq⟩
        · have hd := hp_dist hv; rw [hpeq] at hd; omega
        · have hd := hp_dist hv; rw [hpeq] at hd; omega⟩ }
  have hTG : T ≤ G := fun u v h ↦ by
    rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · have hadj : G.Adj (p u) u := by
        dsimp only [p]; split_ifs with h0
        · exact (hu h0).elim
        · exact hpar_adj u hu
      exact hadj.symm
    · dsimp only [p]; split_ifs with h0
      · exact (hv h0).elim
      · exact hpar_adj v hv
  have hT_dist_diff : ∀ {u v : V}, T.Adj u v →
      (G.dist x u + 1 = G.dist x v ∧ u = p v ∧ v ≠ x) ∨
      (G.dist x v + 1 = G.dist x u ∧ v = p u ∧ u ≠ x) := fun {u v} h ↦ by
    rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact Or.inr ⟨hp_dist hu, rfl, hu⟩
    · exact Or.inl ⟨hp_dist hv, rfl, hv⟩
  have hT_reach : ∀ n : ℕ, ∀ v : V, G.dist x v = n →
      ∃ w : T.Walk x v, w.length = G.dist x v := by
    intro n
    induction n with
    | zero =>
      intro v h0
      have hvx : v = x := ((hG.dist_eq_zero_iff (u := x) (v := v)).mp h0).symm
      subst hvx
      exact ⟨.nil, by simp⟩
    | succ k ih =>
      intro v hk
      have hvx : v ≠ x := fun h ↦ by subst h; simp at hk
      obtain ⟨w, hwlen⟩ := ih (p v) (by have := hp_dist hvx; omega)
      have hTadj : T.Adj (p v) v := Or.inr ⟨hvx, rfl⟩
      exact ⟨w.concat hTadj, by rw [Walk.length_concat, hwlen, hp_dist hvx]⟩
  have hT_conn : T.Connected := by
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨x⟩ }
    obtain ⟨w₁, _⟩ := hT_reach (G.dist x u) u rfl
    obtain ⟨w₂, _⟩ := hT_reach (G.dist x v) v rfl
    exact w₁.reverse.reachable.trans w₂.reachable
  have hT_acyclic : T.IsAcyclic := by
    intro v c hc
    have hs_ne : c.support.toFinset.Nonempty :=
      ⟨v, List.mem_toFinset.mpr (Walk.start_mem_support c)⟩
    obtain ⟨m, hm_mem, hm_max⟩ := c.support.toFinset.exists_max_image (G.dist x) hs_ne
    have hmc : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' := c.rotate m hmc
    have hc' : c'.IsCycle := hc.rotate hmc
    have hc'_cp := hc'
    cases hc'_w : c' with
    | nil => exact hc'_cp.ne_nil hc'_w
    | @cons _ a _ h1 q =>
      rw [hc'_w] at hc'
      rcases (Walk.cons_isCycle_iff q h1).mp hc' with ⟨hq, hnot⟩
      cases hqr : q.reverse with
      | nil => exact h1.ne rfl
      | @cons _ b _ h2 r =>
        have h2' : T.Adj b m := h2.symm
        have ham : a ∈ c.support := by
          have ha' : a ∈ (Walk.cons h1 q).support := by simp
          rw [← hc'_w] at ha'
          exact (Walk.mem_support_rotate_iff c m hmc).mp ha'
        have hbm : b ∈ c.support := by
          have hb_rev : b ∈ q.reverse.support := by rw [hqr]; simp
          have hb_q : b ∈ q.support := by simpa [Walk.support_reverse] using hb_rev
          have hb' : b ∈ (Walk.cons h1 q).support := by
            rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hb_q
          rw [← hc'_w] at hb'
          exact (Walk.mem_support_rotate_iff c m hmc).mp hb'
        have hda : G.dist x a ≤ G.dist x m := hm_max a (List.mem_toFinset.mpr ham)
        have hdb : G.dist x b ≤ G.dist x m := hm_max b (List.mem_toFinset.mpr hbm)
        rcases hT_dist_diff h1 with ⟨_, _, _⟩ | ⟨_, h1eq, _⟩
        · omega
        · rcases hT_dist_diff h2' with ⟨_, h2eq, _⟩ | ⟨_, _, _⟩
          · have hab : a = b := h1eq.trans h2eq.symm
            subst hab
            have hmem_q : s(m, a) ∈ q.edges := by
              have hmem_rev : s(a, m) ∈ q.reverse.edges := by rw [hqr]; simp
              rw [Walk.edges_reverse, List.mem_reverse] at hmem_rev
              simpa [Sym2.eq_swap] using hmem_rev
            exact hnot hmem_q
          · omega
  refine ⟨T, hTG, ⟨hT_conn, hT_acyclic⟩, fun v ↦ ?_⟩
  apply le_antisymm
  · obtain ⟨w, hw⟩ := hT_reach (G.dist x v) v rfl
    exact (T.dist_le w).trans_eq hw
  · obtain ⟨w, hw⟩ := hT_conn.exists_walk_length_eq_dist x v
    exact (G.dist_le (w.mapLe hTG)).trans_eq (by simpa using hw)

/-- Existence of a full BFS spanning-tree family `T : V → SimpleGraph V` on a connected graph. -/
theorem exists_isBfsTree_family {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : V → SimpleGraph V, ∀ x : V, IsBfsTree G x (T x) := by
  classical
  choose T hT using fun x : V ↦ exists_isBfsTree hG x
  exact ⟨T, hT⟩

/-- The canonical unoriented **fundamental cycle** $C(T, e)$ of a co-tree chord
`e ∈ (G.coTree T).edgeSet` relative to a spanning tree `T ≤ G`. -/
noncomputable def fundamentalSimpleCycle (G : SimpleGraph V) {T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) (e : Sym2 V) (he : e ∈ (G.coTree T).edgeSet) :
    SimpleCycle G :=
  let hc : (G.coTree T).Adj e.out.1 e.out.2 := by
    rwa [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
  SimpleCycle.ofWalk (SimpleGraph.fundamentalCycle hTG hT hc)
    (SimpleGraph.fundamentalCycle_isCycle hTG hT hc)

@[simp, grind =]
theorem mem_edges_fundamentalSimpleCycle_iff {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet) (e' : Sym2 V) :
    e' ∈ (fundamentalSimpleCycle G hTG hT e he).edges ↔
      e' = e ∨ e' ∈ (hT.uniquePath e.out.1 e.out.2).edges := by
  rw [fundamentalSimpleCycle, SimpleCycle.mem_edges_ofWalk_iff,
    SimpleGraph.mem_fundamentalCycle_edges_iff, Sym2.mk_fst_out_snd_out]

/-- The edge set of `fundamentalSimpleCycle` is symmetric in endpoint order: for any `u, v` with
`(G.coTree T).Adj u v`, its edges are `{s(u, v)}` together with `(hT.uniquePath u v).edges`. -/
theorem mem_edges_fundamentalSimpleCycle_mk_iff {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {u v : V} (hc : (G.coTree T).Adj u v) (e' : Sym2 V) :
    e' ∈ (fundamentalSimpleCycle G hTG hT s(u, v) ((G.coTree T).mem_edgeSet.mpr hc)).edges ↔
      e' = s(u, v) ∨ e' ∈ (hT.uniquePath u v).edges := by
  rw [mem_edges_fundamentalSimpleCycle_iff]
  have hout := Sym2.mk_fst_out_snd_out s(u, v)
  rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [← hT.uniquePath_reverse v u, h1, h2, Walk.edges_reverse, List.mem_reverse]

/-- Every edge of `fundamentalSimpleCycle G hTG hT e he` other than `e` belongs to `T.edgeSet`. -/
theorem mem_tree_of_mem_fundamentalSimpleCycle_ne {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet)
    {e' : Sym2 V} (hm : e' ∈ (fundamentalSimpleCycle G hTG hT e he).edges) (hne : e' ≠ e) :
    e' ∈ T.edgeSet := by
  rw [mem_edges_fundamentalSimpleCycle_iff] at hm
  exact (hT.uniquePath _ _).edges_subset_edgeSet (hm.resolve_left hne)

private lemma simpleCycle_eq_of_walk_snd_eq {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) (γ : SimpleCycle G) {e : Sym2 V}
    (he_co : e ∈ (G.coTree T).edgeSet)
    (hsub : ∀ e' ∈ γ.edges, e' ≠ e → e' ∈ T.edgeSet)
    (c : G.Walk e.out.1 e.out.1) (hc : c.IsCycle) (hγ : SimpleCycle.ofWalk c hc = γ)
    (hsnd : c.snd = e.out.2) :
    γ = fundamentalSimpleCycle G hTG hT e he_co := by
  classical
  have hc_cp := hc
  cases hcw : c with
  | nil => exact (hc_cp.ne_nil hcw).elim
  | @cons _ z _ hadj q =>
    have hz : z = e.out.2 := by simpa [hcw] using hsnd
    subst hz
    rcases (Walk.cons_isCycle_iff q hadj).mp (hcw ▸ hc_cp) with ⟨hq, hnot_q⟩
    have hq_T : ∀ e' ∈ q.edges, e' ∈ T.edgeSet := fun e' he' ↦ by
      refine hsub e' ?_ fun heq ↦ hnot_q ?_
      · rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff, hcw, Walk.edges_cons]
        exact List.mem_cons_of_mem _ he'
      · conv_rhs => rw [Sym2.mk_fst_out_snd_out, ← heq]
        exact he'
    let qT : T.Walk e.out.2 e.out.1 := q.transfer T fun e' he' ↦ hq_T e' he'
    have hqT_path : qT.IsPath := (Walk.isPath_transfer _).mpr hq
    have hqT_eq : qT = hT.uniquePath e.out.2 e.out.1 := hT.uniquePath_eq_of_isPath hqT_path
    have hq_edges : q.edges = (hT.uniquePath e.out.2 e.out.1).edges := by
      have h1 : q.edges = qT.edges := (Walk.edges_transfer _ _).symm
      rw [h1, hqT_eq]
    ext e'
    have hmem : e' ∈ γ.edges ↔ e' ∈ c.edges := by
      rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff]
    rw [hmem, hcw, Walk.edges_cons, List.mem_cons, hq_edges,
      mem_edges_fundamentalSimpleCycle_iff, ← hT.uniquePath_reverse e.out.1 e.out.2,
      Walk.edges_reverse, List.mem_reverse, Sym2.mk_fst_out_snd_out]

/-- If a simple cycle `γ` has every edge except one chord `e ∈ (G.coTree T).edgeSet` lying in
`T.edgeSet`, then `γ` equals `fundamentalSimpleCycle G hTG hT e he`. -/
theorem simpleCycle_eq_fundamentalSimpleCycle_of_subset {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) (γ : SimpleCycle G) {e : Sym2 V}
    (he_mem : e ∈ γ.edges) (he_co : e ∈ (G.coTree T).edgeSet)
    (hsub : ∀ e' ∈ γ.edges, e' ≠ e → e' ∈ T.edgeSet) :
    γ = fundamentalSimpleCycle G hTG hT e he_co := by
  classical
  obtain ⟨u, c, hc, hγ⟩ := γ.exists_ofWalk_eq
  have hw : e.out.1 ∈ c.support := by
    apply c.fst_mem_support_of_mem_edges
    rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff] at he_mem
    rwa [Sym2.mk_fst_out_snd_out]
  let c₀ := c.rotate e.out.1 hw
  have hc₀ : c₀.IsCycle := hc.rotate hw
  have hc₀_eq : SimpleCycle.ofWalk c₀ hc₀ = γ :=
    (SimpleCycle.ofWalk_rotate c hc hw).trans hγ
  by_cases hsnd : c₀.snd = e.out.2
  · exact simpleCycle_eq_of_walk_snd_eq hTG hT γ he_co hsub c₀ hc₀ hc₀_eq hsnd
  · have hc₀_rev_eq : SimpleCycle.ofWalk c₀.reverse hc₀.reverse = γ :=
      (SimpleCycle.ofWalk_reverse c₀ hc₀).trans hc₀_eq
    refine simpleCycle_eq_of_walk_snd_eq hTG hT γ he_co hsub c₀.reverse hc₀.reverse hc₀_rev_eq ?_
    have he_c₀ : s(e.out.1, e.out.2) ∈ c₀.edges := by
      rw [← SimpleCycle.mem_edges_ofWalk_iff (hc := hc₀), hc₀_eq, Sym2.mk_fst_out_snd_out]
      exact he_mem
    have hc₀_cp := hc₀
    cases hcw₀ : c₀ with
    | nil => exact (hc₀_cp.ne_nil hcw₀).elim
    | @cons _ z _ hadj q =>
      rw [hcw₀] at hc₀_cp he_c₀
      rcases (Walk.cons_isCycle_iff q hadj).mp hc₀_cp with ⟨hq, _⟩
      have hinq : s(e.out.1, e.out.2) ∈ q.edges := by
        rw [Walk.edges_cons, List.mem_cons] at he_c₀
        refine he_c₀.resolve_left fun heq ↦ hsnd ?_
        rw [hcw₀, Walk.snd_cons]
        exact (Sym2.eq_iff.mp heq).elim (fun k ↦ k.2.symm) (fun k ↦ (hadj.ne k.1).elim)
      have hsnd_qrev : e.out.2 = q.reverse.snd := hq.reverse.eq_snd_of_mem_edges
        (by rwa [Walk.edges_reverse, List.mem_reverse])
      rw [Walk.reverse_cons]
      cases hqr : q.reverse with
      | nil =>
        have hmem_rev : s(e.out.1, e.out.2) ∈ q.reverse.edges := by
          rwa [Walk.edges_reverse, List.mem_reverse]
        rw [hqr] at hmem_rev; simp at hmem_rev
      | @cons _ b _ h2 r =>
        rw [Walk.cons_append, Walk.snd_cons]
        have hqrev_snd : (Walk.cons h2 r).snd = b := by simp only [Walk.snd_cons]
        rw [← hqr, ← hsnd_qrev] at hqrev_snd
        exact hqrev_snd.symm

/-- The fundamental cycle collection $\mathcal{C}_1(T)$ for a family of spanning trees
`T : V → SimpleGraph V`: all fundamental cycles $C(T_x, e)$ as `x` ranges over `V` and `e`
ranges over non-tree edges of `T x` in `G`. -/
def fundamentalCycleSet (G : SimpleGraph V) (T : V → SimpleGraph V) : Set (SimpleCycle G) :=
  {γ : SimpleCycle G | ∃ (x : V) (hxle : T x ≤ G) (hxtree : (T x).IsTree) (e : Sym2 V)
    (he : e ∈ (G.coTree (T x)).edgeSet), γ = fundamentalSimpleCycle G hxle hxtree e he}

lemma fundamentalCycleSet_def (G : SimpleGraph V) (T : V → SimpleGraph V) :
    fundamentalCycleSet G T =
      {γ : SimpleCycle G | ∃ (x : V) (hxle : T x ≤ G) (hxtree : (T x).IsTree) (e : Sym2 V)
        (he : e ∈ (G.coTree (T x)).edgeSet), γ = fundamentalSimpleCycle G hxle hxtree e he} :=
  by rfl

@[simp, grind =]
lemma mem_fundamentalCycleSet_iff (G : SimpleGraph V) (T : V → SimpleGraph V)
    (γ : SimpleCycle G) :
    γ ∈ fundamentalCycleSet G T ↔
      ∃ (x : V) (hxle : T x ≤ G) (hxtree : (T x).IsTree) (e : Sym2 V)
        (he : e ∈ (G.coTree (T x)).edgeSet), γ = fundamentalSimpleCycle G hxle hxtree e he :=
  by rfl

/-- The symmetric-difference pair collection $\mathcal{C}_2(T)$: simple cycles expressible as
$C_1 \oplus C_2$ for two fundamental cycles $C_1, C_2 \in \mathcal{C}_1(T)$. -/
def twoCycleXorSet [DecidableEq V] (G : SimpleGraph V) (T : V → SimpleGraph V) :
    Set (SimpleCycle G) :=
  {γ : SimpleCycle G | ∃ γ₁ ∈ fundamentalCycleSet G T, ∃ γ₂ ∈ fundamentalCycleSet G T,
    γ.edges = γ₁.edges ∆ γ₂.edges}

lemma twoCycleXorSet_def [DecidableEq V] (G : SimpleGraph V) (T : V → SimpleGraph V) :
    twoCycleXorSet G T =
      {γ : SimpleCycle G | ∃ γ₁ ∈ fundamentalCycleSet G T, ∃ γ₂ ∈ fundamentalCycleSet G T,
        γ.edges = γ₁.edges ∆ γ₂.edges} := by rfl

@[simp, grind =]
lemma mem_twoCycleXorSet_iff [DecidableEq V] (G : SimpleGraph V) (T : V → SimpleGraph V)
    (γ : SimpleCycle G) :
    γ ∈ twoCycleXorSet G T ↔
      ∃ γ₁ ∈ fundamentalCycleSet G T, ∃ γ₂ ∈ fundamentalCycleSet G T,
        γ.edges = γ₁.edges ∆ γ₂.edges := by rfl

/-- The candidate short-cycle family $\mathcal{C}(T) = \mathcal{C}_1(T) \cup \mathcal{C}_2(T)$
from Ren and Cao. -/
def candidateCycleSet [DecidableEq V] (G : SimpleGraph V) (T : V → SimpleGraph V) :
    Set (SimpleCycle G) :=
  fundamentalCycleSet G T ∪ twoCycleXorSet G T

lemma candidateCycleSet_def [DecidableEq V] (G : SimpleGraph V) (T : V → SimpleGraph V) :
    candidateCycleSet G T = fundamentalCycleSet G T ∪ twoCycleXorSet G T := by rfl

@[simp, grind =]
lemma mem_candidateCycleSet_iff [DecidableEq V] (G : SimpleGraph V) (T : V → SimpleGraph V)
    (γ : SimpleCycle G) :
    γ ∈ candidateCycleSet G T ↔ γ ∈ fundamentalCycleSet G T ∨ γ ∈ twoCycleXorSet G T := by rfl

lemma mem_candidateCycleSet_of_mem_fundamentalCycleSet [DecidableEq V] {G : SimpleGraph V}
    {T : V → SimpleGraph V} {γ : SimpleCycle G} (h : γ ∈ fundamentalCycleSet G T) :
    γ ∈ candidateCycleSet G T := Or.inl h

lemma mem_candidateCycleSet_of_mem_twoCycleXorSet [DecidableEq V] {G : SimpleGraph V}
    {T : V → SimpleGraph V} {γ : SimpleCycle G} (h : γ ∈ twoCycleXorSet G T) :
    γ ∈ candidateCycleSet G T := Or.inr h

end BfsAndCycleFamilies

/-! ### 3. Cycle Metric, Isometric Conditions (1) & (2), Shortest Cycles, and 3-Path Condition -/

section CycleMetricAndShortest

variable {V : Type*}

/-- Underlying subgraph on `V` formed by the edges of an unoriented simple cycle `γ`. -/
def cycleGraph {G : SimpleGraph V} (γ : SimpleCycle G) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (γ.edges : Set (Sym2 V))

lemma cycleGraph_def {G : SimpleGraph V} (γ : SimpleCycle G) :
    cycleGraph γ = SimpleGraph.fromEdgeSet (γ.edges : Set (Sym2 V)) := by rfl

@[simp, grind =]
lemma cycleGraph_adj {G : SimpleGraph V} (γ : SimpleCycle G) (u v : V) :
    (cycleGraph γ).Adj u v ↔ s(u, v) ∈ γ.edges := by
  rw [cycleGraph_def, fromEdgeSet_adj, Finset.mem_coe]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hnd := γ.not_isDiag_of_mem_edges h
  rwa [Sym2.mk_isDiag_iff] at hnd

lemma cycleGraph_le {G : SimpleGraph V} (γ : SimpleCycle G) : cycleGraph γ ≤ G := by
  intro u v h
  rw [cycleGraph_adj] at h
  exact γ.edges_subset_edgeSet h

/-- The vertex set `V(γ)` of an unoriented simple cycle `γ`: vertices incident to at least one
edge of `γ`. -/
def cycleVerts {G : SimpleGraph V} (γ : SimpleCycle G) : Set V :=
  {v : V | ∃ e ∈ γ.edges, v ∈ e}

lemma cycleVerts_def {G : SimpleGraph V} (γ : SimpleCycle G) :
    cycleVerts γ = {v : V | ∃ e ∈ γ.edges, v ∈ e} := by rfl

@[simp, grind =]
lemma mem_cycleVerts_iff {G : SimpleGraph V} (γ : SimpleCycle G) (v : V) :
    v ∈ cycleVerts γ ↔ ∃ e ∈ γ.edges, v ∈ e := by rfl

/-- Distance $d_C(x, y)$ between two vertices along the simple cycle `γ`. -/
noncomputable def cycleDist {G : SimpleGraph V} (γ : SimpleCycle G) (x y : V) : ℕ :=
  (cycleGraph γ).dist x y

lemma cycleDist_def {G : SimpleGraph V} (γ : SimpleCycle G) (x y : V) :
    cycleDist γ x y = (cycleGraph γ).dist x y := by rfl

/-- Distance condition `(1)`: a simple cycle `γ` is **isometric** in `G` if
$\forall x, y \in V(\gamma),\, d_\gamma(x, y) = d_G(x, y)$. -/
def IsIsometricCycle (G : SimpleGraph V) (γ : SimpleCycle G) : Prop :=
  ∀ x ∈ cycleVerts γ, ∀ y ∈ cycleVerts γ, cycleDist γ x y = G.dist x y

lemma isIsometricCycle_def (G : SimpleGraph V) (γ : SimpleCycle G) :
    IsIsometricCycle G γ =
      (∀ x ∈ cycleVerts γ, ∀ y ∈ cycleVerts γ, cycleDist γ x y = G.dist x y) := by rfl

@[simp, grind =]
lemma isIsometricCycle_iff (G : SimpleGraph V) (γ : SimpleCycle G) :
    IsIsometricCycle G γ ↔
      ∀ x ∈ cycleVerts γ, ∀ y ∈ cycleVerts γ, cycleDist γ x y = G.dist x y := by rfl

/-- Distance condition `(2)`: a simple cycle `γ` is **non-isometric** in `G` if
$\exists x, y \in V(\gamma),\, d_\gamma(x, y) > d_G(x, y)$. -/
def IsNonIsometricCycle (G : SimpleGraph V) (γ : SimpleCycle G) : Prop :=
  ∃ x ∈ cycleVerts γ, ∃ y ∈ cycleVerts γ, G.dist x y < cycleDist γ x y

lemma isNonIsometricCycle_def (G : SimpleGraph V) (γ : SimpleCycle G) :
    IsNonIsometricCycle G γ =
      (∃ x ∈ cycleVerts γ, ∃ y ∈ cycleVerts γ, G.dist x y < cycleDist γ x y) := by rfl

@[simp, grind =]
lemma isNonIsometricCycle_iff (G : SimpleGraph V) (γ : SimpleCycle G) :
    IsNonIsometricCycle G γ ↔
      ∃ x ∈ cycleVerts γ, ∃ y ∈ cycleVerts γ, G.dist x y < cycleDist γ x y := by rfl

/-- A simple cycle `γ` is a **shortest $\Pi$-twosided cycle** in `G` if it is $\Pi$-twosided and
has minimum length among all $\Pi$-twosided simple cycles of `G`. -/
def IsShortestTwosided (G : SimpleGraph V) (scheme : GeneralizedEmbeddingScheme G)
    (γ : SimpleCycle G) : Prop :=
  scheme.IsTwosided γ ∧ ∀ γ' : SimpleCycle G, scheme.IsTwosided γ' → γ.length ≤ γ'.length

lemma isShortestTwosided_def (G : SimpleGraph V) (scheme : GeneralizedEmbeddingScheme G)
    (γ : SimpleCycle G) :
    IsShortestTwosided G scheme γ =
      (scheme.IsTwosided γ ∧ ∀ γ' : SimpleCycle G, scheme.IsTwosided γ' → γ.length ≤ γ'.length) :=
  by rfl

@[simp, grind =]
lemma isShortestTwosided_iff (G : SimpleGraph V) (scheme : GeneralizedEmbeddingScheme G)
    (γ : SimpleCycle G) :
    IsShortestTwosided G scheme γ ↔
      scheme.IsTwosided γ ∧ ∀ γ' : SimpleCycle G, scheme.IsTwosided γ' → γ.length ≤ γ'.length :=
  by rfl

/-- A simple cycle `γ` is a **shortest even cycle** in `G` if its length is even and minimal
among all even simple cycles of `G`. -/
def IsShortestEven (G : SimpleGraph V) (γ : SimpleCycle G) : Prop :=
  Even γ.length ∧ ∀ γ' : SimpleCycle G, Even γ'.length → γ.length ≤ γ'.length

lemma isShortestEven_def (G : SimpleGraph V) (γ : SimpleCycle G) :
    IsShortestEven G γ =
      (Even γ.length ∧ ∀ γ' : SimpleCycle G, Even γ'.length → γ.length ≤ γ'.length) := by rfl

@[simp, grind =]
lemma isShortestEven_iff (G : SimpleGraph V) (γ : SimpleCycle G) :
    IsShortestEven G γ ↔
      Even γ.length ∧ ∀ γ' : SimpleCycle G, Even γ'.length → γ.length ≤ γ'.length := by rfl

/-- A simple cycle `γ` is a **shortest cycle** in `G` if it has minimum length among all simple
cycles of `G`. -/
def IsShortestCycle (G : SimpleGraph V) (γ : SimpleCycle G) : Prop :=
  ∀ γ' : SimpleCycle G, γ.length ≤ γ'.length

lemma isShortestCycle_def (G : SimpleGraph V) (γ : SimpleCycle G) :
    IsShortestCycle G γ = (∀ γ' : SimpleCycle G, γ.length ≤ γ'.length) := by rfl

@[simp, grind =]
lemma isShortestCycle_iff (G : SimpleGraph V) (γ : SimpleCycle G) :
    IsShortestCycle G γ ↔ ∀ γ' : SimpleCycle G, γ.length ≤ γ'.length := by rfl

/-- Thomassen's **3-path-condition** for a family `F : Set (SimpleCycle G)`: for any three
pairwise internally vertex-disjoint and edge-distinct simple paths `P₁, P₂, P₃` between the same
endpoints `x ≠ y`, if the cycle `P₁ ∪ P₂` belongs to `F`, then at least one of `P₁ ∪ P₃` or
`P₂ ∪ P₃` belongs to `F`. -/
def SatisfiesThreePathCondition [DecidableEq V] (G : SimpleGraph V) (F : Set (SimpleCycle G)) :
    Prop :=
  ∀ {x y : V} (_hne : x ≠ y) (P₁ P₂ P₃ : G.Walk x y),
    P₁.IsPath → P₂.IsPath → P₃.IsPath →
    (∀ z ∈ P₁.support, z ∈ P₂.support → z = x ∨ z = y) →
    (∀ z ∈ P₁.support, z ∈ P₃.support → z = x ∨ z = y) →
    (∀ z ∈ P₂.support, z ∈ P₃.support → z = x ∨ z = y) →
    P₁.edges.toFinset ≠ P₂.edges.toFinset →
    P₁.edges.toFinset ≠ P₃.edges.toFinset →
    P₂.edges.toFinset ≠ P₃.edges.toFinset →
    ∀ (γ₁₂ γ₁₃ γ₂₃ : SimpleCycle G),
      γ₁₂.edges = P₁.edges.toFinset ∪ P₂.edges.toFinset →
      γ₁₃.edges = P₁.edges.toFinset ∪ P₃.edges.toFinset →
      γ₂₃.edges = P₂.edges.toFinset ∪ P₃.edges.toFinset →
      γ₁₂ ∈ F → γ₁₃ ∈ F ∨ γ₂₃ ∈ F

lemma satisfiesThreePathCondition_def [DecidableEq V] (G : SimpleGraph V)
    (F : Set (SimpleCycle G)) :
    SatisfiesThreePathCondition G F =
      (∀ {x y : V} (_hne : x ≠ y) (P₁ P₂ P₃ : G.Walk x y),
        P₁.IsPath → P₂.IsPath → P₃.IsPath →
        (∀ z ∈ P₁.support, z ∈ P₂.support → z = x ∨ z = y) →
        (∀ z ∈ P₁.support, z ∈ P₃.support → z = x ∨ z = y) →
        (∀ z ∈ P₂.support, z ∈ P₃.support → z = x ∨ z = y) →
        P₁.edges.toFinset ≠ P₂.edges.toFinset →
        P₁.edges.toFinset ≠ P₃.edges.toFinset →
        P₂.edges.toFinset ≠ P₃.edges.toFinset →
        ∀ (γ₁₂ γ₁₃ γ₂₃ : SimpleCycle G),
          γ₁₂.edges = P₁.edges.toFinset ∪ P₂.edges.toFinset →
          γ₁₃.edges = P₁.edges.toFinset ∪ P₃.edges.toFinset →
          γ₂₃.edges = P₂.edges.toFinset ∪ P₃.edges.toFinset →
          γ₁₂ ∈ F → γ₁₃ ∈ F ∨ γ₂₃ ∈ F) := by rfl

end CycleMetricAndShortest

end Papers.arxiv_0807_1620
