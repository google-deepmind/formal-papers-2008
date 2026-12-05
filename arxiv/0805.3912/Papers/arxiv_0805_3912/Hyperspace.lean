module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Aletti, Enea G. Bongiorno, Vincenzo
   Capasso, "A set-valued framework for birth-and-growth process", arXiv:0805.3912 (v1),
   https://arxiv.org/abs/0805.3912, DOI: https://doi.org/10.1051/ps/2010009. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.NonemptyCloseds
public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Hyperspace Families, Closed Minkowski Addition, and Support Functions

This module formalizes the hyperspace preliminaries from Section 1 of Aletti, Bongiorno, and
Capasso, *A set-valued framework for birth-and-growth process* (`arXiv:0805.3912v1`), proved under
standard Lean axioms: hyperspace subfamilies (`nonemptySubsets`, `closedSubsets`,
`nonemptyClosedSubsets`, `boundedCloseds`, `convexCloseds`, `boundedConvexCloseds`), set-level
and closed Minkowski operations (`union_add_eq`, `add_union_eq`, `add_mono`, `closedAddSet`,
`closedAdd`, `closedAddCloseds`, `smulClosed`), the non-closedness counterexample in `ℝ`
(`counterexSeqSet`, `exists_closed_add_not_isClosed_real`), the Hausdorff norm `hausdorffNorm`,
translation contractivity (`hausdorffDist_closedAdd_le`), and the support-function duality
formula (`supportFun`, `hausdorffDist_eq_sSup_supportFun`,
`hausdorffDist_eq_sSup_supportFun_closeds`, `hausdorffNorm_eq_sSup_supportFun`).

## Main declarations

- `Papers.«arxiv-0805.3912».nonemptySubsets`, `Papers.«arxiv-0805.3912».closedSubsets`,
  `Papers.«arxiv-0805.3912».nonemptyClosedSubsets`, `Papers.«arxiv-0805.3912».boundedCloseds`,
  `Papers.«arxiv-0805.3912».convexCloseds`, `Papers.«arxiv-0805.3912».boundedConvexCloseds`.
- `Papers.«arxiv-0805.3912».union_add_eq`, `Papers.«arxiv-0805.3912».add_union_eq`,
  `Papers.«arxiv-0805.3912».add_mono`, `Papers.«arxiv-0805.3912».closedAddSet`,
  `Papers.«arxiv-0805.3912».closedAdd`, `Papers.«arxiv-0805.3912».closedAddCloseds`,
  `Papers.«arxiv-0805.3912».smulClosed`.
- `Papers.«arxiv-0805.3912».counterexSeqSet`,
  `Papers.«arxiv-0805.3912».exists_closed_add_not_isClosed_real`.
- `Papers.«arxiv-0805.3912».hausdorffNorm`,
  `Papers.«arxiv-0805.3912».hausdorffDist_closedAdd_le`, `Papers.«arxiv-0805.3912».supportFun`,
  `Papers.«arxiv-0805.3912».hausdorffDist_eq_sSup_supportFun`,
  `Papers.«arxiv-0805.3912».hausdorffDist_eq_sSup_supportFun_closeds`,
  `Papers.«arxiv-0805.3912».hausdorffNorm_eq_sSup_supportFun`.

## Source correspondence

- Source paper: `main.tex` (`arXiv:0805.3912v1`), Section 1
  (`\label{sec: preliminary results}`), including Equation (1)
  (`\label{eq: dist Hauss = norm support function}`).
-/

@[expose] public section

namespace Papers.arxiv_0805_3912

open Set Bornology Filter
open TopologicalSpace (NonemptyCloseds Closeds)
open scoped Pointwise Topology

/-! ### Hyperspace subfamilies -/

section Subfamilies

/-- Family of all nonempty subsets of a type `E`. -/
def nonemptySubsets (E : Type*) : Set (Set E) := {A | A.Nonempty}

/-- Definitional unfolding of `nonemptySubsets`. -/
theorem nonemptySubsets_def (E : Type*) : nonemptySubsets E = {A : Set E | A.Nonempty} := rfl

@[simp, grind =]
theorem mem_nonemptySubsets_iff {E : Type*} {A : Set E} :
    A ∈ nonemptySubsets E ↔ A.Nonempty := Iff.rfl

/-- Family of all closed subsets of a topological space `E`. -/
def closedSubsets (E : Type*) [TopologicalSpace E] : Set (Set E) := {A | IsClosed A}

/-- Definitional unfolding of `closedSubsets`. -/
theorem closedSubsets_def (E : Type*) [TopologicalSpace E] :
    closedSubsets E = {A : Set E | IsClosed A} := rfl

@[simp, grind =]
theorem mem_closedSubsets_iff {E : Type*} [TopologicalSpace E] {A : Set E} :
    A ∈ closedSubsets E ↔ IsClosed A := Iff.rfl

/-- Family of all nonempty closed subsets of a topological space `E`. -/
def nonemptyClosedSubsets (E : Type*) [TopologicalSpace E] : Set (Set E) :=
  {A | IsClosed A ∧ A.Nonempty}

/-- Definitional unfolding of `nonemptyClosedSubsets`. -/
theorem nonemptyClosedSubsets_def (E : Type*) [TopologicalSpace E] :
    nonemptyClosedSubsets E = {A : Set E | IsClosed A ∧ A.Nonempty} := rfl

@[simp, grind =]
theorem mem_nonemptyClosedSubsets_iff {E : Type*} [TopologicalSpace E] {A : Set E} :
    A ∈ nonemptyClosedSubsets E ↔ IsClosed A ∧ A.Nonempty := Iff.rfl

/-- Subfamily of bounded nonempty closed subsets of a pseudometric space `E`. -/
def boundedCloseds (E : Type*) [PseudoMetricSpace E] : Set (NonemptyCloseds E) :=
  {A | Bornology.IsBounded (A : Set E)}

/-- Definitional unfolding of `boundedCloseds`. -/
theorem boundedCloseds_def (E : Type*) [PseudoMetricSpace E] :
    boundedCloseds E = {A : NonemptyCloseds E | Bornology.IsBounded (A : Set E)} := rfl

@[simp, grind =]
theorem mem_boundedCloseds_iff {E : Type*} [PseudoMetricSpace E] {A : NonemptyCloseds E} :
    A ∈ boundedCloseds E ↔ Bornology.IsBounded (A : Set E) := Iff.rfl

/-- Subfamily of convex nonempty closed subsets of a real topological vector space `E`. -/
def convexCloseds (E : Type*) [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] :
    Set (NonemptyCloseds E) := {A | Convex ℝ (A : Set E)}

/-- Definitional unfolding of `convexCloseds`. -/
theorem convexCloseds_def (E : Type*) [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] :
    convexCloseds E = {A : NonemptyCloseds E | Convex ℝ (A : Set E)} := rfl

@[simp, grind =]
theorem mem_convexCloseds_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {A : NonemptyCloseds E} : A ∈ convexCloseds E ↔ Convex ℝ (A : Set E) := Iff.rfl

/-- Subfamily of bounded convex nonempty closed subsets of a real normed space `E`. -/
def boundedConvexCloseds (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (NonemptyCloseds E) := boundedCloseds E ∩ convexCloseds E

/-- Definitional unfolding of `boundedConvexCloseds`. -/
theorem boundedConvexCloseds_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    boundedConvexCloseds E = boundedCloseds E ∩ convexCloseds E := rfl

@[simp, grind =]
theorem mem_boundedConvexCloseds_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : NonemptyCloseds E} :
    A ∈ boundedConvexCloseds E ↔ Bornology.IsBounded (A : Set E) ∧ Convex ℝ (A : Set E) := Iff.rfl

/-- Every element of `boundedConvexCloseds E` belongs to `boundedCloseds E`. -/
theorem boundedConvexCloseds_subset_boundedCloseds (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : boundedConvexCloseds E ⊆ boundedCloseds E :=
  inter_subset_left

/-- Every element of `boundedConvexCloseds E` belongs to `convexCloseds E`. -/
theorem boundedConvexCloseds_subset_convexCloseds (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : boundedConvexCloseds E ⊆ convexCloseds E :=
  inter_subset_right

end Subfamilies

/-! ### Minkowski operations, closed Minkowski addition, and scalar dilation -/

section MinkowskiAndClosedOps

/-- Distributivity of Minkowski addition over binary union on the left. -/
theorem union_add_eq {E : Type*} [Add E] (A B C : Set E) :
    (A ∪ B) + C = (A + C) ∪ (B + C) := Set.union_add

/-- Distributivity of Minkowski addition over binary union on the right. -/
theorem add_union_eq {E : Type*} [Add E] (A B C : Set E) :
    A + (B ∪ C) = (A + B) ∪ (A + C) := Set.add_union

/-- Monotonicity of set-level Minkowski addition with respect to set inclusion. -/
theorem add_mono {E : Type*} [Add E] {A₁ A₂ B₁ B₂ : Set E} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    A₁ + B₁ ⊆ A₂ + B₂ := Set.add_subset_add hA hB

private lemma closure_add_closure_subset {E : Type*} [Add E] [TopologicalSpace E]
    [ContinuousAdd E] (S T : Set E) : closure S + closure T ⊆ closure (S + T) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact map_mem_closure₂ continuous_add hx hy fun _ ha _ hb ↦ Set.add_mem_add ha hb

section AddTop

variable {E : Type*} [Add E] [TopologicalSpace E]

/-- Closed Minkowski addition `closure (A + B)` on sets. -/
def closedAddSet (A B : Set E) : Set E := closure (A + B)

/-- Definitional unfolding of `closedAddSet`. -/
theorem closedAddSet_def (A B : Set E) : closedAddSet A B = closure (A + B) := rfl

@[simp, grind =]
theorem mem_closedAddSet_iff {A B : Set E} {x : E} :
    x ∈ closedAddSet A B ↔ x ∈ closure (A + B) := Iff.rfl

/-- Every `closedAddSet A B` is closed. -/
theorem isClosed_closedAddSet (A B : Set E) : IsClosed (closedAddSet A B) := isClosed_closure

/-- Raw Minkowski addition is contained in closed Minkowski addition on sets. -/
theorem add_subset_closedAddSet (A B : Set E) : A + B ⊆ closedAddSet A B := subset_closure

/-- Closed Minkowski addition on `NonemptyCloseds E`. -/
def closedAdd (A B : NonemptyCloseds E) : NonemptyCloseds E :=
  ⟨⟨closure ((A : Set E) + (B : Set E)), isClosed_closure⟩, (A.nonempty.add B.nonempty).closure⟩

/-- Definitional unfolding of `closedAdd`. -/
theorem closedAdd_def (A B : NonemptyCloseds E) :
    closedAdd A B = ⟨⟨closure ((A : Set E) + (B : Set E)), isClosed_closure⟩,
      (A.nonempty.add B.nonempty).closure⟩ := rfl

@[simp, grind =]
theorem coe_closedAdd (A B : NonemptyCloseds E) :
    ((closedAdd A B : NonemptyCloseds E) : Set E) = closure ((A : Set E) + (B : Set E)) := rfl

/-- Raw Minkowski addition `(A : Set E) + (B : Set E)` is contained in `(closedAdd A B : Set E)`.
-/
theorem add_subset_closedAdd (A B : NonemptyCloseds E) :
    (A : Set E) + (B : Set E) ⊆ (closedAdd A B : Set E) := subset_closure

/-- Monotonicity of `closedAdd` in both arguments. -/
theorem closedAdd_mono {A₁ A₂ B₁ B₂ : NonemptyCloseds E} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    closedAdd A₁ B₁ ≤ closedAdd A₂ B₂ := closure_mono (Set.add_subset_add hA hB)

/-- Left distributivity of `closedAdd` over binary join (`∪`). -/
theorem sup_closedAdd (A B C : NonemptyCloseds E) :
    closedAdd (A ⊔ B) C = closedAdd A C ⊔ closedAdd B C := by
  apply NonemptyCloseds.ext
  simp only [coe_closedAdd, NonemptyCloseds.coe_sup, Set.union_add, closure_union]

/-- Right distributivity of `closedAdd` over binary join (`∪`). -/
theorem closedAdd_sup (A B C : NonemptyCloseds E) :
    closedAdd A (B ⊔ C) = closedAdd A B ⊔ closedAdd A C := by
  apply NonemptyCloseds.ext
  simp only [coe_closedAdd, NonemptyCloseds.coe_sup, Set.add_union, closure_union]

/-- Closed Minkowski addition on `Closeds E`. -/
def closedAddCloseds (A B : Closeds E) : Closeds E :=
  ⟨closure ((A : Set E) + (B : Set E)), isClosed_closure⟩

/-- Definitional unfolding of `closedAddCloseds`. -/
theorem closedAddCloseds_def (A B : Closeds E) :
    closedAddCloseds A B = ⟨closure ((A : Set E) + (B : Set E)), isClosed_closure⟩ := rfl

@[simp, grind =]
theorem coe_closedAddCloseds (A B : Closeds E) :
    ((closedAddCloseds A B : Closeds E) : Set E) = closure ((A : Set E) + (B : Set E)) := rfl

/-- Compatibility between `closedAdd` and `closedAddCloseds`. -/
theorem toCloseds_closedAdd (A B : NonemptyCloseds E) :
    (closedAdd A B).toCloseds = closedAddCloseds A.toCloseds B.toCloseds := by
  apply Closeds.ext; simp

end AddTop

/-- Commutativity of `closedAdd`. -/
theorem closedAdd_comm {E : Type*} [AddCommMagma E] [TopologicalSpace E]
    (A B : NonemptyCloseds E) : closedAdd A B = closedAdd B A := by
  apply NonemptyCloseds.ext; rw [coe_closedAdd, coe_closedAdd]
  have h : (A : Set E) + (B : Set E) = (B : Set E) + (A : Set E) := by
    ext z; simp only [Set.mem_add]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨b, hb, a, ha, hab ▸ add_comm b a⟩,
      fun ⟨b, hb, a, ha, hba⟩ ↦ ⟨a, ha, b, hb, hba ▸ add_comm a b⟩⟩
  rw [h]

/-- Associativity of `closedAdd` in a topological additive semigroup. -/
theorem closedAdd_assoc {E : Type*} [AddSemigroup E] [TopologicalSpace E] [ContinuousAdd E]
    (A B C : NonemptyCloseds E) : closedAdd (closedAdd A B) C = closedAdd A (closedAdd B C) := by
  apply NonemptyCloseds.ext; simp only [coe_closedAdd]
  have hL : closure (closure ((A : Set E) + (B : Set E)) + (C : Set E)) =
      closure ((A : Set E) + (B : Set E) + (C : Set E)) :=
    le_antisymm (closure_minimal ((Set.add_subset_add Subset.rfl subset_closure).trans
      (closure_add_closure_subset ((A : Set E) + (B : Set E)) (C : Set E))) isClosed_closure)
      (closure_mono (Set.add_subset_add subset_closure Subset.rfl))
  have hR : closure ((A : Set E) + closure ((B : Set E) + (C : Set E))) =
      closure ((A : Set E) + ((B : Set E) + (C : Set E))) :=
    le_antisymm (closure_minimal ((Set.add_subset_add subset_closure Subset.rfl).trans
      (closure_add_closure_subset (A : Set E) ((B : Set E) + (C : Set E)))) isClosed_closure)
      (closure_mono (Set.add_subset_add Subset.rfl subset_closure))
  rw [hL, hR, add_assoc]

/-- Right identity `{0}` for `closedAdd` in a $T_1$ additive monoid. -/
theorem closedAdd_singleton_zero {E : Type*} [AddMonoid E] [TopologicalSpace E] [T1Space E]
    (A : NonemptyCloseds E) : closedAdd A (NonemptyCloseds.singleton 0) = A := by
  apply NonemptyCloseds.ext
  rw [coe_closedAdd, NonemptyCloseds.coe_singleton, show ({(0 : E)} : Set E) = 0 from rfl,
    add_zero, A.isClosed.closure_eq]

/-- Left identity `{0}` for `closedAdd` in a $T_1$ additive monoid. -/
theorem singleton_zero_closedAdd {E : Type*} [AddMonoid E] [TopologicalSpace E] [T1Space E]
    (A : NonemptyCloseds E) : closedAdd (NonemptyCloseds.singleton 0) A = A := by
  apply NonemptyCloseds.ext
  rw [coe_closedAdd, NonemptyCloseds.coe_singleton, show ({(0 : E)} : Set E) = 0 from rfl,
    zero_add, A.isClosed.closure_eq]

/-- Closed Minkowski addition preserves convexity in a real topological vector space. -/
theorem convex_closedAdd {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousConstSMul ℝ E] {A B : NonemptyCloseds E}
    (hA : Convex ℝ (A : Set E)) (hB : Convex ℝ (B : Set E)) :
    Convex ℝ (closedAdd A B : Set E) := by
  rw [coe_closedAdd]
  intro x hx y hy a b ha hb hab
  let f : E → E → E := fun x' y' ↦ a • x' + b • y'
  have hf : Continuous (Function.uncurry f) :=
    (continuous_fst.const_smul _).add (continuous_snd.const_smul _)
  change f x y ∈ closure ((A : Set E) + (B : Set E))
  exact map_mem_closure₂ hf hx hy fun _ hx' _ hy' ↦ (hA.add hB) hx' hy' ha hb hab

/-- Closed Minkowski addition preserves boundedness. -/
theorem isBounded_closedAdd {E : Type*} [SeminormedAddCommGroup E] {A B : NonemptyCloseds E}
    (hA : Bornology.IsBounded (A : Set E)) (hB : Bornology.IsBounded (B : Set E)) :
    Bornology.IsBounded (closedAdd A B : Set E) := by
  rw [coe_closedAdd]; exact (hA.add hB).closure

/-- Closed scalar dilation `closure (c • A)` on `NonemptyCloseds E`. -/
def smulClosed {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    (c : ℝ) (A : NonemptyCloseds E) : NonemptyCloseds E :=
  ⟨⟨closure (c • (A : Set E)), isClosed_closure⟩, A.nonempty.smul_set.closure⟩

/-- Definitional unfolding of `smulClosed`. -/
theorem smulClosed_def {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    (c : ℝ) (A : NonemptyCloseds E) : smulClosed c A =
      ⟨⟨closure (c • (A : Set E)), isClosed_closure⟩, A.nonempty.smul_set.closure⟩ := rfl

@[simp, grind =]
theorem coe_smulClosed {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    (c : ℝ) (A : NonemptyCloseds E) :
    ((smulClosed c A : NonemptyCloseds E) : Set E) = closure (c • (A : Set E)) := rfl

/-- In a real normed space, `smulClosed c A` has carrier `c • (A : Set E)` directly. -/
theorem coe_smulClosed_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (A : NonemptyCloseds E) : (smulClosed c A : Set E) = c • (A : Set E) := by
  rw [coe_smulClosed]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [Set.zero_smul_set A.nonempty]; exact isClosed_singleton.closure_eq
  · have himg : c • (A : Set E) = (Homeomorph.smulOfNeZero c hc) '' (A : Set E) := by
      ext x; simp [Set.mem_smul_set]
    rw [himg]; exact ((Homeomorph.smulOfNeZero c hc).isClosedMap _ A.isClosed).closure_eq

/-- Scaling any nonempty closed set by `0` gives the singleton `{0}`. -/
@[simp]
theorem zero_smulClosed {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [T1Space E]
    (A : NonemptyCloseds E) : smulClosed 0 A = NonemptyCloseds.singleton 0 := by
  apply NonemptyCloseds.ext
  rw [coe_smulClosed, Set.zero_smul_set A.nonempty, show (0 : Set E) = {0} from rfl,
    isClosed_singleton.closure_eq, NonemptyCloseds.coe_singleton]

/-- Scaling any nonempty closed set by `1` is the identity. -/
@[simp]
theorem one_smulClosed {E : Type*} [MulAction ℝ E] [TopologicalSpace E]
    (A : NonemptyCloseds E) : smulClosed 1 A = A := by
  apply NonemptyCloseds.ext; rw [coe_smulClosed, one_smul, A.isClosed.closure_eq]

/-- Monotonicity of `smulClosed` in the set argument. -/
theorem smulClosed_mono {E : Type*} [SMul ℝ E] [TopologicalSpace E]
    {c : ℝ} {A B : NonemptyCloseds E} (hAB : A ≤ B) : smulClosed c A ≤ smulClosed c B :=
  closure_mono (Set.smul_set_mono hAB)

end MinkowskiAndClosedOps

/-! ### Non-closedness counterexample in `ℝ` -/

section Counterexample

/-- The closed subset `{n + n⁻¹ | n ∈ ℕ, 1 < n}` of `ℝ`. -/
def counterexSeqSet : Set ℝ := {x : ℝ | ∃ n : ℕ, 1 < n ∧ x = (n : ℝ) + (n : ℝ)⁻¹}

/-- Definitional unfolding of `counterexSeqSet`. -/
theorem counterexSeqSet_def :
    counterexSeqSet = {x : ℝ | ∃ n : ℕ, 1 < n ∧ x = (n : ℝ) + (n : ℝ)⁻¹} := rfl

@[simp, grind =]
theorem mem_counterexSeqSet_iff {x : ℝ} :
    x ∈ counterexSeqSet ↔ ∃ n : ℕ, 1 < n ∧ x = (n : ℝ) + (n : ℝ)⁻¹ := Iff.rfl

/-- `counterexSeqSet` is closed in `ℝ`. -/
theorem isClosed_counterexSeqSet : IsClosed counterexSeqSet := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨M, hM⟩ := exists_nat_gt (x + 1)
  let S : Set ℝ := (fun n : ℕ ↦ (n : ℝ) + (n : ℝ)⁻¹) '' (Finset.Icc 2 M : Set ℕ)
  have hS : IsClosed S := ((Finset.Icc 2 M).finite_toSet.image _).isClosed
  have hxS : x ∉ S := by
    rintro ⟨n, hn, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hn; exact hx ⟨n, by omega, rfl⟩
  refine ⟨Set.Iio (x + 1) \ S, fun y hy ⟨n, hn, hyn⟩ ↦ ?_, isOpen_Iio.sdiff hS,
    ⟨lt_add_one x, hxS⟩⟩
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have hltM : (n : ℝ) < M := by linarith [Set.mem_Iio.mp hy.1, hM, hyn, hinv_pos]
  exact hy.2 ⟨n, Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt (by exact_mod_cast hltM)⟩, hyn.symm⟩

/-- `counterexSeqSet` is nonempty. -/
theorem nonempty_counterexSeqSet : counterexSeqSet.Nonempty :=
  ⟨(2 : ℝ) + (2 : ℝ)⁻¹, 2, by omega, rfl⟩

/-- `0` does not lie in the raw Minkowski sum `counterexSeqSet + ℤ`. -/
theorem zero_not_mem_counterexSeqSet_add_int :
    (0 : ℝ) ∉ counterexSeqSet + Set.range ((↑) : ℤ → ℝ) := by
  rintro ⟨x, ⟨n, hn, rfl⟩, y, ⟨k, rfl⟩, hzero⟩
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_lt : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hn)
  have hsum : ((n + k : ℤ) : ℝ) = -(n : ℝ)⁻¹ := by push_cast; linarith
  have hgt : (-1 : ℤ) < n + k := by exact_mod_cast hsum.symm ▸ (by linarith : (-1 : ℝ) < -(n : ℝ)⁻¹)
  have hlt : (n : ℤ) + k < 0 := by exact_mod_cast hsum.symm ▸ (by linarith : -(n : ℝ)⁻¹ < 0)
  omega

/-- `0` lies in the closure of `counterexSeqSet + ℤ`. -/
theorem zero_mem_closure_counterexSeqSet_add_int :
    (0 : ℝ) ∈ closure (counterexSeqSet + Set.range ((↑) : ℤ → ℝ)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ε⁻¹)
  have hn1 : 1 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hnpos : (0 : ℝ) < n := by positivity
  refine ⟨(n : ℝ)⁻¹, ⟨(n : ℝ) + (n : ℝ)⁻¹, ⟨n, hn1, rfl⟩, (-(n : ℤ) : ℝ),
    ⟨-(n : ℤ), Int.cast_neg _⟩, by push_cast; ring⟩, ?_⟩
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (inv_pos.mpr hnpos)]
  exact inv_lt_of_inv_lt₀ hε ((le_max_right _ _).trans_lt hn)

/-- The Minkowski sum of two nonempty closed subsets of `ℝ` need not be closed. -/
theorem exists_closed_add_not_isClosed_real :
    ∃ A B : Set ℝ, A.Nonempty ∧ B.Nonempty ∧ IsClosed A ∧ IsClosed B ∧ ¬ IsClosed (A + B) := by
  refine ⟨counterexSeqSet, Set.range ((↑) : ℤ → ℝ), nonempty_counterexSeqSet,
    ⟨(0 : ℝ), (0 : ℤ), Int.cast_zero⟩, isClosed_counterexSeqSet,
    Int.isClosedEmbedding_coe_real.isClosed_range, fun hclosed ↦ ?_⟩
  have hmem := zero_mem_closure_counterexSeqSet_add_int
  rw [hclosed.closure_eq] at hmem; exact zero_not_mem_counterexSeqSet_add_int hmem

end Counterexample

/-! ### Hausdorff norm and contractivity under closed addition -/

section HausdorffNormAndContractivity

section PseudoMetric

variable {E : Type*} [PseudoMetricSpace E] [Zero E]

/-- The Hausdorff norm `Metric.hausdorffDist A {0}` of a subset `A`. -/
noncomputable def hausdorffNorm (A : Set E) : ℝ := Metric.hausdorffDist A {0}

/-- Definitional unfolding of `hausdorffNorm`. -/
theorem hausdorffNorm_def (A : Set E) : hausdorffNorm A = Metric.hausdorffDist A {0} := rfl

/-- The Hausdorff norm is always nonnegative. -/
theorem hausdorffNorm_nonneg (A : Set E) : 0 ≤ hausdorffNorm A := Metric.hausdorffDist_nonneg

/-- Taking the closure preserves `hausdorffNorm`. -/
@[simp, grind =]
theorem hausdorffNorm_closure (A : Set E) : hausdorffNorm (closure A) = hausdorffNorm A := by
  simp [hausdorffNorm_def]

private lemma hausdorffEDist_singleton_zero {A : Set E} (hAne : A.Nonempty) :
    Metric.hausdorffEDist A {0} = Metric.hausdorffESemidist A {0} := by
  obtain ⟨x₀, hx₀⟩ := hAne
  have hle : Metric.hausdorffESemidist ({0} : Set E) A ≤ Metric.hausdorffESemidist A {0} := calc
    Metric.hausdorffESemidist ({0} : Set E) A = Metric.infEDist (0 : E) A := by simp
    _ ≤ edist 0 x₀ := Metric.infEDist_le_edist_of_mem hx₀
    _ = edist x₀ 0 := edist_comm 0 x₀
    _ = Metric.infEDist x₀ {0} := by simp
    _ ≤ Metric.hausdorffESemidist A {0} := Metric.infEDist_le_hausdorffESemidist hx₀
  rw [Metric.hausdorffEDist_eq_max_hausdorffESemidist, max_eq_left hle]

/-- Monotonicity of `hausdorffNorm` under inclusion, guarded by boundedness of the larger set. -/
theorem hausdorffNorm_mono {A B : Set E} (hAB : A ⊆ B) (hB : Bornology.IsBounded B) :
    hausdorffNorm A ≤ hausdorffNorm B := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simpa [hausdorffNorm_def] using hausdorffNorm_nonneg B
  rw [hausdorffNorm_def, hausdorffNorm_def, Metric.hausdorffDist, Metric.hausdorffDist,
    hausdorffEDist_singleton_zero hAne, hausdorffEDist_singleton_zero (hAne.mono hAB)]
  exact ENNReal.toReal_mono (Metric.hausdorffESemidist_ne_top hB (singleton_nonempty 0))
    (Metric.hausdorffESemidist_mono_left hAB)

end PseudoMetric

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- In a seminormed additive group, `hausdorffNorm A = sSup ((‖·‖) '' A)`. -/
theorem hausdorffNorm_eq_sSup_norm (A : Set E) : hausdorffNorm A = sSup ((‖·‖) '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [hausdorffNorm_def]
  have hdist : Metric.hausdorffDist A {0} = Metric.hausdorffSemidist A {0} := by
    rw [Metric.hausdorffDist, hausdorffEDist_singleton_zero hAne, Metric.hausdorffSemidist_def]
  have himg : (Metric.infDist · ({0} : Set E)) '' A = (‖·‖) '' A := by ext r; simp [dist_zero_right]
  rw [hausdorffNorm_def, hdist, Metric.hausdorffSemidist_eq_sSup_infDist, himg]

/-- Every element of a bounded set `A` has norm at most `hausdorffNorm A`. -/
theorem norm_le_hausdorffNorm {A : Set E} (hA : Bornology.IsBounded A) {x : E} (hx : x ∈ A) :
    ‖x‖ ≤ hausdorffNorm A := by
  rw [hausdorffNorm_eq_sSup_norm]
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  exact le_csSup ⟨R, forall_mem_image.2 fun y hy ↦ hR y hy⟩ ⟨x, hx, rfl⟩

/-- If `‖x‖ ≤ r` for all `x ∈ A` and `0 ≤ r`, then `hausdorffNorm A ≤ r`. -/
theorem hausdorffNorm_le_of_forall_norm_le {A : Set E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ A, ‖x‖ ≤ r) : hausdorffNorm A ≤ r := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa [hausdorffNorm_def] using hr
  rw [hausdorffNorm_def]
  refine Metric.hausdorffDist_le_of_mem_dist hr
    (fun x hx ↦ ⟨0, mem_singleton 0, by simpa [dist_zero_right] using h x hx⟩)
    fun y hy ↦ ⟨x₀, hx₀, ?_⟩
  rw [mem_singleton_iff.mp hy, dist_zero_left]; exact h x₀ hx₀

/-- Subadditivity of `hausdorffNorm` under set-level Minkowski addition. -/
theorem hausdorffNorm_add_le {A B : Set E} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) : hausdorffNorm (A + B) ≤ hausdorffNorm A + hausdorffNorm B := by
  refine hausdorffNorm_le_of_forall_norm_le
    (add_nonneg (hausdorffNorm_nonneg A) (hausdorffNorm_nonneg B)) ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (norm_add_le a b).trans (add_le_add (norm_le_hausdorffNorm hA ha)
    (norm_le_hausdorffNorm hB hb))

/-- Subadditivity of `hausdorffNorm` under closed Minkowski addition on `NonemptyCloseds E`. -/
theorem hausdorffNorm_closedAdd_le {A B : NonemptyCloseds E}
    (hA : Bornology.IsBounded (A : Set E)) (hB : Bornology.IsBounded (B : Set E)) :
    hausdorffNorm (closedAdd A B : Set E) ≤
      hausdorffNorm (A : Set E) + hausdorffNorm (B : Set E) := by
  rw [coe_closedAdd, hausdorffNorm_closure]; exact hausdorffNorm_add_le hA hB

/-- Right translation by `C` contracts Hausdorff distance on nonempty bounded sets. -/
theorem hausdorffDist_add_le {A B C : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Metric.hausdorffDist (A + C) (B + C) ≤ Metric.hausdorffDist A B := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hA hB
  refine le_of_forall_pos_le_add fun ε hε ↦ Metric.hausdorffDist_le_of_mem_dist
    (add_nonneg Metric.hausdorffDist_nonneg hε.le) ?_ ?_
  · rintro _ ⟨a, ha, c, hc, rfl⟩
    obtain ⟨b, hb, hdist⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt ha (lt_add_of_pos_right _ hε) hfin
    exact ⟨b + c, Set.add_mem_add hb hc, by simpa [dist_add_right] using hdist.le⟩
  · rintro _ ⟨b, hb, c, hc, rfl⟩
    obtain ⟨a, ha, hdist⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt' hb (lt_add_of_pos_right _ hε) hfin
    exact ⟨a + c, Set.add_mem_add ha hc, by simpa [dist_add_right, dist_comm] using hdist.le⟩

/-- Left translation by `C` contracts Hausdorff distance on nonempty bounded sets. -/
private lemma hausdorffDist_add_le_right {A B C : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Metric.hausdorffDist (C + A) (C + B) ≤ Metric.hausdorffDist A B := by
  rw [add_comm C A, add_comm C B]; exact hausdorffDist_add_le hAne hBne hA hB

/-- Right translation by `C` contracts Hausdorff distance under `closedAddSet`. -/
theorem hausdorffDist_closedAddSet_le {A B C : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Metric.hausdorffDist (closedAddSet A C) (closedAddSet B C) ≤ Metric.hausdorffDist A B := by
  rw [closedAddSet_def, closedAddSet_def, Metric.hausdorffDist_closure]
  exact hausdorffDist_add_le hAne hBne hA hB

/-- Left translation by `C` contracts Hausdorff distance under `closedAddSet`. -/
theorem hausdorffDist_closedAddSet_le_right {A B C : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Metric.hausdorffDist (closedAddSet C A) (closedAddSet C B) ≤ Metric.hausdorffDist A B := by
  rw [closedAddSet_def, closedAddSet_def, Metric.hausdorffDist_closure]
  exact hausdorffDist_add_le_right hAne hBne hA hB

/-- Right closed Minkowski addition by `C` contracts Hausdorff distance on `NonemptyCloseds E`. -/
theorem hausdorffDist_closedAdd_le {A B C : NonemptyCloseds E}
    (hA : Bornology.IsBounded (A : Set E)) (hB : Bornology.IsBounded (B : Set E)) :
    Metric.hausdorffDist (closedAdd A C : Set E) (closedAdd B C : Set E) ≤
      Metric.hausdorffDist (A : Set E) (B : Set E) := by
  rw [coe_closedAdd, coe_closedAdd, Metric.hausdorffDist_closure]
  exact hausdorffDist_add_le A.nonempty B.nonempty hA hB

/-- Left closed Minkowski addition by `C` contracts Hausdorff distance on `NonemptyCloseds E`. -/
theorem hausdorffDist_closedAdd_le_right {A B C : NonemptyCloseds E}
    (hA : Bornology.IsBounded (A : Set E)) (hB : Bornology.IsBounded (B : Set E)) :
    Metric.hausdorffDist (closedAdd C A : Set E) (closedAdd C B : Set E) ≤
      Metric.hausdorffDist (A : Set E) (B : Set E) := by
  rw [closedAdd_comm C A, closedAdd_comm C B]; exact hausdorffDist_closedAdd_le hA hB

/-- Joint triangle bound for Hausdorff distance under closed Minkowski addition. -/
theorem hausdorffDist_closedAdd_closedAdd_le {A₁ A₂ B₁ B₂ : NonemptyCloseds E}
    (hA₁ : Bornology.IsBounded (A₁ : Set E)) (hA₂ : Bornology.IsBounded (A₂ : Set E))
    (hB₁ : Bornology.IsBounded (B₁ : Set E)) (hB₂ : Bornology.IsBounded (B₂ : Set E)) :
    Metric.hausdorffDist (closedAdd A₁ B₁ : Set E) (closedAdd A₂ B₂ : Set E) ≤
      Metric.hausdorffDist (A₁ : Set E) (A₂ : Set E) +
        Metric.hausdorffDist (B₁ : Set E) (B₂ : Set E) := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (closedAdd A₁ B₁).nonempty (closedAdd A₂ B₁).nonempty
    (isBounded_closedAdd hA₁ hB₁) (isBounded_closedAdd hA₂ hB₁)
  exact (Metric.hausdorffDist_triangle hfin).trans
    (add_le_add (hausdorffDist_closedAdd_le hA₁ hA₂) (hausdorffDist_closedAdd_le_right hB₁ hB₂))

end Seminormed

end HausdorffNormAndContractivity

/-! ### Support functions and Hausdorff distance duality -/

section SupportFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The support function `sSup (φ '' A)` of `A ⊆ E` at `φ : StrongDual ℝ E`. -/
noncomputable def supportFun (φ : StrongDual ℝ E) (A : Set E) : ℝ := sSup (φ '' A)

/-- Definitional unfolding of `supportFun`. -/
theorem supportFun_def (φ : StrongDual ℝ E) (A : Set E) : supportFun φ A = sSup (φ '' A) := rfl

/-- The image of a bounded set under a continuous linear functional is bounded above. -/
theorem bddAbove_apply_image (φ : StrongDual ℝ E) {A : Set E} (hA : Bornology.IsBounded A) :
    BddAbove (φ '' A) := by
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  exact ⟨‖φ‖ * max R 0, forall_mem_image.2 fun x hx ↦ (le_abs_self _).trans
    ((φ.le_opNorm x).trans (mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left R 0))
      (norm_nonneg _)))⟩

/-- Every point `x ∈ A` of a bounded set satisfies `φ x ≤ supportFun φ A`. -/
theorem le_supportFun (φ : StrongDual ℝ E) {A : Set E} (hA : Bornology.IsBounded A)
    {x : E} (hx : x ∈ A) : φ x ≤ supportFun φ A := by
  rw [supportFun_def]; exact le_csSup (bddAbove_apply_image φ hA) ⟨x, hx, rfl⟩

/-- If `A` is nonempty and `φ x ≤ c` for all `x ∈ A`, then `supportFun φ A ≤ c`. -/
theorem supportFun_le (φ : StrongDual ℝ E) {A : Set E} (hAne : A.Nonempty)
    {c : ℝ} (hc : ∀ x ∈ A, φ x ≤ c) : supportFun φ A ≤ c := by
  rw [supportFun_def]; exact csSup_le (hAne.image φ) (forall_mem_image.2 hc)

/-- Taking the closure preserves `supportFun`. -/
@[simp, grind =]
theorem supportFun_closure (φ : StrongDual ℝ E) (A : Set E) :
    supportFun φ (closure A) = supportFun φ A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [supportFun_def]
  by_cases hbdd : BddAbove (φ '' A)
  · have hpre : closure A ⊆ φ ⁻¹' Set.Iic (sSup (φ '' A)) :=
      closure_minimal (image_subset_iff.mp (forall_mem_image.2 fun y hy ↦
        le_csSup hbdd ⟨y, hy, rfl⟩)) (isClosed_Iic.preimage φ.continuous)
    have hbdd_cl : BddAbove (φ '' closure A) :=
      ⟨sSup (φ '' A), forall_mem_image.2 fun _ hx ↦ hpre hx⟩
    rw [supportFun_def, supportFun_def]
    exact le_antisymm (csSup_le (hAne.closure.image φ) (forall_mem_image.2 fun _ hx ↦ hpre hx))
      (csSup_le (hAne.image φ) (forall_mem_image.2 fun x hx ↦
        le_csSup hbdd_cl ⟨x, subset_closure hx, rfl⟩))
  · have hnbdd_cl : ¬ BddAbove (φ '' closure A) :=
      fun h ↦ hbdd (h.mono (image_mono subset_closure))
    rw [supportFun_def, supportFun_def, Real.sSup_of_not_bddAbove hnbdd_cl,
      Real.sSup_of_not_bddAbove hbdd]

/-- Support function of a singleton `{x}` equals `φ x`. -/
@[simp, grind =]
theorem supportFun_singleton (φ : StrongDual ℝ E) (x : E) : supportFun φ {x} = φ x := by
  simp [supportFun_def]

/-- Additivity of `supportFun` under Minkowski addition of nonempty bounded sets. -/
theorem supportFun_add (φ : StrongDual ℝ E) {A B : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    supportFun φ (A + B) = supportFun φ A + supportFun φ B := by
  have himg : φ '' (A + B) = φ '' A + φ '' B := by
    ext r; simp only [mem_image, Set.mem_add]
    exact ⟨by rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩;
               exact ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, (map_add φ a b).symm⟩,
      by rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩;
         exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add φ a b⟩⟩
  rw [supportFun_def, supportFun_def, supportFun_def, himg]
  exact csSup_add (hAne.image φ) (bddAbove_apply_image φ hA)
    (hBne.image φ) (bddAbove_apply_image φ hB)

/-- Additivity of `supportFun` under closed Minkowski addition on bounded `NonemptyCloseds E`. -/
theorem supportFun_closedAdd (φ : StrongDual ℝ E) {A B : NonemptyCloseds E}
    (hA : Bornology.IsBounded (A : Set E)) (hB : Bornology.IsBounded (B : Set E)) :
    supportFun φ (closedAdd A B : Set E) =
      supportFun φ (A : Set E) + supportFun φ (B : Set E) := by
  rw [coe_closedAdd, supportFun_closure]; exact supportFun_add φ A.nonempty B.nonempty hA hB

/-- Positive homogeneity of `supportFun` for `c ≥ 0`. -/
theorem supportFun_smul_nonneg (φ : StrongDual ℝ E) {c : ℝ} (hc : 0 ≤ c) (A : Set E) :
    supportFun φ (c • A) = c * supportFun φ A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [supportFun_def]
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [Set.zero_smul_set hAne, show (0 : Set E) = {0} from rfl,
      supportFun_singleton, map_zero, zero_mul]
  have himg : φ '' (c • A) = (fun r : ℝ ↦ c * r) '' (φ '' A) := by
    ext r; simp only [mem_image, Set.mem_smul_set]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨φ a, ⟨a, ha, rfl⟩, by simp [map_smul]⟩,
      by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨c • a, ⟨a, ha, rfl⟩, by simp [map_smul]⟩⟩
  rw [supportFun_def, supportFun_def, himg]
  by_cases hbdd : BddAbove (φ '' A)
  · have hbdd_c : BddAbove ((fun r : ℝ ↦ c * r) '' (φ '' A)) := ⟨c * sSup (φ '' A),
      forall_mem_image.2 fun r hr ↦ mul_le_mul_of_nonneg_left (le_csSup hbdd hr) hc_pos.le⟩
    refine le_antisymm (csSup_le ((hAne.image φ).image _) (forall_mem_image.2 fun r hr ↦
      mul_le_mul_of_nonneg_left (le_csSup hbdd hr) hc_pos.le)) ?_
    rw [← le_inv_mul_iff₀ hc_pos]
    exact csSup_le (hAne.image φ) fun r hr ↦
      (le_inv_mul_iff₀ hc_pos).mpr (le_csSup hbdd_c ⟨r, hr, rfl⟩)
  · have hnbdd_c : ¬ BddAbove ((fun r : ℝ ↦ c * r) '' (φ '' A)) :=
      fun ⟨M, hM⟩ ↦ hbdd ⟨c⁻¹ * M, fun r hr ↦ (le_inv_mul_iff₀ hc_pos).mpr (hM ⟨r, hr, rfl⟩)⟩
    rw [Real.sSup_of_not_bddAbove hnbdd_c, Real.sSup_of_not_bddAbove hbdd, mul_zero]

/-- For `‖φ‖ ≤ 1`, `|supportFun φ A - supportFun φ B|` is bounded by `Metric.hausdorffDist A B`. -/
theorem supportFun_sub_abs_le_hausdorffDist {φ : StrongDual ℝ E} (hφ : ‖φ‖ ≤ 1)
    {A B : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    |supportFun φ A - supportFun φ B| ≤ Metric.hausdorffDist A B := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hA hB
  have hdir : ∀ X Y : Set E, X.Nonempty → Y.Nonempty →
      Bornology.IsBounded X → Bornology.IsBounded Y → Metric.hausdorffEDist X Y ≠ ⊤ →
      supportFun φ X - supportFun φ Y ≤ Metric.hausdorffDist X Y := by
    intro X Y hXne _ _ hYbdd hfinXY
    rw [sub_le_iff_le_add']
    refine supportFun_le φ hXne fun x hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hx (lt_add_of_pos_right _ hε) hfinXY
    have hxy' : ‖x - y‖ ≤ Metric.hausdorffDist X Y + ε := by simpa [dist_eq_norm] using hxy.le
    have hbound : φ (x - y) ≤ Metric.hausdorffDist X Y + ε := (le_abs_self _).trans
      ((φ.le_opNorm _).trans
        ((mul_le_mul hφ hxy' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
    rw [show φ x = φ y + φ (x - y) by simp [map_sub]]; linarith [le_supportFun φ hYbdd hy]
  rw [abs_sub_le_iff]
  refine ⟨hdir A B hAne hBne hA hB hfin, ?_⟩
  have hfin' : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
  simpa [Metric.hausdorffDist_comm] using hdir B A hBne hAne hB hA hfin'

/-- Boundedness above of `|supportFun φ A - supportFun φ B|` on the dual closed unit ball. -/
theorem bddAbove_abs_supportFun_sub {A B : Set E} (hA : Bornology.IsBounded A)
    (hB : Bornology.IsBounded B) :
    BddAbove ((fun φ : StrongDual ℝ E ↦ |supportFun φ A - supportFun φ B|) ''
      Metric.closedBall 0 1) := by
  obtain ⟨Ra, hRa⟩ := hA.exists_norm_le
  obtain ⟨Rb, hRb⟩ := hB.exists_norm_le
  have hbound : ∀ {S : Set E} {R : ℝ}, (∀ x ∈ S, ‖x‖ ≤ R) → ∀ φ : StrongDual ℝ E,
      ‖φ‖ ≤ 1 → |supportFun φ S| ≤ max R 0 := by
    intro S R hSR φ hφ1
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp [supportFun_def]
    have hpt : ∀ x ∈ S, |φ x| ≤ max R 0 := fun x hx ↦ (φ.le_opNorm x).trans
      ((mul_le_mul hφ1 ((hSR x hx).trans (le_max_left R 0)) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
    rw [abs_le]
    refine ⟨?_, supportFun_le φ hSne fun x hx ↦ (le_abs_self _).trans (hpt x hx)⟩
    have hneg : -(max R 0) ≤ φ hSne.some := by linarith [(neg_le_abs _).trans (hpt _ hSne.some_mem)]
    exact hneg.trans (le_supportFun φ (isBounded_iff_forall_norm_le.mpr ⟨R, hSR⟩) hSne.some_mem)
  exact ⟨max Ra 0 + max Rb 0, forall_mem_image.2 fun φ hφ ↦
    (abs_sub _ _).trans (add_le_add (hbound hRa φ (mem_closedBall_zero_iff.mp hφ))
      (hbound hRb φ (mem_closedBall_zero_iff.mp hφ)))⟩

private lemma sSup_closedBall_zero_one_eq_norm (φ : StrongDual ℝ E) :
    sSup (φ '' Metric.closedBall (0 : E) 1) = ‖φ‖ := by
  have hne : (φ '' Metric.closedBall (0 : E) 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr zero_le_one).image φ
  have hbdd : ∀ y ∈ φ '' Metric.closedBall (0 : E) 1, y ≤ ‖φ‖ :=
    forall_mem_image.2 fun x hx ↦ (le_abs_self _).trans
      (φ.unit_le_opNorm x (mem_closedBall_zero_iff.mp hx))
  refine le_antisymm (csSup_le hne hbdd) ?_
  rw [← φ.sSup_unitClosedBall_eq_norm]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
    (forall_mem_image.2 fun x hx ↦ ?_)
  have hneg : -x ∈ Metric.closedBall (0 : E) 1 := by
    simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.mp hx
  rw [Real.norm_eq_abs, abs_le]
  have h1 : φ (-x) ≤ sSup (φ '' Metric.closedBall (0 : E) 1) :=
    le_csSup ⟨‖φ‖, hbdd⟩ ⟨-x, hneg, rfl⟩
  exact ⟨by linarith [map_neg φ x], le_csSup ⟨‖φ‖, hbdd⟩ ⟨x, hx, rfl⟩⟩

private lemma infDist_le_sSup_supportFun_sub {A B : Set E} (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) (hBconv : Convex ℝ B)
    {x₀ : E} (hx₀ : x₀ ∈ A) :
    Metric.infDist x₀ B ≤ sSup ((fun φ : StrongDual ℝ E ↦ |supportFun φ A - supportFun φ B|) ''
      Metric.closedBall 0 1) := by
  set S := sSup ((fun φ : StrongDual ℝ E ↦ |supportFun φ A - supportFun φ B|) ''
    Metric.closedBall 0 1)
  have hSbdd := bddAbove_abs_supportFun_sub hAbdd hBbdd
  have ⟨xB, hxB⟩ := hBne
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hS0 : 0 ≤ S :=
    (abs_nonneg _).trans (le_csSup hSbdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  set r := S + ε
  have hr : 0 < r := by linarith
  set W : Set E := closure (B + Metric.closedBall 0 r)
  have hx₀W : x₀ ∈ W := by
    by_contra hx₀_notMem
    obtain ⟨ψ, u, hψW, hψx₀⟩ := geometric_hahn_banach_closed_point
      ((hBconv.add (convex_closedBall 0 r)).closure) isClosed_closure hx₀_notMem
    have hxB_mem : xB ∈ W :=
      subset_closure ⟨xB, hxB, 0, Metric.mem_closedBall_self hr.le, add_zero _⟩
    have hψ_ne : ψ ≠ 0 := by
      rintro rfl; linarith [show (0 : ℝ) < u from by simpa using hψW xB hxB_mem,
        show u < (0 : ℝ) from by simpa using hψx₀]
    have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ_ne
    set φ : StrongDual ℝ E := ‖ψ‖⁻¹ • ψ
    have hφ_norm : ‖φ‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hψ_pos.ne']
    have hφ_le : ∀ y ∈ B, φ y + r ≤ ‖ψ‖⁻¹ * u := fun y hy ↦ by
      have hbz : ∀ z ∈ Metric.closedBall (0 : E) 1, φ z ≤ r⁻¹ * (‖ψ‖⁻¹ * u - φ y) := fun z hz ↦ by
        have hrz : r • z ∈ Metric.closedBall (0 : E) r := by
          rw [mem_closedBall_zero_iff] at hz ⊢; rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
        have hφu : φ (y + r • z) < ‖ψ‖⁻¹ * u := by
          simpa [φ, smul_eq_mul] using mul_lt_mul_of_pos_left
            (hψW _ (subset_closure ⟨y, hy, r • z, hrz, rfl⟩)) (inv_pos.mpr hψ_pos)
        rw [map_add, map_smul, smul_eq_mul] at hφu; rw [le_inv_mul_iff₀ hr, mul_comm r]; linarith
      have hsup : sSup (φ '' Metric.closedBall (0 : E) 1) ≤ r⁻¹ * (‖ψ‖⁻¹ * u - φ y) :=
        csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image φ) (forall_mem_image.2 hbz)
      rw [sSup_closedBall_zero_one_eq_norm φ, hφ_norm, le_inv_mul_iff₀ hr, mul_one] at hsup
      linarith
    have hB_sup : supportFun φ B ≤ ‖ψ‖⁻¹ * u - r :=
      supportFun_le φ hBne fun y hy ↦ by linarith [hφ_le y hy]
    have hφx₀ : ‖ψ‖⁻¹ * u < φ x₀ := by
      simpa [φ, smul_eq_mul] using mul_lt_mul_of_pos_left hψx₀ (inv_pos.mpr hψ_pos)
    have hdiff : r < |supportFun φ A - supportFun φ B| :=
      lt_of_lt_of_le (by linarith [le_supportFun φ hAbdd hx₀]) (le_abs_self _)
    linarith [le_csSup hSbdd ⟨φ, by rw [mem_closedBall_zero_iff, hφ_norm], rfl⟩]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨w, ⟨y, hy, z, hz, rfl⟩, hwdist⟩ := Metric.mem_closure_iff.mp hx₀W δ hδ
  have hzy : dist (y + z) y ≤ r := by simpa [dist_eq_norm, mem_closedBall_zero_iff] using hz
  calc Metric.infDist x₀ B ≤ dist x₀ y := Metric.infDist_le_dist_of_mem hy
    _ ≤ dist x₀ (y + z) + dist (y + z) y := dist_triangle _ _ _
    _ ≤ r + δ := by linarith

/-- The Hausdorff distance between two nonempty bounded convex subsets of a real normed space
equals the supremum of `|supportFun φ A - supportFun φ B|` over the dual closed unit ball. -/
theorem hausdorffDist_eq_sSup_supportFun {A B : Set E} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B)
    (hAconv : Convex ℝ A) (hBconv : Convex ℝ B) :
    Metric.hausdorffDist A B =
      sSup ((fun φ : StrongDual ℝ E ↦ |supportFun φ A - supportFun φ B|) ''
        Metric.closedBall 0 1) := by
  have hne : ((fun φ : StrongDual ℝ E ↦ |supportFun φ A - supportFun φ B|) ''
      Metric.closedBall 0 1).Nonempty := (Metric.nonempty_closedBall.mpr zero_le_one).image _
  have hS0 : 0 ≤ sSup ((fun φ : StrongDual ℝ E ↦ |supportFun φ A - supportFun φ B|) ''
      Metric.closedBall 0 1) :=
    (abs_nonneg _).trans (le_csSup (bddAbove_abs_supportFun_sub hAbdd hBbdd)
      ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  refine le_antisymm ?_ (csSup_le hne (forall_mem_image.2 fun φ hφ ↦
    supportFun_sub_abs_le_hausdorffDist (mem_closedBall_zero_iff.mp hφ) hAne hBne hAbdd hBbdd))
  refine Metric.hausdorffDist_le_of_infDist hS0
    (fun x hx ↦ infDist_le_sSup_supportFun_sub hBne hAbdd hBbdd hBconv hx) fun y hy ↦ ?_
  have hsymm : (fun φ : StrongDual ℝ E ↦ |supportFun φ B - supportFun φ A|) =
      (fun φ : StrongDual ℝ E ↦ |supportFun φ A - supportFun φ B|) :=
    funext fun _ ↦ abs_sub_comm _ _
  simpa [hsymm] using infDist_le_sSup_supportFun_sub hAne hBbdd hAbdd hAconv hy

/-- Support-function formula for Hausdorff distance specialized to `boundedConvexCloseds E`. -/
theorem hausdorffDist_eq_sSup_supportFun_closeds {A B : NonemptyCloseds E}
    (hA : A ∈ boundedConvexCloseds E) (hB : B ∈ boundedConvexCloseds E) :
    Metric.hausdorffDist (A : Set E) (B : Set E) =
      sSup ((fun φ : StrongDual ℝ E ↦
        |supportFun φ (A : Set E) - supportFun φ (B : Set E)|) '' Metric.closedBall 0 1) :=
  hausdorffDist_eq_sSup_supportFun A.nonempty B.nonempty hA.1 hB.1 hA.2 hB.2

/-- Support-function formula for `hausdorffNorm A` of a nonempty bounded set. -/
theorem hausdorffNorm_eq_sSup_supportFun {A : Set E} (hAne : A.Nonempty)
    (hAbdd : Bornology.IsBounded A) :
    hausdorffNorm A =
      sSup ((fun φ : StrongDual ℝ E ↦ |supportFun φ A|) '' Metric.closedBall 0 1) := by
  have hne : ((fun φ : StrongDual ℝ E ↦ |supportFun φ A|) '' Metric.closedBall 0 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr zero_le_one).image _
  have hbdd : ∀ y ∈ (fun φ : StrongDual ℝ E ↦ |supportFun φ A|) '' Metric.closedBall 0 1,
      y ≤ hausdorffNorm A := forall_mem_image.2 fun φ hφ ↦ by
    have h0 : supportFun φ ({0} : Set E) = 0 := by simp
    simpa [h0, hausdorffNorm_def] using supportFun_sub_abs_le_hausdorffDist
      (mem_closedBall_zero_iff.mp hφ) hAne (singleton_nonempty 0) hAbdd isBounded_singleton
  refine le_antisymm ?_ (csSup_le hne hbdd)
  rw [hausdorffNorm_eq_sSup_norm]
  refine csSup_le (hAne.image _) (forall_mem_image.2 fun x hx ↦ ?_)
  obtain ⟨φ, hφ1, hφx⟩ := exists_dual_vector'' ℝ x
  exact hφx.symm.le.trans ((le_supportFun φ hAbdd hx).trans ((le_abs_self _).trans
    (le_csSup ⟨hausdorffNorm A, hbdd⟩ ⟨φ, mem_closedBall_zero_iff.mpr hφ1, rfl⟩)))

end SupportFunction

end Papers.arxiv_0805_3912
