module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Naeem, "Cohen-Macaulay monomial
   ideals of codimension 2", arXiv:0804.0475 (v1), https://arxiv.org/abs/0804.0475. Original paper
   copyright (c) 2008 Muhammad Naeem, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.RingTheory.CohenMacaulay.PerfectModule
public import PaperLib.RingTheory.GradedResolution.BettiTable
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.HilbertBurch.Basic
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Core Definitions for Cohen–Macaulay Monomial Ideals of Codimension 2

This module defines the shared mathematical objects and canonical predicates for the formalization
of Muhammad Naeem, *Cohen-Macaulay monomial ideals of codimension 2* (`arXiv:0804.0475v1`),
under standard Lean axioms:

1. **Ideal predicates**: `IsCohenMacaulayMonomialCodimTwo` and `HasLinearResolution` on
   `Ideal (MvPolynomial σ K)`, built on `MvPolynomial.IsMonomialIdeal`,
   `TauCeti.Ring.IsCohenMacaulay`, `Ideal.height`, `TauCeti.mvPolynomialGrade`, and
   `TauCeti.GradedProjectiveResolution.IsShiftLinear`.
2. **Monic monomial arithmetic and Taylor relations**: `IsMonicMonomial`, `monicExponent`,
   `monicLcm`, `monicGcd`, `taylorCoeff`, `taylorRelation`, `monomialGenLin`, and `syzygyModule`.
3. **Tree geodesic step maps and relation matrices**: `firstStep` ($b(i, j)$), `lastStep`
   ($e(i, j)$), `edgeRelationRow`, `treeRelationMatrix`, `genericVar`, `genericMatrix`
   ($A(\Gamma)$), `genericStarFourMatrix`, `IsTreeEdgeListing`, `substitutedTreeGen`,
   `substitutedTreeIdeal`, `genericTreeGen`, `genericTreeIdeal`, and `rowMatrixSignedMinor`.
4. **Minimal monomial generator indexings, Hilbert–Burch Taylor matrices, relation trees, and
   Taylor graphs**: `MinimalGenerators`, `canonicalMinimalGen`, `IsMinimalMonomialGenIndexing`,
   `IsHilbertBurchTaylorRows`, `graphOfEdges`, `relationTreesOfIndexing`, `relationTrees`
   ($\mathcal{T}(I)$), `taylorGraphOfIndexing`, `taylorGraph` ($G(I)$), and
   `spanningTreeGraphs` ($\mathcal{T}(G)$).

## Main declarations

* `Papers.arxiv_0804_0475.IsCohenMacaulayMonomialCodimTwo`
* `Papers.arxiv_0804_0475.HasLinearResolution`
* `Papers.arxiv_0804_0475.firstStep`, `Papers.arxiv_0804_0475.lastStep`
* `Papers.arxiv_0804_0475.genericMatrix`, `Papers.arxiv_0804_0475.genericTreeIdeal`
* `Papers.arxiv_0804_0475.relationTrees`, `Papers.arxiv_0804_0475.taylorGraph`

## Source correspondence

* Section 1 (`main.tex` lines 287–363): `taylorCoeff`, `taylorRelation`,
  `syzygyModule`, `IsHilbertBurchTaylorRows`, `relationTrees`, `genericMatrix`,
  `genericStarFourMatrix`, `genericTreeIdeal`
* Definition 1.1 (`main.tex` lines 364–372): `firstStep`, `lastStep`
* Section 2 (`main.tex` lines 828–840): `spanningTreeGraphs`, `taylorGraph`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_0804_0475

/-! ### 1. Cohen–Macaulay codimension-2 and linear-resolution predicates -/

section IdealPredicates

universe u v

/-- An ideal `I` in `MvPolynomial σ K` is a Cohen–Macaulay monomial ideal of codimension `2` if it
is a monomial ideal, the quotient ring `MvPolynomial σ K ⧸ I` is Cohen–Macaulay, and `I` has
height `2`. -/
def IsCohenMacaulayMonomialCodimTwo {σ : Type u} {K : Type v} [Field K]
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  MvPolynomial.IsMonomialIdeal I ∧ TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ K ⧸ I) ∧
    I.height = 2

/-- Definitional unfolding of `IsCohenMacaulayMonomialCodimTwo`. -/
theorem isCohenMacaulayMonomialCodimTwo_def {σ : Type u} {K : Type v} [Field K]
    (I : Ideal (MvPolynomial σ K)) :
    IsCohenMacaulayMonomialCodimTwo I =
      (MvPolynomial.IsMonomialIdeal I ∧ TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ K ⧸ I) ∧
        I.height = 2) := by rfl

@[simp, grind =]
theorem isCohenMacaulayMonomialCodimTwo_iff {σ : Type u} {K : Type v} [Field K]
    {I : Ideal (MvPolynomial σ K)} :
    IsCohenMacaulayMonomialCodimTwo I ↔
      MvPolynomial.IsMonomialIdeal I ∧ TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ K ⧸ I) ∧
        I.height = 2 := by rfl

/-- A homogeneous ideal `I` in `MvPolynomial σ K` has a linear resolution if, as a graded module
under the standard polynomial grading `TauCeti.mvPolynomialGrade σ K`, it admits a `d`-linear
graded projective resolution for some generating degree `d : ℕ`. -/
def HasLinearResolution {σ : Type u} {K : Type v} [Field K]
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) :=
    TauCeti.mvPolynomialGradedAlgebra σ K
  ∃ (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade σ K)) (d : ℕ)
    (r : TauCeti.GradedProjectiveResolution.{v, max u v, max u v, max u v}
      (TauCeti.mvPolynomialGrade σ K)
      (TauCeti.GradedModuleCat.ofIdeal (TauCeti.mvPolynomialGrade σ K) I hI).grading),
    r.IsShiftLinear (d : ℤ)

/-- Definitional unfolding of `HasLinearResolution`. -/
theorem hasLinearResolution_def {σ : Type u} {K : Type v} [Field K]
    (I : Ideal (MvPolynomial σ K)) :
    HasLinearResolution I =
      (let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) :=
        TauCeti.mvPolynomialGradedAlgebra σ K
      ∃ (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade σ K)) (d : ℕ)
        (r : TauCeti.GradedProjectiveResolution.{v, max u v, max u v, max u v}
          (TauCeti.mvPolynomialGrade σ K)
          (TauCeti.GradedModuleCat.ofIdeal (TauCeti.mvPolynomialGrade σ K) I hI).grading),
        r.IsShiftLinear (d : ℤ)) := by rfl

theorem hasLinearResolution_iff {σ : Type u} {K : Type v} [Field K]
    {I : Ideal (MvPolynomial σ K)} :
    HasLinearResolution I ↔
      let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) :=
        TauCeti.mvPolynomialGradedAlgebra σ K
      ∃ (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade σ K)) (d : ℕ)
        (r : TauCeti.GradedProjectiveResolution.{v, max u v, max u v, max u v}
          (TauCeti.mvPolynomialGrade σ K)
          (TauCeti.GradedModuleCat.ofIdeal (TauCeti.mvPolynomialGrade σ K) I hI).grading),
        r.IsShiftLinear (d : ℤ) := by rfl

end IdealPredicates

/-! ### 2. Monic monomial arithmetic and Taylor coefficients -/

section MonomialArithmetic

/-- Predicate stating that `u : MvPolynomial σ R` is a monic monomial `monomial α 1`. -/
def IsMonicMonomial {σ R : Type*} [CommSemiring R] (u : MvPolynomial σ R) : Prop :=
  ∃ α : σ →₀ ℕ, u = MvPolynomial.monomial α 1

/-- Definitional unfolding of `IsMonicMonomial`. -/
theorem isMonicMonomial_def {σ R : Type*} [CommSemiring R] (u : MvPolynomial σ R) :
    IsMonicMonomial u = ∃ α : σ →₀ ℕ, u = MvPolynomial.monomial α 1 := by rfl

@[grind =]
theorem isMonicMonomial_iff {σ R : Type*} [CommSemiring R] {u : MvPolynomial σ R} :
    IsMonicMonomial u ↔ ∃ α : σ →₀ ℕ, u = MvPolynomial.monomial α 1 := by rfl

@[simp]
theorem isMonicMonomial_monomial_one {σ R : Type*} [CommSemiring R] (α : σ →₀ ℕ) :
    IsMonicMonomial (MvPolynomial.monomial α (1 : R)) := ⟨α, rfl⟩

@[simp]
theorem isMonicMonomial_one {σ R : Type*} [CommSemiring R] :
    IsMonicMonomial (1 : MvPolynomial σ R) := ⟨0, by simp⟩

@[simp]
theorem isMonicMonomial_X {σ R : Type*} [CommSemiring R] (s : σ) :
    IsMonicMonomial (MvPolynomial.X s : MvPolynomial σ R) := ⟨Finsupp.single s 1, rfl⟩

/-- The product of two monic monomials is a monic monomial. -/
theorem IsMonicMonomial.mul {σ R : Type*} [CommSemiring R] {u v : MvPolynomial σ R}
    (hu : IsMonicMonomial u) (hv : IsMonicMonomial v) : IsMonicMonomial (u * v) := by
  obtain ⟨α, rfl⟩ := hu
  obtain ⟨β, rfl⟩ := hv
  exact ⟨α + β, by rw [MvPolynomial.monomial_mul_monomial, mul_one]⟩

/-- Any finite product of monic monomials is a monic monomial. -/
theorem IsMonicMonomial.prod {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    {f : ι → MvPolynomial σ R} (hf : ∀ i ∈ s, IsMonicMonomial (f i)) :
    IsMonicMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
      rw [Finset.prod_insert has]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Exponent vector of a monic monomial `u : MvPolynomial σ R` (and `0` if `u` is not a monic
monomial). -/
noncomputable def monicExponent {σ R : Type*} [CommSemiring R] (u : MvPolynomial σ R) : σ →₀ ℕ := by
  classical
  exact if h : ∃ α : σ →₀ ℕ, u = MvPolynomial.monomial α 1 then Exists.choose h else 0

@[simp]
theorem monicExponent_monomial_one {σ R : Type*} [CommSemiring R] [Nontrivial R] (α : σ →₀ ℕ) :
    monicExponent (MvPolynomial.monomial α (1 : R)) = α := by
  classical
  simp only [monicExponent]
  split_ifs with h
  · exact ((MvPolynomial.monomial_left_inj (one_ne_zero : (1 : R) ≠ 0)).mp
      (Exists.choose_spec h)).symm
  · exact False.elim (h ⟨α, rfl⟩)

/-- Reconstructing a monic monomial from `monicExponent`. -/
theorem monomial_monicExponent {σ R : Type*} [CommSemiring R] {u : MvPolynomial σ R}
    (hu : IsMonicMonomial u) : MvPolynomial.monomial (monicExponent u) (1 : R) = u := by
  classical
  simp only [monicExponent]
  split_ifs with h
  · exact (Exists.choose_spec h).symm
  · exact False.elim (h hu)

/-- Canonical monic least common multiple of two monic monomials `u, v` (and `0` otherwise). -/
noncomputable def monicLcm {σ R : Type*} [CommSemiring R]
    (u v : MvPolynomial σ R) : MvPolynomial σ R := by
  classical
  exact if IsMonicMonomial u ∧ IsMonicMonomial v then
    MvPolynomial.monomial (monicExponent u ⊔ monicExponent v) 1
  else 0

@[simp]
theorem monicLcm_monomial_one {σ R : Type*} [CommSemiring R] [Nontrivial R] (α β : σ →₀ ℕ) :
    monicLcm (MvPolynomial.monomial α (1 : R)) (MvPolynomial.monomial β (1 : R)) =
      MvPolynomial.monomial (α ⊔ β) (1 : R) := by
  classical
  simp only [monicLcm]
  split_ifs with h
  · rw [monicExponent_monomial_one, monicExponent_monomial_one]
  · exact False.elim (h ⟨⟨α, rfl⟩, ⟨β, rfl⟩⟩)

/-- Canonical monic greatest common divisor of two monic monomials `u, v` (and `0` otherwise). -/
noncomputable def monicGcd {σ R : Type*} [CommSemiring R]
    (u v : MvPolynomial σ R) : MvPolynomial σ R := by
  classical
  exact if IsMonicMonomial u ∧ IsMonicMonomial v then
    MvPolynomial.monomial (monicExponent u ⊓ monicExponent v) 1
  else 0

@[simp]
theorem monicGcd_monomial_one {σ R : Type*} [CommSemiring R] [Nontrivial R] (α β : σ →₀ ℕ) :
    monicGcd (MvPolynomial.monomial α (1 : R)) (MvPolynomial.monomial β (1 : R)) =
      MvPolynomial.monomial (α ⊓ β) (1 : R) := by
  classical
  simp only [monicGcd]
  split_ifs with h
  · rw [monicExponent_monomial_one, monicExponent_monomial_one]
  · exact False.elim (h ⟨⟨α, rfl⟩, ⟨β, rfl⟩⟩)

/-- Taylor quotient monomial `u_{ij} = u_j / gcd(u_i, u_j)` for a family `u : V → MvPolynomial σ R`
of monic monomials. -/
noncomputable def taylorCoeff {V σ R : Type*} [CommSemiring R]
    (u : V → MvPolynomial σ R) (i j : V) : MvPolynomial σ R :=
  MvPolynomial.monomial (monicExponent (u j) - monicExponent (u i)) 1

/-- Definitional formula for `taylorCoeff`. -/
theorem taylorCoeff_def {V σ R : Type*} [CommSemiring R]
    (u : V → MvPolynomial σ R) (i j : V) :
    taylorCoeff u i j =
      MvPolynomial.monomial (monicExponent (u j) - monicExponent (u i)) 1 := by rfl

@[simp]
theorem taylorCoeff_apply_monomial_one {V σ R : Type*} [CommSemiring R] [Nontrivial R]
    (α : V → σ →₀ ℕ) (i j : V) :
    taylorCoeff (fun k ↦ MvPolynomial.monomial (α k) (1 : R)) i j =
      MvPolynomial.monomial (α j - α i) (1 : R) := by
  simp [taylorCoeff_def]

/-- Multiplying `u_i` by `u_{ij}` yields `lcm(u_i, u_j)`. -/
theorem taylorCoeff_mul_eq_monicLcm {V σ R : Type*} [CommSemiring R] [Nontrivial R]
    {u : V → MvPolynomial σ R} (hu : ∀ k, IsMonicMonomial (u k)) (i j : V) :
    taylorCoeff u i j * u i = monicLcm (u i) (u j) := by
  obtain ⟨α, hα⟩ := hu i
  obtain ⟨β, hβ⟩ := hu j
  rw [taylorCoeff_def, hα, hβ, monicExponent_monomial_one, monicExponent_monomial_one,
    monicLcm_monomial_one, MvPolynomial.monomial_mul_monomial, mul_one]
  refine congrArg (fun γ ↦ MvPolynomial.monomial γ (1 : R)) ?_
  ext s
  simp [tsub_add_eq_max, max_comm]

/-- Every `taylorCoeff u i j` is a monic monomial. -/
theorem taylorCoeff_isMonicMonomial {V σ R : Type*} [CommSemiring R]
    (u : V → MvPolynomial σ R) (i j : V) :
    IsMonicMonomial (taylorCoeff u i j) :=
  ⟨monicExponent (u j) - monicExponent (u i), by rfl⟩

end MonomialArithmetic

/-! ### 3. Geodesic step maps `b(i, j)` and `e(i, j)` on a tree -/

section GeodesicSteps

variable {V : Type*} {Γ : SimpleGraph V}

/-- First step `b(i, j)` along the unique simple path from `i` to `j` in a tree `Γ` (`i` itself if
`i = j`). -/
noncomputable def firstStep (hΓ : Γ.IsTree) (i j : V) : V :=
  (hΓ.uniquePath i j).snd

/-- Penultimate vertex `e(i, j)` along the unique simple path from `i` to `j` in a tree `Γ` (`j`
itself if `i = j`). -/
noncomputable def lastStep (hΓ : Γ.IsTree) (i j : V) : V :=
  (hΓ.uniquePath j i).snd

/-- Definitional formula for `firstStep`. -/
theorem firstStep_def (hΓ : Γ.IsTree) (i j : V) :
    firstStep hΓ i j = (hΓ.uniquePath i j).snd := by rfl

/-- Definitional formula for `lastStep`. -/
theorem lastStep_def (hΓ : Γ.IsTree) (i j : V) :
    lastStep hΓ i j = (hΓ.uniquePath j i).snd := by rfl

@[simp]
theorem firstStep_self (hΓ : Γ.IsTree) (i : V) : firstStep hΓ i i = i := by
  simp [firstStep_def]

@[simp]
theorem lastStep_self (hΓ : Γ.IsTree) (i : V) : lastStep hΓ i i = i := by
  simp [lastStep_def]

/-- Reversing endpoints exchanges `lastStep` and `firstStep`. -/
theorem lastStep_eq_firstStep_symm (hΓ : Γ.IsTree) (i j : V) :
    lastStep hΓ i j = firstStep hΓ j i := by rfl

/-- Reversing endpoints exchanges `firstStep` and `lastStep`. -/
theorem firstStep_eq_lastStep_symm (hΓ : Γ.IsTree) (i j : V) :
    firstStep hΓ i j = lastStep hΓ j i := by rfl

/-- For `i ≠ j`, `i` is adjacent to `firstStep hΓ i j` in `Γ`. -/
theorem adj_firstStep (hΓ : Γ.IsTree) {i j : V} (hij : i ≠ j) :
    Γ.Adj i (firstStep hΓ i j) :=
  (hΓ.uniquePath i j).adj_snd (SimpleGraph.Walk.not_nil_of_ne hij)

/-- For `i ≠ j`, `lastStep hΓ i j` is adjacent to `j` in `Γ`. -/
theorem adj_lastStep (hΓ : Γ.IsTree) {i j : V} (hij : i ≠ j) :
    Γ.Adj (lastStep hΓ i j) j :=
  (adj_firstStep hΓ hij.symm).symm

/-- For `i ≠ j`, `i` is distinct from `firstStep hΓ i j`. -/
theorem ne_firstStep (hΓ : Γ.IsTree) {i j : V} (hij : i ≠ j) :
    i ≠ firstStep hΓ i j :=
  (adj_firstStep hΓ hij).ne

/-- For `i ≠ j`, `lastStep hΓ i j` is distinct from `j`. -/
theorem ne_lastStep (hΓ : Γ.IsTree) {i j : V} (hij : i ≠ j) :
    lastStep hΓ i j ≠ j :=
  (adj_lastStep hΓ hij).ne

/-- Along an edge `Γ.Adj i j`, `firstStep hΓ i j = j`. -/
theorem firstStep_eq_of_adj (hΓ : Γ.IsTree) {i j : V} (hadj : Γ.Adj i j) :
    firstStep hΓ i j = j := by
  have hp : (SimpleGraph.Walk.cons hadj .nil : Γ.Walk i j).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
  have heq : hΓ.uniquePath i j = SimpleGraph.Walk.cons hadj .nil :=
    (hΓ.uniquePath_eq_of_isPath hp).symm
  simp [firstStep_def, heq]

/-- Along an edge `Γ.Adj i j`, `lastStep hΓ i j = i`. -/
theorem lastStep_eq_of_adj (hΓ : Γ.IsTree) {i j : V} (hadj : Γ.Adj i j) :
    lastStep hΓ i j = i :=
  firstStep_eq_of_adj hΓ hadj.symm

/-- `firstStep hΓ i j` lies on the support of `hΓ.uniquePath i j`. -/
theorem firstStep_mem_support (hΓ : Γ.IsTree) {i j : V} :
    firstStep hΓ i j ∈ (hΓ.uniquePath i j).support := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [firstStep_def, SimpleGraph.Walk.snd]
    exact (hΓ.uniquePath i j).getVert_mem_support 1

/-- Stepping from `i` to `firstStep hΓ i j` strictly decreases tree distance to `j` when `i ≠ j`.
-/
theorem dist_firstStep_lt (hΓ : Γ.IsTree) {i j : V} (hij : i ≠ j) :
    Γ.dist (firstStep hΓ i j) j < Γ.dist i j := by
  have hsplit := hΓ.uniquePath_append_of_mem_support (u := i) (v := firstStep hΓ i j)
    (w := j) (firstStep_mem_support hΓ)
  have hstep : hΓ.uniquePath i (firstStep hΓ i j) =
      SimpleGraph.Walk.cons (adj_firstStep hΓ hij) .nil :=
    (hΓ.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (by simp [(adj_firstStep hΓ hij).ne]))).symm
  rw [hstep, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append] at hsplit
  rw [← hΓ.uniquePath_length_eq_dist i j, ← hΓ.uniquePath_length_eq_dist (firstStep hΓ i j) j,
    ← hsplit, SimpleGraph.Walk.length_cons]
  exact Nat.lt_succ_self _

/-- For `v ≠ o`, `firstStep hΓ v o` equals the rooted parent `hΓ.treeParent o v`. -/
theorem firstStep_eq_treeParent_of_ne (hΓ : Γ.IsTree) {o v : V} (hvo : v ≠ o) :
    firstStep hΓ v o = hΓ.treeParent o v := by
  symm
  rw [hΓ.treeParent_eq_iff hvo, hΓ.isChild_def]
  refine ⟨adj_lastStep hΓ hvo.symm, ?_⟩
  rw [hΓ.isAncestor_def, ← hΓ.uniquePath_reverse v o, SimpleGraph.Walk.support_reverse,
    List.mem_reverse]
  exact firstStep_mem_support hΓ

private lemma snd_concat {u v w : V} {p : Γ.Walk u v} (hnp : ¬ p.Nil) (hadj : Γ.Adj v w) :
    (p.concat hadj).snd = p.snd := by
  cases p with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hnp
  | cons h q =>
      rw [SimpleGraph.Walk.concat_cons, SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.snd_cons]

/-- If `Γ.Adj i j` and `k ∉ {i, j}`, then `firstStep hΓ k i = firstStep hΓ k j`. -/
theorem firstStep_eq_firstStep_of_adj (hΓ : Γ.IsTree) {i j k : V} (hadj : Γ.Adj i j)
    (hki : k ≠ i) (hkj : k ≠ j) : firstStep hΓ k i = firstStep hΓ k j := by
  rcases hΓ.adj_iff_isChild_or_isChild (o := k) |>.mp hadj with hij | hji
  · have hcat : hΓ.uniquePath k j = (hΓ.uniquePath k i).concat hadj :=
      hΓ.isAcyclic.path_concat (hΓ.uniquePath_isPath k i) (hΓ.uniquePath_isPath k j)
        hadj hij.isAncestor
    rw [firstStep_def, firstStep_def, hcat]
    exact (snd_concat (SimpleGraph.Walk.not_nil_of_ne hki) hadj).symm
  · have hcat : hΓ.uniquePath k i = (hΓ.uniquePath k j).concat hadj.symm :=
      hΓ.isAcyclic.path_concat (hΓ.uniquePath_isPath k j) (hΓ.uniquePath_isPath k i)
        hadj.symm hji.isAncestor
    rw [firstStep_def, firstStep_def, hcat]
    exact snd_concat (SimpleGraph.Walk.not_nil_of_ne hkj) hadj.symm

/-- If `i ≠ j` are non-adjacent in a tree `Γ`, there exists an intermediate vertex `k ∉ {i, j}`
with `firstStep hΓ k i ≠ firstStep hΓ k j`. -/
theorem firstStep_ne_of_nonadj {i j : V} (hΓ : Γ.IsTree) (hij : i ≠ j) (hnadj : ¬ Γ.Adj i j) :
    ∃ k : V, k ≠ i ∧ k ≠ j ∧ firstStep hΓ k i ≠ firstStep hΓ k j := by
  let b := firstStep hΓ i j
  have hbi : b ≠ i := (adj_firstStep hΓ hij).ne.symm
  have hbj : b ≠ j := fun h ↦ hnadj (h ▸ adj_firstStep hΓ hij)
  refine ⟨b, hbi, hbj, ?_⟩
  have hbi_eq : firstStep hΓ b i = i := firstStep_eq_of_adj hΓ (adj_firstStep hΓ hij).symm
  have hbj_ne : firstStep hΓ b j ≠ i := by
    intro h
    have hlt := dist_firstStep_lt hΓ hij
    have hlt2 := dist_firstStep_lt hΓ hbj
    rw [h] at hlt2
    change Γ.dist b j < Γ.dist i j at hlt
    omega
  rw [hbi_eq]
  exact hbj_ne.symm

end GeodesicSteps

/-! ### 4. Relation matrices, generic tree ideals, and substituted tree ideals -/

section RelationMatrices

/-- Oriented row attached to an ordered pair of vertices `(i, j) : V × V`: `-u i j` in column `i`,
`+u j i` in column `j`, and `0` elsewhere (`0` everywhere when `i = j`). -/
def edgeRelationRow {V R : Type*} [CommRing R] [DecidableEq V]
    (u : V → V → R) (e : V × V) (l : V) : R :=
  if e.1 = e.2 then 0 else if l = e.1 then -u e.1 e.2 else if l = e.2 then u e.2 e.1 else 0

/-- Definitional formula for `edgeRelationRow`. -/
theorem edgeRelationRow_def {V R : Type*} [CommRing R] [DecidableEq V]
    (u : V → V → R) (e : V × V) :
    edgeRelationRow u e = fun l ↦
      if e.1 = e.2 then 0 else if l = e.1 then -u e.1 e.2 else if l = e.2 then u e.2 e.1 else 0 :=
  by rfl

@[simp]
theorem edgeRelationRow_diag {V R : Type*} [CommRing R] [DecidableEq V]
    (u : V → V → R) (i l : V) :
    edgeRelationRow u (i, i) l = 0 := by
  simp [edgeRelationRow]

@[simp]
theorem edgeRelationRow_fst {V R : Type*} [CommRing R] [DecidableEq V]
    (u : V → V → R) {i j : V} (hij : i ≠ j) :
    edgeRelationRow u (i, j) i = -u i j := by
  simp [edgeRelationRow, hij]

@[simp]
theorem edgeRelationRow_snd {V R : Type*} [CommRing R] [DecidableEq V]
    (u : V → V → R) {i j : V} (hij : i ≠ j) :
    edgeRelationRow u (i, j) j = u j i := by
  simp [edgeRelationRow, hij, hij.symm]

/-- `edgeRelationRow u (i, j) l = 0` outside `{i, j}`. -/
theorem edgeRelationRow_of_ne {V R : Type*} [CommRing R] [DecidableEq V]
    (u : V → V → R) {i j l : V} (hli : l ≠ i) (hlj : l ≠ j) :
    edgeRelationRow u (i, j) l = 0 := by
  simp [edgeRelationRow, hli, hlj]

/-- Matrix whose rows correspond to an indexed sequence `edges : Fin m → V × V` via
`edgeRelationRow u`. -/
def treeRelationMatrix {V R : Type*} [CommRing R] [DecidableEq V] {m : ℕ}
    (edges : Fin m → V × V) (u : V → V → R) : Matrix (Fin m) V R :=
  Matrix.of fun k l ↦ edgeRelationRow u (edges k) l

@[simp]
theorem treeRelationMatrix_apply {V R : Type*} [CommRing R] [DecidableEq V] {m : ℕ}
    (edges : Fin m → V × V) (u : V → V → R) (k : Fin m) (l : V) :
    treeRelationMatrix edges u k l = edgeRelationRow u (edges k) l := by rfl

/-- Generic monomial variable `x_{ij} : MvPolynomial (V × V) R`. -/
noncomputable def genericVar {V R : Type*} [CommSemiring R] (i j : V) : MvPolynomial (V × V) R :=
  MvPolynomial.X (i, j)

@[simp]
theorem genericVar_apply {V R : Type*} [CommSemiring R] (i j : V) :
    genericVar (R := R) i j = MvPolynomial.X (i, j) := by rfl

/-- Generic `m × (m + 1)` matrix `A(Γ)` associated to a vertex enumeration `verts : Fin (m + 1) ≃ V`
and edge enumeration `edges : Fin m → V × V`. -/
noncomputable def genericMatrix {V R : Type*} [CommRing R] [DecidableEq V] {m : ℕ}
    (verts : Fin (m + 1) ≃ V) (edges : Fin m → V × V) :
    Matrix (Fin m) (Fin (m + 1)) (MvPolynomial (V × V) R) :=
  Matrix.of fun k l ↦ edgeRelationRow (genericVar (V := V) (R := R)) (edges k) (verts l)

@[simp]
theorem genericMatrix_apply {V R : Type*} [CommRing R] [DecidableEq V] {m : ℕ}
    (verts : Fin (m + 1) ≃ V) (edges : Fin m → V × V) (k : Fin m) (l : Fin (m + 1)) :
    genericMatrix (R := R) verts edges k l =
      edgeRelationRow (genericVar (V := V) (R := R)) (edges k) (verts l) := by rfl

/-- Explicit 4-vertex star generic matrix `A(Γ)` with edges `{0, 1}`, `{1, 2}`, `{1, 3}` on
`Fin 4`. -/
noncomputable def genericStarFourMatrix (R : Type*) [CommRing R] :
    Matrix (Fin 3) (Fin 4) (MvPolynomial (Fin 4 × Fin 4) R) :=
  genericMatrix (Equiv.refl (Fin 4)) ![((0 : Fin 4), 1), (1, 2), (1, 3)]

/-- Entry verification for the 4-vertex star matrix `genericStarFourMatrix`. -/
theorem genericStarFourMatrix_entries (R : Type*) [CommRing R] :
    genericStarFourMatrix R 0 0 = -MvPolynomial.X (0, 1) ∧
    genericStarFourMatrix R 0 1 = MvPolynomial.X (1, 0) ∧
    genericStarFourMatrix R 1 1 = -MvPolynomial.X (1, 2) ∧
    genericStarFourMatrix R 1 2 = MvPolynomial.X (2, 1) ∧
    genericStarFourMatrix R 2 1 = -MvPolynomial.X (1, 3) ∧
    genericStarFourMatrix R 2 3 = MvPolynomial.X (3, 1) := by
  simp [genericStarFourMatrix]

/-- Edge-listing predicate for `edges : Fin m → V × V`: every entry is an edge of `Γ`,
`k ↦ s((edges k).1, (edges k).2)` is injective, and every edge of `Γ` is hit. -/
def IsTreeEdgeListing {V : Type*} (Γ : SimpleGraph V) {m : ℕ}
    (edges : Fin m → V × V) : Prop :=
  (∀ k : Fin m, Γ.Adj (edges k).1 (edges k).2) ∧
    (Function.Injective fun k : Fin m ↦ s((edges k).1, (edges k).2)) ∧
    ∀ ⦃a b : V⦄, Γ.Adj a b → ∃ k : Fin m, s((edges k).1, (edges k).2) = s(a, b)

@[simp]
theorem isTreeEdgeListing_iff {V : Type*} {Γ : SimpleGraph V} {m : ℕ}
    {edges : Fin m → V × V} :
    IsTreeEdgeListing Γ edges ↔
      (∀ k : Fin m, Γ.Adj (edges k).1 (edges k).2) ∧
        (Function.Injective fun k : Fin m ↦ s((edges k).1, (edges k).2)) ∧
        ∀ ⦃a b : V⦄, Γ.Adj a b → ∃ k : Fin m, s((edges k).1, (edges k).2) = s(a, b) := by rfl

/-- Substituted product generator `v_j = ∏_{i ≠ j} u i (b i j)` associated to a finite tree `Γ` and
edge values `u : V → V → R`. -/
noncomputable def substitutedTreeGen {V R : Type*} [CommSemiring R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (u : V → V → R) (j : V) : R := by
  classical
  exact ∏ i ∈ Finset.univ.erase j, u i (firstStep hΓ i j)

/-- Explicit product formula for `substitutedTreeGen`. -/
theorem substitutedTreeGen_def {V R : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (u : V → V → R) (j : V) :
    substitutedTreeGen hΓ u j = ∏ i ∈ Finset.univ.erase j, u i (firstStep hΓ i j) := by
  classical
  simp only [substitutedTreeGen]
  congr 1
  ext x
  simp

/-- Ideal `(v_j : j ∈ V)` generated by `substitutedTreeGen hΓ u` in `R`. -/
noncomputable def substitutedTreeIdeal {V R : Type*} [CommSemiring R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (u : V → V → R) : Ideal R :=
  Ideal.span (Set.range (substitutedTreeGen hΓ u))

/-- Definitional formula for `substitutedTreeIdeal`. -/
theorem substitutedTreeIdeal_def {V R : Type*} [CommSemiring R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (u : V → V → R) :
    substitutedTreeIdeal hΓ u = Ideal.span (Set.range (substitutedTreeGen hΓ u)) := by rfl

/-- Generic product generator `v_j = ∏_{i ≠ j} x_{i, b(i, j)}` over `MvPolynomial (V × V) R`. -/
noncomputable def genericTreeGen {V R : Type*} [CommSemiring R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (j : V) : MvPolynomial (V × V) R :=
  substitutedTreeGen hΓ (genericVar (V := V) (R := R)) j

/-- Explicit product formula for `genericTreeGen`. -/
theorem genericTreeGen_def {V R : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (j : V) :
    genericTreeGen (R := R) hΓ j =
      ∏ i ∈ Finset.univ.erase j, MvPolynomial.X (i, firstStep hΓ i j) := by
  rw [genericTreeGen, substitutedTreeGen_def]
  rfl

/-- Generic monomial ideal `I(Γ) = (v_j : j ∈ V)` attached to a finite tree `Γ`. -/
noncomputable def genericTreeIdeal (R : Type*) [CommSemiring R] {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) : Ideal (MvPolynomial (V × V) R) :=
  Ideal.span (Set.range (genericTreeGen (R := R) hΓ))

/-- Definitional formula for `genericTreeIdeal`. -/
theorem genericTreeIdeal_def (R : Type*) [CommSemiring R] {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    genericTreeIdeal R hΓ = Ideal.span (Set.range (genericTreeGen (R := R) hΓ)) := by rfl

/-- The `k`-th signed maximal minor of an `m × (m + 1)` row matrix `A`, obtained by omitting column
`k` (`(Aᵀ).signedMaximalMinor k`). -/
def rowMatrixSignedMinor {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin (m + 1)) R) (k : Fin (m + 1)) : R :=
  A.transpose.signedMaximalMinor k

/-- Definitional formula for `rowMatrixSignedMinor`. -/
theorem rowMatrixSignedMinor_def {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin (m + 1)) R) (k : Fin (m + 1)) :
    rowMatrixSignedMinor A k = A.transpose.signedMaximalMinor k := by rfl

end RelationMatrices

/-! ### 5. Minimal generator indexings, Taylor syzygies, relation trees, and Taylor graphs -/

section RelationTreesAndTaylorGraph

/-- Canonical finite index type of the minimal monic monomial generators of an ideal `I` in
`MvPolynomial σ R`, given as the subtype of `MvPolynomial.minimalMonomialFinset I`. -/
abbrev MinimalGenerators {σ R : Type*} [CommSemiring R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) : Type _ :=
  {α : σ →₀ ℕ // α ∈ MvPolynomial.minimalMonomialFinset I}

/-- Canonical minimal monic monomial generator map `MinimalGenerators I → MvPolynomial σ R`. -/
noncomputable def canonicalMinimalGen {σ R : Type*} [CommSemiring R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) (α : MinimalGenerators I) : MvPolynomial σ R :=
  MvPolynomial.monomial α.1 1

@[simp]
theorem canonicalMinimalGen_apply {σ R : Type*} [CommSemiring R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) (α : MinimalGenerators I) :
    canonicalMinimalGen I α = MvPolynomial.monomial α.1 1 := by rfl

/-- Predicate stating that `u : V → MvPolynomial σ R` bijectively indexes the unique minimal monic
monomial generating set of `I`. -/
def IsMinimalMonomialGenIndexing {V σ R : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial σ R)) (u : V → MvPolynomial σ R) : Prop :=
  Function.Injective u ∧ (∀ i : V, IsMonicMonomial (u i)) ∧
    Set.range u =
      (fun α : σ →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' MvPolynomial.minimalMonomialExponents I

@[simp]
theorem isMinimalMonomialGenIndexing_iff {V σ R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial σ R)} {u : V → MvPolynomial σ R} :
    IsMinimalMonomialGenIndexing I u ↔
      Function.Injective u ∧ (∀ i : V, IsMonicMonomial (u i)) ∧
        Set.range u =
          (fun α : σ →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
            MvPolynomial.minimalMonomialExponents I := by rfl

/-- Over a nontrivial coefficient semiring and finite variable set, `canonicalMinimalGen I` is a
valid minimal monomial generator indexing of `I`. -/
theorem isMinimalMonomialGenIndexing_canonicalMinimalGen {σ R : Type*} [CommSemiring R]
    [Nontrivial R] [Finite σ] (I : Ideal (MvPolynomial σ R)) :
    IsMinimalMonomialGenIndexing I (canonicalMinimalGen I) := by
  refine ⟨fun α β h ↦ Subtype.ext ((MvPolynomial.monomial_left_inj (one_ne_zero : (1 : R) ≠ 0)).mp
      h), fun α ↦ isMonicMonomial_monomial_one α.1, ?_⟩
  ext f
  simp [canonicalMinimalGen, MvPolynomial.mem_minimalMonomialFinset_iff]

/-- Evaluation linear map `φ₁ : S^V →ₗ[S] S` sending the `i`-th basis vector to `u i`. -/
noncomputable def monomialGenLin {V σ R : Type*} [CommSemiring R] [Fintype V]
    (u : V → MvPolynomial σ R) :
    (V → MvPolynomial σ R) →ₗ[MvPolynomial σ R] MvPolynomial σ R where
  toFun f := ∑ i : V, f i * u i
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by simp [mul_assoc, Finset.mul_sum]

@[simp]
theorem monomialGenLin_apply {V σ R : Type*} [CommSemiring R] [Fintype V]
    (u : V → MvPolynomial σ R) (f : V → MvPolynomial σ R) :
    monomialGenLin u f = ∑ i : V, f i * u i := by rfl

/-- First syzygy module `U = ker(φ₁) ⊆ S^V` of a generator family `u : V → MvPolynomial σ R`. -/
noncomputable def syzygyModule {V σ R : Type*} [CommRing R] [Fintype V]
    (u : V → MvPolynomial σ R) : Submodule (MvPolynomial σ R) (V → MvPolynomial σ R) :=
  LinearMap.ker (monomialGenLin u)

/-- Definitional formula for `syzygyModule`. -/
theorem syzygyModule_def {V σ R : Type*} [CommRing R] [Fintype V]
    (u : V → MvPolynomial σ R) :
    syzygyModule u = LinearMap.ker (monomialGenLin u) := by rfl

@[simp]
theorem mem_syzygyModule_iff {V σ R : Type*} [CommRing R] [Fintype V]
    {u : V → MvPolynomial σ R} {f : V → MvPolynomial σ R} :
    f ∈ syzygyModule u ↔ ∑ i : V, f i * u i = 0 := by
  rw [syzygyModule_def, LinearMap.mem_ker, monomialGenLin_apply]

/-- Taylor syzygy relation `u_{ji} e_j - u_{ij} e_i ∈ S^V` attached to `(i, j) : V × V`. -/
noncomputable def taylorRelation {V σ R : Type*} [CommRing R]
    (u : V → MvPolynomial σ R) (i j : V) : V → MvPolynomial σ R := by
  classical
  exact edgeRelationRow (taylorCoeff u) (i, j)

/-- Pointwise formula for `taylorRelation`. -/
theorem taylorRelation_def {V σ R : Type*} [CommRing R] [DecidableEq V]
    (u : V → MvPolynomial σ R) (i j l : V) :
    taylorRelation u i j l = edgeRelationRow (taylorCoeff u) (i, j) l := by
  classical
  simp [taylorRelation, edgeRelationRow]

/-- Every Taylor relation of a family of monic monomials lies in `syzygyModule u`. -/
theorem taylorRelation_mem_syzygyModule {V σ R : Type*} [CommRing R] [Fintype V]
    {u : V → MvPolynomial σ R} (hu : ∀ k, IsMonicMonomial (u k)) (i j : V) :
    taylorRelation u i j ∈ syzygyModule u := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have : Subsingleton (MvPolynomial σ R) := inferInstance
    rw [mem_syzygyModule_iff]
    exact Subsingleton.elim _ _
  rw [mem_syzygyModule_iff]
  by_cases hij : i = j
  · subst hij
    simp [taylorRelation_def]
  have hsum : ∑ l : V, taylorRelation u i j l * u l =
      taylorRelation u i j i * u i + taylorRelation u i j j * u j := by
    rw [← Finset.sum_pair (f := fun l ↦ taylorRelation u i j l * u l) hij]
    refine (Finset.sum_subset (by intro x _; exact Finset.mem_univ x) fun l _ hl ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rw [taylorRelation_def, edgeRelationRow_of_ne _ hl.1 hl.2, zero_mul]
  rw [hsum, taylorRelation_def, taylorRelation_def, edgeRelationRow_fst _ hij,
    edgeRelationRow_snd _ hij, neg_mul, taylorCoeff_mul_eq_monicLcm hu i j,
    taylorCoeff_mul_eq_monicLcm hu j i]
  obtain ⟨α, hα⟩ := hu i
  obtain ⟨β, hβ⟩ := hu j
  rw [hα, hβ, monicLcm_monomial_one, monicLcm_monomial_one, sup_comm, neg_add_cancel]

/-- Simple graph on `V` whose edges are the unordered distinct-vertex pairs appearing in
`edges : Fin m → V × V`. -/
def graphOfEdges {V : Type*} {m : ℕ} (edges : Fin m → V × V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ k : Fin m, s((edges k).1, (edges k).2) = s(x, y)
  symm := ⟨fun _ _ ⟨hne, k, hk⟩ ↦ ⟨hne.symm, k, hk.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem graphOfEdges_adj {V : Type*} {m : ℕ} (edges : Fin m → V × V) (x y : V) :
    (graphOfEdges edges).Adj x y ↔ x ≠ y ∧ ∃ k : Fin m, s((edges k).1, (edges k).2) = s(x, y) :=
  by rfl

/-- An `m`-tuple of distinct-vertex pairs `edges : Fin m → V × V` forms the row-index data of a
Hilbert–Burch matrix of Taylor relations for `u` if every `edges k` has distinct endpoints and the
associated Taylor relations form a free `MvPolynomial σ R`-basis of `syzygyModule u`. -/
def IsHilbertBurchTaylorRows {V σ R : Type*} [CommRing R] [Fintype V]
    (u : V → MvPolynomial σ R) {m : ℕ} (edges : Fin m → V × V) : Prop :=
  (∀ k : Fin m, (edges k).1 ≠ (edges k).2) ∧
    LinearIndependent (MvPolynomial σ R)
      (fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) ∧
    Submodule.span (MvPolynomial σ R)
      (Set.range fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) = syzygyModule u

@[simp]
theorem isHilbertBurchTaylorRows_iff {V σ R : Type*} [CommRing R] [Fintype V]
    {u : V → MvPolynomial σ R} {m : ℕ} {edges : Fin m → V × V} :
    IsHilbertBurchTaylorRows u edges ↔
      (∀ k : Fin m, (edges k).1 ≠ (edges k).2) ∧
        LinearIndependent (MvPolynomial σ R)
          (fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) ∧
        Submodule.span (MvPolynomial σ R)
          (Set.range fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) = syzygyModule u :=
  by rfl

/-- Set of relation graphs `𝒯(I)` on `V` attached to a generator indexing
`u : V → MvPolynomial σ R`, arising from all Hilbert–Burch matrices of Taylor relations of `u`. -/
def relationTreesOfIndexing {V σ R : Type*} [CommRing R] [Fintype V]
    (u : V → MvPolynomial σ R) : Set (SimpleGraph V) :=
  {Γ : SimpleGraph V | ∃ (m : ℕ) (edges : Fin m → V × V),
    IsHilbertBurchTaylorRows u edges ∧ Γ = graphOfEdges edges}

@[simp]
theorem mem_relationTreesOfIndexing_iff {V σ R : Type*} [CommRing R] [Fintype V]
    {u : V → MvPolynomial σ R} {Γ : SimpleGraph V} :
    Γ ∈ relationTreesOfIndexing u ↔
      ∃ (m : ℕ) (edges : Fin m → V × V),
        IsHilbertBurchTaylorRows u edges ∧ Γ = graphOfEdges edges := by rfl

/-- Canonical set of relation trees `𝒯(I)` of an ideal `I` in `MvPolynomial σ R`, on the canonical
minimal generator set `MinimalGenerators I`. -/
noncomputable def relationTrees {σ R : Type*} [CommRing R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) : Set (SimpleGraph (MinimalGenerators I)) :=
  relationTreesOfIndexing (canonicalMinimalGen I)

/-- Definitional formula for `relationTrees`. -/
theorem relationTrees_def {σ R : Type*} [CommRing R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) :
    relationTrees I = relationTreesOfIndexing (canonicalMinimalGen I) := by rfl

/-- Taylor graph `G(I)` on `V` attached to `u : V → MvPolynomial σ R`, whose edge set is the union
of the edge sets of all graphs in `relationTreesOfIndexing u`. -/
def taylorGraphOfIndexing {V σ R : Type*} [CommRing R] [Fintype V]
    (u : V → MvPolynomial σ R) : SimpleGraph V :=
  ⨆ Γ ∈ relationTreesOfIndexing u, Γ

/-- Definitional formula for `taylorGraphOfIndexing`. -/
theorem taylorGraphOfIndexing_def {V σ R : Type*} [CommRing R] [Fintype V]
    (u : V → MvPolynomial σ R) :
    taylorGraphOfIndexing u = ⨆ Γ ∈ relationTreesOfIndexing u, Γ := by rfl

@[simp]
theorem taylorGraphOfIndexing_adj {V σ R : Type*} [CommRing R] [Fintype V]
    (u : V → MvPolynomial σ R) (x y : V) :
    (taylorGraphOfIndexing u).Adj x y ↔ ∃ Γ ∈ relationTreesOfIndexing u, Γ.Adj x y := by
  simp [taylorGraphOfIndexing_def, SimpleGraph.iSup_adj]

/-- Canonical Taylor graph `G(I)` of an ideal `I` in `MvPolynomial σ R`, on `MinimalGenerators I`.
-/
noncomputable def taylorGraph {σ R : Type*} [CommRing R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) : SimpleGraph (MinimalGenerators I) :=
  taylorGraphOfIndexing (canonicalMinimalGen I)

/-- Definitional formula for `taylorGraph`. -/
theorem taylorGraph_def {σ R : Type*} [CommRing R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) :
    taylorGraph I = taylorGraphOfIndexing (canonicalMinimalGen I) := by rfl

@[simp]
theorem taylorGraph_adj {σ R : Type*} [CommRing R] [Finite σ]
    (I : Ideal (MvPolynomial σ R)) (x y : MinimalGenerators I) :
    (taylorGraph I).Adj x y ↔ ∃ Γ ∈ relationTrees I, Γ.Adj x y := by
  rw [taylorGraph_def, relationTrees_def, taylorGraphOfIndexing_adj]

/-- Set `𝒯(G)` of spanning-tree subgraphs of a simple graph `G` (`Set.range` of
`SimpleGraph.SpanningTree.toSimpleGraph`). -/
def spanningTreeGraphs {V : Type*} (G : SimpleGraph V) : Set (SimpleGraph V) :=
  {Γ : SimpleGraph V | Γ ≤ G ∧ Γ.IsTree}

@[simp]
theorem mem_spanningTreeGraphs_iff {V : Type*} {G Γ : SimpleGraph V} :
    Γ ∈ spanningTreeGraphs G ↔ Γ ≤ G ∧ Γ.IsTree := by rfl

/-- Identification of `spanningTreeGraphs G` with `Set.range` of `SimpleGraph.SpanningTree`. -/
theorem spanningTreeGraphs_eq_range_spanningTree {V : Type*} (G : SimpleGraph V) :
    spanningTreeGraphs G = Set.range (SimpleGraph.SpanningTree.toSimpleGraph (G := G)) := by
  ext Γ
  exact ⟨fun ⟨hle, htr⟩ ↦ ⟨⟨Γ, hle, htr⟩, rfl⟩, fun ⟨T, hT⟩ ↦ hT ▸ ⟨T.le, T.isTree⟩⟩

end RelationTreesAndTaylorGraph

end Papers.arxiv_0804_0475
