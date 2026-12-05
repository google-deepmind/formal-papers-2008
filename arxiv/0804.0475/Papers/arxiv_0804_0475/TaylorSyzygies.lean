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

public import Papers.arxiv_0804_0475.Defs

import PaperLib.RingTheory.CohenMacaulay.Equidimensional
import PaperLib.RingTheory.CohenMacaulay.HomogeneousSpecialization
import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.MinimalResolution
import PaperLib.RingTheory.GradedResolution.TaylorResolution
import PaperLib.RingTheory.StanleyReisner.Defs
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Field.ULift
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Noetherian.Orzech
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Module.GradedModule.DirectSum
import TauCeti.Algebra.Module.GradedModule.Nakayama
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.Module.GradedModule.Shift
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Taylor Syzygies, Perfection, and Projective Dimension

This module formalizes the Section 1 Taylor-syzygy and homological preliminaries of
Muhammad Naeem, *Cohen-Macaulay monomial ideals of codimension 2* (`arXiv:0804.0475v1`),
under standard Lean axioms:

1. **Taylor syzygy generation**: the Taylor relations `taylorRelation u i j` generate the first
   syzygy module `syzygyModule u` of any finite family `u` of monic monomials, via exactness of the
   Taylor complex at degree `1` (`MvPolynomial.exact_taylorDifferential_succ`).
2. **Basic cardinality bounds**: every Cohen–Macaulay monomial ideal `I` of codimension `2` is
   proper, nonzero, lives in a polynomial ring with at least `2` variables, and has at least `2`
   minimal monomial generators.
3. **Perfection, projective dimension, and projectivity**: for every Cohen–Macaulay monomial ideal
   `I` of codimension `2`, `I` is perfect (`IsCohenMacaulayMonomialCodimTwo.isPerfect`),
   `pd_S(S / I) = 2` (`projectiveDimension_quotient_eq_two`), and the first syzygy module
   `syzygyModule u` is projective over `MvPolynomial σ K` (`projective_syzygyModule`).

## Main declarations

* `Papers.«arxiv-0804.0475».taylorRelation_span_syzygyModule`
* `Papers.«arxiv-0804.0475».IsCohenMacaulayMonomialCodimTwo.two_le_card_gens`
* `Papers.«arxiv-0804.0475».IsCohenMacaulayMonomialCodimTwo.isPerfect`
* `Papers.«arxiv-0804.0475».IsCohenMacaulayMonomialCodimTwo.projectiveDimension_quotient_eq_two`
* `Papers.«arxiv-0804.0475».IsCohenMacaulayMonomialCodimTwo.projective_syzygyModule`

## Source correspondence

* Section 1 (`main.tex` lines 287–317): `taylorRelation_span_syzygyModule`,
  `IsCohenMacaulayMonomialCodimTwo.isPerfect`, `projectiveDimension_quotient_eq_two`,
  `projective_syzygyModule`.

## Formalization notes

None.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_0804_0475

/-! ### 1. Taylor relations generate the first syzygy module -/

section TaylorSyzygyGeneration

section BasicTaylorRelation

variable {V σ R : Type*} [CommRing R]

@[simp]
theorem taylorRelation_self (u : V → MvPolynomial σ R) (i : V) :
    taylorRelation u i i = 0 := by
  classical
  funext l
  rw [taylorRelation_def, edgeRelationRow_diag, Pi.zero_apply]

/-- Swapping indices negates a Taylor syzygy relation. -/
theorem taylorRelation_symm (u : V → MvPolynomial σ R) (i j : V) :
    taylorRelation u j i = -taylorRelation u i j := by
  classical
  funext l
  rw [Pi.neg_apply, taylorRelation_def, taylorRelation_def, edgeRelationRow_def,
    edgeRelationRow_def]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hli : l = i
    · subst hli; simp [hij, hji]
    · by_cases hlj : l = j
      · subst hlj; simp [hij, hji]
      · simp [hij, hji, hli, hlj]

@[simp]
theorem taylorRelation_apply_fst (u : V → MvPolynomial σ R) {i j : V}
    (hij : i ≠ j) : taylorRelation u i j i = -taylorCoeff u i j := by
  classical
  rw [taylorRelation_def, edgeRelationRow_fst _ hij]

@[simp]
theorem taylorRelation_apply_snd (u : V → MvPolynomial σ R) {i j : V}
    (hij : i ≠ j) : taylorRelation u i j j = taylorCoeff u j i := by
  classical
  rw [taylorRelation_def, edgeRelationRow_snd _ hij]

/-- Evaluating `taylorRelation u i j` outside `{i, j}` gives `0`. -/
theorem taylorRelation_apply_of_ne (u : V → MvPolynomial σ R) {i j l : V}
    (hli : l ≠ i) (hlj : l ≠ j) : taylorRelation u i j l = 0 := by
  classical
  rw [taylorRelation_def, edgeRelationRow_of_ne _ hli hlj]

end BasicTaylorRelation

section TaylorExactness

private noncomputable def taylorTermZeroEquiv (σ R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial.taylorTerm σ R (Fin n) 0 ≃ₗ[MvPolynomial σ R] MvPolynomial σ R where
  toFun x := x ⟨∅, Finset.card_empty⟩
  invFun s := s • TauCeti.mvPolyFreeGenerator σ R ⟨∅, Finset.card_empty⟩
  left_inv x := by
    refine DFinsupp.ext fun A ↦ ?_
    have hA : A = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp A.2)
    subst hA
    rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
      DirectSum.of_eq_same, smul_eq_mul, mul_one]
  right_inv s := by
    dsimp only
    rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
      DirectSum.of_eq_same, smul_eq_mul, mul_one]
  map_add' x y := DirectSum.add_apply x y _
  map_smul' c x := DirectSum.smul_apply c x _

private lemma directSum_finset_sum_apply {α κ σ R : Type*} [CommRing R] (t : Finset α)
    (f : α → DirectSum κ fun _ ↦ MvPolynomial σ R) (k : κ) :
    (∑ a ∈ t, f a) k = ∑ a ∈ t, (f a) k :=
  map_sum (DirectSum.component (MvPolynomial σ R) κ (fun _ ↦ MvPolynomial σ R) k) f t

private lemma taylorTermOne_gen_apply {V σ R : Type*} [CommRing R] [Fintype V]
    (e : V ≃ Fin (Fintype.card V)) {B : Finset (Fin (Fintype.card V))} (hB : B.card = 1)
    (l : V) :
    (TauCeti.mvPolyFreeGenerator σ R
        (⟨B, hB⟩ : {A : Finset (Fin (Fintype.card V)) // A.card = 1}))
        (⟨{e l}, Finset.card_singleton (e l)⟩ :
          {A : Finset (Fin (Fintype.card V)) // A.card = 1}) =
      if B = {e l} then (1 : MvPolynomial σ R) else 0 := by
  classical
  split_ifs with h
  · have hsub : (⟨B, hB⟩ : {A : Finset (Fin (Fintype.card V)) // A.card = 1}) =
        ⟨{e l}, Finset.card_singleton (e l)⟩ := Subtype.ext h
    rw [hsub, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · have hne : (⟨B, hB⟩ : {A : Finset (Fin (Fintype.card V)) // A.card = 1}) ≠
        ⟨{e l}, Finset.card_singleton (e l)⟩ := fun hs ↦ h (congrArg Subtype.val hs)
    rw [TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ hne.symm]

private noncomputable def taylorTermOneEquiv {V σ R : Type*} [CommRing R] [Fintype V]
    (e : V ≃ Fin (Fintype.card V)) :
    MvPolynomial.taylorTerm σ R (Fin (Fintype.card V)) 1 ≃ₗ[MvPolynomial σ R]
      (V → MvPolynomial σ R) := by
  classical
  refine
    { toFun := fun x i ↦ x ⟨{e i}, Finset.card_singleton (e i)⟩
      invFun := fun f ↦
        ∑ i : V, f i • TauCeti.mvPolyFreeGenerator σ R ⟨{e i}, Finset.card_singleton (e i)⟩
      left_inv := fun x ↦ ?_
      right_inv := fun f ↦ ?_
      map_add' := fun x y ↦ by funext i; exact DirectSum.add_apply x y _
      map_smul' := fun c x ↦ by funext i; exact DirectSum.smul_apply c x _ }
  · refine DFinsupp.ext fun A ↦ ?_
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp A.2
    let i₀ := e.symm a
    have hA : A = ⟨{e i₀}, Finset.card_singleton (e i₀)⟩ := Subtype.ext (by simp [ha, i₀])
    subst hA
    rw [directSum_finset_sum_apply, Finset.sum_eq_single i₀]
    · rw [DirectSum.smul_apply, taylorTermOne_gen_apply e]; simp
    · intro j _ hj
      have hne : ({e j} : Finset (Fin (Fintype.card V))) ≠ {e i₀} := fun h ↦
        hj (e.injective (Finset.singleton_injective h))
      rw [DirectSum.smul_apply, taylorTermOne_gen_apply e]; simp [hne]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i₀))
  · funext i
    dsimp only
    rw [directSum_finset_sum_apply, Finset.sum_eq_single i]
    · rw [DirectSum.smul_apply, taylorTermOne_gen_apply e]; simp
    · intro j _ hj
      have hne : ({e j} : Finset (Fin (Fintype.card V))) ≠ {e i} := fun h ↦
        hj (e.injective (Finset.singleton_injective h))
      rw [DirectSum.smul_apply, taylorTermOne_gen_apply e]; simp [hne]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i))

private lemma taylorTermOne_eq_sum {V σ R : Type*} [CommRing R] [Fintype V]
    (e : V ≃ Fin (Fintype.card V))
    (x : MvPolynomial.taylorTerm σ R (Fin (Fintype.card V)) 1) :
    x = ∑ i : V, x ⟨{e i}, Finset.card_singleton (e i)⟩ •
      TauCeti.mvPolyFreeGenerator σ R ⟨{e i}, Finset.card_singleton (e i)⟩ :=
  ((taylorTermOneEquiv (σ := σ) (R := R) e).left_inv x).symm

private lemma taylorTermTwo_eq_sum {σ R : Type*} [CommRing R] (n : ℕ)
    (x : MvPolynomial.taylorTerm σ R (Fin n) 2) :
    x = ∑ A : {A : Finset (Fin n) // A.card = 2},
      x A • TauCeti.mvPolyFreeGenerator σ R A := by
  classical
  refine DFinsupp.ext fun B ↦ ?_
  rw [directSum_finset_sum_apply, Finset.sum_eq_single B]
  · rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
      DirectSum.of_eq_same, smul_eq_mul, mul_one]
  · intro A _ hAB
    rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ hAB.symm, smul_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ B))

private lemma taylorDiffZero_comp_equiv {V σ R : Type*} [CommRing R] [Fintype V]
    (e : V ≃ Fin (Fintype.card V))
    {u : V → MvPolynomial σ R} (hu : ∀ i, IsMonicMonomial (u i)) :
    (taylorTermZeroEquiv σ R (Fintype.card V)).toLinearMap ∘ₗ
        (MvPolynomial.taylorDifferential σ R
          (fun k ↦ monicExponent (u (e.symm k))) 0).hom =
      (monomialGenLin u) ∘ₗ (taylorTermOneEquiv (σ := σ) (R := R) e).toLinearMap := by
  classical
  apply LinearMap.ext
  intro x
  rw [taylorTermOne_eq_sum (σ := σ) (R := R) e x]
  simp only [LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  let A : {A : Finset (Fin (Fintype.card V)) // A.card = 1} :=
    ⟨{e i}, Finset.card_singleton (e i)⟩
  change (taylorTermZeroEquiv σ R (Fintype.card V)).toLinearMap
      ((MvPolynomial.taylorDifferential σ R
        (fun k ↦ monicExponent (u (e.symm k))) 0).hom (TauCeti.mvPolyFreeGenerator σ R A)) =
    (monomialGenLin u) ((taylorTermOneEquiv (σ := σ) (R := R) e).toLinearMap
      (TauCeti.mvPolyFreeGenerator σ R A))
  rw [MvPolynomial.taylorDifferential_apply_generator]
  have hattach : A.1.attach = {⟨e i, Finset.mem_singleton_self (e i)⟩} := by
    ext ⟨a, ha⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    exact Finset.mem_singleton.mp ha
  rw [hattach, Finset.sum_singleton]
  have hsing : A.1 = {e i} := rfl
  simp only [hsing, Finset.sup_singleton, Finset.erase_singleton, Finset.sup_empty,
    bot_eq_zero, tsub_zero]
  have hsign : MvPolynomial.taylorSign {e i} (e i) = 0 := by
    rw [MvPolynomial.taylorSign_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact lt_irrefl _
  rw [hsign, pow_zero]
  let emptyIdx : {A : Finset (Fin (Fintype.card V)) // A.card = 0} := ⟨∅, Finset.card_empty⟩
  have hgen : (taylorTermZeroEquiv σ R (Fintype.card V)).toLinearMap
      (MvPolynomial.monomial (monicExponent (u (e.symm (e i)))) (1 : R) •
        TauCeti.mvPolyFreeGenerator σ R emptyIdx) =
      MvPolynomial.monomial (monicExponent (u i)) 1 := by
    change (MvPolynomial.monomial (monicExponent (u (e.symm (e i)))) (1 : R) •
        TauCeti.mvPolyFreeGenerator σ R emptyIdx) emptyIdx = _
    rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
      DirectSum.of_eq_same, smul_eq_mul, mul_one, Equiv.symm_apply_apply]
  rw [hgen, monomial_monicExponent (hu i)]
  have he1 : (taylorTermOneEquiv (σ := σ) (R := R) e).toLinearMap
      (TauCeti.mvPolyFreeGenerator σ R A) = Pi.single i (1 : MvPolynomial σ R) := by
    funext j
    change (TauCeti.mvPolyFreeGenerator σ R A) ⟨{e j}, Finset.card_singleton (e j)⟩ = _
    rw [taylorTermOne_gen_apply e]
    by_cases hij : j = i
    · subst hij; simp
    · have hne : ({e i} : Finset (Fin (Fintype.card V))) ≠ {e j} := fun h ↦
        hij (e.injective (Finset.singleton_injective h)).symm
      simp [Pi.single_eq_of_ne hij, hne]
  rw [he1, monomialGenLin_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · exact fun h ↦ False.elim (h (Finset.mem_univ i))

private lemma taylorDiffOne_equiv_pair {V σ R : Type*} [CommRing R] [Fintype V]
    (e : V ≃ Fin (Fintype.card V))
    (u : V → MvPolynomial σ R) {i j : V} (hij : e i < e j) :
    (taylorTermOneEquiv (σ := σ) (R := R) e).toLinearMap
      ((MvPolynomial.taylorDifferential σ R
        (fun k ↦ monicExponent (u (e.symm k))) 1).hom
        (TauCeti.mvPolyFreeGenerator σ R
          ⟨{e i, e j}, Finset.card_pair hij.ne⟩)) =
      taylorRelation u i j := by
  classical
  let m : Fin (Fintype.card V) → (σ →₀ ℕ) := fun k ↦ monicExponent (u (e.symm k))
  let B : {A : Finset (Fin (Fintype.card V)) // A.card = 2} :=
    ⟨{e i, e j}, Finset.card_pair hij.ne⟩
  have hijV : i ≠ j := fun h ↦ hij.ne (congrArg e h)
  funext l
  have hcomp : ((taylorTermOneEquiv (σ := σ) (R := R) e).toLinearMap
      ((MvPolynomial.taylorDifferential σ R m 1).hom
        (TauCeti.mvPolyFreeGenerator σ R B))) l =
      ((MvPolynomial.taylorDifferential σ R m 1).hom
        (TauCeti.mvPolyFreeGenerator σ R B))
        ⟨{e l}, Finset.card_singleton (e l)⟩ := rfl
  rw [hcomp, MvPolynomial.taylorDifferential_apply_generator, directSum_finset_sum_apply]
  have hB1 : B.1 = {e i, e j} := rfl
  have hmem_i : e i ∈ B.1 := by simp [B]
  have hmem_j : e j ∈ B.1 := by simp [B]
  have hne_att : (⟨e i, hmem_i⟩ : {x // x ∈ B.1}) ≠ ⟨e j, hmem_j⟩ :=
    fun h ↦ hij.ne (congrArg Subtype.val h)
  have hattach : B.1.attach = {⟨e i, hmem_i⟩, ⟨e j, hmem_j⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    exact Finset.mem_insert.mp hx |>.imp id Finset.mem_singleton.mp
  rw [hattach, Finset.sum_pair hne_att]
  have hsup : B.1.sup m = m (e i) ⊔ m (e j) := by simp [B]
  have her_i : B.1.erase (e i) = {e j} := by
    ext x
    simp only [Finset.mem_erase, hB1, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_left hx, fun h ↦ ⟨h ▸ hij.ne.symm, Or.inr h⟩⟩
  have her_j : B.1.erase (e j) = {e i} := by
    ext x
    simp only [Finset.mem_erase, hB1, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_right hx, fun h ↦ ⟨h ▸ hij.ne, Or.inl h⟩⟩
  have hsign_i : MvPolynomial.taylorSign B.1 (e i) = 0 := by
    rw [MvPolynomial.taylorSign_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact lt_irrefl _
    · exact not_lt_of_gt (Finset.mem_singleton.mp ha' ▸ hij)
  have hsign_j : MvPolynomial.taylorSign B.1 (e j) = 1 := by
    rw [MvPolynomial.taylorSign_def]
    have hfilt : Finset.filter (· < e j) B.1 = {e i} := by
      ext a
      simp only [Finset.mem_filter, hB1, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl, hlt⟩; exacts [rfl, absurd hlt (lt_irrefl _)],
        by rintro rfl; exact ⟨Or.inl rfl, hij⟩⟩
    rw [hfilt, Finset.card_singleton]
  have hexp_i : m (e i) ⊔ m (e j) - m (e j) = m (e i) - m (e j) := by
    ext s; simp only [Finsupp.tsub_apply, Finsupp.sup_apply]; omega
  have hexp_j : m (e i) ⊔ m (e j) - m (e i) = m (e j) - m (e i) := by
    ext s; simp only [Finsupp.tsub_apply, Finsupp.sup_apply]; omega
  rw [DirectSum.smul_apply, DirectSum.smul_apply, taylorTermOne_gen_apply e,
    taylorTermOne_gen_apply e, hsup, her_i, her_j, Finset.sup_singleton, Finset.sup_singleton,
    hsign_i, hsign_j, pow_zero, pow_one, hexp_i, hexp_j]
  by_cases hli : l = i
  · subst hli
    have hne : ({e j} : Finset (Fin (Fintype.card V))) ≠ {e l} := fun h ↦
      hij.ne (Finset.singleton_injective h).symm
    simp only [hne, ↓reduceIte, smul_eq_mul, mul_one,
      taylorRelation_apply_fst _ hijV, taylorCoeff_def]
    rw [map_neg (MvPolynomial.monomial (m (e j) - m (e l))) (1 : R)]
    simp [m]
  · by_cases hlj : l = j
    · subst hlj
      have hne : ({e i} : Finset (Fin (Fintype.card V))) ≠ {e l} := fun h ↦
        hij.ne (Finset.singleton_injective h)
      simp only [hne, ↓reduceIte, smul_eq_mul, mul_one,
        taylorRelation_apply_snd _ hijV, taylorCoeff_def]
      simp [m]
    · have hne_j : ({e j} : Finset (Fin (Fintype.card V))) ≠ {e l} := fun h ↦
        hlj (e.injective (Finset.singleton_injective h)).symm
      have hne_i : ({e i} : Finset (Fin (Fintype.card V))) ≠ {e l} := fun h ↦
        hli (e.injective (Finset.singleton_injective h)).symm
      simp only [hne_j, hne_i, ↓reduceIte, smul_zero, add_zero,
        taylorRelation_apply_of_ne _ hli hlj]

/-- Under any linear order on `V`, the Taylor relations `taylorRelation u i j` with `i < j`
generate `syzygyModule u` over `MvPolynomial σ R`. -/
theorem taylorRelation_span_syzygyModule_lt {V σ R : Type*} [CommRing R] [Fintype V]
    [LinearOrder V] {u : V → MvPolynomial σ R} (hu : ∀ i, IsMonicMonomial (u i)) :
    Submodule.span (MvPolynomial σ R)
        { r | ∃ i j : V, i < j ∧ r = taylorRelation u i j } = syzygyModule u := by
  classical
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let m : Fin n → (σ →₀ ℕ) := fun k ↦ monicExponent (u (e.symm k))
  let e₁ := taylorTermOneEquiv (σ := σ) (R := R) e
  have hexact : Function.Exact
      (MvPolynomial.taylorDifferential σ R m 1).hom
      (MvPolynomial.taylorDifferential σ R m 0).hom :=
    MvPolynomial.exact_taylorDifferential_succ σ R m 0
  have hker : Submodule.map e₁.toLinearMap
      (LinearMap.ker (MvPolynomial.taylorDifferential σ R m 0).hom) = syzygyModule u := by
    rw [syzygyModule_def]
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hcomm := LinearMap.congr_fun (taylorDiffZero_comp_equiv (σ := σ) (R := R) e hu) x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcomm
      rw [hx, map_zero] at hcomm
      exact hcomm.symm
    · intro hy
      refine ⟨e₁.symm y, ?_, e₁.apply_symm_apply y⟩
      have hcomm := LinearMap.congr_fun
        (taylorDiffZero_comp_equiv (σ := σ) (R := R) e hu) (e₁.symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcomm
      rw [e₁.apply_symm_apply, hy] at hcomm
      exact (taylorTermZeroEquiv σ R n).injective hcomm
  have hrange : Submodule.map e₁.toLinearMap
      (LinearMap.range (MvPolynomial.taylorDifferential σ R m 1).hom) =
      Submodule.span (MvPolynomial σ R)
        { r | ∃ i j : V, e i < e j ∧ r = taylorRelation u i j } := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [taylorTermTwo_eq_sum (σ := σ) (R := R) n x, map_sum, map_sum]
      refine Submodule.sum_mem _ fun A _ ↦ ?_
      rw [map_smul, map_smul]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨a, b, hab, hA⟩ := Finset.card_eq_two.mp A.2
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · have hA_eq : A = ⟨{e (e.symm a), e (e.symm b)},
            Finset.card_pair (by simpa using hlt.ne)⟩ := Subtype.ext (by simp [hA])
        have hpair := taylorDiffOne_equiv_pair (σ := σ) (R := R) e u
          (i := e.symm a) (j := e.symm b) (by simpa using hlt)
        rw [hA_eq]
        change e₁.toLinearMap _ ∈ _
        rw [hpair]
        exact Submodule.subset_span ⟨e.symm a, e.symm b, by simpa using hlt, rfl⟩
      · have hA_eq : A = ⟨{e (e.symm b), e (e.symm a)},
            Finset.card_pair (by simpa using hlt.ne)⟩ :=
          Subtype.ext (by simp [hA, Finset.pair_comm])
        have hpair := taylorDiffOne_equiv_pair (σ := σ) (R := R) e u
          (i := e.symm b) (j := e.symm a) (by simpa using hlt)
        rw [hA_eq]
        change e₁.toLinearMap _ ∈ _
        rw [hpair]
        exact Submodule.subset_span ⟨e.symm b, e.symm a, by simpa using hlt, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, j, hij, rfl⟩
      exact ⟨(MvPolynomial.taylorDifferential σ R m 1).hom
        (TauCeti.mvPolyFreeGenerator σ R ⟨{e i, e j}, Finset.card_pair hij.ne⟩),
        ⟨_, rfl⟩, taylorDiffOne_equiv_pair (σ := σ) (R := R) e u hij⟩
  have hmap_eq : Submodule.span (MvPolynomial σ R)
      { r | ∃ i j : V, e i < e j ∧ r = taylorRelation u i j } = syzygyModule u := by
    rw [← hrange, ← LinearMap.exact_iff.mp hexact, hker]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, _, rfl⟩
    exact taylorRelation_mem_syzygyModule hu i j
  · rw [← hmap_eq, Submodule.span_le]
    rintro _ ⟨i, j, hij, rfl⟩
    rcases lt_or_gt_of_ne (fun h ↦ hij.ne (congrArg e h)) with hlt | hlt
    · exact Submodule.subset_span ⟨i, j, hlt, rfl⟩
    · rw [← neg_neg (taylorRelation u i j), ← taylorRelation_symm]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨j, i, hlt, rfl⟩)

/-- The Taylor relations `taylorRelation u i j` (`i ≠ j`) generate `syzygyModule u` over
`MvPolynomial σ R`. -/
theorem taylorRelation_span_syzygyModule {V σ R : Type*} [CommRing R] [Fintype V]
    {u : V → MvPolynomial σ R} (hu : ∀ i, IsMonicMonomial (u i)) :
    Submodule.span (MvPolynomial σ R)
        { r | ∃ i j : V, i ≠ j ∧ r = taylorRelation u i j } = syzygyModule u := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, _, rfl⟩
    exact taylorRelation_mem_syzygyModule hu i j
  · rw [← taylorRelation_span_syzygyModule_lt hu, Submodule.span_le]
    rintro _ ⟨i, j, hij, rfl⟩
    exact Submodule.subset_span ⟨i, j, hij.ne, rfl⟩

end TaylorExactness

end TaylorSyzygyGeneration

/-! ### 2. Perfection, `pd(S/I) = 2`, and projectivity of the syzygy module -/

section PerfectionAndProjectivity

open CategoryTheory

universe u v

/-- A Cohen–Macaulay monomial ideal of codimension `2` is proper. -/
theorem IsCohenMacaulayMonomialCodimTwo.ne_top {σ : Type u} {K : Type v} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) : I ≠ ⊤ := by
  intro h
  have hh := (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).2.2
  rw [h, Ideal.height_top] at hh
  exact absurd hh (by decide)

/-- A Cohen–Macaulay monomial ideal of codimension `2` is nonzero. -/
theorem IsCohenMacaulayMonomialCodimTwo.ne_bot {σ : Type u} {K : Type v} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) : I ≠ ⊥ := by
  intro h
  have hh := (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).2.2
  rw [h, Ideal.height_bot] at hh
  exact absurd hh (by decide)

/-- A polynomial ring containing a Cohen–Macaulay monomial ideal of codimension `2` has at least
`2` variables. -/
theorem IsCohenMacaulayMonomialCodimTwo.two_le_card_var {σ : Type u} {K : Type v} [Field K]
    [Finite σ] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    2 ≤ Nat.card σ := by
  have hle : (I.height : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ K) :=
    Ideal.height_le_ringKrullDim_of_ne_top hCM.ne_top
  rw [(isCohenMacaulayMonomialCodimTwo_iff.mp hCM).2.2,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add] at hle
  exact_mod_cast hle

/-- Every minimal monomial generating set of a Cohen–Macaulay monomial ideal of codimension `2` has
at least `2` elements. -/
theorem IsCohenMacaulayMonomialCodimTwo.two_le_card_gens {σ : Type u} {K : Type v} [Field K]
    [Finite σ] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {V : Type*} [Fintype V] {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) :
    2 ≤ Fintype.card V := by
  obtain ⟨hI_mon, _, hI_ht⟩ := isCohenMacaulayMonomialCodimTwo_iff.mp hCM
  have hu_range := (isMinimalMonomialGenIndexing_iff.mp hu).2.2
  by_contra hlt
  have hle : Fintype.card V ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have hrange : Set.range u = ∅ := Set.range_eq_empty u
    rw [hu_range] at hrange
    have hI : I = ⊥ := by
      rw [hI_mon.eq_span_minimalMonomialExponents, hrange, Ideal.span_empty]
    exact hCM.ne_bot hI
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
    have hrange : Set.range u = {u i₀} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, hi₀ i], fun h ↦ ⟨i₀, h.symm⟩⟩
    have hI : I = Ideal.span {u i₀} := by
      rw [hI_mon.eq_span_minimalMonomialExponents, ← hu_range, hrange]
    have : I.IsPrincipal := ⟨⟨u i₀, hI⟩⟩
    obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hCM.ne_top
    have hp_le : p.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I p hp
    have hI_le : I.height ≤ p.height := by
      rw [Ideal.height_eq_inf_minimalPrimes]
      exact iInf₂_le p hp
    have h2 : (2 : ℕ∞) ≤ 1 := by rw [← hI_ht]; exact hI_le.trans hp_le
    exact absurd h2 (by decide)

/-- The canonical minimal generator index type of a Cohen–Macaulay monomial ideal of codimension
`2` is nontrivial. -/
theorem IsCohenMacaulayMonomialCodimTwo.nontrivial_minimalGenerators {σ : Type u} {K : Type v}
    [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    Nontrivial (MinimalGenerators I) := by
  have h2 := hCM.two_le_card_gens (isMinimalMonomialGenIndexing_canonicalMinimalGen I)
  exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)

private lemma isMonomialIdeal_map_ringEquiv {σ₁ σ₂ K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (eσ : σ₁ ≃ σ₂) (eK : K₁ ≃+* K₂) {I : Ideal (MvPolynomial σ₁ K₁)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    let e : MvPolynomial σ₁ K₁ ≃+* MvPolynomial σ₂ K₂ :=
      (MvPolynomial.renameEquiv K₁ eσ).toRingEquiv.trans (MvPolynomial.mapEquiv σ₂ eK)
    MvPolynomial.IsMonomialIdeal (I.map e.toRingHom) := by
  intro e
  rw [hI.eq_span_minimalMonomialExponents, Ideal.map_span]
  have himg :
      (e.toRingHom '' ((fun α : σ₁ →₀ ℕ ↦ MvPolynomial.monomial α (1 : K₁)) ''
          MvPolynomial.minimalMonomialExponents I)) =
        ((fun β : σ₂ →₀ ℕ ↦ MvPolynomial.monomial β (1 : K₂)) ''
          (Finsupp.mapDomain eσ '' MvPolynomial.minimalMonomialExponents I)) := by
    ext x
    simp only [Set.mem_image, e]
    constructor
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      refine ⟨α.mapDomain eσ, ⟨α, hα, rfl⟩, ?_⟩
      symm
      change MvPolynomial.map eK.toRingHom
        (MvPolynomial.rename eσ (MvPolynomial.monomial α 1)) = _
      rw [MvPolynomial.rename_monomial, MvPolynomial.map_monomial, map_one]
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      refine ⟨MvPolynomial.monomial α 1, ⟨α, hα, rfl⟩, ?_⟩
      change MvPolynomial.map eK.toRingHom
        (MvPolynomial.rename eσ (MvPolynomial.monomial α 1)) = _
      rw [MvPolynomial.rename_monomial, MvPolynomial.map_monomial, map_one]
  rw [himg]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

private lemma isLocalization_quotient_atPrime {R : Type*} [CommRing R]
    (p m : Ideal R) [m.IsPrime] (hpm : p ≤ m) :
    let Rm := Localization.AtPrime m
    let Q := p.map (algebraMap R Rm)
    let M := m.map (Ideal.Quotient.mk p)
    have : M.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hpm
    let f : R ⧸ p →+* Rm ⧸ Q :=
      Ideal.quotientMap Q (algebraMap R Rm) Ideal.le_comap_map
    let _ : Algebra (R ⧸ p) (Rm ⧸ Q) := f.toAlgebra
    IsLocalization.AtPrime (Rm ⧸ Q) M := by
  intro Rm Q M hM f _
  have hcomapM : M.comap (Ideal.Quotient.mk p) = m := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hpm]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    have ha : a ∈ m.primeCompl := fun ham ↦ hu (Ideal.mem_map_of_mem _ ham)
    have hunit : IsUnit (algebraMap R Rm a) := IsLocalization.map_units Rm ⟨a, ha⟩
    change IsUnit (Ideal.Quotient.mk Q (algebraMap R Rm a))
    exact hunit.map (Ideal.Quotient.mk Q)
  · intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hy⟩ := IsLocalization.surj m.primeCompl y
    have hsM : Ideal.Quotient.mk p s ∈ M.primeCompl := fun hsm ↦ hs (hcomapM ▸ hsm)
    refine ⟨⟨Ideal.Quotient.mk p a, ⟨Ideal.Quotient.mk p s, hsM⟩⟩, ?_⟩
    change Ideal.Quotient.mk Q y * Ideal.Quotient.mk Q (algebraMap R Rm s) =
      Ideal.Quotient.mk Q (algebraMap R Rm a)
    rw [← map_mul, hy]
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk Q (algebraMap R Rm a) = Ideal.Quotient.mk Q (algebraMap R Rm b) at hxy
    rw [Ideal.Quotient.eq, ← map_sub,
      IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl Rm] at hxy
    obtain ⟨s, hs, hsa⟩ := hxy
    have hsM : Ideal.Quotient.mk p s ∈ M.primeCompl := fun hsm ↦ hs (hcomapM ▸ hsm)
    refine ⟨⟨Ideal.Quotient.mk p s, hsM⟩, ?_⟩
    change Ideal.Quotient.mk p s * Ideal.Quotient.mk p a =
      Ideal.Quotient.mk p s * Ideal.Quotient.mk p b
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub]
    exact hsa

private lemma isPerfect_sameUniv {σ K : Type u} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    I.IsPerfect := by
  obtain ⟨hI_mon, hI_cm, hI_ht⟩ := isCohenMacaulayMonomialCodimTwo_iff.mp hCM
  let _ : Fintype σ := Fintype.ofFinite σ
  let S := MvPolynomial σ K
  let Q := S ⧸ I
  have hI_ne : I ≠ ⊤ := hCM.ne_top
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  have hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialGrade σ K) :=
    TauCeti.isHomogeneous_ideal_of_isMonomialIdeal σ K hI_mon
  let _ : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule K (fun _ : σ ↦ 1)) :=
    MvPolynomial.weightedGradedAlgebra K (fun _ : σ ↦ 1)
  have hI_weighted :
      I.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule K (fun _ : σ ↦ 1)) := by
    rw [hI_mon.eq_span_minimalMonomialExponents]
    refine Ideal.isHomogeneous_span_weightedHomogeneous _ ?_
    rintro _ ⟨α, _, rfl⟩
    refine ⟨α.degree, ?_⟩
    exact MvPolynomial.isWeightedHomogeneous_monomial (fun _ ↦ 1) α (1 : K)
      (by simp only [Finsupp.weight_apply, smul_eq_mul, mul_one]; rfl)
  let m : Ideal S := TauCeti.idealOfVars σ K
  have hm_eq_ker : m = RingHom.ker (MvPolynomial.constantCoeff : S →+* K) :=
    (MvPolynomial.ker_constantCoeff_eq_span_range_X σ K).symm
  have hI_le_m : I ≤ m := by
    rw [hm_eq_ker]
    exact Ideal.IsHomogeneous.le_ker_constantCoeff_of_ne_top (w := fun _ ↦ 1)
      (fun _ ↦ Nat.one_pos) hI_ne hI_weighted
  have hm_max : m.IsMaximal := TauCeti.idealOfVars_isMaximal σ K
  obtain ⟨p, hp, hp_ht⟩ : ∃ p ∈ I.minimalPrimes, p.height = 2 := by
    by_contra hno
    push Not at hno
    have hge3 : ∀ q ∈ I.minimalPrimes, (3 : ℕ∞) ≤ q.height := fun q hq ↦ by
      have h2 : 2 ≤ q.height := by
        rw [← hI_ht, Ideal.height_eq_inf_minimalPrimes]
        exact iInf₂_le q hq
      have hlt : (2 : ℕ∞) < q.height := lt_of_le_of_ne h2 (hno q hq).symm
      exact ENat.add_one_le_iff (by decide : (2 : ℕ∞) ≠ ⊤) |>.mpr hlt
    have h3 : (3 : ℕ∞) ≤ 2 := by
      rw [← hI_ht, Ideal.height_eq_inf_minimalPrimes]
      exact le_iInf₂ hge3
    exact absurd h3 (by decide)
  have hp_prime : p.IsPrime := hp.1.1
  have hI_le_p : I ≤ p := hp.1.2
  have hp_le_m : p ≤ m := by
    rw [hm_eq_ker]
    exact (Ideal.IsHomogeneous.mem_minimalPrimes_le_ker_constantCoeff (w := fun _ ↦ 1)
      (fun _ ↦ Nat.one_pos) hI_weighted hp).2
  let mbar : Ideal Q := m.map (Ideal.Quotient.mk I)
  let pbar : Ideal Q := p.map (Ideal.Quotient.mk I)
  have hmbar_max : mbar.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have e := DoubleQuot.quotQuotEquivQuotOfLE hI_le_m
    let _ : Field (S ⧸ m) := Ideal.Quotient.field m
    exact e.toMulEquiv.isField (Field.toIsField (S ⧸ m))
  have hpbar_le_mbar : pbar ≤ mbar := Ideal.map_mono hp_le_m
  have : pbar.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hI_le_p
  have hpbar_min : pbar ∈ minimalPrimes Q := by
    refine ⟨⟨‹_›, bot_le⟩, fun qbar ⟨hqbar, _⟩ hqle ↦ ?_⟩
    let q : Ideal S := qbar.comap (Ideal.Quotient.mk I)
    have hq_prime : q.IsPrime := hqbar.comap _
    have hI_le_q : I ≤ q := fun x hx ↦ by
      change Ideal.Quotient.mk I x ∈ qbar
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact qbar.zero_mem
    have hq_le_p : q ≤ p := by
      calc q ≤ pbar.comap (Ideal.Quotient.mk I) := Ideal.comap_mono hqle
        _ = p := by
          rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
            sup_eq_left.mpr hI_le_p]
    have hp_le_q : p ≤ q := hp.2 ⟨hq_prime, hI_le_q⟩ hq_le_p
    calc pbar = p.map (Ideal.Quotient.mk I) := rfl
      _ ≤ q.map (Ideal.Quotient.mk I) := Ideal.map_mono hp_le_q
      _ = qbar := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective qbar
  have : mbar.IsPrime := hmbar_max.isPrime
  let Qm := Localization.AtPrime mbar
  let Pbar : Ideal Qm := pbar.map (algebraMap Q Qm)
  have hdisj : Disjoint (mbar.primeCompl : Set Q) pbar :=
    Set.disjoint_left.mpr fun _ hx hxp ↦ hx (hpbar_le_mbar hxp)
  have hPbar_prime : Pbar.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint mbar.primeCompl Qm pbar inferInstance hdisj
  have hPbar_min : Pbar ∈ minimalPrimes Qm := by
    refine ⟨⟨hPbar_prime, bot_le⟩, fun P ⟨hP, _⟩ hPQ ↦ ?_⟩
    let P₀ : Ideal Q := P.comap (algebraMap Q Qm)
    have hP₀ : P₀.IsPrime := hP.comap _
    have hP₀p : P₀ ≤ pbar := by
      calc P₀ ≤ Pbar.comap (algebraMap Q Qm) := Ideal.comap_mono hPQ
        _ = pbar := by
          rw [← Ideal.under_def]
          exact IsLocalization.under_map_of_isPrime_disjoint mbar.primeCompl Qm inferInstance hdisj
    have hpP₀ : pbar ≤ P₀ := hpbar_min.2 ⟨hP₀, bot_le⟩ hP₀p
    calc Pbar = pbar.map (algebraMap Q Qm) := rfl
      _ ≤ P₀.map (algebraMap Q Qm) := Ideal.map_mono hpP₀
      _ = P := IsLocalization.map_under mbar.primeCompl Qm P
  have : TauCeti.Ring.IsCohenMacaulay Q := hI_cm
  have hCM_Qm_mod : Module.IsCohenMacaulay Qm Qm :=
    TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization mbar
  have hequi_Qm : Ring.IsEquidimensional Qm :=
    Ring.isEquidimensional_of_isCohenMacaulay_of_isLocalRing Qm
  have hdepth_Qm :
      (IsLocalRing.depth (ModuleCat.of Qm Qm) : WithBot ℕ∞) = ringKrullDim Qm := by
    have hd := hCM_Qm_mod.depth_eq
    rw [Module.supportDim_self_eq_ringKrullDim] at hd
    exact hd
  have hdim_Qm_eq_P : ringKrullDim (Qm ⧸ Pbar) = ringKrullDim Qm := hequi_Qm Pbar hPbar_min
  let M : Ideal (Q ⧸ pbar) := mbar.map (Ideal.Quotient.mk pbar)
  have hM_max : M.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have e := DoubleQuot.quotQuotEquivQuotOfLE hpbar_le_mbar
    let _ : Field (Q ⧸ mbar) := Ideal.Quotient.field mbar
    exact e.toMulEquiv.isField (Field.toIsField (Q ⧸ mbar))
  have : M.IsPrime := hM_max.isPrime
  have hloc_Pbar := isLocalization_quotient_atPrime pbar mbar hpbar_le_mbar
  let fPbar : Q ⧸ pbar →+* Qm ⧸ Pbar :=
    Ideal.quotientMap Pbar (algebraMap Q Qm) Ideal.le_comap_map
  let _ : Algebra (Q ⧸ pbar) (Qm ⧸ Pbar) := fPbar.toAlgebra
  have hdim_Pbar : ringKrullDim (Qm ⧸ Pbar) = (M.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height M (Qm ⧸ Pbar)
  let eQp : (Q ⧸ pbar) ≃+* (S ⧸ p) := DoubleQuot.quotQuotEquivQuotOfLE hI_le_p
  let mp : Ideal (S ⧸ p) := m.map (Ideal.Quotient.mk p)
  have hM_map : M.map eQp.toRingHom = mp := by
    rw [show M = mbar.map (Ideal.Quotient.mk pbar) from rfl,
      show mbar = m.map (Ideal.Quotient.mk I) from rfl, Ideal.map_map, Ideal.map_map]
    have hc : (eQp.toRingHom.comp (Ideal.Quotient.mk pbar)).comp (Ideal.Quotient.mk I) =
        Ideal.Quotient.mk p := rfl
    rw [hc]
  have : mp.IsMaximal :=
    hM_map ▸ (Ideal.isMaximal_map_iff_of_bijective eQp.toRingHom eQp.bijective).mpr hM_max
  have hM_ht : M.height = mp.height := by
    rw [← hM_map]
    exact (RingEquiv.height_map eQp M).symm
  have : IsDomain (S ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr hp_prime
  have : IrreducibleSpace (PrimeSpectrum (S ⧸ p)) :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
      (by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot)
  have hmp_ht : (mp.height : WithBot ℕ∞) = ringKrullDim (S ⧸ p) :=
    TauCeti.height_eq_ringKrullDim_of_isMaximal K mp
  have hdim_S_p : (p.height : WithBot ℕ∞) + ringKrullDim (S ⧸ p) = ringKrullDim S :=
    Ideal.height_add_ringKrullDim_quotient_of_finiteType K p
  have hdim_S : ringKrullDim S = (Fintype.card σ : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card]
  have hcard_ge : 2 ≤ Fintype.card σ := by
    simpa [Nat.card_eq_fintype_card] using hCM.two_le_card_var
  have hdim_Sp_eq : ringKrullDim (S ⧸ p) = (((Fintype.card σ - 2 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [hp_ht, hdim_S] at hdim_S_p
    cases h : ringKrullDim (S ⧸ p) with
    | bot => simp [h] at hdim_S_p
    | coe a =>
      cases a with
      | top =>
        rw [h] at hdim_S_p
        have htop : (⊤ : WithBot ℕ∞) = ((Fintype.card σ : ℕ∞) : WithBot ℕ∞) := by
          simpa using hdim_S_p
        exact absurd (WithBot.coe_inj.mp htop) (ENat.top_ne_natCast _)
      | coe n =>
        rw [h] at hdim_S_p
        have hnat : 2 + n = Fintype.card σ := by exact_mod_cast hdim_S_p
        have hn : n = Fintype.card σ - 2 := by omega
        subst hn
        rfl
  have hdepth_Qm_val : IsLocalRing.depth (ModuleCat.of Qm Qm) = ((Fintype.card σ - 2 : ℕ) : ℕ∞) :=
    WithBot.coe_inj.mp (by rw [hdepth_Qm, ← hdim_Qm_eq_P, hdim_Pbar, hM_ht, hmp_ht, hdim_Sp_eq])
  have hm_depth : m.depth (ModuleCat.of S Q) = ((Fintype.card σ - 2 : ℕ) : ℕ∞) := by
    have hsc : m.depth (ModuleCat.of S Q) = mbar.depth (ModuleCat.of Q Q) :=
      Ideal.depth_restrictScalars_eq_map (A := S) (S := Q) (N := Q) m
    have hiInf : mbar.depth (ModuleCat.of Q Q) =
        ⨅ (q : PrimeSpectrum Q) (_ : mbar ≤ q.asIdeal),
          IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q.asIdeal)
            (LocalizedModule q.asIdeal.primeCompl Q)) :=
      Ideal.depth_eq_iInf_prime mbar (ModuleCat.of Q Q)
    have hiInf_eq : mbar.depth (ModuleCat.of Q Q) =
        IsLocalRing.depth (ModuleCat.of Qm (LocalizedModule mbar.primeCompl Q)) := by
      rw [hiInf]
      refine le_antisymm (iInf₂_le (⟨mbar, ‹_›⟩ : PrimeSpectrum Q) le_rfl) (le_iInf₂ fun q hq ↦ ?_)
      have hqm : q.asIdeal = mbar := (hmbar_max.eq_of_le q.isPrime.ne_top hq).symm
      cases q with
      | mk qi qpr => dsimp only at hqm; subst hqm; exact le_rfl
    rw [hsc, hiInf_eq, Ideal.depth_localizedModule_self mbar, hdepth_Qm_val]
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  let Qobj := TauCeti.quotientIdealObj σ K I hI_hom
  have hab := TauCeti.projectiveDimension_add_depth_eq_card Qobj
  change projectiveDimension (ModuleCat.of S Q) +
      (m.depth (ModuleCat.of S Q) : WithBot ℕ∞) = (Fintype.card σ : WithBot ℕ∞) at hab
  rw [hm_depth] at hab
  have hpd_eq_two : projectiveDimension (ModuleCat.of S Q) = (2 : WithBot ℕ∞) := by
    cases h : projectiveDimension (ModuleCat.of S Q) with
    | bot => simp [h] at hab
    | coe a =>
      cases a with
      | top =>
        rw [h] at hab
        have htop : (⊤ : WithBot ℕ∞) = ((Fintype.card σ : ℕ∞) : WithBot ℕ∞) := by
          simpa using hab
        exact absurd (WithBot.coe_inj.mp htop) (ENat.top_ne_natCast _)
      | coe n =>
        rw [h] at hab
        have hnat : n + (Fintype.card σ - 2) = Fintype.card σ := by exact_mod_cast hab
        have hn : n = 2 := by omega
        subst hn
        rfl
  have hpd_ne_top : projectiveDimension (ModuleCat.of S Q) ≠ ⊤ := by
    rw [hpd_eq_two]
    intro htop
    exact ENat.natCast_ne_top 2 (WithBot.coe_inj.mp htop)
  have : TauCeti.Ring.IsCohenMacaulay S := MvPolynomial.instIsCohenMacaulay
  have hgrade : I.depth (ModuleCat.of S S) = 2 := by
    rw [TauCeti.Ring.IsCohenMacaulay.grade_eq_height I, hI_ht]
  rw [Ideal.isPerfect_iff]
  refine ⟨hI_ne, hpd_ne_top, ?_⟩
  rw [hgrade, hpd_eq_two]
  rfl

private lemma isPerfect_of_ringEquiv {σ₁ : Type u} {K₁ : Type v} {σ₂ K₂ : Type (max u v)}
    [Field K₁] [Field K₂] [Finite σ₂] (eσ : σ₁ ≃ σ₂) (eK : K₁ ≃+* K₂)
    {I : Ideal (MvPolynomial σ₁ K₁)} (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    I.IsPerfect := by
  obtain ⟨hI_mon, hI_cm, hI_ht⟩ := isCohenMacaulayMonomialCodimTwo_iff.mp hCM
  let e : MvPolynomial σ₁ K₁ ≃+* MvPolynomial σ₂ K₂ :=
    (MvPolynomial.renameEquiv K₁ eσ).toRingEquiv.trans (MvPolynomial.mapEquiv σ₂ eK)
  let I' : Ideal (MvPolynomial σ₂ K₂) := I.map e.toRingHom
  have hI'_mon : MvPolynomial.IsMonomialIdeal I' := isMonomialIdeal_map_ringEquiv eσ eK hI_mon
  have eQuot : (MvPolynomial σ₁ K₁ ⧸ I) ≃+* (MvPolynomial σ₂ K₂ ⧸ I') :=
    Ideal.quotientEquiv I I' e rfl
  have : TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ₁ K₁ ⧸ I) := hI_cm
  have hCM_Q' : TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ₂ K₂ ⧸ I') :=
    eQuot.isCohenMacaulay
  have hht' : I'.height = 2 := by
    exact (RingEquiv.height_map e I).trans hI_ht
  have hCM' : IsCohenMacaulayMonomialCodimTwo I' :=
    isCohenMacaulayMonomialCodimTwo_iff.mpr ⟨hI'_mon, hCM_Q', hht'⟩
  exact (RingEquiv.isPerfect_map_iff e I).mp (isPerfect_sameUniv hCM')

/-- Every Cohen–Macaulay monomial ideal of codimension `2` in `MvPolynomial σ K` is perfect. -/
theorem IsCohenMacaulayMonomialCodimTwo.isPerfect {σ : Type u} {K : Type v} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) : I.IsPerfect :=
  isPerfect_of_ringEquiv (σ₂ := ULift.{v} σ) (K₂ := ULift.{u} K)
    (Equiv.ulift : ULift.{v} σ ≃ σ).symm (ULift.ringEquiv : ULift.{u} K ≃+* K).symm hCM

/-- For a Cohen–Macaulay monomial ideal `I` of codimension `2`, `pd_S(S / I) = 2`. -/
theorem IsCohenMacaulayMonomialCodimTwo.projectiveDimension_quotient_eq_two
    {σ : Type u} {K : Type v} [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    projectiveDimension (ModuleCat.of (MvPolynomial σ K) (MvPolynomial σ K ⧸ I)) = 2 := by
  have : TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ K) := MvPolynomial.instIsCohenMacaulay
  rw [← hCM.isPerfect.grade_eq_projectiveDimension,
    TauCeti.Ring.IsCohenMacaulay.grade_eq_height I,
    (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).2.2]
  rfl

/-- For any minimal monomial generator indexing `u` of a Cohen–Macaulay monomial ideal `I` of
codimension `2`, the first syzygy module `syzygyModule u` is projective over `MvPolynomial σ K`. -/
theorem IsCohenMacaulayMonomialCodimTwo.projective_syzygyModule
    {σ : Type u} {K : Type v} [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hCM : IsCohenMacaulayMonomialCodimTwo I) {V : Type*} [Fintype V]
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u) :
    Module.Projective (MvPolynomial σ K) (syzygyModule u) := by
  classical
  let S := MvPolynomial σ K
  have hpd2 : HasProjectiveDimensionLE (ModuleCat.of S (S ⧸ I)) 2 :=
    (projectiveDimension_le_iff _ 2).mp hCM.projectiveDimension_quotient_eq_two.le
  have hpd_ker : HasProjectiveDimensionLE (ModuleCat.of S (LinearMap.ker I.mkQ)) 1 :=
    (LinearMap.hasProjectiveDimensionLE_succ_iff_ker I.mkQ_surjective 1).mp hpd2
  let eI : ModuleCat.of S (LinearMap.ker I.mkQ) ≃ₗ[S] ModuleCat.of S I :=
    LinearEquiv.ofEq _ _ (Submodule.ker_mkQ I)
  have hpd_I : HasProjectiveDimensionLE (ModuleCat.of S I) 1 :=
    ModuleCat.hasProjectiveDimensionLE_of_linearEquiv.{max u v, max u v} eI 1
  let n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let u' : Fin n → S := fun k ↦ u (eV.symm k)
  have hI_mon := (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).1
  have hu_range := (isMinimalMonomialGenIndexing_iff.mp hu).2.2
  have hrange_u' : LinearMap.range (monomialGenLin u') = I := by
    have hspan_u : Ideal.span (Set.range u) = I := by
      rw [hu_range, ← hI_mon.eq_span_minimalMonomialExponents]
    have hspan_u' : Ideal.span (Set.range u') = I := by
      rw [← hspan_u]
      congr 1
      ext x
      simp only [Set.mem_range, u']
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨eV.symm k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨eV i, by simp [hi]⟩⟩
    ext x
    simp only [LinearMap.mem_range, monomialGenLin_apply]
    constructor
    · rintro ⟨f, rfl⟩
      exact hspan_u' ▸ Ideal.sum_mem _ fun k _ ↦
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
    · intro hx
      rw [← hspan_u', Ideal.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨fun k ↦ c k, Finset.sum_congr rfl fun k _ ↦ smul_eq_mul _ _⟩
  let φ : (Fin n → S) →ₗ[S] I :=
    (monomialGenLin u').codRestrict I fun f ↦ hrange_u' ▸ LinearMap.mem_range_self _ f
  have hφ_surj : Function.Surjective φ := fun ⟨x, hx⟩ ↦ by
    obtain ⟨f, hf⟩ := hrange_u'.symm ▸ hx
    exact ⟨f, Subtype.ext hf⟩
  have hpd_ker_φ : HasProjectiveDimensionLE (ModuleCat.of S (LinearMap.ker φ)) 0 :=
    (LinearMap.hasProjectiveDimensionLE_succ_iff_ker hφ_surj 0).mp hpd_I
  have hcat_proj : CategoryTheory.Projective (ModuleCat.of S (LinearMap.ker φ)) :=
    (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero
      (X := ModuleCat.of S (LinearMap.ker φ))).mpr hpd_ker_φ
  have hmod_proj : Module.Projective S (LinearMap.ker φ) :=
    (IsProjective.iff_projective (R := S) (P := LinearMap.ker φ)).mpr hcat_proj
  have hker_eq : LinearMap.ker φ = syzygyModule u' := by
    ext f
    rw [syzygyModule_def, LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
    rfl
  let eU : LinearMap.ker φ ≃ₗ[S] syzygyModule u :=
    (LinearEquiv.ofEq _ _ hker_eq).trans
      { toFun := fun ⟨f, hf⟩ ↦ ⟨fun i ↦ f (eV i), by
          rw [mem_syzygyModule_iff] at hf ⊢
          have hsum : ∑ i : V, f (eV i) * u i = ∑ k : Fin n, f k * u' k := by
            rw [← eV.sum_comp (fun k ↦ f k * u' k)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [u']
          rw [hsum, hf]⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨fun k ↦ g (eV.symm k), by
          rw [mem_syzygyModule_iff] at hg ⊢
          have hsum : ∑ k : Fin n, g (eV.symm k) * u' k = ∑ i : V, g i * u i := by
            rw [← eV.symm.sum_comp (fun i ↦ g i * u i)]
          rw [hsum, hg]⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (by funext k; simp)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by funext i; simp)
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (by funext i; simp)
        map_smul' := fun c ⟨_, _⟩ ↦ Subtype.ext (by funext i; simp) }
  exact Module.Projective.of_equiv' eU

end PerfectionAndProjectivity

end Papers.arxiv_0804_0475
