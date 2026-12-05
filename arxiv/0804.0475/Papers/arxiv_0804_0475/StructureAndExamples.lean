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
public import Papers.arxiv_0804_0475.GenericTreeIdeal
public import Papers.arxiv_0804_0475.HilbertBurchConverse
public import Papers.arxiv_0804_0475.RelationTrees
public import Papers.arxiv_0804_0475.TaylorSyzygies

import PaperLib.RingTheory.HilbertBurch.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Structure Theorem, Generic and Extreme Relation Trees, and Section 2 Examples

This module formalizes Theorem 1.5(a), the combined characterization Theorem 1.5, Proposition 2.1,
Proposition 2.3, and the explicit 4-generator, 6-variable witness of Section 2 from
Muhammad Naeem, *Cohen-Macaulay monomial ideals of codimension 2* (`arXiv:0804.0475v1`),
under standard Lean axioms:

1. **Structure theorem for Cohen–Macaulay monomial ideals of codimension 2**:
   `exists_tree_structure_of_isCohenMacaulayMonomialCodimTwo`, `structure_codim_two_cm_monomial`,
   `structure_codim_two_cm_monomial_fin`, and `theorem_1_5_iff`.
2. **Unique relation tree of a generic tree ideal**:
   `relationTreesOfIndexing_genericTreeGen` and `relationTrees_genericTreeIdeal`.
3. **Complete set of trees for the codimension-2 squarefree monomial ideal**:
   `prodExceptGen`, `prodExceptIdeal`, `isMinimalMonomialGenIndexing_prodExceptGen`,
   `taylorCoeff_prodExceptGen`, `isCohenMacaulayMonomialCodimTwo_prodExceptIdeal`,
   `hasLinearResolution_prodExceptIdeal`, `relationTreesOfIndexing_prodExceptGen`, and
   `relationTrees_prodExceptIdeal`.
4. **Explicit 4-generator, 6-variable witness where `𝒯(I) ⊂ 𝒯(G(I))` is strict**:
   `secTwoExampleGen`, `secTwoExampleIdeal`, `secTwoGamma1`, `secTwoGamma2`, `secTwoGamma3`,
   `secTwoGamma3Matrix`, `isCohenMacaulayMonomialCodimTwo_secTwoExampleIdeal`,
   `isMinimalMonomialGenIndexing_secTwoExampleGen`, `relationTreesOfIndexing_secTwoExampleGen`,
   `secTwoGamma3_mem_spanningTreeGraphs_taylorGraph`, `secTwoGamma3_notMem_relationTreesOfIndexing`,
   `secTwoGamma3_minors_eq_X2_mul_ideal`, and `exists_relationTrees_ssubset_spanningTreeGraphs`.

## Source correspondence

* Theorem 1.5(a) (`main.tex` lines 532–542 & 549–575):
  `exists_tree_structure_of_isCohenMacaulayMonomialCodimTwo`, `structure_codim_two_cm_monomial`,
  `structure_codim_two_cm_monomial_fin`, `theorem_1_5_iff`.
* Proposition 2.1 (`main.tex` lines 677–682 & 734–742):
  `relationTreesOfIndexing_genericTreeGen`, `relationTrees_genericTreeIdeal`.
* Proposition 2.3 (`main.tex` lines 749–768):
  `prodExceptGen`, `prodExceptIdeal`, `relationTreesOfIndexing_prodExceptGen`,
  `relationTrees_prodExceptIdeal`.
* Section 2 explicit example (`main.tex` lines 648–671 & 841–857): `secTwoExampleGen`,
  `secTwoExampleIdeal`, `secTwoGamma1`, `secTwoGamma2`, `secTwoGamma3`,
  `relationTreesOfIndexing_secTwoExampleGen`, `secTwoGamma3_minors_eq_X2_mul_ideal`,
  `exists_relationTrees_ssubset_spanningTreeGraphs`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_0804_0475

/-! ### 1. Structure Theorem for Cohen–Macaulay Monomial Ideals of Codimension 2 -/

section StructureTheorem

private lemma span_range_eq_of_isMinimalMonomialGenIndexing {V σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hmon : MvPolynomial.IsMonomialIdeal I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u) :
    Ideal.span (Set.range u) = I := by
  rw [(isMinimalMonomialGenIndexing_iff.mp hu).2.2, ← hmon.eq_span_minimalMonomialExponents]

private lemma isUnit_of_le_span_singleton_of_height_two {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hht : I.height = 2) {c : MvPolynomial σ K}
    (hIc : I ≤ Ideal.span {c}) : IsUnit c := by
  by_contra hnu
  have hne : Ideal.span ({c} : Set (MvPolynomial σ K)) ≠ ⊤ := by
    rwa [ne_eq, Ideal.span_singleton_eq_top]
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hne
  have _ : (Ideal.span ({c} : Set (MvPolynomial σ K))).IsPrincipal := ⟨⟨c, rfl⟩⟩
  have hp_le : p.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp
  have _ : p.IsPrime := hp.1.1
  obtain ⟨q, hq_min, hq_le⟩ := Ideal.exists_minimalPrimes_le (hIc.trans hp.1.2)
  have hIq : I.height ≤ q.height := by
    rw [Ideal.height_eq_inf_minimalPrimes]; exact iInf₂_le q hq_min
  have h21 : (2 : ℕ∞) ≤ 1 := by rw [← hht]; exact (hIq.trans (Ideal.height_mono hq_le)).trans hp_le
  exact absurd h21 (by decide)

private lemma le_of_monomial_eq_mul_monomial {σ R : Type*} [CommRing R]
    {α β : σ →₀ ℕ} {p : MvPolynomial σ R} (hp : p ≠ 0)
    (h : MvPolynomial.monomial α (1 : R) = p * MvPolynomial.monomial β 1) : β ≤ α := by
  classical
  have hne : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun hemp ↦ hp (MvPolynomial.support_eq_empty.mp hemp)
  obtain ⟨γ, hγ⟩ := hne
  have hc : p.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
  have hcoeff := congrArg (fun q : MvPolynomial σ R ↦ q.coeff (γ + β)) h
  rw [MvPolynomial.coeff_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hcoeff
  have hα : α = γ + β := by
    by_contra hne'
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne')] at hcoeff
    exact hc hcoeff.symm
  rw [hα]
  exact le_add_of_nonneg_left bot_le

private lemma eq_of_isMonicMonomial_eq_unit_mul {σ R : Type*} [CommRing R] [Nontrivial R]
    {x y d : MvPolynomial σ R} (hx : IsMonicMonomial x) (hy : IsMonicMonomial y)
    (hd : IsUnit d) (hxy : x = d * y) : x = y := by
  obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp hx
  obtain ⟨β, rfl⟩ := isMonicMonomial_iff.mp hy
  obtain ⟨d', hd'⟩ := isUnit_iff_exists_inv.mp hd
  have hd_ne : d ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : MvPolynomial σ R) ≠ 0)
    (by simpa [h0] using hd'.symm)
  have hd'_ne : d' ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : MvPolynomial σ R) ≠ 0)
    (by simpa [h0] using hd'.symm)
  have hba : β ≤ α := le_of_monomial_eq_mul_monomial hd_ne hxy
  have hyx : MvPolynomial.monomial β (1 : R) = d' * MvPolynomial.monomial α 1 := by
    rw [hxy, ← mul_assoc, mul_comm d' d, hd', one_mul]
  rw [le_antisymm (le_of_monomial_eq_mul_monomial hd'_ne hyx) hba]

private lemma isTreeEdgeListing_of_isHilbertBurchTaylorRows {σ K V : Type*} [Field K] [Finite σ]
    [Fintype V] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u)
    {m : ℕ} {edges : Fin m → V × V} (hHB : IsHilbertBurchTaylorRows u edges) :
    IsTreeEdgeListing (graphOfEdges edges) edges := by
  classical
  have htree := isTree_of_mem_relationTreesOfIndexing hCM hu
    (mem_relationTreesOfIndexing_iff.mpr ⟨m, edges, hHB, rfl⟩)
  have hm := isHilbertBurchTaylorRows_card_eq hCM hu hHB
  have hne := (isHilbertBurchTaylorRows_iff.mp hHB).1
  have hadj : ∀ k : Fin m, (graphOfEdges edges).Adj (edges k).1 (edges k).2 := fun k ↦
    (graphOfEdges_adj edges _ _).mpr ⟨hne k, k, rfl⟩
  let f : Fin m → (graphOfEdges edges).edgeFinset := fun k ↦
    ⟨s((edges k).1, (edges k).2), SimpleGraph.mem_edgeFinset.mpr (hadj k)⟩
  have hsurj : Function.Surjective f := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, k, hk⟩ := (graphOfEdges_adj edges a b).mp (SimpleGraph.mem_edgeFinset.mp he)
      exact ⟨k, Subtype.ext hk⟩
  have hcard_e : Fintype.card (graphOfEdges edges).edgeFinset = Fintype.card (Fin m) := by
    have hce := htree.card_edgeFinset; rw [Fintype.card_coe, Fintype.card_fin]; omega
  have hinj_f := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_e.symm⟩).1
  exact isTreeEdgeListing_iff.mpr ⟨hadj, fun _ _ hk ↦ hinj_f (Subtype.ext hk),
    fun a b hab ↦ ((graphOfEdges_adj edges a b).mp hab).2⟩

private lemma eq_substitutedTreeGen_of_isHilbertBurchTaylorRows {σ K V : Type*} [Field K]
    [Finite σ] [Fintype V] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u)
    {m : ℕ} {edges : Fin m → V × V} (hHB : IsHilbertBurchTaylorRows u edges)
    (hΓ : (graphOfEdges edges).IsTree) :
    ∀ j : V, u j = substitutedTreeGen hΓ (taylorCoeff u) j := by
  classical
  let S := MvPolynomial σ K
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  have hm := isHilbertBurchTaylorRows_card_eq hCM hu hHB
  have hE := isTreeEdgeListing_of_isHilbertBurchTaylorRows hCM hu hHB
  let eV : Fin (m + 1) ≃ V := (Fintype.equivFinOfCardEq hm.symm).symm
  let A : Matrix (Fin m) (Fin (m + 1)) S :=
    Matrix.of fun k l ↦ edgeRelationRow (taylorCoeff u) (edges k) (eV l)
  let B : Matrix (Fin (m + 1)) (Fin m) S := A.transpose
  have hA_eq : ∀ (k : Fin m) (l : Fin (m + 1)),
      A k l = taylorRelation u (edges k).1 (edges k).2 (eV l) := fun k l ↦ by
    change edgeRelationRow (taylorCoeff u) (edges k) (eV l) = _; rw [taylorRelation_def]
  have hB_mulVec : ∀ (c : Fin m → S) (i : V),
      B.mulVecLin c (eV.symm i) =
        (∑ k : Fin m, c k • taylorRelation u (edges k).1 (edges k).2) i := fun c i ↦ by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [B, Matrix.transpose_apply, hA_eq, Equiv.apply_symm_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  obtain ⟨_, hli, hspan⟩ := isHilbertBurchTaylorRows_iff.mp hHB
  have hinj : Function.Injective B.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum0 : ∑ k : Fin m, c k • taylorRelation u (edges k).1 (edges k).2 = 0 := by
      funext i; rw [← hB_mulVec c i, hc, Pi.zero_apply, Pi.zero_apply]
    exact funext (Fintype.linearIndependent_iff.mp hli c hsum0)
  have hexact : Function.Exact B.mulVecLin (monomialGenLin (u ∘ eV)) := by
    intro f; rw [Set.mem_range]
    constructor
    · intro hf
      have hf_syz : (fun i : V ↦ f (eV.symm i)) ∈ syzygyModule u := by
        rw [mem_syzygyModule_iff, ← eV.sum_comp (fun i ↦ f (eV.symm i) * u i)]
        rw [monomialGenLin_apply] at hf; simpa [Function.comp_apply] using hf
      rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hf_syz
      obtain ⟨c, hc⟩ := hf_syz
      exact ⟨c, funext fun l ↦ by simpa [← hB_mulVec c (eV l)] using congrFun hc (eV l)⟩
    · rintro ⟨c, rfl⟩
      rw [monomialGenLin_apply]
      have hmem : (∑ k : Fin m, c k • taylorRelation u (edges k).1 (edges k).2) ∈
          syzygyModule u := by
        rw [← hspan]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      rw [mem_syzygyModule_iff, ← eV.sum_comp] at hmem
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hmem
      rw [← hB_mulVec c (eV l), Equiv.symm_apply_apply]; rfl
  have hrel := B.isRelPrime_signedMaximalMinor_of_injective_of_exact hinj hexact
  have hker_u : ∀ k : Fin m, ∑ l : Fin (m + 1), u (eV l) * B l k = 0 := fun k ↦ by
    have hmem := mem_syzygyModule_iff.mp
      (taylorRelation_mem_syzygyModule hu_mon (edges k).1 (edges k).2)
    rw [← eV.sum_comp] at hmem
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hmem
    simp [B, Matrix.transpose_apply, hA_eq, mul_comm]
  obtain ⟨c, hc⟩ := B.exists_eq_smul_signedMaximalMinor_of_isRelPrime hrel hker_u
  have hIc : I ≤ Ideal.span {c} := by
    rw [← span_range_eq_of_isMinimalMonomialGenIndexing
      (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).1 hu, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    have hj := congrFun hc (eV.symm j)
    simp only [Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] at hj
    exact ⟨B.signedMaximalMinor (eV.symm j), hj⟩
  have hc_unit := isUnit_of_le_span_singleton_of_height_two
    (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).2.2 hIc
  intro j
  let l : Fin (m + 1) := eV.symm j
  obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ eV edges hE
    (taylorCoeff u) l
  have hj_eq : u j = (c * ((s : ℤ) : S)) * substitutedTreeGen hΓ (taylorCoeff u) j := by
    have h1 := congrFun hc l
    simp only [Pi.smul_apply, smul_eq_mul, l, Equiv.apply_symm_apply] at h1
    rw [← rowMatrixSignedMinor_def] at h1
    change u j = c * rowMatrixSignedMinor A l at h1
    rw [h1, hs, show eV l = j from eV.apply_symm_apply j, mul_assoc]
  have hs_sq : ((s : ℤ) : S) * ((s : ℤ) : S) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hs_unit : IsUnit ((s : ℤ) : S) := ⟨⟨((s : ℤ) : S), ((s : ℤ) : S), hs_sq, hs_sq⟩, rfl⟩
  exact eq_of_isMonicMonomial_eq_unit_mul (hu_mon j)
    (isMonicMonomial_substitutedTreeGen hΓ (fun a b _ ↦ taylorCoeff_isMonicMonomial u a b) j)
    (hc_unit.mul hs_unit) hj_eq

private lemma monicGcd_eq_one_of_substitutedTreeIdeal {V σ K : Type*} [Field K] [Finite σ]
    [Fintype V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {w : V → V → MvPolynomial σ K}
    (hw : ∀ i j : V, Γ.Adj i j → IsMonicMonomial (w i j))
    (hht : (substitutedTreeIdeal hΓ w).height = 2) :
    ∀ i j : V, i ≠ j → monicGcd (w i (firstStep hΓ i j)) (w j (lastStep hΓ i j)) = 1 := by
  classical
  let φ : MvPolynomial (V × V) K →+* MvPolynomial σ K :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun p : V × V ↦ w p.1 p.2)
  have hφ_gen : ∀ k : V, φ (genericTreeGen (R := K) hΓ k) = substitutedTreeGen hΓ w k := fun k ↦ by
    rw [genericTreeGen_def, substitutedTreeGen_def, map_prod]
    exact Finset.prod_congr rfl fun r _ ↦ MvPolynomial.eval₂Hom_X' _ _ _
  intro i j hij
  have hI_le_pair : substitutedTreeIdeal hΓ w ≤
      Ideal.span {w i (firstStep hΓ i j), w j (lastStep hΓ i j)} := by
    rw [substitutedTreeIdeal_def, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem : genericTreeGen (R := K) hΓ k ∈ genericTreeIdeal K hΓ := by
      rw [genericTreeIdeal_def]; exact Ideal.subset_span ⟨k, rfl⟩
    rw [genericTreeIdeal_eq_iInf K hΓ] at hmem
    have hmap := Ideal.mem_map_of_mem φ
      (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hmem i) j) hij)
    rw [Ideal.map_span, Set.image_pair, genericVar_apply, genericVar_apply, hφ_gen k] at hmap
    dsimp only [φ] at hmap
    rwa [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X'] at hmap
  by_contra hne1
  obtain ⟨α, hα⟩ := isMonicMonomial_iff.mp (hw i (firstStep hΓ i j) (adj_firstStep hΓ hij))
  obtain ⟨β, hβ⟩ := isMonicMonomial_iff.mp (hw j (lastStep hΓ i j) (adj_lastStep hΓ hij).symm)
  rw [hα, hβ, monicGcd_monomial_one] at hne1
  have hinf_ne : α ⊓ β ≠ 0 := fun h0 ↦ hne1 (by simp [h0])
  obtain ⟨s, hs⟩ : ∃ s : σ, (α ⊓ β) s ≠ 0 := by
    by_contra hall; push Not at hall; exact hinf_ne (Finsupp.ext hall)
  have hmin : min (α s) (β s) ≠ 0 := by simpa [Finsupp.inf_apply] using hs
  have hXdvd : ∀ γ : σ →₀ ℕ, 1 ≤ γ s →
      (MvPolynomial.X s : MvPolynomial σ K) ∣ MvPolynomial.monomial γ 1 := fun γ hγ ↦ by
    refine ⟨MvPolynomial.monomial (γ - Finsupp.single s 1) 1, ?_⟩
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun δ ↦ MvPolynomial.monomial δ (1 : K)) ?_
    ext t; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hst : s = t
    · subst hst; simp; omega
    · simp [hst]
  have hle_X : substitutedTreeIdeal hΓ w ≤ Ideal.span {(MvPolynomial.X s : MvPolynomial σ K)} := by
    refine hI_le_pair.trans (Ideal.span_le.mpr ?_)
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton, hα]; exact hXdvd α (by omega)
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton, hβ]; exact hXdvd β (by omega)
  exact (MvPolynomial.prime_X (R := K) (i := s)).not_isUnit
    (isUnit_of_le_span_singleton_of_height_two hht hle_X)

/-- Every Cohen–Macaulay monomial ideal of codimension `2` with minimal monomial generator indexing
`u : V → MvPolynomial σ K` arises as `substitutedTreeIdeal hΓ w` for a tree `Γ` on `V` and monic
edge monomials `w` satisfying the pairwise geodesic gcd condition, with `u j = substitutedTreeGen
hΓ w j` for every `j`. -/
theorem exists_tree_structure_of_isCohenMacaulayMonomialCodimTwo {σ K V : Type*} [Field K]
    [Finite σ] [Fintype V] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u) :
    ∃ (Γ : SimpleGraph V) (hΓ : Γ.IsTree) (w : V → V → MvPolynomial σ K),
      (∀ i j : V, Γ.Adj i j → IsMonicMonomial (w i j)) ∧
      (∀ i j : V, i ≠ j → monicGcd (w i (firstStep hΓ i j)) (w j (lastStep hΓ i j)) = 1) ∧
      (∀ j : V, u j = substitutedTreeGen hΓ w j) ∧
      I = substitutedTreeIdeal hΓ w := by
  obtain ⟨Γ, hΓ_mem⟩ := nonempty_relationTreesOfIndexing hCM hu
  obtain ⟨m, edges, hHB, rfl⟩ := mem_relationTreesOfIndexing_iff.mp hΓ_mem
  have hΓ := isTree_of_mem_relationTreesOfIndexing hCM hu hΓ_mem
  let w := taylorCoeff u
  have hw_mon : ∀ i j : V, (graphOfEdges edges).Adj i j → IsMonicMonomial (w i j) :=
    fun i j _ ↦ taylorCoeff_isMonicMonomial u i j
  have hu_eq : ∀ j : V, u j = substitutedTreeGen hΓ w j :=
    eq_substitutedTreeGen_of_isHilbertBurchTaylorRows hCM hu hHB hΓ
  have hI_eq : I = substitutedTreeIdeal hΓ w := by
    rw [← span_range_eq_of_isMinimalMonomialGenIndexing
      (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).1 hu, substitutedTreeIdeal_def]
    congr 1; ext x; simp [hu_eq]
  have hgcd := monicGcd_eq_one_of_substitutedTreeIdeal hΓ hw_mon
    (hI_eq ▸ (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).2.2)
  exact ⟨graphOfEdges edges, hΓ, w, hw_mon, hgcd, hu_eq, hI_eq⟩

/-- Canonical structure theorem for a Cohen–Macaulay monomial ideal `I` of codimension `2` on its
minimal generator set `MinimalGenerators I`. -/
theorem structure_codim_two_cm_monomial {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    ∃ (Γ : SimpleGraph (MinimalGenerators I)) (hΓ : Γ.IsTree)
      (w : MinimalGenerators I → MinimalGenerators I → MvPolynomial σ K),
      (∀ i j, Γ.Adj i j → IsMonicMonomial (w i j)) ∧
      (∀ i j, i ≠ j → monicGcd (w i (firstStep hΓ i j)) (w j (lastStep hΓ i j)) = 1) ∧
      (∀ j, canonicalMinimalGen I j = substitutedTreeGen hΓ w j) ∧
      I = substitutedTreeIdeal hΓ w :=
  exists_tree_structure_of_isCohenMacaulayMonomialCodimTwo hCM
    (isMinimalMonomialGenIndexing_canonicalMinimalGen I)

/-- Structure theorem for a Cohen–Macaulay monomial ideal `I` of codimension `2` minimally
generated by `m + 1` monomials, formulated on `Fin (m + 1)` with ordered gcd condition `i < j`. -/
theorem structure_codim_two_cm_monomial_fin {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {m : ℕ} (hm : m + 1 = Fintype.card (MinimalGenerators I)) :
    ∃ (Γ : SimpleGraph (Fin (m + 1))) (hΓ : Γ.IsTree)
      (w : Fin (m + 1) → Fin (m + 1) → MvPolynomial σ K),
      (∀ i j : Fin (m + 1), Γ.Adj i j → IsMonicMonomial (w i j)) ∧
      (∀ i j : Fin (m + 1), i < j →
        monicGcd (w i (firstStep hΓ i j)) (w j (lastStep hΓ i j)) = 1) ∧
      I = substitutedTreeIdeal hΓ w := by
  let e : Fin (m + 1) ≃ MinimalGenerators I := (Fintype.equivFinOfCardEq hm.symm).symm
  have hcan := isMinimalMonomialGenIndexing_iff.mp
    (isMinimalMonomialGenIndexing_canonicalMinimalGen I)
  have hu : IsMinimalMonomialGenIndexing I (canonicalMinimalGen I ∘ e) :=
    isMinimalMonomialGenIndexing_iff.mpr ⟨hcan.1.comp e.injective, fun k ↦ hcan.2.1 (e k),
      by rw [Set.range_comp, e.range_eq_univ, Set.image_univ, hcan.2.2]⟩
  obtain ⟨Γ, hΓ, w, hw, hgcd, _, hI⟩ :=
    exists_tree_structure_of_isCohenMacaulayMonomialCodimTwo hCM hu
  exact ⟨Γ, hΓ, w, hw, fun i j hij ↦ hgcd i j hij.ne, hI⟩

private lemma monicGcd_comm {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {a b : MvPolynomial σ R} (ha : IsMonicMonomial a) (hb : IsMonicMonomial b) :
    monicGcd a b = monicGcd b a := by
  obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp ha
  obtain ⟨β, rfl⟩ := isMonicMonomial_iff.mp hb
  rw [monicGcd_monomial_one, monicGcd_monomial_one, inf_comm]

/-- Combined characterization of proper Cohen–Macaulay monomial ideals of codimension `2` in
`MvPolynomial σ K`. -/
theorem theorem_1_5_iff {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hne : I ≠ ⊤) :
    IsCohenMacaulayMonomialCodimTwo I ↔
      ∃ (m : ℕ) (Γ : SimpleGraph (Fin (m + 2))) (hΓ : Γ.IsTree)
        (w : Fin (m + 2) → Fin (m + 2) → MvPolynomial σ K),
        (∀ i j : Fin (m + 2), Γ.Adj i j → IsMonicMonomial (w i j)) ∧
        (∀ i j : Fin (m + 2), i < j →
          monicGcd (w i (firstStep hΓ i j)) (w j (lastStep hΓ i j)) = 1) ∧
        I = substitutedTreeIdeal hΓ w := by
  constructor
  · intro hCM
    have h2 := hCM.two_le_card_gens (isMinimalMonomialGenIndexing_canonicalMinimalGen I)
    let m : ℕ := Fintype.card (MinimalGenerators I) - 2
    obtain ⟨Γ, hΓ, w, hw, hgcd, hI⟩ := structure_codim_two_cm_monomial_fin hCM (m := m + 1)
      (by omega)
    exact ⟨m, Γ, hΓ, w, hw, hgcd, hI⟩
  · rintro ⟨m, Γ, hΓ, w, hw, hgcd, rfl⟩
    refine isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal hΓ (by simp) hw ?_ hne
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hgcd i j hlt
    · have h := hgcd j i hgt
      rw [firstStep_eq_lastStep_symm hΓ j i, lastStep_eq_firstStep_symm hΓ j i,
        monicGcd_comm (hw j (lastStep hΓ i j) (adj_lastStep hΓ hij).symm)
          (hw i (firstStep hΓ i j) (adj_firstStep hΓ hij))] at h
      exact h

end StructureTheorem

/-! ### 2. Uniqueness of the Relation Tree for Generic Tree Ideals -/

section GenericRelationTree

private lemma isTree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) : H.IsTree := by
  refine ⟨?_, fun _ c hc ↦ hG.isAcyclic (c.map e.symm.toHom)
      (hc.map (f := e.symm.toHom) e.symm.injective)⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨v₀⟩ := hG.connected.nonempty
  refine ⟨e v₀, fun w ↦ ?_⟩
  obtain ⟨p⟩ := hG.connected v₀ (e.symm w)
  exact ⟨(p.map e.toHom).copy rfl (e.apply_symm_apply w)⟩

private lemma equivOfIsMinimalMonomialGenIndexing {V σ R : Type*} [CommSemiring R] [Nontrivial R]
    [Finite σ] {I : Ideal (MvPolynomial σ R)} {u : V → MvPolynomial σ R}
    (hu : IsMinimalMonomialGenIndexing I u) :
    ∃ e : V ≃ MinimalGenerators I,
      (∀ i : V, canonicalMinimalGen I (e i) = u i) ∧
      canonicalMinimalGen I = u ∘ e.symm := by
  classical
  have hcan := isMinimalMonomialGenIndexing_iff.mp
    (isMinimalMonomialGenIndexing_canonicalMinimalGen I)
  have hu' := isMinimalMonomialGenIndexing_iff.mp hu
  have hbij : ∀ i : V, ∃! a : MinimalGenerators I, canonicalMinimalGen I a = u i := fun i ↦ by
    obtain ⟨a, ha⟩ : u i ∈ Set.range (canonicalMinimalGen I) := by
      rw [hcan.2.2, ← hu'.2.2]; exact ⟨i, rfl⟩
    exact ⟨a, ha, fun b hb ↦ hcan.1 (hb.trans ha.symm)⟩
  let f : V → MinimalGenerators I := fun i ↦ (hbij i).choose
  have hf : ∀ i, canonicalMinimalGen I (f i) = u i := fun i ↦ (hbij i).choose_spec.1
  let e : V ≃ MinimalGenerators I := Equiv.ofBijective f
    ⟨fun i₁ i₂ h ↦ hu'.1 ((hf i₁).symm.trans ((congrArg _ h).trans (hf i₂))),
      fun a ↦ by
        obtain ⟨i, hi⟩ : canonicalMinimalGen I a ∈ Set.range u := by
          rw [hu'.2.2, ← hcan.2.2]; exact ⟨a, rfl⟩
        exact ⟨i, hcan.1 ((hf i).trans hi)⟩⟩
  have he : ∀ i : V, canonicalMinimalGen I (e i) = u i := hf
  refine ⟨e, he, funext fun a ↦ ?_⟩
  have h1 := he (e.symm a); rw [e.apply_symm_apply] at h1; exact h1

private lemma isMinimalMonomialGenIndexing_of_antichain {V σ R : Type*} [CommSemiring R]
    [Nontrivial R] {u : V → MvPolynomial σ R} (hinj : Function.Injective u)
    (hmon : ∀ i, IsMonicMonomial (u i))
    (hanti : ∀ i j : V, i ≠ j → ¬ monicExponent (u i) ≤ monicExponent (u j)) :
    IsMinimalMonomialGenIndexing (Ideal.span (Set.range u)) u := by
  have hspan : Ideal.span (Set.range u) =
      Ideal.span ((fun β : σ →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
        Set.range fun i : V ↦ monicExponent (u i)) := by
    rw [← Set.range_comp]; congr 1; ext p; simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (monomial_monicExponent (hmon i)).trans hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (monomial_monicExponent (hmon i)).symm.trans hi⟩⟩
  have hI : MvPolynomial.IsMonomialIdeal (Ideal.span (Set.range u)) :=
    hspan ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hmin : MvPolynomial.minimalMonomialExponents (Ideal.span (Set.range u)) =
      Set.range fun i : V ↦ monicExponent (u i) := by
    refine (hI.eq_minimalMonomialExponents_iff.mpr ⟨?_, hspan⟩).symm
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hle
    exact hanti i j (fun h ↦ hne (h ▸ rfl)) hle
  refine isMinimalMonomialGenIndexing_iff.mpr ⟨hinj, hmon, ?_⟩
  rw [hmin]; ext p; simp only [Set.mem_range, Set.mem_image]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨monicExponent (u i), ⟨i, rfl⟩,
      (monomial_monicExponent (hmon i)).trans hi⟩,
    fun ⟨_, ⟨i, rfl⟩, hp⟩ ↦ ⟨i, (monomial_monicExponent (hmon i)).symm.trans hp⟩⟩

private lemma isHilbertBurchTaylorRows_reindex {V W σ R : Type*} [CommRing R] [Fintype V]
    [Fintype W] (e : V ≃ W) (u : V → MvPolynomial σ R) {m : ℕ} (edges : Fin m → V × V) :
    IsHilbertBurchTaylorRows (u ∘ e.symm) (fun k ↦ (e (edges k).1, e (edges k).2)) ↔
      IsHilbertBurchTaylorRows u edges := by
  classical
  let S := MvPolynomial σ R
  let eFun : (V → S) ≃ₗ[S] (W → S) :=
    { toFun := fun f w ↦ f (e.symm w)
      invFun := fun g v ↦ g (e v)
      left_inv := fun f ↦ by funext v; simp
      right_inv := fun g ↦ by funext w; simp
      map_add' := fun _ _ ↦ by funext w; rfl
      map_smul' := fun _ _ ↦ by funext w; rfl }
  have hrel_map : ∀ k : Fin m,
      eFun (taylorRelation u (edges k).1 (edges k).2) =
        taylorRelation (u ∘ e.symm) (e (edges k).1) (e (edges k).2) := fun k ↦ by
    funext w
    change taylorRelation u (edges k).1 (edges k).2 (e.symm w) = _
    simp only [taylorRelation_def, edgeRelationRow_def, e.injective.eq_iff, Equiv.symm_apply_eq,
      taylorCoeff_def, Function.comp_apply, Equiv.symm_apply_apply]
  have hsyz_map : Submodule.map eFun.toLinearMap (syzygyModule u) =
      syzygyModule (u ∘ e.symm) := by
    ext g
    rw [Submodule.mem_map, mem_syzygyModule_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [mem_syzygyModule_iff] at hf
      change ∑ w : W, f (e.symm w) * u (e.symm w) = 0
      simpa [e.symm.sum_comp (fun v ↦ f v * u v)] using hf
    · intro hg
      refine ⟨eFun.symm g, ?_, eFun.apply_symm_apply g⟩
      rw [mem_syzygyModule_iff]
      change ∑ w : W, g w * u (e.symm w) = 0 at hg
      rw [← e.sum_comp (fun w ↦ g w * u (e.symm w))] at hg
      change ∑ i : V, g (e i) * u i = 0
      simpa only [Equiv.symm_apply_apply] using hg
  have hspan_iff :
      Submodule.span S
          (Set.range fun k : Fin m ↦ taylorRelation (u ∘ e.symm) (e (edges k).1) (e (edges k).2)) =
          syzygyModule (u ∘ e.symm) ↔
        Submodule.span S
          (Set.range fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) =
          syzygyModule u := by
    have himg : (Set.range fun k : Fin m ↦
          taylorRelation (u ∘ e.symm) (e (edges k).1) (e (edges k).2)) =
        eFun.toLinearMap ''
          (Set.range fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) := by
      ext y; simp only [Set.mem_range, Set.mem_image, LinearEquiv.coe_coe]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨taylorRelation u (edges k).1 (edges k).2, ⟨k, rfl⟩,
          (hrel_map k).trans hk⟩,
        fun ⟨_, ⟨k, rfl⟩, hy⟩ ↦ ⟨k, (hrel_map k).symm.trans hy⟩⟩
    rw [himg, ← Submodule.map_span, ← hsyz_map]
    exact (Submodule.map_injective_of_injective eFun.injective).eq_iff
  have hli_iff :
      LinearIndependent S
          (fun k : Fin m ↦ taylorRelation (u ∘ e.symm) (e (edges k).1) (e (edges k).2)) ↔
        LinearIndependent S
          (fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) := by
    have hcomp : (fun k : Fin m ↦
          taylorRelation (u ∘ e.symm) (e (edges k).1) (e (edges k).2)) =
        eFun.toLinearMap ∘ (fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) :=
      funext fun k ↦ (hrel_map k).symm
    rw [hcomp]
    exact eFun.toLinearMap.linearIndependent_iff_of_injOn eFun.injective.injOn
  rw [isHilbertBurchTaylorRows_iff, isHilbertBurchTaylorRows_iff, hli_iff, hspan_iff]
  simp only [e.injective.ne_iff]; rfl

private lemma mem_relationTreesOfIndexing_comp_equiv {V W σ R : Type*} [CommRing R] [Fintype V]
    [Fintype W] (e : V ≃ W) (u : V → MvPolynomial σ R) (Γ : SimpleGraph W) :
    Γ ∈ relationTreesOfIndexing (u ∘ e.symm) ↔ Γ.comap e ∈ relationTreesOfIndexing u := by
  rw [mem_relationTreesOfIndexing_iff, mem_relationTreesOfIndexing_iff]
  constructor
  · rintro ⟨m, edges, hHB, hΓ⟩
    let edges' : Fin m → V × V := fun k ↦ (e.symm (edges k).1, e.symm (edges k).2)
    have hedges_eq : (fun k ↦ (e (edges' k).1, e (edges' k).2)) = edges := by
      funext k; simp [edges']
    refine ⟨m, edges', (isHilbertBurchTaylorRows_reindex e u edges').mp (hedges_eq.symm ▸ hHB), ?_⟩
    ext a b
    simp only [SimpleGraph.comap_adj, hΓ, graphOfEdges_adj, e.injective.ne_iff, edges',
      Sym2.eq_iff, Equiv.symm_apply_eq]
  · rintro ⟨m, edges, hHB, hΓ⟩
    refine ⟨m, fun k ↦ (e (edges k).1, e (edges k).2),
      (isHilbertBurchTaylorRows_reindex e u edges).mpr hHB, ?_⟩
    ext x y
    have h := congrArg (fun G : SimpleGraph V ↦ G.Adj (e.symm x) (e.symm y)) hΓ
    simp only [SimpleGraph.comap_adj, Equiv.apply_symm_apply, graphOfEdges_adj,
      e.symm.injective.ne_iff] at h
    rw [h, graphOfEdges_adj]
    simp only [Sym2.eq_iff, Equiv.eq_symm_apply]

private lemma mem_relationTreesOfIndexing_of_tree_weights {V σ K : Type*} [Field K] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (hcard : 2 ≤ Fintype.card V)
    {u : V → MvPolynomial σ K} (hu_mon : ∀ j, IsMonicMonomial (u j))
    (w : V → V → MvPolynomial σ K)
    (hw_tc : ∀ a b : V, Γ.Adj a b → taylorCoeff u a b = w a b)
    (hw_gen : ∀ j : V, substitutedTreeGen hΓ w j = u j)
    (hrel_u : ∀ d : MvPolynomial σ K, (∀ j : V, d ∣ u j) → IsUnit d) :
    Γ ∈ relationTreesOfIndexing u := by
  classical
  let m : ℕ := Fintype.card V - 1
  obtain ⟨eV, edges, hE⟩ := exists_treeEdgeListing Γ hΓ (by omega : Fintype.card V = m + 1)
  have hG_eq : graphOfEdges edges = Γ := by
    rw [isTreeEdgeListing_iff] at hE
    ext a b; rw [graphOfEdges_adj]
    refine ⟨fun ⟨_, k, hk⟩ ↦ ?_, fun hab ↦ ⟨hab.ne, hE.2.2 hab⟩⟩
    rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 ▸ h2 ▸ hE.1 k
    · exact h1 ▸ h2 ▸ (hE.1 k).symm
  let A : Matrix (Fin m) (Fin (m + 1)) (MvPolynomial σ K) :=
    Matrix.of fun k l ↦ edgeRelationRow w (edges k) (eV l)
  have hA_eq : ∀ (k : Fin m) (l : Fin (m + 1)),
      A k l = taylorRelation (u ∘ eV) (eV.symm (edges k).1) (eV.symm (edges k).2) l := fun k l ↦ by
    have hadj := (isTreeEdgeListing_iff.mp hE).1 k
    change edgeRelationRow w (edges k) (eV l) = _
    rw [taylorRelation_def, edgeRelationRow_def, edgeRelationRow_def]
    simp only [eV.symm.injective.eq_iff, Equiv.eq_symm_apply]
    have h1 : taylorCoeff (u ∘ eV) (eV.symm (edges k).1) (eV.symm (edges k).2) =
        w (edges k).1 (edges k).2 := by
      rw [taylorCoeff_def, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, ← taylorCoeff_def, hw_tc _ _ hadj]
    have h2 : taylorCoeff (u ∘ eV) (eV.symm (edges k).2) (eV.symm (edges k).1) =
        w (edges k).2 (edges k).1 := by
      rw [taylorCoeff_def, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, ← taylorCoeff_def, hw_tc _ _ hadj.symm]
    rw [h1, h2]
  have hv_pm : ∀ l : Fin (m + 1), ∃ s : ℤˣ,
      (u ∘ eV) l = ((s : ℤ) : MvPolynomial σ K) * rowMatrixSignedMinor A l := fun l ↦ by
    obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ eV edges hE w l
    refine ⟨s, ?_⟩
    have hs_sq : ((s : ℤ) : MvPolynomial σ K) * ((s : ℤ) : MvPolynomial σ K) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have h1 := congrArg (((s : ℤ) : MvPolynomial σ K) * ·) hs
    simpa [A, hw_gen, ← mul_assoc, hs_sq] using h1.symm
  have hrows : ∀ r : Fin m, A r ∈ syzygyModule (u ∘ eV) := fun r ↦ by
    rw [show A r = taylorRelation (u ∘ eV) (eV.symm (edges r).1) (eV.symm (edges r).2)
      from funext (hA_eq r)]
    exact taylorRelation_mem_syzygyModule (fun l ↦ hu_mon (eV l)) _ _
  have hrel : ∀ d : MvPolynomial σ K,
      (∀ l : Fin (m + 1), d ∣ rowMatrixSignedMinor A l) → IsUnit d := fun d hd ↦
    hrel_u d fun j ↦ by
      obtain ⟨s, hs⟩ := hv_pm (eV.symm j)
      have hj : u j = ((s : ℤ) : MvPolynomial σ K) * rowMatrixSignedMinor A (eV.symm j) := by
        simpa using hs
      rw [hj]; exact dvd_mul_of_dvd_right (hd (eV.symm j)) _
  obtain ⟨hli, hspan⟩ := syzygyModule_eq_span_rows_of_isRelPrime A (u ∘ eV) hv_pm hrows hrel
  have hrow_fun : (fun r : Fin m ↦ A r) =
      fun r : Fin m ↦ taylorRelation (u ∘ eV) (eV.symm (edges r).1) (eV.symm (edges r).2) :=
    funext fun r ↦ funext (hA_eq r)
  rw [hrow_fun] at hli hspan
  have hHB' : IsHilbertBurchTaylorRows (u ∘ eV)
      (fun k ↦ (eV.symm (edges k).1, eV.symm (edges k).2)) :=
    isHilbertBurchTaylorRows_iff.mpr
      ⟨fun k ↦ eV.symm.injective.ne ((isTreeEdgeListing_iff.mp hE).1 k).ne, hli, hspan⟩
  exact mem_relationTreesOfIndexing_iff.mpr
    ⟨m, edges, (isHilbertBurchTaylorRows_reindex eV.symm u edges).mp hHB', hG_eq.symm⟩

private lemma isMinimalMonomialGenIndexing_genericTreeGen {V K : Type*} [Field K] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    IsMinimalMonomialGenIndexing (genericTreeIdeal K hΓ) (genericTreeGen (R := K) hΓ) := by
  classical
  rw [genericTreeIdeal_def]
  refine isMinimalMonomialGenIndexing_of_antichain (genericTreeGen_injective hΓ)
    (isMonicMonomial_genericTreeGen hΓ) fun i j hij hle ↦ ?_
  have h := hle (j, firstStep hΓ j i)
  rw [monicExponent_genericTreeGen_apply, monicExponent_genericTreeGen_apply] at h
  simp [hij.symm] at h

private lemma taylorCoeff_genericTreeGen_of_adj {V K : Type*} [Field K] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {i j : V} (hadj : Γ.Adj i j) :
    taylorCoeff (genericTreeGen (R := K) hΓ) i j = genericVar (R := K) i j := by
  have hlcm := ((adj_iff_monicLcm_genericTreeGen (R := K) hΓ i j).mp hadj).2
  have hmul := taylorCoeff_mul_eq_monicLcm (isMonicMonomial_genericTreeGen (R := K) hΓ) i j
  have hne : genericTreeGen (R := K) hΓ i ≠ 0 := by
    obtain ⟨α, hα⟩ := isMonicMonomial_iff.mp (isMonicMonomial_genericTreeGen (R := K) hΓ i)
    rw [hα]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  apply mul_right_cancel₀ hne
  rw [hmul, hlcm, mul_comm]

private lemma monicExponent_mul_local {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {a b : MvPolynomial σ R} (ha : IsMonicMonomial a) (hb : IsMonicMonomial b) :
    monicExponent (a * b) = monicExponent a + monicExponent b := by
  obtain ⟨α, rfl⟩ := isMonicMonomial_iff.mp ha
  obtain ⟨β, rfl⟩ := isMonicMonomial_iff.mp hb
  rw [MvPolynomial.monomial_mul_monomial, mul_one, monicExponent_monomial_one,
    monicExponent_monomial_one, monicExponent_monomial_one]

private lemma monicExponent_prod_local {ι σ R : Type*} [CommSemiring R] [Nontrivial R]
    (s : Finset ι) {f : ι → MvPolynomial σ R} (hf : ∀ i ∈ s, IsMonicMonomial (f i)) :
    monicExponent (∏ i ∈ s, f i) = ∑ i ∈ s, monicExponent (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      rw [show (1 : MvPolynomial σ R) = MvPolynomial.monomial 0 1 by simp,
        monicExponent_monomial_one]
  | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has,
        monicExponent_mul_local (hf a (Finset.mem_insert_self a s))
          (IsMonicMonomial.prod s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- For any finite tree `Γ` on `V` (`2 ≤ card V`), the generic tree generator family
`genericTreeGen hΓ` has `Γ` as its unique relation tree. -/
theorem relationTreesOfIndexing_genericTreeGen {K V : Type*} [Field K] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (hcard : 2 ≤ Fintype.card V) :
    relationTreesOfIndexing (genericTreeGen (R := K) hΓ) = {Γ} := by
  classical
  let u := genericTreeGen (R := K) hΓ
  have hCM := isCohenMacaulayMonomialCodimTwo_genericTreeIdeal (K := K) hΓ hcard
  have hu := isMinimalMonomialGenIndexing_genericTreeGen (K := K) hΓ
  ext Γ'
  rw [Set.mem_singleton_iff]
  constructor
  · intro hΓ'_mem
    obtain ⟨m', edges', hHB', rfl⟩ := mem_relationTreesOfIndexing_iff.mp hΓ'_mem
    have hΓ' := isTree_of_mem_relationTreesOfIndexing hCM hu hΓ'_mem
    have hu_eq := eq_substitutedTreeGen_of_isHilbertBurchTaylorRows hCM hu hHB' hΓ'
    have hdeg_tc : ∀ a b : V, (monicExponent (taylorCoeff u a b)).degree = Γ.dist a b := by
      intro a b
      have hexp := congrArg (fun p ↦ (monicExponent p).degree)
        (taylorCoeff_mul_eq_monicLcm (isMonicMonomial_genericTreeGen (R := K) hΓ) a b)
      rw [monicExponent_mul_local (taylorCoeff_isMonicMonomial u a b)
          (isMonicMonomial_genericTreeGen hΓ a),
        map_add, degree_monicExponent_genericTreeGen hΓ a,
        degree_monicExponent_monicLcm_genericTreeGen hΓ a b] at hexp
      omega
    have hle : graphOfEdges edges' ≤ Γ := by
      intro a b hab
      have hj := congrArg (fun p ↦ (monicExponent p).degree) (hu_eq b)
      rw [degree_monicExponent_genericTreeGen hΓ b, substitutedTreeGen_def,
        monicExponent_prod_local _ (fun i _ ↦ taylorCoeff_isMonicMonomial u i _), map_sum] at hj
      have hterm_ge : ∀ i ∈ Finset.univ.erase b,
          1 ≤ (monicExponent (taylorCoeff u i (firstStep hΓ' i b))).degree := fun i hi ↦ by
        rw [hdeg_tc]
        exact hΓ.connected.pos_dist_of_ne (ne_firstStep hΓ' (Finset.ne_of_mem_erase hi))
      have hsum_ones : ∑ _i ∈ Finset.univ.erase b, (1 : ℕ) = Fintype.card V - 1 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ b)]
      have heq_all : ∀ i ∈ Finset.univ.erase b,
          (monicExponent (taylorCoeff u i (firstStep hΓ' i b))).degree = 1 := by
        by_contra hall; push Not at hall
        obtain ⟨i₀, hi₀, hne1⟩ := hall
        have hlt := Finset.sum_lt_sum hterm_ge
          ⟨i₀, hi₀, lt_of_le_of_ne (hterm_ge i₀ hi₀) hne1.symm⟩
        omega
      have hdist1 : Γ.dist a b = 1 := by
        have h1 := heq_all a (Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩)
        rwa [firstStep_eq_of_adj hΓ' hab, hdeg_tc] at h1
      exact SimpleGraph.dist_eq_one_iff_adj.mp hdist1
    have hedge_eq : (graphOfEdges edges').edgeFinset = Γ.edgeFinset := by
      refine Finset.eq_of_subset_of_card_le
        (fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp he))) ?_
      have h1 := hΓ'.card_edgeFinset; have h2 := hΓ.card_edgeFinset; omega
    ext a b
    simpa [SimpleGraph.mem_edgeFinset] using congrArg (s(a, b) ∈ ·) hedge_eq
  · intro hEq
    rw [hEq]
    refine mem_relationTreesOfIndexing_of_tree_weights hΓ hcard
      (isMonicMonomial_genericTreeGen hΓ) (genericVar (V := V) (R := K))
      (fun _ _ hadj ↦ taylorCoeff_genericTreeGen_of_adj hΓ hadj)
      (fun j ↦ by rw [substitutedTreeGen_def, genericTreeGen_def]; simp [genericVar_apply])
      (fun d hd ↦ isUnit_of_le_span_singleton_of_height_two
        (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).2.2 ?_)
    rw [genericTreeIdeal_def, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_span_singleton.mpr (hd j)

/-- Canonical uniqueness of the relation tree of a generic tree ideal: under the canonical generator
bijection `e : V ≃ MinimalGenerators (genericTreeIdeal K hΓ)`, `relationTrees (genericTreeIdeal K
hΓ)` is the singleton `{Γ.map e.toEmbedding}`. -/
theorem relationTrees_genericTreeIdeal {K V : Type*} [Field K] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ e : V ≃ MinimalGenerators (genericTreeIdeal K hΓ),
      (∀ j : V, canonicalMinimalGen (genericTreeIdeal K hΓ) (e j) =
        genericTreeGen (R := K) hΓ j) ∧
      relationTrees (genericTreeIdeal K hΓ) = {Γ.map e.toEmbedding} := by
  obtain ⟨e, he, hcomp⟩ := equivOfIsMinimalMonomialGenIndexing
    (isMinimalMonomialGenIndexing_genericTreeGen (K := K) hΓ)
  refine ⟨e, he, ?_⟩
  ext Γ'
  rw [relationTrees_def, hcomp, mem_relationTreesOfIndexing_comp_equiv,
    relationTreesOfIndexing_genericTreeGen hΓ hcard, Set.mem_singleton_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    ext x y
    have hxy := congrArg (fun G : SimpleGraph V ↦ G.Adj (e.symm x) (e.symm y)) h
    simp only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] at hxy
    rw [hxy, SimpleGraph.map_adj]
    exact ⟨fun hadj ↦ ⟨e.symm x, e.symm y, hadj, e.apply_symm_apply x, e.apply_symm_apply y⟩,
      fun ⟨a, b, hadj, ha, hb⟩ ↦ by simpa [← ha, ← hb] using hadj⟩
  · rintro rfl
    ext a b
    rw [SimpleGraph.comap_adj, SimpleGraph.map_adj]
    exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ by rwa [← e.injective hx, ← e.injective hy],
      fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩

end GenericRelationTree

/-! ### 3. The Ideal of `(n - 1)`-Fold Variable Products Has All Trees as Relation Trees -/

section ProdExceptIdeal

/-- Monic monomial generator `u_i = ∏_{j ≠ i} X_j` in `MvPolynomial V R`. -/
noncomputable def prodExceptGen (V R : Type*) [CommSemiring R] [Fintype V] (i : V) :
    MvPolynomial V R := by
  classical
  exact ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j

/-- Explicit product formula for `prodExceptGen`. -/
theorem prodExceptGen_def (V R : Type*) [CommSemiring R] [Fintype V] [DecidableEq V] (i : V) :
    prodExceptGen V R i = ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j := by
  classical
  simp only [prodExceptGen]; congr 1; ext x; simp

/-- Every `prodExceptGen V R i` is a monic monomial. -/
theorem isMonicMonomial_prodExceptGen (V R : Type*) [CommSemiring R] [Fintype V] (i : V) :
    IsMonicMonomial (prodExceptGen V R i) := by
  classical
  rw [prodExceptGen_def]; exact IsMonicMonomial.prod _ fun j _ ↦ isMonicMonomial_X j

/-- Ideal `(u_i : i ∈ V)` in `MvPolynomial V R` generated by the products of all but one variable.
-/
noncomputable def prodExceptIdeal (V R : Type*) [CommSemiring R] [Fintype V] :
    Ideal (MvPolynomial V R) :=
  Ideal.span (Set.range (prodExceptGen V R))

/-- Definitional formula for `prodExceptIdeal`. -/
theorem prodExceptIdeal_def (V R : Type*) [CommSemiring R] [Fintype V] :
    prodExceptIdeal V R = Ideal.span (Set.range (prodExceptGen V R)) := by rfl

private lemma monicExponent_prodExceptGen_apply {V R : Type*} [CommSemiring R] [Nontrivial R]
    [Fintype V] [DecidableEq V] (i s : V) :
    monicExponent (prodExceptGen V R i) s = if s = i then 0 else 1 := by
  have hsum_apply : ∀ (t : Finset V) (f : V → V →₀ ℕ), (∑ j ∈ t, f j) s = ∑ j ∈ t, f j s :=
    fun t f ↦ by simp
  rw [prodExceptGen_def, monicExponent_prod_local _ (fun j _ ↦ isMonicMonomial_X j), hsum_apply]
  have hX : ∀ j : V, monicExponent (MvPolynomial.X j : MvPolynomial V R) = Finsupp.single j 1 :=
    fun j ↦ by rw [MvPolynomial.X, monicExponent_monomial_one]
  simp_rw [hX]
  by_cases hsi : s = i
  · subst hsi
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsi, Finset.sum_eq_single s]
    · simp
    · intro j _ hjs; exact Finsupp.single_eq_of_ne hjs.symm
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨hsi, Finset.mem_univ s⟩) h

/-- Over a nontrivial coefficient semiring, `prodExceptGen V R` is a minimal monomial generator
indexing of `prodExceptIdeal V R`. -/
theorem isMinimalMonomialGenIndexing_prodExceptGen {V R : Type*} [CommSemiring R] [Nontrivial R]
    [Fintype V] :
    IsMinimalMonomialGenIndexing (prodExceptIdeal V R) (prodExceptGen V R) := by
  classical
  rw [prodExceptIdeal_def]
  refine isMinimalMonomialGenIndexing_of_antichain (fun i j hij ↦ by
      by_contra hne
      have h0 := congrArg (fun p ↦ monicExponent p i) hij
      rw [monicExponent_prodExceptGen_apply, monicExponent_prodExceptGen_apply] at h0
      simp [hne] at h0)
    (isMonicMonomial_prodExceptGen V R) (fun i j hij hle ↦ by
      have h := hle j
      rw [monicExponent_prodExceptGen_apply, monicExponent_prodExceptGen_apply] at h
      simp [Ne.symm hij] at h)

/-- For distinct `i, j : V`, the Taylor coefficient `taylorCoeff (prodExceptGen V R) i j` equals
`MvPolynomial.X i`. -/
theorem taylorCoeff_prodExceptGen {V R : Type*} [CommSemiring R] [Nontrivial R] [Fintype V]
    {i j : V} (hij : i ≠ j) :
    taylorCoeff (prodExceptGen V R) i j = MvPolynomial.X i := by
  classical
  rw [taylorCoeff_def, MvPolynomial.X]
  refine congrArg (fun γ ↦ MvPolynomial.monomial γ (1 : R)) (Finsupp.ext fun s ↦ ?_)
  rw [Finsupp.tsub_apply, monicExponent_prodExceptGen_apply, monicExponent_prodExceptGen_apply,
    Finsupp.single_apply]
  by_cases hsi : s = i
  · subst hsi; simp [hij]
  · by_cases hsj : s = j
    · subst hsj; simp [hij, Ne.symm hij]
    · simp [hsi, hsj, Ne.symm hsi]

private def starGraph {V : Type*} (v₀ : V) : SimpleGraph V where
  Adj a b := (a = v₀ ∧ b ≠ v₀) ∨ (b = v₀ ∧ a ≠ v₀)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

private lemma isTree_starGraph {V : Type*} [Finite V] (v₀ : V) : (starGraph v₀).IsTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hconn : (starGraph v₀).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨v₀, fun w ↦ ?_⟩
    by_cases hw : w = v₀
    · rw [hw]
    · exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨rfl, hw⟩) .nil⟩
  have hedges : (starGraph v₀).edgeFinset =
      (Finset.univ.erase v₀).image (fun w : V ↦ s(v₀, w)) := by
    ext e; rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
    induction e using Sym2.ind with
    | _ a b =>
      change (starGraph v₀).Adj a b ↔ _
      simp only [starGraph, Finset.mem_erase, Finset.mem_univ, and_true, Sym2.eq_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨b, h2, Or.inl ⟨h1.symm, rfl⟩⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨a, h2, Or.inr ⟨h1.symm, rfl⟩⟩),
        fun ⟨w, hw, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2 ▸ hw⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2 ▸ hw⟩)⟩
  have hinj_img : Set.InjOn (fun w : V ↦ s(v₀, w)) (Finset.univ.erase v₀ : Set V) := by
    intro a ha b _ hab
    have hane : a ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_coe.mp ha)).1
    rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h
    · exact absurd h2 hane
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcard_e : Nat.card (starGraph v₀).edgeSet = (starGraph v₀).edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [hcard_e, hedges, Finset.card_image_of_injOn hinj_img,
    Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

private lemma substitutedTreeGen_constX {V R : Type*} [CommSemiring R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (j : V) :
    substitutedTreeGen hΓ (fun i _ ↦ (MvPolynomial.X i : MvPolynomial V R)) j =
      prodExceptGen V R j := by
  classical
  rw [substitutedTreeGen_def, prodExceptGen_def]

private lemma substitutedTreeIdeal_constX {V R : Type*} [CommSemiring R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    substitutedTreeIdeal hΓ (fun i _ ↦ (MvPolynomial.X i : MvPolynomial V R)) =
      prodExceptIdeal V R := by
  rw [substitutedTreeIdeal_def, prodExceptIdeal_def]
  congr 1; ext p; simp [substitutedTreeGen_constX hΓ]

private lemma monicGcd_X_ne {V K : Type*} [Field K] {i j : V} (hij : i ≠ j) :
    monicGcd (MvPolynomial.X i : MvPolynomial V K) (MvPolynomial.X j) = 1 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.X, monicGcd_monomial_one]
  have hinf : (Finsupp.single i (1 : ℕ)) ⊓ Finsupp.single j 1 = 0 := by
    ext s; simp only [Finsupp.inf_apply, Finsupp.zero_apply]
    by_cases hsi : i = s
    · subst hsi; simp [hij.symm]
    · simp [hsi]
  rw [hinf]; simp

/-- For `2 ≤ card V`, `prodExceptIdeal V K` is a Cohen–Macaulay monomial ideal of codimension `2`.
-/
theorem isCohenMacaulayMonomialCodimTwo_prodExceptIdeal {V K : Type*} [Field K] [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    IsCohenMacaulayMonomialCodimTwo (prodExceptIdeal V K) := by
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hΓ := isTree_starGraph v₀
  rw [← substitutedTreeIdeal_constX (R := K) hΓ]
  refine isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal_of_ne_one hΓ hcard
    (fun i _ _ ↦ isMonicMonomial_X i) (fun i _ _ h1 ↦ ?_) (fun i j hij ↦ monicGcd_X_ne hij)
  have hdeg := congrArg MvPolynomial.totalDegree h1; simp at hdeg

/-- For `2 ≤ card V`, `prodExceptIdeal V K` admits a linear graded projective resolution. -/
theorem hasLinearResolution_prodExceptIdeal {V K : Type*} [Field K] [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    HasLinearResolution (prodExceptIdeal V K) := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hΓ := isTree_starGraph v₀
  let m : ℕ := Fintype.card V - 1
  obtain ⟨verts, edges, hE⟩ :=
    exists_treeEdgeListing (starGraph v₀) hΓ (by omega : Fintype.card V = m + 1)
  let w : V → V → MvPolynomial V K := fun i _ ↦ MvPolynomial.X i
  let A : Matrix (Fin m) (Fin (m + 1)) (MvPolynomial V K) :=
    Matrix.of fun k l ↦ edgeRelationRow w (edges k) (verts l)
  have hv_pm : ∀ j : Fin (m + 1), ∃ s : ℤˣ,
      substitutedTreeGen hΓ w (verts j) =
        ((s : ℤ) : MvPolynomial V K) * rowMatrixSignedMinor A j := fun j ↦ by
    obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ verts edges hE w j
    refine ⟨s, ?_⟩
    have hs_sq : ((s : ℤ) : MvPolynomial V K) * ((s : ℤ) : MvPolynomial V K) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have h1 := congrArg (((s : ℤ) : MvPolynomial V K) * ·) hs
    simpa [A, ← mul_assoc, hs_sq] using h1.symm
  have hspan : Ideal.span (Set.range (rowMatrixSignedMinor A)) = prodExceptIdeal V K := by
    rw [← substitutedTreeIdeal_constX (R := K) hΓ, substitutedTreeIdeal_def]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ verts edges hE w j
      rw [hs]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨verts j, rfl⟩)
    · rintro _ ⟨v, rfl⟩
      obtain ⟨s, hs⟩ := hv_pm (verts.symm v); rw [Equiv.apply_symm_apply] at hs
      rw [hs]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨verts.symm v, rfl⟩)
  have hdeg : ∀ k l, A k l ∈ TauCeti.mvPolynomialGrade V K 1 := fun k l ↦ by
    change edgeRelationRow w (edges k) (verts l) ∈ TauCeti.mvPolynomialGrade V K 1
    rw [edgeRelationRow_def]; dsimp only [w]
    have hX1 : ∀ v : V, (MvPolynomial.X v : MvPolynomial V K) ∈ TauCeti.mvPolynomialGrade V K 1 :=
      fun v ↦ by
        rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, TauCeti.mvPolynomialGrade_natCast,
          MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_X K v
    split_ifs
    exacts [Submodule.zero_mem _, Submodule.neg_mem _ (hX1 _), hX1 _, Submodule.zero_mem _]
  have hrel : ∀ d : MvPolynomial V K,
      (∀ l : Fin (m + 1), d ∣ rowMatrixSignedMinor A l) → IsUnit d := fun d hd ↦
    isUnit_of_le_span_singleton_of_height_two
      (isCohenMacaulayMonomialCodimTwo_iff.mp
        (isCohenMacaulayMonomialCodimTwo_prodExceptIdeal (V := V) (K := K) hcard)).2.2
      (by rw [← hspan, Ideal.span_le]; rintro _ ⟨l, rfl⟩; exact Ideal.mem_span_singleton.mpr (hd l))
  rw [← hspan]
  exact hasLinearResolution_of_linear_hilbertBurch A hdeg hrel

/-- For `2 ≤ card V`, every tree on `V` is a relation tree of `prodExceptGen V K`, so
`relationTreesOfIndexing (prodExceptGen V K)` is the set of all trees on `V`. -/
theorem relationTreesOfIndexing_prodExceptGen {V K : Type*} [Field K] [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    relationTreesOfIndexing (prodExceptGen V K) = {Γ : SimpleGraph V | Γ.IsTree} := by
  have hCM := isCohenMacaulayMonomialCodimTwo_prodExceptIdeal (V := V) (K := K) hcard
  have hu := isMinimalMonomialGenIndexing_prodExceptGen (V := V) (R := K)
  ext Γ
  rw [Set.mem_ofPred_eq]
  refine ⟨isTree_of_mem_relationTreesOfIndexing hCM hu, fun hΓ ↦ ?_⟩
  refine mem_relationTreesOfIndexing_of_tree_weights hΓ hcard
    (isMonicMonomial_prodExceptGen V K) (fun i _ ↦ MvPolynomial.X i)
    (fun _ _ hadj ↦ taylorCoeff_prodExceptGen hadj.ne)
    (substitutedTreeGen_constX hΓ) (fun d hd ↦ ?_)
  exact isRelPrime_substitutedTreeGen hΓ hcard (u := fun i _ ↦ MvPolynomial.X i)
    (fun i _ _ ↦ isMonicMonomial_X i) (fun _ _ hij ↦ monicGcd_X_ne hij) d
    (fun j ↦ by rw [substitutedTreeGen_constX hΓ]; exact hd j)

/-- Canonical version: for `2 ≤ card V`, `relationTrees (prodExceptIdeal V K)` is the set of all
trees on `MinimalGenerators (prodExceptIdeal V K)`. -/
theorem relationTrees_prodExceptIdeal {V K : Type*} [Field K] [Fintype V]
    (hcard : 2 ≤ Fintype.card V) :
    relationTrees (prodExceptIdeal V K) =
      {Γ : SimpleGraph (MinimalGenerators (prodExceptIdeal V K)) | Γ.IsTree} := by
  obtain ⟨e, _, hcomp⟩ := equivOfIsMinimalMonomialGenIndexing
    (isMinimalMonomialGenIndexing_prodExceptGen (V := V) (R := K))
  ext Γ
  rw [relationTrees_def, hcomp, mem_relationTreesOfIndexing_comp_equiv,
    relationTreesOfIndexing_prodExceptGen hcard, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  let iso : Γ.comap e ≃g Γ := { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact ⟨isTree_of_iso iso, isTree_of_iso iso.symm⟩

end ProdExceptIdeal

/-! ### 4. Explicit 4-Generator, 6-Variable Witness with `𝒯(I) ⊂ 𝒯(G(I))` -/

section SectionTwoExample

/-- Explicit 4-generator family `(x₄x₅x₆, x₁x₅x₆, x₁x₂x₆, x₁x₂x₃x₅)` in `MvPolynomial (Fin 6) K`
(0-indexed as `X 3 * X 4 * X 5`, `X 0 * X 4 * X 5`, `X 0 * X 1 * X 5`,
`X 0 * X 1 * X 2 * X 4`). -/
noncomputable def secTwoExampleGen (K : Type*) [CommSemiring K] :
    Fin 4 → MvPolynomial (Fin 6) K
  | 0 => MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5
  | 1 => MvPolynomial.X 0 * MvPolynomial.X 4 * MvPolynomial.X 5
  | 2 => MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 5
  | 3 => MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4

@[simp] theorem secTwoExampleGen_zero (K : Type*) [CommSemiring K] :
    secTwoExampleGen K 0 = MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 := by rfl

@[simp] theorem secTwoExampleGen_one (K : Type*) [CommSemiring K] :
    secTwoExampleGen K 1 = MvPolynomial.X 0 * MvPolynomial.X 4 * MvPolynomial.X 5 := by rfl

@[simp] theorem secTwoExampleGen_two (K : Type*) [CommSemiring K] :
    secTwoExampleGen K 2 = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 5 := by rfl

@[simp] theorem secTwoExampleGen_three (K : Type*) [CommSemiring K] :
    secTwoExampleGen K 3 =
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4 := by rfl

/-- Explicit ideal `(x₄x₅x₆, x₁x₅x₆, x₁x₂x₆, x₁x₂x₃x₅)` in `MvPolynomial (Fin 6) K`. -/
noncomputable def secTwoExampleIdeal (K : Type*) [CommSemiring K] :
    Ideal (MvPolynomial (Fin 6) K) :=
  Ideal.span (Set.range (secTwoExampleGen K))

/-- Definitional formula for `secTwoExampleIdeal`. -/
theorem secTwoExampleIdeal_def (K : Type*) [CommSemiring K] :
    secTwoExampleIdeal K = Ideal.span (Set.range (secTwoExampleGen K)) := by rfl

/-- Path tree `Γ₁` on `Fin 4` with edges `{0, 1}, {1, 2}, {2, 3}`. -/
def secTwoGamma1 : SimpleGraph (Fin 4) := graphOfEdges ![((0 : Fin 4), 1), (1, 2), (2, 3)]

/-- Definitional formula for `secTwoGamma1`. -/
theorem secTwoGamma1_def :
    secTwoGamma1 = graphOfEdges ![((0 : Fin 4), 1), (1, 2), (2, 3)] := by rfl

@[simp] theorem secTwoGamma1_adj (a b : Fin 4) :
    secTwoGamma1.Adj a b ↔
      s(a, b) = s((0 : Fin 4), 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) := by
  rw [secTwoGamma1_def, graphOfEdges_adj]; fin_cases a <;> fin_cases b <;> decide

/-- Star-like tree `Γ₂` on `Fin 4` with edges `{0, 1}, {1, 2}, {1, 3}`. -/
def secTwoGamma2 : SimpleGraph (Fin 4) := graphOfEdges ![((0 : Fin 4), 1), (1, 2), (1, 3)]

/-- Definitional formula for `secTwoGamma2`. -/
theorem secTwoGamma2_def :
    secTwoGamma2 = graphOfEdges ![((0 : Fin 4), 1), (1, 2), (1, 3)] := by rfl

@[simp] theorem secTwoGamma2_adj (a b : Fin 4) :
    secTwoGamma2.Adj a b ↔
      s(a, b) = s((0 : Fin 4), 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(1, 3) := by
  rw [secTwoGamma2_def, graphOfEdges_adj]; fin_cases a <;> fin_cases b <;> decide

/-- Spanning tree `Γ₃` on `Fin 4` with edges `{0, 1}, {1, 3}, {2, 3}` (in the Taylor graph of
`secTwoExampleIdeal`, yet not a relation tree). -/
def secTwoGamma3 : SimpleGraph (Fin 4) := graphOfEdges ![((0 : Fin 4), 1), (1, 3), (2, 3)]

/-- Definitional formula for `secTwoGamma3`. -/
theorem secTwoGamma3_def :
    secTwoGamma3 = graphOfEdges ![((0 : Fin 4), 1), (1, 3), (2, 3)] := by rfl

@[simp] theorem secTwoGamma3_adj (a b : Fin 4) :
    secTwoGamma3.Adj a b ↔
      s(a, b) = s((0 : Fin 4), 1) ∨ s(a, b) = s(1, 3) ∨ s(a, b) = s(2, 3) := by
  rw [secTwoGamma3_def, graphOfEdges_adj]; fin_cases a <;> fin_cases b <;> decide

/-- The `3 × 4` Taylor-relation matrix attached to the spanning tree `secTwoGamma3`. -/
noncomputable def secTwoGamma3Matrix (K : Type*) [CommRing K] :
    Matrix (Fin 3) (Fin 4) (MvPolynomial (Fin 6) K) :=
  Matrix.of fun k l ↦
    taylorRelation (secTwoExampleGen K)
      ((![((0 : Fin 4), 1), (1, 3), (2, 3)] : Fin 3 → Fin 4 × Fin 4) k).1
      ((![((0 : Fin 4), 1), (1, 3), (2, 3)] : Fin 3 → Fin 4 × Fin 4) k).2 l

/-- Definitional formula for `secTwoGamma3Matrix`. -/
theorem secTwoGamma3Matrix_def (K : Type*) [CommRing K] :
    secTwoGamma3Matrix K =
      Matrix.of fun k l ↦
        taylorRelation (secTwoExampleGen K)
          ((![((0 : Fin 4), 1), (1, 3), (2, 3)] : Fin 3 → Fin 4 × Fin 4) k).1
          ((![((0 : Fin 4), 1), (1, 3), (2, 3)] : Fin 3 → Fin 4 × Fin 4) k).2 l := by rfl

private def secTwoExpFun : Fin 4 → Fin 6 → ℕ
  | 0, s => if s = 3 ∨ s = 4 ∨ s = 5 then 1 else 0
  | 1, s => if s = 0 ∨ s = 4 ∨ s = 5 then 1 else 0
  | 2, s => if s = 0 ∨ s = 1 ∨ s = 5 then 1 else 0
  | 3, s => if s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 4 then 1 else 0

private noncomputable def secTwoExp (i : Fin 4) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (secTwoExpFun i)

private lemma secTwoExampleGen_eq_monomial (K : Type*) [CommSemiring K] (i : Fin 4) :
    secTwoExampleGen K i = MvPolynomial.monomial (secTwoExp i) (1 : K) := by
  fin_cases i <;>
  · simp only [secTwoExampleGen, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun γ ↦ MvPolynomial.monomial γ (1 : K)) ?_
    ext s; fin_cases s <;> simp [secTwoExp, secTwoExpFun]

private lemma isMonicMonomial_secTwoExampleGen (K : Type*) [CommSemiring K] (i : Fin 4) :
    IsMonicMonomial (secTwoExampleGen K i) :=
  isMonicMonomial_iff.mpr ⟨secTwoExp i, secTwoExampleGen_eq_monomial K i⟩

private lemma monicExponent_secTwoExampleGen (K : Type*) [CommSemiring K] [Nontrivial K]
    (i : Fin 4) : monicExponent (secTwoExampleGen K i) = secTwoExp i := by
  rw [secTwoExampleGen_eq_monomial, monicExponent_monomial_one]

/-- Over a nontrivial coefficient semiring, `secTwoExampleGen K` is a minimal monomial generator
indexing of `secTwoExampleIdeal K`. -/
theorem isMinimalMonomialGenIndexing_secTwoExampleGen (K : Type*) [CommSemiring K] [Nontrivial K] :
    IsMinimalMonomialGenIndexing (secTwoExampleIdeal K) (secTwoExampleGen K) := by
  rw [secTwoExampleIdeal_def]
  refine isMinimalMonomialGenIndexing_of_antichain (fun i j hij ↦ ?_)
    (isMonicMonomial_secTwoExampleGen K) (fun i j hij hle ↦ ?_)
  · have hpt : ∀ s : Fin 6, secTwoExpFun i s = secTwoExpFun j s := fun s ↦ by
      have h := congrArg (fun p ↦ monicExponent p s) hij
      rwa [monicExponent_secTwoExampleGen, monicExponent_secTwoExampleGen] at h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals exfalso; first
      | exact absurd (hpt 0) (by decide) | exact absurd (hpt 1) (by decide)
      | exact absurd (hpt 2) (by decide)
  · rw [monicExponent_secTwoExampleGen, monicExponent_secTwoExampleGen] at hle
    have hle' : ∀ s : Fin 6, secTwoExpFun i s ≤ secTwoExpFun j s := fun s ↦ hle s
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hij rfl
      | exact absurd (hle' 0) (by decide) | exact absurd (hle' 1) (by decide)
      | exact absurd (hle' 2) (by decide) | exact absurd (hle' 3) (by decide)
      | exact absurd (hle' 4) (by decide) | exact absurd (hle' 5) (by decide)

private lemma secTwo_taylorCoeff_eval (K : Type*) [CommRing K] [Nontrivial K] :
    taylorCoeff (secTwoExampleGen K) 0 1 = MvPolynomial.X 0 ∧
    taylorCoeff (secTwoExampleGen K) 1 0 = MvPolynomial.X 3 ∧
    taylorCoeff (secTwoExampleGen K) 1 2 = MvPolynomial.X 1 ∧
    taylorCoeff (secTwoExampleGen K) 2 1 = MvPolynomial.X 4 ∧
    taylorCoeff (secTwoExampleGen K) 2 3 = MvPolynomial.X 2 * MvPolynomial.X 4 ∧
    taylorCoeff (secTwoExampleGen K) 3 2 = MvPolynomial.X 5 ∧
    taylorCoeff (secTwoExampleGen K) 1 3 = MvPolynomial.X 1 * MvPolynomial.X 2 ∧
    taylorCoeff (secTwoExampleGen K) 3 1 = MvPolynomial.X 5 ∧
    taylorCoeff (secTwoExampleGen K) 0 2 = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
    taylorCoeff (secTwoExampleGen K) 2 0 = MvPolynomial.X 3 * MvPolynomial.X 4 ∧
    taylorCoeff (secTwoExampleGen K) 0 3 =
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ∧
    taylorCoeff (secTwoExampleGen K) 3 0 = MvPolynomial.X 3 * MvPolynomial.X 5 := by
  have hsub : ∀ (a b : Fin 4) (γ : Fin 6 →₀ ℕ),
      (∀ s : Fin 6, secTwoExpFun b s - secTwoExpFun a s = γ s) →
      taylorCoeff (secTwoExampleGen K) a b = MvPolynomial.monomial γ 1 := fun a b γ hγ ↦ by
    rw [taylorCoeff_def, monicExponent_secTwoExampleGen, monicExponent_secTwoExampleGen]
    exact congrArg (fun δ ↦ MvPolynomial.monomial δ (1 : K)) (Finsupp.ext fun s ↦ hγ s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    exact hsub _ _ _ fun s ↦ by fin_cases s <;> simp [secTwoExpFun]

private noncomputable def secTwoMatrix1 (K : Type*) [CommRing K] :
    Matrix (Fin 3) (Fin 4) (MvPolynomial (Fin 6) K) :=
  Matrix.of fun k l ↦
    taylorRelation (secTwoExampleGen K)
      ((![((0 : Fin 4), 1), (1, 2), (2, 3)] : Fin 3 → Fin 4 × Fin 4) k).1
      ((![((0 : Fin 4), 1), (1, 2), (2, 3)] : Fin 3 → Fin 4 × Fin 4) k).2 l

private lemma secTwoMatrix1_minors (K : Type*) [Field K] :
    rowMatrixSignedMinor (secTwoMatrix1 K) 0 = secTwoExampleGen K 0 ∧
    rowMatrixSignedMinor (secTwoMatrix1 K) 1 = secTwoExampleGen K 1 ∧
    rowMatrixSignedMinor (secTwoMatrix1 K) 2 = secTwoExampleGen K 2 ∧
    rowMatrixSignedMinor (secTwoMatrix1 K) 3 = secTwoExampleGen K 3 := by
  have htc := secTwo_taylorCoeff_eval K
  have hpow3 : (-1 : MvPolynomial (Fin 6) K) ^ 3 = -1 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [rowMatrixSignedMinor_def, Matrix.signedMaximalMinor_def, Matrix.det_fin_three]
    simp [secTwoMatrix1, Matrix.eraseRow_apply, taylorRelation_def, edgeRelationRow_def, htc,
      Fin.succAbove, mul_assoc, hpow3]

private lemma secTwoExampleGen_isRelPrime (K : Type*) [Field K] :
    ∀ d : MvPolynomial (Fin 6) K, (∀ k : Fin 4, d ∣ secTwoExampleGen K k) → IsUnit d := by
  intro d hd; by_contra hnu
  have hu0_ne : secTwoExampleGen K 0 ≠ 0 := by
    rw [secTwoExampleGen_eq_monomial]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu
    (fun h0 ↦ hu0_ne (zero_dvd_iff.mp (h0 ▸ hd 0)))
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hnot_dvd : ∀ (s : Fin 6) (k : Fin 4), secTwoExpFun k s = 0 →
      ¬ (MvPolynomial.X s : MvPolynomial (Fin 6) K) ∣ secTwoExampleGen K k := by
    intro s k hk ⟨g, hg⟩
    let φ : MvPolynomial (Fin 6) K →+* K :=
      MvPolynomial.eval (fun t : Fin 6 ↦ if t = s then (0 : K) else 1)
    have hval := congrArg φ hg
    have hlhs : φ (secTwoExampleGen K k) = 1 := by
      rw [secTwoExampleGen_eq_monomial]
      change MvPolynomial.eval (fun t : Fin 6 ↦ if t = s then (0 : K) else 1)
        (MvPolynomial.monomial (secTwoExp k) 1) = 1
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
      exact Finset.prod_eq_one fun t ht ↦ by
        simp [show t ≠ s from fun h ↦ (Finsupp.mem_support_iff.mp ht) (h ▸ hk)]
    rw [hlhs, show φ (MvPolynomial.X s * g) = 0 by simp [φ]] at hval; exact one_ne_zero hval
  have hXdvd : ∀ s : Fin 6, q ∣ (MvPolynomial.X s : MvPolynomial (Fin 6) K) →
      (MvPolynomial.X s : MvPolynomial (Fin 6) K) ∣ q := fun s h ↦
    (((MvPolynomial.prime_X (R := K) (i := s)).irreducible.dvd_iff.mp h).resolve_left
      hq_irr.not_isUnit).dvd
  rcases hq_prime.dvd_or_dvd (hq_dvd.trans (hd 0)) with h34 | h5
  · rcases hq_prime.dvd_or_dvd h34 with h3 | h4
    · exact hnot_dvd 3 1 rfl ((hXdvd 3 h3).trans (hq_dvd.trans (hd 1)))
    · exact hnot_dvd 4 2 rfl ((hXdvd 4 h4).trans (hq_dvd.trans (hd 2)))
  · exact hnot_dvd 5 3 rfl ((hXdvd 5 h5).trans (hq_dvd.trans (hd 3)))

/-- `secTwoExampleIdeal K` is a Cohen–Macaulay monomial ideal of codimension `2`. -/
theorem isCohenMacaulayMonomialCodimTwo_secTwoExampleIdeal (K : Type*) [Field K] :
    IsCohenMacaulayMonomialCodimTwo (secTwoExampleIdeal K) := by
  have hm := secTwoMatrix1_minors K
  have hfn : rowMatrixSignedMinor (secTwoMatrix1 K) = secTwoExampleGen K :=
    funext fun k ↦ by fin_cases k; exacts [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  have hspan : Ideal.span (Set.range (rowMatrixSignedMinor (secTwoMatrix1 K))) =
      secTwoExampleIdeal K := by rw [hfn, secTwoExampleIdeal_def]
  have hmon : MvPolynomial.IsMonomialIdeal (secTwoExampleIdeal K) := by
    have hsp : secTwoExampleIdeal K =
        Ideal.span ((fun β : Fin 6 →₀ ℕ ↦ MvPolynomial.monomial β (1 : K)) ''
          Set.range secTwoExp) := by
      rw [secTwoExampleIdeal_def, ← Set.range_comp]
      congr 1; ext p; simp [Function.comp_apply, secTwoExampleGen_eq_monomial]
    exact hsp ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hne : secTwoExampleIdeal K ≠ ⊤ := fun htop ↦ by
    have hle : secTwoExampleIdeal K ≤
        RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 6) K →+* K) := by
      rw [secTwoExampleIdeal_def, Ideal.span_le]; rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]; fin_cases k <;> simp [secTwoExampleGen]
    have h0 := hle (show (1 : MvPolynomial (Fin 6) K) ∈ secTwoExampleIdeal K from
      htop.symm ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h0; exact one_ne_zero h0
  rw [← hspan]
  exact isCohenMacaulayMonomialCodimTwo_of_isRelPrime_rowMatrixSignedMinor (secTwoMatrix1 K)
    (hspan.symm ▸ hmon) (hspan.symm ▸ hne) (fun d hd ↦ secTwoExampleGen_isRelPrime K d (hfn ▸ hd))

private lemma secTwo_taylorRelation_identities (K : Type*) [Field K] :
    taylorRelation (secTwoExampleGen K) 1 3 =
      (MvPolynomial.X 2 : MvPolynomial (Fin 6) K) • taylorRelation (secTwoExampleGen K) 1 2 +
        taylorRelation (secTwoExampleGen K) 2 3 ∧
    taylorRelation (secTwoExampleGen K) 0 2 =
      (MvPolynomial.X 1 : MvPolynomial (Fin 6) K) • taylorRelation (secTwoExampleGen K) 0 1 +
        (MvPolynomial.X 3 : MvPolynomial (Fin 6) K) • taylorRelation (secTwoExampleGen K) 1 2 ∧
    taylorRelation (secTwoExampleGen K) 0 3 =
      ((MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 6) K)) •
          taylorRelation (secTwoExampleGen K) 0 1 +
        (MvPolynomial.X 3 : MvPolynomial (Fin 6) K) • taylorRelation (secTwoExampleGen K) 1 3 := by
  have htc := secTwo_taylorCoeff_eval K
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext l; fin_cases l <;> simp [taylorRelation_def, edgeRelationRow_def, htc] <;> ring

private lemma secTwoGamma1_isHB (K : Type*) [Field K] :
    IsHilbertBurchTaylorRows (secTwoExampleGen K) ![((0 : Fin 4), 1), (1, 2), (2, 3)] := by
  have hm := secTwoMatrix1_minors K
  obtain ⟨hli, hspan⟩ := syzygyModule_eq_span_rows_of_isRelPrime (secTwoMatrix1 K)
    (secTwoExampleGen K) (fun l ↦ ⟨1, by fin_cases l <;> simp [hm]⟩)
    (fun _ ↦ taylorRelation_mem_syzygyModule (isMonicMonomial_secTwoExampleGen K) _ _)
    (fun d hd ↦ secTwoExampleGen_isRelPrime K d fun l ↦ by
      fin_cases l; exacts [hm.1 ▸ hd 0, hm.2.1 ▸ hd 1, hm.2.2.1 ▸ hd 2, hm.2.2.2 ▸ hd 3])
  exact isHilbertBurchTaylorRows_iff.mpr ⟨fun k ↦ by fin_cases k <;> decide, hli, hspan⟩

private lemma eq_of_edgeFinset_subset_card_three {G H : SimpleGraph (Fin 4)}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.edgeFinset.card = 3) (hH : H.edgeFinset.card = 3)
    (hsub : G.edgeFinset ⊆ H.edgeFinset) : G = H := by
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  ext a b; simpa [SimpleGraph.mem_edgeFinset] using congrArg (s(a, b) ∈ ·) heq

/-- The set of relation trees of `secTwoExampleGen K` is `{secTwoGamma1, secTwoGamma2}`. -/
theorem relationTreesOfIndexing_secTwoExampleGen (K : Type*) [Field K] :
    relationTreesOfIndexing (secTwoExampleGen K) = {secTwoGamma1, secTwoGamma2} := by
  classical
  let u := secTwoExampleGen K
  have hCM := isCohenMacaulayMonomialCodimTwo_secTwoExampleIdeal K
  have hu := isMinimalMonomialGenIndexing_secTwoExampleGen K
  have hmon := isMonicMonomial_secTwoExampleGen K
  have hHB1 := secTwoGamma1_isHB K
  have hli1 := ((isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot hCM hu).mp hHB1).2.2
  have hid := secTwo_taylorRelation_identities K
  let mkR : ∀ a b : Fin 4, syzygyModule u := fun a b ↦
    ⟨taylorRelation u a b, taylorRelation_mem_syzygyModule hmon a b⟩
  have hq13 : taylorRelationQuot u 1 3 = taylorRelationQuot u 2 3 := by
    rw [taylorRelationQuot_eq_mk hmon, taylorRelationQuot_eq_mk hmon]
    have hsub : mkR 1 3 = (MvPolynomial.X 2 : MvPolynomial (Fin 6) K) • mkR 1 2 + mkR 2 3 :=
      Subtype.ext hid.1
    rw [show (⟨taylorRelation u 1 3, _⟩ : syzygyModule u) = mkR 1 3 from rfl, hsub, map_add,
      syzygyQuotMk_smul, MvPolynomial.constantCoeff_X, zero_smul, zero_add]
  have hq02 : taylorRelationQuot u 0 2 = 0 := by
    rw [taylorRelationQuot_eq_mk hmon]
    have hsub : mkR 0 2 = (MvPolynomial.X 1 : MvPolynomial (Fin 6) K) • mkR 0 1 +
        (MvPolynomial.X 3 : MvPolynomial (Fin 6) K) • mkR 1 2 := Subtype.ext hid.2.1
    rw [show (⟨taylorRelation u 0 2, _⟩ : syzygyModule u) = mkR 0 2 from rfl, hsub, map_add,
      syzygyQuotMk_smul, syzygyQuotMk_smul, MvPolynomial.constantCoeff_X,
      MvPolynomial.constantCoeff_X, zero_smul, zero_smul, add_zero]
  have hq03 : taylorRelationQuot u 0 3 = 0 := by
    rw [taylorRelationQuot_eq_mk hmon]
    have hsub : mkR 0 3 = (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 6) K) • mkR 0 1 +
        (MvPolynomial.X 3 : MvPolynomial (Fin 6) K) • mkR 1 3 := Subtype.ext hid.2.2
    rw [show (⟨taylorRelation u 0 3, _⟩ : syzygyModule u) = mkR 0 3 from rfl, hsub, map_add,
      syzygyQuotMk_smul, syzygyQuotMk_smul, map_mul, MvPolynomial.constantCoeff_X,
      MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X, zero_mul, zero_smul, zero_smul,
      add_zero]
  have hHB2 : IsHilbertBurchTaylorRows u ![((0 : Fin 4), 1), (1, 2), (1, 3)] := by
    rw [isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot hCM hu]
    refine ⟨fun k ↦ by fin_cases k <;> decide, by simp, ?_⟩
    have hfun : (fun k : Fin 3 ↦ taylorRelationQuot u
          ((![((0 : Fin 4), 1), (1, 2), (1, 3)] : Fin 3 → Fin 4 × Fin 4) k).1
          ((![((0 : Fin 4), 1), (1, 2), (1, 3)] : Fin 3 → Fin 4 × Fin 4) k).2) =
        (fun k : Fin 3 ↦ taylorRelationQuot u
          ((![((0 : Fin 4), 1), (1, 2), (2, 3)] : Fin 3 → Fin 4 × Fin 4) k).1
          ((![((0 : Fin 4), 1), (1, 2), (2, 3)] : Fin 3 → Fin 4 × Fin 4) k).2) := by
      funext k; fin_cases k; exacts [rfl, rfl, hq13]
    rwa [hfun]
  ext Γ; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hΓ_mem
    obtain ⟨m, edges, hHB, rfl⟩ := mem_relationTreesOfIndexing_iff.mp hΓ_mem
    have hcrit := (isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot hCM hu).mp hHB
    have hm : m = 3 := by have := hcrit.2.1; simp at this; omega
    subst hm; have hli := hcrit.2.2
    have hno0 : ∀ (j : Fin 4), taylorRelationQuot u 0 j = 0 →
        ∀ k : Fin 3, s((edges k).1, (edges k).2) ≠ s((0 : Fin 4), j) := fun j hj k hk ↦ by
      rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hli.ne_zero k (by rw [h1, h2, hj])
      · exact hli.ne_zero k (by rw [h1, h2, taylorRelationQuot_symm hmon, hj, neg_zero])
    have hnot_both : ¬ ((graphOfEdges edges).Adj 1 3 ∧ (graphOfEdges edges).Adj 2 3) := by
      rintro ⟨h13, h23⟩
      obtain ⟨_, k₁, hk₁⟩ := (graphOfEdges_adj edges 1 3).mp h13
      obtain ⟨_, k₂, hk₂⟩ := (graphOfEdges_adj edges 2 3).mp h23
      have hk_ne : k₁ ≠ k₂ := fun h ↦ absurd (hk₁.symm.trans (h ▸ hk₂)) (by decide)
      have hscale : ∀ {a b : Fin 4} {k : Fin 3}, s((edges k).1, (edges k).2) = s(a, b) →
          taylorRelationQuot u a b = taylorRelationQuot u 2 3 →
          ∃ s : K, s ≠ 0 ∧
            taylorRelationQuot u (edges k).1 (edges k).2 = s • taylorRelationQuot u 2 3 := by
        intro a b k hk heq
        rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨1, one_ne_zero, by rw [h1, h2, heq, one_smul]⟩
        · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by
            rw [h1, h2, taylorRelationQuot_symm hmon, heq, neg_smul, one_smul]⟩
      obtain ⟨s₁, hs₁, hv1⟩ := hscale hk₁ hq13
      obtain ⟨s₂, hs₂, hv2⟩ := hscale hk₂ rfl
      let c : Fin 3 → K := fun k ↦ if k = k₁ then s₂ else if k = k₂ then -s₁ else 0
      have hsum : ∑ k : Fin 3, c k • taylorRelationQuot u (edges k).1 (edges k).2 = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ {k₁, k₂})]
        · rw [Finset.sum_pair hk_ne]
          simp only [c, ↓reduceIte, Ne.symm hk_ne, hv1, hv2, smul_smul, neg_mul, mul_comm s₁ s₂,
            neg_smul, add_neg_cancel]
        · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [c, hk.1, hk.2]
      have hc0 := Fintype.linearIndependent_iff.mp hli c hsum k₁
      simp only [c, ↓reduceIte] at hc0; exact hs₂ hc0
    have hcard_e : (graphOfEdges edges).edgeFinset.card = 3 := by
      have := (isTree_of_mem_relationTreesOfIndexing hCM hu hΓ_mem).card_edgeFinset
      simp at this; omega
    have hsub4 : (graphOfEdges edges).edgeFinset ⊆
        ({s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(1, 3)} : Finset (Sym2 (Fin 4))) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hne, k, hk⟩ := (graphOfEdges_adj edges a b).mp (SimpleGraph.mem_edgeFinset.mp he)
        have h02 : s(a, b) ≠ s((0 : Fin 4), 2) := fun h ↦ hno0 2 hq02 k (hk.trans h)
        have h03 : s(a, b) ≠ s((0 : Fin 4), 3) := fun h ↦ hno0 3 hq03 k (hk.trans h)
        fin_cases a <;> fin_cases b
        all_goals first
          | exact absurd rfl hne | exact absurd (by decide) h02
          | exact absurd (by decide) h03 | decide
    by_cases h13 : (graphOfEdges edges).Adj 1 3
    · right
      refine eq_of_edgeFinset_subset_card_three hcard_e ?_ fun e he ↦ ?_
      · have h2 : secTwoGamma2.edgeFinset = {s((0 : Fin 4), 1), s(1, 2), s(1, 3)} := by
          ext e; induction e using Sym2.ind with | _ a b => simp [SimpleGraph.mem_edgeFinset]
        rw [h2]; decide
      · have he4 := hsub4 he; simp only [Finset.mem_insert, Finset.mem_singleton] at he4
        rw [SimpleGraph.mem_edgeFinset]
        rcases he4 with rfl | rfl | rfl | rfl
        exacts [(secTwoGamma2_adj 0 1).mpr (Or.inl rfl),
          (secTwoGamma2_adj 1 2).mpr (Or.inr (Or.inl rfl)),
          absurd (SimpleGraph.mem_edgeFinset.mp he) fun h ↦ hnot_both ⟨h13, h⟩,
          (secTwoGamma2_adj 1 3).mpr (Or.inr (Or.inr rfl))]
    · left
      refine eq_of_edgeFinset_subset_card_three hcard_e ?_ fun e he ↦ ?_
      · have h1 : secTwoGamma1.edgeFinset = {s((0 : Fin 4), 1), s(1, 2), s(2, 3)} := by
          ext e; induction e using Sym2.ind with | _ a b => simp [SimpleGraph.mem_edgeFinset]
        rw [h1]; decide
      · have he4 := hsub4 he; simp only [Finset.mem_insert, Finset.mem_singleton] at he4
        rw [SimpleGraph.mem_edgeFinset]
        rcases he4 with rfl | rfl | rfl | rfl
        exacts [(secTwoGamma1_adj 0 1).mpr (Or.inl rfl),
          (secTwoGamma1_adj 1 2).mpr (Or.inr (Or.inl rfl)),
          (secTwoGamma1_adj 2 3).mpr (Or.inr (Or.inr rfl)),
          absurd (SimpleGraph.mem_edgeFinset.mp he) h13]
  · rintro (rfl | rfl)
    · exact mem_relationTreesOfIndexing_iff.mpr ⟨3, ![((0 : Fin 4), 1), (1, 2), (2, 3)], hHB1, rfl⟩
    · exact mem_relationTreesOfIndexing_iff.mpr ⟨3, ![((0 : Fin 4), 1), (1, 2), (1, 3)], hHB2, rfl⟩

/-- `secTwoGamma3` is a spanning tree of `taylorGraphOfIndexing (secTwoExampleGen K)`. -/
theorem secTwoGamma3_mem_spanningTreeGraphs_taylorGraph (K : Type*) [Field K] :
    secTwoGamma3 ∈ spanningTreeGraphs (taylorGraphOfIndexing (secTwoExampleGen K)) := by
  classical
  rw [mem_spanningTreeGraphs_iff]
  constructor
  · intro a b hab
    rw [taylorGraphOfIndexing_adj, relationTreesOfIndexing_secTwoExampleGen K]
    rcases (secTwoGamma3_adj a b).mp hab with h | h | h
    exacts [⟨secTwoGamma1, Or.inl rfl, (secTwoGamma1_adj a b).mpr (Or.inl h)⟩,
      ⟨secTwoGamma2, Or.inr rfl, (secTwoGamma2_adj a b).mpr (Or.inr (Or.inr h))⟩,
      ⟨secTwoGamma1, Or.inl rfl, (secTwoGamma1_adj a b).mpr (Or.inr (Or.inr h))⟩]
  · have hconn : secTwoGamma3.Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      have h01 : secTwoGamma3.Adj 0 1 := (secTwoGamma3_adj 0 1).mpr (Or.inl rfl)
      have h13 : secTwoGamma3.Adj 1 3 := (secTwoGamma3_adj 1 3).mpr (Or.inr (Or.inl rfl))
      have h23 : secTwoGamma3.Adj 2 3 := (secTwoGamma3_adj 2 3).mpr (Or.inr (Or.inr rfl))
      refine ⟨3, fun v ↦ ?_⟩
      fin_cases v
      exacts [⟨SimpleGraph.Walk.cons h13.symm (SimpleGraph.Walk.cons h01.symm .nil)⟩,
        ⟨SimpleGraph.Walk.cons h13.symm .nil⟩, ⟨SimpleGraph.Walk.cons h23.symm .nil⟩,
        SimpleGraph.Reachable.refl 3]
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hedges : secTwoGamma3.edgeFinset = {s((0 : Fin 4), 1), s(1, 3), s(2, 3)} := by
      ext e; induction e using Sym2.ind with | _ a b => simp [SimpleGraph.mem_edgeFinset]
    have hcard_e : Nat.card secTwoGamma3.edgeSet = secTwoGamma3.edgeFinset.card := by
      rw [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
    rw [hcard_e, hedges, Nat.card_eq_fintype_card, Fintype.card_fin]; decide

/-- `secTwoGamma3` is not a relation tree of `secTwoExampleGen K`. -/
theorem secTwoGamma3_notMem_relationTreesOfIndexing (K : Type*) [Field K] :
    secTwoGamma3 ∉ relationTreesOfIndexing (secTwoExampleGen K) := by
  rw [relationTreesOfIndexing_secTwoExampleGen K]
  rintro (h1 | h2)
  · have := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 1 2) h1; simp at this
  · have := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 1 2) h2; simp at this

/-- The ideal of maximal minors of the `3 × 4` Taylor-relation matrix attached to `secTwoGamma3`
equals `Ideal.span {MvPolynomial.X 2} * secTwoExampleIdeal K`. -/
theorem secTwoGamma3_minors_eq_X2_mul_ideal (K : Type*) [Field K] :
    Ideal.span (Set.range (rowMatrixSignedMinor (secTwoGamma3Matrix K))) =
      Ideal.span {(MvPolynomial.X 2 : MvPolynomial (Fin 6) K)} * secTwoExampleIdeal K := by
  have htc := secTwo_taylorCoeff_eval K
  have hmin : ∀ k : Fin 4,
      rowMatrixSignedMinor (secTwoGamma3Matrix K) k =
        MvPolynomial.X 2 * secTwoExampleGen K k := fun k ↦ by
    fin_cases k <;>
    · rw [rowMatrixSignedMinor_def, Matrix.signedMaximalMinor_def, Matrix.det_fin_three]
      simp [secTwoGamma3Matrix, Matrix.eraseRow_apply, taylorRelation_def, edgeRelationRow_def,
        htc, Fin.succAbove]; ring
  rw [secTwoExampleIdeal_def, Ideal.span_mul_span]
  congr 1; ext p; simp only [Set.mem_range, Set.mem_mul, Set.mem_singleton_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨MvPolynomial.X 2, rfl, secTwoExampleGen K k, ⟨k, rfl⟩,
      (hmin k).symm.trans hk⟩,
    fun ⟨_, h1, _, ⟨k, hk⟩, hp⟩ ↦ ⟨k, (hmin k).trans (by rw [← h1, hk, hp])⟩⟩

/-- The inclusion `relationTrees (secTwoExampleIdeal K) ⊆ spanningTreeGraphs (taylorGraph
(secTwoExampleIdeal K))` is strict. -/
theorem exists_relationTrees_ssubset_spanningTreeGraphs (K : Type*) [Field K] :
    relationTrees (secTwoExampleIdeal K) ⊂
      spanningTreeGraphs (taylorGraph (secTwoExampleIdeal K)) := by
  have hsub := relationTrees_subset_spanningTreeGraphs
    (isCohenMacaulayMonomialCodimTwo_secTwoExampleIdeal K)
  refine ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
  obtain ⟨e, _, hcomp⟩ := equivOfIsMinimalMonomialGenIndexing
    (isMinimalMonomialGenIndexing_secTwoExampleGen K)
  let Γ3' : SimpleGraph (MinimalGenerators (secTwoExampleIdeal K)) := secTwoGamma3.comap e.symm
  have hΓ3'_comap : Γ3'.comap e = secTwoGamma3 := by ext a b; simp [Γ3']
  have hΓ3'_mem_span : Γ3' ∈ spanningTreeGraphs (taylorGraph (secTwoExampleIdeal K)) := by
    obtain ⟨hle3, htr3⟩ := mem_spanningTreeGraphs_iff.mp
      (secTwoGamma3_mem_spanningTreeGraphs_taylorGraph K)
    refine mem_spanningTreeGraphs_iff.mpr ⟨?_, ?_⟩
    · intro x y hxy
      rw [taylorGraph_adj, relationTrees_def, hcomp]
      obtain ⟨Γ, hΓ_mem, hΓ_adj⟩ := (taylorGraphOfIndexing_adj _ _ _).mp (hle3 hxy)
      refine ⟨Γ.comap e.symm, ?_, hΓ_adj⟩
      rw [mem_relationTreesOfIndexing_comp_equiv]
      have hcomap_eq : (Γ.comap e.symm).comap e = Γ := by ext a b; simp
      rwa [hcomap_eq]
    · exact isTree_of_iso { toEquiv := e, map_rel_iff' := by intro a b; simp [Γ3'] } htr3
  have hΓ3'_mem_rel : Γ3' ∈ relationTrees (secTwoExampleIdeal K) := heq ▸ hΓ3'_mem_span
  rw [relationTrees_def, hcomp, mem_relationTreesOfIndexing_comp_equiv, hΓ3'_comap] at hΓ3'_mem_rel
  exact secTwoGamma3_notMem_relationTreesOfIndexing K hΓ3'_mem_rel

end SectionTwoExample

end Papers.arxiv_0804_0475
