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

public import PaperLib.Combinatorics.Matroid.Representable
public import Papers.arxiv_0804_0475.Defs
public import Papers.arxiv_0804_0475.TaylorSyzygies

import PaperLib.RingTheory.CohenMacaulay.HomogeneousSpecialization
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import TauCeti.Algebra.Module.GradedModule.DirectSum
import TauCeti.Algebra.Module.GradedModule.Nakayama
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.Module.GradedModule.Shift

/-!
# Relation Trees, Graded Nakayama, and the Matroid Property

This module formalizes the relation-tree structure theorems and Proposition 2.4 of
Muhammad Naeem, *Cohen-Macaulay monomial ideals of codimension 2* (`arXiv:0804.0475v1`),
under standard Lean axioms:

1. **Graded syzygy quotient and Nakayama criterion**: for a Cohen–Macaulay monomial ideal `I` of
   codimension `2` with minimal monomial generator indexing `u : V → MvPolynomial σ K`, the
   quotient `syzygyQuot u = U / 𝔪 U` is a finite-dimensional `K`-vector space of dimension
   `Fintype.card V - 1`, and a family of Taylor relations forms a free `S`-basis of
   `syzygyModule u` (i.e. `IsHilbertBurchTaylorRows u edges`) if and only if its images in
   `syzygyQuot u` form a `K`-basis.
2. **Treehood of relation graphs and Section 1 erratum witness**: every Hilbert–Burch matrix of
   Taylor relations over an integral domain yields an acyclic graph; consequently every relation
   graph in `relationTrees I` is a tree, and `relationTrees I` is nonempty. We also record the
   5-vertex graph `C₃ ⊔ K₂` witnessing that `n` vertices, `n - 1` edges, and no isolated vertices
   do not alone imply being a tree.
3. **Matroid property (Proposition 2.4) and `𝒯(I) ⊆ 𝒯(G(I))`**: `relationTrees I` is the set of
   bases of a `K`-representable matroid on `(taylorGraph I).edgeSet`, satisfies constant edge
   cardinality and the basis exchange property, and is contained in
   `spanningTreeGraphs (taylorGraph I)`.

## Main declarations

* `Papers.arxiv_0804_0475.syzygyQuot`
* `Papers.arxiv_0804_0475.finrank_syzygyQuot_add_one`
* `Papers.arxiv_0804_0475.isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot`
* `Papers.arxiv_0804_0475.isAcyclic_of_isHilbertBurchTaylorRows`
* `Papers.arxiv_0804_0475.isTree_of_mem_relationTrees`
* `Papers.arxiv_0804_0475.finFive_triUnionEdge_not_isTree`
* `Papers.arxiv_0804_0475.relationTrees_matroid`
* `Papers.arxiv_0804_0475.relationTrees_card_and_exchange`
* `Papers.arxiv_0804_0475.relationTrees_subset_spanningTreeGraphs`

## Source correspondence

* Section 1 (`main.tex` lines 305–335): `finrank_syzygyQuot_add_one`,
  `isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot`,
  `isAcyclic_of_isHilbertBurchTaylorRows`, `isTree_of_mem_relationTrees`,
  `nonempty_relationTrees`, `finFive_triUnionEdge_not_isTree`.
* Proposition 2.4 (`main.tex` lines 796–825): `relationTreesOfIndexing_matroid`,
  `relationTrees_matroid`, `relationTrees_card_and_exchange`.
* Section 2 (`main.tex` line 839): `relationTreesOfIndexing_subset_spanningTreeGraphs`,
  `relationTrees_subset_spanningTreeGraphs`.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_0804_0475

/-! ### 1. Graded syzygy quotient `U / 𝔪U`, graded Nakayama, and rank formula -/

section GradedNakayamaAndRank

private lemma mem_idealOfVars_iff {σ K : Type*} [Field K] {f : MvPolynomial σ K} :
    f ∈ TauCeti.idealOfVars σ K ↔ MvPolynomial.constantCoeff f = 0 := by
  have h : TauCeti.idealOfVars σ K =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K) :=
    (MvPolynomial.ker_constantCoeff_eq_span_range_X σ K).symm
  rw [h, RingHom.mem_ker]

/-- The `K`-vector space quotient `U / 𝔪U` of the first syzygy module `U = syzygyModule u` modulo
`𝔪U`, where `𝔪 = TauCeti.idealOfVars σ K` is the homogeneous maximal ideal. -/
abbrev syzygyQuot {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) : Type _ :=
  syzygyModule u ⧸
    ((TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) (syzygyModule u)))

/-- Canonical quotient linear map `syzygyModule u →ₗ[MvPolynomial σ K] syzygyQuot u`. -/
noncomputable def syzygyQuotMk {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) :
    syzygyModule u →ₗ[MvPolynomial σ K] syzygyQuot u :=
  ((TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) (syzygyModule u))).mkQ

/-- Definitional formula for `syzygyQuotMk`. -/
theorem syzygyQuotMk_def {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) :
    syzygyQuotMk u =
      ((TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) (syzygyModule u))).mkQ :=
  by rfl

@[simp]
theorem syzygyQuotMk_apply {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) (x : syzygyModule u) :
    syzygyQuotMk u x = Submodule.Quotient.mk x := by rfl

/-- `syzygyQuotMk u` is surjective. -/
theorem syzygyQuotMk_surjective {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) : Function.Surjective (syzygyQuotMk u) :=
  Submodule.mkQ_surjective _

/-- Scalar multiplication by `s : MvPolynomial σ K` acts on `syzygyQuot u` via
`MvPolynomial.constantCoeff s : K`. -/
theorem syzygyQuotMk_smul {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) (s : MvPolynomial σ K) (x : syzygyModule u) :
    syzygyQuotMk u (s • x) = MvPolynomial.constantCoeff s • syzygyQuotMk u x := by
  have hsub : s - MvPolynomial.C (MvPolynomial.constantCoeff s) ∈ TauCeti.idealOfVars σ K :=
    mem_idealOfVars_iff.mpr (by rw [map_sub, MvPolynomial.constantCoeff_C, sub_self])
  have hmem : (s - MvPolynomial.C (MvPolynomial.constantCoeff s)) • x ∈
      (TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) (syzygyModule u)) :=
    Submodule.smul_mem_smul hsub Submodule.mem_top
  have heq : syzygyQuotMk u (s • x) =
      syzygyQuotMk u (MvPolynomial.C (MvPolynomial.constantCoeff s) • x) :=
    (Submodule.Quotient.eq _).mpr
      ((sub_smul s (MvPolynomial.C (MvPolynomial.constantCoeff s)) x) ▸ hmem)
  rw [heq]
  change syzygyQuotMk u (algebraMap K (MvPolynomial σ K) (MvPolynomial.constantCoeff s) • x) = _
  rw [algebraMap_smul]
  exact ((syzygyQuotMk u).restrictScalars K).map_smul (MvPolynomial.constantCoeff s) x

/-- Residue class of the Taylor relation `taylorRelation u i j` in `syzygyQuot u` (and `0` if
`taylorRelation u i j ∉ syzygyModule u`). -/
noncomputable def taylorRelationQuot {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) (i j : V) : syzygyQuot u := by
  classical
  exact if h : taylorRelation u i j ∈ syzygyModule u then
    syzygyQuotMk u ⟨taylorRelation u i j, h⟩
  else 0

@[simp]
theorem taylorRelationQuot_eq_mk {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} (hu : ∀ k, IsMonicMonomial (u k)) (i j : V) :
    taylorRelationQuot u i j =
      syzygyQuotMk u ⟨taylorRelation u i j, taylorRelation_mem_syzygyModule hu i j⟩ := by
  classical
  simp [taylorRelationQuot, taylorRelation_mem_syzygyModule hu i j]

@[simp]
theorem taylorRelationQuot_self {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) (i : V) :
    taylorRelationQuot u i i = 0 := by
  classical
  simp only [taylorRelationQuot, taylorRelation_self]
  split_ifs with h
  · exact map_zero (syzygyQuotMk u)
  · rfl

/-- Swapping indices negates `taylorRelationQuot`. -/
theorem taylorRelationQuot_symm {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} (hu : ∀ k, IsMonicMonomial (u k)) (i j : V) :
    taylorRelationQuot u j i = -taylorRelationQuot u i j := by
  rw [taylorRelationQuot_eq_mk hu, taylorRelationQuot_eq_mk hu, ← map_neg]
  congr 1
  exact Subtype.ext (taylorRelation_symm u i j)

private lemma span_syzygyQuot_of_span_syzygyModule {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} {s : Set (syzygyModule u)}
    (hs : Submodule.span (MvPolynomial σ K) s = ⊤) :
    Submodule.span K (syzygyQuotMk u '' s) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := syzygyQuotMk_surjective u y
  refine Submodule.span_induction
    (p := fun z _ ↦ syzygyQuotMk u z ∈ Submodule.span K (syzygyQuotMk u '' s))
    (fun z hz ↦ Submodule.subset_span ⟨z, hz, rfl⟩)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ hz ↦ by rw [syzygyQuotMk_smul]; exact Submodule.smul_mem _ _ hz)
    (hs.symm ▸ Submodule.mem_top)

/-- The residue classes `taylorRelationQuot u i j` (`i ≠ j`) span `syzygyQuot u` over `K`. -/
theorem span_taylorRelationQuot_eq_top {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} (hu : ∀ i, IsMonicMonomial (u i)) :
    Submodule.span K { y : syzygyQuot u | ∃ i j : V, i ≠ j ∧ y = taylorRelationQuot u i j } =
      ⊤ := by
  let s : Set (syzygyModule u) :=
    { x | ∃ i j : V, i ≠ j ∧ (x : V → MvPolynomial σ K) = taylorRelation u i j }
  have hs : Submodule.span (MvPolynomial σ K) s = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmem : (x : V → MvPolynomial σ K) ∈
        Submodule.span (MvPolynomial σ K)
          { r | ∃ i j : V, i ≠ j ∧ r = taylorRelation u i j } :=
      (taylorRelation_span_syzygyModule hu).symm ▸ x.2
    have himg : { r | ∃ i j : V, i ≠ j ∧ r = taylorRelation u i j } =
        (syzygyModule u).subtype '' s := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_image, s, Submodule.coe_subtype]
      exact ⟨fun ⟨i, j, hij, hr⟩ ↦ ⟨⟨taylorRelation u i j, taylorRelation_mem_syzygyModule hu i j⟩,
          ⟨i, j, hij, rfl⟩, hr.symm⟩,
        fun ⟨_, ⟨i, j, hij, hx⟩, hr⟩ ↦ ⟨i, j, hij, hr.symm.trans hx⟩⟩
    rw [himg, ← Submodule.map_span] at hmem
    obtain ⟨z, hz, hzx⟩ := hmem
    exact Subtype.ext hzx ▸ hz
  have hspan := span_syzygyQuot_of_span_syzygyModule hs
  have heq : syzygyQuotMk u '' s =
      { y : syzygyQuot u | ∃ i j : V, i ≠ j ∧ y = taylorRelationQuot u i j } := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, s]
    constructor
    · rintro ⟨x, ⟨i, j, hij, hx⟩, rfl⟩
      refine ⟨i, j, hij, ?_⟩
      rw [taylorRelationQuot_eq_mk hu]
      exact congrArg (syzygyQuotMk u) (Subtype.ext hx)
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨⟨taylorRelation u i j, taylorRelation_mem_syzygyModule hu i j⟩,
        ⟨i, j, hij, rfl⟩, (taylorRelationQuot_eq_mk hu i j).symm⟩
  rwa [heq] at hspan

/-- `syzygyQuot u` is finite-dimensional over `K`. -/
theorem finite_syzygyQuot {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} (hu : ∀ i, IsMonicMonomial (u i)) :
    Module.Finite K (syzygyQuot u) := by
  classical
  have hfin : ({ y : syzygyQuot u | ∃ i j : V, i ≠ j ∧ y = taylorRelationQuot u i j }).Finite :=
    (Set.finite_range fun p : V × V ↦ taylorRelationQuot u p.1 p.2).subset fun _ ⟨i, j, _, h⟩ ↦
      ⟨(i, j), h.symm⟩
  rw [Module.finite_def, ← span_taylorRelationQuot_eq_top hu]
  exact Submodule.fg_span hfin

/-! #### Shifted internal gradings and graded Nakayama -/

private lemma idealOfVars_eq_iSup_pos (σ K : Type*) [Field K] :
    (TauCeti.idealOfVars σ K).restrictScalars K =
      ⨆ (i : ℤ) (_ : 0 < i), TauCeti.mvPolynomialGrade σ K i := by
  classical
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  apply le_antisymm
  · intro f hf
    have hcc : MvPolynomial.constantCoeff f = 0 := mem_idealOfVars_iff.mp hf
    rw [← DirectSum.sum_support_decompose (TauCeti.mvPolynomialGrade σ K) f]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · have hz : (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f p : MvPolynomial σ K) = 0 :=
        (Submodule.eq_bot_iff _).mp (TauCeti.mvPolynomialGrade_of_neg σ K hp) _
          (DirectSum.decompose _ f p).2
      rw [hz]; exact Submodule.zero_mem _
    · have h0 : (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f 0 :
          MvPolynomial σ K) = 0 := by
        let f0 : MvPolynomial σ K := DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f 0
        have hmem0 : f0 ∈ TauCeti.mvPolynomialGrade σ K ((0 : ℕ) : ℤ) :=
          (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f 0).2
        rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hmem0
        have hsum := congrArg MvPolynomial.constantCoeff
          (DirectSum.sum_support_decompose (TauCeti.mvPolynomialGrade σ K) f)
        rw [map_sum, hcc] at hsum
        have hzero_other : ∀ q ∈ (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f).support,
            q ≠ 0 → MvPolynomial.constantCoeff
              (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f q : MvPolynomial σ K) = 0 := by
          intro q _ hq0
          rcases lt_or_gt_of_ne hq0 with hlt | hgt
          · have hz : (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f q :
                MvPolynomial σ K) = 0 :=
              (Submodule.eq_bot_iff _).mp (TauCeti.mvPolynomialGrade_of_neg σ K hlt) _
                (DirectSum.decompose _ f q).2
            rw [hz, map_zero]
          · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hgt.le
            let fq : MvPolynomial σ K := DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f q
            have hqmem : fq ∈ TauCeti.mvPolynomialGrade σ K (n : ℤ) :=
              hn ▸ (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f q).2
            rw [TauCeti.mvPolynomialGrade_natCast,
              MvPolynomial.mem_homogeneousSubmodule] at hqmem
            change MvPolynomial.constantCoeff fq = 0
            rw [MvPolynomial.constantCoeff_eq]
            exact hqmem.coeff_eq_zero (by simp; omega)
        by_cases h0mem : (0 : ℤ) ∈ (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f).support
        · rw [Finset.sum_eq_single_of_mem 0 h0mem hzero_other] at hsum
          change MvPolynomial.constantCoeff f0 = 0 at hsum
          change f0 = 0
          ext d
          change f0.coeff d = 0
          by_cases hd : d = 0
          · subst hd; rwa [← MvPolynomial.constantCoeff_eq]
          · refine hmem0.coeff_eq_zero ?_
            intro hdeg0
            apply hd
            ext s
            simp only [Finsupp.coe_zero, Pi.zero_apply]
            by_cases hs : s ∈ d.support
            · have hle : d s ≤ d.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs
              omega
            · exact Finsupp.notMem_support_iff.mp hs
        · have h0' : DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f 0 = 0 :=
            DFinsupp.notMem_support_iff.mp h0mem
          exact congrArg Subtype.val h0'
      rw [h0]; exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp
        (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f p).2)
  · refine iSup₂_le fun i hi f hf ↦ ?_
    change f ∈ TauCeti.idealOfVars σ K
    rw [mem_idealOfVars_iff]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hi.le
    rw [hn, TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hf
    rw [MvPolynomial.constantCoeff_eq]
    exact hf.coeff_eq_zero (by simp; omega)

private lemma positive_smul_top_eq_idealOfVars_smul_top {σ K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] :
    ((⨆ (i : ℤ) (_ : 0 < i), TauCeti.mvPolynomialGrade σ K i) • (⊤ : Submodule K M)) =
      ((TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) M)).restrictScalars K := by
  ext x
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx
      (fun a ha y _ ↦ ?_) (fun _ _ hy hz ↦ Submodule.add_mem _ hy hz)
    have ha' : a ∈ TauCeti.idealOfVars σ K := by
      change a ∈ (TauCeti.idealOfVars σ K).restrictScalars K
      rw [idealOfVars_eq_iSup_pos]
      exact ha
    change a • y ∈ (TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) M)
    exact Submodule.smul_mem_smul ha' Submodule.mem_top
  · intro hx
    change x ∈ (TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) M) at hx
    refine Submodule.smul_induction_on hx
      (fun a ha y _ ↦ ?_) (fun _ _ hy hz ↦ Submodule.add_mem _ hy hz)
    have ha' : a ∈ ⨆ (i : ℤ) (_ : 0 < i), TauCeti.mvPolynomialGrade σ K i := by
      rw [← idealOfVars_eq_iSup_pos]
      exact ha
    exact Submodule.smul_mem_smul ha' Submodule.mem_top

private lemma isHomogeneous_span_graded {σ K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] [Module (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) M]
    (G : TauCeti.InternalGrading K M ℤ)
    [SetLike.GradedSMul (TauCeti.mvPolynomialGrade σ K) G.piece]
    {s : Set M} (hs : ∀ x ∈ s, ∃ p, x ∈ G.piece p) :
    DirectSum.SetLike.IsHomogeneous G.piece (Submodule.span (MvPolynomial σ K) s) := by
  classical
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  have hdec_sum : ∀ (t : Finset ℤ) (h : ℤ → M) (q : ℤ),
      (DirectSum.decompose G.piece (∑ i ∈ t, h i) q : M) =
        ∑ i ∈ t, (DirectSum.decompose G.piece (h i) q : M) := by
    intro t h q
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
        ih, Finset.sum_insert hat]
  intro q w hw
  revert q
  refine Submodule.span_induction
    (p := fun x _ ↦ ∀ q : ℤ, (DirectSum.decompose G.piece x q : M) ∈
      Submodule.span (MvPolynomial σ K) s)
    (fun x hx q ↦ ?_) (fun q ↦ by simp)
    (fun x y _ _ hx hy q ↦ by
      simpa only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add] using
        Submodule.add_mem _ (hx q) (hy q))
    (fun a x _ hx q ↦ ?_) hw
  · obtain ⟨p, hp⟩ := hs x hx
    rcases eq_or_ne p q with rfl | hne
    · rw [DirectSum.decompose_of_mem_same G.piece hp]; exact Submodule.subset_span hx
    · rw [DirectSum.decompose_of_mem_ne G.piece hp hne]; exact Submodule.zero_mem _
  · rw [← DirectSum.sum_support_decompose (TauCeti.mvPolynomialGrade σ K) a, Finset.sum_smul,
      hdec_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let ai : MvPolynomial σ K := DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) a i
    let f : M →ₗ[K] M := Algebra.lsmul K K M ai
    have hf : TauCeti.LinearMap.IsHomogeneous f G.piece G.piece i :=
      TauCeti.LinearMap.isHomogeneous_def.mpr fun r z hz ↦ by
        simpa [f, add_comm] using SetLike.GradedSMul.smul_mem (DirectSum.decompose _ a i).2 hz
    have hcomp := hf.map_decompose (q - i) x
    rw [sub_add_cancel] at hcomp
    change (DirectSum.decompose G.piece (f x) q : M) ∈ _
    rw [← hcomp]
    exact Submodule.smul_mem _ ai (hx (q - i))

private noncomputable def shiftedPiGrading {ι σ K : Type*} [Field K] [Fintype ι]
    (d : ι → ℤ) : TauCeti.InternalGrading K (ι → MvPolynomial σ K) ℤ :=
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  let G₀ := TauCeti.InternalGrading.ofDecomposition (TauCeti.mvPolynomialGrade σ K)
  let Gds := TauCeti.InternalGrading.directSum (fun i : ι ↦ G₀.shift (-d i))
  Gds.map (DirectSum.linearEquivFunOnFintype K ι (fun _ ↦ MvPolynomial σ K))

private lemma mem_shiftedPiGrading_piece_iff {ι σ K : Type*} [Field K] [Fintype ι]
    (d : ι → ℤ) (p : ℤ) (f : ι → MvPolynomial σ K) :
    f ∈ (shiftedPiGrading (σ := σ) (K := K) d).piece p ↔
      ∀ i : ι, f i ∈ TauCeti.mvPolynomialGrade σ K (p - d i) := by
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  let e := DirectSum.linearEquivFunOnFintype K ι (fun _ ↦ MvPolynomial σ K)
  rw [shiftedPiGrading, TauCeti.InternalGrading.map_piece]
  simp only [Submodule.mem_map, TauCeti.InternalGrading.directSum_piece,
    TauCeti.InternalGrading.mem_directSumPiece_iff, TauCeti.InternalGrading.shift_piece,
    TauCeti.InternalGrading.ofDecomposition_piece]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    simpa [← sub_eq_add_neg] using hx i
  · intro hf
    refine ⟨e.symm f, fun i ↦ ?_, e.apply_symm_apply f⟩
    have hxi : (e.symm f) i = f i := congrFun (e.apply_symm_apply f) i
    rw [hxi, ← sub_eq_add_neg]
    exact hf i

private lemma gradedSMul_shiftedPiGrading {ι σ K : Type*} [Field K] [Fintype ι]
    (d : ι → ℤ) :
    SetLike.GradedSMul (TauCeti.mvPolynomialGrade σ K)
      (shiftedPiGrading (σ := σ) (K := K) d).piece := by
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  refine ⟨fun {q p} {a} {f} ha hf ↦ ?_⟩
  rw [mem_shiftedPiGrading_piece_iff] at hf ⊢
  intro i
  have heq : q + (p - d i) = q + p - d i := by omega
  simpa [Pi.smul_apply, smul_eq_mul, heq] using SetLike.GradedMul.mul_mem ha (hf i)

private lemma shiftedPiGrading_piece_eq_bot_of_lt {ι σ K : Type*} [Field K] [Fintype ι]
    (d : ι → ℤ) (b : ℤ) (hb : ∀ i : ι, b ≤ d i) {p : ℤ} (hp : p < b) :
    (shiftedPiGrading (σ := σ) (K := K) d).piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [mem_shiftedPiGrading_piece_iff] at hf
  funext i
  have hneg : p - d i < 0 := by have := hb i; omega
  exact (Submodule.eq_bot_iff _).mp (TauCeti.mvPolynomialGrade_of_neg σ K hneg) _ (hf i)

private lemma isHomogeneous_monomialGenLin {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} (hu : ∀ i, IsMonicMonomial (u i)) :
    let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
    TauCeti.LinearMap.IsHomogeneous ((monomialGenLin u).restrictScalars K)
      (shiftedPiGrading (σ := σ) (K := K) (fun i ↦ ((monicExponent (u i)).degree : ℤ))).piece
      (TauCeti.InternalGrading.ofDecomposition (TauCeti.mvPolynomialGrade σ K)).piece 0 := by
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p f hf
  rw [mem_shiftedPiGrading_piece_iff] at hf
  rw [add_zero, TauCeti.InternalGrading.ofDecomposition_piece, LinearMap.coe_restrictScalars,
    monomialGenLin_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hui : u i ∈ TauCeti.mvPolynomialGrade σ K ((monicExponent (u i)).degree : ℤ) := by
    have h := TauCeti.monomial_mem_mvPolynomialGrade σ K (monicExponent (u i)) 1
    rwa [monomial_monicExponent (hu i)] at h
  simpa [sub_add_cancel] using SetLike.GradedMul.mul_mem (hf i) hui

private lemma taylorRelation_mem_shiftedPiGrading {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} (i j : V) :
    taylorRelation u i j ∈
      (shiftedPiGrading (σ := σ) (K := K) (fun l ↦ ((monicExponent (u l)).degree : ℤ))).piece
        (((monicExponent (u i) ⊔ monicExponent (u j)).degree : ℤ)) := by
  rw [mem_shiftedPiGrading_piece_iff]
  intro l
  by_cases hij : i = j
  · subst hij; rw [taylorRelation_self, Pi.zero_apply]; exact Submodule.zero_mem _
  · by_cases hli : l = i
    · subst hli
      rw [taylorRelation_apply_fst _ hij, taylorCoeff_def]
      have hadd : (monicExponent (u j) - monicExponent (u l)) + monicExponent (u l) =
          monicExponent (u l) ⊔ monicExponent (u j) := by
        ext s; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply]; omega
      have hdeg : ((monicExponent (u j) - monicExponent (u l)).degree : ℤ) =
          ((monicExponent (u l) ⊔ monicExponent (u j)).degree : ℤ) -
            ((monicExponent (u l)).degree : ℤ) := by
        have := congrArg Finsupp.degree hadd; rw [map_add] at this; omega
      rw [← hdeg]
      exact Submodule.neg_mem _ (TauCeti.monomial_mem_mvPolynomialGrade σ K _ 1)
    · by_cases hlj : l = j
      · subst hlj
        rw [taylorRelation_apply_snd _ hij, taylorCoeff_def]
        have hadd : (monicExponent (u i) - monicExponent (u l)) + monicExponent (u l) =
            monicExponent (u i) ⊔ monicExponent (u l) := by
          ext s; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply]; omega
        have hdeg : ((monicExponent (u i) - monicExponent (u l)).degree : ℤ) =
            ((monicExponent (u i) ⊔ monicExponent (u l)).degree : ℤ) -
              ((monicExponent (u l)).degree : ℤ) := by
          have := congrArg Finsupp.degree hadd; rw [map_add] at this; omega
        rw [← hdeg]
        exact TauCeti.monomial_mem_mvPolynomialGrade σ K _ 1
      · rw [taylorRelation_apply_of_ne _ hli hlj]; exact Submodule.zero_mem _

private abbrev modVars (σ K M : Type*) [Field K] [AddCommGroup M] [Module (MvPolynomial σ K) M] :
    Type _ :=
  M ⧸ ((TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) M))

private noncomputable def modVarsEquivOfEquiv {σ K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [Module (MvPolynomial σ K) M₁]
    [IsScalarTower K (MvPolynomial σ K) M₁]
    [AddCommGroup M₂] [Module K M₂] [Module (MvPolynomial σ K) M₂]
    [IsScalarTower K (MvPolynomial σ K) M₂]
    (e : M₁ ≃ₗ[MvPolynomial σ K] M₂) :
    modVars σ K M₁ ≃ₗ[K] modVars σ K M₂ := by
  let S := MvPolynomial σ K
  let 𝔪 := TauCeti.idealOfVars σ K
  have hmap : 𝔪 • (⊤ : Submodule S M₁) ≤ (𝔪 • (⊤ : Submodule S M₂)).comap e.toLinearMap :=
    fun x hx ↦ Submodule.mem_comap.mpr <| Submodule.smul_induction_on hx
      (fun a ha y _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top)
      (fun _ _ hy hz ↦ by rw [map_add]; exact Submodule.add_mem _ hy hz)
  have hinv : 𝔪 • (⊤ : Submodule S M₂) ≤ (𝔪 • (⊤ : Submodule S M₁)).comap e.symm.toLinearMap :=
    fun y hy ↦ Submodule.mem_comap.mpr <| Submodule.smul_induction_on hy
      (fun a ha z _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top)
      (fun _ _ hy hz ↦ by rw [map_add]; exact Submodule.add_mem _ hy hz)
  exact (LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ e.toLinearMap hmap)
    (Submodule.mapQ _ _ e.symm.toLinearMap hinv)
    (by ext y; simp) (by ext x; simp)).restrictScalars K

private noncomputable def modVarsProdEquiv {σ K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [Module (MvPolynomial σ K) M₁]
    [IsScalarTower K (MvPolynomial σ K) M₁]
    [AddCommGroup M₂] [Module K M₂] [Module (MvPolynomial σ K) M₂]
    [IsScalarTower K (MvPolynomial σ K) M₂] :
    modVars σ K (M₁ × M₂) ≃ₗ[K] modVars σ K M₁ × modVars σ K M₂ := by
  let S := MvPolynomial σ K
  let 𝔪 := TauCeti.idealOfVars σ K
  let f : (M₁ × M₂) →ₗ[S] (modVars σ K M₁ × modVars σ K M₂) :=
    ((𝔪 • (⊤ : Submodule S M₁)).mkQ.comp (LinearMap.fst S M₁ M₂)).prod
      ((𝔪 • (⊤ : Submodule S M₂)).mkQ.comp (LinearMap.snd S M₁ M₂))
  have hker : LinearMap.ker f = 𝔪 • (⊤ : Submodule S (M₁ × M₂)) := by
    apply le_antisymm
    · rintro ⟨x₁, x₂⟩ hx
      rw [LinearMap.mem_ker, Prod.ext_iff] at hx
      have h1 : (x₁, (0 : M₂)) ∈ 𝔪 • (⊤ : Submodule S (M₁ × M₂)) :=
        Submodule.smul_induction_on
          (p := fun z ↦ (z, (0 : M₂)) ∈ 𝔪 • (⊤ : Submodule S (M₁ × M₂)))
          ((Submodule.Quotient.mk_eq_zero _).mp hx.1)
          (fun a ha y _ ↦ by
            simpa using Submodule.smul_mem_smul ha (Submodule.mem_top : (y, (0 : M₂)) ∈ ⊤))
          (fun _ _ hy hz ↦ by simpa using Submodule.add_mem _ hy hz)
      have h2 : ((0 : M₁), x₂) ∈ 𝔪 • (⊤ : Submodule S (M₁ × M₂)) :=
        Submodule.smul_induction_on
          (p := fun z ↦ ((0 : M₁), z) ∈ 𝔪 • (⊤ : Submodule S (M₁ × M₂)))
          ((Submodule.Quotient.mk_eq_zero _).mp hx.2)
          (fun a ha y _ ↦ by
            simpa using Submodule.smul_mem_smul ha (Submodule.mem_top : ((0 : M₁), y) ∈ ⊤))
          (fun _ _ hy hz ↦ by simpa using Submodule.add_mem _ hy hz)
      simpa using Submodule.add_mem _ h1 h2
    · intro x hx
      refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_)
        (fun _ _ hy hz ↦ by rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp hy,
          LinearMap.mem_ker.mp hz, add_zero])
      rw [LinearMap.mem_ker, Prod.ext_iff]
      exact ⟨(Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top),
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top)⟩
  have hsurj : Function.Surjective f := fun ⟨y₁, y₂⟩ ↦ by
    obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective _ y₁
    obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective _ y₂
    exact ⟨(x₁, x₂), rfl⟩
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((f.quotKerEquivRange).trans
      (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hsurj)))).restrictScalars K

private noncomputable def modVarsFinEquiv (σ K : Type*) [Field K] (r : ℕ) :
    modVars σ K (Fin r → MvPolynomial σ K) ≃ₗ[K] (Fin r → K) := by
  let S := MvPolynomial σ K
  let 𝔪 := TauCeti.idealOfVars σ K
  let f : (Fin r → S) →ₗ[K] (Fin r → K) :=
    { toFun := fun g k ↦ MvPolynomial.constantCoeff (g k)
      map_add' := fun _ _ ↦ by funext k; exact map_add _ _ _
      map_smul' := fun c g ↦ by
        funext k
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul]
        exact congrArg (· * MvPolynomial.constantCoeff (g k)) (MvPolynomial.constantCoeff_C σ c) }
  have hker : LinearMap.ker f = (𝔪 • (⊤ : Submodule S (Fin r → S))).restrictScalars K := by
    apply le_antisymm
    · intro g hg
      have hdecomp : g = ∑ k : Fin r, g k • Pi.single k (1 : S) := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro h; exact absurd (Finset.mem_univ j) h
      change g ∈ 𝔪 • (⊤ : Submodule S (Fin r → S))
      rw [hdecomp]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem_smul (mem_idealOfVars_iff.mpr (congrFun (LinearMap.mem_ker.mp hg) k))
          Submodule.mem_top
    · intro g hg
      change g ∈ 𝔪 • (⊤ : Submodule S (Fin r → S)) at hg
      refine Submodule.smul_induction_on hg (fun a ha h _ ↦ ?_)
        (fun _ _ hh₁ hh₂ ↦ by rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp hh₁,
          LinearMap.mem_ker.mp hh₂, add_zero])
      rw [LinearMap.mem_ker]
      funext k
      change MvPolynomial.constantCoeff (a * h k) = 0
      rw [map_mul, mem_idealOfVars_iff.mp ha, zero_mul]
  have hsurj : Function.Surjective f := fun c ↦
    ⟨fun k ↦ MvPolynomial.C (c k), by funext k; exact MvPolynomial.constantCoeff_C σ (c k)⟩
  let p : Submodule K (Fin r → S) := (𝔪 • (⊤ : Submodule S (Fin r → S))).restrictScalars K
  let glift : ((Fin r → S) ⧸ p) →ₗ[K] (Fin r → K) := Submodule.liftQ p f (by rw [hker])
  have hinj : Function.Injective glift := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective p x
    have hy : y ∈ LinearMap.ker f := hx
    rw [hker] at hy
    exact (Submodule.Quotient.mk_eq_zero p).mpr hy
  have hsurj' : Function.Surjective glift := fun c ↦ by
    obtain ⟨y, rfl⟩ := hsurj c
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  exact LinearEquiv.ofBijective glift ⟨hinj, hsurj'⟩

private lemma graded_nakayama_free_basis {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} (hu : ∀ i, IsMonicMonomial (u i))
    (hproj : Module.Projective (MvPolynomial σ K) (syzygyModule u))
    {r : ℕ} (hr : r = Module.finrank K (syzygyQuot u))
    (g : Fin r → syzygyModule u) (deg : Fin r → ℤ)
    (hdeg : ∀ k : Fin r, (g k : V → MvPolynomial σ K) ∈
      (shiftedPiGrading (σ := σ) (K := K) (fun i ↦ ((monicExponent (u i)).degree : ℤ))).piece
        (deg k))
    (hspan : Submodule.span K (Set.range fun k ↦ syzygyQuotMk u (g k)) = ⊤) :
    LinearIndependent (MvPolynomial σ K) (fun k ↦ (g k : V → MvPolynomial σ K)) ∧
      Submodule.span (MvPolynomial σ K) (Set.range fun k ↦ (g k : V → MvPolynomial σ K)) =
        syzygyModule u := by
  let S := MvPolynomial σ K
  let 𝒜 := TauCeti.mvPolynomialGrade σ K
  let _ : GradedAlgebra 𝒜 := TauCeti.mvPolynomialGradedAlgebra σ K
  let G_V := shiftedPiGrading (σ := σ) (K := K) (fun i : V ↦ ((monicExponent (u i)).degree : ℤ))
  have _ : SetLike.GradedSMul 𝒜 G_V.piece := gradedSMul_shiftedPiGrading _
  have hhom_syz : DirectSum.SetLike.IsHomogeneous G_V.piece (syzygyModule u) := by
    rw [syzygyModule_def]
    exact (isHomogeneous_monomialGenLin (K := K) hu).isHomogeneous_ker
  let G_U : TauCeti.InternalGrading K (syzygyModule u) ℤ := G_V.submodule (syzygyModule u) hhom_syz
  have _ : SetLike.GradedSMul 𝒜 G_U.piece :=
    ⟨fun {_ _} {_ _} ha hx ↦ (G_V.mem_submodule_piece (syzygyModule u) hhom_syz).mpr
      (SetLike.GradedSMul.smul_mem ha
        ((G_V.mem_submodule_piece (syzygyModule u) hhom_syz).mp hx))⟩
  have hG_U_below : ∀ p < (0 : ℤ), G_U.piece p = ⊥ := fun p hp ↦ by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hbot := shiftedPiGrading_piece_eq_bot_of_lt (σ := σ) (K := K)
      (fun i : V ↦ ((monicExponent (u i)).degree : ℤ)) 0 (fun i ↦ Int.natCast_nonneg _) hp
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp hbot _
      ((G_V.mem_submodule_piece (syzygyModule u) hhom_syz).mp hx))
  -- Step (a): graded Nakayama gives `Submodule.span S (Set.range g) = ⊤`.
  let U₀ : Submodule S (syzygyModule u) := Submodule.span S (Set.range g)
  have hU₀_hom : DirectSum.SetLike.IsHomogeneous G_U.piece U₀ :=
    isHomogeneous_span_graded G_U fun _ ⟨k, hk⟩ ↦
      ⟨deg k, hk ▸ (G_V.mem_submodule_piece (syzygyModule u) hhom_syz).mpr (hdeg k)⟩
  have hU₀_top : U₀ = ⊤ := by
    refine TauCeti.InternalGrading.eq_top_of_piece_le_sup_positive_smul_top 𝒜 U₀ hU₀_hom 0
      hG_U_below fun _ x _ ↦ ?_
    rw [positive_smul_top_eq_idealOfVars_smul_top]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (hspan.symm ▸ Submodule.mem_top : syzygyQuotMk u x ∈ _)
    let y : syzygyModule u := ∑ k : Fin r, (MvPolynomial.C (c k) : S) • g k
    have hy_mem : y ∈ U₀ :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hy_eq : syzygyQuotMk u y = syzygyQuotMk u x := by
      rw [map_sum]
      exact (Finset.sum_congr rfl fun k _ ↦ by
        rw [syzygyQuotMk_smul, MvPolynomial.constantCoeff_C]).trans hc
    have hdiff : x - y ∈ (TauCeti.idealOfVars σ K) • (⊤ : Submodule S (syzygyModule u)) :=
      (Submodule.Quotient.eq _).mp hy_eq.symm
    rw [show x = y + (x - y) by abel]
    exact Submodule.add_mem_sup hy_mem hdiff
  -- Step (b): projectivity splits `ψ : (Fin r → S) →ₗ[S] syzygyModule u`.
  let ψ : (Fin r → S) →ₗ[S] syzygyModule u := Fintype.linearCombination S g
  have hψ_surj : Function.Surjective ψ := fun x ↦
    (Submodule.mem_span_range_iff_exists_fun S).mp (hU₀_top.symm ▸ Submodule.mem_top : x ∈ U₀)
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property ψ LinearMap.id hψ_surj
  have hsec_apply : ∀ y, ψ (sec y) = y := fun y ↦ by
    simpa using LinearMap.congr_fun hsec y
  let eSplit : (Fin r → S) ≃ₗ[S] syzygyModule u × LinearMap.ker ψ :=
    { toFun := fun c ↦ (ψ c, ⟨c - sec (ψ c), by
        rw [LinearMap.mem_ker, map_sub, hsec_apply, sub_self]⟩)
      invFun := fun p ↦ sec p.1 + p.2.1
      left_inv := fun c ↦ by dsimp only; abel
      right_inv := fun ⟨y, ⟨z, hz⟩⟩ ↦ by
        rw [LinearMap.mem_ker] at hz
        ext <;> simp [map_add, hsec_apply, hz]
      map_add' := fun c₁ c₂ ↦ Prod.ext (map_add ψ c₁ c₂) (Subtype.ext (by
        change c₁ + c₂ - sec (ψ (c₁ + c₂)) = (c₁ - sec (ψ c₁)) + (c₂ - sec (ψ c₂))
        rw [map_add, map_add]; abel))
      map_smul' := fun a c ↦ by ext <;> simp [map_smul, smul_sub] }
  -- Step (c): mod `𝔪`, `ker ψ / 𝔪 ker ψ` has `K`-finrank `0`, hence `𝔪 • ⊤ = ⊤` on `ker ψ`.
  let eMod : (Fin r → K) ≃ₗ[K] syzygyQuot u × modVars σ K (LinearMap.ker ψ) :=
    (modVarsFinEquiv σ K r).symm.trans ((modVarsEquivOfEquiv eSplit).trans modVarsProdEquiv)
  have _ : Module.Finite K (syzygyQuot u) := finite_syzygyQuot hu
  have _ : Module.Finite K (syzygyQuot u × modVars σ K (LinearMap.ker ψ)) :=
    Module.Finite.equiv eMod
  have _ : Module.Finite K (modVars σ K (LinearMap.ker ψ)) :=
    Module.Finite.of_surjective
      (LinearMap.snd K (syzygyQuot u) (modVars σ K (LinearMap.ker ψ))) Prod.snd_surjective
  have hdim := LinearEquiv.finrank_eq eMod
  rw [Module.finrank_fin_fun, Module.finrank_prod] at hdim
  have hsub_mod : Subsingleton (modVars σ K (LinearMap.ker ψ)) :=
    (Module.finrank_zero_iff (R := K)).mp (by omega)
  have hm_top : (TauCeti.idealOfVars σ K) • (⊤ : Submodule S (LinearMap.ker ψ)) = ⊤ :=
    eq_top_iff.mpr fun z _ ↦
      (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim (Submodule.Quotient.mk z) 0)
  -- Step (d): graded Nakayama on the bounded-below graded submodule `ker ψ` forces `ker ψ = ⊥`.
  let G_r := shiftedPiGrading (σ := σ) (K := K) deg
  have _ : SetLike.GradedSMul 𝒜 G_r.piece := gradedSMul_shiftedPiGrading deg
  have hhom_ψ : TauCeti.LinearMap.IsHomogeneous (ψ.restrictScalars K) G_r.piece G_U.piece 0 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]
    intro p c hc
    rw [mem_shiftedPiGrading_piece_iff] at hc
    rw [add_zero]
    change ∑ k : Fin r, c k • g k ∈ G_U.piece p
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have hgk : g k ∈ G_U.piece (deg k) :=
      (G_V.mem_submodule_piece (syzygyModule u) hhom_syz).mpr (hdeg k)
    simpa [sub_add_cancel] using SetLike.GradedSMul.smul_mem (hc k) hgk
  have hhom_ker : DirectSum.SetLike.IsHomogeneous G_r.piece (LinearMap.ker ψ) :=
    fun p _ hx ↦ hhom_ψ.isHomogeneous_ker p hx
  let G_ker : TauCeti.InternalGrading K (LinearMap.ker ψ) ℤ :=
    G_r.submodule (LinearMap.ker ψ) hhom_ker
  have _ : SetLike.GradedSMul 𝒜 G_ker.piece :=
    ⟨fun {_ _} {_ _} ha hz ↦ (G_r.mem_submodule_piece (LinearMap.ker ψ) hhom_ker).mpr
      (SetLike.GradedSMul.smul_mem ha
        ((G_r.mem_submodule_piece (LinearMap.ker ψ) hhom_ker).mp hz))⟩
  let b : ℤ := if h : 0 < r then (Finset.univ.image deg).min'
    ⟨deg ⟨0, h⟩, Finset.mem_image.mpr ⟨⟨0, h⟩, Finset.mem_univ _, rfl⟩⟩ else 0
  have hb : ∀ k : Fin r, b ≤ deg k := fun k ↦ by
    have hpos : 0 < r := Nat.pos_of_ne_zero (Fin.pos k |>.ne')
    simp only [b, hpos, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hker_below : ∀ p < b, G_ker.piece p = ⊥ := fun p hp ↦ by
    rw [Submodule.eq_bot_iff]
    intro z hz
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp (shiftedPiGrading_piece_eq_bot_of_lt deg b hb hp)
      _ ((G_r.mem_submodule_piece (LinearMap.ker ψ) hhom_ker).mp hz))
  have hpos_top : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule K (LinearMap.ker ψ)) = ⊤ := by
    rw [positive_smul_top_eq_idealOfVars_smul_top, hm_top]; rfl
  have hsub_ker : Subsingleton (LinearMap.ker ψ) :=
    TauCeti.InternalGrading.subsingleton_of_positive_smul_top_eq_top 𝒜 b hker_below hpos_top
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    exact congrArg Subtype.val (Subsingleton.elim (⟨c, hc⟩ : LinearMap.ker ψ) 0)
  have hli_sub : LinearIndependent S g := Fintype.linearIndependent_iff.mpr fun c hc ↦
    congrFun (hψ_inj (hc.trans (map_zero ψ).symm))
  refine ⟨hli_sub.map' (syzygyModule u).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective), ?_⟩
  have hrange : (Set.range fun k ↦ (g k : V → S)) = (syzygyModule u).subtype '' Set.range g := by
    ext x; simp
  rw [hrange, ← Submodule.map_span]
  change Submodule.map (syzygyModule u).subtype U₀ = syzygyModule u
  rw [hU₀_top, Submodule.map_top, Submodule.range_subtype]

private lemma card_free_basis_syzygyModule_add_one {V σ R : Type*} [CommRing R] [IsDomain R]
    [Fintype V] [Nonempty V] {u : V → MvPolynomial σ R} (hu : ∀ i, IsMonicMonomial (u i))
    {m : ℕ} {g : Fin m → (V → MvPolynomial σ R)}
    (hli : LinearIndependent (MvPolynomial σ R) g)
    (hspan : Submodule.span (MvPolynomial σ R) (Set.range g) = syzygyModule u) :
    m + 1 = Fintype.card V := by
  classical
  let S := MvPolynomial σ R
  let F := FractionRing S
  let ι : S →+* F := algebraMap S F
  have hι_inj : Function.Injective ι := IsFractionRing.injective S F
  let Φ : (V → F) →ₗ[F] F :=
    { toFun := fun f ↦ ∑ i : V, f i * ι (u i)
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum] }
  have hu_ne : ∀ i : V, u i ≠ 0 := fun i ↦ by
    obtain ⟨α, hα⟩ := isMonicMonomial_iff.mp (hu i)
    rw [hα]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hi₀ : ι (u i₀) ≠ 0 := fun h ↦ hu_ne i₀ (hι_inj (h.trans (map_zero ι).symm))
    refine ⟨(Pi.single i₀ (y * (ι (u i₀))⁻¹) : V → F), ?_⟩
    change ∑ i : V, (Pi.single i₀ (y * (ι (u i₀))⁻¹) : V → F) i * ι (u i) = y
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at hrn
  let gF : Fin m → LinearMap.ker Φ := fun k ↦
    ⟨fun i ↦ ι (g k i), by
      rw [LinearMap.mem_ker]
      change ∑ i : V, ι (g k i) * ι (u i) = 0
      have hmem : ∑ i : V, g k i * u i = 0 :=
        mem_syzygyModule_iff.mp (hspan ▸ Submodule.subset_span ⟨k, rfl⟩)
      simp_rw [← map_mul]
      rw [← map_sum, hmem, map_zero]⟩
  have hgF_li : LinearIndependent F gF := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨⟨d, hd⟩, hdeg⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (R := S) (M := nonZeroDivisors S) c
    have hιd0 : ι d ≠ 0 := fun h ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp hd) (hι_inj (h.trans (map_zero ι).symm))
    choose a ha using hdeg
    have hsum0 : ∑ k : Fin m, a k • g k = 0 := by
      funext i
      apply hι_inj
      rw [Pi.zero_apply, map_zero, Finset.sum_apply, map_sum]
      have hcoord : (∑ k : Fin m, c k • (gF k : V → F)) i = 0 := by
        simpa [Finset.sum_apply] using congrArg (fun z : LinearMap.ker Φ ↦ (z : V → F) i) hc
      have hmul := congrArg (ι d * ·) hcoord
      rw [mul_zero, Finset.sum_apply, Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hak : ι (a k) = ι d * c k := by simpa [Algebra.smul_def] using ha k
      change ι (a k * g k i) = ι d * (c k * ι (g k i))
      rw [map_mul, hak, mul_assoc]
    have ha0 := Fintype.linearIndependent_iff.mp hli a hsum0
    intro k
    have hak : ι d * c k = 0 := by
      have h1 : ι (a k) = ι d * c k := by simpa [Algebra.smul_def] using ha k
      rw [← h1, ha0 k, map_zero]
    exact (mul_eq_zero.mp hak).resolve_left hιd0
  have hgF_span : Submodule.span F (Set.range gF) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨f, hf⟩ _
    obtain ⟨⟨d, hd⟩, hdeg⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (R := S) (M := nonZeroDivisors S) f
    have hιd0 : ι d ≠ 0 := fun h ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp hd) (hι_inj (h.trans (map_zero ι).symm))
    choose h hh using hdeg
    have hh_mem : h ∈ syzygyModule u := by
      rw [mem_syzygyModule_iff]
      apply hι_inj
      rw [map_zero, map_sum]
      have hf0 : ∑ i : V, f i * ι (u i) = 0 := LinearMap.mem_ker.mp hf
      have hmul : ι d * ∑ i : V, f i * ι (u i) = 0 := by rw [hf0, mul_zero]
      rw [Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hhi : ι (h i) = ι d * f i := by simpa [Algebra.smul_def] using hh i
      rw [map_mul, hhi, mul_assoc]
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp (hspan.symm ▸ hh_mem)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k ↦ (ι d)⁻¹ * ι (a k), ?_⟩
    ext i
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hmul_eq : ι d * ∑ k : Fin m, (ι d)⁻¹ * ι (a k) * ι (g k i) = ι d * f i := by
      rw [Finset.mul_sum]
      have hhi : ι (h i) = ι d * f i := by simpa [Algebra.smul_def] using hh i
      rw [← hhi, ← congrFun ha i, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ι d * ((ι d)⁻¹ * ι (a k) * ι (g k i)) = ι (a k * g k i)
      rw [map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hιd0, one_mul]
    exact mul_left_cancel₀ hιd0 hmul_eq
  have hdim_ker : Module.finrank F (LinearMap.ker Φ) = m := by
    let b := Module.Basis.mk hgF_li (by rw [hgF_span])
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  omega

/-- Any Hilbert–Burch matrix of Taylor relations for a Cohen–Macaulay monomial ideal of codimension
`2` has `Fintype.card V - 1` rows (written `m + 1 = Fintype.card V`). -/
theorem isHilbertBurchTaylorRows_card_eq {σ K V : Type*} [Field K] [Finite σ] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u)
    {m : ℕ} {edges : Fin m → V × V} (hHB : IsHilbertBurchTaylorRows u edges) :
    m + 1 = Fintype.card V := by
  have h2 := hCM.two_le_card_gens hu
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨_, hli, hspan⟩ := isHilbertBurchTaylorRows_iff.mp hHB
  exact card_free_basis_syzygyModule_add_one (isMinimalMonomialGenIndexing_iff.mp hu).2.1 hli hspan

private lemma exists_hilbertBurchTaylorRows_of_finrank {σ K V : Type*} [Field K] [Finite σ]
    [Fintype V] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u) :
    ∃ edges : Fin (Module.finrank K (syzygyQuot u)) → V × V, IsHilbertBurchTaylorRows u edges := by
  classical
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  have _ : Module.Finite K (syzygyQuot u) := finite_syzygyQuot hu_mon
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent K
    { y : syzygyQuot u | ∃ i j : V, i ≠ j ∧ y = taylorRelationQuot u i j }
  have hB_top : Submodule.span K B = ⊤ := by
    rw [hB_span, span_taylorRelationQuot_eq_top hu_mon]
  let b : Module.Basis B K (syzygyQuot u) :=
    Module.Basis.mk hB_li (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hB_top])
  have _ : Finite B := Module.Finite.finite_basis b
  let _ : Fintype B := Fintype.ofFinite B
  let eB : Fin (Module.finrank K (syzygyQuot u)) ≃ B :=
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm
  have hpick : ∀ k : Fin (Module.finrank K (syzygyQuot u)),
      ∃ p : V × V, p.1 ≠ p.2 ∧ (eB k : syzygyQuot u) = taylorRelationQuot u p.1 p.2 := fun k ↦ by
    obtain ⟨i, j, hij, heq⟩ := hB_sub (eB k).2
    exact ⟨(i, j), hij, heq⟩
  choose edges hedges_ne hedges_eq using hpick
  refine ⟨edges, isHilbertBurchTaylorRows_iff.mpr ⟨hedges_ne, ?_⟩⟩
  let g : Fin (Module.finrank K (syzygyQuot u)) → syzygyModule u := fun k ↦
    ⟨taylorRelation u (edges k).1 (edges k).2,
      taylorRelation_mem_syzygyModule hu_mon (edges k).1 (edges k).2⟩
  let deg : Fin (Module.finrank K (syzygyQuot u)) → ℤ := fun k ↦
    ((monicExponent (u (edges k).1) ⊔ monicExponent (u (edges k).2)).degree : ℤ)
  have hspan_q : Submodule.span K (Set.range fun k ↦ syzygyQuotMk u (g k)) = ⊤ := by
    have hrange : (Set.range fun k ↦ syzygyQuotMk u (g k)) = B := by
      ext y
      simp only [Set.mem_range, g]
      exact ⟨fun ⟨k, hk⟩ ↦
          hk ▸ (by rw [← taylorRelationQuot_eq_mk hu_mon, ← hedges_eq k]; exact (eB k).2),
        fun hy ↦ ⟨eB.symm ⟨y, hy⟩, by rw [← taylorRelationQuot_eq_mk hu_mon, ← hedges_eq]; simp⟩⟩
    rw [hrange, hB_top]
  exact graded_nakayama_free_basis hu_mon (hCM.projective_syzygyModule hu) rfl g deg
    (fun k ↦ taylorRelation_mem_shiftedPiGrading (edges k).1 (edges k).2) hspan_q

/-- For a Cohen–Macaulay monomial ideal `I` of codimension `2` with minimal monomial generator
indexing `u : V → MvPolynomial σ K`, `dim_K (U / 𝔪U) + 1 = |V|`. -/
theorem finrank_syzygyQuot_add_one {σ K V : Type*} [Field K] [Finite σ] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u) :
    Module.finrank K (syzygyQuot u) + 1 = Fintype.card V := by
  obtain ⟨edges, hHB⟩ := exists_hilbertBurchTaylorRows_of_finrank hCM hu
  exact isHilbertBurchTaylorRows_card_eq hCM hu hHB

/-- Graded Nakayama criterion: a tuple `edges : Fin m → V × V` defines a Hilbert–Burch matrix of
Taylor relations for `u` if and only if each pair has distinct endpoints, `m + 1 = Fintype.card V`,
and the residue classes `taylorRelationQuot u (edges k).1 (edges k).2` are `K`-linearly independent
in `syzygyQuot u`. -/
theorem isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot {σ K V : Type*} [Field K]
    [Finite σ] [Fintype V] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u)
    {m : ℕ} {edges : Fin m → V × V} :
    IsHilbertBurchTaylorRows u edges ↔
      (∀ k : Fin m, (edges k).1 ≠ (edges k).2) ∧
        m + 1 = Fintype.card V ∧
        LinearIndependent K (fun k : Fin m ↦ taylorRelationQuot u (edges k).1 (edges k).2) := by
  classical
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  have _ : Module.Finite K (syzygyQuot u) := finite_syzygyQuot hu_mon
  have hdim := finrank_syzygyQuot_add_one hCM hu
  constructor
  · intro hHB
    have hm : m + 1 = Fintype.card V := isHilbertBurchTaylorRows_card_eq hCM hu hHB
    obtain ⟨hne, _, hspan_HB⟩ := isHilbertBurchTaylorRows_iff.mp hHB
    refine ⟨hne, hm, ?_⟩
    let g : Fin m → syzygyModule u := fun k ↦
      ⟨taylorRelation u (edges k).1 (edges k).2,
        taylorRelation_mem_syzygyModule hu_mon (edges k).1 (edges k).2⟩
    have hg_span : Submodule.span (MvPolynomial σ K) (Set.range g) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ by
        have hx : (x : V → MvPolynomial σ K) ∈
            Submodule.span (MvPolynomial σ K)
              (Set.range fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) := by
          rw [hspan_HB]; exact x.2
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mp hx
        exact (Submodule.mem_span_range_iff_exists_fun (MvPolynomial σ K)).mpr
          ⟨c, Subtype.ext (by simpa [g] using hc)⟩
    have hq_span : Submodule.span K
        (Set.range fun k : Fin m ↦ taylorRelationQuot u (edges k).1 (edges k).2) = ⊤ := by
      have hsp := span_syzygyQuot_of_span_syzygyModule hg_span
      have himg : syzygyQuotMk u '' Set.range g =
          Set.range (fun k : Fin m ↦ taylorRelationQuot u (edges k).1 (edges k).2) := by
        ext y; simp [g, taylorRelationQuot_eq_mk hu_mon]
      rwa [himg] at hsp
    exact linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hq_span])
      (by rw [Fintype.card_fin]; omega)
  · rintro ⟨hne, hm, hli⟩
    have hm_dim : m = Module.finrank K (syzygyQuot u) := by omega
    let g : Fin m → syzygyModule u := fun k ↦
      ⟨taylorRelation u (edges k).1 (edges k).2,
        taylorRelation_mem_syzygyModule hu_mon (edges k).1 (edges k).2⟩
    let deg : Fin m → ℤ := fun k ↦
      ((monicExponent (u (edges k).1) ⊔ monicExponent (u (edges k).2)).degree : ℤ)
    have hspan_q : Submodule.span K (Set.range fun k ↦ syzygyQuotMk u (g k)) = ⊤ := by
      have hli' : LinearIndependent K (fun k ↦ syzygyQuotMk u (g k)) := by
        simpa [g, taylorRelationQuot_eq_mk hu_mon] using hli
      exact Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli', Fintype.card_fin, hm_dim])
    exact isHilbertBurchTaylorRows_iff.mpr
      ⟨hne, graded_nakayama_free_basis hu_mon (hCM.projective_syzygyModule hu) hm_dim g deg
        (fun k ↦ taylorRelation_mem_shiftedPiGrading (edges k).1 (edges k).2) hspan_q⟩

/-- Spanning-set form of the graded Nakayama criterion for `IsHilbertBurchTaylorRows`. -/
theorem isHilbertBurchTaylorRows_iff_span_syzygyQuot {σ K V : Type*} [Field K] [Finite σ]
    [Fintype V] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u)
    {m : ℕ} {edges : Fin m → V × V} :
    IsHilbertBurchTaylorRows u edges ↔
      (∀ k : Fin m, (edges k).1 ≠ (edges k).2) ∧
        m + 1 = Fintype.card V ∧
        Submodule.span K
          (Set.range fun k : Fin m ↦ taylorRelationQuot u (edges k).1 (edges k).2) = ⊤ := by
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  have _ : Module.Finite K (syzygyQuot u) := finite_syzygyQuot hu_mon
  have hdim := finrank_syzygyQuot_add_one hCM hu
  rw [isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot hCM hu]
  constructor
  · rintro ⟨hne, hm, hli⟩
    exact ⟨hne, hm, Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, Fintype.card_fin]; omega)⟩
  · rintro ⟨hne, hm, hspan⟩
    exact ⟨hne, hm, linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan])
      (by rw [Fintype.card_fin]; omega)⟩

end GradedNakayamaAndRank

/-! ### 2. Treehood of relation graphs and Section 1 erratum witness -/

section TreehoodAndErratum

/-- Over any integral domain `R`, if `edges : Fin m → V × V` satisfies `IsHilbertBurchTaylorRows`
for a family `u` of monic monomials, then `graphOfEdges edges` is acyclic. -/
theorem isAcyclic_of_isHilbertBurchTaylorRows {V σ R : Type*} [CommRing R] [IsDomain R]
    [Fintype V] {u : V → MvPolynomial σ R} (hu : ∀ i, IsMonicMonomial (u i))
    {m : ℕ} {edges : Fin m → V × V} (hHB : IsHilbertBurchTaylorRows u edges) :
    (graphOfEdges edges).IsAcyclic := by
  classical
  let S := MvPolynomial σ R
  intro v c hc
  let L := c.length
  have hL_pos : 0 < L := Nat.lt_of_lt_of_le (by decide : 0 < 3) hc.three_le_length
  let a : Fin L → V := fun t ↦ c.getVert t.1
  let b : Fin L → V := fun t ↦ c.getVert (t.1 + 1)
  have hadj : ∀ t : Fin L, (graphOfEdges edges).Adj (a t) (b t) := fun t ↦ c.adj_getVert_succ t.2
  choose idx hidx using fun t : Fin L ↦ (graphOfEdges_adj edges (a t) (b t) |>.mp (hadj t)).2
  have hidx_inj : Function.Injective idx := fun t₁ t₂ heq ↦ by
    have hs : s(a t₁, b t₁) = s(a t₂, b t₂) := by rw [← hidx t₁, ← hidx t₂, heq]
    have hidx_eq : c.edges[t₁.1]'(by rw [SimpleGraph.Walk.length_edges]; exact t₁.2) =
        c.edges[t₂.1]'(by rw [SimpleGraph.Walk.length_edges]; exact t₂.2) := by
      rw [c.getElem_edges (by rw [SimpleGraph.Walk.length_edges]; exact t₁.2),
        c.getElem_edges (by rw [SimpleGraph.Walk.length_edges]; exact t₂.2), hs]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hc.isTrail.edges_nodup).mp hidx_eq)
  let next : Fin L ≃ Fin L :=
    { toFun := fun t ↦ ⟨(t.1 + 1) % L, Nat.mod_lt _ hL_pos⟩
      invFun := fun t ↦ ⟨(t.1 + (L - 1)) % L, Nat.mod_lt _ hL_pos⟩
      left_inv := fun t ↦ Fin.ext (by
        change ((t.1 + 1) % L + (L - 1)) % L = t.1
        rw [Nat.mod_add_mod, show t.1 + 1 + (L - 1) = t.1 + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt t.2])
      right_inv := fun t ↦ Fin.ext (by
        change ((t.1 + (L - 1)) % L + 1) % L = t.1
        rw [Nat.mod_add_mod, show t.1 + (L - 1) + 1 = t.1 + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt t.2]) }
  have hb_eq : ∀ t : Fin L, b t = a (next t) := fun t ↦ by
    change c.getVert (t.1 + 1) = c.getVert ((t.1 + 1) % L)
    by_cases hlt : t.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hlt]
    · rw [show t.1 + 1 = L by omega, Nat.mod_self, SimpleGraph.Walk.getVert_length,
        SimpleGraph.Walk.getVert_zero]
  have hsign : ∀ t : Fin L, ∃ ε : S, ε ≠ 0 ∧
      ε • taylorRelation u (edges (idx t)).1 (edges (idx t)).2 = taylorRelation u (a t) (b t) :=
    fun t ↦ by
      rcases Sym2.eq_iff.mp (hidx t) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨1, one_ne_zero, by rw [h1, h2, one_smul]⟩
      · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by
          rw [h1, h2, neg_smul, one_smul, taylorRelation_symm, neg_neg]⟩
  choose ε hε0 hεeq using hsign
  let lcmE : Fin L → S := fun s ↦ monicLcm (u (a s)) (u (b s))
  have hlcm_ne : ∀ s : Fin L, lcmE s ≠ 0 := fun s ↦ by
    obtain ⟨α, hα⟩ := isMonicMonomial_iff.mp (hu (a s))
    obtain ⟨β, hβ⟩ := isMonicMonomial_iff.mp (hu (b s))
    change monicLcm (u (a s)) (u (b s)) ≠ 0
    rw [hα, hβ, monicLcm_monomial_one]
    exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  let P : S := ∏ s : Fin L, lcmE s
  let M : Fin L → S := fun t ↦ ∏ s ∈ Finset.univ.erase t, lcmE s
  have hM_ne : ∀ t : Fin L, M t ≠ 0 := fun t ↦ Finset.prod_ne_zero_iff.mpr fun s _ ↦ hlcm_ne s
  have hM_mul : ∀ t : Fin L, M t * lcmE t = P := fun t ↦ by
    rw [mul_comm]; exact Finset.mul_prod_erase Finset.univ lcmE (Finset.mem_univ t)
  have hmonicLcm_comm : ∀ x y : V, monicLcm (u x) (u y) = monicLcm (u y) (u x) := fun x y ↦ by
    obtain ⟨α, hα⟩ := isMonicMonomial_iff.mp (hu x)
    obtain ⟨β, hβ⟩ := isMonicMonomial_iff.mp (hu y)
    rw [hα, hβ, monicLcm_monomial_one, monicLcm_monomial_one, sup_comm]
  have hsum0 : ∑ t : Fin L, (M t * ε t) • taylorRelation u (edges (idx t)).1 (edges (idx t)).2 =
      0 := by
    have hrw : (∑ t : Fin L, (M t * ε t) • taylorRelation u (edges (idx t)).1 (edges (idx t)).2) =
        ∑ t : Fin L, M t • taylorRelation u (a t) (b t) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [mul_smul, hεeq t]
    rw [hrw]
    funext w
    rw [Finset.sum_apply, Pi.zero_apply]
    have huw : u w ≠ 0 := by
      obtain ⟨α, hα⟩ := isMonicMonomial_iff.mp (hu w)
      rw [hα]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
    apply mul_right_cancel₀ huw
    rw [zero_mul, Finset.sum_mul]
    have hterm : ∀ t : Fin L,
        (M t • taylorRelation u (a t) (b t)) w * u w =
          (if w = a (next t) then P else 0) - (if w = a t then P else 0) := fun t ↦ by
      have hne : a t ≠ a (next t) := by rw [← hb_eq t]; exact (hadj t).ne
      rw [hb_eq t, Pi.smul_apply, smul_eq_mul, mul_assoc]
      by_cases hwa : w = a t
      · subst hwa
        simp only [hne, ↓reduceIte, zero_sub, taylorRelation_apply_fst _ hne, neg_mul,
          taylorCoeff_mul_eq_monicLcm hu, mul_neg]
        rw [← hb_eq t]; exact congrArg Neg.neg (hM_mul t)
      · by_cases hwb : w = a (next t)
        · subst hwb
          simp only [hwa, ↓reduceIte, sub_zero, taylorRelation_apply_snd _ hne,
            taylorCoeff_mul_eq_monicLcm hu]
          rw [hmonicLcm_comm, ← hb_eq t]; exact hM_mul t
        · simp only [hwa, hwb, ↓reduceIte, sub_self,
            taylorRelation_apply_of_ne _ hwa hwb, zero_mul, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp next (fun t ↦ if w = a t then P else 0), sub_self]
  have hli_comp := (isHilbertBurchTaylorRows_iff.mp hHB).2.1.comp idx hidx_inj
  have hzero := Fintype.linearIndependent_iff.mp hli_comp (fun t ↦ M t * ε t) hsum0 ⟨0, hL_pos⟩
  exact mul_ne_zero (hM_ne ⟨0, hL_pos⟩) (hε0 ⟨0, hL_pos⟩) hzero

private lemma edges_sym2_injective_of_isHilbertBurchTaylorRows {V σ R : Type*} [CommRing R]
    [IsDomain R] [Fintype V] {u : V → MvPolynomial σ R}
    {m : ℕ} {edges : Fin m → V × V} (hHB : IsHilbertBurchTaylorRows u edges) :
    Function.Injective (fun k : Fin m ↦ s((edges k).1, (edges k).2)) := by
  classical
  have hli := (isHilbertBurchTaylorRows_iff.mp hHB).2.1
  intro k₁ k₂ heq
  by_contra hne
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne (hli.injective (by rw [h1, h2]))
  · have hr : taylorRelation u (edges k₁).1 (edges k₁).2 =
        -taylorRelation u (edges k₂).1 (edges k₂).2 := by rw [h1, h2, taylorRelation_symm]
    let c : Fin m → MvPolynomial σ R := fun k ↦ if k = k₁ then 1 else if k = k₂ then 1 else 0
    have hsum : ∑ k : Fin m, c k • taylorRelation u (edges k).1 (edges k).2 = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ {k₁, k₂})]
      · rw [Finset.sum_pair hne]; simp [c, Ne.symm hne, hr]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [c, hk.1, hk.2]
    have hc0 := Fintype.linearIndependent_iff.mp hli c hsum k₁
    simp [c] at hc0

private lemma edgeSet_graphOfEdges {V : Type*} {m : ℕ} {edges : Fin m → V × V}
    (hne : ∀ k : Fin m, (edges k).1 ≠ (edges k).2) :
    (graphOfEdges edges).edgeSet = Set.range (fun k : Fin m ↦ s((edges k).1, (edges k).2)) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, graphOfEdges_adj, Set.mem_range]
    exact ⟨fun ⟨_, k, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨fun hxy ↦ by
      subst hxy
      rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne k (h1.trans h2.symm)
      · exact hne k (h1.trans h2.symm), k, hk⟩⟩

/-- Every relation graph in `relationTreesOfIndexing u` for a Cohen–Macaulay monomial ideal of
codimension `2` is a tree. -/
theorem isTree_of_mem_relationTreesOfIndexing {σ K V : Type*} [Field K] [Finite σ] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u)
    {Γ : SimpleGraph V} (hΓ : Γ ∈ relationTreesOfIndexing u) :
    Γ.IsTree := by
  obtain ⟨m, edges, hHB, rfl⟩ := mem_relationTreesOfIndexing_iff.mp hΓ
  have hacyc := isAcyclic_of_isHilbertBurchTaylorRows
    (isMinimalMonomialGenIndexing_iff.mp hu).2.1 hHB
  have hcard_m := isHilbertBurchTaylorRows_card_eq hCM hu hHB
  have hinj := edges_sym2_injective_of_isHilbertBurchTaylorRows hHB
  have hncard : (graphOfEdges edges).edgeSet.ncard = m := by
    rw [edgeSet_graphOfEdges (isHilbertBurchTaylorRows_iff.mp hHB).1,
      Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
  exact ⟨hacyc, by rw [hncard, Nat.card_eq_fintype_card, hcard_m]⟩

/-- Every relation graph in `relationTrees I` for a Cohen–Macaulay monomial ideal of codimension `2`
is a tree. -/
theorem isTree_of_mem_relationTrees {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {Γ : SimpleGraph (MinimalGenerators I)} (hΓ : Γ ∈ relationTrees I) :
    Γ.IsTree :=
  isTree_of_mem_relationTreesOfIndexing hCM (isMinimalMonomialGenIndexing_canonicalMinimalGen I)
    (relationTrees_def I ▸ hΓ)

/-- Every Cohen–Macaulay monomial ideal of codimension `2` admits at least one relation tree on any
minimal monomial generator indexing `u`. -/
theorem nonempty_relationTreesOfIndexing {σ K V : Type*} [Field K] [Finite σ] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u) :
    (relationTreesOfIndexing u).Nonempty := by
  obtain ⟨edges, hHB⟩ := exists_hilbertBurchTaylorRows_of_finrank hCM hu
  exact ⟨graphOfEdges edges, mem_relationTreesOfIndexing_iff.mpr ⟨_, edges, hHB, rfl⟩⟩

/-- Every Cohen–Macaulay monomial ideal of codimension `2` has nonempty relation-tree set
`relationTrees I`. -/
theorem nonempty_relationTrees {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    (relationTrees I).Nonempty := by
  rw [relationTrees_def]
  exact nonempty_relationTreesOfIndexing hCM (isMinimalMonomialGenIndexing_canonicalMinimalGen I)

/-- The 5-vertex disconnected graph `C₃ ⊔ K₂` on `Fin 5` with edges `{0, 1}`, `{1, 2}`, `{2, 0}`,
and `{3, 4}`. -/
def finFiveTriUnionEdge : SimpleGraph (Fin 5) where
  Adj u v := (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨h3, h4⟩ | ⟨h4, h3⟩
    · exact hne rfl
    · exact absurd (h3.symm.trans h4) (by decide)
    · exact absurd (h4.symm.trans h3) (by decide)⟩

@[simp]
theorem finFiveTriUnionEdge_adj (u v : Fin 5) :
    finFiveTriUnionEdge.Adj u v ↔
      (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by rfl

/-- Decidability of adjacency on `finFiveTriUnionEdge`. -/
instance instDecidableRelFinFiveTriUnionEdgeAdj : DecidableRel finFiveTriUnionEdge.Adj :=
  fun u v ↦ decidable_of_iff _ (finFiveTriUnionEdge_adj u v).symm

/-- `finFiveTriUnionEdge` has `5` vertices, `4` edges, and no isolated vertex, yet is not a tree. -/
theorem finFive_triUnionEdge_not_isTree :
    Fintype.card (Fin 5) = 5 ∧
      finFiveTriUnionEdge.edgeFinset.card = 4 ∧
      (∀ v : Fin 5, ∃ w : Fin 5, finFiveTriUnionEdge.Adj v w) ∧
      ¬ finFiveTriUnionEdge.IsTree := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro v
    fin_cases v
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨4, by simp⟩
    · exact ⟨3, by simp⟩
  · intro htree
    obtain ⟨w⟩ := htree.connected 0 3
    have hstay : ∀ {u v : Fin 5}, finFiveTriUnionEdge.Walk u v → u.1 < 3 → v.1 < 3 := by
      intro u v p hu
      induction p with
      | nil => exact hu
      | @cons a b _ hab _ ih =>
        rcases (finFiveTriUnionEdge_adj a b).mp hab with ⟨_, hb, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ih hb
        · exact absurd hu (by decide)
        · exact absurd hu (by decide)
    exact absurd (hstay w (by decide)) (by decide)

end TreehoodAndErratum

/-! ### 3. Matroid property (Proposition 2.4) and `𝒯(I) ⊆ 𝒯(G(I))` -/

section MatroidAndSpanningTrees

private lemma linearIndependent_of_eq_or_neg {K W ι : Type*} [Field K] [AddCommGroup W]
    [Module K W] {f g : ι → W} (hfg : ∀ i, g i = f i ∨ g i = -f i)
    (hf : LinearIndependent K f) : LinearIndependent K g := by
  classical
  have hunit : ∀ i : ι, ∃ u : Kˣ, g i = u • f i := fun i ↦ by
    rcases hfg i with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose u hu using hunit
  have heq : g = fun i ↦ (u i : K) • f i := funext hu
  rw [heq]
  exact hf.units_smul u

private noncomputable def pairTaylorVec {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) (e : Sym2 V) : syzygyQuot u :=
  taylorRelationQuot u e.out.1 e.out.2

private lemma sym2_mk_out {V : Type*} (e : Sym2 V) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

private lemma pairTaylorVec_eq_or_neg {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} (hu : ∀ i, IsMonicMonomial (u i)) (i j : V) :
    pairTaylorVec u s(i, j) = taylorRelationQuot u i j ∨
      pairTaylorVec u s(i, j) = -taylorRelationQuot u i j := by
  rcases Sym2.eq_iff.mp (sym2_mk_out s(i, j)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (by rw [pairTaylorVec, h1, h2])
  · exact Or.inr (by rw [pairTaylorVec, h1, h2, taylorRelationQuot_symm hu])

/-- For any minimal monomial generator indexing `u` of a Cohen–Macaulay monomial ideal `I` of
codimension `2`, there is a `K`-representable matroid on `(taylorGraphOfIndexing u).edgeSet` whose
bases are precisely the edge sets of relation trees in `relationTreesOfIndexing u`. -/
theorem relationTreesOfIndexing_matroid {σ K V : Type*} [Field K] [Finite σ] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u) :
    ∃ M : Matroid (Sym2 V),
      M.E = (taylorGraphOfIndexing u).edgeSet ∧
      M.IsRepresentableOver K ∧
      ∀ B : Set (Sym2 V), M.IsBase B ↔ ∃ Γ ∈ relationTreesOfIndexing u, Γ.edgeSet = B := by
  classical
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  have _ : Module.Finite K (syzygyQuot u) := finite_syzygyQuot hu_mon
  have hdim := finrank_syzygyQuot_add_one hCM hu
  let E : Set (Sym2 V) := (taylorGraphOfIndexing u).edgeSet
  let v : Sym2 V → syzygyQuot u := pairTaylorVec u
  let M : Matroid (Sym2 V) := Matroid.vectorMatroid K v E
  refine ⟨M, rfl, Matroid.vectorMatroid_isRepresentableOver K v E, fun B ↦ ?_⟩
  have htree_indep : ∀ Γ ∈ relationTreesOfIndexing u,
      M.Indep Γ.edgeSet ∧ Γ.edgeSet.ncard = Module.finrank K (syzygyQuot u) := fun Γ hΓ ↦ by
    obtain ⟨m, edges, hHB, rfl⟩ := mem_relationTreesOfIndexing_iff.mp hΓ
    have hcrit := (isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot hCM hu).mp hHB
    have hm_dim : m = Module.finrank K (syzygyQuot u) := by omega
    have hinj := edges_sym2_injective_of_isHilbertBurchTaylorRows hHB
    have hne := (isHilbertBurchTaylorRows_iff.mp hHB).1
    have hsub : (graphOfEdges edges).edgeSet ⊆ E := fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he ⊢
        exact (taylorGraphOfIndexing_adj u x y).mpr ⟨graphOfEdges edges, hΓ, he⟩
    have hli_v : LinearIndependent K (fun k : Fin m ↦ v s((edges k).1, (edges k).2)) :=
      linearIndependent_of_eq_or_neg
        (fun k ↦ pairTaylorVec_eq_or_neg hu_mon (edges k).1 (edges k).2) hcrit.2.2
    have hli_on : LinearIndepOn K v (graphOfEdges edges).edgeSet := by
      rw [edgeSet_graphOfEdges hne]
      let eqv : Fin m ≃ Set.range (fun k : Fin m ↦ s((edges k).1, (edges k).2)) :=
        Equiv.ofInjective _ hinj
      have hcomp : (fun x : Set.range (fun k : Fin m ↦ s((edges k).1, (edges k).2)) ↦ v x.1) =
          (fun k : Fin m ↦ v s((edges k).1, (edges k).2)) ∘ eqv.symm := by
        funext ⟨e, k, hk⟩
        have hsym : eqv.symm ⟨e, k, hk⟩ = k := eqv.symm_apply_eq.mpr (Subtype.ext hk.symm)
        dsimp only [Function.comp_apply]
        rw [hsym]
        exact congrArg v hk.symm
      change LinearIndependent K (fun x : Set.range _ ↦ v x.1)
      rw [hcomp]
      exact hli_v.comp eqv.symm eqv.symm.injective
    have hncard : (graphOfEdges edges).edgeSet.ncard = Module.finrank K (syzygyQuot u) := by
      rw [edgeSet_graphOfEdges hne, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
        Fintype.card_fin, hm_dim]
    exact ⟨(Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K)).mpr ⟨hsub, hli_on⟩, hncard⟩
  have hspan_E : Submodule.span K (v '' E) = ⊤ := by
    obtain ⟨Γ₀, hΓ₀⟩ := nonempty_relationTreesOfIndexing hCM hu
    obtain ⟨hI₀, hcard₀⟩ := htree_indep Γ₀ hΓ₀
    obtain ⟨hsub₀, hli₀⟩ := (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K)).mp hI₀
    let _ : Fintype Γ₀.edgeSet := (Set.toFinite _).fintype
    have hr : v '' Γ₀.edgeSet = Set.range (fun x : Γ₀.edgeSet ↦ v x.1) := by ext y; simp
    have hcard_coe : Fintype.card Γ₀.edgeSet = Module.finrank K (syzygyQuot u) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard₀]
    have htop₀ : Submodule.span K (v '' Γ₀.edgeSet) = ⊤ := by
      rw [hr]
      exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli₀, hcard_coe])
    rw [eq_top_iff, ← htop₀]
    exact Submodule.span_mono (Set.image_mono hsub₀)
  have hindep_ncard_le : ∀ {X : Set (Sym2 V)}, M.Indep X →
      X.ncard ≤ Module.finrank K (syzygyQuot u) := fun {X} hX ↦ by
    obtain ⟨_, hliX⟩ := (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K)).mp hX
    let _ : Fintype X := (Set.toFinite X).fintype
    have hle := hliX.fintype_card_le_finrank
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
  constructor
  · intro hB
    obtain ⟨hsub, hli⟩ := (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K)).mp hB.indep
    have hspan_B : Submodule.span K (v '' B) = ⊤ := by
      by_contra hne
      have hnotle : ¬ (v '' E ⊆ (Submodule.span K (v '' B) : Set (syzygyQuot u))) := fun hle ↦
        hne (eq_top_iff.mpr (hspan_E ▸ Submodule.span_le.mpr hle))
      rw [Set.not_subset] at hnotle
      obtain ⟨_, ⟨e, heE, rfl⟩, he_not⟩ := hnotle
      have heB : e ∉ B := fun h ↦ he_not (Submodule.subset_span ⟨e, h, rfl⟩)
      have hind_ins : M.Indep (insert e B) :=
        (Matroid.vectorMatroid_indep_iff_linearIndepOn (K := K)).mpr
          ⟨Set.insert_subset heE hsub, (linearIndepOn_insert heB).mpr ⟨hli, he_not⟩⟩
      obtain ⟨B', hB', hsub'⟩ := hind_ins.exists_isBase_superset
      have hBeq : B = B' := hB.eq_of_subset_isBase hB' ((Set.subset_insert e B).trans hsub')
      exact heB (hBeq ▸ hsub' (Set.mem_insert e B))
    let _ : Fintype B := (Set.toFinite B).fintype
    let bB : Module.Basis B K (syzygyQuot u) :=
      Module.Basis.mk hli (by
        have hr : Set.range (fun x : B ↦ v x.1) = v '' B := by ext y; simp
        rw [hr, hspan_B])
    let m := Module.finrank K (syzygyQuot u)
    let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bB).symm).symm
    let edges : Fin m → V × V := fun k ↦ (eB k : Sym2 V).out
    have hedges_ne : ∀ k : Fin m, (edges k).1 ≠ (edges k).2 := fun k heq ↦ by
      have hnd : ¬ (eB k : Sym2 V).IsDiag :=
        (taylorGraphOfIndexing u).not_isDiag_of_mem_edgeSet (hsub (eB k).2)
      apply hnd
      rw [← sym2_mk_out (eB k : Sym2 V), heq]
      exact Sym2.mk_isDiag_iff.mpr rfl
    have hHB : IsHilbertBurchTaylorRows u edges :=
      (isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot hCM hu).mpr
        ⟨hedges_ne, hdim, hli.comp eB eB.injective⟩
    refine ⟨graphOfEdges edges, mem_relationTreesOfIndexing_iff.mpr ⟨m, edges, hHB, rfl⟩, ?_⟩
    rw [edgeSet_graphOfEdges hedges_ne]
    ext e
    simp only [Set.mem_range, edges, sym2_mk_out]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (eB k).2, fun heB ↦ ⟨eB.symm ⟨e, heB⟩, by simp⟩⟩
  · rintro ⟨Γ, hΓ, rfl⟩
    obtain ⟨hI, hcard⟩ := htree_indep Γ hΓ
    obtain ⟨B', hB', hsub'⟩ := hI.exists_isBase_superset
    have heq : Γ.edgeSet = B' :=
      Set.eq_of_subset_of_ncard_le hsub' (hcard ▸ hindep_ncard_le hB'.indep) (Set.toFinite B')
    rwa [heq]

/-- For any Cohen–Macaulay monomial ideal `I` of codimension `2`, there exists a `K`-representable
matroid on `(taylorGraph I).edgeSet` whose bases are precisely the edge sets of relation trees in
`relationTrees I`. -/
theorem relationTrees_matroid {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    ∃ M : Matroid (Sym2 (MinimalGenerators I)),
      M.E = (taylorGraph I).edgeSet ∧
      M.IsRepresentableOver K ∧
      ∀ B : Set (Sym2 (MinimalGenerators I)),
        M.IsBase B ↔ ∃ Γ ∈ relationTrees I, Γ.edgeSet = B := by
  rw [taylorGraph_def, relationTrees_def]
  exact relationTreesOfIndexing_matroid hCM (isMinimalMonomialGenIndexing_canonicalMinimalGen I)

/-- Every relation tree in `relationTrees I` has `Fintype.card (MinimalGenerators I) - 1` edges,
and `relationTrees I` satisfies the matroid basis exchange property. -/
theorem relationTrees_card_and_exchange {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    (∀ Γ ∈ relationTrees I, Γ.edgeSet.ncard = Fintype.card (MinimalGenerators I) - 1) ∧
      ∀ Γ₁ ∈ relationTrees I, ∀ Γ₂ ∈ relationTrees I,
        ∀ e₁ ∈ Γ₁.edgeSet \ Γ₂.edgeSet,
          ∃ e₂ ∈ Γ₂.edgeSet \ Γ₁.edgeSet,
            ∃ Γ' ∈ relationTrees I, Γ'.edgeSet = (Γ₁.edgeSet \ {e₁}) ∪ {e₂} := by
  obtain ⟨M, _, _, hB⟩ := relationTrees_matroid hCM
  refine ⟨fun Γ hΓ ↦ ?_, fun Γ₁ hΓ₁ Γ₂ hΓ₂ e₁ he₁ ↦ ?_⟩
  · have hcard := (isTree_of_mem_relationTrees hCM hΓ).ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  · obtain ⟨e₂, he₂, hB'⟩ :=
      ((hB _).mpr ⟨Γ₁, hΓ₁, rfl⟩).exchange ((hB _).mpr ⟨Γ₂, hΓ₂, rfl⟩) he₁
    obtain ⟨Γ', hΓ', hΓ'eq⟩ := (hB _).mp hB'
    exact ⟨e₂, he₂, Γ', hΓ', by rw [hΓ'eq, Set.union_singleton]⟩

/-- Every relation tree of an indexing `u` is a spanning tree of `taylorGraphOfIndexing u`. -/
theorem relationTreesOfIndexing_subset_spanningTreeGraphs {σ K V : Type*} [Field K] [Finite σ]
    [Fintype V] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u) :
    relationTreesOfIndexing u ⊆ spanningTreeGraphs (taylorGraphOfIndexing u) := fun Γ hΓ ↦
  mem_spanningTreeGraphs_iff.mpr
    ⟨by rw [taylorGraphOfIndexing_def]; exact le_biSup (fun Γ' ↦ Γ') hΓ,
      isTree_of_mem_relationTreesOfIndexing hCM hu hΓ⟩

/-- Every relation tree of `I` is a spanning tree of the Taylor graph `taylorGraph I`. -/
theorem relationTrees_subset_spanningTreeGraphs {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I) :
    relationTrees I ⊆ spanningTreeGraphs (taylorGraph I) := by
  rw [relationTrees_def, taylorGraph_def]
  exact relationTreesOfIndexing_subset_spanningTreeGraphs hCM
    (isMinimalMonomialGenIndexing_canonicalMinimalGen I)

end MatroidAndSpanningTrees

end Papers.arxiv_0804_0475
