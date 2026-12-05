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
public import Papers.arxiv_0804_0475.RelationTrees
public import Papers.arxiv_0804_0475.TaylorSyzygies

import PaperLib.RingTheory.CohenMacaulay.HomogeneousSpecialization
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Algebra.Module.GradedModule.DirectSum
import TauCeti.Algebra.Module.GradedModule.Generated
import TauCeti.Algebra.Module.GradedModule.HomogeneousPart
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.Module.GradedModule.Nakayama
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.Module.GradedModule.Shift

/-!
# Relation Trees of Ideals with Linear Resolution

This module formalizes Section 2 (Theorem 2.5 and its supporting linear-syzygy
and Taylor-graph characterizations) of Muhammad Naeem, *Cohen-Macaulay monomial ideals of
codimension 2* (`arXiv:0804.0475v1`), under standard Lean axioms:

1. **Linear Taylor pairs (`IsLinearTaylorPair`)**: pairs `(i, j)` of distinct generator indices
   whose Taylor coefficients `taylorCoeff u i j` and `taylorCoeff u j i` both have degree `1`,
   hence are distinct single indeterminates `MvPolynomial.X s` and `MvPolynomial.X t`.
2. **Degree constancy and linear syzygies under `HasLinearResolution`**: every minimal monomial
   generator of a Cohen–Macaulay codimension-2 monomial ideal with a linear resolution has the
   same degree `d` (`exists_degree_eq_of_hasLinearResolution`); by a graded Schanuel retraction,
   the quotient map `syzygyQuotMk u` restricts to a `K`-linear isomorphism
   `linearSyzygyEquivSyzygyQuot : linearSyzygySpace u ≃ₗ[K] syzygyQuot u`, non-linear Taylor
   relations vanish in `syzygyQuot u`, and linear Taylor relations span `linearSyzygySpace u`
   over `K` and `syzygyModule u` over `MvPolynomial σ K`.
3. **Hilbert–Burch criterion and Taylor graph edges**: under `HasLinearResolution`, a tuple of
   pairs defines a Hilbert–Burch matrix of Taylor relations iff it has length `|V| - 1`, consists
   of linear Taylor pairs, and is `K`-linearly independent
   (`isHilbertBurchTaylorRows_iff_linear_and_linearIndependent_K`); the edges of the Taylor graph
   `taylorGraphOfIndexing u` are precisely the linear Taylor pairs
   (`taylorGraphOfIndexing_adj_iff_isLinearTaylorPair`). We also characterize two-supported
   linear syzygies (`isLinearTaylorPair_of_linear_syzygy_two_support`).
4. **Leaf-peeling `K`-linear independence and Theorem 2.5**: the Taylor relations along the edges
   of any tree are `K`-linearly independent (`linearIndependent_K_taylorRelation_of_isTree`),
   yielding Theorem 2.5 (`relationTrees_eq_spanningTreeGraphs_of_hasLinearResolution`):
   `𝒯(I) = 𝒯(G(I))`.

## Main declarations

* `Papers.arxiv_0804_0475.IsLinearTaylorPair`
* `Papers.arxiv_0804_0475.linearSyzygySpace`
* `Papers.arxiv_0804_0475.exists_degree_eq_of_hasLinearResolution`
* `Papers.arxiv_0804_0475.linearSyzygyEquivSyzygyQuot`
* `Papers.arxiv_0804_0475.linear_syzygy_of_hasLinearResolution`
* `Papers.arxiv_0804_0475.linearTaylorRelation_span_linearSyzygySpace`
* `Papers.arxiv_0804_0475.isLinearTaylorPair_of_linear_syzygy_two_support`
* `Papers.arxiv_0804_0475.isHilbertBurchTaylorRows_iff_linear_and_linearIndependent_K`
* `Papers.arxiv_0804_0475.taylorGraphOfIndexing_adj_iff_isLinearTaylorPair`
* `Papers.arxiv_0804_0475.linearIndependent_K_taylorRelation_of_isTree`
* `Papers.arxiv_0804_0475.relationTreesOfIndexing_eq_spanningTreeGraphs_of_hasLinearResolution`
* `Papers.arxiv_0804_0475.relationTrees_eq_spanningTreeGraphs_of_hasLinearResolution`

## Source correspondence

* Section 2 (`main.tex` lines 861–939, Theorem 2.5):
  `exists_degree_eq_of_hasLinearResolution`, `linearSyzygyEquivSyzygyQuot`,
  `isHilbertBurchTaylorRows_iff_linear_and_linearIndependent_K`,
  `taylorGraphOfIndexing_adj_iff_isLinearTaylorPair`,
  `linearIndependent_K_taylorRelation_of_isTree`,
  `relationTreesOfIndexing_eq_spanningTreeGraphs_of_hasLinearResolution`,
  `relationTrees_eq_spanningTreeGraphs_of_hasLinearResolution`.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_0804_0475

/-! ### 1. Linear Taylor pairs and degree-1 syzygies -/

section LinearTaylorPairs

/-- Predicate stating that `(i, j)` is a linear Taylor pair for `u`: `i ≠ j` and both Taylor
coefficients `taylorCoeff u i j` and `taylorCoeff u j i` have exponent degree `1`. -/
def IsLinearTaylorPair {V σ R : Type*} [CommSemiring R]
    (u : V → MvPolynomial σ R) (i j : V) : Prop :=
  i ≠ j ∧ (monicExponent (taylorCoeff u i j)).degree = 1 ∧
    (monicExponent (taylorCoeff u j i)).degree = 1

/-- Definitional unfolding of `IsLinearTaylorPair`. -/
theorem isLinearTaylorPair_def {V σ R : Type*} [CommSemiring R]
    (u : V → MvPolynomial σ R) (i j : V) :
    IsLinearTaylorPair u i j =
      (i ≠ j ∧ (monicExponent (taylorCoeff u i j)).degree = 1 ∧
        (monicExponent (taylorCoeff u j i)).degree = 1) := by rfl

@[simp]
theorem isLinearTaylorPair_iff {V σ R : Type*} [CommSemiring R]
    {u : V → MvPolynomial σ R} {i j : V} :
    IsLinearTaylorPair u i j ↔
      i ≠ j ∧ (monicExponent (taylorCoeff u i j)).degree = 1 ∧
        (monicExponent (taylorCoeff u j i)).degree = 1 := by rfl

/-- `IsLinearTaylorPair` is symmetric in `i` and `j`. -/
theorem IsLinearTaylorPair.symm {V σ R : Type*} [CommSemiring R]
    {u : V → MvPolynomial σ R} {i j : V} (h : IsLinearTaylorPair u i j) :
    IsLinearTaylorPair u j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private lemma finsupp_eq_single_one_of_degree_eq_one {σ : Type*} {α : σ →₀ ℕ}
    (hα : α.degree = 1) : ∃ s : σ, α = Finsupp.single s 1 := by
  have hsum : ∑ s ∈ α.support, α s = 1 := by simpa [Finsupp.degree_apply] using hα
  have hne : α.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    omega
  have hcard_le : α.support.card ≤ 1 := by
    calc α.support.card = ∑ _ ∈ α.support, 1 := by simp
      _ ≤ ∑ s ∈ α.support, α s :=
        Finset.sum_le_sum fun s hs ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
      _ = 1 := hsum
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le (Finset.Nonempty.card_pos hne))
  have hval : α s = 1 := by rwa [hs, Finset.sum_singleton] at hsum
  refine ⟨s, Finsupp.ext fun x ↦ ?_⟩
  by_cases hxs : x = s
  · subst hxs; simp [hval]
  · have hxnot : x ∉ α.support := by rw [hs]; simp [hxs]
    rw [Finsupp.notMem_support_iff.mp hxnot, Finsupp.single_eq_of_ne hxs]

/-- Every Taylor coefficient is nonzero over a nontrivial semiring. -/
theorem taylorCoeff_ne_zero {V σ R : Type*} [CommSemiring R] [Nontrivial R]
    (u : V → MvPolynomial σ R) (i j : V) :
    taylorCoeff u i j ≠ 0 := by
  rw [taylorCoeff_def]
  exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero

/-- For distinct indices `i ≠ j`, `taylorRelation u i j` is nonzero over a nontrivial ring. -/
theorem taylorRelation_ne_zero_of_ne {V σ R : Type*} [CommRing R] [Nontrivial R]
    (u : V → MvPolynomial σ R) {i j : V} (hij : i ≠ j) :
    taylorRelation u i j ≠ 0 := by
  intro h0
  have hj := congrFun h0 j
  rw [taylorRelation_apply_snd _ hij, Pi.zero_apply] at hj
  exact taylorCoeff_ne_zero u j i hj

/-- For a linear Taylor pair `(i, j)`, `taylorCoeff u i j` equals `MvPolynomial.X s` for a unique
variable `s : σ`. -/
theorem exists_unique_X_eq_taylorCoeff {V σ R : Type*} [CommSemiring R] [Nontrivial R]
    {u : V → MvPolynomial σ R} {i j : V} (h : IsLinearTaylorPair u i j) :
    ∃! s : σ, taylorCoeff u i j = MvPolynomial.X s := by
  have hdeg : (monicExponent (u j) - monicExponent (u i)).degree = 1 := by
    simpa [taylorCoeff_def] using h.2.1
  obtain ⟨s, hs⟩ := finsupp_eq_single_one_of_degree_eq_one hdeg
  have hX : ∀ a : σ, (MvPolynomial.X a : MvPolynomial σ R) =
      MvPolynomial.monomial (Finsupp.single a 1) 1 := fun _ ↦ rfl
  refine ⟨s, by dsimp only; rw [taylorCoeff_def, hs, hX], fun t ht ↦ ?_⟩
  have heq : MvPolynomial.monomial (Finsupp.single t 1) (1 : R) =
      MvPolynomial.monomial (Finsupp.single s 1) 1 := by
    rw [← hX, ← hX, ← ht, taylorCoeff_def, hs, hX]
  have hsingle := (MvPolynomial.monomial_left_inj (one_ne_zero : (1 : R) ≠ 0)).mp heq
  have hval := congrArg (fun f : σ →₀ ℕ ↦ f t) hsingle
  by_contra hts
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hts] at hval
  exact Nat.one_ne_zero hval

/-- For a linear Taylor pair `(i, j)` over a nontrivial semiring, `taylorCoeff u i j = X s` and
`taylorCoeff u j i = X t` for distinct variables `s ≠ t`. -/
theorem exists_X_pair_of_isLinearTaylorPair {V σ R : Type*} [CommSemiring R] [Nontrivial R]
    {u : V → MvPolynomial σ R} {i j : V} (h : IsLinearTaylorPair u i j) :
    ∃ s t : σ, s ≠ t ∧ taylorCoeff u i j = MvPolynomial.X s ∧
      taylorCoeff u j i = MvPolynomial.X t := by
  obtain ⟨s, hs, _⟩ := exists_unique_X_eq_taylorCoeff h
  obtain ⟨t, ht, _⟩ := exists_unique_X_eq_taylorCoeff h.symm
  refine ⟨s, t, ?_, hs, ht⟩
  intro hst
  subst hst
  have hX : (MvPolynomial.X s : MvPolynomial σ R) =
      MvPolynomial.monomial (Finsupp.single s 1) 1 := rfl
  have h1 : monicExponent (u j) - monicExponent (u i) = Finsupp.single s 1 :=
    (MvPolynomial.monomial_left_inj (one_ne_zero : (1 : R) ≠ 0)).mp
      (by rw [← hX, ← hs, taylorCoeff_def])
  have h2 : monicExponent (u i) - monicExponent (u j) = Finsupp.single s 1 :=
    (MvPolynomial.monomial_left_inj (one_ne_zero : (1 : R) ≠ 0)).mp
      (by rw [← hX, ← ht, taylorCoeff_def])
  have hv1 : monicExponent (u j) s - monicExponent (u i) s = 1 := by
    simpa [Finsupp.tsub_apply] using congrArg (fun f : σ →₀ ℕ ↦ f s) h1
  have hv2 : monicExponent (u i) s - monicExponent (u j) s = 1 := by
    simpa [Finsupp.tsub_apply] using congrArg (fun f : σ →₀ ℕ ↦ f s) h2
  omega

/-- The `K`-vector space of linear syzygies of `u`: elements `f ∈ syzygyModule u` all of whose
entries are homogeneous polynomials of degree `1`. -/
noncomputable def linearSyzygySpace {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) : Submodule K (V → MvPolynomial σ K) where
  carrier := {f : V → MvPolynomial σ K |
    f ∈ syzygyModule u ∧ ∀ i : V, f i ∈ TauCeti.mvPolynomialGrade σ K 1}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ Submodule.zero_mem _⟩
  add_mem' := fun ha hb ↦ ⟨Submodule.add_mem _ ha.1 hb.1,
    fun i ↦ Submodule.add_mem _ (ha.2 i) (hb.2 i)⟩
  smul_mem' := fun c _ hf ↦
    ⟨by
      rw [← algebraMap_smul (MvPolynomial σ K) c]
      exact Submodule.smul_mem _ _ hf.1,
     fun i ↦ Submodule.smul_mem _ c (hf.2 i)⟩

@[simp]
theorem mem_linearSyzygySpace_iff {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} {f : V → MvPolynomial σ K} :
    f ∈ linearSyzygySpace u ↔
      f ∈ syzygyModule u ∧ ∀ i : V, f i ∈ TauCeti.mvPolynomialGrade σ K 1 := by rfl

/-- Every linear Taylor pair gives a linear syzygy in `linearSyzygySpace u`. -/
theorem taylorRelation_mem_linearSyzygySpace {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} (hu : ∀ k, IsMonicMonomial (u k)) {i j : V}
    (h : IsLinearTaylorPair u i j) :
    taylorRelation u i j ∈ linearSyzygySpace u := by
  refine (mem_linearSyzygySpace_iff).mpr ⟨taylorRelation_mem_syzygyModule hu i j, fun l ↦ ?_⟩
  obtain ⟨s, t, _, hs, ht⟩ := exists_X_pair_of_isLinearTaylorPair h
  have hX_mem : ∀ a : σ, (MvPolynomial.X a : MvPolynomial σ K) ∈ TauCeti.mvPolynomialGrade σ K 1 :=
    fun a ↦ by
      have hX : (MvPolynomial.X a : MvPolynomial σ K) =
          MvPolynomial.monomial (Finsupp.single a 1) 1 := rfl
      have hm := TauCeti.monomial_mem_mvPolynomialGrade σ K (Finsupp.single a 1) 1
      rw [hX]
      simpa [Finsupp.degree_single] using hm
  by_cases hli : l = i
  · subst hli
    rw [taylorRelation_apply_fst _ h.1, hs]
    exact Submodule.neg_mem _ (hX_mem s)
  · by_cases hlj : l = j
    · subst hlj
      rw [taylorRelation_apply_snd _ h.1, ht]
      exact hX_mem t
    · rw [taylorRelation_apply_of_ne _ hli hlj]
      exact Submodule.zero_mem _

/-- Canonical `K`-linear map from `linearSyzygySpace u` to `syzygyQuot u` induced by
`syzygyQuotMk u`. -/
noncomputable def linearSyzygyToSyzygyQuot {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) :
    linearSyzygySpace u →ₗ[K] syzygyQuot u where
  toFun f := syzygyQuotMk u ⟨f.1, (mem_linearSyzygySpace_iff.mp f.2).1⟩
  map_add' f g := by
    have hadd : (⟨(f + g).1, (mem_linearSyzygySpace_iff.mp (f + g).2).1⟩ : syzygyModule u) =
        ⟨f.1, (mem_linearSyzygySpace_iff.mp f.2).1⟩ +
        ⟨g.1, (mem_linearSyzygySpace_iff.mp g.2).1⟩ := rfl
    rw [hadd, map_add]
  map_smul' c f := by
    have hsmul : (⟨(c • f).1, (mem_linearSyzygySpace_iff.mp (c • f).2).1⟩ : syzygyModule u) =
        (MvPolynomial.C c : MvPolynomial σ K) •
          (⟨f.1, (mem_linearSyzygySpace_iff.mp f.2).1⟩ : syzygyModule u) := by
      apply Subtype.ext; funext i; simp [MvPolynomial.C_mul']
    change syzygyQuotMk u ⟨(c • f).1, _⟩ = c • syzygyQuotMk u ⟨f.1, _⟩
    rw [hsmul, syzygyQuotMk_smul, MvPolynomial.constantCoeff_C]

@[simp]
theorem linearSyzygyToSyzygyQuot_apply {V σ K : Type*} [Field K] [Fintype V]
    (u : V → MvPolynomial σ K) (f : linearSyzygySpace u) :
    linearSyzygyToSyzygyQuot u f =
      syzygyQuotMk u ⟨f.1, (mem_linearSyzygySpace_iff.mp f.2).1⟩ := by rfl

/-- Any nonzero linear syzygy supported on two distinct coordinates `{i, j}` of an injective family
of monic monomials forces `(i, j)` to be a linear Taylor pair, and is a nonzero scalar multiple of
`taylorRelation u i j`. -/
theorem isLinearTaylorPair_of_linear_syzygy_two_support {V σ K : Type*} [Field K] [Fintype V]
    {u : V → MvPolynomial σ K} (hu_inj : Function.Injective u)
    (hu_mon : ∀ k, IsMonicMonomial (u k)) {i j : V} (hij : i ≠ j)
    {f : V → MvPolynomial σ K} (hf : f ∈ linearSyzygySpace u) (hf0 : f ≠ 0)
    (hsupp : ∀ l : V, l ≠ i → l ≠ j → f l = 0) :
    IsLinearTaylorPair u i j ∧ ∃ c : K, c ≠ 0 ∧ f = c • taylorRelation u i j := by
  classical
  obtain ⟨hf_syz, hf_deg⟩ := mem_linearSyzygySpace_iff.mp hf
  let α := monicExponent (u i)
  let β := monicExponent (u j)
  have hu_i : u i = MvPolynomial.monomial α 1 := (monomial_monicExponent (hu_mon i)).symm
  have hu_j : u j = MvPolynomial.monomial β 1 := (monomial_monicExponent (hu_mon j)).symm
  have hαβ : α ≠ β := fun h ↦ hij (hu_inj (by rw [hu_i, hu_j, h]))
  have hrel : f i * u i + f j * u j = 0 := by
    have hsum := mem_syzygyModule_iff.mp hf_syz
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}), Finset.sum_pair hij] at hsum
    · exact hsum
    · intro l _ hl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      rw [hsupp l hl.1 hl.2, zero_mul]
  have hfi_ne : f i ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hrel
    have hfj0 : f j = 0 := (mul_eq_zero.mp hrel).resolve_right
      (by rw [hu_j]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero)
    apply hf0; funext l
    by_cases hli : l = i
    · subst hli; exact h0
    · by_cases hlj : l = j
      · subst hlj; exact hfj0
      · exact hsupp l hli hlj
  have hdeg1 : ∀ k : V, (f k).IsHomogeneous 1 := fun k ↦ by
    have h := hf_deg k
    rwa [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, TauCeti.mvPolynomialGrade_natCast,
      MvPolynomial.mem_homogeneousSubmodule] at h
  have hcoeff_mul : ∀ (p : MvPolynomial σ K) (γ δ : σ →₀ ℕ),
      (p * MvPolynomial.monomial δ 1).coeff (γ + δ) = p.coeff γ := fun p γ δ ↦ by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (γ, δ)]
    · simp
    · intro x hx_mem hx
      have hx2 : δ ≠ x.2 := fun h2 ↦ hx (Prod.ext (by
        have hadd : x.1 + x.2 = γ + δ := Finset.mem_antidiagonal.mp hx_mem
        rw [← h2] at hadd; exact add_right_cancel hadd) h2.symm)
      simp [MvPolynomial.coeff_monomial, hx2]
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
  have hsupp_i : ∀ γ ∈ (f i).support, ∃ s t : σ,
      γ = Finsupp.single s 1 ∧ β - α = Finsupp.single s 1 ∧ α - β = Finsupp.single t 1 := by
    intro γ hγ
    have hγ_ne : (f i).coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    obtain ⟨s, rfl⟩ := finsupp_eq_single_one_of_degree_eq_one
      (by by_contra hne; exact hγ_ne ((hdeg1 i).coeff_eq_zero hne))
    have hsum_c := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (Finsupp.single s 1 + α)) hrel
    have hsum_c' : (f i * u i).coeff (Finsupp.single s 1 + α) +
        (f j * u j).coeff (Finsupp.single s 1 + α) = 0 := by
      simpa using hsum_c
    rw [hu_i, hu_j, hcoeff_mul] at hsum_c'
    have hfj_ne : (f j * MvPolynomial.monomial β 1).coeff (Finsupp.single s 1 + α) ≠ 0 :=
      fun hz ↦ hγ_ne (by rwa [hz, add_zero] at hsum_c')
    rw [MvPolynomial.coeff_mul] at hfj_ne
    obtain ⟨⟨δ, ε⟩, hδε_mem, hδε_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hfj_ne
    have hεβ : ε = β := by
      by_contra hne
      exact hδε_ne (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
    subst hεβ
    obtain ⟨t, rfl⟩ := finsupp_eq_single_one_of_degree_eq_one (α := δ)
      (by by_contra hne; exact hδε_ne (by simp [(hdeg1 j).coeff_eq_zero hne]))
    have heq : Finsupp.single t 1 + β = Finsupp.single s 1 + α :=
      Finset.mem_antidiagonal.mp hδε_mem
    have hst : s ≠ t := fun h ↦ hαβ (add_left_cancel (h ▸ heq)).symm
    have hcoord : ∀ x : σ, (β x - α x = (Finsupp.single s 1) x) ∧
        (α x - β x = (Finsupp.single t 1) x) := fun x ↦ by
      have hx := congrArg (fun g : σ →₀ ℕ ↦ g x) heq
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hx ⊢
      by_cases hxs : s = x
      · subst hxs; simp [hst.symm] at hx ⊢; omega
      · by_cases hxt : t = x
        · subst hxt; simp [hst] at hx ⊢; omega
        · simp [hxs, hxt] at hx ⊢; omega
    exact ⟨s, t, rfl, Finsupp.ext fun x ↦ (hcoord x).1, Finsupp.ext fun x ↦ (hcoord x).2⟩
  obtain ⟨γ₀, hγ₀⟩ := MvPolynomial.support_nonempty.mpr hfi_ne
  obtain ⟨s, t, hγ₀_eq, hβα, hαβ_eq⟩ := hsupp_i γ₀ hγ₀
  have hlin : IsLinearTaylorPair u i j := by
    refine ⟨hij, ?_, ?_⟩
    · rw [taylorCoeff_def, monicExponent_monomial_one]; change (β - α).degree = 1
      rw [hβα, Finsupp.degree_single]
    · rw [taylorCoeff_def, monicExponent_monomial_one]; change (α - β).degree = 1
      rw [hαβ_eq, Finsupp.degree_single]
  let c : K := -(f i).coeff γ₀
  refine ⟨hlin, c, neg_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hγ₀), ?_⟩
  have hfi_eq : f i = c • (-taylorCoeff u i j) := by
    apply MvPolynomial.ext; intro δ
    rw [smul_neg, MvPolynomial.coeff_neg, MvPolynomial.coeff_smul, smul_eq_mul, taylorCoeff_def]
    change (f i).coeff δ = -(c * (MvPolynomial.monomial (β - α) (1 : K)).coeff δ)
    rw [hβα, MvPolynomial.coeff_monomial]
    by_cases hδ : Finsupp.single s 1 = δ
    · subst hδ; simp [c, hγ₀_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ, mul_zero, neg_zero]
      by_contra hne
      obtain ⟨_, _, hδs', hβα', _⟩ := hsupp_i δ (MvPolynomial.mem_support_iff.mpr hne)
      exact hδ (hβα.symm.trans (hβα'.trans hδs'.symm))
  have hfj_eq : f j = c • taylorCoeff u j i := by
    have hmul_eq : f j * u j = (c • taylorCoeff u j i) * u j := by
      rw [eq_neg_of_add_eq_zero_right hrel, hfi_eq, smul_neg, neg_mul, neg_neg,
        smul_mul_assoc, smul_mul_assoc, taylorCoeff_mul_eq_monicLcm hu_mon i j,
        taylorCoeff_mul_eq_monicLcm hu_mon j i, hu_i, hu_j, monicLcm_monomial_one,
        monicLcm_monomial_one, sup_comm]
    exact mul_right_cancel₀
      (by rw [hu_j]; exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero) hmul_eq
  funext l; rw [Pi.smul_apply]
  by_cases hli : l = i
  · subst hli; rw [taylorRelation_apply_fst _ hij]; exact hfi_eq
  · by_cases hlj : l = j
    · subst hlj; rw [taylorRelation_apply_snd _ hij]; exact hfj_eq
    · rw [taylorRelation_apply_of_ne _ hli hlj, smul_zero]; exact hsupp l hli hlj

end LinearTaylorPairs

/-! ### 2. Degree constancy and graded Schanuel comparison under `HasLinearResolution` -/

section GradedSchanuelAndLinearSyzygies

private lemma mem_idealOfVars_iff {σ K : Type*} [Field K] {f : MvPolynomial σ K} :
    f ∈ TauCeti.idealOfVars σ K ↔ MvPolynomial.constantCoeff f = 0 := by
  have h : TauCeti.idealOfVars σ K =
      RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K) :=
    (MvPolynomial.ker_constantCoeff_eq_span_range_X σ K).symm
  rw [h, RingHom.mem_ker]

private lemma decompose_mvPolynomialGrade_zero_of_mem_idealOfVars {σ K : Type*} [Field K]
    [GradedAlgebra (TauCeti.mvPolynomialGrade σ K)] {f : MvPolynomial σ K}
    (hf : f ∈ TauCeti.idealOfVars σ K) :
    (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f 0 : MvPolynomial σ K) = 0 := by
  classical
  have hcc : MvPolynomial.constantCoeff f = 0 := mem_idealOfVars_iff.mp hf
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
    · refine hmem0.coeff_eq_zero fun hdeg0 ↦ hd ?_
      ext s
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hs : s ∈ d.support
      · have hle : d s ≤ d.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs
        omega
      · exact Finsupp.notMem_support_iff.mp hs
  · have h0' : DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f 0 = 0 :=
      DFinsupp.notMem_support_iff.mp h0mem
    exact congrArg Subtype.val h0'

private lemma idealOfVars_eq_iSup_pos (σ K : Type*) [Field K] :
    (TauCeti.idealOfVars σ K).restrictScalars K =
      ⨆ (i : ℤ) (_ : 0 < i), TauCeti.mvPolynomialGrade σ K i := by
  classical
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  apply le_antisymm
  · intro f hf
    rw [← DirectSum.sum_support_decompose (TauCeti.mvPolynomialGrade σ K) f]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · have hz : (DirectSum.decompose (TauCeti.mvPolynomialGrade σ K) f p : MvPolynomial σ K) = 0 :=
        (Submodule.eq_bot_iff _).mp (TauCeti.mvPolynomialGrade_of_neg σ K hp) _
          (DirectSum.decompose _ f p).2
      rw [hz]; exact Submodule.zero_mem _
    · rw [decompose_mvPolynomialGrade_zero_of_mem_idealOfVars hf]; exact Submodule.zero_mem _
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
      rw [idealOfVars_eq_iSup_pos]; exact ha
    change a • y ∈ (TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) M)
    exact Submodule.smul_mem_smul ha' Submodule.mem_top
  · intro hx
    change x ∈ (TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) M) at hx
    refine Submodule.smul_induction_on hx
      (fun a ha y _ ↦ ?_) (fun _ _ hy hz ↦ Submodule.add_mem _ hy hz)
    have ha' : a ∈ ⨆ (i : ℤ) (_ : 0 < i), TauCeti.mvPolynomialGrade σ K i := by
      rw [← idealOfVars_eq_iSup_pos]; exact ha
    exact Submodule.smul_mem_smul ha' Submodule.mem_top

private lemma map_mem_smul_top {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {J : Ideal R} (f : M →ₗ[R] N) {x : M}
    (hx : x ∈ J • (⊤ : Submodule R M)) : f x ∈ J • (⊤ : Submodule R N) :=
  Submodule.smul_induction_on (p := fun z ↦ f z ∈ J • (⊤ : Submodule R N)) hx
    (fun a ha y _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul ha Submodule.mem_top)
    (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)

private lemma degree_eq_of_isGeneratedInDegree {σ K V : Type*} [Field K]
    [GradedAlgebra (TauCeti.mvPolynomialGrade σ K)]
    {I : Ideal (MvPolynomial σ K)} (hI_mon : MvPolynomial.IsMonomialIdeal I)
    (hI_hom : I.IsHomogeneous (TauCeti.mvPolynomialGrade σ K)) (d : ℕ)
    (hgen : (TauCeti.GradedModuleCat.ofIdeal (TauCeti.mvPolynomialGrade σ K) I hI_hom).grading
        |>.IsGeneratedInDegree (MvPolynomial σ K) (d : ℤ))
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u) (i : V) :
    (monicExponent (u i)).degree = d := by
  classical
  have hmem_range : u i ∈ (fun α : σ →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
      MvPolynomial.minimalMonomialExponents I := by
    rw [← (isMinimalMonomialGenIndexing_iff.mp hu).2.2]; exact ⟨i, rfl⟩
  obtain ⟨α, hα_min, hα_eq⟩ := hmem_range
  rw [← hα_eq, monicExponent_monomial_one]
  have hα_mem : MvPolynomial.monomial α (1 : K) ∈ I :=
    MvPolynomial.mem_monomialUpperSet_iff.mp
      (MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet I hα_min)
  have hspan := ((TauCeti.GradedModuleCat.ofIdeal (TauCeti.mvPolynomialGrade σ K) I hI_hom)
    |>.grading.isGeneratedInDegree_iff (d : ℤ)).mp hgen ⟨MvPolynomial.monomial α 1, hα_mem⟩
  obtain ⟨n, a, g, hsum⟩ := Submodule.mem_span_set'.mp hspan
  have hval : ∑ k : Fin n, a k * ((g k : I) : MvPolynomial σ K) = MvPolynomial.monomial α 1 := by
    simpa [Submodule.coe_sum, SetLike.val_smul, smul_eq_mul] using congrArg Subtype.val hsum
  have hcoeff : (∑ k : Fin n, a k * ((g k : I) : MvPolynomial σ K)).coeff α ≠ 0 := by
    rw [hval, MvPolynomial.coeff_monomial]; simp
  rw [MvPolynomial.coeff_sum] at hcoeff
  obtain ⟨k, _, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [MvPolynomial.coeff_mul] at hk_ne
  obtain ⟨⟨β, γ⟩, hβγ_mem, hβγ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk_ne
  have hγ_coeff : (((g k : I) : MvPolynomial σ K)).coeff γ ≠ 0 :=
    fun hz ↦ hβγ_ne (by simp [hz])
  have hγ_upper : γ ∈ MvPolynomial.monomialUpperSet I := by
    let p : MvPolynomial σ K := (g k : I)
    have hgk_mem : p ∈ I := (g k : I).2
    rw [← hI_mon.idealOfUpperSet_monomialUpperSet, MvPolynomial.mem_idealOfUpperSet_iff] at hgk_mem
    exact hgk_mem γ (MvPolynomial.mem_support_iff.mpr hγ_coeff)
  have hγα : γ ≤ α := by
    have hadd : β + γ = α := Finset.mem_antidiagonal.mp hβγ_mem
    rw [← hadd]; exact le_add_self
  have hγ_eq_α : γ = α := le_antisymm hγα (hα_min.2 hγ_upper hγα)
  have hgk_deg : ((g k : I) : MvPolynomial σ K) ∈ TauCeti.mvPolynomialGrade σ K (d : ℤ) :=
    (TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff hI_hom).mp (g k).2
  rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hgk_deg
  rw [← hγ_eq_α]
  by_contra hne
  exact hγ_coeff (hgk_deg.coeff_eq_zero hne)

/-- If a Cohen–Macaulay monomial ideal `I` of codimension `2` has a linear resolution, then all of
its minimal monomial generators have the same total degree. -/
theorem exists_degree_eq_of_hasLinearResolution {σ K V : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) :
    ∃ d : ℕ, ∀ i : V, (monicExponent (u i)).degree = d := by
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  obtain ⟨hI_hom, d, r, hr⟩ := hasLinearResolution_iff.mp hlin
  exact ⟨d, fun i ↦ degree_eq_of_isGeneratedInDegree (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).1
    hI_hom d hr.isGeneratedInDegree hu i⟩

private noncomputable def constShiftedPiGrading {ι σ K : Type*} [Field K] [Fintype ι] (d : ℤ) :
    TauCeti.InternalGrading K (ι → MvPolynomial σ K) ℤ :=
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  let G₀ := TauCeti.InternalGrading.ofDecomposition (TauCeti.mvPolynomialGrade σ K)
  let Gds := TauCeti.InternalGrading.directSum (fun _ : ι ↦ G₀.shift (-d))
  Gds.map (DirectSum.linearEquivFunOnFintype K ι (fun _ ↦ MvPolynomial σ K))

private lemma mem_constShiftedPiGrading_piece_iff {ι σ K : Type*} [Field K] [Fintype ι]
    (d p : ℤ) (f : ι → MvPolynomial σ K) :
    f ∈ (constShiftedPiGrading (ι := ι) (σ := σ) (K := K) d).piece p ↔
      ∀ i : ι, f i ∈ TauCeti.mvPolynomialGrade σ K (p - d) := by
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  let e := DirectSum.linearEquivFunOnFintype K ι (fun _ ↦ MvPolynomial σ K)
  rw [constShiftedPiGrading, TauCeti.InternalGrading.map_piece]
  simp only [Submodule.mem_map, TauCeti.InternalGrading.directSum_piece,
    TauCeti.InternalGrading.mem_directSumPiece_iff, TauCeti.InternalGrading.shift_piece,
    TauCeti.InternalGrading.ofDecomposition_piece]
  constructor
  · rintro ⟨x, hx, rfl⟩ i; simpa [← sub_eq_add_neg] using hx i
  · intro hf
    refine ⟨e.symm f, fun i ↦ ?_, e.apply_symm_apply f⟩
    have hxi : (e.symm f) i = f i := congrFun (e.apply_symm_apply f) i
    rw [hxi, ← sub_eq_add_neg]; exact hf i

private lemma gradedSMul_constShiftedPiGrading {ι σ K : Type*} [Field K] [Fintype ι] (d : ℤ) :
    SetLike.GradedSMul (TauCeti.mvPolynomialGrade σ K)
      (constShiftedPiGrading (ι := ι) (σ := σ) (K := K) d).piece := by
  let _ : GradedAlgebra (TauCeti.mvPolynomialGrade σ K) := TauCeti.mvPolynomialGradedAlgebra σ K
  refine ⟨fun {q p} {_ _} ha hf ↦ ?_⟩
  rw [mem_constShiftedPiGrading_piece_iff] at hf ⊢
  intro i
  have heq : q + (p - d) = q + p - d := by omega
  simpa [Pi.smul_apply, smul_eq_mul, heq] using SetLike.GradedMul.mul_mem ha (hf i)

/-- Graded Schanuel retraction: for two degree-0 homogeneous surjections from graded projective
modules `P₁, P₂` onto `M`, every homogeneous element `x ∈ ker p₂` of degree `q` splits via
`S`-linear maps from `ker p₁` and `P₂` applied to degree-`q` elements. -/
private lemma graded_schanuel_mem_smul_top {σ K M P₁ P₂ : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [AddCommGroup P₁] [Module K P₁] [Module (MvPolynomial σ K) P₁]
    [Module.Projective (MvPolynomial σ K) P₁]
    [AddCommGroup P₂] [Module K P₂] [Module (MvPolynomial σ K) P₂]
    [Module.Projective (MvPolynomial σ K) P₂]
    (G_M : TauCeti.InternalGrading K M ℤ)
    (G₁ : TauCeti.InternalGrading K P₁ ℤ) (G₂ : TauCeti.InternalGrading K P₂ ℤ)
    [SetLike.GradedSMul (TauCeti.mvPolynomialGrade σ K) G_M.piece]
    [SetLike.GradedSMul (TauCeti.mvPolynomialGrade σ K) G₁.piece]
    [SetLike.GradedSMul (TauCeti.mvPolynomialGrade σ K) G₂.piece]
    (p₁ : P₁ →ₗ[MvPolynomial σ K] M) (p₂ : P₂ →ₗ[MvPolynomial σ K] M)
    (hp₁_hom : TauCeti.LinearMap.IsHomogeneous p₁ G₁.piece G_M.piece 0)
    (hp₂_hom : TauCeti.LinearMap.IsHomogeneous p₂ G₂.piece G_M.piece 0)
    (hp₁_surj : Function.Surjective p₁) (hp₂_surj : Function.Surjective p₂)
    {q : ℤ} {J : Ideal (MvPolynomial σ K)}
    (hK1_le : ∀ z : LinearMap.ker p₁, z.1 ∈ G₁.piece q →
      z ∈ J • (⊤ : Submodule (MvPolynomial σ K) (LinearMap.ker p₁)))
    (hP2_le : ∀ y : P₂, y ∈ G₂.piece q → y ∈ J • (⊤ : Submodule (MvPolynomial σ K) P₂))
    {x : LinearMap.ker p₂} (hx : x.1 ∈ G₂.piece q) :
    x ∈ J • (⊤ : Submodule (MvPolynomial σ K) (LinearMap.ker p₂)) := by
  let S := MvPolynomial σ K
  let 𝒜 := TauCeti.mvPolynomialGrade σ K
  let _ : GradedAlgebra 𝒜 := TauCeti.mvPolynomialGradedAlgebra σ K
  obtain ⟨f₁, hf₁⟩ := Module.projective_lifting_property p₂ p₁ hp₂_surj
  obtain ⟨f₂_raw, hf₂_raw⟩ := Module.projective_lifting_property p₁ p₂ hp₁_surj
  let f₂ : P₂ →ₗ[S] P₁ := G₂.homogeneousPartOfGradedSMul G₁ 𝒜 f₂_raw 0
  have hf₂_hom : TauCeti.LinearMap.IsHomogeneous f₂ G₂.piece G₁.piece 0 :=
    G₂.isHomogeneous_homogeneousPartOfGradedSMul G₁ 𝒜 f₂_raw 0
  have hf₂ : p₁.comp f₂ = p₂ := by
    have hcomp := G₂.comp_homogeneousPartOfGradedSMul G₁ 𝒜 G_M f₂_raw 0 hp₁_hom
    rw [zero_add, hf₂_raw] at hcomp
    exact hcomp.trans (G₂.homogeneousPartOfGradedSMul_eq_self G_M 𝒜 p₂ 0 hp₂_hom)
  have hf₁_apply : ∀ a : P₁, p₂ (f₁ a) = p₁ a := fun a ↦ LinearMap.congr_fun hf₁ a
  have hf₂_apply : ∀ b : P₂, p₁ (f₂ b) = p₂ b := fun b ↦ LinearMap.congr_fun hf₂ b
  let ψ₁ : LinearMap.ker p₁ →ₗ[S] LinearMap.ker p₂ :=
    (f₁.comp (LinearMap.ker p₁).subtype).codRestrict (LinearMap.ker p₂) fun z ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, hf₁_apply]
      exact LinearMap.mem_ker.mp z.2
  let ψ₂ : P₂ →ₗ[S] LinearMap.ker p₂ :=
    (LinearMap.id - f₁.comp f₂).codRestrict (LinearMap.ker p₂) fun y ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        map_sub, hf₁_apply, hf₂_apply, sub_self]
  let k₁ : LinearMap.ker p₁ := ⟨f₂ x.1, by
    rw [LinearMap.mem_ker, hf₂_apply]; exact LinearMap.mem_ker.mp x.2⟩
  have hk₁_mem : k₁ ∈ J • (⊤ : Submodule S (LinearMap.ker p₁)) :=
    hK1_le k₁ (by simpa [k₁] using hf₂_hom.map_mem hx)
  have hx_eq : x = ψ₂ x.1 + ψ₁ k₁ := by
    apply Subtype.ext
    change x.1 = (x.1 - f₁ (f₂ x.1)) + f₁ (f₂ x.1)
    abel
  rw [hx_eq]
  exact Submodule.add_mem _ (map_mem_smul_top ψ₂ (hP2_le x.1 hx)) (map_mem_smul_top ψ₁ hk₁_mem)

private lemma linearSyzygy_analysis_of_hasLinearResolution {σ K V : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) :
    ∃ d : ℕ, (∀ i : V, (monicExponent (u i)).degree = d) ∧
      (∀ (x : syzygyModule u) (q : ℤ), q ≠ (d : ℤ) + 1 →
        (∀ i : V, x.1 i ∈ TauCeti.mvPolynomialGrade σ K (q - d)) →
        x ∈ (TauCeti.idealOfVars σ K) • (⊤ : Submodule (MvPolynomial σ K) (syzygyModule u))) ∧
      Function.Bijective (linearSyzygyToSyzygyQuot u) := by
  classical
  let S := MvPolynomial σ K
  let 𝒜 := TauCeti.mvPolynomialGrade σ K
  let _ : GradedAlgebra 𝒜 := TauCeti.mvPolynomialGradedAlgebra σ K
  let 𝔪 := TauCeti.idealOfVars σ K
  have hI_mon := (isCohenMacaulayMonomialCodimTwo_iff.mp hCM).1
  obtain ⟨hu_inj, hu_mon, hu_range⟩ := isMinimalMonomialGenIndexing_iff.mp hu
  obtain ⟨hI_hom, d, r, hr⟩ := hasLinearResolution_iff.mp hlin
  have hdeg_u : ∀ i : V, (monicExponent (u i)).degree = d := fun i ↦
    degree_eq_of_isGeneratedInDegree hI_mon hI_hom d hr.isGeneratedInDegree hu i
  let G_I := (TauCeti.GradedModuleCat.ofIdeal 𝒜 I hI_hom).grading
  have _ : SetLike.GradedSMul 𝒜 G_I.piece :=
    (TauCeti.GradedModuleCat.ofIdeal 𝒜 I hI_hom).gradedSMul
  let G₁ := r.grading 0
  have _ : Module.Projective S (r.X 0) := r.projective 0
  let G_K1 := G₁.submodule (LinearMap.ker r.π) r.isHomogeneous_π.isHomogeneous_ker
  have _ : SetLike.GradedSMul 𝒜 G_K1.piece :=
    ⟨fun {_ _} {_ _} ha hx ↦ (G₁.mem_submodule_piece _ _).mpr
      (SetLike.GradedSMul.smul_mem ha ((G₁.mem_submodule_piece _ _).mp hx))⟩
  have hK1_gen : G_K1.IsGeneratedInDegree S ((d : ℤ) + 1) := by
    rw [TauCeti.InternalGrading.isGeneratedInDegree_iff]
    intro z
    obtain ⟨w, hw⟩ := (r.exact_d_π z.1).mp (LinearMap.mem_ker.mp z.2)
    have hr1 : (r.grading 1).IsGeneratedInDegree S ((d : ℤ) + 1) := by simpa using hr 1
    have hw_span := ((r.grading 1).isGeneratedInDegree_iff ((d : ℤ) + 1)).mp hr1 w
    let d0_cod : r.X 1 →ₗ[S] LinearMap.ker r.π :=
      (r.d 0).codRestrict (LinearMap.ker r.π) fun y ↦
        LinearMap.mem_ker.mpr ((r.exact_d_π (r.d 0 y)).mpr ⟨y, rfl⟩)
    rw [show z = d0_cod w from Subtype.ext hw.symm]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span d0_cod hw_span)
    rintro _ ⟨y, hy, rfl⟩
    refine (G₁.mem_submodule_piece (LinearMap.ker r.π) r.isHomogeneous_π.isHomogeneous_ker).mpr ?_
    simpa [G₁, d0_cod] using (r.isHomogeneous_d 0).map_mem hy
  let P₂ := V → S
  let G₂ := constShiftedPiGrading (ι := V) (σ := σ) (K := K) (d : ℤ)
  have _ : SetLike.GradedSMul 𝒜 G₂.piece := gradedSMul_constShiftedPiGrading (d : ℤ)
  have _ : Module.Projective S P₂ := Module.Projective.of_basis (Pi.basisFun S V)
  have hrange_u : LinearMap.range (monomialGenLin u) = I := by
    have hspan_u : Ideal.span (Set.range u) = I := by
      rw [hu_range, ← hI_mon.eq_span_minimalMonomialExponents]
    ext x
    simp only [LinearMap.mem_range, monomialGenLin_apply]
    constructor
    · rintro ⟨f, rfl⟩
      exact hspan_u ▸ Ideal.sum_mem _ fun i _ ↦
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · intro hx
      rw [← hspan_u, Ideal.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, Finset.sum_congr rfl fun i _ ↦ smul_eq_mul _ _⟩
  let p₂ : P₂ →ₗ[S] I :=
    (monomialGenLin u).codRestrict I fun f ↦ hrange_u ▸ LinearMap.mem_range_self _ f
  have hp₂_surj : Function.Surjective p₂ := fun ⟨x, hx⟩ ↦ by
    obtain ⟨f, hf⟩ := hrange_u.symm ▸ hx; exact ⟨f, Subtype.ext hf⟩
  have hp₂_hom : TauCeti.LinearMap.IsHomogeneous p₂ G₂.piece G_I.piece 0 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]
    intro q f hf
    rw [mem_constShiftedPiGrading_piece_iff] at hf
    rw [add_zero, TauCeti.GradedModuleCat.mem_ofIdeal_piece_iff]
    rw [show (p₂ f : S) = ∑ i : V, f i * u i from monomialGenLin_apply u f]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hui : u i ∈ 𝒜 (d : ℤ) := by
      have h := TauCeti.monomial_mem_mvPolynomialGrade σ K (monicExponent (u i)) 1
      rw [monomial_monicExponent (hu_mon i), hdeg_u i] at h; exact h
    simpa [sub_add_cancel] using SetLike.GradedMul.mul_mem (hf i) hui
  have hG₂_gen : G₂.IsGeneratedInDegree S (d : ℤ) := by
    rw [TauCeti.InternalGrading.isGeneratedInDegree_iff]
    intro f
    have hf_decomp : f = ∑ i : V, f i • Pi.single i (1 : S) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hf_decomp]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (f i) (Submodule.subset_span ?_)
    change Pi.single i (1 : S) ∈ (constShiftedPiGrading (d : ℤ)).piece (d : ℤ)
    rw [mem_constShiftedPiGrading_piece_iff, sub_self]
    intro j
    by_cases hji : j = i
    · subst hji; rw [Pi.single_eq_same]; exact SetLike.GradedOne.one_mem
    · rw [Pi.single_eq_of_ne hji]; exact Submodule.zero_mem _
  let G_K2 := G₂.submodule (LinearMap.ker p₂) hp₂_hom.isHomogeneous_ker
  have _ : SetLike.GradedSMul 𝒜 G_K2.piece :=
    ⟨fun {_ _} {_ _} ha hx ↦ (G₂.mem_submodule_piece _ _).mpr
      (SetLike.GradedSMul.smul_mem ha ((G₂.mem_submodule_piece _ _).mp hx))⟩
  have hker_eq : LinearMap.ker p₂ = syzygyModule u := by
    ext f; rw [syzygyModule_def, LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]; rfl
  let eK : syzygyModule u ≃ₗ[S] LinearMap.ker p₂ := LinearEquiv.ofEq _ _ hker_eq.symm
  -- Step (1): `G_K2.piece q = ⊥` for all `q ≤ d`.
  have hK2_le_d : ∀ q : ℤ, q ≤ (d : ℤ) → G_K2.piece q = ⊥ := fun q hq ↦ by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx_mem := (mem_constShiftedPiGrading_piece_iff (d : ℤ) q x.1).mp
      ((G₂.mem_submodule_piece _ _).mp hx)
    rcases lt_or_eq_of_le hq with hlt | rfl
    · apply Subtype.ext; funext i
      exact (Submodule.eq_bot_iff _).mp (TauCeti.mvPolynomialGrade_of_neg σ K (by omega)) _
        (hx_mem i)
    · have hconst : ∀ i : V, x.1 i = MvPolynomial.C (MvPolynomial.constantCoeff (x.1 i)) :=
        fun i ↦ by
          have hi0 : x.1 i ∈ TauCeti.mvPolynomialGrade σ K ((0 : ℕ) : ℤ) := by
            simpa [sub_self] using hx_mem i
          rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hi0
          apply MvPolynomial.ext; intro γ
          rw [MvPolynomial.coeff_C]
          by_cases hγ : γ = 0
          · subst hγ; simp [MvPolynomial.constantCoeff_eq]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hγ]
            refine hi0.coeff_eq_zero fun hdeg0 ↦ hγ ?_
            ext s; simp only [Finsupp.coe_zero, Pi.zero_apply]
            by_cases hs : s ∈ γ.support
            · have hle : γ s ≤ γ.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs
              omega
            · exact Finsupp.notMem_support_iff.mp hs
      have hsyz : ∑ i : V, x.1 i * u i = 0 := mem_syzygyModule_iff.mp (hker_eq ▸ x.2)
      apply Subtype.ext; funext i₀
      rw [hconst i₀]
      have hcoeff0 := congrArg (fun p : S ↦ p.coeff (monicExponent (u i₀))) hsyz
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff0
      have hsum_single :
          (∑ i : V, (x.1 i * u i).coeff (monicExponent (u i₀))) =
            MvPolynomial.constantCoeff (x.1 i₀) := by
        rw [Finset.sum_eq_single i₀]
        · rw [hconst i₀, ← monomial_monicExponent (hu_mon i₀), MvPolynomial.C_mul_monomial,
            mul_one, MvPolynomial.coeff_monomial]; simp
        · intro i _ hi
          rw [hconst i, ← monomial_monicExponent (hu_mon i), MvPolynomial.C_mul_monomial,
            mul_one, MvPolynomial.coeff_monomial]
          have hne_exp : monicExponent (u i) ≠ monicExponent (u i₀) := fun h ↦
            hi (hu_inj (by rw [← monomial_monicExponent (hu_mon i),
              ← monomial_monicExponent (hu_mon i₀), h]))
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne_exp
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsum_single] at hcoeff0
      rw [hcoeff0, Finsupp.zero_apply, map_zero]
      rfl
  -- Step (2): For `q ≠ d + 1`, `G_K2.piece q ≤ 𝔪 • ⊤`.
  have hK2_ne_mem : ∀ (q : ℤ) (x : LinearMap.ker p₂), q ≠ (d : ℤ) + 1 →
      x ∈ G_K2.piece q → x ∈ 𝔪 • (⊤ : Submodule S (LinearMap.ker p₂)) := by
    intro q x hq hx
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · rw [(Submodule.eq_bot_iff _).mp (hK2_le_d q (by omega)) x hx]; exact Submodule.zero_mem _
    · exact graded_schanuel_mem_smul_top G_I G₁ G₂ r.π p₂ r.isHomogeneous_π hp₂_hom
        r.surjective_π hp₂_surj
        (fun z hz ↦ by
          have h := hK1_gen.piece_le_smul_top 𝒜 hgt ((G₁.mem_submodule_piece _ _).mpr hz)
          rwa [positive_smul_top_eq_idealOfVars_smul_top] at h)
        (fun y hy ↦ by
          have h := hG₂_gen.piece_le_smul_top 𝒜 (by omega : (d : ℤ) < q) hy
          rwa [positive_smul_top_eq_idealOfVars_smul_top] at h)
        ((G₂.mem_submodule_piece _ _).mp hx)
  have hsyz_ne_mem : ∀ (x : syzygyModule u) (q : ℤ), q ≠ (d : ℤ) + 1 →
      (∀ i : V, x.1 i ∈ 𝒜 (q - d)) → x ∈ 𝔪 • (⊤ : Submodule S (syzygyModule u)) := by
    intro x q hq hdeg
    have hx_mem : eK x ∈ G_K2.piece q :=
      (G₂.mem_submodule_piece _ _).mpr
        ((mem_constShiftedPiGrading_piece_iff (d : ℤ) q x.1).mpr hdeg)
    simpa using map_mem_smul_top eK.symm.toLinearMap (hK2_ne_mem q (eK x) hq hx_mem)
  -- Step (3): Injectivity of `linearSyzygyToSyzygyQuot u`.
  have hinj : Function.Injective (linearSyzygyToSyzygyQuot u) := by
    rw [injective_iff_map_eq_zero]
    intro f hf0
    rw [linearSyzygyToSyzygyQuot_apply, syzygyQuotMk_apply] at hf0
    have heK_mem : eK ⟨f.1, (mem_linearSyzygySpace_iff.mp f.2).1⟩ ∈
        𝔪 • (⊤ : Submodule S (LinearMap.ker p₂)) :=
      map_mem_smul_top eK.toLinearMap ((Submodule.Quotient.mk_eq_zero _).mp hf0)
    have hcomp0 : ∀ z ∈ 𝔪 • (⊤ : Submodule S (LinearMap.ker p₂)),
        (DirectSum.decompose G_K2.piece z ((d : ℤ) + 1) : LinearMap.ker p₂) = 0 := by
      intro z hz
      refine Submodule.smul_induction_on hz (fun a ha y _ ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ by
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hz₁, hz₂, add_zero])
      rw [← DirectSum.sum_support_decompose 𝒜 a, Finset.sum_smul, DirectSum.decompose_sum,
        DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases lt_trichotomy i 0 with hi | rfl | hi
      · have hai0 : (DirectSum.decompose 𝒜 a i : S) = 0 :=
          (Submodule.eq_bot_iff _).mp (TauCeti.mvPolynomialGrade_of_neg σ K hi) _
            (DirectSum.decompose 𝒜 a i).2
        rw [hai0, zero_smul, DirectSum.decompose_zero, DFinsupp.zero_apply, Submodule.coe_zero]
      · rw [decompose_mvPolynomialGrade_zero_of_mem_idealOfVars ha, zero_smul,
          DirectSum.decompose_zero, DFinsupp.zero_apply, Submodule.coe_zero]
      · rw [← DirectSum.sum_support_decompose G_K2.piece y, Finset.smul_sum,
          DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rcases le_or_gt p (d : ℤ) with hp | hp
        · have hyp0 : (DirectSum.decompose G_K2.piece y p : LinearMap.ker p₂) = 0 :=
            (Submodule.eq_bot_iff _).mp (hK2_le_d p hp) _ (DirectSum.decompose G_K2.piece y p).2
          rw [hyp0, smul_zero, DirectSum.decompose_zero, DFinsupp.zero_apply, Submodule.coe_zero]
        · exact DirectSum.decompose_of_mem_ne G_K2.piece
            (SetLike.GradedSMul.smul_mem (DirectSum.decompose 𝒜 a i).2
              (DirectSum.decompose G_K2.piece y p).2)
            (by change i + p ≠ (d : ℤ) + 1; omega)
    have hf_deg : eK ⟨f.1, (mem_linearSyzygySpace_iff.mp f.2).1⟩ ∈ G_K2.piece ((d : ℤ) + 1) :=
      (G₂.mem_submodule_piece _ _).mpr ((mem_constShiftedPiGrading_piece_iff (d : ℤ) ((d : ℤ) + 1)
        f.1).mpr fun i ↦ by
          simpa [add_sub_cancel_left] using (mem_linearSyzygySpace_iff.mp f.2).2 i)
    have hzero : eK ⟨f.1, (mem_linearSyzygySpace_iff.mp f.2).1⟩ = 0 := by
      rw [← DirectSum.decompose_of_mem_same G_K2.piece hf_deg]
      exact hcomp0 _ heK_mem
    have hval0 : f.1 = 0 := congrArg Subtype.val hzero
    exact Subtype.ext hval0
  -- Step (4): Surjectivity of `linearSyzygyToSyzygyQuot u`.
  have hsurj : Function.Surjective (linearSyzygyToSyzygyQuot u) := by
    intro y
    obtain ⟨x, rfl⟩ := syzygyQuotMk_surjective u y
    let x' : LinearMap.ker p₂ := eK x
    let xd : LinearMap.ker p₂ := DirectSum.decompose G_K2.piece x' ((d : ℤ) + 1)
    have hxd_mem : xd.1 ∈ linearSyzygySpace u :=
      (mem_linearSyzygySpace_iff).mpr ⟨hker_eq ▸ xd.2, fun i ↦ by
        have hpiece := (mem_constShiftedPiGrading_piece_iff (d : ℤ) ((d : ℤ) + 1) xd.1).mp
          ((G₂.mem_submodule_piece _ _).mp (DirectSum.decompose G_K2.piece x' ((d : ℤ) + 1)).2) i
        simpa [add_sub_cancel_left] using hpiece⟩
    refine ⟨⟨xd.1, hxd_mem⟩, ?_⟩
    rw [linearSyzygyToSyzygyQuot_apply, syzygyQuotMk_apply, syzygyQuotMk_apply,
      Submodule.Quotient.eq]
    have hdiff_mem : xd - x' ∈ 𝔪 • (⊤ : Submodule S (LinearMap.ker p₂)) := by
      have hsum_x' : x' = ∑ p ∈ (DirectSum.decompose G_K2.piece x').support,
          (DirectSum.decompose G_K2.piece x' p : LinearMap.ker p₂) :=
        (DirectSum.sum_support_decompose G_K2.piece x').symm
      rw [show xd - x' = -(x' - xd) by abel]
      refine Submodule.neg_mem _ ?_
      by_cases hmem_supp : ((d : ℤ) + 1) ∈ (DirectSum.decompose G_K2.piece x').support
      · have hsplit : x' - xd =
            ∑ p ∈ (DirectSum.decompose G_K2.piece x').support.erase ((d : ℤ) + 1),
              (DirectSum.decompose G_K2.piece x' p : LinearMap.ker p₂) := by
          have := Finset.add_sum_erase (DirectSum.decompose G_K2.piece x').support
            (fun p ↦ (DirectSum.decompose G_K2.piece x' p : LinearMap.ker p₂)) hmem_supp
          rw [← hsum_x'] at this; exact sub_eq_of_eq_add' this.symm
        rw [hsplit]
        refine Submodule.sum_mem _ fun p hp ↦
          hK2_ne_mem p _ (Finset.ne_of_mem_erase hp) (DirectSum.decompose G_K2.piece x' p).2
      · have hxd0 : xd = 0 := congrArg Subtype.val
          (show DirectSum.decompose G_K2.piece x' ((d : ℤ) + 1) = 0 from
            DFinsupp.notMem_support_iff.mp hmem_supp)
        rw [hxd0, sub_zero, hsum_x']
        refine Submodule.sum_mem _ fun p hp ↦
          hK2_ne_mem p _ (fun hpeq ↦ hmem_supp (hpeq ▸ hp)) (DirectSum.decompose G_K2.piece x' p).2
    have hback := map_mem_smul_top eK.symm.toLinearMap hdiff_mem
    have heq_sub : eK.symm.toLinearMap (xd - x') =
        ⟨xd.1, (mem_linearSyzygySpace_iff.mp hxd_mem).1⟩ - x := Subtype.ext rfl
    exact heq_sub ▸ hback
  exact ⟨d, hdeg_u, hsyz_ne_mem, hinj, hsurj⟩

/-- For a Cohen–Macaulay monomial ideal `I` of codimension `2` with a linear resolution,
`linearSyzygyToSyzygyQuot u` is a `K`-linear equivalence `linearSyzygySpace u ≃ₗ[K] syzygyQuot u`.
-/
noncomputable def linearSyzygyEquivSyzygyQuot {σ K V : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) :
    linearSyzygySpace u ≃ₗ[K] syzygyQuot u :=
  LinearEquiv.ofBijective (linearSyzygyToSyzygyQuot u)
    (linearSyzygy_analysis_of_hasLinearResolution hCM hlin hu).choose_spec.2.2

@[simp]
theorem linearSyzygyEquivSyzygyQuot_apply {σ K V : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) (f : linearSyzygySpace u) :
    linearSyzygyEquivSyzygyQuot hCM hlin hu f =
      syzygyQuotMk u ⟨f.1, (mem_linearSyzygySpace_iff.mp f.2).1⟩ := by rfl

/-- Under `HasLinearResolution`, every non-linear Taylor relation vanishes in `syzygyQuot u`. -/
theorem taylorRelationQuot_eq_zero_of_not_isLinearTaylorPair {σ K V : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) {i j : V} (hnot : ¬ IsLinearTaylorPair u i j) :
    taylorRelationQuot u i j = 0 := by
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  by_cases hij : i = j
  · subst hij; exact taylorRelationQuot_self u i
  obtain ⟨d, hdeg_u, hsyz_ne_mem, _⟩ := linearSyzygy_analysis_of_hasLinearResolution hCM hlin hu
  let α := monicExponent (u i)
  let β := monicExponent (u j)
  have hdeg_ij : (β - α).degree + d = (α ⊔ β).degree := by
    have hadd : (β - α) + α = α ⊔ β := by
      ext s; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply]; omega
    have h := congrArg Finsupp.degree hadd
    rw [map_add, hdeg_u i] at h; exact h
  have hdeg_ji : (α - β).degree + d = (α ⊔ β).degree := by
    have hadd : (α - β) + β = α ⊔ β := by
      ext s; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply]; omega
    have h := congrArg Finsupp.degree hadd
    rw [map_add, hdeg_u j] at h; exact h
  have hq_ne : ((α ⊔ β).degree : ℤ) ≠ (d : ℤ) + 1 := by
    intro heq
    apply hnot
    refine ⟨hij, ?_, ?_⟩
    · rw [taylorCoeff_def, monicExponent_monomial_one]; change (β - α).degree = 1; omega
    · rw [taylorCoeff_def, monicExponent_monomial_one]; change (α - β).degree = 1; omega
  have hmem_deg : ∀ l : V, taylorRelation u i j l ∈
      TauCeti.mvPolynomialGrade σ K (((α ⊔ β).degree : ℤ) - (d : ℤ)) := fun l ↦ by
    by_cases hli : l = i
    · subst hli
      rw [taylorRelation_apply_fst _ hij, taylorCoeff_def]
      rw [show ((α ⊔ β).degree : ℤ) - (d : ℤ) = ((β - α).degree : ℤ) by omega]
      exact Submodule.neg_mem _ (TauCeti.monomial_mem_mvPolynomialGrade σ K _ 1)
    · by_cases hlj : l = j
      · subst hlj
        rw [taylorRelation_apply_snd _ hij, taylorCoeff_def]
        rw [show ((α ⊔ β).degree : ℤ) - (d : ℤ) = ((α - β).degree : ℤ) by omega]
        exact TauCeti.monomial_mem_mvPolynomialGrade σ K _ 1
      · rw [taylorRelation_apply_of_ne _ hli hlj]; exact Submodule.zero_mem _
  rw [taylorRelationQuot_eq_mk hu_mon, syzygyQuotMk_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (hsyz_ne_mem ⟨taylorRelation u i j, taylorRelation_mem_syzygyModule hu_mon i j⟩
      ((α ⊔ β).degree : ℤ) hq_ne hmem_deg)

/-- Under `HasLinearResolution`, the linear Taylor relations span `linearSyzygySpace u` over `K`.
-/
theorem linearTaylorRelation_span_linearSyzygySpace {σ K V : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) :
    Submodule.span K
        { r : V → MvPolynomial σ K | ∃ i j : V, IsLinearTaylorPair u i j ∧
          r = taylorRelation u i j } = linearSyzygySpace u := by
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  let e := linearSyzygyEquivSyzygyQuot hCM hlin hu
  have hspan_quot : Submodule.span K
      { y : syzygyQuot u | ∃ i j : V, IsLinearTaylorPair u i j ∧
        y = taylorRelationQuot u i j } = ⊤ := by
    rw [eq_top_iff, ← span_taylorRelationQuot_eq_top hu_mon, Submodule.span_le]
    rintro y ⟨i, j, _, rfl⟩
    by_cases hpair : IsLinearTaylorPair u i j
    · exact Submodule.subset_span ⟨i, j, hpair, rfl⟩
    · rw [taylorRelationQuot_eq_zero_of_not_isLinearTaylorPair hCM hlin hu hpair]
      exact Submodule.zero_mem _
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, hpair, rfl⟩
    exact taylorRelation_mem_linearSyzygySpace hu_mon hpair
  · intro f hf
    let s₀ : Set (linearSyzygySpace u) :=
      { g | ∃ i j : V, IsLinearTaylorPair u i j ∧
        (g : V → MvPolynomial σ K) = taylorRelation u i j }
    have himg : e '' s₀ =
        { y : syzygyQuot u | ∃ i j : V, IsLinearTaylorPair u i j ∧
          y = taylorRelationQuot u i j } := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, s₀]
      constructor
      · rintro ⟨g, ⟨i, j, hpair, hg⟩, rfl⟩
        refine ⟨i, j, hpair, ?_⟩
        rw [linearSyzygyEquivSyzygyQuot_apply, taylorRelationQuot_eq_mk hu_mon]
        exact congrArg (syzygyQuotMk u) (Subtype.ext hg)
      · rintro ⟨i, j, hpair, rfl⟩
        refine ⟨⟨taylorRelation u i j, taylorRelation_mem_linearSyzygySpace hu_mon hpair⟩,
          ⟨i, j, hpair, rfl⟩, ?_⟩
        rw [linearSyzygyEquivSyzygyQuot_apply, taylorRelationQuot_eq_mk hu_mon]
    have hs₀_top : Submodule.span K s₀ = ⊤ := by
      have hmap : Submodule.map e.toLinearMap (Submodule.span K s₀) = ⊤ := by
        rw [Submodule.map_span]; change Submodule.span K (e '' s₀) = ⊤; rw [himg, hspan_quot]
      exact eq_top_iff.mpr fun g _ ↦ by
        obtain ⟨g', hg', heq⟩ := (hmap.symm ▸ Submodule.mem_top : e g ∈ _)
        exact e.injective heq ▸ hg'
    have hmem : (⟨f, hf⟩ : linearSyzygySpace u) ∈ Submodule.span K s₀ :=
      hs₀_top.symm ▸ Submodule.mem_top
    have himg_coe : (linearSyzygySpace u).subtype '' s₀ =
        { r : V → MvPolynomial σ K | ∃ i j : V, IsLinearTaylorPair u i j ∧
          r = taylorRelation u i j } := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype, s₀]
      exact ⟨fun ⟨_, ⟨i, j, hpair, hg⟩, hr⟩ ↦ ⟨i, j, hpair, hr.symm.trans hg⟩,
        fun ⟨i, j, hpair, hr⟩ ↦
          ⟨⟨taylorRelation u i j, taylorRelation_mem_linearSyzygySpace hu_mon hpair⟩,
            ⟨i, j, hpair, rfl⟩, hr.symm⟩⟩
    rw [← himg_coe, ← Submodule.map_span]
    exact ⟨⟨f, hf⟩, hmem, rfl⟩

/-- Under `HasLinearResolution`, the first syzygy module `syzygyModule u` is generated over
`MvPolynomial σ K` by the linear Taylor relations. -/
theorem linear_syzygy_of_hasLinearResolution {σ K V : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) :
    Submodule.span (MvPolynomial σ K)
        { r : V → MvPolynomial σ K | ∃ i j : V, IsLinearTaylorPair u i j ∧
          r = taylorRelation u i j } = syzygyModule u := by
  classical
  let S := MvPolynomial σ K
  let 𝒜 := TauCeti.mvPolynomialGrade σ K
  let _ : GradedAlgebra 𝒜 := TauCeti.mvPolynomialGradedAlgebra σ K
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  obtain ⟨d, hdeg_u, _, _⟩ := linearSyzygy_analysis_of_hasLinearResolution hCM hlin hu
  let G_V := constShiftedPiGrading (ι := V) (σ := σ) (K := K) (d : ℤ)
  have _ : SetLike.GradedSMul 𝒜 G_V.piece := gradedSMul_constShiftedPiGrading (d : ℤ)
  have hhom_mon : TauCeti.LinearMap.IsHomogeneous ((monomialGenLin u).restrictScalars K)
      G_V.piece (TauCeti.InternalGrading.ofDecomposition 𝒜).piece 0 := by
    rw [TauCeti.LinearMap.isHomogeneous_def]
    intro p f hf
    rw [mem_constShiftedPiGrading_piece_iff] at hf
    rw [add_zero, TauCeti.InternalGrading.ofDecomposition_piece, LinearMap.coe_restrictScalars,
      monomialGenLin_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hui : u i ∈ 𝒜 (d : ℤ) := by
      have h := TauCeti.monomial_mem_mvPolynomialGrade σ K (monicExponent (u i)) 1
      rw [monomial_monicExponent (hu_mon i), hdeg_u i] at h; exact h
    simpa [sub_add_cancel] using SetLike.GradedMul.mul_mem (hf i) hui
  have hhom_syz : DirectSum.SetLike.IsHomogeneous G_V.piece (syzygyModule u) := by
    rw [syzygyModule_def]; exact hhom_mon.isHomogeneous_ker
  let G_U := G_V.submodule (syzygyModule u) hhom_syz
  have _ : SetLike.GradedSMul 𝒜 G_U.piece :=
    ⟨fun {_ _} {_ _} ha hx ↦ (G_V.mem_submodule_piece _ hhom_syz).mpr
      (SetLike.GradedSMul.smul_mem ha ((G_V.mem_submodule_piece _ hhom_syz).mp hx))⟩
  let s_lin : Set (syzygyModule u) :=
    { x | ∃ i j : V, IsLinearTaylorPair u i j ∧ (x : V → S) = taylorRelation u i j }
  let U₀ : Submodule S (syzygyModule u) := Submodule.span S s_lin
  have hU₀_eq : U₀ = Submodule.span S (G_U.piece ((d : ℤ) + 1) : Set (syzygyModule u)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨i, j, hpair, hx⟩
      refine Submodule.subset_span ((G_V.mem_submodule_piece _ hhom_syz).mpr ?_)
      rw [mem_constShiftedPiGrading_piece_iff, add_sub_cancel_left, hx]
      exact (mem_linearSyzygySpace_iff.mp (taylorRelation_mem_linearSyzygySpace hu_mon hpair)).2
    · rw [Submodule.span_le]
      intro x hx
      have hx_lin : (x : V → S) ∈ linearSyzygySpace u :=
        (mem_linearSyzygySpace_iff).mpr ⟨x.2, fun i ↦ by
          have h := (mem_constShiftedPiGrading_piece_iff (d : ℤ) ((d : ℤ) + 1) x.1).mp
            ((G_V.mem_submodule_piece _ hhom_syz).mp hx) i
          simpa [add_sub_cancel_left] using h⟩
      rw [← linearTaylorRelation_span_linearSyzygySpace hCM hlin hu] at hx_lin
      refine Submodule.span_induction
        (p := fun r _ ↦ ∀ hr : r ∈ syzygyModule u, (⟨r, hr⟩ : syzygyModule u) ∈ U₀)
        (fun r hr hr_mem ↦ by
          obtain ⟨i, j, hpair, hr_eq⟩ := hr
          exact Submodule.subset_span ⟨i, j, hpair, hr_eq⟩)
        (fun _ ↦ Submodule.zero_mem _)
        (fun r₁ r₂ hr₁ hr₂ h₁ h₂ _ ↦ by
          have hr₁_mem : r₁ ∈ syzygyModule u := (mem_linearSyzygySpace_iff.mp
            (linearTaylorRelation_span_linearSyzygySpace hCM hlin hu ▸ hr₁)).1
          have hr₂_mem : r₂ ∈ syzygyModule u := (mem_linearSyzygySpace_iff.mp
            (linearTaylorRelation_span_linearSyzygySpace hCM hlin hu ▸ hr₂)).1
          exact Submodule.add_mem _ (h₁ hr₁_mem) (h₂ hr₂_mem))
        (fun c r hr h hr_mem ↦ by
          have hr_syz : r ∈ syzygyModule u := (mem_linearSyzygySpace_iff.mp
            (linearTaylorRelation_span_linearSyzygySpace hCM hlin hu ▸ hr)).1
          have heq : (⟨c • r, hr_mem⟩ : syzygyModule u) =
              (MvPolynomial.C c : S) • (⟨r, hr_syz⟩ : syzygyModule u) := by
            apply Subtype.ext; funext i; simp [MvPolynomial.C_mul']
          rw [heq]; exact Submodule.smul_mem _ _ (h hr_syz))
        hx_lin x.2
  have hU₀_hom : DirectSum.SetLike.IsHomogeneous G_U.piece U₀ := by
    rw [hU₀_eq]; exact TauCeti.InternalGrading.isHomogeneous_span_piece 𝒜 ((d : ℤ) + 1)
  have hG_U_below : ∀ p < (0 : ℤ), G_U.piece p = ⊥ := fun p hp ↦ by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext; funext i
    have hmem := (mem_constShiftedPiGrading_piece_iff (d : ℤ) p x.1).mp
      ((G_V.mem_submodule_piece _ hhom_syz).mp hx) i
    exact (Submodule.eq_bot_iff _).mp (TauCeti.mvPolynomialGrade_of_neg σ K (by omega)) _ hmem
  have hU₀_top : U₀ = ⊤ := by
    refine TauCeti.InternalGrading.eq_top_of_piece_le_sup_positive_smul_top 𝒜 U₀ hU₀_hom 0
      hG_U_below fun _ x _ ↦ ?_
    rw [positive_smul_top_eq_idealOfVars_smul_top]
    let e := linearSyzygyEquivSyzygyQuot hCM hlin hu
    let f := e.symm (syzygyQuotMk u x)
    let y : syzygyModule u := ⟨f.1, (mem_linearSyzygySpace_iff.mp f.2).1⟩
    have hy_mem : y ∈ U₀ := by
      rw [hU₀_eq]
      refine Submodule.subset_span ((G_V.mem_submodule_piece _ hhom_syz).mpr ?_)
      rw [mem_constShiftedPiGrading_piece_iff, add_sub_cancel_left]
      exact (mem_linearSyzygySpace_iff.mp f.2).2
    have hy_eq : syzygyQuotMk u y = syzygyQuotMk u x := by
      rw [← linearSyzygyEquivSyzygyQuot_apply hCM hlin hu f]
      exact e.apply_symm_apply _
    rw [syzygyQuotMk_apply, syzygyQuotMk_apply] at hy_eq
    have hdiff : x - y ∈ (TauCeti.idealOfVars σ K) • (⊤ : Submodule S (syzygyModule u)) :=
      (Submodule.Quotient.eq _).mp hy_eq.symm
    rw [show x = y + (x - y) by abel]
    exact Submodule.add_mem_sup hy_mem hdiff
  have himg : (syzygyModule u).subtype '' s_lin =
      { r : V → S | ∃ i j : V, IsLinearTaylorPair u i j ∧ r = taylorRelation u i j } := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype, s_lin]
    exact ⟨fun ⟨_, ⟨i, j, hpair, hx⟩, hr⟩ ↦ ⟨i, j, hpair, hr.symm.trans hx⟩,
      fun ⟨i, j, hpair, hr⟩ ↦
        ⟨⟨taylorRelation u i j, taylorRelation_mem_syzygyModule hu_mon i j⟩,
          ⟨i, j, hpair, rfl⟩, hr.symm⟩⟩
  rw [← himg, ← Submodule.map_span]
  change Submodule.map (syzygyModule u).subtype U₀ = syzygyModule u
  rw [hU₀_top, Submodule.map_top, Submodule.range_subtype]

end GradedSchanuelAndLinearSyzygies

/-! ### 3. `K`-linear independence criterion and Taylor graph edge characterization -/

section TaylorGraphAndCriterion

/-- Under `HasLinearResolution`, a tuple `edges : Fin m → V × V` defines a Hilbert–Burch matrix of
Taylor relations if and only if `m + 1 = Fintype.card V`, every pair is a linear Taylor pair, and
the corresponding Taylor relations are `K`-linearly independent. -/
theorem isHilbertBurchTaylorRows_iff_linear_and_linearIndependent_K {σ K V : Type*} [Field K]
    [Finite σ] [Fintype V] {I : Ideal (MvPolynomial σ K)}
    (hCM : IsCohenMacaulayMonomialCodimTwo I) (hlin : HasLinearResolution I)
    {u : V → MvPolynomial σ K} (hu : IsMinimalMonomialGenIndexing I u)
    {m : ℕ} {edges : Fin m → V × V} :
    IsHilbertBurchTaylorRows u edges ↔
      m + 1 = Fintype.card V ∧
        (∀ k : Fin m, IsLinearTaylorPair u (edges k).1 (edges k).2) ∧
        LinearIndependent K (fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) := by
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  let e := linearSyzygyEquivSyzygyQuot hCM hlin hu
  rw [isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot hCM hu]
  constructor
  · rintro ⟨_, hm, hli_q⟩
    have hpair : ∀ k : Fin m, IsLinearTaylorPair u (edges k).1 (edges k).2 := fun k ↦ by
      by_contra hnot
      exact hli_q.ne_zero k (taylorRelationQuot_eq_zero_of_not_isLinearTaylorPair hCM hlin hu hnot)
    let g : Fin m → linearSyzygySpace u := fun k ↦
      ⟨taylorRelation u (edges k).1 (edges k).2,
        taylorRelation_mem_linearSyzygySpace hu_mon (hpair k)⟩
    have heg : (fun k : Fin m ↦ e (g k)) =
        (fun k : Fin m ↦ taylorRelationQuot u (edges k).1 (edges k).2) := by
      funext k
      rw [linearSyzygyEquivSyzygyQuot_apply, taylorRelationQuot_eq_mk hu_mon]
    have hli_g : LinearIndependent K g := by
      have h1 : LinearIndependent K (fun k ↦ e.symm (e (g k))) :=
        (heg ▸ hli_q).map' e.symm.toLinearMap e.symm.ker
      simpa using h1
    exact ⟨hm, hpair, hli_g.map' (linearSyzygySpace u).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)⟩
  · rintro ⟨hm, hpair, hli_K⟩
    refine ⟨fun k ↦ (hpair k).1, hm, ?_⟩
    let g : Fin m → linearSyzygySpace u := fun k ↦
      ⟨taylorRelation u (edges k).1 (edges k).2,
        taylorRelation_mem_linearSyzygySpace hu_mon (hpair k)⟩
    have hli_g : LinearIndependent K g :=
      LinearIndependent.of_comp (linearSyzygySpace u).subtype hli_K
    have heg : (fun k : Fin m ↦ e (g k)) =
        (fun k : Fin m ↦ taylorRelationQuot u (edges k).1 (edges k).2) := by
      funext k
      rw [linearSyzygyEquivSyzygyQuot_apply, taylorRelationQuot_eq_mk hu_mon]
    rw [← heg]
    exact hli_g.map' e.toLinearMap e.ker

/-- Under `HasLinearResolution`, two vertices `i, j : V` are adjacent in the Taylor graph
`taylorGraphOfIndexing u` if and only if `(i, j)` is a linear Taylor pair. -/
theorem taylorGraphOfIndexing_adj_iff_isLinearTaylorPair {σ K V : Type*} [Field K] [Finite σ]
    [Fintype V] {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) (i j : V) :
    (taylorGraphOfIndexing u).Adj i j ↔ IsLinearTaylorPair u i j := by
  classical
  have hu_mon := (isMinimalMonomialGenIndexing_iff.mp hu).2.1
  constructor
  · intro hadj
    obtain ⟨Γ, hΓ, hΓ_adj⟩ := (taylorGraphOfIndexing_adj u i j).mp hadj
    obtain ⟨m, edges, hHB, rfl⟩ := mem_relationTreesOfIndexing_iff.mp hΓ
    obtain ⟨_, k, hk⟩ := (graphOfEdges_adj edges i j).mp hΓ_adj
    have hpair := ((isHilbertBurchTaylorRows_iff_linear_and_linearIndependent_K hCM hlin hu).mp
      hHB).2.1 k
    rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2] at hpair
    · rw [h1, h2] at hpair; exact hpair.symm
  · intro hij
    let e := linearSyzygyEquivSyzygyQuot hCM hlin hu
    have _ : Module.Finite K (syzygyQuot u) := finite_syzygyQuot hu_mon
    have hdim := finrank_syzygyQuot_add_one hCM hu
    let v₀ : syzygyQuot u := taylorRelationQuot u i j
    have hv₀_ne : v₀ ≠ 0 := by
      intro hz
      have hrel0 : (⟨taylorRelation u i j, taylorRelation_mem_linearSyzygySpace hu_mon hij⟩ :
          linearSyzygySpace u) = 0 := by
        apply e.injective
        rw [map_zero, linearSyzygyEquivSyzygyQuot_apply, ← taylorRelationQuot_eq_mk hu_mon]
        exact hz
      exact taylorRelation_ne_zero_of_ne u hij.1 (congrArg Subtype.val hrel0)
    let S : Set (syzygyQuot u) :=
      { y : syzygyQuot u | ∃ a b : V, IsLinearTaylorPair u a b ∧ y = taylorRelationQuot u a b }
    have hS_span : Submodule.span K S = ⊤ := by
      rw [eq_top_iff, ← span_taylorRelationQuot_eq_top hu_mon, Submodule.span_le]
      rintro y ⟨a, b, _, rfl⟩
      by_cases hab : IsLinearTaylorPair u a b
      · exact Submodule.subset_span ⟨a, b, hab, rfl⟩
      · rw [taylorRelationQuot_eq_zero_of_not_isLinearTaylorPair hCM hlin hu hab]
        exact Submodule.zero_mem _
    have hsing_sub : ({v₀} : Set (syzygyQuot u)) ⊆ S :=
      Set.singleton_subset_iff.mpr ⟨i, j, hij, rfl⟩
    have hsing_li : LinearIndepOn K id ({v₀} : Set (syzygyQuot u)) :=
      Fintype.linearIndependent_iff.mpr fun c hc x ↦ by
        have hx : x = ⟨v₀, Set.mem_singleton v₀⟩ := Subtype.ext (Set.mem_singleton_iff.mp x.2)
        subst hx
        have hsum : c ⟨v₀, Set.mem_singleton v₀⟩ • v₀ = 0 := by
          simpa using hc
        exact (smul_eq_zero.mp hsum).resolve_right hv₀_ne
    obtain ⟨B, hBS, hv₀B, hSB_span, hB_li⟩ := exists_linearIndepOn_id_extension hsing_li hsing_sub
    have hB_top : Submodule.span K B = ⊤ :=
      eq_top_iff.mpr (hS_span ▸ Submodule.span_le.mpr hSB_span)
    let bB : Module.Basis B K (syzygyQuot u) :=
      Module.Basis.mk hB_li (by
        simp only [id_eq, Subtype.range_coe_subtype, Set.ofPred_mem_eq, hB_top]
        exact le_rfl)
    have _ : Finite B := Module.Finite.finite_basis bB
    let _ : Fintype B := Fintype.ofFinite B
    let m := Module.finrank K (syzygyQuot u)
    let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bB).symm).symm
    let k₀ : Fin m := eB.symm ⟨v₀, hv₀B (Set.mem_singleton v₀)⟩
    have hpick : ∀ k : Fin m, ∃ p : V × V,
        IsLinearTaylorPair u p.1 p.2 ∧ (eB k : syzygyQuot u) = taylorRelationQuot u p.1 p.2 :=
      fun k ↦ by
        obtain ⟨a, b, hab, heq⟩ := hBS (eB k).2
        exact ⟨(a, b), hab, heq⟩
    choose rawEdges hraw_lin hraw_eq using hpick
    let edges : Fin m → V × V := fun k ↦ if k = k₀ then (i, j) else rawEdges k
    have hedges_ne : ∀ k : Fin m, (edges k).1 ≠ (edges k).2 := fun k ↦ by
      dsimp only [edges]
      split_ifs
      · exact hij.1
      · exact (hraw_lin k).1
    have hedges_eq : (fun k : Fin m ↦ taylorRelationQuot u (edges k).1 (edges k).2) =
        fun k : Fin m ↦ (eB k : syzygyQuot u) := by
      funext k
      dsimp only [edges]
      split_ifs with hk
      · subst hk; simp [k₀, v₀]
      · exact (hraw_eq k).symm
    have hli_edges : LinearIndependent K
        (fun k : Fin m ↦ taylorRelationQuot u (edges k).1 (edges k).2) := by
      rw [hedges_eq]; exact hB_li.comp eB eB.injective
    have hHB : IsHilbertBurchTaylorRows u edges :=
      (isHilbertBurchTaylorRows_iff_linearIndependent_syzygyQuot hCM hu).mpr
        ⟨hedges_ne, hdim, hli_edges⟩
    refine (taylorGraphOfIndexing_adj u i j).mpr
      ⟨graphOfEdges edges, mem_relationTreesOfIndexing_iff.mpr ⟨m, edges, hHB, rfl⟩, ?_⟩
    exact (graphOfEdges_adj edges i j).mpr ⟨hij.1, k₀, by simp [edges]⟩

end TaylorGraphAndCriterion

/-! ### 4. Leaf-peeling `K`-linear independence and Theorem 2.5 -/

section LeafPeelingAndTheoremTwoFive

private lemma linearIndependent_K_taylorRelation_of_isTree_aux {σ K : Type*} [Field K] :
    ∀ (m : ℕ) {V : Type*} [Finite V] (u : V → MvPolynomial σ K)
      {T : SimpleGraph V}, T.IsTree → ∀ {edges : Fin m → V × V},
      IsTreeEdgeListing T edges →
      LinearIndependent K (fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2)
  | 0, _, _, _, _, _, _, _ => linearIndependent_empty_type
  | m + 1, V, _, u, T, hT, edges, hE => by
      classical
      let _ : Fintype V := Fintype.ofFinite V
      have hcardV := isTreeEdgeListing_card_eq T hT hE
      obtain ⟨z, p, hzp, hpz, huniq⟩ := exists_leaf_of_isTree hT (by omega)
      rw [isTreeEdgeListing_iff] at hE
      obtain ⟨k₀, hk₀⟩ := hE.2.2 hpz
      have hne_z : ∀ k : Fin (m + 1), k ≠ k₀ →
          (edges k).1 ≠ z ∧ (edges k).2 ≠ z := fun k hk ↦ by
        have hadj := hE.1 k
        have hne_sym : s((edges k).1, (edges k).2) ≠ s(p, z) :=
          fun h ↦ hk (hE.2.1 (h.trans hk₀.symm))
        refine ⟨fun h1 ↦ hne_sym ?_, fun h2 ↦ hne_sym ?_⟩
        · have hadj1 : T.Adj (edges k).2 z := h1 ▸ hadj.symm
          rw [huniq _ hadj1, h1]; exact Sym2.eq_swap
        · have hadj2 : T.Adj (edges k).1 z := h2 ▸ hadj
          rw [huniq _ hadj2, h2]
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hck₀ : c k₀ = 0 := by
        have hz_eq := congrFun hc z
        rw [Pi.zero_apply, Finset.sum_apply, Finset.sum_eq_single k₀] at hz_eq
        · rw [Pi.smul_apply] at hz_eq
          have hrel_ne : taylorRelation u (edges k₀).1 (edges k₀).2 z ≠ 0 := by
            rcases Sym2.eq_iff.mp hk₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2, taylorRelation_apply_snd _ hzp.symm]
              exact taylorCoeff_ne_zero u z p
            · rw [h1, h2, taylorRelation_apply_fst _ hzp]
              exact neg_ne_zero.mpr (taylorCoeff_ne_zero u z p)
          exact (smul_eq_zero.mp hz_eq).resolve_right hrel_ne
        · intro k _ hk
          rw [Pi.smul_apply,
            taylorRelation_apply_of_ne _ (hne_z k hk).1.symm (hne_z k hk).2.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      let V' := {v : V // v ≠ z}
      let T' := eraseLeafGraph T z
      have hT' : T'.IsTree := isTree_eraseLeafGraph hT hzp hpz huniq
      let u' : V' → MvPolynomial σ K := fun v ↦ u v.1
      let edges' : Fin m → V' × V' := fun k ↦
        (⟨(edges (k₀.succAbove k)).1, (hne_z _ (k₀.succAbove_ne k)).1⟩,
         ⟨(edges (k₀.succAbove k)).2, (hne_z _ (k₀.succAbove_ne k)).2⟩)
      have hE' : IsTreeEdgeListing T' edges' := by
        rw [isTreeEdgeListing_iff]
        refine ⟨fun k ↦ (eraseLeafGraph_adj_iff T z _ _).mpr (hE.1 (k₀.succAbove k)),
          fun k₁ k₂ hk ↦ ?_, fun a b hab ↦ ?_⟩
        · have hsym : s((edges (k₀.succAbove k₁)).1, (edges (k₀.succAbove k₁)).2) =
              s((edges (k₀.succAbove k₂)).1, (edges (k₀.succAbove k₂)).2) := by
            simpa [edges'] using congrArg (Sym2.map Subtype.val) hk
          exact Fin.succAbove_right_injective (hE.2.1 hsym)
        · rw [eraseLeafGraph_adj_iff] at hab
          obtain ⟨k, hk⟩ := hE.2.2 hab
          have hk_ne : k ≠ k₀ := fun h ↦ by
            rw [h, hk₀] at hk
            have hz_mem : z ∈ s(a.1, b.1) := hk ▸ Sym2.mem_mk_right p z
            rcases Sym2.mem_iff.mp hz_mem with hza | hzb
            · exact a.2 hza.symm
            · exact b.2 hzb.symm
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hk_ne
          refine ⟨r, ?_⟩
          apply Sym2.ext; intro x
          have hmem := congrArg (x.1 ∈ ·) (hr.symm ▸ hk : s((edges (k₀.succAbove r)).1,
            (edges (k₀.succAbove r)).2) = s(a.1, b.1))
          simpa [edges', Sym2.mem_iff, Subtype.ext_iff] using hmem
      have hih := linearIndependent_K_taylorRelation_of_isTree_aux m u' hT' hE'
      have hsum' : ∑ k : Fin m,
          c (k₀.succAbove k) • taylorRelation u' (edges' k).1 (edges' k).2 = 0 := by
        funext v
        rw [Pi.zero_apply, Finset.sum_apply]
        have hv_eq := congrFun hc v.1
        rw [Pi.zero_apply, Finset.sum_apply, Fin.sum_univ_succAbove _ k₀, hck₀, zero_smul,
          Pi.zero_apply, zero_add] at hv_eq
        rw [← hv_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.smul_apply]
        congr 1
        have h12 : (edges (k₀.succAbove k)).1 ≠ (edges (k₀.succAbove k)).2 :=
          (hE.1 (k₀.succAbove k)).ne
        have h12' : (edges' k).1 ≠ (edges' k).2 := fun h ↦ h12 (congrArg Subtype.val h)
        by_cases hv1 : v = (edges' k).1
        · rw [hv1, taylorRelation_apply_fst _ h12',
            show ((edges' k).1 : V) = (edges (k₀.succAbove k)).1 from rfl,
            taylorRelation_apply_fst _ h12, taylorCoeff_def, taylorCoeff_def]
        · have hv1' : v.1 ≠ (edges (k₀.succAbove k)).1 := fun h ↦ hv1 (Subtype.ext h)
          by_cases hv2 : v = (edges' k).2
          · rw [hv2, taylorRelation_apply_snd _ h12',
              show ((edges' k).2 : V) = (edges (k₀.succAbove k)).2 from rfl,
              taylorRelation_apply_snd _ h12, taylorCoeff_def, taylorCoeff_def]
          · have hv2' : v.1 ≠ (edges (k₀.succAbove k)).2 := fun h ↦ hv2 (Subtype.ext h)
            rw [taylorRelation_apply_of_ne _ hv1 hv2, taylorRelation_apply_of_ne _ hv1' hv2']
      have hrest := Fintype.linearIndependent_iff.mp hih (fun k ↦ c (k₀.succAbove k)) hsum'
      intro k
      by_cases hk : k = k₀
      · subst hk; exact hck₀
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk; exact hrest r

/-- For any finite tree `T` on `V` and any edge listing `edges : Fin m → V × V` of `T`, the Taylor
relations `taylorRelation u (edges k).1 (edges k).2` are `K`-linearly independent. -/
theorem linearIndependent_K_taylorRelation_of_isTree {V σ K : Type*} [Field K] [Finite V]
    (u : V → MvPolynomial σ K) {T : SimpleGraph V} (hT : T.IsTree)
    {m : ℕ} {edges : Fin m → V × V} (hE : IsTreeEdgeListing T edges) :
    LinearIndependent K (fun k : Fin m ↦ taylorRelation u (edges k).1 (edges k).2) :=
  linearIndependent_K_taylorRelation_of_isTree_aux m u hT hE

/-- If a Cohen–Macaulay monomial ideal `I` of codimension `2` has a linear resolution, then the
relation trees of any minimal monomial generator indexing `u` are precisely the spanning trees of
the Taylor graph `taylorGraphOfIndexing u`. -/
theorem relationTreesOfIndexing_eq_spanningTreeGraphs_of_hasLinearResolution
    {σ K V : Type*} [Field K] [Finite σ] [Fintype V]
    {I : Ideal (MvPolynomial σ K)} (hCM : IsCohenMacaulayMonomialCodimTwo I)
    (hlin : HasLinearResolution I) {u : V → MvPolynomial σ K}
    (hu : IsMinimalMonomialGenIndexing I u) :
    relationTreesOfIndexing u = spanningTreeGraphs (taylorGraphOfIndexing u) := by
  refine Set.Subset.antisymm (relationTreesOfIndexing_subset_spanningTreeGraphs hCM hu)
    fun T hT ↦ ?_
  obtain ⟨hT_le, hT_tree⟩ := mem_spanningTreeGraphs_iff.mp hT
  have h2 := hCM.two_le_card_gens hu
  let m := Fintype.card V - 1
  have hm : Fintype.card V = m + 1 := by omega
  obtain ⟨_, edges, hE⟩ := exists_treeEdgeListing T hT_tree hm
  have hpair : ∀ k : Fin m, IsLinearTaylorPair u (edges k).1 (edges k).2 := fun k ↦
    (taylorGraphOfIndexing_adj_iff_isLinearTaylorPair hCM hlin hu _ _).mp
      (hT_le ((isTreeEdgeListing_iff.mp hE).1 k))
  have hHB : IsHilbertBurchTaylorRows u edges :=
    (isHilbertBurchTaylorRows_iff_linear_and_linearIndependent_K hCM hlin hu).mpr
      ⟨hm.symm, hpair, linearIndependent_K_taylorRelation_of_isTree u hT_tree hE⟩
  refine mem_relationTreesOfIndexing_iff.mpr ⟨m, edges, hHB, ?_⟩
  ext x y
  rw [graphOfEdges_adj]
  rw [isTreeEdgeListing_iff] at hE
  constructor
  · intro hxy; exact ⟨hxy.ne, hE.2.2 hxy⟩
  · rintro ⟨_, k, hk⟩
    have hadj := hE.1 k
    rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2] at hadj
    · rw [h1, h2] at hadj; exact hadj.symm

/-- If a Cohen–Macaulay monomial ideal `I` of codimension `2` has a linear resolution, then its
relation trees coincide with the spanning trees of its Taylor graph:
`relationTrees I = spanningTreeGraphs (taylorGraph I)`. -/
theorem relationTrees_eq_spanningTreeGraphs_of_hasLinearResolution
    {σ K : Type*} [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)}
    (hCM : IsCohenMacaulayMonomialCodimTwo I) (hlin : HasLinearResolution I) :
    relationTrees I = spanningTreeGraphs (taylorGraph I) := by
  rw [relationTrees_def, taylorGraph_def]
  exact relationTreesOfIndexing_eq_spanningTreeGraphs_of_hasLinearResolution hCM hlin
    (isMinimalMonomialGenIndexing_canonicalMinimalGen I)

end LeafPeelingAndTheoremTwoFive

end Papers.arxiv_0804_0475
