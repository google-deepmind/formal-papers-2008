module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Naeem, "Cohen-Macaulay monomial
   ideals of codimension 2", arXiv:0804.0475 (v1), https://arxiv.org/abs/0804.0475. Original paper
   copyright (c) 2008 Muhammad Naeem, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_0804_0475.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finsupp.Weight

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.RingTheory.Ideal.Maps

/-!
# Generic Monomial Ideals of Trees

Let $\Gamma$ be a finite tree on a vertex type $V$. Building on
`Papers.arxiv_0804_0475.Defs`, this module develops the foundational tree-induction and
generic-ideal theory of Muhammad Naeem, *Cohen-Macaulay monomial ideals of codimension 2*
(`arXiv:0804.0475v1`), under standard Lean axioms:

1. **Leaf-removal tree induction**: `eraseLeafGraph`, `exists_leaf_of_isTree`,
   `isTree_eraseLeafGraph`, `isTreeEdgeListing_card_eq`, and `exists_treeEdgeListing`.
2. **Monomial properties of generic and substituted tree generators**:
   `isMonicMonomial_substitutedTreeGen`, `exists_monomial_substitutedTreeGen`,
   `isMonicMonomial_genericTreeGen`, `genericTreeGen_eq_monomial`,
   `coeff_genericTreeGen_exponent`, `degree_monicExponent_genericTreeGen`,
   `genericTreeGen_injective`, and `minimalMonomialExponents_genericTreeIdeal`.
3. **Maximal minor formula** (Proposition 1.2):
   `rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod` and
   `signedMaximalMinor_genericMatrix_eq_pm_prod`.
4. **Primary decomposition of generic tree ideals** (Proposition 1.4):
   `genericTreeIdeal_eq_iInf` and `genericTreeIdeal_eq_iInf_lt`.
5. **Adjacency criterion via least common multiples** (Lemma 2.2):
   `adj_iff_monicLcm_genericTreeGen` and `degree_monicExponent_monicLcm_genericTreeGen`.

## Source correspondence

* Definition 1.1: geodesic step maps `firstStep` and `lastStep` (defined in
  `Papers.arxiv_0804_0475.Defs`).
* Proposition 1.2: `rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod`,
  `signedMaximalMinor_genericMatrix_eq_pm_prod`.
* Proposition 1.4: `genericTreeIdeal_eq_iInf`,
  `genericTreeIdeal_eq_iInf_lt`.
* Lemma 2.2: `adj_iff_monicLcm_genericTreeGen`,
  `degree_monicExponent_monicLcm_genericTreeGen`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_0804_0475

/-! ### 1. Leaf-removal induction on finite trees -/

section TreeInduction

variable {V : Type*} {Γ : SimpleGraph V}

/-- Induced graph obtained by removing vertex `z` from `Γ`. -/
def eraseLeafGraph (Γ : SimpleGraph V) (z : V) : SimpleGraph {v : V // v ≠ z} :=
  Γ.induce {v : V | v ≠ z}

/-- Definitional unfolding of `eraseLeafGraph`. -/
theorem eraseLeafGraph_def (Γ : SimpleGraph V) (z : V) :
    eraseLeafGraph Γ z = Γ.induce {v : V | v ≠ z} := by rfl

/-- Adjacency characterization for `eraseLeafGraph`. -/
@[simp]
theorem eraseLeafGraph_adj_iff (Γ : SimpleGraph V) (z : V) (x y : {v : V // v ≠ z}) :
    (eraseLeafGraph Γ z).Adj x y ↔ Γ.Adj x.1 y.1 := by rfl

/-- Every finite tree on `V` with at least two vertices has a leaf `z` with a unique neighbor
`p`. -/
theorem exists_leaf_of_isTree [Fintype V] (hΓ : Γ.IsTree)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ z p : V, z ≠ p ∧ Γ.Adj p z ∧ ∀ w : V, Γ.Adj w z → w = p := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let o : V := Classical.arbitrary V
  obtain ⟨z, _, hz_max⟩ :=
    Finset.univ.exists_max_image (fun v : V ↦ Γ.dist o v) Finset.univ_nonempty
  have hzo : z ≠ o := by
    intro h0
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne o
    have hpos := hΓ.connected.pos_dist_of_ne hw.symm
    have hle := hz_max w (Finset.mem_univ w)
    rw [h0, SimpleGraph.dist_self] at hle
    omega
  let p : V := hΓ.treeParent o z
  refine ⟨z, p, (hΓ.isChild_treeParent hzo).ne.symm, hΓ.adj_treeParent hzo, fun w hw ↦ ?_⟩
  rcases hΓ.adj_iff_isChild_or_isChild (o := o) |>.mp hw with hwz | hzw
  · exact ((hΓ.treeParent_eq_iff hzo).mpr hwz).symm
  · have hlt := hzw.vertexLength_eq
    have hle : Γ.dist o w ≤ Γ.dist o z := hz_max w (Finset.mem_univ w)
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlt
    omega

/-- Removing a degree-one leaf `z` from a tree yields an induced tree on `{v : V // v ≠ z}`. -/
theorem isTree_eraseLeafGraph (hΓ : Γ.IsTree)
    {z p : V} (hzp : z ≠ p) (hpz : Γ.Adj p z) (huniq : ∀ w : V, Γ.Adj w z → w = p) :
    (eraseLeafGraph Γ z).IsTree := by
  let Γ' := eraseLeafGraph Γ z
  have hconn : Γ'.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨p, hzp.symm⟩, fun v ↦ ?_⟩
    have hvz : v.1 ≠ z := v.2
    let w : Γ.Walk p v.1 := hΓ.uniquePath p v.1
    have hno : z ∉ w.support := by
      intro hzmem
      have hwpath := hΓ.uniquePath_isPath p v.1
      have hlen_pz : hΓ.uniquePath p z = SimpleGraph.Walk.cons hpz .nil :=
        (hΓ.uniquePath_eq_of_isPath (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simp [hzp.symm]))).symm
      have htake := hΓ.uniquePath_append_of_mem_support (u := p) (v := z) (w := v.1) hzmem
      have hzv_not_nil : ¬ (hΓ.uniquePath z v.1).Nil := SimpleGraph.Walk.not_nil_of_ne hvz.symm
      let q := (hΓ.uniquePath z v.1).snd
      have hzq : Γ.Adj q z := ((hΓ.uniquePath z v.1).adj_snd hzv_not_nil).symm
      have hqp : q = p := huniq q hzq
      have hqmem : q ∈ (hΓ.uniquePath z v.1).support.tail := by
        simpa [q] using SimpleGraph.Walk.snd_mem_tail_support hzv_not_nil
      have hw_dup : (hΓ.uniquePath p v.1).support.Nodup := hwpath.support_nodup
      rw [← htake, SimpleGraph.Walk.support_append, hlen_pz] at hw_dup
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.cons_append, List.nil_append, List.nodup_cons] at hw_dup
      have hpmem : p ∈ (hΓ.uniquePath z v.1).support.tail := hqp ▸ hqmem
      exact hw_dup.1 (List.mem_cons_of_mem z hpmem)
    exact ⟨w.induce {x : V | x ≠ z} (fun x hx hxz ↦ hno (hxz ▸ hx))⟩
  have hacyc : Γ'.IsAcyclic := by
    intro v c hc
    have hmap :
        (c.map (SimpleGraph.Embedding.induce (G := Γ) {x : V | x ≠ z}).toHom).IsCycle :=
      hc.map (SimpleGraph.Embedding.induce (G := Γ) {x : V | x ≠ z}).injective
    exact hΓ.isAcyclic _ hmap
  exact ⟨hconn, hacyc⟩

/-- Every edge listing of a finite tree on `V` has length `Fintype.card V - 1`. -/
theorem isTreeEdgeListing_card_eq [Fintype V] (Γ : SimpleGraph V) (hΓ : Γ.IsTree)
    {m : ℕ} {edges : Fin m → V × V} (hE : IsTreeEdgeListing Γ edges) :
    m + 1 = Fintype.card V := by
  classical
  rw [isTreeEdgeListing_iff] at hE
  have hcard_edgeFinset := hΓ.card_edgeFinset
  let f : Fin m → Γ.edgeFinset := fun k ↦
    ⟨s((edges k).1, (edges k).2), SimpleGraph.mem_edgeFinset.mpr (hE.1 k)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun k₁ k₂ h ↦ hE.2.1 (congrArg Subtype.val h), fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨k, hk⟩ := hE.2.2 ((SimpleGraph.mem_edgeSet Γ).mp (SimpleGraph.mem_edgeFinset.mp he))
      exact ⟨k, Subtype.ext hk⟩
  have hcard : m = Γ.edgeFinset.card := by
    simpa [SimpleGraph.edgeFinset, Fintype.card_coe] using Fintype.card_of_bijective hbij
  omega

/-- Every finite tree on `V` with `Fintype.card V = m + 1` admits a vertex bijection
`Fin (m + 1) ≃ V` and an edge listing `Fin m → V × V`. -/
theorem exists_treeEdgeListing [Fintype V] (Γ : SimpleGraph V) (hΓ : Γ.IsTree)
    {m : ℕ} (hm : Fintype.card V = m + 1) :
    ∃ (_ : Fin (m + 1) ≃ V) (edges : Fin m → V × V), IsTreeEdgeListing Γ edges := by
  classical
  have hcard_e : Fintype.card Γ.edgeFinset = m := by
    have := hΓ.card_edgeFinset
    rw [Fintype.card_coe]
    omega
  let eV : Fin (m + 1) ≃ V := (Fintype.equivFinOfCardEq hm).symm
  let eE : Fin m ≃ Γ.edgeFinset := (Fintype.equivFinOfCardEq hcard_e).symm
  have hsurj : ∀ s : Sym2 V, ∃ p : V × V, s(p.1, p.2) = s := fun s ↦ by
    induction s using Sym2.ind with
    | _ a b => exact ⟨(a, b), rfl⟩
  let pick : Sym2 V → V × V := fun s ↦ (hsurj s).choose
  have hpick : ∀ s : Sym2 V, s((pick s).1, (pick s).2) = s := fun s ↦
    (hsurj s).choose_spec
  let edges : Fin m → V × V := fun k ↦ pick (eE k).1
  refine ⟨eV, edges, ?_⟩
  rw [isTreeEdgeListing_iff]
  refine ⟨fun k ↦ ?_, fun k₁ k₂ h ↦ ?_, fun a b hab ↦ ?_⟩
  · have hmem := (eE k).2
    rw [SimpleGraph.mem_edgeFinset] at hmem
    have hk : s((edges k).1, (edges k).2) = (eE k).1 := hpick (eE k).1
    exact (SimpleGraph.mem_edgeSet Γ).mp (hk ▸ hmem)
  · have h1 := hpick (eE k₁).1
    have h2 := hpick (eE k₂).1
    exact eE.injective (Subtype.ext (h1.symm.trans (h.trans h2)))
  · obtain ⟨k, hk⟩ := eE.surjective ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab⟩
    exact ⟨k, (hpick (eE k).1).trans (congrArg Subtype.val hk)⟩

end TreeInduction

/-! ### 2. Monic monomial properties of tree generators -/

section TreeMonomials

/-- When `u : V → V → MvPolynomial σ R` assigns monic monomials on edges of `Γ`, every
`substitutedTreeGen hΓ u j` is a monic monomial. -/
theorem isMonicMonomial_substitutedTreeGen {V σ R : Type*} [CommSemiring R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {u : V → V → MvPolynomial σ R}
    (hu : ∀ i j, Γ.Adj i j → IsMonicMonomial (u i j)) (j : V) :
    IsMonicMonomial (substitutedTreeGen hΓ u j) := by
  classical
  rw [substitutedTreeGen_def]
  exact IsMonicMonomial.prod _ fun i hi ↦
    hu i (firstStep hΓ i j) (adj_firstStep hΓ (Finset.ne_of_mem_erase hi))

/-- Explicit exponent existence form of `isMonicMonomial_substitutedTreeGen`. -/
theorem exists_monomial_substitutedTreeGen {V σ R : Type*} [CommSemiring R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {u : V → V → MvPolynomial σ R}
    (hu : ∀ i j, Γ.Adj i j → ∃ α : σ →₀ ℕ, u i j = MvPolynomial.monomial α 1) (j : V) :
    ∃ α : σ →₀ ℕ, substitutedTreeGen hΓ u j = MvPolynomial.monomial α 1 :=
  isMonicMonomial_iff.mp (isMonicMonomial_substitutedTreeGen hΓ
    (fun i k hik ↦ isMonicMonomial_iff.mpr (hu i k hik)) j)

/-- Every generic tree generator `genericTreeGen hΓ j` is a monic monomial. -/
theorem isMonicMonomial_genericTreeGen {V R : Type*} [CommSemiring R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (j : V) :
    IsMonicMonomial (genericTreeGen (R := R) hΓ j) := by
  classical
  rw [genericTreeGen_def]
  exact IsMonicMonomial.prod _ fun i _ ↦ isMonicMonomial_X _

/-- Explicit monic monomial representation of `genericTreeGen hΓ j`. -/
theorem genericTreeGen_eq_monomial {V R : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (j : V) :
    genericTreeGen (R := R) hΓ j = MvPolynomial.monomial
      (∑ i ∈ Finset.univ.erase j, Finsupp.single (i, firstStep hΓ i j) 1) (1 : R) := by
  classical
  rw [genericTreeGen_def]
  have hfun : ∀ i : V, MvPolynomial.X (i, firstStep hΓ i j) =
      MvPolynomial.monomial (Finsupp.single (i, firstStep hΓ i j) 1) (1 : R) := fun i ↦ by
    simp [MvPolynomial.X]
  simp_rw [hfun]
  induction Finset.univ.erase j using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, MvPolynomial.monomial_mul_monomial,
        mul_one]

private lemma finset_sum_finsupp_apply {ι σ β : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → σ →₀ β) (x : σ) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.add_apply, ih]

/-- Exponent `(a, b)` of `genericTreeGen hΓ j` equals `1` if `a ≠ j ∧ b = firstStep hΓ a j`, and
`0` otherwise. -/
theorem coeff_genericTreeGen_exponent {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (j a b : V) :
    (∑ i ∈ Finset.univ.erase j, Finsupp.single (i, firstStep hΓ i j) 1) (a, b) =
      if a ≠ j ∧ b = firstStep hΓ a j then 1 else 0 := by
  classical
  rw [finset_sum_finsupp_apply]
  by_cases ha : a ∈ Finset.univ.erase j
  · have hne : a ≠ j := Finset.ne_of_mem_erase ha
    rw [Finset.sum_eq_single a]
    · simp [Finsupp.single_apply, hne, eq_comm]
    · intro i _ hia
      simp [Prod.mk.injEq, hia]
    · intro h
      exact absurd ha h
  · have heq : a = j := by
      by_contra h
      exact ha (Finset.mem_erase.mpr ⟨h, Finset.mem_univ a⟩)
    subst heq
    rw [ite_eq_right_iff.mpr fun h ↦ absurd rfl h.1]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : i ≠ a := Finset.ne_of_mem_erase hi
    simp [Prod.mk.injEq, hne]

/-- Formula for `monicExponent (genericTreeGen hΓ j)` over a nontrivial semiring. -/
theorem monicExponent_genericTreeGen {V R : Type*} [CommSemiring R] [Nontrivial R] [Fintype V]
    [DecidableEq V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (j : V) :
    monicExponent (genericTreeGen (R := R) hΓ j) =
      ∑ i ∈ Finset.univ.erase j, Finsupp.single (i, firstStep hΓ i j) 1 := by
  rw [genericTreeGen_eq_monomial, monicExponent_monomial_one]

/-- Entrywise evaluation of `monicExponent (genericTreeGen hΓ j)`. -/
@[simp]
theorem monicExponent_genericTreeGen_apply {V R : Type*} [CommSemiring R] [Nontrivial R]
    [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (j a b : V) :
    monicExponent (genericTreeGen (R := R) hΓ j) (a, b) =
      if a ≠ j ∧ b = firstStep hΓ a j then 1 else 0 := by
  rw [monicExponent_genericTreeGen, coeff_genericTreeGen_exponent]

/-- Total degree of each generic tree generator `genericTreeGen hΓ j` equals `Fintype.card V - 1`.
-/
theorem degree_monicExponent_genericTreeGen {V R : Type*} [CommSemiring R] [Nontrivial R]
    [Fintype V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (j : V) :
    (monicExponent (genericTreeGen (R := R) hΓ j)).degree = Fintype.card V - 1 := by
  classical
  rw [monicExponent_genericTreeGen, map_sum]
  simp [Finsupp.degree_single, Finset.card_erase_of_mem (Finset.mem_univ j)]

/-- Over a nontrivial coefficient semiring, the map `j ↦ genericTreeGen hΓ j` is injective. -/
theorem genericTreeGen_injective {V R : Type*} [CommSemiring R] [Nontrivial R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    Function.Injective (genericTreeGen (R := R) hΓ) := by
  classical
  intro j₁ j₂ h
  by_contra hne
  have hexp := congrArg (fun p ↦ monicExponent p (j₂, firstStep hΓ j₂ j₁)) h
  rw [monicExponent_genericTreeGen_apply, monicExponent_genericTreeGen_apply] at hexp
  simp [Ne.symm hne] at hexp

private lemma genericTreeIdeal_eq_span_monomial (R : Type*) [CommSemiring R] {V : Type*}
    [Fintype V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    genericTreeIdeal R hΓ =
      Ideal.span ((fun β : (V × V) →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
        Set.range fun j ↦ monicExponent (genericTreeGen (R := R) hΓ j)) := by
  rw [genericTreeIdeal_def, ← Set.range_comp]
  congr 1
  ext p
  simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (monomial_monicExponent
      (isMonicMonomial_genericTreeGen hΓ j)).trans hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, (monomial_monicExponent
      (isMonicMonomial_genericTreeGen hΓ j)).symm.trans hj⟩⟩

/-- Every generic tree ideal `genericTreeIdeal R hΓ` is a monomial ideal. -/
theorem isMonomialIdeal_genericTreeIdeal (R : Type*) [CommSemiring R] {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    MvPolynomial.IsMonomialIdeal (genericTreeIdeal R hΓ) :=
  (genericTreeIdeal_eq_span_monomial R hΓ) ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- Over a nontrivial semiring, the minimal monomial exponents of `genericTreeIdeal R hΓ` are
precisely the exponents of `genericTreeGen hΓ j` for `j : V`. -/
theorem minimalMonomialExponents_genericTreeIdeal (R : Type*) [CommSemiring R] [Nontrivial R]
    {V : Type*} [Fintype V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    MvPolynomial.minimalMonomialExponents (genericTreeIdeal R hΓ) =
      Set.range fun j ↦ monicExponent (genericTreeGen (R := R) hΓ j) := by
  classical
  have hmon : MvPolynomial.IsMonomialIdeal (genericTreeIdeal R hΓ) :=
    isMonomialIdeal_genericTreeIdeal R hΓ
  refine (hmon.eq_minimalMonomialExponents_iff.mpr
    ⟨?_, genericTreeIdeal_eq_span_monomial R hΓ⟩).symm
  rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne hle
  have hj : j₁ ≠ j₂ := fun hj ↦ hne (hj ▸ rfl)
  have hle' := hle (j₂, firstStep hΓ j₂ j₁)
  simp only [monicExponent_genericTreeGen_apply] at hle'
  simp [hj.symm] at hle'

end TreeMonomials

/-! ### 3. Leaf-removal minor recursion and signed maximal minor formula -/

section TreeMinorFormula

private lemma firstStep_eraseLeafGraph_eq {V : Type*} (Γ : SimpleGraph V) (hΓ : Γ.IsTree)
    {z : V} (hΓ' : (eraseLeafGraph Γ z).IsTree) (a b : {v : V // v ≠ z}) :
    (firstStep hΓ' a b).1 = firstStep hΓ a.1 b.1 := by
  by_cases hab : a = b
  · subst hab; simp
  let emb : eraseLeafGraph Γ z ↪g Γ := SimpleGraph.Embedding.induce {v : V | v ≠ z}
  have hp_map : ((hΓ'.uniquePath a b).map emb.toHom).IsPath :=
    (hΓ'.uniquePath_isPath a b).map emb.injective
  have heq : (hΓ'.uniquePath a b).map emb.toHom = hΓ.uniquePath a.1 b.1 :=
    hΓ.uniquePath_eq_of_isPath hp_map
  rw [firstStep_def, firstStep_def, ← heq, SimpleGraph.Walk.snd]
  have hgv := SimpleGraph.Walk.getVert_map emb.toHom (hΓ'.uniquePath a b) 1
  simpa [emb] using hgv.symm

private lemma firstStep_to_leaf {V : Type*} (Γ : SimpleGraph V) (hΓ : Γ.IsTree)
    {z p : V} (hpz : Γ.Adj p z) {i : V} (hiz : i ≠ z) (hip : i ≠ p) :
    firstStep hΓ i z = firstStep hΓ i p :=
  firstStep_eq_firstStep_of_adj hΓ hpz.symm hiz hip

private lemma substitutedTreeGen_leaf {V R : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {z p : V} (hzp : z ≠ p) (hpz : Γ.Adj p z)
    (hΓ' : (eraseLeafGraph Γ z).IsTree) (u : V → V → R) :
    substitutedTreeGen hΓ u z =
      u p z * substitutedTreeGen hΓ' (fun x y ↦ u x.1 y.1) ⟨p, hzp.symm⟩ := by
  let V' := {v : V // v ≠ z}
  rw [substitutedTreeGen_def, substitutedTreeGen_def]
  have hfin_eq : (Finset.univ.erase z : Finset V) =
      insert p ((Finset.univ.erase ⟨p, hzp.symm⟩ : Finset V').image Subtype.val) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_image, Subtype.exists, ne_eq, exists_and_right, exists_eq_right]
    constructor
    · intro hxz
      by_cases hxp : x = p
      · exact Or.inl hxp
      · exact Or.inr ⟨hxz, fun h ↦ hxp (congrArg Subtype.val h)⟩
    · rintro (rfl | ⟨hxz, _⟩)
      · exact hzp.symm
      · exact hxz
  have hp_not_mem : p ∉ (Finset.univ.erase ⟨p, hzp.symm⟩ : Finset V').image Subtype.val := by
    simp
  rw [hfin_eq, Finset.prod_insert hp_not_mem,
    Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), firstStep_eq_of_adj hΓ hpz]
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hxp : x.1 ≠ p := fun h ↦ Finset.ne_of_mem_erase hx (Subtype.ext h)
  rw [firstStep_to_leaf Γ hΓ hpz x.2 hxp, ← firstStep_eraseLeafGraph_eq Γ hΓ hΓ' x ⟨p, hzp.symm⟩]

private lemma edgeRelationRow_subtype {V R : Type*} [CommRing R] [DecidableEq V]
    (P : V → Prop) [DecidableEq {v : V // P v}] (u : V → V → R)
    (a b l : {v : V // P v}) :
    edgeRelationRow (fun x y : {v : V // P v} ↦ u x.1 y.1) (a, b) l =
      edgeRelationRow u (a.1, b.1) l.1 := by
  rw [edgeRelationRow_def, edgeRelationRow_def]
  by_cases hab : a = b
  · simp [hab]
  · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    by_cases hla : l = a
    · simp [hab, hab', hla]
    · have hla' : l.1 ≠ a.1 := fun h ↦ hla (Subtype.ext h)
      by_cases hlb : l = b
      · simp [hab, Ne.symm hab, hab', Ne.symm hab', hlb]
      · have hlb' : l.1 ≠ b.1 := fun h ↦ hlb (Subtype.ext h)
        simp [hab, hab', hla, hla', hlb, hlb']

private lemma substitutedTreeGen_ne_leaf {V R : Type*} [CommSemiring R] [Fintype V]
    [DecidableEq V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {z p : V}
    (huniq : ∀ w : V, Γ.Adj w z → w = p) (hΓ' : (eraseLeafGraph Γ z).IsTree) (u : V → V → R)
    (j : {v : V // v ≠ z}) :
    substitutedTreeGen hΓ u j.1 =
      u z p * substitutedTreeGen hΓ' (fun x y ↦ u x.1 y.1) j := by
  let V' := {v : V // v ≠ z}
  rw [substitutedTreeGen_def, substitutedTreeGen_def]
  have hfin_eq : (Finset.univ.erase j.1 : Finset V) =
      insert z ((Finset.univ.erase j : Finset V').image Subtype.val) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_image, Subtype.exists, ne_eq, exists_and_right, exists_eq_right]
    constructor
    · intro hxj
      by_cases hxz : x = z
      · exact Or.inl hxz
      · exact Or.inr ⟨hxz, fun h ↦ hxj (congrArg Subtype.val h)⟩
    · rintro (rfl | ⟨_, hxj⟩)
      · exact j.2.symm
      · exact fun h ↦ hxj (Subtype.ext h)
  have hz_not_mem : z ∉ (Finset.univ.erase j : Finset V').image Subtype.val := by
    simp
  rw [hfin_eq, Finset.prod_insert hz_not_mem, Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h)]
  have hbz : firstStep hΓ z j.1 = p := huniq _ (adj_firstStep hΓ j.2.symm).symm
  rw [hbz]
  congr 1
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← firstStep_eraseLeafGraph_eq Γ hΓ hΓ' x j]

private lemma rowMatrixSignedMinor_submatrix_equiv {R : Type*} [CommRing R] {m : ℕ}
    (M₁ M₂ : Matrix (Fin m) (Fin (m + 1)) R) (eR : Fin m ≃ Fin m)
    (eC : Fin (m + 1) ≃ Fin (m + 1))
    (hM : ∀ r c, M₂ r c = M₁ (eR r) (eC c)) (k : Fin (m + 1)) :
    ∃ s : ℤˣ, rowMatrixSignedMinor M₂ k = ((s : ℤ) : R) * rowMatrixSignedMinor M₁ (eC k) := by
  let emb₁ : Fin m ≃ {x : Fin (m + 1) // x ≠ k} :=
    { toFun := fun j ↦ ⟨k.succAbove j, k.succAbove_ne j⟩
      invFun := fun x ↦ (Fin.exists_succAbove_eq x.2).choose
      left_inv := fun j ↦ Fin.succAbove_right_injective
        (Fin.exists_succAbove_eq (k.succAbove_ne j)).choose_spec
      right_inv := fun x ↦ Subtype.ext (Fin.exists_succAbove_eq x.2).choose_spec }
  let emb₂ : Fin m ≃ {x : Fin (m + 1) // x ≠ eC k} :=
    { toFun := fun j ↦ ⟨(eC k).succAbove j, (eC k).succAbove_ne j⟩
      invFun := fun x ↦ (Fin.exists_succAbove_eq x.2).choose
      left_inv := fun j ↦ Fin.succAbove_right_injective
        (Fin.exists_succAbove_eq ((eC k).succAbove_ne j)).choose_spec
      right_inv := fun x ↦ Subtype.ext (Fin.exists_succAbove_eq x.2).choose_spec }
  let e_sub : {x : Fin (m + 1) // x ≠ k} ≃ {x : Fin (m + 1) // x ≠ eC k} :=
    { toFun := fun x ↦ ⟨eC x.1, fun h ↦ x.2 (eC.injective h)⟩
      invFun := fun y ↦ ⟨eC.symm y.1, fun h ↦ y.2 (by simp [← h])⟩
      left_inv := fun x ↦ Subtype.ext (eC.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eC.apply_symm_apply y.1) }
  let σC : Equiv.Perm (Fin m) := (emb₁.trans e_sub).trans emb₂.symm
  have hσC : ∀ j : Fin m, (eC k).succAbove (σC j) = eC (k.succAbove j) := fun j ↦ by
    have h1 := congrArg Subtype.val (emb₂.apply_symm_apply (e_sub (emb₁ j)))
    simpa [σC, emb₁, emb₂, e_sub] using h1
  have hsub : Matrix.eraseRow M₂.transpose k =
      (Matrix.eraseRow M₁.transpose (eC k)).submatrix σC eR := by
    ext j r
    simp only [Matrix.eraseRow_apply, Matrix.transpose_apply, Matrix.submatrix_apply, hM, hσC]
  have hdet : (Matrix.eraseRow M₂.transpose k).det =
      ((Equiv.Perm.sign (eR.symm.trans σC) : ℤ) : R) *
        (Matrix.eraseRow M₁.transpose (eC k)).det := by
    rw [hsub]
    have hmat : ((Matrix.eraseRow M₁.transpose (eC k)).submatrix σC eR).det =
        ((Matrix.eraseRow M₁.transpose (eC k)).submatrix (eR.symm.trans σC) id).det := by
      rw [← Matrix.det_submatrix_equiv_self eR.symm]
      congr 1; ext a b; simp [Matrix.submatrix_apply]
    rw [hmat, Matrix.det_permute]
  let u₁ : ℤˣ := (-1 : ℤˣ) ^ (k : ℕ)
  let u₂ : ℤˣ := (-1 : ℤˣ) ^ (eC k : ℕ)
  refine ⟨u₁ * Equiv.Perm.sign (eR.symm.trans σC) * u₂, ?_⟩
  rw [rowMatrixSignedMinor_def, Matrix.signedMaximalMinor_def,
    rowMatrixSignedMinor_def, Matrix.signedMaximalMinor_def, hdet]
  have hu₁ : ((u₁ : ℤ) : R) = (-1 : R) ^ (k : ℕ) := by simp [u₁]
  have hu₂ : ((u₂ : ℤ) : R) = (-1 : R) ^ (eC k : ℕ) := by simp [u₂]
  have hu2_sq : (-1 : R) ^ (eC k : ℕ) * (-1 : R) ^ (eC k : ℕ) = 1 := by
    rw [← mul_pow]; simp
  push_cast [Units.val_mul]
  rw [hu₁, hu₂]
  calc
    (-1 : R) ^ (k : ℕ) * (((Equiv.Perm.sign (eR.symm.trans σC) : ℤ) : R) *
        (Matrix.eraseRow M₁.transpose (eC k)).det)
      = (-1 : R) ^ (k : ℕ) * ((Equiv.Perm.sign (eR.symm.trans σC) : ℤ) : R) * 1 *
          (Matrix.eraseRow M₁.transpose (eC k)).det := by ring
    _ = (-1 : R) ^ (k : ℕ) * ((Equiv.Perm.sign (eR.symm.trans σC) : ℤ) : R) *
          ((-1 : R) ^ (eC k : ℕ) * (-1 : R) ^ (eC k : ℕ)) *
          (Matrix.eraseRow M₁.transpose (eC k)).det := by rw [hu2_sq]
    _ = ((-1 : R) ^ (k : ℕ) * ((Equiv.Perm.sign (eR.symm.trans σC) : ℤ) : R) *
          (-1 : R) ^ (eC k : ℕ)) *
          ((-1 : R) ^ (eC k : ℕ) * (Matrix.eraseRow M₁.transpose (eC k)).det) := by ring

private lemma rowMatrixSignedMinor_leaf_step {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 2)) R) (M' : Matrix (Fin m) (Fin (m + 1)) R)
    (p : Fin (m + 1)) (a b : R)
    (hsub : ∀ r : Fin m, ∀ c : Fin (m + 1), M r.castSucc c.castSucc = M' r c)
    (hlastCol : ∀ r : Fin m, M r.castSucc (Fin.last (m + 1)) = 0)
    (hlastRow_p : M (Fin.last m) p.castSucc = -a)
    (hlastRow_z : M (Fin.last m) (Fin.last (m + 1)) = b)
    (hlastRow_other : ∀ c : Fin (m + 1), c ≠ p → M (Fin.last m) c.castSucc = 0) :
    (∀ j : Fin (m + 1), ∃ s : ℤˣ,
      rowMatrixSignedMinor M j.castSucc = ((s : ℤ) : R) * b * rowMatrixSignedMinor M' j) ∧
    (∃ s : ℤˣ,
      rowMatrixSignedMinor M (Fin.last (m + 1)) =
        ((s : ℤ) : R) * a * rowMatrixSignedMinor M' p) := by
  constructor
  · intro j
    let A := Matrix.eraseRow M.transpose j.castSucc
    have hA_col : ∀ r : Fin m, A (Fin.last m) r.castSucc = 0 := fun r ↦ by
      simp only [A, Matrix.eraseRow_apply, Matrix.transpose_apply]
      have hne : (j.castSucc).succAbove (Fin.last m) = Fin.last (m + 1) :=
        Fin.succAbove_of_lt_succ _ _ (by simp [Fin.lt_def]; omega)
      rw [hne, hlastCol r]
    have hA_last : A (Fin.last m) (Fin.last m) = b := by
      simp only [A, Matrix.eraseRow_apply, Matrix.transpose_apply]
      have hne : (j.castSucc).succAbove (Fin.last m) = Fin.last (m + 1) :=
        Fin.succAbove_of_lt_succ _ _ (by simp [Fin.lt_def]; omega)
      rw [hne, hlastRow_z]
    have hA_sub : A.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        Matrix.eraseRow M'.transpose j := by
      ext x y
      simp only [A, Matrix.submatrix_apply, Matrix.eraseRow_apply, Matrix.transpose_apply,
        Fin.succAbove_last]
      have hs : (j.castSucc).succAbove x.castSucc = (j.succAbove x).castSucc := by
        ext
        rcases lt_or_ge x.castSucc j with hxj | hjx
        · have hxj' : x.castSucc.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hxj
          rw [Fin.succAbove_of_castSucc_lt (j.castSucc) x.castSucc hxj',
            Fin.succAbove_of_castSucc_lt j x hxj]
        · have hjx' : j.castSucc ≤ x.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hjx
          rw [Fin.succAbove_of_le_castSucc (j.castSucc) x.castSucc hjx',
            Fin.succAbove_of_le_castSucc j x hjx]
          simp
      rw [hs, hsub y (j.succAbove x)]
    have hdet : A.det = (-1 : R) ^ (m + m) * b * (Matrix.eraseRow M'.transpose j).det := by
      rw [Matrix.det_succ_row A (Fin.last m), Finset.sum_eq_single (Fin.last m)]
      · rw [Fin.val_last, hA_last, hA_sub]
      · intro c _ hc
        obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hc
        rw [hA_col r, mul_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    let s : ℤˣ := (-1 : ℤˣ) ^ ((j : ℕ) + (m + m) + (j : ℕ))
    refine ⟨s, ?_⟩
    rw [rowMatrixSignedMinor_def, Matrix.signedMaximalMinor_def]
    change (-1 : R) ^ ((j.castSucc : Fin (m + 2)) : ℕ) * A.det = _
    rw [hdet, rowMatrixSignedMinor_def, Matrix.signedMaximalMinor_def, Fin.val_castSucc]
    have hs_eq : ((s : ℤ) : R) = (-1 : R) ^ ((j : ℕ) + (m + m) + (j : ℕ)) := by simp [s]
    have hj_sq : (-1 : R) ^ (j : ℕ) * (-1 : R) ^ (j : ℕ) = 1 := by
      rw [← mul_pow]; simp
    rw [hs_eq]
    calc
      (-1 : R) ^ (j : ℕ) * ((-1 : R) ^ (m + m) * b * (Matrix.eraseRow M'.transpose j).det)
        = (-1 : R) ^ (j : ℕ) * (-1 : R) ^ (m + m) * 1 * b *
            (Matrix.eraseRow M'.transpose j).det := by ring
      _ = (-1 : R) ^ (j : ℕ) * (-1 : R) ^ (m + m) * ((-1 : R) ^ (j : ℕ) * (-1 : R) ^ (j : ℕ)) *
            b * (Matrix.eraseRow M'.transpose j).det := by rw [hj_sq]
      _ = (-1 : R) ^ ((j : ℕ) + (m + m) + (j : ℕ)) * b *
            ((-1 : R) ^ (j : ℕ) * (Matrix.eraseRow M'.transpose j).det) := by
          simp only [pow_add]; ring
  · let B := Matrix.eraseRow M.transpose (Fin.last (m + 1))
    have hB_row : ∀ i : Fin (m + 1), B i (Fin.last m) = M (Fin.last m) i.castSucc := fun i ↦ by
      simp [B, Matrix.eraseRow_apply, Matrix.transpose_apply]
    have hB_sub : B.submatrix p.succAbove (Fin.last m).succAbove =
        Matrix.eraseRow M'.transpose p := by
      ext x y
      simp only [B, Matrix.submatrix_apply, Matrix.eraseRow_apply, Matrix.transpose_apply,
        Fin.succAbove_last]
      exact hsub y (p.succAbove x)
    have hdetB : B.det = (-1 : R) ^ ((p : ℕ) + m) * (-a) *
        (Matrix.eraseRow M'.transpose p).det := by
      rw [Matrix.det_succ_column B (Fin.last m), Finset.sum_eq_single p]
      · rw [Fin.val_last, hB_row p, hlastRow_p, hB_sub]
      · intro i _ hip
        rw [hB_row i, hlastRow_other i hip, mul_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    let s : ℤˣ := (-1 : ℤˣ) ^ ((m + 1) + ((p : ℕ) + m) + 1 + (p : ℕ))
    refine ⟨s, ?_⟩
    rw [rowMatrixSignedMinor_def, Matrix.signedMaximalMinor_def]
    change (-1 : R) ^ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) * B.det = _
    rw [hdetB, rowMatrixSignedMinor_def, Matrix.signedMaximalMinor_def, Fin.val_last]
    have hs_eq : ((s : ℤ) : R) = (-1 : R) ^ ((m + 1) + ((p : ℕ) + m) + 1 + (p : ℕ)) := by simp [s]
    have hp_sq : (-1 : R) ^ (p : ℕ) * (-1 : R) ^ (p : ℕ) = 1 := by
      rw [← mul_pow]; simp
    rw [hs_eq]
    calc
      (-1 : R) ^ (m + 1) * ((-1 : R) ^ ((p : ℕ) + m) * (-a) *
          (Matrix.eraseRow M'.transpose p).det)
        = (-1 : R) ^ (m + 1) * (-1 : R) ^ ((p : ℕ) + m) * (-1 : R) ^ 1 * 1 * a *
            (Matrix.eraseRow M'.transpose p).det := by ring
      _ = (-1 : R) ^ (m + 1) * (-1 : R) ^ ((p : ℕ) + m) * (-1 : R) ^ 1 *
            ((-1 : R) ^ (p : ℕ) * (-1 : R) ^ (p : ℕ)) * a *
            (Matrix.eraseRow M'.transpose p).det := by rw [hp_sq]
      _ = (-1 : R) ^ ((m + 1) + ((p : ℕ) + m) + 1 + (p : ℕ)) * a *
            ((-1 : R) ^ (p : ℕ) * (Matrix.eraseRow M'.transpose p).det) := by
          simp only [pow_add]; ring

/-- General minor product formula for arbitrary edge values `u : V → V → R`: up to a sign unit
`s : ℤˣ`, the `j`-th signed maximal minor of the `m × (m + 1)` tree relation matrix equals
`substitutedTreeGen hΓ u (verts j)`. -/
theorem rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod {R : Type*} [CommRing R] :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree)
      (verts : Fin (m + 1) ≃ V) (edges : Fin m → V × V), IsTreeEdgeListing Γ edges →
      ∀ (u : V → V → R) (j : Fin (m + 1)),
        ∃ s : ℤˣ,
          rowMatrixSignedMinor
              (Matrix.of fun k l ↦ edgeRelationRow u (edges k) (verts l)) j =
            ((s : ℤ) : R) * substitutedTreeGen hΓ u (verts j)
  | 0, V, _, _, Γ, hΓ, verts, edges, _hE, u, j => by
      have hcard : Fintype.card V = 1 := by simpa using Fintype.card_congr verts.symm
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨1, ?_⟩
      fin_cases j
      rw [rowMatrixSignedMinor_def, Matrix.signedMaximalMinor_fin_one, substitutedTreeGen_def]
      have hempty : Finset.univ.erase (verts 0) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x hx ↦
          Finset.ne_of_mem_erase hx (Subsingleton.elim x (verts 0))
      simp [hempty]
  | m + 1, V, _, _, Γ, hΓ, verts, edges, hE, u, j => by
      classical
      rw [isTreeEdgeListing_iff] at hE
      have hcardV : Fintype.card V = m + 2 := by simpa using Fintype.card_congr verts.symm
      obtain ⟨z, p, hzp, hpz, huniq⟩ := exists_leaf_of_isTree hΓ (by omega)
      let V' := {v : V // v ≠ z}
      have hΓ' : (eraseLeafGraph Γ z).IsTree := isTree_eraseLeafGraph hΓ hzp hpz huniq
      obtain ⟨k_leaf, hk_leaf⟩ := hE.2.2 hpz
      let eR : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap (Fin.last m) k_leaf
      have heR_last : eR (Fin.last m) = k_leaf := by simp [eR]
      let k_z : Fin (m + 1 + 1) := verts.symm z
      let eC : Fin (m + 1 + 1) ≃ Fin (m + 1 + 1) := Equiv.swap (Fin.last (m + 1)) k_z
      have heC_last : verts (eC (Fin.last (m + 1))) = z := by simp [eC, k_z]
      have hne_z : ∀ c : Fin (m + 1), verts (eC c.castSucc) ≠ z := fun c h ↦ by
        have h1 : eC c.castSucc = k_z := verts.injective (h.trans (verts.apply_symm_apply z).symm)
        have h2 : eC c.castSucc = eC (Fin.last (m + 1)) := by simpa [eC] using h1
        exact Fin.castSucc_ne_last c (eC.injective h2)
      let verts'fun : Fin (m + 1) → V' := fun c ↦ ⟨verts (eC c.castSucc), hne_z c⟩
      have hverts'_inj : Function.Injective verts'fun := fun c₁ c₂ h ↦ by
        have := congrArg Subtype.val h
        exact Fin.castSucc_injective _ (eC.injective (verts.injective this))
      have hcardV' : Fintype.card V' = m + 1 := by
        have := Fintype.card_subtype_compl (fun v : V ↦ v = z)
        simp [V', hcardV] at this ⊢
      let verts' : Fin (m + 1) ≃ V' :=
        Equiv.ofBijective verts'fun ((Fintype.bijective_iff_injective_and_card verts'fun).mpr
          ⟨hverts'_inj, by simpa using hcardV'.symm⟩)
      let p_fin : Fin (m + 1) := verts'.symm ⟨p, hzp.symm⟩
      have hp_fin : verts (eC p_fin.castSucc) = p :=
        congrArg Subtype.val (verts'.apply_symm_apply ⟨p, hzp.symm⟩)
      have hne_leaf_vert : ∀ r : Fin m, (edges (eR r.castSucc)).1 ≠ z ∧
          (edges (eR r.castSucc)).2 ≠ z := fun r ↦ by
        have he_adj := hE.1 (eR r.castSucc)
        have hne_k : eR r.castSucc ≠ k_leaf := fun h ↦ by
          have : r.castSucc = Fin.last m := eR.injective (h.trans heR_last.symm)
          exact Fin.castSucc_ne_last r this
        have hne_sym : s((edges (eR r.castSucc)).1, (edges (eR r.castSucc)).2) ≠ s(p, z) :=
          fun h ↦ hne_k (hE.2.1 (h.trans hk_leaf.symm))
        refine ⟨fun h1 ↦ hne_sym ?_, fun h2 ↦ hne_sym ?_⟩
        · have hadj1 : Γ.Adj (edges (eR r.castSucc)).2 z := h1 ▸ he_adj.symm
          rw [huniq _ hadj1, h1]
          exact Sym2.eq_swap
        · have hadj2 : Γ.Adj (edges (eR r.castSucc)).1 z := h2 ▸ he_adj
          rw [huniq _ hadj2, h2]
      let edges' : Fin m → V' × V' := fun r ↦
        (⟨(edges (eR r.castSucc)).1, (hne_leaf_vert r).1⟩,
         ⟨(edges (eR r.castSucc)).2, (hne_leaf_vert r).2⟩)
      have hE' : IsTreeEdgeListing (eraseLeafGraph Γ z) edges' := by
        rw [isTreeEdgeListing_iff]
        refine ⟨fun r ↦ hE.1 (eR r.castSucc), fun r₁ r₂ hr ↦ ?_, fun a b hab ↦ ?_⟩
        · have h1 : s((edges (eR r₁.castSucc)).1, (edges (eR r₁.castSucc)).2) =
              s((edges (eR r₂.castSucc)).1, (edges (eR r₂.castSucc)).2) := by
            have := congrArg (Sym2.map Subtype.val) hr
            simpa [edges'] using this
          exact Fin.castSucc_injective _ (eR.injective (hE.2.1 h1))
        · rw [eraseLeafGraph_adj_iff] at hab
          obtain ⟨k, hk⟩ := hE.2.2 hab
          have hk_ne : k ≠ k_leaf := fun h ↦ by
            rw [h, hk_leaf] at hk
            have hz_mem : z ∈ s(a.1, b.1) := by
              rw [← hk]
              exact Sym2.mem_mk_right p z
            rcases Sym2.mem_iff.mp hz_mem with hza | hzb
            · exact a.2 hza.symm
            · exact b.2 hzb.symm
          obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.mpr
            (show eR.symm k ≠ Fin.last m from fun h ↦ hk_ne (by rw [← heR_last, ← h]; simp))
          refine ⟨r, ?_⟩
          have heq : s((edges (eR r.castSucc)).1, (edges (eR r.castSucc)).2) = s(a.1, b.1) := by
            rw [hr, Equiv.apply_symm_apply, hk]
          apply Sym2.ext
          intro x
          have hmem := congrArg (x.1 ∈ ·) heq
          simpa [edges', Sym2.mem_iff, Subtype.ext_iff] using hmem
      let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1 + 1)) R :=
        Matrix.of fun k l ↦ edgeRelationRow u (edges k) (verts l)
      let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1 + 1)) R :=
        Matrix.of fun k l ↦ M₁ (eR k) (eC l)
      let M' : Matrix (Fin m) (Fin (m + 1)) R :=
        Matrix.of fun r c ↦ edgeRelationRow (fun x y : V' ↦ u x.1 y.1) (edges' r) (verts' c)
      have hleaf_pair : (edges k_leaf = (p, z)) ∨ (edges k_leaf = (z, p)) := by
        have hmk : s((edges k_leaf).1, (edges k_leaf).2) = s(p, z) := hk_leaf
        rcases Sym2.eq_iff.mp hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
      have hsub : ∀ r : Fin m, ∀ c : Fin (m + 1),
          M₂ r.castSucc c.castSucc = M' r c := fun r c ↦ by
        simp only [M₂, M₁, M', Matrix.of_apply, verts', verts'fun, Equiv.coe_ofBijective]
        exact (edgeRelationRow_subtype (fun v : V ↦ v ≠ z) u (edges' r).1 (edges' r).2
          ⟨verts (eC c.castSucc), hne_z c⟩).symm
      have hlastCol : ∀ r : Fin m, M₂ r.castSucc (Fin.last (m + 1)) = 0 := fun r ↦ by
        simp only [M₂, M₁, Matrix.of_apply, heC_last]
        exact edgeRelationRow_of_ne u (hne_leaf_vert r).1.symm (hne_leaf_vert r).2.symm
      have hp_eq : verts' p_fin = ⟨p, hzp.symm⟩ := verts'.apply_symm_apply ⟨p, hzp.symm⟩
      have hprod_z : substitutedTreeGen hΓ u (verts (eC (Fin.last (m + 1)))) =
          u p z * substitutedTreeGen hΓ' (fun x y : V' ↦ u x.1 y.1) (verts' p_fin) := by
        rw [heC_last, hp_eq]
        exact substitutedTreeGen_leaf hΓ hzp hpz hΓ' u
      have hprod_c_fn : ∀ c : Fin (m + 1),
          substitutedTreeGen hΓ u (verts (eC c.castSucc)) =
            u z p * substitutedTreeGen hΓ' (fun x y : V' ↦ u x.1 y.1) (verts' c) := fun c ↦ by
        exact substitutedTreeGen_ne_leaf hΓ huniq hΓ' u (verts' c)
      have hminor_M₂ : ∀ k : Fin (m + 1 + 1), ∃ s : ℤˣ,
          rowMatrixSignedMinor M₂ k = ((s : ℤ) : R) * substitutedTreeGen hΓ u (verts (eC k)) := by
        rcases hleaf_pair with hdir | hdir
        · have hlp : M₂ (Fin.last m) p_fin.castSucc = -u p z := by
            simp [M₂, M₁, heR_last, hdir, hp_fin, edgeRelationRow_fst u hzp.symm]
          have hlz : M₂ (Fin.last m) (Fin.last (m + 1)) = u z p := by
            simp [M₂, M₁, heR_last, hdir, heC_last, edgeRelationRow_snd u hzp.symm]
          have hlo : ∀ c : Fin (m + 1), c ≠ p_fin →
              M₂ (Fin.last m) c.castSucc = 0 := fun c hc ↦ by
            simp only [M₂, M₁, Matrix.of_apply, heR_last, hdir]
            refine edgeRelationRow_of_ne u (fun h ↦ hc ?_) (hne_z c)
            exact verts'.injective (Subtype.ext (by simp [verts', verts'fun, hp_fin, h]))
          obtain ⟨hrest, hlast⟩ := rowMatrixSignedMinor_leaf_step M₂ M' p_fin (u p z) (u z p)
            hsub hlastCol hlp hlz hlo
          intro k
          rcases Fin.eq_castSucc_or_eq_last k with ⟨c, rfl⟩ | rfl
          · obtain ⟨s₁, hs₁⟩ := hrest c
            obtain ⟨s₂, hs₂⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ' verts'
              edges' hE' (fun x y : V' ↦ u x.1 y.1) c
            refine ⟨s₁ * s₂, ?_⟩
            rw [hs₁, hs₂, hprod_c_fn c]
            push_cast [Units.val_mul]
            ring
          · obtain ⟨s₁, hs₁⟩ := hlast
            obtain ⟨s₂, hs₂⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ' verts'
              edges' hE' (fun x y : V' ↦ u x.1 y.1) p_fin
            refine ⟨s₁ * s₂, ?_⟩
            rw [hs₁, hs₂, hprod_z]
            push_cast [Units.val_mul]
            ring
        · have hlp : M₂ (Fin.last m) p_fin.castSucc = -(-u p z) := by
            simp [M₂, M₁, heR_last, hdir, hp_fin, edgeRelationRow_snd u hzp]
          have hlz : M₂ (Fin.last m) (Fin.last (m + 1)) = -(u z p) := by
            simp [M₂, M₁, heR_last, hdir, heC_last, edgeRelationRow_fst u hzp]
          have hlo : ∀ c : Fin (m + 1), c ≠ p_fin →
              M₂ (Fin.last m) c.castSucc = 0 := fun c hc ↦ by
            simp only [M₂, M₁, Matrix.of_apply, heR_last, hdir]
            refine edgeRelationRow_of_ne u (hne_z c) (fun h ↦ hc ?_)
            exact verts'.injective (Subtype.ext (by simp [verts', verts'fun, hp_fin, h]))
          obtain ⟨hrest, hlast⟩ := rowMatrixSignedMinor_leaf_step M₂ M' p_fin (-u p z) (-u z p)
            hsub hlastCol hlp hlz hlo
          intro k
          rcases Fin.eq_castSucc_or_eq_last k with ⟨c, rfl⟩ | rfl
          · obtain ⟨s₁, hs₁⟩ := hrest c
            obtain ⟨s₂, hs₂⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ' verts'
              edges' hE' (fun x y : V' ↦ u x.1 y.1) c
            refine ⟨-(s₁ * s₂), ?_⟩
            rw [hs₁, hs₂, hprod_c_fn c]
            push_cast [Units.val_neg, Units.val_mul]
            ring
          · obtain ⟨s₁, hs₁⟩ := hlast
            obtain ⟨s₂, hs₂⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ' verts'
              edges' hE' (fun x y : V' ↦ u x.1 y.1) p_fin
            refine ⟨-(s₁ * s₂), ?_⟩
            rw [hs₁, hs₂, hprod_z]
            push_cast [Units.val_neg, Units.val_mul]
            ring
      obtain ⟨s₀, hs₀⟩ := rowMatrixSignedMinor_submatrix_equiv M₁ M₂ eR eC
        (fun _ _ ↦ rfl) (eC.symm j)
      obtain ⟨s₁, hs₁⟩ := hminor_M₂ (eC.symm j)
      rw [Equiv.apply_symm_apply] at hs₀ hs₁
      refine ⟨s₀ * s₁, ?_⟩
      change rowMatrixSignedMinor M₁ j = _
      have hs₀_inv : rowMatrixSignedMinor M₁ j =
          ((s₀ : ℤ) : R) * rowMatrixSignedMinor M₂ (eC.symm j) := by
        have hmul := congrArg (((s₀ : ℤ) : R) * ·) hs₀
        have hs0_sq : ((s₀ : ℤ) : R) * ((s₀ : ℤ) : R) = 1 := by
          rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
        simpa [← mul_assoc, hs0_sq] using hmul.symm
      rw [hs₀_inv, hs₁]
      push_cast [Units.val_mul]
      ring

/-- For any vertex enumeration `verts` and edge listing `edges` of a finite tree `Γ`, the `j`-th
signed maximal minor of the generic matrix `genericMatrix verts edges` equals
`± genericTreeGen hΓ (verts j)`. -/
theorem signedMaximalMinor_genericMatrix_eq_pm_prod {V R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {m : ℕ}
    (verts : Fin (m + 1) ≃ V) (edges : Fin m → V × V) (hE : IsTreeEdgeListing Γ edges)
    (j : Fin (m + 1)) :
    ∃ s : ℤˣ,
      (genericMatrix (R := R) verts edges).transpose.signedMaximalMinor j =
        ((s : ℤ) : MvPolynomial (V × V) R) * genericTreeGen (R := R) hΓ (verts j) := by
  obtain ⟨s, hs⟩ := rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod m hΓ verts edges hE
    (genericVar (V := V) (R := R)) j
  refine ⟨s, ?_⟩
  rw [rowMatrixSignedMinor_def] at hs
  have hmat : (Matrix.of fun k l ↦
      edgeRelationRow (genericVar (V := V) (R := R)) (edges k) (verts l)) =
      genericMatrix (R := R) verts edges := by
    ext k l
    rw [Matrix.of_apply, genericMatrix_apply]
  have hgen : substitutedTreeGen hΓ (genericVar (V := V) (R := R)) (verts j) =
      genericTreeGen (R := R) hΓ (verts j) := by
    rw [substitutedTreeGen_def, genericTreeGen_def]
    simp [genericVar_apply]
  rw [hmat, hgen] at hs
  exact hs

end TreeMinorFormula

/-! ### 4. Primary decomposition of the generic tree ideal -/

section PrimaryDecomposition

private lemma rename_genericTreeGen_eraseLeafGraph {V R : Type*} [CommSemiring R] [Fintype V]
    [DecidableEq V] {Γ : SimpleGraph V} {z : V}
    (hΓ' : (eraseLeafGraph Γ z).IsTree) (j : {v : V // v ≠ z}) :
    MvPolynomial.rename (Prod.map Subtype.val Subtype.val) (genericTreeGen (R := R) hΓ' j) =
      substitutedTreeGen hΓ' (fun x y ↦ genericVar (R := R) x.1 y.1) j := by
  rw [genericTreeGen_def, substitutedTreeGen_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.rename_X, genericVar_apply, Prod.map_apply]

private lemma genericTreeGen_leaf {V R : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {z p : V} (hzp : z ≠ p) (hpz : Γ.Adj p z)
    (hΓ' : (eraseLeafGraph Γ z).IsTree) :
    genericTreeGen (R := R) hΓ z = genericVar (R := R) p z *
      MvPolynomial.rename (Prod.map Subtype.val Subtype.val)
        (genericTreeGen (R := R) hΓ' ⟨p, hzp.symm⟩) := by
  rw [rename_genericTreeGen_eraseLeafGraph hΓ']
  have h := substitutedTreeGen_leaf hΓ hzp hpz hΓ' (genericVar (V := V) (R := R))
  simpa [genericTreeGen_def, substitutedTreeGen_def, genericVar_apply] using h

private lemma genericTreeGen_ne_leaf {V R : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) {z p : V} (huniq : ∀ w : V, Γ.Adj w z → w = p)
    (hΓ' : (eraseLeafGraph Γ z).IsTree) (j : {v : V // v ≠ z}) :
    genericTreeGen (R := R) hΓ j.1 = genericVar (R := R) z p *
      MvPolynomial.rename (Prod.map Subtype.val Subtype.val) (genericTreeGen (R := R) hΓ' j) := by
  rw [rename_genericTreeGen_eraseLeafGraph hΓ']
  have h := substitutedTreeGen_ne_leaf hΓ huniq hΓ' (genericVar (V := V) (R := R)) j
  simpa [genericTreeGen_def, substitutedTreeGen_def, genericVar_apply] using h

private lemma span_pair_X_eq_span_monomial {σ R : Type*} [CommSemiring R] (x y : σ) :
    Ideal.span ({MvPolynomial.X x, MvPolynomial.X y} : Set (MvPolynomial σ R)) =
      Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        {Finsupp.single x 1, Finsupp.single y 1}) := by
  congr 1
  simp [MvPolynomial.X]

private lemma monomial_one_mem_span_pair_X_iff {σ R : Type*} [CommSemiring R] [Nontrivial R]
    (x y : σ) (α : σ →₀ ℕ) :
    MvPolynomial.monomial α (1 : R) ∈
        Ideal.span ({MvPolynomial.X x, MvPolynomial.X y} : Set (MvPolynomial σ R)) ↔
      1 ≤ α x ∨ 1 ≤ α y := by
  classical
  rw [span_pair_X_eq_span_monomial, MvPolynomial.mem_ideal_span_monomial_image]
  have hsupp : (MvPolynomial.monomial α (1 : R)).support = {α} := by
    rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
  simp [hsupp, Finsupp.single_le_iff]

private lemma genericTreeIdeal_eq_iInf_aux (R : Type*) [CommSemiring R] [Nontrivial R] :
    ∀ (m : ℕ) {V : Type*} [Fintype V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree),
      Fintype.card V = m + 1 →
      genericTreeIdeal R hΓ =
        ⨅ (i : V) (j : V) (_ : i ≠ j),
          Ideal.span {genericVar (R := R) i (firstStep hΓ i j),
            genericVar (R := R) j (lastStep hΓ i j)}
  | 0, V, _, Γ, hΓ, hm => by
      classical
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hne : Nonempty V := hΓ.connected.nonempty
      obtain ⟨v₀⟩ := hne
      have htop_lhs : genericTreeIdeal R hΓ = ⊤ := by
        rw [Ideal.eq_top_iff_one, genericTreeIdeal_def]
        have hv₀ : genericTreeGen (R := R) hΓ v₀ = 1 := by
          rw [genericTreeGen_def]
          have hempty : Finset.univ.erase v₀ = ∅ :=
            Finset.eq_empty_of_forall_notMem fun x hx ↦
              Finset.ne_of_mem_erase hx (Subsingleton.elim x v₀)
          simp [hempty]
        exact hv₀ ▸ Ideal.subset_span ⟨v₀, rfl⟩
      have htop_rhs :
          (⨅ (i : V) (j : V) (_ : i ≠ j),
            Ideal.span {genericVar (R := R) i (firstStep hΓ i j),
              genericVar (R := R) j (lastStep hΓ i j)}) = ⊤ := by
        rw [eq_top_iff]
        refine le_iInf fun i ↦ le_iInf fun j ↦ le_iInf fun hij ↦ ?_
        exact absurd (Subsingleton.elim i j) hij
      rw [htop_lhs, htop_rhs]
  | m + 1, V, _, Γ, hΓ, hm => by
      classical
      obtain ⟨z, p, hzp, hpz, huniq⟩ := exists_leaf_of_isTree hΓ (by omega)
      let V' := {v : V // v ≠ z}
      have hΓ' : (eraseLeafGraph Γ z).IsTree := isTree_eraseLeafGraph hΓ hzp hpz huniq
      have hcardV' : Fintype.card V' = m + 1 := by
        have := Fintype.card_subtype_compl (fun v : V ↦ v = z)
        simp [V', hm] at this ⊢
      have ih := genericTreeIdeal_eq_iInf_aux R m hΓ' hcardV'
      let ι : V' × V' → V × V := Prod.map Subtype.val Subtype.val
      have hι_inj : Function.Injective ι := Subtype.val_injective.prodMap Subtype.val_injective
      let J : V → V → Ideal (MvPolynomial (V × V) R) := fun i j ↦
        Ideal.span {genericVar (R := R) i (firstStep hΓ i j),
          genericVar (R := R) j (lastStep hΓ i j)}
      let K := ⨅ (i : V) (j : V) (_ : i ≠ j), J i j
      refine le_antisymm ?_ ?_
      · rw [genericTreeIdeal_def, Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, Ideal.mem_iInf]
        intro i j hij
        by_cases hiz : i = z
        · subst i
          have hjz : j ≠ z := hij.symm
          by_cases hkz : k = z
          · subst k
            rw [genericTreeGen_def, ← Finset.mul_prod_erase (Finset.univ.erase z)
              (fun r : V ↦ (MvPolynomial.X (r, firstStep hΓ r z) : MvPolynomial (V × V) R))
              (Finset.mem_erase.mpr ⟨hjz, Finset.mem_univ j⟩)]
            refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
            simp [genericVar_apply, lastStep_eq_firstStep_symm]
          · rw [genericTreeGen_def, ← Finset.mul_prod_erase (Finset.univ.erase k)
              (fun r : V ↦ (MvPolynomial.X (r, firstStep hΓ r k) : MvPolynomial (V × V) R))
              (Finset.mem_erase.mpr ⟨Ne.symm hkz, Finset.mem_univ z⟩)]
            have hzk : firstStep hΓ z k = p := huniq _ (adj_firstStep hΓ (Ne.symm hkz)).symm
            have hzj : firstStep hΓ z j = p := huniq _ (adj_firstStep hΓ hij).symm
            refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
            simp [genericVar_apply, hzk, hzj]
        · by_cases hjz : j = z
          · subst j
            by_cases hkz : k = z
            · subst k
              rw [genericTreeGen_def, ← Finset.mul_prod_erase (Finset.univ.erase z)
                (fun r : V ↦ (MvPolynomial.X (r, firstStep hΓ r z) : MvPolynomial (V × V) R))
                (Finset.mem_erase.mpr ⟨hiz, Finset.mem_univ i⟩)]
              refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
              simp [genericVar_apply]
            · rw [genericTreeGen_def, ← Finset.mul_prod_erase (Finset.univ.erase k)
                (fun r : V ↦ (MvPolynomial.X (r, firstStep hΓ r k) : MvPolynomial (V × V) R))
                (Finset.mem_erase.mpr ⟨Ne.symm hkz, Finset.mem_univ z⟩)]
              have hzk : firstStep hΓ z k = p := huniq _ (adj_firstStep hΓ (Ne.symm hkz)).symm
              have hzi : lastStep hΓ i z = p := huniq _ (adj_lastStep hΓ hiz)
              refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
              simp [genericVar_apply, hzk, hzi]
          · let i' : V' := ⟨i, hiz⟩
            let j' : V' := ⟨j, hjz⟩
            have hij' : i' ≠ j' := fun h ↦ hij (congrArg Subtype.val h)
            let J' : Ideal (MvPolynomial (V' × V') R) :=
              Ideal.span {genericVar (R := R) i' (firstStep hΓ' i' j'),
                genericVar (R := R) j' (lastStep hΓ' i' j')}
            have hmapJ :
                Ideal.map (MvPolynomial.rename (R := R) ι).toRingHom J' = J i j := by
              rw [Ideal.map_span, Set.image_pair]
              simp only [J, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, genericVar_apply,
                MvPolynomial.rename_X, ι, Prod.map_apply, firstStep_eraseLeafGraph_eq Γ hΓ hΓ',
                lastStep_eq_firstStep_symm]
              dsimp only [i', j']
            have hmem' : ∀ k' : V', genericTreeGen (R := R) hΓ' k' ∈ J' := fun k' ↦ by
              have hgen_mem : genericTreeGen (R := R) hΓ' k' ∈ genericTreeIdeal R hΓ' := by
                rw [genericTreeIdeal_def]
                exact Ideal.subset_span ⟨k', rfl⟩
              rw [ih] at hgen_mem
              exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hgen_mem i') j') hij'
            change _ ∈ J i j
            by_cases hkz : k = z
            · subst k
              rw [genericTreeGen_leaf hΓ hzp hpz hΓ']
              refine Ideal.mul_mem_left _ _ ?_
              rw [← hmapJ]
              exact Ideal.mem_map_of_mem _ (hmem' ⟨p, hzp.symm⟩)
            · rw [show k = (⟨k, hkz⟩ : V').1 from rfl, genericTreeGen_ne_leaf hΓ huniq hΓ']
              refine Ideal.mul_mem_left _ _ ?_
              rw [← hmapJ]
              exact Ideal.mem_map_of_mem _ (hmem' ⟨k, hkz⟩)
      · have hK_mon : MvPolynomial.IsMonomialIdeal K := by
          refine MvPolynomial.isMonomialIdeal_iInf fun i ↦
            MvPolynomial.isMonomialIdeal_iInf fun j ↦ MvPolynomial.isMonomialIdeal_iInf fun _ ↦ ?_
          simp only [J, genericVar_apply, span_pair_X_eq_span_monomial]
          exact MvPolynomial.isMonomialIdeal_span_monomial_image _
        change K ≤ genericTreeIdeal R hΓ
        rw [hK_mon.eq_span_monomial, Ideal.span_le]
        rintro _ ⟨α, hα, rfl⟩
        have hmem_pair : ∀ i j : V, i ≠ j →
            1 ≤ α (i, firstStep hΓ i j) ∨ 1 ≤ α (j, lastStep hΓ i j) := fun i j hij ↦ by
          have hi := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hα i) j) hij
          dsimp only [J] at hi
          rw [genericVar_apply, genericVar_apply] at hi
          exact (monomial_one_mem_span_pair_X_iff
            (i, firstStep hΓ i j) (j, lastStep hΓ i j) α).mp hi
        by_cases hzp_pos : 1 ≤ α (z, p)
        · let α' : (V' × V') →₀ ℕ := α.comapDomain ι hι_inj.injOn
          have hα'_apply : ∀ a b : V', α' (a, b) = α (a.1, b.1) := fun a b ↦
            Finsupp.comapDomain_apply ι α hι_inj.injOn (a, b)
          have hmem_K' : MvPolynomial.monomial α' (1 : R) ∈ genericTreeIdeal R hΓ' := by
            rw [ih, Ideal.mem_iInf]
            intro i'
            rw [Ideal.mem_iInf]
            intro j'
            rw [Ideal.mem_iInf]
            intro hij'
            rw [genericVar_apply, genericVar_apply, monomial_one_mem_span_pair_X_iff,
              hα'_apply, hα'_apply, firstStep_eraseLeafGraph_eq Γ hΓ hΓ',
              lastStep_eq_firstStep_symm hΓ' i' j', firstStep_eraseLeafGraph_eq Γ hΓ hΓ']
            have hp := hmem_pair i'.1 j'.1 (fun h ↦ hij' (Subtype.ext h))
            rwa [lastStep_eq_firstStep_symm hΓ i'.1 j'.1] at hp
          rw [genericTreeIdeal_eq_span_monomial R hΓ',
            MvPolynomial.mem_ideal_span_monomial_image] at hmem_K'
          have hsupp' : (MvPolynomial.monomial α' (1 : R)).support = {α'} := by
            rw [MvPolynomial.support_monomial,
              ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
          obtain ⟨_, ⟨j', rfl⟩, hj'_le⟩ := hmem_K' α' (by simp [hsupp'])
          have hle_j' : monicExponent (genericTreeGen (R := R) hΓ j'.1) ≤ α := by
            intro ⟨a, b⟩
            rw [monicExponent_genericTreeGen_apply]
            split_ifs with hab
            · by_cases haz : a = z
              · subst a
                have hbp : firstStep hΓ z j'.1 = p :=
                  huniq _ (adj_firstStep hΓ j'.2.symm).symm
                simpa [hab.2, hbp] using hzp_pos
              · let a' : V' := ⟨a, haz⟩
                have haj' : a' ≠ j' := fun h ↦ hab.1 (congrArg Subtype.val h)
                have hstep := hj'_le (a', firstStep hΓ' a' j')
                rw [monicExponent_genericTreeGen_apply,
                  ite_eq_left_iff.mpr (fun h ↦ absurd ⟨haj', rfl⟩ h),
                  hα'_apply, firstStep_eraseLeafGraph_eq Γ hΓ hΓ'] at hstep
                simpa [hab.2] using hstep
            · exact Nat.zero_le _
          have hgen_mem : MvPolynomial.monomial
              (monicExponent (genericTreeGen (R := R) hΓ j'.1)) (1 : R) ∈
              genericTreeIdeal R hΓ := by
            rw [monomial_monicExponent (isMonicMonomial_genericTreeGen hΓ j'.1),
              genericTreeIdeal_def]
            exact Ideal.subset_span ⟨j'.1, rfl⟩
          exact MvPolynomial.monomial_one_mem_of_le hle_j' hgen_mem
        · have hle_z : monicExponent (genericTreeGen (R := R) hΓ z) ≤ α := by
            intro ⟨a, b⟩
            rw [monicExponent_genericTreeGen_apply]
            split_ifs with hab
            · have hpair := hmem_pair z a hab.1.symm
              have hza : firstStep hΓ z a = p := huniq _ (adj_firstStep hΓ hab.1.symm).symm
              rw [hza] at hpair
              rcases hpair with h1 | h2
              · exact absurd h1 hzp_pos
              · rw [lastStep_eq_firstStep_symm] at h2
                simpa [hab.2] using h2
            · exact Nat.zero_le _
          have hgen_mem : MvPolynomial.monomial
              (monicExponent (genericTreeGen (R := R) hΓ z)) (1 : R) ∈
              genericTreeIdeal R hΓ := by
            rw [monomial_monicExponent (isMonicMonomial_genericTreeGen hΓ z),
              genericTreeIdeal_def]
            exact Ideal.subset_span ⟨z, rfl⟩
          exact MvPolynomial.monomial_one_mem_of_le hle_z hgen_mem

/-- Primary decomposition of a generic tree ideal `genericTreeIdeal R hΓ` over all
ordered-distinct pairs `(i, j)` with `i ≠ j`. -/
theorem genericTreeIdeal_eq_iInf (R : Type*) [CommSemiring R] {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    genericTreeIdeal R hΓ =
      ⨅ (i : V) (j : V) (_ : i ≠ j),
        Ideal.span {genericVar (R := R) i (firstStep hΓ i j),
          genericVar (R := R) j (lastStep hΓ i j)} := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hΓ.connected.nonempty
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact genericTreeIdeal_eq_iInf_aux R m hΓ hm

/-- Ordered primary decomposition of a generic tree ideal `genericTreeIdeal R hΓ` over pairs
`i < j` with respect to a linear order on `V`. -/
theorem genericTreeIdeal_eq_iInf_lt (R : Type*) [CommSemiring R] {V : Type*} [Fintype V]
    [LinearOrder V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) :
    genericTreeIdeal R hΓ =
      ⨅ (i : V) (j : V) (_ : i < j),
        Ideal.span {genericVar (R := R) i (firstStep hΓ i j),
          genericVar (R := R) j (lastStep hΓ i j)} := by
  rw [genericTreeIdeal_eq_iInf R hΓ]
  let J : V → V → Ideal (MvPolynomial (V × V) R) := fun i j ↦
    Ideal.span {genericVar (R := R) i (firstStep hΓ i j),
      genericVar (R := R) j (lastStep hΓ i j)}
  have hsymm : ∀ i j : V, J j i = J i j := fun i j ↦ by
    dsimp only [J]
    rw [firstStep_eq_lastStep_symm hΓ j i, lastStep_eq_firstStep_symm hΓ j i, Set.pair_comm]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i ↦ le_iInf fun j ↦ le_iInf fun hij ↦ ?_
    exact iInf_le_of_le i (iInf_le_of_le j (iInf_le _ hij.ne))
  · refine le_iInf fun i ↦ le_iInf fun j ↦ le_iInf fun hij ↦ ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact iInf_le_of_le i (iInf_le_of_le j (iInf_le _ hlt))
    · change ⨅ (i : V) (j : V) (_ : i < j), J i j ≤ J i j
      rw [← hsymm i j]
      exact iInf_le_of_le j (iInf_le_of_le i (iInf_le _ hgt))

end PrimaryDecomposition

/-! ### 5. Adjacency characterization via least common multiples -/

section AdjacencyCriterion

private lemma monicLcm_eq_monomial_sup {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {u v : MvPolynomial σ R} (hu : IsMonicMonomial u) (hv : IsMonicMonomial v) :
    monicLcm u v = MvPolynomial.monomial (monicExponent u ⊔ monicExponent v) 1 := by
  rw [isMonicMonomial_iff] at hu hv
  obtain ⟨α, rfl⟩ := hu
  obtain ⟨β, rfl⟩ := hv
  simp

private lemma monicExponent_monicLcm {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {u v : MvPolynomial σ R} (hu : IsMonicMonomial u) (hv : IsMonicMonomial v) :
    monicExponent (monicLcm u v) = monicExponent u ⊔ monicExponent v := by
  rw [monicLcm_eq_monomial_sup hu hv, monicExponent_monomial_one]

private lemma firstStep_eq_firstStep_of_notMem_walk {V : Type*} {Γ : SimpleGraph V}
    (hΓ : Γ.IsTree) {k : V} :
    ∀ {a b : V} (p : Γ.Walk a b), k ∉ p.support → firstStep hΓ k a = firstStep hΓ k b
  | _, _, .nil, _ => rfl
  | a, _, .cons (v := b) hadj q, hk => by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hk
      have hka : k ≠ a := hk.1
      have hkb : k ≠ b := fun h ↦ hk.2 (h ▸ SimpleGraph.Walk.start_mem_support q)
      exact (firstStep_eq_firstStep_of_adj hΓ hadj hka hkb).trans
        (firstStep_eq_firstStep_of_notMem_walk hΓ q hk.2)

private lemma firstStep_ne_iff_mem_uniquePath_support {V : Type*} {Γ : SimpleGraph V}
    (hΓ : Γ.IsTree) {i j k : V} (hkj : k ≠ j) :
    firstStep hΓ k i ≠ firstStep hΓ k j ↔ k ∈ (hΓ.uniquePath i j).support := by
  constructor
  · intro hne
    by_contra hk
    exact hne (firstStep_eq_firstStep_of_notMem_walk hΓ (hΓ.uniquePath i j) hk)
  · intro hk heq
    have hsplit := hΓ.uniquePath_append_of_mem_support hk
    have hnodup : (hΓ.uniquePath i j).support.Nodup := (hΓ.uniquePath_isPath i j).support_nodup
    rw [← hsplit, SimpleGraph.Walk.support_append] at hnodup
    have hw_tail : firstStep hΓ k j ∈ (hΓ.uniquePath k j).support.tail := by
      rw [firstStep_def]
      exact SimpleGraph.Walk.snd_mem_tail_support (SimpleGraph.Walk.not_nil_of_ne hkj)
    have hw_left : firstStep hΓ k j ∈ (hΓ.uniquePath i k).support := by
      rw [← heq, ← List.mem_reverse, ← SimpleGraph.Walk.support_reverse,
        hΓ.uniquePath_reverse i k]
      exact firstStep_mem_support hΓ
    exact (List.nodup_append.mp hnodup).2.2 (firstStep hΓ k j) hw_left (firstStep hΓ k j)
      hw_tail rfl

/-- For a tree `Γ` and vertices `i, j : V`, `Γ.Adj i j` holds if and only if
`monicLcm v_i v_j = v_j * x_{ji} = v_i * x_{ij}`. -/
theorem adj_iff_monicLcm_genericTreeGen {V R : Type*} [CommSemiring R] [Nontrivial R] [Fintype V]
    {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (i j : V) :
    Γ.Adj i j ↔
      monicLcm (genericTreeGen (R := R) hΓ i) (genericTreeGen (R := R) hΓ j) =
        genericTreeGen (R := R) hΓ j * genericVar (R := R) j i ∧
      monicLcm (genericTreeGen (R := R) hΓ i) (genericTreeGen (R := R) hΓ j) =
        genericTreeGen (R := R) hΓ i * genericVar (R := R) i j := by
  classical
  have hi_mon : IsMonicMonomial (genericTreeGen (R := R) hΓ i) :=
    isMonicMonomial_genericTreeGen hΓ i
  have hj_mon : IsMonicMonomial (genericTreeGen (R := R) hΓ j) :=
    isMonicMonomial_genericTreeGen hΓ j
  have hvi_mul : ∀ a b : V, genericTreeGen (R := R) hΓ a * genericVar (R := R) a b =
      MvPolynomial.monomial
        (monicExponent (genericTreeGen (R := R) hΓ a) + Finsupp.single (a, b) 1) (1 : R) := by
    intro a b
    conv_lhs =>
      rw [← monomial_monicExponent (isMonicMonomial_genericTreeGen (R := R) hΓ a),
        genericVar_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  constructor
  · intro hadj
    have hji_eq : monicExponent (genericTreeGen (R := R) hΓ i) ⊔
        monicExponent (genericTreeGen (R := R) hΓ j) =
        monicExponent (genericTreeGen (R := R) hΓ j) + Finsupp.single (j, i) 1 := by
      ext ⟨a, b⟩
      simp only [Finsupp.sup_apply, Finsupp.add_apply, monicExponent_genericTreeGen_apply,
        Finsupp.single_apply, Prod.mk.injEq]
      by_cases hai : a = i
      · subst hai
        simp [hadj.ne, hadj.ne.symm]
      · by_cases haj : a = j
        · subst haj
          simp only [ne_eq, hadj.ne.symm, not_false_eq_true, firstStep_eq_of_adj hΓ hadj.symm,
            true_and, not_true_eq_false, false_and, ↓reduceIte, Nat.max_zero, Nat.zero_add]
          by_cases hbi : b = i
          · simp [hbi]
          · simp [hbi, Ne.symm hbi]
        · have hstep : firstStep hΓ a i = firstStep hΓ a j :=
            firstStep_eq_firstStep_of_adj hΓ hadj hai haj
          simp [hai, haj, Ne.symm haj, hstep]
    have hij_eq : monicExponent (genericTreeGen (R := R) hΓ i) ⊔
        monicExponent (genericTreeGen (R := R) hΓ j) =
        monicExponent (genericTreeGen (R := R) hΓ i) + Finsupp.single (i, j) 1 := by
      ext ⟨a, b⟩
      simp only [Finsupp.sup_apply, Finsupp.add_apply, monicExponent_genericTreeGen_apply,
        Finsupp.single_apply, Prod.mk.injEq]
      by_cases hai : a = i
      · subst hai
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, hadj.ne,
          firstStep_eq_of_adj hΓ hadj, true_and, Nat.zero_max, Nat.zero_add]
        by_cases hbj : b = j
        · simp [hbj]
        · simp [hbj, Ne.symm hbj]
      · by_cases haj : a = j
        · subst haj
          simp [hadj.ne]
        · have hstep : firstStep hΓ a i = firstStep hΓ a j :=
            firstStep_eq_firstStep_of_adj hΓ hadj hai haj
          simp [hai, haj, Ne.symm hai, hstep]
    rw [monicLcm_eq_monomial_sup hi_mon hj_mon, hvi_mul j i, hvi_mul i j]
    exact ⟨congrArg (fun γ ↦ MvPolynomial.monomial γ (1 : R)) hji_eq,
      congrArg (fun γ ↦ MvPolynomial.monomial γ (1 : R)) hij_eq⟩
  · rintro ⟨hji, _⟩
    have hij : i ≠ j := by
      intro heq
      subst heq
      have h0 := congrArg (fun p ↦ monicExponent p (i, i)) hji
      rw [monicExponent_monicLcm hi_mon hi_mon, hvi_mul i i, monicExponent_monomial_one] at h0
      simp [monicExponent_genericTreeGen_apply] at h0
    by_contra hnadj
    obtain ⟨k, hki, hkj, hkstep⟩ := firstStep_ne_of_nonadj hΓ hij hnadj
    have h0 := congrArg (fun p ↦ monicExponent p (k, firstStep hΓ k i)) hji
    rw [monicExponent_monicLcm hi_mon hj_mon, hvi_mul j i, monicExponent_monomial_one] at h0
    simp [hki, hkj, hkstep] at h0

/-- Total degree of the monic least common multiple of `genericTreeGen hΓ i` and
`genericTreeGen hΓ j` equals `(Fintype.card V - 1) + Γ.dist i j`. -/
theorem degree_monicExponent_monicLcm_genericTreeGen {V R : Type*} [CommSemiring R] [Nontrivial R]
    [Fintype V] {Γ : SimpleGraph V} (hΓ : Γ.IsTree) (i j : V) :
    (monicExponent (monicLcm (genericTreeGen (R := R) hΓ i)
      (genericTreeGen (R := R) hΓ j))).degree = Fintype.card V - 1 + Γ.dist i j := by
  classical
  by_cases hij : i = j
  · subst hij
    have hi := isMonicMonomial_genericTreeGen (R := R) hΓ i
    rw [monicExponent_monicLcm hi hi, sup_idem, degree_monicExponent_genericTreeGen hΓ i,
      SimpleGraph.dist_self, add_zero]
  have hi_mon := isMonicMonomial_genericTreeGen (R := R) hΓ i
  have hj_mon := isMonicMonomial_genericTreeGen (R := R) hΓ j
  rw [monicExponent_monicLcm hi_mon hj_mon, Finsupp.degree_eq_sum, Fintype.sum_prod_type]
  have hrow : ∀ k : V, (∑ b : V, (monicExponent (genericTreeGen (R := R) hΓ i) ⊔
      monicExponent (genericTreeGen (R := R) hΓ j)) (k, b)) =
      1 + if k ∈ (hΓ.uniquePath i j).support ∧ k ≠ i ∧ k ≠ j then 1 else 0 := fun k ↦ by
    simp only [Finsupp.sup_apply, monicExponent_genericTreeGen_apply]
    by_cases hki : k = i
    · subst hki
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, hij, Nat.zero_max]
      rw [Finset.sum_eq_single (firstStep hΓ k j)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hkj : k = j
      · subst hkj
        simp only [ne_eq, hki, not_false_eq_true, true_and, not_true_eq_false, false_and,
          ↓reduceIte, and_false, add_zero, Nat.max_zero]
        rw [Finset.sum_eq_single (firstStep hΓ k i)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hcond : ∀ b : V, max (if k ≠ i ∧ b = firstStep hΓ k i then (1 : ℕ) else 0)
            (if k ≠ j ∧ b = firstStep hΓ k j then 1 else 0) =
            if b = firstStep hΓ k i ∨ b = firstStep hΓ k j then 1 else 0 := fun b ↦ by
          by_cases h1 : b = firstStep hΓ k i <;> by_cases h2 : b = firstStep hΓ k j <;>
            simp [hki, hkj, h1, h2] <;> split_ifs <;> omega
        simp_rw [hcond]
        by_cases hmem : k ∈ (hΓ.uniquePath i j).support
        · have hne_step : firstStep hΓ k i ≠ firstStep hΓ k j :=
            (firstStep_ne_iff_mem_uniquePath_support hΓ hkj).mpr hmem
          have hpair : (∑ b : V, if b = firstStep hΓ k i ∨ b = firstStep hΓ k j then 1 else 0) =
              2 := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            have hfilt : Finset.univ.filter (fun b : V ↦
                b = firstStep hΓ k i ∨ b = firstStep hΓ k j) =
                {firstStep hΓ k i, firstStep hΓ k j} := by
              ext b; simp
            rw [hfilt, Finset.card_pair hne_step]
          simp [hpair, hmem, hki, hkj]
        · have heq_step : firstStep hΓ k i = firstStep hΓ k j := by
            by_contra hne
            exact hmem ((firstStep_ne_iff_mem_uniquePath_support hΓ hkj).mp hne)
          have hsingle : (∑ b : V, if b = firstStep hΓ k i ∨ b = firstStep hΓ k j then 1 else 0) =
              1 := by
            simp only [heq_step, or_self]
            rw [Finset.sum_eq_single (firstStep hΓ k j)]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp [hsingle, hmem]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_boole, Nat.cast_id]
  let S : Finset V := Finset.univ.filter fun k : V ↦ k ∈ (hΓ.uniquePath i j).support
  have hS_card : S.card = Γ.dist i j + 1 := by
    have hnodup : (hΓ.uniquePath i j).support.Nodup := (hΓ.uniquePath_isPath i j).support_nodup
    have hto : S = (hΓ.uniquePath i j).support.toFinset := by
      ext k; simp [S]
    rw [hto, List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support,
      hΓ.uniquePath_length_eq_dist]
  have hi_mem : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hΓ.uniquePath i j).start_mem_support⟩
  have hj_mem : j ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hΓ.uniquePath i j).end_mem_support⟩
  have hfilt : (Finset.univ.filter fun k : V ↦
      k ∈ (hΓ.uniquePath i j).support ∧ k ≠ i ∧ k ≠ j) = (S.erase i).erase j := by
    ext k
    simp [S, and_assoc, and_left_comm, and_comm]
  have hj_erase : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj_mem⟩
  have hdist_pos : 1 ≤ Γ.dist i j := hΓ.connected.pos_dist_of_ne hij
  have hcard_V : 2 ≤ Fintype.card V :=
    Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  rw [hfilt, Finset.card_erase_of_mem hj_erase, Finset.card_erase_of_mem hi_mem, hS_card]
  omega

end AdjacencyCriterion

end Papers.arxiv_0804_0475
