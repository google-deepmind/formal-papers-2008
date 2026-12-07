module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Bokut, Yuqun Chen, Yongshan Chen,
   "Composition-Diamond Lemma for Tensor Product of Free Algebras", arXiv:0804.2115v2,
   https://arxiv.org/abs/0804.2115, DOI: https://doi.org/10.1016/j.jalgebra.2010.02.021.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_0804_2115.EisenbudLift
public import Papers.arxiv_0804_2115.MixedTensorCD
public import Papers.arxiv_0804_2115.TensorCD

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Abel

/-!
# Intended-Domain Non-Vacuity Witnesses

This module constructs concrete, non-degenerate intended-domain witnesses over `ℚ` verifying that
the joint hypotheses of the main theorems of Bokut, Chen, and Chen (`arXiv:0804.2115v2`) are
simultaneously inhabited on non-trivial algebras and ideals, with both reducible and irreducible
words and non-empty middle-monomial sets. All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_0804_2115.tensorWitnessGen`,
  `Papers.arxiv_0804_2115.isTensorGroebnerShirshovBasis_tensorWitnessSet`,
  `Papers.arxiv_0804_2115.tensorWitnessBasis`: concrete non-monomial tensor Gröbner–Shirshov
  basis `{x₁ ⊗ y₁ - x₁ ⊗ y₀}` in `ℚ⟨x₀, x₁⟩ ⊗ ℚ⟨y₀, y₁⟩` instantiating
  `tensor_composition_diamond_tfae` and `basisQuotientOfTensorGSB`, with both reducible and
  irreducible words.
- `Papers.arxiv_0804_2115.epsWitnessPoly`,
  `Papers.arxiv_0804_2115.isMinimalGroebnerBasis_epsWitnessSet`,
  `Papers.arxiv_0804_2115.isAssocGroebnerShirshovBasis_eisenbudLiftSet_epsWitness`: concrete
  minimal commutative Gröbner basis `{x₀ x₂ - x₁}` in `ℚ[x₀, x₁, x₂]` under `MonomialOrder.lex`
  with non-trivial middle monomials `x₁^n ∈ U(x₀ x₂)`, instantiating
  `isAssocGroebnerShirshovBasis_eisenbudLiftSet`.
- `Papers.arxiv_0804_2115.mixedWitnessGen`,
  `Papers.arxiv_0804_2115.isMinimalMixedGroebnerShirshovBasis_mixedWitnessSet`,
  `Papers.arxiv_0804_2115.mixedWitnessBasis`,
  `Papers.arxiv_0804_2115.isTensorGroebnerShirshovBasis_mixedLiftSet_witness`: concrete
  non-monomial minimal mixed Gröbner–Shirshov basis `{x₀ x₂ y₀ - x₁}` in `ℚ[x₀, x₁, x₂] ⊗ ℚ⟨y₀⟩`
  with non-trivial middle monomials `x₁^n ∈ U(x₀ x₂)`, instantiating
  `mixed_composition_diamond_tfae`, `basisQuotientOfMixedGSB`, and
  `isTensorGroebnerShirshovBasis_mixedLiftSet`.

## Source correspondence

Concrete non-vacuity instantiations of the main theorems of
`main.tex` (`arXiv:0804.2115v2`):

- Section 3, Theorem 3.4: `isTensorGroebnerShirshovBasis_tensorWitnessSet`, `tensorWitnessBasis`,
  `tensorWitnessTensorBasis`, `tensorWitnessSumBasis`.
- Section 4, Theorem 4.5: `isMinimalGroebnerBasis_epsWitnessSet`,
  `single_one_mem_middleMonomials_epsWitness`,
  `isAssocGroebnerShirshovBasis_eisenbudLiftSet_epsWitness`.
- Section 4, Mikhalev–Zolotykh Composition–Diamond Lemma and Theorem 4.6:
  `isMinimalMixedGroebnerShirshovBasis_mixedWitnessSet`, `mixedWitnessBasis`,
  `single_one_mem_middleMonomials_mixedWitness`,
  `isTensorGroebnerShirshovBasis_mixedLiftSet_witness`, `mixedLiftWitnessBasis`.
-/

public section

noncomputable section

namespace Papers.arxiv_0804_2115

open MonoidAlgebra
open scoped TensorProduct

/-! ### 1. Tensor Composition–Diamond Witness -/

section TensorWitness

/-- The product length-lexicographic monomial order on `FreeMonoid (Fin 2) × FreeMonoid (Fin 2)`.
-/
theorem tensorWitnessMonomialOrder :
    IsMonomialOrder (prodMonomialOrder (degLexOrder (Fin 2)) (degLexOrder (Fin 2))) :=
  isMonomialOrder_prod (isMonomialOrder_degLexOrder (Fin 2)) (isMonomialOrder_degLexOrder (Fin 2))

/-- The non-monomial generator `x₁ ⊗ y₁ - x₁ ⊗ y₀` in
`MonoidAlgebra ℚ (FreeMonoid (Fin 2) × FreeMonoid (Fin 2))`. -/
def tensorWitnessGen : MonoidAlgebra ℚ (FreeMonoid (Fin 2) × FreeMonoid (Fin 2)) :=
  single (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (1 : Fin 2)) (1 : ℚ) -
    single (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (0 : Fin 2)) (1 : ℚ)

/-- The singleton generating set `{x₁ ⊗ y₁ - x₁ ⊗ y₀}` in
`MonoidAlgebra ℚ (FreeMonoid (Fin 2) × FreeMonoid (Fin 2))`. -/
def tensorWitnessSet : Set (MonoidAlgebra ℚ (FreeMonoid (Fin 2) × FreeMonoid (Fin 2))) :=
  {tensorWitnessGen}

private lemma degLex_of_zero_lt_of_one :
    degLexOrder (Fin 2) (FreeMonoid.of (0 : Fin 2)) (FreeMonoid.of (1 : Fin 2)) := by
  rw [degLexOrder_iff]
  simp [FreeMonoid.DegLex.lt_iff]

/-- `tensorWitnessGen` is monic with leading word `(of 1, of 1)` under the product `degLex` order.
-/
theorem isMonic_and_leadingWord_tensorWitnessGen :
    IsMonic tensorWitnessMonomialOrder tensorWitnessGen ∧
      monoidLeadingWord tensorWitnessMonomialOrder tensorWitnessGen =
        (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (1 : Fin 2)) := by
  classical
  have hmon : IsMonic tensorWitnessMonomialOrder
      (single (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (1 : Fin 2)) (1 : ℚ)) :=
    isMonic_single tensorWitnessMonomialOrder _
  have hlw : monoidLeadingWord tensorWitnessMonomialOrder
      (single (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (1 : Fin 2)) (1 : ℚ)) =
      (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (1 : Fin 2)) :=
    monoidLeadingWord_single tensorWitnessMonomialOrder _ one_ne_zero
  have hsub := isMonic_sub_of_forall_lt tensorWitnessMonomialOrder hmon
    (g := single (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (0 : Fin 2)) (1 : ℚ)) fun u hu ↦ ?_
  · rwa [hlw] at hsub
  · rw [hlw]
    rw [coeff_single] at hu
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    rw [prodMonomialOrder_iff]
    exact Or.inr ⟨rfl, degLex_of_zero_lt_of_one⟩

private def tensorWitnessNormWord (w : FreeMonoid (Fin 2) × FreeMonoid (Fin 2)) :
    FreeMonoid (Fin 2) × FreeMonoid (Fin 2) :=
  if (1 : Fin 2) ∈ w.1.toList then
    (w.1, FreeMonoid.ofList (w.2.toList.map fun _ ↦ (0 : Fin 2)))
  else
    w

private lemma mem_toList_iff_exists_mul {Z : Type*} (u : FreeMonoid Z) (z : Z) :
    z ∈ u.toList ↔ ∃ a b : FreeMonoid Z, u = a * FreeMonoid.of z * b := by
  constructor
  · intro hz
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hz
    refine ⟨FreeMonoid.ofList l₁, FreeMonoid.ofList l₂, ?_⟩
    rw [← FreeMonoid.ofList_toList u, hl]
    simp [FreeMonoid.ofList_append, mul_assoc]
  · rintro ⟨a, b, rfl⟩
    simp [FreeMonoid.toList_mul]

private lemma map_const_zero_eq_self :
    ∀ {l : List (Fin 2)}, (1 : Fin 2) ∉ l → l.map (fun _ ↦ (0 : Fin 2)) = l
  | [], _ => rfl
  | x :: t, h => by
    have hx : x = 0 := by
      fin_cases x
      · rfl
      · exact absurd (List.mem_cons_self) h
    have ht : (1 : Fin 2) ∉ t := fun h' ↦ h (List.mem_cons_of_mem x h')
    simp [hx, map_const_zero_eq_self ht]

private lemma tensorWitnessNormWord_eq_self_of_irr
    {w : FreeMonoid (Fin 2) × FreeMonoid (Fin 2)}
    (hw : w ∈ IrreducibleWords tensorWitnessMonomialOrder tensorWitnessSet) :
    tensorWitnessNormWord w = w := by
  rw [mem_irreducibleWords_iff] at hw
  dsimp only [tensorWitnessNormWord]
  split_ifs with h1
  · have h2 : (1 : Fin 2) ∉ w.2.toList := by
      intro h2
      obtain ⟨a₁, b₁, hw₁⟩ := (mem_toList_iff_exists_mul w.1 1).mp h1
      obtain ⟨a₂, b₂, hw₂⟩ := (mem_toList_iff_exists_mul w.2 1).mp h2
      refine hw tensorWitnessGen rfl (a₁, a₂) (b₁, b₂) ?_
      rw [isMonic_and_leadingWord_tensorWitnessGen.2]
      exact Prod.ext hw₁ hw₂
    refine Prod.ext rfl ?_
    rw [map_const_zero_eq_self h2, FreeMonoid.ofList_toList]
  · rfl

private def tensorWitnessRetract :
    MonoidAlgebra ℚ (FreeMonoid (Fin 2) × FreeMonoid (Fin 2)) →ₗ[ℚ]
      MonoidAlgebra ℚ (FreeMonoid (Fin 2) × FreeMonoid (Fin 2)) where
  toFun f := ∑ w ∈ f.coeff.support, single (tensorWitnessNormWord w) (f.coeff w)
  map_add' f g := by
    classical
    have h1 : ∑ w ∈ (f + g).coeff.support,
          single (tensorWitnessNormWord w) ((f + g).coeff w) =
        ∑ w ∈ f.coeff.support ∪ g.coeff.support,
          single (tensorWitnessNormWord w) ((f + g).coeff w) :=
      Finset.sum_subset (by rw [coeff_add]; exact Finsupp.support_add) fun w _ hw ↦ by
        rw [Finsupp.notMem_support_iff.mp hw, single_zero]
    have h2 : ∑ w ∈ f.coeff.support, single (tensorWitnessNormWord w) (f.coeff w) =
        ∑ w ∈ f.coeff.support ∪ g.coeff.support,
          single (tensorWitnessNormWord w) (f.coeff w) :=
      Finset.sum_subset Finset.subset_union_left fun w _ hw ↦ by
        rw [Finsupp.notMem_support_iff.mp hw, single_zero]
    have h3 : ∑ w ∈ g.coeff.support, single (tensorWitnessNormWord w) (g.coeff w) =
        ∑ w ∈ f.coeff.support ∪ g.coeff.support,
          single (tensorWitnessNormWord w) (g.coeff w) :=
      Finset.sum_subset Finset.subset_union_right fun w _ hw ↦ by
        rw [Finsupp.notMem_support_iff.mp hw, single_zero]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [coeff_add, Finsupp.add_apply, single_add]
  map_smul' c f := by
    classical
    simp only [RingHom.id_apply]
    have h1 : ∑ w ∈ (c • f).coeff.support,
          single (tensorWitnessNormWord w) ((c • f).coeff w) =
        ∑ w ∈ f.coeff.support, single (tensorWitnessNormWord w) ((c • f).coeff w) :=
      Finset.sum_subset (by rw [coeff_smul]; exact Finsupp.support_smul) fun w _ hw ↦ by
        rw [Finsupp.notMem_support_iff.mp hw, single_zero]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [coeff_smul, Finsupp.smul_apply, smul_single]

private lemma tensorWitnessRetract_single (w : FreeMonoid (Fin 2) × FreeMonoid (Fin 2)) (c : ℚ) :
    tensorWitnessRetract (single w c) = single (tensorWitnessNormWord w) c := by
  classical
  change ∑ u ∈ (single w c).coeff.support,
    single (tensorWitnessNormWord u) ((single w c).coeff u) = _
  by_cases hc : c = 0
  · subst hc; simp
  · rw [coeff_single, Finsupp.support_single _ hc, Finset.sum_singleton, Finsupp.single_eq_same]

private lemma tensorWitnessRetract_eq_zero_of_mem_ideal
    {f : MonoidAlgebra ℚ (FreeMonoid (Fin 2) × FreeMonoid (Fin 2))}
    (hf : f ∈ TwoSidedIdeal.span tensorWitnessSet) :
    tensorWitnessRetract f = 0 := by
  rw [mem_twoSidedIdeal_span_iff] at hf
  refine Submodule.span_induction (p := fun x _ ↦ tensorWitnessRetract x = 0)
    (mem := fun q hq ↦ ?_)
    (zero := map_zero _)
    (add := fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (smul := fun c _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hf
  rcases hq with ⟨s, hs, a, b, rfl⟩
  obtain rfl : s = tensorWitnessGen := hs
  rw [tensorWitnessGen, mul_sub, sub_mul, single_mul_single, single_mul_single,
    single_mul_single, single_mul_single, one_mul, mul_one, map_sub,
    tensorWitnessRetract_single, tensorWitnessRetract_single]
  have hnorm : tensorWitnessNormWord
      (a * (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (1 : Fin 2)) * b) =
      tensorWitnessNormWord
      (a * (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (0 : Fin 2)) * b) := by
    have h1 : (1 : Fin 2) ∈ (a.1 * FreeMonoid.of (1 : Fin 2) * b.1).toList := by
      simp [FreeMonoid.toList_mul]
    simp only [tensorWitnessNormWord, Prod.fst_mul, Prod.snd_mul, h1, ↓reduceIte]
    refine Prod.ext rfl ?_
    simp [FreeMonoid.toList_mul]
  rw [hnorm, sub_self]

/-- The singleton `{x₁ ⊗ y₁ - x₁ ⊗ y₀}` is a tensor Gröbner–Shirshov basis in
`MonoidAlgebra ℚ (FreeMonoid (Fin 2) × FreeMonoid (Fin 2))` under the product `degLex` order. -/
theorem isTensorGroebnerShirshovBasis_tensorWitnessSet :
    IsTensorGroebnerShirshovBasis tensorWitnessMonomialOrder tensorWitnessSet := by
  have hS : ∀ s ∈ tensorWitnessSet, IsMonic tensorWitnessMonomialOrder s := by
    rintro s rfl
    exact isMonic_and_leadingWord_tensorWitnessGen.1
  refine ((tensor_composition_diamond_tfae tensorWitnessMonomialOrder hS).out 3 1).mp ?_
  refine ⟨?_, ?_⟩
  · rw [linearIndependent_iff']
    intro t c hsum u hu
    have hmk : (TwoSidedIdeal.span tensorWitnessSet).ringCon.mkₐ ℚ
        (∑ v ∈ t, c v • single v.1 (1 : ℚ)) = 0 := by
      rw [map_sum]
      simpa only [map_smul] using hsum
    have hmem : (∑ v ∈ t, c v • single v.1 (1 : ℚ)) ∈ TwoSidedIdeal.span tensorWitnessSet :=
      (ringCon_mkₐ_eq_zero_iff _ _).mp hmk
    have hret := tensorWitnessRetract_eq_zero_of_mem_ideal hmem
    rw [map_sum] at hret
    have hfix : (∑ v ∈ t, c v • single v.1 (1 : ℚ)) = 0 := by
      have h1 : (∑ v ∈ t, tensorWitnessRetract (c v • single v.1 (1 : ℚ))) =
          ∑ v ∈ t, c v • single v.1 (1 : ℚ) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [map_smul, tensorWitnessRetract_single, tensorWitnessNormWord_eq_self_of_irr v.2]
      rwa [h1] at hret
    have hcoeff : (∑ v ∈ t, c v • single v.1 (1 : ℚ)).coeff u.1 = 0 := by
      rw [hfix, coeff_zero, Finsupp.zero_apply]
    classical
    have hsum_coeff : ∀ s : Finset (IrreducibleWords tensorWitnessMonomialOrder tensorWitnessSet),
        (∑ v ∈ s, c v • single v.1 (1 : ℚ)).coeff u.1 =
          ∑ v ∈ s, (c v • single v.1 (1 : ℚ)).coeff u.1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, Finsupp.add_apply, ih]
    rw [hsum_coeff] at hcoeff
    have hterm : ∑ v ∈ t, (c v • single v.1 (1 : ℚ)).coeff u.1 = c u := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu
        rw [smul_single, smul_eq_mul, mul_one, coeff_single,
          Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hvu.symm)]
      · intro hnot; exact absurd hu hnot
    rwa [hterm] at hcoeff
  · rw [eq_top_iff]
    intro x _
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g, r, rfl, hg, hr, _⟩ := exists_reduction_decomp tensorWitnessMonomialOrder hS f
    have hgI : g ∈ TwoSidedIdeal.span tensorWitnessSet := by
      rw [mem_twoSidedIdeal_span_iff]
      exact Submodule.span_mono (by rintro q ⟨s, hs, a, b, _, rfl⟩; exact ⟨s, hs, a, b, rfl⟩) hg
    have hmk_g : (TwoSidedIdeal.span tensorWitnessSet).ringCon.mkₐ ℚ g = 0 :=
      (ringCon_mkₐ_eq_zero_iff _ _).mpr hgI
    change (TwoSidedIdeal.span tensorWitnessSet).ringCon.mkₐ ℚ (g + r) ∈ _
    rw [map_add, hmk_g, zero_add, ← sum_single_coeff r, map_sum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    have hw_irr : w ∈ IrreducibleWords tensorWitnessMonomialOrder tensorWitnessSet :=
      MonoidAlgebra.mem_supported.mp hr hw
    have hsmul : single w (r.coeff w) = r.coeff w • single w (1 : ℚ) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨w, hw_irr⟩, rfl⟩)

/-- Explicit `ℚ`-basis of irreducible words for the monoid-algebra quotient modulo
`tensorWitnessSet`. -/
def tensorWitnessBasis :
    Module.Basis (IrreducibleWords tensorWitnessMonomialOrder tensorWitnessSet) ℚ
      (TwoSidedIdeal.span tensorWitnessSet).ringCon.Quotient :=
  basisQuotientOfTensorGSB isTensorGroebnerShirshovBasis_tensorWitnessSet

/-- Explicit `ℚ`-basis of irreducible words on `FreeAlgebra ℚ (Fin 2) ⊗ FreeAlgebra ℚ (Fin 2)`
modulo `tensorWitnessSet`. -/
def tensorWitnessTensorBasis :
    Module.Basis (IrreducibleWords tensorWitnessMonomialOrder tensorWitnessSet) ℚ
      (TwoSidedIdeal.span
        ((tensorAlgEquivMonoidAlgebra (k := ℚ) (X := Fin 2) (Y := Fin 2)).symm ''
          tensorWitnessSet)).ringCon.Quotient :=
  basisTensorQuotientOfTensorGSB isTensorGroebnerShirshovBasis_tensorWitnessSet

/-- Explicit `ℚ`-basis of irreducible words on the sum-algebra quotient modulo `tensorWitnessSet`.
-/
def tensorWitnessSumBasis :
    Module.Basis (IrreducibleWords tensorWitnessMonomialOrder tensorWitnessSet) ℚ
      (TwoSidedIdeal.span
        ((freeAlgebraSumQuotEquivMonoidAlgebra (k := ℚ) (X := Fin 2) (Y := Fin 2)).symm ''
          tensorWitnessSet)).ringCon.Quotient :=
  basisSumQuotOfTensorGSB isTensorGroebnerShirshovBasis_tensorWitnessSet

/-- Both reducible and irreducible words exist for `tensorWitnessSet`: `(of 1, of 1)` is reducible,
whereas `(of 0, of 1)` and `(of 1, of 0)` are irreducible. -/
theorem tensorWitness_reducible_and_irreducible :
    (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (1 : Fin 2)) ∉
        IrreducibleWords tensorWitnessMonomialOrder tensorWitnessSet ∧
      (FreeMonoid.of (0 : Fin 2), FreeMonoid.of (1 : Fin 2)) ∈
        IrreducibleWords tensorWitnessMonomialOrder tensorWitnessSet ∧
      (FreeMonoid.of (1 : Fin 2), FreeMonoid.of (0 : Fin 2)) ∈
        IrreducibleWords tensorWitnessMonomialOrder tensorWitnessSet := by
  refine ⟨?_, ?_, ?_⟩
  · intro hirr
    rw [mem_irreducibleWords_iff] at hirr
    refine hirr tensorWitnessGen rfl (1, 1) (1, 1) ?_
    rw [isMonic_and_leadingWord_tensorWitnessGen.2]
    simp
  · rw [mem_irreducibleWords_iff]
    rintro _ rfl a b heq
    rw [isMonic_and_leadingWord_tensorWitnessGen.2] at heq
    have h1 := (mem_toList_iff_exists_mul (FreeMonoid.of (0 : Fin 2)) 1).mpr
      ⟨a.1, b.1, congrArg Prod.fst heq⟩
    simp at h1
  · rw [mem_irreducibleWords_iff]
    rintro _ rfl a b heq
    rw [isMonic_and_leadingWord_tensorWitnessGen.2] at heq
    have h2 := (mem_toList_iff_exists_mul (FreeMonoid.of (0 : Fin 2)) 1).mpr
      ⟨a.2, b.2, congrArg Prod.snd heq⟩
    simp at h2

end TensorWitness

/-! ### 2. Eisenbud–Peeva–Sturmfels Lifting Witness -/

section EisenbudWitness

open scoped MonomialOrder

/-- The non-monomial polynomial `X 0 * X 2 - X 1` in `MvPolynomial (Fin 3) ℚ`. -/
def epsWitnessPoly : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) - MvPolynomial.X (1 : Fin 3)

/-- The singleton generating set `{X 0 * X 2 - X 1}` in `MvPolynomial (Fin 3) ℚ`. -/
def epsWitnessSet : Set (MvPolynomial (Fin 3) ℚ) :=
  {epsWitnessPoly}

private lemma lex_degree_epsWitness_lt :
    MonomialOrder.lex.degree (-MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ) ≺[
        MonomialOrder.lex]
      MonomialOrder.lex.degree
        (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℚ) := by
  have h1 : MonomialOrder.lex.degree (-MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ) =
      Finsupp.single (1 : Fin 3) 1 := by
    rw [MonomialOrder.degree_neg, MonomialOrder.degree_X]
  have h2 : MonomialOrder.lex.degree
      (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℚ) =
      Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 := by
    rw [MonomialOrder.degree_mul (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _),
      MonomialOrder.degree_X, MonomialOrder.degree_X]
  rw [h1, h2, MonomialOrder.lex_lt_iff]
  exact ⟨0, by simp⟩

/-- Under `MonomialOrder.lex`, `epsWitnessPoly` has leading monomial `x₀ x₂` (`single 0 1 +
single 2 1`) and is monic. -/
theorem degree_and_monic_epsWitnessPoly :
    MonomialOrder.lex.degree epsWitnessPoly =
        Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 ∧
      MonomialOrder.lex.Monic epsWitnessPoly := by
  have hrew : epsWitnessPoly =
      MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) + (-MvPolynomial.X (1 : Fin 3)) :=
    sub_eq_add_neg _ _
  have hdeg : MonomialOrder.lex.degree epsWitnessPoly =
      Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 := by
    rw [hrew, MonomialOrder.degree_add_of_lt lex_degree_epsWitness_lt,
      MonomialOrder.degree_mul (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _),
      MonomialOrder.degree_X, MonomialOrder.degree_X]
  have hmon : MonomialOrder.lex.Monic epsWitnessPoly := by
    rw [hrew]
    exact ((MonomialOrder.lex.monic_X (R := ℚ) (s := (0 : Fin 3))).mul
      (MonomialOrder.lex.monic_X (R := ℚ) (s := (2 : Fin 3)))).add_of_lt lex_degree_epsWitness_lt
  exact ⟨hdeg, hmon⟩

/-- `{X 0 * X 2 - X 1}` is a minimal commutative Gröbner basis of `Ideal.span {X 0 * X 2 - X 1}`
under `MonomialOrder.lex`. -/
theorem isMinimalGroebnerBasis_epsWitnessSet :
    MonomialOrder.lex.IsMinimalGroebnerBasis epsWitnessSet (Ideal.span epsWitnessSet) := by
  refine ⟨MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support
    (fun _ _ hg0 ↦ MonomialOrder.lex.isUnit_leadingCoeff.2 hg0) (Set.pairwise_singleton _ _),
    ?_, ?_⟩
  · rintro _ rfl
    exact ⟨degree_and_monic_epsWitnessPoly.2.ne_zero,
      degree_and_monic_epsWitnessPoly.2.leadingCoeff_eq_one⟩
  · rintro _ rfl _ rfl hne
    exact absurd rfl hne

/-- Every power `x₁^n` lies in `middleMonomials (MonomialOrder.lex.degree epsWitnessPoly)`, so
the middle-monomial set is non-trivial (`single 1 1 ≠ 0` belongs to it). -/
theorem single_one_mem_middleMonomials_epsWitness (n : ℕ) :
    Finsupp.single (1 : Fin 3) n ∈
      middleMonomials (MonomialOrder.lex.degree epsWitnessPoly) := by
  rw [degree_and_monic_epsWitnessPoly.1, mem_middleMonomials_iff]
  intro x hx
  have hx1 : x = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  subst hx1
  refine ⟨⟨0, ?_, by decide⟩, ⟨2, ?_, by decide⟩⟩
  · rw [Finsupp.mem_support_iff]; simp
  · rw [Finsupp.mem_support_iff]; simp

/-- Non-triviality of the middle-monomial witness `Finsupp.single (1 : Fin 3) 1`. -/
theorem single_one_ne_zero_fin3 : Finsupp.single (1 : Fin 3) 1 ≠ 0 := by
  intro h
  have h1 := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 1) h
  simp at h1

/-- Instantiation of the Eisenbud–Peeva–Sturmfels lifting theorem on `epsWitnessSet`:
`eisenbudLiftSet MonomialOrder.lex epsWitnessSet` is an associative Gröbner–Shirshov basis in
`MonoidAlgebra ℚ (FreeMonoid (Fin 3))` under `epsOrder MonomialOrder.lex`. -/
theorem isAssocGroebnerShirshovBasis_eisenbudLiftSet_epsWitness :
    IsAssocGroebnerShirshovBasis (isMonomialOrder_epsOrder MonomialOrder.lex)
      (eisenbudLiftSet MonomialOrder.lex epsWitnessSet) :=
  isAssocGroebnerShirshovBasis_eisenbudLiftSet MonomialOrder.lex
    isMinimalGroebnerBasis_epsWitnessSet

/-- The lifted set `eisenbudLiftSet MonomialOrder.lex epsWitnessSet` contains every lifted
generator `δ(x₁^n (x₀ x₂ - x₁))` as well as the commutator `x₁ x₀ - x₀ x₁`. -/
theorem mem_eisenbudLiftSet_epsWitness (n : ℕ) :
    deltaLinMap (MvPolynomial.monomial (Finsupp.single (1 : Fin 3) n) (1 : ℚ) * epsWitnessPoly) ∈
        eisenbudLiftSet MonomialOrder.lex epsWitnessSet ∧
      (single (FreeMonoid.of (1 : Fin 3) * FreeMonoid.of (0 : Fin 3)) (1 : ℚ) -
          single (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of (1 : Fin 3)) (1 : ℚ)) ∈
        eisenbudLiftSet MonomialOrder.lex epsWitnessSet := by
  rw [mem_eisenbudLiftSet_iff, mem_eisenbudLiftSet_iff]
  exact ⟨Or.inl ⟨epsWitnessPoly, rfl, Finsupp.single 1 n,
      single_one_mem_middleMonomials_epsWitness n, rfl⟩,
    Or.inr (mem_commutatorSetX_iff.mpr ⟨1, 0, by decide, rfl⟩)⟩

end EisenbudWitness

/-! ### 3. Mikhalev–Zolotykh Composition–Diamond and Mixed Lifting Witness -/

section MixedWitness

/-- The mixed monomial order `mixedOrder (MonomialOrder.lex (σ := Fin 3)) (degLexOrder (Fin 1))`
on `Multiplicative (Fin 3 →₀ ℕ) × FreeMonoid (Fin 1)`. -/
theorem mixedWitnessOrder :
    IsMonomialOrder (mixedOrder (MonomialOrder.lex (σ := Fin 3)) (degLexOrder (Fin 1))) :=
  isMonomialOrder_mixedOrder (MonomialOrder.lex (σ := Fin 3)) (isMonomialOrder_degLexOrder (Fin 1))

/-- The non-monomial generator `x₀ x₂ y₀ - x₁` in
`MonoidAlgebra ℚ (Multiplicative (Fin 3 →₀ ℕ) × FreeMonoid (Fin 1))`. -/
def mixedWitnessGen : MonoidAlgebra ℚ (Multiplicative (Fin 3 →₀ ℕ) × FreeMonoid (Fin 1)) :=
  single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1),
      FreeMonoid.of (0 : Fin 1)) (1 : ℚ) -
    single (Multiplicative.ofAdd (Finsupp.single (1 : Fin 3) 1), (1 : FreeMonoid (Fin 1))) (1 : ℚ)

/-- The singleton generating set `{x₀ x₂ y₀ - x₁}` in
`MonoidAlgebra ℚ (Multiplicative (Fin 3 →₀ ℕ) × FreeMonoid (Fin 1))`. -/
def mixedWitnessSet : Set (MonoidAlgebra ℚ (Multiplicative (Fin 3 →₀ ℕ) × FreeMonoid (Fin 1))) :=
  {mixedWitnessGen}

private lemma degLex_one_lt_of_fin1 :
    degLexOrder (Fin 1) (1 : FreeMonoid (Fin 1)) (FreeMonoid.of (0 : Fin 1)) := by
  rcases (isMonomialOrder_degLexOrder (Fin 1)).one_le (FreeMonoid.of (0 : Fin 1)) with hlt | heq
  · exact hlt
  · have hlen := congrArg (fun u : FreeMonoid (Fin 1) ↦ u.toList.length) heq
    simp at hlen

/-- `mixedWitnessGen` is monic with leading word `(ofAdd (single 0 1 + single 2 1), of 0)` under
`mixedWitnessOrder`. -/
theorem isMonic_and_leadingWord_mixedWitnessGen :
    IsMonic mixedWitnessOrder mixedWitnessGen ∧
      monoidLeadingWord mixedWitnessOrder mixedWitnessGen =
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1),
          FreeMonoid.of (0 : Fin 1)) := by
  classical
  have hmon : IsMonic mixedWitnessOrder
      (single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1),
        FreeMonoid.of (0 : Fin 1)) (1 : ℚ)) :=
    isMonic_single mixedWitnessOrder _
  have hlw : monoidLeadingWord mixedWitnessOrder
      (single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1),
        FreeMonoid.of (0 : Fin 1)) (1 : ℚ)) =
      (Multiplicative.ofAdd (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1),
        FreeMonoid.of (0 : Fin 1)) :=
    monoidLeadingWord_single mixedWitnessOrder _ one_ne_zero
  have hsub := isMonic_sub_of_forall_lt mixedWitnessOrder hmon
    (g := single (Multiplicative.ofAdd (Finsupp.single (1 : Fin 3) 1),
      (1 : FreeMonoid (Fin 1))) (1 : ℚ)) fun u hu ↦ ?_
  · rwa [hlw] at hsub
  · rw [hlw]
    rw [coeff_single] at hu
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    rw [mixedOrder_iff]
    exact Or.inl degLex_one_lt_of_fin1

private lemma freeMonoid_fin1_comm (u v : FreeMonoid (Fin 1)) : u * v = v * u := by
  have hrep : ∀ w : FreeMonoid (Fin 1), w.toList = List.replicate w.toList.length (0 : Fin 1) := by
    intro w
    refine List.eq_replicate_iff.mpr ⟨rfl, fun x _ ↦ Subsingleton.elim x 0⟩
  rw [← FreeMonoid.ofList_toList (u * v), ← FreeMonoid.ofList_toList (v * u)]
  congr 1
  rw [hrep (u * v), hrep (v * u), FreeMonoid.toList_mul, FreeMonoid.toList_mul,
    List.length_append, List.length_append, Nat.add_comm]

private lemma freeMonoid_eq_one_of_length_zero {Z : Type*} {u : FreeMonoid Z}
    (h : u.toList.length = 0) : u = 1 := by
  rw [← FreeMonoid.ofList_toList u, List.eq_nil_of_length_eq_zero h]
  rfl

private lemma single_one_one_mixed_witness :
    single ((1 : Multiplicative (Fin 3 →₀ ℕ)), (1 : FreeMonoid (Fin 1))) (1 : ℚ) = 1 :=
  (one_def (R := ℚ) (M := Multiplicative (Fin 3 →₀ ℕ) × FreeMonoid (Fin 1))).symm

/-- `{x₀ x₂ y₀ - x₁}` is a mixed Gröbner–Shirshov basis in
`MonoidAlgebra ℚ (Multiplicative (Fin 3 →₀ ℕ) × FreeMonoid (Fin 1))` under `mixedWitnessOrder`. -/
theorem isMixedGroebnerShirshovBasis_mixedWitnessSet :
    IsMixedGroebnerShirshovBasis (MonomialOrder.lex (σ := Fin 3))
      (isMonomialOrder_degLexOrder (Fin 1)) mixedWitnessSet := by
  have hS : ∀ s ∈ mixedWitnessSet, IsMonic mixedWitnessOrder s := by
    rintro s rfl
    exact isMonic_and_leadingWord_mixedWitnessGen.1
  refine (isMixedGroebnerShirshovBasis_iff_forall_composition_trivial
    (MonomialOrder.lex (σ := Fin 3)) (isMonomialOrder_degLexOrder (Fin 1)) hS).mpr ?_
  rintro _ rfl _ rfl w comp hcomp
  have hlw := isMonic_and_leadingWord_mixedWitnessGen.2
  cases hcomp with
  | inclusion c d hY _ _ =>
    rw [hlw] at hY
    have hlen := congrArg (fun u : FreeMonoid (Fin 1) ↦ u.toList.length) hY
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hlen
    have hc : c = 1 := freeMonoid_eq_one_of_length_zero (by omega)
    have hd : d = 1 := freeMonoid_eq_one_of_length_zero (by omega)
    simp only [sup_idem, tsub_self, ofAdd_zero, hc, hd, single_one_one_mixed_witness,
      one_mul, mul_one, sub_self]
    exact trivialModLT_zero _ _ _
  | overlap c d c₀ hYf hYg hc₀ =>
    rw [hlw] at hYf hYg
    have hc₀_pos : 0 < c₀.toList.length := by
      by_contra h0
      exact hc₀ (freeMonoid_eq_one_of_length_zero (by omega))
    have hlf := congrArg (fun u : FreeMonoid (Fin 1) ↦ u.toList.length) hYf
    have hlg := congrArg (fun u : FreeMonoid (Fin 1) ↦ u.toList.length) hYg
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hlf hlg
    have hc : c = 1 := freeMonoid_eq_one_of_length_zero (by omega)
    have hd : d = 1 := freeMonoid_eq_one_of_length_zero (by omega)
    simp only [sup_idem, tsub_self, ofAdd_zero, hc, hd, single_one_one_mixed_witness,
      one_mul, mul_one, sub_self]
    exact trivialModLT_zero _ _ _
  | external c₀ _ _ _ =>
    simp only [sup_idem, tsub_self, ofAdd_zero, single_one_one_mixed_witness, one_mul]
    rw [hlw]
    have hcomm : mixedWitnessGen *
        single ((1 : Multiplicative (Fin 3 →₀ ℕ)), c₀ * FreeMonoid.of (0 : Fin 1)) (1 : ℚ) =
        single ((1 : Multiplicative (Fin 3 →₀ ℕ)), FreeMonoid.of (0 : Fin 1) * c₀) (1 : ℚ) *
          mixedWitnessGen := by
      simp only [mixedWitnessGen, sub_mul, mul_sub, single_mul_single, mul_one]
      congr 1
      · refine congrArg (fun p ↦ single p (1 : ℚ)) (Prod.ext (by simp) ?_)
        simp only [Prod.snd_mul]
        rw [freeMonoid_fin1_comm (FreeMonoid.of (0 : Fin 1)) (c₀ * FreeMonoid.of (0 : Fin 1)),
          freeMonoid_fin1_comm c₀ (FreeMonoid.of (0 : Fin 1))]
      · refine congrArg (fun p ↦ single p (1 : ℚ)) (Prod.ext (by simp) ?_)
        simp only [Prod.snd_mul, one_mul, mul_one]
        exact freeMonoid_fin1_comm c₀ (FreeMonoid.of (0 : Fin 1))
    rw [hcomm, sub_self]
    exact trivialModLT_zero _ _ _

/-- `{x₀ x₂ y₀ - x₁}` is a minimal mixed Gröbner–Shirshov basis under `mixedWitnessOrder`. -/
theorem isMinimalMixedGroebnerShirshovBasis_mixedWitnessSet :
    IsMinimalMixedGroebnerShirshovBasis (MonomialOrder.lex (σ := Fin 3))
      (isMonomialOrder_degLexOrder (Fin 1)) mixedWitnessSet := by
  rw [isMinimalMixedGroebnerShirshovBasis_iff]
  refine ⟨isMixedGroebnerShirshovBasis_mixedWitnessSet, ?_⟩
  rintro _ rfl _ rfl hne
  exact absurd rfl hne

/-- Explicit `ℚ`-basis of irreducible words for the mixed quotient algebra modulo
`mixedWitnessSet`. -/
def mixedWitnessBasis :
    Module.Basis (IrreducibleWords mixedWitnessOrder mixedWitnessSet) ℚ
      (TwoSidedIdeal.span mixedWitnessSet).ringCon.Quotient :=
  basisQuotientOfMixedGSB isMixedGroebnerShirshovBasis_mixedWitnessSet

/-- Both reducible and irreducible words exist for `mixedWitnessSet`: `(x₀ x₂, y₀)` is reducible,
whereas `(x₁, y₀)` and `(x₀ x₂, 1)` are irreducible. -/
theorem mixedWitness_reducible_and_irreducible :
    (Multiplicative.ofAdd (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1),
        FreeMonoid.of (0 : Fin 1)) ∉ IrreducibleWords mixedWitnessOrder mixedWitnessSet ∧
      (Multiplicative.ofAdd (Finsupp.single (1 : Fin 3) 1), FreeMonoid.of (0 : Fin 1)) ∈
        IrreducibleWords mixedWitnessOrder mixedWitnessSet ∧
      (Multiplicative.ofAdd (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1),
        (1 : FreeMonoid (Fin 1))) ∈ IrreducibleWords mixedWitnessOrder mixedWitnessSet := by
  refine ⟨?_, ?_, ?_⟩
  · intro hirr
    rw [mem_irreducibleWords_iff] at hirr
    refine hirr mixedWitnessGen rfl (1, 1) (1, 1) ?_
    rw [isMonic_and_leadingWord_mixedWitnessGen.2]
    simp
  · rw [mem_irreducibleWords_iff]
    rintro _ rfl a b heq
    rw [isMonic_and_leadingWord_mixedWitnessGen.2] at heq
    have h1 := congrArg
      (fun p : Multiplicative (Fin 3 →₀ ℕ) × FreeMonoid (Fin 1) ↦ Multiplicative.toAdd p.1 0) heq
    simp at h1
    omega
  · rw [mem_irreducibleWords_iff]
    rintro _ rfl a b heq
    rw [isMonic_and_leadingWord_mixedWitnessGen.2] at heq
    have h2 := congrArg
      (fun p : Multiplicative (Fin 3 →₀ ℕ) × FreeMonoid (Fin 1) ↦ p.2.toList.length) heq
    simp [FreeMonoid.toList_mul] at h2

/-- Every power `x₁^n` belongs to the middle-monomial set of the `X`-leading word of
`mixedWitnessGen`. -/
theorem single_one_mem_middleMonomials_mixedWitness (n : ℕ) :
    Finsupp.single (1 : Fin 3) n ∈
      middleMonomials
        (Multiplicative.toAdd (monoidLeadingWord mixedWitnessOrder mixedWitnessGen).1) := by
  rw [isMonic_and_leadingWord_mixedWitnessGen.2, toAdd_ofAdd, mem_middleMonomials_iff]
  intro x hx
  have hx1 : x = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  subst hx1
  refine ⟨⟨0, ?_, by decide⟩, ⟨2, ?_, by decide⟩⟩
  · rw [Finsupp.mem_support_iff]; simp
  · rw [Finsupp.mem_support_iff]; simp

/-- Instantiation of mixed-to-tensor lifting on `mixedWitnessSet`: the lifted set
`mixedLiftSet (MonomialOrder.lex (σ := Fin 3)) (isMonomialOrder_degLexOrder (Fin 1))
mixedWitnessSet` is a tensor Gröbner–Shirshov basis in
`MonoidAlgebra ℚ (FreeMonoid (Fin 3) × FreeMonoid (Fin 1))` under `mixedEpsOrder`. -/
theorem isTensorGroebnerShirshovBasis_mixedLiftSet_witness :
    IsTensorGroebnerShirshovBasis
      (isMonomialOrder_mixedEpsOrder (MonomialOrder.lex (σ := Fin 3))
        (isMonomialOrder_degLexOrder (Fin 1)))
      (mixedLiftSet (MonomialOrder.lex (σ := Fin 3)) (isMonomialOrder_degLexOrder (Fin 1))
        mixedWitnessSet) :=
  isTensorGroebnerShirshovBasis_mixedLiftSet (MonomialOrder.lex (σ := Fin 3))
    (isMonomialOrder_degLexOrder (Fin 1)) isMinimalMixedGroebnerShirshovBasis_mixedWitnessSet

/-- Explicit `ℚ`-basis of irreducible words for the lifted tensor quotient algebra obtained from
`mixedWitnessSet`. -/
def mixedLiftWitnessBasis :
    Module.Basis
      (IrreducibleWords
        (isMonomialOrder_mixedEpsOrder (MonomialOrder.lex (σ := Fin 3))
          (isMonomialOrder_degLexOrder (Fin 1)))
        (mixedLiftSet (MonomialOrder.lex (σ := Fin 3)) (isMonomialOrder_degLexOrder (Fin 1))
          mixedWitnessSet))
      ℚ
      (TwoSidedIdeal.span
        (mixedLiftSet (MonomialOrder.lex (σ := Fin 3)) (isMonomialOrder_degLexOrder (Fin 1))
          mixedWitnessSet)).ringCon.Quotient :=
  basisQuotientOfTensorGSB isTensorGroebnerShirshovBasis_mixedLiftSet_witness

end MixedWitness

end Papers.arxiv_0804_2115

end
