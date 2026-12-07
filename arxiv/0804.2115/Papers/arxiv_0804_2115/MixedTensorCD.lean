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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_0804_2115.CommutativeBridge
public import Papers.arxiv_0804_2115.TensorCD

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-!
# Mikhalev–Zolotykh Composition–Diamond Lemma and Lifting to Tensor Products

This module formalizes the mixed commutative–noncommutative tensor product `k[X] ⊗ k⟨Y⟩`, the
Mikhalev–Zolotykh Composition–Diamond Lemma (inclusion `C₁`, overlap `C₂`, and external `C₃`
compositions), and Theorem 4.6 lifting minimal Gröbner–Shirshov bases from `k[X] ⊗ k⟨Y⟩` to
`k⟨X⟩ ⊗ k⟨Y⟩` in Section 4 of Bokut, Chen, and Chen (`arXiv:0804.2115v2`). All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0804_2115.mixedTensorAlgEquiv`: canonical `k`-algebra isomorphism from
  `MvPolynomial X k ⊗[k] FreeAlgebra k Y` to
  `MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)`.
- `Papers.arxiv_0804_2115.gammaTensorAlgHom`, `Papers.arxiv_0804_2115.deltaTensorLinMap`:
  extensions `γ ⊗ 1` and `δ ⊗ 1` between `k[X* × Y*]` and `k[[X] × Y*]`.
- `Papers.arxiv_0804_2115.commMonomialOrder`, `Papers.arxiv_0804_2115.mixedOrder`,
  `Papers.arxiv_0804_2115.mixedEpsOrder`: monomial orders on `[X]`, `[X]Y*`, and `X*Y*`.
- `Papers.arxiv_0804_2115.IsMixedComposition`,
  `Papers.arxiv_0804_2115.IsMixedGroebnerShirshovBasis`,
  `Papers.arxiv_0804_2115.IsMinimalMixedGroebnerShirshovBasis`,
  `Papers.arxiv_0804_2115.mixed_composition_diamond_tfae`: Mikhalev–Zolotykh compositions and
  the Composition–Diamond equivalence for `k[X] ⊗ k⟨Y⟩`.
- `Papers.arxiv_0804_2115.commutatorSetXTensor`, `Papers.arxiv_0804_2115.mixedLiftSet`,
  `Papers.arxiv_0804_2115.isTensorGroebnerShirshovBasis_mixedLiftSet`: Theorem 4.6 lifting a
  minimal Gröbner–Shirshov basis in `k[X] ⊗ k⟨Y⟩` to `k⟨X⟩ ⊗ k⟨Y⟩`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0804.2115v2`), Section 4,
lines 1041–1316:

- Lines 1041–1055: `mixedTensorAlgEquiv`, `gammaTensorAlgHom`, `deltaTensorLinMap`.
- Lines 1057–1071: `commMonomialOrder`, `mixedOrder`, `mixedEpsOrder`,
  `leadingWord_deltaTensorLinMap`, `isMonic_deltaTensorLinMap`.
- Lines 1073–1123: `IsMixedComposition`, `isMixedComposition_lt`,
  `IsMixedGroebnerShirshovBasis`, `IsMinimalMixedGroebnerShirshovBasis`,
  `mixed_composition_diamond_tfae`, `isMixedGroebnerShirshovBasis_iff_forall_composition_trivial`.
- Lines 1128–1316: Theorem 4.6 (`commutatorSetXTensor`, `mixedLiftSet`,
  `isTensorGroebnerShirshovBasis_mixedLiftSet`).
-/

public section

noncomputable section

namespace Papers.arxiv_0804_2115

open MonoidAlgebra
open scoped TensorProduct

section MixedCarrierAndMaps

variable {k X Y : Type*} [CommRing k]

private lemma freeMonoid_ext_mixed {Z : Type*} {u v : FreeMonoid Z} (h : u.toList = v.toList) :
    u = v := by
  rw [← FreeMonoid.ofList_toList u, ← FreeMonoid.ofList_toList v, h]

private lemma coeff_finset_sum_mixed {ι M : Type*} (s : Finset ι) (f : ι → MonoidAlgebra k M)
    (u : M) : (∑ i ∈ s, f i).coeff u = ∑ i ∈ s, (f i).coeff u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, Finsupp.add_apply, ih]

/-- Canonical `k`-algebra isomorphism from the mixed tensor product
`MvPolynomial X k ⊗[k] FreeAlgebra k Y` to the monoid algebra
`MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)` of normal words `[X]Y*`. -/
def mixedTensorAlgEquiv :
    (MvPolynomial X k ⊗[k] FreeAlgebra k Y) ≃ₐ[k]
      MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y) :=
  (Algebra.TensorProduct.congr
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k (X →₀ ℕ))
    FreeAlgebra.equivMonoidAlgebraFreeMonoid).trans monoidAlgebraTensorAlgEquiv

/-- Evaluating `mixedTensorAlgEquiv` on a pure tensor `MvPolynomial.monomial d c ⊗ₜ 1`. -/
@[simp]
lemma mixedTensorAlgEquiv_monomial_tmul_one (d : X →₀ ℕ) (c : k) :
    mixedTensorAlgEquiv (MvPolynomial.monomial d c ⊗ₜ[k] (1 : FreeAlgebra k Y)) =
      single (Multiplicative.ofAdd d, (1 : FreeMonoid Y)) c := by
  change monoidAlgebraTensorAlgEquiv
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k (X →₀ ℕ) (AddMonoidAlgebra.single d c) ⊗ₜ[k]
      FreeAlgebra.equivMonoidAlgebraFreeMonoid (1 : FreeAlgebra k Y)) = _
  rw [AddMonoidAlgebra.toMultiplicativeAlgEquiv_single, map_one]
  change monoidAlgebraTensorAlgEquiv
    (single (Multiplicative.ofAdd d) c ⊗ₜ[k] single (1 : FreeMonoid Y) (1 : k)) = _
  rw [monoidAlgebraTensorAlgEquiv_single_tmul_single, mul_one]

/-- Evaluating `mixedTensorAlgEquiv` on `1 ⊗ₜ FreeAlgebra.ι k y`. -/
@[simp]
lemma mixedTensorAlgEquiv_one_tmul_ι (y : Y) :
    mixedTensorAlgEquiv ((1 : MvPolynomial X k) ⊗ₜ[k] FreeAlgebra.ι k y) =
      single ((1 : Multiplicative (X →₀ ℕ)), FreeMonoid.of y) (1 : k) := by
  change monoidAlgebraTensorAlgEquiv
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k (X →₀ ℕ)
      (1 : AddMonoidAlgebra k (X →₀ ℕ)) ⊗ₜ[k]
      FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι k y)) = _
  have hy : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι k y) =
      single (FreeMonoid.of y) (1 : k) := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [map_one, hy]
  change monoidAlgebraTensorAlgEquiv
    (single (1 : Multiplicative (X →₀ ℕ)) (1 : k) ⊗ₜ[k] single (FreeMonoid.of y) (1 : k)) = _
  rw [monoidAlgebraTensorAlgEquiv_single_tmul_single, mul_one]

private def gammaTensorMonoidHom :
    (FreeMonoid X × FreeMonoid Y) →* (Multiplicative (X →₀ ℕ) × FreeMonoid Y) where
  toFun uv := (Multiplicative.ofAdd (gammaWord uv.1), uv.2)
  map_one' := by simp
  map_mul' a b := Prod.ext (by simp [gammaWord_mul]) rfl

/-- The natural `k`-algebra homomorphism `γ ⊗ 1 : k[X* × Y*] → k[[X] × Y*]` sending
`single (u, v) c` to `single (ofAdd (gammaWord u), v) c`. -/
def gammaTensorAlgHom :
    MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) →ₐ[k]
      MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y) :=
  MonoidAlgebra.mapDomainAlgHom k k gammaTensorMonoidHom

/-- Evaluating `gammaTensorAlgHom` on a single monomial `single (u, v) c`. -/
@[simp]
lemma gammaTensorAlgHom_single (u : FreeMonoid X) (v : FreeMonoid Y) (c : k) :
    gammaTensorAlgHom (single (u, v) c) =
      single (Multiplicative.ofAdd (gammaWord u), v) c := by
  change MonoidAlgebra.mapDomainAlgHom k k gammaTensorMonoidHom (single (u, v) c) = _
  simp [MonoidAlgebra.mapDomainAlgHom, gammaTensorMonoidHom]

/-- The `k`-linear lexicographic section `δ ⊗ 1 : k[[X] × Y*] → k[X* × Y*]` sending
`single (d, v) c` to `single (deltaWord (toAdd d), v) c`. -/
def deltaTensorLinMap [LinearOrder X] :
    MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y) →ₗ[k]
      MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) where
  toFun f := ∑ w ∈ f.coeff.support,
    single (deltaWord (Multiplicative.toAdd w.1), w.2) (f.coeff w)
  map_add' f g := by
    classical
    have h1 : ∑ w ∈ (f + g).coeff.support,
          single (deltaWord (Multiplicative.toAdd w.1), w.2) ((f + g).coeff w) =
        ∑ w ∈ f.coeff.support ∪ g.coeff.support,
          single (deltaWord (Multiplicative.toAdd w.1), w.2) ((f + g).coeff w) :=
      Finset.sum_subset (by rw [coeff_add]; exact Finsupp.support_add) fun w _ hw ↦ by
        rw [Finsupp.notMem_support_iff.mp hw, single_zero]
    have h2 : ∑ w ∈ f.coeff.support,
          single (deltaWord (Multiplicative.toAdd w.1), w.2) (f.coeff w) =
        ∑ w ∈ f.coeff.support ∪ g.coeff.support,
          single (deltaWord (Multiplicative.toAdd w.1), w.2) (f.coeff w) :=
      Finset.sum_subset Finset.subset_union_left fun w _ hw ↦ by
        rw [Finsupp.notMem_support_iff.mp hw, single_zero]
    have h3 : ∑ w ∈ g.coeff.support,
          single (deltaWord (Multiplicative.toAdd w.1), w.2) (g.coeff w) =
        ∑ w ∈ f.coeff.support ∪ g.coeff.support,
          single (deltaWord (Multiplicative.toAdd w.1), w.2) (g.coeff w) :=
      Finset.sum_subset Finset.subset_union_right fun w _ hw ↦ by
        rw [Finsupp.notMem_support_iff.mp hw, single_zero]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [coeff_add, Finsupp.add_apply, single_add]
  map_smul' c f := by
    classical
    simp only [RingHom.id_apply]
    have h1 : ∑ w ∈ (c • f).coeff.support,
          single (deltaWord (Multiplicative.toAdd w.1), w.2) ((c • f).coeff w) =
        ∑ w ∈ f.coeff.support,
          single (deltaWord (Multiplicative.toAdd w.1), w.2) ((c • f).coeff w) :=
      Finset.sum_subset (by rw [coeff_smul]; exact Finsupp.support_smul) fun w _ hw ↦ by
        rw [Finsupp.notMem_support_iff.mp hw, single_zero]
    rw [h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [coeff_smul, Finsupp.smul_apply, smul_single]

/-- Evaluating `deltaTensorLinMap` on a single monomial `single (d, v) c`. -/
@[simp]
lemma deltaTensorLinMap_single [LinearOrder X] (d : Multiplicative (X →₀ ℕ)) (v : FreeMonoid Y)
    (c : k) :
    deltaTensorLinMap (single (d, v) c) =
      single (deltaWord (Multiplicative.toAdd d), v) c := by
  classical
  change ∑ w ∈ (single (d, v) c).coeff.support,
    single (deltaWord (Multiplicative.toAdd w.1), w.2) ((single (d, v) c).coeff w) = _
  by_cases hc : c = 0
  · subst hc; simp
  · rw [coeff_single, Finsupp.support_single _ hc, Finset.sum_singleton,
      Finsupp.single_eq_same]

/-- `deltaTensorLinMap` is a right inverse of `gammaTensorAlgHom`. -/
@[simp]
lemma gammaTensorAlgHom_deltaTensorLinMap [LinearOrder X]
    (f : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)) :
    gammaTensorAlgHom (deltaTensorLinMap f) = f := by
  change gammaTensorAlgHom (∑ w ∈ f.coeff.support,
    single (deltaWord (Multiplicative.toAdd w.1), w.2) (f.coeff w)) = f
  rw [map_sum]
  conv_rhs => rw [← sum_single_coeff f]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [gammaTensorAlgHom_single, gammaWord_deltaWord, ofAdd_toAdd]

/-- The coefficient of `deltaTensorLinMap f` at `(deltaWord (toAdd d), v)` is `f.coeff (d, v)`. -/
@[simp]
lemma coeff_deltaTensorLinMap_deltaWord [LinearOrder X]
    (f : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))
    (d : Multiplicative (X →₀ ℕ)) (v : FreeMonoid Y) :
    (deltaTensorLinMap f).coeff (deltaWord (Multiplicative.toAdd d), v) = f.coeff (d, v) := by
  classical
  change (∑ w ∈ f.coeff.support,
    single (deltaWord (Multiplicative.toAdd w.1), w.2) (f.coeff w)).coeff
    (deltaWord (Multiplicative.toAdd d), v) = _
  rw [coeff_finset_sum_mixed]
  have hinj : ∀ w : Multiplicative (X →₀ ℕ) × FreeMonoid Y,
      ((deltaWord (Multiplicative.toAdd w.1), w.2) =
        (deltaWord (Multiplicative.toAdd d), v)) ↔ w = (d, v) := by
    intro w
    constructor
    · intro h
      have h1 : Multiplicative.toAdd w.1 = Multiplicative.toAdd d :=
        deltaWord_injective (Prod.mk.inj h).1
      exact Prod.ext (Multiplicative.toAdd.injective h1) (Prod.mk.inj h).2
    · rintro rfl; rfl
  simp only [coeff_single, Finsupp.single_apply, hinj]
  rw [Finset.sum_ite_eq' f.coeff.support (d, v)]
  by_cases hdv : (d, v) ∈ f.coeff.support
  · simp [hdv]
  · simp [hdv, Finsupp.notMem_support_iff.mp hdv]

/-- The coefficient of `deltaTensorLinMap f` vanishes at any pair `(u, v)` whose `X`-part is not
sorted (`u ≠ deltaWord (gammaWord u)`). -/
lemma coeff_deltaTensorLinMap_eq_zero_of_ne [LinearOrder X]
    (f : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))
    {u : FreeMonoid X} {v : FreeMonoid Y} (hu : u ≠ deltaWord (gammaWord u)) :
    (deltaTensorLinMap f).coeff (u, v) = 0 := by
  change (∑ w ∈ f.coeff.support,
    single (deltaWord (Multiplicative.toAdd w.1), w.2) (f.coeff w)).coeff (u, v) = 0
  rw [coeff_finset_sum_mixed]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [coeff_single, Finsupp.single_eq_of_ne]
  intro h
  have h1 : deltaWord (Multiplicative.toAdd w.1) = u := (Prod.mk.inj h).1.symm
  exact hu (by rw [← h1, gammaWord_deltaWord])

/-- Membership characterization for the support of `deltaTensorLinMap f`. -/
lemma mem_support_deltaTensorLinMap_iff [LinearOrder X]
    {f : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    {uv : FreeMonoid X × FreeMonoid Y} :
    uv ∈ (deltaTensorLinMap f).coeff.support ↔
      ∃ w ∈ f.coeff.support, uv = (deltaWord (Multiplicative.toAdd w.1), w.2) := by
  rcases uv with ⟨u, v⟩
  rw [Finsupp.mem_support_iff]
  constructor
  · intro h
    by_cases hu : u = deltaWord (gammaWord u)
    · refine ⟨(Multiplicative.ofAdd (gammaWord u), v), Finsupp.mem_support_iff.mpr ?_, ?_⟩
      · rw [← coeff_deltaTensorLinMap_deltaWord f (Multiplicative.ofAdd (gammaWord u)) v,
          toAdd_ofAdd, ← hu]
        exact h
      · exact Prod.ext (by rw [toAdd_ofAdd]; exact hu) rfl
    · exact absurd (coeff_deltaTensorLinMap_eq_zero_of_ne f hu) h
  · rintro ⟨⟨d, v'⟩, hw, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [coeff_deltaTensorLinMap_deltaWord]
    exact Finsupp.mem_support_iff.mp hw

/-- `deltaTensorLinMap f = 0` iff `f = 0`. -/
@[simp]
lemma deltaTensorLinMap_eq_zero_iff [LinearOrder X]
    {f : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)} :
    deltaTensorLinMap f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by simpa [h] using (gammaTensorAlgHom_deltaTensorLinMap f).symm,
    fun h ↦ by rw [h, map_zero]⟩

end MixedCarrierAndMaps

section MixedOrders

variable {X Y : Type*}

/-- The strict monomial order on `Multiplicative (X →₀ ℕ)` induced by a commutative monomial
order `m : MonomialOrder X`. -/
def commMonomialOrder (m : MonomialOrder X) (u v : Multiplicative (X →₀ ℕ)) : Prop :=
  m.toSyn (Multiplicative.toAdd u) < m.toSyn (Multiplicative.toAdd v)

/-- Characterization of `commMonomialOrder`. -/
@[simp]
lemma commMonomialOrder_iff (m : MonomialOrder X) (u v : Multiplicative (X →₀ ℕ)) :
    commMonomialOrder m u v ↔
      m.toSyn (Multiplicative.toAdd u) < m.toSyn (Multiplicative.toAdd v) :=
  Iff.rfl

/-- `commMonomialOrder m` is a monomial order on `Multiplicative (X →₀ ℕ)`. -/
theorem isMonomialOrder_commMonomialOrder (m : MonomialOrder X) :
    IsMonomialOrder (commMonomialOrder m) where
  irrefl _ := lt_irrefl _
  trans := lt_trans
  trichotomous a b := by
    rcases lt_trichotomy (m.toSyn (Multiplicative.toAdd a))
        (m.toSyn (Multiplicative.toAdd b)) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Multiplicative.toAdd.injective (m.toSyn.injective h)))
    · exact Or.inr (Or.inr h)
  wf := InvImage.wf (fun u : Multiplicative (X →₀ ℕ) ↦ m.toSyn (Multiplicative.toAdd u))
    wellFounded_lt
  mul_lt_mul_both {a b} hab c d := by
    rw [commMonomialOrder_iff] at hab ⊢
    simp only [toAdd_mul, map_add]
    gcongr

/-- The monomial order on `[X]Y*` comparing the `Y*`-coordinate first under `ltY` and breaking ties
in `[X]` under `commMonomialOrder m` (`main.tex`, lines 1060–1062). -/
def mixedOrder (m : MonomialOrder X) (ltY : FreeMonoid Y → FreeMonoid Y → Prop) :
    (Multiplicative (X →₀ ℕ) × FreeMonoid Y) →
      (Multiplicative (X →₀ ℕ) × FreeMonoid Y) → Prop :=
  revProdMonomialOrder (commMonomialOrder m) ltY

/-- Characterization of `mixedOrder`. -/
@[simp]
lemma mixedOrder_iff (m : MonomialOrder X) (ltY : FreeMonoid Y → FreeMonoid Y → Prop)
    (u v : Multiplicative (X →₀ ℕ) × FreeMonoid Y) :
    mixedOrder m ltY u v ↔
      ltY u.2 v.2 ∨ (u.2 = v.2 ∧ commMonomialOrder m u.1 v.1) :=
  revProdMonomialOrder_iff (commMonomialOrder m) ltY u v

/-- `mixedOrder m ltY` is a monomial order on `Multiplicative (X →₀ ℕ) × FreeMonoid Y`. -/
theorem isMonomialOrder_mixedOrder (m : MonomialOrder X)
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop} (hltY : IsMonomialOrder ltY) :
    IsMonomialOrder (mixedOrder m ltY) :=
  isMonomialOrder_revProd (isMonomialOrder_commMonomialOrder m) hltY

/-- The lifted monomial order on `X*Y*`: compare `(γ(u^X), u^Y)` under `mixedOrder m ltY` and
break ties by lexicographic order on `u^X` (`main.tex`, lines 1065–1070). -/
def mixedEpsOrder [LinearOrder X] (m : MonomialOrder X)
    (ltY : FreeMonoid Y → FreeMonoid Y → Prop)
    (u v : FreeMonoid X × FreeMonoid Y) : Prop :=
  mixedOrder m ltY (Multiplicative.ofAdd (gammaWord u.1), u.2)
      (Multiplicative.ofAdd (gammaWord v.1), v.2) ∨
    ((gammaWord u.1 = gammaWord v.1 ∧ u.2 = v.2) ∧ List.Lex (· < ·) u.1.toList v.1.toList)

/-- Characterization of `mixedEpsOrder`. -/
@[simp]
lemma mixedEpsOrder_iff [LinearOrder X] (m : MonomialOrder X)
    (ltY : FreeMonoid Y → FreeMonoid Y → Prop)
    (u v : FreeMonoid X × FreeMonoid Y) :
    mixedEpsOrder m ltY u v ↔
      mixedOrder m ltY (Multiplicative.ofAdd (gammaWord u.1), u.2)
          (Multiplicative.ofAdd (gammaWord v.1), v.2) ∨
        ((gammaWord u.1 = gammaWord v.1 ∧ u.2 = v.2) ∧ List.Lex (· < ·) u.1.toList v.1.toList) :=
  Iff.rfl

private lemma mixedEpsOrder_eq_revProd [LinearOrder X] (m : MonomialOrder X)
    (ltY : FreeMonoid Y → FreeMonoid Y → Prop) :
    mixedEpsOrder m ltY = revProdMonomialOrder (epsOrder m) ltY := by
  funext u v
  apply propext
  simp only [mixedEpsOrder_iff, mixedOrder_iff, commMonomialOrder_iff,
    toAdd_ofAdd, revProdMonomialOrder_iff, epsOrder_iff]
  tauto

/-- `mixedEpsOrder m ltY` is a monomial order on `FreeMonoid X × FreeMonoid Y`
(`main.tex`, line 1071). -/
theorem isMonomialOrder_mixedEpsOrder [LinearOrder X] (m : MonomialOrder X)
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop} (hltY : IsMonomialOrder ltY) :
    IsMonomialOrder (mixedEpsOrder m ltY) := by
  rw [mixedEpsOrder_eq_revProd]
  exact isMonomialOrder_revProd (isMonomialOrder_epsOrder m) hltY

/-- For every nonzero element `f ∈ k[[X] × Y*]`, the leading word of `deltaTensorLinMap f` under
`mixedEpsOrder m ltY` is `(deltaWord (toAdd f̄.1), f̄.2)`. -/
theorem leadingWord_deltaTensorLinMap {k : Type*} [CommRing k] [LinearOrder X]
    (m : MonomialOrder X) {ltY : FreeMonoid Y → FreeMonoid Y → Prop} (hltY : IsMonomialOrder ltY)
    {f : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)} (hf : f ≠ 0) :
    monoidLeadingWord (isMonomialOrder_mixedEpsOrder m hltY) (deltaTensorLinMap f) =
      (deltaWord (Multiplicative.toAdd
        (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1),
        (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).2) := by
  set hlt := isMonomialOrder_mixedOrder m hltY
  set hlt' := isMonomialOrder_mixedEpsOrder m hltY
  refine monoidLeadingWord_eq_of_mem_support_of_forall_le hlt'
    (mem_support_deltaTensorLinMap_iff.mpr ⟨monoidLeadingWord hlt f,
      monoidLeadingWord_mem_support hlt hf, rfl⟩) fun u hu ↦ ?_
  rcases mem_support_deltaTensorLinMap_iff.mp hu with ⟨w, hw, rfl⟩
  rcases le_monoidLeadingWord_of_mem_support hlt hw with hltw | rfl
  · left
    left
    simpa [gammaWord_deltaWord, ofAdd_toAdd] using hltw
  · exact Or.inr rfl

/-- For every nonzero element `f ∈ k[[X] × Y*]`, `deltaTensorLinMap f` has the same leading
coefficient as `f`. -/
theorem leadingCoeff_deltaTensorLinMap {k : Type*} [CommRing k] [LinearOrder X]
    (m : MonomialOrder X) {ltY : FreeMonoid Y → FreeMonoid Y → Prop} (hltY : IsMonomialOrder ltY)
    {f : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)} (hf : f ≠ 0) :
    monoidLeadingCoeff (isMonomialOrder_mixedEpsOrder m hltY) (deltaTensorLinMap f) =
      monoidLeadingCoeff (isMonomialOrder_mixedOrder m hltY) f := by
  rw [monoidLeadingCoeff_def, leadingWord_deltaTensorLinMap m hltY hf,
    coeff_deltaTensorLinMap_deltaWord, monoidLeadingCoeff_def]

/-- `deltaTensorLinMap` preserves monicity from `mixedOrder m ltY` to `mixedEpsOrder m ltY`. -/
theorem isMonic_deltaTensorLinMap {k : Type*} [CommRing k] [LinearOrder X]
    (m : MonomialOrder X) {ltY : FreeMonoid Y → FreeMonoid Y → Prop} (hltY : IsMonomialOrder ltY)
    {f : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    (hf : IsMonic (isMonomialOrder_mixedOrder m hltY) f) :
    IsMonic (isMonomialOrder_mixedEpsOrder m hltY) (deltaTensorLinMap f) := by
  rw [isMonic_iff] at hf ⊢
  exact ⟨fun h0 ↦ hf.1 (deltaTensorLinMap_eq_zero_iff.mp h0),
    by rw [leadingCoeff_deltaTensorLinMap m hltY hf.1, hf.2]⟩

end MixedOrders

section MixedCompositionsAndCD

variable {k X Y : Type*} [CommRing k] {ltY : FreeMonoid Y → FreeMonoid Y → Prop}

/-- The three Mikhalev–Zolotykh compositions `C₁` (inclusion), `C₂` (overlap), and `C₃` (external)
in `MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)` (`main.tex`, lines 1076–1107). -/
inductive IsMixedComposition
    (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    (f g : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)) :
    (Multiplicative (X →₀ ℕ) × FreeMonoid Y) →
      MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y) → Prop
  | inclusion (c d : FreeMonoid Y)
      (hY : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).2 =
        c * (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).2 * d)
      (hX : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).2 =
          (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).2 →
        ¬ commMonomialOrder m
            (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1
            (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1)
      (hc : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).2 = 1 → c = 1) :
      IsMixedComposition m hltY f g
        (Multiplicative.ofAdd
          (Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1 ⊔
            Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1),
          (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).2)
        (single (Multiplicative.ofAdd
            ((Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1 ⊔
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1) -
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1),
            1) (1 : k) * f -
          single (Multiplicative.ofAdd
            ((Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1 ⊔
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1) -
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1),
            c) (1 : k) * g * single (1, d) (1 : k))
  | overlap (c d c₀ : FreeMonoid Y)
      (hYf : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).2 = c * c₀)
      (hYg : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).2 = c₀ * d)
      (hc₀ : c₀ ≠ 1) :
      IsMixedComposition m hltY f g
        (Multiplicative.ofAdd
          (Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1 ⊔
            Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1),
          (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).2 * d)
        (single (Multiplicative.ofAdd
            ((Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1 ⊔
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1) -
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1),
            1) (1 : k) * f * single (1, d) (1 : k) -
          single (Multiplicative.ofAdd
            ((Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1 ⊔
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1) -
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1),
            c) (1 : k) * g)
  | external (c₀ : FreeMonoid Y)
      (hgcd : Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1 ⊓
        Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1 ≠ 0)
      (hfY : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).2 ≠ 1)
      (hgY : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).2 ≠ 1) :
      IsMixedComposition m hltY f g
        (Multiplicative.ofAdd
          (Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1 ⊔
            Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1),
          (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).2 * c₀ *
            (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).2)
        (single (Multiplicative.ofAdd
            ((Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1 ⊔
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1) -
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1),
            1) (1 : k) * f *
            single (1, c₀ * (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).2) (1 : k) -
          single (Multiplicative.ofAdd
            ((Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).1 ⊔
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1) -
              Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g).1),
            (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f).2 * c₀) (1 : k) * g)

private lemma single_one_one_mixed :
    single ((1 : Multiplicative (X →₀ ℕ)), (1 : FreeMonoid Y)) (1 : k) = 1 :=
  (one_def (R := k) (M := Multiplicative (X →₀ ℕ) × FreeMonoid Y)).symm

private lemma ofAdd_sup_sub_mul_left (a b : X →₀ ℕ) :
    Multiplicative.ofAdd ((a ⊔ b) - a) * Multiplicative.ofAdd a = Multiplicative.ofAdd (a ⊔ b) := by
  rw [← ofAdd_add, tsub_add_cancel_of_le le_sup_left]

private lemma ofAdd_sup_sub_mul_right (a b : X →₀ ℕ) :
    Multiplicative.ofAdd ((a ⊔ b) - b) * Multiplicative.ofAdd b = Multiplicative.ofAdd (a ⊔ b) := by
  rw [← ofAdd_add, tsub_add_cancel_of_le le_sup_right]

private lemma ofAdd_mul_ofAdd_eq {a b c : X →₀ ℕ} (h : a + b = c) :
    Multiplicative.ofAdd a * Multiplicative.ofAdd b = Multiplicative.ofAdd c := by
  rw [← ofAdd_add, h]

private lemma exists_lcm_cofactor {x₁ x₂ A₁ A₂ : X →₀ ℕ} {w₁ : Multiplicative (X →₀ ℕ)}
    (hw₁X : A₁ + x₁ = Multiplicative.toAdd w₁) (hw₂X : A₂ + x₂ = Multiplicative.toAdd w₁) :
    ∃ M : X →₀ ℕ,
      Multiplicative.ofAdd M * Multiplicative.ofAdd (x₁ ⊔ x₂) = w₁ ∧
      Multiplicative.ofAdd M * Multiplicative.ofAdd ((x₁ ⊔ x₂) - x₁) = Multiplicative.ofAdd A₁ ∧
      Multiplicative.ofAdd M * Multiplicative.ofAdd ((x₁ ⊔ x₂) - x₂) = Multiplicative.ofAdd A₂ := by
  have hLw : x₁ ⊔ x₂ ≤ Multiplicative.toAdd w₁ :=
    sup_le (by rw [← hw₁X]; exact le_add_self) (by rw [← hw₂X]; exact le_add_self)
  refine ⟨Multiplicative.toAdd w₁ - (x₁ ⊔ x₂), ?_, ?_, ?_⟩
  · rw [← ofAdd_add, tsub_add_cancel_of_le hLw, ofAdd_toAdd]
  · refine ofAdd_mul_ofAdd_eq (add_right_cancel (b := x₁) ?_)
    rw [add_assoc, tsub_add_cancel_of_le le_sup_left, tsub_add_cancel_of_le hLw, hw₁X]
  · refine ofAdd_mul_ofAdd_eq (add_right_cancel (b := x₂) ?_)
    rw [add_assoc, tsub_add_cancel_of_le le_sup_right, tsub_add_cancel_of_le hLw, hw₂X]

private lemma isMixedComposition_exists_form
    (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    {f g comp : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    {w : Multiplicative (X →₀ ℕ) × FreeMonoid Y}
    (hcomp : IsMixedComposition m hltY f g w comp) :
    ∃ u₁ v₁ u₂ v₂ : Multiplicative (X →₀ ℕ) × FreeMonoid Y,
      comp = single u₁ (1 : k) * f * single v₁ (1 : k) -
        single u₂ (1 : k) * g * single v₂ (1 : k) ∧
      u₁ * monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f * v₁ = w ∧
      u₂ * monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) g * v₂ = w := by
  set hlt := isMonomialOrder_mixedOrder m hltY
  set fX := Multiplicative.toAdd (monoidLeadingWord hlt f).1
  set gX := Multiplicative.toAdd (monoidLeadingWord hlt g).1
  have hfX : (monoidLeadingWord hlt f).1 = Multiplicative.ofAdd fX := (ofAdd_toAdd _).symm
  have hgX : (monoidLeadingWord hlt g).1 = Multiplicative.ofAdd gX := (ofAdd_toAdd _).symm
  have hL1 : Multiplicative.ofAdd ((fX ⊔ gX) - fX) * (monoidLeadingWord hlt f).1 * 1 =
      Multiplicative.ofAdd (fX ⊔ gX) := by
    rw [mul_one, hfX, ofAdd_sup_sub_mul_left]
  have hL2 : Multiplicative.ofAdd ((fX ⊔ gX) - gX) * (monoidLeadingWord hlt g).1 * 1 =
      Multiplicative.ofAdd (fX ⊔ gX) := by
    rw [mul_one, hgX, ofAdd_sup_sub_mul_right]
  cases hcomp with
  | inclusion c d hY _ _ =>
    exact ⟨(Multiplicative.ofAdd ((fX ⊔ gX) - fX), 1), (1, 1),
      (Multiplicative.ofAdd ((fX ⊔ gX) - gX), c), (1, d),
      by simp [single_one_one_mixed, fX, gX],
      Prod.ext hL1 (by simp), Prod.ext hL2 (by simp [hY])⟩
  | overlap c d c₀ hYf hYg _ =>
    exact ⟨(Multiplicative.ofAdd ((fX ⊔ gX) - fX), 1), (1, d),
      (Multiplicative.ofAdd ((fX ⊔ gX) - gX), c), (1, 1),
      by simp [single_one_one_mixed, fX, gX],
      Prod.ext hL1 (by simp), Prod.ext hL2 (by simp [hYf, hYg, mul_assoc])⟩
  | external c₀ _ _ _ =>
    exact ⟨(Multiplicative.ofAdd ((fX ⊔ gX) - fX), 1),
      (1, c₀ * (monoidLeadingWord hlt g).2),
      (Multiplicative.ofAdd ((fX ⊔ gX) - gX), (monoidLeadingWord hlt f).2 * c₀), (1, 1),
      by simp [single_one_one_mixed, fX, gX],
      Prod.ext hL1 (by simp [mul_assoc]), Prod.ext hL2 (by simp [mul_assoc])⟩

/-- Every word in the support of a mixed composition `(f, g)_w` of monic elements is strictly less
than `w` under `mixedOrder m ltY`. -/
theorem support_isMixedComposition_lt (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    {f g comp : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    {w : Multiplicative (X →₀ ℕ) × FreeMonoid Y}
    (hf : IsMonic (isMonomialOrder_mixedOrder m hltY) f)
    (hg : IsMonic (isMonomialOrder_mixedOrder m hltY) g)
    (hcomp : IsMixedComposition m hltY f g w comp) :
    ∀ u ∈ comp.coeff.support, mixedOrder m ltY u w := by
  obtain ⟨u₁, v₁, u₂, v₂, rfl, hw₁, hw₂⟩ := isMixedComposition_exists_form m hltY hcomp
  exact support_sub_mul_lt (isMonomialOrder_mixedOrder m hltY) hf hg hw₁ hw₂

/-- Every mixed composition of monic elements satisfies `comp = 0` or `\overline{comp} < w`. -/
theorem isMixedComposition_lt (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    {f g comp : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    {w : Multiplicative (X →₀ ℕ) × FreeMonoid Y}
    (hf : IsMonic (isMonomialOrder_mixedOrder m hltY) f)
    (hg : IsMonic (isMonomialOrder_mixedOrder m hltY) g)
    (hcomp : IsMixedComposition m hltY f g w comp) :
    comp = 0 ∨ mixedOrder m ltY (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) comp) w :=
  eq_zero_or_monoidLeadingWord_lt_of_forall (isMonomialOrder_mixedOrder m hltY)
    (support_isMixedComposition_lt m hltY hf hg hcomp)

/-- Every mixed composition of elements of `S` belongs to `TwoSidedIdeal.span S`. -/
lemma IsMixedComposition.mem_twoSidedIdeal_span
    {m : MonomialOrder X} {hltY : IsMonomialOrder ltY}
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    {f g comp : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    {w : Multiplicative (X →₀ ℕ) × FreeMonoid Y}
    (hf : f ∈ S) (hg : g ∈ S) (hcomp : IsMixedComposition m hltY f g w comp) :
    comp ∈ TwoSidedIdeal.span S := by
  obtain ⟨u₁, v₁, u₂, v₂, rfl, _, _⟩ := isMixedComposition_exists_form m hltY hcomp
  exact TwoSidedIdeal.sub_mem _
    (TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span hf)))
    (TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span hg)))

/-- A monic subset `S ⊆ k[[X] × Y*]` is a *Gröbner–Shirshov basis* in `k[X] ⊗ k⟨Y⟩` if every
nonzero element of `TwoSidedIdeal.span S` has its leading word divisible by the leading word of
some `s ∈ S` (`main.tex`, lines 1111–1114). -/
def IsMixedGroebnerShirshovBasis (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    (S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))) : Prop :=
  (∀ s ∈ S, IsMonic (isMonomialOrder_mixedOrder m hltY) s) ∧
    ∀ f ∈ TwoSidedIdeal.span S, f ≠ 0 →
      ∃ s ∈ S, ∃ a b : Multiplicative (X →₀ ℕ) × FreeMonoid Y,
        monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f =
          a * monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s * b

/-- Characterization of `IsMixedGroebnerShirshovBasis`. -/
@[simp]
lemma isMixedGroebnerShirshovBasis_iff (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    (S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))) :
    IsMixedGroebnerShirshovBasis m hltY S ↔
      (∀ s ∈ S, IsMonic (isMonomialOrder_mixedOrder m hltY) s) ∧
        ∀ f ∈ TwoSidedIdeal.span S, f ≠ 0 →
          ∃ s ∈ S, ∃ a b : Multiplicative (X →₀ ℕ) × FreeMonoid Y,
            monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) f =
              a * monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s * b :=
  Iff.rfl

/-- A Gröbner–Shirshov basis `S` in `k[X] ⊗ k⟨Y⟩` is *minimal* if no leading word of `s ∈ S` is
divisible by the leading word of any distinct `t ∈ S` (`main.tex`, lines 1120–1122). -/
def IsMinimalMixedGroebnerShirshovBasis (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    (S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))) : Prop :=
  IsMixedGroebnerShirshovBasis m hltY S ∧
    ∀ s ∈ S, ∀ t ∈ S, t ≠ s → ∀ a b : Multiplicative (X →₀ ℕ) × FreeMonoid Y,
      monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s ≠
        a * monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) t * b

/-- Characterization of `IsMinimalMixedGroebnerShirshovBasis`. -/
@[simp]
lemma isMinimalMixedGroebnerShirshovBasis_iff (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    (S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))) :
    IsMinimalMixedGroebnerShirshovBasis m hltY S ↔
      IsMixedGroebnerShirshovBasis m hltY S ∧
        ∀ s ∈ S, ∀ t ∈ S, t ≠ s → ∀ a b : Multiplicative (X →₀ ℕ) × FreeMonoid Y,
          monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s ≠
            a * monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) t * b :=
  Iff.rfl

private lemma commute_single_fst_one (d : Multiplicative (X →₀ ℕ))
    (f : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)) :
    single (d, (1 : FreeMonoid Y)) (1 : k) * f = f * single (d, (1 : FreeMonoid Y)) (1 : k) := by
  rw [← sum_single_coeff f, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [single_mul_single, one_mul, mul_one]
  exact congrArg (fun p ↦ single p (f.coeff w)) (Prod.ext (mul_comm d w.1) (by simp))

private lemma single_mul_single_eq_combine_fst
    (a b : Multiplicative (X →₀ ℕ) × FreeMonoid Y)
    (s : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)) :
    single a (1 : k) * s * single b (1 : k) =
      single (a.1 * b.1, a.2) (1 : k) * s *
        single ((1 : Multiplicative (X →₀ ℕ)), b.2) (1 : k) := by
  have hb : single b (1 : k) =
      single (b.1, (1 : FreeMonoid Y)) (1 : k) *
        single ((1 : Multiplicative (X →₀ ℕ)), b.2) (1 : k) := by
    rw [single_mul_single, one_mul]
    exact congrArg (fun p ↦ single p (1 : k)) (Prod.ext (mul_one b.1).symm (one_mul b.2).symm)
  rw [hb, ← mul_assoc, mul_assoc (single a (1 : k)), ← commute_single_fst_one b.1 s, ← mul_assoc,
    single_mul_single, one_mul,
    show a * (b.1, (1 : FreeMonoid Y)) = (a.1 * b.1, a.2) from Prod.ext rfl (mul_one a.2)]

/-- Key centrality lemma under the `Y`-first order `mixedOrder m ltY`: if
`(monoidLeadingWord s).2 = 1`, then every word in `s.coeff.support` has trivial `Y`-coordinate,
hence `s` commutes with `single (1, y) 1` for every `y : FreeMonoid Y`. -/
lemma commute_single_one_of_leadingWord_snd_eq_one (m : MonomialOrder X)
    (hltY : IsMonomialOrder ltY)
    {s : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    (hsY : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s).2 = 1)
    (y : FreeMonoid Y) :
    single ((1 : Multiplicative (X →₀ ℕ)), y) (1 : k) * s =
      s * single ((1 : Multiplicative (X →₀ ℕ)), y) (1 : k) := by
  set hlt := isMonomialOrder_mixedOrder m hltY
  rw [← sum_single_coeff s, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwY : w.2 = 1 := by
    rcases le_monoidLeadingWord_of_mem_support hlt hw with hltw | rfl
    · rw [mixedOrder_iff, hsY] at hltw
      rcases hltw with hlt1 | ⟨heq, _⟩
      · exact absurd hlt1 (hltY.not_lt_one w.2)
      · exact heq
    · exact hsY
  simp only [single_mul_single, one_mul, mul_one]
  exact congrArg (fun p ↦ single p (s.coeff w)) (Prod.ext (by simp) (by simp [hwY]))

private lemma equivModLT_of_mixed_comp_eq {M : Type*} [Monoid M]
    {lt : M → M → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k M)}
    {w w₁ u v a₁ b₁ a₂ b₂ p₁ q₁ p₂ q₂ : M}
    {s₁ s₂ comp : MonoidAlgebra k M}
    (hcomp : TrivialModLT hlt S w₁ comp)
    (hcomp_eq : comp = single p₁ (1 : k) * s₁ * single q₁ (1 : k) -
      single p₂ (1 : k) * s₂ * single q₂ (1 : k))
    (hw : u * w₁ * v = w)
    (ha₁ : u * p₁ = a₁) (hb₁ : q₁ * v = b₁)
    (ha₂ : u * p₂ = a₂) (hb₂ : q₂ * v = b₂) :
    EquivModLT hlt S w
      (single a₁ (1 : k) * s₁ * single b₁ (1 : k))
      (single a₂ (1 : k) * s₂ * single b₂ (1 : k)) := by
  rw [equivModLT_iff,
    single_mul_sub_factor u v a₁ b₁ a₂ b₂ p₁ q₁ p₂ q₂ s₁ s₂ ha₁ hb₁ ha₂ hb₂, ← hcomp_eq, ← hw]
  exact hcomp.mul_left_right u v

private lemma eq_one_and_eq_one_of_eq_mul_mul {y c d : FreeMonoid Y} (h : y = c * y * d) :
    c = 1 ∧ d = 1 := by
  have hlen := congrArg (fun z : FreeMonoid Y ↦ z.toList.length) h
  simp only [FreeMonoid.toList_mul, List.length_append] at hlen
  exact ⟨freeMonoid_ext_mixed (by simpa using List.eq_nil_of_length_eq_zero (by omega)),
    freeMonoid_ext_mixed (by simpa using List.eq_nil_of_length_eq_zero (by omega))⟩

private lemma exists_overlap_factor {y₁ y₂ c d : FreeMonoid Y}
    (heq : y₁ * d = c * y₂)
    (hstrict : y₁.toList.length + y₂.toList.length > (y₁ * d).toList.length) :
    ∃ c₀ : FreeMonoid Y, c₀ ≠ 1 ∧ y₁ = c * c₀ ∧ y₂ = c₀ * d := by
  have hl : y₁.toList ++ d.toList = c.toList ++ y₂.toList := by
    simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList heq
  have hcl : c.toList.length < y₁.toList.length := by
    have hlen : (y₁ * d).toList.length = c.toList.length + y₂.toList.length := by
      rw [heq, FreeMonoid.toList_mul, List.length_append]
    omega
  have htake : y₁.toList.take c.toList.length = c.toList := by
    have h1 := congrArg (List.take c.toList.length) hl
    rwa [List.take_append_of_le_length (le_of_lt hcl), List.take_left] at h1
  set C₀ : List Y := y₁.toList.drop c.toList.length
  have hy₁ : y₁.toList = c.toList ++ C₀ := by rw [← htake, List.take_append_drop]
  have hy₂ : y₂.toList = C₀ ++ d.toList := by
    rw [hy₁, List.append_assoc] at hl
    exact (List.append_cancel_left hl).symm
  have hC₀ : C₀ ≠ [] := by
    intro h0
    have : C₀.length = y₁.toList.length - c.toList.length := List.length_drop
    rw [h0, List.length_nil] at this; omega
  exact ⟨FreeMonoid.ofList C₀,
    fun h1 ↦ hC₀ (by simpa using congrArg FreeMonoid.toList h1),
    freeMonoid_ext_mixed (by simp [FreeMonoid.toList_mul, hy₁]),
    freeMonoid_ext_mixed (by simp [FreeMonoid.toList_mul, hy₂])⟩

private lemma sup_eq_add_of_inf_eq_zero {a b : X →₀ ℕ} (h : a ⊓ b = 0) : a ⊔ b = a + b := by
  ext x
  have hx : min (a x) (b x) = 0 := by simpa [Finsupp.inf_apply] using congrArg (· x) h
  change max (a x) (b x) = a x + b x
  omega

private lemma equivModLT_mixed_incl {m : MonomialOrder X} {hltY : IsMonomialOrder ltY}
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    (hcomp : ∀ f ∈ S, ∀ g ∈ S, ∀ w comp,
      IsMixedComposition m hltY f g w comp →
        TrivialModLT (isMonomialOrder_mixedOrder m hltY) S w comp)
    {s₁ s₂ : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    {A₁ A₂ : X →₀ ℕ} {a₁Y b₁Y a₂Y b₂Y c d : FreeMonoid Y}
    {w : Multiplicative (X →₀ ℕ) × FreeMonoid Y}
    (hw₁X : A₁ + Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).1 =
      Multiplicative.toAdd w.1)
    (hw₂X : A₂ + Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₂).1 =
      Multiplicative.toAdd w.1)
    (hw₁Y : a₁Y * (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).2 * b₁Y = w.2)
    (hY : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).2 =
      c * (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₂).2 * d)
    (haY : a₂Y = a₁Y * c) (hbY : b₂Y = d * b₁Y) :
    EquivModLT (isMonomialOrder_mixedOrder m hltY) S w
      (single (Multiplicative.ofAdd A₁, a₁Y) (1 : k) * s₁ * single (1, b₁Y) (1 : k))
      (single (Multiplicative.ofAdd A₂, a₂Y) (1 : k) * s₂ * single (1, b₂Y) (1 : k)) := by
  set hlt := isMonomialOrder_mixedOrder m hltY
  set x₁ := Multiplicative.toAdd (monoidLeadingWord hlt s₁).1
  set x₂ := Multiplicative.toAdd (monoidLeadingWord hlt s₂).1
  set y₁ := (monoidLeadingWord hlt s₁).2
  set y₂ := (monoidLeadingWord hlt s₂).2
  obtain ⟨M, hwX_eq, hMA₁, hMA₂⟩ := exists_lcm_cofactor hw₁X hw₂X
  have hcase_eq_lt : y₁ = y₂ → commMonomialOrder m (monoidLeadingWord hlt s₁).1
      (monoidLeadingWord hlt s₂).1 →
      EquivModLT hlt S w
        (single (Multiplicative.ofAdd A₁, a₁Y) (1 : k) * s₁ * single (1, b₁Y) (1 : k))
        (single (Multiplicative.ofAdd A₂, a₂Y) (1 : k) * s₂ * single (1, b₂Y) (1 : k)) := by
    intro heqY hltX
    obtain ⟨hc1, hd1⟩ := eq_one_and_eq_one_of_eq_mul_mul (heqY ▸ hY)
    have hnot : ¬ commMonomialOrder m (monoidLeadingWord hlt s₂).1
        (monoidLeadingWord hlt s₁).1 :=
      (isMonomialOrder_commMonomialOrder m).asymm hltX
    have hC1 := hcomp s₂ hs₂ s₁ hs₁ _ _
      (.inclusion (1 : FreeMonoid Y) (1 : FreeMonoid Y)
        (by rw [one_mul, mul_one]; exact heqY.symm) (fun _ ↦ hnot) (fun _ ↦ rfl))
    have hLcomm : x₂ ⊔ x₁ = x₁ ⊔ x₂ := sup_comm x₂ x₁
    refine (equivModLT_of_mixed_comp_eq hC1
      (u := (Multiplicative.ofAdd M, a₁Y)) (v := (1, b₁Y))
      (p₁ := (Multiplicative.ofAdd ((x₂ ⊔ x₁) - x₂), 1)) (q₁ := (1, 1))
      (p₂ := (Multiplicative.ofAdd ((x₂ ⊔ x₁) - x₁), 1)) (q₂ := (1, 1))
      (by rw [single_one_one_mixed, mul_one, mul_one]) ?_ ?_ ?_ ?_ ?_).symm
    · refine Prod.ext ?_ (by change a₁Y * y₂ * b₁Y = w.2; rw [← heqY, hw₁Y])
      change Multiplicative.ofAdd M * Multiplicative.ofAdd (x₂ ⊔ x₁) * 1 = w.1
      rw [mul_one, hLcomm, hwX_eq]
    · refine Prod.ext ?_ (by simp [haY, hc1])
      change Multiplicative.ofAdd M * Multiplicative.ofAdd ((x₂ ⊔ x₁) - x₂) = _
      rw [hLcomm, hMA₂]
    · exact Prod.ext (mul_one _) (by simp [hbY, hd1])
    · refine Prod.ext ?_ (mul_one _)
      change Multiplicative.ofAdd M * Multiplicative.ofAdd ((x₂ ⊔ x₁) - x₁) = _
      rw [hLcomm, hMA₁]
    · exact Prod.ext (mul_one _) (one_mul _)
  by_cases hy₂1 : y₂ = 1
  · have hs₂_comm : single (Multiplicative.ofAdd A₂, a₂Y) (1 : k) * s₂ * single (1, b₂Y) (1 : k) =
        single (Multiplicative.ofAdd A₂, a₁Y) (1 : k) * s₂ * single (1, y₁ * b₁Y) (1 : k) := by
      have ha₂_split : single (Multiplicative.ofAdd A₂, a₂Y) (1 : k) =
          single (Multiplicative.ofAdd A₂, a₁Y) (1 : k) * single (1, c) (1 : k) := by
        rw [single_mul_single, one_mul]
        exact congrArg (fun p ↦ single p (1 : k)) (Prod.ext (mul_one _).symm haY)
      rw [ha₂_split, mul_assoc (single (Multiplicative.ofAdd A₂, a₁Y) (1 : k)),
        commute_single_one_of_leadingWord_snd_eq_one m hltY hy₂1 c, ← mul_assoc,
        mul_assoc (single (Multiplicative.ofAdd A₂, a₁Y) (1 : k) * s₂), single_mul_single, one_mul]
      exact congrArg (fun p ↦ single (Multiplicative.ofAdd A₂, a₁Y) (1 : k) * s₂ * single p (1 : k))
        (Prod.ext (one_mul _) (by simp [hbY, hY, hy₂1, mul_assoc]))
    by_cases hltX : y₁ = y₂ ∧ commMonomialOrder m (monoidLeadingWord hlt s₁).1
        (monoidLeadingWord hlt s₂).1
    · exact hcase_eq_lt hltX.1 hltX.2
    · rw [hs₂_comm]
      have hC1 := hcomp s₁ hs₁ s₂ hs₂ _ _
        (.inclusion (1 : FreeMonoid Y) y₁
          (by change y₁ = 1 * y₂ * y₁; rw [hy₂1, one_mul, one_mul])
          (fun h1 h2 ↦ hltX ⟨h1, h2⟩) (fun _ ↦ rfl))
      refine equivModLT_of_mixed_comp_eq hC1
        (u := (Multiplicative.ofAdd M, a₁Y)) (v := (1, b₁Y))
        (p₁ := (Multiplicative.ofAdd ((x₁ ⊔ x₂) - x₁), 1)) (q₁ := (1, 1))
        (p₂ := (Multiplicative.ofAdd ((x₁ ⊔ x₂) - x₂), 1)) (q₂ := (1, y₁))
        (by rw [single_one_one_mixed, mul_one]) ?_ ?_ ?_ ?_ ?_
      · refine Prod.ext ?_ hw₁Y
        change Multiplicative.ofAdd M * Multiplicative.ofAdd (x₁ ⊔ x₂) * 1 = w.1
        rw [mul_one, hwX_eq]
      · exact Prod.ext hMA₁ (mul_one _)
      · exact Prod.ext (mul_one _) (one_mul _)
      · exact Prod.ext hMA₂ (mul_one _)
      · exact Prod.ext (mul_one _) rfl
  · by_cases hltX : y₁ = y₂ ∧ commMonomialOrder m (monoidLeadingWord hlt s₁).1
        (monoidLeadingWord hlt s₂).1
    · exact hcase_eq_lt hltX.1 hltX.2
    · have hC1 := hcomp s₁ hs₁ s₂ hs₂ _ _
        (.inclusion c d hY (fun h1 h2 ↦ hltX ⟨h1, h2⟩) (fun h ↦ absurd h hy₂1))
      refine equivModLT_of_mixed_comp_eq hC1
        (u := (Multiplicative.ofAdd M, a₁Y)) (v := (1, b₁Y))
        (p₁ := (Multiplicative.ofAdd ((x₁ ⊔ x₂) - x₁), 1)) (q₁ := (1, 1))
        (p₂ := (Multiplicative.ofAdd ((x₁ ⊔ x₂) - x₂), c)) (q₂ := (1, d))
        (by rw [single_one_one_mixed, mul_one]) ?_ ?_ ?_ ?_ ?_
      · refine Prod.ext ?_ hw₁Y
        change Multiplicative.ofAdd M * Multiplicative.ofAdd (x₁ ⊔ x₂) * 1 = w.1
        rw [mul_one, hwX_eq]
      · exact Prod.ext hMA₁ (mul_one _)
      · exact Prod.ext (mul_one _) (one_mul _)
      · exact Prod.ext hMA₂ haY.symm
      · exact Prod.ext (mul_one _) hbY.symm

private lemma equivModLT_mixed_disjoint {m : MonomialOrder X} {hltY : IsMonomialOrder ltY}
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    (hS : ∀ s ∈ S, IsMonic (isMonomialOrder_mixedOrder m hltY) s)
    (hcomp : ∀ f ∈ S, ∀ g ∈ S, ∀ w comp,
      IsMixedComposition m hltY f g w comp →
        TrivialModLT (isMonomialOrder_mixedOrder m hltY) S w comp)
    {s₁ s₂ : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    {A₁ A₂ : X →₀ ℕ} {a₁Y b₁Y a₂Y b₂Y c₀ : FreeMonoid Y}
    {w : Multiplicative (X →₀ ℕ) × FreeMonoid Y}
    (hw₁X : A₁ + Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).1 =
      Multiplicative.toAdd w.1)
    (hw₂X : A₂ + Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₂).1 =
      Multiplicative.toAdd w.1)
    (hw₁Y : a₁Y * (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).2 * b₁Y = w.2)
    (haY : a₂Y = a₁Y * (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).2 * c₀)
    (hbY : b₁Y = c₀ * (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₂).2 * b₂Y) :
    EquivModLT (isMonomialOrder_mixedOrder m hltY) S w
      (single (Multiplicative.ofAdd A₁, a₁Y) (1 : k) * s₁ * single (1, b₁Y) (1 : k))
      (single (Multiplicative.ofAdd A₂, a₂Y) (1 : k) * s₂ * single (1, b₂Y) (1 : k)) := by
  set hlt := isMonomialOrder_mixedOrder m hltY
  set x₁ := Multiplicative.toAdd (monoidLeadingWord hlt s₁).1
  set x₂ := Multiplicative.toAdd (monoidLeadingWord hlt s₂).1
  set y₁ := (monoidLeadingWord hlt s₁).2
  set y₂ := (monoidLeadingWord hlt s₂).2
  obtain ⟨M, hwX_eq, hMA₁, hMA₂⟩ := exists_lcm_cofactor hw₁X hw₂X
  by_cases hgcd : x₁ ⊓ x₂ = 0
  · have hLadd : x₁ ⊔ x₂ = x₁ + x₂ := sup_eq_add_of_inf_eq_zero hgcd
    have hLx₁ : (x₁ ⊔ x₂) - x₁ = x₂ := by rw [hLadd, add_tsub_cancel_left]
    have hLx₂ : (x₁ ⊔ x₂) - x₂ = x₁ := by rw [hLadd, add_tsub_cancel_right]
    have hdisj := trivialModLT_disjoint_mul hlt hs₁ hs₂ (hS s₁ hs₁) (hS s₂ hs₂) (1, c₀)
    have hdisj_eq :
        s₁ * single ((1, c₀) * monoidLeadingWord hlt s₂) (1 : k) -
          single (monoidLeadingWord hlt s₁ * (1, c₀)) (1 : k) * s₂ =
        single (Multiplicative.ofAdd x₂, 1) (1 : k) * s₁ * single (1, c₀ * y₂) (1 : k) -
          single (Multiplicative.ofAdd x₁, y₁ * c₀) (1 : k) * s₂ * single (1, 1) (1 : k) := by
      have hterm1 : s₁ * single ((1, c₀) * monoidLeadingWord hlt s₂) (1 : k) =
          single (Multiplicative.ofAdd x₂, 1) (1 : k) * s₁ * single (1, c₀ * y₂) (1 : k) := by
        have hsplit : single ((1, c₀) * monoidLeadingWord hlt s₂) (1 : k) =
            single (Multiplicative.ofAdd x₂, (1 : FreeMonoid Y)) (1 : k) *
              single ((1 : Multiplicative (X →₀ ℕ)), c₀ * y₂) (1 : k) := by
          rw [single_mul_single, one_mul]
          exact congrArg (fun p ↦ single p (1 : k))
            (Prod.ext (by simp [x₂]) (by simp [y₂]))
        rw [hsplit, ← mul_assoc, ← commute_single_fst_one (Multiplicative.ofAdd x₂) s₁]
      have hterm2 : single (monoidLeadingWord hlt s₁ * (1, c₀)) (1 : k) * s₂ =
          single (Multiplicative.ofAdd x₁, y₁ * c₀) (1 : k) * s₂ * single (1, 1) (1 : k) := by
        rw [single_one_one_mixed, mul_one]
        exact congrArg (fun p ↦ single p (1 : k) * s₂)
          (Prod.ext (by simp [x₁]) (by simp [y₁]))
      rw [hterm1, hterm2]
    refine equivModLT_of_mixed_comp_eq hdisj hdisj_eq
      (u := (Multiplicative.ofAdd M, a₁Y)) (v := (1, b₂Y)) ?_ ?_ ?_ ?_ ?_
    · refine Prod.ext ?_ (by simp [← hw₁Y, hbY, y₁, y₂, mul_assoc])
      have hprod : (monoidLeadingWord hlt s₁).1 * (monoidLeadingWord hlt s₂).1 =
          Multiplicative.ofAdd (x₁ ⊔ x₂) := by
        rw [hLadd, ofAdd_add]; simp [x₁, x₂]
      simpa [mul_assoc, hprod] using hwX_eq
    · exact Prod.ext (by rw [← hLx₁]; exact hMA₁) (mul_one _)
    · exact Prod.ext (mul_one _) (by simp [hbY, mul_assoc])
    · exact Prod.ext (by rw [← hLx₂]; exact hMA₂) (by simp [haY, mul_assoc])
    · exact Prod.ext (mul_one _) (one_mul _)
  · by_cases hy₂ : y₂ = 1
    · have hs₂_comm : single (Multiplicative.ofAdd A₂, a₂Y) (1 : k) * s₂ * single (1, b₂Y) (1 : k) =
          single (Multiplicative.ofAdd A₂, a₁Y) (1 : k) * s₂ * single (1, y₁ * b₁Y) (1 : k) := by
        have ha₂_split : single (Multiplicative.ofAdd A₂, a₂Y) (1 : k) =
            single (Multiplicative.ofAdd A₂, a₁Y) (1 : k) * single (1, y₁ * c₀) (1 : k) := by
          rw [single_mul_single, one_mul]
          exact congrArg (fun p ↦ single p (1 : k))
            (Prod.ext (mul_one _).symm (by simp [haY, y₁, mul_assoc]))
        rw [ha₂_split, mul_assoc (single (Multiplicative.ofAdd A₂, a₁Y) (1 : k)),
          commute_single_one_of_leadingWord_snd_eq_one m hltY hy₂ (y₁ * c₀), ← mul_assoc,
          mul_assoc (single (Multiplicative.ofAdd A₂, a₁Y) (1 : k) * s₂), single_mul_single,
          one_mul]
        exact congrArg
          (fun p ↦ single (Multiplicative.ofAdd A₂, a₁Y) (1 : k) * s₂ * single p (1 : k))
          (Prod.ext (one_mul _) (by simp [hbY, hy₂, mul_assoc]))
      rw [hs₂_comm]
      exact equivModLT_mixed_incl hcomp hs₁ hs₂ hw₁X hw₂X hw₁Y (c := 1) (d := y₁)
        (by change y₁ = 1 * y₂ * y₁; rw [hy₂, one_mul, one_mul]) (mul_one _).symm rfl
    · by_cases hy₁ : y₁ = 1
      · have hs₁_comm :
            single (Multiplicative.ofAdd A₁, a₁Y) (1 : k) * s₁ * single (1, b₁Y) (1 : k) =
            single (Multiplicative.ofAdd A₁, a₂Y) (1 : k) * s₁ * single (1, y₂ * b₂Y) (1 : k) := by
          have hb₁_split : single (1, b₁Y) (1 : k) =
              single ((1 : Multiplicative (X →₀ ℕ)), c₀) (1 : k) *
                single ((1 : Multiplicative (X →₀ ℕ)), y₂ * b₂Y) (1 : k) := by
            rw [single_mul_single, one_mul]
            exact congrArg (fun p ↦ single p (1 : k))
              (Prod.ext (one_mul _).symm (by simp [hbY, y₂, mul_assoc]))
          rw [hb₁_split, ← mul_assoc,
            mul_assoc (single (Multiplicative.ofAdd A₁, a₁Y) (1 : k)),
            ← commute_single_one_of_leadingWord_snd_eq_one m hltY hy₁ c₀,
            ← mul_assoc, single_mul_single, one_mul]
          exact congrArg
            (fun p ↦ single p (1 : k) * s₁ * single (1, y₂ * b₂Y) (1 : k))
            (Prod.ext (mul_one _) (by simp [haY, hy₁]))
        rw [hs₁_comm]
        have hw₂Y : a₂Y * y₂ * b₂Y = w.2 := by rw [← hw₁Y, haY, hbY, hy₁]; simp [mul_assoc]
        exact (equivModLT_mixed_incl hcomp hs₂ hs₁ hw₂X hw₁X hw₂Y (c := 1) (d := y₂)
          (by change y₂ = 1 * y₁ * y₂; rw [hy₁, one_mul, one_mul]) (mul_one _).symm rfl).symm
      · have hC3 := hcomp s₁ hs₁ s₂ hs₂ _ _ (.external c₀ hgcd hy₁ hy₂)
        refine equivModLT_of_mixed_comp_eq hC3
          (u := (Multiplicative.ofAdd M, a₁Y)) (v := (1, b₂Y))
          (p₁ := (Multiplicative.ofAdd ((x₁ ⊔ x₂) - x₁), 1)) (q₁ := (1, c₀ * y₂))
          (p₂ := (Multiplicative.ofAdd ((x₁ ⊔ x₂) - x₂), y₁ * c₀)) (q₂ := (1, 1))
          (by rw [single_one_one_mixed, mul_one]) ?_ ?_ ?_ ?_ ?_
        · refine Prod.ext ?_ (by simp [← hw₁Y, hbY, y₁, y₂, mul_assoc])
          change Multiplicative.ofAdd M * Multiplicative.ofAdd (x₁ ⊔ x₂) * 1 = w.1
          rw [mul_one, hwX_eq]
        · exact Prod.ext hMA₁ (mul_one _)
        · exact Prod.ext (mul_one _) (by simp [hbY, mul_assoc])
        · exact Prod.ext hMA₂ (by simp [haY, mul_assoc])
        · exact Prod.ext (mul_one _) (one_mul _)

private lemma equivModLT_mixed_overlap {m : MonomialOrder X} {hltY : IsMonomialOrder ltY}
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    (hcomp : ∀ f ∈ S, ∀ g ∈ S, ∀ w comp,
      IsMixedComposition m hltY f g w comp →
        TrivialModLT (isMonomialOrder_mixedOrder m hltY) S w comp)
    {s₁ s₂ : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    {A₁ A₂ : X →₀ ℕ} {a₁Y b₁Y a₂Y b₂Y c d : FreeMonoid Y}
    {w : Multiplicative (X →₀ ℕ) × FreeMonoid Y}
    (hw₁X : A₁ + Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).1 =
      Multiplicative.toAdd w.1)
    (hw₂X : A₂ + Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₂).1 =
      Multiplicative.toAdd w.1)
    (hw₁Y : a₁Y * (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).2 * b₁Y = w.2)
    (hYeq : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).2 * d =
      c * (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₂).2)
    (hstrict : (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).2.toList.length +
      (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₂).2.toList.length >
      ((monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁).2 * d).toList.length)
    (haY : a₂Y = a₁Y * c) (hbY : b₁Y = d * b₂Y) :
    EquivModLT (isMonomialOrder_mixedOrder m hltY) S w
      (single (Multiplicative.ofAdd A₁, a₁Y) (1 : k) * s₁ * single (1, b₁Y) (1 : k))
      (single (Multiplicative.ofAdd A₂, a₂Y) (1 : k) * s₂ * single (1, b₂Y) (1 : k)) := by
  set hlt := isMonomialOrder_mixedOrder m hltY
  set x₁ := Multiplicative.toAdd (monoidLeadingWord hlt s₁).1
  set x₂ := Multiplicative.toAdd (monoidLeadingWord hlt s₂).1
  obtain ⟨M, hwX_eq, hMA₁, hMA₂⟩ := exists_lcm_cofactor hw₁X hw₂X
  obtain ⟨c₀, hc₀, hYf, hYg⟩ := exists_overlap_factor hYeq hstrict
  have hC2 := hcomp s₁ hs₁ s₂ hs₂ _ _ (.overlap c d c₀ hYf hYg hc₀)
  refine equivModLT_of_mixed_comp_eq hC2
    (u := (Multiplicative.ofAdd M, a₁Y)) (v := (1, b₂Y))
    (p₁ := (Multiplicative.ofAdd ((x₁ ⊔ x₂) - x₁), 1)) (q₁ := (1, d))
    (p₂ := (Multiplicative.ofAdd ((x₁ ⊔ x₂) - x₂), c)) (q₂ := (1, 1))
    (by rw [single_one_one_mixed, mul_one]) ?_ ?_ ?_ ?_ ?_
  · refine Prod.ext ?_ (by simp [← hw₁Y, hbY, mul_assoc])
    change Multiplicative.ofAdd M * Multiplicative.ofAdd (x₁ ⊔ x₂) * 1 = w.1
    rw [mul_one, hwX_eq]
  · exact Prod.ext hMA₁ (mul_one _)
  · exact Prod.ext (mul_one _) hbY.symm
  · exact Prod.ext hMA₂ haY.symm
  · exact Prod.ext (mul_one _) (one_mul _)

/-- Pairwise confluence in `k[X] ⊗ k⟨Y⟩`: if `S` is monic and every mixed composition of elements
of `S` is trivial, then `a₁ s₁ b₁ ≡ a₂ s₂ b₂ mod (S, w)` whenever `a₁ s̄₁ b₁ = w = a₂ s̄₂ b₂`. -/
theorem equivModLT_of_eq_mul_leadingWord_mixed
    {m : MonomialOrder X} {hltY : IsMonomialOrder ltY}
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    (hS : ∀ s ∈ S, IsMonic (isMonomialOrder_mixedOrder m hltY) s)
    (hcomp : ∀ f ∈ S, ∀ g ∈ S, ∀ w comp,
      IsMixedComposition m hltY f g w comp →
        TrivialModLT (isMonomialOrder_mixedOrder m hltY) S w comp)
    {s₁ s₂ : MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    {a₁ b₁ a₂ b₂ w : Multiplicative (X →₀ ℕ) × FreeMonoid Y}
    (hw₁ : a₁ * monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₁ * b₁ = w)
    (hw₂ : a₂ * monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s₂ * b₂ = w) :
    EquivModLT (isMonomialOrder_mixedOrder m hltY) S w
      (single a₁ (1 : k) * s₁ * single b₁ (1 : k))
      (single a₂ (1 : k) * s₂ * single b₂ (1 : k)) := by
  set hlt := isMonomialOrder_mixedOrder m hltY
  rw [single_mul_single_eq_combine_fst a₁ b₁ s₁, single_mul_single_eq_combine_fst a₂ b₂ s₂]
  set A₁ := Multiplicative.toAdd (a₁.1 * b₁.1)
  set A₂ := Multiplicative.toAdd (a₂.1 * b₂.1)
  rw [show a₁.1 * b₁.1 = Multiplicative.ofAdd A₁ from (ofAdd_toAdd _).symm,
    show a₂.1 * b₂.1 = Multiplicative.ofAdd A₂ from (ofAdd_toAdd _).symm]
  have hw₁X : A₁ + Multiplicative.toAdd (monoidLeadingWord hlt s₁).1 =
      Multiplicative.toAdd w.1 := by
    have h1 := congrArg (fun p : Multiplicative (X →₀ ℕ) × FreeMonoid Y ↦ Multiplicative.toAdd p.1)
      hw₁
    simp only [Prod.fst_mul, toAdd_mul] at h1
    rw [← h1]; simp only [A₁, toAdd_mul]; abel
  have hw₂X : A₂ + Multiplicative.toAdd (monoidLeadingWord hlt s₂).1 =
      Multiplicative.toAdd w.1 := by
    have h2 := congrArg (fun p : Multiplicative (X →₀ ℕ) × FreeMonoid Y ↦ Multiplicative.toAdd p.1)
      hw₂
    simp only [Prod.fst_mul, toAdd_mul] at h2
    rw [← h2]; simp only [A₂, toAdd_mul]; abel
  have hw₁Y : a₁.2 * (monoidLeadingWord hlt s₁).2 * b₁.2 = w.2 := congrArg Prod.snd hw₁
  have hw₂Y : a₂.2 * (monoidLeadingWord hlt s₂).2 * b₂.2 = w.2 := congrArg Prod.snd hw₂
  cases wordRelativePos_of_eq (hw₁Y.trans hw₂Y.symm) with
  | disjointLeft _ haY hbY =>
    exact equivModLT_mixed_disjoint hS hcomp hs₁ hs₂ hw₁X hw₂X hw₁Y haY hbY
  | disjointRight _ haY hbY =>
    exact (equivModLT_mixed_disjoint hS hcomp hs₂ hs₁ hw₂X hw₁X hw₂Y haY hbY).symm
  | inclLeft _ _ hY haY hbY =>
    exact equivModLT_mixed_incl hcomp hs₁ hs₂ hw₁X hw₂X hw₁Y hY haY hbY
  | inclRight _ _ hY haY hbY =>
    exact (equivModLT_mixed_incl hcomp hs₂ hs₁ hw₂X hw₁X hw₂Y hY haY hbY).symm
  | overlapLeft _ _ hYeq hstrict haY hbY =>
    exact equivModLT_mixed_overlap hcomp hs₁ hs₂ hw₁X hw₂X hw₁Y hYeq hstrict haY hbY
  | overlapRight _ _ hYeq hstrict haY hbY =>
    exact (equivModLT_mixed_overlap hcomp hs₂ hs₁ hw₂X hw₁X hw₂Y hYeq hstrict haY hbY).symm

/-- **Mikhalev–Zolotykh Composition–Diamond Lemma (`main.tex`, lines 1116–1119)**: for a monic
subset `S ⊆ k[[X] × Y*]`, the following are equivalent:
1. Every mixed composition `C₁, C₂, C₃` of elements of `S` is trivial modulo `(S, w)`;
2. `S` is a Gröbner–Shirshov basis in `k[X] ⊗ k⟨Y⟩`;
3. The images of `S`-irreducible words form a `k`-basis of `k[[X] × Y*] ⧸ TwoSidedIdeal.span S`. -/
theorem mixed_composition_diamond_tfae (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    (hS : ∀ s ∈ S, IsMonic (isMonomialOrder_mixedOrder m hltY) s) :
    List.TFAE [
      ∀ f ∈ S, ∀ g ∈ S, ∀ w comp,
        IsMixedComposition m hltY f g w comp →
          TrivialModLT (isMonomialOrder_mixedOrder m hltY) S w comp,
      IsMixedGroebnerShirshovBasis m hltY S,
      LinearIndependent k (fun u : IrreducibleWords (isMonomialOrder_mixedOrder m hltY) S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) ∧
      Submodule.span k (Set.range (fun u : IrreducibleWords (isMonomialOrder_mixedOrder m hltY) S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)))) = ⊤
    ] := by
  set hlt := isMonomialOrder_mixedOrder m hltY
  tfae_have 1 → 2 := fun hcomp ↦
    ⟨hS, fun f hf hf0 ↦
      exists_mul_leadingWord_of_equivModLT_pair hlt hS
        (fun s₁ hs₁ s₂ hs₂ a₁ b₁ a₂ b₂ w hw₁ hw₂ ↦
          equivModLT_of_eq_mul_leadingWord_mixed hS hcomp hs₁ hs₂ hw₁ hw₂) hf hf0⟩
  tfae_have 2 → 3 := fun hGSB ↦
    linearIndependent_and_span_of_leadingWord_mem hlt hS hGSB.2
  tfae_have 3 → 1 := by
    rintro ⟨hli, _⟩ f hf g hg w comp hcomp
    by_cases h0 : comp = 0
    · rw [h0]; exact trivialModLT_zero hlt S w
    · obtain ⟨g', r, hceq, hg', hr_supp, _⟩ := exists_reduction_decomp hlt hS comp
      have hcompI : comp ∈ TwoSidedIdeal.span S := hcomp.mem_twoSidedIdeal_span hf hg
      have hg'I : g' ∈ TwoSidedIdeal.span S := by
        rw [mem_twoSidedIdeal_span_iff]
        refine Submodule.span_mono ?_ hg'
        rintro q ⟨s, hs, a, b, _, rfl⟩
        exact ⟨s, hs, a, b, rfl⟩
      have hrI : r ∈ TwoSidedIdeal.span S := by
        have : r = comp - g' := by rw [hceq]; abel
        rw [this]
        exact TwoSidedIdeal.sub_mem _ hcompI hg'I
      have hr0 : r = 0 := eq_zero_of_mem_supported_of_mem_twoSidedIdeal hlt hli hr_supp hrI
      have hcg : comp = g' := by rw [hceq, hr0, add_zero]
      have hlt_comp : mixedOrder m ltY (monoidLeadingWord hlt comp) w :=
        (isMixedComposition_lt m hltY (hS f hf) (hS g hg) hcomp).resolve_left h0
      rw [hcg, trivialModLT_iff, trivialModLTSubmodule_def]
      refine Submodule.span_mono ?_ hg'
      rintro q ⟨s, hs, a, b, hle, rfl⟩
      refine ⟨s, hs, a, b, ?_, rfl⟩
      rcases hle with h1 | h1
      · exact hlt.trans h1 hlt_comp
      · exact h1.symm ▸ hlt_comp
  tfae_finish

/-- For a monic subset `S ⊆ k[[X] × Y*]`, `S` is a Gröbner–Shirshov basis in `k[X] ⊗ k⟨Y⟩` if and
only if every mixed composition `C₁, C₂, C₃` of elements of `S` is trivial (`main.tex`,
lines 1117–1119). -/
theorem isMixedGroebnerShirshovBasis_iff_forall_composition_trivial
    (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    (hS : ∀ s ∈ S, IsMonic (isMonomialOrder_mixedOrder m hltY) s) :
    IsMixedGroebnerShirshovBasis m hltY S ↔
      ∀ f ∈ S, ∀ g ∈ S, ∀ w comp,
        IsMixedComposition m hltY f g w comp →
          TrivialModLT (isMonomialOrder_mixedOrder m hltY) S w comp :=
  (mixed_composition_diamond_tfae m hltY hS).out 2 1

/-- Explicit `k`-basis of irreducible words for `k[[X] × Y*] ⧸ TwoSidedIdeal.span S` when `S` is a
mixed Gröbner–Shirshov basis. -/
def basisQuotientOfMixedGSB {m : MonomialOrder X} {hltY : IsMonomialOrder ltY}
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    (hGSB : IsMixedGroebnerShirshovBasis m hltY S) :
    Module.Basis (IrreducibleWords (isMonomialOrder_mixedOrder m hltY) S) k
      (TwoSidedIdeal.span S).ringCon.Quotient :=
  have h3 :
      LinearIndependent k (fun u : IrreducibleWords (isMonomialOrder_mixedOrder m hltY) S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) ∧
      Submodule.span k (Set.range (fun u : IrreducibleWords (isMonomialOrder_mixedOrder m hltY) S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)))) = ⊤ :=
    ((mixed_composition_diamond_tfae m hltY hGSB.1).out 2 3).mp hGSB
  Module.Basis.mk h3.1 h3.2.ge

/-- Evaluation of `basisQuotientOfMixedGSB` on an irreducible word. -/
@[simp]
lemma basisQuotientOfMixedGSB_apply {m : MonomialOrder X} {hltY : IsMonomialOrder ltY}
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    (hGSB : IsMixedGroebnerShirshovBasis m hltY S)
    (u : IrreducibleWords (isMonomialOrder_mixedOrder m hltY) S) :
    basisQuotientOfMixedGSB hGSB u =
      (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)) := by
  simp [basisQuotientOfMixedGSB]

end MixedCompositionsAndCD

section Theorem46

/-- The `X`-commutator set `S₁ = {x_i x_j - x_j x_i | x_i > x_j} ⊆ k[X* × Y*]`
(`main.tex`, line 1133). -/
def commutatorSetXTensor (k X Y : Type*) [Ring k] [LinearOrder X] :
    Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)) :=
  {h | ∃ x y : X, y < x ∧
    h = single (FreeMonoid.of x * FreeMonoid.of y, (1 : FreeMonoid Y)) (1 : k) -
        single (FreeMonoid.of y * FreeMonoid.of x, (1 : FreeMonoid Y)) (1 : k)}

/-- Membership characterization for `commutatorSetXTensor`. -/
@[simp]
lemma mem_commutatorSetXTensor_iff {k X Y : Type*} [Ring k] [LinearOrder X]
    {h : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)} :
    h ∈ commutatorSetXTensor k X Y ↔
      ∃ x y : X, y < x ∧
        h = single (FreeMonoid.of x * FreeMonoid.of y, (1 : FreeMonoid Y)) (1 : k) -
            single (FreeMonoid.of y * FreeMonoid.of x, (1 : FreeMonoid Y)) (1 : k) :=
  Iff.rfl

/-- Each commutator `(x y, 1) - (y x, 1)` (`y < x`) is monic with leading word `(x y, 1)` under
`mixedEpsOrder m ltY`. -/
lemma isMonic_and_leadingWord_commutatorXTensor {k X Y : Type*} [Ring k] [Nontrivial k]
    [LinearOrder X] {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (m : MonomialOrder X) (hltY : IsMonomialOrder ltY) {x y : X} (hyx : y < x) :
    IsMonic (isMonomialOrder_mixedEpsOrder m hltY)
        (single (FreeMonoid.of x * FreeMonoid.of y, (1 : FreeMonoid Y)) (1 : k) -
          single (FreeMonoid.of y * FreeMonoid.of x, (1 : FreeMonoid Y)) (1 : k)) ∧
      monoidLeadingWord (isMonomialOrder_mixedEpsOrder m hltY)
        (single (FreeMonoid.of x * FreeMonoid.of y, (1 : FreeMonoid Y)) (1 : k) -
          single (FreeMonoid.of y * FreeMonoid.of x, (1 : FreeMonoid Y)) (1 : k)) =
        (FreeMonoid.of x * FreeMonoid.of y, (1 : FreeMonoid Y)) := by
  classical
  set hlt' := isMonomialOrder_mixedEpsOrder m hltY
  have hmon := isMonic_single (k := k) hlt' (FreeMonoid.of x * FreeMonoid.of y, (1 : FreeMonoid Y))
  have hlw := monoidLeadingWord_single (k := k) hlt'
    (FreeMonoid.of x * FreeMonoid.of y, (1 : FreeMonoid Y)) one_ne_zero
  have hsub := isMonic_sub_of_forall_lt hlt' hmon
    (g := single (FreeMonoid.of y * FreeMonoid.of x, (1 : FreeMonoid Y)) (1 : k)) fun u hu ↦ ?_
  · rwa [hlw] at hsub
  · rw [hlw]
    rw [coeff_single] at hu
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    right
    refine ⟨⟨by simp [add_comm], rfl⟩, ?_⟩
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
    exact List.Lex.rel hyx

/-- Every element of `commutatorSetXTensor k X Y` lies in the kernel of `gammaTensorAlgHom`. -/
lemma gammaTensorAlgHom_eq_zero_of_mem_commutatorSetXTensor {k X Y : Type*} [CommRing k]
    [LinearOrder X] {h : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)}
    (hh : h ∈ commutatorSetXTensor k X Y) :
    gammaTensorAlgHom h = 0 := by
  rcases hh with ⟨x, y, _, rfl⟩
  simp [add_comm]

/-- The lifted generating set `S' = {δ(u s) | s ∈ S, u ∈ U(s̄^X)} ∪ S₁ ⊆ k[X* × Y*]`
(`main.tex`, lines 1130–1133). -/
def mixedLiftSet {k X Y : Type*} [CommRing k] [LinearOrder X]
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    (S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))) :
    Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)) :=
  {f | ∃ s ∈ S,
    ∃ u ∈ middleMonomials
      (Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s).1),
      f = deltaTensorLinMap (single (Multiplicative.ofAdd u, (1 : FreeMonoid Y)) (1 : k) * s)} ∪
    commutatorSetXTensor k X Y

/-- Membership characterization for `mixedLiftSet`. -/
@[simp]
lemma mem_mixedLiftSet_iff {k X Y : Type*} [CommRing k] [LinearOrder X]
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    (S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y)))
    (f : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)) :
    f ∈ mixedLiftSet m hltY S ↔
      (∃ s ∈ S,
        ∃ u ∈ middleMonomials
          (Multiplicative.toAdd (monoidLeadingWord (isMonomialOrder_mixedOrder m hltY) s).1),
          f = deltaTensorLinMap
            (single (Multiplicative.ofAdd u, (1 : FreeMonoid Y)) (1 : k) * s)) ∨
      f ∈ commutatorSetXTensor k X Y :=
  Iff.rfl

/-- `commutatorSetXTensor k X Y` is a subset of `mixedLiftSet m hltY S`. -/
lemma commutatorSetXTensor_subset_mixedLiftSet {k X Y : Type*} [CommRing k] [LinearOrder X]
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    (S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))) :
    commutatorSetXTensor k X Y ⊆ mixedLiftSet m hltY S :=
  Set.subset_union_right

private lemma exists_adjacent_inversion_mixed {X : Type*} [LinearOrder X] :
    ∀ l : List X, ¬ l.Pairwise (· ≤ ·) →
      ∃ (p : List X) (x y : X) (q : List X), l = p ++ [x, y] ++ q ∧ y < x
  | [], h => absurd List.Pairwise.nil h
  | [_], h => absurd (List.pairwise_singleton _ _) h
  | a :: b :: t, h => by
    by_cases hab : b < a
    · exact ⟨[], a, b, t, rfl, hab⟩
    · have hle : a ≤ b := not_lt.mp hab
      have hbt : ¬ (b :: t).Pairwise (· ≤ ·) := fun hp ↦ h <|
        List.pairwise_cons.mpr ⟨fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact hle
          · exact le_trans hle (List.rel_of_pairwise_cons hp hzt), hp⟩
      obtain ⟨p, x, y, q, heq, hlt⟩ := exists_adjacent_inversion_mixed (b :: t) hbt
      exact ⟨a :: p, x, y, q, by simp [heq], hlt⟩

private lemma gammaTensorAlgHom_mem_twoSidedIdeal_of_mem_mixedLiftSet
    {k X Y : Type*} [CommRing k] [LinearOrder X]
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    {f : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)}
    (hf : f ∈ TwoSidedIdeal.span (mixedLiftSet m hltY S)) :
    gammaTensorAlgHom f ∈ TwoSidedIdeal.span S := by
  refine TwoSidedIdeal.span_induction
    (mem := fun g hg ↦ ?_)
    (zero := by rw [map_zero]; exact TwoSidedIdeal.zero_mem _)
    (add := fun _ _ _ _ hx hy ↦ by rw [map_add]; exact TwoSidedIdeal.add_mem _ hx hy)
    (neg := fun _ _ hx ↦ by rw [map_neg]; exact TwoSidedIdeal.neg_mem _ hx)
    (left_absorb := fun c _ _ hx ↦ by
      rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ hx)
    (right_absorb := fun d _ _ hx ↦ by
      rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hx) hf
  rcases hg with ⟨s, hs, u, _, rfl⟩ | hcomm
  · rw [gammaTensorAlgHom_deltaTensorLinMap]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span hs)
  · rw [gammaTensorAlgHom_eq_zero_of_mem_commutatorSetXTensor hcomm]
    exact TwoSidedIdeal.zero_mem _

/-- **Theorem 4.6 (`main.tex`, lines 1128–1134)**: if `S` is a minimal Gröbner–Shirshov basis in
`k[X] ⊗ k⟨Y⟩` under `mixedOrder m ltY`, then
`S' = {δ(u s) | s ∈ S, u ∈ U(s̄^X)} ∪ {x_i x_j - x_j x_i | x_i > x_j}` is a Gröbner–Shirshov
basis in `k⟨X⟩ ⊗ k⟨Y⟩` under `mixedEpsOrder m ltY`. -/
theorem isTensorGroebnerShirshovBasis_mixedLiftSet
    {k X Y : Type*} [CommRing k] [Nontrivial k] [LinearOrder X]
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (m : MonomialOrder X) (hltY : IsMonomialOrder ltY)
    {S : Set (MonoidAlgebra k (Multiplicative (X →₀ ℕ) × FreeMonoid Y))}
    (hS : IsMinimalMixedGroebnerShirshovBasis m hltY S) :
    IsTensorGroebnerShirshovBasis (isMonomialOrder_mixedEpsOrder m hltY)
      (mixedLiftSet m hltY S) := by
  classical
  set hlt := isMonomialOrder_mixedOrder m hltY
  set hlt' := isMonomialOrder_mixedEpsOrder m hltY
  have hmul_monic_lw : ∀ s ∈ S, ∀ u : X →₀ ℕ,
      IsMonic hlt'
        (deltaTensorLinMap (single (Multiplicative.ofAdd u, (1 : FreeMonoid Y)) (1 : k) * s)) ∧
      monoidLeadingWord hlt'
        (deltaTensorLinMap (single (Multiplicative.ofAdd u, (1 : FreeMonoid Y)) (1 : k) * s)) =
        (deltaWord (u + Multiplicative.toAdd (monoidLeadingWord hlt s).1),
          (monoidLeadingWord hlt s).2) := by
    intro s hs u
    have h1 := leadingWord_mul_left_mul_right hlt (hS.1.1 s hs)
      (Multiplicative.ofAdd u, (1 : FreeMonoid Y)) (1, 1)
    rw [single_one_one_mixed, mul_one] at h1
    refine ⟨isMonic_deltaTensorLinMap m hltY h1.1, ?_⟩
    rw [leadingWord_deltaTensorLinMap m hltY ((isMonic_iff hlt _).mp h1.1).1, h1.2]
    refine Prod.ext ?_ (by simp)
    congr 1
    simp
  have hmonic : ∀ g ∈ mixedLiftSet m hltY S, IsMonic hlt' g := by
    intro g hg
    rcases hg with ⟨s, hs, u, _, rfl⟩ | ⟨x, y, hyx, rfl⟩
    · exact (hmul_monic_lw s hs u).1
    · exact (isMonic_and_leadingWord_commutatorXTensor (k := k) m hltY hyx).1
  refine ((tensor_composition_diamond_tfae hlt' hmonic).out 2 1).mp ?_
  intro f hf hf0
  set w := monoidLeadingWord hlt' f
  by_cases hsort : w.1.toList.Pairwise (· ≤ ·)
  · have hw1 : w.1 = deltaWord (gammaWord w.1) := eq_deltaWord_of_pairwise_le hsort
    set w' : Multiplicative (X →₀ ℕ) × FreeMonoid Y := (Multiplicative.ofAdd (gammaWord w.1), w.2)
    have hsupp_lt : ∀ z ∈ f.coeff.support, z ≠ w →
        mixedOrder m ltY (Multiplicative.ofAdd (gammaWord z.1), z.2) w' := by
      intro z hz hzw
      have hlt_zw : mixedEpsOrder m ltY z w :=
        (le_monoidLeadingWord_of_mem_support hlt' hz).resolve_right hzw
      rcases hlt_zw with h1 | ⟨⟨hge, _⟩, hlex⟩
      · exact h1
      · have hle := deltaWord_le_of_gammaWord_eq m hge
        rw [← hw1] at hle
        have hlt_eps : epsOrder m z.1 w.1 := (epsOrder_iff m z.1 w.1).mpr (Or.inr ⟨hge, hlex⟩)
        rcases hle with heq1 | hlt1
        · exact absurd heq1 (fun h ↦ (isMonomialOrder_epsOrder m).irrefl _ (h ▸ hlt_eps))
        · exact absurd hlt_eps ((isMonomialOrder_epsOrder m).asymm hlt1)
    have hgamma_eq : gammaTensorAlgHom f =
        ∑ z ∈ f.coeff.support,
          single (Multiplicative.ofAdd (gammaWord z.1), z.2) (f.coeff z) := by
      conv_lhs => rw [← sum_single_coeff f]
      rw [map_sum]
      exact Finset.sum_congr rfl fun z _ ↦ gammaTensorAlgHom_single z.1 z.2 (f.coeff z)
    have hcoeff_w' : (gammaTensorAlgHom f).coeff w' = f.coeff w := by
      rw [hgamma_eq, coeff_finset_sum_mixed, Finset.sum_eq_single w]
      · simp [w']
      · intro z hz hzw
        rw [coeff_single, Finsupp.single_eq_of_ne]
        intro heq
        exact hlt.irrefl w' (heq ▸ hsupp_lt z hz hzw)
      · intro hnot
        exact absurd (monoidLeadingWord_mem_support hlt' hf0) hnot
    have hfw_ne : f.coeff w ≠ 0 := by
      rw [← monoidLeadingCoeff_def hlt' f]
      exact monoidLeadingCoeff_ne_zero hlt' hf0
    have hgf_ne : gammaTensorAlgHom f ≠ 0 := by
      intro h0
      exact hfw_ne (by rw [← hcoeff_w', h0, coeff_zero, Finsupp.zero_apply])
    have hgf_lw : monoidLeadingWord hlt (gammaTensorAlgHom f) = w' := by
      refine monoidLeadingWord_eq_of_mem_support_of_forall_le hlt
        (Finsupp.mem_support_iff.mpr (by rw [hcoeff_w']; exact hfw_ne)) fun p hp ↦ ?_
      rw [Finsupp.mem_support_iff, hgamma_eq, coeff_finset_sum_mixed] at hp
      obtain ⟨z, hz, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      have hpz : p = (Multiplicative.ofAdd (gammaWord z.1), z.2) := by
        by_contra hne
        exact hterm (by rw [coeff_single, Finsupp.single_eq_of_ne hne])
      rw [hpz]
      by_cases hzw : z = w
      · subst hzw; exact Or.inr rfl
      · exact Or.inl (hsupp_lt z hz hzw)
    have hgf_mem : gammaTensorAlgHom f ∈ TwoSidedIdeal.span S :=
      gammaTensorAlgHom_mem_twoSidedIdeal_of_mem_mixedLiftSet m hltY hf
    obtain ⟨s, hs, a, b, hlw_eq⟩ := hS.1.2 (gammaTensorAlgHom f) hgf_mem hgf_ne
    rw [hgf_lw] at hlw_eq
    set d := Multiplicative.toAdd (monoidLeadingWord hlt s).1
    set v := Multiplicative.toAdd a.1 + Multiplicative.toAdd b.1
    have hgw1 : gammaWord w.1 = v + d := by
      have h1 := congrArg
        (fun p : Multiplicative (X →₀ ℕ) × FreeMonoid Y ↦ Multiplicative.toAdd p.1) hlw_eq
      simp only [w', Prod.fst_mul, toAdd_mul, toAdd_ofAdd] at h1
      rw [h1]; simp only [v, d]; abel
    have hw2 : w.2 = a.2 * (monoidLeadingWord hlt s).2 * b.2 := congrArg Prod.snd hlw_eq
    set u := midPart d v
    have hu_mem : u ∈ middleMonomials d := midPart_mem_middleMonomials d v
    set g := deltaTensorLinMap (single (Multiplicative.ofAdd u, (1 : FreeMonoid Y)) (1 : k) * s)
    refine ⟨g, Or.inl ⟨s, hs, u, hu_mem, rfl⟩,
      (deltaWord (leftPart d v), a.2), (deltaWord (rightPart d v), b.2), ?_⟩
    rw [(hmul_monic_lw s hs u).2]
    refine Prod.ext ?_ hw2
    change w.1 = deltaWord (leftPart d v) * deltaWord (u + d) * deltaWord (rightPart d v)
    rw [deltaWord_leftPart_mul_midPart_mul_rightPart d v, ← hgw1, ← hw1]
  · obtain ⟨p, x, y, q, heq, hyx⟩ := exists_adjacent_inversion_mixed w.1.toList hsort
    set hxy : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) :=
      single (FreeMonoid.of x * FreeMonoid.of y, (1 : FreeMonoid Y)) (1 : k) -
        single (FreeMonoid.of y * FreeMonoid.of x, (1 : FreeMonoid Y)) (1 : k)
    refine ⟨hxy, Or.inr ⟨x, y, hyx, rfl⟩,
      (FreeMonoid.ofList p, (1 : FreeMonoid Y)), (FreeMonoid.ofList q, w.2), ?_⟩
    rw [(isMonic_and_leadingWord_commutatorXTensor (k := k) m hltY hyx).2]
    refine Prod.ext (freeMonoid_ext_mixed ?_) (by simp)
    simp [FreeMonoid.toList_mul, heq, List.append_assoc]

end Theorem46

end Papers.arxiv_0804_2115

end
