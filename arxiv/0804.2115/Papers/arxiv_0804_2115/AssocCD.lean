module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Bokut, Yuqun Chen, Yongshan Chen,
   "Composition-Diamond Lemma for Tensor Product of Free Algebras", arXiv:0804.2115v1,
   https://arxiv.org/abs/0804.2115, DOI: https://doi.org/10.1016/j.jalgebra.2010.02.021.
   Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0804_2115.TensorCD

import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Canonical Embeddings and Associative Composition–Diamond Lemma

This module defines the canonical algebra embeddings `embedLeftAlgHom` and `embedRightAlgHom`
into the tensor product `k[X* × Y*]` and formalizes Lemma 2.1 and Remark 2 of Bokut, Chen, and
Chen (`arXiv:0804.2115v1`) as the empty-alphabet specialization (`Y = Empty`) of
`tensor_composition_diamond_tfae`. All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_0804_2115.embedLeftAlgHom`, `Papers.arxiv_0804_2115.embedRightAlgHom`:
  canonical embeddings of `k[X*]` and `k[Y*]` into `k[X* × Y*]`, together with coefficient,
  support, leading-word, and monicity APIs.
- `Papers.arxiv_0804_2115.assoc_composition_diamond_tfae`,
  `Papers.arxiv_0804_2115.basisQuotientOfAssocGSB`: Lemma 2.1 and Remark 2, derived as the
  empty-alphabet specialization (`Y = Empty`) of `tensor_composition_diamond_tfae`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0804.2115v1`):
Section 2 (lines 256–268) and Section 3 (lines 850–852) for Lemma 2.1 and Remark 2.
-/

public section

noncomputable section

namespace Papers.arxiv_0804_2115

open MonoidAlgebra
open scoped TensorProduct

private lemma single_one_one {k X Y : Type*} [CommRing k] :
    single ((1 : FreeMonoid X), (1 : FreeMonoid Y)) (1 : k) = 1 :=
  (one_def (R := k) (M := FreeMonoid X × FreeMonoid Y)).symm

private def algEquivQuotientOfEq {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {S₁ S₂ : Set A} (h : S₁ = S₂) :
    (TwoSidedIdeal.span S₁).ringCon.Quotient ≃ₐ[k]
      (TwoSidedIdeal.span S₂).ringCon.Quotient := by
  subst h; exact AlgEquiv.refl

private lemma algEquivQuotientOfEq_mk {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {S₁ S₂ : Set A} (h : S₁ = S₂) (a : A) :
    algEquivQuotientOfEq (k := k) h ((TwoSidedIdeal.span S₁).ringCon.mkₐ k a) =
      (TwoSidedIdeal.span S₂).ringCon.mkₐ k a := by
  subst h; rfl

section CanonicalEmbeddings

variable {k X Y : Type*} [CommRing k]

/-- Canonical `k`-algebra embedding `k[X*] →ₐ[k] k[X* × Y*]` sending `single u c` to
`single (u, 1) c`. -/
def embedLeftAlgHom :
    MonoidAlgebra k (FreeMonoid X) →ₐ[k] MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) :=
  (monoidAlgebraTensorAlgEquiv (k := k) (M₁ := FreeMonoid X) (M₂ := FreeMonoid Y)).toAlgHom.comp
    Algebra.TensorProduct.includeLeft

/-- Canonical `k`-algebra embedding `k[Y*] →ₐ[k] k[X* × Y*]` sending `single v c` to
`single (1, v) c`. -/
def embedRightAlgHom :
    MonoidAlgebra k (FreeMonoid Y) →ₐ[k] MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) :=
  (monoidAlgebraTensorAlgEquiv (k := k) (M₁ := FreeMonoid X) (M₂ := FreeMonoid Y)).toAlgHom.comp
    Algebra.TensorProduct.includeRight

/-- Evaluating `embedLeftAlgHom` on a single monomial `single u c`. -/
@[simp]
lemma embedLeftAlgHom_single (u : FreeMonoid X) (c : k) :
    embedLeftAlgHom (Y := Y) (single u c) = single (u, (1 : FreeMonoid Y)) c := by
  change monoidAlgebraTensorAlgEquiv (single u c ⊗ₜ[k] (1 : MonoidAlgebra k (FreeMonoid Y))) = _
  rw [one_def, monoidAlgebraTensorAlgEquiv_single_tmul_single, mul_one]

/-- Evaluating `embedRightAlgHom` on a single monomial `single v c`. -/
@[simp]
lemma embedRightAlgHom_single (v : FreeMonoid Y) (c : k) :
    embedRightAlgHom (X := X) (single v c) = single ((1 : FreeMonoid X), v) c := by
  change monoidAlgebraTensorAlgEquiv ((1 : MonoidAlgebra k (FreeMonoid X)) ⊗ₜ[k] single v c) = _
  rw [one_def, monoidAlgebraTensorAlgEquiv_single_tmul_single, one_mul]

/-- The images of `embedLeftAlgHom` and `embedRightAlgHom` commute elementwise. -/
lemma embedLeftAlgHom_mul_embedRightAlgHom (f : MonoidAlgebra k (FreeMonoid X))
    (g : MonoidAlgebra k (FreeMonoid Y)) :
    embedLeftAlgHom f * embedRightAlgHom g = embedRightAlgHom g * embedLeftAlgHom f := by
  change monoidAlgebraTensorAlgEquiv (f ⊗ₜ[k] 1) * monoidAlgebraTensorAlgEquiv (1 ⊗ₜ[k] g) =
    monoidAlgebraTensorAlgEquiv (1 ⊗ₜ[k] g) * monoidAlgebraTensorAlgEquiv (f ⊗ₜ[k] 1)
  rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]

/-- `embedLeftAlgHom f` commutes with every right-factor monomial `single (1, v) c`. -/
lemma embedLeftAlgHom_mul_single_one (f : MonoidAlgebra k (FreeMonoid X))
    (v : FreeMonoid Y) (c : k) :
    embedLeftAlgHom f * single ((1 : FreeMonoid X), v) c =
      single ((1 : FreeMonoid X), v) c * embedLeftAlgHom f := by
  rw [← embedRightAlgHom_single (X := X) v c]
  exact embedLeftAlgHom_mul_embedRightAlgHom f (single v c)

/-- `embedRightAlgHom g` commutes with every left-factor monomial `single (u, 1) c`. -/
lemma embedRightAlgHom_mul_single_one (g : MonoidAlgebra k (FreeMonoid Y))
    (u : FreeMonoid X) (c : k) :
    embedRightAlgHom g * single (u, (1 : FreeMonoid Y)) c =
      single (u, (1 : FreeMonoid Y)) c * embedRightAlgHom g := by
  rw [← embedLeftAlgHom_single (Y := Y) u c]
  exact (embedLeftAlgHom_mul_embedRightAlgHom (single u c) g).symm

/-- Splitting a tensor monomial left-multiplying `embedLeftAlgHom f` into left and right factors. -/
lemma single_mul_embedLeft_comm (f : MonoidAlgebra k (FreeMonoid X))
    (a : FreeMonoid X) (c : FreeMonoid Y) :
    single (a, c) (1 : k) * embedLeftAlgHom f =
      single (a, (1 : FreeMonoid Y)) (1 : k) * embedLeftAlgHom f *
        single ((1 : FreeMonoid X), c) (1 : k) := by
  calc single (a, c) (1 : k) * embedLeftAlgHom f
      = single (a, 1) (1 : k) * (single (1, c) (1 : k) * embedLeftAlgHom f) := by
        simp only [← mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
    _ = single (a, 1) (1 : k) * embedLeftAlgHom f * single (1, c) (1 : k) := by
        rw [← embedLeftAlgHom_mul_single_one, mul_assoc]

/-- Splitting a tensor monomial left-multiplying `embedRightAlgHom g` into right and left factors.
-/
lemma single_mul_embedRight_comm (g : MonoidAlgebra k (FreeMonoid Y))
    (a : FreeMonoid X) (c : FreeMonoid Y) :
    single (a, c) (1 : k) * embedRightAlgHom g =
      single ((1 : FreeMonoid X), c) (1 : k) * embedRightAlgHom g *
        single (a, (1 : FreeMonoid Y)) (1 : k) := by
  calc single (a, c) (1 : k) * embedRightAlgHom g
      = single (1, c) (1 : k) * (single (a, 1) (1 : k) * embedRightAlgHom g) := by
        simp only [← mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
    _ = single (1, c) (1 : k) * embedRightAlgHom g * single (a, 1) (1 : k) := by
        rw [← embedRightAlgHom_mul_single_one, mul_assoc]

/-- Coefficient of `embedLeftAlgHom f` at `(u, 1)` equals `f.coeff u`. -/
@[simp]
lemma coeff_embedLeftAlgHom_one (f : MonoidAlgebra k (FreeMonoid X)) (u : FreeMonoid X) :
    (embedLeftAlgHom (Y := Y) f).coeff (u, (1 : FreeMonoid Y)) = f.coeff u := by
  classical
  induction f using MonoidAlgebra.induction_on with
  | of w =>
    rw [MonoidAlgebra.of_apply, embedLeftAlgHom_single, coeff_single, coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : w = u <;> simp [h]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | smul c p ihp => simp [map_smul, ihp]

private lemma coeff_embedLeftAlgHom_of_ne_one (f : MonoidAlgebra k (FreeMonoid X))
    {u : FreeMonoid X} {v : FreeMonoid Y} (hv : v ≠ 1) :
    (embedLeftAlgHom f).coeff (u, v) = 0 := by
  induction f using MonoidAlgebra.induction_on with
  | of w =>
    rw [MonoidAlgebra.of_apply, embedLeftAlgHom_single, coeff_single,
      Finsupp.single_eq_of_ne (fun h ↦ hv (congrArg Prod.snd h))]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | smul c p ihp => simp [map_smul, ihp]

/-- Coefficient of `embedRightAlgHom g` at `(1, v)` equals `g.coeff v`. -/
@[simp]
lemma coeff_embedRightAlgHom_one (g : MonoidAlgebra k (FreeMonoid Y)) (v : FreeMonoid Y) :
    (embedRightAlgHom (X := X) g).coeff ((1 : FreeMonoid X), v) = g.coeff v := by
  classical
  induction g using MonoidAlgebra.induction_on with
  | of w =>
    rw [MonoidAlgebra.of_apply, embedRightAlgHom_single, coeff_single, coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : w = v <;> simp [h]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | smul c p ihp => simp [map_smul, ihp]

private lemma coeff_embedRightAlgHom_of_ne_one (g : MonoidAlgebra k (FreeMonoid Y))
    {u : FreeMonoid X} {v : FreeMonoid Y} (hu : u ≠ 1) :
    (embedRightAlgHom g).coeff (u, v) = 0 := by
  induction g using MonoidAlgebra.induction_on with
  | of w =>
    rw [MonoidAlgebra.of_apply, embedRightAlgHom_single, coeff_single,
      Finsupp.single_eq_of_ne (fun h ↦ hu (congrArg Prod.fst h))]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | smul c p ihp => simp [map_smul, ihp]

/-- `embedLeftAlgHom` is injective. -/
lemma embedLeftAlgHom_injective :
    Function.Injective (embedLeftAlgHom (k := k) (X := X) (Y := Y)) := by
  intro f g hfg
  apply coeff_inj.mp; ext u
  simpa using congrArg (fun p : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) ↦ p.coeff (u, 1)) hfg

/-- `embedRightAlgHom` is injective. -/
lemma embedRightAlgHom_injective :
    Function.Injective (embedRightAlgHom (k := k) (X := X) (Y := Y)) := by
  intro f g hfg
  apply coeff_inj.mp; ext v
  simpa using congrArg (fun p : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) ↦ p.coeff (1, v)) hfg

/-- Support characterization for `embedLeftAlgHom f`. -/
lemma mem_support_embedLeftAlgHom_iff {f : MonoidAlgebra k (FreeMonoid X)}
    {uv : FreeMonoid X × FreeMonoid Y} :
    uv ∈ (embedLeftAlgHom f).coeff.support ↔ uv.2 = 1 ∧ uv.1 ∈ f.coeff.support := by
  obtain ⟨u, v⟩ := uv
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  by_cases hv : v = 1
  · subst hv; simp
  · simp [hv, coeff_embedLeftAlgHom_of_ne_one f hv]

/-- Support characterization for `embedRightAlgHom g`. -/
lemma mem_support_embedRightAlgHom_iff {g : MonoidAlgebra k (FreeMonoid Y)}
    {uv : FreeMonoid X × FreeMonoid Y} :
    uv ∈ (embedRightAlgHom g).coeff.support ↔ uv.1 = 1 ∧ uv.2 ∈ g.coeff.support := by
  obtain ⟨u, v⟩ := uv
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  by_cases hu : u = 1
  · subst hu; simp
  · simp [hu, coeff_embedRightAlgHom_of_ne_one g hu]

/-- Leading word of `embedLeftAlgHom f` under `prodMonomialOrder ltX ltY`. -/
lemma monoidLeadingWord_embedLeftAlgHom {ltX : FreeMonoid X → FreeMonoid X → Prop}
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (hltX : IsMonomialOrder ltX) (hltY : IsMonomialOrder ltY)
    {f : MonoidAlgebra k (FreeMonoid X)} (hf : f ≠ 0) :
    monoidLeadingWord (isMonomialOrder_prod hltX hltY) (embedLeftAlgHom f) =
      (monoidLeadingWord hltX f, (1 : FreeMonoid Y)) := by
  refine monoidLeadingWord_eq_of_mem_support_of_forall_le (isMonomialOrder_prod hltX hltY)
    (mem_support_embedLeftAlgHom_iff.mpr ⟨rfl, monoidLeadingWord_mem_support hltX hf⟩) ?_
  intro uv huv
  rcases mem_support_embedLeftAlgHom_iff.mp huv with ⟨h2, h1⟩
  rcases le_monoidLeadingWord_of_mem_support hltX h1 with hlt | heq
  · exact Or.inl ((prodMonomialOrder_iff ltX ltY _ _).mpr (Or.inl hlt))
  · exact Or.inr (Prod.ext heq h2)

/-- Leading word of `embedRightAlgHom g` under `prodMonomialOrder ltX ltY`. -/
lemma monoidLeadingWord_embedRightAlgHom {ltX : FreeMonoid X → FreeMonoid X → Prop}
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (hltX : IsMonomialOrder ltX) (hltY : IsMonomialOrder ltY)
    {g : MonoidAlgebra k (FreeMonoid Y)} (hg : g ≠ 0) :
    monoidLeadingWord (isMonomialOrder_prod hltX hltY) (embedRightAlgHom g) =
      ((1 : FreeMonoid X), monoidLeadingWord hltY g) := by
  refine monoidLeadingWord_eq_of_mem_support_of_forall_le (isMonomialOrder_prod hltX hltY)
    (mem_support_embedRightAlgHom_iff.mpr ⟨rfl, monoidLeadingWord_mem_support hltY hg⟩) ?_
  intro uv huv
  rcases mem_support_embedRightAlgHom_iff.mp huv with ⟨h1, h2⟩
  rcases le_monoidLeadingWord_of_mem_support hltY h2 with hlt | heq
  · exact Or.inl ((prodMonomialOrder_iff ltX ltY _ _).mpr (Or.inr ⟨h1, hlt⟩))
  · exact Or.inr (Prod.ext h1 heq)

/-- `embedLeftAlgHom` preserves monicity under `prodMonomialOrder ltX ltY`. -/
lemma isMonic_embedLeftAlgHom_iff {ltX : FreeMonoid X → FreeMonoid X → Prop}
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (hltX : IsMonomialOrder ltX) (hltY : IsMonomialOrder ltY)
    {f : MonoidAlgebra k (FreeMonoid X)} :
    IsMonic (isMonomialOrder_prod hltX hltY) (embedLeftAlgHom f) ↔ IsMonic hltX f := by
  simp only [isMonic_iff, monoidLeadingCoeff_def]
  constructor
  · rintro ⟨hf0, hlc⟩
    have hf : f ≠ 0 := fun h ↦ hf0 (by rw [h, map_zero])
    exact ⟨hf, by rwa [monoidLeadingWord_embedLeftAlgHom hltX hltY hf,
      coeff_embedLeftAlgHom_one] at hlc⟩
  · rintro ⟨hf, hlc⟩
    refine ⟨fun h0 ↦ hf (embedLeftAlgHom_injective (Y := Y) (h0.trans (map_zero _).symm)), ?_⟩
    rwa [monoidLeadingWord_embedLeftAlgHom hltX hltY hf, coeff_embedLeftAlgHom_one]

/-- `embedRightAlgHom` preserves monicity under `prodMonomialOrder ltX ltY`. -/
lemma isMonic_embedRightAlgHom_iff {ltX : FreeMonoid X → FreeMonoid X → Prop}
    {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (hltX : IsMonomialOrder ltX) (hltY : IsMonomialOrder ltY)
    {g : MonoidAlgebra k (FreeMonoid Y)} :
    IsMonic (isMonomialOrder_prod hltX hltY) (embedRightAlgHom g) ↔ IsMonic hltY g := by
  simp only [isMonic_iff, monoidLeadingCoeff_def]
  constructor
  · rintro ⟨hg0, hlc⟩
    have hg : g ≠ 0 := fun h ↦ hg0 (by rw [h, map_zero])
    exact ⟨hg, by rwa [monoidLeadingWord_embedRightAlgHom hltX hltY hg,
      coeff_embedRightAlgHom_one] at hlc⟩
  · rintro ⟨hg, hlc⟩
    refine ⟨fun h0 ↦ hg (embedRightAlgHom_injective (X := X) (h0.trans (map_zero _).symm)), ?_⟩
    rwa [monoidLeadingWord_embedRightAlgHom hltX hltY hg, coeff_embedRightAlgHom_one]

end CanonicalEmbeddings

section Lemma21AndRemark2

variable {k X : Type*} [CommRing k]

private lemma freeMonoid_empty_eq_one (v : FreeMonoid Empty) : v = 1 := by
  rw [← FreeMonoid.ofList_toList v]
  cases h : v.toList with
  | nil => rfl
  | cons a _ => exact Empty.elim a

private lemma emptyMonomialOrder : IsMonomialOrder (fun _ _ : FreeMonoid Empty ↦ False) where
  irrefl _ h := h
  trans h _ := h
  trichotomous a b := Or.inr (Or.inl ((freeMonoid_empty_eq_one a).trans
    (freeMonoid_empty_eq_one b).symm))
  wf := WellFounded.intro fun a ↦ Acc.intro a fun _ h ↦ h.elim
  mul_lt_mul_both h _ _ := h

private def prodEmptyAlgEquiv :
    MonoidAlgebra k (FreeMonoid X) ≃ₐ[k]
      MonoidAlgebra k (FreeMonoid X × FreeMonoid Empty) :=
  AlgEquiv.ofAlgHom
    (embedLeftAlgHom (k := k) (X := X) (Y := Empty))
    (MonoidAlgebra.lift k (MonoidAlgebra k (FreeMonoid X)) (FreeMonoid X × FreeMonoid Empty)
      ((MonoidAlgebra.of k (FreeMonoid X)).comp (MonoidHom.fst (FreeMonoid X) (FreeMonoid Empty))))
    (AlgHom.ext fun f ↦ by
      induction f using MonoidAlgebra.induction_on with
      | of uv =>
        obtain ⟨u, v⟩ := uv
        obtain rfl := freeMonoid_empty_eq_one v
        simp [MonoidAlgebra.of_apply]
      | add p q ihp ihq => simp only [map_add, ihp, ihq]
      | smul c p ihp => simp only [map_smul, ihp])
    (AlgHom.ext fun f ↦ by
      induction f using MonoidAlgebra.induction_on with
      | of u => simp [MonoidAlgebra.of_apply]
      | add p q ihp ihq => simp only [map_add, ihp, ihq]
      | smul c p ihp => simp only [map_smul, ihp])

private lemma prodEmptyAlgEquiv_apply (f : MonoidAlgebra k (FreeMonoid X)) :
    prodEmptyAlgEquiv f = embedLeftAlgHom (Y := Empty) f := rfl

private lemma prodEmptyAlgEquiv_symm_single (uv : FreeMonoid X × FreeMonoid Empty) (c : k) :
    (prodEmptyAlgEquiv (k := k) (X := X)).symm (single uv c) = single uv.1 c := by
  obtain ⟨u, v⟩ := uv
  obtain rfl := freeMonoid_empty_eq_one v
  rw [← embedLeftAlgHom_single (Y := Empty) u c, ← prodEmptyAlgEquiv_apply,
    AlgEquiv.symm_apply_apply]

private lemma trivialModLT_embedLeft_empty_iff {lt : FreeMonoid X → FreeMonoid X → Prop}
    (hlt : IsMonomialOrder lt) {S : Set (MonoidAlgebra k (FreeMonoid X))}
    (hS : ∀ s ∈ S, IsMonic hlt s) (w : FreeMonoid X) (p : MonoidAlgebra k (FreeMonoid X)) :
    TrivialModLT (isMonomialOrder_prod hlt emptyMonomialOrder)
      (embedLeftAlgHom (Y := Empty) '' S) (w, 1) (embedLeftAlgHom (Y := Empty) p) ↔
      TrivialModLT hlt S w p := by
  set hltP := isMonomialOrder_prod hlt emptyMonomialOrder
  set e := prodEmptyAlgEquiv (k := k) (X := X)
  constructor
  · intro hp
    rw [trivialModLT_iff, trivialModLTSubmodule_def] at hp
    have hmap : TrivialModLT hlt S w (e.symm (e p)) := by
      refine Submodule.span_induction (p := fun q _ ↦ TrivialModLT hlt S w (e.symm q))
        (mem := fun q hq ↦ ?_)
        (zero := by rw [map_zero]; exact trivialModLT_zero _ _ _)
        (add := fun x y _ _ hx hy ↦ by rw [map_add]; exact hx.add hy)
        (smul := fun c x _ hx ↦ by rw [map_smul]; exact hx.smul c) hp
      rcases hq with ⟨_, ⟨s, hs, rfl⟩, a, b, hltw, rfl⟩
      rw [map_mul, map_mul, prodEmptyAlgEquiv_symm_single, prodEmptyAlgEquiv_symm_single]
      change TrivialModLT hlt S w (single a.1 (1 : k) * e.symm (e s) * single b.1 (1 : k))
      rw [AlgEquiv.symm_apply_apply]
      refine trivialModLT_of_gen hlt hs a.1 b.1 ?_
      have hs0 := ((isMonic_iff hlt s).mp (hS s hs)).1
      rw [monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder hs0,
        prodMonomialOrder_iff] at hltw
      exact hltw.elim id (fun h2 ↦ h2.2.elim)
    simpa [e] using hmap
  · intro hp
    rw [trivialModLT_iff, trivialModLTSubmodule_def] at hp
    refine Submodule.span_induction (p := fun q _ ↦
        TrivialModLT hltP (embedLeftAlgHom (Y := Empty) '' S) (w, 1)
          (embedLeftAlgHom (Y := Empty) q))
      (mem := fun q hq ↦ ?_)
      (zero := by rw [map_zero]; exact trivialModLT_zero _ _ _)
      (add := fun x y _ _ hx hy ↦ by rw [map_add]; exact hx.add hy)
      (smul := fun c x _ hx ↦ by rw [map_smul]; exact hx.smul c) hp
    rcases hq with ⟨s, hs, a, b, hltw, rfl⟩
    rw [map_mul, map_mul, embedLeftAlgHom_single, embedLeftAlgHom_single]
    refine trivialModLT_of_gen hltP (S := embedLeftAlgHom (Y := Empty) '' S) ⟨s, hs, rfl⟩
      (a, 1) (b, 1) ?_
    have hs0 := ((isMonic_iff hlt s).mp (hS s hs)).1
    rw [monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder hs0, prodMonomialOrder_iff]
    exact Or.inl hltw

private lemma isTensorGSB_empty_iff {lt : FreeMonoid X → FreeMonoid X → Prop}
    (hlt : IsMonomialOrder lt) {S : Set (MonoidAlgebra k (FreeMonoid X))}
    (hS : ∀ s ∈ S, IsMonic hlt s) :
    IsTensorGroebnerShirshovBasis (isMonomialOrder_prod hlt emptyMonomialOrder)
      (embedLeftAlgHom (Y := Empty) '' S) ↔
      IsAssocGroebnerShirshovBasis hlt S := by
  set hltP := isMonomialOrder_prod hlt emptyMonomialOrder
  set S' := embedLeftAlgHom (k := k) (X := X) (Y := Empty) '' S
  have hS' : ∀ s ∈ S', IsMonic hltP s := by
    rintro _ ⟨s, hs, rfl⟩
    exact (isMonic_embedLeftAlgHom_iff hlt emptyMonomialOrder).mpr (hS s hs)
  rw [isTensorGroebnerShirshovBasis_iff, isAssocGroebnerShirshovBasis_iff]
  constructor
  · rintro ⟨_, hT⟩
    refine ⟨hS, fun f hf g hg w comp hcomp ↦ ?_⟩
    rw [← trivialModLT_embedLeft_empty_iff hlt hS]
    have hlf := monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder
      ((isMonic_iff hlt f).mp (hS f hf)).1
    have hlg := monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder
      ((isMonic_iff hlt g).mp (hS g hg)).1
    cases hcomp with
    | intersection a b w hwf hwg hoverlap =>
      have heq := IsTensorComposition.interX₁ (hlt := hltP) (f := embedLeftAlgHom f)
        (g := embedLeftAlgHom g) b a w 1 (by rw [hlf]; exact hwf) (by rw [hlg]; exact hwg)
        (by rw [hlf, hlg]; exact hoverlap)
      exact hT _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ _ _
        (by simpa [hlf, hlg, single_one_one, map_sub, map_mul, embedLeftAlgHom_single] using heq)
    | inclusion a b hw =>
      have heq := IsTensorComposition.inclXY (hlt := hltP) (f := embedLeftAlgHom f)
        (g := embedLeftAlgHom g) a b 1 1 (by rw [hlf, hlg]; exact hw) (by rw [hlf, hlg]; simp)
      exact hT _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ _ _
        (by simpa [hlf, single_one_one, map_sub, map_mul, embedLeftAlgHom_single] using heq)
  · rintro ⟨_, hA⟩
    refine ⟨hS', ?_⟩
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ w comp hcomp
    have hlf := monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder
      ((isMonic_iff hlt f).mp (hS f hf)).1
    have hlg := monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder
      ((isMonic_iff hlt g).mp (hS g hg)).1
    have hmf := hS' _ ⟨f, hf, rfl⟩
    have hmg := hS' _ ⟨g, hg, rfl⟩
    have hincl : ∀ (a b : FreeMonoid X),
        monoidLeadingWord hlt f = a * monoidLeadingWord hlt g * b →
        TrivialModLT hltP S' (monoidLeadingWord hlt f, 1)
          (embedLeftAlgHom (Y := Empty) f -
            single (a, 1) (1 : k) * embedLeftAlgHom g * single (b, 1) (1 : k)) := fun a b hX ↦ by
      simpa [map_sub, map_mul, embedLeftAlgHom_single] using
        (trivialModLT_embedLeft_empty_iff hlt hS _ _).mpr (hA f hf g hg _ _ (.inclusion a b hX))
    have hinter : ∀ (a b wX : FreeMonoid X),
        wX = monoidLeadingWord hlt f * a → wX = b * monoidLeadingWord hlt g →
        (monoidLeadingWord hlt f).toList.length + (monoidLeadingWord hlt g).toList.length >
          wX.toList.length →
        TrivialModLT hltP S' (wX, 1)
          (embedLeftAlgHom (Y := Empty) f * single (a, 1) (1 : k) -
            single (b, 1) (1 : k) * embedLeftAlgHom g) := fun a b wX hXf hXg hXov ↦ by
      simpa [map_sub, map_mul, embedLeftAlgHom_single] using
        (trivialModLT_embedLeft_empty_iff hlt hS _ _).mpr
          (hA f hf g hg _ _ (.intersection b a wX hXf hXg hXov))
    cases hcomp with
    | inclX₁ a b c hX | inclX₂ a b c hX =>
      obtain rfl := freeMonoid_empty_eq_one c
      simp only [hlf, hlg] at hX ⊢
      simpa [single_one_one] using hincl a b hX
    | inclY₁ a c d _ =>
      obtain rfl := freeMonoid_empty_eq_one c; obtain rfl := freeMonoid_empty_eq_one d
      simpa [hlf, hlg, single_one_one] using
        trivialModLT_disjoint_mul hltP (S := S') ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩ hmf hmg (a, 1)
    | inclY₂ a c d _ =>
      obtain rfl := freeMonoid_empty_eq_one c; obtain rfl := freeMonoid_empty_eq_one d
      have h := (trivialModLT_disjoint_mul hltP (S := S') ⟨g, hg, rfl⟩ ⟨f, hf, rfl⟩
        hmg hmf (a, 1)).neg
      rw [neg_sub] at h
      simpa [hlf, hlg, single_one_one] using h
    | inclXY a b c d hX _ | skewInclXY a b c d hX _ =>
      obtain rfl := freeMonoid_empty_eq_one c; obtain rfl := freeMonoid_empty_eq_one d
      simp only [hlf, hlg] at hX ⊢
      simpa [single_one_one] using hincl a b hX
    | interX₁ a b wX c hXf hXg hXov | interX₂ a b wX c hXf hXg hXov =>
      obtain rfl := freeMonoid_empty_eq_one c
      simp only [hlf, hlg] at hXf hXg hXov ⊢
      simpa [single_one_one] using hinter a b wX hXf hXg hXov
    | interY₁ _ _ _ wY _ _ hYov | interY₂ _ _ _ wY _ _ hYov
    | interXY _ _ _ _ _ wY _ _ _ _ _ hYov | skewInterXY _ _ _ _ _ wY _ _ _ _ _ hYov
    | inclXInterY₁ _ _ _ _ wY _ _ _ hYov | inclXInterY₂ _ _ _ _ wY _ _ _ hYov =>
      obtain rfl := freeMonoid_empty_eq_one wY
      simp [hlf, hlg] at hYov
    | interXInclY₁ a b wX c d hXf hXg hXov _ | interXInclY₂ a b wX c d hXf hXg hXov _ =>
      obtain rfl := freeMonoid_empty_eq_one c; obtain rfl := freeMonoid_empty_eq_one d
      simp only [hlf, hlg] at hXf hXg hXov ⊢
      simpa [single_one_one] using hinter a b wX hXf hXg hXov

/-- **Lemma 2.1 and Remark 2**: Composition–Diamond Lemma for free associative
algebras `k⟨X⟩ ≃ k[X*]` over any monomial order `hlt` on `FreeMonoid X`, derived as the
empty-alphabet specialization (`Y = Empty`) of `tensor_composition_diamond_tfae`. -/
theorem assoc_composition_diamond_tfae
    {lt : FreeMonoid X → FreeMonoid X → Prop} (hlt : IsMonomialOrder lt)
    {S : Set (MonoidAlgebra k (FreeMonoid X))} (hS : ∀ s ∈ S, IsMonic hlt s) :
    List.TFAE [
      IsAssocGroebnerShirshovBasis hlt S,
      ∀ f ∈ TwoSidedIdeal.span S, f ≠ 0 →
        ∃ s ∈ S, ∃ a b : FreeMonoid X,
          monoidLeadingWord hlt f = a * monoidLeadingWord hlt s * b,
      LinearIndependent k (fun u : IrreducibleWords hlt S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) ∧
      Submodule.span k (Set.range (fun u : IrreducibleWords hlt S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)))) = ⊤
    ] := by
  set hltP := isMonomialOrder_prod hlt emptyMonomialOrder
  set e := prodEmptyAlgEquiv (k := k) (X := X)
  set S' : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Empty)) :=
    embedLeftAlgHom (Y := Empty) '' S
  have hS' : ∀ s ∈ S', IsMonic hltP s := by
    rintro _ ⟨s, hs, rfl⟩
    exact (isMonic_embedLeftAlgHom_iff hlt emptyMonomialOrder).mpr (hS s hs)
  have hTFAE := tensor_composition_diamond_tfae hltP hS'
  have h1 : IsTensorGroebnerShirshovBasis hltP S' ↔ IsAssocGroebnerShirshovBasis hlt S :=
    isTensorGSB_empty_iff hlt hS
  have hsymm : e.symm '' S' = S := by
    ext x
    simp only [Set.mem_image, S', ← prodEmptyAlgEquiv_apply]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ by rw [AlgEquiv.symm_apply_apply] at h; rwa [← h],
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, AlgEquiv.symm_apply_apply e x⟩⟩
  set eQuotAlg : (TwoSidedIdeal.span S).ringCon.Quotient ≃ₐ[k]
      (TwoSidedIdeal.span S').ringCon.Quotient :=
    (algEquivQuotientOfEq (k := k) hsymm.symm).trans (algEquivQuotientOfAlgEquiv e S')
  have heQuot_mk : ∀ f : MonoidAlgebra k (FreeMonoid X),
      eQuotAlg ((TwoSidedIdeal.span S).ringCon.mkₐ k f) =
        (TwoSidedIdeal.span S').ringCon.mkₐ k (e f) := fun f ↦ by
    change algEquivQuotientOfAlgEquiv e S'
        (algEquivQuotientOfEq (k := k) hsymm.symm ((TwoSidedIdeal.span S).ringCon.mkₐ k f)) = _
    rw [algEquivQuotientOfEq_mk, algEquivQuotientOfAlgEquiv_mk]
  have hmemI : ∀ f : MonoidAlgebra k (FreeMonoid X),
      e f ∈ TwoSidedIdeal.span S' ↔ f ∈ TwoSidedIdeal.span S := by
    intro f
    rw [← ringCon_mkₐ_eq_zero_iff, ← ringCon_mkₐ_eq_zero_iff, ← heQuot_mk f]
    exact ⟨fun h0 ↦ eQuotAlg.injective (h0.trans (map_zero eQuotAlg).symm),
      fun h0 ↦ by rw [h0, map_zero]⟩
  have h2 :
      (∀ f ∈ TwoSidedIdeal.span S', f ≠ 0 →
        ∃ s ∈ S', ∃ a b : FreeMonoid X × FreeMonoid Empty,
          monoidLeadingWord hltP f = a * monoidLeadingWord hltP s * b) ↔
      (∀ f ∈ TwoSidedIdeal.span S, f ≠ 0 →
        ∃ s ∈ S, ∃ a b : FreeMonoid X,
          monoidLeadingWord hlt f = a * monoidLeadingWord hlt s * b) := by
    constructor
    · intro h f hf hf0
      have hef0 : e f ≠ 0 := fun h0 ↦ hf0 (e.injective (h0.trans (map_zero e).symm))
      obtain ⟨_, ⟨s, hs, rfl⟩, a, b, hlw⟩ := h (e f) ((hmemI f).mpr hf) hef0
      have hs0 := ((isMonic_iff hlt s).mp (hS s hs)).1
      rw [prodEmptyAlgEquiv_apply, monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder hf0,
        monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder hs0] at hlw
      exact ⟨s, hs, a.1, b.1, congrArg Prod.fst hlw⟩
    · intro h g hg hg0
      set f := e.symm g
      have hgf : g = e f := (AlgEquiv.apply_symm_apply e g).symm
      have hf : f ∈ TwoSidedIdeal.span S := (hmemI f).mp (hgf ▸ hg)
      have hf0 : f ≠ 0 := fun h0 ↦ hg0 (by rw [hgf, h0, map_zero])
      obtain ⟨s, hs, a, b, hlw⟩ := h f hf hf0
      have hs0 := ((isMonic_iff hlt s).mp (hS s hs)).1
      refine ⟨embedLeftAlgHom s, ⟨s, hs, rfl⟩, (a, 1), (b, 1), ?_⟩
      rw [hgf, prodEmptyAlgEquiv_apply,
        monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder hf0,
        monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder hs0]
      exact Prod.ext hlw (by simp)
  have h3 :
      (LinearIndependent k (fun u : IrreducibleWords hltP S' ↦
          (TwoSidedIdeal.span S').ringCon.mkₐ k (single u.1 (1 : k))) ∧
        Submodule.span k (Set.range (fun u : IrreducibleWords hltP S' ↦
          (TwoSidedIdeal.span S').ringCon.mkₐ k (single u.1 (1 : k)))) = ⊤) ↔
      (LinearIndependent k (fun u : IrreducibleWords hlt S ↦
          (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) ∧
        Submodule.span k (Set.range (fun u : IrreducibleWords hlt S ↦
          (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)))) = ⊤) := by
    have hirr : ∀ u : FreeMonoid X,
        (u, (1 : FreeMonoid Empty)) ∈ IrreducibleWords hltP S' ↔ u ∈ IrreducibleWords hlt S := by
      intro u
      simp only [mem_irreducibleWords_iff]
      constructor
      · intro hu s hs a b heq
        have hs0 := ((isMonic_iff hlt s).mp (hS s hs)).1
        refine hu (embedLeftAlgHom s) ⟨s, hs, rfl⟩ (a, 1) (b, 1) ?_
        rw [monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder hs0]
        exact Prod.ext heq (by simp)
      · rintro hu _ ⟨s, hs, rfl⟩ a b heq
        have hs0 := ((isMonic_iff hlt s).mp (hS s hs)).1
        rw [monoidLeadingWord_embedLeftAlgHom hlt emptyMonomialOrder hs0] at heq
        exact hu s hs a.1 b.1 (congrArg Prod.fst heq)
    let eIrr : IrreducibleWords hlt S ≃ IrreducibleWords hltP S' :=
      { toFun := fun u ↦ ⟨(u.1, 1), (hirr u.1).mpr u.2⟩
        invFun := fun v ↦ ⟨v.1.1, (hirr v.1.1).mp (by
          have hv : (v.1.1, (1 : FreeMonoid Empty)) = v.1 :=
            Prod.ext rfl (freeMonoid_empty_eq_one v.1.2).symm
          rw [hv]; exact v.2)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun v ↦ Subtype.ext (Prod.ext rfl (freeMonoid_empty_eq_one v.1.2).symm) }
    let eQuot := eQuotAlg.toLinearEquiv
    have hcomp : (fun u : IrreducibleWords hltP S' ↦
          (TwoSidedIdeal.span S').ringCon.mkₐ k (single u.1 (1 : k))) ∘ eIrr =
        eQuot ∘ (fun u : IrreducibleWords hlt S ↦
          (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) := by
      funext u
      change (TwoSidedIdeal.span S').ringCon.mkₐ k (single (u.1, 1) (1 : k)) =
        eQuotAlg ((TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)))
      rw [heQuot_mk, prodEmptyAlgEquiv_apply, embedLeftAlgHom_single]
    have hrange : Set.range (fun u : IrreducibleWords hltP S' ↦
          (TwoSidedIdeal.span S').ringCon.mkₐ k (single u.1 (1 : k))) =
        eQuot.toLinearMap '' Set.range (fun u : IrreducibleWords hlt S ↦
          (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) := by
      rw [← Function.Surjective.range_comp eIrr.surjective, hcomp, Set.range_comp]
      rfl
    have hmapTop : Submodule.map eQuot.toLinearMap ⊤ = ⊤ := by
      rw [Submodule.map_top]; exact LinearEquiv.range eQuot
    constructor
    · rintro ⟨hli, hspan⟩
      have hli1 : LinearIndependent k (eQuot ∘ fun u : IrreducibleWords hlt S ↦
          (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) := by
        rw [← hcomp]; exact hli.comp eIrr eIrr.injective
      refine ⟨hli1.of_comp eQuot.toLinearMap, ?_⟩
      rw [hrange, ← Submodule.map_span] at hspan
      exact Submodule.map_injective_of_injective eQuot.injective (hspan.trans hmapTop.symm)
    · rintro ⟨hli, hspan⟩
      have hli1 : LinearIndependent k (eQuot ∘ fun u : IrreducibleWords hlt S ↦
          (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) :=
        hli.map' eQuot.toLinearMap eQuot.ker
      have hcomp' : (fun u : IrreducibleWords hltP S' ↦
          (TwoSidedIdeal.span S').ringCon.mkₐ k (single u.1 (1 : k))) =
          (eQuot ∘ fun u : IrreducibleWords hlt S ↦
            (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) ∘ eIrr.symm := by
        funext v; simpa using congrFun hcomp (eIrr.symm v)
      refine ⟨hcomp' ▸ hli1.comp eIrr.symm eIrr.symm.injective, ?_⟩
      rw [hrange, ← Submodule.map_span, hspan, hmapTop]
  tfae_have 1 ↔ 2 := by rw [← h1, ← h2]; exact hTFAE.out 1 2
  tfae_have 2 ↔ 3 := by rw [← h2, ← h3]; exact hTFAE.out 2 3
  tfae_finish

/-- Explicit `k`-basis of irreducible words for `MonoidAlgebra k (FreeMonoid X) ⧸ Id(S)` when
`S` is an associative Gröbner–Shirshov basis. -/
def basisQuotientOfAssocGSB
    {lt : FreeMonoid X → FreeMonoid X → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k (FreeMonoid X))} (hGSB : IsAssocGroebnerShirshovBasis hlt S) :
    Module.Basis (IrreducibleWords hlt S) k (TwoSidedIdeal.span S).ringCon.Quotient :=
  have h3 :
      LinearIndependent k (fun u : IrreducibleWords hlt S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) ∧
      Submodule.span k (Set.range (fun u : IrreducibleWords hlt S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)))) = ⊤ :=
    ((assoc_composition_diamond_tfae hlt
      ((isAssocGroebnerShirshovBasis_iff hlt S).mp hGSB).1).out 1 3).mp hGSB
  Module.Basis.mk h3.1 h3.2.ge

/-- Evaluation of `basisQuotientOfAssocGSB` on an irreducible word. -/
@[simp]
lemma basisQuotientOfAssocGSB_apply
    {lt : FreeMonoid X → FreeMonoid X → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k (FreeMonoid X))} (hGSB : IsAssocGroebnerShirshovBasis hlt S)
    (u : IrreducibleWords hlt S) :
    basisQuotientOfAssocGSB hGSB u =
      (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)) := by
  simp [basisQuotientOfAssocGSB]

end Lemma21AndRemark2

end Papers.arxiv_0804_2115

end
