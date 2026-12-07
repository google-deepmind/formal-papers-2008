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

public import Papers.arxiv_0804_2115.AssocCD
public import Papers.arxiv_0804_2115.CommutativeBridge

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Abel

/-!
# Applications of the Tensor Composition–Diamond Lemma

This module formalizes Example 4.1 and Example 4.2 of Bokut, Chen, and Chen (`arXiv:0804.2115v2`).
All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_0804_2115.isTensorGroebnerShirshovBasis_union_of_assocGSB`,
  `Papers.arxiv_0804_2115.isTensorGroebnerShirshovBasis_union_degLex`,
  `Papers.arxiv_0804_2115.quotientTensorQuotientAlgEquiv`,
  `Papers.arxiv_0804_2115.quotientTensorQuotientSumAlgEquiv`: Example 4.1, union of associative
  Gröbner–Shirshov bases and isomorphism `k⟨X | S₁⟩ ⊗ k⟨Y | S₂⟩ ≃ k⟨X ∪ Y | T ∪ S₁ ∪ S₂⟩`.
- `Papers.arxiv_0804_2115.isAssocGroebnerShirshovBasis_commutatorSetX_degLex`,
  `Papers.arxiv_0804_2115.isTensorGroebnerShirshovBasis_commutatorSetX_tensor`,
  `Papers.arxiv_0804_2115.mvPolynomialAlgEquivQuotCommutatorSetX`,
  `Papers.arxiv_0804_2115.mvPolynomialTensorFreeAlgebraAlgEquiv`,
  `Papers.arxiv_0804_2115.mvPolynomialTensorFreeAlgebraSumAlgEquiv`: Example 4.2, the commutator
  Gröbner–Shirshov basis and isomorphism `k[X] ⊗ k⟨Y⟩ ≃ k⟨X ∪ Y | T ∪ S⟩`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0804.2115v2`):
Section 4 (lines 860–876) for Example 4.1; Section 4 (lines 879–886) for Example 4.2.
-/

public section

noncomputable section

namespace Papers.arxiv_0804_2115

open MonoidAlgebra
open scoped TensorProduct

private lemma single_one_one {k X Y : Type*} [CommRing k] :
    single ((1 : FreeMonoid X), (1 : FreeMonoid Y)) (1 : k) = 1 :=
  (one_def (R := k) (M := FreeMonoid X × FreeMonoid Y)).symm

private lemma liftₐ_span_of_eq_zero {k A B : Type*} [CommRing k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] {S : Set A} (f : A →ₐ[k] B) (hf : ∀ s ∈ S, f s = 0) :
    (TwoSidedIdeal.span S).ringCon ≤ RingCon.ker f.toRingHom := by
  intro a b hab
  rw [TwoSidedIdeal.rel_iff] at hab
  rw [RingCon.ker_apply]
  change f a = f b
  rw [← sub_eq_zero, ← map_sub]
  exact TwoSidedIdeal.span_induction (mem := hf) (zero := map_zero f)
    (add := fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (neg := fun _ _ hx ↦ by rw [map_neg, hx, neg_zero])
    (left_absorb := fun _ _ _ hx ↦ by rw [map_mul, hx, mul_zero])
    (right_absorb := fun _ _ _ hx ↦ by rw [map_mul, hx, zero_mul]) hab

private def algEquivQuotientOfEq {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {S₁ S₂ : Set A} (h : S₁ = S₂) :
    (TwoSidedIdeal.span S₁).ringCon.Quotient ≃ₐ[k]
      (TwoSidedIdeal.span S₂).ringCon.Quotient := by
  subst h; exact AlgEquiv.refl

section Example41

variable {k X Y : Type*} [CommRing k]

private lemma trivialModLT_embedLeft_union
    {ltX : FreeMonoid X → FreeMonoid X → Prop} {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (hltX : IsMonomialOrder ltX) (hltY : IsMonomialOrder ltY)
    {S₁ : Set (MonoidAlgebra k (FreeMonoid X))} {S₂ : Set (MonoidAlgebra k (FreeMonoid Y))}
    (hS₁ : ∀ s ∈ S₁, IsMonic hltX s) {w₁ : FreeMonoid X} {p : MonoidAlgebra k (FreeMonoid X)}
    (hp : TrivialModLT hltX S₁ w₁ p) :
    TrivialModLT (isMonomialOrder_prod hltX hltY)
      (embedLeftAlgHom '' S₁ ∪ embedRightAlgHom '' S₂) (w₁, 1) (embedLeftAlgHom p) := by
  set hlt := isMonomialOrder_prod hltX hltY
  set S := embedLeftAlgHom (k := k) (X := X) (Y := Y) '' S₁ ∪ embedRightAlgHom '' S₂
  rw [trivialModLT_iff, trivialModLTSubmodule_def] at hp
  refine Submodule.span_induction
    (p := fun q _ ↦ TrivialModLT hlt S (w₁, 1) (embedLeftAlgHom q))
    (mem := fun q hq ↦ ?_)
    (zero := by rw [map_zero]; exact trivialModLT_zero _ _ _)
    (add := fun x y _ _ hx hy ↦ by rw [map_add]; exact hx.add hy)
    (smul := fun c x _ hx ↦ by rw [map_smul]; exact hx.smul c) hp
  rcases hq with ⟨s, hs, a, b, hltw, rfl⟩
  rw [map_mul, map_mul, embedLeftAlgHom_single, embedLeftAlgHom_single]
  refine trivialModLT_of_gen hlt (Or.inl ⟨s, hs, rfl⟩) (a, 1) (b, 1) ?_
  have hs0 := ((isMonic_iff hltX s).mp (hS₁ s hs)).1
  rw [monoidLeadingWord_embedLeftAlgHom hltX hltY hs0, prodMonomialOrder_iff]
  exact Or.inl hltw

private lemma trivialModLT_embedRight_union
    {ltX : FreeMonoid X → FreeMonoid X → Prop} {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (hltX : IsMonomialOrder ltX) (hltY : IsMonomialOrder ltY)
    {S₁ : Set (MonoidAlgebra k (FreeMonoid X))} {S₂ : Set (MonoidAlgebra k (FreeMonoid Y))}
    (hS₂ : ∀ s ∈ S₂, IsMonic hltY s) {w₂ : FreeMonoid Y} {q : MonoidAlgebra k (FreeMonoid Y)}
    (hq : TrivialModLT hltY S₂ w₂ q) :
    TrivialModLT (isMonomialOrder_prod hltX hltY)
      (embedLeftAlgHom '' S₁ ∪ embedRightAlgHom '' S₂) (1, w₂) (embedRightAlgHom q) := by
  set hlt := isMonomialOrder_prod hltX hltY
  set S := embedLeftAlgHom (k := k) (X := X) (Y := Y) '' S₁ ∪ embedRightAlgHom '' S₂
  rw [trivialModLT_iff, trivialModLTSubmodule_def] at hq
  refine Submodule.span_induction
    (p := fun r _ ↦ TrivialModLT hlt S (1, w₂) (embedRightAlgHom r))
    (mem := fun r hr ↦ ?_)
    (zero := by rw [map_zero]; exact trivialModLT_zero _ _ _)
    (add := fun x y _ _ hx hy ↦ by rw [map_add]; exact hx.add hy)
    (smul := fun c x _ hx ↦ by rw [map_smul]; exact hx.smul c) hq
  rcases hr with ⟨s, hs, c, d, hltw, rfl⟩
  rw [map_mul, map_mul, embedRightAlgHom_single, embedRightAlgHom_single]
  refine trivialModLT_of_gen hlt (Or.inr ⟨s, hs, rfl⟩) (1, c) (1, d) ?_
  have hs0 := ((isMonic_iff hltY s).mp (hS₂ s hs)).1
  rw [monoidLeadingWord_embedRightAlgHom hltX hltY hs0, prodMonomialOrder_iff]
  exact Or.inr ⟨by simp, hltw⟩

private lemma freeMonoid_mul_eq_one_iff {A : Type*} {a b : FreeMonoid A} :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have hl := congrArg FreeMonoid.toList h
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.append_eq_nil_iff] at hl
    exact ⟨by rw [← FreeMonoid.ofList_toList a, hl.1]; rfl,
      by rw [← FreeMonoid.ofList_toList b, hl.2]; rfl⟩
  · rintro ⟨rfl, rfl⟩; exact mul_one 1

private lemma freeMonoid_mul3_eq_one {A : Type*} {a b c : FreeMonoid A} (h : a * b * c = 1) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  rcases freeMonoid_mul_eq_one_iff.mp h with ⟨hab, rfl⟩
  rcases freeMonoid_mul_eq_one_iff.mp hab with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-- Any difference of two-sided multiples of `embedLeftAlgHom f₁` and `embedRightAlgHom g₂` with
equal leading word `w` is trivial modulo `(S, w)`. -/
private lemma trivialModLT_embedLeft_sub_embedRight
    {ltX : FreeMonoid X → FreeMonoid X → Prop} {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (hltX : IsMonomialOrder ltX) (hltY : IsMonomialOrder ltY)
    {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    {f₁ : MonoidAlgebra k (FreeMonoid X)} {g₂ : MonoidAlgebra k (FreeMonoid Y)}
    (hf : embedLeftAlgHom f₁ ∈ S) (hg : embedRightAlgHom g₂ ∈ S)
    (hmf : IsMonic hltX f₁) (hmg : IsMonic hltY g₂)
    {u₁ v₁ u₂ v₂ w : FreeMonoid X × FreeMonoid Y}
    (hw₁ : u₁ * (monoidLeadingWord hltX f₁, 1) * v₁ = w)
    (hw₂ : u₂ * (1, monoidLeadingWord hltY g₂) * v₂ = w) :
    TrivialModLT (isMonomialOrder_prod hltX hltY) S w
      (single u₁ (1 : k) * embedLeftAlgHom f₁ * single v₁ (1 : k) -
        single u₂ (1 : k) * embedRightAlgHom g₂ * single v₂ (1 : k)) := by
  set hlt := isMonomialOrder_prod hltX hltY
  have hf0 := ((isMonic_iff hltX f₁).mp hmf).1
  have hg0 := ((isMonic_iff hltY g₂).mp hmg).1
  have hlf := monoidLeadingWord_embedLeftAlgHom hltX hltY hf0
  have hlg := monoidLeadingWord_embedRightAlgHom hltX hltY hg0
  have hbase := trivialModLT_disjoint_mul hlt hf hg
    ((isMonic_embedLeftAlgHom_iff hltX hltY).mpr hmf)
    ((isMonic_embedRightAlgHom_iff hltX hltY).mpr hmg) (1, 1)
  have hmul := hbase.mul_left_right (u₁.1, u₂.2) (v₁.1, v₂.2)
  have hX : u₁.1 * monoidLeadingWord hltX f₁ * v₁.1 = u₂.1 * v₂.1 := by
    simpa using congrArg Prod.fst (hw₁.trans hw₂.symm)
  have hY : u₁.2 * v₁.2 = u₂.2 * monoidLeadingWord hltY g₂ * v₂.2 := by
    simpa using congrArg Prod.snd (hw₁.trans hw₂.symm)
  have hw_eq : (u₁.1, u₂.2) *
      (monoidLeadingWord hlt (embedLeftAlgHom f₁) * (1, 1) *
        monoidLeadingWord hlt (embedRightAlgHom g₂)) * (v₁.1, v₂.2) = w := by
    rw [hlf, hlg]
    exact Prod.ext (by simpa using congrArg Prod.fst hw₁) (by simpa using congrArg Prod.snd hw₂)
  rw [hw_eq] at hmul
  convert hmul using 1
  rw [hlf, hlg, mul_sub, sub_mul]
  congr 1
  · calc single u₁ (1 : k) * embedLeftAlgHom f₁ * single v₁ (1 : k)
        = single (u₁.1, 1) (1 : k) * embedLeftAlgHom f₁ *
            single (v₁.1, u₂.2 * (monoidLeadingWord hltY g₂ * v₂.2)) (1 : k) := by
          rw [single_mul_embedLeft_comm, mul_assoc, mul_assoc, single_mul_single, one_mul,
            Prod.mk_mul_mk, one_mul, hY, mul_assoc, ← mul_assoc]
      _ = single (u₁.1, 1) (1 : k) * (embedLeftAlgHom f₁ * single (1, u₂.2) (1 : k)) *
            single (v₁.1, monoidLeadingWord hltY g₂ * v₂.2) (1 : k) := by
          simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk]
      _ = single (u₁.1, u₂.2) (1 : k) *
            (embedLeftAlgHom f₁ * single ((1, 1) * (1, monoidLeadingWord hltY g₂)) (1 : k)) *
            single (v₁.1, v₂.2) (1 : k) := by
          rw [embedLeftAlgHom_mul_single_one, ← mul_assoc, single_mul_single, one_mul,
            Prod.mk_mul_mk, mul_one, one_mul]
          simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
  · calc single u₂ (1 : k) * embedRightAlgHom g₂ * single v₂ (1 : k)
        = single (1, u₂.2) (1 : k) * embedRightAlgHom g₂ *
            single (u₁.1 * monoidLeadingWord hltX f₁ * v₁.1, v₂.2) (1 : k) := by
          rw [single_mul_embedRight_comm, mul_assoc, mul_assoc, single_mul_single, one_mul,
            Prod.mk_mul_mk, one_mul, ← hX, ← mul_assoc]
      _ = single (1, u₂.2) (1 : k) *
            (embedRightAlgHom g₂ * single (u₁.1 * monoidLeadingWord hltX f₁, 1) (1 : k)) *
            single (v₁.1, v₂.2) (1 : k) := by
          simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk]
      _ = single (u₁.1, u₂.2) (1 : k) *
            (single ((monoidLeadingWord hltX f₁, 1) * (1, 1)) (1 : k) * embedRightAlgHom g₂) *
            single (v₁.1, v₂.2) (1 : k) := by
          rw [embedRightAlgHom_mul_single_one, ← mul_assoc, ← mul_assoc, single_mul_single,
            one_mul, Prod.mk_mul_mk, one_mul, mul_one]
          simp only [single_mul_single, Prod.mk_mul_mk, mul_one]

/-- **Example 4.1 (general monomial orders)**: if `S₁` is an associative
Gröbner–Shirshov basis in `k[X*]` under `hltX` and `S₂` is an associative Gröbner–Shirshov basis
in `k[Y*]` under `hltY`, then `embedLeftAlgHom '' S₁ ∪ embedRightAlgHom '' S₂` is a tensor
Gröbner–Shirshov basis in `k[X* × Y*]` under `prodMonomialOrder ltX ltY`. -/
theorem isTensorGroebnerShirshovBasis_union_of_assocGSB
    {ltX : FreeMonoid X → FreeMonoid X → Prop} {ltY : FreeMonoid Y → FreeMonoid Y → Prop}
    (hltX : IsMonomialOrder ltX) (hltY : IsMonomialOrder ltY)
    {S₁ : Set (MonoidAlgebra k (FreeMonoid X))} {S₂ : Set (MonoidAlgebra k (FreeMonoid Y))}
    (h₁ : IsAssocGroebnerShirshovBasis hltX S₁) (h₂ : IsAssocGroebnerShirshovBasis hltY S₂) :
    IsTensorGroebnerShirshovBasis (isMonomialOrder_prod hltX hltY)
      (embedLeftAlgHom '' S₁ ∪ embedRightAlgHom '' S₂) := by
  set hlt := isMonomialOrder_prod hltX hltY
  set S := embedLeftAlgHom (k := k) (X := X) (Y := Y) '' S₁ ∪ embedRightAlgHom '' S₂
  have h₁' := (isAssocGroebnerShirshovBasis_iff hltX S₁).mp h₁
  have h₂' := (isAssocGroebnerShirshovBasis_iff hltY S₂).mp h₂
  have hmon : ∀ s ∈ S, IsMonic hlt s := by
    rintro s (⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩)
    · exact (isMonic_embedLeftAlgHom_iff hltX hltY).mpr (h₁'.1 s₁ hs₁)
    · exact (isMonic_embedRightAlgHom_iff hltX hltY).mpr (h₂'.1 s₂ hs₂)
  rw [isTensorGroebnerShirshovBasis_iff]
  refine ⟨hmon, fun f hf g hg w comp hcomp ↦ ?_⟩
  have hmf := hmon f hf
  have hmg := hmon g hg
  rcases hf with ⟨f₁, hf₁, rfl⟩ | ⟨f₂, hf₂, rfl⟩ <;>
    rcases hg with ⟨g₁, hg₁, rfl⟩ | ⟨g₂, hg₂, rfl⟩
  · -- Case (L, L)
    have hlf := monoidLeadingWord_embedLeftAlgHom hltX hltY
      ((isMonic_iff hltX f₁).mp (h₁'.1 f₁ hf₁)).1
    have hlg := monoidLeadingWord_embedLeftAlgHom hltX hltY
      ((isMonic_iff hltX g₁).mp (h₁'.1 g₁ hg₁)).1
    have hincl : ∀ (a b : FreeMonoid X) (c : FreeMonoid Y),
        monoidLeadingWord hltX f₁ = a * monoidLeadingWord hltX g₁ * b →
        TrivialModLT hlt S (monoidLeadingWord hltX f₁, c)
          ((embedLeftAlgHom f₁ -
            single (a, (1 : FreeMonoid Y)) (1 : k) * embedLeftAlgHom g₁ *
              single (b, (1 : FreeMonoid Y)) (1 : k)) *
                single ((1 : FreeMonoid X), c) (1 : k)) := fun a b c hX ↦ by
      simpa [single_one_one, map_sub, map_mul, embedLeftAlgHom_single] using
        (trivialModLT_embedLeft_union hltX hltY (S₂ := S₂) h₁'.1
          (h₁'.2 f₁ hf₁ g₁ hg₁ _ _ (.inclusion a b hX))).mul_left_right (1, 1) (1, c)
    have hinter : ∀ (a b wX : FreeMonoid X) (c : FreeMonoid Y),
        wX = monoidLeadingWord hltX f₁ * a → wX = b * monoidLeadingWord hltX g₁ →
        (monoidLeadingWord hltX f₁).toList.length + (monoidLeadingWord hltX g₁).toList.length >
          wX.toList.length →
        TrivialModLT hlt S (wX, c)
          ((embedLeftAlgHom f₁ * single (a, (1 : FreeMonoid Y)) (1 : k) -
            single (b, (1 : FreeMonoid Y)) (1 : k) * embedLeftAlgHom g₁) *
              single ((1 : FreeMonoid X), c) (1 : k)) := fun a b wX c hXf hXg hXov ↦ by
      simpa [single_one_one, map_sub, map_mul, embedLeftAlgHom_single] using
        (trivialModLT_embedLeft_union hltX hltY (S₂ := S₂) h₁'.1
          (h₁'.2 f₁ hf₁ g₁ hg₁ _ _ (.intersection b a wX hXf hXg hXov))).mul_left_right
            (1, 1) (1, c)
    cases hcomp with
    | inclX₁ a b c hX =>
      simp only [hlf, hlg] at hX ⊢
      convert hincl a b c hX using 1
      · simp
      · rw [sub_mul]; congr 1
        · simp
        · rw [one_mul, single_mul_embedLeft_comm]
          simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
    | inclX₂ a b c hX =>
      simp only [hlf, hlg] at hX ⊢
      convert hincl a b c hX using 1
      · simp
      · rw [sub_mul]; congr 1
        · simp [embedLeftAlgHom_mul_single_one]
        · simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
    | inclY₁ a c d hY =>
      simp only [hlf, hlg] at hY ⊢
      rcases freeMonoid_mul3_eq_one hY.symm with ⟨rfl, _, rfl⟩
      simpa [hlf, hlg, single_one_one] using
        trivialModLT_disjoint_mul hlt (S := S) (Or.inl ⟨f₁, hf₁, rfl⟩)
          (Or.inl ⟨g₁, hg₁, rfl⟩) hmf hmg (a, 1)
    | inclY₂ a c d hY =>
      simp only [hlf, hlg] at hY ⊢
      rcases freeMonoid_mul3_eq_one hY.symm with ⟨rfl, _, rfl⟩
      have h := (trivialModLT_disjoint_mul hlt (S := S) (Or.inl ⟨g₁, hg₁, rfl⟩)
        (Or.inl ⟨f₁, hf₁, rfl⟩) hmg hmf (a, 1)).neg
      rw [neg_sub] at h
      simpa [hlf, hlg, single_one_one] using h
    | inclXY a b c d hX hY | skewInclXY a b c d hX hY =>
      simp only [hlf, hlg] at hX hY ⊢
      rcases freeMonoid_mul3_eq_one hY.symm with ⟨rfl, _, rfl⟩
      simpa [single_one_one] using hincl a b 1 hX
    | interX₁ a b wX c hXf hXg hXov =>
      simp only [hlf, hlg] at hXf hXg hXov ⊢
      convert hinter a b wX c hXf hXg hXov using 1
      · simp
      · rw [sub_mul]; congr 1
        · simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
        · rw [one_mul, single_mul_embedLeft_comm]
    | interX₂ a b wX c hXf hXg hXov =>
      simp only [hlf, hlg] at hXf hXg hXov ⊢
      convert hinter a b wX c hXf hXg hXov using 1
      · simp
      · rw [sub_mul]; congr 1
        · rw [one_mul, ← embedLeftAlgHom_mul_single_one]
          simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
        · simp only [mul_assoc, mul_one]
    | interY₁ _ _ _ _ _ _ hYov | interY₂ _ _ _ _ _ _ hYov
    | interXY _ _ _ _ _ _ _ _ _ _ _ hYov | skewInterXY _ _ _ _ _ _ _ _ _ _ _ hYov
    | inclXInterY₁ _ _ _ _ _ _ _ _ hYov | inclXInterY₂ _ _ _ _ _ _ _ _ hYov =>
      simp [hlf, hlg] at hYov
    | interXInclY₁ a b wX c d hXf hXg hXov hY | interXInclY₂ a b wX c d hXf hXg hXov hY =>
      simp only [hlf, hlg] at hXf hXg hXov hY ⊢
      rcases freeMonoid_mul3_eq_one hY.symm with ⟨rfl, _, rfl⟩
      simpa [single_one_one] using hinter a b wX 1 hXf hXg hXov
  · -- Case (L, R)
    have hlf := monoidLeadingWord_embedLeftAlgHom hltX hltY
      ((isMonic_iff hltX f₁).mp (h₁'.1 f₁ hf₁)).1
    have hlg := monoidLeadingWord_embedRightAlgHom hltX hltY
      ((isMonic_iff hltY g₂).mp (h₂'.1 g₂ hg₂)).1
    have hLR := fun {u₁ v₁ u₂ v₂ w'} hw₁ hw₂ ↦
      trivialModLT_embedLeft_sub_embedRight hltX hltY (S := S)
        (Or.inl ⟨f₁, hf₁, rfl⟩) (Or.inr ⟨g₂, hg₂, rfl⟩) (h₁'.1 f₁ hf₁) (h₂'.1 g₂ hg₂)
        (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂) (w := w') hw₁ hw₂
    cases hcomp with
    | inclX₁ a b c hX =>
      simp only [hlf, hlg] at hX ⊢
      simpa [single_one_one] using hLR (u₁ := (1, 1)) (v₁ := (1, c * monoidLeadingWord hltY g₂))
        (u₂ := (a, 1 * c)) (v₂ := (b, 1)) (Prod.ext (by simp) (by simp))
        (Prod.ext (by simpa using hX.symm) (by simp))
    | inclX₂ a b c hX =>
      simp only [hlf, hlg] at hX ⊢
      simpa [single_one_one] using hLR (u₁ := (1, monoidLeadingWord hltY g₂ * c)) (v₁ := (1, 1))
        (u₂ := (a, 1)) (v₂ := (b, c * 1)) (Prod.ext (by simp) (by simp))
        (Prod.ext (by simpa using hX.symm) (by simp))
    | inclY₁ a c d hY =>
      simp only [hlf, hlg] at hY ⊢
      simpa [single_one_one] using hLR (u₁ := (1, 1)) (v₁ := (a * 1, 1))
        (u₂ := (monoidLeadingWord hltX f₁ * a, c)) (v₂ := (1, d))
        (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simpa using hY.symm))
    | inclY₂ a c d hY =>
      simp only [hlf, hlg] at hY ⊢
      simpa [single_one_one] using hLR (u₁ := (1 * a, 1)) (v₁ := (1, 1))
        (u₂ := (1, c)) (v₂ := (a * monoidLeadingWord hltX f₁, d))
        (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simpa using hY.symm))
    | inclXY a b c d hX hY =>
      simp only [hlf, hlg] at hX hY ⊢
      simpa [single_one_one] using hLR (u₁ := (1, 1)) (v₁ := (1, 1)) (u₂ := (a, c)) (v₂ := (b, d))
        (Prod.ext (by simp) (by simp))
        (Prod.ext (by simpa using hX.symm) (by simpa using hY.symm))
    | skewInclXY a b c d hX hY =>
      simp only [hlf, hlg] at hX hY ⊢
      exact hLR (u₁ := (1, c)) (v₁ := (1, d)) (u₂ := (a, 1)) (v₂ := (b, 1))
        (Prod.ext (by simp) (by simpa using hY.symm))
        (Prod.ext (by simpa using hX.symm) (by simp))
    | interX₁ _ _ wX _ hXf _ hXov | interX₂ _ _ wX _ hXf _ hXov
    | interXY _ _ wX _ _ _ hXf _ hXov _ _ _ | skewInterXY _ _ wX _ _ _ hXf _ hXov _ _ _
    | interXInclY₁ _ _ wX _ _ hXf _ hXov _ | interXInclY₂ _ _ wX _ _ hXf _ hXov _ =>
      simp only [hlf, hlg] at hXf hXov
      have := congrArg (fun u : FreeMonoid X ↦ u.toList.length) hXf
      simp only [FreeMonoid.toList_mul, List.length_append] at this
      simp at hXov; omega
    | interY₁ _ _ _ wY _ hYg hYov | interY₂ _ _ _ wY _ hYg hYov
    | inclXInterY₁ _ _ _ _ wY _ _ hYg hYov | inclXInterY₂ _ _ _ _ wY _ _ hYg hYov =>
      simp only [hlf, hlg] at hYg hYov
      have := congrArg (fun u : FreeMonoid Y ↦ u.toList.length) hYg
      simp only [FreeMonoid.toList_mul, List.length_append] at this
      simp at hYov; omega
  · -- Case (R, L)
    have hlf := monoidLeadingWord_embedRightAlgHom hltX hltY
      ((isMonic_iff hltY f₂).mp (h₂'.1 f₂ hf₂)).1
    have hlg := monoidLeadingWord_embedLeftAlgHom hltX hltY
      ((isMonic_iff hltX g₁).mp (h₁'.1 g₁ hg₁)).1
    have hRL := fun {u₁ v₁ u₂ v₂ w'} hw₁ hw₂ ↦ by
      have h := (trivialModLT_embedLeft_sub_embedRight hltX hltY (S := S)
        (Or.inl ⟨g₁, hg₁, rfl⟩) (Or.inr ⟨f₂, hf₂, rfl⟩) (h₁'.1 g₁ hg₁) (h₂'.1 f₂ hf₂)
        (u₁ := u₂) (v₁ := v₂) (u₂ := u₁) (v₂ := v₁) (w := w') hw₂ hw₁).neg
      rwa [neg_sub] at h
    cases hcomp with
    | inclX₁ a b c hX =>
      simp only [hlf, hlg] at hX ⊢
      simpa [single_one_one] using hRL (u₁ := (1, 1)) (v₁ := (1, c * 1))
        (u₂ := (a, monoidLeadingWord hltY f₂ * c)) (v₂ := (b, 1))
        (Prod.ext (by simp) (by simp)) (Prod.ext (by simpa using hX.symm) (by simp))
    | inclX₂ a b c hX =>
      simp only [hlf, hlg] at hX ⊢
      simpa [single_one_one] using hRL (u₁ := (1, 1 * c)) (v₁ := (1, 1))
        (u₂ := (a, 1)) (v₂ := (b, c * monoidLeadingWord hltY f₂))
        (Prod.ext (by simp) (by simp)) (Prod.ext (by simpa using hX.symm) (by simp))
    | inclY₁ a c d hY =>
      simp only [hlf, hlg] at hY ⊢
      simpa [single_one_one] using hRL (u₁ := (1, 1)) (v₁ := (a * monoidLeadingWord hltX g₁, 1))
        (u₂ := (1 * a, c)) (v₂ := (1, d))
        (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simpa using hY.symm))
    | inclY₂ a c d hY =>
      simp only [hlf, hlg] at hY ⊢
      simpa [single_one_one] using hRL (u₁ := (monoidLeadingWord hltX g₁ * a, 1)) (v₁ := (1, 1))
        (u₂ := (1, c)) (v₂ := (a * 1, d))
        (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simpa using hY.symm))
    | inclXY a b c d hX hY =>
      simp only [hlf, hlg] at hX hY ⊢
      simpa [single_one_one] using hRL (u₁ := (1, 1)) (v₁ := (1, 1)) (u₂ := (a, c)) (v₂ := (b, d))
        (Prod.ext (by simp) (by simp))
        (Prod.ext (by simpa using hX.symm) (by simpa using hY.symm))
    | skewInclXY a b c d hX hY =>
      simp only [hlf, hlg] at hX hY ⊢
      exact hRL (u₁ := (1, c)) (v₁ := (1, d)) (u₂ := (a, 1)) (v₂ := (b, 1))
        (Prod.ext (by simp) (by simpa using hY.symm))
        (Prod.ext (by simpa using hX.symm) (by simp))
    | interX₁ _ _ wX _ _ hXg hXov | interX₂ _ _ wX _ _ hXg hXov
    | interXY _ _ wX _ _ _ _ hXg hXov _ _ _ | skewInterXY _ _ wX _ _ _ _ hXg hXov _ _ _
    | interXInclY₁ _ _ wX _ _ _ hXg hXov _ | interXInclY₂ _ _ wX _ _ _ hXg hXov _ =>
      simp only [hlf, hlg] at hXg hXov
      have := congrArg (fun u : FreeMonoid X ↦ u.toList.length) hXg
      simp only [FreeMonoid.toList_mul, List.length_append] at this
      simp at hXov; omega
    | interY₁ _ _ _ wY hYf _ hYov | interY₂ _ _ _ wY hYf _ hYov
    | inclXInterY₁ _ _ _ _ wY _ hYf _ hYov | inclXInterY₂ _ _ _ _ wY _ hYf _ hYov =>
      simp only [hlf, hlg] at hYf hYov
      have := congrArg (fun u : FreeMonoid Y ↦ u.toList.length) hYf
      simp only [FreeMonoid.toList_mul, List.length_append] at this
      simp at hYov; omega
  · -- Case (R, R)
    have hlf := monoidLeadingWord_embedRightAlgHom hltX hltY
      ((isMonic_iff hltY f₂).mp (h₂'.1 f₂ hf₂)).1
    have hlg := monoidLeadingWord_embedRightAlgHom hltX hltY
      ((isMonic_iff hltY g₂).mp (h₂'.1 g₂ hg₂)).1
    have hincl : ∀ (a : FreeMonoid X) (c d : FreeMonoid Y),
        monoidLeadingWord hltY f₂ = c * monoidLeadingWord hltY g₂ * d →
        TrivialModLT hlt S (a, monoidLeadingWord hltY f₂)
          ((embedRightAlgHom f₂ -
            single ((1 : FreeMonoid X), c) (1 : k) * embedRightAlgHom g₂ *
              single ((1 : FreeMonoid X), d) (1 : k)) *
                single (a, (1 : FreeMonoid Y)) (1 : k)) := fun a c d hY ↦ by
      simpa [single_one_one, map_sub, map_mul, embedRightAlgHom_single] using
        (trivialModLT_embedRight_union hltX hltY (S₁ := S₁) h₂'.1
          (h₂'.2 f₂ hf₂ g₂ hg₂ _ _ (.inclusion c d hY))).mul_left_right (1, 1) (a, 1)
    have hinter : ∀ (a : FreeMonoid X) (c d wY : FreeMonoid Y),
        wY = monoidLeadingWord hltY f₂ * c → wY = d * monoidLeadingWord hltY g₂ →
        (monoidLeadingWord hltY f₂).toList.length + (monoidLeadingWord hltY g₂).toList.length >
          wY.toList.length →
        TrivialModLT hlt S (a, wY)
          ((embedRightAlgHom f₂ * single ((1 : FreeMonoid X), c) (1 : k) -
            single ((1 : FreeMonoid X), d) (1 : k) * embedRightAlgHom g₂) *
              single (a, (1 : FreeMonoid Y)) (1 : k)) := fun a c d wY hYf hYg hYov ↦ by
      simpa [single_one_one, map_sub, map_mul, embedRightAlgHom_single] using
        (trivialModLT_embedRight_union hltX hltY (S₁ := S₁) h₂'.1
          (h₂'.2 f₂ hf₂ g₂ hg₂ _ _ (.intersection d c wY hYf hYg hYov))).mul_left_right
            (1, 1) (a, 1)
    cases hcomp with
    | inclX₁ a b c hX =>
      simp only [hlf, hlg] at hX ⊢
      rcases freeMonoid_mul3_eq_one hX.symm with ⟨rfl, _, rfl⟩
      simpa [hlf, hlg, single_one_one] using
        trivialModLT_disjoint_mul hlt (S := S) (Or.inr ⟨f₂, hf₂, rfl⟩)
          (Or.inr ⟨g₂, hg₂, rfl⟩) hmf hmg (1, c)
    | inclX₂ a b c hX =>
      simp only [hlf, hlg] at hX ⊢
      rcases freeMonoid_mul3_eq_one hX.symm with ⟨rfl, _, rfl⟩
      have h := (trivialModLT_disjoint_mul hlt (S := S) (Or.inr ⟨g₂, hg₂, rfl⟩)
        (Or.inr ⟨f₂, hf₂, rfl⟩) hmg hmf (1, c)).neg
      rw [neg_sub] at h
      simpa [hlf, hlg, single_one_one] using h
    | inclY₁ a c d hY =>
      simp only [hlf, hlg] at hY ⊢
      convert hincl a c d hY using 1
      · simp
      · rw [sub_mul]; congr 1
        · simp
        · rw [one_mul, single_mul_embedRight_comm]
          simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
    | inclY₂ a c d hY =>
      simp only [hlf, hlg] at hY ⊢
      convert hincl a c d hY using 1
      · simp
      · rw [sub_mul]; congr 1
        · simp [embedRightAlgHom_mul_single_one]
        · simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
    | inclXY a b c d hX hY =>
      simp only [hlf, hlg] at hX hY ⊢
      rcases freeMonoid_mul3_eq_one hX.symm with ⟨rfl, _, rfl⟩
      simpa [single_one_one] using hincl 1 c d hY
    | skewInclXY a b c d hX hY =>
      simp only [hlf, hlg] at hX hY ⊢
      rcases freeMonoid_mul3_eq_one hX.symm with ⟨rfl, _, rfl⟩
      have ht := (trivialModLT_embedRight_union hltX hltY (S₁ := S₁) h₂'.1
        (h₂'.2 g₂ hg₂ f₂ hf₂ _ _ (.inclusion c d hY))).neg
      rw [map_sub, map_mul, map_mul, embedRightAlgHom_single, embedRightAlgHom_single,
        neg_sub] at ht
      simpa [single_one_one] using ht
    | interX₁ _ _ _ _ _ _ hXov | interX₂ _ _ _ _ _ _ hXov
    | interXY _ _ _ _ _ _ _ _ hXov _ _ _ | skewInterXY _ _ _ _ _ _ _ _ hXov _ _ _
    | interXInclY₁ _ _ _ _ _ _ _ hXov _ | interXInclY₂ _ _ _ _ _ _ _ hXov _ =>
      simp [hlf, hlg] at hXov
    | interY₁ a c d wY hYf hYg hYov =>
      simp only [hlf, hlg] at hYf hYg hYov ⊢
      convert hinter a c d wY hYf hYg hYov using 1
      · simp
      · rw [sub_mul]; congr 1
        · simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
        · rw [one_mul, single_mul_embedRight_comm]
    | interY₂ a c d wY hYf hYg hYov =>
      simp only [hlf, hlg] at hYf hYg hYov ⊢
      convert hinter a c d wY hYf hYg hYov using 1
      · simp
      · rw [sub_mul]; congr 1
        · rw [one_mul, ← embedRightAlgHom_mul_single_one]
          simp only [mul_assoc, single_mul_single, one_mul, Prod.mk_mul_mk, mul_one]
        · simp only [mul_assoc, mul_one]
    | inclXInterY₁ a b c d wY hX hYf hYg hYov =>
      simp only [hlf, hlg] at hX hYf hYg hYov ⊢
      rcases freeMonoid_mul3_eq_one hX.symm with ⟨rfl, _, rfl⟩
      simpa [single_one_one] using hinter 1 c d wY hYf hYg hYov
    | inclXInterY₂ a b c d wY hX hYf hYg hYov =>
      simp only [hlf, hlg] at hX hYf hYg hYov ⊢
      rcases freeMonoid_mul3_eq_one hX.symm with ⟨rfl, _, rfl⟩
      have ht := (trivialModLT_embedRight_union hltX hltY (S₁ := S₁) h₂'.1
        (h₂'.2 g₂ hg₂ f₂ hf₂ _ _
          (.intersection c d wY hYg hYf (by rw [add_comm]; exact hYov)))).neg
      rw [map_sub, map_mul, map_mul, embedRightAlgHom_single, embedRightAlgHom_single,
        neg_sub] at ht
      simpa [single_one_one] using ht

/-- **Example 4.1 (deg-lex specialization)**: if `S₁` and `S₂` are associative
Gröbner–Shirshov bases in `k[X*]` and `k[Y*]` under the respective deg-lex orders, then
`embedLeftAlgHom '' S₁ ∪ embedRightAlgHom '' S₂` is a tensor Gröbner–Shirshov basis in
`k[X* × Y*]` under `prodMonomialOrder (degLexOrder X) (degLexOrder Y)`. -/
theorem isTensorGroebnerShirshovBasis_union_degLex
    [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]
    {S₁ : Set (MonoidAlgebra k (FreeMonoid X))} {S₂ : Set (MonoidAlgebra k (FreeMonoid Y))}
    (h₁ : IsAssocGroebnerShirshovBasis (isMonomialOrder_degLexOrder X) S₁)
    (h₂ : IsAssocGroebnerShirshovBasis (isMonomialOrder_degLexOrder Y) S₂) :
    IsTensorGroebnerShirshovBasis
      (isMonomialOrder_prod (isMonomialOrder_degLexOrder X) (isMonomialOrder_degLexOrder Y))
      (embedLeftAlgHom '' S₁ ∪ embedRightAlgHom '' S₂) :=
  isTensorGroebnerShirshovBasis_union_of_assocGSB
    (isMonomialOrder_degLexOrder X) (isMonomialOrder_degLexOrder Y) h₁ h₂

/-- **Example 4.1**: canonical `k`-algebra isomorphism
`k⟨X | S₁⟩ ⊗ k⟨Y | S₂⟩ ≃ k[X* × Y*] ⧸ Id(S₁ ∪ S₂)`. -/
def quotientTensorQuotientAlgEquiv
    (S₁ : Set (MonoidAlgebra k (FreeMonoid X))) (S₂ : Set (MonoidAlgebra k (FreeMonoid Y))) :
    ((TwoSidedIdeal.span S₁).ringCon.Quotient ⊗[k]
      (TwoSidedIdeal.span S₂).ringCon.Quotient) ≃ₐ[k]
      (TwoSidedIdeal.span
        (embedLeftAlgHom '' S₁ ∪ embedRightAlgHom '' S₂)).ringCon.Quotient :=
  let S := embedLeftAlgHom (k := k) (X := X) (Y := Y) '' S₁ ∪ embedRightAlgHom '' S₂
  let mk₁ := (TwoSidedIdeal.span S₁).ringCon.mkₐ k
  let mk₂ := (TwoSidedIdeal.span S₂).ringCon.mkₐ k
  let mkS := (TwoSidedIdeal.span S).ringCon.mkₐ k
  let eT := monoidAlgebraTensorAlgEquiv (k := k) (M₁ := FreeMonoid X) (M₂ := FreeMonoid Y)
  let liftL : (TwoSidedIdeal.span S₁).ringCon.Quotient →ₐ[k]
      (TwoSidedIdeal.span S).ringCon.Quotient :=
    (TwoSidedIdeal.span S₁).ringCon.liftₐ (mkS.comp embedLeftAlgHom)
      (liftₐ_span_of_eq_zero _ fun s hs ↦
        (ringCon_mkₐ_eq_zero_iff _ _).mpr (TwoSidedIdeal.subset_span (Or.inl ⟨s, hs, rfl⟩)))
  let liftR : (TwoSidedIdeal.span S₂).ringCon.Quotient →ₐ[k]
      (TwoSidedIdeal.span S).ringCon.Quotient :=
    (TwoSidedIdeal.span S₂).ringCon.liftₐ (mkS.comp embedRightAlgHom)
      (liftₐ_span_of_eq_zero _ fun s hs ↦
        (ringCon_mkₐ_eq_zero_iff _ _).mpr (TwoSidedIdeal.subset_span (Or.inr ⟨s, hs, rfl⟩)))
  have heT_left : ∀ f : MonoidAlgebra k (FreeMonoid X),
      eT (f ⊗ₜ[k] (1 : MonoidAlgebra k (FreeMonoid Y))) = embedLeftAlgHom (Y := Y) f := by
    intro f
    induction f using MonoidAlgebra.induction_on with
    | of u =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.one_def,
        monoidAlgebraTensorAlgEquiv_single_tmul_single, mul_one, embedLeftAlgHom_single]
    | add p q ihp ihq => rw [TensorProduct.add_tmul, map_add, map_add, ihp, ihq]
    | smul c p ihp => rw [← TensorProduct.smul_tmul', map_smul, map_smul, ihp]
  have heT_right : ∀ g : MonoidAlgebra k (FreeMonoid Y),
      eT ((1 : MonoidAlgebra k (FreeMonoid X)) ⊗ₜ[k] g) = embedRightAlgHom (X := X) g := by
    intro g
    induction g using MonoidAlgebra.induction_on with
    | of v =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.one_def,
        monoidAlgebraTensorAlgEquiv_single_tmul_single, one_mul, embedRightAlgHom_single]
    | add p q ihp ihq => rw [TensorProduct.tmul_add, map_add, map_add, ihp, ihq]
    | smul c p ihp => rw [TensorProduct.tmul_smul, map_smul, map_smul, ihp]
  let toFun : ((TwoSidedIdeal.span S₁).ringCon.Quotient ⊗[k]
        (TwoSidedIdeal.span S₂).ringCon.Quotient) →ₐ[k]
        (TwoSidedIdeal.span S).ringCon.Quotient :=
    Algebra.TensorProduct.lift liftL liftR fun x y ↦ by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      change Commute (mkS (embedLeftAlgHom a)) (mkS (embedRightAlgHom b))
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, embedLeftAlgHom_mul_embedRightAlgHom]
  let invFun : (TwoSidedIdeal.span S).ringCon.Quotient →ₐ[k]
        ((TwoSidedIdeal.span S₁).ringCon.Quotient ⊗[k]
          (TwoSidedIdeal.span S₂).ringCon.Quotient) :=
    (TwoSidedIdeal.span S).ringCon.liftₐ
      ((Algebra.TensorProduct.map mk₁ mk₂).comp eT.symm.toAlgHom)
      (liftₐ_span_of_eq_zero _ fun s hs ↦ by
        change (Algebra.TensorProduct.map mk₁ mk₂) (eT.symm s) = 0
        rcases hs with ⟨s₁, hs₁, rfl⟩ | ⟨s₂, hs₂, rfl⟩
        · have h1 : eT.symm (embedLeftAlgHom (Y := Y) s₁) =
              s₁ ⊗ₜ[k] (1 : MonoidAlgebra k (FreeMonoid Y)) := by
            rw [← heT_left s₁, AlgEquiv.symm_apply_apply]
          rw [h1, Algebra.TensorProduct.map_tmul,
            (ringCon_mkₐ_eq_zero_iff _ s₁).mpr (TwoSidedIdeal.subset_span hs₁),
            TensorProduct.zero_tmul]
        · have h2 : eT.symm (embedRightAlgHom (X := X) s₂) =
              (1 : MonoidAlgebra k (FreeMonoid X)) ⊗ₜ[k] s₂ := by
            rw [← heT_right s₂, AlgEquiv.symm_apply_apply]
          rw [h2, Algebra.TensorProduct.map_tmul,
            (ringCon_mkₐ_eq_zero_iff _ s₂).mpr (TwoSidedIdeal.subset_span hs₂),
            TensorProduct.tmul_zero])
  AlgEquiv.ofAlgHom toFun invFun
    (by
      apply RingCon.Quotient.hom_extₐ; apply AlgHom.ext; intro f
      induction f using MonoidAlgebra.induction_on with
      | of uv =>
        obtain ⟨u, v⟩ := uv
        rw [MonoidAlgebra.of_apply]
        change toFun ((Algebra.TensorProduct.map mk₁ mk₂) (eT.symm (single (u, v) 1))) =
          mkS (single (u, v) 1)
        rw [monoidAlgebraTensorAlgEquiv_symm_single, Algebra.TensorProduct.map_tmul]
        change mkS (embedLeftAlgHom (single u 1)) * mkS (embedRightAlgHom (single v 1)) =
          mkS (single (u, v) 1)
        rw [← map_mul, embedLeftAlgHom_single, embedRightAlgHom_single, single_mul_single,
          one_mul, Prod.mk_mul_mk, mul_one, one_mul]
      | add p q ihp ihq => simp only [map_add, ihp, ihq]
      | smul c p ihp => simp only [map_smul, ihp])
    (by
      apply Algebra.TensorProduct.ext
      · apply RingCon.Quotient.hom_extₐ; apply AlgHom.ext; intro f
        have h1 : eT.symm (embedLeftAlgHom (Y := Y) f) =
            f ⊗ₜ[k] (1 : MonoidAlgebra k (FreeMonoid Y)) := by
          rw [← heT_left f, AlgEquiv.symm_apply_apply]
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
          toFun, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        change (Algebra.TensorProduct.map mk₁ mk₂) (eT.symm (embedLeftAlgHom f)) = mk₁ f ⊗ₜ[k] 1
        rw [h1, Algebra.TensorProduct.map_tmul, map_one]
      · apply RingCon.Quotient.hom_extₐ; apply AlgHom.ext; intro g
        have h2 : eT.symm (embedRightAlgHom (X := X) g) =
            (1 : MonoidAlgebra k (FreeMonoid X)) ⊗ₜ[k] g := by
          rw [← heT_right g, AlgEquiv.symm_apply_apply]
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.id_apply,
          Algebra.TensorProduct.includeRight_apply, toFun, Algebra.TensorProduct.lift_tmul,
          map_one, one_mul]
        change (Algebra.TensorProduct.map mk₁ mk₂) (eT.symm (embedRightAlgHom g)) = 1 ⊗ₜ[k] mk₂ g
        rw [h2, Algebra.TensorProduct.map_tmul, map_one])

/-- Evaluating `quotientTensorQuotientAlgEquiv` on pure tensors of quotient classes. -/
lemma quotientTensorQuotientAlgEquiv_tmul
    (S₁ : Set (MonoidAlgebra k (FreeMonoid X))) (S₂ : Set (MonoidAlgebra k (FreeMonoid Y)))
    (a : MonoidAlgebra k (FreeMonoid X)) (b : MonoidAlgebra k (FreeMonoid Y)) :
    quotientTensorQuotientAlgEquiv S₁ S₂
      ((TwoSidedIdeal.span S₁).ringCon.mkₐ k a ⊗ₜ[k]
        (TwoSidedIdeal.span S₂).ringCon.mkₐ k b) =
      (TwoSidedIdeal.span (embedLeftAlgHom '' S₁ ∪ embedRightAlgHom '' S₂)).ringCon.mkₐ k
        (embedLeftAlgHom a * embedRightAlgHom b) := by
  simp [quotientTensorQuotientAlgEquiv]

/-- **Example 4.1**: presentation isomorphism
`k⟨X | S₁⟩ ⊗ k⟨Y | S₂⟩ ≃ (k⟨X ⊕ Y⟩ ⧸ Id(T)) ⧸ Id(S₁ ∪ S₂)` obtained by composing
`quotientTensorQuotientAlgEquiv` with `freeAlgebraSumQuotEquivMonoidAlgebra`. -/
def quotientTensorQuotientSumAlgEquiv
    (S₁ : Set (MonoidAlgebra k (FreeMonoid X))) (S₂ : Set (MonoidAlgebra k (FreeMonoid Y))) :
    ((TwoSidedIdeal.span S₁).ringCon.Quotient ⊗[k]
      (TwoSidedIdeal.span S₂).ringCon.Quotient) ≃ₐ[k]
      (TwoSidedIdeal.span
        ((freeAlgebraSumQuotEquivMonoidAlgebra (k := k) (X := X) (Y := Y)).symm ''
          (embedLeftAlgHom '' S₁ ∪ embedRightAlgHom '' S₂))).ringCon.Quotient :=
  let eSum := freeAlgebraSumQuotEquivMonoidAlgebra (k := k) (X := X) (Y := Y)
  let S := embedLeftAlgHom (k := k) (X := X) (Y := Y) '' S₁ ∪ embedRightAlgHom '' S₂
  AlgEquiv.trans (quotientTensorQuotientAlgEquiv S₁ S₂)
    (algEquivQuotientOfAlgEquiv eSum S).symm

end Example41

section Example42

variable {k X Y : Type*} [CommRing k]

private lemma degLexOrder_pair_swap [LinearOrder X] {x y : X} (hyx : y < x) :
    degLexOrder X (FreeMonoid.of y * FreeMonoid.of x) (FreeMonoid.of x * FreeMonoid.of y) := by
  rw [degLexOrder_iff, FreeMonoid.DegLex.lt_iff]
  right; refine ⟨by simp, ?_⟩
  simp only [FreeMonoid.ofDegLex_toDegLex, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.singleton_append]
  exact List.Lex.rel hyx

private lemma degLexOrder_triple_of_lex [LinearOrder X] {a₁ b₁ c₁ a₂ b₂ c₂ : X}
    (h : List.Lex (· < ·) [a₁, b₁, c₁] [a₂, b₂, c₂]) :
    degLexOrder X (FreeMonoid.of a₁ * FreeMonoid.of b₁ * FreeMonoid.of c₁)
      (FreeMonoid.of a₂ * FreeMonoid.of b₂ * FreeMonoid.of c₂) := by
  rw [degLexOrder_iff, FreeMonoid.DegLex.lt_iff]
  right; refine ⟨by simp, ?_⟩
  simpa [FreeMonoid.ofDegLex_toDegLex, FreeMonoid.toList_mul, FreeMonoid.toList_of] using h

private lemma isMonic_and_leadingWord_commutator_degLex [Nontrivial k] [LinearOrder X]
    [WellFoundedLT X] {x y : X} (hyx : y < x) :
    IsMonic (isMonomialOrder_degLexOrder X)
        (single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
          single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) ∧
      monoidLeadingWord (isMonomialOrder_degLexOrder X)
        (single (FreeMonoid.of x * FreeMonoid.of y) (1 : k) -
          single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) =
        FreeMonoid.of x * FreeMonoid.of y := by
  classical
  have hlt := isMonomialOrder_degLexOrder X
  have hmon := isMonic_single (k := k) hlt (FreeMonoid.of x * FreeMonoid.of y)
  have hlw := monoidLeadingWord_single (k := k) hlt (FreeMonoid.of x * FreeMonoid.of y) one_ne_zero
  have hsub := isMonic_sub_of_forall_lt hlt hmon
    (g := single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) fun u hu ↦ ?_
  · rwa [hlw] at hsub
  · rw [hlw]
    rw [coeff_single] at hu
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    exact degLexOrder_pair_swap hyx

private lemma freeMonoid_of_length_eq_zero {u : FreeMonoid X} (h : u.toList.length = 0) :
    u = 1 := by
  rw [← FreeMonoid.ofList_toList u, List.length_eq_zero_iff.mp h]; rfl

private lemma freeMonoid_of_length_eq_one {u : FreeMonoid X} (h : u.toList.length = 1) :
    ∃ x : X, u = FreeMonoid.of x := by
  cases hl : u.toList with
  | nil => simp [hl] at h
  | cons x t =>
    cases t with
    | nil => exact ⟨x, by rw [← FreeMonoid.ofList_toList u, hl]; rfl⟩
    | cons _ _ => simp [hl] at h

/-- **Example 4.2 (associative part)**: the commutator set
`S = {x y - y x | y < x} ⊆ k[X*]` is an associative Gröbner–Shirshov basis under `degLexOrder X`.
-/
theorem isAssocGroebnerShirshovBasis_commutatorSetX_degLex
    [Nontrivial k] [LinearOrder X] [WellFoundedLT X] :
    IsAssocGroebnerShirshovBasis (isMonomialOrder_degLexOrder X) (commutatorSetX k X) := by
  set hlt := isMonomialOrder_degLexOrder X
  rw [isAssocGroebnerShirshovBasis_iff]
  have hmon : ∀ s ∈ commutatorSetX k X, IsMonic hlt s := by
    intro s hs
    rcases mem_commutatorSetX_iff.mp hs with ⟨x, y, hyx, rfl⟩
    exact (isMonic_and_leadingWord_commutator_degLex (k := k) hyx).1
  refine ⟨hmon, fun f hf g hg w comp hcomp ↦ ?_⟩
  rcases mem_commutatorSetX_iff.mp hf with ⟨x₁, y₁, hyx₁, rfl⟩
  rcases mem_commutatorSetX_iff.mp hg with ⟨x₂, y₂, hyx₂, rfl⟩
  have hlf := (isMonic_and_leadingWord_commutator_degLex (k := k) hyx₁).2
  have hlg := (isMonic_and_leadingWord_commutator_degLex (k := k) hyx₂).2
  cases hcomp with
  | inclusion a b hw =>
    rw [hlf, hlg] at hw
    have hlen := congrArg (fun u : FreeMonoid X ↦ u.toList.length) hw
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hlen
    obtain rfl : a = 1 := freeMonoid_of_length_eq_zero (by omega)
    obtain rfl : b = 1 := freeMonoid_of_length_eq_zero (by omega)
    simp only [one_mul, mul_one] at hw
    have hlist := congrArg FreeMonoid.toList hw
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq, and_true] at hlist
    rcases hlist with ⟨rfl, rfl⟩
    rw [← one_def, one_mul, mul_one, sub_self]; exact trivialModLT_zero _ _ _
  | intersection a b w hwf hwg hoverlap =>
    rw [hlf] at hwf hoverlap
    rw [hlg] at hwg hoverlap
    have hl1 := congrArg (fun u : FreeMonoid X ↦ u.toList.length) hwf
    have hl2 := congrArg (fun u : FreeMonoid X ↦ u.toList.length) hwg
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hl1 hl2 hoverlap
    rcases (show a.toList.length = 0 ∨ a.toList.length = 1 by omega) with ha0 | ha1
    · obtain rfl : a = 1 := freeMonoid_of_length_eq_zero ha0
      obtain rfl : b = 1 := freeMonoid_of_length_eq_zero (by omega)
      simp only [mul_one, one_mul] at hwf hwg
      have hlist := congrArg FreeMonoid.toList (hwf.symm.trans hwg)
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq, and_true] at hlist
      rcases hlist with ⟨rfl, rfl⟩
      rw [← one_def, mul_one, one_mul, sub_self]; exact trivialModLT_zero _ _ _
    · obtain ⟨p, rfl⟩ := freeMonoid_of_length_eq_one ha1
      obtain ⟨q, rfl⟩ := freeMonoid_of_length_eq_one (show b.toList.length = 1 by omega)
      have hlist := congrArg FreeMonoid.toList (hwf.symm.trans hwg)
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of,
        List.cons_append, List.nil_append, List.cons.injEq, and_true] at hlist
      obtain ⟨hq, hx2, hp⟩ := hlist
      subst q; subst x₂; subst p
      have hzx : y₂ < x₁ := lt_trans hyx₂ hyx₁
      set c_xz : MonoidAlgebra k (FreeMonoid X) :=
        single (FreeMonoid.of x₁ * FreeMonoid.of y₂) (1 : k) -
          single (FreeMonoid.of y₂ * FreeMonoid.of x₁) (1 : k)
      set c_xy : MonoidAlgebra k (FreeMonoid X) :=
        single (FreeMonoid.of x₁ * FreeMonoid.of y₁) (1 : k) -
          single (FreeMonoid.of y₁ * FreeMonoid.of x₁) (1 : k)
      set c_yz : MonoidAlgebra k (FreeMonoid X) :=
        single (FreeMonoid.of y₁ * FreeMonoid.of y₂) (1 : k) -
          single (FreeMonoid.of y₂ * FreeMonoid.of y₁) (1 : k)
      have ht1 : TrivialModLT hlt (commutatorSetX k X) w
          (single 1 (1 : k) * c_xz * single (FreeMonoid.of y₁) (1 : k)) :=
        trivialModLT_of_gen hlt (mem_commutatorSetX_iff.mpr ⟨x₁, y₂, hzx, rfl⟩)
          1 (FreeMonoid.of y₁) (by
            rw [(isMonic_and_leadingWord_commutator_degLex (k := k) hzx).2, one_mul, hwf]
            exact degLexOrder_triple_of_lex (List.Lex.cons (List.Lex.rel hyx₂)))
      have ht2 : TrivialModLT hlt (commutatorSetX k X) w
          (single (FreeMonoid.of y₂) (1 : k) * c_xy * single 1 (1 : k)) :=
        trivialModLT_of_gen hlt (mem_commutatorSetX_iff.mpr ⟨x₁, y₁, hyx₁, rfl⟩)
          (FreeMonoid.of y₂) 1 (by
            rw [(isMonic_and_leadingWord_commutator_degLex (k := k) hyx₁).2, mul_one, hwf,
              ← mul_assoc]
            exact degLexOrder_triple_of_lex (List.Lex.rel hzx))
      have ht3 : TrivialModLT hlt (commutatorSetX k X) w
          (single (FreeMonoid.of y₁) (1 : k) * c_xz * single 1 (1 : k)) :=
        trivialModLT_of_gen hlt (mem_commutatorSetX_iff.mpr ⟨x₁, y₂, hzx, rfl⟩)
          (FreeMonoid.of y₁) 1 (by
            rw [(isMonic_and_leadingWord_commutator_degLex (k := k) hzx).2, mul_one, hwf,
              ← mul_assoc]
            exact degLexOrder_triple_of_lex (List.Lex.rel hyx₁))
      have ht4 : TrivialModLT hlt (commutatorSetX k X) w
          (single 1 (1 : k) * c_yz * single (FreeMonoid.of x₁) (1 : k)) :=
        trivialModLT_of_gen hlt (mem_commutatorSetX_iff.mpr ⟨y₁, y₂, hyx₂, rfl⟩)
          1 (FreeMonoid.of x₁) (by
            rw [(isMonic_and_leadingWord_commutator_degLex (k := k) hyx₂).2, one_mul, hwf]
            exact degLexOrder_triple_of_lex (List.Lex.rel hyx₁))
      have hsum :
          c_xy * single (FreeMonoid.of y₂) (1 : k) - single (FreeMonoid.of x₁) (1 : k) * c_yz =
          (single 1 (1 : k) * c_xz * single (FreeMonoid.of y₁) (1 : k) +
            single (FreeMonoid.of y₂) (1 : k) * c_xy * single 1 (1 : k)) -
          (single (FreeMonoid.of y₁) (1 : k) * c_xz * single 1 (1 : k) +
            single 1 (1 : k) * c_yz * single (FreeMonoid.of x₁) (1 : k)) := by
        simp only [c_xy, c_yz, c_xz, ← one_def, one_mul, mul_one, mul_sub, sub_mul,
          single_mul_single, mul_assoc]
        abel
      rw [hsum]
      exact (ht1.add ht2).sub (ht3.add ht4)

/-- **Example 4.2 (tensor Gröbner–Shirshov basis)**: `embedLeftAlgHom '' commutatorSetX k X` is a
tensor Gröbner–Shirshov basis in `k[X* × Y*]` under
`prodMonomialOrder (degLexOrder X) (degLexOrder Y)`. -/
theorem isTensorGroebnerShirshovBasis_commutatorSetX_tensor
    [Nontrivial k] [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y] :
    IsTensorGroebnerShirshovBasis
      (isMonomialOrder_prod (isMonomialOrder_degLexOrder X) (isMonomialOrder_degLexOrder Y))
      (embedLeftAlgHom (Y := Y) '' commutatorSetX k X) := by
  have hempty : IsAssocGroebnerShirshovBasis (isMonomialOrder_degLexOrder Y)
      (∅ : Set (MonoidAlgebra k (FreeMonoid Y))) :=
    (isAssocGroebnerShirshovBasis_iff _ _).mpr ⟨fun _ hs ↦ hs.elim, fun _ hf ↦ hf.elim⟩
  simpa using isTensorGroebnerShirshovBasis_union_degLex
    (isAssocGroebnerShirshovBasis_commutatorSetX_degLex (k := k) (X := X)) hempty

private lemma quot_commutatorSetX_single_eq_of_perm [LinearOrder X] {l₁ l₂ : List X}
    (h : l₁.Perm l₂) :
    (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.mkₐ k
        (single (FreeMonoid.ofList l₁) (1 : k)) =
      (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.mkₐ k
        (single (FreeMonoid.ofList l₂) (1 : k)) := by
  set mk := (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.mkₐ k
  have hgen : ∀ x y : X,
      mk (single (FreeMonoid.of x * FreeMonoid.of y) (1 : k)) =
        mk (single (FreeMonoid.of y * FreeMonoid.of x) (1 : k)) := by
    intro x y
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · rw [← sub_eq_zero, ← map_sub, ringCon_mkₐ_eq_zero_iff]
      exact TwoSidedIdeal.subset_span (mem_commutatorSetX_iff.mpr ⟨x, y, hyx, rfl⟩)
    · rfl
    · symm; rw [← sub_eq_zero, ← map_sub, ringCon_mkₐ_eq_zero_iff]
      exact TwoSidedIdeal.subset_span (mem_commutatorSetX_iff.mpr ⟨y, x, hxy, rfl⟩)
  induction h with
  | nil => rfl
  | cons x _ ih =>
    have hmul : ∀ l : List X,
        mk (single (FreeMonoid.ofList (x :: l)) (1 : k)) =
          mk (single (FreeMonoid.of x) (1 : k)) * mk (single (FreeMonoid.ofList l) (1 : k)) :=
      fun l ↦ by rw [FreeMonoid.ofList_cons, ← map_mul, single_mul_single, one_mul]
    rw [hmul, hmul, ih]
  | swap x y l =>
    have h1 : FreeMonoid.ofList (y :: x :: l) =
        (FreeMonoid.of y * FreeMonoid.of x) * FreeMonoid.ofList l := by
      rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons, mul_assoc]
    have h2 : FreeMonoid.ofList (x :: y :: l) =
        (FreeMonoid.of x * FreeMonoid.of y) * FreeMonoid.ofList l := by
      rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons, mul_assoc]
    have hmul : ∀ u v : FreeMonoid X,
        mk (single (u * v) (1 : k)) = mk (single u (1 : k)) * mk (single v (1 : k)) := fun u v ↦ by
      rw [← map_mul, single_mul_single, one_mul]
    rw [h1, h2, hmul (FreeMonoid.of y * FreeMonoid.of x) _,
      hmul (FreeMonoid.of x * FreeMonoid.of y) _, hgen y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma quot_commutatorSetX_single_eq_delta [LinearOrder X] (u : FreeMonoid X) :
    (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.mkₐ k (single u (1 : k)) =
      (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.mkₐ k
        (single (deltaWord (gammaWord u)) (1 : k)) := by
  have hperm : u.toList.Perm (deltaWord (gammaWord u)).toList :=
    perm_iff_gammaWord_eq.mpr (by simp)
  simpa [FreeMonoid.ofList_toList] using quot_commutatorSetX_single_eq_of_perm (k := k) hperm

/-- **Example 4.2**: canonical `k`-algebra isomorphism between the polynomial ring
`MvPolynomial X k` and `k[X*] ⧸ Id(commutatorSetX k X)`. -/
def mvPolynomialAlgEquivQuotCommutatorSetX [LinearOrder X] :
    MvPolynomial X k ≃ₐ[k] (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.Quotient :=
  let Q := (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.Quotient
  let mk := (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.mkₐ k
  let toFun : MvPolynomial X k →ₐ[k] Q :=
    { toFun := fun f ↦ mk (deltaLinMap f)
      map_one' := by
        change mk (deltaLinMap (MvPolynomial.monomial 0 (1 : k))) = 1
        rw [deltaLinMap_monomial, deltaWord_zero, ← one_def, map_one]
      map_mul' := fun f g ↦ by
        induction f using MvPolynomial.induction_on' with
        | monomial d₁ c₁ =>
          induction g using MvPolynomial.induction_on' with
          | monomial d₂ c₂ =>
            rw [MvPolynomial.monomial_mul_monomial, deltaLinMap_monomial, deltaLinMap_monomial,
              deltaLinMap_monomial, ← map_mul, single_mul_single]
            have hsc : ∀ w : FreeMonoid X, single w (c₁ * c₂) = (c₁ * c₂) • single w (1 : k) :=
              fun w ↦ by rw [smul_single, smul_eq_mul, mul_one]
            rw [hsc, hsc, map_smul, map_smul]; congr 1
            have hq := quot_commutatorSetX_single_eq_delta (k := k) (deltaWord d₁ * deltaWord d₂)
            rw [gammaWord_mul, gammaWord_deltaWord, gammaWord_deltaWord] at hq
            exact hq.symm
          | add p q ihp ihq =>
            rw [mul_add, map_add, map_add, map_add, map_add, mul_add, ihp, ihq]
        | add p q ihp ihq =>
          rw [add_mul, map_add, map_add, map_add, map_add, add_mul, ihp, ihq]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun f g ↦ by rw [map_add, map_add]
      commutes' := fun r ↦ by
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_apply, deltaLinMap_monomial, deltaWord_zero]
        have h : single (1 : FreeMonoid X) r = algebraMap k (MonoidAlgebra k (FreeMonoid X)) r :=
          (Algebra.algebraMap_eq_smul_one (R := k) (A := MonoidAlgebra k (FreeMonoid X)) r).symm ▸
            by rw [one_def, smul_single, smul_eq_mul, mul_one]
        rw [h, AlgHom.commutes] }
  let invFun : Q →ₐ[k] MvPolynomial X k :=
    (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.liftₐ (gammaAlgHom (k := k) (X := X))
      (liftₐ_span_of_eq_zero (gammaAlgHom (k := k) (X := X)) fun _ hs ↦
        gammaAlgHom_eq_zero_of_mem_commutatorSetX hs)
  AlgEquiv.ofAlgHom toFun invFun
    (by
      apply RingCon.Quotient.hom_extₐ; apply AlgHom.ext; intro f
      induction f using MonoidAlgebra.induction_on with
      | of u =>
        rw [MonoidAlgebra.of_apply]
        change mk (deltaLinMap (gammaAlgHom (single u (1 : k)))) = mk (single u (1 : k))
        rw [gammaAlgHom_single, deltaLinMap_monomial]
        exact (quot_commutatorSetX_single_eq_delta (k := k) u).symm
      | add p q ihp ihq => simp only [map_add, ihp, ihq]
      | smul c p ihp => simp only [map_smul, ihp])
    (by apply AlgHom.ext; intro f; exact gammaAlgHom_deltaLinMap f)

/-- Evaluating `mvPolynomialAlgEquivQuotCommutatorSetX` on a polynomial variable `MvPolynomial.X x`.
-/
@[simp]
lemma mvPolynomialAlgEquivQuotCommutatorSetX_X [LinearOrder X] (x : X) :
    mvPolynomialAlgEquivQuotCommutatorSetX (MvPolynomial.X x : MvPolynomial X k) =
      (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.mkₐ k
        (single (FreeMonoid.of x) (1 : k)) := by
  change (TwoSidedIdeal.span (commutatorSetX k X)).ringCon.mkₐ k
    (deltaLinMap (MvPolynomial.monomial (Finsupp.single x 1) (1 : k))) = _
  rw [deltaLinMap_monomial, deltaWord_single_one]

/-- Evaluating `(mvPolynomialAlgEquivQuotCommutatorSetX).symm` on quotient classes. -/
lemma mvPolynomialAlgEquivQuotCommutatorSetX_symm_mk [LinearOrder X]
    (f : MonoidAlgebra k (FreeMonoid X)) :
    (mvPolynomialAlgEquivQuotCommutatorSetX (k := k) (X := X)).symm
      ((TwoSidedIdeal.span (commutatorSetX k X)).ringCon.mkₐ k f) = gammaAlgHom f := by
  simp [mvPolynomialAlgEquivQuotCommutatorSetX]

private def monoidAlgebraEquivQuotEmpty {M : Type*} [Monoid M] :
    MonoidAlgebra k M ≃ₐ[k]
      (TwoSidedIdeal.span (∅ : Set (MonoidAlgebra k M))).ringCon.Quotient :=
  AlgEquiv.ofAlgHom
    ((TwoSidedIdeal.span (∅ : Set (MonoidAlgebra k M))).ringCon.mkₐ k)
    ((TwoSidedIdeal.span (∅ : Set (MonoidAlgebra k M))).ringCon.liftₐ (AlgHom.id k _)
      (liftₐ_span_of_eq_zero _ fun _ h ↦ h.elim))
    (by apply RingCon.Quotient.hom_extₐ; rfl)
    (by rfl)

/-- **Example 4.2**: canonical `k`-algebra isomorphism
`k[X] ⊗ k⟨Y⟩ ≃ k[X* × Y*] ⧸ Id(embedLeftAlgHom '' commutatorSetX k X)`. -/
def mvPolynomialTensorFreeAlgebraAlgEquiv [LinearOrder X] :
    (MvPolynomial X k ⊗[k] FreeAlgebra k Y) ≃ₐ[k]
      (TwoSidedIdeal.span (embedLeftAlgHom (Y := Y) '' commutatorSetX k X)).ringCon.Quotient :=
  let S₀ : Set (MonoidAlgebra k (FreeMonoid Y)) := ∅
  have hunion :
      (embedLeftAlgHom (k := k) (X := X) (Y := Y) '' commutatorSetX k X ∪
        embedRightAlgHom '' S₀) =
      embedLeftAlgHom (Y := Y) '' commutatorSetX k X := by
    simp [S₀]
  ((Algebra.TensorProduct.congr
      (mvPolynomialAlgEquivQuotCommutatorSetX (k := k) (X := X))
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid.trans
        (monoidAlgebraEquivQuotEmpty (k := k) (M := FreeMonoid Y)))).trans
    (quotientTensorQuotientAlgEquiv (commutatorSetX k X) S₀)).trans
    (algEquivQuotientOfEq hunion)

/-- **Example 4.2**: presentation isomorphism
`k[X] ⊗ k⟨Y⟩ ≃ (k⟨X ⊕ Y⟩ ⧸ Id(T)) ⧸ Id(S)` obtained by composing
`mvPolynomialTensorFreeAlgebraAlgEquiv` with `freeAlgebraSumQuotEquivMonoidAlgebra`. -/
def mvPolynomialTensorFreeAlgebraSumAlgEquiv [LinearOrder X] :
    (MvPolynomial X k ⊗[k] FreeAlgebra k Y) ≃ₐ[k]
      (TwoSidedIdeal.span
        ((freeAlgebraSumQuotEquivMonoidAlgebra (k := k) (X := X) (Y := Y)).symm ''
          (embedLeftAlgHom (Y := Y) '' commutatorSetX k X))).ringCon.Quotient :=
  let eSum := freeAlgebraSumQuotEquivMonoidAlgebra (k := k) (X := X) (Y := Y)
  let S := embedLeftAlgHom (k := k) (X := X) (Y := Y) '' commutatorSetX k X
  AlgEquiv.trans (mvPolynomialTensorFreeAlgebraAlgEquiv (k := k) (X := X) (Y := Y))
    (algEquivQuotientOfAlgEquiv eSum S).symm

end Example42

end Papers.arxiv_0804_2115

end
