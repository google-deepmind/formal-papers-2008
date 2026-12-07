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

public import PaperLib.RingTheory.Groebner.WordReduction
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.Abel

/-!
# Monomial Orders, Leading Words, and Normal Words for Tensor Products of Free Algebras

This module establishes the algebraic carriers, monomial-order framework, leading-word API, and
normal-word isomorphism for `FreeAlgebra k X ⊗[k] FreeAlgebra k Y` in Sections 2 and 3 of Bokut,
Chen, and Chen (`arXiv:0804.2115v2`).

## Main declarations

- `Papers.arxiv_0804_2115.IsMonomialOrder`: strict well-order on a monoid `M` compatible with
  left and right multiplication (`u < v → w₁ * u * w₂ < w₁ * v * w₂`).
- `Papers.arxiv_0804_2115.prodMonomialOrder`, `Papers.arxiv_0804_2115.revProdMonomialOrder`,
  `Papers.arxiv_0804_2115.degLexOrder`: product monomial orders on `M₁ × M₂` and the
  length-lexicographic monomial order on `FreeMonoid X`.
- `Papers.arxiv_0804_2115.monoidLeadingWord`, `Papers.arxiv_0804_2115.monoidLeadingCoeff`,
  `Papers.arxiv_0804_2115.IsMonic`, `Papers.arxiv_0804_2115.monoidTail`: leading word,
  leading coefficient, monicity, and lower-order tail in `MonoidAlgebra k M`.
- `Papers.arxiv_0804_2115.leadingWord_mul_left_mul_right`: invariance of the leading word of a
  monic element under two-sided monomial multiplication (`\overline{u f v} = u \bar{f} v`).
- `Papers.arxiv_0804_2115.tensorAlgEquivMonoidAlgebra`,
  `Papers.arxiv_0804_2115.commutatorSet`,
  `Papers.arxiv_0804_2115.freeAlgebraSumQuotEquivTensor`: canonical `k`-algebra isomorphisms
  identifying `FreeAlgebra k X ⊗[k] FreeAlgebra k Y`,
  `MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)`, and the quotient of `FreeAlgebra k (X ⊕ Y)` by
  the cross-commutator two-sided ideal.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0804.2115v2`):

- Section 2 (`main.tex`, lines 204–221): `IsMonomialOrder`, `degLexOrder`, `monoidLeadingWord`,
  `monoidLeadingCoeff`, `IsMonic`.
- Section 3 (`main.tex`, lines 274–320): `tensorAlgEquivMonoidAlgebra`, `commutatorSet`,
  `freeAlgebraSumQuotEquivTensor`, `prodMonomialOrder`, and Lemma 3.1
  (`leadingWord_mul_left_mul_right`).
-/

public section

noncomputable section

namespace Papers.arxiv_0804_2115

open scoped TensorProduct

section MonomialOrder

/-- A strict relation `lt` on a monoid `M` is a *monomial order* if it is a strict total
well-order compatible with left and right multiplication: `u < v → w₁ * u * w₂ < w₁ * v * w₂`. -/
structure IsMonomialOrder {M : Type*} [Monoid M] (lt : M → M → Prop) : Prop where
  /-- `lt` is irreflexive. -/
  irrefl : ∀ a : M, ¬ lt a a
  /-- `lt` is transitive. -/
  trans : ∀ {a b c : M}, lt a b → lt b c → lt a c
  /-- `lt` is trichotomous. -/
  trichotomous : ∀ a b : M, lt a b ∨ a = b ∨ lt b a
  /-- `lt` is well-founded (no infinite descending chains). -/
  wf : WellFounded lt
  /-- `lt` is compatible with two-sided multiplication. -/
  mul_lt_mul_both : ∀ {a b : M}, lt a b → ∀ c d : M, lt (c * a * d) (c * b * d)

variable {M : Type*} [Monoid M]

/-- Asymmetry of a monomial order. -/
lemma IsMonomialOrder.asymm {lt : M → M → Prop} (h : IsMonomialOrder lt) {a b : M}
    (hab : lt a b) : ¬ lt b a :=
  fun hba ↦ h.irrefl a (h.trans hab hba)

/-- Left multiplication preserves a monomial order. -/
lemma IsMonomialOrder.mul_lt_mul_left {lt : M → M → Prop} (h : IsMonomialOrder lt)
    {a b : M} (hab : lt a b) (c : M) : lt (c * a) (c * b) := by
  simpa using h.mul_lt_mul_both hab c 1

/-- Right multiplication preserves a monomial order. -/
lemma IsMonomialOrder.mul_lt_mul_right {lt : M → M → Prop} (h : IsMonomialOrder lt)
    {a b : M} (hab : lt a b) (d : M) : lt (a * d) (b * d) := by
  simpa using h.mul_lt_mul_both hab 1 d

/-- Weak two-sided multiplication monotonicity for a monomial order. -/
lemma IsMonomialOrder.mul_le_mul_both {lt : M → M → Prop} (h : IsMonomialOrder lt)
    {a b : M} (hab : lt a b ∨ a = b) (c d : M) :
    lt (c * a * d) (c * b * d) ∨ c * a * d = c * b * d := by
  rcases hab with hlt | rfl
  · exact Or.inl (h.mul_lt_mul_both hlt c d)
  · exact Or.inr rfl

/-- Strict inequality on the left and weak inequality on the right combine under multiplication. -/
lemma IsMonomialOrder.mul_lt_mul_of_lt_of_le {lt : M → M → Prop} (h : IsMonomialOrder lt)
    {a₁ b₁ a₂ b₂ : M} (h₁ : lt a₁ b₁) (h₂ : lt a₂ b₂ ∨ a₂ = b₂) :
    lt (a₁ * a₂) (b₁ * b₂) := by
  rcases h₂ with h₂ | rfl
  · exact h.trans (h.mul_lt_mul_right h₁ a₂) (h.mul_lt_mul_left h₂ b₁)
  · exact h.mul_lt_mul_right h₁ a₂

/-- Weak inequality on the left and strict inequality on the right combine under multiplication. -/
lemma IsMonomialOrder.mul_lt_mul_of_le_of_lt {lt : M → M → Prop} (h : IsMonomialOrder lt)
    {a₁ b₁ a₂ b₂ : M} (h₁ : lt a₁ b₁ ∨ a₁ = b₁) (h₂ : lt a₂ b₂) :
    lt (a₁ * a₂) (b₁ * b₂) := by
  rcases h₁ with h₁ | rfl
  · exact h.trans (h.mul_lt_mul_right h₁ a₂) (h.mul_lt_mul_left h₂ b₁)
  · exact h.mul_lt_mul_left h₂ a₁

/-- In any monomial order on a monoid `M`, the identity `1` is the minimum element:
no element satisfies `lt u 1`. -/
lemma IsMonomialOrder.not_lt_one {lt : M → M → Prop} (h : IsMonomialOrder lt) (u : M) :
    ¬ lt u 1 := by
  intro hu
  have hchain : ∀ n : ℕ, lt (u ^ (n + 1)) (u ^ n) := by
    intro n
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      have h1 : u ^ (n + 1 + 1) = u ^ (n + 1) * u := pow_succ u (n + 1)
      have h2 : u ^ (n + 1) = u ^ n * u := pow_succ u n
      rw [h1]
      conv_rhs => rw [h2]
      exact h.mul_lt_mul_right ih u
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ :=
    h.wf.has_min (Set.range fun n : ℕ ↦ u ^ n) ⟨u ^ 0, 0, rfl⟩
  exact hmin (u ^ (n + 1)) ⟨n + 1, rfl⟩ (hchain n)

/-- In any monomial order on a monoid `M`, every element satisfies `1 ≤ u`. -/
lemma IsMonomialOrder.one_le {lt : M → M → Prop} (h : IsMonomialOrder lt) (u : M) :
    lt 1 u ∨ 1 = u := by
  rcases h.trichotomous 1 u with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · exact absurd hgt (h.not_lt_one u)

/-- Package a monomial order `lt` on `M` as a `LinearOrder M`. -/
@[instance_reducible]
def IsMonomialOrder.toLinearOrder {lt : M → M → Prop} (h : IsMonomialOrder lt) : LinearOrder M :=
  @linearOrderOfSTO M lt
    { irrefl := h.irrefl
      trans := fun _ _ _ ↦ h.trans
      trichotomous := fun a b h1 h2 ↦ by
        rcases h.trichotomous a b with hlt | heq | hgt
        · exact absurd hlt h1
        · exact heq
        · exact absurd hgt h2 }
    (Classical.decRel _)

/-- If `lt` is a monomial order on `M`, then `WellFoundedLT M` holds for `h.toLinearOrder`. -/
lemma IsMonomialOrder.toWellFoundedLT {lt : M → M → Prop} (h : IsMonomialOrder lt) :
    @WellFoundedLT M h.toLinearOrder.toLT := by
  let _ := h.toLinearOrder
  exact ⟨h.wf.apply⟩

/-- Lexicographic product order on `M₁ × M₂` comparing the first coordinate under `lt₁` and
breaking ties with the second coordinate under `lt₂`. -/
def prodMonomialOrder {M₁ M₂ : Type*} (lt₁ : M₁ → M₁ → Prop) (lt₂ : M₂ → M₂ → Prop)
    (u v : M₁ × M₂) : Prop :=
  lt₁ u.1 v.1 ∨ (u.1 = v.1 ∧ lt₂ u.2 v.2)

/-- Characterization of `prodMonomialOrder`. -/
@[simp]
lemma prodMonomialOrder_iff {M₁ M₂ : Type*} (lt₁ : M₁ → M₁ → Prop) (lt₂ : M₂ → M₂ → Prop)
    (u v : M₁ × M₂) :
    prodMonomialOrder lt₁ lt₂ u v ↔ lt₁ u.1 v.1 ∨ (u.1 = v.1 ∧ lt₂ u.2 v.2) :=
  Iff.rfl

/-- Reverse lexicographic product order on `M₁ × M₂` comparing the second coordinate under `lt₂`
first and breaking ties with the first coordinate under `lt₁`. -/
def revProdMonomialOrder {M₁ M₂ : Type*} (lt₁ : M₁ → M₁ → Prop) (lt₂ : M₂ → M₂ → Prop)
    (u v : M₁ × M₂) : Prop :=
  lt₂ u.2 v.2 ∨ (u.2 = v.2 ∧ lt₁ u.1 v.1)

/-- Characterization of `revProdMonomialOrder`. -/
@[simp]
lemma revProdMonomialOrder_iff {M₁ M₂ : Type*} (lt₁ : M₁ → M₁ → Prop) (lt₂ : M₂ → M₂ → Prop)
    (u v : M₁ × M₂) :
    revProdMonomialOrder lt₁ lt₂ u v ↔ lt₂ u.2 v.2 ∨ (u.2 = v.2 ∧ lt₁ u.1 v.1) :=
  Iff.rfl

/-- The lexicographic product of two monomial orders is a monomial order on `M₁ × M₂`. -/
theorem isMonomialOrder_prod {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    {lt₁ : M₁ → M₁ → Prop} {lt₂ : M₂ → M₂ → Prop}
    (h₁ : IsMonomialOrder lt₁) (h₂ : IsMonomialOrder lt₂) :
    IsMonomialOrder (prodMonomialOrder lt₁ lt₂) where
  irrefl u hu := by
    rcases hu with h | ⟨_, h⟩
    · exact h₁.irrefl _ h
    · exact h₂.irrefl _ h
  trans {a b c} hab hbc := by
    rw [prodMonomialOrder_iff] at hab hbc ⊢
    rcases hab with h1 | ⟨he1, h2⟩ <;> rcases hbc with h1' | ⟨he1', h2'⟩
    · exact Or.inl (h₁.trans h1 h1')
    · rw [← he1']; exact Or.inl h1
    · rw [he1]; exact Or.inl h1'
    · exact Or.inr ⟨he1.trans he1', h₂.trans h2 h2'⟩
  trichotomous a b := by
    rcases h₁.trichotomous a.1 b.1 with h1 | he1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases h₂.trichotomous a.2 b.2 with h2 | he2 | h2
      · exact Or.inl (Or.inr ⟨he1, h2⟩)
      · exact Or.inr (Or.inl (Prod.ext he1 he2))
      · exact Or.inr (Or.inr (Or.inr ⟨he1.symm, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h1))
  wf := by
    refine WellFounded.intro fun ⟨a, b⟩ ↦ ?_
    induction a using h₁.wf.induction generalizing b with
    | h a iha =>
      induction b using h₂.wf.induction with
      | h b ihb =>
        refine Acc.intro (a, b) fun ⟨x, y⟩ hxy ↦ ?_
        rcases hxy with hx | ⟨rfl, hy⟩
        · exact iha x hx y
        · exact ihb y hy
  mul_lt_mul_both {a b} hab c d := by
    rw [prodMonomialOrder_iff] at hab ⊢
    rcases hab with h1 | ⟨he1, h2⟩
    · exact Or.inl (h₁.mul_lt_mul_both h1 c.1 d.1)
    · refine Or.inr ⟨?_, h₂.mul_lt_mul_both h2 c.2 d.2⟩
      simp [he1]

/-- The reverse lexicographic product of two monomial orders is a monomial order on `M₁ × M₂`. -/
theorem isMonomialOrder_revProd {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    {lt₁ : M₁ → M₁ → Prop} {lt₂ : M₂ → M₂ → Prop}
    (h₁ : IsMonomialOrder lt₁) (h₂ : IsMonomialOrder lt₂) :
    IsMonomialOrder (revProdMonomialOrder lt₁ lt₂) where
  irrefl u hu := by
    rcases hu with h | ⟨_, h⟩
    · exact h₂.irrefl _ h
    · exact h₁.irrefl _ h
  trans {a b c} hab hbc := by
    rw [revProdMonomialOrder_iff] at hab hbc ⊢
    rcases hab with h2 | ⟨he2, h1⟩ <;> rcases hbc with h2' | ⟨he2', h1'⟩
    · exact Or.inl (h₂.trans h2 h2')
    · rw [← he2']; exact Or.inl h2
    · rw [he2]; exact Or.inl h2'
    · exact Or.inr ⟨he2.trans he2', h₁.trans h1 h1'⟩
  trichotomous a b := by
    rcases h₂.trichotomous a.2 b.2 with h2 | he2 | h2
    · exact Or.inl (Or.inl h2)
    · rcases h₁.trichotomous a.1 b.1 with h1 | he1 | h1
      · exact Or.inl (Or.inr ⟨he2, h1⟩)
      · exact Or.inr (Or.inl (Prod.ext he1 he2))
      · exact Or.inr (Or.inr (Or.inr ⟨he2.symm, h1⟩))
    · exact Or.inr (Or.inr (Or.inl h2))
  wf := by
    refine WellFounded.intro fun ⟨a, b⟩ ↦ ?_
    induction b using h₂.wf.induction generalizing a with
    | h b ihb =>
      induction a using h₁.wf.induction with
      | h a iha =>
        refine Acc.intro (a, b) fun ⟨x, y⟩ hxy ↦ ?_
        rcases hxy with hy | ⟨rfl, hx⟩
        · exact ihb y hy x
        · exact iha x hx
  mul_lt_mul_both {a b} hab c d := by
    rw [revProdMonomialOrder_iff] at hab ⊢
    rcases hab with h2 | ⟨he2, h1⟩
    · exact Or.inl (h₂.mul_lt_mul_both h2 c.2 d.2)
    · refine Or.inr ⟨?_, h₁.mul_lt_mul_both h1 c.1 d.1⟩
      simp [he2]

/-- The length-lexicographic (`DegLex`) strict order on `FreeMonoid X` induced by a well-ordered
alphabet `X`. -/
def degLexOrder (X : Type*) [LinearOrder X] : FreeMonoid X → FreeMonoid X → Prop :=
  fun u v ↦ FreeMonoid.toDegLex u < FreeMonoid.toDegLex v

/-- Characterization of `degLexOrder`. -/
@[simp]
lemma degLexOrder_iff {X : Type*} [LinearOrder X] (u v : FreeMonoid X) :
    degLexOrder X u v ↔ FreeMonoid.toDegLex u < FreeMonoid.toDegLex v :=
  Iff.rfl

/-- For a well-ordered alphabet `X`, `degLexOrder X` is a monomial order on `FreeMonoid X`. -/
theorem isMonomialOrder_degLexOrder (X : Type*) [LinearOrder X] [WellFoundedLT X] :
    IsMonomialOrder (degLexOrder X) where
  irrefl _ := lt_irrefl _
  trans := lt_trans
  trichotomous a b := lt_trichotomy (FreeMonoid.toDegLex a) (FreeMonoid.toDegLex b)
  wf := InvImage.wf FreeMonoid.toDegLex wellFounded_lt
  mul_lt_mul_both hab c d :=
    FreeMonoid.DegLex.mul_lt_mul_both (FreeMonoid.toDegLex c) (FreeMonoid.toDegLex d) hab

end MonomialOrder

section LeadingWordSemiring

open MonoidAlgebra

variable {k M : Type*} [Semiring k] [Monoid M]

/-- The leading word $\bar{f} \in M$ of an element $f \in k[M]$ with respect to a monomial order
`hlt` on `M` (defaulting to `1` when `f = 0`). -/
def monoidLeadingWord {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (f : MonoidAlgebra k M) : M :=
  let _ := hlt.toLinearOrder
  if h : f.coeff.support.Nonempty then f.coeff.support.max' h else 1

/-- The leading coefficient of `f` with respect to `hlt`. -/
def monoidLeadingCoeff {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (f : MonoidAlgebra k M) : k :=
  f.coeff (monoidLeadingWord hlt f)

/-- Unfolding lemma for `monoidLeadingCoeff`. -/
lemma monoidLeadingCoeff_def {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (f : MonoidAlgebra k M) :
    monoidLeadingCoeff hlt f = f.coeff (monoidLeadingWord hlt f) := by
  rw [monoidLeadingCoeff]

/-- An element $f \in k[M]$ is *monic* with respect to `hlt` if $f \neq 0$ and its leading
coefficient is $1$. -/
def IsMonic {lt : M → M → Prop} (hlt : IsMonomialOrder lt) (f : MonoidAlgebra k M) : Prop :=
  f ≠ 0 ∧ monoidLeadingCoeff hlt f = 1

/-- Characterization of `IsMonic`. -/
@[simp]
lemma isMonic_iff {lt : M → M → Prop} (hlt : IsMonomialOrder lt) (f : MonoidAlgebra k M) :
    IsMonic hlt f ↔ f ≠ 0 ∧ monoidLeadingCoeff hlt f = 1 :=
  Iff.rfl

/-- For nonzero `f`, `monoidLeadingWord hlt f` lies in `f.coeff.support`. -/
lemma monoidLeadingWord_mem_support {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {f : MonoidAlgebra k M} (hf : f ≠ 0) :
    monoidLeadingWord hlt f ∈ f.coeff.support := by
  have hf' : f.coeff ≠ 0 := fun h ↦ hf (coeff_eq_zero.mp h)
  have hne : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf'
  let _ := hlt.toLinearOrder
  change (if h : f.coeff.support.Nonempty then f.coeff.support.max' h else 1) ∈ f.coeff.support
  rw [dite_eq_left hne]
  exact Finset.max'_mem _ hne

/-- Every word in `f.coeff.support` is `≤ monoidLeadingWord hlt f`. -/
lemma le_monoidLeadingWord_of_mem_support {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {f : MonoidAlgebra k M} {u : M} (hu : u ∈ f.coeff.support) :
    lt u (monoidLeadingWord hlt f) ∨ u = monoidLeadingWord hlt f := by
  have hne : f.coeff.support.Nonempty := ⟨u, hu⟩
  let _ := hlt.toLinearOrder
  have hle : u ≤ f.coeff.support.max' hne := Finset.le_max' f.coeff.support u hu
  have hlw : monoidLeadingWord hlt f = f.coeff.support.max' hne := by
    change (if h : f.coeff.support.Nonempty then f.coeff.support.max' h else 1) = _
    exact dite_eq_left hne
  rw [hlw]
  rcases lt_or_eq_of_le hle with hlt' | rfl
  · exact Or.inl hlt'
  · exact Or.inr rfl

/-- Characterization of `monoidLeadingWord`: if `w ∈ f.coeff.support` and every element of
`f.coeff.support` is `≤ w`, then `monoidLeadingWord hlt f = w`. -/
lemma monoidLeadingWord_eq_of_mem_support_of_forall_le {lt : M → M → Prop}
    (hlt : IsMonomialOrder lt) {f : MonoidAlgebra k M} {w : M}
    (hw : w ∈ f.coeff.support) (hle : ∀ u ∈ f.coeff.support, lt u w ∨ u = w) :
    monoidLeadingWord hlt f = w := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hw
  have h1 := hle _ (monoidLeadingWord_mem_support hlt hf)
  have h2 := le_monoidLeadingWord_of_mem_support hlt hw
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd (hlt.trans h1 h2) (hlt.irrefl _)
    · exact h2.symm
  · exact h1

/-- If `f ≠ 0` and every word in `f.coeff.support` is `≤ w`, then
`monoidLeadingWord hlt f ≤ w`. -/
lemma monoidLeadingWord_le_of_forall_mem_support {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {f : MonoidAlgebra k M} (hf : f ≠ 0) {w : M}
    (hw : ∀ u ∈ f.coeff.support, lt u w ∨ u = w) :
    lt (monoidLeadingWord hlt f) w ∨ monoidLeadingWord hlt f = w :=
  hw _ (monoidLeadingWord_mem_support hlt hf)

/-- If every word in `f.coeff.support` is strictly `< w`, then either `f = 0` or
`monoidLeadingWord hlt f < w`. -/
lemma eq_zero_or_monoidLeadingWord_lt_of_forall {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {f : MonoidAlgebra k M} {w : M} (hw : ∀ u ∈ f.coeff.support, lt u w) :
    f = 0 ∨ lt (monoidLeadingWord hlt f) w := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · exact Or.inr (hw _ (monoidLeadingWord_mem_support hlt hf))

/-- If `f ≠ 0`, its leading coefficient is nonzero. -/
lemma monoidLeadingCoeff_ne_zero {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {f : MonoidAlgebra k M} (hf : f ≠ 0) :
    monoidLeadingCoeff hlt f ≠ 0 :=
  Finsupp.mem_support_iff.mp (monoidLeadingWord_mem_support hlt hf)

/-- If `monoidLeadingCoeff hlt f ≠ 0`, then `f ≠ 0`. -/
lemma ne_zero_of_monoidLeadingCoeff_ne_zero {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {f : MonoidAlgebra k M} (hc : monoidLeadingCoeff hlt f ≠ 0) : f ≠ 0 := by
  rintro rfl
  simp [monoidLeadingCoeff] at hc

/-- The leading word of a nonzero single monomial `single u c` is `u`. -/
@[simp]
lemma monoidLeadingWord_single {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (u : M) {c : k} (hc : c ≠ 0) :
    monoidLeadingWord hlt (single u c) = u := by
  classical
  refine monoidLeadingWord_eq_of_mem_support_of_forall_le hlt ?_ ?_
  · rw [coeff_single, Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact hc
  · intro v hv
    rw [coeff_single] at hv
    exact Or.inr (Finset.mem_singleton.mp (Finsupp.support_single_subset hv))

/-- The leading coefficient of a nonzero single monomial `single u c` is `c`. -/
@[simp]
lemma monoidLeadingCoeff_single {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (u : M) {c : k} (hc : c ≠ 0) :
    monoidLeadingCoeff hlt (single u c) = c := by
  simp [monoidLeadingCoeff, monoidLeadingWord_single hlt u hc]

/-- `single u 1` is monic over any nontrivial semiring. -/
lemma isMonic_single [Nontrivial k] {lt : M → M → Prop} (hlt : IsMonomialOrder lt) (u : M) :
    IsMonic hlt (single u (1 : k)) := by
  refine ⟨?_, monoidLeadingCoeff_single hlt u one_ne_zero⟩
  intro h0
  have h1 : (single u (1 : k)).coeff u = (0 : MonoidAlgebra k M).coeff u := by
    rw [h0]
  simp at h1

private lemma single_mul_single_mul_single (u v w : M) (c : k) :
    single u (1 : k) * single v c * single w (1 : k) = single (u * v * w) c := by
  rw [single_mul_single, single_mul_single, one_mul, mul_one]

/-- Every element in the support of `single u 1 * f * single v 1` has the form `u * b * v` for
some `b ∈ f.coeff.support`. -/
lemma mem_support_single_mul_mul_single {f : MonoidAlgebra k M} {u v w : M}
    (hw : w ∈ (single u (1 : k) * f * single v (1 : k)).coeff.support) :
    ∃ b ∈ f.coeff.support, w = u * b * v := by
  classical
  have h1 := support_coeff_mul_single_subset (single u (1 : k) * f) 1 v hw
  rw [Finset.mem_image] at h1
  rcases h1 with ⟨x, hx, rfl⟩
  have h2 := support_coeff_single_mul_subset f 1 u hx
  rw [Finset.mem_image] at h2
  rcases h2 with ⟨b, hb, rfl⟩
  exact ⟨b, hb, rfl⟩

/-- Every element in the support of `single u 1 * f * single v 1` is `≤ u * f̄ * v`. -/
lemma support_single_mul_mul_single_le {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (f : MonoidAlgebra k M) (u v : M) {w : M}
    (hw : w ∈ (single u (1 : k) * f * single v (1 : k)).coeff.support) :
    lt w (u * monoidLeadingWord hlt f * v) ∨ w = u * monoidLeadingWord hlt f * v := by
  rcases mem_support_single_mul_mul_single hw with ⟨b, hb, rfl⟩
  exact hlt.mul_le_mul_both (le_monoidLeadingWord_of_mem_support hlt hb) u v

end LeadingWordSemiring

section LeadingWordRing

open MonoidAlgebra

variable {k M : Type*} [Ring k] [Monoid M]

/-- The tail $f - \mathrm{lc}(f) \bar{f}$ obtained by removing the leading term of $f$. -/
def monoidTail {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (f : MonoidAlgebra k M) : MonoidAlgebra k M :=
  f - single (monoidLeadingWord hlt f) (monoidLeadingCoeff hlt f)

/-- Unfolding lemma for `monoidTail`. -/
lemma monoidTail_def {lt : M → M → Prop} (hlt : IsMonomialOrder lt) (f : MonoidAlgebra k M) :
    monoidTail hlt f = f - single (monoidLeadingWord hlt f) (monoidLeadingCoeff hlt f) := by
  rw [monoidTail]

/-- Decomposition
`f = single (monoidLeadingWord hlt f) (monoidLeadingCoeff hlt f) + monoidTail hlt f`. -/
lemma eq_leadingTerm_add_monoidTail {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (f : MonoidAlgebra k M) :
    f = single (monoidLeadingWord hlt f) (monoidLeadingCoeff hlt f) + monoidTail hlt f := by
  simp [monoidTail]

/-- Every element in the support of `monoidTail hlt f` is strictly less than
`monoidLeadingWord hlt f`. -/
lemma lt_monoidLeadingWord_of_mem_support_tail {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (f : MonoidAlgebra k M) {u : M} (hu : u ∈ (monoidTail hlt f).coeff.support) :
    lt u (monoidLeadingWord hlt f) := by
  classical
  rw [Finsupp.mem_support_iff, monoidTail, coeff_sub, coeff_single, Finsupp.sub_apply] at hu
  have hsupp : u ∈ f.coeff.support := by
    by_contra hnot
    rw [Finsupp.notMem_support_iff] at hnot
    by_cases heq : u = monoidLeadingWord hlt f
    · subst heq
      exact hu (by simp [monoidLeadingCoeff, hnot])
    · rw [hnot, Finsupp.single_eq_of_ne heq, sub_self] at hu
      exact hu rfl
  rcases le_monoidLeadingWord_of_mem_support hlt hsupp with hlt' | rfl
  · exact hlt'
  · exact absurd (by simp [monoidLeadingCoeff]) hu

/-- Either `monoidTail hlt f = 0` or its leading word is strictly less than
`monoidLeadingWord hlt f`. -/
lemma monoidTail_eq_zero_or_leadingWord_lt {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (f : MonoidAlgebra k M) :
    monoidTail hlt f = 0 ∨
      lt (monoidLeadingWord hlt (monoidTail hlt f)) (monoidLeadingWord hlt f) :=
  eq_zero_or_monoidLeadingWord_lt_of_forall hlt fun _ hu ↦
    lt_monoidLeadingWord_of_mem_support_tail hlt f hu

/-- Subtracting an element with smaller support preserves monicity and leading word. -/
lemma isMonic_sub_of_forall_lt {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {f g : MonoidAlgebra k M} (hf : IsMonic hlt f)
    (hg : ∀ u ∈ g.coeff.support, lt u (monoidLeadingWord hlt f)) :
    IsMonic hlt (f - g) ∧ monoidLeadingWord hlt (f - g) = monoidLeadingWord hlt f := by
  classical
  have hgw : g.coeff (monoidLeadingWord hlt f) = 0 := by
    by_contra hne
    exact hlt.irrefl _ (hg _ (Finsupp.mem_support_iff.mpr hne))
  have hfgw : (f - g).coeff (monoidLeadingWord hlt f) = 1 := by
    rw [coeff_sub, Finsupp.sub_apply, hgw, sub_zero]
    exact hf.2
  have h10 : (1 : k) ≠ 0 := by
    rw [← hf.2]
    exact monoidLeadingCoeff_ne_zero hlt hf.1
  have hne0 : f - g ≠ 0 := by
    intro h0
    rw [h0, coeff_zero, Finsupp.zero_apply] at hfgw
    exact h10 hfgw.symm
  have hle : lt (monoidLeadingWord hlt (f - g)) (monoidLeadingWord hlt f) ∨
      monoidLeadingWord hlt (f - g) = monoidLeadingWord hlt f := by
    refine monoidLeadingWord_le_of_forall_mem_support hlt hne0 fun u hu ↦ ?_
    rw [coeff_sub] at hu
    have hsub := Finset.mem_union.mp (Finsupp.support_sub hu)
    rcases hsub with huf | hug
    · exact le_monoidLeadingWord_of_mem_support hlt huf
    · exact Or.inl (hg u hug)
  have hge : lt (monoidLeadingWord hlt f) (monoidLeadingWord hlt (f - g)) ∨
      monoidLeadingWord hlt f = monoidLeadingWord hlt (f - g) :=
    le_monoidLeadingWord_of_mem_support hlt
      (Finsupp.mem_support_iff.mpr (by rw [hfgw]; exact h10))
  have heq : monoidLeadingWord hlt (f - g) = monoidLeadingWord hlt f := by
    rcases hle with h1 | h1
    · rcases hge with h2 | h2
      · exact absurd (hlt.trans h1 h2) (hlt.irrefl _)
      · exact h2.symm
    · exact h1
  refine ⟨⟨hne0, ?_⟩, heq⟩
  rw [monoidLeadingCoeff, heq]
  exact hfgw

/-- If two monic elements have the same leading word `w`, then every word in the support of their
difference `f - g` is strictly less than `w`. -/
lemma support_sub_lt_of_isMonic {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {f g : MonoidAlgebra k M} {w : M} (hf : IsMonic hlt f) (hg : IsMonic hlt g)
    (hfw : monoidLeadingWord hlt f = w) (hgw : monoidLeadingWord hlt g = w) :
    ∀ u ∈ (f - g).coeff.support, lt u w := by
  classical
  have hdiff : f - g = monoidTail hlt f - monoidTail hlt g := by
    rw [monoidTail, monoidTail, hf.2, hg.2, hfw, hgw]
    abel
  intro u hu
  rw [hdiff, coeff_sub] at hu
  rcases Finset.mem_union.mp (Finsupp.support_sub hu) with huf | hug
  · rw [← hfw]
    exact lt_monoidLeadingWord_of_mem_support_tail hlt f huf
  · rw [← hgw]
    exact lt_monoidLeadingWord_of_mem_support_tail hlt g hug

/-- **Lemma 3.1**: For a monic element $f \in k[M]$ and any $u, v \in M$, the product
$u f v$ is monic with leading word $\overline{u f v} = u \bar{f} v$. -/
theorem leadingWord_mul_left_mul_right {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {f : MonoidAlgebra k M} (hf : IsMonic hlt f) (u v : M) :
    IsMonic hlt (single u (1 : k) * f * single v (1 : k)) ∧
      monoidLeadingWord hlt (single u (1 : k) * f * single v (1 : k)) =
        u * monoidLeadingWord hlt f * v := by
  have h10 : (1 : k) ≠ 0 := by
    rw [← hf.2]
    exact monoidLeadingCoeff_ne_zero hlt hf.1
  have : Nontrivial k := nontrivial_of_ne 1 0 h10
  have hdecomp : single u (1 : k) * f * single v (1 : k) =
      single (u * monoidLeadingWord hlt f * v) (1 : k) -
        (-(single u (1 : k) * monoidTail hlt f * single v (1 : k))) := by
    conv_lhs => rw [eq_leadingTerm_add_monoidTail hlt f, hf.2]
    rw [mul_add, add_mul, single_mul_single_mul_single, sub_neg_eq_add]
  rw [hdecomp]
  have hmon : IsMonic hlt (single (u * monoidLeadingWord hlt f * v) (1 : k)) :=
    isMonic_single hlt _
  have hlead : monoidLeadingWord hlt (single (u * monoidLeadingWord hlt f * v) (1 : k)) =
      u * monoidLeadingWord hlt f * v :=
    monoidLeadingWord_single hlt _ one_ne_zero
  have hsub := isMonic_sub_of_forall_lt hlt hmon
    (g := -(single u (1 : k) * monoidTail hlt f * single v (1 : k))) fun w hw ↦ ?_
  · rw [hlead] at hsub
    exact hsub
  · rw [hlead]
    rw [coeff_neg, Finsupp.support_neg] at hw
    rcases mem_support_single_mul_mul_single hw with ⟨b, hb, rfl⟩
    exact hlt.mul_lt_mul_both (lt_monoidLeadingWord_of_mem_support_tail hlt f hb) u v

end LeadingWordRing

section TensorNormalWords

variable {k X Y : Type*} [CommRing k]

/-- Canonical `k`-algebra isomorphism `MonoidAlgebra k M₁ ⊗[k] MonoidAlgebra k M₂ ≃ₐ[k]
MonoidAlgebra k (M₁ × M₂)`. -/
def monoidAlgebraTensorAlgEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] :
    (MonoidAlgebra k M₁ ⊗[k] MonoidAlgebra k M₂) ≃ₐ[k] MonoidAlgebra k (M₁ × M₂) :=
  AlgEquiv.ofLinearEquiv (MonoidAlgebra.tensorEquiv k)
    (by
      change MonoidAlgebra.tensorEquiv k
        ((MonoidAlgebra.single (1 : M₁) (1 : k)) ⊗ₜ[k] (MonoidAlgebra.single (1 : M₂) (1 : k))) =
        MonoidAlgebra.single ((1 : M₁), (1 : M₂)) (1 : k)
      rw [MonoidAlgebra.tensorEquiv_single_tmul_single, mul_one])
    (by
      intro x y
      induction x using TensorProduct.inductionOn with
      | tmul a₁ b₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul a₂ b₂ =>
          induction a₁ using MonoidAlgebra.induction_on with
          | of u₁ =>
            induction b₁ using MonoidAlgebra.induction_on with
            | of v₁ =>
              induction a₂ using MonoidAlgebra.induction_on with
              | of u₂ =>
                induction b₂ using MonoidAlgebra.induction_on with
                | of v₂ =>
                  simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.of_apply,
                    MonoidAlgebra.tensorEquiv_single_tmul_single,
                    MonoidAlgebra.single_mul_single]
                | add p q ihp ihq =>
                  simp only [TensorProduct.tmul_add, mul_add, map_add, ihp, ihq]
                | smul r p ihp =>
                  simp only [TensorProduct.tmul_smul, mul_smul_comm, map_smul, ihp]
              | add p q ihp ihq =>
                simp only [TensorProduct.add_tmul, mul_add, map_add, ihp, ihq]
              | smul r p ihp =>
                simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, mul_smul_comm,
                  map_smul, ihp]
            | add p q ihp ihq =>
              simp only [TensorProduct.tmul_add, add_mul, map_add, ihp, ihq]
            | smul r p ihp =>
              simp only [TensorProduct.tmul_smul, smul_mul_assoc, map_smul, ihp]
          | add p q ihp ihq =>
            simp only [TensorProduct.add_tmul, add_mul, map_add, ihp, ihq]
          | smul r p ihp =>
            simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_mul_assoc,
              map_smul, ihp]
        | add p q ihp ihq =>
          simp only [mul_add, map_add, ihp, ihq]
      | add p q ihp ihq =>
        simp only [add_mul, map_add, ihp, ihq])

/-- Evaluating `monoidAlgebraTensorAlgEquiv` on pure tensors of single monomials. -/
@[simp]
lemma monoidAlgebraTensorAlgEquiv_single_tmul_single {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (u : M₁) (r₁ : k) (v : M₂) (r₂ : k) :
    monoidAlgebraTensorAlgEquiv
      (MonoidAlgebra.single u r₁ ⊗ₜ[k] MonoidAlgebra.single v r₂) =
      MonoidAlgebra.single (u, v) (r₁ * r₂) :=
  MonoidAlgebra.tensorEquiv_single_tmul_single u r₁ v r₂

/-- Evaluating `monoidAlgebraTensorAlgEquiv.symm` on a single monomial `single (u, v) r`. -/
@[simp]
lemma monoidAlgebraTensorAlgEquiv_symm_single {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (uv : M₁ × M₂) (r : k) :
    (monoidAlgebraTensorAlgEquiv (k := k)).symm (MonoidAlgebra.single uv r) =
      MonoidAlgebra.single uv.1 r ⊗ₜ[k] MonoidAlgebra.single uv.2 1 :=
  MonoidAlgebra.tensorEquiv_symm_single_eq_tmul_single_one uv r

/-- Canonical `k`-algebra isomorphism from the tensor product `FreeAlgebra k X ⊗[k] FreeAlgebra k Y`
to the monoid algebra `MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)` of normal words $N = X^* Y^*$.
-/
def tensorAlgEquivMonoidAlgebra :
    (FreeAlgebra k X ⊗[k] FreeAlgebra k Y) ≃ₐ[k]
      MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) :=
  (Algebra.TensorProduct.congr
    FreeAlgebra.equivMonoidAlgebraFreeMonoid
    FreeAlgebra.equivMonoidAlgebraFreeMonoid).trans monoidAlgebraTensorAlgEquiv

/-- Evaluating `tensorAlgEquivMonoidAlgebra` on pure tensors of generators `ι x ⊗ₜ 1`. -/
@[simp]
lemma tensorAlgEquivMonoidAlgebra_ι_tmul_one (x : X) :
    tensorAlgEquivMonoidAlgebra (FreeAlgebra.ι k x ⊗ₜ[k] (1 : FreeAlgebra k Y)) =
      MonoidAlgebra.single (FreeMonoid.of x, (1 : FreeMonoid Y)) (1 : k) := by
  change monoidAlgebraTensorAlgEquiv
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι k x) ⊗ₜ[k]
      FreeAlgebra.equivMonoidAlgebraFreeMonoid (1 : FreeAlgebra k Y)) = _
  have hx : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι k x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : k) := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [hx, map_one]
  change monoidAlgebraTensorAlgEquiv
    (MonoidAlgebra.single (FreeMonoid.of x) (1 : k) ⊗ₜ[k]
      MonoidAlgebra.single (1 : FreeMonoid Y) (1 : k)) = _
  rw [monoidAlgebraTensorAlgEquiv_single_tmul_single, mul_one]

/-- Evaluating `tensorAlgEquivMonoidAlgebra` on pure tensors of generators `1 ⊗ₜ ι y`. -/
@[simp]
lemma tensorAlgEquivMonoidAlgebra_one_tmul_ι (y : Y) :
    tensorAlgEquivMonoidAlgebra ((1 : FreeAlgebra k X) ⊗ₜ[k] FreeAlgebra.ι k y) =
      MonoidAlgebra.single ((1 : FreeMonoid X), FreeMonoid.of y) (1 : k) := by
  change monoidAlgebraTensorAlgEquiv
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (1 : FreeAlgebra k X) ⊗ₜ[k]
      FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι k y)) = _
  have hy : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι k y) =
      MonoidAlgebra.single (FreeMonoid.of y) (1 : k) := by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [hy, map_one]
  change monoidAlgebraTensorAlgEquiv
    (MonoidAlgebra.single (1 : FreeMonoid X) (1 : k) ⊗ₜ[k]
      MonoidAlgebra.single (FreeMonoid.of y) (1 : k)) = _
  rw [monoidAlgebraTensorAlgEquiv_single_tmul_single, mul_one]

/-- Evaluating the inverse of `tensorAlgEquivMonoidAlgebra` on a normal word `single (u, v) 1`. -/
@[simp]
lemma tensorAlgEquivMonoidAlgebra_symm_single (u : FreeMonoid X) (v : FreeMonoid Y) :
    (tensorAlgEquivMonoidAlgebra (k := k)).symm (MonoidAlgebra.single (u, v) (1 : k)) =
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single u 1) ⊗ₜ[k]
        FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single v 1) := by
  simp [tensorAlgEquivMonoidAlgebra]

/-- The cross-commutator set
$T = \{y x - x y \mid x \in X, y \in Y\} \subset k\langle X \oplus Y \rangle$
presenting the tensor product $k\langle X\rangle \otimes_k k\langle Y\rangle$. -/
def commutatorSet : Set (FreeAlgebra k (X ⊕ Y)) :=
  {r | ∃ (x : X) (y : Y),
    r = FreeAlgebra.ι k (Sum.inr y) * FreeAlgebra.ι k (Sum.inl x) -
        FreeAlgebra.ι k (Sum.inl x) * FreeAlgebra.ι k (Sum.inr y)}

/-- Membership characterization for `commutatorSet`. -/
@[simp]
lemma mem_commutatorSet_iff {r : FreeAlgebra k (X ⊕ Y)} :
    r ∈ (commutatorSet (k := k) (X := X) (Y := Y)) ↔
      ∃ (x : X) (y : Y),
        r = FreeAlgebra.ι k (Sum.inr y) * FreeAlgebra.ι k (Sum.inl x) -
            FreeAlgebra.ι k (Sum.inl x) * FreeAlgebra.ι k (Sum.inr y) :=
  Iff.rfl

/-- Canonical `k`-algebra isomorphism between `FreeAlgebra k (X ⊕ Y) ⧸ TwoSidedIdeal.span T` and
`FreeAlgebra k X ⊗[k] FreeAlgebra k Y`. -/
def freeAlgebraSumQuotEquivTensor :
    (TwoSidedIdeal.span (commutatorSet (k := k) (X := X) (Y := Y))).ringCon.Quotient ≃ₐ[k]
      (FreeAlgebra k X ⊗[k] FreeAlgebra k Y) :=
  AlgEquiv.ofAlgHom
    (RingCon.liftₐ (TwoSidedIdeal.span (commutatorSet (k := k) (X := X) (Y := Y))).ringCon
      (FreeAlgebra.lift k (Sum.elim
        (fun x ↦ FreeAlgebra.ι k x ⊗ₜ[k] (1 : FreeAlgebra k Y))
        (fun y ↦ (1 : FreeAlgebra k X) ⊗ₜ[k] FreeAlgebra.ι k y)))
      fun a b hab ↦ by
        rw [RingCon.ker_apply]
        rw [TwoSidedIdeal.rel_iff] at hab
        suffices h0 : ∀ z ∈ TwoSidedIdeal.span (commutatorSet (k := k) (X := X) (Y := Y)),
            FreeAlgebra.lift k (Sum.elim
              (fun x ↦ FreeAlgebra.ι k x ⊗ₜ[k] (1 : FreeAlgebra k Y))
              (fun y ↦ (1 : FreeAlgebra k X) ⊗ₜ[k] FreeAlgebra.ι k y)) z = 0 by
          rw [← sub_eq_zero]
          change FreeAlgebra.lift k _ a - FreeAlgebra.lift k _ b = 0
          rw [← map_sub]
          exact h0 _ hab
        intro z hz
        refine TwoSidedIdeal.span_induction
          (mem := fun r hr ↦ ?_)
          (zero := map_zero _)
          (add := fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
          (neg := fun u _ hu ↦ by rw [map_neg, hu, neg_zero])
          (left_absorb := fun c u _ hu ↦ by rw [map_mul, hu, mul_zero])
          (right_absorb := fun d u _ hu ↦ by rw [map_mul, hu, zero_mul]) hz
        rcases hr with ⟨x, y, rfl⟩
        simp [Algebra.TensorProduct.tmul_mul_tmul])
    (Algebra.TensorProduct.lift
      (AlgHom.comp ((TwoSidedIdeal.span (commutatorSet (k := k) (X := X) (Y := Y))).ringCon.mkₐ k)
        (FreeAlgebra.lift k (fun x ↦ FreeAlgebra.ι k (Sum.inl x))))
      (AlgHom.comp ((TwoSidedIdeal.span (commutatorSet (k := k) (X := X) (Y := Y))).ringCon.mkₐ k)
        (FreeAlgebra.lift k (fun y ↦ FreeAlgebra.ι k (Sum.inr y))))
      fun x y ↦ by
        simp only [AlgHom.coe_comp, Function.comp_apply]
        induction x using FreeAlgebra.induction with
        | grade0 r =>
          rw [AlgHom.commutes, AlgHom.commutes]
          exact Algebra.commutes r _
        | grade1 a =>
          induction y using FreeAlgebra.induction with
          | grade0 r =>
            rw [AlgHom.commutes, AlgHom.commutes]
            exact (Algebra.commutes r _).symm
          | grade1 b =>
            simp only [FreeAlgebra.lift_ι_apply, RingCon.mkₐ_apply, Commute, SemiconjBy]
            refine (Quotient.sound ?_).symm
            change (TwoSidedIdeal.span (commutatorSet (k := k) (X := X) (Y := Y))).ringCon
              (FreeAlgebra.ι k (Sum.inr b) * FreeAlgebra.ι k (Sum.inl a))
              (FreeAlgebra.ι k (Sum.inl a) * FreeAlgebra.ι k (Sum.inr b))
            rw [TwoSidedIdeal.rel_iff]
            exact TwoSidedIdeal.subset_span ⟨a, b, rfl⟩
          | mul u v hu hv =>
            rw [map_mul, map_mul]
            exact hu.mul_right hv
          | add u v hu hv =>
            rw [map_add, map_add]
            exact hu.add_right hv
        | mul a b ha hb =>
          rw [map_mul, map_mul]
          exact ha.mul_left hb
        | add a b ha hb =>
          rw [map_add, map_add]
          exact ha.add_left hb)
    (by
      ext x
      · simp
      · simp)
    (by
      apply RingCon.Quotient.hom_extₐ
      apply FreeAlgebra.hom_ext
      ext s
      rcases s with x | y <;> simp)

/-- Evaluating `freeAlgebraSumQuotEquivTensor` on left-summand generators `ι (Sum.inl x)`. -/
@[simp]
lemma freeAlgebraSumQuotEquivTensor_mk_inl (x : X) :
    freeAlgebraSumQuotEquivTensor
      (((FreeAlgebra.ι k (Sum.inl x) : FreeAlgebra k (X ⊕ Y)) :
        (TwoSidedIdeal.span (commutatorSet (k := k) (X := X) (Y := Y))).ringCon.Quotient)) =
      FreeAlgebra.ι k x ⊗ₜ[k] (1 : FreeAlgebra k Y) := by
  simp [freeAlgebraSumQuotEquivTensor]

/-- Evaluating `freeAlgebraSumQuotEquivTensor` on right-summand generators `ι (Sum.inr y)`. -/
@[simp]
lemma freeAlgebraSumQuotEquivTensor_mk_inr (y : Y) :
    freeAlgebraSumQuotEquivTensor
      (((FreeAlgebra.ι k (Sum.inr y) : FreeAlgebra k (X ⊕ Y)) :
        (TwoSidedIdeal.span (commutatorSet (k := k) (X := X) (Y := Y))).ringCon.Quotient)) =
      (1 : FreeAlgebra k X) ⊗ₜ[k] FreeAlgebra.ι k y := by
  simp [freeAlgebraSumQuotEquivTensor]

/-- Canonical `k`-algebra isomorphism from `FreeAlgebra k (X ⊕ Y) ⧸ TwoSidedIdeal.span T` directly
to `MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)`. -/
def freeAlgebraSumQuotEquivMonoidAlgebra :
    (TwoSidedIdeal.span (commutatorSet (k := k) (X := X) (Y := Y))).ringCon.Quotient ≃ₐ[k]
      MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) :=
  freeAlgebraSumQuotEquivTensor.trans tensorAlgEquivMonoidAlgebra

end TensorNormalWords

section TrivialModAndAssocGSB

open MonoidAlgebra

variable {k M : Type*} [CommRing k] [Monoid M]

/-- The `k`-submodule of `MonoidAlgebra k M` generated by two-sided monomial multiples
`single a 1 * s * single b 1` with `s ∈ S` and `a * s̄ * b < w`. This is the submodule of elements
trivial modulo `(S, w)`. -/
def trivialModLTSubmodule {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) (w : M) : Submodule k (MonoidAlgebra k M) :=
  Submodule.span k {q | ∃ s ∈ S, ∃ a b : M,
    lt (a * monoidLeadingWord hlt s * b) w ∧
    q = single a (1 : k) * s * single b (1 : k)}

/-- Unfolding lemma for `trivialModLTSubmodule`. -/
lemma trivialModLTSubmodule_def {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) (w : M) :
    trivialModLTSubmodule hlt S w =
      Submodule.span k {q | ∃ s ∈ S, ∃ a b : M,
        lt (a * monoidLeadingWord hlt s * b) w ∧
        q = single a (1 : k) * s * single b (1 : k)} := by
  rw [trivialModLTSubmodule]

/-- An element `p ∈ MonoidAlgebra k M` is *trivial modulo `(S, w)`* (`p ≡ 0 mod (S, w)`) if it is
a `k`-linear combination of elements `a * s * b` with `s ∈ S` and `a * s̄ * b < w`. -/
def TrivialModLT {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) (w : M) (p : MonoidAlgebra k M) : Prop :=
  p ∈ trivialModLTSubmodule hlt S w

/-- Characterization of `TrivialModLT`. -/
@[simp]
lemma trivialModLT_iff {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) (w : M) (p : MonoidAlgebra k M) :
    TrivialModLT hlt S w p ↔ p ∈ trivialModLTSubmodule hlt S w :=
  Iff.rfl

/-- `0` is trivial modulo `(S, w)`. -/
lemma trivialModLT_zero {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) (w : M) : TrivialModLT hlt S w 0 :=
  Submodule.zero_mem _

/-- Closure of `TrivialModLT` under addition. -/
lemma TrivialModLT.add {lt : M → M → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k M)} {w : M} {p q : MonoidAlgebra k M}
    (hp : TrivialModLT hlt S w p) (hq : TrivialModLT hlt S w q) :
    TrivialModLT hlt S w (p + q) :=
  Submodule.add_mem _ hp hq

/-- Closure of `TrivialModLT` under negation. -/
lemma TrivialModLT.neg {lt : M → M → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k M)} {w : M} {p : MonoidAlgebra k M}
    (hp : TrivialModLT hlt S w p) : TrivialModLT hlt S w (-p) :=
  Submodule.neg_mem _ hp

/-- Closure of `TrivialModLT` under subtraction. -/
lemma TrivialModLT.sub {lt : M → M → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k M)} {w : M} {p q : MonoidAlgebra k M}
    (hp : TrivialModLT hlt S w p) (hq : TrivialModLT hlt S w q) :
    TrivialModLT hlt S w (p - q) :=
  Submodule.sub_mem _ hp hq

/-- Closure of `TrivialModLT` under scalar multiplication. -/
lemma TrivialModLT.smul {lt : M → M → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k M)} {w : M} {p : MonoidAlgebra k M}
    (c : k) (hp : TrivialModLT hlt S w p) : TrivialModLT hlt S w (c • p) :=
  Submodule.smul_mem _ c hp

/-- Closure of `TrivialModLT` under finite sums. -/
lemma trivialModLT_sum {ι : Type*} {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) (w : M) (t : Finset ι) (f : ι → MonoidAlgebra k M)
    (hf : ∀ i ∈ t, TrivialModLT hlt S w (f i)) :
    TrivialModLT hlt S w (∑ i ∈ t, f i) :=
  Submodule.sum_mem _ hf

/-- A generator `single a 1 * s * single b 1` with `s ∈ S` and `a * s̄ * b < w` is trivial modulo
`(S, w)`. -/
lemma trivialModLT_of_gen {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    {S : Set (MonoidAlgebra k M)} {w : M} {s : MonoidAlgebra k M} (hs : s ∈ S) (a b : M)
    (hltw : lt (a * monoidLeadingWord hlt s * b) w) :
    TrivialModLT hlt S w (single a (1 : k) * s * single b (1 : k)) :=
  Submodule.subset_span ⟨s, hs, a, b, hltw, rfl⟩

/-- Monotonicity of `TrivialModLT` in the generating set `S` and word bound `w`. -/
lemma TrivialModLT.mono {lt : M → M → Prop} {hlt : IsMonomialOrder lt}
    {S S' : Set (MonoidAlgebra k M)} {w w' : M} {p : MonoidAlgebra k M}
    (hSS' : S ⊆ S') (hww' : lt w w' ∨ w = w') (hp : TrivialModLT hlt S w p) :
    TrivialModLT hlt S' w' p := by
  refine Submodule.span_mono ?_ hp
  rintro q ⟨s, hs, a, b, hltw, rfl⟩
  refine ⟨s, hSS' hs, a, b, ?_, rfl⟩
  rcases hww' with hlt' | rfl
  · exact hlt.trans hltw hlt'
  · exact hltw

/-- Two-sided monomial multiplication preserves `TrivialModLT`: if `p ≡ 0 mod (S, w)`, then
`u * p * v ≡ 0 mod (S, u * w * v)`. -/
lemma TrivialModLT.mul_left_right {lt : M → M → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k M)} {w : M} {p : MonoidAlgebra k M}
    (hp : TrivialModLT hlt S w p) (u v : M) :
    TrivialModLT hlt S (u * w * v) (single u (1 : k) * p * single v (1 : k)) := by
  refine Submodule.span_induction (p := fun x _ ↦
    TrivialModLT hlt S (u * w * v) (single u (1 : k) * x * single v (1 : k)))
    (mem := fun q hq ↦ ?_)
    (zero := by simp)
    (add := fun x y _ _ hx hy ↦ by
      rw [mul_add, add_mul]
      exact hx.add hy)
    (smul := fun c x _ hx ↦ by
      rw [mul_smul_comm, smul_mul_assoc]
      exact hx.smul c) hp
  rcases hq with ⟨s, hs, a, b, hltw, rfl⟩
  have hmul : single u (1 : k) * (single a (1 : k) * s * single b (1 : k)) * single v (1 : k) =
      single (u * a) (1 : k) * s * single (b * v) (1 : k) := by
    rw [← mul_assoc, ← mul_assoc, single_mul_single, one_mul, mul_assoc, mul_assoc,
      single_mul_single, one_mul, ← mul_assoc]
  rw [hmul]
  refine trivialModLT_of_gen hlt hs (u * a) (b * v) ?_
  have hassoc : u * a * monoidLeadingWord hlt s * (b * v) =
      u * (a * monoidLeadingWord hlt s * b) * v := by
    simp [mul_assoc]
  rw [hassoc]
  exact hlt.mul_lt_mul_both hltw u v

/-- Every element trivial modulo `(S, w)` belongs to the two-sided ideal generated by `S`. -/
lemma TrivialModLT.mem_twoSidedIdeal_span {lt : M → M → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k M)} {w : M} {p : MonoidAlgebra k M}
    (hp : TrivialModLT hlt S w p) :
    p ∈ TwoSidedIdeal.span S := by
  refine Submodule.span_induction (p := fun x _ ↦ x ∈ TwoSidedIdeal.span S)
    (mem := fun q hq ↦ ?_)
    (zero := TwoSidedIdeal.zero_mem _)
    (add := fun x y _ _ hx hy ↦ TwoSidedIdeal.add_mem _ hx hy)
    (smul := fun c x _ hx ↦ by
      rw [Algebra.smul_def]
      exact TwoSidedIdeal.mul_mem_left _ _ _ hx) hp
  rcases hq with ⟨s, hs, a, b, _, rfl⟩
  exact TwoSidedIdeal.mul_mem_right _ _ _
    (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span hs))

/-- Congruence modulo `(S, w)`: `p ≡ q mod (S, w)` iff `p - q ≡ 0 mod (S, w)`. -/
def EquivModLT {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) (w : M) (p q : MonoidAlgebra k M) : Prop :=
  TrivialModLT hlt S w (p - q)

/-- Characterization of `EquivModLT`. -/
@[simp]
lemma equivModLT_iff {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) (w : M) (p q : MonoidAlgebra k M) :
    EquivModLT hlt S w p q ↔ TrivialModLT hlt S w (p - q) :=
  Iff.rfl

/-- Reflexivity of `EquivModLT`. -/
lemma EquivModLT.refl {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) (w : M) (p : MonoidAlgebra k M) :
    EquivModLT hlt S w p p := by
  simp [EquivModLT]

/-- Symmetry of `EquivModLT`. -/
lemma EquivModLT.symm {lt : M → M → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k M)} {w : M} {p q : MonoidAlgebra k M}
    (h : EquivModLT hlt S w p q) : EquivModLT hlt S w q p := by
  rw [equivModLT_iff, ← neg_sub]
  exact h.neg

/-- Transitivity of `EquivModLT`. -/
lemma EquivModLT.trans {lt : M → M → Prop} {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k M)} {w : M} {p q r : MonoidAlgebra k M}
    (h₁ : EquivModLT hlt S w p q) (h₂ : EquivModLT hlt S w q r) :
    EquivModLT hlt S w p r := by
  rw [equivModLT_iff]
  have heq : p - r = (p - q) + (q - r) := by abel
  rw [heq]
  exact h₁.add h₂

/-- The set of `S`-irreducible words `Irr(S) = {w ∈ M | ∀ s ∈ S, ∀ a b, w ≠ a * s̄ * b}`. -/
def IrreducibleWords {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) : Set M :=
  {w | ∀ s ∈ S, ∀ a b : M, w ≠ a * monoidLeadingWord hlt s * b}

/-- Membership characterization for `IrreducibleWords`. -/
@[simp]
lemma mem_irreducibleWords_iff {lt : M → M → Prop} (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k M)) (w : M) :
    w ∈ IrreducibleWords hlt S ↔ ∀ s ∈ S, ∀ a b : M, w ≠ a * monoidLeadingWord hlt s * b :=
  Iff.rfl

/-- The two kinds of associative compositions `(f, g)_w` in `k⟨X⟩ ≃ k[X*]` (Section 2,
`main.tex`, lines 223–235): intersection (`w = f̄ b = a ḡ` with `|f̄| + |ḡ| > |w|`) and
inclusion (`w = f̄ = a ḡ b`). -/
inductive IsAssocComposition {X : Type*} {lt : FreeMonoid X → FreeMonoid X → Prop}
    (hlt : IsMonomialOrder lt)
    (f g : MonoidAlgebra k (FreeMonoid X)) :
    FreeMonoid X → MonoidAlgebra k (FreeMonoid X) → Prop
  | intersection (a b w : FreeMonoid X)
      (hwf : w = monoidLeadingWord hlt f * b)
      (hwg : w = a * monoidLeadingWord hlt g)
      (hoverlap : (monoidLeadingWord hlt f).toList.length +
        (monoidLeadingWord hlt g).toList.length > w.toList.length) :
      IsAssocComposition hlt f g w (f * single b (1 : k) - single a (1 : k) * g)
  | inclusion (a b : FreeMonoid X)
      (hw : monoidLeadingWord hlt f = a * monoidLeadingWord hlt g * b) :
      IsAssocComposition hlt f g (monoidLeadingWord hlt f)
        (f - single a (1 : k) * g * single b (1 : k))

/-- A subset `S ⊆ k[X*]` is a *Gröbner–Shirshov basis* in the free associative algebra `k⟨X⟩`
with respect to a monomial order `hlt` if every element of `S` is monic and every associative
composition of elements of `S` is trivial modulo `(S, w)`. -/
def IsAssocGroebnerShirshovBasis {X : Type*} {lt : FreeMonoid X → FreeMonoid X → Prop}
    (hlt : IsMonomialOrder lt) (S : Set (MonoidAlgebra k (FreeMonoid X))) : Prop :=
  (∀ s ∈ S, IsMonic hlt s) ∧
    ∀ f ∈ S, ∀ g ∈ S, ∀ w comp,
      IsAssocComposition hlt f g w comp → TrivialModLT hlt S w comp

/-- Characterization of `IsAssocGroebnerShirshovBasis`. -/
@[simp]
lemma isAssocGroebnerShirshovBasis_iff {X : Type*} {lt : FreeMonoid X → FreeMonoid X → Prop}
    (hlt : IsMonomialOrder lt) (S : Set (MonoidAlgebra k (FreeMonoid X))) :
    IsAssocGroebnerShirshovBasis hlt S ↔
      (∀ s ∈ S, IsMonic hlt s) ∧
        ∀ f ∈ S, ∀ g ∈ S, ∀ w comp,
          IsAssocComposition hlt f g w comp → TrivialModLT hlt S w comp :=
  Iff.rfl

end TrivialModAndAssocGSB

end Papers.arxiv_0804_2115

end
