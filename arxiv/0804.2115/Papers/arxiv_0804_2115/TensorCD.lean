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

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_0804_2115.TensorReduction

import Mathlib.Tactic.Abel

/-!
# Composition–Diamond Lemma for Tensor Products of Free Algebras

This module formalizes the core Composition–Diamond theory of Section 3 of Bokut, Chen, and Chen
(`arXiv:0804.2115v2`), establishing the Composition–Diamond Lemma for
`FreeAlgebra k X ⊗[k] FreeAlgebra k Y` over any monomial order on `FreeMonoid X × FreeMonoid Y`
(Theorem 3.4 and Remark 1), together with explicit irreducible-word bases on the quotient algebras.
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0804_2115.IsTensorComposition`: all twelve families (sixteen cases) of tensor
  compositions in `MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)`.
- `Papers.arxiv_0804_2115.isTensorComposition_lt`: every tensor composition `(f, g)_w` of monic
  elements satisfies `(f, g)_w = 0` or `\overline{(f, g)_w} < w`.
- `Papers.arxiv_0804_2115.IsTensorGroebnerShirshovBasis`: definition of a Gröbner–Shirshov
  basis in `k⟨X⟩ ⊗ k⟨Y⟩`.
- `Papers.arxiv_0804_2115.equivModLT_of_eq_mul_leadingWord`: Lemma 3.2,
  `a₁ s₁ b₁ ≡ a₂ s₂ b₂ mod (S, w)` whenever `a₁ s̄₁ b₁ = w = a₂ s̄₂ b₂`.
- `Papers.arxiv_0804_2115.tensor_composition_diamond_tfae`: Theorem 3.4 and Remark 1,
  the Composition–Diamond equivalence for `k⟨X⟩ ⊗ k⟨Y⟩` under any monomial order.
- `Papers.arxiv_0804_2115.basisQuotientOfTensorGSB`,
  `Papers.arxiv_0804_2115.algEquivQuotientOfAlgEquiv`,
  `Papers.arxiv_0804_2115.basisTensorQuotientOfTensorGSB`,
  `Papers.arxiv_0804_2115.basisSumQuotOfTensorGSB`: explicit `Module.Basis` of irreducible words
  on `k[X* × Y*] ⧸ Id(S)`, `(k⟨X⟩ ⊗ k⟨Y⟩) ⧸ Id(S)`, and `k⟨X ⊕ Y | T⟩ ⧸ Id(S)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0804.2115v2`):

- Section 3 (`main.tex`, lines 322–846): tensor compositions (`IsTensorComposition`,
  `isTensorComposition_lt`), Lemma 3.2 (`equivModLT_of_eq_mul_leadingWord`), Theorem 3.4
  (`tensor_composition_diamond_tfae`), and Remark 1.
-/

public section

noncomputable section

namespace Papers.arxiv_0804_2115

open MonoidAlgebra
open scoped TensorProduct

section TensorCompositions

variable {k X Y : Type*} [CommRing k]

/-- All twelve families (sixteen explicit formulas) of tensor compositions `(f, g)_w` in
`MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)` (`main.tex`, Section 3, lines 322–463):
- `1.1` `inclX₁`, `inclX₂` (`X`-inclusion only),
- `1.2` `inclY₁`, `inclY₂` (`Y`-inclusion only),
- `1.3` `inclXY` (`X, Y`-inclusion),
- `1.4` `skewInclXY` (`X, Y`-skew-inclusion),
- `2.1` `interX₁`, `interX₂` (`X`-intersection only),
- `2.2` `interY₁`, `interY₂` (`Y`-intersection only),
- `2.3` `interXY` (`X, Y`-intersection),
- `2.4` `skewInterXY` (`X, Y`-skew-intersection),
- `3.1` `inclXInterY₁`, `inclXInterY₂` (`X`-inclusion and `Y`-intersection),
- `3.2` `interXInclY₁`, `interXInclY₂` (`X`-intersection and `Y`-inclusion). -/
inductive IsTensorComposition
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    (hlt : IsMonomialOrder lt)
    (f g : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)) :
    (FreeMonoid X × FreeMonoid Y) →
      MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) → Prop
  | inclX₁ (a b : FreeMonoid X) (c : FreeMonoid Y)
      (hX : (monoidLeadingWord hlt f).1 = a * (monoidLeadingWord hlt g).1 * b) :
      IsTensorComposition hlt f g
        ((monoidLeadingWord hlt f).1,
          (monoidLeadingWord hlt f).2 * c * (monoidLeadingWord hlt g).2)
        (f * single (1, c * (monoidLeadingWord hlt g).2) (1 : k) -
          single (a, (monoidLeadingWord hlt f).2 * c) (1 : k) * g * single (b, 1) (1 : k))
  | inclX₂ (a b : FreeMonoid X) (c : FreeMonoid Y)
      (hX : (monoidLeadingWord hlt f).1 = a * (monoidLeadingWord hlt g).1 * b) :
      IsTensorComposition hlt f g
        ((monoidLeadingWord hlt f).1,
          (monoidLeadingWord hlt g).2 * c * (monoidLeadingWord hlt f).2)
        (single (1, (monoidLeadingWord hlt g).2 * c) (1 : k) * f -
          single (a, 1) (1 : k) * g * single (b, c * (monoidLeadingWord hlt f).2) (1 : k))
  | inclY₁ (a : FreeMonoid X) (c d : FreeMonoid Y)
      (hY : (monoidLeadingWord hlt f).2 = c * (monoidLeadingWord hlt g).2 * d) :
      IsTensorComposition hlt f g
        ((monoidLeadingWord hlt f).1 * a * (monoidLeadingWord hlt g).1,
          (monoidLeadingWord hlt f).2)
        (f * single (a * (monoidLeadingWord hlt g).1, 1) (1 : k) -
          single ((monoidLeadingWord hlt f).1 * a, c) (1 : k) * g * single (1, d) (1 : k))
  | inclY₂ (a : FreeMonoid X) (c d : FreeMonoid Y)
      (hY : (monoidLeadingWord hlt f).2 = c * (monoidLeadingWord hlt g).2 * d) :
      IsTensorComposition hlt f g
        ((monoidLeadingWord hlt g).1 * a * (monoidLeadingWord hlt f).1,
          (monoidLeadingWord hlt f).2)
        (single ((monoidLeadingWord hlt g).1 * a, 1) (1 : k) * f -
          single (1, c) (1 : k) * g * single (a * (monoidLeadingWord hlt f).1, d) (1 : k))
  | inclXY (a b : FreeMonoid X) (c d : FreeMonoid Y)
      (hX : (monoidLeadingWord hlt f).1 = a * (monoidLeadingWord hlt g).1 * b)
      (hY : (monoidLeadingWord hlt f).2 = c * (monoidLeadingWord hlt g).2 * d) :
      IsTensorComposition hlt f g
        ((monoidLeadingWord hlt f).1, (monoidLeadingWord hlt f).2)
        (f - single (a, c) (1 : k) * g * single (b, d) (1 : k))
  | skewInclXY (a b : FreeMonoid X) (c d : FreeMonoid Y)
      (hX : (monoidLeadingWord hlt f).1 = a * (monoidLeadingWord hlt g).1 * b)
      (hY : (monoidLeadingWord hlt g).2 = c * (monoidLeadingWord hlt f).2 * d) :
      IsTensorComposition hlt f g
        ((monoidLeadingWord hlt f).1, (monoidLeadingWord hlt g).2)
        (single (1, c) (1 : k) * f * single (1, d) (1 : k) -
          single (a, 1) (1 : k) * g * single (b, 1) (1 : k))
  | interX₁ (a b wX : FreeMonoid X) (c : FreeMonoid Y)
      (hXf : wX = (monoidLeadingWord hlt f).1 * a)
      (hXg : wX = b * (monoidLeadingWord hlt g).1)
      (hXov : (monoidLeadingWord hlt f).1.toList.length +
        (monoidLeadingWord hlt g).1.toList.length > wX.toList.length) :
      IsTensorComposition hlt f g
        (wX, (monoidLeadingWord hlt f).2 * c * (monoidLeadingWord hlt g).2)
        (f * single (a, c * (monoidLeadingWord hlt g).2) (1 : k) -
          single (b, (monoidLeadingWord hlt f).2 * c) (1 : k) * g)
  | interX₂ (a b wX : FreeMonoid X) (c : FreeMonoid Y)
      (hXf : wX = (monoidLeadingWord hlt f).1 * a)
      (hXg : wX = b * (monoidLeadingWord hlt g).1)
      (hXov : (monoidLeadingWord hlt f).1.toList.length +
        (monoidLeadingWord hlt g).1.toList.length > wX.toList.length) :
      IsTensorComposition hlt f g
        (wX, (monoidLeadingWord hlt g).2 * c * (monoidLeadingWord hlt f).2)
        (single (1, (monoidLeadingWord hlt g).2 * c) (1 : k) * f * single (a, 1) (1 : k) -
          single (b, 1) (1 : k) * g * single (1, c * (monoidLeadingWord hlt f).2) (1 : k))
  | interY₁ (a : FreeMonoid X) (c d wY : FreeMonoid Y)
      (hYf : wY = (monoidLeadingWord hlt f).2 * c)
      (hYg : wY = d * (monoidLeadingWord hlt g).2)
      (hYov : (monoidLeadingWord hlt f).2.toList.length +
        (monoidLeadingWord hlt g).2.toList.length > wY.toList.length) :
      IsTensorComposition hlt f g
        ((monoidLeadingWord hlt f).1 * a * (monoidLeadingWord hlt g).1, wY)
        (f * single (a * (monoidLeadingWord hlt g).1, c) (1 : k) -
          single ((monoidLeadingWord hlt f).1 * a, d) (1 : k) * g)
  | interY₂ (a : FreeMonoid X) (c d wY : FreeMonoid Y)
      (hYf : wY = (monoidLeadingWord hlt f).2 * c)
      (hYg : wY = d * (monoidLeadingWord hlt g).2)
      (hYov : (monoidLeadingWord hlt f).2.toList.length +
        (monoidLeadingWord hlt g).2.toList.length > wY.toList.length) :
      IsTensorComposition hlt f g
        ((monoidLeadingWord hlt g).1 * a * (monoidLeadingWord hlt f).1, wY)
        (single ((monoidLeadingWord hlt g).1 * a, 1) (1 : k) * f * single (1, c) (1 : k) -
          single (1, d) (1 : k) * g * single (a * (monoidLeadingWord hlt f).1, 1) (1 : k))
  | interXY (a b wX : FreeMonoid X) (c d wY : FreeMonoid Y)
      (hXf : wX = (monoidLeadingWord hlt f).1 * a)
      (hXg : wX = b * (monoidLeadingWord hlt g).1)
      (hXov : (monoidLeadingWord hlt f).1.toList.length +
        (monoidLeadingWord hlt g).1.toList.length > wX.toList.length)
      (hYf : wY = (monoidLeadingWord hlt f).2 * c)
      (hYg : wY = d * (monoidLeadingWord hlt g).2)
      (hYov : (monoidLeadingWord hlt f).2.toList.length +
        (monoidLeadingWord hlt g).2.toList.length > wY.toList.length) :
      IsTensorComposition hlt f g (wX, wY)
        (f * single (a, c) (1 : k) - single (b, d) (1 : k) * g)
  | skewInterXY (a b wX : FreeMonoid X) (c d wY : FreeMonoid Y)
      (hXf : wX = (monoidLeadingWord hlt f).1 * a)
      (hXg : wX = b * (monoidLeadingWord hlt g).1)
      (hXov : (monoidLeadingWord hlt f).1.toList.length +
        (monoidLeadingWord hlt g).1.toList.length > wX.toList.length)
      (hYf : wY = c * (monoidLeadingWord hlt f).2)
      (hYg : wY = (monoidLeadingWord hlt g).2 * d)
      (hYov : (monoidLeadingWord hlt f).2.toList.length +
        (monoidLeadingWord hlt g).2.toList.length > wY.toList.length) :
      IsTensorComposition hlt f g (wX, wY)
        (single (1, c) (1 : k) * f * single (a, 1) (1 : k) -
          single (b, 1) (1 : k) * g * single (1, d) (1 : k))
  | inclXInterY₁ (a b : FreeMonoid X) (c d wY : FreeMonoid Y)
      (hX : (monoidLeadingWord hlt f).1 = a * (monoidLeadingWord hlt g).1 * b)
      (hYf : wY = (monoidLeadingWord hlt f).2 * c)
      (hYg : wY = d * (monoidLeadingWord hlt g).2)
      (hYov : (monoidLeadingWord hlt f).2.toList.length +
        (monoidLeadingWord hlt g).2.toList.length > wY.toList.length) :
      IsTensorComposition hlt f g ((monoidLeadingWord hlt f).1, wY)
        (f * single (1, c) (1 : k) -
          single (a, d) (1 : k) * g * single (b, 1) (1 : k))
  | inclXInterY₂ (a b : FreeMonoid X) (c d wY : FreeMonoid Y)
      (hX : (monoidLeadingWord hlt f).1 = a * (monoidLeadingWord hlt g).1 * b)
      (hYf : wY = c * (monoidLeadingWord hlt f).2)
      (hYg : wY = (monoidLeadingWord hlt g).2 * d)
      (hYov : (monoidLeadingWord hlt f).2.toList.length +
        (monoidLeadingWord hlt g).2.toList.length > wY.toList.length) :
      IsTensorComposition hlt f g ((monoidLeadingWord hlt f).1, wY)
        (single (1, c) (1 : k) * f -
          single (a, 1) (1 : k) * g * single (b, d) (1 : k))
  | interXInclY₁ (a b wX : FreeMonoid X) (c d : FreeMonoid Y)
      (hXf : wX = (monoidLeadingWord hlt f).1 * a)
      (hXg : wX = b * (monoidLeadingWord hlt g).1)
      (hXov : (monoidLeadingWord hlt f).1.toList.length +
        (monoidLeadingWord hlt g).1.toList.length > wX.toList.length)
      (hY : (monoidLeadingWord hlt f).2 = c * (monoidLeadingWord hlt g).2 * d) :
      IsTensorComposition hlt f g (wX, (monoidLeadingWord hlt f).2)
        (f * single (a, 1) (1 : k) -
          single (b, c) (1 : k) * g * single (1, d) (1 : k))
  | interXInclY₂ (a b wX : FreeMonoid X) (c d : FreeMonoid Y)
      (hXf : wX = (monoidLeadingWord hlt f).1 * a)
      (hXg : wX = b * (monoidLeadingWord hlt g).1)
      (hXov : (monoidLeadingWord hlt f).1.toList.length +
        (monoidLeadingWord hlt g).1.toList.length > wX.toList.length)
      (hY : (monoidLeadingWord hlt g).2 = c * (monoidLeadingWord hlt f).2 * d) :
      IsTensorComposition hlt f g (wX, (monoidLeadingWord hlt g).2)
        (single (1, c) (1 : k) * f * single (a, d) (1 : k) -
          single (b, 1) (1 : k) * g)

private lemma single_one_one :
    single ((1 : FreeMonoid X), (1 : FreeMonoid Y)) (1 : k) = 1 :=
  (one_def (R := k) (M := FreeMonoid X × FreeMonoid Y)).symm

/-- Every tensor composition `comp` has the canonical two-sided difference form
`single u₁ 1 * f * single v₁ 1 - single u₂ 1 * g * single v₂ 1` with matching leading words `w`. -/
private lemma isTensorComposition_exists_form
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    (hlt : IsMonomialOrder lt)
    {f g comp : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)}
    {w : FreeMonoid X × FreeMonoid Y}
    (hcomp : IsTensorComposition hlt f g w comp) :
    ∃ u₁ v₁ u₂ v₂ : FreeMonoid X × FreeMonoid Y,
      comp = single u₁ (1 : k) * f * single v₁ (1 : k) -
        single u₂ (1 : k) * g * single v₂ (1 : k) ∧
      u₁ * monoidLeadingWord hlt f * v₁ = w ∧
      u₂ * monoidLeadingWord hlt g * v₂ = w := by
  cases hcomp with
  | inclX₁ a b c hX =>
    refine ⟨(1, 1), (1, c * (monoidLeadingWord hlt g).2),
      (a, (monoidLeadingWord hlt f).2 * c), (b, 1),
      by simp [single_one_one],
      Prod.ext (by simp) (by simp [mul_assoc]),
      Prod.ext (by simp [hX]) (by simp [mul_assoc])⟩
  | inclX₂ a b c hX =>
    refine ⟨(1, (monoidLeadingWord hlt g).2 * c), (1, 1),
      (a, 1), (b, c * (monoidLeadingWord hlt f).2),
      by simp [single_one_one],
      Prod.ext (by simp) (by simp [mul_assoc]),
      Prod.ext (by simp [hX]) (by simp [mul_assoc])⟩
  | inclY₁ a c d hY =>
    refine ⟨(1, 1), (a * (monoidLeadingWord hlt g).1, 1),
      ((monoidLeadingWord hlt f).1 * a, c), (1, d),
      by simp [single_one_one],
      Prod.ext (by simp [mul_assoc]) (by simp),
      Prod.ext (by simp [mul_assoc]) (by simp [hY])⟩
  | inclY₂ a c d hY =>
    refine ⟨((monoidLeadingWord hlt g).1 * a, 1), (1, 1),
      (1, c), (a * (monoidLeadingWord hlt f).1, d),
      by simp [single_one_one],
      Prod.ext (by simp [mul_assoc]) (by simp),
      Prod.ext (by simp [mul_assoc]) (by simp [hY])⟩
  | inclXY a b c d hX hY =>
    refine ⟨(1, 1), (1, 1), (a, c), (b, d),
      by simp [single_one_one],
      Prod.ext (by simp) (by simp),
      Prod.ext (by simp [hX]) (by simp [hY])⟩
  | skewInclXY a b c d hX hY =>
    refine ⟨(1, c), (1, d), (a, 1), (b, 1), rfl,
      Prod.ext (by simp) (by simp [hY]),
      Prod.ext (by simp [hX]) (by simp)⟩
  | interX₁ a b wX c hXf hXg _ =>
    refine ⟨(1, 1), (a, c * (monoidLeadingWord hlt g).2),
      (b, (monoidLeadingWord hlt f).2 * c), (1, 1),
      by simp [single_one_one],
      Prod.ext (by simp [hXf]) (by simp [mul_assoc]),
      Prod.ext (by simp [hXg]) (by simp [mul_assoc])⟩
  | interX₂ a b wX c hXf hXg _ =>
    refine ⟨(1, (monoidLeadingWord hlt g).2 * c), (a, 1),
      (b, 1), (1, c * (monoidLeadingWord hlt f).2), rfl,
      Prod.ext (by simp [hXf]) (by simp [mul_assoc]),
      Prod.ext (by simp [hXg]) (by simp [mul_assoc])⟩
  | interY₁ a c d wY hYf hYg _ =>
    refine ⟨(1, 1), (a * (monoidLeadingWord hlt g).1, c),
      ((monoidLeadingWord hlt f).1 * a, d), (1, 1),
      by simp [single_one_one],
      Prod.ext (by simp [mul_assoc]) (by simp [hYf]),
      Prod.ext (by simp [mul_assoc]) (by simp [hYg])⟩
  | interY₂ a c d wY hYf hYg _ =>
    refine ⟨((monoidLeadingWord hlt g).1 * a, 1), (1, c),
      (1, d), (a * (monoidLeadingWord hlt f).1, 1), rfl,
      Prod.ext (by simp [mul_assoc]) (by simp [hYf]),
      Prod.ext (by simp [mul_assoc]) (by simp [hYg])⟩
  | interXY a b wX c d wY hXf hXg _ hYf hYg _ =>
    refine ⟨(1, 1), (a, c), (b, d), (1, 1),
      by simp [single_one_one],
      Prod.ext (by simp [hXf]) (by simp [hYf]),
      Prod.ext (by simp [hXg]) (by simp [hYg])⟩
  | skewInterXY a b wX c d wY hXf hXg _ hYf hYg _ =>
    refine ⟨(1, c), (a, 1), (b, 1), (1, d), rfl,
      Prod.ext (by simp [hXf]) (by simp [hYf]),
      Prod.ext (by simp [hXg]) (by simp [hYg])⟩
  | inclXInterY₁ a b c d wY hX hYf hYg _ =>
    refine ⟨(1, 1), (1, c), (a, d), (b, 1),
      by simp [single_one_one],
      Prod.ext (by simp) (by simp [hYf]),
      Prod.ext (by simp [hX]) (by simp [hYg])⟩
  | inclXInterY₂ a b c d wY hX hYf hYg _ =>
    refine ⟨(1, c), (1, 1), (a, 1), (b, d),
      by simp [single_one_one],
      Prod.ext (by simp) (by simp [hYf]),
      Prod.ext (by simp [hX]) (by simp [hYg])⟩
  | interXInclY₁ a b wX c d hXf hXg _ hY =>
    refine ⟨(1, 1), (a, 1), (b, c), (1, d),
      by simp [single_one_one],
      Prod.ext (by simp [hXf]) (by simp),
      Prod.ext (by simp [hXg]) (by simp [hY])⟩
  | interXInclY₂ a b wX c d hXf hXg _ hY =>
    refine ⟨(1, c), (a, d), (b, 1), (1, 1),
      by simp [single_one_one],
      Prod.ext (by simp [hXf]) (by simp [hY]),
      Prod.ext (by simp [hXg]) (by simp)⟩

/-- Every word in the support of any tensor composition `(f, g)_w` of monic elements is strictly
less than `w` (`main.tex`, line 466). -/
theorem support_isTensorComposition_lt
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    (hlt : IsMonomialOrder lt)
    {f g comp : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)}
    {w : FreeMonoid X × FreeMonoid Y}
    (hf : IsMonic hlt f) (hg : IsMonic hlt g)
    (hcomp : IsTensorComposition hlt f g w comp) :
    ∀ u ∈ comp.coeff.support, lt u w := by
  obtain ⟨u₁, v₁, u₂, v₂, rfl, hw₁, hw₂⟩ := isTensorComposition_exists_form hlt hcomp
  exact support_sub_mul_lt hlt hf hg hw₁ hw₂

/-- For any tensor composition `(f, g)_w` of monic elements, either `(f, g)_w = 0` or
`\overline{(f, g)_w} < w` (`main.tex`, line 466). -/
theorem isTensorComposition_lt
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    (hlt : IsMonomialOrder lt)
    {f g comp : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)}
    {w : FreeMonoid X × FreeMonoid Y}
    (hf : IsMonic hlt f) (hg : IsMonic hlt g)
    (hcomp : IsTensorComposition hlt f g w comp) :
    comp = 0 ∨ lt (monoidLeadingWord hlt comp) w :=
  eq_zero_or_monoidLeadingWord_lt_of_forall hlt (support_isTensorComposition_lt hlt hf hg hcomp)

/-- Every tensor composition of elements in `S` belongs to `TwoSidedIdeal.span S`. -/
lemma IsTensorComposition.mem_twoSidedIdeal_span
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    {hlt : IsMonomialOrder lt} {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    {f g comp : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)}
    {w : FreeMonoid X × FreeMonoid Y}
    (hf : f ∈ S) (hg : g ∈ S) (hcomp : IsTensorComposition hlt f g w comp) :
    comp ∈ TwoSidedIdeal.span S := by
  obtain ⟨u₁, v₁, u₂, v₂, rfl, _, _⟩ := isTensorComposition_exists_form hlt hcomp
  exact TwoSidedIdeal.sub_mem _
    (TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span hf)))
    (TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span hg)))

/-- A subset `S ⊆ MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)` is a *Gröbner–Shirshov basis*
in `k⟨X⟩ ⊗ k⟨Y⟩` with respect to `hlt` if every element of `S` is monic and every tensor
composition of elements of `S` is trivial modulo `(S, w)` (`main.tex`, lines 487–489). -/
def IsTensorGroebnerShirshovBasis
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))) : Prop :=
  (∀ s ∈ S, IsMonic hlt s) ∧
    ∀ f ∈ S, ∀ g ∈ S, ∀ w comp,
      IsTensorComposition hlt f g w comp → TrivialModLT hlt S w comp

/-- Characterization of `IsTensorGroebnerShirshovBasis`. -/
@[simp]
lemma isTensorGroebnerShirshovBasis_iff
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    (hlt : IsMonomialOrder lt)
    (S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))) :
    IsTensorGroebnerShirshovBasis hlt S ↔
      (∀ s ∈ S, IsMonic hlt s) ∧
        ∀ f ∈ S, ∀ g ∈ S, ∀ w comp,
          IsTensorComposition hlt f g w comp → TrivialModLT hlt S w comp :=
  Iff.rfl

end TensorCompositions

section Lemma32

variable {k X Y : Type*} [CommRing k]

private lemma equivModLT_of_comp_eq
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    {hlt : IsMonomialOrder lt} {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    {w w₁ u v a₁ b₁ a₂ b₂ p₁ q₁ p₂ q₂ : FreeMonoid X × FreeMonoid Y}
    {s₁ s₂ comp : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)}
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

/-- Algebraic cancellation for the crossed-disjoint Case 4 subcase (`main.tex`, lines 729–755). -/
private lemma trivialModLT_crossed_disjoint
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    (hlt : IsMonomialOrder lt) {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    {s₁ s₂ : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hm₁ : IsMonic hlt s₁) (hm₂ : IsMonic hlt s₂)
    (a : FreeMonoid X) (c : FreeMonoid Y) :
    TrivialModLT hlt S
      ((monoidLeadingWord hlt s₁).1 * a * (monoidLeadingWord hlt s₂).1,
        (monoidLeadingWord hlt s₂).2 * c * (monoidLeadingWord hlt s₁).2)
      (single (1, (monoidLeadingWord hlt s₂).2 * c) (1 : k) * s₁ *
          single (a * (monoidLeadingWord hlt s₂).1, 1) (1 : k) -
        single ((monoidLeadingWord hlt s₁).1 * a, 1) (1 : k) * s₂ *
          single (1, c * (monoidLeadingWord hlt s₁).2) (1 : k)) := by
  set s₁X := (monoidLeadingWord hlt s₁).1
  set s₁Y := (monoidLeadingWord hlt s₁).2
  set s₂X := (monoidLeadingWord hlt s₂).1
  set s₂Y := (monoidLeadingWord hlt s₂).2
  set w₁ : FreeMonoid X × FreeMonoid Y := (s₁X * a * s₂X, s₂Y * c * s₁Y)
  set t₁ := monoidTail hlt s₁
  set t₂ := monoidTail hlt s₂
  have hs1_eq : s₁ = single (monoidLeadingWord hlt s₁) (1 : k) + t₁ := by
    have := eq_leadingTerm_add_monoidTail hlt s₁
    rwa [((isMonic_iff hlt s₁).mp hm₁).2] at this
  have hs2_eq : s₂ = single (monoidLeadingWord hlt s₂) (1 : k) + t₂ := by
    have := eq_leadingTerm_add_monoidTail hlt s₂
    rwa [((isMonic_iff hlt s₂).mp hm₂).2] at this
  set A := ∑ u ∈ t₁.coeff.support,
    t₁.coeff u • (single (u.1 * a, (1 : FreeMonoid Y)) (1 : k) * s₂ *
      single ((1 : FreeMonoid X), c * u.2) (1 : k))
  set B := ∑ v ∈ t₂.coeff.support,
    t₂.coeff v • (single ((1 : FreeMonoid X), v.2 * c) (1 : k) * s₁ *
      single (a * v.1, (1 : FreeMonoid Y)) (1 : k))
  have hA : TrivialModLT hlt S w₁ A := by
    refine trivialModLT_sum hlt S w₁ _ _ fun u hu ↦ ?_
    refine (trivialModLT_of_gen hlt hs₂ (u.1 * a, 1) (1, c * u.2) ?_).smul _
    have hlt1 := hlt.mul_lt_mul_both
      (lt_monoidLeadingWord_of_mem_support_tail hlt s₁ hu) (1, s₂Y * c) (a * s₂X, 1)
    convert hlt1 using 1
    · exact Prod.ext (by simp [s₂X, mul_assoc]) (by simp [s₂Y, mul_assoc])
    · exact Prod.ext (by simp [w₁, s₁X, s₂X, mul_assoc]) (by simp [w₁, s₁Y, s₂Y, mul_assoc])
  have hB : TrivialModLT hlt S w₁ B := by
    refine trivialModLT_sum hlt S w₁ _ _ fun v hv ↦ ?_
    refine (trivialModLT_of_gen hlt hs₁ (1, v.2 * c) (a * v.1, 1) ?_).smul _
    have hlt2 := hlt.mul_lt_mul_both
      (lt_monoidLeadingWord_of_mem_support_tail hlt s₂ hv) (s₁X * a, 1) (1, c * s₁Y)
    convert hlt2 using 1
    · exact Prod.ext (by simp [s₁X, mul_assoc]) (by simp [s₁Y, mul_assoc])
    · exact Prod.ext (by simp [w₁, s₁X, s₂X, mul_assoc]) (by simp [w₁, s₁Y, s₂Y, mul_assoc])
  have hAB : A - B =
      single (1, s₂Y * c) (1 : k) * s₁ * single (a * s₂X, 1) (1 : k) -
      single (s₁X * a, 1) (1 : k) * s₂ * single (1, c * s₁Y) (1 : k) := by
    have hA_exp : A =
        single (1, s₂Y * c) (1 : k) * t₁ * single (a * s₂X, 1) (1 : k) +
        ∑ u ∈ t₁.coeff.support, ∑ v ∈ t₂.coeff.support,
          single (u.1 * a * v.1, v.2 * c * u.2) (t₁.coeff u * t₂.coeff v) := by
      have h1 : A = ∑ u ∈ t₁.coeff.support,
          (single (1, s₂Y * c) (1 : k) * single u (t₁.coeff u) * single (a * s₂X, 1) (1 : k) +
          ∑ v ∈ t₂.coeff.support,
            single (u.1 * a * v.1, v.2 * c * u.2) (t₁.coeff u * t₂.coeff v)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        conv_lhs => rw [hs2_eq, mul_add, add_mul, smul_add]
        congr 1
        · simp only [single_mul_single, smul_single, smul_eq_mul, one_mul, mul_one]
          congr 1
          exact Prod.ext (by simp [s₂X, mul_assoc]) (by simp [s₂Y, mul_assoc])
        · conv_lhs => rw [← sum_single_coeff t₂]
          rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [single_mul_single, smul_single, smul_eq_mul, one_mul, mul_one]
          congr 1
          exact Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_single_coeff]
    have hB_exp : B =
        single (s₁X * a, 1) (1 : k) * t₂ * single (1, c * s₁Y) (1 : k) +
        ∑ u ∈ t₁.coeff.support, ∑ v ∈ t₂.coeff.support,
          single (u.1 * a * v.1, v.2 * c * u.2) (t₁.coeff u * t₂.coeff v) := by
      have h1 : B = ∑ v ∈ t₂.coeff.support,
          (single (s₁X * a, 1) (1 : k) * single v (t₂.coeff v) * single (1, c * s₁Y) (1 : k) +
          ∑ u ∈ t₁.coeff.support,
            single (u.1 * a * v.1, v.2 * c * u.2) (t₁.coeff u * t₂.coeff v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        conv_lhs => rw [hs1_eq, mul_add, add_mul, smul_add]
        congr 1
        · simp only [single_mul_single, smul_single, smul_eq_mul, one_mul, mul_one]
          congr 1
          exact Prod.ext (by simp [s₁X, mul_assoc]) (by simp [s₁Y, mul_assoc])
        · conv_lhs => rw [← sum_single_coeff t₁]
          rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [single_mul_single, smul_single, smul_eq_mul, one_mul, mul_comm]
          congr 1
          exact Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_single_coeff,
        Finset.sum_comm]
    have hlead_cancel :
        single (1, s₂Y * c) (1 : k) * single (monoidLeadingWord hlt s₁) (1 : k) *
          single (a * s₂X, 1) (1 : k) =
        single (s₁X * a, 1) (1 : k) * single (monoidLeadingWord hlt s₂) (1 : k) *
          single (1, c * s₁Y) (1 : k) := by
      simp only [single_mul_single, one_mul]
      congr 1
      exact Prod.ext (by simp [s₁X, s₂X, mul_assoc]) (by simp [s₁Y, s₂Y, mul_assoc])
    have hrhs :
        single (1, s₂Y * c) (1 : k) * s₁ * single (a * s₂X, 1) (1 : k) -
        single (s₁X * a, 1) (1 : k) * s₂ * single (1, c * s₁Y) (1 : k) =
        single (1, s₂Y * c) (1 : k) * t₁ * single (a * s₂X, 1) (1 : k) -
        single (s₁X * a, 1) (1 : k) * t₂ * single (1, c * s₁Y) (1 : k) := by
      have h1' : single (1, s₂Y * c) (1 : k) * s₁ * single (a * s₂X, 1) (1 : k) =
          single (1, s₂Y * c) (1 : k) * single (monoidLeadingWord hlt s₁) (1 : k) *
            single (a * s₂X, 1) (1 : k) +
          single (1, s₂Y * c) (1 : k) * t₁ * single (a * s₂X, 1) (1 : k) := by
        conv_lhs => rw [hs1_eq]
        rw [mul_add, add_mul]
      have h2' : single (s₁X * a, 1) (1 : k) * s₂ * single (1, c * s₁Y) (1 : k) =
          single (s₁X * a, 1) (1 : k) * single (monoidLeadingWord hlt s₂) (1 : k) *
            single (1, c * s₁Y) (1 : k) +
          single (s₁X * a, 1) (1 : k) * t₂ * single (1, c * s₁Y) (1 : k) := by
        conv_lhs => rw [hs2_eq]
        rw [mul_add, add_mul]
      rw [h1', h2', hlead_cancel]
      abel
    rw [hA_exp, hB_exp, hrhs]
    abel
  rw [← hAB]
  exact hA.sub hB

/-- Helper handling the 18 cases where the `X`-coordinate position is `disjointLeft`, `inclLeft`,
or `overlapLeft`. -/
private lemma equivModLT_of_pos_left
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    {hlt : IsMonomialOrder lt} {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    (hGSB : IsTensorGroebnerShirshovBasis hlt S)
    {s₁ s₂ : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    {a₁ b₁ a₂ b₂ w : FreeMonoid X × FreeMonoid Y}
    (hw₁ : a₁ * monoidLeadingWord hlt s₁ * b₁ = w)
    (hposX :
      (∃ a : FreeMonoid X, a₂.1 = a₁.1 * (monoidLeadingWord hlt s₁).1 * a ∧
        b₁.1 = a * (monoidLeadingWord hlt s₂).1 * b₂.1) ∨
      (∃ a b : FreeMonoid X, (monoidLeadingWord hlt s₁).1 = a * (monoidLeadingWord hlt s₂).1 * b ∧
        a₂.1 = a₁.1 * a ∧ b₂.1 = b * b₁.1) ∨
      (∃ a b : FreeMonoid X, (monoidLeadingWord hlt s₁).1 * a = b * (monoidLeadingWord hlt s₂).1 ∧
        (monoidLeadingWord hlt s₁).1.toList.length + (monoidLeadingWord hlt s₂).1.toList.length >
          ((monoidLeadingWord hlt s₁).1 * a).toList.length ∧
        a₂.1 = a₁.1 * b ∧ b₁.1 = a * b₂.1))
    (hposY : WordRelativePos a₁.2 (monoidLeadingWord hlt s₁).2 b₁.2
      a₂.2 (monoidLeadingWord hlt s₂).2 b₂.2) :
    EquivModLT hlt S w
      (single a₁ (1 : k) * s₁ * single b₁ (1 : k))
      (single a₂ (1 : k) * s₂ * single b₂ (1 : k)) := by
  have hm₁ := hGSB.1 s₁ hs₁
  have hm₂ := hGSB.1 s₂ hs₂
  have hcomp := hGSB.2
  rcases hposX with ⟨a, haX, hbX⟩ | ⟨a, b, hX, haX, hbX⟩ | ⟨a, b, hXeq, hXov, haX, hbX⟩
  · cases hposY with
    | disjointLeft c haY hbY =>
      refine equivModLT_of_comp_eq (trivialModLT_disjoint_mul hlt hs₁ hs₂ hm₁ hm₂ (a, c))
        (u := a₁) (v := b₂) (p₁ := (1, 1)) (q₁ := (a * (monoidLeadingWord hlt s₂).1,
          c * (monoidLeadingWord hlt s₂).2))
        (p₂ := ((monoidLeadingWord hlt s₁).1 * a, (monoidLeadingWord hlt s₁).2 * c)) (q₂ := (1, 1))
        (by simp [single_one_one]; rfl) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [hbY, mul_assoc])
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [hbY, mul_assoc])
      · exact Prod.ext (by simp [haX, mul_assoc]) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp) (by simp)
    | disjointRight c haY hbY =>
      refine equivModLT_of_comp_eq (trivialModLT_crossed_disjoint hlt hs₁ hs₂ hm₁ hm₂ a c)
        (u := (a₁.1, a₂.2)) (v := (b₂.1, b₁.2))
        (p₁ := (1, (monoidLeadingWord hlt s₂).2 * c))
        (q₁ := (a * (monoidLeadingWord hlt s₂).1, 1))
        (p₂ := ((monoidLeadingWord hlt s₁).1 * a, 1))
        (q₂ := (1, c * (monoidLeadingWord hlt s₁).2))
        rfl ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp [hbX, mul_assoc]) (by simp)
      · exact Prod.ext (by simp [haX, mul_assoc]) (by simp)
      · exact Prod.ext (by simp) (by simp [hbY, mul_assoc])
    | inclLeft c d hY haY hbY =>
      refine equivModLT_of_comp_eq (hcomp s₁ hs₁ s₂ hs₂ _ _ (.inclY₁ a c d hY))
        (u := a₁) (v := (b₂.1, b₁.2))
        (p₁ := (1, 1)) (q₁ := (a * (monoidLeadingWord hlt s₂).1, 1))
        (p₂ := ((monoidLeadingWord hlt s₁).1 * a, c)) (q₂ := (1, d))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp)
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp [hbX, mul_assoc]) (by simp)
      · exact Prod.ext (by simp [haX, mul_assoc]) (by simp [haY])
      · exact Prod.ext (by simp) (by simp [hbY])
    | inclRight c d hY haY hbY =>
      refine (equivModLT_of_comp_eq (hcomp s₂ hs₂ s₁ hs₁ _ _ (.inclY₂ a c d hY))
        (u := (a₁.1, a₂.2)) (v := b₂)
        (p₁ := ((monoidLeadingWord hlt s₁).1 * a, 1)) (q₁ := (1, 1))
        (p₂ := (1, c)) (q₂ := (a * (monoidLeadingWord hlt s₂).1, d))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_).symm
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [haY, hbY, hY, mul_assoc])
      · exact Prod.ext (by simp [haX, mul_assoc]) (by simp)
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp) (by simp [haY])
      · exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [hbY])
    | overlapLeft d c hYeq hYov haY hbY =>
      refine equivModLT_of_comp_eq (hcomp s₁ hs₁ s₂ hs₂ _ _ (.interY₁ a c d _ rfl hYeq hYov))
        (u := a₁) (v := b₂)
        (p₁ := (1, 1)) (q₁ := (a * (monoidLeadingWord hlt s₂).1, c))
        (p₂ := ((monoidLeadingWord hlt s₁).1 * a, d)) (q₂ := (1, 1))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [hbY, mul_assoc])
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [hbY])
      · exact Prod.ext (by simp [haX, mul_assoc]) (by simp [haY])
      · exact Prod.ext (by simp) (by simp)
    | overlapRight d c hYeq hYov haY hbY =>
      refine (equivModLT_of_comp_eq (hcomp s₂ hs₂ s₁ hs₁ _ _ (.interY₂ a c d _ rfl hYeq hYov))
        (u := (a₁.1, a₂.2)) (v := (b₂.1, b₁.2))
        (p₁ := ((monoidLeadingWord hlt s₁).1 * a, 1)) (q₁ := (1, c))
        (p₂ := (1, d)) (q₂ := (a * (monoidLeadingWord hlt s₂).1, 1))
        rfl ?_ ?_ ?_ ?_ ?_).symm
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [haY, hYeq, mul_assoc])
      · exact Prod.ext (by simp [haX, mul_assoc]) (by simp)
      · exact Prod.ext (by simp) (by simp [hbY])
      · exact Prod.ext (by simp) (by simp [haY])
      · exact Prod.ext (by simp [hbX, mul_assoc]) (by simp)
  · cases hposY with
    | disjointLeft c haY hbY =>
      refine equivModLT_of_comp_eq (hcomp s₁ hs₁ s₂ hs₂ _ _ (.inclX₁ a b c hX))
        (u := a₁) (v := (b₁.1, b₂.2))
        (p₁ := (1, 1)) (q₁ := (1, c * (monoidLeadingWord hlt s₂).2))
        (p₂ := (a, (monoidLeadingWord hlt s₁).2 * c)) (q₂ := (b, 1))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp) (by simp [hbY, mul_assoc])
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp) (by simp [hbY, mul_assoc])
      · exact Prod.ext (by simp [haX]) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp [hbX]) (by simp)
    | disjointRight c haY hbY =>
      refine equivModLT_of_comp_eq (hcomp s₁ hs₁ s₂ hs₂ _ _ (.inclX₂ a b c hX))
        (u := (a₁.1, a₂.2)) (v := b₁)
        (p₁ := (1, (monoidLeadingWord hlt s₂).2 * c)) (q₁ := (1, 1))
        (p₂ := (a, 1)) (q₂ := (b, c * (monoidLeadingWord hlt s₁).2))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp [haX]) (by simp)
      · exact Prod.ext (by simp [hbX]) (by simp [hbY, mul_assoc])
    | inclLeft c d hY haY hbY =>
      refine equivModLT_of_comp_eq (hcomp s₁ hs₁ s₂ hs₂ _ _ (.inclXY a b c d hX hY))
        (u := a₁) (v := b₁) (p₁ := (1, 1)) (q₁ := (1, 1)) (p₂ := (a, c)) (q₂ := (b, d))
        (by simp [single_one_one]) hw₁
        (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
        (Prod.ext (by simp [haX]) (by simp [haY])) (Prod.ext (by simp [hbX]) (by simp [hbY]))
    | inclRight c d hY haY hbY =>
      refine equivModLT_of_comp_eq (hcomp s₁ hs₁ s₂ hs₂ _ _ (.skewInclXY a b c d hX hY))
        (u := (a₁.1, a₂.2)) (v := (b₁.1, b₂.2))
        (p₁ := (1, c)) (q₁ := (1, d)) (p₂ := (a, 1)) (q₂ := (b, 1))
        rfl ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp) (by simp [haY, hbY, hY, mul_assoc])
      · exact Prod.ext (by simp) (by simp [haY])
      · exact Prod.ext (by simp) (by simp [hbY])
      · exact Prod.ext (by simp [haX]) (by simp)
      · exact Prod.ext (by simp [hbX]) (by simp)
    | overlapLeft d c hYeq hYov haY hbY =>
      refine equivModLT_of_comp_eq
        (hcomp s₁ hs₁ s₂ hs₂ _ _ (.inclXInterY₁ a b c d _ hX rfl hYeq hYov))
        (u := a₁) (v := (b₁.1, b₂.2))
        (p₁ := (1, 1)) (q₁ := (1, c)) (p₂ := (a, d)) (q₂ := (b, 1))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp) (by simp [hbY, mul_assoc])
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp) (by simp [hbY])
      · exact Prod.ext (by simp [haX]) (by simp [haY])
      · exact Prod.ext (by simp [hbX]) (by simp)
    | overlapRight c d hYeq hYov haY hbY =>
      refine equivModLT_of_comp_eq
        (hcomp s₁ hs₁ s₂ hs₂ _ _ (.inclXInterY₂ a b c d _ hX rfl hYeq.symm
          (by rw [add_comm, ← hYeq]; exact hYov)))
        (u := (a₁.1, a₂.2)) (v := b₁)
        (p₁ := (1, c)) (q₁ := (1, 1)) (p₂ := (a, 1)) (q₂ := (b, d))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp) (by simp [haY])
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp [haX]) (by simp)
      · exact Prod.ext (by simp [hbX]) (by simp [hbY])
  · cases hposY with
    | disjointLeft c haY hbY =>
      refine equivModLT_of_comp_eq (hcomp s₁ hs₁ s₂ hs₂ _ _ (.interX₁ a b _ c rfl hXeq hXov))
        (u := a₁) (v := b₂)
        (p₁ := (1, 1)) (q₁ := (a, c * (monoidLeadingWord hlt s₂).2))
        (p₂ := (b, (monoidLeadingWord hlt s₁).2 * c)) (q₂ := (1, 1))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [hbY, mul_assoc])
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp [hbX]) (by simp [hbY, mul_assoc])
      · exact Prod.ext (by simp [haX]) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp) (by simp)
    | disjointRight c haY hbY =>
      refine equivModLT_of_comp_eq (hcomp s₁ hs₁ s₂ hs₂ _ _ (.interX₂ a b _ c rfl hXeq hXov))
        (u := (a₁.1, a₂.2)) (v := (b₂.1, b₁.2))
        (p₁ := (1, (monoidLeadingWord hlt s₂).2 * c)) (q₁ := (a, 1))
        (p₂ := (b, 1)) (q₂ := (1, c * (monoidLeadingWord hlt s₁).2))
        rfl ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp [hbX]) (by simp)
      · exact Prod.ext (by simp [haX]) (by simp)
      · exact Prod.ext (by simp) (by simp [hbY, mul_assoc])
    | inclLeft c d hY haY hbY =>
      refine equivModLT_of_comp_eq
        (hcomp s₁ hs₁ s₂ hs₂ _ _ (.interXInclY₁ a b _ c d rfl hXeq hXov hY))
        (u := a₁) (v := (b₂.1, b₁.2))
        (p₁ := (1, 1)) (q₁ := (a, 1)) (p₂ := (b, c)) (q₂ := (1, d))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp)
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp [hbX]) (by simp)
      · exact Prod.ext (by simp [haX]) (by simp [haY])
      · exact Prod.ext (by simp) (by simp [hbY])
    | inclRight c d hY haY hbY =>
      refine equivModLT_of_comp_eq
        (hcomp s₁ hs₁ s₂ hs₂ _ _ (.interXInclY₂ a b _ c d rfl hXeq hXov hY))
        (u := (a₁.1, a₂.2)) (v := b₂)
        (p₁ := (1, c)) (q₁ := (a, d)) (p₂ := (b, 1)) (q₂ := (1, 1))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [haY, hbY, hY, mul_assoc])
      · exact Prod.ext (by simp) (by simp [haY])
      · exact Prod.ext (by simp [hbX]) (by simp [hbY])
      · exact Prod.ext (by simp [haX]) (by simp)
      · exact Prod.ext (by simp) (by simp)
    | overlapLeft d c hYeq hYov haY hbY =>
      refine equivModLT_of_comp_eq
        (hcomp s₁ hs₁ s₂ hs₂ _ _ (.interXY a b _ c d _ rfl hXeq hXov rfl hYeq hYov))
        (u := a₁) (v := b₂) (p₁ := (1, 1)) (q₁ := (a, c)) (p₂ := (b, d)) (q₂ := (1, 1))
        (by simp [single_one_one]) ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [hbY, mul_assoc])
      · exact Prod.ext (by simp) (by simp)
      · exact Prod.ext (by simp [hbX]) (by simp [hbY])
      · exact Prod.ext (by simp [haX]) (by simp [haY])
      · exact Prod.ext (by simp) (by simp)
    | overlapRight c d hYeq hYov haY hbY =>
      refine equivModLT_of_comp_eq
        (hcomp s₁ hs₁ s₂ hs₂ _ _ (.skewInterXY a b _ c d _ rfl hXeq hXov rfl hYeq.symm
          (by rw [add_comm, ← hYeq]; exact hYov)))
        (u := (a₁.1, a₂.2)) (v := (b₂.1, b₁.2))
        (p₁ := (1, c)) (q₁ := (a, 1)) (p₂ := (b, 1)) (q₂ := (1, d))
        rfl ?_ ?_ ?_ ?_ ?_
      · rw [← hw₁]; exact Prod.ext (by simp [hbX, mul_assoc]) (by simp [haY, mul_assoc])
      · exact Prod.ext (by simp) (by simp [haY])
      · exact Prod.ext (by simp [hbX]) (by simp)
      · exact Prod.ext (by simp [haX]) (by simp)
      · exact Prod.ext (by simp) (by simp [hbY])

/-- **Lemma 3.2**: If `S` is a tensor Gröbner–Shirshov basis and
`w = a₁ * s̄₁ * b₁ = a₂ * s̄₂ * b₂` for `s₁, s₂ ∈ S`, then `a₁ * s₁ * b₁ ≡ a₂ * s₂ * b₂ mod (S, w)`.
-/
theorem equivModLT_of_eq_mul_leadingWord
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    {hlt : IsMonomialOrder lt} {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    (hGSB : IsTensorGroebnerShirshovBasis hlt S)
    {s₁ s₂ : MonoidAlgebra k (FreeMonoid X × FreeMonoid Y)}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    {a₁ b₁ a₂ b₂ w : FreeMonoid X × FreeMonoid Y}
    (hw₁ : a₁ * monoidLeadingWord hlt s₁ * b₁ = w)
    (hw₂ : a₂ * monoidLeadingWord hlt s₂ * b₂ = w) :
    EquivModLT hlt S w
      (single a₁ (1 : k) * s₁ * single b₁ (1 : k))
      (single a₂ (1 : k) * s₂ * single b₂ (1 : k)) := by
  have heq : a₁ * monoidLeadingWord hlt s₁ * b₁ = a₂ * monoidLeadingWord hlt s₂ * b₂ :=
    hw₁.trans hw₂.symm
  have hX : a₁.1 * (monoidLeadingWord hlt s₁).1 * b₁.1 =
      a₂.1 * (monoidLeadingWord hlt s₂).1 * b₂.1 := congrArg Prod.fst heq
  have hY : a₁.2 * (monoidLeadingWord hlt s₁).2 * b₁.2 =
      a₂.2 * (monoidLeadingWord hlt s₂).2 * b₂.2 := congrArg Prod.snd heq
  cases wordRelativePos_of_eq hX with
  | disjointLeft a ha hb =>
    exact equivModLT_of_pos_left hGSB hs₁ hs₂ hw₁ (Or.inl ⟨a, ha, hb⟩) (wordRelativePos_of_eq hY)
  | inclLeft a b hu ha hb =>
    exact equivModLT_of_pos_left hGSB hs₁ hs₂ hw₁ (Or.inr (Or.inl ⟨a, b, hu, ha, hb⟩))
      (wordRelativePos_of_eq hY)
  | overlapLeft b a heqX hstrict ha hb =>
    exact equivModLT_of_pos_left hGSB hs₁ hs₂ hw₁ (Or.inr (Or.inr ⟨a, b, heqX, hstrict, ha, hb⟩))
      (wordRelativePos_of_eq hY)
  | disjointRight a ha hb =>
    exact (equivModLT_of_pos_left hGSB hs₂ hs₁ hw₂ (Or.inl ⟨a, ha, hb⟩)
      (wordRelativePos_of_eq hY.symm)).symm
  | inclRight a b hu ha hb =>
    exact (equivModLT_of_pos_left hGSB hs₂ hs₁ hw₂ (Or.inr (Or.inl ⟨a, b, hu, ha, hb⟩))
      (wordRelativePos_of_eq hY.symm)).symm
  | overlapRight b a heqX hstrict ha hb =>
    exact (equivModLT_of_pos_left hGSB hs₂ hs₁ hw₂ (Or.inr (Or.inr ⟨a, b, heqX, hstrict, ha, hb⟩))
      (wordRelativePos_of_eq hY.symm)).symm

end Lemma32

section TensorCDTheorem

variable {k X Y : Type*} [CommRing k]

/-- **Theorem 3.4 and Remark 1**: Composition–Diamond Lemma for the tensor product
of free algebras `k⟨X⟩ ⊗ k⟨Y⟩ ≃ k[X* × Y*]` with respect to an arbitrary monomial order `hlt` on
`FreeMonoid X × FreeMonoid Y`. -/
theorem tensor_composition_diamond_tfae
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    (hlt : IsMonomialOrder lt)
    {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    (hS : ∀ s ∈ S, IsMonic hlt s) :
    List.TFAE [
      IsTensorGroebnerShirshovBasis hlt S,
      ∀ f ∈ TwoSidedIdeal.span S, f ≠ 0 →
        ∃ s ∈ S, ∃ a b : FreeMonoid X × FreeMonoid Y,
          monoidLeadingWord hlt f = a * monoidLeadingWord hlt s * b,
      LinearIndependent k (fun u : IrreducibleWords hlt S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) ∧
      Submodule.span k (Set.range (fun u : IrreducibleWords hlt S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)))) = ⊤
    ] := by
  tfae_have 1 → 2 := fun hGSB f hf hf0 ↦
    exists_mul_leadingWord_of_equivModLT_pair hlt hS
      (fun s₁ hs₁ s₂ hs₂ a₁ b₁ a₂ b₂ w hw₁ hw₂ ↦
        equivModLT_of_eq_mul_leadingWord hGSB hs₁ hs₂ hw₁ hw₂) hf hf0
  tfae_have 2 → 3 := linearIndependent_and_span_of_leadingWord_mem hlt hS
  tfae_have 3 → 1 := by
    rintro ⟨hli, _⟩
    refine ⟨hS, fun f hf g hg w comp hcomp ↦ ?_⟩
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
      have hlt_comp : lt (monoidLeadingWord hlt comp) w :=
        (isTensorComposition_lt hlt (hS f hf) (hS g hg) hcomp).resolve_left h0
      rw [hcg, trivialModLT_iff, trivialModLTSubmodule_def]
      refine Submodule.span_mono ?_ hg'
      rintro q ⟨s, hs, a, b, hle, rfl⟩
      refine ⟨s, hs, a, b, ?_, rfl⟩
      rcases hle with h1 | h1
      · exact hlt.trans h1 hlt_comp
      · exact h1.symm ▸ hlt_comp
  tfae_finish

/-- Explicit `k`-basis of irreducible words for
`MonoidAlgebra k (FreeMonoid X × FreeMonoid Y) ⧸ Id(S)` when `S` is a tensor
Gröbner–Shirshov basis. -/
def basisQuotientOfTensorGSB
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    (hGSB : IsTensorGroebnerShirshovBasis hlt S) :
    Module.Basis (IrreducibleWords hlt S) k (TwoSidedIdeal.span S).ringCon.Quotient :=
  have h3 :
      LinearIndependent k (fun u : IrreducibleWords hlt S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k))) ∧
      Submodule.span k (Set.range (fun u : IrreducibleWords hlt S ↦
        (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)))) = ⊤ :=
    ((tensor_composition_diamond_tfae hlt hGSB.1).out 1 3).mp hGSB
  Module.Basis.mk h3.1 h3.2.ge

/-- Evaluation of `basisQuotientOfTensorGSB` on an irreducible word. -/
@[simp]
lemma basisQuotientOfTensorGSB_apply
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    (hGSB : IsTensorGroebnerShirshovBasis hlt S) (u : IrreducibleWords hlt S) :
    basisQuotientOfTensorGSB hGSB u =
      (TwoSidedIdeal.span S).ringCon.mkₐ k (single u.1 (1 : k)) := by
  simp [basisQuotientOfTensorGSB]

/-- Transporting a two-sided ideal quotient along a `k`-algebra isomorphism `e : A ≃ₐ[k] B`. -/
def algEquivQuotientOfAlgEquiv {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) (S : Set B) :
    (TwoSidedIdeal.span (e.symm '' S)).ringCon.Quotient ≃ₐ[k]
      (TwoSidedIdeal.span S).ringCon.Quotient :=
  AlgEquiv.ofAlgHom
    ((TwoSidedIdeal.span (e.symm '' S)).ringCon.liftₐ
      (((TwoSidedIdeal.span S).ringCon.mkₐ k).comp e.toAlgHom)
      fun a b hab ↦ by
        rw [TwoSidedIdeal.rel_iff] at hab
        rw [RingCon.ker_apply]
        change ((e a : B) : (TwoSidedIdeal.span S).ringCon.Quotient) =
          ((e b : B) : (TwoSidedIdeal.span S).ringCon.Quotient)
        rw [RingCon.eq, TwoSidedIdeal.rel_iff, ← map_sub]
        refine TwoSidedIdeal.span_induction
          (mem := fun r hr ↦ ?_)
          (zero := by rw [map_zero]; exact TwoSidedIdeal.zero_mem _)
          (add := fun _ _ _ _ hx hy ↦ by rw [map_add]; exact TwoSidedIdeal.add_mem _ hx hy)
          (neg := fun _ _ hx ↦ by rw [map_neg]; exact TwoSidedIdeal.neg_mem _ hx)
          (left_absorb := fun c _ _ hx ↦ by
            rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ hx)
          (right_absorb := fun d _ _ hx ↦ by
            rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hx) hab
        rcases hr with ⟨s, hs, rfl⟩
        rw [AlgEquiv.apply_symm_apply]
        exact TwoSidedIdeal.subset_span hs)
    ((TwoSidedIdeal.span S).ringCon.liftₐ
      (((TwoSidedIdeal.span (e.symm '' S)).ringCon.mkₐ k).comp e.symm.toAlgHom)
      fun a b hab ↦ by
        rw [TwoSidedIdeal.rel_iff] at hab
        rw [RingCon.ker_apply]
        change ((e.symm a : A) : (TwoSidedIdeal.span (e.symm '' S)).ringCon.Quotient) =
          ((e.symm b : A) : (TwoSidedIdeal.span (e.symm '' S)).ringCon.Quotient)
        rw [RingCon.eq, TwoSidedIdeal.rel_iff, ← map_sub]
        refine TwoSidedIdeal.span_induction
          (mem := fun s hs ↦ TwoSidedIdeal.subset_span ⟨s, hs, rfl⟩)
          (zero := by rw [map_zero]; exact TwoSidedIdeal.zero_mem _)
          (add := fun _ _ _ _ hx hy ↦ by rw [map_add]; exact TwoSidedIdeal.add_mem _ hx hy)
          (neg := fun _ _ hx ↦ by rw [map_neg]; exact TwoSidedIdeal.neg_mem _ hx)
          (left_absorb := fun c _ _ hx ↦ by
            rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ hx)
          (right_absorb := fun d _ _ hx ↦ by
            rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hx) hab)
    (by
      apply RingCon.Quotient.hom_extₐ
      ext x
      simp)
    (by
      apply RingCon.Quotient.hom_extₐ
      ext x
      simp)

/-- Evaluation of `algEquivQuotientOfAlgEquiv` on quotient representatives. -/
lemma algEquivQuotientOfAlgEquiv_mk {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (e : A ≃ₐ[k] B) (S : Set B) (a : A) :
    algEquivQuotientOfAlgEquiv e S ((TwoSidedIdeal.span (e.symm '' S)).ringCon.mkₐ k a) =
      (TwoSidedIdeal.span S).ringCon.mkₐ k (e a) := by
  simp [algEquivQuotientOfAlgEquiv]

/-- Evaluation of `(algEquivQuotientOfAlgEquiv e S).symm` on quotient representatives. -/
lemma algEquivQuotientOfAlgEquiv_symm_mk {A B : Type*} [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (S : Set B) (b : B) :
    (algEquivQuotientOfAlgEquiv e S).symm ((TwoSidedIdeal.span S).ringCon.mkₐ k b) =
      (TwoSidedIdeal.span (e.symm '' S)).ringCon.mkₐ k (e.symm b) := by
  simp [algEquivQuotientOfAlgEquiv]

/-- Explicit `k`-basis of irreducible words on
`(FreeAlgebra k X ⊗[k] FreeAlgebra k Y) ⧸ Id(S)`. -/
def basisTensorQuotientOfTensorGSB
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    (hGSB : IsTensorGroebnerShirshovBasis hlt S) :
    Module.Basis (IrreducibleWords hlt S) k
      (TwoSidedIdeal.span (tensorAlgEquivMonoidAlgebra.symm '' S)).ringCon.Quotient :=
  (basisQuotientOfTensorGSB hGSB).map
    (algEquivQuotientOfAlgEquiv (tensorAlgEquivMonoidAlgebra (k := k)) S).symm.toLinearEquiv

/-- Explicit `k`-basis of irreducible words on
`(FreeAlgebra k (X ⊕ Y) ⧸ Id(T)) ⧸ Id(S)`. -/
def basisSumQuotOfTensorGSB
    {lt : (FreeMonoid X × FreeMonoid Y) → (FreeMonoid X × FreeMonoid Y) → Prop}
    {hlt : IsMonomialOrder lt}
    {S : Set (MonoidAlgebra k (FreeMonoid X × FreeMonoid Y))}
    (hGSB : IsTensorGroebnerShirshovBasis hlt S) :
    Module.Basis (IrreducibleWords hlt S) k
      (TwoSidedIdeal.span (freeAlgebraSumQuotEquivMonoidAlgebra.symm '' S)).ringCon.Quotient :=
  (basisQuotientOfTensorGSB hGSB).map
    (algEquivQuotientOfAlgEquiv
      (freeAlgebraSumQuotEquivMonoidAlgebra (k := k)) S).symm.toLinearEquiv

end TensorCDTheorem

end Papers.arxiv_0804_2115

end
