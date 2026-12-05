module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Kai-Min Chung, Zhenming
   Liu, Michael Mitzenmacher, Rafail Ostrovsky, "AMS Without 4-Wise Independence on Product
   Domains", arXiv:0806.4790, https://arxiv.org/abs/0806.4790. Original paper copyright (c) 2008
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_0806_4790.Defs
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Probability.KWiseIndependent.TugOfWar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The `k = 2` Geometric Rectangle Analysis and Figure 1 Algorithm (`arXiv:0806.4790`, Section 3)

This module formalizes Section 3 (`\label{sec:kis2}`, `main.tex:264-480`) of Braverman, Chung,
Liu, Mitzenmacher, and Ostrovsky, *"AMS Without 4-Wise Independence on Product Domains"*
(`arXiv:0806.4790`), including:

* the valid 4-tuple set `𝒟` (`main.tex:351-354`, Eq. `\ref{eqn:relation}`),
* the minimal bounding-rectangle map `M : 𝒟 → (χ₁, χ₂, φ₁, φ₂)` (`main.tex:360-374`) and both
  worked examples (`main.tex:377-387`),
* exact fiber cardinalities (`36`, `6`, `6`, `1`) and diagonal weight bounds (`main.tex:389-454`),
* Lemma 1 (`\label{lem:varx}`, `main.tex:324-326`): `𝔼[Y] = ‖v‖²`, `𝔼[Y²] ≤ 9 (𝔼[Y])²`, and
  `Var[Y] ≤ 8 (𝔼[Y])²`,
* the exact cardinality `|𝒟| = (3 n² - 2 n)²` and strict lower bound `Var[Y] > 3 (𝔼[Y])²` on
  uniform vectors for `n ≥ 3` (`main.tex:466-478`, correcting the constant `3` of Indyk–McGregor),
* Figure 1 (`\label{fig:algx}`, `main.tex:304-316`): the one-pass 2-D sketch routine `twoDApproxAlg`
  maintaining `(t₁, t₂, t₃)` and outputting `(t₁ / m - t₂ t₃ / m²)²`.

## Main definitions

* `Papers.arxiv_0806_4790.CoordPaired`: pairwise-matching predicate on four coordinates.
* `Papers.arxiv_0806_4790.Quad2D`, `Papers.arxiv_0806_4790.IsValidQuad2D`,
  `Papers.arxiv_0806_4790.validQuad2DSet`: ordered 4-tuples in `[n]^2` and the set `𝒟`.
* `Papers.arxiv_0806_4790.BoundingRect`, `Papers.arxiv_0806_4790.boundingRect`,
  `Papers.arxiv_0806_4790.rectFiber`: axes-parallel bounding rectangles and preimages `M⁻¹`.
* `Papers.arxiv_0806_4790.TwoDState`, `Papers.arxiv_0806_4790.twoDApproxAlg`: Figure 1
  one-pass 2-D streaming sketch algorithm.

## Main results

* `Papers.arxiv_0806_4790.example_nondegenerate_rect`,
  `Papers.arxiv_0806_4790.example_degenerate_interval`: the two examples of `main.tex:377-387`.
* `Papers.arxiv_0806_4790.card_rectFiber_nondegenerate`,
  `Papers.arxiv_0806_4790.sum_abs_rectFiber_nondegenerate_le`: exact 36-tuple count and
  factor-18 diagonal bound (`main.tex:391-413`).
* `Papers.arxiv_0806_4790.lemma_varx`: Lemma 1 (`\label{lem:varx}`, `main.tex:324-326`).
* `Papers.arxiv_0806_4790.card_validQuad2DSet`,
  `Papers.arxiv_0806_4790.variance_productSketch_two_const_gt_three`: exact size of `𝒟` and
  the `Var[Y] > 3 (𝔼[Y])²` counterexample to the constant `3` (`main.tex:466-478`).
* `Papers.arxiv_0806_4790.run_twoDApproxAlg_eq_productSketch`: exact equivalence of Figure 1
  with the 2-D product sketch `Y` (`main.tex:319-321`).
-/

public section

namespace Papers.arxiv_0806_4790

open Finset Fintype Cslib.Probability Cslib.Streaming
open scoped BigOperators

/-! ### Pairwise-matching relation `𝒟` and 4-wise sign expectation (`main.tex:349-354`) -/

/-- The coordinatewise pairing condition from Eq. `\ref{eqn:relation}` (`main.tex:352`):
four values `a, b, c, d` can be partitioned into two equal pairs. -/
@[expose] def CoordPaired {α : Type*} (a b c d : α) : Prop :=
  (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ c = b)

instance instDecidableCoordPaired {α : Type*} [DecidableEq α] (a b c d : α) :
    Decidable (CoordPaired a b c d) :=
  inferInstanceAs (Decidable ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ c = b)))

/-- Characterization of `CoordPaired` by even multiplicities in `![a, b, c, d]`. -/
private theorem coordPaired_iff_even_counts {α : Type*} [DecidableEq α] (a b c d : α) :
    CoordPaired a b c d ↔
      ∀ j : Fin 4, Even #{j' : Fin 4 | (![a, b, c, d] : Fin 4 → α) j' = ![a, b, c, d] j} := by
  have hcount : ∀ x : α, #{j' : Fin 4 | (![a, b, c, d] : Fin 4 → α) j' = x} =
      (if a = x then 1 else 0) + (if b = x then 1 else 0) +
        (if c = x then 1 else 0) + (if d = x then 1 else 0) := fun x ↦ by
    rw [Finset.card_filter, Fin.sum_univ_four]
    rfl
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) j
    · rw [hcount, Nat.even_iff]
      fin_cases j <;> (dsimp; by_cases h : a = c <;> simp [h, eq_comm])
    · rw [hcount, Nat.even_iff]
      fin_cases j <;> (dsimp; by_cases h : a = b <;> simp [h, eq_comm])
    · rw [hcount, Nat.even_iff]
      fin_cases j <;> (dsimp; by_cases h : a = c <;> simp [h, eq_comm])
  · intro heven
    have h0 := heven 0
    have h1 := heven 1
    have h2 := heven 2
    rw [hcount, Nat.even_iff] at h0 h1 h2
    dsimp at h0 h1 h2
    by_cases hab : a = b
    · subst hab
      by_cases hcd : c = d
      · exact Or.inl ⟨rfl, hcd⟩
      · exfalso
        by_cases hac : a = c
        · subst hac
          have hda : d ≠ a := fun h ↦ hcd h.symm
          simp only [↓reduceIte, hda] at h2
          omega
        · by_cases had : a = d
          · subst had
            simp only [↓reduceIte, hac] at h2
            omega
          · have hdc : d ≠ c := fun h ↦ hcd h.symm
            simp only [↓reduceIte, hac, hdc] at h2
            omega
    · by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · exact Or.inr (Or.inl ⟨rfl, hbd⟩)
        · exfalso
          by_cases had : a = d
          · subst had
            simp only [↓reduceIte, hab] at h1
            omega
          · have hdb : d ≠ b := fun h ↦ hbd h.symm
            simp only [↓reduceIte, hab, hdb] at h1
            omega
      · by_cases had : a = d
        · subst had
          by_cases hcb : c = b
          · exact Or.inr (Or.inr ⟨rfl, hcb⟩)
          · exfalso
            simp only [↓reduceIte, hab, hcb] at h1
            omega
        · exfalso
          have hba : b ≠ a := fun h ↦ hab h.symm
          have hca : c ≠ a := fun h ↦ hac h.symm
          have hda : d ≠ a := fun h ↦ had h.symm
          simp only [↓reduceIte, hba, hca, hda] at h0
          omega

/-- For a 4-wise independent sign hash family, the expectation of a product of four signs is `1`
if the four arguments pair up (`CoordPaired`) and `0` otherwise (`main.tex:349-353`). -/
theorem expect_four_sign_eq_ite {ι X Y : Type*} [Fintype ι] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {h : ι → X → Y} {sgn : Y → ℝ} (hh : IsKWiseIndependentHash 4 h)
    (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0) (a b c d : X) :
    𝔼 i : ι, sgn (h i a) * sgn (h i b) * sgn (h i c) * sgn (h i d) =
      if CoordPaired a b c d then 1 else 0 := by
  have h4 := hh.expect_prod_sign hsgn hsgn₀ ![a, b, c, d]
    (Finset.card_image_le.trans (by simp))
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h4
  rw [h4]
  congr 1
  exact propext (coordPaired_iff_even_counts a b c d).symm

/-! ### Ordered 4-tuples `Quad2D`, valid set `𝒟`, and bounding rectangles `BoundingRect` -/

/-- An ordered 4-tuple `(i, j, k, l)` of points in `[n]^2` (`main.tex:345-355`). -/
@[ext] structure Quad2D (n : ℕ) where
  /-- First point `i ∈ [n]^2`. -/
  p₁ : Fin 2 → Fin n
  /-- Second point `j ∈ [n]^2`. -/
  p₂ : Fin 2 → Fin n
  /-- Third point `k ∈ [n]^2`. -/
  p₃ : Fin 2 → Fin n
  /-- Fourth point `l ∈ [n]^2`. -/
  p₄ : Fin 2 → Fin n
  deriving DecidableEq

instance instFintypeQuad2D (n : ℕ) : Fintype (Quad2D n) :=
  Fintype.ofEquiv (Fin 4 → Fin 2 → Fin n)
    { toFun := fun f ↦ ⟨f 0, f 1, f 2, f 3⟩
      invFun := fun q ↦ ![q.p₁, q.p₂, q.p₃, q.p₄]
      left_inv := fun f ↦ by funext i s; fin_cases i <;> rfl
      right_inv := fun q ↦ by ext s <;> rfl }

/-- Membership predicate for `𝒟` (`main.tex:351-354`, Eq. `\ref{eqn:relation}`): both coordinates
of the 4-tuple satisfy `CoordPaired`. -/
@[expose] def IsValidQuad2D {n : ℕ} (q : Quad2D n) : Prop :=
  ∀ s : Fin 2, CoordPaired (q.p₁ s) (q.p₂ s) (q.p₃ s) (q.p₄ s)

instance instDecidablePredIsValidQuad2D {n : ℕ} : DecidablePred (@IsValidQuad2D n) :=
  fun q ↦ inferInstanceAs (Decidable (∀ s : Fin 2, CoordPaired (q.p₁ s) (q.p₂ s) (q.p₃ s) (q.p₄ s)))

/-- The finite set `𝒟 ⊆ ([n]^2)^4` of valid 4-tuples (`main.tex:354`). -/
def validQuad2DSet (n : ℕ) : Finset (Quad2D n) :=
  Finset.univ.filter IsValidQuad2D

theorem mem_validQuad2DSet {n : ℕ} {q : Quad2D n} :
    q ∈ validQuad2DSet n ↔ IsValidQuad2D q := by
  simp [validQuad2DSet]

/-- For `k = 2`, the expectation of `H(i) H(j) H(k) H(l)` is `1` iff `(i, j, k, l) ∈ 𝒟`, and `0`
otherwise (`main.tex:349-354`). -/
theorem expect_productHash_four_two {ι Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    {n : ℕ} {h : ι → Fin n → Y} {sgn : Y → ℝ} (hh : IsKWiseIndependentHash 4 h)
    (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0) (q : Quad2D n) :
    𝔼 θ : Fin 2 → ι,
        productHash h sgn θ q.p₁ * productHash h sgn θ q.p₂ *
          productHash h sgn θ q.p₃ * productHash h sgn θ q.p₄ =
      if IsValidQuad2D q then 1 else 0 := by
  have hprod : ∀ θ : Fin 2 → ι,
      productHash h sgn θ q.p₁ * productHash h sgn θ q.p₂ *
          productHash h sgn θ q.p₃ * productHash h sgn θ q.p₄ =
        ∏ s : Fin 2,
          (sgn (h (θ s) (q.p₁ s)) * sgn (h (θ s) (q.p₂ s)) *
            sgn (h (θ s) (q.p₃ s)) * sgn (h (θ s) (q.p₄ s))) := fun θ ↦ by
    simp only [productHash_eq_prod, Fin.prod_univ_two]
    ring
  simp only [hprod]
  rw [← Fintype.prod_expect (g := fun s i ↦
    sgn (h i (q.p₁ s)) * sgn (h i (q.p₂ s)) * sgn (h i (q.p₃ s)) * sgn (h i (q.p₄ s)))]
  have hcoord : ∀ s : Fin 2,
      𝔼 i : ι, sgn (h i (q.p₁ s)) * sgn (h i (q.p₂ s)) * sgn (h i (q.p₃ s)) * sgn (h i (q.p₄ s)) =
        if CoordPaired (q.p₁ s) (q.p₂ s) (q.p₃ s) (q.p₄ s) then 1 else 0 := fun s ↦
    expect_four_sign_eq_ite hh hsgn hsgn₀ (q.p₁ s) (q.p₂ s) (q.p₃ s) (q.p₄ s)
  simp only [hcoord, Fin.prod_univ_two, IsValidQuad2D, Fin.forall_fin_two]
  split_ifs <;> simp_all

/-- An axes-parallel bounding rectangle `(χ₁, χ₂, φ₁, φ₂)` in `[n]^2` with `χ₁ ≤ χ₂` and
`φ₁ ≤ φ₂` (`main.tex:363-374`). -/
@[ext] structure BoundingRect (n : ℕ) where
  /-- Left x-coordinate `χ₁`. -/
  x₁ : Fin n
  /-- Right x-coordinate `χ₂`. -/
  x₂ : Fin n
  /-- Bottom y-coordinate `φ₁`. -/
  y₁ : Fin n
  /-- Top y-coordinate `φ₂`. -/
  y₂ : Fin n
  /-- Ordering `χ₁ ≤ χ₂`. -/
  hx : x₁ ≤ x₂
  /-- Ordering `φ₁ ≤ φ₂`. -/
  hy : y₁ ≤ y₂
  deriving DecidableEq

/-- A bounding rectangle is degenerate when `χ₁ = χ₂` or `φ₁ = φ₂` (`main.tex:370-374`). -/
@[expose] def BoundingRect.IsDegenerate {n : ℕ} (R : BoundingRect n) : Prop :=
  R.x₁ = R.x₂ ∨ R.y₁ = R.y₂

instance instFintypeBoundingRect (n : ℕ) : Fintype (BoundingRect n) :=
  Fintype.ofEquiv
    { t : (Fin n × Fin n) × (Fin n × Fin n) // t.1.1 ≤ t.1.2 ∧ t.2.1 ≤ t.2.2 }
    { toFun := fun t ↦ ⟨t.1.1.1, t.1.1.2, t.1.2.1, t.1.2.2, t.2.1, t.2.2⟩
      invFun := fun R ↦ ⟨((R.x₁, R.x₂), (R.y₁, R.y₂)), R.hx, R.hy⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Minimum of four elements in a linear order. -/
private def min4 {α : Type*} [LinearOrder α] (t : Fin 4 → α) : α :=
  min (min (t 0) (t 1)) (min (t 2) (t 3))

/-- Maximum of four elements in a linear order. -/
private def max4 {α : Type*} [LinearOrder α] (t : Fin 4 → α) : α :=
  max (max (t 0) (t 1)) (max (t 2) (t 3))

private theorem min4_le_max4 {α : Type*} [LinearOrder α] (t : Fin 4 → α) :
    min4 t ≤ max4 t := by
  unfold min4 max4
  exact (min_le_left _ _).trans ((min_le_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _)))

/-- The minimal bounding rectangle map `M(i, j, k, l) = (χ₁, χ₂, φ₁, φ₂)` (`main.tex:360-367`). -/
def boundingRect {n : ℕ} (q : Quad2D n) : BoundingRect n where
  x₁ := min4 ![q.p₁ 0, q.p₂ 0, q.p₃ 0, q.p₄ 0]
  x₂ := max4 ![q.p₁ 0, q.p₂ 0, q.p₃ 0, q.p₄ 0]
  y₁ := min4 ![q.p₁ 1, q.p₂ 1, q.p₃ 1, q.p₄ 1]
  y₂ := max4 ![q.p₁ 1, q.p₂ 1, q.p₃ 1, q.p₄ 1]
  hx := min4_le_max4 _
  hy := min4_le_max4 _

/-- The preimage `M⁻¹(R) ⊆ 𝒟` of a bounding rectangle `R` (`main.tex:368-370`). -/
def rectFiber {n : ℕ} (R : BoundingRect n) : Finset (Quad2D n) :=
  (validQuad2DSet n).filter fun q ↦ boundingRect q = R

/-! ### Worked Examples (`main.tex:377-387`) -/

/-- First worked example (`main.tex:377-381`): `i = (1, 2)`, `j = (3, 2)`, `k = (1, 5)`,
`l = (3, 5)` lies in `𝒟` with non-degenerate bounding rectangle `M(i, j, k, l) = (1, 3, 2, 5)`. -/
theorem example_nondegenerate_rect :
    let q : Quad2D 8 := ⟨![1, 2], ![3, 2], ![1, 5], ![3, 5]⟩
    q ∈ validQuad2DSet 8 ∧
      boundingRect q = ⟨1, 3, 2, 5, by decide, by decide⟩ ∧
      ¬(boundingRect q).IsDegenerate := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_validQuad2DSet]
    intro s
    fin_cases s <;> decide
  · ext <;> decide
  · unfold BoundingRect.IsDegenerate boundingRect min4 max4
    decide

/-- Second worked example (`main.tex:383-387`): `i = j = (1, 4)`, `k = l = (3, 7)` belongs to `𝒟`
and has bounding rectangle `M(i, j, k, l) = (1, 3, 4, 7)`. -/
theorem example_degenerate_interval :
    let q : Quad2D 8 := ⟨![1, 4], ![1, 4], ![3, 7], ![3, 7]⟩
    q ∈ validQuad2DSet 8 ∧
      boundingRect q = ⟨1, 3, 4, 7, by decide, by decide⟩ := by
  refine ⟨?_, ?_⟩
  · rw [mem_validQuad2DSet]
    intro s
    fin_cases s <;> decide
  · ext <;> decide

/-! ### Coordinate fibers and exact 36 / 6 / 6 / 1 rectangle fiber analysis (`main.tex:389-454`) -/

/-- Valid 1D coordinate 4-tuples with minimum `a` and maximum `b`. -/
private def coordFiber {n : ℕ} (a b : Fin n) : Finset (Fin 4 → Fin n) :=
  Finset.univ.filter fun t ↦ CoordPaired (t 0) (t 1) (t 2) (t 3) ∧ min4 t = a ∧ max4 t = b

/-- The six balanced 4-tuples with two copies of `a` and two copies of `b`. -/
private def pair6 {n : ℕ} (a b : Fin n) : Fin 6 → Fin 4 → Fin n
  | 0 => ![a, a, b, b]
  | 1 => ![a, b, a, b]
  | 2 => ![a, b, b, a]
  | 3 => ![b, a, a, b]
  | 4 => ![b, a, b, a]
  | 5 => ![b, b, a, a]

private theorem pair6_injective {n : ℕ} {a b : Fin n} (hab : a < b) :
    Function.Injective (pair6 a b) := by
  intro i j hij
  have hne : a ≠ b := hab.ne
  fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    have h2 := congrFun hij 2
    have h3 := congrFun hij 3
    simp only [pair6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    exact hne (by assumption))

private theorem coordFiber_eq_singleton {n : ℕ} (a : Fin n) :
    coordFiber a a = {fun _ ↦ a} := by
  ext t
  simp only [coordFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hmin, hmax⟩
    funext i
    have hle : min4 t ≤ t i := by
      unfold min4
      fin_cases i
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hge : t i ≤ max4 t := by
      unfold max4
      fin_cases i
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    rw [hmin] at hle
    rw [hmax] at hge
    exact le_antisymm hge hle
  · rintro rfl
    refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · simp [min4]
    · simp [max4]

private theorem coordFiber_eq_image_pair6 {n : ℕ} {a b : Fin n} (hab : a < b) :
    coordFiber a b = Finset.univ.image (pair6 a b) := by
  ext t
  simp only [coordFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hp, hmin, hmax⟩
    rcases hp with ⟨h01, h23⟩ | ⟨h02, h13⟩ | ⟨h03, h21⟩
    · have hmin' : min (t 0) (t 2) = a := by
        simpa [min4, h01, h23] using hmin
      have hmax' : max (t 0) (t 2) = b := by
        simpa [max4, h01, h23] using hmax
      rcases le_total (t 0) (t 2) with hle | hle
      · rw [min_eq_left hle] at hmin'
        rw [max_eq_right hle] at hmax'
        refine ⟨0, ?_⟩
        funext i; fin_cases i <;> simp [pair6, ← h01, ← h23, hmin', hmax']
      · rw [min_eq_right hle] at hmin'
        rw [max_eq_left hle] at hmax'
        refine ⟨5, ?_⟩
        funext i; fin_cases i <;> simp [pair6, ← h01, ← h23, hmin', hmax']
    · have hmin' : min (t 0) (t 1) = a := by
        simpa [min4, h02, h13] using hmin
      have hmax' : max (t 0) (t 1) = b := by
        simpa [max4, h02, h13] using hmax
      rcases le_total (t 0) (t 1) with hle | hle
      · rw [min_eq_left hle] at hmin'
        rw [max_eq_right hle] at hmax'
        refine ⟨1, ?_⟩
        funext i; fin_cases i <;> simp [pair6, ← h02, ← h13, hmin', hmax']
      · rw [min_eq_right hle] at hmin'
        rw [max_eq_left hle] at hmax'
        refine ⟨4, ?_⟩
        funext i; fin_cases i <;> simp [pair6, ← h02, ← h13, hmin', hmax']
    · have hmin' : min (t 0) (t 1) = a := by
        simpa [min4, h03, h21, min_comm] using hmin
      have hmax' : max (t 0) (t 1) = b := by
        simpa [max4, h03, h21, max_comm] using hmax
      rcases le_total (t 0) (t 1) with hle | hle
      · rw [min_eq_left hle] at hmin'
        rw [max_eq_right hle] at hmax'
        refine ⟨2, ?_⟩
        funext i; fin_cases i <;> simp [pair6, ← h03, h21, hmin', hmax']
      · rw [min_eq_right hle] at hmin'
        rw [max_eq_left hle] at hmax'
        refine ⟨3, ?_⟩
        funext i; fin_cases i <;> simp [pair6, ← h03, h21, hmin', hmax']
  · rintro ⟨idx, rfl⟩
    fin_cases idx
    · refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩ <;>
        simp [pair6, min4, max4, min_eq_left hab.le, max_eq_right hab.le]
    · refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩ <;>
        simp [pair6, min4, max4, min_eq_left hab.le, max_eq_right hab.le]
    · refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩ <;>
        simp [pair6, min4, max4, min_eq_left hab.le, min_eq_right hab.le,
          max_eq_left hab.le, max_eq_right hab.le]
    · refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩ <;>
        simp [pair6, min4, max4, min_eq_left hab.le, min_eq_right hab.le,
          max_eq_left hab.le, max_eq_right hab.le]
    · refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩ <;>
        simp [pair6, min4, max4, min_eq_right hab.le, max_eq_left hab.le]
    · refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩ <;>
        simp [pair6, min4, max4, min_eq_right hab.le, max_eq_left hab.le]

/-- Combine x-coordinate and y-coordinate 4-tuples into a `Quad2D`. -/
private def mkQuad {n : ℕ} (p : (Fin 4 → Fin n) × (Fin 4 → Fin n)) : Quad2D n where
  p₁ := ![p.1 0, p.2 0]
  p₂ := ![p.1 1, p.2 1]
  p₃ := ![p.1 2, p.2 2]
  p₄ := ![p.1 3, p.2 3]

private theorem mkQuad_injective {n : ℕ} : Function.Injective (@mkQuad n) := by
  rintro ⟨tx₁, ty₁⟩ ⟨tx₂, ty₂⟩ h
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i
    · exact congrFun (congrArg Quad2D.p₁ h) 0
    · exact congrFun (congrArg Quad2D.p₂ h) 0
    · exact congrFun (congrArg Quad2D.p₃ h) 0
    · exact congrFun (congrArg Quad2D.p₄ h) 0
  · fin_cases i
    · exact congrFun (congrArg Quad2D.p₁ h) 1
    · exact congrFun (congrArg Quad2D.p₂ h) 1
    · exact congrFun (congrArg Quad2D.p₃ h) 1
    · exact congrFun (congrArg Quad2D.p₄ h) 1

private theorem rectFiber_eq_image_product {n : ℕ} (R : BoundingRect n) :
    rectFiber R = ((coordFiber R.x₁ R.x₂) ×ˢ (coordFiber R.y₁ R.y₂)).image mkQuad := by
  ext q
  simp only [rectFiber, Finset.mem_filter, mem_validQuad2DSet, Finset.mem_image, Finset.mem_product,
    coordFiber, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hval, hrect⟩
    refine ⟨(![q.p₁ 0, q.p₂ 0, q.p₃ 0, q.p₄ 0], ![q.p₁ 1, q.p₂ 1, q.p₃ 1, q.p₄ 1]),
      ⟨⟨hval 0, congrArg BoundingRect.x₁ hrect, congrArg BoundingRect.x₂ hrect⟩,
       ⟨hval 1, congrArg BoundingRect.y₁ hrect, congrArg BoundingRect.y₂ hrect⟩⟩, ?_⟩
    ext s <;> (fin_cases s <;> rfl)
  · rintro ⟨⟨tx, ty⟩, ⟨⟨hx, hx1, hx2⟩, ⟨hy, hy1, hy2⟩⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro s
      fin_cases s
      · exact hx
      · exact hy
    · have htx : ![tx 0, tx 1, tx 2, tx 3] = tx := by funext i; fin_cases i <;> rfl
      have hty : ![ty 0, ty 1, ty 2, ty 3] = ty := by funext i; fin_cases i <;> rfl
      ext <;> simp [boundingRect, mkQuad, htx, hty, hx1, hx2, hy1, hy2]

/-- Exact fiber size `|M⁻¹(R)| = 36` for every non-degenerate bounding rectangle
(`main.tex:391-393`). -/
theorem card_rectFiber_nondegenerate {n : ℕ} {R : BoundingRect n}
    (hx : R.x₁ < R.x₂) (hy : R.y₁ < R.y₂) :
    #(rectFiber R) = 36 := by
  rw [rectFiber_eq_image_product, Finset.card_image_of_injective _ mkQuad_injective,
    Finset.card_product, coordFiber_eq_image_pair6 hx, coordFiber_eq_image_pair6 hy,
    Finset.card_image_of_injective _ (pair6_injective hx),
    Finset.card_image_of_injective _ (pair6_injective hy)]
  simp

/-- Exact fiber size `|M⁻¹(R)| = 6` for a vertical line segment (`main.tex:416-420`). -/
theorem card_rectFiber_vertical {n : ℕ} {R : BoundingRect n}
    (hx : R.x₁ = R.x₂) (hy : R.y₁ < R.y₂) :
    #(rectFiber R) = 6 := by
  rw [rectFiber_eq_image_product, Finset.card_image_of_injective _ mkQuad_injective,
    Finset.card_product, hx, coordFiber_eq_singleton, coordFiber_eq_image_pair6 hy,
    Finset.card_singleton, Finset.card_image_of_injective _ (pair6_injective hy)]
  simp

/-- Exact fiber size `|M⁻¹(R)| = 6` for a horizontal line segment (`main.tex:416-420`). -/
theorem card_rectFiber_horizontal {n : ℕ} {R : BoundingRect n}
    (hx : R.x₁ < R.x₂) (hy : R.y₁ = R.y₂) :
    #(rectFiber R) = 6 := by
  rw [rectFiber_eq_image_product, Finset.card_image_of_injective _ mkQuad_injective,
    Finset.card_product, hy, coordFiber_eq_image_pair6 hx, coordFiber_eq_singleton,
    Finset.card_singleton, Finset.card_image_of_injective _ (pair6_injective hx)]
  simp

/-- Exact fiber size `|M⁻¹(R)| = 1` for a single point (`main.tex:420-421`). -/
theorem card_rectFiber_point {n : ℕ} {R : BoundingRect n}
    (hx : R.x₁ = R.x₂) (hy : R.y₁ = R.y₂) :
    #(rectFiber R) = 1 := by
  rw [rectFiber_eq_image_product, Finset.card_image_of_injective _ mkQuad_injective,
    Finset.card_product, hx, hy, coordFiber_eq_singleton, coordFiber_eq_singleton]
  simp

/-- Non-degenerate fiber weight bound (`main.tex:409-413`):
`∑_{q ∈ M⁻¹(R)} |v_i v_j v_k v_l| ≤ 18 ((v_{χ₁,φ₁} v_{χ₂,φ₂})² + (v_{χ₁,φ₂} v_{χ₂,φ₁})²)`. -/
theorem sum_abs_rectFiber_nondegenerate_le {n : ℕ} {R : BoundingRect n}
    (hx : R.x₁ < R.x₂) (hy : R.y₁ < R.y₂) (v : (Fin 2 → Fin n) → ℝ) :
    ∑ q ∈ rectFiber R, |v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄| ≤
      18 * ((v ![R.x₁, R.y₁] * v ![R.x₂, R.y₂]) ^ 2 +
        (v ![R.x₁, R.y₂] * v ![R.x₂, R.y₁]) ^ 2) := by
  rw [rectFiber_eq_image_product, Finset.sum_image (fun _ _ _ _ h ↦ mkQuad_injective h),
    Finset.sum_product, coordFiber_eq_image_pair6 hx, coordFiber_eq_image_pair6 hy]
  simp_rw [Finset.sum_image (fun _ _ _ _ h ↦ pair6_injective hx h),
    Finset.sum_image (fun _ _ _ _ h ↦ pair6_injective hy h)]
  set a := v ![R.x₁, R.y₁]
  set b := v ![R.x₁, R.y₂]
  set c := v ![R.x₂, R.y₁]
  set d := v ![R.x₂, R.y₂]
  have hamgm : |a * b * c * d| ≤ ((a * d) ^ 2 + (b * c) ^ 2) / 2 := by
    have h1 : |a * b * c * d| = |a * d| * |b * c| := by
      rw [← abs_mul]; congr 1; ring
    rw [h1]
    nlinarith [sq_nonneg (|a * d| - |b * c|), sq_abs (a * d), sq_abs (b * c)]
  let rev6 : Fin 6 → Fin 6
    | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0
  let rectTerm (i j : Fin 6) : ℝ :=
    if i = j then (a * d) ^ 2
    else if i = rev6 j then (b * c) ^ 2
    else ((a * d) ^ 2 + (b * c) ^ 2) / 2
  have hterm : ∀ i j : Fin 6,
      |v (mkQuad (pair6 R.x₁ R.x₂ i, pair6 R.y₁ R.y₂ j)).p₁ *
        v (mkQuad (pair6 R.x₁ R.x₂ i, pair6 R.y₁ R.y₂ j)).p₂ *
        v (mkQuad (pair6 R.x₁ R.x₂ i, pair6 R.y₁ R.y₂ j)).p₃ *
        v (mkQuad (pair6 R.x₁ R.x₂ i, pair6 R.y₁ R.y₂ j)).p₄| ≤ rectTerm i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> (
      simp only [rectTerm, rev6, mkQuad, pair6, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, Fin.reduceFinMk, ↓reduceIte]
      first
      | exact (Eq.trans (congrArg abs (by ring)) (abs_of_nonneg (sq_nonneg (a * d)))).le
      | exact (Eq.trans (congrArg abs (by ring)) (abs_of_nonneg (sq_nonneg (b * c)))).le
      | exact (le_of_eq (congrArg abs (by ring))).trans hamgm)
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq ?_
  simp only [Fin.sum_univ_six, rectTerm, rev6, Fin.reduceEq, ↓reduceIte]
  ring

/-- Vertical degenerate fiber weight (`main.tex:416-420`). -/
theorem sum_abs_rectFiber_vertical_eq {n : ℕ} {R : BoundingRect n}
    (hx : R.x₁ = R.x₂) (hy : R.y₁ < R.y₂) (v : (Fin 2 → Fin n) → ℝ) :
    ∑ q ∈ rectFiber R, |v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄| =
      6 * (v ![R.x₁, R.y₁] * v ![R.x₁, R.y₂]) ^ 2 := by
  rw [rectFiber_eq_image_product, Finset.sum_image (fun _ _ _ _ h ↦ mkQuad_injective h),
    Finset.sum_product, hx, coordFiber_eq_singleton, coordFiber_eq_image_pair6 hy,
    Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h ↦ pair6_injective hy h)]
  set a := v ![R.x₂, R.y₁]
  set b := v ![R.x₂, R.y₂]
  have hterm : ∀ j : Fin 6,
      |v (mkQuad (fun _ ↦ R.x₂, pair6 R.y₁ R.y₂ j)).p₁ *
        v (mkQuad (fun _ ↦ R.x₂, pair6 R.y₁ R.y₂ j)).p₂ *
        v (mkQuad (fun _ ↦ R.x₂, pair6 R.y₁ R.y₂ j)).p₃ *
        v (mkQuad (fun _ ↦ R.x₂, pair6 R.y₁ R.y₂ j)).p₄| = (a * b) ^ 2 := fun j ↦ by
    fin_cases j <;> (
      simp only [mkQuad, pair6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      convert abs_of_nonneg (sq_nonneg (a * b)) using 2
      ring)
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- Horizontal degenerate fiber weight (`main.tex:416-420`). -/
theorem sum_abs_rectFiber_horizontal_eq {n : ℕ} {R : BoundingRect n}
    (hx : R.x₁ < R.x₂) (hy : R.y₁ = R.y₂) (v : (Fin 2 → Fin n) → ℝ) :
    ∑ q ∈ rectFiber R, |v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄| =
      6 * (v ![R.x₁, R.y₁] * v ![R.x₂, R.y₁]) ^ 2 := by
  rw [rectFiber_eq_image_product, Finset.sum_image (fun _ _ _ _ h ↦ mkQuad_injective h),
    Finset.sum_product, hy, coordFiber_eq_image_pair6 hx, coordFiber_eq_singleton,
    Finset.sum_image (fun _ _ _ _ h ↦ pair6_injective hx h)]
  simp only [Finset.sum_singleton]
  set a := v ![R.x₁, R.y₂]
  set b := v ![R.x₂, R.y₂]
  have hterm : ∀ i : Fin 6,
      |v (mkQuad (pair6 R.x₁ R.x₂ i, fun _ ↦ R.y₂)).p₁ *
        v (mkQuad (pair6 R.x₁ R.x₂ i, fun _ ↦ R.y₂)).p₂ *
        v (mkQuad (pair6 R.x₁ R.x₂ i, fun _ ↦ R.y₂)).p₃ *
        v (mkQuad (pair6 R.x₁ R.x₂ i, fun _ ↦ R.y₂)).p₄| = (a * b) ^ 2 := fun i ↦ by
    fin_cases i <;> (
      simp only [mkQuad, pair6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      convert abs_of_nonneg (sq_nonneg (a * b)) using 2
      ring)
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- Single-point degenerate fiber weight (`main.tex:420-421`). -/
theorem sum_abs_rectFiber_point_eq {n : ℕ} {R : BoundingRect n}
    (hx : R.x₁ = R.x₂) (hy : R.y₁ = R.y₂) (v : (Fin 2 → Fin n) → ℝ) :
    ∑ q ∈ rectFiber R, |v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄| =
      (v ![R.x₁, R.y₁] * v ![R.x₁, R.y₁]) ^ 2 := by
  rw [rectFiber_eq_image_product, Finset.sum_image (fun _ _ _ _ h ↦ mkQuad_injective h),
    Finset.sum_product, hx, hy, coordFiber_eq_singleton, coordFiber_eq_singleton,
    Finset.sum_singleton, Finset.sum_singleton]
  simp only [mkQuad]
  have hsq : v ![R.x₂, R.y₂] * v ![R.x₂, R.y₂] * v ![R.x₂, R.y₂] * v ![R.x₂, R.y₂] =
      (v ![R.x₂, R.y₂] * v ![R.x₂, R.y₂]) ^ 2 := by ring
  rw [hsq, abs_of_nonneg (sq_nonneg _)]

/-- Map an ordered pair `(p, q)` in `[n]^2 × [n]^2` to its minimal bounding rectangle. -/
private def pairRect {n : ℕ} (pq : (Fin 2 → Fin n) × (Fin 2 → Fin n)) : BoundingRect n where
  x₁ := min (pq.1 0) (pq.2 0)
  x₂ := max (pq.1 0) (pq.2 0)
  y₁ := min (pq.1 1) (pq.2 1)
  y₂ := max (pq.1 1) (pq.2 1)
  hx := min_le_max
  hy := min_le_max

/-- Exact weight of the `pairRect` fiber over any bounding rectangle `R`. -/
private theorem sum_pairRect_fiber_ge {n : ℕ} (R : BoundingRect n) (v : (Fin 2 → Fin n) → ℝ) :
    ∑ q ∈ rectFiber R, |v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄| ≤
      9 * ∑ pq ∈ Finset.univ.filter (fun pq : (Fin 2 → Fin n) × (Fin 2 → Fin n) ↦
            pairRect pq = R),
          (v pq.1 * v pq.2) ^ 2 := by
  have hmem : ∀ (p q : Fin 2 → Fin n),
      pairRect (p, q) = R ↔
        (min (p 0) (q 0) = R.x₁ ∧ max (p 0) (q 0) = R.x₂) ∧
          (min (p 1) (q 1) = R.y₁ ∧ max (p 1) (q 1) = R.y₂) := fun p q ↦ by
    simp [pairRect, BoundingRect.ext_iff, and_assoc]
  rcases R.hx.eq_or_lt with hx | hx <;> rcases R.hy.eq_or_lt with hy | hy
  · -- Point case: `R.x₁ = R.x₂`, `R.y₁ = R.y₂`
    rw [sum_abs_rectFiber_point_eq hx hy]
    set p₀ : Fin 2 → Fin n := ![R.x₁, R.y₁]
    have hsub : ({(p₀, p₀)} : Finset _) ⊆
        Finset.univ.filter (fun pq ↦ pairRect pq = R) := by
      intro pq hpq
      obtain rfl := Finset.mem_singleton.mp hpq
      simp only [Finset.mem_filter, Finset.mem_univ, hmem, p₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, min_self, max_self, and_self]
    have hle : ∑ pq ∈ ({(p₀, p₀)} : Finset ((Fin 2 → Fin n) × (Fin 2 → Fin n))),
          (v pq.1 * v pq.2) ^ 2 ≤
        ∑ pq ∈ Finset.univ.filter (fun pq : (Fin 2 → Fin n) × (Fin 2 → Fin n) ↦ pairRect pq = R),
          (v pq.1 * v pq.2) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_singleton] at hle
    have hnn : 0 ≤ (v p₀ * v p₀) ^ 2 := sq_nonneg _
    linarith
  · -- Vertical case: `R.x₁ = R.x₂`, `R.y₁ < R.y₂`
    rw [sum_abs_rectFiber_vertical_eq hx hy]
    set p₁ : Fin 2 → Fin n := ![R.x₁, R.y₁]
    set p₂ : Fin 2 → Fin n := ![R.x₁, R.y₂]
    have hne : (p₁, p₂) ≠ (p₂, p₁) := fun h ↦
      hy.ne (congrFun (congrArg Prod.fst h) 1)
    have hsub : ({(p₁, p₂), (p₂, p₁)} : Finset _) ⊆
        Finset.univ.filter (fun pq ↦ pairRect pq = R) := by
      intro pq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpq
      rcases hpq with rfl | rfl <;>
        simp [hmem, p₁, p₂, hx, min_eq_left hy.le, min_eq_right hy.le,
          max_eq_left hy.le, max_eq_right hy.le]
    have hle : ∑ pq ∈ ({(p₁, p₂), (p₂, p₁)} :
          Finset ((Fin 2 → Fin n) × (Fin 2 → Fin n))), (v pq.1 * v pq.2) ^ 2 ≤
        ∑ pq ∈ Finset.univ.filter (fun pq : (Fin 2 → Fin n) × (Fin 2 → Fin n) ↦ pairRect pq = R),
          (v pq.1 * v pq.2) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_pair hne] at hle
    have hcomm : (v p₂ * v p₁) ^ 2 = (v p₁ * v p₂) ^ 2 := by ring
    rw [hcomm] at hle
    have hnn : 0 ≤ (v p₁ * v p₂) ^ 2 := sq_nonneg _
    linarith
  · -- Horizontal case: `R.x₁ < R.x₂`, `R.y₁ = R.y₂`
    rw [sum_abs_rectFiber_horizontal_eq hx hy]
    set p₁ : Fin 2 → Fin n := ![R.x₁, R.y₁]
    set p₂ : Fin 2 → Fin n := ![R.x₂, R.y₁]
    have hne : (p₁, p₂) ≠ (p₂, p₁) := fun h ↦
      hx.ne (congrFun (congrArg Prod.fst h) 0)
    have hsub : ({(p₁, p₂), (p₂, p₁)} : Finset _) ⊆
        Finset.univ.filter (fun pq ↦ pairRect pq = R) := by
      intro pq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpq
      rcases hpq with rfl | rfl <;>
        simp [hmem, p₁, p₂, hy, min_eq_left hx.le, min_eq_right hx.le,
          max_eq_left hx.le, max_eq_right hx.le]
    have hle : ∑ pq ∈ ({(p₁, p₂), (p₂, p₁)} : Finset ((Fin 2 → Fin n) × (Fin 2 → Fin n))),
          (v pq.1 * v pq.2) ^ 2 ≤
        ∑ pq ∈ Finset.univ.filter (fun pq : (Fin 2 → Fin n) × (Fin 2 → Fin n) ↦ pairRect pq = R),
          (v pq.1 * v pq.2) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_pair hne] at hle
    have hcomm : (v p₂ * v p₁) ^ 2 = (v p₁ * v p₂) ^ 2 := by ring
    rw [hcomm] at hle
    have hnn : 0 ≤ (v p₁ * v p₂) ^ 2 := sq_nonneg _
    linarith
  · -- Non-degenerate rectangle: `R.x₁ < R.x₂`, `R.y₁ < R.y₂`
    refine (sum_abs_rectFiber_nondegenerate_le hx hy v).trans ?_
    set a : Fin 2 → Fin n := ![R.x₁, R.y₁]
    set b : Fin 2 → Fin n := ![R.x₁, R.y₂]
    set c : Fin 2 → Fin n := ![R.x₂, R.y₁]
    set d : Fin 2 → Fin n := ![R.x₂, R.y₂]
    have h1 : (a, d) ≠ (d, a) := fun h ↦ hx.ne (congrFun (congrArg Prod.fst h) 0)
    have h2 : (a, d) ≠ (b, c) := fun h ↦ hy.ne (congrFun (congrArg Prod.fst h) 1)
    have h3 : (a, d) ≠ (c, b) := fun h ↦ hx.ne (congrFun (congrArg Prod.fst h) 0)
    have h4 : (d, a) ≠ (b, c) := fun h ↦ hx.ne.symm (congrFun (congrArg Prod.fst h) 0)
    have h5 : (d, a) ≠ (c, b) := fun h ↦ hy.ne.symm (congrFun (congrArg Prod.fst h) 1)
    have h6 : (b, c) ≠ (c, b) := fun h ↦ hx.ne (congrFun (congrArg Prod.fst h) 0)
    have hsub : ({(a, d), (d, a), (b, c), (c, b)} : Finset _) ⊆
        Finset.univ.filter (fun pq ↦ pairRect pq = R) := by
      intro pq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpq
      rcases hpq with rfl | rfl | rfl | rfl <;>
        simp [hmem, a, b, c, d, min_eq_left hx.le, min_eq_right hx.le,
          max_eq_left hx.le, max_eq_right hx.le, min_eq_left hy.le, min_eq_right hy.le,
          max_eq_left hy.le, max_eq_right hy.le]
    have hle : ∑ pq ∈ ({(a, d), (d, a), (b, c), (c, b)} :
          Finset ((Fin 2 → Fin n) × (Fin 2 → Fin n))), (v pq.1 * v pq.2) ^ 2 ≤
        ∑ pq ∈ Finset.univ.filter (fun pq : (Fin 2 → Fin n) × (Fin 2 → Fin n) ↦ pairRect pq = R),
          (v pq.1 * v pq.2) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hsum4 : ∑ pq ∈ ({(a, d), (d, a), (b, c), (c, b)} : Finset _), (v pq.1 * v pq.2) ^ 2 =
        2 * ((v a * v d) ^ 2 + (v b * v c) ^ 2) := by
      rw [Finset.sum_insert (by simp [h1, h2, h3]),
        Finset.sum_insert (by simp [h4, h5]),
        Finset.sum_pair h6]
      ring
    rw [hsum4] at hle
    linarith

/-- Global sum bound over `𝒟` (`main.tex:435-449`):
`∑_{q ∈ 𝒟} |v_i v_j v_k v_l| ≤ 9 (∑_i v_i²)²`. -/
theorem sum_abs_validQuad2DSet_le {n : ℕ} (v : (Fin 2 → Fin n) → ℝ) :
    ∑ q ∈ validQuad2DSet n, |v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄| ≤
      9 * sqL2Norm v ^ 2 := by
  have hpart1 : ∑ q ∈ validQuad2DSet n, |v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄| =
      ∑ R : BoundingRect n, ∑ q ∈ rectFiber R, |v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄| := by
    unfold rectFiber
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  have hpart2 : ∑ pq : (Fin 2 → Fin n) × (Fin 2 → Fin n), (v pq.1 * v pq.2) ^ 2 =
      ∑ R : BoundingRect n,
        ∑ pq ∈ Finset.univ.filter (fun pq : (Fin 2 → Fin n) × (Fin 2 → Fin n) ↦
          pairRect pq = R), (v pq.1 * v pq.2) ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  have hnorm : ∑ pq : (Fin 2 → Fin n) × (Fin 2 → Fin n), (v pq.1 * v pq.2) ^ 2 =
      sqL2Norm v ^ 2 := by
    rw [Fintype.sum_prod_type, sqL2Norm_eq_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hpart1, ← hnorm, hpart2, Finset.mul_sum]
  exact Finset.sum_le_sum fun R _ ↦ sum_pairRect_fiber_ge R v

/-! ### Lemma 1 (`\label{lem:varx}`, `main.tex:324-326`) -/

section LemmaVarX

variable {ι Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y] {n : ℕ}

/-- Fourth-moment bound for `k = 2` (`main.tex:325, 451-453`): `𝔼[Y²] ≤ 9 (𝔼[Y])²`. -/
theorem expect_sq_productSketch_two_le {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (v : (Fin 2 → Fin n) → ℝ) :
    𝔼 θ : Fin 2 → ι, productSketch h sgn θ v ^ 2 ≤
      9 * (𝔼 θ : Fin 2 → ι, productSketch h sgn θ v) ^ 2 := by
  have hmean := expect_productSketch (hh.mono (by norm_num)) hsgn hsgn₀ v
  rw [hmean]
  have hexpand : ∀ θ : Fin 2 → ι, productSketch h sgn θ v ^ 2 =
      ∑ q : Quad2D n,
        (v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄) *
          (productHash h sgn θ q.p₁ * productHash h sgn θ q.p₂ *
            productHash h sgn θ q.p₃ * productHash h sgn θ q.p₄) := fun θ ↦ by
    set f : (Fin 2 → Fin n) → ℝ := fun p ↦ v p * productHash h sgn θ p
    have hpow : (∑ p : Fin 2 → Fin n, f p) ^ 4 =
        ∑ p₁, ∑ p₂, ∑ p₃, ∑ p₄, f p₁ * f p₂ * f p₃ * f p₄ := by
      have h2 : (∑ p, f p) ^ 2 = ∑ p₁, ∑ p₂, f p₁ * f p₂ := by
        rw [sq, Finset.sum_mul_sum]
      calc (∑ p, f p) ^ 4 = ((∑ p, f p) ^ 2) ^ 2 := by ring
        _ = (∑ p₁, ∑ p₂, f p₁ * f p₂) * (∑ p₃, ∑ p₄, f p₃ * f p₄) := by rw [sq, h2]
        _ = ∑ p₁, ∑ p₂, ∑ p₃, ∑ p₄, f p₁ * f p₂ * f p₃ * f p₄ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    let e4 : Quad2D n ≃
        (Fin 2 → Fin n) × (Fin 2 → Fin n) × (Fin 2 → Fin n) × (Fin 2 → Fin n) :=
      { toFun := fun q ↦ (q.p₁, q.p₂, q.p₃, q.p₄)
        invFun := fun t ↦ ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [productSketch_eq_sq_sum, ← pow_mul, show 2 * 2 = 4 by rfl, hpow,
      ← e4.symm.sum_comp]
    simp only [e4, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦
      Finset.sum_congr rfl fun p₃ _ ↦ Finset.sum_congr rfl fun p₄ _ ↦ by
        simp only [f]; ring
  simp only [hexpand, Finset.expect_sum_comm, ← Finset.mul_expect,
    expect_productHash_four_two hh hsgn hsgn₀]
  calc ∑ q : Quad2D n,
          v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄ * (if IsValidQuad2D q then 1 else 0)
      = ∑ q ∈ validQuad2DSet n, v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄ := by
        simp only [validQuad2DSet, mul_ite, mul_one, mul_zero, Finset.sum_ite,
          Finset.sum_const_zero, add_zero]
    _ ≤ ∑ q ∈ validQuad2DSet n, |v q.p₁ * v q.p₂ * v q.p₃ * v q.p₄| :=
        Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    _ ≤ 9 * sqL2Norm v ^ 2 := sum_abs_validQuad2DSet_le v

/-- Variance bound for `k = 2` (`main.tex:325, 453`): `Var[Y] ≤ 8 (𝔼[Y])²`. -/
theorem variance_productSketch_two_le {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (v : (Fin 2 → Fin n) → ℝ) :
    𝔼 θ : Fin 2 → ι, (productSketch h sgn θ v - 𝔼 θ', productSketch h sgn θ' v) ^ 2 ≤
      8 * (𝔼 θ : Fin 2 → ι, productSketch h sgn θ v) ^ 2 := by
  have hι := hh.nonempty
  set μ := 𝔼 θ : Fin 2 → ι, productSketch h sgn θ v
  have hexp : ∀ θ : Fin 2 → ι, (productSketch h sgn θ v - μ) ^ 2 =
      productSketch h sgn θ v ^ 2 - 2 * μ * productSketch h sgn θ v + μ ^ 2 := fun _ ↦ by ring
  simp only [hexp, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Fintype.expect_const]
  have h4 := expect_sq_productSketch_two_le hh hsgn hsgn₀ v
  linarith

/-- **Lemma 1 (`\label{lem:varx}`, `main.tex:324-326`)**: for two independent 4-wise independent
sign hash functions `h₁, h₂ : [n] → {-1, 1}`, any `v ∈ ℝ^{n^2}`, and
`Y = (∑_{i ∈ [n]^2} H(i) v_i)^2`, we have `𝔼[Y] = ∑ v_i²`, `𝔼[Y²] ≤ 9 (𝔼[Y])²`, and
`Var[Y] ≤ 8 (𝔼[Y])²`. -/
theorem lemma_varx {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (v : (Fin 2 → Fin n) → ℝ) :
    𝔼 θ : Fin 2 → ι, productSketch h sgn θ v = sqL2Norm v ∧
      𝔼 θ : Fin 2 → ι, productSketch h sgn θ v ^ 2 ≤
        9 * (𝔼 θ : Fin 2 → ι, productSketch h sgn θ v) ^ 2 ∧
      𝔼 θ : Fin 2 → ι, (productSketch h sgn θ v - 𝔼 θ', productSketch h sgn θ' v) ^ 2 ≤
        8 * (𝔼 θ : Fin 2 → ι, productSketch h sgn θ v) ^ 2 :=
  ⟨expect_productSketch (hh.mono (by norm_num)) hsgn hsgn₀ v,
   expect_sq_productSketch_two_le hh hsgn hsgn₀ v,
   variance_productSketch_two_le hh hsgn hsgn₀ v⟩

/-! ### Exact cardinality of `𝒟` and sharpness vs. Indyk–McGregor (`main.tex:466-478`) -/

/-- Exact cardinality of the valid 4-tuple set `𝒟` (`main.tex:470-474`):
`|𝒟| = (3 n² - 2 n)² = 9 n⁴ - 12 n³ + 4 n²`. -/
theorem card_validQuad2DSet (n : ℕ) :
    #(validQuad2DSet n) = (3 * n ^ 2 - 2 * n) ^ 2 := by
  have h1d : #{t : Fin 4 → Fin n | CoordPaired (t 0) (t 1) (t 2) (t 3)} = 3 * n ^ 2 - 2 * n := by
    have hpart : (Finset.univ.filter fun t : Fin 4 → Fin n ↦
        CoordPaired (t 0) (t 1) (t 2) (t 3)) =
        (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 ≤ ab.2).biUnion
          (fun ab ↦ coordFiber ab.1 ab.2) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, coordFiber]
      constructor
      · intro ht
        exact ⟨(min4 t, max4 t), min4_le_max4 t, ht, rfl, rfl⟩
      · rintro ⟨⟨a, b⟩, -, ht, -, -⟩
        exact ht
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 ≤ ab.2) : Set (Fin n × Fin n))
        (fun ab ↦ coordFiber ab.1 ab.2) := by
      intro ab₁ _ ab₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [coordFiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      apply hne
      exact Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2)
    rw [hpart, Finset.card_biUnion hdisj]
    have hsplit : (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 ≤ ab.2) =
        (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 = ab.2) ∪
          (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 < ab.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact le_iff_eq_or_lt
    have hdisj2 : Disjoint
        (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 = ab.2)
        (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 < ab.2) := by
      rw [Finset.disjoint_left]
      intro ab h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.ne h1
    rw [hsplit, Finset.sum_union hdisj2]
    have hdiag : ∑ ab ∈ Finset.univ.filter (fun ab : Fin n × Fin n ↦ ab.1 = ab.2),
        #(coordFiber ab.1 ab.2) = n := by
      have hterm : ∀ ab ∈ Finset.univ.filter (fun ab : Fin n × Fin n ↦ ab.1 = ab.2),
          #(coordFiber ab.1 ab.2) = 1 := fun ab hab ↦ by
        have heq : ab.1 = ab.2 := (Finset.mem_filter.mp hab).2
        rw [heq, coordFiber_eq_singleton, Finset.card_singleton]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij : (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 = ab.2) =
          Finset.univ.image (fun a : Fin n ↦ (a, a)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have hlt : ∑ ab ∈ Finset.univ.filter (fun ab : Fin n × Fin n ↦ ab.1 < ab.2),
        #(coordFiber ab.1 ab.2) = 6 * (n * (n - 1) / 2) := by
      have hterm : ∀ ab ∈ Finset.univ.filter (fun ab : Fin n × Fin n ↦ ab.1 < ab.2),
          #(coordFiber ab.1 ab.2) = 6 := fun ab hab ↦ by
        have hlt' : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
        rw [coordFiber_eq_image_pair6 hlt',
          Finset.card_image_of_injective _ (pair6_injective hlt'), Finset.card_univ,
          Fintype.card_fin]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      have hcard_lt : 2 * #(Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 < ab.2) + n =
          n * n := by
        have hgt : #(Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.2 < ab.1) =
            #(Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 < ab.2) := by
          refine Finset.card_bij (fun ab _ ↦ ab.swap) ?_ ?_ ?_
          · intro ab hab
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
            exact hab
          · intro _ _ _ _ h
            exact Prod.swap_injective h
          · intro ab hab
            exact ⟨ab.swap, by simpa using hab, Prod.swap_swap ab⟩
        have htot : (Finset.univ : Finset (Fin n × Fin n)) =
            (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 < ab.2) ∪
              ((Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 = ab.2) ∪
                (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.2 < ab.1)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          exact lt_trichotomy a b
        have hd1 : Disjoint
            (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 = ab.2)
            (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.2 < ab.1) := by
          rw [Finset.disjoint_left]
          intro ab h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h2.ne h1.symm
        have hd2 : Disjoint
            (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 < ab.2)
            ((Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 = ab.2) ∪
              (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.2 < ab.1)) := by
          rw [Finset.disjoint_left]
          intro ab h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
          rcases h2 with h2 | h2
          · exact h1.ne h2
          · exact lt_asymm h1 h2
        have hc := congrArg Finset.card htot
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hgt] at hc
        have heq_n : #(Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 = ab.2) = n := by
          have hbij : (Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 = ab.2) =
              Finset.univ.image (fun a : Fin n ↦ (a, a)) := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Prod.mk.injEq]
            exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩
          rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
            Finset.card_univ, Fintype.card_fin]
        rw [heq_n] at hc
        omega
      have heven : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by
            have : 2 * m + 1 - 1 = 2 * m := by omega
            rw [this]; ring⟩
      have hmul : n * (n - 1) + n = n * n := by
        cases n with
        | zero => simp
        | succ m => simp [Nat.mul_succ]
      omega
    rw [hdiag, hlt]
    have hmul6 : 6 * (n * (n - 1) / 2) = 3 * (n * (n - 1)) := by
      have heven : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (m + m - 1), by ring⟩
        · exact ⟨(2 * m + 1) * m, by
            have : 2 * m + 1 - 1 = 2 * m := by omega
            rw [this]; ring⟩
      obtain ⟨r, hr⟩ := heven
      rw [hr]
      omega
    rw [hmul6]
    cases n with
    | zero => simp
    | succ m =>
      have hge : 2 * (m + 1) ≤ 3 * (m + 1) ^ 2 := by nlinarith
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      zify [hge]
      ring
  have hprod : validQuad2DSet n =
      ((Finset.univ.filter fun t : Fin 4 → Fin n ↦ CoordPaired (t 0) (t 1) (t 2) (t 3)) ×ˢ
        (Finset.univ.filter fun t : Fin 4 → Fin n ↦ CoordPaired (t 0) (t 1) (t 2) (t 3))).image
        mkQuad := by
    ext q
    simp only [mem_validQuad2DSet, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hval
      refine ⟨(![q.p₁ 0, q.p₂ 0, q.p₃ 0, q.p₄ 0], ![q.p₁ 1, q.p₂ 1, q.p₃ 1, q.p₄ 1]),
        ⟨hval 0, hval 1⟩, ?_⟩
      ext s <;> (fin_cases s <;> rfl)
    · rintro ⟨⟨tx, ty⟩, ⟨hx, hy⟩, rfl⟩ s
      fin_cases s
      · exact hx
      · exact hy
  rw [hprod, Finset.card_image_of_injective _ mkQuad_injective, Finset.card_product, h1d, ← sq]

/-- Sharpness witness for `k = 2` (`main.tex:466-478`): on a nonzero constant vector `v ≡ c` over
`[n]^2` with `n ≥ 3`, `Var[Y] > 3 (𝔼[Y])²` (showing that the constant `3` in Indyk–McGregor's
Lemma 3.1 cannot hold in general). -/
theorem variance_productSketch_two_const_gt_three {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (hn : 3 ≤ n) {c : ℝ} (hc : c ≠ 0) :
    3 * (𝔼 θ : Fin 2 → ι, productSketch (k := 2) (n := n) h sgn θ (fun _ ↦ c)) ^ 2 <
      𝔼 θ : Fin 2 → ι,
        (productSketch (k := 2) (n := n) h sgn θ (fun _ ↦ c) -
          𝔼 θ', productSketch (k := 2) (n := n) h sgn θ' (fun _ ↦ c)) ^ 2 := by
  have hmean := expect_productSketch (k := 2) (n := n) (hh.mono (by norm_num)) hsgn hsgn₀
    (fun _ ↦ c)
  rw [hmean, variance_productSketch_const (k := 2) (n := n) hh hsgn hsgn₀ c]
  have hμ : sqL2Norm (fun _ : Fin 2 → Fin n ↦ c) = c ^ 2 * (n : ℝ) ^ 2 := by
    simp [sqL2Norm_eq_sum, Fintype.card_pi, Fintype.card_fin, mul_comm]
  rw [hμ]
  have hc4 : 0 < c ^ 4 := by positivity
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpoly : 3 * ((n : ℝ) ^ 2) ^ 2 < (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) ^ 2 - (n : ℝ) ^ (2 * 2) := by
    have hdiff : ((3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) ^ 2 - (n : ℝ) ^ (2 * 2)) -
        3 * ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 2 * ((5 * (n : ℝ) - 12) * (n : ℝ) + 4) := by ring
    have hpos1 : 0 < (n : ℝ) ^ 2 := by positivity
    have hpos2 : 0 < (5 * (n : ℝ) - 12) * (n : ℝ) + 4 := by nlinarith
    nlinarith
  have hmul : c ^ 4 * (3 * ((n : ℝ) ^ 2) ^ 2) <
      c ^ 4 * ((3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) ^ 2 - (n : ℝ) ^ (2 * 2)) :=
    mul_lt_mul_of_pos_left hpoly hc4
  linarith [show 3 * (c ^ 2 * (n : ℝ) ^ 2) ^ 2 = c ^ 4 * (3 * ((n : ℝ) ^ 2) ^ 2) by ring]

end LemmaVarX

/-! ### Figure 1 (`\label{fig:algx}`, `main.tex:304-316`): One-pass 2-D sketch routine -/

/-- Memory state of the 2-D sketch routine of Figure 1 (`main.tex:304-316`): stream length `len`
and the three running integer counters `t₁, t₂, t₃`. -/
@[ext] structure TwoDState where
  /-- Number of stream items processed so far (`m`). -/
  len : ℕ
  /-- Joint counter `t₁ = ∑ h₁(i) h₂(j)`. -/
  t₁ : ℤ
  /-- First marginal counter `t₂ = ∑ h₁(i)`. -/
  t₂ : ℤ
  /-- Second marginal counter `t₃ = ∑ h₂(j)`. -/
  t₃ : ℤ
  deriving DecidableEq

/-- The one-pass 2-D approximation routine of Figure 1 (`\label{fig:algx}`, `main.tex:304-316`)
with fixed seeds `θ₁, θ₂`: updates `t₁ ← t₁ + h₁(i) h₂(j)`, `t₂ ← t₂ + h₁(i)`, `t₃ ← t₃ + h₂(j)`
and outputs `(t₁ / m - t₂ t₃ / m²)²`. -/
noncomputable def twoDApproxAlg {ι Y : Type*} {n : ℕ} (h : ι → Fin n → Y) (sgn : Y → ℤ)
    (θ₁ θ₂ : ι) : Algorithm TwoDState (Fin 2 → Fin n) ℝ where
  init := ⟨0, 0, 0, 0⟩
  update q a :=
    ⟨q.len + 1,
     q.t₁ + sgn (h θ₁ (a 0)) * sgn (h θ₂ (a 1)),
     q.t₂ + sgn (h θ₁ (a 0)),
     q.t₃ + sgn (h θ₂ (a 1))⟩
  output q :=
    (((q.t₁ : ℝ) / (q.len : ℝ)) - ((q.t₂ : ℝ) * (q.t₃ : ℝ) / ((q.len : ℝ) ^ 2))) ^ 2

private theorem stateFrom_twoDApproxAlg {ι Y : Type*} {n : ℕ} (h : ι → Fin n → Y) (sgn : Y → ℤ)
    (θ₁ θ₂ : ι) (q : TwoDState) (s : List (Fin 2 → Fin n)) :
    (twoDApproxAlg h sgn θ₁ θ₂).stateFrom q s =
      ⟨q.len + s.length,
       q.t₁ + (s.map fun a ↦ sgn (h θ₁ (a 0)) * sgn (h θ₂ (a 1))).sum,
       q.t₂ + (s.map fun a ↦ sgn (h θ₁ (a 0))).sum,
       q.t₃ + (s.map fun a ↦ sgn (h θ₂ (a 1))).sum⟩ := by
  induction s generalizing q with
  | nil => simp [Algorithm.stateFrom_nil]
  | cons a xs ih =>
    rw [Algorithm.stateFrom_cons, ih]
    simp only [twoDApproxAlg, List.length_cons, List.map_cons, List.sum_cons]
    ext <;> dsimp <;> omega

/-- Final memory state of Figure 1 after processing stream `s` (`main.tex:319-321`). -/
theorem state_twoDApproxAlg {ι Y : Type*} {n : ℕ} (h : ι → Fin n → Y) (sgn : Y → ℤ)
    (θ₁ θ₂ : ι) (s : List (Fin 2 → Fin n)) :
    (twoDApproxAlg h sgn θ₁ θ₂).state s =
      ⟨s.length,
       (s.map fun a ↦ sgn (h θ₁ (a 0)) * sgn (h θ₂ (a 1))).sum,
       (s.map fun a ↦ sgn (h θ₁ (a 0))).sum,
       (s.map fun a ↦ sgn (h θ₂ (a 1))).sum⟩ := by
  rw [Algorithm.state, stateFrom_twoDApproxAlg]
  simp [twoDApproxAlg]

/-- **Correctness of Figure 1 (`\label{fig:algx}`, `main.tex:319-321`)**: on every stream `s` of
pairs in `[n]^2`, `twoDApproxAlg` outputs the exact product AMS sketch
`Y = (∑_{i, j} H(i, j) (Pr[i, j] - Pr₁[i] Pr₂[j]))²`. -/
theorem run_twoDApproxAlg_eq_productSketch {ι Y : Type*} {n : ℕ} (h : ι → Fin n → Y)
    (sgn : Y → ℤ) (θ₁ θ₂ : ι) (s : List (Fin 2 → Fin n)) :
    (twoDApproxAlg h sgn θ₁ θ₂).run s =
      productSketch h (fun y ↦ (sgn y : ℝ)) ![θ₁, θ₂] (independenceDiffVec s) := by
  rw [Algorithm.run, state_twoDApproxAlg, productSketch_eq_sq_sum,
    sum_independenceDiffVec_mul_productHash]
  simp only [twoDApproxAlg, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (((s.map fun a ↦ sgn (h θ₁ (a 0)) * sgn (h θ₂ (a 1))).sum : ℤ) : ℝ) =
      (s.map fun a ↦ productHash h (fun y ↦ (sgn y : ℝ)) ![θ₁, θ₂] a).sum := by
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ ↦ ?_
    simp [productHash_eq_prod, Fin.prod_univ_two]
  have h2 : (((s.map fun a ↦ sgn (h θ₁ (a 0))).sum : ℤ) : ℝ) =
      (s.map fun a ↦ (sgn (h θ₁ (a 0)) : ℝ)).sum := by
    rw [Int.cast_list_sum, List.map_map]; rfl
  have h3 : (((s.map fun a ↦ sgn (h θ₂ (a 1))).sum : ℤ) : ℝ) =
      (s.map fun a ↦ (sgn (h θ₂ (a 1)) : ℝ)).sum := by
    rw [Int.cast_list_sum, List.map_map]; rfl
  rw [h1, h2, h3]
  ring

end Papers.arxiv_0806_4790
