module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Berger, "Non-Standard Analysis,
   Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's Equation",
   arXiv:0809.4322, https://arxiv.org/abs/0809.4322. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.OrderedField.EuclideanField.Basic
public import PaperLib.FieldTheory.RealClosure.PuiseuxHahnSeries
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.LaurentSeries

import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# Ordered Fields (Section 2 of arXiv:0809.4322)

This module formalizes Section 2 ("Ordered Fields") of Guy Berger's preprint `arXiv:0809.4322`
under standard Lean axioms:

1. **Positive cones and orderable fields**: defines `IsPositiveCone` and `IsOrderableField`,
   establishes the equivalence with `Field.IsSetOrdering` via `insert 0 P`, and constructs the
   induced strict linear field order `IsPositiveCone.toLinearOrder`.
2. **Unorderability of `ℂ` and formal reality characterization**: proves `complex_not_orderable`
   by case-splitting on `i ∈ P` vs `-i ∈ P`, and establishes `isOrderableField_iff_isFormallyReal`
   together with the finite-sum-of-squares characterization
   `isOrderableField_iff_forall_fin_sum_sq_eq_zero`.
3. **Ordered field homomorphisms and the canonical `ℚ` embedding**: defines `IsOrderedFieldHom`,
   `IsOrderedFieldEmb`, and `canonicalRatEmbedding : ℚ →+*o K`, proving its explicit recursion
   formulas and uniqueness.
4. **Inherited order on fields of fractions**: defines `inheritedPositiveCone` for an ordered
   integral domain `L` and field of fractions `K`, proving that it forms a positive cone extending
   the order of `L` uniquely.
5. **Non-archimedean orders on `ℝ(x)` and Laurent series**: proves the equivalence of the eventual
   positivity cone `ratFuncEventualPosCone` and the leading-coefficient inherited cone
   `ratFuncLeadingPosCone` on `RatFunc ℝ` (showing `RatFunc.X` is infinitely large and
   `(RatFunc.X)⁻¹` is a positive infinitesimal), and constructs the infinitesimal series
   `laurentRecipSeries` (`∑_{n=1}^∞ x^{-n}`) and `laurentFactorialSeries` (`∑_{n=1}^∞ n! x^n`)
   in `Lex (LaurentSeries ℝ)`.
-/

public section

namespace Papers.arxiv_0809_4322

open scoped Polynomial LaurentSeries

/-! ### 1. Positive Cones and Orderable Fields -/

/-- A positive cone `P ⊆ K` on a field `K`: `0 ∉ P`, closed under addition and multiplication,
and satisfying trichotomy (`x ∈ P ∨ -x ∈ P` for all `x ≠ 0`). -/
structure IsPositiveCone {K : Type*} [Field K] (P : Set K) : Prop where
  /-- Zero does not belong to the positive cone. -/
  zero_notMem : (0 : K) ∉ P
  /-- The positive cone is closed under addition. -/
  add_mem : ∀ {x y : K}, x ∈ P → y ∈ P → x + y ∈ P
  /-- The positive cone is closed under multiplication. -/
  mul_mem : ∀ {x y : K}, x ∈ P → y ∈ P → x * y ∈ P
  /-- Every nonzero element or its negation belongs to the positive cone. -/
  trichotomy : ∀ x : K, x ≠ 0 → x ∈ P ∨ -x ∈ P

/-- Unpacking equivalence for `IsPositiveCone`. -/
@[simp]
theorem isPositiveCone_iff {K : Type*} [Field K] {P : Set K} :
    IsPositiveCone P ↔
      (0 : K) ∉ P ∧ (∀ {x y : K}, x ∈ P → y ∈ P → x + y ∈ P) ∧
        (∀ {x y : K}, x ∈ P → y ∈ P → x * y ∈ P) ∧
        (∀ x : K, x ≠ 0 → x ∈ P ∨ -x ∈ P) :=
  ⟨fun h ↦ ⟨h.zero_notMem, @h.add_mem, @h.mul_mem, h.trichotomy⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, @h2, @h3, h4⟩⟩

/-- A field `K` is orderable if it admits a positive cone. -/
def IsOrderableField (K : Type*) [Field K] : Prop :=
  ∃ P : Set K, IsPositiveCone P

/-- Unfolding characterization of `IsOrderableField`. -/
@[simp]
theorem isOrderableField_iff {K : Type*} [Field K] :
    IsOrderableField K ↔ ∃ P : Set K, IsPositiveCone P :=
  Iff.rfl

namespace IsPositiveCone

variable {K : Type*} [Field K] {P : Set K}

/-- No element `x` can belong to `P` simultaneously with `-x`. -/
theorem not_neg_mem (hP : IsPositiveCone P) {x : K} (hx : x ∈ P) : -x ∉ P := fun hnx ↦
  hP.zero_notMem (by simpa only [add_neg_cancel] using hP.add_mem hx hnx)

/-- Every nonzero square belongs to `P`. -/
theorem sq_mem (hP : IsPositiveCone P) {x : K} (hx : x ≠ 0) : x ^ 2 ∈ P := by
  rcases hP.trichotomy x hx with h | h
  · simpa only [sq] using hP.mul_mem h h
  · simpa only [sq, neg_mul_neg] using hP.mul_mem h h

/-- The multiplicative identity `1` belongs to every positive cone. -/
theorem one_mem (hP : IsPositiveCone P) : (1 : K) ∈ P := by
  simpa only [one_pow] using hP.sq_mem (one_ne_zero (α := K))

/-- `-1` never belongs to a positive cone. -/
theorem neg_one_notMem (hP : IsPositiveCone P) : (-1 : K) ∉ P :=
  hP.not_neg_mem hP.one_mem

/-- The multiplicative inverse of an element of `P` belongs to `P`. -/
theorem inv_mem (hP : IsPositiveCone P) {x : K} (hx : x ∈ P) : x⁻¹ ∈ P := by
  have hx0 : x ≠ 0 := fun h ↦ hP.zero_notMem (h ▸ hx)
  rcases hP.trichotomy x⁻¹ (inv_ne_zero hx0) with h | h
  · exact h
  · exfalso
    have hneg : (-1 : K) ∈ P := by
      have hm := hP.mul_mem hx h
      rwa [mul_neg, mul_inv_cancel₀ hx0] at hm
    exact hP.neg_one_notMem hneg

/-- Adjoining `0` to a positive cone `P` produces a `PaperLib.Field.IsSetOrdering`. -/
theorem isSetOrdering_insert_zero (hP : IsPositiveCone P) :
    PaperLib.Field.IsSetOrdering (insert (0 : K) P) where
  ne_univ h := by
    have hmem : (-1 : K) ∈ insert (0 : K) P := h ▸ Set.mem_univ (-1)
    rcases Set.mem_insert_iff.mp hmem with h0 | h1
    · exact neg_ne_zero.mpr one_ne_zero h0
    · exact hP.neg_one_notMem h1
  sq_mem x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact Set.mem_insert_of_mem 0 (hP.sq_mem hx)
  add_mem := by
    intro x y hx hy
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · simpa only [zero_add] using hy
    · rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · simpa only [add_zero] using hx
      · exact Set.mem_insert_of_mem 0 (hP.add_mem hx' hy')
  mul_mem := by
    intro x y hx hy
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · simp
    · rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · simp
      · exact Set.mem_insert_of_mem 0 (hP.mul_mem hx' hy')
  union_neg := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_neg, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · exact .inl (.inl hx)
    · rcases hP.trichotomy x hx with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)
  inter_neg := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_neg, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨rfl | hx, hnx⟩
      · rfl
      · rcases hnx with h0 | hnx'
        · exact neg_eq_zero.mp h0
        · exact absurd hnx' (hP.not_neg_mem hx)
    · rw [hx]
      exact ⟨.inl rfl, .inl neg_zero⟩

/-- A positive cone induces a strict `LinearOrder` on `K` via `x < y ↔ y - x ∈ P`. -/
@[instance_reducible]
noncomputable def toLinearOrder (hP : IsPositiveCone P) : LinearOrder K where
  le x y := x = y ∨ y - x ∈ P
  lt x y := y - x ∈ P
  le_refl x := .inl rfl
  le_trans := by
    rintro x y z (rfl | hxy) (rfl | hyz)
    · exact .inl rfl
    · exact .inr hyz
    · exact .inr hxy
    · refine .inr ?_
      have hsum := hP.add_mem hxy hyz
      rwa [sub_add_sub_cancel'] at hsum
  lt_iff_le_not_ge x y := by
    refine ⟨fun hxy ↦ ⟨.inr hxy, ?_⟩, ?_⟩
    · rintro (rfl | hyx)
      · rw [sub_self] at hxy
        exact hP.zero_notMem hxy
      · have hneg : -(y - x) ∈ P := by rwa [neg_sub]
        exact hP.not_neg_mem hxy hneg
    · rintro ⟨rfl | hxy, hnot⟩
      · exact absurd (.inl rfl) hnot
      · exact hxy
  le_antisymm := by
    rintro x y (rfl | hxy) h2
    · rfl
    · rcases h2 with rfl | hyx
      · rfl
      · have hneg : -(y - x) ∈ P := by rwa [neg_sub]
        exact absurd hneg (hP.not_neg_mem hxy)
  le_total x y := by
    by_cases hxy : x = y
    · exact .inl (.inl hxy)
    · rcases hP.trichotomy (y - x) (sub_ne_zero.mpr (Ne.symm hxy)) with h | h
      · exact .inl (.inr h)
      · rw [neg_sub] at h
        exact .inr (.inr h)
  toDecidableLE := Classical.decRel _

/-- Unfolding `≤` in `hP.toLinearOrder`. -/
theorem toLinearOrder_le_iff (hP : IsPositiveCone P) {x y : K} :
    @LE.le K hP.toLinearOrder.toLE x y ↔ x = y ∨ y - x ∈ P :=
  Iff.rfl

/-- Unfolding `<` in `hP.toLinearOrder`. -/
theorem toLinearOrder_lt_iff (hP : IsPositiveCone P) {x y : K} :
    @LT.lt K hP.toLinearOrder.toLT x y ↔ y - x ∈ P :=
  Iff.rfl

/-- Positive elements in `hP.toLinearOrder` are precisely elements of `P`. -/
theorem toLinearOrder_zero_lt_iff (hP : IsPositiveCone P) {x : K} :
    @LT.lt K hP.toLinearOrder.toLT 0 x ↔ x ∈ P := by
  rw [toLinearOrder_lt_iff, sub_zero]

/-- The linear order induced by a positive cone makes `K` a strict ordered ring. -/
theorem isStrictOrderedRing (hP : IsPositiveCone P) :
    @IsStrictOrderedRing K _ hP.toLinearOrder.toPartialOrder := by
  let _ : LinearOrder K := hP.toLinearOrder
  refine
    { add_le_add_left := ?_
      le_of_add_le_add_left := ?_
      zero_le_one := .inr (by simpa only [sub_zero] using hP.one_mem)
      mul_lt_mul_of_pos_left := ?_
      mul_lt_mul_of_pos_right := ?_ }
  · rintro x y (rfl | hxy) z
    · exact le_rfl
    · refine .inr ?_
      change (y + z) - (x + z) ∈ P
      rwa [add_sub_add_right_eq_sub]
  · rintro x y z (h | hxyz)
    · exact .inl (add_left_cancel h)
    · refine .inr ?_
      change (x + z) - (x + y) ∈ P at hxyz
      rwa [add_sub_add_left_eq_sub] at hxyz
  · intro x hx y z hyz
    change x - 0 ∈ P at hx
    change z - y ∈ P at hyz
    rw [sub_zero] at hx
    change x * z - x * y ∈ P
    rw [← mul_sub]
    exact hP.mul_mem hx hyz
  · intro x hx y z hyz
    change x - 0 ∈ P at hx
    change z - y ∈ P at hyz
    rw [sub_zero] at hx
    change z * x - y * x ∈ P
    rw [← sub_mul]
    exact hP.mul_mem hyz hx

end IsPositiveCone

/-- Removing `0` from a `PaperLib.Field.IsSetOrdering` yields a positive cone. -/
theorem isPositiveCone_sdiff_zero {K : Type*} [Field K] {S : Set K}
    (hS : PaperLib.Field.IsSetOrdering S) :
    IsPositiveCone (S \ {(0 : K)}) where
  zero_notMem h := h.2 rfl
  add_mem := by
    rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
    refine ⟨hS.add_mem hx hy, fun hsum ↦ hx0 ?_⟩
    have hny : -y ∈ S := by
      have hxeq : x = -y := eq_neg_of_add_eq_zero_left hsum
      rwa [← hxeq]
    have hyzero : y = 0 := hS.eq_zero_of_mem_of_neg_mem hy hny
    rw [hyzero, add_zero] at hsum
    exact hsum
  mul_mem := by
    rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
    exact ⟨hS.mul_mem hx hy, mul_ne_zero hx0 hy0⟩
  trichotomy x hx := by
    rcases hS.mem_or_neg_mem x with h | h
    · exact .inl ⟨h, hx⟩
    · exact .inr ⟨h, neg_ne_zero.mpr hx⟩

/-- A subset `P` of a field `K` is a positive cone if and only if `insert 0 P` is a
`Field.IsSetOrdering` and `0 ∉ P`. -/
theorem isPositiveCone_iff_isSetOrdering_insert_zero {K : Type*} [Field K] (P : Set K) :
    IsPositiveCone P ↔ PaperLib.Field.IsSetOrdering (insert (0 : K) P) ∧ (0 : K) ∉ P := by
  refine ⟨fun hP ↦ ⟨hP.isSetOrdering_insert_zero, hP.zero_notMem⟩, fun ⟨hS, h0⟩ ↦ ?_⟩
  have hPeq : P = insert (0 : K) P \ {(0 : K)} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ⟨.inr hx, fun h ↦ h0 (h ▸ hx)⟩, ?_⟩
    rintro ⟨rfl | hx, hx0⟩
    · exact absurd rfl hx0
    · exact hx
  rw [hPeq]
  exact isPositiveCone_sdiff_zero hS

/-- Canonical equivalence between positive cones and set-theoretic field orderings. -/
def positiveConeEquivSetOrdering (K : Type*) [Field K] :
    {P : Set K // IsPositiveCone P} ≃ {S : Set K // PaperLib.Field.IsSetOrdering S} where
  toFun P := ⟨insert (0 : K) P.1, P.2.isSetOrdering_insert_zero⟩
  invFun S := ⟨S.1 \ {(0 : K)}, isPositiveCone_sdiff_zero S.2⟩
  left_inv P := Subtype.ext <| by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ⟨.inr hx, fun h ↦ P.2.zero_notMem (h ▸ hx)⟩⟩
    rintro ⟨rfl | hx, hx0⟩
    · exact absurd rfl hx0
    · exact hx
  right_inv S := Subtype.ext <| by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (rfl | ⟨hx, _⟩)
      · exact S.2.zero_mem
      · exact hx
    · by_cases hx0 : x = 0
      · exact .inl hx0
      · exact .inr ⟨hx, hx0⟩

/-- In a strictly linearly ordered field, `{x : K | 0 < x}` is a positive cone. -/
theorem isPositiveCone_posSet (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    IsPositiveCone {x : K | 0 < x} where
  zero_notMem h := lt_irrefl 0 h
  add_mem hx hy := add_pos hx hy
  mul_mem hx hy := mul_pos hx hy
  trichotomy x hx := by
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · exact .inr (neg_pos.mpr hneg)
    · exact absurd rfl hx
    · exact .inl hpos

/-! ### 2. Unorderability of `ℂ` and Formal Reality Characterization -/

/-- `ℂ` is not orderable: neither `i ∈ P` nor `-i ∈ P` is consistent with the positive cone
axioms because `(±i)^2 = -1`, `(-1)^2 = 1`, and `-1 + 1 = 0 ∉ P`. -/
theorem complex_not_orderable : ¬ IsOrderableField ℂ := by
  rintro ⟨P, hP⟩
  have hnegOne : (-1 : ℂ) ∈ P := by
    rcases hP.trichotomy Complex.I Complex.I_ne_zero with hi | hni
    · have hm := hP.mul_mem hi hi
      rwa [Complex.I_mul_I] at hm
    · have hm := hP.mul_mem hni hni
      rwa [neg_mul_neg, Complex.I_mul_I] at hm
  have hone : (1 : ℂ) ∈ P := by
    have hm := hP.mul_mem hnegOne hnegOne
    rwa [neg_mul_neg, mul_one] at hm
  have hzero : (0 : ℂ) ∈ P := by
    have ha := hP.add_mem hnegOne hone
    rwa [neg_add_cancel] at ha
  exact hP.zero_notMem hzero

/-- A field `K` is orderable if and only if it is formally real. -/
theorem isOrderableField_iff_isFormallyReal (K : Type*) [Field K] :
    IsOrderableField K ↔ IsFormallyReal K := by
  have h1 : IsOrderableField K ↔ Nonempty {P : Set K // IsPositiveCone P} :=
    ⟨fun ⟨P, hP⟩ ↦ ⟨⟨P, hP⟩⟩, fun ⟨⟨P, hP⟩⟩ ↦ ⟨P, hP⟩⟩
  exact h1.trans <| (Equiv.nonempty_congr (positiveConeEquivSetOrdering K)).trans
    PaperLib.Field.isFormallyReal_iff_nonempty_isSetOrdering.symm

private theorem isSumNonzeroSq_exists_fin_sum_sq {K : Type*} [Ring K] {s : K}
    (hs : IsSumNonzeroSq s) :
    ∃ (n : ℕ) (x : Fin n → K), (∑ k : Fin n, x k ^ 2) = s ∧ ∃ k₀ : Fin n, x k₀ ≠ 0 := by
  induction hs with
  | @sq a ha =>
    refine ⟨1, fun _ ↦ a, ?_, ⟨0, ha⟩⟩
    simp [sq]
  | @sq_add a t ha _ ih =>
    obtain ⟨n, x, hsum, k₀, hk₀⟩ := ih
    refine ⟨n + 1, Fin.cons a x, ?_, ⟨0, ha⟩⟩
    rw [Fin.sum_univ_succ]
    simp only [sq] at hsum
    simp [sq, hsum]

/-- A field `K` is orderable if and only if for every `n ∈ ℕ` and `x₁, …, xₙ ∈ K`,
`∑_{k=1}^n x_k^2 = 0` implies `x_k = 0` for all `k`. -/
theorem isOrderableField_iff_forall_fin_sum_sq_eq_zero (K : Type*) [Field K] :
    IsOrderableField K ↔
      ∀ (n : ℕ) (x : Fin n → K), (∑ k : Fin n, x k ^ 2) = 0 → ∀ k : Fin n, x k = 0 := by
  refine ⟨fun ⟨P, hP⟩ n x hsum k ↦ ?_, fun hzero ↦ ?_⟩
  · let _ : LinearOrder K := hP.toLinearOrder
    have _ : IsStrictOrderedRing K := hP.isStrictOrderedRing
    have hsq : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x i ^ 2 := fun i _ ↦ sq_nonneg (x i)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg hsq).mp hsum k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp hk
  · rw [isOrderableField_iff_isFormallyReal]
    refine ⟨fun hsnz ↦ ?_⟩
    obtain ⟨n, x, hsum, k₀, hk₀⟩ := isSumNonzeroSq_exists_fin_sum_sq hsnz
    exact hk₀ (hzero n x hsum k₀)

/-! ### 3. Ordered Field Homomorphisms and Canonical `ℚ` Embedding -/

/-- A ring homomorphism between ordered fields is an ordered field homomorphism if it is strictly
order-preserving. -/
structure IsOrderedFieldHom {K L : Type*} [Field K] [LinearOrder K] [Field L] [LinearOrder L]
    (φ : K →+* L) : Prop where
  /-- `φ` preserves strict inequality. -/
  strictMono : StrictMono φ

/-- An ordered field embedding is an injective ordered field homomorphism. -/
structure IsOrderedFieldEmb {K L : Type*} [Field K] [LinearOrder K] [Field L] [LinearOrder L]
    (φ : K →+* L) : Prop extends IsOrderedFieldHom φ where
  /-- `φ` is injective. -/
  injective : Function.Injective φ

/-- Every ordered field homomorphism is automatically an ordered field embedding. -/
theorem IsOrderedFieldHom.isOrderedFieldEmb {K L : Type*} [Field K] [LinearOrder K]
    [Field L] [LinearOrder L] {φ : K →+* L} (hφ : IsOrderedFieldHom φ) :
    IsOrderedFieldEmb φ where
  strictMono := hφ.strictMono
  injective := hφ.strictMono.injective

/-- The canonical ordered field embedding `σ : ℚ →+*o K` into any ordered field `K`. -/
def canonicalRatEmbedding (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ℚ →+*o K where
  toRingHom := Rat.castHom K
  monotone' := Rat.cast_mono

/-- Applying `canonicalRatEmbedding K` evaluates to `(q : K)`. -/
theorem canonicalRatEmbedding_apply (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : ℚ) :
    canonicalRatEmbedding K q = (q : K) := by
  simp [canonicalRatEmbedding]

/-- `canonicalRatEmbedding K` satisfies `IsOrderedFieldEmb`. -/
theorem isOrderedFieldEmb_canonicalRatEmbedding (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    IsOrderedFieldEmb (canonicalRatEmbedding K).toRingHom where
  strictMono := Rat.cast_strictMono
  injective := Rat.cast_injective

/-- `canonicalRatEmbedding K` is the unique ordered ring homomorphism from `ℚ` into `K`. -/
theorem canonicalRatEmbedding_unique {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (φ : ℚ →+*o K) :
    φ = canonicalRatEmbedding K := by
  ext q
  exact map_ratCast φ.toRingHom q

/-- Explicit piecewise formulas for `canonicalRatEmbedding K` matching Remark `R:Q embedding`. -/
theorem canonicalRatEmbedding_formulas (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    canonicalRatEmbedding K 0 = 0 ∧
      (∀ n : ℕ, canonicalRatEmbedding K n = (n : ℕ) • (1 : K)) ∧
      (∀ n : ℕ, canonicalRatEmbedding K (-(n : ℚ)) = -canonicalRatEmbedding K n) ∧
      (∀ p q : ℤ, q ≠ 0 →
        canonicalRatEmbedding K ((p : ℚ) / (q : ℚ)) =
          canonicalRatEmbedding K p / canonicalRatEmbedding K q) := by
  refine ⟨map_zero _, fun n ↦ ?_, fun n ↦ map_neg _ _, fun p q _ ↦ map_div₀ _ _ _⟩
  simp [nsmul_eq_mul]

/-! ### 4. Inherited Order on the Field of Fractions -/

/-- The inherited positive cone on a field of fractions `K` of an ordered integral domain `L`:
fractions `x / y` where `x, y > 0` or `x, y < 0`. -/
def inheritedPositiveCone (L K : Type*) [CommRing L] [LinearOrder L]
    [Field K] [Algebra L K] : Set K :=
  {z : K | ∃ x y : L, y ≠ 0 ∧ z = algebraMap L K x / algebraMap L K y ∧
    ((0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0))}

/-- Unfolding membership in `inheritedPositiveCone L K`. -/
@[simp]
theorem mem_inheritedPositiveCone_iff {L K : Type*} [CommRing L] [LinearOrder L]
    [Field K] [Algebra L K] {z : K} :
    z ∈ inheritedPositiveCone L K ↔
      ∃ x y : L, y ≠ 0 ∧ z = algebraMap L K x / algebraMap L K y ∧
        ((0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) :=
  Iff.rfl

/-- Every element of `inheritedPositiveCone L K` can be written as `x / y` with `0 < x` and
`0 < y`. -/
theorem mem_inheritedPositiveCone_iff_pos_pos {L K : Type*} [CommRing L]
    [LinearOrder L] [IsStrictOrderedRing L] [Field K] [Algebra L K]
    {z : K} :
    z ∈ inheritedPositiveCone L K ↔
      ∃ x y : L, 0 < x ∧ 0 < y ∧ z = algebraMap L K x / algebraMap L K y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hy, hz, ⟨hx, hy'⟩ | ⟨hx, hy'⟩⟩
    · exact ⟨x, y, hx, hy', hz⟩
    · refine ⟨-x, -y, neg_pos.mpr hx, neg_pos.mpr hy', ?_⟩
      rw [hz, map_neg, map_neg, neg_div_neg_eq]
  · rintro ⟨x, y, hx, hy, hz⟩
    exact ⟨x, y, ne_of_gt hy, hz, .inl ⟨hx, hy⟩⟩

/-- The inherited positive cone on a field of fractions `K` of an ordered integral domain `L`
is a positive cone. -/
theorem isPositiveCone_inheritedPositiveCone (L K : Type*) [CommRing L]
    [LinearOrder L] [IsStrictOrderedRing L] [Field K] [Algebra L K] [IsFractionRing L K] :
    IsPositiveCone (inheritedPositiveCone L K) where
  zero_notMem h := by
    obtain ⟨x, y, hx, hy, h0⟩ := mem_inheritedPositiveCone_iff_pos_pos.mp h
    have hyK : algebraMap L K y ≠ 0 :=
      (map_ne_zero_iff (algebraMap L K) (IsFractionRing.injective L K)).mpr (ne_of_gt hy)
    have hxK : algebraMap L K x = 0 := (div_eq_zero_iff.mp h0.symm).resolve_right hyK
    have hx0 : x = 0 := (map_eq_zero_iff (algebraMap L K) (IsFractionRing.injective L K)).mp hxK
    exact ne_of_gt hx hx0
  add_mem := by
    intro z₁ z₂ hz₁ hz₂
    obtain ⟨x₁, y₁, hx₁, hy₁, rfl⟩ := mem_inheritedPositiveCone_iff_pos_pos.mp hz₁
    obtain ⟨x₂, y₂, hx₂, hy₂, rfl⟩ := mem_inheritedPositiveCone_iff_pos_pos.mp hz₂
    rw [mem_inheritedPositiveCone_iff_pos_pos]
    have hy₁K : algebraMap L K y₁ ≠ 0 :=
      (map_ne_zero_iff (algebraMap L K) (IsFractionRing.injective L K)).mpr (ne_of_gt hy₁)
    have hy₂K : algebraMap L K y₂ ≠ 0 :=
      (map_ne_zero_iff (algebraMap L K) (IsFractionRing.injective L K)).mpr (ne_of_gt hy₂)
    refine ⟨x₁ * y₂ + x₂ * y₁, y₁ * y₂,
      add_pos (mul_pos hx₁ hy₂) (mul_pos hx₂ hy₁), mul_pos hy₁ hy₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hy₁K hy₂K, mul_comm (algebraMap L K y₁)]
  mul_mem := by
    intro z₁ z₂ hz₁ hz₂
    obtain ⟨x₁, y₁, hx₁, hy₁, rfl⟩ := mem_inheritedPositiveCone_iff_pos_pos.mp hz₁
    obtain ⟨x₂, y₂, hx₂, hy₂, rfl⟩ := mem_inheritedPositiveCone_iff_pos_pos.mp hz₂
    rw [mem_inheritedPositiveCone_iff_pos_pos]
    refine ⟨x₁ * x₂, y₁ * y₂, mul_pos hx₁ hx₂, mul_pos hy₁ hy₂, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  trichotomy z hz := by
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := L) z
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have hx : x ≠ 0 := by
      intro hx0
      apply hz
      simp [hx0]
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · rcases lt_trichotomy y 0 with hyneg | rfl | hypos
      · exact .inl ⟨x, y, hy0, rfl, .inr ⟨hxneg, hyneg⟩⟩
      · exact absurd rfl hy0
      · refine .inr ⟨-x, y, hy0, ?_, .inl ⟨neg_pos.mpr hxneg, hypos⟩⟩
        rw [map_neg, neg_div]
    · exact absurd rfl hx
    · rcases lt_trichotomy y 0 with hyneg | rfl | hypos
      · refine .inr ⟨x, -y, neg_ne_zero.mpr hy0, ?_, .inl ⟨hxpos, neg_pos.mpr hyneg⟩⟩
        rw [map_neg, div_neg]
      · exact absurd rfl hy0
      · exact .inl ⟨x, y, hy0, rfl, .inl ⟨hxpos, hypos⟩⟩

/-- The order induced by `inheritedPositiveCone L K` restricts along `algebraMap L K` to the
given order on `L`. -/
theorem algebraMap_lt_algebraMap_iff_inherited {L K : Type*} [CommRing L]
    [LinearOrder L] [IsStrictOrderedRing L] [Field K] [Algebra L K] [IsFractionRing L K]
    (a b : L) :
    @LT.lt K (isPositiveCone_inheritedPositiveCone L K).toLinearOrder.toLT
      (algebraMap L K a) (algebraMap L K b) ↔ a < b := by
  rw [(isPositiveCone_inheritedPositiveCone L K).toLinearOrder_lt_iff,
    mem_inheritedPositiveCone_iff_pos_pos]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro ⟨x, y, hx, hy, hdiv⟩
    have hyK : algebraMap L K y ≠ 0 :=
      (map_ne_zero_iff (algebraMap L K) (IsFractionRing.injective L K)).mpr (ne_of_gt hy)
    have hmul : algebraMap L K ((b - a) * y) = algebraMap L K x := by
      rw [map_mul, map_sub]
      exact ((div_eq_iff hyK).mp hdiv.symm).symm
    have hmulL : (b - a) * y = x := IsFractionRing.injective L K hmul
    have hsub : 0 < b - a := by
      by_contra hle
      push Not at hle
      have hnonpos : (b - a) * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hy)
      rw [hmulL] at hnonpos
      exact not_lt_of_ge hnonpos hx
    exact sub_pos.mp hsub
  · refine ⟨b - a, 1, sub_pos.mpr hab, zero_lt_one, ?_⟩
    rw [map_sub, map_one, div_one]

/-- Uniqueness of the inherited order: any positive cone `P` on `K` extending `L` coincides with
`inheritedPositiveCone L K`. -/
theorem inheritedPositiveCone_unique {L K : Type*} [CommRing L]
    [LinearOrder L] [IsStrictOrderedRing L] [Field K] [Algebra L K] [IsFractionRing L K]
    {P : Set K} (hP : IsPositiveCone P)
    (hext : ∀ a b : L, a < b →
      @LT.lt K hP.toLinearOrder.toLT (algebraMap L K a) (algebraMap L K b)) :
    P = inheritedPositiveCone L K := by
  have hsub : inheritedPositiveCone L K ⊆ P := by
    intro z hz
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_inheritedPositiveCone_iff_pos_pos.mp hz
    have hxP : algebraMap L K x ∈ P := by
      have hlt := hext 0 x hx
      rwa [hP.toLinearOrder_lt_iff, map_zero, sub_zero] at hlt
    have hyP : algebraMap L K y ∈ P := by
      have hlt := hext 0 y hy
      rwa [hP.toLinearOrder_lt_iff, map_zero, sub_zero] at hlt
    rw [div_eq_mul_inv]
    exact hP.mul_mem hxP (hP.inv_mem hyP)
  ext z
  refine ⟨fun hzP ↦ ?_, fun hzI ↦ hsub hzI⟩
  by_contra hznotI
  have hz0 : z ≠ 0 := fun h ↦ hP.zero_notMem (h ▸ hzP)
  rcases (isPositiveCone_inheritedPositiveCone L K).trichotomy z hz0 with hpos | hneg
  · exact hznotI hpos
  · exact hP.not_neg_mem hzP (hsub hneg)

/-! ### 5. Non-Archimedean Orders on Rational Functions `ℝ(x)` -/

/-- The positive cone of rational functions in `RatFunc ℝ` that are eventually strictly positive
for all sufficiently large real arguments. -/
def ratFuncEventualPosCone : Set (RatFunc ℝ) :=
  {r : RatFunc ℝ | ∃ x₀ : ℝ, ∀ x > x₀, 0 < r.eval (RingHom.id ℝ) x}

/-- Unfolding membership in `ratFuncEventualPosCone`. -/
@[simp]
theorem mem_ratFuncEventualPosCone_iff {r : RatFunc ℝ} :
    r ∈ ratFuncEventualPosCone ↔ ∃ x₀ : ℝ, ∀ x > x₀, 0 < r.eval (RingHom.id ℝ) x :=
  Iff.rfl

/-- Strict positivity of `r.eval (RingHom.id ℝ) x` automatically guarantees nonvanishing of the
denominator at `x`. -/
theorem mem_ratFuncEventualPosCone_iff_denom_ne_zero {r : RatFunc ℝ} :
    r ∈ ratFuncEventualPosCone ↔
      ∃ x₀ : ℝ, ∀ x > x₀, r.denom.eval x ≠ 0 ∧ 0 < r.eval (RingHom.id ℝ) x := by
  refine ⟨fun ⟨x₀, hx⟩ ↦ ⟨x₀, fun x hx' ↦ ?_⟩, fun ⟨x₀, hx⟩ ↦ ⟨x₀, fun x hx' ↦ (hx x hx').2⟩⟩
  have hpos := hx x hx'
  refine ⟨?_, hpos⟩
  have hne : r.eval (RingHom.id ℝ) x ≠ 0 := ne_of_gt hpos
  simpa using RatFunc.eval₂_denom_ne_zero hne

/-- The positive cone on `ℝ[X]` consisting of polynomials with strictly positive leading
coefficient. -/
def polyLeadingPosCone : Set ℝ[X] :=
  {p : ℝ[X] | 0 < p.leadingCoeff}

/-- Unfolding membership in `polyLeadingPosCone`. -/
@[simp]
theorem mem_polyLeadingPosCone_iff {p : ℝ[X]} :
    p ∈ polyLeadingPosCone ↔ 0 < p.leadingCoeff :=
  Iff.rfl

/-- The positive cone on `RatFunc ℝ` inherited from the leading-coefficient order on `ℝ[X]`. -/
def ratFuncLeadingPosCone : Set (RatFunc ℝ) :=
  {r : RatFunc ℝ | ∃ p q : ℝ[X], q ≠ 0 ∧
    r = algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q ∧
    ((0 < p.leadingCoeff ∧ 0 < q.leadingCoeff) ∨ (p.leadingCoeff < 0 ∧ q.leadingCoeff < 0))}

/-- Unfolding membership in `ratFuncLeadingPosCone`. -/
@[simp]
theorem mem_ratFuncLeadingPosCone_iff {r : RatFunc ℝ} :
    r ∈ ratFuncLeadingPosCone ↔
      ∃ p q : ℝ[X], q ≠ 0 ∧
        r = algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q ∧
        ((0 < p.leadingCoeff ∧ 0 < q.leadingCoeff) ∨ (p.leadingCoeff < 0 ∧ q.leadingCoeff < 0)) :=
  Iff.rfl

private theorem poly_X_mul_divX_add_C (p : ℝ[X]) :
    Polynomial.X * p.divX + Polynomial.C (p.coeff 0) = p := by
  ext n
  cases n <;> simp

private theorem poly_divX_natDegree_eq {p : ℝ[X]} {d : ℕ} (hdeg : p.natDegree = d + 2) :
    p.divX.natDegree = d + 1 := by
  have hp0 : p ≠ 0 := by
    intro hp
    simp [hp] at hdeg
  have hlead0 : p.coeff (d + 2) ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hdiv0 : p.divX ≠ 0 := by
    intro hdiv
    have hc : p.divX.coeff (d + 1) = 0 := by simp [hdiv]
    rw [Polynomial.coeff_divX] at hc
    exact hlead0 hc
  have hdegX : (Polynomial.X * p.divX).natDegree = 1 + p.divX.natDegree := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hdiv0, Polynomial.natDegree_X]
  have hdegC : (Polynomial.C (p.coeff 0)).natDegree < (Polynomial.X * p.divX).natDegree := by
    rw [Polynomial.natDegree_C, hdegX]
    omega
  have htot : p.natDegree = (Polynomial.X * p.divX).natDegree := by
    conv_lhs => rw [← poly_X_mul_divX_add_C p]
    exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hdegC
  rw [htot, hdegX] at hdeg
  omega

private theorem poly_eval_eventually_ge_of_pos_deg {d : ℕ} :
    ∀ (p : ℝ[X]), p.natDegree = d + 1 → 0 < p.leadingCoeff →
      ∀ M : ℝ, ∃ x₀ : ℝ, ∀ x > x₀, M ≤ p.eval x := by
  induction d with
  | zero =>
    intro p hdeg hlead M
    have h1 : p.natDegree ≤ 1 := by omega
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one h1]
    have hcoeff1 : p.coeff 1 = p.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
    refine ⟨max 0 ((M - p.coeff 0) / p.leadingCoeff), fun x hx ↦ ?_⟩
    have hx2 : (M - p.coeff 0) / p.leadingCoeff < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hmul : M - p.coeff 0 < x * p.leadingCoeff := (div_lt_iff₀ hlead).mp hx2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      hcoeff1]
    linarith
  | succ d ih =>
    intro p hdeg hlead M
    have hp : Polynomial.X * p.divX + Polynomial.C (p.coeff 0) = p := poly_X_mul_divX_add_C p
    have hqdeg : p.divX.natDegree = d + 1 := poly_divX_natDegree_eq hdeg
    have hqlead : p.divX.leadingCoeff = p.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hqdeg, Polynomial.coeff_divX, Polynomial.leadingCoeff, hdeg]
    obtain ⟨x₁, hx₁⟩ := ih p.divX hqdeg (hqlead.symm ▸ hlead) 1
    refine ⟨max x₁ (max 1 (M - p.coeff 0)), fun x hx ↦ ?_⟩
    have hx_x₁ : x₁ < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hx_rest : max 1 (M - p.coeff 0) < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hx_one : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx_rest
    have hx_M : M - p.coeff 0 < x := lt_of_le_of_lt (le_max_right _ _) hx_rest
    have hqge : 1 ≤ p.divX.eval x := hx₁ x hx_x₁
    have hxq : x ≤ x * p.divX.eval x := le_mul_of_one_le_right (by linarith) hqge
    rw [← hp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linarith

private theorem poly_eval_eventually_pos {p : ℝ[X]} (hlead : 0 < p.leadingCoeff) :
    ∃ x₀ : ℝ, ∀ x > x₀, 0 < p.eval x := by
  cases hdeg : p.natDegree with
  | zero =>
    have hc : 0 < p.coeff 0 := by rwa [Polynomial.leadingCoeff, hdeg] at hlead
    have h0 : p.natDegree ≤ 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_le_zero h0]
    refine ⟨0, fun x _ ↦ ?_⟩
    simpa [Polynomial.eval_C] using hc
  | succ d =>
    obtain ⟨x₀, hx₀⟩ := poly_eval_eventually_ge_of_pos_deg p hdeg hlead 1
    exact ⟨x₀, fun x hx ↦ lt_of_lt_of_le zero_lt_one (hx₀ x hx)⟩

private theorem poly_eval_eventually_neg {p : ℝ[X]} (hlead : p.leadingCoeff < 0) :
    ∃ x₀ : ℝ, ∀ x > x₀, p.eval x < 0 := by
  have hneg : 0 < (-p).leadingCoeff := by
    rw [Polynomial.leadingCoeff_neg]
    exact neg_pos.mpr hlead
  obtain ⟨x₀, hx₀⟩ := poly_eval_eventually_pos hneg
  refine ⟨x₀, fun x hx ↦ ?_⟩
  have hpos := hx₀ x hx
  rw [Polynomial.eval_neg] at hpos
  linarith

private theorem ratFunc_eval_eq_div (r : RatFunc ℝ) (x : ℝ) :
    r.eval (RingHom.id ℝ) x = r.num.eval x / r.denom.eval x :=
  rfl

/-- The eventual positivity cone `ratFuncEventualPosCone` coincides with the
leading-coefficient inherited cone `ratFuncLeadingPosCone` (Examples `E:Rational Functions` and
`E:Rational Functions revisited`). -/
theorem ratFuncEventualPosCone_eq_ratFuncLeadingPosCone :
    ratFuncEventualPosCone = ratFuncLeadingPosCone := by
  ext r
  rw [mem_ratFuncEventualPosCone_iff, mem_ratFuncLeadingPosCone_iff]
  refine ⟨fun ⟨x₀, hx₀⟩ ↦ ?_, ?_⟩
  · have hr0 : r ≠ 0 := by
      intro hr
      have hpos := hx₀ (x₀ + 1) (by linarith)
      simp [hr] at hpos
    have hnum0 : r.num ≠ 0 := mt RatFunc.num_eq_zero_iff.mp hr0
    have hden0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
    have hnumLead0 : r.num.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hnum0
    have hdenLead0 : r.denom.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hden0
    refine ⟨r.num, r.denom, hden0, (RatFunc.num_div_denom r).symm, ?_⟩
    rcases lt_or_gt_of_ne hnumLead0 with hnumNeg | hnumPos
    · rcases lt_or_gt_of_ne hdenLead0 with hdenNeg | hdenPos
      · exact .inr ⟨hnumNeg, hdenNeg⟩
      · exfalso
        obtain ⟨x₁, hx₁⟩ := poly_eval_eventually_neg hnumNeg
        obtain ⟨x₂, hx₂⟩ := poly_eval_eventually_pos hdenPos
        let x := max x₀ (max x₁ x₂) + 1
        have hx_x₀ : x₀ < x := by
          have : x₀ ≤ max x₀ (max x₁ x₂) := le_max_left _ _
          linarith
        have hx_x₁ : x₁ < x := by
          have : x₁ ≤ max x₀ (max x₁ x₂) := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        have hx_x₂ : x₂ < x := by
          have : x₂ ≤ max x₀ (max x₁ x₂) := le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        have hpos := hx₀ x hx_x₀
        rw [ratFunc_eval_eq_div] at hpos
        have hdivneg : r.num.eval x / r.denom.eval x < 0 :=
          div_neg_of_neg_of_pos (hx₁ x hx_x₁) (hx₂ x hx_x₂)
        linarith
    · rcases lt_or_gt_of_ne hdenLead0 with hdenNeg | hdenPos
      · exfalso
        obtain ⟨x₁, hx₁⟩ := poly_eval_eventually_pos hnumPos
        obtain ⟨x₂, hx₂⟩ := poly_eval_eventually_neg hdenNeg
        let x := max x₀ (max x₁ x₂) + 1
        have hx_x₀ : x₀ < x := by
          have : x₀ ≤ max x₀ (max x₁ x₂) := le_max_left _ _
          linarith
        have hx_x₁ : x₁ < x := by
          have : x₁ ≤ max x₀ (max x₁ x₂) := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        have hx_x₂ : x₂ < x := by
          have : x₂ ≤ max x₀ (max x₁ x₂) := le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        have hpos := hx₀ x hx_x₀
        rw [ratFunc_eval_eq_div] at hpos
        have hdivneg : r.num.eval x / r.denom.eval x < 0 :=
          div_neg_of_pos_of_neg (hx₁ x hx_x₁) (hx₂ x hx_x₂)
        linarith
      · exact .inl ⟨hnumPos, hdenPos⟩
  · rintro ⟨p, q, hq0, hr_eq, hsigns⟩
    have hden0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
    have hqK : algebraMap ℝ[X] (RatFunc ℝ) q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr hq0
    have hdenK : algebraMap ℝ[X] (RatFunc ℝ) r.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr hden0
    have hcrossK : algebraMap ℝ[X] (RatFunc ℝ) (r.num * q) =
        algebraMap ℝ[X] (RatFunc ℝ) (r.denom * p) := by
      rw [map_mul, map_mul]
      have hdiv : algebraMap ℝ[X] (RatFunc ℝ) r.num / algebraMap ℝ[X] (RatFunc ℝ) r.denom =
          algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q :=
        (RatFunc.num_div_denom r).trans hr_eq
      rw [(div_eq_div_iff hdenK hqK).mp hdiv, mul_comm]
    have hcross : r.num * q = r.denom * p :=
      IsFractionRing.injective ℝ[X] (RatFunc ℝ) hcrossK
    have hleadEq : r.num.leadingCoeff * q.leadingCoeff = r.denom.leadingCoeff * p.leadingCoeff := by
      simpa only [Polynomial.leadingCoeff_mul] using congrArg Polynomial.leadingCoeff hcross
    have hdenLead0 : r.denom.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hden0
    have hsameSign : (0 < r.num.leadingCoeff ∧ 0 < r.denom.leadingCoeff) ∨
        (r.num.leadingCoeff < 0 ∧ r.denom.leadingCoeff < 0) := by
      rcases lt_or_gt_of_ne hdenLead0 with hdenNeg | hdenPos
      · refine .inr ⟨?_, hdenNeg⟩
        rcases hsigns with ⟨hpPos, hqPos⟩ | ⟨hpNeg, hqNeg⟩
        · have hprodNeg : r.num.leadingCoeff * q.leadingCoeff < 0 := by
            rw [hleadEq]
            exact mul_neg_of_neg_of_pos hdenNeg hpPos
          exact neg_of_mul_neg_left hprodNeg (le_of_lt hqPos)
        · have hprodPos : 0 < r.num.leadingCoeff * q.leadingCoeff := by
            rw [hleadEq]
            exact mul_pos_of_neg_of_neg hdenNeg hpNeg
          exact neg_of_mul_pos_left hprodPos (le_of_lt hqNeg)
      · refine .inl ⟨?_, hdenPos⟩
        rcases hsigns with ⟨hpPos, hqPos⟩ | ⟨hpNeg, hqNeg⟩
        · have hprodPos : 0 < r.num.leadingCoeff * q.leadingCoeff := by
            rw [hleadEq]
            exact mul_pos hdenPos hpPos
          exact pos_of_mul_pos_left hprodPos (le_of_lt hqPos)
        · have hprodNeg : r.num.leadingCoeff * q.leadingCoeff < 0 := by
            rw [hleadEq]
            exact mul_neg_of_pos_of_neg hdenPos hpNeg
          exact pos_of_mul_neg_left hprodNeg (le_of_lt hqNeg)
    rcases hsameSign with ⟨hnumPos, hdenPos⟩ | ⟨hnumNeg, hdenNeg⟩
    · obtain ⟨x₁, hx₁⟩ := poly_eval_eventually_pos hnumPos
      obtain ⟨x₂, hx₂⟩ := poly_eval_eventually_pos hdenPos
      refine ⟨max x₁ x₂, fun x hx ↦ ?_⟩
      rw [ratFunc_eval_eq_div]
      exact div_pos (hx₁ x (lt_of_le_of_lt (le_max_left _ _) hx))
        (hx₂ x (lt_of_le_of_lt (le_max_right _ _) hx))
    · obtain ⟨x₁, hx₁⟩ := poly_eval_eventually_neg hnumNeg
      obtain ⟨x₂, hx₂⟩ := poly_eval_eventually_neg hdenNeg
      refine ⟨max x₁ x₂, fun x hx ↦ ?_⟩
      rw [ratFunc_eval_eq_div]
      exact div_pos_of_neg_of_neg (hx₁ x (lt_of_le_of_lt (le_max_left _ _) hx))
        (hx₂ x (lt_of_le_of_lt (le_max_right _ _) hx))

private theorem poly_leadingCoeff_add_of_lt {p q : ℝ[X]} (h : p.natDegree < q.natDegree) :
    (p + q).leadingCoeff = q.leadingCoeff := by
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_add_eq_right_of_natDegree_lt h,
    Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_add]
  rfl

private theorem poly_leadingCoeff_add_of_eq {p q : ℝ[X]} (heq : p.natDegree = q.natDegree)
    (hne : p.leadingCoeff + q.leadingCoeff ≠ 0) :
    (p + q).leadingCoeff = p.leadingCoeff + q.leadingCoeff := by
  have hle : (p + q).natDegree ≤ q.natDegree := by
    calc (p + q).natDegree ≤ max p.natDegree q.natDegree := Polynomial.natDegree_add_le p q
      _ = q.natDegree := by rw [heq, max_self]
  have hcoeff : (p + q).coeff q.natDegree = p.leadingCoeff + q.leadingCoeff := by
    rw [Polynomial.coeff_add, Polynomial.leadingCoeff, Polynomial.leadingCoeff, heq]
  have hge : q.natDegree ≤ (p + q).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (hcoeff.symm ▸ hne)
  have hdeg : (p + q).natDegree = q.natDegree := Nat.le_antisymm hle hge
  rw [Polynomial.leadingCoeff, hdeg, hcoeff]

@[instance_reducible]
private noncomputable def polyLeadingLinearOrder : LinearOrder ℝ[X] where
  le p q := p = q ∨ 0 < (q - p).leadingCoeff
  lt p q := 0 < (q - p).leadingCoeff
  le_refl p := .inl rfl
  le_trans := by
    rintro p q r (rfl | hpq) (rfl | hqr)
    · exact .inl rfl
    · exact .inr hqr
    · exact .inr hpq
    · refine .inr ?_
      have hdecomp : r - p = (q - p) + (r - q) := by ring
      rw [hdecomp]
      rcases lt_trichotomy (q - p).natDegree (r - q).natDegree with hlt | heq | hgt
      · rwa [poly_leadingCoeff_add_of_lt hlt]
      · have hsum_pos : 0 < (q - p).leadingCoeff + (r - q).leadingCoeff := add_pos hpq hqr
        have hne : (q - p).leadingCoeff + (r - q).leadingCoeff ≠ 0 := ne_of_gt hsum_pos
        rwa [poly_leadingCoeff_add_of_eq heq hne]
      · rw [add_comm, poly_leadingCoeff_add_of_lt hgt]
        exact hpq
  lt_iff_le_not_ge p q := by
    refine ⟨fun hpq ↦ ⟨.inr hpq, ?_⟩, ?_⟩
    · rintro (rfl | hqp)
      · simp at hpq
      · have hneg : (p - q).leadingCoeff = -(q - p).leadingCoeff := by
          rw [← neg_sub q p, Polynomial.leadingCoeff_neg]
        linarith
    · rintro ⟨rfl | hpq, hnot⟩
      · exact absurd (.inl rfl) hnot
      · exact hpq
  le_antisymm := by
    rintro p q (rfl | hpq) h2
    · rfl
    · rcases h2 with rfl | hqp
      · rfl
      · have hneg : (p - q).leadingCoeff = -(q - p).leadingCoeff := by
          rw [← neg_sub q p, Polynomial.leadingCoeff_neg]
        linarith
  le_total p q := by
    by_cases hpq : p = q
    · exact .inl (.inl hpq)
    · have hne : (q - p).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hpq))
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · refine .inr (.inr ?_)
        rw [← neg_sub q p, Polynomial.leadingCoeff_neg]
        exact neg_pos.mpr hneg
      · exact .inl (.inr hpos)
  toDecidableLE := Classical.decRel _

private theorem polyLeadingStrictOrderedRing :
    @IsStrictOrderedRing ℝ[X] _ polyLeadingLinearOrder.toPartialOrder := by
  let _ : LinearOrder ℝ[X] := polyLeadingLinearOrder
  refine
    { add_le_add_left := ?_
      le_of_add_le_add_left := ?_
      zero_le_one := .inr (by simp)
      mul_lt_mul_of_pos_left := ?_
      mul_lt_mul_of_pos_right := ?_ }
  · rintro p q (rfl | hpq) r
    · exact le_rfl
    · refine .inr ?_
      change 0 < (q + r - (p + r)).leadingCoeff
      rwa [add_sub_add_right_eq_sub]
  · rintro p q r (h | hpqr)
    · exact .inl (add_left_cancel h)
    · refine .inr ?_
      change 0 < (p + r - (p + q)).leadingCoeff at hpqr
      rwa [add_sub_add_left_eq_sub] at hpqr
  · intro p hp q r hqr
    change 0 < (p - 0).leadingCoeff at hp
    change 0 < (r - q).leadingCoeff at hqr
    rw [sub_zero] at hp
    change 0 < (p * r - p * q).leadingCoeff
    rw [← mul_sub, Polynomial.leadingCoeff_mul]
    exact mul_pos hp hqr
  · intro p hp q r hqr
    change 0 < (p - 0).leadingCoeff at hp
    change 0 < (r - q).leadingCoeff at hqr
    rw [sub_zero] at hp
    change 0 < (r * p - q * p).leadingCoeff
    rw [← sub_mul, Polynomial.leadingCoeff_mul]
    exact mul_pos hqr hp

/-- `ratFuncLeadingPosCone` is a positive cone on `RatFunc ℝ`. -/
theorem isPositiveCone_ratFuncLeadingPosCone : IsPositiveCone ratFuncLeadingPosCone := by
  have hpos : ∀ p : ℝ[X], @LT.lt ℝ[X] polyLeadingLinearOrder.toLT 0 p ↔ 0 < p.leadingCoeff := by
    intro p
    change 0 < (p - 0).leadingCoeff ↔ 0 < p.leadingCoeff
    rw [sub_zero]
  have hneg : ∀ p : ℝ[X], @LT.lt ℝ[X] polyLeadingLinearOrder.toLT p 0 ↔ p.leadingCoeff < 0 := by
    intro p
    change 0 < (0 - p).leadingCoeff ↔ p.leadingCoeff < 0
    rw [zero_sub, Polynomial.leadingCoeff_neg, Left.neg_pos_iff]
  have heq : ratFuncLeadingPosCone =
      @inheritedPositiveCone ℝ[X] (RatFunc ℝ) _ polyLeadingLinearOrder _ _ := by
    ext r
    simp only [mem_ratFuncLeadingPosCone_iff, mem_inheritedPositiveCone_iff, hpos, hneg]
  rw [heq]
  exact @isPositiveCone_inheritedPositiveCone ℝ[X] (RatFunc ℝ) _
    polyLeadingLinearOrder polyLeadingStrictOrderedRing _ _ _

/-- `ratFuncEventualPosCone` is a positive cone on `RatFunc ℝ`. -/
theorem isPositiveCone_ratFuncEventualPosCone : IsPositiveCone ratFuncEventualPosCone := by
  rw [ratFuncEventualPosCone_eq_ratFuncLeadingPosCone]
  exact isPositiveCone_ratFuncLeadingPosCone

/-- The non-archimedean linear order on `RatFunc ℝ` generated by `ratFuncEventualPosCone`. -/
@[instance_reducible]
noncomputable def ratFuncLinearOrder : LinearOrder (RatFunc ℝ) :=
  isPositiveCone_ratFuncEventualPosCone.toLinearOrder

/-- `ratFuncLinearOrder` makes `RatFunc ℝ` a strict ordered ring. -/
theorem ratFuncIsStrictOrderedRing :
    @IsStrictOrderedRing (RatFunc ℝ) _ ratFuncLinearOrder.toPartialOrder :=
  isPositiveCone_ratFuncEventualPosCone.isStrictOrderedRing

/-- In `(RatFunc ℝ, ratFuncLinearOrder)`, `RatFunc.X` is infinitely large: `n < X` for every
`n : ℕ`. -/
theorem ratFunc_X_infinitely_large (n : ℕ) :
    @LT.lt (RatFunc ℝ) ratFuncLinearOrder.toLT (n : RatFunc ℝ) RatFunc.X := by
  rw [ratFuncLinearOrder, isPositiveCone_ratFuncEventualPosCone.toLinearOrder_lt_iff,
    mem_ratFuncEventualPosCone_iff]
  refine ⟨(n : ℝ), fun x hx ↦ ?_⟩
  have hn : ((n : ℕ) : RatFunc ℝ) = RatFunc.C (n : ℝ) := by
    rw [← RatFunc.algebraMap_eq_C, map_natCast]
  have hdiff : RatFunc.X - RatFunc.C (n : ℝ) =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (n : ℝ)) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [hn, hdiff, RatFunc.eval_algebraMap]
  change 0 < (Polynomial.X - Polynomial.C (n : ℝ)).eval x
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  linarith

/-- In `(RatFunc ℝ, ratFuncLinearOrder)`, `(RatFunc.X)⁻¹` is a positive infinitesimal:
`0 < X⁻¹` and `X⁻¹ < n⁻¹` for every `n : ℕ` with `0 < n`. -/
theorem ratFunc_X_inv_pos_infinitesimal (n : ℕ) (hn : 0 < n) :
    @LT.lt (RatFunc ℝ) ratFuncLinearOrder.toLT 0 (RatFunc.X : RatFunc ℝ)⁻¹ ∧
      @LT.lt (RatFunc ℝ) ratFuncLinearOrder.toLT (RatFunc.X : RatFunc ℝ)⁻¹ (n : RatFunc ℝ)⁻¹ := by
  let _ : LinearOrder (RatFunc ℝ) := ratFuncLinearOrder
  have _ : IsStrictOrderedRing (RatFunc ℝ) := ratFuncIsStrictOrderedRing
  have hXpos : (0 : RatFunc ℝ) < RatFunc.X := by
    simpa only [Nat.cast_zero] using ratFunc_X_infinitely_large 0
  have hnpos : (0 : RatFunc ℝ) < (n : RatFunc ℝ) := Nat.cast_pos.mpr hn
  have hXinvPos : (0 : RatFunc ℝ) < (RatFunc.X : RatFunc ℝ)⁻¹ := inv_pos.mpr hXpos
  refine ⟨hXinvPos, ?_⟩
  exact (inv_lt_inv₀ hXpos hnpos).mpr (ratFunc_X_infinitely_large n)

/-! ### 6. Non-Archimedean Orders on Laurent Series `Lex ℝ⸨X⸩` -/

/-- The positive cone on `Lex ℝ⸨X⸩` defined by strict positivity of the leading (lowest-degree)
coefficient (`Examples E:Laurent Series` and `E:Laurent Series 2`). -/
def laurentLexPosCone : Set (Lex ℝ⸨X⸩) :=
  {f : Lex ℝ⸨X⸩ | 0 < (ofLex f).leadingCoeff}

/-- Unfolding membership in `laurentLexPosCone`. -/
@[simp]
theorem mem_laurentLexPosCone_iff {f : Lex ℝ⸨X⸩} :
    f ∈ laurentLexPosCone ↔ 0 < (ofLex f).leadingCoeff :=
  Iff.rfl

/-- `laurentLexPosCone` coincides with `{f : Lex ℝ⸨X⸩ | 0 < f}` and is a positive cone. -/
theorem laurentLexPosCone_eq_posSet :
    laurentLexPosCone = {f : Lex ℝ⸨X⸩ | 0 < f} := by
  ext f
  exact HahnSeries.leadingCoeff_pos_iff (x := f)

/-- `laurentLexPosCone` is a positive cone on `Lex ℝ⸨X⸩`. -/
theorem isPositiveCone_laurentLexPosCone : IsPositiveCone laurentLexPosCone := by
  rw [laurentLexPosCone_eq_posSet]
  exact isPositiveCone_posSet (Lex ℝ⸨X⸩)

private theorem ofLex_natCast_eq_single (n : ℕ) :
    ofLex (n : Lex ℝ⸨X⸩) = HahnSeries.single (0 : ℤ) (n : ℝ) := by
  induction n with
  | zero =>
    simp [HahnSeries.single_eq_zero]
  | succ n ih =>
    rw [Nat.cast_succ, ofLex_add, ofLex_one, ih, Nat.cast_succ,
      ← HahnSeries.single_zero_one, ← HahnSeries.single_add]

private theorem ofLex_natCast_inv_eq_single (n : ℕ) :
    ofLex ((n : Lex ℝ⸨X⸩)⁻¹) = HahnSeries.single (0 : ℤ) ((n : ℝ)⁻¹) := by
  have h1 : (n : Lex ℝ⸨X⸩) = toLex (HahnSeries.single (0 : ℤ) (n : ℝ)) :=
    ofLex.injective (ofLex_natCast_eq_single n)
  have h2 : (HahnSeries.single (0 : ℤ) (n : ℝ))⁻¹ = HahnSeries.single (0 : ℤ) ((n : ℝ)⁻¹) := by
    rw [HahnSeries.inv_single, neg_zero]
  have h3 : (n : Lex ℝ⸨X⸩)⁻¹ = toLex ((HahnSeries.single (0 : ℤ) (n : ℝ))⁻¹) := by
    rw [h1]
    rfl
  rw [h3, h2, ofLex_toLex]

/-- In `Lex ℝ⸨X⸩`, `toLex (HahnSeries.single (-1) 1)` (representing `x` in Example
`E:Laurent Series`) is infinitely large. -/
theorem laurent_single_neg_one_infinitely_large (n : ℕ) :
    (n : Lex ℝ⸨X⸩) < toLex (HahnSeries.single (-1 : ℤ) (1 : ℝ)) := by
  rw [HahnSeries.lt_iff]
  refine ⟨-1, fun j hj ↦ ?_, ?_⟩
  · rw [ofLex_natCast_eq_single, ofLex_toLex,
      HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_single_of_ne (ne_of_lt hj)]
  · rw [ofLex_natCast_eq_single, ofLex_toLex,
      HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_single_same]
    exact zero_lt_one

/-- In `Lex ℝ⸨X⸩`, `toLex (HahnSeries.single 1 1)` (representing `1/x` in Example
`E:Laurent Series` and `x` in Example `E:Laurent Series 2`) is a positive infinitesimal. -/
theorem laurent_single_one_pos_infinitesimal (n : ℕ) (hn : 0 < n) :
    (0 : Lex ℝ⸨X⸩) < toLex (HahnSeries.single (1 : ℤ) (1 : ℝ)) ∧
      toLex (HahnSeries.single (1 : ℤ) (1 : ℝ)) < (n : Lex ℝ⸨X⸩)⁻¹ := by
  have hpos : (0 : Lex ℝ⸨X⸩) < toLex (HahnSeries.single (1 : ℤ) (1 : ℝ)) := by
    rw [← HahnSeries.leadingCoeff_pos_iff, ofLex_toLex, HahnSeries.leadingCoeff_of_single]
    exact zero_lt_one
  refine ⟨hpos, ?_⟩
  rw [HahnSeries.lt_iff]
  refine ⟨0, fun j hj ↦ ?_, ?_⟩
  · rw [ofLex_toLex, ofLex_natCast_inv_eq_single,
      HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_single_of_ne (by omega)]
  · rw [ofLex_toLex, ofLex_natCast_inv_eq_single,
      HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_single_same]
    exact inv_pos.mpr (Nat.cast_pos.mpr hn)

/-- The formal Laurent series `∑_{n=1}^∞ x^{-n}` (represented in `Lex ℝ⸨X⸩` with `X = x^{-1}`)
from Example `E:Laurent Series`. -/
def laurentRecipSeries : Lex ℝ⸨X⸩ :=
  toLex <| HahnSeries.ofSuppBddBelow (fun k : ℤ ↦ if 1 ≤ k then (1 : ℝ) else 0)
    ⟨1, by
      intro k hk
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at hk
      exact hk⟩

/-- Coefficient formula for `laurentRecipSeries`. -/
@[simp]
theorem laurentRecipSeries_coeff (k : ℤ) :
    (ofLex laurentRecipSeries).coeff k = if 1 ≤ k then (1 : ℝ) else 0 := by
  dsimp [laurentRecipSeries]
  rfl

/-- `laurentRecipSeries` is a positive infinitesimal in `Lex ℝ⸨X⸩`. -/
theorem laurentRecipSeries_pos_infinitesimal (n : ℕ) (hn : 0 < n) :
    0 < laurentRecipSeries ∧ laurentRecipSeries < (n : Lex ℝ⸨X⸩)⁻¹ := by
  have hpos : 0 < laurentRecipSeries := by
    rw [HahnSeries.lt_iff]
    refine ⟨1, fun j hj ↦ ?_, ?_⟩
    · simp [laurentRecipSeries_coeff, show ¬(1 ≤ j) by omega]
    · simp [laurentRecipSeries_coeff]
  refine ⟨hpos, ?_⟩
  rw [HahnSeries.lt_iff]
  refine ⟨0, fun j hj ↦ ?_, ?_⟩
  · rw [laurentRecipSeries_coeff, ofLex_natCast_inv_eq_single,
      HahnSeries.coeff_single_of_ne (by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · rw [laurentRecipSeries_coeff, ofLex_natCast_inv_eq_single, HahnSeries.coeff_single_same,
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
    exact inv_pos.mpr (Nat.cast_pos.mpr hn)

/-- The formal Laurent series `∑_{n=1}^∞ n! x^n` in `Lex ℝ⸨X⸩` from Example `E:Laurent Series 2`
(divergent everywhere on `ℝ \ {0}`, yet a positive infinitesimal in `Lex ℝ⸨X⸩`). -/
def laurentFactorialSeries : Lex ℝ⸨X⸩ :=
  toLex <| HahnSeries.ofSuppBddBelow
    (fun k : ℤ ↦ if 1 ≤ k then (k.natAbs.factorial : ℝ) else 0)
    ⟨1, by
      intro k hk
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Nat.cast_eq_zero] at hk
      by_contra hlt
      push Not at hlt
      exact hk (by omega)⟩

/-- Coefficient formula for `laurentFactorialSeries`. -/
@[simp]
theorem laurentFactorialSeries_coeff (k : ℤ) :
    (ofLex laurentFactorialSeries).coeff k =
      if 1 ≤ k then (k.natAbs.factorial : ℝ) else 0 := by
  dsimp [laurentFactorialSeries]
  rfl

/-- `laurentFactorialSeries` is a positive infinitesimal in `Lex ℝ⸨X⸩`. -/
theorem laurentFactorialSeries_pos_infinitesimal (n : ℕ) (hn : 0 < n) :
    0 < laurentFactorialSeries ∧ laurentFactorialSeries < (n : Lex ℝ⸨X⸩)⁻¹ := by
  have hpos : 0 < laurentFactorialSeries := by
    rw [HahnSeries.lt_iff]
    refine ⟨1, fun j hj ↦ ?_, ?_⟩
    · simp [laurentFactorialSeries_coeff, show ¬(1 ≤ j) by omega]
    · simp [laurentFactorialSeries_coeff]
  refine ⟨hpos, ?_⟩
  rw [HahnSeries.lt_iff]
  refine ⟨0, fun j hj ↦ ?_, ?_⟩
  · rw [laurentFactorialSeries_coeff, ofLex_natCast_inv_eq_single,
      HahnSeries.coeff_single_of_ne (by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · rw [laurentFactorialSeries_coeff, ofLex_natCast_inv_eq_single, HahnSeries.coeff_single_same,
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
    exact inv_pos.mpr (Nat.cast_pos.mpr hn)

end Papers.arxiv_0809_4322
