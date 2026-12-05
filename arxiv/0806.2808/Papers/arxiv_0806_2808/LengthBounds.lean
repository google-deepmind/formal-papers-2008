module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tirdad Sharif, "A tight closure approach to a
result of G. Faltings", arXiv:0806.2808 (v1, 2008-06-17), https://arxiv.org/abs/0806.2808.
Original paper copyright (c) 2008 Tirdad Sharif, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
public import PaperLib.RingTheory.Frobenius.BracketPower.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.RegularLocalRing.Defs

import PaperLib.RingTheory.KrullDimension.DimensionDrop
import PaperLib.RingTheory.KrullDimension.Product
import PaperLib.RingTheory.KrullDimension.SystemOfParameters
import PaperLib.RingTheory.ReesAlgebra.Deformation
import PaperLib.RingTheory.Regular.QuasiRegular.Basic
import PaperLib.RingTheory.Regular.QuasiRegular.Matsumura
import PaperLib.RingTheory.RegularLocalRing.SmallColength
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Length Bounds for Parameter Bracket Powers and Regular Local Ring Homotheties

This module formalizes the two commutative-algebraic length estimates needed in Tirdad Sharif's
tight-closure proof of Faltings' criterion (arXiv:0806.2808v1, Section 2):

1. **Lower bound on Frobenius bracket powers of parameter ideals** (`IsLocalRing`):
   For any Noetherian local ring `(A, 𝔪)` of exponential characteristic `p`, any system of
   parameters `a : Fin t → A`, and any `n : ℕ`, the quotient `A ⧸ (Ideal.span (Set.range a))^[p^n]`
   has finite length at least `(p ^ n) ^ t`. The proof reduces to a `t`-dimensional Noetherian
   local domain `D = A ⧸ P`, proves analytic independence of a system of parameters via the
   extended Rees algebra `extendedReesAlgebra 𝔮` and local dimension drop, and compares the
   asymptotic growth of `length (D ⧸ 𝔮 ^ (N * q))` and `length (D ⧸ (𝔮^[q]) ^ N)`.
2. **Upper bound on homothety kernels in regular local rings** (`IsRegularLocalRing`):
   For a `t`-dimensional regular local ring `(Q, 𝔪)` (`t ≥ 1`), `1 ≤ d ≤ c`, and
   `u ∉ 𝔪 ^ (d + 1)`, multiplication by `u` on `Q ⧸ 𝔪 ^ c` has kernel contained in
   `𝔪 ^ (c - d) ⧸ 𝔪 ^ c`, giving
   `length (ker (lsmul u)) = length (coker (lsmul u)) ≤ d * c ^ (t - 1)`.

## Main declarations

* `IsLocalRing.isFiniteLength_quotient_frobeniusBracketPow`: finiteness of
  `A ⧸ (Ideal.span (Set.range a)).frobeniusBracketPow p n`.
* `IsLocalRing.pow_le_length_quotient_frobeniusBracketPow`: lower bound
  `((p ^ n) ^ t : ℕ∞) ≤ Module.length A (A ⧸ (Ideal.span (Set.range a)).frobeniusBracketPow p n)`.
* `IsRegularLocalRing.length_quotient_maximalIdeal_pow_sub_le`: upper bound on
  `Module.length Q (↥(maximalIdeal Q ^ (c - d)) ⧸ Submodule.comap _ (maximalIdeal Q ^ c))`.
* `IsRegularLocalRing.ker_homothety_le_maximalIdeal_pow_sub`: homothety order bound
  `u ∉ 𝔪 ^ (d + 1)` and `u * x ∈ 𝔪 ^ c` imply `x ∈ 𝔪 ^ (c - d)`.
* `IsRegularLocalRing.length_ker_lsmul_eq_length_quotient_range`: kernel-cokernel length equality
  for endomorphisms of `Q ⧸ 𝔪 ^ c`.
* `IsRegularLocalRing.length_ker_lsmul_le_of_notMem_maximalIdeal_pow`: upper bound on
  `Module.length Q (LinearMap.ker (LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u))`.
* `IsRegularLocalRing.length_quotient_range_lsmul_le_of_notMem_maximalIdeal_pow`: upper bound
  on the cokernel length of `LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u`.

## Source correspondence

* `main.tex` (Theorem 2.5, Equations `(2.5.1)` and `(2.5.2)`).
  All declarations live under `namespace Papers.«arxiv-0806.2808»`.
-/

@[expose] public section

open IsLocalRing RingTheory.Sequence
open scoped LaurentPolynomial

namespace Papers.arxiv_0806_2808

/-! ### Combinatorial and filtration length helpers -/

section Helpers

private lemma card_finsupp_degree_eq (t m : ℕ) :
    Fintype.card {α : Fin t →₀ ℕ // α.degree = m} = (t + m - 1).choose m := by
  classical
  let s : Finset (Fin t) := Finset.univ
  have heq : Fintype.card {α : Fin t →₀ ℕ // α.degree = m} = (s.finsuppAntidiag m).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun α ↦ ⟨α.1, Finset.mem_finsuppAntidiag.mpr ⟨by
          simpa [Finsupp.degree_eq_sum] using α.2, fun i _ ↦ Finset.mem_univ i⟩⟩
        invFun := fun α ↦ ⟨α.1, by
          have h := (Finset.mem_finsuppAntidiag.mp α.2).1
          simpa [Finsupp.degree_eq_sum] using h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp [s]

private lemma choose_add_sub_one_comm {t m : ℕ} (ht : 1 ≤ t) :
    (t + m - 1).choose m = (m + t - 1).choose (t - 1) := by
  have h1 : t + m - 1 = m + t - 1 := by omega
  have h2 : t + m - 1 - m = t - 1 := by omega
  rw [← Nat.choose_symm (by omega : m ≤ t + m - 1), h2, h1]

private lemma sum_choose_add_sub_one {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    ∑ m ∈ Finset.range k, (m + t - 1).choose (t - 1) = (k + t - 1).choose t := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    exact (Nat.choose_eq_zero_of_lt (by omega : t - 1 < t)).symm
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (k + t - 1).choose t = (k + (t - 1)).choose ((t - 1) + 1) := by
      congr 1 <;> omega
    have h2 : (k + t - 1).choose (t - 1) = (k + (t - 1)).choose (t - 1) := by
      congr 1; omega
    have h3 : (k + 1 + t - 1).choose t = (k + (t - 1) + 1).choose ((t - 1) + 1) := by
      congr 1 <;> omega
    rw [h1, h2, h3, add_comm ((k + (t - 1)).choose ((t - 1) + 1)), Nat.choose_succ_succ]

private lemma choose_add_sub_one_le_pow {c : ℕ} (hc : 1 ≤ c) (k : ℕ) :
    (c - 1 + k).choose k ≤ c ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * (c - 1 + (k + 1)).choose (k + 1) ≤ (k + 1) * c ^ (k + 1) := by
      have hrec : (c - 1 + (k + 1)).choose (k + 1) * (k + 1) =
          (c - 1 + k + 1) * (c - 1 + k).choose k := by
        have h := Nat.add_one_mul_choose_eq (c - 1 + k) k
        simpa [add_assoc, mul_comm] using h.symm
      have hck : c - 1 + k + 1 = c + k := by omega
      have hineq : c + k ≤ c * (k + 1) := by
        calc c + k = c + 1 * k := by ring
          _ ≤ c + c * k := Nat.add_le_add_left (Nat.mul_le_mul_right k hc) c
          _ = c * (k + 1) := by ring
      calc (k + 1) * (c - 1 + (k + 1)).choose (k + 1)
          = (c - 1 + (k + 1)).choose (k + 1) * (k + 1) := mul_comm _ _
        _ = (c + k) * (c - 1 + k).choose k := by rw [hrec, hck]
        _ ≤ (c * (k + 1)) * c ^ k := Nat.mul_le_mul hineq ih
        _ = (k + 1) * c ^ (k + 1) := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

private lemma factorial_mul_choose_bounds {a t : ℕ} :
    a ^ t ≤ t.factorial * (a + t - 1).choose t ∧
      t.factorial * (a + t - 1).choose t ≤ (a + t - 1) ^ t := by
  have hdesc : t.factorial * (a + t - 1).choose t = (a + t - 1).descFactorial t :=
    (Nat.descFactorial_eq_factorial_mul_choose (a + t - 1) t).symm
  rw [hdesc, Nat.descFactorial_eq_prod_range]
  constructor
  · calc a ^ t = ∏ _i ∈ Finset.range t, a := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range t, (a + t - 1 - i) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          omega
  · calc ∏ i ∈ Finset.range t, (a + t - 1 - i)
        ≤ ∏ _i ∈ Finset.range t, (a + t - 1) :=
          Finset.prod_le_prod fun i _ ↦ Nat.sub_le _ _
      _ = (a + t - 1) ^ t := by rw [Finset.prod_const, Finset.card_range]

private lemma length_quotient_ideal_pow_eq_sum {R : Type*} [CommRing R] (I : Ideal R) (N : ℕ) :
    Module.length R (R ⧸ I ^ N) = ∑ m ∈ Finset.range N, Module.length R (I.GradedPiece m) := by
  induction N with
  | zero =>
    have : Subsingleton (R ⧸ I ^ 0) := Submodule.Quotient.subsingleton_iff.mpr (by simp)
    simp [Module.length_eq_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
      (Ideal.pow_le_pow_right (Nat.le_succ m))).trans (add_comm _ _)

private lemma length_quotient_pow_sub_eq_sum {R : Type*} [CommRing R] (I : Ideal R)
    {a b : ℕ} (hab : a ≤ b) :
    Module.length R (↥(I ^ a) ⧸ Submodule.comap (I ^ a).subtype (I ^ b)) =
      ∑ m ∈ Finset.Ico a b, Module.length R (I.GradedPiece m) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp hab
    subst ha0
    have : Subsingleton (↥(I ^ 0) ⧸ Submodule.comap (I ^ 0).subtype (I ^ 0)) :=
      Submodule.Quotient.subsingleton_iff.mpr (by ext x; simp)
    simp [Module.length_eq_zero]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have : Subsingleton (↥(I ^ (b + 1)) ⧸
          Submodule.comap (I ^ (b + 1)).subtype (I ^ (b + 1))) :=
        Submodule.Quotient.subsingleton_iff.mpr (by ext x; simp)
      simp [Module.length_eq_zero]
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab', ← ih hab']
      let N : Submodule R ↥(I ^ a) := Submodule.comap (I ^ a).subtype (I ^ b)
      let P : Submodule R ↥(I ^ a) := Submodule.comap (I ^ a).subtype (I ^ (b + 1))
      have hPN : P ≤ N := fun x hx ↦ Ideal.pow_le_pow_right (Nat.le_succ b) hx
      rw [TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hPN, add_comm]
      congr 1
      have hba : I ^ b ≤ I ^ a := Ideal.pow_le_pow_right hab'
      let eN : ↥N ≃ₗ[R] ↥(I ^ b) :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, hba y.2⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let eQ : (↥N ⧸ P.comap N.subtype) ≃ₗ[R] I.GradedPiece b :=
        Submodule.Quotient.equiv (P.comap N.subtype)
          (Submodule.comap (I ^ b).subtype (I ^ (b + 1))) eN (by
            ext x
            simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
              LinearEquiv.coe_coe, Subtype.exists]
            constructor
            · rintro ⟨a₁, ha₁, hb₁, ha_mem, rfl⟩
              exact ha_mem
            · intro hx
              exact ⟨x.1, hba x.2, x.2, hx, rfl⟩)
      exact eQ.length_eq

private lemma length_quotient_pow_sub_of_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I = J) (a b : ℕ) :
    Module.length R (↥(I ^ a) ⧸ Submodule.comap (I ^ a).subtype (I ^ b)) =
      Module.length R (↥(J ^ a) ⧸ Submodule.comap (J ^ a).subtype (J ^ b)) := by
  cases h
  rfl

private lemma length_gradedPiece_of_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I = J) (m : ℕ) :
    Module.length R (I.GradedPiece m) = Module.length R (J.GradedPiece m) := by
  cases h
  rfl

private lemma pow_le_of_mul_pow_le {t q L : ℕ} (ht : 1 ≤ t)
    (h : ∀ N : ℕ, 1 ≤ N → (N * q) ^ t ≤ (N + t - 1) ^ t * L) : q ^ t ≤ L := by
  by_contra! hlt
  have hL1 : L + 1 ≤ q ^ t := hlt
  have hpoly : ∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, 1 ≤ M →
      (M + 1) ^ k ≤ M ^ k + 3 ^ k * M ^ (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro M _; simp
    | succ k hk ih =>
      intro M hM
      have hMpow : M ^ (k - 1) ≤ M ^ k := Nat.pow_le_pow_right hM (Nat.sub_le k 1)
      have h3pow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      calc (M + 1) ^ (k + 1)
          = (M + 1) ^ k * (M + 1) := pow_succ (M + 1) k
        _ ≤ (M ^ k + 3 ^ k * M ^ (k - 1)) * (M + 1) := Nat.mul_le_mul_right (M + 1) (ih M hM)
        _ = M ^ (k + 1) + M ^ k + 3 ^ k * (M ^ (k - 1) * M) + 3 ^ k * M ^ (k - 1) := by ring
        _ = M ^ (k + 1) + M ^ k + 3 ^ k * M ^ k + 3 ^ k * M ^ (k - 1) := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
        _ ≤ M ^ (k + 1) + 3 ^ k * M ^ k + 3 ^ k * M ^ k + 3 ^ k * M ^ k := by
            gcongr
            exact le_mul_of_one_le_left (Nat.zero_le _) h3pow
        _ = M ^ (k + 1) + 3 ^ (k + 1) * M ^ (k + 1 - 1) := by
            rw [Nat.add_sub_cancel, pow_succ']; ring
  let M : ℕ := 3 ^ t * L + 1
  have hM : 1 ≤ M := by omega
  have hNt := h (M * t) (Nat.mul_pos hM ht)
  have hle1 : (M * t) ^ t * (L + 1) ≤ (M * t + t - 1) ^ t * L := by
    calc (M * t) ^ t * (L + 1)
        ≤ (M * t) ^ t * q ^ t := Nat.mul_le_mul_left _ hL1
      _ = (M * t * q) ^ t := (Nat.mul_pow (M * t) q t).symm
      _ ≤ (M * t + t - 1) ^ t * L := hNt
  have hle2 : (M * t + t - 1) ^ t * L ≤ ((M + 1) * t) ^ t * L := by
    refine Nat.mul_le_mul_right L (Nat.pow_le_pow_left ?_ t)
    have heq : M * t + t = (M + 1) * t := by ring
    rw [heq]
    exact Nat.sub_le ((M + 1) * t) 1
  have hle3 : M ^ t * (L + 1) * t ^ t ≤ (M + 1) ^ t * L * t ^ t := by
    calc M ^ t * (L + 1) * t ^ t
        = (M * t) ^ t * (L + 1) := by rw [Nat.mul_pow]; ring
      _ ≤ ((M + 1) * t) ^ t * L := hle1.trans hle2
      _ = (M + 1) ^ t * L * t ^ t := by rw [Nat.mul_pow]; ring
  have hmain : M ^ t * (L + 1) ≤ (M + 1) ^ t * L :=
    Nat.le_of_mul_le_mul_right hle3 (pow_pos ht t)
  have hstrict : (M + 1) ^ t * L < M ^ t * (L + 1) := by
    calc (M + 1) ^ t * L
        ≤ (M ^ t + 3 ^ t * M ^ (t - 1)) * L := Nat.mul_le_mul_right L (hpoly t ht M hM)
      _ = M ^ t * L + (3 ^ t * L) * M ^ (t - 1) := by ring
      _ < M ^ t * L + M * M ^ (t - 1) := by
          gcongr
          omega
      _ = M ^ t * L + M ^ t := by
          congr 1
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
      _ = M ^ t * (L + 1) := by ring
  omega

end Helpers

/-! ### Lower bound on Frobenius bracket powers of parameter ideals -/

namespace IsLocalRing

section LowerBound

/-- Over a Noetherian local ring `(A, 𝔪)` of exponential characteristic `p`, the quotient by the
Frobenius bracket power `(Ideal.span (Set.range a)).frobeniusBracketPow p n` of a system of
parameters `a : Fin t → A` has finite length. -/
theorem isFiniteLength_quotient_frobeniusBracketPow
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (p : ℕ) [ExpChar A p] {t : ℕ} {a : Fin t → A}
    (ha : IsSystemOfParameters A a) (n : ℕ) :
    IsFiniteLength A (A ⧸ (Ideal.span (Set.range a)).frobeniusBracketPow p n) := by
  refine Ideal.isFiniteLength_quotient_of_isMaximal_radical _ ?_
  rw [Ideal.radical_frobeniusBracketPow, ha.radical_span_range_eq_maximalIdeal]
  exact maximalIdeal.isMaximal A

private def extendedReesResidueZero {D : Type*} [CommRing D] [IsLocalRing D]
    {𝔮 : Ideal D} (h𝔮 : 𝔮 ≤ maximalIdeal D) :
    extendedReesAlgebra 𝔮 →+* ResidueField D where
  toFun f := residue D ((f : D[T;T⁻¹]).coeff 0)
  map_one' := by simp
  map_mul' f g := by
    rw [Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, map_sum]
    have hzero : ∀ i ∈ (f : D[T;T⁻¹]).coeff.support, i ≠ 0 →
        residue D ((f : D[T;T⁻¹]).coeff i * (g : D[T;T⁻¹]).coeff (-i + 0)) = 0 := by
      intro i _ hi
      rw [map_mul, add_zero]
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hmem : (g : D[T;T⁻¹]).coeff (-i) ∈ maximalIdeal D := by
          have hpiece := extendedReesAlgebra.coeff_mem g (-i)
          rw [𝔮.extendedReesPiece_of_nonneg (by omega)] at hpiece
          exact h𝔮 (Ideal.pow_le_self (by omega : (-i).toNat ≠ 0) hpiece)
        rw [(residue_eq_zero_iff _).mpr hmem, mul_zero]
      · have hmem : (f : D[T;T⁻¹]).coeff i ∈ maximalIdeal D := by
          have hpiece := extendedReesAlgebra.coeff_mem f i
          rw [𝔮.extendedReesPiece_of_nonneg (by omega)] at hpiece
          exact h𝔮 (Ideal.pow_le_self (by omega : i.toNat ≠ 0) hpiece)
        rw [(residue_eq_zero_iff _).mpr hmem, zero_mul]
    by_cases h0 : (0 : ℤ) ∈ (f : D[T;T⁻¹]).coeff.support
    · rw [Finset.sum_eq_single 0 (fun i hi hne ↦ hzero i hi hne) (fun hnot ↦ absurd h0 hnot)]
      simp [map_mul]
    · rw [Finset.sum_eq_zero (fun i hi ↦ hzero i hi (fun heq ↦ h0 (heq ▸ hi)))]
      simp [Finsupp.notMem_support_iff.mp h0]
  map_zero' := by simp
  map_add' f g := by
    rw [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

private lemma extendedReesResidueZero_surjective
    {D : Type*} [CommRing D] [IsLocalRing D] {𝔮 : Ideal D} (h𝔮 : 𝔮 ≤ maximalIdeal D) :
    Function.Surjective (extendedReesResidueZero h𝔮) := fun y ↦ by
  obtain ⟨d, rfl⟩ := residue_surjective y
  refine ⟨algebraMap D (extendedReesAlgebra 𝔮) d, ?_⟩
  change residue D ((algebraMap D (extendedReesAlgebra 𝔮) d : D[T;T⁻¹]).coeff 0) = residue D d
  rw [Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
  simp

private lemma extendedReesResidueZero_ker_isPrime
    {D : Type*} [CommRing D] [IsLocalRing D] {𝔮 : Ideal D} (h𝔮 : 𝔮 ≤ maximalIdeal D) :
    (RingHom.ker (extendedReesResidueZero h𝔮)).IsPrime :=
  (RingHom.ker_isMaximal_of_surjective _ (extendedReesResidueZero_surjective h𝔮)).isPrime

private lemma extendedRees_localization_dim_ge
    {D : Type*} [CommRing D] [IsLocalRing D] [IsNoetherianRing D] [IsDomain D]
    {t : ℕ} (hdimD : ringKrullDim D = (t : WithBot ℕ∞))
    {𝔮 : Ideal D} (h𝔮_le : 𝔮 ≤ maximalIdeal D)
    {M : Ideal (extendedReesAlgebra 𝔮)} [hM_prime : M.IsPrime]
    (hM_eq : M = RingHom.ker (extendedReesResidueZero h𝔮_le)) :
    ((t + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime M) ∧
      extendedReesAlgebra.invParam 𝔮 ∈ M := by
  subst hM_eq
  let E := extendedReesAlgebra 𝔮
  have : IsDomain D[T;T⁻¹] := inferInstance
  have : IsDomain E := Subalgebra.isDomain E
  let resZero : E →+* ResidueField D := extendedReesResidueZero h𝔮_le
  have hm_ht : (maximalIdeal D).height = t := by
    rw [← WithBot.coe_inj, maximalIdeal_height_eq_ringKrullDim, hdimD]
    rfl
  obtain ⟨l, _, hl_len_enat⟩ := (maximalIdeal D).exists_ltSeries_length_eq_height
  have hl_len : l.length = t := by
    rw [hm_ht] at hl_len_enat
    exact_mod_cast hl_len_enat
  let Q : Fin (l.length + 1) → Ideal E := fun i ↦
    RingHom.ker ((AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk (l i).asIdeal)).comp
      (algebraMap E D[T;T⁻¹]))
  have hQ_prime : ∀ i, (Q i).IsPrime := fun i ↦ by
    have : (l i).asIdeal.IsPrime := (l i).isPrime
    have : IsDomain (D ⧸ (l i).asIdeal) := Ideal.Quotient.isDomain _
    have : IsDomain ((D ⧸ (l i).asIdeal)[T;T⁻¹]) := inferInstance
    exact RingHom.ker_isPrime _
  have hQ_strictMono : StrictMono Q := by
    intro i j hij
    have hij_lt_spec : l i < l j := l.strictMono hij
    have hij_le : (l i).asIdeal ≤ (l j).asIdeal := hij_lt_spec.le
    have hij_lt : (l i).asIdeal < (l j).asIdeal := hij_lt_spec
    refine lt_of_le_of_ne (fun f hf ↦ ?_) fun heq ↦ ?_
    · rw [RingHom.mem_ker, RingHom.comp_apply] at hf ⊢
      have hfac : AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk (l j).asIdeal) =
          (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.factor hij_le)).comp
            (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk (l i).asIdeal)) := by
        rw [← AddMonoidAlgebra.mapRingHom_comp]
        congr 1
      rw [hfac, RingHom.comp_apply, hf, map_zero]
    · obtain ⟨r, hrj, hri⟩ := IsConcreteLE.exists_of_lt hij_lt
      have hr_in_j : algebraMap D E r ∈ Q j := by
        rw [RingHom.mem_ker, RingHom.comp_apply, extendedReesAlgebra.algebraMap_apply,
          Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap,
          ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single,
          Ideal.Quotient.eq_zero_iff_mem.mpr hrj]
        simp
      rw [← heq, RingHom.mem_ker, RingHom.comp_apply, extendedReesAlgebra.algebraMap_apply,
        Subalgebra.coe_algebraMap, ← LaurentPolynomial.C_eq_algebraMap,
        ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single] at hr_in_j
      have hc := congrArg (fun p : (D ⧸ (l i).asIdeal)[T;T⁻¹] ↦ p.coeff 0) hr_in_j
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        Ideal.Quotient.eq_zero_iff_mem] at hc
      exact hri hc
  have hQ_le_M : ∀ i, Q i ≤ RingHom.ker resZero := by
    intro i f hf
    rw [RingHom.mem_ker, RingHom.comp_apply] at hf
    have h0 := congrArg (fun p : (D ⧸ (l i).asIdeal)[T;T⁻¹] ↦ p.coeff 0) hf
    rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem] at h0
    change resZero f = 0
    change residue D ((f : D[T;T⁻¹]).coeff 0) = 0
    rw [residue_eq_zero_iff]
    exact le_maximalIdeal (l i).isPrime.ne_top h0
  let u : E := extendedReesAlgebra.invParam 𝔮
  have hu_mem_M : u ∈ RingHom.ker resZero := by
    change resZero u = 0
    change residue D ((u : D[T;T⁻¹]).coeff 0) = 0
    simp [u]
  have hu_not_Q : ∀ i, u ∉ Q i := by
    intro i huQ
    rw [RingHom.mem_ker, RingHom.comp_apply, extendedReesAlgebra.algebraMap_apply,
      extendedReesAlgebra.coe_invParam] at huQ
    change AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk (l i).asIdeal)
      (AddMonoidAlgebra.single (-1) 1) = 0 at huQ
    rw [AddMonoidAlgebra.mapRingHom_single] at huQ
    have hm1 := congrArg (fun p : (D ⧸ (l i).asIdeal)[T;T⁻¹] ↦ p.coeff (-1)) huQ
    have : Nontrivial (D ⧸ (l i).asIdeal) :=
      Ideal.Quotient.nontrivial_iff.mpr (l i).isPrime.ne_top
    simp at hm1
  have hQ_lt_M : Q (Fin.last l.length) < RingHom.ker resZero :=
    lt_of_le_of_ne (hQ_le_M _) fun heq ↦ hu_not_Q _ (heq ▸ hu_mem_M)
  let EM := Localization.AtPrime (RingHom.ker resZero)
  let iso := IsLocalization.AtPrime.primeSpectrumOrderIso EM (RingHom.ker resZero)
  let fE : Fin (l.length + 2) → Set.Iic (⟨RingHom.ker resZero, hM_prime⟩ : PrimeSpectrum E) :=
    fun i ↦ if h : i.1 < l.length + 1 then
      ⟨⟨Q ⟨i.1, h⟩, hQ_prime _⟩, hQ_le_M _⟩
    else
      ⟨⟨RingHom.ker resZero, hM_prime⟩, Set.mem_Iic.mpr le_rfl⟩
  let chainE : LTSeries (Set.Iic (⟨RingHom.ker resZero, hM_prime⟩ : PrimeSpectrum E)) :=
    { length := l.length + 1
      toFun := fE
      step := fun i ↦ by
        change fE i.castSucc < fE i.succ
        rw [← Subtype.coe_lt_coe, ← PrimeSpectrum.asIdeal_lt_asIdeal]
        have h1 : (fE i.castSucc).1.asIdeal = Q ⟨i.1, i.2⟩ := by
          dsimp only [fE]
          split_ifs with h
          · rfl
          · exact absurd i.2 h
        by_cases hi2 : i.succ.1 < l.length + 1
        · have h2 : (fE i.succ).1.asIdeal = Q ⟨i.succ.1, hi2⟩ := by
            dsimp only [fE]
            split_ifs with h
            · rfl
            · exact absurd hi2 h
          rw [h1, h2]
          exact hQ_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
        · have h2 : (fE i.succ).1.asIdeal = RingHom.ker resZero := by
            dsimp only [fE]
            split_ifs with h
            · exact absurd h hi2
            · rfl
          have hlast : (⟨i.1, i.2⟩ : Fin (l.length + 1)) = Fin.last l.length := by
            apply Fin.ext
            simp only [Fin.val_succ, not_lt] at hi2
            simp only [Fin.val_last]
            exact Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (by omega)
          rw [h1, h2, hlast]
          exact hQ_lt_M }
  let chainEM : LTSeries (PrimeSpectrum EM) := chainE.map iso.symm iso.symm.strictMono
  refine ⟨?_, hu_mem_M⟩
  calc ((t + 1 : ℕ) : WithBot ℕ∞)
      = (chainEM.length : WithBot ℕ∞) := by simp [chainEM, chainE, hl_len]
    _ ≤ ringKrullDim EM := Order.LTSeries.length_le_krullDim chainEM

private lemma ringKrullDim_associatedGraded_ge_of_domain
    {D : Type*} [CommRing D] [IsLocalRing D] [IsNoetherianRing D] [IsDomain D]
    {t : ℕ} (hdimD : ringKrullDim D = (t : WithBot ℕ∞))
    {𝔮 : Ideal D} (h𝔮_le : 𝔮 ≤ maximalIdeal D) :
    (t : WithBot ℕ∞) ≤ ringKrullDim 𝔮.AssociatedGraded := by
  let E := extendedReesAlgebra 𝔮
  have : IsNoetherianRing E := extendedReesAlgebra.instIsNoetherianRing 𝔮
  let M : Ideal E := RingHom.ker (extendedReesResidueZero h𝔮_le)
  have hM_prime : M.IsPrime := extendedReesResidueZero_ker_isPrime h𝔮_le
  obtain ⟨hdim_EM_ge, hu_mem_M⟩ := extendedRees_localization_dim_ge hdimD h𝔮_le rfl
  let u : E := extendedReesAlgebra.invParam 𝔮
  let EM := Localization.AtPrime M
  let _ : IsNoetherianRing EM := IsLocalization.isNoetherianRing M.primeCompl EM inferInstance
  let iso := IsLocalization.AtPrime.primeSpectrumOrderIso EM M
  let uM : EM := algebraMap E EM u
  have huM_mem : uM ∈ maximalIdeal EM :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff EM M u).mpr hu_mem_M
  have hdrop := ringKrullDim_le_quotient_span_singleton_add_one huM_mem
  have hquot_EM_le : ringKrullDim (EM ⧸ Ideal.span {uM}) ≤
      ringKrullDim (E ⧸ Ideal.span {u}) := by
    let πM := Ideal.Quotient.mk (Ideal.span {uM})
    let f : PrimeSpectrum (EM ⧸ Ideal.span {uM}) → PrimeSpectrum (E ⧸ Ideal.span {u}) :=
      fun p ↦ (Ideal.span {u}).primeSpectrumQuotientOrderIsoZeroLocus.symm
        ⟨(iso (PrimeSpectrum.comap πM p)).1, by
          rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
          have h1 : uM ∈ (PrimeSpectrum.comap πM p).asIdeal :=
            Ideal.le_comap_of_map_le (by
              rw [Ideal.map_quotient_self]
              exact bot_le) (Ideal.subset_span (Set.mem_singleton uM))
          change u ∈ ((iso (PrimeSpectrum.comap πM p)).1.asIdeal)
          have hcomap : (iso (PrimeSpectrum.comap πM p)).1.asIdeal =
              (PrimeSpectrum.comap πM p).asIdeal.comap (algebraMap E EM) := rfl
          rw [hcomap, Ideal.mem_comap]
          exact h1⟩
    have hf_mono : StrictMono f := by
      intro p₁ p₂ hp
      change (Ideal.span {u}).primeSpectrumQuotientOrderIsoZeroLocus.symm _ <
        (Ideal.span {u}).primeSpectrumQuotientOrderIsoZeroLocus.symm _
      rw [OrderIso.lt_iff_lt]
      change (iso (PrimeSpectrum.comap πM p₁)).1 < (iso (PrimeSpectrum.comap πM p₂)).1
      exact Subtype.coe_lt_coe.mpr
        (iso.strictMono (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective hp))
    rw [ringKrullDim, ringKrullDim]
    exact Order.krullDim_le_of_strictMono f hf_mono
  have hgr_equiv := extendedReesAlgebra.quotientInvParamEquivAssociatedGraded 𝔮
  have hdim_gr_eq : ringKrullDim (E ⧸ Ideal.span {u}) = ringKrullDim 𝔮.AssociatedGraded :=
    ringKrullDim_eq_of_ringEquiv hgr_equiv.toRingEquiv
  have : Nontrivial 𝔮.AssociatedGraded := by
    have : Nontrivial (D ⧸ 𝔮) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top h𝔮_le)
    exact (Ideal.AssociatedGraded.algebraMap_quotient_injective (I := 𝔮)).nontrivial
  have hcomb : ((t : WithBot ℕ∞) + 1) ≤ ringKrullDim 𝔮.AssociatedGraded + 1 := by
    calc (t : WithBot ℕ∞) + 1 = ((t + 1 : ℕ) : WithBot ℕ∞) := by push_cast; rfl
      _ ≤ ringKrullDim EM := hdim_EM_ge
      _ ≤ ringKrullDim (EM ⧸ Ideal.span {uM}) + 1 := hdrop
      _ ≤ ringKrullDim (E ⧸ Ideal.span {u}) + 1 := by gcongr
      _ = ringKrullDim 𝔮.AssociatedGraded + 1 := by rw [hdim_gr_eq]
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot WithBot.zero_ne_bot
      (ringKrullDim_nonneg_of_nontrivial (R := 𝔮.AssociatedGraded)))
  rw [← hd] at hcomb ⊢
  cases d with
  | top => exact WithBot.coe_le_coe.mpr le_top
  | coe k =>
    have hk : t + 1 ≤ k + 1 := by exact_mod_cast hcomb
    exact_mod_cast Nat.le_of_succ_le_succ hk

private noncomputable def residueFieldEquivQuotientMaximal
    (D : Type*) [CommRing D] [IsLocalRing D] :
    ResidueField D ≃+* (D ⧸ maximalIdeal D) :=
  (RingHom.quotientKerEquivOfSurjective (residue_surjective (R := D))).symm.trans
    (Ideal.quotEquivOfEq ker_residue)

private lemma residueFieldEquivQuotientMaximal_residue
    (D : Type*) [CommRing D] [IsLocalRing D] (r : D) :
    residueFieldEquivQuotientMaximal D (residue D r) = Ideal.Quotient.mk (maximalIdeal D) r := by
  have hmk : (RingHom.quotientKerEquivOfSurjective (residue_surjective (R := D)))
      (Ideal.Quotient.mk (RingHom.ker (residue D)) r) = residue D r := rfl
  rw [residueFieldEquivQuotientMaximal, RingEquiv.trans_apply, ← hmk, RingEquiv.symm_apply_apply]
  rfl

private lemma length_homogeneousSubmodule_eq
    (k : Type*) [Field k] (d m : ℕ) :
    Module.length k (MvPolynomial.homogeneousSubmodule (Fin d) k m) =
      ((d + m - 1).choose m : ℕ∞) := by
  let H := MvPolynomial.homogeneousSubmodule (Fin d) k m
  have heqH : H = AddMonoidAlgebra.supported k k {α : Fin d →₀ ℕ | α.degree = m} :=
    MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin d) k m
  let eH : H ≃ₗ[k] ({α : Fin d →₀ ℕ // α.degree = m} →₀ k) :=
    (LinearEquiv.ofEq H _ heqH).trans (AddMonoidAlgebra.supportedEquivFinsupp _)
  rw [eH.length_eq, Module.length_finsupp, Module.length_eq_one, mul_one,
    ENat.card_eq_coe_fintype_card, card_finsupp_degree_eq]

private lemma ringKrullDim_quotient_of_le_nilradical {A : Type*} [CommRing A] {L : Ideal A}
    (hL : L ≤ nilradical A) : ringKrullDim (A ⧸ L) = ringKrullDim A := by
  refine le_antisymm (ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective) ?_
  rw [← TauCeti.ringKrullDim_quotient_nilradical A]
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hL)
    (Ideal.Quotient.factor_surjective hL)

private lemma injective_of_surjective_mvPolynomial {k Gbar : Type*} [Field k] [CommRing Gbar]
    [Algebra k Gbar] {d : ℕ} {φ : MvPolynomial (Fin d) k →ₐ[k] Gbar}
    (hφ_surj : Function.Surjective φ) (hdim : (d : WithBot ℕ∞) ≤ ringKrullDim Gbar) :
    Function.Injective φ := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hne
  have hbot_lt : (⊥ : Ideal (MvPolynomial (Fin d) k)) < RingHom.ker φ.toRingHom :=
    bot_lt_iff_ne_bot.mpr hne
  have hdrop_poly := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hbot_lt
  have hdim_bot : ringKrullDim (MvPolynomial (Fin d) k ⧸ (⊥ : Ideal (MvPolynomial (Fin d) k))) =
      (d : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdim_ker : ringKrullDim (MvPolynomial (Fin d) k ⧸ RingHom.ker φ.toRingHom) =
      ringKrullDim Gbar :=
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ_surj)
  rw [hdim_bot, hdim_ker] at hdrop_poly
  have hlt_contr : (d : WithBot ℕ∞) + 1 ≤ (d : WithBot ℕ∞) :=
    (by gcongr : (d : WithBot ℕ∞) + 1 ≤ ringKrullDim Gbar + 1).trans hdrop_poly
  have : d + 1 ≤ d := by exact_mod_cast hlt_contr
  omega

private lemma lift_homogeneous_of_surjective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Surjective f) {d m : ℕ} {P : MvPolynomial (Fin d) S}
    (hP : P.IsHomogeneous m) :
    ∃ P₀ : MvPolynomial (Fin d) R, P₀.IsHomogeneous m ∧ MvPolynomial.map f P₀ = P := by
  classical
  choose c hc using fun α : Fin d →₀ ℕ ↦ hf (P.coeff α)
  refine ⟨∑ α ∈ P.support, MvPolynomial.monomial α (c α),
    MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun α hα ↦
      MvPolynomial.isWeightedHomogeneous_monomial 1 α (c α)
        (hP (MvPolynomial.mem_support_iff.mp hα)), ?_⟩
  rw [map_sum]
  simp_rw [MvPolynomial.map_monomial, hc]
  exact P.as_sum.symm

private lemma directSum_of_mem_smul_top {D : Type*} [CommRing D] {I : Ideal D}
    {m : ℕ} {𝔪 : Ideal D} {y₀ : I.GradedPiece m}
    (hy₀ : y₀ ∈ 𝔪 • (⊤ : Submodule D (I.GradedPiece m))) :
    DirectSum.of I.GradedPiece m y₀ ∈ 𝔪.map (algebraMap D I.AssociatedGraded) := by
  rw [← Submodule.restrictScalars_mem D, ← Ideal.smul_top_eq_map]
  induction hy₀ using Submodule.smul_induction_on' with
  | smul r hr z _ =>
    rw [← DirectSum.lof_eq_of D, map_smul, DirectSum.lof_eq_of D]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  | add x _ z _ hx hz =>
    rw [map_add]
    exact Submodule.add_mem _ hx hz

private lemma gradedPiece_length_ge_of_isSystemOfParameters
    {D : Type*} [CommRing D] [IsLocalRing D] [IsNoetherianRing D] [IsDomain D]
    {t : ℕ} (ht : 1 ≤ t) {a' : Fin t → D} (ha' : IsSystemOfParameters D a') (m : ℕ) :
    ((m + t - 1).choose (t - 1) : ℕ∞) ≤
      Module.length D ((Ideal.span (Set.range a')).GradedPiece m) := by
  classical
  let rs : List D := List.ofFn a'
  have hrs_sop : IsListSystemOfParameters D rs :=
    (isListSystemOfParameters_ofFn_iff a').mpr ha'
  have hrs_len : rs.length = t := List.length_ofFn
  let 𝔮 : Ideal D := Ideal.ofList rs
  have h𝔮_eq : 𝔮 = Ideal.span (Set.range a') := Ideal.ofList_ofFn a'
  have h𝔮_rad : 𝔮.radical = maximalIdeal D := hrs_sop.radical_ofList_eq_maximalIdeal
  have h𝔮_le : 𝔮 ≤ maximalIdeal D := hrs_sop.ofList_le_maximalIdeal
  have hdim_gr_ge : (t : WithBot ℕ∞) ≤ ringKrullDim 𝔮.AssociatedGraded :=
    ringKrullDim_associatedGraded_ge_of_domain ha'.natCast_eq_ringKrullDim.symm h𝔮_le
  let G := 𝔮.AssociatedGraded
  let J : Ideal G := (maximalIdeal D).map (algebraMap D G)
  have hJ_nil : J ≤ nilradical G := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    obtain ⟨k, hxk⟩ := h𝔮_rad.symm ▸ hr
    refine ⟨k, ?_⟩
    change algebraMap D G r ^ k = 0
    rw [← map_pow, Ideal.AssociatedGraded.algebraMap_eq_zero_iff]
    exact hxk
  have hdim_Gbar : ringKrullDim (G ⧸ J) = ringKrullDim G :=
    ringKrullDim_quotient_of_le_nilradical hJ_nil
  let eRes := residueFieldEquivQuotientMaximal D
  let resToGbar : ResidueField D →+* G ⧸ J :=
    (Ideal.Quotient.lift (maximalIdeal D) ((Ideal.Quotient.mk J).comp (algebraMap D G))
      fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)).comp
        eRes.toRingHom
  let _ : Algebra (ResidueField D) (G ⧸ J) := resToGbar.toAlgebra
  have halg_res : ∀ r : D, algebraMap (ResidueField D) (G ⧸ J) (residue D r) =
      Ideal.Quotient.mk J (algebraMap D G r) := fun r ↦ by
    change resToGbar (residue D r) = _
    dsimp only [resToGbar]
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      residueFieldEquivQuotientMaximal_residue, Ideal.Quotient.lift_mk]
    rfl
  let φ : MvPolynomial (Fin rs.length) (ResidueField D) →ₐ[ResidueField D] (G ⧸ J) :=
    MvPolynomial.aeval fun i ↦
      Ideal.Quotient.mk J (Ideal.AssociatedGraded.mk 𝔮 1
        ⟨rs[i], by rw [pow_one]; exact Ideal.subset_span (List.getElem_mem _)⟩)
  let q_to_k : (D ⧸ 𝔮) →+* ResidueField D :=
    Ideal.Quotient.lift 𝔮 (residue D) fun r hr ↦ (residue_eq_zero_iff r).mpr (h𝔮_le hr)
  have hq_to_k_surj : Function.Surjective q_to_k := fun y ↦ by
    obtain ⟨r, rfl⟩ := residue_surjective y
    exact ⟨Ideal.Quotient.mk 𝔮 r, rfl⟩
  have hφ_comp : ∀ P₀ : MvPolynomial (Fin rs.length) (D ⧸ 𝔮),
      φ (MvPolynomial.map q_to_k P₀) =
        Ideal.Quotient.mk J (Ideal.AssociatedGraded.mvPolynomialEval rs P₀) := by
    intro P₀
    induction P₀ using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, Ideal.AssociatedGraded.mvPolynomialEval_def,
        MvPolynomial.aeval_C, Ideal.AssociatedGraded.algebraMap_quotient_mk]
      exact halg_res r
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.map_X, map_mul, hp, MvPolynomial.aeval_X,
        map_mul (Ideal.AssociatedGraded.mvPolynomialEval rs),
        Ideal.AssociatedGraded.mvPolynomialEval_X, map_mul (Ideal.Quotient.mk J)]
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P₀, rfl⟩ := Ideal.AssociatedGraded.mvPolynomialEval_surjective rs z
    exact ⟨MvPolynomial.map q_to_k P₀, hφ_comp P₀⟩
  have hφ_inj : Function.Injective φ :=
    injective_of_surjective_mvPolynomial hφ_surj (by rw [hdim_Gbar, hrs_len]; exact hdim_gr_ge)
  let K : Submodule D (𝔮.GradedPiece m) := maximalIdeal D • ⊤
  let Vm := 𝔮.GradedPiece m ⧸ K
  let _ : Module (D ⧸ maximalIdeal D) Vm :=
    ((Module.isTorsionBySet_quotient_iff K (maximalIdeal D)).mpr fun x r hr ↦
      Submodule.smul_mem_smul hr Submodule.mem_top).module
  let _ : Module (ResidueField D) Vm := Module.compHom Vm eRes.toRingHom
  have hsmul_resVm : ∀ (r : D) (v : Vm), residue D r • v = r • v := fun r v ↦ by
    change (eRes (residue D r)) • v = r • v
    rw [residueFieldEquivQuotientMaximal_residue]
    rfl
  let _ : IsScalarTower D (ResidueField D) Vm :=
    IsScalarTower.of_algebraMap_smul fun r v ↦ by rw [ResidueField.algebraMap_eq, hsmul_resVm]
  let projVm : G →ₗ[D] Vm := K.mkQ.comp
    ({ toFun := fun z ↦ z m
       map_add' := fun x y ↦ DirectSum.add_apply x y m
       map_smul' := fun r x ↦ DirectSum.smul_apply r x m } : G →ₗ[D] 𝔮.GradedPiece m)
  have hJ_ker : ∀ w ∈ J, projVm w = 0 := by
    intro w hw
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [← Submodule.restrictScalars_mem D, ← Ideal.smul_top_eq_map] at hw
    induction hw using Submodule.smul_induction_on' with
    | smul r hr z _ =>
      change (r • z) m ∈ K
      rw [DirectSum.smul_apply]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    | add x _ y _ hx hy =>
      change (x + y) m ∈ K
      rw [DirectSum.add_apply]
      exact K.add_mem hx hy
  let ψD : (G ⧸ J) →ₗ[D] Vm :=
    ((J.restrictScalars D).liftQ projVm fun w hw ↦ hJ_ker w hw).comp
      (Submodule.Quotient.restrictScalarsEquiv D J).symm.toLinearMap
  let ψ : (G ⧸ J) →ₗ[ResidueField D] Vm :=
    { toFun := ψD
      map_add' := ψD.map_add
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := residue_surjective c
        have h1 : residue D r • x = r • x := by
          obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
          change algebraMap (ResidueField D) (G ⧸ J) (residue D r) * Ideal.Quotient.mk J z =
            r • Ideal.Quotient.mk J z
          rw [halg_res r, ← map_mul, ← Algebra.smul_def]
          exact (map_smul (Ideal.Quotient.mkₐ D J) r z).symm
        rw [h1, RingHom.id_apply, ψD.map_smul, hsmul_resVm] }
  let ι : MvPolynomial.homogeneousSubmodule (Fin rs.length) (ResidueField D) m →ₗ[ResidueField D]
      Vm := ψ.comp (φ.toLinearMap.comp (MvPolynomial.homogeneousSubmodule _ _ _).subtype)
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    apply Subtype.ext
    obtain ⟨P₀, hP₀_hom, hP₀_map⟩ := lift_homogeneous_of_surjective hq_to_k_surj
      ((MvPolynomial.mem_homogeneousSubmodule m P.1).mp P.2)
    obtain ⟨y, hy⟩ := Ideal.AssociatedGraded.mvPolynomialEval_mem_of_isHomogeneous hP₀_hom
    have hφP : φ P.1 = Ideal.Quotient.mk J (DirectSum.of 𝔮.GradedPiece m y) := by
      rw [← hP₀_map, hφ_comp P₀, hy]
    have hy_mem : y ∈ K := by
      have hψ0 : ψ (φ P.1) = 0 := hP
      rw [hφP] at hψ0
      change K.mkQ ((DirectSum.of 𝔮.GradedPiece m y) m) = 0 at hψ0
      rwa [DirectSum.of_eq_same, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hψ0
    have hφ0 : φ P.1 = 0 := by
      rw [hφP, Ideal.Quotient.eq_zero_iff_mem]
      exact directSum_of_mem_smul_top hy_mem
    exact hφ_inj (hφ0.trans (map_zero φ).symm)
  have hlen_H : Module.length (ResidueField D)
      (MvPolynomial.homogeneousSubmodule (Fin rs.length) (ResidueField D) m) =
      ((m + t - 1).choose (t - 1) : ℕ∞) := by
    rw [length_homogeneousSubmodule_eq, hrs_len, choose_add_sub_one_comm ht]
  have hlen_Vm : Module.length (ResidueField D) Vm ≤ Module.length D (𝔮.GradedPiece m) := by
    rw [← Module.length_eq_of_surjective (S := D) (R := ResidueField D)
      (residue_surjective (R := D))]
    exact Module.length_le_of_surjective K.mkQ (Submodule.mkQ_surjective K)
  rw [← length_gradedPiece_of_eq h𝔮_eq m]
  exact (hlen_H.symm.le.trans (Module.length_le_of_injective ι hι_inj)).trans hlen_Vm

private lemma exists_minimalPrime_ringKrullDim_eq
    {A : Type*} [CommRing A] {t : ℕ} (ht : 1 ≤ t)
    (hdimA : ringKrullDim A = (t : WithBot ℕ∞)) :
    ∃ P ∈ minimalPrimes A, ringKrullDim (A ⧸ P) = (t : WithBot ℕ∞) := by
  by_contra! hne
  have hle : ∀ P ∈ minimalPrimes A, ringKrullDim (A ⧸ P) ≤ ((t - 1 : ℕ) : WithBot ℕ∞) := by
    intro P hP
    have hlt : ringKrullDim (A ⧸ P) < (t : WithBot ℕ∞) :=
      lt_of_le_of_ne
        ((ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective).trans_eq hdimA)
        (hne P hP)
    have : Nontrivial (A ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.isPrime.ne_top
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_le_ne_bot WithBot.zero_ne_bot
        (ringKrullDim_nonneg_of_nontrivial (R := A ⧸ P)))
    rw [← hd] at hlt ⊢
    cases d with
    | top => exact absurd hlt (not_lt_of_ge (WithBot.coe_le_coe.mpr le_top))
    | coe k =>
      have hk : k < t := by exact_mod_cast hlt
      exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega : k ≤ t - 1))
  have hsup : ringKrullDim A ≤ ((t - 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_iSup_minimalPrimes]
    exact iSup₂_le hle
  rw [hdimA] at hsup
  have : t ≤ t - 1 := by exact_mod_cast hsup
  omega

private lemma gradedPiece_length_le_of_fin_span
    {D : Type*} [CommRing D] {t : ℕ} (ht : 1 ≤ t) {f : Fin t → D}
    {I : Ideal D} (hI : I = Ideal.span (Set.range f)) (m : ℕ) :
    Module.length D (I.GradedPiece m) ≤
      ((m + t - 1).choose (t - 1) : ℕ∞) * Module.length D (D ⧸ I) := by
  let b : List D := List.ofFn f
  have hI_list : I = Ideal.ofList b := by rw [hI, Ideal.ofList_ofFn]
  let α_type := {α : Fin b.length →₀ ℕ // α.degree = m}
  let g : (α_type → (D ⧸ I)) →ₗ[D] I.GradedPiece m :=
    { toFun := fun c ↦ ∑ α : α_type, c α • (Submodule.Quotient.mk
        ⟨evalMonomial b α.1,
          hI_list ▸ evalMonomial_mem_pow_of_degree_eq b α.2⟩ : I.GradedPiece m)
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_assoc] }
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [hI_list] at hx
    have hx' : x ∈ (Ideal.ofList b ^ m) • (⊤ : Submodule D D) := by
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hx
    obtain ⟨c, _, hc⟩ := (mem_ofList_pow_smul_iff_exists_sum b m ⊤ x).mp hx'
    refine ⟨fun α ↦ Ideal.Quotient.mk I (c α), ?_⟩
    have hterm : ∀ α : α_type,
        (Ideal.Quotient.mk I (c α)) • (Submodule.Quotient.mk
          ⟨evalMonomial b α.1,
            hI_list ▸ evalMonomial_mem_pow_of_degree_eq b α.2⟩ : I.GradedPiece m) =
        Submodule.Quotient.mk
          ⟨evalMonomial b α.1 • c α, by
            rw [hI_list, smul_eq_mul, mul_comm]
            exact (Ideal.ofList b ^ m).mul_mem_left (c α)
              (evalMonomial_mem_pow_of_degree_eq b α.2)⟩ := fun α ↦ by
      rw [Ideal.quotient_mk_smul_gradedPiece]
      change c α • Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext; simp [smul_eq_mul, mul_comm]
    change (∑ α : α_type, _) = _
    rw [Finset.sum_congr rfl fun α _ ↦ hterm α]
    simp_rw [← Submodule.mkQ_apply]
    rw [← map_sum (Submodule.comap (I ^ m).subtype (I ^ (m + 1))).mkQ]
    congr 1; apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hc
  have hcard_b : Fintype.card α_type = (m + t - 1).choose (t - 1) := by
    dsimp only [α_type]
    rw [card_finsupp_degree_eq b.length m, List.length_ofFn, choose_add_sub_one_comm ht]
  calc Module.length D (I.GradedPiece m)
      ≤ Module.length D (α_type → (D ⧸ I)) := Module.length_le_of_surjective g hg_surj
    _ = (Fintype.card α_type : ℕ∞) * Module.length D (D ⧸ I) := by
        rw [Module.length_pi, ENat.card_eq_coe_fintype_card]
    _ = ((m + t - 1).choose (t - 1) : ℕ∞) * Module.length D (D ⧸ I) := by
        rw [hcard_b]

/-- **Lower bound on Frobenius bracket powers of parameter ideals**: for any Noetherian local ring
`(A, 𝔪)` of exponential characteristic `p`, system of parameters `a : Fin t → A`, and `n : ℕ`,
`(((p ^ n) ^ t : ℕ) : ℕ∞) ≤`
`Module.length A (A ⧸ (Ideal.span (Set.range a)).frobeniusBracketPow p n)`. -/
theorem pow_le_length_quotient_frobeniusBracketPow
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (p : ℕ) [ExpChar A p] {t : ℕ} {a : Fin t → A}
    (ha : IsSystemOfParameters A a) (n : ℕ) :
    (((p ^ n) ^ t : ℕ) : ℕ∞) ≤
      Module.length A (A ⧸ (Ideal.span (Set.range a)).frobeniusBracketPow p n) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hnt : Nontrivial (A ⧸ (Ideal.span (Set.range a)).frobeniusBracketPow p n) := by
      rw [Ideal.Quotient.nontrivial_iff]
      exact ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
        ((Ideal.frobeniusBracketPow_le_self _ p n).trans ha.span_range_le_maximalIdeal)
    simpa using Order.one_le_iff_pos.mpr (Module.length_pos
      (R := A) (M := A ⧸ (Ideal.span (Set.range a)).frobeniusBracketPow p n))
  rcases expChar_is_prime_or_one A p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    have : CharP A p := (expChar_prime_iff (R := A) hp).mp ‹_›
    have hdimA : ringKrullDim A = (t : WithBot ℕ∞) := ha.natCast_eq_ringKrullDim.symm
    obtain ⟨P, hP, hdimD⟩ := exists_minimalPrime_ringKrullDim_eq ht hdimA
    have : P.IsPrime := hP.isPrime
    let D := A ⧸ P
    let π : A →+* D := Ideal.Quotient.mk P
    have : IsDomain D := Ideal.Quotient.isDomain P
    have : IsLocalRing D := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
    have : IsNoetherianRing D := Ideal.Quotient.isNoetherianRing P
    have : CharP D p := (CharP.charP_iff_prime_eq_zero hp).mpr
      (by rw [← map_natCast π, CharP.cast_eq_zero, map_zero])
    let a' : Fin t → D := fun i ↦ π (a i)
    have hmap_span : Ideal.span (Set.range a') = (Ideal.span (Set.range a)).map π := by
      rw [show a' = π ∘ a from rfl, Set.range_comp, Ideal.map_span]
    have ha' : IsSystemOfParameters D a' := by
      rw [isSystemOfParameters_iff_radical_and_le, hdimD]
      refine ⟨le_antisymm ?_ ?_, le_rfl⟩
      · refine (maximalIdeal.isMaximal D).isPrime.isRadical.radical_le_iff.mpr ?_
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem π (ha.mem_maximalIdeal i)
      · intro y hy
        rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective,
          Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [← ha.radical_span_range_eq_maximalIdeal] at hx
        obtain ⟨k, hxk⟩ := hx
        refine ⟨k, ?_⟩
        rw [← map_pow, hmap_span]
        exact Ideal.mem_map_of_mem π hxk
    let IA := (Ideal.span (Set.range a)).frobeniusBracketPow p n
    let ID := (Ideal.span (Set.range a')).frobeniusBracketPow p n
    have hID_eq : ID = IA.map π := by
      dsimp only [ID, IA]
      rw [hmap_span, Ideal.frobeniusBracketPow_def, Ideal.frobeniusBracketPow_def, Ideal.map_map,
        Ideal.map_map, RingHom.iterateFrobenius_comm]
    have hlen_DA : Module.length D (D ⧸ ID) ≤ Module.length A (A ⧸ IA) := by
      rw [← Module.length_eq_of_surjective (S := A) (R := D) Ideal.Quotient.mk_surjective]
      let f : (A ⧸ IA) →ₗ[A] (D ⧸ ID) :=
        { toFun := Ideal.Quotient.lift IA ((Ideal.Quotient.mk ID).comp π) fun x hx ↦
            Ideal.Quotient.eq_zero_iff_mem.mpr (hID_eq ▸ Ideal.mem_map_of_mem π hx)
          map_add' := fun x y ↦ map_add _ x y
          map_smul' := fun r x ↦ by
            obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective x
            rw [RingHom.id_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
              Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, RingHom.comp_apply, map_mul,
              Algebra.smul_def]
            rfl }
      exact Module.length_le_of_surjective f fun y ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk IA x, rfl⟩
    refine le_trans ?_ hlen_DA
    let 𝔮 := Ideal.span (Set.range a')
    let q := p ^ n
    have hL_ne_top : Module.length D (D ⧸ ID) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (isFiniteLength_quotient_frobeniusBracketPow p ha' n)
    let L := (Module.length D (D ⧸ ID)).toNat
    have hL_eq : Module.length D (D ⧸ ID) = (L : ℕ∞) := (ENat.natCast_toNat hL_ne_top).symm
    have hID_gen : ID = Ideal.span (Set.range (fun i : Fin t ↦ a' i ^ q)) := by
      rw [show ID = 𝔮.frobeniusBracketPow p n from rfl, show 𝔮 = Ideal.span (Set.range a') from rfl,
        Ideal.frobeniusBracketPow_span,
        show (fun x ↦ x ^ p ^ n) '' Set.range a' = Set.range ((fun x : D ↦ x ^ q) ∘ a') from
          (Set.range_comp _ a').symm]
      rfl
    have hcomp : ∀ N : ℕ, 1 ≤ N → (N * q) ^ t ≤ (N + t - 1) ^ t * L := by
      intro N _
      have hlow : (((N * q + t - 1).choose t : ℕ) : ℕ∞) ≤ Module.length D (D ⧸ 𝔮 ^ (N * q)) := by
        rw [length_quotient_ideal_pow_eq_sum, ← sum_choose_add_sub_one ht (N * q), Nat.cast_sum]
        exact Finset.sum_le_sum fun m _ ↦ gradedPiece_length_ge_of_isSystemOfParameters ht ha' m
      have hup : Module.length D (D ⧸ ID ^ N) ≤ (((N + t - 1).choose t * L : ℕ) : ℕ∞) := by
        rw [length_quotient_ideal_pow_eq_sum]
        calc ∑ m ∈ Finset.range N, Module.length D (ID.GradedPiece m)
            ≤ ∑ m ∈ Finset.range N, ((m + t - 1).choose (t - 1) * L : ℕ∞) :=
              Finset.sum_le_sum fun m _ ↦ by
                simpa only [hL_eq] using gradedPiece_length_le_of_fin_span ht hID_gen m
          _ = (((∑ m ∈ Finset.range N, (m + t - 1).choose (t - 1)) * L : ℕ) : ℕ∞) := by
              rw [Finset.sum_mul, Nat.cast_sum]
              push_cast
              rfl
          _ = (((N + t - 1).choose t * L : ℕ) : ℕ∞) := by
              rw [sum_choose_add_sub_one ht N]
      have hpow_le : ID ^ N ≤ 𝔮 ^ (N * q) := by
        calc ID ^ N ≤ (𝔮 ^ q) ^ N := Ideal.pow_right_mono (𝔮.frobeniusBracketPow_le_pow p n) N
          _ = 𝔮 ^ (N * q) := by rw [← pow_mul, mul_comm q N]
      have hmid : Module.length D (D ⧸ 𝔮 ^ (N * q)) ≤ Module.length D (D ⧸ ID ^ N) :=
        Module.length_le_of_surjective (Submodule.factor hpow_le)
          (Submodule.factor_surjective hpow_le)
      have hnat : (N * q + t - 1).choose t ≤ (N + t - 1).choose t * L := by
        exact_mod_cast (hlow.trans (hmid.trans hup))
      have hb1 := (factorial_mul_choose_bounds (a := N * q) (t := t)).1
      have hb2 := (factorial_mul_choose_bounds (a := N) (t := t)).2
      have hmul_fac : t.factorial * (N * q + t - 1).choose t ≤
          t.factorial * (N + t - 1).choose t * L := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left t.factorial hnat
      exact hb1.trans (hmul_fac.trans (Nat.mul_le_mul_right L hb2))
    rw [hL_eq]
    exact_mod_cast pow_le_of_mul_pow_le ht hcomp
  · have hnt : Nontrivial (A ⧸ (Ideal.span (Set.range a)).frobeniusBracketPow 1 n) := by
      rw [Ideal.Quotient.nontrivial_iff]
      exact ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
        ((Ideal.frobeniusBracketPow_le_self _ 1 n).trans ha.span_range_le_maximalIdeal)
    have hpos : 1 ≤ Module.length A (A ⧸ (Ideal.span (Set.range a)).frobeniusBracketPow 1 n) :=
      Order.one_le_iff_pos.mpr Module.length_pos
    simpa using hpos

end LowerBound

end IsLocalRing

/-! ### Upper bound on homothety kernels in regular local rings -/

namespace IsRegularLocalRing

open _root_.IsRegularLocalRing

section UpperBound

/-- In a regular local ring `(Q, 𝔪)` of Krull dimension `t ≥ 1`, for `1 ≤ d ≤ c` the quotient
`𝔪 ^ (c - d) ⧸ 𝔪 ^ c` has `Q`-length at most `d * c ^ (t - 1)`. -/
theorem length_quotient_maximalIdeal_pow_sub_le
    {Q : Type*} [CommRing Q] [IsRegularLocalRing Q] {t d c : ℕ}
    (htQ : ringKrullDim Q = t) (ht : 1 ≤ t) (hd : 1 ≤ d) (hdc : d ≤ c) :
    Module.length Q
        (↥(maximalIdeal Q ^ (c - d)) ⧸
          Submodule.comap (maximalIdeal Q ^ (c - d)).subtype (maximalIdeal Q ^ c)) ≤
      d * c ^ (t - 1) := by
  obtain ⟨x, hx_gen, hx_reg, _⟩ := exists_isRegular_isListSystemOfParameters_maximalIdeal Q
  have hspan_eq : (maximalIdeal Q).spanFinrank = t := by
    have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := Q)).trans htQ
    exact_mod_cast h
  have hqr : IsWeaklyQuasiRegular Q (List.ofFn x) := hx_reg.isQuasiRegular.toIsWeaklyQuasiRegular
  let I : Ideal Q := Ideal.ofList (List.ofFn x)
  have hI_max : I.IsMaximal := by
    dsimp only [I]
    rw [hx_gen]
    exact maximalIdeal.isMaximal Q
  let _ : Field (Q ⧸ I) := Ideal.Quotient.field I
  have hpiece : ∀ m : ℕ, Module.length Q (I.GradedPiece m) =
      ((m + t - 1).choose (t - 1) : ℕ∞) := fun m ↦ by
    let b := hqr.gradedPieceBasis m
    rw [Module.length_eq_of_surjective (S := Q) (R := Q ⧸ I) Ideal.Quotient.mk_surjective,
      b.repr.length_eq, Module.length_finsupp, Module.length_eq_one, mul_one,
      ENat.card_eq_coe_fintype_card, card_finsupp_degree_eq, List.length_ofFn, hspan_eq,
      choose_add_sub_one_comm ht]
  rw [← length_quotient_pow_sub_of_eq hx_gen (c - d) c,
    length_quotient_pow_sub_eq_sum I (Nat.sub_le c d)]
  have hc : 1 ≤ c := hd.trans hdc
  calc ∑ m ∈ Finset.Ico (c - d) c, Module.length Q (I.GradedPiece m)
      = ∑ m ∈ Finset.Ico (c - d) c, ((m + t - 1).choose (t - 1) : ℕ∞) :=
        Finset.sum_congr rfl fun m _ ↦ hpiece m
    _ ≤ ∑ _m ∈ Finset.Ico (c - d) c, ((c ^ (t - 1) : ℕ) : ℕ∞) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        have hm1 : m ≤ c - 1 := by omega
        have hch1 : (m + t - 1).choose (t - 1) ≤ (c - 1 + (t - 1)).choose (t - 1) :=
          Nat.choose_le_choose (t - 1) (by omega)
        have hch2 : (c - 1 + (t - 1)).choose (t - 1) ≤ c ^ (t - 1) :=
          choose_add_sub_one_le_pow hc (t - 1)
        exact_mod_cast hch1.trans hch2
    _ = ((d * c ^ (t - 1) : ℕ) : ℕ∞) := by
        rw [Finset.sum_const, Nat.card_Ico, show c - (c - d) = d by omega, nsmul_eq_mul]
        push_cast
        rfl
    _ = d * c ^ (t - 1) := by push_cast; rfl

/-- In a regular local ring `(Q, 𝔪)`, if `u ∉ 𝔪 ^ (d + 1)` and `d ≤ c`, then `u * x ∈ 𝔪 ^ c`
implies `x ∈ 𝔪 ^ (c - d)`. -/
theorem ker_homothety_le_maximalIdeal_pow_sub
    {Q : Type*} [CommRing Q] [IsRegularLocalRing Q] {d c : ℕ}
    {u : Q} (hu : u ∉ maximalIdeal Q ^ (d + 1)) (hdc : d ≤ c)
    {x : Q} (hux : u * x ∈ maximalIdeal Q ^ c) :
    x ∈ maximalIdeal Q ^ (c - d) := by
  classical
  by_contra hx
  have hcd_pos : 0 < c - d := by
    by_contra h0
    have hcd0 : c - d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hcd0, pow_zero, Ideal.one_eq_top] at hx
    exact hx Submodule.mem_top
  obtain ⟨y, hy_gen, hy_reg, _⟩ := exists_isRegular_isListSystemOfParameters_maximalIdeal Q
  let I : Ideal Q := Ideal.ofList (List.ofFn y)
  have hI_max : I.IsMaximal := by
    dsimp only [I]
    rw [hy_gen]
    exact maximalIdeal.isMaximal Q
  let _ : Field (Q ⧸ I) := Ideal.Quotient.field I
  have hqr : IsWeaklyQuasiRegular Q (List.ofFn y) := hy_reg.isQuasiRegular.toIsWeaklyQuasiRegular
  let e := hqr.associatedGradedAlgEquiv
  have hnodiv : NoZeroDivisors I.AssociatedGraded := by
    refine ⟨fun {a b} hab ↦ ?_⟩
    have hmul : e.symm a * e.symm b = 0 := by
      rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp hmul with ha | hb
    · left; exact e.symm.injective (ha.trans (map_zero e.symm).symm)
    · right; exact e.symm.injective (hb.trans (map_zero e.symm).symm)
  have huI : u ∉ I ^ (d + 1) := by dsimp only [I]; rwa [hy_gen]
  have hxI : x ∉ I ^ (c - d) := by dsimp only [I]; rwa [hy_gen]
  have hex_u : ∃ k : ℕ, u ∉ I ^ (k + 1) := ⟨d, huI⟩
  let i : ℕ := Nat.find hex_u
  have hi_le : i ≤ d := Nat.find_min' hex_u huI
  have hi_not : u ∉ I ^ (i + 1) := Nat.find_spec hex_u
  have hi_mem : u ∈ I ^ i := by
    rcases hi_eq : i with _ | k
    · simp
    · by_contra hnot
      exact Nat.find_min hex_u (lt_of_lt_of_eq (Nat.lt_succ_self k) hi_eq.symm) hnot
  have hex_x : ∃ k : ℕ, x ∉ I ^ (k + 1) :=
    ⟨c - d - 1, by rwa [Nat.sub_add_cancel hcd_pos]⟩
  let j : ℕ := Nat.find hex_x
  have hj_le : j ≤ c - d - 1 := Nat.find_min' hex_x (by rwa [Nat.sub_add_cancel hcd_pos])
  have hj_not : x ∉ I ^ (j + 1) := Nat.find_spec hex_x
  have hj_mem : x ∈ I ^ j := by
    rcases hj_eq : j with _ | k
    · simp
    · by_contra hnot
      exact Nat.find_min hex_x (lt_of_lt_of_eq (Nat.lt_succ_self k) hj_eq.symm) hnot
  have hsum_le : i + j + 1 ≤ c := by omega
  have hux_mem : u * x ∈ I ^ (i + j + 1) := by
    refine Ideal.pow_le_pow_right hsum_le ?_
    dsimp only [I]
    rwa [hy_gen]
  let ugr := Ideal.AssociatedGraded.mk I i ⟨u, hi_mem⟩
  let xgr := Ideal.AssociatedGraded.mk I j ⟨x, hj_mem⟩
  have hugr_ne : ugr ≠ 0 := by
    rw [ne_eq, Ideal.AssociatedGraded.mk_eq_zero_iff]
    exact hi_not
  have hxgr_ne : xgr ≠ 0 := by
    rw [ne_eq, Ideal.AssociatedGraded.mk_eq_zero_iff]
    exact hj_not
  have hmul_zero : ugr * xgr = 0 := by
    rw [Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_eq_zero_iff]
    exact hux_mem
  rcases hnodiv.eq_zero_or_eq_zero_of_mul_eq_zero hmul_zero with h | h
  · exact hugr_ne h
  · exact hxgr_ne h

/-- For any element `u` of a regular local ring `(Q, 𝔪)` and any `c : ℕ`, the kernel and cokernel
of multiplication by `u` on `Q ⧸ 𝔪 ^ c` have the same `Q`-length. -/
theorem length_ker_lsmul_eq_length_quotient_range
    {Q : Type*} [CommRing Q] [IsRegularLocalRing Q] (u : Q) (c : ℕ) :
    Module.length Q (LinearMap.ker (LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u)) =
      Module.length Q
        ((Q ⧸ maximalIdeal Q ^ c) ⧸
          LinearMap.range (LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u)) := by
  let M := Q ⧸ maximalIdeal Q ^ c
  let f : M →ₗ[Q] M := LinearMap.lsmul Q M u
  have hfin : IsFiniteLength Q M := TauCeti.isFiniteLength_quotient_maximalIdeal_pow c
  have hM_ne_top : Module.length Q M ≠ ⊤ := Module.length_ne_top_iff.mpr hfin
  have h1 : Module.length Q M = Module.length Q (LinearMap.ker f) +
      Module.length Q (LinearMap.range f) :=
    Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
      (Submodule.subtype_injective _) f.surjective_rangeRestrict
      (LinearMap.exact_iff.mpr (by ext x; simp))
  have h2 : Module.length Q M = Module.length Q (LinearMap.range f) +
      Module.length Q (M ⧸ LinearMap.range f) :=
    Module.length_eq_add_of_exact (LinearMap.range f).subtype (LinearMap.range f).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _)
  have hrange_ne_top : Module.length Q (LinearMap.range f) ≠ ⊤ :=
    ne_top_of_le_ne_top hM_ne_top
      (Module.length_le_of_injective (LinearMap.range f).subtype (Submodule.subtype_injective _))
  rw [add_comm (Module.length Q (LinearMap.ker f))] at h1
  exact WithTop.add_left_cancel hrange_ne_top (h1.symm.trans h2)

/-- In a regular local ring `(Q, 𝔪)` of dimension `t ≥ 1`, if `1 ≤ d ≤ c` and `u ∉ 𝔪 ^ (d + 1)`,
then the kernel of `LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u` has length at most
`d * c ^ (t - 1)`. -/
theorem length_ker_lsmul_le_of_notMem_maximalIdeal_pow
    {Q : Type*} [CommRing Q] [IsRegularLocalRing Q] {t d c : ℕ}
    (htQ : ringKrullDim Q = t) (ht : 1 ≤ t) (hd : 1 ≤ d) (hdc : d ≤ c)
    {u : Q} (hu : u ∉ maximalIdeal Q ^ (d + 1)) :
    Module.length Q (LinearMap.ker (LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u)) ≤
      d * c ^ (t - 1) := by
  let N : Submodule Q Q := maximalIdeal Q ^ (c - d)
  let P : Submodule Q Q := maximalIdeal Q ^ c
  have hle : LinearMap.ker (LinearMap.lsmul Q (Q ⧸ P) u) ≤ N.map P.mkQ := by
    intro z hz
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P z
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul] at hz
    have hx : x ∈ N := ker_homothety_le_maximalIdeal_pow_sub hu hdc hz
    exact Submodule.mem_map_of_mem hx
  calc Module.length Q (LinearMap.ker (LinearMap.lsmul Q (Q ⧸ P) u))
      ≤ Module.length Q (N.map P.mkQ) :=
        Module.length_le_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    _ = Module.length Q (↥N ⧸ Submodule.comap N.subtype P) := TauCeti.length_map_mkQ N P
    _ ≤ d * c ^ (t - 1) := length_quotient_maximalIdeal_pow_sub_le htQ ht hd hdc

/-- In a regular local ring `(Q, 𝔪)` of dimension `t ≥ 1`, if `1 ≤ d ≤ c` and `u ∉ 𝔪 ^ (d + 1)`,
then the cokernel of `LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u` has length at most
`d * c ^ (t - 1)`. -/
theorem length_quotient_range_lsmul_le_of_notMem_maximalIdeal_pow
    {Q : Type*} [CommRing Q] [IsRegularLocalRing Q] {t d c : ℕ}
    (htQ : ringKrullDim Q = t) (ht : 1 ≤ t) (hd : 1 ≤ d) (hdc : d ≤ c)
    {u : Q} (hu : u ∉ maximalIdeal Q ^ (d + 1)) :
    Module.length Q
        ((Q ⧸ maximalIdeal Q ^ c) ⧸
          LinearMap.range (LinearMap.lsmul Q (Q ⧸ maximalIdeal Q ^ c) u)) ≤
      d * c ^ (t - 1) := by
  rw [← length_ker_lsmul_eq_length_quotient_range u c]
  exact length_ker_lsmul_le_of_notMem_maximalIdeal_pow htQ ht hd hdc hu

end UpperBound

end IsRegularLocalRing

end Papers.arxiv_0806_2808
