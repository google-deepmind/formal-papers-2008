module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Muneta, "A note on evaluations of
   multiple zeta values", arXiv:0802.4331 (v1), https://arxiv.org/abs/0802.4331v1. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Binomial and Factorial Identities

This module formalizes the polynomial, binomial, and factorial identities of Section 3 of
Shuichi Muneta, *A note on evaluations of multiple zeta values* (`arXiv:0802.4331v1`), proved in
standard Lean axioms.

## Main declarations
- `Papers.arxiv_0802_4331.poly_pow_identity`: the polynomial power identity
  `(X + 1) ^ (2 * m + 4 * n + 2) = (X ^ 2 + 2 * X + 1) ^ (m + 2 * n + 1)`.
- `Papers.arxiv_0802_4331.choose_two_mul_add_four_mul_add_two_eq_sum_nat`: the natural-number
  binomial sum identity obtained by comparing the `X ^ (2 * n + 1)` coefficients.
- `Papers.arxiv_0802_4331.choose_two_mul_add_four_mul_add_two_eq_sum_rat`: the rational
  factorial-ratio identity comparing coefficients.
- `Papers.arxiv_0802_4331.choose_two_mul_add_four_mul_add_two_eq_sum_real`: the real
  factorial-ratio identity comparing coefficients.
- `Papers.arxiv_0802_4331.inv_factorial_mul_inv_factorial_eq_sum_rat`: transformed key
  identity over `ℚ`.
- `Papers.arxiv_0802_4331.inv_factorial_mul_inv_factorial_eq_sum_real`: transformed key
  identity over `ℝ`.
- `Papers.arxiv_0802_4331.inv_factorial_mul_inv_factorial_sub_sum_rat`: split-off `k = n`
  corollary over `ℚ`.
- `Papers.arxiv_0802_4331.inv_factorial_mul_inv_factorial_sub_sum_real`: split-off `k = n`
  corollary over `ℝ`.

## Source correspondence
- `main.tex`, Section 3, lines 210–223:
  - Line 213: `(X + 1)^{2m+4n+2} = (X^2 + 2X + 1)^{m+2n+1}` (`poly_pow_identity`).
  - Lines 214–215: untransformed coefficient comparison identity
    (`choose_two_mul_add_four_mul_add_two_eq_sum_nat`,
    `choose_two_mul_add_four_mul_add_two_eq_sum_rat`,
    `choose_two_mul_add_four_mul_add_two_eq_sum_real`).
  - Lines 218–221, Eq. (3): transformed key identity
    (`inv_factorial_mul_inv_factorial_eq_sum_rat`,
    `inv_factorial_mul_inv_factorial_eq_sum_real`).
- `main.tex`, Section 3, lines 231–237:
  - Inductive step cancellation isolating the `k = n` term
    (`inv_factorial_mul_inv_factorial_sub_sum_rat`,
    `inv_factorial_mul_inv_factorial_sub_sum_real`).
-/

public section

namespace Papers.arxiv_0802_4331

open Polynomial Finset

/-- The polynomial identity `(X + 1) ^ (2 * m + 4 * n + 2) = (X ^ 2 + 2 * X + 1) ^ (m + 2 * n + 1)`
in any commutative semiring `R`. -/
theorem poly_pow_identity {R : Type*} [CommSemiring R] (m n : ℕ) :
    (X + 1 : R[X]) ^ (2 * m + 4 * n + 2) = (X ^ 2 + 2 * X + 1 : R[X]) ^ (m + 2 * n + 1) := by
  have hexp : 2 * m + 4 * n + 2 = 2 * (m + 2 * n + 1) := by ring
  have hsq : (X + 1 : R[X]) ^ 2 = X ^ 2 + 2 * X + 1 := by ring
  rw [hexp, pow_mul, hsq]

private lemma coeff_X_sq_add_one_pow {R : Type*} [CommSemiring R] (r d : ℕ) :
    ((X ^ 2 + 1 : R[X]) ^ r).coeff d = if 2 ∣ d then (r.choose (d / 2) : R) else 0 := by
  have hbase : (X ^ 2 + 1 : R[X]) = expand R 2 (X + 1) := by
    simp [map_add, expand_X]
  rw [hbase, ← map_pow, coeff_expand Nat.zero_lt_two, coeff_X_add_one_pow]

private lemma coeff_two_mul_X_pow_mul_X_sq_add_one_pow (r j d : ℕ) :
    ((2 * X : ℕ[X]) ^ j * (X ^ 2 + 1 : ℕ[X]) ^ r).coeff d =
      if j ≤ d ∧ 2 ∣ (d - j) then 2 ^ j * r.choose ((d - j) / 2) else 0 := by
  have hpow : (2 * X : ℕ[X]) ^ j = C (2 ^ j) * X ^ j := by
    rw [mul_pow, ← C_ofNat, ← map_pow]
  rw [hpow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X_sq_add_one_pow]
  by_cases hj : j ≤ d <;> by_cases hd : 2 ∣ d - j <;> simp [hj, hd]

/-- Natural-number binomial identity obtained by comparing the `X ^ (2 * n + 1)` coefficients of
`(X + 1) ^ (2 * m + 4 * n + 2)` and `((2 * X) + (X ^ 2 + 1)) ^ (m + 2 * n + 1)`. -/
theorem choose_two_mul_add_four_mul_add_two_eq_sum_nat (m n : ℕ) :
    (2 * m + 4 * n + 2).choose (2 * n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        2 ^ (2 * k + 1) *
          ((m + 2 * n + 1).choose (2 * k + 1) * (m + 2 * n - 2 * k).choose (n - k)) := by
  have hpoly : (X + 1 : ℕ[X]) ^ (2 * m + 4 * n + 2) =
      ((2 * X) + (X ^ 2 + 1) : ℕ[X]) ^ (m + 2 * n + 1) := by
    rw [poly_pow_identity]
    congr 1
    ring
  have hcoeff := congrArg (fun p : ℕ[X] => p.coeff (2 * n + 1)) hpoly
  rw [coeff_X_add_one_pow, add_pow, finsetSum_coeff] at hcoeff
  simp only [Nat.cast_id] at hcoeff
  rw [hcoeff]
  have himg_sub : (Finset.range (n + 1)).image (fun k => 2 * k + 1) ⊆
      Finset.range (m + 2 * n + 2) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    omega
  have hzero : ∀ j ∈ Finset.range (m + 2 * n + 2),
      j ∉ (Finset.range (n + 1)).image (fun k => 2 * k + 1) →
        ((2 * X : ℕ[X]) ^ j * (X ^ 2 + 1 : ℕ[X]) ^ (m + 2 * n + 1 - j) *
          ((m + 2 * n + 1).choose j : ℕ[X])).coeff (2 * n + 1) = 0 := by
    intro j _ hj
    rw [coeff_mul_natCast, Nat.cast_id, coeff_two_mul_X_pow_mul_X_sq_add_one_pow]
    have hcond : ¬ (j ≤ 2 * n + 1 ∧ 2 ∣ (2 * n + 1 - j)) := by
      rintro ⟨hle, hdvd⟩
      apply hj
      rw [Finset.mem_image]
      rcases hdvd with ⟨t, ht⟩
      refine ⟨n - t, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    simp [hcond]
  rw [← Finset.sum_subset himg_sub hzero, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [coeff_mul_natCast, Nat.cast_id, coeff_two_mul_X_pow_mul_X_sq_add_one_pow]
    have hle : 2 * k + 1 ≤ 2 * n + 1 := by omega
    have hsub : 2 * n + 1 - (2 * k + 1) = 2 * (n - k) := by omega
    have hdvd : 2 ∣ (2 * n + 1 - (2 * k + 1)) := ⟨n - k, hsub⟩
    rw [ite_eq_left ⟨hle, hdvd⟩, hsub, Nat.mul_div_right _ Nat.zero_lt_two]
    have hr : m + 2 * n + 1 - (2 * k + 1) = m + 2 * n - 2 * k := by omega
    rw [hr]
    ring
  · intro a _ b _ hab
    dsimp only at hab
    omega

private lemma choose_mul_choose_mul_factorials (m n k : ℕ) (hk : k ≤ n) :
    (m + 2 * n + 1).choose (2 * k + 1) * (m + 2 * n - 2 * k).choose (n - k) *
        ((n - k).factorial * (2 * k + 1).factorial * (m + n - k).factorial) =
      (m + 2 * n + 1).factorial := by
  have hk1 : 2 * k + 1 ≤ m + 2 * n + 1 := by omega
  have hk2 : n - k ≤ m + 2 * n - 2 * k := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial hk1
  have h2 := Nat.choose_mul_factorial_mul_factorial hk2
  have hs1 : m + 2 * n + 1 - (2 * k + 1) = m + 2 * n - 2 * k := by omega
  have hs2 : m + 2 * n - 2 * k - (n - k) = m + n - k := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  calc
    (m + 2 * n + 1).choose (2 * k + 1) * (m + 2 * n - 2 * k).choose (n - k) *
        ((n - k).factorial * (2 * k + 1).factorial * (m + n - k).factorial)
      = ((m + 2 * n + 1).choose (2 * k + 1) * (2 * k + 1).factorial) *
          ((m + 2 * n - 2 * k).choose (n - k) * (n - k).factorial * (m + n - k).factorial) := by
          ring
    _ = ((m + 2 * n + 1).choose (2 * k + 1) * (2 * k + 1).factorial) *
          (m + 2 * n - 2 * k).factorial := by rw [h2]
    _ = (m + 2 * n + 1).factorial := by rw [h1]

/-- Rational factorial-ratio identity obtained by comparing the `X ^ (2 * n + 1)` coefficients of
`(X + 1) ^ (2 * m + 4 * n + 2)` and `(X ^ 2 + 2 * X + 1) ^ (m + 2 * n + 1)`. -/
theorem choose_two_mul_add_four_mul_add_two_eq_sum_rat (m n : ℕ) :
    ((2 * m + 4 * n + 2).choose (2 * n + 1) : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        (2 : ℚ) ^ (2 * k + 1) *
          (((m + 2 * n + 1).factorial : ℚ) /
            (((n - k).factorial : ℚ) * ((2 * k + 1).factorial : ℚ) *
              ((m + n - k).factorial : ℚ))) := by
  have hnat := congrArg (Nat.cast : ℕ → ℚ)
    (choose_two_mul_add_four_mul_add_two_eq_sum_nat m n)
  push_cast at hnat
  rw [hnat]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp hk
  have hfac := congrArg (Nat.cast : ℕ → ℚ) (choose_mul_choose_mul_factorials m n k hle)
  push_cast at hfac
  have hden : ((n - k).factorial : ℚ) * ((2 * k + 1).factorial : ℚ) *
      ((m + n - k).factorial : ℚ) ≠ 0 := by positivity
  congr 1
  rw [eq_div_iff hden, hfac]

/-- Real factorial-ratio identity obtained by comparing the `X ^ (2 * n + 1)` coefficients of
`(X + 1) ^ (2 * m + 4 * n + 2)` and `(X ^ 2 + 2 * X + 1) ^ (m + 2 * n + 1)`. -/
theorem choose_two_mul_add_four_mul_add_two_eq_sum_real (m n : ℕ) :
    ((2 * m + 4 * n + 2).choose (2 * n + 1) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (2 : ℝ) ^ (2 * k + 1) *
          (((m + 2 * n + 1).factorial : ℝ) /
            (((n - k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ) *
              ((m + n - k).factorial : ℝ))) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (choose_two_mul_add_four_mul_add_two_eq_sum_rat m n)
  push_cast at h
  exact h

private lemma choose_two_mul_add_four_mul_add_two_mul_factorials (m n : ℕ) :
    (2 * m + 4 * n + 2).choose (2 * n + 1) *
        ((2 * n + 1).factorial * (2 * m + 2 * n + 1).factorial) =
      2 * (m + 2 * n + 1) * (2 * m + 4 * n + 1).factorial := by
  have hle : 2 * n + 1 ≤ 2 * m + 4 * n + 2 := by omega
  have h := Nat.choose_mul_factorial_mul_factorial hle
  have hsub : 2 * m + 4 * n + 2 - (2 * n + 1) = 2 * m + 2 * n + 1 := by omega
  rw [hsub, mul_assoc] at h
  rw [h, show 2 * m + 4 * n + 2 = (2 * m + 4 * n + 1) + 1 by omega, Nat.factorial_succ]
  ring

private lemma summand_nat_identity (m n k : ℕ) :
    2 ^ (2 * k + 1) * (2 * k + 1) *
        ((m + 2 * n + 1).choose (2 * k + 1) * (m + 2 * n - 2 * k).choose (n - k)) =
      2 * (m + 2 * n + 1) *
        (4 ^ k * (m + 2 * n - 2 * k).choose (n - k) * (m + 2 * n).choose (2 * k)) := by
  have hc := Nat.add_one_mul_choose_eq (m + 2 * n) (2 * k)
  have h2pow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', pow_mul]
    norm_num
  calc
    2 ^ (2 * k + 1) * (2 * k + 1) *
        ((m + 2 * n + 1).choose (2 * k + 1) * (m + 2 * n - 2 * k).choose (n - k))
      = 2 ^ (2 * k + 1) * ((m + 2 * n + 1).choose (2 * k + 1) * (2 * k + 1)) *
          (m + 2 * n - 2 * k).choose (n - k) := by ring
    _ = 2 ^ (2 * k + 1) * ((m + 2 * n + 1) * (m + 2 * n).choose (2 * k)) *
          (m + 2 * n - 2 * k).choose (n - k) := by rw [← hc]
    _ = (2 * 4 ^ k) * ((m + 2 * n + 1) * (m + 2 * n).choose (2 * k)) *
          (m + 2 * n - 2 * k).choose (n - k) := by rw [h2pow]
    _ = 2 * (m + 2 * n + 1) *
          (4 ^ k * (m + 2 * n - 2 * k).choose (n - k) * (m + 2 * n).choose (2 * k)) := by ring

/-- Transformed key factorial-binomial identity over `ℚ`:
`(1 / (2 * n + 1)!) * (1 / (2 * m + 2 * n + 1)!)` expressed as a sum over `k ∈ range (n + 1)`
with denominator `(2 * k + 1) * (2 * m + 4 * n + 1)!`. -/
theorem inv_factorial_mul_inv_factorial_eq_sum_rat (m n : ℕ) :
    (1 / ((2 * n + 1).factorial : ℚ)) * (1 / ((2 * m + 2 * n + 1).factorial : ℚ)) =
      ∑ k ∈ Finset.range (n + 1),
        (4 : ℚ) ^ k * ((m + 2 * n - 2 * k).choose (n - k) : ℚ) *
          ((m + 2 * n).choose (2 * k) : ℚ) *
          (1 / (((2 * k + 1 : ℚ) * ((2 * m + 4 * n + 1).factorial : ℚ)))) := by
  have hnat := congrArg (Nat.cast : ℕ → ℚ)
    (choose_two_mul_add_four_mul_add_two_eq_sum_nat m n)
  push_cast at hnat
  have hleft := congrArg (Nat.cast : ℕ → ℚ)
    (choose_two_mul_add_four_mul_add_two_mul_factorials m n)
  push_cast at hleft
  have hfac1 : ((2 * n + 1).factorial : ℚ) ≠ 0 := by positivity
  have hfac2 : ((2 * m + 2 * n + 1).factorial : ℚ) ≠ 0 := by positivity
  have hfac3 : ((2 * m + 4 * n + 1).factorial : ℚ) ≠ 0 := by positivity
  have hm2n1 : (m + 2 * n + 1 : ℚ) ≠ 0 := by positivity
  have hscale : (2 : ℚ) * (m + 2 * n + 1 : ℚ) * ((2 * m + 4 * n + 1).factorial : ℚ) ≠ 0 := by
    positivity
  have hlhs : (1 / ((2 * n + 1).factorial : ℚ)) * (1 / ((2 * m + 2 * n + 1).factorial : ℚ)) =
      ((2 * m + 4 * n + 2).choose (2 * n + 1) : ℚ) /
        (2 * (m + 2 * n + 1 : ℚ) * ((2 * m + 4 * n + 1).factorial : ℚ)) := by
    field_simp
    linarith [hleft]
  rw [hlhs, hnat, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk21 : (2 * k + 1 : ℚ) ≠ 0 := by positivity
  have hterm := congrArg (Nat.cast : ℕ → ℚ) (summand_nat_identity m n k)
  push_cast at hterm
  field_simp
  linarith [hterm]

/-- Transformed key factorial-binomial identity over `ℝ`:
`(1 / (2 * n + 1)!) * (1 / (2 * m + 2 * n + 1)!)` expressed as a sum over `k ∈ range (n + 1)`
with denominator `(2 * k + 1) * (2 * m + 4 * n + 1)!`. -/
theorem inv_factorial_mul_inv_factorial_eq_sum_real (m n : ℕ) :
    (1 / ((2 * n + 1).factorial : ℝ)) * (1 / ((2 * m + 2 * n + 1).factorial : ℝ)) =
      ∑ k ∈ Finset.range (n + 1),
        (4 : ℝ) ^ k * ((m + 2 * n - 2 * k).choose (n - k) : ℝ) *
          ((m + 2 * n).choose (2 * k) : ℝ) *
          (1 / (((2 * k + 1 : ℝ) * ((2 * m + 4 * n + 1).factorial : ℝ)))) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (inv_factorial_mul_inv_factorial_eq_sum_rat m n)
  push_cast at h
  exact h

/-- Corollary of the transformed key identity over `ℚ` isolating the `k = n` summand. -/
theorem inv_factorial_mul_inv_factorial_sub_sum_rat (m n : ℕ) :
    (1 / ((2 * n + 1).factorial : ℚ)) * (1 / ((2 * m + 2 * n + 1).factorial : ℚ)) -
        ∑ k ∈ Finset.range n,
          (4 : ℚ) ^ k * ((m + 2 * n - 2 * k).choose (n - k) : ℚ) *
            ((m + 2 * n).choose (2 * k) : ℚ) *
            (1 / (((2 * k + 1 : ℚ) * ((2 * m + 4 * n + 1).factorial : ℚ)))) =
      (4 : ℚ) ^ n * ((m + 2 * n).choose m : ℚ) *
        (1 / (((2 * n + 1 : ℚ) * ((2 * m + 4 * n + 1).factorial : ℚ)))) := by
  rw [inv_factorial_mul_inv_factorial_eq_sum_rat, Finset.sum_range_succ, add_sub_cancel_left]
  have hsub : m + 2 * n - 2 * n = m := by omega
  have hchoose1 : (m + 2 * n - 2 * n).choose (n - n) = 1 := by simp
  have hchoose2 : (m + 2 * n).choose (2 * n) = (m + 2 * n).choose m :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hchoose1, hchoose2]
  simp

/-- Corollary of the transformed key identity over `ℝ` isolating the `k = n` summand. -/
theorem inv_factorial_mul_inv_factorial_sub_sum_real (m n : ℕ) :
    (1 / ((2 * n + 1).factorial : ℝ)) * (1 / ((2 * m + 2 * n + 1).factorial : ℝ)) -
        ∑ k ∈ Finset.range n,
          (4 : ℝ) ^ k * ((m + 2 * n - 2 * k).choose (n - k) : ℝ) *
            ((m + 2 * n).choose (2 * k) : ℝ) *
            (1 / (((2 * k + 1 : ℝ) * ((2 * m + 4 * n + 1).factorial : ℝ)))) =
      (4 : ℝ) ^ n * ((m + 2 * n).choose m : ℝ) *
        (1 / (((2 * n + 1 : ℝ) * ((2 * m + 4 * n + 1).factorial : ℝ)))) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (inv_factorial_mul_inv_factorial_sub_sum_rat m n)
  push_cast at h
  exact h

end Papers.arxiv_0802_4331
