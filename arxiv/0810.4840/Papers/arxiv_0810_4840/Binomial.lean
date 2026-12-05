module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit Aharonov, Michael Ben-Or, Fernando G.
   S. L. Brandao, Or Sattath, "The Pursuit of Uniqueness: Extending Valiant-Vazirani Theorem to
   the Probabilistic and Quantum Settings", arXiv:0810.4840, https://arxiv.org/abs/0810.4840,
   DOI: https://doi.org/10.22331/q-2022-03-17-668. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Binomial Threshold Amplification

Reusable exact moments, variance, Chebyshev upper/lower tail bounds, and block-repetition
identities for `m` independent Bernoulli(`p`) trials, shared by the `MA`, `QCMA`, `UQMA`, and
`1-D Local Hamiltonian` modules of `arxiv-0810.4840`.

## Main definitions

- `binomWeight`: product weight `∏ i, if v i then p else 1 - p` of `v : Fin m → Bool`.
- `trueCount`: number of `true` coordinates in `v : Fin m → Bool`.
- `binomTail`: upper tail probability `Pr[Bin(m, p) > τ]`.
- `blockEquiv`: bijection `(Fin (m * r) → Bool) ≃ (Fin m → (Fin r → Bool))`.

## Main results

- `sum_trueCount_mul_binomWeight`, `sum_trueCount_sub_mean_sq_mul_binomWeight`: exact mean `m p`
  and variance `m p (1 - p)` of `Bin(m, p)`.
- `binomTail_le_chebyshev`, `one_sub_chebyshev_le_binomTail`: Chebyshev upper and lower tail
  bounds.
- `binomTail_le_of_le_div`, `one_sub_le_binomTail_of_div_le`: integer-parameterized amplification
  (`m = 2 K q^2`, `τ = K q (a₁ + a₂)` achieves error `≤ 1 / (2 K)` whenever `a₁ < a₂`).
- `acceptProb_repeatThreshold`, `acceptProb_take_prefix`: exact links between uniform bitstring
  sampling and `binomTail`.
-/

public section

namespace Papers.arxiv_0810_4840

open Finset
open scoped BigOperators

section BinomialChebyshev

/-- Product probability weight of an outcome vector `v : Fin m → Bool` under `m` independent
Bernoulli(`p`) trials. -/
@[expose] def binomWeight (m : ℕ) (p : ℝ) (v : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if v i then p else 1 - p

/-- Number of `true` coordinates in `v : Fin m → Bool`. -/
@[expose] def trueCount {m : ℕ} (v : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m => v i = true).card

/-- Upper tail probability `Pr[Bin(m, p) > τ]`. -/
@[expose] def binomTail (m τ : ℕ) (p : ℝ) : ℝ :=
  ∑ v : Fin m → Bool with τ < trueCount v, binomWeight m p v

/-- Product expansion of `binomWeight`. -/
theorem binomWeight_eq_prod (m : ℕ) (p : ℝ) (v : Fin m → Bool) :
    binomWeight m p v = ∏ i : Fin m, if v i then p else 1 - p := rfl

/-- Empty Bernoulli product equals `1`. -/
@[simp]
theorem binomWeight_zero (p : ℝ) (v : Fin 0 → Bool) : binomWeight 0 p v = 1 := by
  unfold binomWeight; simp

/-- Cardinality expansion of `trueCount`. -/
theorem trueCount_eq_card {m : ℕ} (v : Fin m → Bool) :
    trueCount v = (Finset.univ.filter fun i : Fin m => v i = true).card := rfl

/-- Empty bit vector has zero `true` entries. -/
@[simp]
theorem trueCount_zero (v : Fin 0 → Bool) : trueCount v = 0 := by
  unfold trueCount; simp

/-- Sum expansion of `binomTail`. -/
theorem binomTail_eq_sum (m τ : ℕ) (p : ℝ) :
    binomTail m τ p = ∑ v : Fin m → Bool with τ < trueCount v, binomWeight m p v := rfl

/-- Every binomial weight is nonnegative for `p ∈ [0, 1]`. -/
theorem binomWeight_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Fin m → Bool) :
    0 ≤ binomWeight m p v := by
  unfold binomWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases v i <;> simp <;> linarith

/-- The binomial weights sum to `1`. -/
theorem sum_binomWeight (m : ℕ) (p : ℝ) :
    ∑ v : Fin m → Bool, binomWeight m p v = 1 := by
  unfold binomWeight
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then p else 1 - p)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- Single-coordinate marginal: `E[1_{v i₀}] = p`. -/
theorem sum_binomWeight_indicator (m : ℕ) (p : ℝ) (i₀ : Fin m) :
    ∑ v : Fin m → Bool, (if v i₀ then (1 : ℝ) else 0) * binomWeight m p v = p := by
  have hterm : ∀ v : Fin m → Bool,
      (if v i₀ then (1 : ℝ) else 0) * binomWeight m p v =
        ∏ i : Fin m, if i = i₀ then (if v i then p else 0) else (if v i then p else 1 - p) := by
    intro v
    unfold binomWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then (if v i then p else 0) else (if v i then p else 1 - p)) =
        ∏ i ∈ Finset.univ.erase i₀, (if v i then p else 1 - p) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    rw [hrest, ite_eq_left rfl]
    cases v i₀ <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) =>
    if i = i₀ then (if b then p else 0) else (if b then p else 1 - p))]
  rw [Finset.prod_eq_single i₀]
  · rw [Fintype.sum_bool]; simp
  · intro i _ hi
    rw [Fintype.sum_bool]
    simp [hi]
  · intro h; exact (h (Finset.mem_univ i₀)).elim

/-- Pair marginal for distinct coordinates `i₀ ≠ i₁`: `E[1_{v i₀} 1_{v i₁}] = p ^ 2`. -/
theorem sum_binomWeight_pair_indicator (m : ℕ) (p : ℝ) {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁) :
    ∑ v : Fin m → Bool,
      (if v i₀ then (1 : ℝ) else 0) * (if v i₁ then (1 : ℝ) else 0) * binomWeight m p v =
      p ^ 2 := by
  have hterm : ∀ v : Fin m → Bool,
      (if v i₀ then (1 : ℝ) else 0) * (if v i₁ then (1 : ℝ) else 0) * binomWeight m p v =
        ∏ i : Fin m,
          if i = i₀ ∨ i = i₁ then (if v i then p else 0) else (if v i then p else 1 - p) := by
    intro v
    unfold binomWeight
    have hmem₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hmem₁,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hmem₁]
    have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase i₁,
          (if i = i₀ ∨ i = i₁ then (if v i then p else 0) else (if v i then p else 1 - p)) =
        ∏ i ∈ (Finset.univ.erase i₀).erase i₁, (if v i then p else 1 - p) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi1 : i ≠ i₁ := Finset.ne_of_mem_erase hi
      have hi0 : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [hi0, hi1]
    rw [hrest, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
    cases v i₀ <;> cases v i₁ <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) =>
    if i = i₀ ∨ i = i₁ then (if b then p else 0) else (if b then p else 1 - p))]
  have hmem₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hmem₁]
  have h1 : ∏ i ∈ (Finset.univ.erase i₀).erase i₁,
      ∑ b : Bool, (if i = i₀ ∨ i = i₁ then (if b then p else 0) else (if b then p else 1 - p)) =
      1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hi1 : i ≠ i₁ := Finset.ne_of_mem_erase hi
    have hi0 : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    rw [Fintype.sum_bool]
    simp [hi0, hi1]
  rw [h1, mul_one, Fintype.sum_bool, Fintype.sum_bool]
  simp [sq]

/-- Cast `trueCount v` to a sum of indicator terms. -/
private theorem trueCount_cast_eq_sum {m : ℕ} (v : Fin m → Bool) :
    (trueCount v : ℝ) = ∑ i : Fin m, if v i then (1 : ℝ) else 0 := by
  simp [trueCount]

/-- Expectation of `trueCount` under `Bin(m, p)` is `m * p`. -/
theorem sum_trueCount_mul_binomWeight (m : ℕ) (p : ℝ) :
    ∑ v : Fin m → Bool, (trueCount v : ℝ) * binomWeight m p v = (m : ℝ) * p := by
  simp_rw [trueCount_cast_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [sum_binomWeight_indicator]
  simp

/-- Second moment of `trueCount` under `Bin(m, p)` is `m * p + m * (m - 1) * p ^ 2`. -/
theorem sum_trueCount_sq_mul_binomWeight (m : ℕ) (p : ℝ) :
    ∑ v : Fin m → Bool, (trueCount v : ℝ) ^ 2 * binomWeight m p v =
      (m : ℝ) * p + (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 := by
  have hsq : ∀ v : Fin m → Bool,
      (trueCount v : ℝ) ^ 2 * binomWeight m p v =
        ∑ i : Fin m, ∑ j : Fin m,
          (if v i then (1 : ℝ) else 0) * (if v j then (1 : ℝ) else 0) * binomWeight m p v := by
    intro v
    rw [trueCount_cast_eq_sum, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  calc ∑ i : Fin m, ∑ v : Fin m → Bool, ∑ j : Fin m,
          (if v i then (1 : ℝ) else 0) * (if v j then (1 : ℝ) else 0) * binomWeight m p v
      = ∑ i : Fin m, ∑ j : Fin m, ∑ v : Fin m → Bool,
          (if v i then (1 : ℝ) else 0) * (if v j then (1 : ℝ) else 0) * binomWeight m p v :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin m, ∑ j : Fin m, (if i = j then p else p ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left rfl]
          have hind : ∀ v : Fin m → Bool,
              (if v i then (1 : ℝ) else 0) * (if v i then (1 : ℝ) else 0) * binomWeight m p v =
                (if v i then (1 : ℝ) else 0) * binomWeight m p v := by
            intro v; cases v i <;> simp
          simp_rw [hind]
          exact sum_binomWeight_indicator m p i
        · rw [ite_eq_right hij]
          exact sum_binomWeight_pair_indicator m p hij
    _ = ∑ i : Fin m, (p + ((m : ℝ) - 1) * p ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
        have hrest : ∑ j ∈ Finset.univ.erase i, (if i = j then p else p ^ 2) =
            ((Finset.univ.erase i).card : ℝ) * p ^ 2 := by
          calc ∑ j ∈ Finset.univ.erase i, (if i = j then p else p ^ 2)
              = ∑ _ ∈ Finset.univ.erase i, p ^ 2 := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
            _ = ((Finset.univ.erase i).card : ℝ) * p ^ 2 := by simp
        rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hm1 : 1 ≤ m := Nat.succ_le_of_lt i.pos
        rw [Nat.cast_sub hm1, Nat.cast_one]
    _ = (m : ℝ) * p + (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 := by
        simp; ring

/-- Exact variance identity for `Bin(m, p)`: `E[(X - m p)²] = m p (1 - p)`. -/
theorem sum_trueCount_sub_mean_sq_mul_binomWeight (m : ℕ) (p : ℝ) :
    ∑ v : Fin m → Bool, ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v =
      (m : ℝ) * p * (1 - p) := by
  have hexp : ∀ v : Fin m → Bool,
      ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v =
        (trueCount v : ℝ) ^ 2 * binomWeight m p v -
          2 * ((m : ℝ) * p) * ((trueCount v : ℝ) * binomWeight m p v) +
          ((m : ℝ) * p) ^ 2 * binomWeight m p v := by
    intro v; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_trueCount_sq_mul_binomWeight, sum_trueCount_mul_binomWeight, sum_binomWeight]
  ring

/-- Complement identity: `Pr[Bin(m, p) ≤ τ] + Pr[Bin(m, p) > τ] = 1`. -/
theorem sum_binomWeight_le_add_binomTail (m τ : ℕ) (p : ℝ) :
    (∑ v : Fin m → Bool with trueCount v ≤ τ, binomWeight m p v) + binomTail m τ p = 1 := by
  unfold binomTail
  have hdisj : Disjoint (Finset.univ.filter fun v : Fin m → Bool => trueCount v ≤ τ)
      (Finset.univ.filter fun v : Fin m → Bool => τ < trueCount v) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega
  rw [← Finset.sum_union hdisj]
  have hunion : (Finset.univ.filter fun v : Fin m → Bool => trueCount v ≤ τ) ∪
      (Finset.univ.filter fun v : Fin m → Bool => τ < trueCount v) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt (trueCount v) τ
  rw [hunion]
  exact sum_binomWeight m p

/-- Upper Chebyshev tail bound: if `p ∈ [0, 1]` and `(m : ℝ) * p < (τ : ℝ)`, then
`binomTail m τ p ≤ (m / 4) / (τ - m * p) ^ 2`. -/
theorem binomTail_le_chebyshev {m τ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hgap : (m : ℝ) * p < (τ : ℝ)) :
    binomTail m τ p ≤ ((m : ℝ) / 4) / ((τ : ℝ) - (m : ℝ) * p) ^ 2 := by
  have hdiff_pos : 0 < (τ : ℝ) - (m : ℝ) * p := sub_pos.mpr hgap
  rw [le_div_iff₀ (sq_pos_of_pos hdiff_pos)]
  have h1 : binomTail m τ p * ((τ : ℝ) - (m : ℝ) * p) ^ 2 ≤
      ∑ v : Fin m → Bool with τ < trueCount v,
        ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v := by
    unfold binomTail
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hv' : (τ : ℝ) ≤ (trueCount v : ℝ) := by exact_mod_cast hv.le
    have hsq : ((τ : ℝ) - (m : ℝ) * p) ^ 2 ≤ ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 := by
      nlinarith
    calc binomWeight m p v * ((τ : ℝ) - (m : ℝ) * p) ^ 2
        = ((τ : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v := mul_comm _ _
      _ ≤ ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v :=
          mul_le_mul_of_nonneg_right hsq (binomWeight_nonneg hp0 hp1 v)
  have h2 : ∑ v : Fin m → Bool with τ < trueCount v,
        ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v ≤
      ∑ v : Fin m → Bool, ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => ?_
    exact mul_nonneg (sq_nonneg _) (binomWeight_nonneg hp0 hp1 v)
  have h3 : (m : ℝ) * p * (1 - p) ≤ (m : ℝ) / 4 := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    nlinarith
  rw [sum_trueCount_sub_mean_sq_mul_binomWeight] at h2
  linarith

/-- Lower Chebyshev tail bound: if `p ∈ [0, 1]` and `(τ : ℝ) < (m : ℝ) * p`, then
`1 - (m / 4) / (m * p - τ) ^ 2 ≤ binomTail m τ p`. -/
theorem one_sub_chebyshev_le_binomTail {m τ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hgap : (τ : ℝ) < (m : ℝ) * p) :
    1 - ((m : ℝ) / 4) / ((m : ℝ) * p - (τ : ℝ)) ^ 2 ≤ binomTail m τ p := by
  have hdiff_pos : 0 < (m : ℝ) * p - (τ : ℝ) := sub_pos.mpr hgap
  have hlow : (∑ v : Fin m → Bool with trueCount v ≤ τ, binomWeight m p v) ≤
      ((m : ℝ) / 4) / ((m : ℝ) * p - (τ : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hdiff_pos)]
    have h1 : (∑ v : Fin m → Bool with trueCount v ≤ τ, binomWeight m p v) *
          ((m : ℝ) * p - (τ : ℝ)) ^ 2 ≤
        ∑ v : Fin m → Bool with trueCount v ≤ τ,
          ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun v hv => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hv' : (trueCount v : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hv
      have hsq : ((m : ℝ) * p - (τ : ℝ)) ^ 2 ≤ ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 := by
        nlinarith
      calc binomWeight m p v * ((m : ℝ) * p - (τ : ℝ)) ^ 2
          = ((m : ℝ) * p - (τ : ℝ)) ^ 2 * binomWeight m p v := mul_comm _ _
        _ ≤ ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v :=
            mul_le_mul_of_nonneg_right hsq (binomWeight_nonneg hp0 hp1 v)
    have h2 : ∑ v : Fin m → Bool with trueCount v ≤ τ,
          ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v ≤
        ∑ v : Fin m → Bool, ((trueCount v : ℝ) - (m : ℝ) * p) ^ 2 * binomWeight m p v := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => ?_
      exact mul_nonneg (sq_nonneg _) (binomWeight_nonneg hp0 hp1 v)
    have h3 : (m : ℝ) * p * (1 - p) ≤ (m : ℝ) / 4 := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      nlinarith
    rw [sum_trueCount_sub_mean_sq_mul_binomWeight] at h2
    linarith
  linarith [sum_binomWeight_le_add_binomTail m τ p]

/-- Exact integer-parameterized upper binomial tail bound: with `m = 2 * K * q ^ 2` and midpoint
threshold `τ = K * q * (a₁ + a₂)`, any `p ≤ a₁ / q` is amplified to `≤ 1 / (2 * K)`. -/
theorem binomTail_le_of_le_div {K a₁ a₂ q : ℕ} (hK : 0 < K) (ha : a₁ < a₂) (hq : 0 < q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≤ (a₁ : ℝ) / (q : ℝ)) :
    binomTail (2 * K * q ^ 2) (K * q * (a₁ + a₂)) p ≤ (2 * (K : ℝ))⁻¹ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have ha12 : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast ha
  have hmp : ((2 * K * q ^ 2 : ℕ) : ℝ) * p ≤ 2 * (K : ℝ) * (q : ℝ) * (a₁ : ℝ) := by
    have h1 : ((2 * K * q ^ 2 : ℕ) : ℝ) * p ≤ ((2 * K * q ^ 2 : ℕ) : ℝ) * ((a₁ : ℝ) / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    refine h1.trans_eq ?_
    push_cast
    field_simp [hqpos.ne']
  have hτ : ((K * q * (a₁ + a₂) : ℕ) : ℝ) = (K : ℝ) * (q : ℝ) * ((a₁ : ℝ) + (a₂ : ℝ)) := by
    push_cast; ring
  have hdiff : (K : ℝ) * (q : ℝ) ≤
      ((K * q * (a₁ + a₂) : ℕ) : ℝ) - ((2 * K * q ^ 2 : ℕ) : ℝ) * p := by
    rw [hτ]
    nlinarith
  have hgap : ((2 * K * q ^ 2 : ℕ) : ℝ) * p < ((K * q * (a₁ + a₂) : ℕ) : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) * (q : ℝ) := by positivity
    linarith
  refine (binomTail_le_chebyshev hp0 hp1 hgap).trans ?_
  have hsq : ((K : ℝ) * (q : ℝ)) ^ 2 ≤
      (((K * q * (a₁ + a₂) : ℕ) : ℝ) - ((2 * K * q ^ 2 : ℕ) : ℝ) * p) ^ 2 := by
    nlinarith [mul_pos hKpos hqpos]
  calc (((2 * K * q ^ 2 : ℕ) : ℝ) / 4) /
          (((K * q * (a₁ + a₂) : ℕ) : ℝ) - ((2 * K * q ^ 2 : ℕ) : ℝ) * p) ^ 2
      ≤ (((2 * K * q ^ 2 : ℕ) : ℝ) / 4) / ((K : ℝ) * (q : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = (2 * (K : ℝ))⁻¹ := by
        push_cast
        field_simp [hKpos.ne', hqpos.ne']
        ring

/-- Exact integer-parameterized lower binomial tail bound: with `m = 2 * K * q ^ 2` and midpoint
threshold `τ = K * q * (a₁ + a₂)`, any `p ≥ a₂ / q` is amplified to `≥ 1 - 1 / (2 * K)`. -/
theorem one_sub_le_binomTail_of_div_le {K a₁ a₂ q : ℕ} (hK : 0 < K) (ha : a₁ < a₂) (hq : 0 < q)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : (a₂ : ℝ) / (q : ℝ) ≤ p) :
    1 - (2 * (K : ℝ))⁻¹ ≤ binomTail (2 * K * q ^ 2) (K * q * (a₁ + a₂)) p := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have ha12 : (a₁ : ℝ) + 1 ≤ (a₂ : ℝ) := by exact_mod_cast ha
  have hmp : 2 * (K : ℝ) * (q : ℝ) * (a₂ : ℝ) ≤ ((2 * K * q ^ 2 : ℕ) : ℝ) * p := by
    have h1 : ((2 * K * q ^ 2 : ℕ) : ℝ) * ((a₂ : ℝ) / (q : ℝ)) ≤ ((2 * K * q ^ 2 : ℕ) : ℝ) * p :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    refine Eq.trans_le ?_ h1
    push_cast
    field_simp [hqpos.ne']
  have hτ : ((K * q * (a₁ + a₂) : ℕ) : ℝ) = (K : ℝ) * (q : ℝ) * ((a₁ : ℝ) + (a₂ : ℝ)) := by
    push_cast; ring
  have hdiff : (K : ℝ) * (q : ℝ) ≤
      ((2 * K * q ^ 2 : ℕ) : ℝ) * p - ((K * q * (a₁ + a₂) : ℕ) : ℝ) := by
    rw [hτ]
    nlinarith
  have hgap : ((K * q * (a₁ + a₂) : ℕ) : ℝ) < ((2 * K * q ^ 2 : ℕ) : ℝ) * p := by
    have : (0 : ℝ) < (K : ℝ) * (q : ℝ) := by positivity
    linarith
  refine le_trans ?_ (one_sub_chebyshev_le_binomTail hp0 hp1 hgap)
  have hsq : ((K : ℝ) * (q : ℝ)) ^ 2 ≤
      (((2 * K * q ^ 2 : ℕ) : ℝ) * p - ((K * q * (a₁ + a₂) : ℕ) : ℝ)) ^ 2 := by
    nlinarith [mul_pos hKpos hqpos]
  have hdiv : (((2 * K * q ^ 2 : ℕ) : ℝ) / 4) /
        (((2 * K * q ^ 2 : ℕ) : ℝ) * p - ((K * q * (a₁ + a₂) : ℕ) : ℝ)) ^ 2 ≤
      (2 * (K : ℝ))⁻¹ := by
    calc (((2 * K * q ^ 2 : ℕ) : ℝ) / 4) /
            (((2 * K * q ^ 2 : ℕ) : ℝ) * p - ((K * q * (a₁ + a₂) : ℕ) : ℝ)) ^ 2
        ≤ (((2 * K * q ^ 2 : ℕ) : ℝ) / 4) / ((K : ℝ) * (q : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = (2 * (K : ℝ))⁻¹ := by
          push_cast
          field_simp [hKpos.ne', hqpos.ne']
          ring
  linarith

/-- Splitting a flat random bitstring of length `m * r` into `m` blocks of length `r`. -/
def blockEquiv (m r : ℕ) : (Fin (m * r) → Bool) ≃ (Fin m → (Fin r → Bool)) where
  toFun R i j := R ⟨i.val * r + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hmul : (i.val + 1) * r ≤ m * r := Nat.mul_le_mul_right r hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩
  invFun B idx :=
    have hr : 0 < r := by
      by_contra hr0
      have h0 : r = 0 := Nat.eq_zero_of_not_pos hr0
      have hlt := idx.isLt
      simp [h0] at hlt
    B ⟨idx.val / r, (Nat.div_lt_iff_lt_mul hr).mpr idx.isLt⟩ ⟨idx.val % r, Nat.mod_lt _ hr⟩
  left_inv R := by
    funext idx
    dsimp only
    have hr : 0 < r := by
      by_contra hr0
      have h0 : r = 0 := Nat.eq_zero_of_not_pos hr0
      have hlt := idx.isLt
      simp [h0] at hlt
    congr 1
    apply Fin.ext
    simpa [Nat.mul_comm] using Nat.div_add_mod idx.val r
  right_inv B := by
    funext i j
    dsimp only
    have hr : 0 < r := Nat.zero_lt_of_lt j.isLt
    have hdiv : (i.val * r + j.val) / r = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * r + j.val) % r = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hlt1 : i.val * r + j.val < m * r := by
      have hi : i.val + 1 ≤ m := i.isLt
      have hmul : (i.val + 1) * r ≤ m * r := Nat.mul_le_mul_right r hi
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hi : (⟨(i.val * r + j.val) / r, (Nat.div_lt_iff_lt_mul hr).mpr hlt1⟩ : Fin m) = i :=
      Fin.ext hdiv
    have hj : (⟨(i.val * r + j.val) % r, Nat.mod_lt _ hr⟩ : Fin r) = j := Fin.ext hmod
    rw [hi, hj]

/-- Taking block `i` of length `r` from `List.ofFn R` recovers `List.ofFn (blockEquiv m r R i)`. -/
theorem drop_take_ofFn_eq_blockEquiv {m r : ℕ} (R : Fin (m * r) → Bool) (i : Fin m) :
    ((List.ofFn R).drop (i.val * r)).take r = List.ofFn (blockEquiv m r R i) := by
  have hle : i.val * r + r ≤ m * r := by
    have hi : i.val + 1 ≤ m := i.isLt
    have hmul : (i.val + 1) * r ≤ m * r := Nat.mul_le_mul_right r hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact hmul
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  simp [blockEquiv]

/-- Counting a Boolean predicate over `List.range m` equals filtering `Fin m`. -/
private theorem countP_range_eq_card_filter (m : ℕ) (g : ℕ → Bool) :
    (List.range m).countP g = (Finset.univ.filter fun i : Fin m => g i.val = true).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add, ih,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp [Fin.val_castSucc, Fin.val_last]

/-- Exact probability of passing threshold `τ` on `m` independent length-`r` blocks of a boolean
predicate `f : List Bool → Bool`. -/
theorem acceptProb_repeatThreshold (f : List Bool → Bool) (r m τ : ℕ) :
    ((Finset.univ.filter fun R : Fin (m * r) → Bool =>
      τ < (List.range m).countP fun i => f (((List.ofFn R).drop (i * r)).take r)).card : ℝ) /
      (2 : ℝ) ^ (m * r) =
      binomTail m τ
        (((Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = true).card : ℝ) /
          (2 : ℝ) ^ r) := by
  let p : ℝ :=
    ((Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = true).card : ℝ) / (2 : ℝ) ^ r
  have hcard_block :
      (Finset.univ.filter fun R : Fin (m * r) → Bool =>
        τ < (List.range m).countP fun i => f (((List.ofFn R).drop (i * r)).take r)).card =
      (Finset.univ.filter fun B : Fin m → (Fin r → Bool) =>
        τ < trueCount (fun i => f (List.ofFn (B i)))).card := by
    refine Finset.card_equiv (blockEquiv m r) fun R => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, trueCount]
    have hcnt : ((List.range m).countP fun i => f (((List.ofFn R).drop (i * r)).take r)) =
        (Finset.univ.filter fun i : Fin m => f (List.ofFn (blockEquiv m r R i)) = true).card := by
      rw [countP_range_eq_card_filter]
      congr 1
      ext i
      simp [drop_take_ofFn_eq_blockEquiv]
    rw [hcnt]
  rw [hcard_block]
  have hfiber :
      (Finset.univ.filter fun B : Fin m → (Fin r → Bool) =>
        τ < trueCount (fun i => f (List.ofFn (B i)))).card =
      ∑ v : Fin m → Bool with τ < trueCount v,
        (Finset.univ.filter fun B : Fin m → (Fin r → Bool) =>
          (fun i => f (List.ofFn (B i))) = v).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨fun i => f (List.ofFn (B i)), h, rfl⟩, fun ⟨_, hv, hEq⟩ => hEq ▸ hv⟩
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro B h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hfiber, Nat.cast_sum, Finset.sum_div]
  unfold binomTail
  refine Finset.sum_congr rfl fun v _ => ?_
  have hpi :
      (Finset.univ.filter fun B : Fin m → (Fin r → Bool) =>
        (fun i => f (List.ofFn (B i))) = v).card =
      ∏ i : Fin m, (Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = v i).card := by
    have heq : (Finset.univ.filter fun B : Fin m → (Fin r → Bool) =>
          (fun i => f (List.ofFn (B i))) = v) =
        Fintype.piFinset fun i : Fin m =>
          Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = v i := by
      ext B
      simp [Fintype.mem_piFinset, funext_iff]
    rw [heq, Fintype.card_piFinset]
  rw [hpi, Nat.cast_prod, show (2 : ℝ) ^ (m * r) = ∏ _ : Fin m, (2 : ℝ) ^ r by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]]
  rw [← Finset.prod_div_distrib]
  unfold binomWeight
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hvi : v i
  · have hcomp :
        (Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = true).card +
          (Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = false).card = 2 ^ r := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = true)
          (Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = false) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        rw [hx1] at hx2
        cases hx2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          (Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = true) ∪
            (Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = false) = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases f (List.ofFn x) <;> simp
      rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcompR :
        ((Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = true).card : ℝ) +
          ((Finset.univ.filter fun x : Fin r → Bool => f (List.ofFn x) = false).card : ℝ) =
        (2 : ℝ) ^ r := by exact_mod_cast hcomp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp [hpos.ne']
    linarith
  · simp

/-- Ignoring trailing unused random bits does not change acceptance probability over uniform
bitstrings: if `r ≤ R` and `g` depends only on `rand.take r`, then the acceptance probability over
`R` random bits equals that over `r` random bits. -/
theorem acceptProb_take_prefix (g : List Bool → Bool) {r R : ℕ} (hle : r ≤ R)
    (hdep : ∀ w : List Bool, g w = g (w.take r)) :
    ((Finset.univ.filter fun z : Fin R → Bool => g (List.ofFn z) = true).card : ℝ) /
      (2 : ℝ) ^ R =
    ((Finset.univ.filter fun x : Fin r → Bool => g (List.ofFn x) = true).card : ℝ) /
      (2 : ℝ) ^ r := by
  let splitEquiv : (Fin R → Bool) ≃ ((Fin r → Bool) × (Fin (R - r) → Bool)) :=
    { toFun := fun z =>
        (fun i => z ⟨i.val, lt_of_lt_of_le i.isLt hle⟩,
         fun j => z ⟨r + j.val, by omega⟩)
      invFun := fun p idx =>
        if h : idx.val < r then p.1 ⟨idx.val, h⟩ else p.2 ⟨idx.val - r, by omega⟩
      left_inv := fun z => by
        funext idx
        dsimp only
        by_cases h : idx.val < r
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]
          exact congrArg z (Fin.ext (by dsimp only; omega))
      right_inv := fun p => by
        ext i
        · simp [i.isLt]
        · dsimp only
          have hnot : ¬ (r + i.val < r) := by omega
          rw [dite_eq_right hnot]
          exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left r i.val)) }
  have htake (z : Fin R → Bool) :
      (List.ofFn z).take r = List.ofFn (splitEquiv z).1 := by
    refine List.ext_getElem (by simp [hle]) fun i _ _ => by simp [splitEquiv]
  have hcard :
      (Finset.univ.filter fun z : Fin R → Bool => g (List.ofFn z) = true).card =
      ((Finset.univ.filter fun x : Fin r → Bool => g (List.ofFn x) = true) ×ˢ
        (Finset.univ : Finset (Fin (R - r) → Bool))).card := by
    refine Finset.card_equiv splitEquiv fun z => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    rw [hdep (List.ofFn z), htake z]
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ R = (2 : ℝ) ^ r * (2 : ℝ) ^ (R - r) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (R - r) := by positivity
  exact mul_div_mul_right _ _ hpos.ne'

end BinomialChebyshev

end Papers.arxiv_0810_4840
