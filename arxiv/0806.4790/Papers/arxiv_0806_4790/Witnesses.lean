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

public import CslibFrontier.Probability.KWiseIndependent
public import Papers.arxiv_0806_4790.CaseTwo
public import Papers.arxiv_0806_4790.Defs
public import Papers.arxiv_0806_4790.GeneralVariance
public import Papers.arxiv_0806_4790.Streaming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness Remarks and Joint Non-Vacuity Witnesses (`arXiv:0806.4790`)

This module formalizes two explicit structural remarks from Braverman, Chung, Liu, Mitzenmacher,
and Ostrovsky, *"AMS Without 4-Wise Independence on Product Domains"* (`arXiv:0806.4790`),
together with concrete non-degenerate intended-domain joint non-vacuity witnesses for every
standing hypothesis and headline theorem:

* **Non-4-wise-independence of the product hash `H` (`main.tex:188`)**: for `k ≥ 2` and `n ≥ 2`,
  the product hash `H(p) = ∏ j, h_j(p_j)` always satisfies `H(p₀₀) H(p₀₁) H(p₁₀) H(p₁₁) = 1` on
  any axis-aligned rectangle, so `H` is neither `IsFourWiseDistinct` nor
  `Cslib.Probability.IsKWiseIndependentHash 4` (even when each coordinate hash `h_j` is 4-wise
  independent).
* **Tightness of the `3^k` variance factor (`main.tex:515`)**: on a nonzero constant vector over
  `[n]^k` with `k ≥ 1` and `n ≥ 3 k`, `Var[Y] ≥ (1 / 3) * 3^k * (𝔼[Y])²`, establishing
  `Var[Y] = Ω(3^k (𝔼[Y])²)`.
* **Joint intended-domain non-vacuity (`witness_joint_nonvacuity`)**: concrete instantiation of
  Definition 1, Figure 1, Lemmas 1–3, Theorems 1–2, Corollaries 1–2, and the Lemma 2 typo
  counterexample on `Fin 4` / `Fin 9` using `trinomialSignHash` and non-independent streams
  `witnessStream2`, `witnessStream3` with positive squared `ℓ₂` discrepancy.

## Main definitions

* `Papers.arxiv_0806_4790.productBitHash`: 1-bit product hash (`Fin (2 ^ 1)` XOR across `k`
  coordinates) matching `productHash` under `bitSignReal`.
* `Papers.arxiv_0806_4790.witnessStream2`, `Papers.arxiv_0806_4790.witnessStream3`: concrete
  non-independent 2-D and 3-D streams on `Fin 4`.

## Main results

* `Papers.arxiv_0806_4790.not_isFourWiseDistinct_productHash`,
  `Papers.arxiv_0806_4790.not_isKWiseIndependentHash_four_productBitHash`: `H` is not 4-wise
  independent (`main.tex:188`).
* `Papers.arxiv_0806_4790.variance_productSketch_const_ge_third_three_pow`:
  `Var[Y] ≥ (1 / 3) * 3^k * (𝔼[Y])²` on constant vectors (`main.tex:515`).
* `Papers.arxiv_0806_4790.witness_joint_nonvacuity`: simultaneous intended-domain instantiation
  of all standing hypotheses and headline theorems.
-/

public section

namespace Papers.arxiv_0806_4790

open Finset Fintype Cslib.Probability Cslib.Streaming
open scoped BigOperators

/-! ### Non-4-wise-independence of the product hash `H` (`main.tex:188`) -/

/-- The four corners of an axis-aligned rectangle in `[n]^k` (`k ≥ 2`, `n ≥ 2`). -/
def rectCorner {k n : ℕ} (hn : 2 ≤ n) (b₀ b₁ : Bool) : Fin k → Fin n :=
  fun j ↦
    if j.val = 0 then (if b₀ then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    else if j.val = 1 then (if b₁ then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    else ⟨0, by omega⟩

private theorem rectCorner_ne {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) {a₀ a₁ b₀ b₁ : Bool}
    (h : (a₀, a₁) ≠ (b₀, b₁)) :
    rectCorner (k := k) hn a₀ a₁ ≠ rectCorner (k := k) hn b₀ b₁ := by
  intro heq
  apply h
  have h0 := congrFun heq ⟨0, by omega⟩
  have h1 := congrFun heq ⟨1, by omega⟩
  simp only [rectCorner, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega] at h0 h1
  have ha0 : a₀ = b₀ := by
    cases a₀ <;> cases b₀ <;> simp_all [Fin.ext_iff]
  have ha1 : a₁ = b₁ := by
    cases a₁ <;> cases b₁ <;> simp_all [Fin.ext_iff]
  exact Prod.ext ha0 ha1

/-- On any axis-aligned rectangle `{p₀₀, p₀₁, p₁₀, p₁₁} ⊆ [n]^k`, the product of `H` over the four
corners is identically `1` for every choice of coordinate hashes (`main.tex:188`). -/
theorem productHash_mul_rect {ι Y : Type*} {k n : ℕ} (hn : 2 ≤ n) (h : ι → Fin n → Y)
    {sgn : Y → ℝ} (hsgn : ∀ y, sgn y ^ 2 = 1) (θ : Fin k → ι) :
    productHash h sgn θ (rectCorner hn false false) *
      productHash h sgn θ (rectCorner hn false true) *
      productHash h sgn θ (rectCorner hn true false) *
      productHash h sgn θ (rectCorner hn true true) = 1 := by
  simp only [productHash_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  by_cases hj0 : j.val = 0
  · simp only [rectCorner, hj0, ↓reduceIte, Bool.false_eq_true]
    have hsq0 := hsgn (h (θ j) ⟨0, by omega⟩)
    have hsq1 := hsgn (h (θ j) ⟨1, by omega⟩)
    calc sgn (h (θ j) ⟨0, by omega⟩) * sgn (h (θ j) ⟨0, by omega⟩) *
            sgn (h (θ j) ⟨1, by omega⟩) * sgn (h (θ j) ⟨1, by omega⟩)
        = sgn (h (θ j) ⟨0, by omega⟩) ^ 2 * sgn (h (θ j) ⟨1, by omega⟩) ^ 2 := by ring
      _ = 1 := by rw [hsq0, hsq1, mul_one]
  · by_cases hj1 : j.val = 1
    · simp only [rectCorner, hj1, ↓reduceIte, Bool.false_eq_true]
      have hsq0 := hsgn (h (θ j) ⟨0, by omega⟩)
      have hsq1 := hsgn (h (θ j) ⟨1, by omega⟩)
      calc sgn (h (θ j) ⟨0, by omega⟩) * sgn (h (θ j) ⟨1, by omega⟩) *
              sgn (h (θ j) ⟨0, by omega⟩) * sgn (h (θ j) ⟨1, by omega⟩)
          = sgn (h (θ j) ⟨0, by omega⟩) ^ 2 * sgn (h (θ j) ⟨1, by omega⟩) ^ 2 := by ring
        _ = 1 := by rw [hsq0, hsq1, mul_one]
    · simp only [rectCorner, hj0, hj1, ↓reduceIte]
      have hsq0 := hsgn (h (θ j) ⟨0, by omega⟩)
      calc sgn (h (θ j) ⟨0, by omega⟩) * sgn (h (θ j) ⟨0, by omega⟩) *
              sgn (h (θ j) ⟨0, by omega⟩) * sgn (h (θ j) ⟨0, by omega⟩)
          = (sgn (h (θ j) ⟨0, by omega⟩) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hsq0, one_pow]

/-- **Remark (`main.tex:188`)**: for `k ≥ 2` and `n ≥ 2`, the product sign hash `H(p) = ∏ h_j(p_j)`
is never 4-wise independent (`¬ IsFourWiseDistinct (productHash h sgn)`). -/
theorem not_isFourWiseDistinct_productHash {ι Y : Type*} [Fintype ι] {k n : ℕ}
    (hk : 2 ≤ k) (hn : 2 ≤ n) (h : ι → Fin n → Y) {sgn : Y → ℝ} (hsgn : ∀ y, sgn y ^ 2 = 1) :
    ¬ IsFourWiseDistinct (productHash (k := k) h sgn) := by
  classical
  intro h4
  have hdens := h4
    (rectCorner hn false false) (rectCorner hn false true)
    (rectCorner hn true false) (rectCorner hn true true)
    1 1 1 (-1)
    (rectCorner_ne hk hn (by decide)) (rectCorner_ne hk hn (by decide))
    (rectCorner_ne hk hn (by decide)) (rectCorner_ne hk hn (by decide))
    (rectCorner_ne hk hn (by decide)) (rectCorner_ne hk hn (by decide))
  have hempty : ({θ : Fin k → ι |
      productHash h sgn θ (rectCorner hn false false) = 1 ∧
      productHash h sgn θ (rectCorner hn false true) = 1 ∧
      productHash h sgn θ (rectCorner hn true false) = 1 ∧
      productHash h sgn θ (rectCorner hn true true) = -1} : Finset _) = ∅ := by
    refine Finset.filter_false_of_mem fun θ _ ⟨h1, h2, h3, h4'⟩ ↦ ?_
    have hprod := productHash_mul_rect hn h hsgn θ
    rw [h1, h2, h3, h4'] at hprod
    norm_num at hprod
  rw [hempty, Finset.dens_empty] at hdens
  norm_num at hdens

/-- 1-bit parity product hash `Fin (2 ^ 1)` corresponding to `productHash h bitSignReal` via
`bitSign (a + b) = bitSign a * bitSign b`. -/
def productBitHash {ι : Type*} {k n : ℕ} (h : ι → Fin n → Fin (2 ^ 1))
    (θ : Fin k → ι) (p : Fin k → Fin n) : Fin (2 ^ 1) :=
  ∑ j : Fin k, h (θ j) (p j)

theorem bitSignReal_productBitHash {ι : Type*} {k n : ℕ} (h : ι → Fin n → Fin (2 ^ 1))
    (θ : Fin k → ι) (p : Fin k → Fin n) :
    bitSignReal (productBitHash h θ p) = productHash h bitSignReal θ p := by
  rw [productHash_eq_prod, bitSignReal_eq_cast]
  unfold productBitHash
  have hInt : bitSign (∑ j : Fin k, h (θ j) (p j)) = ∏ j : Fin k, bitSign (h (θ j) (p j)) := by
    induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, bitSign_zero]
    | cons j s hj ih =>
      rw [Finset.sum_cons, Finset.prod_cons, bitSign_add, ih]
  rw [hInt, Int.cast_prod]
  rfl

/-- **Remark (`main.tex:188`) in `Cslib.Probability.IsKWiseIndependentHash` form**: for `k ≥ 2` and
`n ≥ 2`, `productBitHash h` is never 4-wise independent on `[n]^k`, even when `h` itself is 4-wise
independent (e.g. `trinomialSignHash n`). -/
theorem not_isKWiseIndependentHash_four_productBitHash {ι : Type*} [Fintype ι] {k n : ℕ}
    (hk : 2 ≤ k) (hn : 2 ≤ n) (h : ι → Fin n → Fin (2 ^ 1)) :
    ¬ IsKWiseIndependentHash 4 (productBitHash (k := k) h) := by
  intro hh
  have h4 : IsFourWiseDistinct (productBitHash (k := k) h) :=
    isFourWiseDistinct_of_isKWiseIndependentHash (by decide) hh
  have hdens := h4
    (rectCorner hn false false) (rectCorner hn false true)
    (rectCorner hn true false) (rectCorner hn true true)
    0 0 0 1
    (rectCorner_ne hk hn (by decide)) (rectCorner_ne hk hn (by decide))
    (rectCorner_ne hk hn (by decide)) (rectCorner_ne hk hn (by decide))
    (rectCorner_ne hk hn (by decide)) (rectCorner_ne hk hn (by decide))
  have hempty : ({θ : Fin k → ι |
      productBitHash h θ (rectCorner hn false false) = 0 ∧
      productBitHash h θ (rectCorner hn false true) = 0 ∧
      productBitHash h θ (rectCorner hn true false) = 0 ∧
      productBitHash h θ (rectCorner hn true true) = 1} : Finset _) = ∅ := by
    refine Finset.filter_false_of_mem fun θ _ ⟨h1, h2, h3, h4'⟩ ↦ ?_
    have hprod := productHash_mul_rect hn h bitSignReal_sq θ
    rw [← bitSignReal_productBitHash, ← bitSignReal_productBitHash,
      ← bitSignReal_productBitHash, ← bitSignReal_productBitHash, h1, h2, h3, h4',
      bitSignReal_zero, bitSignReal_one] at hprod
    norm_num at hprod
  rw [hempty, Finset.dens_empty] at hdens
  norm_num at hdens

/-! ### Tightness of the `3^k` variance factor on constant vectors (`main.tex:515`) -/

/-- **Tightness remark (`main.tex:515`)**: for every `k ≥ 1`, `n ≥ 3 * k`, nonzero constant
`c : ℝ`, and 4-wise independent sign hash family `h`, the uniform vector `v ≡ c` satisfies
`Var[Y] ≥ (1 / 3) * 3^k * (𝔼[Y])²`, establishing `Var[Y] = Ω(3^k (𝔼[Y])²)`. -/
theorem variance_productSketch_const_ge_third_three_pow {ι Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] {k n : ℕ} {h : ι → Fin n → Y} {sgn : Y → ℝ}
    (hh : IsKWiseIndependentHash 4 h) (hsgn : ∀ y, sgn y ^ 2 = 1) (hsgn₀ : 𝔼 y, sgn y = 0)
    (hk : 1 ≤ k) (hn : 3 * k ≤ n) {c : ℝ} (hc : c ≠ 0) :
    (1 / 3 : ℝ) * (3 : ℝ) ^ k *
        (𝔼 θ : Fin k → ι, productSketch (k := k) (n := n) h sgn θ (fun _ ↦ c)) ^ 2 ≤
      𝔼 θ : Fin k → ι,
        (productSketch (k := k) (n := n) h sgn θ (fun _ ↦ c) -
          𝔼 θ', productSketch (k := k) (n := n) h sgn θ' (fun _ ↦ c)) ^ 2 := by
  have hmean := expect_productSketch (k := k) (n := n) (hh.mono (by norm_num)) hsgn hsgn₀
    (fun _ ↦ c)
  rw [hmean, variance_productSketch_const (k := k) (n := n) hh hsgn hsgn₀ c]
  have hμ : sqL2Norm (fun _ : Fin k → Fin n ↦ c) = c ^ 2 * (n : ℝ) ^ k := by
    simp [sqL2Norm_eq_sum, Fintype.card_pi, Fintype.card_fin, mul_comm]
  rw [hμ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hnk : (3 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbern : 1 + (k : ℝ) * (-(2 / (3 * (n : ℝ)))) ≤ (1 + -(2 / (3 * (n : ℝ)))) ^ k := by
    refine one_add_mul_le_pow ?_ k
    have h1 : (2 : ℝ) ≤ 3 * (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by
        have : 3 ≤ n := by omega
        exact_mod_cast this
      linarith
    have hdiv : 2 / (3 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h1
    linarith
  have h79 : (7 / 9 : ℝ) ≤ (1 - 2 / (3 * (n : ℝ))) ^ k := by
    have hk_le : (k : ℝ) * (2 / (3 * (n : ℝ))) ≤ 2 / 9 := by
      have hdiv : (k : ℝ) / (n : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        linarith
      calc (k : ℝ) * (2 / (3 * (n : ℝ))) = (2 / 3) * ((k : ℝ) / (n : ℝ)) := by ring
        _ ≤ (2 / 3) * (1 / 3) := by linarith
        _ = 2 / 9 := by norm_num
    have heq : (1 - 2 / (3 * (n : ℝ))) ^ k = (1 + -(2 / (3 * (n : ℝ)))) ^ k := by ring
    rw [heq]
    linarith
  have h3k : (3 : ℝ) ≤ (3 : ℝ) ^ k := by
    calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
      _ ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hratio : (1 / 3 : ℝ) * (3 : ℝ) ^ k + 1 ≤ (3 - 2 / (n : ℝ)) ^ k := by
    have hfac : (3 - 2 / (n : ℝ)) ^ k = (3 : ℝ) ^ k * (1 - 2 / (3 * (n : ℝ))) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [hfac]
    have hmul : (7 / 9 : ℝ) * (3 : ℝ) ^ k ≤ (3 : ℝ) ^ k * (1 - 2 / (3 * (n : ℝ))) ^ k := by
      have h3k_nn : (0 : ℝ) ≤ (3 : ℝ) ^ k := by positivity
      nlinarith
    linarith
  have hscale : (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) ^ k =
      (3 - 2 / (n : ℝ)) ^ k * (n : ℝ) ^ (2 * k) := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp
  have hpoly : (1 / 3 : ℝ) * (3 : ℝ) ^ k * ((n : ℝ) ^ k) ^ 2 ≤
      (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) ^ k - (n : ℝ) ^ (2 * k) := by
    rw [hscale, ← pow_mul, mul_comm k 2]
    have hn2k : (0 : ℝ) ≤ (n : ℝ) ^ (2 * k) := by positivity
    nlinarith
  have hc4 : (0 : ℝ) ≤ c ^ 4 := by positivity
  have hlhs : (1 / 3 : ℝ) * (3 : ℝ) ^ k * (c ^ 2 * (n : ℝ) ^ k) ^ 2 =
      c ^ 4 * ((1 / 3 : ℝ) * (3 : ℝ) ^ k * ((n : ℝ) ^ k) ^ 2) := by ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left hpoly hc4

/-! ### Concrete non-independent streams and joint intended-domain non-vacuity witnesses -/

/-- Non-independent 2-D stream `[(0, 0), (1, 1)]` on `[4]^2`. -/
def witnessStream2 : List (Fin 2 → Fin 4) :=
  [![0, 0], ![1, 1]]

/-- Non-independent 3-D stream `[(0, 0, 0), (1, 1, 1)]` on `[4]^3`. -/
def witnessStream3 : List (Fin 3 → Fin 4) :=
  [![0, 0, 0], ![1, 1, 1]]

/-- Helper for evaluating `List.count` on concrete 2-element streams. -/
private theorem count_two_stream {α : Type*} [DecidableEq α] (a b x : α) :
    ([a, b] : List α).count x = (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  simp [List.count_cons, beq_iff_eq, add_comm]

/-- `witnessStream2` has strictly positive squared `ℓ₂` independence discrepancy `1 / 4`. -/
theorem sqL2Norm_independenceDiffVec_witnessStream2 :
    sqL2Norm (independenceDiffVec witnessStream2) = 1 / 4 := by
  rw [sqL2Norm_eq_sum]
  have hval : ∀ p : Fin 2 → Fin 4, independenceDiffVec witnessStream2 p =
      if p = ![0, 0] ∨ p = ![1, 1] then (1 / 4 : ℝ)
      else if p = ![0, 1] ∨ p = ![1, 0] then -(1 / 4 : ℝ) else 0 := by
    intro p
    rw [independenceDiffVec_eq_sub, empiricalProb_eq_count_div_length, productMarginalProb_eq_prod,
      Fin.prod_univ_two, marginalProb_eq_count_div_length, marginalProb_eq_count_div_length]
    unfold witnessStream2
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.map_cons, List.map_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, count_two_stream]
    have h0 : p 0 = 0 ∨ p 0 = 1 ∨ p 0 = 2 ∨ p 0 = 3 := by
      generalize p 0 = x; fin_cases x <;> simp
    have h1 : p 1 = 0 ∨ p 1 = 1 ∨ p 1 = 2 ∨ p 1 = 3 := by
      generalize p 1 = x; fin_cases x <;> simp
    have hp : p = ![p 0, p 1] := by
      funext i; fin_cases i <;> rfl
    rw [hp]
    rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 <;>
      rw [h0, h1] <;> norm_num [funext_iff, Fin.forall_fin_two]
  simp only [hval]
  have hsum_eq : ∑ p : Fin 2 → Fin 4,
      (if p = ![0, 0] ∨ p = ![1, 1] then (1 / 4 : ℝ)
        else if p = ![0, 1] ∨ p = ![1, 0] then -(1 / 4 : ℝ) else 0) ^ 2 =
      ∑ x : Fin 4, ∑ y : Fin 4,
        (if (![x, y] : Fin 2 → Fin 4) = ![0, 0] ∨ (![x, y] : Fin 2 → Fin 4) = ![1, 1]
          then (1 / 4 : ℝ)
          else if (![x, y] : Fin 2 → Fin 4) = ![0, 1] ∨ (![x, y] : Fin 2 → Fin 4) = ![1, 0]
            then -(1 / 4 : ℝ) else 0) ^ 2 := by
    let e : (Fin 4 × Fin 4) ≃ (Fin 2 → Fin 4) :=
      { toFun := fun xy ↦ ![xy.1, xy.2]
        invFun := fun p ↦ (p 0, p 1)
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ by funext i; fin_cases i <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    rfl
  rw [hsum_eq]
  norm_num [Fin.sum_univ_four, funext_iff, Fin.forall_fin_two]

/-- `witnessStream3` has strictly positive squared `ℓ₂` independence discrepancy `3 / 8`. -/
theorem sqL2Norm_independenceDiffVec_witnessStream3 :
    sqL2Norm (independenceDiffVec witnessStream3) = 3 / 8 := by
  rw [sqL2Norm_eq_sum]
  let S₀ : Finset (Fin 3 → Fin 4) :=
    {![0, 0, 0], ![1, 1, 1]}
  let S₁ : Finset (Fin 3 → Fin 4) :=
    {![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]}
  have hval : ∀ p : Fin 3 → Fin 4, independenceDiffVec witnessStream3 p ^ 2 =
      if p ∈ S₀ then (9 / 64 : ℝ) else if p ∈ S₁ then (1 / 64 : ℝ) else 0 := by
    intro p
    rw [independenceDiffVec_eq_sub, empiricalProb_eq_count_div_length, productMarginalProb_eq_prod,
      Fin.prod_univ_three, marginalProb_eq_count_div_length, marginalProb_eq_count_div_length,
      marginalProb_eq_count_div_length]
    unfold witnessStream3
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.map_cons, List.map_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, count_two_stream]
    have hp : p = ![p 0, p 1, p 2] := by
      funext i; fin_cases i <;> rfl
    have h0 : p 0 = 0 ∨ p 0 = 1 ∨ (p 0 ≠ 0 ∧ p 0 ≠ 1) := by
      generalize p 0 = x; fin_cases x <;> simp
    have h1 : p 1 = 0 ∨ p 1 = 1 ∨ (p 1 ≠ 0 ∧ p 1 ≠ 1) := by
      generalize p 1 = x; fin_cases x <;> simp
    have h2 : p 2 = 0 ∨ p 2 = 1 ∨ (p 2 ≠ 0 ∧ p 2 ≠ 1) := by
      generalize p 2 = x; fin_cases x <;> simp
    rcases h0 with h0 | h0 | ⟨h0a, h0b⟩
    · rcases h1 with h1 | h1 | ⟨h1a, h1b⟩
      · rcases h2 with h2 | h2 | ⟨h2a, h2b⟩
        · rw [hp, h0, h1, h2]
          norm_num [S₀, S₁, funext_iff, Fin.forall_fin_succ]
        · rw [hp, h0, h1, h2]
          norm_num [S₀, S₁, funext_iff, Fin.forall_fin_succ]
        · have hnot0 : p ∉ S₀ := by
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ h2a (congrFun h 2), fun h ↦ h2b (congrFun h 2)⟩
          have hnot1 : p ∉ S₁ := by
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2),
              fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2),
              fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2)⟩
          have hne0 : (![0, 0, 0] : Fin 3 → Fin 4) ≠ p := fun h ↦ h2a (congrFun h.symm 2)
          have hne1 : (![1, 1, 1] : Fin 3 → Fin 4) ≠ p := fun h ↦ h2b (congrFun h.symm 2)
          simp [hnot0, hnot1, hne0, hne1, h2a.symm, h2b.symm]
      · rcases h2 with h2 | h2 | ⟨h2a, h2b⟩
        · rw [hp, h0, h1, h2]
          norm_num [S₀, S₁, funext_iff, Fin.forall_fin_succ]
        · rw [hp, h0, h1, h2]
          norm_num [S₀, S₁, funext_iff, Fin.forall_fin_succ]
        · have hnot0 : p ∉ S₀ := by
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ h2a (congrFun h 2), fun h ↦ h2b (congrFun h 2)⟩
          have hnot1 : p ∉ S₁ := by
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2),
              fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2),
              fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2)⟩
          have hne0 : (![0, 0, 0] : Fin 3 → Fin 4) ≠ p := fun h ↦ h2a (congrFun h.symm 2)
          have hne1 : (![1, 1, 1] : Fin 3 → Fin 4) ≠ p := fun h ↦ h2b (congrFun h.symm 2)
          simp [hnot0, hnot1, hne0, hne1, h2a.symm, h2b.symm]
      · have hnot0 : p ∉ S₀ := by
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ h1a (congrFun h 1), fun h ↦ h1b (congrFun h 1)⟩
        have hnot1 : p ∉ S₁ := by
          simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h ↦ h1a (congrFun h 1), fun h ↦ h1b (congrFun h 1),
            fun h ↦ h1b (congrFun h 1), fun h ↦ h1a (congrFun h 1),
            fun h ↦ h1a (congrFun h 1), fun h ↦ h1b (congrFun h 1)⟩
        have hne0 : (![0, 0, 0] : Fin 3 → Fin 4) ≠ p := fun h ↦ h1a (congrFun h.symm 1)
        have hne1 : (![1, 1, 1] : Fin 3 → Fin 4) ≠ p := fun h ↦ h1b (congrFun h.symm 1)
        simp [hnot0, hnot1, hne0, hne1, h1a.symm, h1b.symm]
    · rcases h1 with h1 | h1 | ⟨h1a, h1b⟩
      · rcases h2 with h2 | h2 | ⟨h2a, h2b⟩
        · rw [hp, h0, h1, h2]
          norm_num [S₀, S₁, funext_iff, Fin.forall_fin_succ]
        · rw [hp, h0, h1, h2]
          norm_num [S₀, S₁, funext_iff, Fin.forall_fin_succ]
        · have hnot0 : p ∉ S₀ := by
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ h2a (congrFun h 2), fun h ↦ h2b (congrFun h 2)⟩
          have hnot1 : p ∉ S₁ := by
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2),
              fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2),
              fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2)⟩
          have hne0 : (![0, 0, 0] : Fin 3 → Fin 4) ≠ p := fun h ↦ h2a (congrFun h.symm 2)
          have hne1 : (![1, 1, 1] : Fin 3 → Fin 4) ≠ p := fun h ↦ h2b (congrFun h.symm 2)
          simp [hnot0, hnot1, hne0, hne1, h2a.symm, h2b.symm]
      · rcases h2 with h2 | h2 | ⟨h2a, h2b⟩
        · rw [hp, h0, h1, h2]
          norm_num [S₀, S₁, funext_iff, Fin.forall_fin_succ]
        · rw [hp, h0, h1, h2]
          norm_num [S₀, S₁, funext_iff, Fin.forall_fin_succ]
        · have hnot0 : p ∉ S₀ := by
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ h2a (congrFun h 2), fun h ↦ h2b (congrFun h 2)⟩
          have hnot1 : p ∉ S₁ := by
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2),
              fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2),
              fun h ↦ h2b (congrFun h 2), fun h ↦ h2a (congrFun h 2)⟩
          have hne0 : (![0, 0, 0] : Fin 3 → Fin 4) ≠ p := fun h ↦ h2a (congrFun h.symm 2)
          have hne1 : (![1, 1, 1] : Fin 3 → Fin 4) ≠ p := fun h ↦ h2b (congrFun h.symm 2)
          simp [hnot0, hnot1, hne0, hne1, h2a.symm, h2b.symm]
      · have hnot0 : p ∉ S₀ := by
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ h1a (congrFun h 1), fun h ↦ h1b (congrFun h 1)⟩
        have hnot1 : p ∉ S₁ := by
          simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h ↦ h1a (congrFun h 1), fun h ↦ h1b (congrFun h 1),
            fun h ↦ h1b (congrFun h 1), fun h ↦ h1a (congrFun h 1),
            fun h ↦ h1a (congrFun h 1), fun h ↦ h1b (congrFun h 1)⟩
        have hne0 : (![0, 0, 0] : Fin 3 → Fin 4) ≠ p := fun h ↦ h1a (congrFun h.symm 1)
        have hne1 : (![1, 1, 1] : Fin 3 → Fin 4) ≠ p := fun h ↦ h1b (congrFun h.symm 1)
        simp [hnot0, hnot1, hne0, hne1, h1a.symm, h1b.symm]
    · have hnot0 : p ∉ S₀ := by
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ h0a (congrFun h 0), fun h ↦ h0b (congrFun h 0)⟩
      have hnot1 : p ∉ S₁ := by
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h ↦ h0a (congrFun h 0), fun h ↦ h0a (congrFun h 0),
          fun h ↦ h0a (congrFun h 0), fun h ↦ h0b (congrFun h 0),
          fun h ↦ h0b (congrFun h 0), fun h ↦ h0b (congrFun h 0)⟩
      have hne0 : (![0, 0, 0] : Fin 3 → Fin 4) ≠ p := fun h ↦ h0a (congrFun h.symm 0)
      have hne1 : (![1, 1, 1] : Fin 3 → Fin 4) ≠ p := fun h ↦ h0b (congrFun h.symm 0)
      simp [hnot0, hnot1, hne0, hne1, h0a.symm, h0b.symm]
  simp only [hval]
  have hdisj : Disjoint S₀ S₁ := by decide
  have hcard0 : #S₀ = 2 := by decide
  have hcard1 : #S₁ = 6 := by decide
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hf0 : Finset.univ.filter (· ∈ S₀) = S₀ := by
    ext p; simp
  have hf1 : (Finset.univ.filter (· ∉ S₀)).filter (· ∈ S₁) = S₁ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hp
    exact Finset.disjoint_right.mp hdisj hp
  rw [hf0, hf1, hcard0, hcard1]
  norm_num

/-- **Joint intended-domain non-vacuity witness**: simultaneously instantiates Definition 1,
non-4-wise-independence of `H`, Figure 1, Lemmas 1–3, the `main.tex:512` typo counterexample,
`Ω(3^k)` variance tightness, Theorem 1, and Corollaries 1–2 on concrete non-degenerate parameters
(`n = 4, m = 4, k = 3, ε = 1 / 2, δ = 1 / 4` and `n = 9` for tightness) using the explicit
4-wise independent trinomial hash family `trinomialSignHash` and non-independent streams
`witnessStream2`, `witnessStream3`. -/
theorem witness_joint_nonvacuity :
    IsKWiseIndependentHash 4 (trinomialSignHash 4) ∧
    IsFourWiseDistinct (trinomialSignHash 4) ∧
    ¬ IsKWiseIndependentHash 4 (productBitHash (k := 2) (trinomialSignHash 4)) ∧
    0 < sqL2Norm (independenceDiffVec witnessStream2) ∧
    0 < sqL2Norm (independenceDiffVec witnessStream3) ∧
    (𝔼 θ : Fin 2 → TrinomialSeed 4,
        productSketch (trinomialSignHash 4) bitSignReal θ (independenceDiffVec witnessStream2) =
          1 / 4) ∧
    (𝔼 θ : Fin 3 → TrinomialSeed 4,
        productSketch (trinomialSignHash 4) bitSignReal θ (independenceDiffVec witnessStream3) =
          3 / 8) ∧
    (3 * (𝔼 θ : Fin 2 → TrinomialSeed 4,
        productSketch (k := 2) (n := 4) (trinomialSignHash 4) bitSignReal θ (fun _ ↦ 1)) ^ 2 <
      𝔼 θ : Fin 2 → TrinomialSeed 4,
        (productSketch (k := 2) (n := 4) (trinomialSignHash 4) bitSignReal θ (fun _ ↦ 1) -
          𝔼 θ', productSketch (k := 2) (n := 4) (trinomialSignHash 4) bitSignReal θ'
            (fun _ ↦ 1)) ^ 2) ∧
    (𝔼 θ : Fin 3 → TrinomialSeed 4,
        productSketch (trinomialSignHash 4) bitSignReal θ (fun p ↦ if p = 0 then 2 else 0) ≠
          l2Norm (fun p : Fin 3 → Fin 4 ↦ if p = 0 then 2 else 0)) ∧
    ((1 / 3 : ℝ) * (3 : ℝ) ^ 3 *
        (𝔼 θ : Fin 3 → TrinomialSeed 9,
          productSketch (k := 3) (n := 9) (trinomialSignHash 9) bitSignReal θ (fun _ ↦ 1)) ^ 2 ≤
      𝔼 θ : Fin 3 → TrinomialSeed 9,
        (productSketch (k := 3) (n := 9) (trinomialSignHash 9) bitSignReal θ (fun _ ↦ 1) -
          𝔼 θ', productSketch (k := 3) (n := 9) (trinomialSignHash 9) bitSignReal θ'
            (fun _ ↦ 1)) ^ 2) ∧
    (indepMoM 4 2 (momGroups (1 / 4)) (momSamples 2 (1 / 2))).Solves (1 / 4)
      (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
          (1 / 2) * sqL2Norm (independenceDiffVec s) ∧
        |y - sqL2Norm (independenceDiffVec s)| ≤ 1 / 2) 4 ∧
    (indepMoM 4 3 (momGroups (1 / 4)) (momSamples 3 (1 / 2))).Solves (1 / 4)
      (fun s y ↦ |y - sqL2Norm (independenceDiffVec s)| ≤
        (1 / 2) * sqL2Norm (independenceDiffVec s)) 4 ∧
    (indepMoML2 4 3 (momGroups (1 / 4)) (momSamples 3 (1 / 2))).Solves (1 / 4)
      (fun s y ↦ |y - l2Norm (independenceDiffVec s)| ≤
        (1 / 2) * l2Norm (independenceDiffVec s)) 4 := by
  have hh4 := isKWiseIndependentHash_trinomialSignHash 4
  have hh9 := isKWiseIndependentHash_trinomialSignHash 9
  have h4w := isFourWiseDistinct_of_isKWiseIndependentHash (by decide) hh4
  have hnot4 := not_isKWiseIndependentHash_four_productBitHash (k := 2) (by norm_num) (by norm_num)
    (trinomialSignHash 4)
  have h2 := sqL2Norm_independenceDiffVec_witnessStream2
  have h3 := sqL2Norm_independenceDiffVec_witnessStream3
  have hlem1 := lemma_varx hh4 bitSignReal_sq expect_bitSignReal
    (independenceDiffVec witnessStream2)
  have hlem2 := lemma_main hh4 bitSignReal_sq expect_bitSignReal
    (independenceDiffVec witnessStream3)
  have hgt3 := variance_productSketch_two_const_gt_three hh4 bitSignReal_sq expect_bitSignReal
    (by norm_num : 3 ≤ 4) (one_ne_zero : (1 : ℝ) ≠ 0)
  have hcex := counterexample_lemma_main_literal_l2Norm hh4 bitSignReal_sq expect_bitSignReal
  have htight := variance_productSketch_const_ge_third_three_pow (k := 3) (n := 9)
    hh9 bitSignReal_sq expect_bitSignReal (by norm_num) (by norm_num) (one_ne_zero : (1 : ℝ) ≠ 0)
  have hthm1 := theorem_case2_asymptotic (n := 4) (m := 4) (by norm_num) (by norm_num)
    (ε := 1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcor2 := corollary_l2_sq_independence_asymptotic (n := 4) (m := 4) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (ε := 1 / 2) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcor1 := corollary_l2_independence_asymptotic (n := 4) (m := 4) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (ε := 1 / 2) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hh4, h4w, hnot4, by rw [h2]; norm_num, by rw [h3]; norm_num,
    hlem1.1.trans h2, hlem2.1.trans h3, hgt3, hcex.2.2, htight,
    hthm1.1, hcor2.1, hcor1.1⟩

end Papers.arxiv_0806_4790
