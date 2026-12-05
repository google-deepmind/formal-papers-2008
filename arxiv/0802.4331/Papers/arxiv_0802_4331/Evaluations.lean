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

public import Papers.arxiv_0802_4331.HoffmanSetup

import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0802_4331.BinomialIdentity

/-!
# Muneta's Shuffle Identities and Evaluations of Multiple Zeta Values

This module formalizes Section 3 (Proposition 2 and Theorem 1) and the Section 1 evaluations of
Shuichi Muneta, *A note on evaluations of multiple zeta values*
(`main.tex`, `arXiv:0802.4331v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_0802_4331.prop_two_eq_one`, `Papers.arxiv_0802_4331.prop_two_eq_two`,
  `Papers.arxiv_0802_4331.prop_two`: simultaneous shuffle identities expressing
  $z_2^n \mathbin{\mathrm{sh}} z_2^N$ and $z_1 z_2^n \mathbin{\mathrm{sh}} z_1 z_2^N$ in terms
  of the $z$-shuffle product $\widetilde{\mathrm{sh}}$ for $0 \le n \le N$.
- `Papers.arxiv_0802_4331.evalZ_zGen_two_pow`: evaluation $Z(z_2^m) = \frac{\pi^{2m}}{(2m+1)!}$.
- `Papers.arxiv_0802_4331.theorem_one_evalZ`, `Papers.arxiv_0802_4331.theorem_one`:
  Bowman--Bradley evaluation theorem in both algebraic $Z$-evaluation form and
  `MultipleZeta.multipleZeta` composition-sum form.
- `Papers.arxiv_0802_4331.zeta_replicate_two`,
  `Papers.arxiv_0802_4331.zeta_replicate_three_one`:
  Section 1 specializations $\zeta(\{2\}_m) = \frac{\pi^{2m}}{(2m+1)!}$ and
  $\zeta(\{3, 1\}_n) = \frac{2\pi^{4n}}{(4n+2)!}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0802.4331v1`):
- Section 1 (`Introduction`, lines 46--67): evaluations $\zeta(\{2\}_m)$ and $\zeta(\{3, 1\}_n)$,
  and Theorem 1 (`theorem_one`).
- Section 2 (`Algebraic setup`, lines 114--117): algebraic restatement
  $Z(z_2^m \mathbin{\widetilde{\mathrm{sh}}} (z_3 z_1)^n)$ (`theorem_one_evalZ`).
- Section 3 ("Proof of Theorem 1", lines 123--240): Proposition 2 (Eqs. (1) and (2):
  `prop_two_eq_one`, `prop_two_eq_two`, `prop_two`) and the inductive proof of Theorem 1
  (`theorem_one_evalZ`, `theorem_one`).
-/

public section

namespace Papers.arxiv_0802_4331

open MultipleZeta

/-! ### Algebraic and Binomial Helpers for Proposition 2 -/

section PropTwoHelpers

private lemma zGen_two_pow_succ (n : ℕ) :
    zGen 2 ^ (n + 1) = hoffmanX * (hoffmanY * zGen 2 ^ n) := by
  rw [pow_succ', zGen_two, mul_assoc]

private lemma hoffmanX_mul_zGen_one_mul (f : HoffmanAlgebra) :
    hoffmanX * (zGen 1 * f) = zGen 2 * f := by
  rw [zGen_one, zGen_two, mul_assoc]

private lemma hoffmanX_sq_mul_zGen_one_mul (f : HoffmanAlgebra) :
    hoffmanX ^ 2 * (zGen 1 * f) = zGen 3 * f := by
  rw [zGen_one, zGen_three, mul_assoc]

private lemma zGen_two_pow_mem (k : ℕ) : zGen 2 ^ k ∈ hoffmanDescOne :=
  hoffmanDescOne.pow_mem (zGen_mem_hoffmanDescOne 2) k

private lemma zGen_three_one_pow_mem (k : ℕ) : (zGen 3 * zGen 1) ^ k ∈ hoffmanDescOne :=
  hoffmanDescOne.pow_mem
    (hoffmanDescOne.mul_mem (zGen_mem_hoffmanDescOne 3) (zGen_mem_hoffmanDescOne 1)) k

private lemma zGen_one_mul_three_one_pow_mem (k : ℕ) :
    zGen 1 * (zGen 3 * zGen 1) ^ k ∈ hoffmanDescOne :=
  hoffmanDescOne.mul_mem (zGen_mem_hoffmanDescOne 1) (zGen_three_one_pow_mem k)

private lemma choose_add_one_add_one (a b : ℕ) :
    (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) :=
  Nat.choose_succ_succ a b

private lemma two_mul_choose_two_mul_add_one (m : ℕ) :
    2 * (2 * m + 1).choose m = (2 * m + 2).choose (m + 1) := by
  have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, choose_add_one_add_one, h2]
  omega

private lemma hoffmanShuffle_zGen_two_pow_succ_zGen_one_mul (n M : ℕ) :
    hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 1 * zGen 2 ^ M) =
      hoffmanX * hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ M) +
        zGen 1 * hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ M) := by
  have h1 : zGen 2 ^ (n + 1) = hoffmanX * (hoffmanY * zGen 2 ^ n) := zGen_two_pow_succ n
  have h2 : zGen 1 * zGen 2 ^ M = hoffmanY * zGen 2 ^ M := by rw [zGen_one]
  conv_lhs => rw [h1, h2]
  rw [hoffmanShuffle_hoffmanX_mul_hoffmanY_mul, ← h1, ← h2, ← zGen_one]

private lemma hoffmanShuffle_zGen_one_mul_zGen_two_pow_succ (n M : ℕ) :
    hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 2 ^ (M + 1)) =
      zGen 1 * hoffmanShuffle (zGen 2 ^ n) (zGen 2 ^ (M + 1)) +
        hoffmanX * hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ M) := by
  have h1 : zGen 1 * zGen 2 ^ n = hoffmanY * zGen 2 ^ n := by rw [zGen_one]
  have h2 : zGen 2 ^ (M + 1) = hoffmanX * (hoffmanY * zGen 2 ^ M) := zGen_two_pow_succ M
  conv_lhs => rw [h1, h2]
  rw [hoffmanShuffle_hoffmanY_mul_hoffmanX_mul, ← h2, ← h1, ← zGen_one]

private lemma zShuffle_zGen_two_pow_zGen_one_succ (N : ℕ) :
    zShuffle (zGen 2 ^ (N + 1)) (zGen 1) =
      zGen 2 * zShuffle (zGen 2 ^ N) (zGen 1) + zGen 1 * zGen 2 ^ (N + 1) := by
  conv_lhs => rw [pow_succ', ← mul_one (zGen 1)]
  rw [zShuffle_zGen_mul (k₁ := 2) (k₂ := 1) (by omega) (by omega)
    (zGen_two_pow_mem N) hoffmanDescOne.one_mem, mul_one, ← pow_succ',
    zShuffle_one_right (zGen_two_pow_mem (N + 1))]

private lemma zShuffle_combine_eq_one (a k : ℕ) (hk : 1 ≤ k) :
    zGen 2 * zShuffle (zGen 2 ^ a) ((zGen 3 * zGen 1) ^ k) +
        zGen 3 * zShuffle (zGen 2 ^ (a + 1)) (zGen 1 * (zGen 3 * zGen 1) ^ (k - 1)) =
      zShuffle (zGen 2 ^ (a + 1)) ((zGen 3 * zGen 1) ^ k) := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  subst hk'
  have hstep := zShuffle_zGen_mul (k₁ := 2) (k₂ := 3) (by omega) (by omega)
    (zGen_two_pow_mem a) (zGen_one_mul_three_one_pow_mem k')
  have hpow2 : zGen 2 * zGen 2 ^ a = zGen 2 ^ (a + 1) := (pow_succ' (zGen 2) a).symm
  have hpow31 : zGen 3 * (zGen 1 * (zGen 3 * zGen 1) ^ k') = (zGen 3 * zGen 1) ^ (k' + 1) := by
    rw [← mul_assoc, ← pow_succ']
  rw [hpow2, hpow31] at hstep
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  exact hstep.symm

private lemma zShuffle_combine_eq_two (a k : ℕ) :
    zGen 2 * zShuffle (zGen 2 ^ a) (zGen 1 * (zGen 3 * zGen 1) ^ k) +
        zGen 1 * zShuffle (zGen 2 ^ (a + 1)) ((zGen 3 * zGen 1) ^ k) =
      zShuffle (zGen 2 ^ (a + 1)) (zGen 1 * (zGen 3 * zGen 1) ^ k) := by
  have hstep := zShuffle_zGen_mul (k₁ := 2) (k₂ := 1) (by omega) (by omega)
    (zGen_two_pow_mem a) (zGen_three_one_pow_mem k)
  have hpow2 : zGen 2 * zGen 2 ^ a = zGen 2 ^ (a + 1) := (pow_succ' (zGen 2) a).symm
  rw [hpow2] at hstep
  exact hstep.symm

end PropTwoHelpers

/-! ### Simultaneous Inductive Steps for Proposition 2 -/

section PropTwoSteps

private lemma prop_two_eq_one_zero (N : ℕ) :
    MultipleZeta.hoffmanShuffle (zGen 2 ^ 0) (zGen 2 ^ N) =
      ∑ k ∈ Finset.range 1,
        ((4 : ℚ) ^ k * ((N + 0 - 2 * k).choose (0 - k) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 0 - 2 * k)) ((zGen 3 * zGen 1) ^ k) := by
  rw [pow_zero, hoffmanShuffle_one_left, Finset.sum_range_one, pow_zero, pow_zero,
    Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
    zShuffle_one_right (zGen_two_pow_mem N)]

private lemma prop_two_eq_two_zero (N : ℕ) :
    MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ 0) (zGen 1 * zGen 2 ^ N) =
      (2 : ℚ) • ∑ k ∈ Finset.range 1,
        ((4 : ℚ) ^ k * ((N + 0 - 2 * k).choose (0 - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (N + 0 - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) := by
  suffices h : ∀ M : ℕ, hoffmanShuffle (zGen 1) (zGen 1 * zGen 2 ^ M) =
      (2 : ℚ) • (zGen 1 * zShuffle (zGen 2 ^ M) (zGen 1)) by
    simpa using h N
  intro M
  induction M with
  | zero =>
    rw [pow_zero, mul_one, show hoffmanShuffle (zGen 1) (zGen 1) =
        hoffmanShuffle (hoffmanY * 1) (hoffmanY * 1) by rw [zGen_one, mul_one]]
    rw [hoffmanShuffle_hoffmanY_mul_hoffmanY_mul, mul_one, hoffmanShuffle_one_left,
      hoffmanShuffle_one_right, ← zGen_one, zShuffle_one_left (zGen_mem_hoffmanDescOne 1),
      ← two_smul ℚ]
  | succ M ih =>
    have hstep1 : hoffmanShuffle (zGen 1) (zGen 1 * zGen 2 ^ (M + 1)) =
        zGen 1 * (zGen 1 * zGen 2 ^ (M + 1)) +
          zGen 1 * hoffmanShuffle (zGen 1) (zGen 2 ^ (M + 1)) := by
      rw [show hoffmanShuffle (zGen 1) (zGen 1 * zGen 2 ^ (M + 1)) =
          hoffmanShuffle (hoffmanY * 1) (hoffmanY * zGen 2 ^ (M + 1)) by rw [zGen_one, mul_one]]
      rw [hoffmanShuffle_hoffmanY_mul_hoffmanY_mul, mul_one, hoffmanShuffle_one_left, ← zGen_one]
    have hstep2 : hoffmanShuffle (zGen 1) (zGen 2 ^ (M + 1)) =
        zGen 1 * zGen 2 ^ (M + 1) + hoffmanX * hoffmanShuffle (zGen 1) (zGen 1 * zGen 2 ^ M) := by
      rw [show hoffmanShuffle (zGen 1) (zGen 2 ^ (M + 1)) =
          hoffmanShuffle (hoffmanY * 1) (hoffmanX * (hoffmanY * zGen 2 ^ M)) by
        rw [zGen_one, mul_one, zGen_two_pow_succ]]
      rw [hoffmanShuffle_hoffmanY_mul_hoffmanX_mul, mul_one, hoffmanShuffle_one_left,
        ← zGen_two_pow_succ, ← zGen_one]
    rw [hstep1, hstep2, ih, mul_smul_comm, hoffmanX_mul_zGen_one_mul,
      zShuffle_zGen_two_pow_zGen_one_succ]
    simp only [mul_add, two_smul]
    abel

private lemma prop_two_eq_one_diag_succ (n : ℕ)
    (ih1 : MultipleZeta.hoffmanShuffle (zGen 2 ^ n) (zGen 2 ^ (n + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((n + 1 + n - 2 * k).choose (n - k) : ℚ)) •
          zShuffle (zGen 2 ^ (n + 1 + n - 2 * k)) ((zGen 3 * zGen 1) ^ k))
    (ih2 : MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ n) =
      (2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((n + n - 2 * k).choose (n - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (n + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k))) :
    MultipleZeta.hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ (n + 1)) =
      ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((n + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k) := by
  have hsh : hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ (n + 1)) =
      (2 : ℚ) • (zGen 2 * hoffmanShuffle (zGen 2 ^ n) (zGen 2 ^ (n + 1))) +
        (2 : ℚ) • (hoffmanX ^ 2 * hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ n)) := by
    conv_lhs => rw [zGen_two_pow_succ]
    rw [hoffmanShuffle_hoffmanX_mul_hoffmanX_mul,
      hoffmanShuffle_comm (hoffmanX * (hoffmanY * zGen 2 ^ n)) (hoffmanY * zGen 2 ^ n),
      ← two_smul ℚ (hoffmanX * hoffmanShuffle (hoffmanY * zGen 2 ^ n)
        (hoffmanX * (hoffmanY * zGen 2 ^ n)))]
    have hy : hoffmanY * zGen 2 ^ n = zGen 1 * zGen 2 ^ n := by rw [zGen_one]
    rw [hoffmanShuffle_hoffmanY_mul_hoffmanX_mul, ← zGen_two_pow_succ, mul_add, ← mul_assoc,
      ← zGen_two, ← mul_assoc, ← sq, hy, smul_add]
  rw [hsh, ih1, ih2]
  have hT1 : (2 : ℚ) • (zGen 2 * ∑ k ∈ Finset.range (n + 1),
      ((4 : ℚ) ^ k * ((n + 1 + n - 2 * k).choose (n - k) : ℚ)) •
        zShuffle (zGen 2 ^ (n + 1 + n - 2 * k)) ((zGen 3 * zGen 1) ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((2 * n + 2 - 2 * k).choose (n + 1 - k) : ℚ)) •
          (zGen 2 * zShuffle (zGen 2 ^ (2 * n + 1 - 2 * k)) ((zGen 3 * zGen 1) ^ k)) := by
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [mul_smul_comm, smul_smul]
    have hbin : (2 : ℚ) * ((n + 1 + n - 2 * k).choose (n - k) : ℚ) =
        ((2 * n + 2 - 2 * k).choose (n + 1 - k) : ℚ) := by
      have hnat := two_mul_choose_two_mul_add_one (n - k)
      have h1 : 2 * (n - k) + 1 = n + 1 + n - 2 * k := by omega
      have h2 : 2 * (n - k) + 2 = 2 * n + 2 - 2 * k := by omega
      have h3 : n - k + 1 = n + 1 - k := by omega
      rw [h1, h2, h3] at hnat
      exact_mod_cast hnat
    have hexp : n + 1 + n - 2 * k = 2 * n + 1 - 2 * k := by omega
    rw [mul_comm (2 : ℚ), mul_assoc, mul_comm _ (2 : ℚ), hbin, hexp]
  have hT2 : (2 : ℚ) • (hoffmanX ^ 2 * ((2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
      ((4 : ℚ) ^ k * ((n + n - 2 * k).choose (n - k) : ℚ)) •
        (zGen 1 * zShuffle (zGen 2 ^ (n + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)))) =
      ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ (k + 1) * ((2 * n - 2 * k).choose (n - k) : ℚ)) •
          (zGen 3 * zShuffle (zGen 2 ^ (2 * n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) := by
    rw [mul_smul_comm, smul_smul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, smul_smul, hoffmanX_sq_mul_zGen_one_mul]
    have hexp : n + n - 2 * k = 2 * n - 2 * k := by omega
    rw [hexp]
    have hpow : (2 : ℚ) * 2 * ((4 : ℚ) ^ k * ((2 * n - 2 * k).choose (n - k) : ℚ)) =
        (4 : ℚ) ^ (k + 1) * ((2 * n - 2 * k).choose (n - k) : ℚ) := by
      rw [pow_succ']; ring
    rw [hpow]
  have hzero :
      ((4 : ℚ) ^ 0 * ((2 * n + 2 - 2 * 0).choose (n + 1 - 0) : ℚ)) •
          (zGen 2 * zShuffle (zGen 2 ^ (2 * n + 1 - 2 * 0)) ((zGen 3 * zGen 1) ^ 0)) =
        ((4 : ℚ) ^ 0 * ((n + 1 + (n + 1) - 2 * 0).choose (n + 1 - 0) : ℚ)) •
          zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * 0)) ((zGen 3 * zGen 1) ^ 0) := by
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul,
      zShuffle_one_right (zGen_two_pow_mem _), ← pow_succ']
    have hsub1 : 2 * n + 2 = n + 1 + (n + 1) := by omega
    rw [hsub1]
  have hlast :
      ((4 : ℚ) ^ (n + 1) * ((2 * n - 2 * n).choose (n - n) : ℚ)) •
          (zGen 3 * zShuffle (zGen 2 ^ (2 * n - 2 * n)) (zGen 1 * (zGen 3 * zGen 1) ^ n)) =
        ((4 : ℚ) ^ (n + 1) * ((n + 1 + (n + 1) - 2 * (n + 1)).choose (n + 1 - (n + 1)) : ℚ)) •
          zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * (n + 1))) ((zGen 3 * zGen 1) ^ (n + 1)) := by
    have h0 : 2 * n - 2 * n = 0 := by omega
    have h0' : n + 1 + (n + 1) - 2 * (n + 1) = 0 := by omega
    rw [h0, h0', Nat.sub_self, Nat.sub_self, Nat.choose_zero_right, pow_zero,
      zShuffle_one_left (zGen_one_mul_three_one_pow_mem n),
      zShuffle_one_left (zGen_three_one_pow_mem (n + 1)), ← mul_assoc, ← pow_succ']
  have hmid :
      (∑ k ∈ Finset.range n,
          ((4 : ℚ) ^ (k + 1) * ((2 * n + 2 - 2 * (k + 1)).choose (n + 1 - (k + 1)) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (2 * n + 1 - 2 * (k + 1)))
              ((zGen 3 * zGen 1) ^ (k + 1)))) +
        ∑ k ∈ Finset.range n,
          ((4 : ℚ) ^ (k + 1) * ((2 * n - 2 * k).choose (n - k) : ℚ)) •
            (zGen 3 * zShuffle (zGen 2 ^ (2 * n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) =
      ∑ k ∈ Finset.range n,
        ((4 : ℚ) ^ (k + 1) *
            ((n + 1 + (n + 1) - 2 * (k + 1)).choose (n + 1 - (k + 1)) : ℚ)) •
          zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * (k + 1))) ((zGen 3 * zGen 1) ^ (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have ha : 2 * n - 2 * k - 1 + 1 = 2 * n - 2 * k := by omega
    have hb : 2 * n + 1 - 2 * (k + 1) = 2 * n - 2 * k - 1 := by omega
    have hc : 2 * n + 2 - 2 * (k + 1) = 2 * n - 2 * k := by omega
    have hd : n + 1 - (k + 1) = n - k := by omega
    have he : n + 1 + (n + 1) - 2 * (k + 1) = 2 * n - 2 * k := by omega
    rw [hc, hd, he, hb, ← smul_add]
    congr 1
    have hcomb := zShuffle_combine_eq_one (2 * n - 2 * k - 1) (k + 1) (by omega)
    simpa only [ha, Nat.add_sub_cancel] using hcomb
  have hrearr (a b c d : HoffmanAlgebra) : (a + b) + (c + d) = (a + c) + (b + d) := by abel
  have hrhs_split :
      (∑ k ∈ Finset.range n,
          ((4 : ℚ) ^ (k + 1) *
              ((n + 1 + (n + 1) - 2 * (k + 1)).choose (n + 1 - (k + 1)) : ℚ)) •
            zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * (k + 1))) ((zGen 3 * zGen 1) ^ (k + 1))) +
        (((4 : ℚ) ^ 0 * ((n + 1 + (n + 1) - 2 * 0).choose (n + 1 - 0) : ℚ)) •
            zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * 0)) ((zGen 3 * zGen 1) ^ 0) +
          ((4 : ℚ) ^ (n + 1) *
              ((n + 1 + (n + 1) - 2 * (n + 1)).choose (n + 1 - (n + 1)) : ℚ)) •
            zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * (n + 1))) ((zGen 3 * zGen 1) ^ (n + 1))) =
      ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((n + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k) := by
    rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ' (n := n)]
    exact (add_assoc _ _ _).symm
  rw [hT1, hT2, Finset.sum_range_succ', Finset.sum_range_succ (n := n), hrearr, hmid, hzero,
    hlast, hrhs_split]

private lemma prop_two_eq_one_succ_step (n N : ℕ) (hnN : n + 1 ≤ N)
    (ih1_n : MultipleZeta.hoffmanShuffle (zGen 2 ^ n) (zGen 2 ^ (N + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((N + 1 + n - 2 * k).choose (n - k) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + n - 2 * k)) ((zGen 3 * zGen 1) ^ k))
    (ih2_n : MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ N) =
      (2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((N + n - 2 * k).choose (n - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (N + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)))
    (ih1_N : MultipleZeta.hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ N) =
      ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((N + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          zShuffle (zGen 2 ^ (N + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k)) :
    MultipleZeta.hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ (N + 1)) =
      ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((N + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k) := by
  have hsh : hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ (N + 1)) =
      zGen 2 * hoffmanShuffle (zGen 2 ^ n) (zGen 2 ^ (N + 1)) +
        (2 : ℚ) • (hoffmanX ^ 2 * hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ N)) +
        zGen 2 * hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ N) := by
    have hn1 : zGen 2 ^ (n + 1) = hoffmanX * (hoffmanY * zGen 2 ^ n) := zGen_two_pow_succ n
    have hN1 : zGen 2 ^ (N + 1) = hoffmanX * (hoffmanY * zGen 2 ^ N) := zGen_two_pow_succ N
    conv_lhs => rw [hn1, hN1]
    rw [hoffmanShuffle_hoffmanX_mul_hoffmanX_mul, ← hN1, ← hn1]
    have hA : hoffmanShuffle (hoffmanY * zGen 2 ^ n) (zGen 2 ^ (N + 1)) =
        hoffmanY * hoffmanShuffle (zGen 2 ^ n) (zGen 2 ^ (N + 1)) +
          hoffmanX * hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ N) := by
      conv_lhs => rw [hN1]
      rw [hoffmanShuffle_hoffmanY_mul_hoffmanX_mul, ← hN1, ← zGen_one]
    have hB : hoffmanShuffle (zGen 2 ^ (n + 1)) (hoffmanY * zGen 2 ^ N) =
        hoffmanX * hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ N) +
          hoffmanY * hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ N) := by
      conv_lhs => rw [hn1]
      rw [hoffmanShuffle_hoffmanX_mul_hoffmanY_mul, ← hn1, ← zGen_one]
    rw [hA, hB, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← zGen_two, ← sq,
      two_smul ℚ (hoffmanX ^ 2 * hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ N))]
    abel
  rw [hsh, ih1_n, ih2_n, ih1_N]
  have hT1 : zGen 2 * ∑ k ∈ Finset.range (n + 1),
      ((4 : ℚ) ^ k * ((N + 1 + n - 2 * k).choose (n - k) : ℚ)) •
        zShuffle (zGen 2 ^ (N + 1 + n - 2 * k)) ((zGen 3 * zGen 1) ^ k) =
      ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((N + n + 1 - 2 * k).choose (n - k) : ℚ)) •
          (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * k)) ((zGen 3 * zGen 1) ^ k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm]
    have h1 : N + 1 + n - 2 * k = N + n + 1 - 2 * k := by omega
    rw [h1]
  have hT2 : (2 : ℚ) • (hoffmanX ^ 2 * ((2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
      ((4 : ℚ) ^ k * ((N + n - 2 * k).choose (n - k) : ℚ)) •
        (zGen 1 * zShuffle (zGen 2 ^ (N + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)))) =
      ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ (k + 1) * ((N + n - 2 * k).choose (n - k) : ℚ)) •
          (zGen 3 * zShuffle (zGen 2 ^ (N + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) := by
    rw [mul_smul_comm, smul_smul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, smul_smul, hoffmanX_sq_mul_zGen_one_mul]
    have hpow : (2 : ℚ) * 2 * ((4 : ℚ) ^ k * ((N + n - 2 * k).choose (n - k) : ℚ)) =
        (4 : ℚ) ^ (k + 1) * ((N + n - 2 * k).choose (n - k) : ℚ) := by
      rw [pow_succ']; ring
    rw [hpow]
  have hT3 : zGen 2 * ∑ k ∈ Finset.range (n + 2),
      ((4 : ℚ) ^ k * ((N + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
        zShuffle (zGen 2 ^ (N + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k) =
      ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((N + n + 1 - 2 * k).choose (n + 1 - k) : ℚ)) •
          (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * k)) ((zGen 3 * zGen 1) ^ k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm]
    have h1 : N + (n + 1) - 2 * k = N + n + 1 - 2 * k := by omega
    rw [h1]
  have hzero :
      ((4 : ℚ) ^ 0 * ((N + n + 1 - 2 * 0).choose (n - 0) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * 0)) ((zGen 3 * zGen 1) ^ 0)) +
          ((4 : ℚ) ^ 0 * ((N + n + 1 - 2 * 0).choose (n + 1 - 0) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * 0)) ((zGen 3 * zGen 1) ^ 0)) =
        ((4 : ℚ) ^ 0 * ((N + 1 + (n + 1) - 2 * 0).choose (n + 1 - 0) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * 0)) ((zGen 3 * zGen 1) ^ 0) := by
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul,
      zShuffle_one_right (zGen_two_pow_mem _), ← pow_succ', ← add_smul]
    have hpas : ((N + n + 1).choose n : ℚ) + ((N + n + 1).choose (n + 1) : ℚ) =
        ((N + 1 + (n + 1)).choose (n + 1) : ℚ) := by
      have hp := choose_add_one_add_one (N + n + 1) n
      have h1 : N + n + 1 + 1 = N + 1 + (n + 1) := by omega
      rw [h1] at hp
      exact_mod_cast hp.symm
    have hexp : N + n + 1 + 1 = N + 1 + (n + 1) := by omega
    rw [hpas, hexp]
  have hlast :
      ((4 : ℚ) ^ (n + 1) * ((N + n - 2 * n).choose (n - n) : ℚ)) •
            (zGen 3 * zShuffle (zGen 2 ^ (N + n - 2 * n)) (zGen 1 * (zGen 3 * zGen 1) ^ n)) +
          ((4 : ℚ) ^ (n + 1) * ((N + n + 1 - 2 * (n + 1)).choose (n + 1 - (n + 1)) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * (n + 1)))
              ((zGen 3 * zGen 1) ^ (n + 1))) =
        ((4 : ℚ) ^ (n + 1) * ((N + 1 + (n + 1) - 2 * (n + 1)).choose (n + 1 - (n + 1)) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * (n + 1))) ((zGen 3 * zGen 1) ^ (n + 1)) := by
    have ha : N + n + 1 - 2 * (n + 1) = N - n - 1 := by omega
    have hb : N + n - 2 * n = N - n - 1 + 1 := by omega
    have hc : N + 1 + (n + 1) - 2 * (n + 1) = N - n - 1 + 1 := by omega
    simp only [ha, hb, hc, Nat.sub_self, Nat.choose_zero_right]
    rw [← smul_add, add_comm (zGen 3 * _)]
    congr 1
    simpa only [Nat.add_sub_cancel] using zShuffle_combine_eq_one (N - n - 1) (n + 1) (by omega)
  have hmid :
      (∑ k ∈ Finset.range n,
          ((4 : ℚ) ^ (k + 1) * ((N + n + 1 - 2 * (k + 1)).choose (n - (k + 1)) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * (k + 1)))
              ((zGen 3 * zGen 1) ^ (k + 1)))) +
        (∑ k ∈ Finset.range n,
          ((4 : ℚ) ^ (k + 1) * ((N + n - 2 * k).choose (n - k) : ℚ)) •
            (zGen 3 * zShuffle (zGen 2 ^ (N + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k))) +
        ∑ k ∈ Finset.range n,
          ((4 : ℚ) ^ (k + 1) * ((N + n + 1 - 2 * (k + 1)).choose (n + 1 - (k + 1)) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * (k + 1)))
              ((zGen 3 * zGen 1) ^ (k + 1))) =
      ∑ k ∈ Finset.range n,
        ((4 : ℚ) ^ (k + 1) *
            ((N + 1 + (n + 1) - 2 * (k + 1)).choose (n + 1 - (k + 1)) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * (k + 1))) ((zGen 3 * zGen 1) ^ (k + 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have ha : N + n + 1 - 2 * (k + 1) = N + n - 2 * k - 1 := by omega
    have hb : N + n - 2 * k - 1 + 1 = N + n - 2 * k := by omega
    have hc : N + 1 + (n + 1) - 2 * (k + 1) = N + n - 2 * k := by omega
    have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
    have hsub2 : n - k = n + 1 - (k + 1) := by omega
    have hpas : ((N + n + 1 - 2 * (k + 1)).choose (n - (k + 1)) : ℚ) +
        ((N + n + 1 - 2 * (k + 1)).choose (n + 1 - (k + 1)) : ℚ) =
        ((N + n - 2 * k).choose (n - k) : ℚ) := by
      have hinc : N + n + 1 - 2 * (k + 1) + 1 = N + n - 2 * k := by omega
      have hnat : (N + n + 1 - 2 * (k + 1)).choose (n - (k + 1)) +
          (N + n + 1 - 2 * (k + 1)).choose (n + 1 - (k + 1)) =
          (N + n - 2 * k).choose (n - k) := by
        rw [hsub2, hsub1, ← hinc, choose_add_one_add_one]
      exact_mod_cast hnat
    have hsum13 :
        ((4 : ℚ) ^ (k + 1) * ((N + n + 1 - 2 * (k + 1)).choose (n - (k + 1)) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * (k + 1)))
              ((zGen 3 * zGen 1) ^ (k + 1))) +
          ((4 : ℚ) ^ (k + 1) * ((N + n + 1 - 2 * (k + 1)).choose (n + 1 - (k + 1)) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * (k + 1)))
              ((zGen 3 * zGen 1) ^ (k + 1))) =
        ((4 : ℚ) ^ (k + 1) * ((N + n - 2 * k).choose (n - k) : ℚ)) •
          (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * (k + 1)))
            ((zGen 3 * zGen 1) ^ (k + 1))) := by
      rw [← add_smul, ← mul_add, hpas]
    have hre3 : ∀ a b c : HoffmanAlgebra, a + b + c = (a + c) + b := fun a b c ↦ by abel
    rw [hre3, hsum13, ← smul_add, ha, hsub2, hc]
    congr 1
    simpa only [hb, Nat.add_sub_cancel] using
      zShuffle_combine_eq_one (N + n - 2 * k - 1) (k + 1) (by omega)
  have hrearr7 (s1 a0 s2 an s3 bn c0 : HoffmanAlgebra) :
      (s1 + a0) + (s2 + an) + ((s3 + bn) + c0) = (s1 + s2 + s3) + (a0 + c0) + (an + bn) := by
    abel
  have hrhs_split :
      (∑ k ∈ Finset.range n,
          ((4 : ℚ) ^ (k + 1) *
              ((N + 1 + (n + 1) - 2 * (k + 1)).choose (n + 1 - (k + 1)) : ℚ)) •
            zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * (k + 1))) ((zGen 3 * zGen 1) ^ (k + 1))) +
        ((4 : ℚ) ^ 0 * ((N + 1 + (n + 1) - 2 * 0).choose (n + 1 - 0) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * 0)) ((zGen 3 * zGen 1) ^ 0) +
        ((4 : ℚ) ^ (n + 1) *
            ((N + 1 + (n + 1) - 2 * (n + 1)).choose (n + 1 - (n + 1)) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * (n + 1))) ((zGen 3 * zGen 1) ^ (n + 1)) =
      ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((N + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k) := by
    rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ' (n := n)]
  rw [hT1, hT2, hT3, Finset.sum_range_succ' (n := n), Finset.sum_range_succ' (n := n + 1),
    Finset.sum_range_succ (n := n), Finset.sum_range_succ (n := n), hrearr7, hmid, hzero, hlast,
    hrhs_split]

private lemma prop_two_eq_two_diag_succ (n : ℕ)
    (ih2 : MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ (n + 1)) =
      (2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((n + 1 + n - 2 * k).choose (n - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (n + 1 + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)))
    (eq1 : MultipleZeta.hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ (n + 1)) =
      ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((n + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k)) :
    MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ (n + 1)) (zGen 1 * zGen 2 ^ (n + 1)) =
      (2 : ℚ) • ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((n + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * k))
            (zGen 1 * (zGen 3 * zGen 1) ^ k)) := by
  have hsh : hoffmanShuffle (zGen 1 * zGen 2 ^ (n + 1)) (zGen 1 * zGen 2 ^ (n + 1)) =
      (2 : ℚ) • (zGen 1 *
        (hoffmanX * hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ (n + 1)) +
          zGen 1 * hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ (n + 1)))) := by
    have hz1 : zGen 1 * zGen 2 ^ (n + 1) = hoffmanY * zGen 2 ^ (n + 1) := by rw [zGen_one]
    conv_lhs => rw [hz1]
    rw [hoffmanShuffle_hoffmanY_mul_hoffmanY_mul, ← hz1, ← zGen_one,
      hoffmanShuffle_comm (zGen 1 * zGen 2 ^ (n + 1)) (zGen 2 ^ (n + 1)),
      ← two_smul ℚ (zGen 1 * hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 1 * zGen 2 ^ (n + 1))),
      hoffmanShuffle_zGen_two_pow_succ_zGen_one_mul]
  rw [hsh, ih2, eq1]
  congr 1
  have hTA : hoffmanX * ((2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
      ((4 : ℚ) ^ k * ((n + 1 + n - 2 * k).choose (n - k) : ℚ)) •
        (zGen 1 * zShuffle (zGen 2 ^ (n + 1 + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k))) =
      ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((2 * n + 2 - 2 * k).choose (n + 1 - k) : ℚ)) •
          (zGen 2 * zShuffle (zGen 2 ^ (2 * n + 1 - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) := by
    rw [mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [mul_smul_comm, smul_smul, hoffmanX_mul_zGen_one_mul]
    have hbin : (2 : ℚ) * ((n + 1 + n - 2 * k).choose (n - k) : ℚ) =
        ((2 * n + 2 - 2 * k).choose (n + 1 - k) : ℚ) := by
      have hnat := two_mul_choose_two_mul_add_one (n - k)
      have h1 : 2 * (n - k) + 1 = n + 1 + n - 2 * k := by omega
      have h2 : 2 * (n - k) + 2 = 2 * n + 2 - 2 * k := by omega
      have h3 : n - k + 1 = n + 1 - k := by omega
      rw [h1, h2, h3] at hnat
      exact_mod_cast hnat
    have hexp : n + 1 + n - 2 * k = 2 * n + 1 - 2 * k := by omega
    rw [mul_comm (2 : ℚ), mul_assoc, mul_comm _ (2 : ℚ), hbin, hexp]
  have hTB : zGen 1 * ∑ k ∈ Finset.range (n + 2),
      ((4 : ℚ) ^ k * ((n + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
        zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k) =
      ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((2 * n + 2 - 2 * k).choose (n + 1 - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (2 * n + 2 - 2 * k)) ((zGen 3 * zGen 1) ^ k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm]
    have hexp : n + 1 + (n + 1) = 2 * n + 2 := by omega
    rw [hexp]
  have hmid :
      (∑ k ∈ Finset.range (n + 1),
          ((4 : ℚ) ^ k * ((2 * n + 2 - 2 * k).choose (n + 1 - k) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (2 * n + 1 - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k))) +
        ∑ k ∈ Finset.range (n + 1),
          ((4 : ℚ) ^ k * ((2 * n + 2 - 2 * k).choose (n + 1 - k) : ℚ)) •
            (zGen 1 * zShuffle (zGen 2 ^ (2 * n + 2 - 2 * k)) ((zGen 3 * zGen 1) ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((n + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have ha : 2 * n + 1 - 2 * k + 1 = 2 * n + 2 - 2 * k := by omega
    have hb : n + 1 + (n + 1) = 2 * n + 2 := by omega
    rw [← smul_add, hb]
    congr 1
    simpa only [ha] using zShuffle_combine_eq_two (2 * n + 1 - 2 * k) k
  have hlast :
      ((4 : ℚ) ^ (n + 1) * ((2 * n + 2 - 2 * (n + 1)).choose (n + 1 - (n + 1)) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (2 * n + 2 - 2 * (n + 1))) ((zGen 3 * zGen 1) ^ (n + 1))) =
        ((4 : ℚ) ^ (n + 1) * ((n + 1 + (n + 1) - 2 * (n + 1)).choose (n + 1 - (n + 1)) : ℚ)) •
          zShuffle (zGen 2 ^ (n + 1 + (n + 1) - 2 * (n + 1)))
            (zGen 1 * (zGen 3 * zGen 1) ^ (n + 1)) := by
    have h0 : 2 * n + 2 - 2 * (n + 1) = 0 := by omega
    have h0' : n + 1 + (n + 1) - 2 * (n + 1) = 0 := by omega
    rw [h0, h0', Nat.sub_self, Nat.choose_zero_right, pow_zero,
      zShuffle_one_left (zGen_three_one_pow_mem (n + 1)),
      zShuffle_one_left (zGen_one_mul_three_one_pow_mem (n + 1))]
  rw [hTA, hTB, Finset.sum_range_succ (n := n + 1), ← add_assoc, hmid, hlast,
    ← Finset.sum_range_succ (n := n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm]

private lemma prop_two_eq_two_succ_step (n N : ℕ) (hnN : n + 1 ≤ N)
    (ih2_n : MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ (N + 1)) =
      (2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((N + 1 + n - 2 * k).choose (n - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (N + 1 + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)))
    (ih2_N : MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ (n + 1)) (zGen 1 * zGen 2 ^ N) =
      (2 : ℚ) • ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((N + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (N + (n + 1) - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)))
    (eq1_succ : MultipleZeta.hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ (N + 1)) =
      ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((N + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k)) :
    MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ (n + 1)) (zGen 1 * zGen 2 ^ (N + 1)) =
      (2 : ℚ) • ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((N + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * k))
            (zGen 1 * (zGen 3 * zGen 1) ^ k)) := by
  have hsh : hoffmanShuffle (zGen 1 * zGen 2 ^ (n + 1)) (zGen 1 * zGen 2 ^ (N + 1)) =
      zGen 1 * (hoffmanX * hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ (N + 1)) +
        (2 : ℚ) • (zGen 1 * hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ (N + 1))) +
        hoffmanX * hoffmanShuffle (zGen 1 * zGen 2 ^ (n + 1)) (zGen 1 * zGen 2 ^ N)) := by
    have hn1 : zGen 1 * zGen 2 ^ (n + 1) = hoffmanY * zGen 2 ^ (n + 1) := by rw [zGen_one]
    have hN1 : zGen 1 * zGen 2 ^ (N + 1) = hoffmanY * zGen 2 ^ (N + 1) := by rw [zGen_one]
    conv_lhs => rw [hn1, hN1]
    rw [hoffmanShuffle_hoffmanY_mul_hoffmanY_mul, ← hN1, ← hn1, ← zGen_one, ← mul_add]
    congr 1
    rw [hoffmanShuffle_zGen_two_pow_succ_zGen_one_mul n (N + 1),
      hoffmanShuffle_zGen_one_mul_zGen_two_pow_succ (n + 1) N, two_smul]
    abel
  rw [hsh, ih2_n, ih2_N, eq1_succ]
  have hT1 : hoffmanX * ((2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
      ((4 : ℚ) ^ k * ((N + 1 + n - 2 * k).choose (n - k) : ℚ)) •
        (zGen 1 * zShuffle (zGen 2 ^ (N + 1 + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k))) =
      (2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((N + n + 1 - 2 * k).choose (n - k) : ℚ)) •
          (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) := by
    rw [mul_smul_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, hoffmanX_mul_zGen_one_mul]
    have h1 : N + 1 + n - 2 * k = N + n + 1 - 2 * k := by omega
    rw [h1]
  have hT2 : zGen 1 * ∑ k ∈ Finset.range (n + 2),
      ((4 : ℚ) ^ k * ((N + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
        zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k) =
      ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((N + n + 2 - 2 * k).choose (n + 1 - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (N + n + 2 - 2 * k)) ((zGen 3 * zGen 1) ^ k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm]
    have h1 : N + 1 + (n + 1) - 2 * k = N + n + 2 - 2 * k := by omega
    rw [h1]
  have hT3 : hoffmanX * ((2 : ℚ) • ∑ k ∈ Finset.range (n + 2),
      ((4 : ℚ) ^ k * ((N + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
        (zGen 1 * zShuffle (zGen 2 ^ (N + (n + 1) - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k))) =
      (2 : ℚ) • ∑ k ∈ Finset.range (n + 2),
        ((4 : ℚ) ^ k * ((N + n + 1 - 2 * k).choose (n + 1 - k) : ℚ)) •
          (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) := by
    rw [mul_smul_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, hoffmanX_mul_zGen_one_mul]
    have h1 : N + (n + 1) - 2 * k = N + n + 1 - 2 * k := by omega
    rw [h1]
  have hmid :
      (∑ k ∈ Finset.range (n + 1),
          ((4 : ℚ) ^ k * ((N + n + 1 - 2 * k).choose (n - k) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k))) +
        (∑ k ∈ Finset.range (n + 1),
          ((4 : ℚ) ^ k * ((N + n + 2 - 2 * k).choose (n + 1 - k) : ℚ)) •
            (zGen 1 * zShuffle (zGen 2 ^ (N + n + 2 - 2 * k)) ((zGen 3 * zGen 1) ^ k))) +
        ∑ k ∈ Finset.range (n + 1),
          ((4 : ℚ) ^ k * ((N + n + 1 - 2 * k).choose (n + 1 - k) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((N + 1 + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have ha : N + n + 1 - 2 * k + 1 = N + n + 2 - 2 * k := by omega
    have hb : N + 1 + (n + 1) - 2 * k = N + n + 2 - 2 * k := by omega
    have hsub1 : n + 1 - k = (n - k) + 1 := by omega
    have hpas : ((N + n + 1 - 2 * k).choose (n - k) : ℚ) +
        ((N + n + 1 - 2 * k).choose (n + 1 - k) : ℚ) =
        ((N + n + 2 - 2 * k).choose (n + 1 - k) : ℚ) := by
      have hp := choose_add_one_add_one (N + n + 1 - 2 * k) (n - k)
      have hinc : N + n + 1 - 2 * k + 1 = N + n + 2 - 2 * k := by omega
      rw [hinc, ← hsub1] at hp
      exact_mod_cast hp.symm
    have hsum13 :
        ((4 : ℚ) ^ k * ((N + n + 1 - 2 * k).choose (n - k) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) +
          ((4 : ℚ) ^ k * ((N + n + 1 - 2 * k).choose (n + 1 - k) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) =
        ((4 : ℚ) ^ k * ((N + n + 2 - 2 * k).choose (n + 1 - k) : ℚ)) •
          (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) := by
      rw [← add_smul, ← mul_add, hpas]
    have hre3 : ∀ a b c : HoffmanAlgebra, a + b + c = (a + c) + b := fun a b c ↦ by abel
    rw [hre3, hsum13, ← smul_add, hb]
    congr 1
    simpa only [ha] using zShuffle_combine_eq_two (N + n + 1 - 2 * k) k
  have hlast :
      ((4 : ℚ) ^ (n + 1) * ((N + n + 2 - 2 * (n + 1)).choose (n + 1 - (n + 1)) : ℚ)) •
            (zGen 1 * zShuffle (zGen 2 ^ (N + n + 2 - 2 * (n + 1))) ((zGen 3 * zGen 1) ^ (n + 1))) +
          ((4 : ℚ) ^ (n + 1) * ((N + n + 1 - 2 * (n + 1)).choose (n + 1 - (n + 1)) : ℚ)) •
            (zGen 2 * zShuffle (zGen 2 ^ (N + n + 1 - 2 * (n + 1)))
              (zGen 1 * (zGen 3 * zGen 1) ^ (n + 1))) =
        ((4 : ℚ) ^ (n + 1) * ((N + 1 + (n + 1) - 2 * (n + 1)).choose (n + 1 - (n + 1)) : ℚ)) •
          zShuffle (zGen 2 ^ (N + 1 + (n + 1) - 2 * (n + 1)))
            (zGen 1 * (zGen 3 * zGen 1) ^ (n + 1)) := by
    have ha : N + n + 1 - 2 * (n + 1) = N - n - 1 := by omega
    have hb : N + n + 2 - 2 * (n + 1) = N - n - 1 + 1 := by omega
    have hc : N + 1 + (n + 1) - 2 * (n + 1) = N - n - 1 + 1 := by omega
    simp only [ha, hb, hc, Nat.sub_self, Nat.choose_zero_right]
    rw [← smul_add, add_comm (zGen 1 * _)]
    congr 1
    exact zShuffle_combine_eq_two (N - n - 1) (n + 1)
  have hrearr (a b d c e : HoffmanAlgebra) :
      a + (b + d) + (c + e) = (a + b + c) + (d + e) := by abel
  rw [hT1, hT2, hT3, ← smul_add, ← smul_add, mul_smul_comm]
  congr 1
  rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1), hrearr, hmid,
    hlast, ← Finset.sum_range_succ (n := n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm]

private lemma prop_two_aux (n : ℕ) :
    (∀ N : ℕ, n ≤ N →
      MultipleZeta.hoffmanShuffle (zGen 2 ^ n) (zGen 2 ^ N) =
        ∑ k ∈ Finset.range (n + 1),
          ((4 : ℚ) ^ k * ((N + n - 2 * k).choose (n - k) : ℚ)) •
            zShuffle (zGen 2 ^ (N + n - 2 * k)) ((zGen 3 * zGen 1) ^ k)) ∧
    (∀ N : ℕ, n ≤ N →
      MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ N) =
        (2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
          ((4 : ℚ) ^ k * ((N + n - 2 * k).choose (n - k) : ℚ)) •
            (zGen 1 * zShuffle (zGen 2 ^ (N + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k))) := by
  induction n with
  | zero => exact ⟨fun N _ ↦ prop_two_eq_one_zero N, fun N _ ↦ prop_two_eq_two_zero N⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h1 : ∀ N : ℕ, n + 1 ≤ N →
        MultipleZeta.hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ N) =
          ∑ k ∈ Finset.range (n + 2),
            ((4 : ℚ) ^ k * ((N + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
              zShuffle (zGen 2 ^ (N + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k) := by
      intro N hnN
      induction N, hnN using Nat.le_induction with
      | base =>
        exact prop_two_eq_one_diag_succ n (ih1 (n + 1) (by omega)) (ih2 n le_rfl)
      | succ N hnN ihN =>
        exact prop_two_eq_one_succ_step n N hnN (ih1 (N + 1) (by omega)) (ih2 N (by omega)) ihN
    have h2 : ∀ N : ℕ, n + 1 ≤ N →
        MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ (n + 1)) (zGen 1 * zGen 2 ^ N) =
          (2 : ℚ) • ∑ k ∈ Finset.range (n + 2),
            ((4 : ℚ) ^ k * ((N + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
              (zGen 1 * zShuffle (zGen 2 ^ (N + (n + 1) - 2 * k))
                (zGen 1 * (zGen 3 * zGen 1) ^ k)) := by
      intro N hnN
      induction N, hnN using Nat.le_induction with
      | base =>
        exact prop_two_eq_two_diag_succ n (ih2 (n + 1) (by omega)) (h1 (n + 1) le_rfl)
      | succ N hnN ihN =>
        exact prop_two_eq_two_succ_step n N hnN (ih2 (N + 1) (by omega)) ihN (h1 (N + 1) (by omega))
    exact ⟨h1, h2⟩

end PropTwoSteps

/-! ### Proposition 2, Theorem 1, and Section 1 Evaluations -/

section MainResults

/-- First shuffle identity: for $0 \le n \le N$,
$z_2^n \mathbin{\mathrm{sh}} z_2^N = \sum_{k=0}^{n} 4^k \binom{N+n-2k}{n-k}
\{z_2^{N+n-2k} \mathbin{\widetilde{\mathrm{sh}}} (z_3 z_1)^k\}$. -/
theorem prop_two_eq_one {n N : ℕ} (hnN : n ≤ N) :
    MultipleZeta.hoffmanShuffle (zGen 2 ^ n) (zGen 2 ^ N) =
      ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((N + n - 2 * k).choose (n - k) : ℚ)) •
          zShuffle (zGen 2 ^ (N + n - 2 * k)) ((zGen 3 * zGen 1) ^ k) :=
  (prop_two_aux n).1 N hnN

/-- Second shuffle identity: for $0 \le n \le N$,
$z_1 z_2^n \mathbin{\mathrm{sh}} z_1 z_2^N = 2 \sum_{k=0}^{n} 4^k \binom{N+n-2k}{n-k}
z_1 \{z_2^{N+n-2k} \mathbin{\widetilde{\mathrm{sh}}} z_1 (z_3 z_1)^k\}$. -/
theorem prop_two_eq_two {n N : ℕ} (hnN : n ≤ N) :
    MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ N) =
      (2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
        ((4 : ℚ) ^ k * ((N + n - 2 * k).choose (n - k) : ℚ)) •
          (zGen 1 * zShuffle (zGen 2 ^ (N + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) :=
  (prop_two_aux n).2 N hnN

/-- Pair of simultaneous shuffle identities relating the letter shuffle product $\mathrm{sh}$ and
the word shuffle product $\widetilde{\mathrm{sh}}$ for $0 \le n \le N$. -/
theorem prop_two {n N : ℕ} (hnN : n ≤ N) :
    MultipleZeta.hoffmanShuffle (zGen 2 ^ n) (zGen 2 ^ N) =
        ∑ k ∈ Finset.range (n + 1),
          ((4 : ℚ) ^ k * ((N + n - 2 * k).choose (n - k) : ℚ)) •
            zShuffle (zGen 2 ^ (N + n - 2 * k)) ((zGen 3 * zGen 1) ^ k) ∧
      MultipleZeta.hoffmanShuffle (zGen 1 * zGen 2 ^ n) (zGen 1 * zGen 2 ^ N) =
        (2 : ℚ) • ∑ k ∈ Finset.range (n + 1),
          ((4 : ℚ) ^ k * ((N + n - 2 * k).choose (n - k) : ℚ)) •
            (zGen 1 * zShuffle (zGen 2 ^ (N + n - 2 * k)) (zGen 1 * (zGen 3 * zGen 1) ^ k)) :=
  ⟨prop_two_eq_one hnN, prop_two_eq_two hnN⟩

/-- Evaluation of $z_2^m$ under the descending evaluation map:
$Z(z_2^m) = \frac{\pi^{2m}}{(2m+1)!}$. -/
theorem evalZ_zGen_two_pow (m : ℕ) :
    evalZ (zGen 2 ^ m) = Real.pi ^ (2 * m) / (2 * m + 1).factorial := by
  rw [← zWord_replicate, evalZ_zWord fun k hk ↦ by rw [(List.mem_replicate.mp hk).2]; omega,
    MultipleZeta.multipleZeta_replicate_two]

/-- Algebraic Bowman--Bradley evaluation theorem: for all $m, n \in \mathbb{N}$,
$Z(z_2^m \mathbin{\widetilde{\mathrm{sh}}} (z_3 z_1)^n) =
\binom{m+2n}{m} \frac{\pi^{2m+4n}}{(2n+1)\,(2m+4n+1)!}$. -/
theorem theorem_one_evalZ (m n : ℕ) :
    evalZ (zShuffle (zGen 2 ^ m) ((zGen 3 * zGen 1) ^ n)) =
      ((m + 2 * n).choose m : ℝ) *
        (Real.pi ^ (2 * m + 4 * n) /
          ((2 * n + 1 : ℝ) * ((2 * m + 4 * n + 1).factorial : ℝ))) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [pow_zero, zShuffle_one_right (zGen_two_pow_mem m), evalZ_zGen_two_pow,
        Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_zero,
        mul_zero, zero_add]
    | succ n =>
      have hnN : n + 1 ≤ m + (n + 1) := Nat.le_add_left (n + 1) m
      have hprop := congrArg evalZ (prop_two_eq_one hnN)
      have hlhs : evalZ (hoffmanShuffle (zGen 2 ^ (n + 1)) (zGen 2 ^ (m + (n + 1)))) =
          Real.pi ^ (2 * m + 4 * (n + 1)) *
            ((1 / ((2 * (n + 1) + 1).factorial : ℝ)) *
              (1 / ((2 * m + 2 * (n + 1) + 1).factorial : ℝ))) := by
        rw [evalZ_hoffmanShuffle (hoffmanDescZero.pow_mem (zGen_mem_hoffmanDescZero le_rfl) _)
            (hoffmanDescZero.pow_mem (zGen_mem_hoffmanDescZero le_rfl) _),
          evalZ_zGen_two_pow, evalZ_zGen_two_pow]
        have hexp : 2 * (n + 1) + 2 * (m + (n + 1)) = 2 * m + 4 * (n + 1) := by omega
        have hm2 : 2 * (m + (n + 1)) + 1 = 2 * m + 2 * (n + 1) + 1 := by omega
        rw [← hexp, pow_add, hm2]
        ring
      have hrhs :
          evalZ (∑ k ∈ Finset.range (n + 2),
              ((4 : ℚ) ^ k * ((m + (n + 1) + (n + 1) - 2 * k).choose (n + 1 - k) : ℚ)) •
                zShuffle (zGen 2 ^ (m + (n + 1) + (n + 1) - 2 * k)) ((zGen 3 * zGen 1) ^ k)) =
            (4 : ℝ) ^ (n + 1) * evalZ (zShuffle (zGen 2 ^ m) ((zGen 3 * zGen 1) ^ (n + 1))) +
              Real.pi ^ (2 * m + 4 * (n + 1)) *
                ∑ k ∈ Finset.range (n + 1),
                  (4 : ℝ) ^ k * ((m + 2 * (n + 1) - 2 * k).choose (n + 1 - k) : ℝ) *
                    ((m + 2 * (n + 1)).choose (2 * k) : ℝ) *
                    (1 / (((2 * k + 1 : ℝ) * ((2 * m + 4 * (n + 1) + 1).factorial : ℝ)))) := by
        rw [map_sum, Finset.sum_range_succ, add_comm]
        congr 1
        · rw [map_smul, Rat.smul_def]
          have h0 : m + (n + 1) + (n + 1) - 2 * (n + 1) = m := by omega
          rw [h0, Nat.sub_self, Nat.choose_zero_right]
          push_cast
          ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [map_smul, Rat.smul_def]
          have hsub : m + (n + 1) + (n + 1) - 2 * k = m + 2 * (n + 1) - 2 * k := by omega
          rw [hsub, ih k hk (m + 2 * (n + 1) - 2 * k)]
          have hm' : m + 2 * (n + 1) - 2 * k + 2 * k = m + 2 * (n + 1) := by omega
          have hch : (m + 2 * (n + 1) - 2 * k + 2 * k).choose (m + 2 * (n + 1) - 2 * k) =
              (m + 2 * (n + 1)).choose (2 * k) := by
            rw [hm', Nat.choose_symm_of_eq_add hm'.symm]
          have hexp1 : 2 * (m + 2 * (n + 1) - 2 * k) + 4 * k = 2 * m + 4 * (n + 1) := by omega
          rw [hch, hexp1]
          push_cast
          ring
      have hdiff :
          (4 : ℝ) ^ (n + 1) * evalZ (zShuffle (zGen 2 ^ m) ((zGen 3 * zGen 1) ^ (n + 1))) =
            Real.pi ^ (2 * m + 4 * (n + 1)) *
              ((1 / ((2 * (n + 1) + 1).factorial : ℝ)) *
                  (1 / ((2 * m + 2 * (n + 1) + 1).factorial : ℝ)) -
                ∑ k ∈ Finset.range (n + 1),
                  (4 : ℝ) ^ k * ((m + 2 * (n + 1) - 2 * k).choose (n + 1 - k) : ℝ) *
                    ((m + 2 * (n + 1)).choose (2 * k) : ℝ) *
                    (1 / (((2 * k + 1 : ℝ) * ((2 * m + 4 * (n + 1) + 1).factorial : ℝ))))) := by
        linarith [hlhs.symm.trans (hprop.trans hrhs)]
      rw [inv_factorial_mul_inv_factorial_sub_sum_real m (n + 1)] at hdiff
      have hpow4 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hpow4
      rw [hdiff]
      ring

/-- Bowman--Bradley evaluation theorem in `MultipleZeta.multipleZeta` composition-sum form:
for all $m, n \in \mathbb{N}$,
$\sum_{j_0 + \cdots + j_{2n} = m} \zeta(\{2\}_{j_0}, 3, \{2\}_{j_1}, 1, \dots, 3, \{2\}_{j_{2n-1}},
1, \{2\}_{j_{2n}}) = \binom{m+2n}{m} \frac{\pi^{2m+4n}}{(2n+1)\,(2m+4n+1)!}$. -/
theorem theorem_one (m n : ℕ) :
    (∑ j ∈ weakCompositions (2 * n + 1) m,
        MultipleZeta.multipleZeta (bowmanBradleyIndex n j)) =
      ((m + 2 * n).choose m : ℝ) *
        (Real.pi ^ (2 * m + 4 * n) /
          ((2 * n + 1 : ℝ) * ((2 * m + 4 * n + 1).factorial : ℝ))) := by
  rw [← evalZ_zShuffle_zGen_two_pow_zGen_three_one_pow, theorem_one_evalZ]

/-- Classical evaluation of the multiple zeta value on a block of twos:
$\zeta(\{2\}_m) = \frac{\pi^{2m}}{(2m+1)!}$ for all $m \in \mathbb{N}$. -/
theorem zeta_replicate_two (m : ℕ) :
    MultipleZeta.multipleZeta (List.replicate m 2) =
      Real.pi ^ (2 * m) / (2 * m + 1).factorial := by
  have hsingle : weakCompositions 1 m = {fun _ : Fin 1 ↦ m} := by
    ext j
    rw [mem_weakCompositions, Finset.mem_singleton, Fin.sum_univ_one]
    exact ⟨fun hj ↦ funext fun i ↦ by rw [Fin.eq_zero i, hj], fun hj ↦ by rw [hj]⟩
  have h := theorem_one m 0
  simp only [Nat.mul_zero, Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul,
    hsingle, Finset.sum_singleton, bowmanBradleyIndex_zero, Nat.cast_zero, mul_zero,
    zero_add] at h
  exact h

/-- Zagier--Borwein--Bradley--Broadhurst--Lisoněk evaluation on repeated $\{3, 1\}$ blocks:
$\zeta(\{3, 1\}_n) = \frac{2\pi^{4n}}{(4n+2)!}$ for all $n \in \mathbb{N}$. -/
theorem zeta_replicate_three_one (n : ℕ) :
    MultipleZeta.multipleZeta ((List.replicate n [3, 1]).flatten) =
      2 * Real.pi ^ (4 * n) / (4 * n + 2).factorial := by
  have hidx : bowmanBradleyIndex n 0 = (List.replicate n [3, 1]).flatten := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [bowmanBradleyIndex_succ, List.replicate_succ, List.flatten_cons]
      change List.replicate 0 2 ++ [3] ++ List.replicate 0 2 ++ [1] ++ bowmanBradleyIndex n 0 = _
      simp [ih]
  have hsingle : weakCompositions (2 * n + 1) 0 = {0} := by
    ext j
    rw [mem_weakCompositions, Finset.mem_singleton, Finset.sum_eq_zero_iff]
    exact ⟨fun hj ↦ funext fun i ↦ hj i (Finset.mem_univ i), fun hj i _ ↦ by rw [hj]; rfl⟩
  have h := theorem_one 0 n
  rw [hsingle, Finset.sum_singleton, hidx] at h
  simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.mul_zero] at h
  rw [h]
  have hfac : (4 * n + 2).factorial = 2 * (2 * n + 1) * (4 * n + 1).factorial := by
    have hsucc : 4 * n + 2 = (4 * n + 1) + 1 := by omega
    rw [hsucc, Nat.factorial_succ]
    ring
  have hfac_cast : ((4 * n + 2).factorial : ℝ) =
      2 * (2 * (n : ℝ) + 1) * ((4 * n + 1).factorial : ℝ) := by
    exact_mod_cast hfac
  have hden1 : (2 * (n : ℝ) + 1) * ((4 * n + 1).factorial : ℝ) ≠ 0 := by positivity
  have hden2 : ((4 * n + 2).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2, hfac_cast]
  ring

end MainResults

end Papers.arxiv_0802_4331
