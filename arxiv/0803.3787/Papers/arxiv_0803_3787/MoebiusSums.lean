module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Landau, "New Proof of the Equation
   $\sum_{k=1}^\infty \frac{\mu(k)}{k}=0.$", arXiv:0803.3787 (v2),
   https://arxiv.org/abs/0803.3787v2. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums

/-!
# Möbius Reciprocal Sums, Von Mangoldt's Inequality, and Gram's Identity

Formalization under standard Lean axioms of the Introduction, Section 1, and the prime-weighted
Möbius sum from Section 2 of Edmund Landau's 1899 Berlin dissertation (translated by Michael J.
Coons, `arXiv:0803.3787v2`).

## Main declarations

- `Papers.arxiv_0803_3787.moebius_spec`,
  `Papers.arxiv_0803_3787.moebius_eq_neg_one_pow_card_primeFactors`: three-clause
  characterization of the Möbius function $\mu(k)$ (`ArithmeticFunction.moebius`).
- `Papers.arxiv_0803_3787.tendsto_theta_div_atTop`: the Prime Number Theorem in Chebyshev form
  $\lim_{x \to \infty} \vartheta(x) / x = 1$ for `Chebyshev.theta`.
- `Papers.arxiv_0803_3787.moebiusRecipSum` (with `Papers.arxiv_0803_3787.moebiusRecipSum_def`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_of_lt_one`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_zero`, `Papers.arxiv_0803_3787.moebiusRecipSum_one`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_natCast`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_floor`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_eq_sum_intFloor`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_two`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_three`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_six`):
  the partial Möbius reciprocal sum $g(x) = \sum_{k=1}^{\lfloor x \rfloor} \mu(k) / k$.
- `Papers.arxiv_0803_3787.moebiusLogRecipSum` (with
  `Papers.arxiv_0803_3787.moebiusLogRecipSum_def`,
  `Papers.arxiv_0803_3787.moebiusLogRecipSum_of_lt_two`,
  `Papers.arxiv_0803_3787.moebiusLogRecipSum_zero`,
  `Papers.arxiv_0803_3787.moebiusLogRecipSum_one`,
  `Papers.arxiv_0803_3787.moebiusLogRecipSum_natCast`,
  `Papers.arxiv_0803_3787.moebiusLogRecipSum_floor`): the logarithmically weighted Möbius sum
  $f(x) = \sum_{k=1}^{\lfloor x \rfloor} \mu(k) \log k / k$.
- `Papers.arxiv_0803_3787.primeMoebiusSum` (with
  `Papers.arxiv_0803_3787.primeMoebiusSum_def`,
  `Papers.arxiv_0803_3787.primeMoebiusSum_of_lt_two`,
  `Papers.arxiv_0803_3787.primeMoebiusSum_zero`,
  `Papers.arxiv_0803_3787.primeMoebiusSum_one`,
  `Papers.arxiv_0803_3787.primeMoebiusSum_natCast`): the prime-weighted Möbius sum
  $h(x) = \sum_{p \le x} \frac{\log p}{p} g(x / p)$.
- `Papers.arxiv_0803_3787.sum_inv_mul_moebiusRecipSum_div_eq_divisor_sum`,
  `Papers.arxiv_0803_3787.sum_inv_mul_moebiusRecipSum_div`,
  `Papers.arxiv_0803_3787.sum_moebius_mul_floor_div`: Gram's divisor-sum rearrangement, Gram's
  identity $\sum_{\nu=1}^{\lfloor x \rfloor} \frac{1}{\nu} g(x / \nu) = 1$, and the unweighted
  floor identity $\sum_{n=1}^N \mu(n) \lfloor N / n \rfloor = 1$.
- `Papers.arxiv_0803_3787.abs_moebiusRecipSum_le_one`,
  `Papers.arxiv_0803_3787.abs_moebiusRecipSum_lt_one`: the uniform bound $|g(x)| \le 1$ for all
  $x \in \mathbb{R}$, with strict inequality $|g(x)| < 1$ for $x \ge 2$.
- `Papers.arxiv_0803_3787.abs_log_mul_moebiusRecipSum_sub_le`,
  `Papers.arxiv_0803_3787.abs_moebiusRecipSum_sub_div_log_le`,
  `Papers.arxiv_0803_3787.abs_moebiusRecipSum_le_of_div_log_le`: von Mangoldt's inequality
  $|\log x \cdot g(x) - f(x)| \le 3 + \gamma$ for $x \ge 1$, its divided form for $x > 1$, and the
  quantitative $\delta$-transfer step.
- `Papers.arxiv_0803_3787.tendsto_moebiusLogRecipSum_div_log_of_tendsto_moebiusRecipSum`,
  `Papers.arxiv_0803_3787.tendsto_moebiusRecipSum_of_tendsto_moebiusLogRecipSum_div_log`,
  `Papers.arxiv_0803_3787.tendsto_moebiusRecipSum_nhds_zero_iff`: equivalence between
  $\lim_{x \to \infty} g(x) = 0$ and $\lim_{x \to \infty} f(x) / \log x = 0$.

## Source correspondence

- `main.tex` lines 141–146 (Möbius characterization):
  `moebius_spec`, `moebius_eq_neg_one_pow_card_primeFactors`.
- `main.tex` lines 150–152 (Hadamard and de la Vallée Poussin PNT):
  `tendsto_theta_div_atTop`.
- `main.tex` line 156, Eq. (1): `moebiusRecipSum`.
- `main.tex` line 160, Eq. (2): `abs_moebiusRecipSum_le_one`,
  `abs_moebiusRecipSum_lt_one`.
- `main.tex` line 160, Eq. (3):
  `abs_log_mul_moebiusRecipSum_sub_le`.
- `main.tex` lines 164–172, Eqs. (4)–(5): `moebiusLogRecipSum`,
  `abs_moebiusRecipSum_sub_div_log_le`, `abs_moebiusRecipSum_le_of_div_log_le`,
  `tendsto_moebiusLogRecipSum_div_log_of_tendsto_moebiusRecipSum`,
  `tendsto_moebiusRecipSum_of_tendsto_moebiusLogRecipSum_div_log`,
  `tendsto_moebiusRecipSum_nhds_zero_iff`.
- `main.tex` line 174, Eq. (6):
  `sum_inv_mul_moebiusRecipSum_div_eq_divisor_sum`, `sum_inv_mul_moebiusRecipSum_div`,
  `sum_moebius_mul_floor_div`.
- `main.tex` line 188, Eq. (8): `primeMoebiusSum`.
-/

@[expose] public section

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_0803_3787

/-! ### Introduction: Möbius function characterization and Chebyshev Prime Number Theorem -/

/-- For any squarefree natural number $k$, the Möbius function satisfies
$\mu(k) = (-1)^{\omega(k)}$, where $\omega(k)$ is the number of distinct prime factors of $k$. -/
theorem moebius_eq_neg_one_pow_card_primeFactors {k : ℕ} (hk : Squarefree k) :
    ArithmeticFunction.moebius k = (-1 : ℤ) ^ k.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk,
    ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hk.ne_zero).mpr hk]

private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : a.Coprime (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact (Nat.coprime_primes ha_prime (ht_prime p hp)).mpr fun heq ↦ ha (heq ▸ hp)
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, ih ht_prime⟩

private lemma cardFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ArithmeticFunction.cardFactors (∏ p ∈ s, p) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hprod_ne : ∏ p ∈ t, p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ (ht_prime p hp).ne_zero
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      ArithmeticFunction.cardFactors_mul ha_prime.ne_zero hprod_ne,
      ArithmeticFunction.cardFactors_apply_prime ha_prime, ih ht_prime, add_comm]

/-- Three-clause characterization of the Möbius function $\mu$:
1. $\mu(1) = 1$;
2. $\mu(k) = 0$ whenever $k > 1$ is divisible by the square of an integer $d > 1$;
3. $\mu(\prod_{p \in s} p) = (-1)^{|s|}$ for every finite set $s$ of prime numbers. -/
theorem moebius_spec :
    ArithmeticFunction.moebius 1 = 1 ∧
      (∀ k : ℕ, 1 < k → (∃ d : ℕ, 1 < d ∧ d ^ 2 ∣ k) → ArithmeticFunction.moebius k = 0) ∧
      (∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        ArithmeticFunction.moebius (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card) := by
  refine ⟨ArithmeticFunction.moebius_apply_one, ?_, ?_⟩
  · intro k _ ⟨d, hd, hdk⟩
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hsq
    rw [sq] at hdk
    exact hd.ne' (Nat.isUnit_iff.mp (hsq d hdk))
  · intro s hs
    rw [ArithmeticFunction.moebius_apply_of_squarefree (squarefree_prod_primes hs),
      cardFactors_prod_primes hs]

/-- The Prime Number Theorem in Chebyshev's form: $\lim_{x \to \infty} \vartheta(x) / x = 1$,
where $\vartheta(x) = \sum_{p \le x} \log p$ is `Chebyshev.theta`. -/
theorem tendsto_theta_div_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) Filter.atTop (nhds 1) := by
  have hne : ∀ᶠ x : ℝ in Filter.atTop, x ≠ 0 :=
    Filter.eventually_ne_atTop 0
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp ArithmeticFunction.theta_isEquivalent_id

/-! ### Section 1 & Section 2 Definitions: $g(x)$, $f(x)$, and $h(x)$ -/

/-- The partial Möbius reciprocal sum $g(x) = \sum_{k=1}^{\lfloor x \rfloor} \frac{\mu(k)}{k}$ for
real $x$ (evaluating to $0$ when $x < 1$). -/
noncomputable def moebiusRecipSum (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ)

/-- Definitional unfolding of `moebiusRecipSum`. -/
theorem moebiusRecipSum_def (x : ℝ) :
    moebiusRecipSum x =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) :=
  rfl

/-- For $x < 1$, the partial Möbius reciprocal sum `moebiusRecipSum x` vanishes. -/
@[grind =]
theorem moebiusRecipSum_of_lt_one {x : ℝ} (hx : x < 1) : moebiusRecipSum x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [moebiusRecipSum, hfl]

@[simp, grind =]
theorem moebiusRecipSum_zero : moebiusRecipSum 0 = 0 :=
  moebiusRecipSum_of_lt_one zero_lt_one

@[simp, grind =]
theorem moebiusRecipSum_one : moebiusRecipSum 1 = 1 := by
  simp [moebiusRecipSum]

/-- Evaluation of `moebiusRecipSum` at a natural number $n$. -/
theorem moebiusRecipSum_natCast (n : ℕ) :
    moebiusRecipSum (n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) := by
  simp [moebiusRecipSum]

/-- `moebiusRecipSum` depends on $x$ only through its natural-number floor $\lfloor x \rfloor_+$. -/
theorem moebiusRecipSum_floor (x : ℝ) :
    moebiusRecipSum (⌊x⌋₊ : ℝ) = moebiusRecipSum x := by
  simp [moebiusRecipSum]

/-- For $x \ge 1$, `moebiusRecipSum x` coincides with the sum over integers
$1 \le k \le \lfloor x \rfloor$ with integer floor $\lfloor x \rfloor \in \mathbb{Z}$. -/
theorem moebiusRecipSum_eq_sum_intFloor {x : ℝ} (hx : 1 ≤ x) :
    moebiusRecipSum x =
      ∑ k ∈ Finset.Icc (1 : ℤ) ⌊x⌋,
        (ArithmeticFunction.moebius k.toNat : ℝ) / (k : ℝ) := by
  rw [moebiusRecipSum_def]
  have hfl_ge : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
  refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    rw [← Int.floor_toNat] at hk
    have hfl_nonneg : 0 ≤ ⌊x⌋ := by omega
    exact ⟨by exact_mod_cast hk.1, (Int.le_toNat hfl_nonneg).mp hk.2⟩
  · intro k₁ _ k₂ _ h
    exact Int.ofNat.inj h
  · intro z hz
    rw [Finset.mem_Icc] at hz
    have hz_nonneg : 0 ≤ z := by omega
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg hz_nonneg⟩
    rw [Finset.mem_Icc, ← Int.floor_toNat]
    exact ⟨(Int.toNat_le_toNat hz.1).trans' (by decide), Int.toNat_le_toNat hz.2⟩
  · intro k _
    simp

/-- Benchmark evaluation $g(2) = 1 - \frac{1}{2} = \frac{1}{2}$. -/
theorem moebiusRecipSum_two : moebiusRecipSum 2 = 1 / 2 := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, moebiusRecipSum_natCast]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num

/-- Benchmark evaluation $g(3) = 1 - \frac{1}{2} - \frac{1}{3} = \frac{1}{6}$. -/
theorem moebiusRecipSum_three : moebiusRecipSum 3 = 1 / 6 := by
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, moebiusRecipSum_natCast]
  have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num

/-- Benchmark evaluation $g(6) = 1 - \frac{1}{2} - \frac{1}{3} - \frac{1}{5} + \frac{1}{6} =
\frac{2}{15}$. -/
theorem moebiusRecipSum_six : moebiusRecipSum 6 = 2 / 15 := by
  have h6 : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
  rw [h6, moebiusRecipSum_natCast]
  have hIcc : Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} := by decide
  have hmu4 : ArithmeticFunction.moebius 4 = 0 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide)]
    simp
  have hmu6 : ArithmeticFunction.moebius 6 = 1 := by
    have h6eq : (6 : ℕ) = 2 * 3 := by norm_num
    have hcop : Nat.Coprime 2 3 := by decide
    rw [h6eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    norm_num
  rw [hIcc]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    ArithmeticFunction.moebius_apply_prime Nat.prime_five, hmu4, hmu6]
  norm_num

/-- The logarithmically weighted Möbius reciprocal sum
$f(x) = \sum_{k=1}^{\lfloor x \rfloor} \frac{\mu(k) \log k}{k}$ for real $x$. -/
noncomputable def moebiusLogRecipSum (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ) * Real.log (k : ℝ) / (k : ℝ)

/-- Definitional unfolding of `moebiusLogRecipSum`. -/
theorem moebiusLogRecipSum_def (x : ℝ) :
    moebiusLogRecipSum x =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.moebius k : ℝ) * Real.log (k : ℝ) / (k : ℝ) :=
  rfl

/-- For $x < 2$, the logarithmically weighted Möbius sum `moebiusLogRecipSum x` vanishes. -/
@[grind =]
theorem moebiusLogRecipSum_of_lt_two {x : ℝ} (hx : x < 2) : moebiusLogRecipSum x = 0 := by
  rw [moebiusLogRecipSum_def]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk_lt : k < 2 := by
    have hx0 : 0 ≤ x := by
      by_contra hneg
      push Not at hneg
      have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hneg.trans zero_lt_one)
      omega
    have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hk.2
    exact_mod_cast hkx.trans_lt hx
  have hk1 : k = 1 := by omega
  subst hk1
  simp

@[simp, grind =]
theorem moebiusLogRecipSum_zero : moebiusLogRecipSum 0 = 0 :=
  moebiusLogRecipSum_of_lt_two zero_lt_two

@[simp, grind =]
theorem moebiusLogRecipSum_one : moebiusLogRecipSum 1 = 0 :=
  moebiusLogRecipSum_of_lt_two one_lt_two

/-- Evaluation of `moebiusLogRecipSum` at a natural number $n$. -/
theorem moebiusLogRecipSum_natCast (n : ℕ) :
    moebiusLogRecipSum (n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n,
        (ArithmeticFunction.moebius k : ℝ) * Real.log (k : ℝ) / (k : ℝ) := by
  simp [moebiusLogRecipSum]

/-- `moebiusLogRecipSum` depends on $x$ only through its natural-number floor
$\lfloor x \rfloor_+$. -/
theorem moebiusLogRecipSum_floor (x : ℝ) :
    moebiusLogRecipSum (⌊x⌋₊ : ℝ) = moebiusLogRecipSum x := by
  simp [moebiusLogRecipSum]

/-- The prime-weighted Möbius sum
$h(x) = \sum_{p \le x} \frac{\log p}{p} g\!\left(\frac{x}{p}\right)$ for real $x$. -/
noncomputable def primeMoebiusSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ) / (p : ℝ)) * moebiusRecipSum (x / (p : ℝ))

/-- Definitional unfolding of `primeMoebiusSum`. -/
theorem primeMoebiusSum_def (x : ℝ) :
    primeMoebiusSum x =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log (p : ℝ) / (p : ℝ)) * moebiusRecipSum (x / (p : ℝ)) :=
  rfl

/-- For $x < 2$, the prime-weighted Möbius sum `primeMoebiusSum x` vanishes. -/
@[grind =]
theorem primeMoebiusSum_of_lt_two {x : ℝ} (hx : x < 2) : primeMoebiusSum x = 0 := by
  rw [primeMoebiusSum_def]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Nat.mem_primesLE] at hp
  have hx0 : 0 ≤ x := by
    by_contra hneg
    push Not at hneg
    have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hneg.trans zero_lt_one)
    exact hp.2.ne_zero (Nat.eq_zero_of_le_zero (hfl ▸ hp.1))
  have hpx : (p : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hp.1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
  linarith

@[simp, grind =]
theorem primeMoebiusSum_zero : primeMoebiusSum 0 = 0 :=
  primeMoebiusSum_of_lt_two zero_lt_two

@[simp, grind =]
theorem primeMoebiusSum_one : primeMoebiusSum 1 = 0 :=
  primeMoebiusSum_of_lt_two one_lt_two

/-- Evaluation of `primeMoebiusSum` at a natural number $n$. -/
theorem primeMoebiusSum_natCast (n : ℕ) :
    primeMoebiusSum (n : ℝ) =
      ∑ p ∈ Nat.primesLE n,
        (Real.log (p : ℝ) / (p : ℝ)) * moebiusRecipSum ((n : ℝ) / (p : ℝ)) := by
  simp [primeMoebiusSum]

/-! ### Section 1: Gram's Identity and Floor Möbius Sum -/

private lemma le_floor_div_iff_mul_le_floor {x : ℝ} {ν n : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n) :
    n ≤ ⌊x / (ν : ℝ)⌋₊ ↔ n * ν ≤ ⌊x⌋₊ := by
  have hν_pos : (0 : ℝ) < ν := by exact_mod_cast hν
  by_cases hx0 : 0 ≤ x
  · rw [Nat.le_floor_iff (div_nonneg hx0 hν_pos.le), Nat.le_floor_iff hx0, le_div_iff₀ hν_pos]
    norm_cast
  · push Not at hx0
    have hfl1 : ⌊x / (ν : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr ((div_neg_of_neg_of_pos hx0 hν_pos).trans zero_lt_one)
    have hfl2 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hx0.trans zero_lt_one)
    rw [hfl1, hfl2]
    have hmul : 1 ≤ n * ν := Nat.mul_le_mul hn hν
    omega

/-- Divisor-sum rearrangement of $\sum_{\nu=1}^{\lfloor x \rfloor} \frac{1}{\nu} g(x / \nu)$:
grouping pairs $(\nu, n)$ by their product $t = n \nu$ yields
$\sum_{t=1}^{\lfloor x \rfloor} \frac{1}{t} \sum_{n \mid t} \mu(n)$ for every $x \in \mathbb{R}$. -/
theorem sum_inv_mul_moebiusRecipSum_div_eq_divisor_sum (x : ℝ) :
    (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (ν : ℝ)) * moebiusRecipSum (x / (ν : ℝ))) =
      ∑ t ∈ Finset.Icc 1 ⌊x⌋₊,
        (1 / (t : ℝ)) * ∑ n ∈ t.divisors, (ArithmeticFunction.moebius n : ℝ) := by
  classical
  simp_rw [moebiusRecipSum_def, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ ↦ ⟨p.2 * p.1, p.2⟩)
    (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun q hq ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨hν1, _⟩, ⟨hn1, hn_le⟩⟩ := hp
    have hmul_le : p.2 * p.1 ≤ ⌊x⌋₊ := (le_floor_div_iff_mul_le_floor hν1 hn1).mp hn_le
    have hmul_ge : 1 ≤ p.2 * p.1 := Nat.mul_le_mul hn1 hν1
    exact ⟨⟨hmul_ge, hmul_le⟩, Nat.mem_divisors.mpr ⟨⟨p.1, rfl⟩, by omega⟩⟩
  · rcases p₁ with ⟨ν₁, n₁⟩
    rcases p₂ with ⟨ν₂, n₂⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
    rcases heq with ⟨hfst, rfl⟩
    have hn1_pos : 0 < n₁ := by omega
    exact ⟨Nat.eq_of_mul_eq_mul_left hn1_pos hfst, rfl⟩
  · rcases q with ⟨t, n⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
    obtain ⟨⟨ht1, ht_le⟩, ⟨⟨ν, hν_eq⟩, _⟩⟩ := hq
    have hn_pos : 1 ≤ n := by
      rcases eq_zero_or_pos n with h0 | hpos
      · rw [h0, zero_mul] at hν_eq
        omega
      · exact hpos
    have hν_pos : 1 ≤ ν := by
      rcases eq_zero_or_pos ν with h0 | hpos
      · rw [h0, mul_zero] at hν_eq
        omega
      · exact hpos
    have hν_le : ν ≤ ⌊x⌋₊ := by
      calc ν ≤ n * ν := Nat.le_mul_of_pos_left ν hn_pos
        _ = t := hν_eq.symm
        _ ≤ ⌊x⌋₊ := ht_le
    refine ⟨⟨ν, n⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]
      refine ⟨⟨hν_pos, hν_le⟩, ⟨hn_pos, ?_⟩⟩
      exact (le_floor_div_iff_mul_le_floor hν_pos hn_pos).mpr (hν_eq ▸ ht_le)
    · simp [hν_eq.symm]
  · push_cast
    ring

private lemma sum_divisors_moebius_real {t : ℕ} :
    (∑ n ∈ t.divisors, (ArithmeticFunction.moebius n : ℝ)) = if t = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ ↦ (f t : ℝ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  push_cast at h
  simpa using h

/-- Gram's identity: for every real $x \ge 1$,
$\sum_{\nu=1}^{\lfloor x \rfloor} \frac{1}{\nu} g\!\left(\frac{x}{\nu}\right) = 1$. -/
theorem sum_inv_mul_moebiusRecipSum_div {x : ℝ} (hx : 1 ≤ x) :
    (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (ν : ℝ)) * moebiusRecipSum (x / (ν : ℝ))) = 1 := by
  rw [sum_inv_mul_moebiusRecipSum_div_eq_divisor_sum]
  have h1 : 1 ∈ Finset.Icc 1 ⌊x⌋₊ := by
    rw [Finset.mem_Icc]
    exact ⟨le_rfl, (Nat.le_floor_iff (zero_le_one.trans hx)).mpr (by exact_mod_cast hx)⟩
  rw [Finset.sum_eq_single 1]
  · rw [sum_divisors_moebius_real]
    simp
  · intro t _ ht1
    rw [sum_divisors_moebius_real]
    simp [ht1]
  · intro hnot
    exact False.elim (hnot h1)

/-- Unweighted integer-floor Möbius identity: for every integer $N \ge 1$,
$\sum_{n=1}^N \mu(n) \lfloor N / n \rfloor = 1$. -/
theorem sum_moebius_mul_floor_div {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.moebius n * (N / n : ℕ)) = 1 := by
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [← hIoc]
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
    (ArithmeticFunction.moebius : ArithmeticFunction ℤ) N
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
  rw [← h, hIoc]
  have h1 : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  rw [Finset.sum_eq_single 1]
  · simp
  · intro n _ hn1
    simp [hn1]
  · intro hnot
    exact False.elim (hnot h1)

/-! ### Section 1: Gram / von Mangoldt Bound $|g(x)| \le 1$ -/

private lemma abs_nat_mul_moebiusRecipSum_le {N : ℕ} (hN : 2 ≤ N) :
    |(N : ℝ) * moebiusRecipSum (N : ℝ)| ≤ (N : ℝ) - 1 := by
  rw [moebiusRecipSum_natCast, Finset.mul_sum]
  have hsplit : ∀ n ∈ Finset.Icc 1 N,
      (N : ℝ) * ((ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) =
        ((ArithmeticFunction.moebius n * (N / n : ℕ) : ℤ) : ℝ) +
          (ArithmeticFunction.moebius n : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hdiv : (N : ℝ) = (n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N n).symm
    push_cast
    calc (N : ℝ) * ((ArithmeticFunction.moebius n : ℝ) / (n : ℝ))
        = (ArithmeticFunction.moebius n : ℝ) * ((N : ℝ) / (n : ℝ)) := by ring
      _ = (ArithmeticFunction.moebius n : ℝ) *
            (((n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ)) / (n : ℝ)) := by
          rw [← hdiv]
      _ = (ArithmeticFunction.moebius n : ℝ) * ((N / n : ℕ) : ℝ) +
            (ArithmeticFunction.moebius n : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne', mul_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hquot : (∑ x ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius x * (N / x : ℕ) : ℤ) : ℝ)) = 1 := by
    rw [← Int.cast_sum, sum_moebius_mul_floor_div (by omega), Int.cast_one]
  rw [hquot]
  have hrem_sub : (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius n : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))) =
      ∑ n ∈ Finset.Icc 2 (N - 1),
        (ArithmeticFunction.moebius n : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ)) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn hnot
      rw [Finset.mem_Icc] at hn hnot
      have hn_cases : n = 1 ∨ n = N := by omega
      rcases hn_cases with rfl | rfl
      · simp [Nat.mod_one]
      · simp
  rw [hrem_sub]
  have hrem_le : |∑ n ∈ Finset.Icc 2 (N - 1),
      (ArithmeticFunction.moebius n : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))| ≤ (N : ℝ) - 2 := by
    calc |∑ n ∈ Finset.Icc 2 (N - 1),
          (ArithmeticFunction.moebius n : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
            |(ArithmeticFunction.moebius n : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 2 (N - 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          rw [abs_mul]
          have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hmod_lt : ((N % n : ℕ) : ℝ) < n := by
            exact_mod_cast Nat.mod_lt N (by omega)
          have hfrac_nonneg : 0 ≤ ((N % n : ℕ) : ℝ) / (n : ℝ) := by positivity
          have hfrac_le : |((N % n : ℕ) : ℝ) / (n : ℝ)| ≤ 1 := by
            rw [abs_of_nonneg hfrac_nonneg]
            exact (div_lt_one hn_pos).mpr hmod_lt |>.le
          calc |(ArithmeticFunction.moebius n : ℝ)| * |((N % n : ℕ) : ℝ) / (n : ℝ)|
              ≤ 1 * 1 := mul_le_mul hmu hfrac_le (abs_nonneg _) zero_le_one
            _ = 1 := mul_one 1
      _ = (N : ℝ) - 2 := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have hcard : N - 1 + 1 - 2 = N - 2 := by omega
          rw [hcard, Nat.cast_sub hN]
          norm_num
  calc |1 + ∑ n ∈ Finset.Icc 2 (N - 1),
        (ArithmeticFunction.moebius n : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))|
      ≤ |(1 : ℝ)| + |∑ n ∈ Finset.Icc 2 (N - 1),
          (ArithmeticFunction.moebius n : ℝ) * (((N % n : ℕ) : ℝ) / (n : ℝ))| := abs_add_le _ _
    _ ≤ 1 + ((N : ℝ) - 2) := by
        rw [abs_one]
        linarith
    _ = (N : ℝ) - 1 := by ring

/-- Strict uniform bound $|g(x)| < 1$ for all $x \ge 2$. -/
theorem abs_moebiusRecipSum_lt_one {x : ℝ} (hx : 2 ≤ x) : |moebiusRecipSum x| < 1 := by
  rw [← moebiusRecipSum_floor]
  set N := ⌊x⌋₊
  have hN : 2 ≤ N := (Nat.le_floor_iff (by linarith)).mpr hx
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmul := abs_nat_mul_moebiusRecipSum_le hN
  rw [abs_mul, abs_of_pos hN_pos] at hmul
  have hlt : (N : ℝ) * |moebiusRecipSum (N : ℝ)| < (N : ℝ) * 1 := by linarith
  exact lt_of_mul_lt_mul_left hlt hN_pos.le

/-- Gram's bound: $|g(x)| \le 1$ for every real number $x$. -/
theorem abs_moebiusRecipSum_le_one (x : ℝ) : |moebiusRecipSum x| ≤ 1 := by
  by_cases hx1 : x < 1
  · simp [moebiusRecipSum_of_lt_one hx1]
  · by_cases hx2 : 2 ≤ x
    · exact (abs_moebiusRecipSum_lt_one hx2).le
    · push Not at hx1 hx2
      have hfl : ⌊x⌋₊ = 1 := by
        rw [Nat.floor_eq_iff (by linarith)]
        norm_num
        exact ⟨hx1, hx2⟩
      rw [← moebiusRecipSum_floor, hfl]
      simp

/-! ### Section 1: Von Mangoldt's Log-Weighted Inequality and Limit Equivalence -/

private noncomputable def eulerMascheroniRem (y : ℝ) : ℝ :=
  (harmonic ⌊y⌋₊ : ℝ) - Real.log y - Real.eulerMascheroniConstant

private lemma abs_eulerMascheroniRem_le {y : ℝ} (hy : 1 ≤ y) :
    |eulerMascheroniRem y| ≤ 2 / y := by
  set m := ⌊y⌋₊
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hm1 : 1 ≤ m := (Nat.le_floor_iff hy0).mpr (by exact_mod_cast hy)
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmy : (m : ℝ) ≤ y := Nat.floor_le hy0
  have hym1 : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  have hlog_lo : Real.log (m : ℝ) ≤ Real.log y := Real.log_le_log hm_pos hmy
  have hlog_hi : Real.log y ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log (zero_lt_one.trans_le hy) hym1.le
  have hγ_lo : (harmonic m : ℝ) - Real.log ((m : ℝ) + 1) < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have hγ_hi : Real.eulerMascheroniConstant < (harmonic m : ℝ) - Real.log (m : ℝ) := by
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
    simpa [Real.eulerMascheroniSeq', hm_ne] using h
  have hrem_abs : |eulerMascheroniRem y| ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
    rw [eulerMascheroniRem, abs_le]
    constructor <;> linarith
  have hlog_diff : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
    rw [← Real.log_div (by positivity) hm_pos.ne']
    have hdiv_eq : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp
    rw [hdiv_eq]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (m : ℝ) by positivity)]
  have hm_two : 1 / (m : ℝ) ≤ 2 / y := by
    rw [div_le_div_iff₀ hm_pos (zero_lt_one.trans_le hy)]
    have hm1_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  exact hrem_abs.trans (hlog_diff.trans hm_two)

private lemma harmonic_real_eq_sum_Icc (m : ℕ) :
    (harmonic m : ℝ) = ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) := by
  rw [harmonic, Rat.cast_sum]
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j - 1, ?_, by omega⟩
    rw [Finset.mem_range]
    omega
  · intro i _
    push_cast
    rw [one_div]

private lemma sum_moebius_mul_harmonic_floor_div {x : ℝ} (hx : 1 ≤ x) :
    (∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * (harmonic ⌊x / (k : ℝ)⌋₊ : ℝ)) = 1 := by
  simp_rw [harmonic_real_eq_sum_Icc, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.Icc 1 ⌊x⌋₊)
    (s' := fun j ↦ Finset.Icc 1 ⌊x / (j : ℝ)⌋₊)]
  · trans ∑ j ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ k ∈ Finset.Icc 1 ⌊x / (j : ℝ)⌋₊,
          (1 / (j : ℝ)) * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ))
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · simp_rw [← Finset.mul_sum, ← moebiusRecipSum_def]
      exact sum_inv_mul_moebiusRecipSum_div hx
  · intro k j
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, ⟨hj1, hj_le⟩⟩
      have hmul : j * k ≤ ⌊x⌋₊ := (le_floor_div_iff_mul_le_floor hk1 hj1).mp hj_le
      have hj_le_x : j ≤ ⌊x⌋₊ := (Nat.le_mul_of_pos_right j (by omega)).trans hmul
      have hk_le : k ≤ ⌊x / (j : ℝ)⌋₊ :=
        (le_floor_div_iff_mul_le_floor hj1 hk1).mpr (Nat.mul_comm j k ▸ hmul)
      exact ⟨⟨hk1, hk_le⟩, ⟨hj1, hj_le_x⟩⟩
    · rintro ⟨⟨hk1, hk_le⟩, ⟨hj1, _⟩⟩
      have hmul : k * j ≤ ⌊x⌋₊ := (le_floor_div_iff_mul_le_floor hj1 hk1).mp hk_le
      have hk_le_x : k ≤ ⌊x⌋₊ := (Nat.le_mul_of_pos_right k (by omega)).trans hmul
      have hj_le : j ≤ ⌊x / (k : ℝ)⌋₊ :=
        (le_floor_div_iff_mul_le_floor hk1 hj1).mpr (Nat.mul_comm k j ▸ hmul)
      exact ⟨⟨hk1, hk_le_x⟩, ⟨hj1, hj_le⟩⟩

/-- Von Mangoldt's inequality: for all $x \ge 1$,
$\left|\log x \cdot g(x) - \sum_{k=1}^{\lfloor x \rfloor} \frac{\mu(k) \log k}{k}\right| \le
3 + \gamma$, where $\gamma$ is Euler's constant `Real.eulerMascheroniConstant`. -/
theorem abs_log_mul_moebiusRecipSum_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |Real.log x * moebiusRecipSum x - moebiusLogRecipSum x| ≤
      3 + Real.eulerMascheroniConstant := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog_id :
      Real.log x * moebiusRecipSum x - moebiusLogRecipSum x =
        ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * Real.log (x / (k : ℝ)) := by
    rw [moebiusRecipSum_def, moebiusLogRecipSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk.1
    rw [Real.log_div hx_pos.ne' hk_pos.ne']
    ring
  rw [hlog_id]
  have hdecomp : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊,
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * Real.log (x / (k : ℝ)) =
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * (harmonic ⌊x / (k : ℝ)⌋₊ : ℝ) -
          Real.eulerMascheroniConstant * ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) -
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * eulerMascheroniRem (x / (k : ℝ)) := by
    intro k _
    simp only [eulerMascheroniRem]
    ring
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_moebius_mul_harmonic_floor_div hx, ← Finset.mul_sum, ← moebiusRecipSum_def]
  have hγ_pos : 0 < Real.eulerMascheroniConstant :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans Real.one_half_lt_eulerMascheroniConstant
  have hterm2 : |Real.eulerMascheroniConstant * moebiusRecipSum x| ≤
      Real.eulerMascheroniConstant := by
    rw [abs_mul, abs_of_pos hγ_pos]
    calc Real.eulerMascheroniConstant * |moebiusRecipSum x|
        ≤ Real.eulerMascheroniConstant * 1 :=
          mul_le_mul_of_nonneg_left (abs_moebiusRecipSum_le_one x) hγ_pos.le
      _ = Real.eulerMascheroniConstant := mul_one _
  have hterm3 : |∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * eulerMascheroniRem (x / (k : ℝ))| ≤ 2 := by
    calc |∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * eulerMascheroniRem (x / (k : ℝ))|
        ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
            |((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
              eulerMascheroniRem (x / (k : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊x⌋₊, (2 / x) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk.1
          have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp hk.2
          have hy1 : 1 ≤ x / (k : ℝ) := (one_le_div hk_pos).mpr hkx
          rw [abs_mul, abs_div, abs_of_pos hk_pos]
          have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
          have hrem := abs_eulerMascheroniRem_le hy1
          have h2div : 2 / (x / (k : ℝ)) = 2 * (k : ℝ) / x := by field_simp
          rw [h2div] at hrem
          calc (|(ArithmeticFunction.moebius k : ℝ)| / (k : ℝ)) *
                |eulerMascheroniRem (x / (k : ℝ))|
              ≤ (1 / (k : ℝ)) * (2 * (k : ℝ) / x) := by
                refine mul_le_mul (div_le_div_of_nonneg_right hmu hk_pos.le) hrem
                  (abs_nonneg _) ?_
                positivity
            _ = 2 / x := by field_simp
      _ ≤ 2 := by
          simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
          have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
          rw [mul_div_assoc', div_le_iff₀ hx_pos]
          linarith
  have habs1 : |1 - Real.eulerMascheroniConstant * moebiusRecipSum x| ≤
      1 + Real.eulerMascheroniConstant := by
    rw [sub_eq_add_neg]
    calc |(1 : ℝ) + -(Real.eulerMascheroniConstant * moebiusRecipSum x)|
        ≤ |(1 : ℝ)| + |-(Real.eulerMascheroniConstant * moebiusRecipSum x)| := abs_add_le _ _
      _ = 1 + |Real.eulerMascheroniConstant * moebiusRecipSum x| := by rw [abs_one, abs_neg]
      _ ≤ 1 + Real.eulerMascheroniConstant := by linarith
  set S := ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * eulerMascheroniRem (x / (k : ℝ))
  calc |1 - Real.eulerMascheroniConstant * moebiusRecipSum x - S|
      = |(1 - Real.eulerMascheroniConstant * moebiusRecipSum x) + (-S)| := by
        rw [sub_eq_add_neg]
    _ ≤ |1 - Real.eulerMascheroniConstant * moebiusRecipSum x| + |-S| := abs_add_le _ _
    _ = |1 - Real.eulerMascheroniConstant * moebiusRecipSum x| + |S| := by rw [abs_neg]
    _ ≤ 3 + Real.eulerMascheroniConstant := by linarith

/-- Divided form of von Mangoldt's inequality: for all $x > 1$,
$\left|g(x) - \frac{f(x)}{\log x}\right| \le \frac{3 + \gamma}{\log x}$. -/
theorem abs_moebiusRecipSum_sub_div_log_le {x : ℝ} (hx : 1 < x) :
    |moebiusRecipSum x - moebiusLogRecipSum x / Real.log x| ≤
      (3 + Real.eulerMascheroniConstant) / Real.log x := by
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have heq : moebiusRecipSum x - moebiusLogRecipSum x / Real.log x =
      (Real.log x * moebiusRecipSum x - moebiusLogRecipSum x) / Real.log x := by
    field_simp
  rw [heq, abs_div, abs_of_pos hlog_pos]
  exact div_le_div_of_nonneg_right (abs_log_mul_moebiusRecipSum_sub_le hx.le) hlog_pos.le

/-- Quantitative $\delta$-step: if $x > 1$ satisfies
$\frac{3 + \gamma}{\log x} \le \frac{\delta}{2}$ and
$\left|\frac{f(x)}{\log x}\right| \le \frac{\delta}{2}$, then $|g(x)| \le \delta$. -/
theorem abs_moebiusRecipSum_le_of_div_log_le {x δ : ℝ} (hx : 1 < x)
    (h1 : (3 + Real.eulerMascheroniConstant) / Real.log x ≤ δ / 2)
    (h2 : |moebiusLogRecipSum x / Real.log x| ≤ δ / 2) :
    |moebiusRecipSum x| ≤ δ := by
  have hsplit : moebiusRecipSum x =
      (moebiusRecipSum x - moebiusLogRecipSum x / Real.log x) +
        moebiusLogRecipSum x / Real.log x := by ring
  calc |moebiusRecipSum x|
      = |(moebiusRecipSum x - moebiusLogRecipSum x / Real.log x) +
          moebiusLogRecipSum x / Real.log x| := by rw [← hsplit]
    _ ≤ |moebiusRecipSum x - moebiusLogRecipSum x / Real.log x| +
          |moebiusLogRecipSum x / Real.log x| := abs_add_le _ _
    _ ≤ (3 + Real.eulerMascheroniConstant) / Real.log x +
          |moebiusLogRecipSum x / Real.log x| := by
        linarith [abs_moebiusRecipSum_sub_div_log_le hx]
    _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
    _ = δ := add_halves δ

private lemma tendsto_const_div_log_atTop (c : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ c / Real.log x) Filter.atTop (nhds 0) := by
  simpa [div_eq_mul_inv] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)

/-- If $\lim_{x \to \infty} g(x) = 0$, then $\lim_{x \to \infty} f(x) / \log x = 0$. -/
theorem tendsto_moebiusLogRecipSum_div_log_of_tendsto_moebiusRecipSum
    (hg : Filter.Tendsto moebiusRecipSum Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun x : ℝ ↦ moebiusLogRecipSum x / Real.log x) Filter.atTop (nhds 0) := by
  have hdiff : Filter.Tendsto
      (fun x : ℝ ↦ moebiusRecipSum x - moebiusLogRecipSum x / Real.log x)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_log_atTop (3 + Real.eulerMascheroniConstant))
    filter_upwards [Filter.eventually_gt_atTop 1] with x hx
    rw [Real.norm_eq_abs]
    exact abs_moebiusRecipSum_sub_div_log_le hx
  have hsub := hg.sub hdiff
  simpa using hsub

/-- If $\lim_{x \to \infty} f(x) / \log x = 0$, then $\lim_{x \to \infty} g(x) = 0$. -/
theorem tendsto_moebiusRecipSum_of_tendsto_moebiusLogRecipSum_div_log
    (hf : Filter.Tendsto (fun x : ℝ ↦ moebiusLogRecipSum x / Real.log x) Filter.atTop (nhds 0)) :
    Filter.Tendsto moebiusRecipSum Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have h1_ev : ∀ᶠ x : ℝ in Filter.atTop,
      (3 + Real.eulerMascheroniConstant) / Real.log x ≤ δ / 2 := by
    have hlim := (Metric.tendsto_nhds.mp
      (tendsto_const_div_log_atTop (3 + Real.eulerMascheroniConstant))) (δ / 2) hδ2
    filter_upwards [hlim] with x hx
    rw [Real.dist_eq, sub_zero] at hx
    exact (le_abs_self _).trans hx.le
  have h2_ev : ∀ᶠ x : ℝ in Filter.atTop,
      |moebiusLogRecipSum x / Real.log x| < δ / 2 := by
    have hlim := (Metric.tendsto_nhds.mp hf) (δ / 2) hδ2
    filter_upwards [hlim] with x hx
    rwa [Real.dist_eq, sub_zero] at hx
  filter_upwards [Filter.eventually_gt_atTop 1, h1_ev, h2_ev] with x hx h1 h2
  rw [Real.dist_eq, sub_zero]
  have hsplit : moebiusRecipSum x =
      (moebiusRecipSum x - moebiusLogRecipSum x / Real.log x) +
        moebiusLogRecipSum x / Real.log x := by ring
  calc |moebiusRecipSum x|
      ≤ (3 + Real.eulerMascheroniConstant) / Real.log x +
          |moebiusLogRecipSum x / Real.log x| := by
        calc |moebiusRecipSum x|
            = |(moebiusRecipSum x - moebiusLogRecipSum x / Real.log x) +
                moebiusLogRecipSum x / Real.log x| := by rw [← hsplit]
          _ ≤ |moebiusRecipSum x - moebiusLogRecipSum x / Real.log x| +
                |moebiusLogRecipSum x / Real.log x| := abs_add_le _ _
          _ ≤ (3 + Real.eulerMascheroniConstant) / Real.log x +
                |moebiusLogRecipSum x / Real.log x| := by
              linarith [abs_moebiusRecipSum_sub_div_log_le hx]
    _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt h1 h2
    _ = δ := add_halves δ

/-- Equivalence of the Euler–von Mangoldt limit $\lim_{x \to \infty} g(x) = 0$ and the
logarithmically weighted limit $\lim_{x \to \infty} f(x) / \log x = 0$. -/
theorem tendsto_moebiusRecipSum_nhds_zero_iff :
    Filter.Tendsto moebiusRecipSum Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun x : ℝ ↦ moebiusLogRecipSum x / Real.log x) Filter.atTop (nhds 0) :=
  ⟨tendsto_moebiusLogRecipSum_div_log_of_tendsto_moebiusRecipSum,
    tendsto_moebiusRecipSum_of_tendsto_moebiusLogRecipSum_div_log⟩

end Papers.arxiv_0803_3787
