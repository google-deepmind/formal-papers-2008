module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Landau, "New Proof of the Equation
   $\sum_{k=1}^\infty \frac{\mu(k)}{k}=0.$", arXiv:0803.3787 (v1),
   https://arxiv.org/abs/0803.3787v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0803_3787.ChebyshevEstimate
public import Papers.arxiv_0803_3787.PrimePowerDecomposition
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Euler–von Mangoldt Limit and Section 4 Mertens Function Asymptotic

Formalization under standard Lean axioms of the conclusion of Section 3 (the Euler–von Mangoldt
equation $\sum_{k=1}^\infty \frac{\mu(k)}{k} = 0$) and all of Section 4 (the Mertens function
$M(x) = \sum_{k=1}^{\lfloor x \rfloor} \mu(k)$ and $\lim_{x \to \infty} M(x) / x = 0$) of Edmund
Landau's 1899 Berlin dissertation (translated by Michael J. Coons, `arXiv:0803.3787v1`).

## Main declarations

- `Papers.arxiv_0803_3787.tendsto_moebiusLogRecipSum_div_log`: the logarithmically weighted
  limit $\lim_{x \to \infty} f(x) / \log x = 0$.
- `Papers.arxiv_0803_3787.tendsto_moebiusRecipSum_atTop`,
  `Papers.arxiv_0803_3787.tendsto_sum_Icc_floor_moebius_div_atTop`,
  `Papers.arxiv_0803_3787.tendsto_sum_Icc_moebius_div_atTop`,
  `Papers.arxiv_0803_3787.tendsto_sum_range_moebius_div_atTop`: real-cutoff, expanded floor, and
  integer partial-sum forms of $\sum_{k=1}^\infty \mu(k) / k = 0$.
- `Papers.arxiv_0803_3787.not_summable_moebius_div`: non-absolute (conditional) convergence of
  $\sum_{k=1}^\infty \mu(k) / k$, showing the sequence $k \mapsto \mu(k) / k$ is not unconditionally
  `Summable`.
- `Papers.arxiv_0803_3787.mertensSum` (with `Papers.arxiv_0803_3787.mertensSum_def`,
  `Papers.arxiv_0803_3787.mertensSum_of_lt_one`, `Papers.arxiv_0803_3787.mertensSum_zero`,
  `Papers.arxiv_0803_3787.mertensSum_one`, `Papers.arxiv_0803_3787.mertensSum_natCast`,
  `Papers.arxiv_0803_3787.mertensSum_floor`, `Papers.arxiv_0803_3787.mertensSum_two`,
  `Papers.arxiv_0803_3787.mertensSum_three`, `Papers.arxiv_0803_3787.mertensSum_six`):
  the Mertens function $M(x) = \sum_{k=1}^{\lfloor x \rfloor} \mu(k)$ and benchmark evaluations.
- `Papers.arxiv_0803_3787.mertensSum_natCast_sub_pred`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_natCast_sub_pred`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_eq_sum_mertensSum_diff`,
  `Papers.arxiv_0803_3787.mertensSum_eq_sum_moebiusRecipSum_diff`,
  `Papers.arxiv_0803_3787.mertensSum_eq_neg_sum_add_mul_floor`: first-difference formulas, von
  Mangoldt's identity $g(x) = \sum_{k=1}^{\lfloor x \rfloor} (M(k) - M(k - 1)) / k$, and Landau's
  direct Abel summation identity
  $M(x) = -\sum_{k=1}^{\lfloor x \rfloor - 1} g(k) + g(x) \lfloor x \rfloor$.
- `Papers.arxiv_0803_3787.abs_mertensSum_le_split`,
  `Papers.arxiv_0803_3787.abs_mertensSum_le`,
  `Papers.arxiv_0803_3787.abs_mertensSum_div_le`,
  `Papers.arxiv_0803_3787.abs_mertensSum_div_le_of_threshold`: split absolute-value and
  threshold estimates for $|M(x)|$ and $|M(x) / x|$.
- `Papers.arxiv_0803_3787.tendsto_mertensSum_div_atTop`,
  `Papers.arxiv_0803_3787.tendsto_mertensSum_natCast_div_atTop`: the Mertens asymptotic
  $\lim_{x \to \infty} M(x) / x = 0$ and its natural-number sequence form.

## Source correspondence

- `main.tex` lines 62, 148, 172, 239 (Eq. (5) and title equation
  $\sum_{k=1}^\infty \mu(k) / k = 0$): `tendsto_moebiusLogRecipSum_div_log`,
  `tendsto_moebiusRecipSum_atTop`, `tendsto_sum_Icc_floor_moebius_div_atTop`,
  `tendsto_sum_Icc_moebius_div_atTop`, `tendsto_sum_range_moebius_div_atTop`,
  `not_summable_moebius_div`.
- `main.tex` lines 243–244 (Section 4 definition of $M(x)$ and Abel
  summation identities): `mertensSum`, `mertensSum_natCast_sub_pred`,
  `moebiusRecipSum_natCast_sub_pred`, `moebiusRecipSum_eq_sum_mertensSum_diff`,
  `mertensSum_eq_sum_moebiusRecipSum_diff`, `mertensSum_eq_neg_sum_add_mul_floor`.
- `main.tex` lines 244–246 (Section 4 bounds and limit
  $\lim_{x \to \infty} M(x) / x = 0$): `abs_mertensSum_le_split`, `abs_mertensSum_le`,
  `abs_mertensSum_div_le`, `abs_mertensSum_div_le_of_threshold`, `tendsto_mertensSum_div_atTop`,
  `tendsto_mertensSum_natCast_div_atTop`.
-/

@[expose] public section

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_0803_3787

/-! ### Conclusion of Section 3: Euler–von Mangoldt Limit -/

/-- Logarithmic-weight form of the Euler–von Mangoldt limit:
$\lim_{x \to \infty} \frac{f(x)}{\log x} = 0$, where
$f(x) = \sum_{k=1}^{\lfloor x \rfloor} \frac{\mu(k) \log k}{k}$. -/
theorem tendsto_moebiusLogRecipSum_div_log :
    Filter.Tendsto (fun x : ℝ ↦ moebiusLogRecipSum x / Real.log x) Filter.atTop (nhds 0) :=
  tendsto_moebiusLogRecipSum_div_log_of_tendsto_primeMoebiusSum_div_log
    tendsto_primeMoebiusSum_div_log

/-- Real-cutoff Euler–von Mangoldt limit: $\lim_{x \to \infty} g(x) = 0$, where
$g(x) = \sum_{k=1}^{\lfloor x \rfloor} \frac{\mu(k)}{k}$. -/
theorem tendsto_moebiusRecipSum_atTop :
    Filter.Tendsto moebiusRecipSum Filter.atTop (nhds 0) :=
  tendsto_moebiusRecipSum_of_tendsto_moebiusLogRecipSum_div_log
    tendsto_moebiusLogRecipSum_div_log

/-- Expanded real-cutoff partial-sum form of the Euler–von Mangoldt limit:
$\lim_{x \to \infty} \sum_{k=1}^{\lfloor x \rfloor} \frac{\mu(k)}{k} = 0$. -/
theorem tendsto_sum_Icc_floor_moebius_div_atTop :
    Filter.Tendsto
      (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ))
      Filter.atTop (nhds 0) := by
  simpa only [← moebiusRecipSum_def] using tendsto_moebiusRecipSum_atTop

/-- Integer partial-sum form of $\sum_{k=1}^\infty \frac{\mu(k)}{k} = 0$:
$\lim_{N \to \infty} \sum_{k=1}^N \frac{\mu(k)}{k} = 0$. -/
theorem tendsto_sum_Icc_moebius_div_atTop :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ))
      Filter.atTop (nhds 0) := by
  have hcomp := tendsto_moebiusRecipSum_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, moebiusRecipSum_natCast] using hcomp

/-- Zero-indexed `Finset.range` partial-sum form of $\sum_{k=1}^\infty \frac{\mu(k)}{k} = 0$:
$\lim_{N \to \infty} \sum_{k=0}^{N - 1} \frac{\mu(k + 1)}{k + 1} = 0$. -/
theorem tendsto_sum_range_moebius_div_atTop :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, (ArithmeticFunction.moebius (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have heq :
      (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, (ArithmeticFunction.moebius (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) := by
    ext N
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j - 1, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro _ _
      rfl
  rw [heq]
  exact tendsto_sum_Icc_moebius_div_atTop

/-- Non-absolute convergence safeguard: the sequence $k \mapsto \mu(k) / k$ is not unconditionally
`Summable` over $\mathbb{N}$, confirming that $\sum_{k=1}^\infty \frac{\mu(k)}{k} = 0$ holds as a
conditional limit of ordered partial sums rather than an unconditional `tsum`. -/
theorem not_summable_moebius_div :
    ¬ Summable (fun k : ℕ ↦ (ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) := by
  refine fun h ↦ not_summable_one_div_on_primes ?_
  refine ((h.indicator {p | p.Prime}).neg).congr fun n ↦ ?_
  by_cases hn : n.Prime
  · simp [hn, ArithmeticFunction.moebius_apply_prime hn, neg_div]
  · simp [hn]

/-! ### Section 4: The Mertens Function $M(x)$ and Summation-by-Parts Identities -/

/-- The Mertens function $M(x) = \sum_{k=1}^{\lfloor x \rfloor} \mu(k)$ for real $x$ (evaluating to
$0$ when $x < 1$). -/
noncomputable def mertensSum (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ)

/-- Definitional unfolding of `mertensSum`. -/
theorem mertensSum_def (x : ℝ) :
    mertensSum x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ) :=
  rfl

/-- For $x < 1$, the Mertens function `mertensSum x` vanishes. -/
@[grind =]
theorem mertensSum_of_lt_one {x : ℝ} (hx : x < 1) : mertensSum x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [mertensSum, hfl]

@[simp, grind =]
theorem mertensSum_zero : mertensSum 0 = 0 :=
  mertensSum_of_lt_one zero_lt_one

@[simp, grind =]
theorem mertensSum_one : mertensSum 1 = 1 := by
  simp [mertensSum]

/-- Evaluation of `mertensSum` at a natural number $n$. -/
theorem mertensSum_natCast (n : ℕ) :
    mertensSum (n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) := by
  simp [mertensSum]

/-- `mertensSum` depends on $x$ only through its natural-number floor $\lfloor x \rfloor_+$. -/
theorem mertensSum_floor (x : ℝ) : mertensSum (⌊x⌋₊ : ℝ) = mertensSum x := by
  simp [mertensSum]

/-- Benchmark evaluation $M(2) = \mu(1) + \mu(2) = 1 - 1 = 0$. -/
theorem mertensSum_two : mertensSum 2 = 0 := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, mertensSum_natCast]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two]

/-- Benchmark evaluation $M(3) = \mu(1) + \mu(2) + \mu(3) = 1 - 1 - 1 = -1$. -/
theorem mertensSum_three : mertensSum 3 = -1 := by
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, mertensSum_natCast]
  have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]

/-- Benchmark evaluation
$M(6) = \mu(1) + \mu(2) + \mu(3) + \mu(4) + \mu(5) + \mu(6) = 1 - 1 - 1 + 0 - 1 + 1 = -1$. -/
theorem mertensSum_six : mertensSum 6 = -1 := by
  have h6 : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
  rw [h6, mertensSum_natCast]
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

/-- First-difference formula for the Mertens function: for every integer $k \ge 1$,
$M(k) - M(k - 1) = \mu(k)$. -/
theorem mertensSum_natCast_sub_pred {k : ℕ} (hk : 1 ≤ k) :
    mertensSum (k : ℝ) - mertensSum ((k : ℝ) - 1) = (ArithmeticFunction.moebius k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by
    push_cast
    ring
  rw [hsub, mertensSum_natCast (m + 1), mertensSum_natCast m,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
  ring

/-- First-difference formula for the partial Möbius reciprocal sum: for every integer $k \ge 1$,
$g(k) - g(k - 1) = \mu(k) / k$. -/
theorem moebiusRecipSum_natCast_sub_pred {k : ℕ} (hk : 1 ≤ k) :
    moebiusRecipSum (k : ℝ) - moebiusRecipSum ((k : ℝ) - 1) =
      (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by
    push_cast
    ring
  rw [hsub, moebiusRecipSum_natCast (m + 1), moebiusRecipSum_natCast m,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
  ring

/-- Von Mangoldt's summation-by-parts relation expressing $g(x)$ via first differences of $M$:
$g(x) = \sum_{k=1}^{\lfloor x \rfloor} (M(k) - M(k - 1)) \frac{1}{k}$ for all $x \in \mathbb{R}$. -/
theorem moebiusRecipSum_eq_sum_mertensSum_diff (x : ℝ) :
    moebiusRecipSum x =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (mertensSum (k : ℝ) - mertensSum ((k : ℝ) - 1)) * (1 / (k : ℝ)) := by
  rw [moebiusRecipSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [mertensSum_natCast_sub_pred hk.1, mul_one_div]

/-- Direct first-difference representation of the Mertens function via $g$:
$M(x) = \sum_{k=1}^{\lfloor x \rfloor} (g(k) - g(k - 1)) \cdot k$ for all $x \in \mathbb{R}$. -/
theorem mertensSum_eq_sum_moebiusRecipSum_diff (x : ℝ) :
    mertensSum x =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
        (moebiusRecipSum (k : ℝ) - moebiusRecipSum ((k : ℝ) - 1)) * (k : ℝ) := by
  rw [mertensSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [moebiusRecipSum_natCast_sub_pred hk.1, div_mul_cancel₀ _ hk_ne]

private lemma sum_Icc_moebiusRecipSum_diff_mul_natCast (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N,
        (moebiusRecipSum (k : ℝ) - moebiusRecipSum ((k : ℝ) - 1)) * (k : ℝ)) =
      -(∑ k ∈ Finset.Icc 1 (N - 1), moebiusRecipSum (k : ℝ)) +
        moebiusRecipSum (N : ℝ) * (N : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    rcases m with _ | m
    · simp
    · have hsub : (((m + 1 + 1 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have hsucc : m + 1 + 1 - 1 = m + 1 := by omega
      have hm1 : m + 1 - 1 = m := by omega
      have hsum :
          (∑ k ∈ Finset.Icc 1 (m + 1), moebiusRecipSum (k : ℝ)) =
            (∑ k ∈ Finset.Icc 1 m, moebiusRecipSum (k : ℝ)) +
              moebiusRecipSum ((m + 1 : ℕ) : ℝ) :=
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) (fun k ↦ moebiusRecipSum (k : ℝ))
      rw [hsub, hsucc, hm1, hsum]
      push_cast
      ring

/-- Abel summation identity for the Mertens function:
$M(x) = -\sum_{k=1}^{\lfloor x \rfloor - 1} g(k) + g(x) \lfloor x \rfloor$ for all
$x \in \mathbb{R}$. -/
theorem mertensSum_eq_neg_sum_add_mul_floor (x : ℝ) :
    mertensSum x =
      -(∑ k ∈ Finset.Icc 1 (⌊x⌋₊ - 1), moebiusRecipSum (k : ℝ)) +
        moebiusRecipSum x * (⌊x⌋₊ : ℝ) := by
  rw [mertensSum_eq_sum_moebiusRecipSum_diff x,
    sum_Icc_moebiusRecipSum_diff_mul_natCast ⌊x⌋₊, moebiusRecipSum_floor x]

/-! ### Section 4: Quantitative Bounds and Asymptotic $\lim_{x \to \infty} M(x) / x = 0$ -/

/-- Split absolute-value bound for the Mertens function: for $G \ge 1$ and $x \ge G$,
$|M(x)| \le \sum_{k=1}^{G-1} |g(k)| + \sum_{k=G}^{\lfloor x \rfloor - 1} |g(k)| + |g(x)| \cdot x$.
-/
theorem abs_mertensSum_le_split {x : ℝ} {G : ℕ} (hG : 1 ≤ G) (hx : (G : ℝ) ≤ x) :
    |mertensSum x| ≤
      (∑ k ∈ Finset.Icc 1 (G - 1), |moebiusRecipSum (k : ℝ)|) +
      (∑ k ∈ Finset.Icc G (⌊x⌋₊ - 1), |moebiusRecipSum (k : ℝ)|) +
      |moebiusRecipSum x| * x := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg G).trans hx
  have hG_fl : G ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr hx
  have hunion : Finset.Icc 1 (⌊x⌋₊ - 1) =
      Finset.Icc 1 (G - 1) ∪ Finset.Icc G (⌊x⌋₊ - 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (G - 1)) (Finset.Icc G (⌊x⌋₊ - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  have hsum_split :
      (∑ k ∈ Finset.Icc 1 (⌊x⌋₊ - 1), |moebiusRecipSum (k : ℝ)|) =
        (∑ k ∈ Finset.Icc 1 (G - 1), |moebiusRecipSum (k : ℝ)|) +
        (∑ k ∈ Finset.Icc G (⌊x⌋₊ - 1), |moebiusRecipSum (k : ℝ)|) := by
    rw [hunion, Finset.sum_union hdisj]
  have hfl_abs : |(⌊x⌋₊ : ℝ)| = (⌊x⌋₊ : ℝ) := abs_of_nonneg (Nat.cast_nonneg ⌊x⌋₊)
  calc |mertensSum x|
      = |-(∑ k ∈ Finset.Icc 1 (⌊x⌋₊ - 1), moebiusRecipSum (k : ℝ)) +
          moebiusRecipSum x * (⌊x⌋₊ : ℝ)| := by
        rw [mertensSum_eq_neg_sum_add_mul_floor x]
    _ ≤ |-(∑ k ∈ Finset.Icc 1 (⌊x⌋₊ - 1), moebiusRecipSum (k : ℝ))| +
          |moebiusRecipSum x * (⌊x⌋₊ : ℝ)| := abs_add_le _ _
    _ = |∑ k ∈ Finset.Icc 1 (⌊x⌋₊ - 1), moebiusRecipSum (k : ℝ)| +
          |moebiusRecipSum x| * (⌊x⌋₊ : ℝ) := by
        rw [abs_neg, abs_mul, hfl_abs]
    _ ≤ (∑ k ∈ Finset.Icc 1 (⌊x⌋₊ - 1), |moebiusRecipSum (k : ℝ)|) +
          |moebiusRecipSum x| * x := by
        refine add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_
        exact mul_le_mul_of_nonneg_left (Nat.floor_le hx0) (abs_nonneg _)
    _ = (∑ k ∈ Finset.Icc 1 (G - 1), |moebiusRecipSum (k : ℝ)|) +
          (∑ k ∈ Finset.Icc G (⌊x⌋₊ - 1), |moebiusRecipSum (k : ℝ)|) +
          |moebiusRecipSum x| * x := by
        rw [hsum_split]

/-- Quantitative bound on $|M(x)|$: if $\delta \ge 0$, $G \ge 1$, $|g(k)| \le \delta / 3$ for all
integers $k \ge G$, and $x \ge G$, then
$|M(x)| \le (G - 1) + \frac{\delta}{3} (\lfloor x \rfloor - G) + \frac{\delta}{3} x$. -/
theorem abs_mertensSum_le {x δ : ℝ} {G : ℕ} (hδ : 0 ≤ δ) (hG : 1 ≤ G)
    (hg : ∀ k : ℕ, G ≤ k → |moebiusRecipSum (k : ℝ)| ≤ δ / 3) (hx : (G : ℝ) ≤ x) :
    |mertensSum x| ≤ ((G : ℝ) - 1) + (δ / 3) * ((⌊x⌋₊ : ℝ) - (G : ℝ)) + (δ / 3) * x := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg G).trans hx
  have hG_fl : G ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr hx
  have hδ3 : 0 ≤ δ / 3 := div_nonneg hδ (by norm_num)
  have hhead : (∑ k ∈ Finset.Icc 1 (G - 1), |moebiusRecipSum (k : ℝ)|) ≤ (G : ℝ) - 1 := by
    calc (∑ k ∈ Finset.Icc 1 (G - 1), |moebiusRecipSum (k : ℝ)|)
        ≤ ∑ _k ∈ Finset.Icc 1 (G - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ abs_moebiusRecipSum_le_one (k : ℝ)
      _ = (G : ℝ) - 1 := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have hcard : G - 1 + 1 - 1 = G - 1 := by omega
          rw [hcard, Nat.cast_sub hG, Nat.cast_one]
  have htail :
      (∑ k ∈ Finset.Icc G (⌊x⌋₊ - 1), |moebiusRecipSum (k : ℝ)|) ≤
        (δ / 3) * ((⌊x⌋₊ : ℝ) - (G : ℝ)) := by
    have hcard_le : ((Finset.Icc G (⌊x⌋₊ - 1)).card : ℝ) ≤ (⌊x⌋₊ : ℝ) - (G : ℝ) := by
      simp only [Nat.card_Icc]
      have hcard_nat : ⌊x⌋₊ - 1 + 1 - G ≤ ⌊x⌋₊ - G := by omega
      have hsub : ((⌊x⌋₊ - G : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) - (G : ℝ) := Nat.cast_sub hG_fl
      exact (Nat.cast_le.mpr hcard_nat).trans_eq hsub
    calc (∑ k ∈ Finset.Icc G (⌊x⌋₊ - 1), |moebiusRecipSum (k : ℝ)|)
        ≤ ∑ _k ∈ Finset.Icc G (⌊x⌋₊ - 1), (δ / 3) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          exact hg k hk.1
      _ = (δ / 3) * ((Finset.Icc G (⌊x⌋₊ - 1)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (δ / 3) * ((⌊x⌋₊ : ℝ) - (G : ℝ)) := mul_le_mul_of_nonneg_left hcard_le hδ3
  have hlast : |moebiusRecipSum x| * x ≤ (δ / 3) * x := by
    have hg_x : |moebiusRecipSum x| ≤ δ / 3 := by
      rw [← moebiusRecipSum_floor x]
      exact hg ⌊x⌋₊ hG_fl
    exact mul_le_mul_of_nonneg_right hg_x hx0
  calc |mertensSum x|
      ≤ (∑ k ∈ Finset.Icc 1 (G - 1), |moebiusRecipSum (k : ℝ)|) +
          (∑ k ∈ Finset.Icc G (⌊x⌋₊ - 1), |moebiusRecipSum (k : ℝ)|) +
          |moebiusRecipSum x| * x := abs_mertensSum_le_split hG hx
    _ ≤ ((G : ℝ) - 1) + (δ / 3) * ((⌊x⌋₊ : ℝ) - (G : ℝ)) + (δ / 3) * x :=
        add_le_add (add_le_add hhead htail) hlast

/-- Quantitative bound on $|M(x) / x|$: if $\delta \ge 0$, $G \ge 1$, $|g(k)| \le \delta / 3$ for
all integers $k \ge G$, and $x \ge G$, then
$\left|\frac{M(x)}{x}\right| \le \frac{G - 1 - \frac{\delta}{3} G}{x} + \frac{2}{3} \delta$. -/
theorem abs_mertensSum_div_le {x δ : ℝ} {G : ℕ} (hδ : 0 ≤ δ) (hG : 1 ≤ G)
    (hg : ∀ k : ℕ, G ≤ k → |moebiusRecipSum (k : ℝ)| ≤ δ / 3) (hx : (G : ℝ) ≤ x) :
    |mertensSum x / x| ≤ ((G : ℝ) - 1 - (δ / 3) * (G : ℝ)) / x + (2 / 3) * δ := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast hG) hx
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hM : |mertensSum x| ≤ ((G : ℝ) - 1 - (δ / 3) * (G : ℝ)) + (2 / 3) * δ * x := by
    have h1 := abs_mertensSum_le hδ hG hg hx
    have h2 : (δ / 3) * ((⌊x⌋₊ : ℝ) - (G : ℝ)) ≤ (δ / 3) * (x - (G : ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hfl_le _) (by positivity)
    linarith
  rw [abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
  calc |mertensSum x|
      ≤ ((G : ℝ) - 1 - (δ / 3) * (G : ℝ)) + (2 / 3) * δ * x := hM
    _ = (((G : ℝ) - 1 - (δ / 3) * (G : ℝ)) / x + (2 / 3) * δ) * x := by
        field_simp

/-- Threshold estimate for $|M(x) / x|$: if $\delta > 0$, $G \ge 1$, $|g(k)| \le \delta / 3$ for all
integers $k \ge G$, $x \ge G$, and $x \ge \frac{G - 1 - \frac{\delta}{3} G}{\frac{\delta}{3}}$, then
$|M(x) / x| \le \delta$. -/
theorem abs_mertensSum_div_le_of_threshold {x δ : ℝ} {G : ℕ} (hδ : 0 < δ) (hG : 1 ≤ G)
    (hg : ∀ k : ℕ, G ≤ k → |moebiusRecipSum (k : ℝ)| ≤ δ / 3) (hxG : (G : ℝ) ≤ x)
    (hx_thresh : ((G : ℝ) - 1 - (δ / 3) * (G : ℝ)) / (δ / 3) ≤ x) :
    |mertensSum x / x| ≤ δ := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast hG) hxG
  have hδ3 : 0 < δ / 3 := by positivity
  have hmul : (G : ℝ) - 1 - (δ / 3) * (G : ℝ) ≤ x * (δ / 3) :=
    (div_le_iff₀ hδ3).mp hx_thresh
  have hquot : ((G : ℝ) - 1 - (δ / 3) * (G : ℝ)) / x ≤ δ / 3 :=
    (div_le_iff₀ hx_pos).mpr (by linarith)
  calc |mertensSum x / x|
      ≤ ((G : ℝ) - 1 - (δ / 3) * (G : ℝ)) / x + (2 / 3) * δ :=
        abs_mertensSum_div_le hδ.le hG hg hxG
    _ ≤ δ / 3 + (2 / 3) * δ := add_le_add hquot le_rfl
    _ = δ := by ring

/-- Asymptotic vanishing of the normalized Mertens function:
$\lim_{x \to \infty} \frac{M(x)}{x} = 0$. -/
theorem tendsto_mertensSum_div_atTop :
    Filter.Tendsto (fun x : ℝ ↦ mertensSum x / x) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε_pos
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε_pos
  have hδ_lt : δ < ε := half_lt_self hε_pos
  have hlim := (Metric.tendsto_nhds.mp tendsto_moebiusRecipSum_atTop) (δ / 3) (by positivity)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hlim
  let G : ℕ := max 1 (⌊x₀⌋₊ + 1)
  have hG : 1 ≤ G := Nat.le_max_left 1 _
  have hg : ∀ k : ℕ, G ≤ k → |moebiusRecipSum (k : ℝ)| ≤ δ / 3 := by
    intro k hk
    have hfl_le : ⌊x₀⌋₊ + 1 ≤ k := (Nat.le_max_right 1 _).trans hk
    have hx₀_lt : x₀ < (k : ℝ) :=
      (Nat.lt_floor_add_one x₀).trans_le (by exact_mod_cast hfl_le)
    have hdist := hx₀ (k : ℝ) hx₀_lt.le
    rw [Real.dist_eq, sub_zero] at hdist
    exact hdist.le
  let ξ : ℝ := max (G : ℝ) (((G : ℝ) - 1 - (δ / 3) * (G : ℝ)) / (δ / 3))
  filter_upwards [Filter.eventually_ge_atTop ξ] with x hx
  rw [Real.dist_eq, sub_zero]
  have hxG : (G : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx_thresh : ((G : ℝ) - 1 - (δ / 3) * (G : ℝ)) / (δ / 3) ≤ x :=
    (le_max_right _ _).trans hx
  exact (abs_mertensSum_div_le_of_threshold hδ hG hg hxG hx_thresh).trans_lt hδ_lt

/-- Natural-number sequence form of the Mertens asymptotic:
$\lim_{N \to \infty} \frac{1}{N} \sum_{k=1}^N \mu(k) = 0$. -/
theorem tendsto_mertensSum_natCast_div_atTop :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hcomp := tendsto_mertensSum_div_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, mertensSum_natCast] using hcomp

end Papers.arxiv_0803_3787
