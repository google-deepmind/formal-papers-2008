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
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_0803_3787.MoebiusSums
import Mathlib.Topology.MetricSpace.Basic

/-!
# Chebyshev Error Estimates, Abel Summation, and Prime-Weighted Möbius Limit

Formalization under standard Lean axioms of Section 3 of Edmund Landau's 1899 Berlin dissertation
(translated by Michael J. Coons, `arXiv:0803.3787v2`), proving that the prime-weighted Möbius sum
$h(x) = \sum_{p \le x} \frac{\log p}{p} g(x / p)$ satisfies $\lim_{x \to \infty} h(x) / \log x = 0$.

## Main declarations

- `Papers.arxiv_0803_3787.theta_natCast_sub_pred`,
  `Papers.arxiv_0803_3787.primeMoebiusSum_eq_sum_theta_diff`: first-difference formula for
  $\vartheta(\nu) - \vartheta(\nu - 1)$ and expression of $h(x)$ as a sum over $1 \le \nu \le x$.
- `Papers.arxiv_0803_3787.chebyshevRelError` (with
  `Papers.arxiv_0803_3787.chebyshevRelError_def`,
  `Papers.arxiv_0803_3787.chebyshevRelError_zero`,
  `Papers.arxiv_0803_3787.chebyshevRelError_one`,
  `Papers.arxiv_0803_3787.chebyshevRelError_of_nonpos`,
  `Papers.arxiv_0803_3787.chebyshevRelError_of_pos`,
  `Papers.arxiv_0803_3787.theta_eq_mul_one_add_chebyshevRelError`): the relative Chebyshev error
  $\varepsilon(x)$ satisfying $\vartheta(x) = x(1 + \varepsilon(x))$ for $x \ge 0$ with
  $\varepsilon(0) = 0$.
- `Papers.arxiv_0803_3787.neg_one_le_chebyshevRelError`,
  `Papers.arxiv_0803_3787.theta_lt_two_mul`,
  `Papers.arxiv_0803_3787.chebyshevRelError_lt_one`,
  `Papers.arxiv_0803_3787.abs_chebyshevRelError_le_one`,
  `Papers.arxiv_0803_3787.tendsto_chebyshevRelError_atTop`: lower bound $\varepsilon(x) \ge -1$,
  Mertens's upper bound $\vartheta(x) < 2x$ for $x > 0$, strict bound $\varepsilon(x) < 1$, uniform
  bound $|\varepsilon(x)| \le 1$, and Prime Number Theorem limit
  $\lim_{x \to \infty} \varepsilon(x) = 0$.
- `Papers.arxiv_0803_3787.primeMoebiusSum_sub_one_eq_sum_diff`,
  `Papers.arxiv_0803_3787.sum_chebyshevRelError_sub_mul_moebiusRecipSum`,
  `Papers.arxiv_0803_3787.sum_inv_mul_chebyshevRelError_pred_eq`,
  `Papers.arxiv_0803_3787.primeMoebiusSum_sub_one_eq_abel`: decomposition of $h(x) - 1$ via Gram's
  identity and summation by parts.
- `Papers.arxiv_0803_3787.sum_Icc_inv_le_log_add_one`,
  `Papers.arxiv_0803_3787.sum_Icc_pred_abs_moebiusRecipSum_diff_le`,
  `Papers.arxiv_0803_3787.sum_Icc_abs_moebiusRecipSum_diff_le_harmonic`,
  `Papers.arxiv_0803_3787.sum_Icc_tail_abs_moebiusRecipSum_diff_le`,
  `Papers.arxiv_0803_3787.abs_sum_chebyshevRelError_mul_diff_le_split`,
  `Papers.arxiv_0803_3787.abs_sum_chebyshevRelError_mul_diff_le`,
  `Papers.arxiv_0803_3787.abs_sum_inv_succ_mul_chebyshevRelError_mul_le`: harmonic upper bound
  $\sum_{k=1}^{\lfloor x \rfloor} 1/k \le \log x + 1$, telescoping total-variation bound for
  $g(x / \nu)$, and split estimates for the two sums in the Abel identity.
- `Papers.arxiv_0803_3787.abs_primeMoebiusSum_le`,
  `Papers.arxiv_0803_3787.not_linear_term_le_one_third_mul_log_at_half_threshold`,
  `Papers.arxiv_0803_3787.one_lt_of_exp_le`,
  `Papers.arxiv_0803_3787.linear_term_le_one_third_mul_log_of_exp_le`,
  `Papers.arxiv_0803_3787.abs_primeMoebiusSum_le_mul_log`,
  `Papers.arxiv_0803_3787.abs_primeMoebiusSum_div_log_le`,
  `Papers.arxiv_0803_3787.tendsto_primeMoebiusSum_div_log`: quantitative bound on $|h(x)|$,
  counterexample to the printed $\frac{1}{2}\delta$ threshold exponent, repaired $\frac{1}{3}\delta$
  threshold estimates giving $|h(x) / \log x| \le \delta$, and the main limit
  $\lim_{x \to \infty} h(x) / \log x = 0$.

## Source correspondence

- `main.tex` lines 194–198: `theta_natCast_sub_pred`,
  `primeMoebiusSum_eq_sum_theta_diff`.
- `main.tex` lines 200–206, Eqs. (9)–(11): `chebyshevRelError`,
  `theta_eq_mul_one_add_chebyshevRelError`, `neg_one_le_chebyshevRelError`, `theta_lt_two_mul`,
  `chebyshevRelError_lt_one`, `abs_chebyshevRelError_le_one`, `tendsto_chebyshevRelError_atTop`.
- `main.tex` lines 208–218, Eqs. (12)–(13):
  `primeMoebiusSum_sub_one_eq_sum_diff`, `sum_chebyshevRelError_sub_mul_moebiusRecipSum`,
  `sum_inv_mul_chebyshevRelError_pred_eq`, `primeMoebiusSum_sub_one_eq_abel`.
- `main.tex` lines 220–236, Eqs. (14)–(19):
  `abs_sum_chebyshevRelError_mul_diff_le_split`, `sum_Icc_pred_abs_moebiusRecipSum_diff_le`,
  `sum_Icc_abs_moebiusRecipSum_diff_le_harmonic`, `sum_Icc_inv_le_log_add_one`,
  `sum_Icc_tail_abs_moebiusRecipSum_diff_le`, `abs_sum_chebyshevRelError_mul_diff_le`,
  `abs_sum_inv_succ_mul_chebyshevRelError_mul_le`.
- `main.tex` lines 237–239, Eq. (20): `abs_primeMoebiusSum_le`,
  `not_linear_term_le_one_third_mul_log_at_half_threshold`, `one_lt_of_exp_le`,
  `linear_term_le_one_third_mul_log_of_exp_le`, `abs_primeMoebiusSum_le_mul_log`,
  `abs_primeMoebiusSum_div_log_le`, `tendsto_primeMoebiusSum_div_log`.

## Formalization Notes

- In `main.tex` line 237 (`arXiv:0803.3787v2`), the threshold for
  deducing $3G - 2 + \frac{2}{3}\delta \le \frac{1}{3}\delta \log x$ is printed with denominator
  $\frac{1}{2}\delta$ as $x \ge e^{(3G - 2 + \frac{2}{3}\delta) / (\frac{1}{2}\delta)}$ rather than
  $\frac{1}{3}\delta$. At $\delta = 3$, $G = 1$ (which satisfies $|\varepsilon(\nu)| \le \delta / 3$
  for every $\nu \ge G$), and $x = e^2$, the printed threshold holds with equality while
  $3G - 2 + \frac{2}{3}\delta = 3 > 2 = \frac{1}{3}\delta \log x$; see
  `Papers.arxiv_0803_3787.not_linear_term_le_one_third_mul_log_at_half_threshold`. Replacing the
  denominator by $\frac{1}{3}\delta$, i.e.
  $x \ge e^{(3G - 2 + \frac{2}{3}\delta) / (\frac{1}{3}\delta)}$, yields the intended inequality and
  subsequent limit without any other change; see
  `Papers.arxiv_0803_3787.linear_term_le_one_third_mul_log_of_exp_le` and
  `Papers.arxiv_0803_3787.abs_primeMoebiusSum_div_log_le`.
-/

@[expose] public section

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_0803_3787

/-! ### Section 3: First-Difference Formula for $\vartheta(\nu)$ and Reindexing of $h(x)$ -/

/-- For every positive integer $\nu \ge 1$, the first difference
$\vartheta(\nu) - \vartheta(\nu - 1)$ of Chebyshev's function equals $\log \nu$ when $\nu$ is prime
and $0$ otherwise. -/
theorem theta_natCast_sub_pred {ν : ℕ} (hν : 1 ≤ ν) :
    Chebyshev.theta (ν : ℝ) - Chebyshev.theta ((ν : ℝ) - 1) =
      if ν.Prime then Real.log (ν : ℝ) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν
  have hsub : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by
    push_cast
    ring
  rw [hsub, Chebyshev.theta_eq_sum_Icc ((m + 1 : ℕ) : ℝ), Chebyshev.theta_eq_sum_Icc (m : ℝ),
    Nat.floor_natCast, Nat.floor_natCast, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_Icc_succ_top (Nat.zero_le (m + 1))
      (fun p : ℕ ↦ if p.Prime then Real.log (p : ℝ) else 0)]
  ring

/-- Expression of the prime-weighted Möbius sum $h(x)$ over all integers
$1 \le \nu \le \lfloor x \rfloor$ via the first differences $\vartheta(\nu) - \vartheta(\nu - 1)$:
$h(x) = \sum_{\nu=1}^{\lfloor x \rfloor}
\frac{\vartheta(\nu) - \vartheta(\nu - 1)}{\nu} g(x / \nu)$. -/
theorem primeMoebiusSum_eq_sum_theta_diff (x : ℝ) :
    primeMoebiusSum x =
      ∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
        ((Chebyshev.theta (ν : ℝ) - Chebyshev.theta ((ν : ℝ) - 1)) / (ν : ℝ)) *
          moebiusRecipSum (x / (ν : ℝ)) := by
  rw [primeMoebiusSum_def]
  have hprimes : Nat.primesLE ⌊x⌋₊ = {ν ∈ Finset.Icc 1 ⌊x⌋₊ | ν.Prime} := by
    ext ν
    simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩⟩
  rw [hprimes, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [Finset.mem_Icc] at hν
  rw [theta_natCast_sub_pred hν.1]
  split_ifs <;> ring

/-! ### Section 3: Relative Chebyshev Error $\varepsilon(x)$ and Its Properties -/

/-- The relative Chebyshev error $\varepsilon(x)$, defined by
$\varepsilon(x) = \vartheta(x) / x - 1$ for $x > 0$ and $\varepsilon(x) = 0$ for $x \le 0$, so that
$\varepsilon(0) = 0$ and $\vartheta(x) = x(1 + \varepsilon(x))$ for every $x \ge 0$. -/
noncomputable def chebyshevRelError (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else Chebyshev.theta x / x - 1

/-- Definitional unfolding of `chebyshevRelError`. -/
theorem chebyshevRelError_def (x : ℝ) :
    chebyshevRelError x = if x ≤ 0 then 0 else Chebyshev.theta x / x - 1 :=
  rfl

/-- For $x \le 0$, `chebyshevRelError x` vanishes. -/
@[grind =]
theorem chebyshevRelError_of_nonpos {x : ℝ} (hx : x ≤ 0) : chebyshevRelError x = 0 := by
  simp [chebyshevRelError, hx]

/-- At $x = 0$, the relative Chebyshev error vanishes: $\varepsilon(0) = 0$. -/
@[simp, grind =]
theorem chebyshevRelError_zero : chebyshevRelError 0 = 0 :=
  chebyshevRelError_of_nonpos le_rfl

/-- For $x > 0$, $\varepsilon(x) = \vartheta(x) / x - 1$. -/
theorem chebyshevRelError_of_pos {x : ℝ} (hx : 0 < x) :
    chebyshevRelError x = Chebyshev.theta x / x - 1 := by
  have hnot : ¬ x ≤ 0 := not_le.mpr hx
  simp [chebyshevRelError, hnot]

/-- At $x = 1$, $\varepsilon(1) = -1$ since $\vartheta(1) = 0$. -/
@[simp, grind =]
theorem chebyshevRelError_one : chebyshevRelError 1 = -1 := by
  rw [chebyshevRelError_of_pos zero_lt_one]
  simp

/-- Multiplicative decomposition of Chebyshev's $\vartheta$-function: for every $x \ge 0$,
$\vartheta(x) = x (1 + \varepsilon(x))$. -/
theorem theta_eq_mul_one_add_chebyshevRelError {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.theta x = x * (1 + chebyshevRelError x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rw [chebyshevRelError_of_pos hx_pos]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    field_simp
    ring

/-- Since $\vartheta(x) \ge 0$, the relative Chebyshev error satisfies $\varepsilon(x) \ge -1$ for
every real $x$. -/
theorem neg_one_le_chebyshevRelError (x : ℝ) : -1 ≤ chebyshevRelError x := by
  by_cases hx : x ≤ 0
  · rw [chebyshevRelError_of_nonpos hx]
    norm_num
  · have hx_pos : 0 < x := not_le.mp hx
    rw [chebyshevRelError_of_pos hx_pos]
    have hdiv : 0 ≤ Chebyshev.theta x / x := div_nonneg (Chebyshev.theta_nonneg x) hx_pos.le
    linarith

private lemma log_four_lt_two : Real.log 4 < 2 := by
  have h2_lt_exp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h4_lt_exp2 : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 :=
          mul_lt_mul'' h2_lt_exp1 h2_lt_exp1 (by norm_num) (by norm_num)
      _ = Real.exp (1 + 1) := (Real.exp_add 1 1).symm
      _ = Real.exp 2 := by norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4_lt_exp2

/-- Mertens-type Chebyshev upper bound: for all $x > 0$, $\vartheta(x) < 2x$. -/
theorem theta_lt_two_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 2 * x := by
  calc Chebyshev.theta x
      ≤ Real.log 4 * x := Chebyshev.theta_le_log4_mul_x hx.le
    _ < 2 * x := mul_lt_mul_of_pos_right log_four_lt_two hx

/-- Strict upper bound $\varepsilon(x) < 1$ for every real $x$. -/
theorem chebyshevRelError_lt_one (x : ℝ) : chebyshevRelError x < 1 := by
  by_cases hx : x ≤ 0
  · rw [chebyshevRelError_of_nonpos hx]
    exact zero_lt_one
  · have hx_pos : 0 < x := not_le.mp hx
    rw [chebyshevRelError_of_pos hx_pos]
    have hdiv : Chebyshev.theta x / x < 2 := (div_lt_iff₀ hx_pos).mpr (theta_lt_two_mul hx_pos)
    linarith

/-- Uniform bound $|\varepsilon(x)| \le 1$ on the relative Chebyshev error for every real $x$. -/
theorem abs_chebyshevRelError_le_one (x : ℝ) : |chebyshevRelError x| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_chebyshevRelError x, (chebyshevRelError_lt_one x).le⟩

/-- Asymptotic vanishing $\lim_{x \to \infty} \varepsilon(x) = 0$ deduced from the Prime Number
Theorem $\lim_{x \to \infty} \vartheta(x) / x = 1$. -/
theorem tendsto_chebyshevRelError_atTop :
    Filter.Tendsto chebyshevRelError Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x - 1) Filter.atTop (nhds 0) := by
    simpa using tendsto_theta_div_atTop.sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  exact (chebyshevRelError_of_pos hx).symm

/-! ### Section 3: Decomposition of $h(x) - 1$ and Summation by Parts -/

/-- Decomposition of $h(x) - 1$ for $x \ge 1$ obtained by substituting
$\vartheta(\nu) = \nu (1 + \varepsilon(\nu))$ and applying Gram's identity
$\sum_{\nu=1}^{\lfloor x \rfloor} \frac{1}{\nu} g(x / \nu) = 1$. -/
theorem primeMoebiusSum_sub_one_eq_sum_diff {x : ℝ} (hx : 1 ≤ x) :
    primeMoebiusSum x - 1 =
      (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
        (chebyshevRelError (ν : ℝ) - chebyshevRelError ((ν - 1 : ℕ) : ℝ)) *
          moebiusRecipSum (x / (ν : ℝ))) +
      ∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
        (1 / (ν : ℝ)) * chebyshevRelError ((ν - 1 : ℕ) : ℝ) *
          moebiusRecipSum (x / (ν : ℝ)) := by
  rw [primeMoebiusSum_eq_sum_theta_diff x]
  have hterm : ∀ ν ∈ Finset.Icc 1 ⌊x⌋₊,
      ((Chebyshev.theta (ν : ℝ) - Chebyshev.theta ((ν : ℝ) - 1)) / (ν : ℝ)) *
          moebiusRecipSum (x / (ν : ℝ)) =
        (1 / (ν : ℝ)) * moebiusRecipSum (x / (ν : ℝ)) +
          ((chebyshevRelError (ν : ℝ) - chebyshevRelError ((ν - 1 : ℕ) : ℝ)) *
            moebiusRecipSum (x / (ν : ℝ)) +
          (1 / (ν : ℝ)) * chebyshevRelError ((ν - 1 : ℕ) : ℝ) *
            moebiusRecipSum (x / (ν : ℝ))) := by
    intro ν hν
    rw [Finset.mem_Icc] at hν
    have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν.1
    have hν_ne : (ν : ℝ) ≠ 0 := hν_pos.ne'
    have hpred : (ν : ℝ) - 1 = ((ν - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hν.1, Nat.cast_one]
    rw [hpred, theta_eq_mul_one_add_chebyshevRelError (Nat.cast_nonneg ν),
      theta_eq_mul_one_add_chebyshevRelError (Nat.cast_nonneg (ν - 1)), ← hpred]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_inv_mul_moebiusRecipSum_div hx]
  ring

private lemma sum_Icc_diff_mul_eq_sum_mul_diff (A B : ℕ → ℝ) (hA0 : A 0 = 0) (M : ℕ) :
    (∑ ν ∈ Finset.Icc 1 M, (A ν - A (ν - 1)) * B ν) =
      (∑ ν ∈ Finset.Icc 1 M, A ν * (B ν - B (ν + 1))) + A M * B (M + 1) := by
  induction M with
  | zero => simp [hA0]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Summation-by-parts identity for the first sum in $h(x) - 1$: since $x < \lfloor x \rfloor + 1$
forces $g(x / (\lfloor x \rfloor + 1)) = 0$,
$\sum_{\nu=1}^{\lfloor x \rfloor} (\varepsilon(\nu) - \varepsilon(\nu - 1)) g(x / \nu) =
\sum_{\nu=1}^{\lfloor x \rfloor} \varepsilon(\nu) (g(x / \nu) - g(x / (\nu + 1)))$ for every real
$x$. -/
theorem sum_chebyshevRelError_sub_mul_moebiusRecipSum (x : ℝ) :
    (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
      (chebyshevRelError (ν : ℝ) - chebyshevRelError ((ν - 1 : ℕ) : ℝ)) *
        moebiusRecipSum (x / (ν : ℝ))) =
      ∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
        chebyshevRelError (ν : ℝ) *
          (moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))) := by
  have hab := sum_Icc_diff_mul_eq_sum_mul_diff
    (fun ν ↦ chebyshevRelError (ν : ℝ))
    (fun ν ↦ moebiusRecipSum (x / (ν : ℝ)))
    (by simp) ⌊x⌋₊
  have hlt_one : x / ((⌊x⌋₊ + 1 : ℕ) : ℝ) < 1 := by
    have hden_pos : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_one hden_pos]
    exact_mod_cast Nat.lt_floor_add_one x
  have hboundary : moebiusRecipSum (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) = 0 :=
    moebiusRecipSum_of_lt_one hlt_one
  linarith [hab, mul_eq_zero_of_right (chebyshevRelError (⌊x⌋₊ : ℝ)) hboundary]

/-- Index shift in the second sum of $h(x) - 1$: shifting $\nu \mapsto \nu + 1$ and dropping the
$\nu = 0$ term via $\varepsilon(0) = 0$ transforms the sum over $1 \le \nu \le \lfloor x \rfloor$
into a sum over $1 \le \nu \le \lfloor x \rfloor - 1$. -/
theorem sum_inv_mul_chebyshevRelError_pred_eq (x : ℝ) :
    (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
      (1 / (ν : ℝ)) * chebyshevRelError ((ν - 1 : ℕ) : ℝ) *
        moebiusRecipSum (x / (ν : ℝ))) =
      ∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1),
        (1 / ((ν + 1 : ℕ) : ℝ)) * chebyshevRelError (ν : ℝ) *
          moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ)) := by
  rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | hpos
  · simp [h0]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
    · rw [← h1]
      simp
    · have hdrop : (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
          (1 / (ν : ℝ)) * chebyshevRelError ((ν - 1 : ℕ) : ℝ) *
            moebiusRecipSum (x / (ν : ℝ))) =
          ∑ ν ∈ Finset.Icc 2 ⌊x⌋₊,
            (1 / (ν : ℝ)) * chebyshevRelError ((ν - 1 : ℕ) : ℝ) *
              moebiusRecipSum (x / (ν : ℝ)) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro ν hν
          rw [Finset.mem_Icc] at hν ⊢
          omega
        · intro ν hν hnot
          rw [Finset.mem_Icc] at hν hnot
          have hν1 : ν = 1 := by omega
          subst hν1
          simp
      rw [hdrop]
      refine Finset.sum_bij (fun ν _ ↦ ν - 1) ?_ ?_ ?_ ?_
      · intro ν hν
        rw [Finset.mem_Icc] at hν ⊢
        omega
      · intro ν₁ hν₁ ν₂ hν₂ heq
        rw [Finset.mem_Icc] at hν₁ hν₂
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨j + 1, ?_, Nat.add_sub_cancel j 1⟩
        rw [Finset.mem_Icc]
        omega
      · intro ν hν
        rw [Finset.mem_Icc] at hν
        have hsub : ν - 1 + 1 = ν := by omega
        rw [hsub]

/-- Abel summation identity for $h(x) - 1$: for all $x \ge 1$,
$$h(x) - 1 = \sum_{\nu=1}^{\lfloor x \rfloor} \varepsilon(\nu)
  \left(g\!\left(\frac{x}{\nu}\right) - g\!\left(\frac{x}{\nu + 1}\right)\right) +
  \sum_{\nu=1}^{\lfloor x \rfloor - 1} \frac{1}{\nu + 1} \varepsilon(\nu)
  g\!\left(\frac{x}{\nu + 1}\right).$$ -/
theorem primeMoebiusSum_sub_one_eq_abel {x : ℝ} (hx : 1 ≤ x) :
    primeMoebiusSum x - 1 =
      (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
        chebyshevRelError (ν : ℝ) *
          (moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ)))) +
      ∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1),
        (1 / ((ν + 1 : ℕ) : ℝ)) * chebyshevRelError (ν : ℝ) *
          moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ)) := by
  rw [primeMoebiusSum_sub_one_eq_sum_diff hx, sum_chebyshevRelError_sub_mul_moebiusRecipSum x,
    sum_inv_mul_chebyshevRelError_pred_eq x]

/-! ### Section 3: Harmonic Inequality, Variation of $g(x / \nu)$, and Split Bounds -/

private lemma sum_Icc_inv_nat_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ))) ≤ Real.log (N : ℝ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1)]
    have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
    have hquot_pos : 0 < ((n + 1 : ℕ) : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) := div_pos hpos1 hpos2
    have hlog := Real.log_le_sub_one_of_pos hquot_pos
    rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
    have hstep : 1 / ((n + 1 + 1 : ℕ) : ℝ) ≤
        Real.log ((n + 1 + 1 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
      have hdiff : ((n + 1 : ℕ) : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) - 1 =
          -(1 / ((n + 1 + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      linarith
    linarith

/-- Elementary harmonic upper bound: for every $x \ge 1$,
$\sum_{k=1}^{\lfloor x \rfloor} \frac{1}{k} \le \log x + 1$. -/
theorem sum_Icc_inv_le_log_add_one {x : ℝ} (hx : 1 ≤ x) :
    (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (k : ℝ))) ≤ Real.log x + 1 := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hfl1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl1
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log hfl_pos (Nat.floor_le hx0)
  linarith [sum_Icc_inv_nat_le_log_add_one hfl1]

/-- Initial-segment variation bound: since $|g(y)| \le 1$ everywhere, for every real $x$ and integer
$G \ge 1$,
$\sum_{\nu=1}^{G - 1} \left|g\!\left(\frac{x}{\nu}\right) - g\!\left(\frac{x}{\nu + 1}\right)\right|
\le 2(G - 1)$. -/
theorem sum_Icc_pred_abs_moebiusRecipSum_diff_le (x : ℝ) {G : ℕ} (hG : 1 ≤ G) :
    (∑ ν ∈ Finset.Icc 1 (G - 1),
      |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|) ≤
      2 * ((G : ℝ) - 1) := by
  calc (∑ ν ∈ Finset.Icc 1 (G - 1),
        |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|)
      ≤ ∑ _ν ∈ Finset.Icc 1 (G - 1), (2 : ℝ) := by
        refine Finset.sum_le_sum fun ν _ ↦ ?_
        calc |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|
            ≤ |moebiusRecipSum (x / (ν : ℝ))| +
                |moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (abs_moebiusRecipSum_le_one _) (abs_moebiusRecipSum_le_one _)
          _ = 2 := by norm_num
    _ = 2 * ((G : ℝ) - 1) := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        rcases eq_or_lt_of_le hG with rfl | hG2
        · norm_num
        · have hcard : G - 1 + 1 - 1 = G - 1 := by omega
          rw [hcard, Nat.cast_sub hG, Nat.cast_one]
          ring

private lemma sum_Ioc_add_sum_Ioc (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ k ∈ Finset.Ioc a b, f k) + ∑ k ∈ Finset.Ioc b c, f k = ∑ k ∈ Finset.Ioc a c, f k := by
  classical
  have hdisj : Disjoint (Finset.Ioc a b) (Finset.Ioc b c) := by
    refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
    rw [Finset.mem_Ioc] at hk1 hk2
    omega
  have hunion : Finset.Ioc a b ∪ Finset.Ioc b c = Finset.Ioc a c := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma telescope_sum_Ioc {a : ℕ → ℕ} (ha : ∀ ν : ℕ, 1 ≤ ν → a (ν + 1) ≤ a ν)
    (f : ℕ → ℝ) (M : ℕ) :
    (∑ ν ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Ioc (a (ν + 1)) (a ν), f k) =
      ∑ k ∈ Finset.Ioc (a (M + 1)) (a 1), f k := by
  have ha1 : ∀ m : ℕ, 1 ≤ m → a m ≤ a 1 := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (ha (1 + d) (by omega)).trans ih
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, add_comm]
    exact sum_Ioc_add_sum_Ioc f (ha (m + 1) (by omega)) (ha1 (m + 1) (by omega))

/-- Full-range variation bound for $g(x / \nu)$: decomposing the disjoint half-open intervals
$(x / (\nu + 1), x / \nu]$ for $1 \le \nu \le \lfloor x \rfloor$ yields
$\sum_{\nu=1}^{\lfloor x \rfloor}
\left|g\!\left(\frac{x}{\nu}\right) - g\!\left(\frac{x}{\nu + 1}\right)\right| \le
\sum_{k=1}^{\lfloor x \rfloor} \frac{1}{k}$ for every real $x$. -/
theorem sum_Icc_abs_moebiusRecipSum_diff_le_harmonic (x : ℝ) :
    (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
      |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|) ≤
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (k : ℝ)) := by
  let a : ℕ → ℕ := fun ν ↦ ⌊x / (ν : ℝ)⌋₊
  have ha : ∀ ν : ℕ, 1 ≤ ν → a (ν + 1) ≤ a ν := by
    intro ν hν
    by_cases hx0 : 0 ≤ x
    · have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
      have hle : (ν : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.floor_mono (div_le_div_of_nonneg_left hx0 hν_pos hle)
    · push Not at hx0
      have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
      have hν1_pos : (0 : ℝ) < ((ν + 1 : ℕ) : ℝ) := by positivity
      have hfl1 : a (ν + 1) = 0 :=
        Nat.floor_eq_zero.mpr ((div_neg_of_neg_of_pos hx0 hν1_pos).trans zero_lt_one)
      rw [hfl1]
      exact Nat.zero_le _
  have hIoc_eq : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := by
    intro n
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdiff_Ioc : ∀ ν : ℕ, 1 ≤ ν →
      moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ioc (a (ν + 1)) (a ν), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) := by
    intro ν hν
    rw [moebiusRecipSum_def, moebiusRecipSum_def, hIoc_eq (a ν), hIoc_eq (a (ν + 1))]
    have hsplit := sum_Ioc_add_sum_Ioc
      (fun k : ℕ ↦ (ArithmeticFunction.moebius k : ℝ) / (k : ℝ))
      (Nat.zero_le (a (ν + 1))) (ha ν hν)
    linarith
  have ha1 : a 1 = ⌊x⌋₊ := by simp [a]
  have haM : a (⌊x⌋₊ + 1) = 0 := by
    have hden_pos : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    refine Nat.floor_eq_zero.mpr ?_
    rw [div_lt_one hden_pos]
    exact_mod_cast Nat.lt_floor_add_one x
  calc (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
        |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|)
      ≤ ∑ ν ∈ Finset.Icc 1 ⌊x⌋₊, ∑ k ∈ Finset.Ioc (a (ν + 1)) (a ν), (1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun ν hν ↦ ?_
        rw [Finset.mem_Icc] at hν
        rw [hdiff_Ioc ν hν.1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [Finset.mem_Ioc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk.1)
        rw [abs_div, abs_of_pos hk_pos]
        have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
        exact div_le_div_of_nonneg_right hmu hk_pos.le
    _ = ∑ k ∈ Finset.Ioc (a (⌊x⌋₊ + 1)) (a 1), (1 / (k : ℝ)) :=
        telescope_sum_Ioc ha (fun k ↦ 1 / (k : ℝ)) ⌊x⌋₊
    _ = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (k : ℝ)) := by
        rw [haM, ha1, ← hIoc_eq ⌊x⌋₊]

/-- Tail variation bound for $g(x / \nu)$: for every $x \ge 1$ and integer $G \ge 1$,
$\sum_{\nu=G}^{\lfloor x \rfloor}
\left|g\!\left(\frac{x}{\nu}\right) - g\!\left(\frac{x}{\nu + 1}\right)\right| \le \log x + 1$. -/
theorem sum_Icc_tail_abs_moebiusRecipSum_diff_le {x : ℝ} (hx : 1 ≤ x) {G : ℕ} (hG : 1 ≤ G) :
    (∑ ν ∈ Finset.Icc G ⌊x⌋₊,
      |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|) ≤
      Real.log x + 1 := by
  calc (∑ ν ∈ Finset.Icc G ⌊x⌋₊,
        |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|)
      ≤ ∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
          |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hG)
          fun _ _ _ ↦ abs_nonneg _
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (k : ℝ)) :=
        sum_Icc_abs_moebiusRecipSum_diff_le_harmonic x
    _ ≤ Real.log x + 1 := sum_Icc_inv_le_log_add_one hx

/-- Split upper bound on the first Abel sum using $|\varepsilon(\nu)| \le 1$ for
$1 \le \nu \le G - 1$ and $|\varepsilon(\nu)| \le \delta / 3$ for $\nu \ge G$. -/
theorem abs_sum_chebyshevRelError_mul_diff_le_split (x : ℝ) {δ : ℝ} {G : ℕ} (hG : 1 ≤ G)
    (hε : ∀ ν : ℕ, G ≤ ν → |chebyshevRelError (ν : ℝ)| ≤ δ / 3) :
    |∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
        chebyshevRelError (ν : ℝ) *
          (moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ)))| ≤
      (∑ ν ∈ Finset.Icc 1 (G - 1),
        |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|) +
      (δ / 3) * ∑ ν ∈ Finset.Icc G ⌊x⌋₊,
        |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))| := by
  let d : ℕ → ℝ := fun ν ↦
    |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|
  have hhead_sub : {ν ∈ Finset.Icc 1 ⌊x⌋₊ | ν < G} ⊆ Finset.Icc 1 (G - 1) := by
    intro ν hν
    simp only [Finset.mem_filter, Finset.mem_Icc] at hν ⊢
    omega
  have htail_eq : {ν ∈ Finset.Icc 1 ⌊x⌋₊ | ¬ ν < G} = Finset.Icc G ⌊x⌋₊ := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hG.trans h.1, h.2⟩, h.1⟩⟩
  calc |∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
          chebyshevRelError (ν : ℝ) *
            (moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ)))|
      ≤ ∑ ν ∈ Finset.Icc 1 ⌊x⌋₊, |chebyshevRelError (ν : ℝ)| * d ν := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
        rw [abs_mul]
    _ = (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊ with ν < G, |chebyshevRelError (ν : ℝ)| * d ν) +
          ∑ ν ∈ Finset.Icc 1 ⌊x⌋₊ with ¬ ν < G, |chebyshevRelError (ν : ℝ)| * d ν :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) (· < G) _).symm
    _ ≤ (∑ ν ∈ Finset.Icc 1 (G - 1), d ν) + (δ / 3) * ∑ ν ∈ Finset.Icc G ⌊x⌋₊, d ν := by
        refine add_le_add ?_ ?_
        · calc (∑ ν ∈ Finset.Icc 1 ⌊x⌋₊ with ν < G, |chebyshevRelError (ν : ℝ)| * d ν)
              ≤ ∑ ν ∈ Finset.Icc 1 ⌊x⌋₊ with ν < G, d ν := by
                refine Finset.sum_le_sum fun ν _ ↦ ?_
                simpa using mul_le_mul_of_nonneg_right (abs_chebyshevRelError_le_one (ν : ℝ))
                  (abs_nonneg _)
            _ ≤ ∑ ν ∈ Finset.Icc 1 (G - 1), d ν :=
                Finset.sum_le_sum_of_subset_of_nonneg hhead_sub fun _ _ _ ↦ abs_nonneg _
        · rw [htail_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun ν hν ↦ ?_
          rw [Finset.mem_Icc] at hν
          exact mul_le_mul_of_nonneg_right (hε ν hν.1) (abs_nonneg _)

/-- Combined upper bound on the first Abel sum: for $x \ge 1$, $\delta \ge 0$, and $G \ge 1$ with
$|\varepsilon(\nu)| \le \delta / 3$ for all $\nu \ge G$,
$$\left|\sum_{\nu=1}^{\lfloor x \rfloor} \varepsilon(\nu)
  \left(g\!\left(\frac{x}{\nu}\right) - g\!\left(\frac{x}{\nu + 1}\right)\right)\right| \le
  2(G - 1) + \frac{\delta}{3} (\log x + 1).$$ -/
theorem abs_sum_chebyshevRelError_mul_diff_le {x δ : ℝ} {G : ℕ}
    (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hG : 1 ≤ G)
    (hε : ∀ ν : ℕ, G ≤ ν → |chebyshevRelError (ν : ℝ)| ≤ δ / 3) :
    |∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
        chebyshevRelError (ν : ℝ) *
          (moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ)))| ≤
      2 * ((G : ℝ) - 1) + (δ / 3) * (Real.log x + 1) := by
  have hδ3 : 0 ≤ δ / 3 := div_nonneg hδ (by norm_num)
  calc |∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
          chebyshevRelError (ν : ℝ) *
            (moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ)))|
      ≤ (∑ ν ∈ Finset.Icc 1 (G - 1),
          |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|) +
        (δ / 3) * ∑ ν ∈ Finset.Icc G ⌊x⌋₊,
          |moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))| :=
        abs_sum_chebyshevRelError_mul_diff_le_split x hG hε
    _ ≤ 2 * ((G : ℝ) - 1) + (δ / 3) * (Real.log x + 1) :=
        add_le_add (sum_Icc_pred_abs_moebiusRecipSum_diff_le x hG)
          (mul_le_mul_of_nonneg_left (sum_Icc_tail_abs_moebiusRecipSum_diff_le hx hG) hδ3)

/-- Upper bound on the second Abel sum: for $x \ge 1$, $\delta \ge 0$, and $G \ge 1$ with
$|\varepsilon(\nu)| \le \delta / 3$ for all $\nu \ge G$,
$$\left|\sum_{\nu=1}^{\lfloor x \rfloor - 1} \frac{1}{\nu + 1} \varepsilon(\nu)
  g\!\left(\frac{x}{\nu + 1}\right)\right| \le (G - 1) + \frac{\delta}{3} (\log x + 1).$$ -/
theorem abs_sum_inv_succ_mul_chebyshevRelError_mul_le {x δ : ℝ} {G : ℕ}
    (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hG : 1 ≤ G)
    (hε : ∀ ν : ℕ, G ≤ ν → |chebyshevRelError (ν : ℝ)| ≤ δ / 3) :
    |∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1),
        (1 / ((ν + 1 : ℕ) : ℝ)) * chebyshevRelError (ν : ℝ) *
          moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))| ≤
      ((G : ℝ) - 1) + (δ / 3) * (Real.log x + 1) := by
  have hδ3 : 0 ≤ δ / 3 := div_nonneg hδ (by norm_num)
  have hhead_sub : {ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1) | ν < G} ⊆ Finset.Icc 1 (G - 1) := by
    intro ν hν
    simp only [Finset.mem_filter, Finset.mem_Icc] at hν ⊢
    omega
  have htail_sub : {ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1) | ¬ ν < G} ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro ν hν
    simp only [Finset.mem_filter, Finset.mem_Icc] at hν ⊢
    omega
  calc |∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1),
          (1 / ((ν + 1 : ℕ) : ℝ)) * chebyshevRelError (ν : ℝ) *
            moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))|
      ≤ ∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1),
          (1 / ((ν + 1 : ℕ) : ℝ)) * |chebyshevRelError (ν : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
        have hpos : (0 : ℝ) < ((ν + 1 : ℕ) : ℝ) := by positivity
        rw [abs_mul, abs_mul, abs_div, abs_one, abs_of_pos hpos]
        have hg : |moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))| ≤ 1 :=
          abs_moebiusRecipSum_le_one _
        simpa using mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1) with ν < G,
          (1 / ((ν + 1 : ℕ) : ℝ)) * |chebyshevRelError (ν : ℝ)|) +
        ∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1) with ¬ ν < G,
          (1 / ((ν + 1 : ℕ) : ℝ)) * |chebyshevRelError (ν : ℝ)| :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (⌊x⌋₊ - 1)) (· < G) _).symm
    _ ≤ ((G : ℝ) - 1) + (δ / 3) * (Real.log x + 1) := by
        refine add_le_add ?_ ?_
        · calc (∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1) with ν < G,
                (1 / ((ν + 1 : ℕ) : ℝ)) * |chebyshevRelError (ν : ℝ)|)
              ≤ ∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1) with ν < G, (1 : ℝ) := by
                refine Finset.sum_le_sum fun ν _ ↦ ?_
                have hden : (1 : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.le_add_left 1 ν
                have hinv : 1 / ((ν + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hden (by positivity)
                calc (1 / ((ν + 1 : ℕ) : ℝ)) * |chebyshevRelError (ν : ℝ)|
                    ≤ 1 * 1 := mul_le_mul hinv (abs_chebyshevRelError_le_one _) (abs_nonneg _)
                        zero_le_one
                  _ = 1 := mul_one 1
            _ ≤ ∑ _ν ∈ Finset.Icc 1 (G - 1), (1 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hhead_sub fun _ _ _ ↦ zero_le_one
            _ = (G : ℝ) - 1 := by
                simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
                rcases eq_or_lt_of_le hG with rfl | hG2
                · norm_num
                · have hcard : G - 1 + 1 - 1 = G - 1 := by omega
                  rw [hcard, Nat.cast_sub hG, Nat.cast_one]
        · calc (∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1) with ¬ ν < G,
                (1 / ((ν + 1 : ℕ) : ℝ)) * |chebyshevRelError (ν : ℝ)|)
              ≤ ∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1) with ¬ ν < G,
                  (δ / 3) * (1 / (ν : ℝ)) := by
                refine Finset.sum_le_sum fun ν hν ↦ ?_
                simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hν
                have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν.1.1
                have hle : (ν : ℝ) ≤ ((ν + 1 : ℕ) : ℝ) := by
                  push_cast
                  linarith
                have hinv : 1 / ((ν + 1 : ℕ) : ℝ) ≤ 1 / (ν : ℝ) :=
                  one_div_le_one_div_of_le hν_pos hle
                calc (1 / ((ν + 1 : ℕ) : ℝ)) * |chebyshevRelError (ν : ℝ)|
                    ≤ (1 / (ν : ℝ)) * (δ / 3) :=
                      mul_le_mul hinv (hε ν hν.2) (abs_nonneg _) (by positivity)
                  _ = (δ / 3) * (1 / (ν : ℝ)) := mul_comm _ _
            _ = (δ / 3) * ∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1) with ¬ ν < G, (1 / (ν : ℝ)) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (δ / 3) * ∑ ν ∈ Finset.Icc 1 ⌊x⌋₊, (1 / (ν : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ hδ3
                exact Finset.sum_le_sum_of_subset_of_nonneg htail_sub fun _ _ _ ↦ by positivity
            _ ≤ (δ / 3) * (Real.log x + 1) :=
                mul_le_mul_of_nonneg_left (sum_Icc_inv_le_log_add_one hx) hδ3

/-! ### Section 3: Quantitative Bound on $|h(x)|$, Threshold Counterexample, and Limit -/

/-- Quantitative linear-in-$\log x$ bound on $|h(x)|$: for $x \ge 1$, $\delta \ge 0$, and $G \ge 1$
satisfying $|\varepsilon(\nu)| \le \delta / 3$ for all $\nu \ge G$,
$|h(x)| \le 3G - 2 + \frac{2}{3}\delta + \frac{2}{3}\delta \log x$. -/
theorem abs_primeMoebiusSum_le {x δ : ℝ} {G : ℕ}
    (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hG : 1 ≤ G)
    (hε : ∀ ν : ℕ, G ≤ ν → |chebyshevRelError (ν : ℝ)| ≤ δ / 3) :
    |primeMoebiusSum x| ≤
      3 * (G : ℝ) - 2 + (2 / 3) * δ + (2 / 3) * δ * Real.log x := by
  let S₁ := ∑ ν ∈ Finset.Icc 1 ⌊x⌋₊,
    chebyshevRelError (ν : ℝ) *
      (moebiusRecipSum (x / (ν : ℝ)) - moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ)))
  let S₂ := ∑ ν ∈ Finset.Icc 1 (⌊x⌋₊ - 1),
    (1 / ((ν + 1 : ℕ) : ℝ)) * chebyshevRelError (ν : ℝ) *
      moebiusRecipSum (x / ((ν + 1 : ℕ) : ℝ))
  have habel : primeMoebiusSum x = 1 + (S₁ + S₂) := by
    linarith [primeMoebiusSum_sub_one_eq_abel hx]
  have hS₁ : |S₁| ≤ 2 * ((G : ℝ) - 1) + (δ / 3) * (Real.log x + 1) :=
    abs_sum_chebyshevRelError_mul_diff_le hx hδ hG hε
  have hS₂ : |S₂| ≤ ((G : ℝ) - 1) + (δ / 3) * (Real.log x + 1) :=
    abs_sum_inv_succ_mul_chebyshevRelError_mul_le hx hδ hG hε
  calc |primeMoebiusSum x|
      = |1 + (S₁ + S₂)| := by rw [habel]
    _ ≤ |(1 : ℝ)| + |S₁ + S₂| := abs_add_le _ _
    _ ≤ 1 + (|S₁| + |S₂|) := by
        rw [abs_one]
        linarith [abs_add_le S₁ S₂]
    _ ≤ 3 * (G : ℝ) - 2 + (2 / 3) * δ + (2 / 3) * δ * Real.log x := by linarith

/-- Counterexample showing that the threshold
$x \ge e^{(3G - 2 + \frac{2}{3}\delta)/(\frac{1}{2}\delta)}$ with denominator $\frac{1}{2}\delta$
does not imply $3G - 2 + \frac{2}{3}\delta \le \frac{1}{3}\delta \log x$, even when $\delta > 0$,
$G \ge 1$, $x > 1$, and $|\varepsilon(\nu)| \le \delta / 3$ holds for every $\nu \ge G$: taking
$\delta = 3$, $G = 1$, and $x = e^2$ gives
$3G - 2 + \frac{2}{3}\delta = 3 > 2 = \frac{1}{3}\delta \log x$. -/
theorem not_linear_term_le_one_third_mul_log_at_half_threshold :
    ∃ (δ : ℝ) (G : ℕ) (x : ℝ),
      0 < δ ∧ 1 ≤ G ∧ 1 < x ∧
      (∀ ν : ℕ, G ≤ ν → |chebyshevRelError (ν : ℝ)| ≤ δ / 3) ∧
      Real.exp ((3 * (G : ℝ) - 2 + (2 / 3) * δ) / ((1 / 2) * δ)) ≤ x ∧
      ¬ (3 * (G : ℝ) - 2 + (2 / 3) * δ ≤ (1 / 3) * δ * Real.log x) := by
  refine ⟨3, 1, Real.exp 2, by norm_num, le_rfl, Real.one_lt_exp_iff.mpr (by norm_num), ?_, ?_, ?_⟩
  · intro ν _
    simpa using abs_chebyshevRelError_le_one (ν : ℝ)
  · have hexp_arg : (3 * ((1 : ℕ) : ℝ) - 2 + (2 / 3) * (3 : ℝ)) / ((1 / 2) * (3 : ℝ)) = 2 := by
      norm_num
    rw [hexp_arg]
  · rw [Real.log_exp]
    norm_num

/-- For $\delta > 0$ and $G \ge 1$, any real $x$ satisfying the repaired threshold
$x \ge e^{(3G - 2 + \frac{2}{3}\delta)/(\frac{1}{3}\delta)}$ strictly exceeds $1$. -/
theorem one_lt_of_exp_le {x δ : ℝ} {G : ℕ} (hδ : 0 < δ) (hG : 1 ≤ G)
    (hx : Real.exp ((3 * (G : ℝ) - 2 + (2 / 3) * δ) / ((1 / 3) * δ)) ≤ x) :
    1 < x := by
  have hG_real : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have hnum_pos : 0 < 3 * (G : ℝ) - 2 + (2 / 3) * δ := by linarith
  have hden_pos : 0 < (1 / 3) * δ := by positivity
  have hexp_gt : 1 < Real.exp ((3 * (G : ℝ) - 2 + (2 / 3) * δ) / ((1 / 3) * δ)) :=
    Real.one_lt_exp_iff.mpr (div_pos hnum_pos hden_pos)
  exact hexp_gt.trans_le hx

/-- Repaired exponential threshold inequality: for $\delta > 0$ and any $G \in \mathbb{N}$,
if $x \ge e^{(3G - 2 + \frac{2}{3}\delta)/(\frac{1}{3}\delta)}$, then
$3G - 2 + \frac{2}{3}\delta \le \frac{1}{3}\delta \log x$. -/
theorem linear_term_le_one_third_mul_log_of_exp_le {x δ : ℝ} {G : ℕ} (hδ : 0 < δ)
    (hx : Real.exp ((3 * (G : ℝ) - 2 + (2 / 3) * δ) / ((1 / 3) * δ)) ≤ x) :
    3 * (G : ℝ) - 2 + (2 / 3) * δ ≤ (1 / 3) * δ * Real.log x := by
  have hlog_le : (3 * (G : ℝ) - 2 + (2 / 3) * δ) / ((1 / 3) * δ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h
  have hden_pos : 0 < (1 / 3) * δ := by positivity
  have hmul := (div_le_iff₀ hden_pos).mp hlog_le
  linarith

/-- Under $\delta > 0$, $G \ge 1$, $|\varepsilon(\nu)| \le \delta / 3$ for all $\nu \ge G$, and the
repaired threshold $x \ge e^{(3G - 2 + \frac{2}{3}\delta)/(\frac{1}{3}\delta)}$, the prime-weighted
Möbius sum satisfies $|h(x)| \le \delta \log x$. -/
theorem abs_primeMoebiusSum_le_mul_log {x δ : ℝ} {G : ℕ}
    (hδ : 0 < δ) (hG : 1 ≤ G)
    (hε : ∀ ν : ℕ, G ≤ ν → |chebyshevRelError (ν : ℝ)| ≤ δ / 3)
    (hx : Real.exp ((3 * (G : ℝ) - 2 + (2 / 3) * δ) / ((1 / 3) * δ)) ≤ x) :
    |primeMoebiusSum x| ≤ δ * Real.log x := by
  have hx1 : 1 < x := one_lt_of_exp_le hδ hG hx
  have hmain := abs_primeMoebiusSum_le hx1.le hδ.le hG hε
  have hlin := linear_term_le_one_third_mul_log_of_exp_le hδ hx
  linarith

/-- Divided quantitative estimate: under $\delta > 0$, $G \ge 1$,
$|\varepsilon(\nu)| \le \delta / 3$ for all $\nu \ge G$, and
$x \ge e^{(3G - 2 + \frac{2}{3}\delta)/(\frac{1}{3}\delta)}$, one has
$\left|\frac{h(x)}{\log x}\right| \le \delta$. -/
theorem abs_primeMoebiusSum_div_log_le {x δ : ℝ} {G : ℕ}
    (hδ : 0 < δ) (hG : 1 ≤ G)
    (hε : ∀ ν : ℕ, G ≤ ν → |chebyshevRelError (ν : ℝ)| ≤ δ / 3)
    (hx : Real.exp ((3 * (G : ℝ) - 2 + (2 / 3) * δ) / ((1 / 3) * δ)) ≤ x) :
    |primeMoebiusSum x / Real.log x| ≤ δ := by
  have hx1 : 1 < x := one_lt_of_exp_le hδ hG hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  rw [abs_div, abs_of_pos hlog_pos, div_le_iff₀ hlog_pos]
  exact abs_primeMoebiusSum_le_mul_log hδ hG hε hx

/-- Asymptotic vanishing of the logarithmically normalized prime-weighted Möbius sum:
$\lim_{x \to \infty} \frac{h(x)}{\log x} = 0$. -/
theorem tendsto_primeMoebiusSum_div_log :
    Filter.Tendsto (fun x : ℝ ↦ primeMoebiusSum x / Real.log x) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε_pos
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε_pos
  have hδ_lt : δ < ε := half_lt_self hε_pos
  have hlim := (Metric.tendsto_nhds.mp tendsto_chebyshevRelError_atTop) (δ / 3) (by positivity)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hlim
  let G : ℕ := max 1 (⌊x₀⌋₊ + 1)
  have hG : 1 ≤ G := Nat.le_max_left 1 _
  have hG_err : ∀ ν : ℕ, G ≤ ν → |chebyshevRelError (ν : ℝ)| ≤ δ / 3 := by
    intro ν hν
    have hfl_le : ⌊x₀⌋₊ + 1 ≤ ν := (Nat.le_max_right 1 _).trans hν
    have hx₀_lt : x₀ < (ν : ℝ) :=
      (Nat.lt_floor_add_one x₀).trans_le (by exact_mod_cast hfl_le)
    have hdist := hx₀ (ν : ℝ) hx₀_lt.le
    rw [Real.dist_eq, sub_zero] at hdist
    exact hdist.le
  let ξ : ℝ := Real.exp ((3 * (G : ℝ) - 2 + (2 / 3) * δ) / ((1 / 3) * δ))
  filter_upwards [Filter.eventually_ge_atTop ξ] with x hx
  rw [Real.dist_eq, sub_zero]
  exact (abs_primeMoebiusSum_div_log_le hδ hG hG_err hx).trans_lt hδ_lt

end Papers.arxiv_0803_3787
