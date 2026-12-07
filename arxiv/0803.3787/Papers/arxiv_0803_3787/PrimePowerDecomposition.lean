module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Landau, "New Proof of the Equation
   $\sum_{k=1}^\infty \frac{\mu(k)}{k}=0.$", arXiv:0803.3787 (v2),
   https://arxiv.org/abs/0803.3787v2. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_0803_3787.MoebiusSums
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Prime-Power Decomposition of the Logarithmically Weighted Möbius Sum

Formalization under standard Lean axioms of Section 2 of Edmund Landau's 1899 Berlin
dissertation (translated by Michael J. Coons, `arXiv:0803.3787v2`).

By expanding $\log k = \sum_{p \mid k} \log p$ for squarefree $k$ in the logarithmically weighted
Möbius reciprocal sum $f(x) = \sum_{k=1}^{\lfloor x \rfloor} \frac{\mu(k) \log k}{k}$ and applying
von Mangoldt's prime-power series representation for the coefficient of $\log p$, Landau splits
$f(x)$ into the leading prime sum $-h(x) = -\sum_{p \le x} \frac{\log p}{p} g(x / p)$ and a
higher-prime-power remainder whose absolute value is uniformly bounded by
$2 \sum_{\nu=1}^\infty \frac{\log \nu}{\nu^2}$. Dividing by $\log x$ reduces the Euler–von Mangoldt
limit $\lim_{x \to \infty} g(x) = 0$ to $\lim_{x \to \infty} h(x) / \log x = 0$.

## Main declarations

- `Papers.arxiv_0803_3787.primeLogCoeff` (with `Papers.arxiv_0803_3787.primeLogCoeff_def`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_div_pow_eq_zero_of_lt`,
  `Papers.arxiv_0803_3787.moebiusRecipSum_div_pow_eq_zero_of_log_div_log_lt`,
  `Papers.arxiv_0803_3787.summable_primeLogCoeff_term`,
  `Papers.arxiv_0803_3787.primeLogCoeff_eq_neg_sum_Icc`,
  `Papers.arxiv_0803_3787.primeLogCoeff_of_lt`,
  `Papers.arxiv_0803_3787.primeLogCoeff_zero`,
  `Papers.arxiv_0803_3787.primeLogCoeff_self`,
  `Papers.arxiv_0803_3787.primeLogCoeff_eq_sum_dvd`):
  the prime-power Möbius coefficient
  $F(p, x) = -\sum_{m=1}^\infty \frac{1}{p^m} g(x / p^m)$, its finite support and finite-sum
  representation up to $\lfloor \log_p \lfloor x \rfloor \rfloor$, and its identification with
  $\sum_{1 \le k \le x,\, p \mid k} \mu(k) / k$ for prime $p$.
- `Papers.arxiv_0803_3787.moebiusLogRecipSum_eq_sum_primesLE_primeLogCoeff`:
  the prime-factor decomposition $f(x) = \sum_{p \le x} F(p, x) \log p$.
- `Papers.arxiv_0803_3787.primeHigherPowerMoebiusSum` (with
  `Papers.arxiv_0803_3787.primeHigherPowerMoebiusSum_def`,
  `Papers.arxiv_0803_3787.primeHigherPowerMoebiusSum_of_lt_four`,
  `Papers.arxiv_0803_3787.primeHigherPowerMoebiusSum_zero`,
  `Papers.arxiv_0803_3787.primeHigherPowerMoebiusSum_one`,
  `Papers.arxiv_0803_3787.primeHigherPowerMoebiusSum_eq_sum_Icc`):
  the higher-prime-power Möbius remainder
  $\sum_{p \le x} \log p \sum_{m=2}^\infty \frac{1}{p^m} g(x / p^m)$.
- `Papers.arxiv_0803_3787.moebiusLogRecipSum_eq_neg_primeMoebiusSum_sub`:
  the decomposition $f(x) = -h(x) - \sum_{p \le x} \log p \sum_{m=2}^\infty \frac{g(x/p^m)}{p^m}$.
- `Papers.arxiv_0803_3787.summable_log_div_sq`,
  `Papers.arxiv_0803_3787.abs_primeHigherPowerMoebiusSum_le_two_mul_sum_primesLE`,
  `Papers.arxiv_0803_3787.abs_primeHigherPowerMoebiusSum_lt_two_mul_tsum`,
  `Papers.arxiv_0803_3787.tendsto_primeHigherPowerMoebiusSum_div_log`:
  convergence of $\sum_{\nu=1}^\infty \frac{\log \nu}{\nu^2}$, the uniform bounds
  $\le 2 \sum_{p \le x} \frac{\log p}{p^2} < 2 \sum_{\nu=1}^\infty \frac{\log \nu}{\nu^2}$ on the
  higher-prime-power remainder, and vanishing of its quotient by $\log x$ as $x \to \infty$.
- `Papers.arxiv_0803_3787.moebiusLogRecipSum_add_primeMoebiusSum`,
  `Papers.arxiv_0803_3787.moebiusLogRecipSum_add_primeMoebiusSum_div_log`,
  `Papers.arxiv_0803_3787.tendsto_moebiusLogRecipSum_div_log_of_tendsto_primeMoebiusSum_div_log`,
  `Papers.arxiv_0803_3787.tendsto_moebiusLogRecipSum_div_log_iff_primeMoebiusSum`,
  `Papers.arxiv_0803_3787.tendsto_moebiusRecipSum_of_tendsto_primeMoebiusSum_div_log`,
  `Papers.arxiv_0803_3787.tendsto_moebiusRecipSum_iff_primeMoebiusSum_div_log`:
  reduction of $\lim_{x \to \infty} f(x) / \log x = 0$ and $\lim_{x \to \infty} g(x) = 0$ to
  $\lim_{x \to \infty} h(x) / \log x = 0$.

## Source correspondence

- `main.tex` line 178 ($F(p, x)$, finite support, and Eq. (7)):
  `primeLogCoeff`, `moebiusRecipSum_div_pow_eq_zero_of_lt`,
  `moebiusRecipSum_div_pow_eq_zero_of_log_div_log_lt`, `summable_primeLogCoeff_term`,
  `primeLogCoeff_eq_neg_sum_Icc`, `primeLogCoeff_eq_sum_dvd`,
  `moebiusLogRecipSum_eq_sum_primesLE_primeLogCoeff`, `primeHigherPowerMoebiusSum`,
  `moebiusLogRecipSum_eq_neg_primeMoebiusSum_sub`.
- `main.tex` lines 180–186 (higher-prime-power bound and limit):
  `summable_log_div_sq`, `abs_primeHigherPowerMoebiusSum_le_two_mul_sum_primesLE`,
  `abs_primeHigherPowerMoebiusSum_lt_two_mul_tsum`, `tendsto_primeHigherPowerMoebiusSum_div_log`.
- `main.tex` lines 188–190 (reduction to $h(x) / \log x \to 0$):
  `moebiusLogRecipSum_add_primeMoebiusSum`, `moebiusLogRecipSum_add_primeMoebiusSum_div_log`,
  `tendsto_moebiusLogRecipSum_div_log_of_tendsto_primeMoebiusSum_div_log`,
  `tendsto_moebiusLogRecipSum_div_log_iff_primeMoebiusSum`,
  `tendsto_moebiusRecipSum_of_tendsto_primeMoebiusSum_div_log`,
  `tendsto_moebiusRecipSum_iff_primeMoebiusSum_div_log`.
-/

@[expose] public section

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_0803_3787

/-! ### Prime-Power Coefficient $F(p, x)$ and Finite-Sum Representation -/

/-- The prime-power Möbius coefficient
$F(p, x) = -\sum_{m=1}^\infty \frac{1}{p^m} g\!\left(\frac{x}{p^m}\right)$, indexed over
$i \in \mathbb{N}$ with exponent $m = i + 1$. -/
noncomputable def primeLogCoeff (p : ℕ) (x : ℝ) : ℝ :=
  -(∑' i : ℕ, (1 / ((p : ℝ) ^ (i + 1))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 1))))

/-- Definitional unfolding of `primeLogCoeff`. -/
theorem primeLogCoeff_def (p : ℕ) (x : ℝ) :
    primeLogCoeff p x =
      -(∑' i : ℕ, (1 / ((p : ℝ) ^ (i + 1))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 1)))) :=
  rfl

/-- Whenever $p \ge 1$ and $x < p^m$, the partial Möbius reciprocal sum $g(x / p^m)$ vanishes. -/
theorem moebiusRecipSum_div_pow_eq_zero_of_lt {p m : ℕ} {x : ℝ} (hp : 1 ≤ p)
    (hx : x < (p : ℝ) ^ m) :
    moebiusRecipSum (x / ((p : ℝ) ^ m)) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
  exact moebiusRecipSum_of_lt_one ((div_lt_one hpow_pos).mpr hx)

/-- Logarithmic vanishing criterion: for $p \ge 2$, $x > 0$, and $m > \frac{\log x}{\log p}$, the
partial Möbius reciprocal sum $g(x / p^m)$ vanishes. -/
theorem moebiusRecipSum_div_pow_eq_zero_of_log_div_log_lt {p m : ℕ} {x : ℝ} (hp : 2 ≤ p)
    (hx : 0 < x) (hm : Real.log x / Real.log (p : ℝ) < (m : ℝ)) :
    moebiusRecipSum (x / ((p : ℝ) ^ m)) = 0 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlt_log : Real.log x < Real.log ((p : ℝ) ^ m) := by
    rw [Real.log_pow]
    exact (div_lt_iff₀ hlogp).mp hm
  have hlt : x < (p : ℝ) ^ m :=
    (Real.log_lt_log_iff hx (pow_pos (zero_lt_one.trans hp1) m)).mp hlt_log
  exact moebiusRecipSum_div_pow_eq_zero_of_lt (by omega) hlt

private lemma lt_pow_of_log_floor_lt {p m : ℕ} {x : ℝ} (hp : 2 ≤ p)
    (hm : Nat.log p ⌊x⌋₊ < m) :
    x < (p : ℝ) ^ m := by
  have hfl_lt : ⌊x⌋₊ < p ^ m := Nat.lt_pow_of_log_lt (by omega) hm
  by_contra hge
  push Not at hge
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hx0 : 0 ≤ x := (pow_pos hp_pos m).le.trans hge
  have hpow_le : p ^ m ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hge)
  omega

/-- For $p \ge 2$ and any real $x$, the defining series of `primeLogCoeff p x` has finite support
and is therefore summable. -/
theorem summable_primeLogCoeff_term {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    Summable (fun i : ℕ ↦
      (1 / ((p : ℝ) ^ (i + 1))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 1)))) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Nat.log p ⌊x⌋₊)) fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  have hlt : x < (p : ℝ) ^ (i + 1) := lt_pow_of_log_floor_lt hp (by omega)
  rw [moebiusRecipSum_div_pow_eq_zero_of_lt (by omega) hlt, mul_zero]

/-- Finite-sum representation of `primeLogCoeff`: for $p \ge 2$ and any real $x$,
$F(p, x) = -\sum_{m=1}^{\lfloor \log_p \lfloor x \rfloor \rfloor} \frac{1}{p^m} g(x / p^m)$. -/
theorem primeLogCoeff_eq_neg_sum_Icc {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    primeLogCoeff p x =
      -(∑ m ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊),
        (1 / ((p : ℝ) ^ m)) * moebiusRecipSum (x / ((p : ℝ) ^ m))) := by
  rw [primeLogCoeff_def]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (Nat.log p ⌊x⌋₊))]
  · refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨m - 1, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro _ _
      rfl
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    have hlt : x < (p : ℝ) ^ (i + 1) := lt_pow_of_log_floor_lt hp (by omega)
    rw [moebiusRecipSum_div_pow_eq_zero_of_lt (by omega) hlt, mul_zero]

/-- For $p \ge 1$ and $x < p$, the prime-power coefficient `primeLogCoeff p x` vanishes. -/
@[grind =]
theorem primeLogCoeff_of_lt {p : ℕ} {x : ℝ} (hp : 1 ≤ p) (hx : x < (p : ℝ)) :
    primeLogCoeff p x = 0 := by
  rw [primeLogCoeff_def]
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hzero : ∀ i : ℕ,
      (1 / ((p : ℝ) ^ (i + 1))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 1))) = 0 := by
    intro i
    have hpow_ge : (p : ℝ) ≤ (p : ℝ) ^ (i + 1) := le_self_pow₀ hp_real (Nat.succ_ne_zero i)
    rw [moebiusRecipSum_div_pow_eq_zero_of_lt hp (hx.trans_le hpow_ge), mul_zero]
  simp_rw [hzero]
  simp

/-- At $x = 0$, the prime-power coefficient `primeLogCoeff p 0` vanishes for every
$p \in \mathbb{N}$. -/
@[simp, grind =]
theorem primeLogCoeff_zero (p : ℕ) : primeLogCoeff p 0 = 0 := by
  rw [primeLogCoeff_def]
  simp [moebiusRecipSum_zero]

/-- Benchmark evaluation: for any prime $p$, $F(p, p) = -1 / p$. -/
theorem primeLogCoeff_self {p : ℕ} (hp : p.Prime) :
    primeLogCoeff p (p : ℝ) = -(1 / (p : ℝ)) := by
  rw [primeLogCoeff_eq_neg_sum_Icc hp.two_le]
  have hfl : ⌊(p : ℝ)⌋₊ = p := Nat.floor_natCast p
  have hlog : Nat.log p p = 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp
        (Nat.log_lt_of_lt_pow hp.ne_zero (by nlinarith [hp.two_le] : p < p ^ 2))
    · exact Nat.le_log_of_pow_le hp.one_lt (by simp)
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hfl, hlog]
  simp [div_self hp_ne, moebiusRecipSum_one]

/-! ### Von Mangoldt's Prime-Factor Identity and Higher-Prime-Power Splitting -/

private lemma le_floor_div_pow_iff {x : ℝ} {p m j : ℕ} (hp : 1 ≤ p) (hj : 1 ≤ j) :
    j ≤ ⌊x / ((p : ℝ) ^ m)⌋₊ ↔ p ^ m * j ≤ ⌊x⌋₊ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
  by_cases hx0 : 0 ≤ x
  · rw [Nat.le_floor_iff (div_nonneg hx0 hpow_pos.le), Nat.le_floor_iff hx0,
      le_div_iff₀ hpow_pos, mul_comm]
    norm_cast
  · push Not at hx0
    have hfl1 : ⌊x / ((p : ℝ) ^ m)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr ((div_neg_of_neg_of_pos hx0 hpow_pos).trans zero_lt_one)
    have hfl2 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (hx0.trans zero_lt_one)
    rw [hfl1, hfl2]
    have hpow1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp
    have hmul : 1 ≤ p ^ m * j := Nat.mul_le_mul hpow1 hj
    omega

private lemma not_squarefree_of_prime_sq_dvd {p n : ℕ} (hp : p.Prime) (hdvd : p ^ 2 ∣ n) :
    ¬ Squarefree n := by
  intro hsq
  rw [sq] at hdvd
  exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))

private lemma sum_moebius_div_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (∑ m ∈ Finset.Icc 1 (k.factorization p),
      (ArithmeticFunction.moebius (k / p ^ m) : ℝ)) =
      if p ∣ k then -(ArithmeticFunction.moebius k : ℝ) else 0 := by
  set r := k.factorization p
  have hk0 : k ≠ 0 := by omega
  have hdvd_r : p ^ r ∣ k := Nat.ordProj_dvd k p
  set u := k / p ^ r
  have hku : k = p ^ r * u := (Nat.mul_div_cancel' hdvd_r).symm
  have hnot_dvd_u : ¬ p ∣ u := by
    rintro ⟨v, huv⟩
    have hdvd_succ : p ^ (r + 1) ∣ k := by
      refine ⟨v, ?_⟩
      rw [hku, huv, pow_succ]
      ring
    have hle : r + 1 ≤ k.factorization p :=
      (hp.pow_dvd_iff_le_factorization hk0).mp hdvd_succ
    omega
  have hcop_pu : p.Coprime u := hp.coprime_iff_not_dvd.mpr hnot_dvd_u
  rcases eq_zero_or_pos r with hr0 | hr_pos
  · have hnot_dvd_k : ¬ p ∣ k := by
      intro hpk
      have h1 : 1 ≤ k.factorization p :=
        (hp.pow_dvd_iff_le_factorization hk0).mp (by simpa using hpk)
      omega
    simp [hnot_dvd_k, hr0]
  · have hdvd_k : p ∣ k := dvd_trans (dvd_pow_self p (by omega : r ≠ 0)) hdvd_r
    simp only [hdvd_k, ↓reduceIte]
    by_cases hr1 : r = 1
    · have hk_eq : k = p * u := by simpa [hr1] using hku
      have hdiv1 : k / p = u := by
        rw [hk_eq]
        exact Nat.mul_div_cancel_left u hp.pos
      have hmu_k : ArithmeticFunction.moebius k = -ArithmeticFunction.moebius u := by
        rw [hk_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pu,
          ArithmeticFunction.moebius_apply_prime hp]
        ring
      simp [hr1, hdiv1, hmu_k]
    · have hr2 : 2 ≤ r := by omega
      have hmu_k : ArithmeticFunction.moebius k = 0 := by
        apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        refine not_squarefree_of_prime_sq_dvd hp ?_
        exact dvd_trans (Nat.pow_dvd_pow p hr2) hdvd_r
      rw [hmu_k, Int.cast_zero, neg_zero]
      have hsub : ({r - 1, r} : Finset ℕ) ⊆ Finset.Icc 1 r := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rw [Finset.mem_Icc]
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega : r - 1 ≠ r)]
        have hdiv_r : k / p ^ r = u := rfl
        have hdiv_rm1 : k / p ^ (r - 1) = p * u := by
          have hk_split : k = p ^ (r - 1) * (p * u) := by
            calc k = p ^ ((r - 1) + 1) * u := by
                  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
                  exact hku
              _ = p ^ (r - 1) * (p * u) := by rw [pow_succ]; ring
          rw [hk_split]
          exact Nat.mul_div_cancel_left (p * u) (pow_pos hp.pos _)
        have hmu_pu : ArithmeticFunction.moebius (p * u) = -ArithmeticFunction.moebius u := by
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pu,
            ArithmeticFunction.moebius_apply_prime hp]
          ring
        rw [hdiv_rm1, hdiv_r, hmu_pu]
        push_cast
        ring
      · intro m hm hnot
        rw [Finset.mem_Icc] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hrm2 : 2 ≤ r - m := by omega
        have hdiv_m : k / p ^ m = p ^ (r - m) * u := by
          have hk_split : k = p ^ m * (p ^ (r - m) * u) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm.2]
            exact hku
          rw [hk_split]
          exact Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
        rw [hdiv_m]
        have hmu0 : ArithmeticFunction.moebius (p ^ (r - m) * u) = 0 := by
          apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
          refine not_squarefree_of_prime_sq_dvd hp ?_
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hrm2) u
        simp [hmu0]

/-- Von Mangoldt's identity for the prime-power Möbius coefficient: for every prime $p$ and real
$x$, $F(p, x) = \sum_{1 \le k \le \lfloor x \rfloor,\, p \mid k} \frac{\mu(k)}{k}$. -/
theorem primeLogCoeff_eq_sum_dvd {p : ℕ} (hp : p.Prime) (x : ℝ) :
    primeLogCoeff p x =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
        if p ∣ k then (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) else 0 := by
  classical
  rw [primeLogCoeff_eq_neg_sum_Icc hp.two_le]
  simp_rw [moebiusRecipSum_def, Finset.mul_sum]
  rw [Finset.sum_sigma']
  have hbij :
      (∑ q ∈ (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).sigma
          (fun m ↦ Finset.Icc 1 ⌊x / ((p : ℝ) ^ m)⌋₊),
        (1 / ((p : ℝ) ^ q.1)) * ((ArithmeticFunction.moebius q.2 : ℝ) / (q.2 : ℝ))) =
      ∑ r ∈ (Finset.Icc 1 ⌊x⌋₊).sigma (fun k ↦ Finset.Icc 1 (k.factorization p)),
        (ArithmeticFunction.moebius (r.1 / p ^ r.2) : ℝ) / (r.1 : ℝ) := by
    refine Finset.sum_bij (fun q _ ↦ ⟨p ^ q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢
      obtain ⟨⟨hm1, _⟩, ⟨hj1, hj_le⟩⟩ := hq
      have hmul_le : p ^ m * j ≤ ⌊x⌋₊ := (le_floor_div_pow_iff hp.one_lt.le hj1).mp hj_le
      have hpow1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.one_lt.le
      have hmul_ge : 1 ≤ p ^ m * j := Nat.mul_le_mul hpow1 hj1
      have hle_fac : m ≤ (p ^ m * j).factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp ⟨j, rfl⟩
      exact ⟨⟨hmul_ge, hmul_le⟩, ⟨hm1, hle_fac⟩⟩
    · rintro ⟨m₁, j₁⟩ _ ⟨m₂, j₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
      rcases heq with ⟨hmul, rfl⟩
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m₁) hmul⟩
    · rintro ⟨k, m⟩ hr
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hr
      obtain ⟨⟨hk1, hk_le⟩, ⟨hm1, hm_fac⟩⟩ := hr
      have hdvd : p ^ m ∣ k := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hm_fac
      set j := k / p ^ m
      have hmul_eq : p ^ m * j = k := Nat.mul_div_cancel' hdvd
      have hj1 : 1 ≤ j := by
        rcases eq_zero_or_pos j with h0 | hpos
        · rw [h0, mul_zero] at hmul_eq
          omega
        · exact hpos
      have hm_log : m ≤ Nat.log p ⌊x⌋₊ := by
        apply Nat.le_log_of_pow_le hp.one_lt
        calc p ^ m ≤ p ^ m * j := Nat.le_mul_of_pos_right _ hj1
          _ = k := hmul_eq
          _ ≤ ⌊x⌋₊ := hk_le
      refine ⟨⟨m, j⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hm1, hm_log⟩, ⟨hj1, (le_floor_div_pow_iff hp.one_lt.le hj1).mpr (hmul_eq ▸ hk_le)⟩⟩
      · simp [hmul_eq]
    · rintro ⟨m, j⟩ _
      have hdiv : p ^ m * j / p ^ m = j := Nat.mul_div_cancel_left j (pow_pos hp.pos m)
      rw [hdiv]
      push_cast
      ring
  rw [hbij,
    ← Finset.sum_sigma' (Finset.Icc 1 ⌊x⌋₊) (fun k ↦ Finset.Icc 1 (k.factorization p))
      (fun k m ↦ (ArithmeticFunction.moebius (k / p ^ m) : ℝ) / (k : ℝ)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [← Finset.sum_div, sum_moebius_div_prime_pow hp hk.1]
  split_ifs <;> ring

private lemma log_eq_sum_primesLE_of_squarefree {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hsq : Squarefree k) :
    Real.log (k : ℝ) = ∑ p ∈ Nat.primesLE N, if p ∣ k then Real.log (p : ℝ) else 0 := by
  classical
  have hk_prod : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hsq
  have hk_cast : (k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, hk_prod]
  rw [hk_cast, Real.log_prod]
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨(Nat.le_of_dvd (by omega) hdvd).trans hkN, hp⟩, hdvd⟩
    · rintro ⟨⟨_, hp⟩, hdvd⟩
      exact ⟨hp, hdvd, by omega⟩
  · intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- Prime decomposition of the logarithmically weighted Möbius sum:
$f(x) = \sum_{p \le x} F(p, x) \log p$ for every real number $x$. -/
theorem moebiusLogRecipSum_eq_sum_primesLE_primeLogCoeff (x : ℝ) :
    moebiusLogRecipSum x =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, primeLogCoeff p x * Real.log (p : ℝ) := by
  classical
  rw [moebiusLogRecipSum_def]
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.moebius k : ℝ) * Real.log (k : ℝ) / (k : ℝ) =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          (if p ∣ k then (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) else 0) *
            Real.log (p : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hsq : Squarefree k
    · rw [log_eq_sum_primesLE_of_squarefree hk.1 hk.2 hsq, mul_div_right_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    · have hmu0 : ArithmeticFunction.moebius k = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      simp [hmu0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hprime : p.Prime := (Nat.mem_primesLE.mp hp).2
  rw [← Finset.sum_mul, ← primeLogCoeff_eq_sum_dvd hprime x]

/-- The higher-prime-power Möbius remainder sum
$\sum_{p \le x} \log p \sum_{m=2}^\infty \frac{1}{p^m} g\!\left(\frac{x}{p^m}\right)$, indexed
over $i \in \mathbb{N}$ with exponent $m = i + 2$. -/
noncomputable def primeHigherPowerMoebiusSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,
    Real.log (p : ℝ) *
      ∑' i : ℕ, (1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2)))

/-- Definitional unfolding of `primeHigherPowerMoebiusSum`. -/
theorem primeHigherPowerMoebiusSum_def (x : ℝ) :
    primeHigherPowerMoebiusSum x =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊,
        Real.log (p : ℝ) *
          ∑' i : ℕ, (1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2))) :=
  rfl

/-- For $x < 4$, every prime power $p^m$ with $p \ge 2$ and $m \ge 2$ exceeds $x$, so
`primeHigherPowerMoebiusSum x` vanishes. -/
@[grind =]
theorem primeHigherPowerMoebiusSum_of_lt_four {x : ℝ} (hx : x < 4) :
    primeHigherPowerMoebiusSum x = 0 := by
  rw [primeHigherPowerMoebiusSum_def]
  apply Finset.sum_eq_zero
  intro p hp
  have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
  have hzero : ∀ i : ℕ,
      (1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2))) = 0 := by
    intro i
    have h4 : (4 : ℝ) ≤ (p : ℝ) ^ (i + 2) := by
      have hnat : 4 ≤ p ^ (i + 2) :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
          _ ≤ p ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast hnat
    rw [moebiusRecipSum_div_pow_eq_zero_of_lt (by omega) (hx.trans_le h4), mul_zero]
  simp_rw [hzero]
  simp

/-- At $x = 0$, the higher-prime-power Möbius remainder `primeHigherPowerMoebiusSum 0` vanishes. -/
@[simp, grind =]
theorem primeHigherPowerMoebiusSum_zero : primeHigherPowerMoebiusSum 0 = 0 :=
  primeHigherPowerMoebiusSum_of_lt_four (by norm_num)

/-- At $x = 1$, the higher-prime-power Möbius remainder `primeHigherPowerMoebiusSum 1` vanishes. -/
@[simp, grind =]
theorem primeHigherPowerMoebiusSum_one : primeHigherPowerMoebiusSum 1 = 0 :=
  primeHigherPowerMoebiusSum_of_lt_four (by norm_num)

/-- Finite-sum representation of `primeHigherPowerMoebiusSum`: for every real $x$, the inner
series over $m \ge 2$ truncates to $2 \le m \le \lfloor \log_p \lfloor x \rfloor \rfloor$. -/
theorem primeHigherPowerMoebiusSum_eq_sum_Icc (x : ℝ) :
    primeHigherPowerMoebiusSum x =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊,
        Real.log (p : ℝ) *
          ∑ m ∈ Finset.Icc 2 (Nat.log p ⌊x⌋₊),
            (1 / ((p : ℝ) ^ m)) * moebiusRecipSum (x / ((p : ℝ) ^ m)) := by
  rw [primeHigherPowerMoebiusSum_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
  congr 1
  rw [tsum_eq_sum (s := Finset.range (Nat.log p ⌊x⌋₊ - 1))]
  · refine Finset.sum_bij (fun i _ ↦ i + 2) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      refine ⟨m - 2, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro _ _
      rfl
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    have hlt : x < (p : ℝ) ^ (i + 2) := lt_pow_of_log_floor_lt hp2 (by omega)
    rw [moebiusRecipSum_div_pow_eq_zero_of_lt (by omega) hlt, mul_zero]

/-- Decomposition of $f(x)$ into the leading prime sum $-h(x)$ and the higher-prime-power
remainder:
$f(x) = -\sum_{p \le x} \frac{\log p}{p} g(x / p) -
\sum_{p \le x} \log p \sum_{m=2}^\infty \frac{1}{p^m} g(x / p^m)$. -/
theorem moebiusLogRecipSum_eq_neg_primeMoebiusSum_sub (x : ℝ) :
    moebiusLogRecipSum x = -primeMoebiusSum x - primeHigherPowerMoebiusSum x := by
  rw [moebiusLogRecipSum_eq_sum_primesLE_primeLogCoeff, primeMoebiusSum_def,
    primeHigherPowerMoebiusSum_def]
  have hsplit : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      primeLogCoeff p x * Real.log (p : ℝ) =
        -((Real.log (p : ℝ) / (p : ℝ)) * moebiusRecipSum (x / (p : ℝ))) -
          Real.log (p : ℝ) *
            ∑' i : ℕ, (1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2))) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
    rw [primeLogCoeff_def, (summable_primeLogCoeff_term hp2 x).tsum_eq_zero_add]
    simp only [zero_add, pow_one]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_neg_distrib]

/-! ### Uniform Bound on the Higher-Prime-Power Sum -/

/-- Convergence of the series $\sum_{\nu=0}^\infty \frac{\log \nu}{\nu^2}$. -/
theorem summable_log_div_sq :
    Summable (fun ν : ℕ ↦ Real.log (ν : ℝ) / ((ν : ℝ) ^ 2)) := by
  have hdom : Summable (fun ν : ℕ ↦ ((ν : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
    simpa using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hnn : ∀ ν : ℕ, 0 ≤ Real.log (ν : ℝ) / ((ν : ℝ) ^ 2) := fun ν ↦ by
    rcases eq_zero_or_pos ν with rfl | hν
    · simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hν)) (by positivity)
  refine Summable.of_nonneg_of_le hnn (fun ν ↦ ?_) (hdom.mul_left 2)
  rcases eq_zero_or_pos ν with rfl | hν
  · simp
  · have hν_pos : (0 : ℝ) < ν := by exact_mod_cast hν
    have hlog_le : Real.log (ν : ℝ) ≤ 2 * (ν : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hν_pos ((1 : ℝ) / 2))
      rw [Real.log_rpow hν_pos] at h1
      linarith
    calc Real.log (ν : ℝ) / ((ν : ℝ) ^ 2)
        ≤ (2 * (ν : ℝ) ^ ((1 : ℝ) / 2)) / ((ν : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 2 * ((ν : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
          rw [← Real.rpow_natCast (ν : ℝ) 2, Nat.cast_ofNat, mul_div_assoc]
          congr 1
          rw [div_eq_iff (Real.rpow_pos_of_pos hν_pos 2).ne', inv_mul_eq_div,
            eq_div_iff (Real.rpow_pos_of_pos hν_pos _).ne', ← Real.rpow_add hν_pos]
          norm_num

private lemma abs_higherPower_tsum_le {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    |∑' i : ℕ, (1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2)))| ≤
      2 / ((p : ℝ) ^ 2) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmaj : Summable (fun i : ℕ ↦ (1 / ((p : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ i) :=
    hgeom.mul_left (1 / ((p : ℝ) ^ 2))
  have hterm_le : ∀ i : ℕ,
      ‖(1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2)))‖ ≤
        (1 / ((p : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ i := by
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((p : ℝ) ^ (i + 2)))]
    have hpow_split : 1 / ((p : ℝ) ^ (i + 2)) = (1 / ((p : ℝ) ^ 2)) * (1 / (p : ℝ)) ^ i := by
      rw [pow_add, one_div_pow]
      field_simp
    rw [hpow_split]
    have hinv_le : (1 / (p : ℝ)) ^ i ≤ (1 / 2 : ℝ) ^ i := by
      refine pow_le_pow_left₀ (by positivity) ?_ i
      exact one_div_le_one_div_of_le (by norm_num) hp_real
    calc (1 / ((p : ℝ) ^ 2)) * (1 / (p : ℝ)) ^ i * |moebiusRecipSum (x / ((p : ℝ) ^ (i + 2)))|
        ≤ (1 / ((p : ℝ) ^ 2)) * (1 / (p : ℝ)) ^ i * 1 :=
          mul_le_mul_of_nonneg_left (abs_moebiusRecipSum_le_one _) (by positivity)
      _ = (1 / ((p : ℝ) ^ 2)) * (1 / (p : ℝ)) ^ i := mul_one _
      _ ≤ (1 / ((p : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hsum_norm : Summable (fun i : ℕ ↦
      ‖(1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2)))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  rw [← Real.norm_eq_abs]
  calc ‖∑' i : ℕ, (1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2)))‖
      ≤ ∑' i : ℕ,
          ‖(1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2)))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' i : ℕ, (1 / ((p : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ i :=
        hsum_norm.tsum_le_tsum hterm_le hmaj
    _ = 2 / ((p : ℝ) ^ 2) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring

/-- Bound on the higher-prime-power Möbius remainder by twice the finite prime series:
$\left|\sum_{p \le x} \log p \sum_{m=2}^\infty \frac{1}{p^m} g(x / p^m)\right| \le
2 \sum_{p \le x} \frac{\log p}{p^2}$ for all $x \in \mathbb{R}$. -/
theorem abs_primeHigherPowerMoebiusSum_le_two_mul_sum_primesLE (x : ℝ) :
    |primeHigherPowerMoebiusSum x| ≤
      2 * ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / ((p : ℝ) ^ 2) := by
  rw [primeHigherPowerMoebiusSum_def, Finset.mul_sum]
  calc |∑ p ∈ Nat.primesLE ⌊x⌋₊,
          Real.log (p : ℝ) *
            ∑' i : ℕ, (1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2)))|
      ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          |Real.log (p : ℝ) *
            ∑' i : ℕ, (1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp2 : 2 ≤ p := (Nat.mem_primesLE.mp hp).2.two_le
        have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
        rw [abs_mul, abs_of_nonneg hlog_nn]
        calc Real.log (p : ℝ) *
              |∑' i : ℕ, (1 / ((p : ℝ) ^ (i + 2))) * moebiusRecipSum (x / ((p : ℝ) ^ (i + 2)))|
            ≤ Real.log (p : ℝ) * (2 / ((p : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (abs_higherPower_tsum_le hp2 x) hlog_nn
          _ = 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by ring

/-- Strict uniform bound on the higher-prime-power Möbius remainder:
$\left|\sum_{p \le x} \log p \sum_{m=2}^\infty \frac{1}{p^m} g(x / p^m)\right| <
2 \sum_{\nu=0}^\infty \frac{\log \nu}{\nu^2}$ for all $x \in \mathbb{R}$. -/
theorem abs_primeHigherPowerMoebiusSum_lt_two_mul_tsum (x : ℝ) :
    |primeHigherPowerMoebiusSum x| <
      2 * ∑' ν : ℕ, Real.log (ν : ℝ) / ((ν : ℝ) ^ 2) := by
  classical
  let f : ℕ → ℝ := fun ν ↦ Real.log (ν : ℝ) / ((ν : ℝ) ^ 2)
  have h4_not : (4 : ℕ) ∉ Nat.primesLE ⌊x⌋₊ := by
    intro hmem
    exact (by decide : ¬ Nat.Prime 4) (Nat.mem_primesLE.mp hmem).2
  have h4_pos : 0 < f 4 := by
    change 0 < Real.log ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) ^ 2)
    push_cast
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hnn : ∀ ν : ℕ, 0 ≤ f ν := fun ν ↦ by
    rcases eq_zero_or_pos ν with rfl | hν
    · simp [f]
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hν)) (by positivity)
  have hsum_lt : (∑ p ∈ Nat.primesLE ⌊x⌋₊, f p) < ∑' ν : ℕ, f ν := by
    calc (∑ p ∈ Nat.primesLE ⌊x⌋₊, f p)
        < f 4 + ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p := lt_add_of_pos_left _ h4_pos
      _ = ∑ ν ∈ insert 4 (Nat.primesLE ⌊x⌋₊), f ν := (Finset.sum_insert h4_not).symm
      _ ≤ ∑' ν : ℕ, f ν := summable_log_div_sq.sum_le_tsum _ fun ν _ ↦ hnn ν
  exact (abs_primeHigherPowerMoebiusSum_le_two_mul_sum_primesLE x).trans_lt
    (mul_lt_mul_of_pos_left hsum_lt zero_lt_two)

/-- As $x \to \infty$, the higher-prime-power Möbius remainder divided by $\log x$ tends to $0$. -/
theorem tendsto_primeHigherPowerMoebiusSum_div_log :
    Filter.Tendsto (fun x : ℝ ↦ primeHigherPowerMoebiusSum x / Real.log x)
      Filter.atTop (nhds 0) := by
  set C := 2 * ∑' ν : ℕ, Real.log (ν : ℝ) / ((ν : ℝ) ^ 2)
  have hC_div : Filter.Tendsto (fun x : ℝ ↦ C / Real.log x) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  refine squeeze_zero_norm' ?_ hC_div
  filter_upwards [Filter.eventually_gt_atTop 1] with x hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos]
  exact div_le_div_of_nonneg_right (abs_primeHigherPowerMoebiusSum_lt_two_mul_tsum x).le
    hlog_pos.le

/-! ### Reduction of $f(x) / \log x \to 0$ and $g(x) \to 0$ to $h(x) / \log x \to 0$ -/

/-- Additive rearrangement $f(x) + h(x) = -\sum_{p \le x} \log p \sum_{m=2}^\infty
\frac{1}{p^m} g(x / p^m)$ for all $x \in \mathbb{R}$. -/
theorem moebiusLogRecipSum_add_primeMoebiusSum (x : ℝ) :
    moebiusLogRecipSum x + primeMoebiusSum x = -primeHigherPowerMoebiusSum x := by
  linarith [moebiusLogRecipSum_eq_neg_primeMoebiusSum_sub x]

/-- Divided identity expressing $\frac{f(x) + h(x)}{\log x}$ as minus the higher-prime-power
remainder divided by $\log x$, valid for all $x \in \mathbb{R}$. -/
theorem moebiusLogRecipSum_add_primeMoebiusSum_div_log (x : ℝ) :
    (moebiusLogRecipSum x + primeMoebiusSum x) / Real.log x =
      -primeHigherPowerMoebiusSum x / Real.log x := by
  rw [moebiusLogRecipSum_add_primeMoebiusSum]

/-- If $\lim_{x \to \infty} \frac{h(x)}{\log x} = 0$, then
$\lim_{x \to \infty} \frac{f(x)}{\log x} = 0$. -/
theorem tendsto_moebiusLogRecipSum_div_log_of_tendsto_primeMoebiusSum_div_log
    (hh : Filter.Tendsto (fun x : ℝ ↦ primeMoebiusSum x / Real.log x) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun x : ℝ ↦ moebiusLogRecipSum x / Real.log x) Filter.atTop (nhds 0) := by
  have heq : (fun x : ℝ ↦ moebiusLogRecipSum x / Real.log x) =
      fun x : ℝ ↦ -(primeMoebiusSum x / Real.log x) -
        primeHigherPowerMoebiusSum x / Real.log x := by
    ext x
    rw [moebiusLogRecipSum_eq_neg_primeMoebiusSum_sub x]
    ring
  rw [heq]
  simpa using hh.neg.sub tendsto_primeHigherPowerMoebiusSum_div_log

/-- Equivalence between $\lim_{x \to \infty} \frac{f(x)}{\log x} = 0$ and
$\lim_{x \to \infty} \frac{h(x)}{\log x} = 0$. -/
theorem tendsto_moebiusLogRecipSum_div_log_iff_primeMoebiusSum :
    Filter.Tendsto (fun x : ℝ ↦ moebiusLogRecipSum x / Real.log x) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun x : ℝ ↦ primeMoebiusSum x / Real.log x) Filter.atTop (nhds 0) := by
  refine ⟨fun hf ↦ ?_, tendsto_moebiusLogRecipSum_div_log_of_tendsto_primeMoebiusSum_div_log⟩
  have heq : (fun x : ℝ ↦ primeMoebiusSum x / Real.log x) =
      fun x : ℝ ↦ -(moebiusLogRecipSum x / Real.log x) -
        primeHigherPowerMoebiusSum x / Real.log x := by
    ext x
    rw [moebiusLogRecipSum_eq_neg_primeMoebiusSum_sub x]
    ring
  rw [heq]
  simpa using hf.neg.sub tendsto_primeHigherPowerMoebiusSum_div_log

/-- If $\lim_{x \to \infty} \frac{h(x)}{\log x} = 0$, then the Euler–von Mangoldt limit
$\lim_{x \to \infty} g(x) = 0$ holds. -/
theorem tendsto_moebiusRecipSum_of_tendsto_primeMoebiusSum_div_log
    (hh : Filter.Tendsto (fun x : ℝ ↦ primeMoebiusSum x / Real.log x) Filter.atTop (nhds 0)) :
    Filter.Tendsto moebiusRecipSum Filter.atTop (nhds 0) :=
  tendsto_moebiusRecipSum_of_tendsto_moebiusLogRecipSum_div_log
    (tendsto_moebiusLogRecipSum_div_log_of_tendsto_primeMoebiusSum_div_log hh)

/-- Equivalence between the Euler–von Mangoldt limit $\lim_{x \to \infty} g(x) = 0$ and
$\lim_{x \to \infty} \frac{h(x)}{\log x} = 0$. -/
theorem tendsto_moebiusRecipSum_iff_primeMoebiusSum_div_log :
    Filter.Tendsto moebiusRecipSum Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun x : ℝ ↦ primeMoebiusSum x / Real.log x) Filter.atTop (nhds 0) :=
  tendsto_moebiusRecipSum_nhds_zero_iff.trans tendsto_moebiusLogRecipSum_div_log_iff_primeMoebiusSum

end Papers.arxiv_0803_3787
