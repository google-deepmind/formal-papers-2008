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

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_0809_4322.Filters
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Basic Sets and Ultrafilter on $\mathcal{D}(\mathbb{R}^d)$

Formalization of Section 4 ("Ultrafilter on $\mathcal{D}(\mathbb{R}^d)$") of Guy Berger,
"Non-Standard Analysis, Multiplication of Schwartz Distributions and Delta-Like Solution of Hopf's
Equation" (`arXiv:0809.4322v2`). We define the decreasing sequence of basic sets $\mathcal{B}_n$
of symmetric real-valued test functions on $\mathbb{R}^d$ with shrinking support, normalized
integral, vanishing moments of order $1 \le |\alpha| \le n$, and $L^1$ norm in $[1, 1 + 1/n)$.
We construct elements of $\mathcal{B}_n$ explicitly via tensor products of Lagrange-weighted
rescaled smooth bump functions, prove $\bigcap_n \mathcal{B}_n = \varnothing$ for $d \ge 1$, and
extend the resulting basic filter $\mathcal{F}_{\mathcal{B}}$ to a fixed countably incomplete
free ultrafilter $\mathcal{U}$ on $\mathcal{D}(\mathbb{R}^d)$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_0809_4322

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Polynomial Topology

/-! ## Carriers and Multi-Index Monomials -/

/-- The space $\mathcal{D}(\mathbb{R}^d)$ of complex-valued smooth compactly supported test
functions on Euclidean space $\mathbb{R}^d$. -/
abbrev TestSpace (d : ℕ) : Type :=
  𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)

/-- The order $|\alpha| = \sum_{i=1}^d \alpha_i$ of a multi-index $\alpha \in \mathbb{N}^d$. -/
@[expose] def multiIndexNorm {d : ℕ} (α : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, α i

theorem multiIndexNorm_def {d : ℕ} :
    (@multiIndexNorm d) = fun α ↦ ∑ i : Fin d, α i :=
  rfl

@[simp]
theorem multiIndexNorm_apply {d : ℕ} (α : Fin d → ℕ) :
    multiIndexNorm α = ∑ i : Fin d, α i :=
  rfl

/-- Evaluation $x^\alpha = \prod_{i=1}^d x_i^{\alpha_i}$ of a multi-index monomial at
$x \in \mathbb{R}^d$. -/
@[expose] def monomialEval {d : ℕ} (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, x i ^ α i

theorem monomialEval_def {d : ℕ} :
    (@monomialEval d) = fun α x ↦ ∏ i : Fin d, x i ^ α i :=
  rfl

@[simp]
theorem monomialEval_apply {d : ℕ} (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    monomialEval α x = ∏ i : Fin d, x i ^ α i :=
  rfl

/-! ## Basic Sets on $\mathcal{D}(\mathbb{R}^d)$ -/

/-- The sequence $(\mathcal{B}_n)_{n \in \mathbb{N}}$ of basic sets in $\mathcal{D}(\mathbb{R}^d)$
(`Definition D: Basic Sets`): $\mathcal{B}_0 = \mathcal{D}(\mathbb{R}^d)$, and for $n \ge 1$,
$\mathcal{B}_n$ consists of real-valued symmetric test functions supported in
$\{x : \|x\| < 1/n\}$ with $\int \varphi = 1$, vanishing moments $\int x^\alpha \varphi = 0$ for
$1 \le |\alpha| \le n$, and $1 \le \int \|\varphi\| < 1 + 1/n$. -/
@[expose] def basicSet (d : ℕ) : ℕ → Set (TestSpace d)
  | 0 => Set.univ
  | n + 1 =>
    {φ : TestSpace d |
      (∀ x : EuclideanSpace ℝ (Fin d), (φ x).im = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), φ (-x) = φ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ((n + 1 : ℝ)⁻¹ ≤ ‖x‖) → φ x = 0) ∧
      (∫ x : EuclideanSpace ℝ (Fin d), φ x) = (1 : ℂ) ∧
      (∀ α : Fin d → ℕ, 1 ≤ multiIndexNorm α → multiIndexNorm α ≤ n + 1 →
        (∫ x : EuclideanSpace ℝ (Fin d), (monomialEval α x : ℂ) * φ x) = 0) ∧
      1 ≤ (∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖) ∧
      (∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖) < 1 + ((n + 1 : ℝ)⁻¹)}

@[simp]
theorem basicSet_zero (d : ℕ) :
    basicSet d 0 = Set.univ :=
  rfl

theorem mem_basicSet_zero (d : ℕ) (φ : TestSpace d) :
    φ ∈ basicSet d 0 :=
  trivial

@[simp]
theorem mem_basicSet_succ_iff {d n : ℕ} {φ : TestSpace d} :
    φ ∈ basicSet d (n + 1) ↔
      (∀ x : EuclideanSpace ℝ (Fin d), (φ x).im = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), φ (-x) = φ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ((n + 1 : ℝ)⁻¹ ≤ ‖x‖) → φ x = 0) ∧
      (∫ x : EuclideanSpace ℝ (Fin d), φ x) = (1 : ℂ) ∧
      (∀ α : Fin d → ℕ, 1 ≤ multiIndexNorm α → multiIndexNorm α ≤ n + 1 →
        (∫ x : EuclideanSpace ℝ (Fin d), (monomialEval α x : ℂ) * φ x) = 0) ∧
      1 ≤ (∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖) ∧
      (∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖) < 1 + ((n + 1 : ℝ)⁻¹) :=
  Iff.rfl

theorem mem_basicSet_iff_of_pos {d n : ℕ} (hn : 0 < n) {φ : TestSpace d} :
    φ ∈ basicSet d n ↔
      (∀ x : EuclideanSpace ℝ (Fin d), (φ x).im = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), φ (-x) = φ x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ((n : ℝ)⁻¹ ≤ ‖x‖) → φ x = 0) ∧
      (∫ x : EuclideanSpace ℝ (Fin d), φ x) = (1 : ℂ) ∧
      (∀ α : Fin d → ℕ, 1 ≤ multiIndexNorm α → multiIndexNorm α ≤ n →
        (∫ x : EuclideanSpace ℝ (Fin d), (monomialEval α x : ℂ) * φ x) = 0) ∧
      1 ≤ (∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖) ∧
      (∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖) < 1 + ((n : ℝ)⁻¹) := by
  cases n with
  | zero =>
    omega
  | succ m =>
    push_cast
    exact mem_basicSet_succ_iff

theorem im_eq_zero_of_mem_basicSet {d n : ℕ} (hn : 0 < n) {φ : TestSpace d}
    (hφ : φ ∈ basicSet d n) (x : EuclideanSpace ℝ (Fin d)) :
    (φ x).im = 0 :=
  ((mem_basicSet_iff_of_pos hn).mp hφ).1 x

theorem neg_eq_of_mem_basicSet {d n : ℕ} (hn : 0 < n) {φ : TestSpace d}
    (hφ : φ ∈ basicSet d n) (x : EuclideanSpace ℝ (Fin d)) :
    φ (-x) = φ x :=
  ((mem_basicSet_iff_of_pos hn).mp hφ).2.1 x

theorem eq_zero_of_mem_basicSet_of_inv_le_norm {d n : ℕ} (hn : 0 < n) {φ : TestSpace d}
    (hφ : φ ∈ basicSet d n) {x : EuclideanSpace ℝ (Fin d)} (hx : (n : ℝ)⁻¹ ≤ ‖x‖) :
    φ x = 0 :=
  ((mem_basicSet_iff_of_pos hn).mp hφ).2.2.1 x hx

theorem integral_eq_one_of_mem_basicSet {d n : ℕ} (hn : 0 < n) {φ : TestSpace d}
    (hφ : φ ∈ basicSet d n) :
    (∫ x : EuclideanSpace ℝ (Fin d), φ x) = (1 : ℂ) :=
  ((mem_basicSet_iff_of_pos hn).mp hφ).2.2.2.1

theorem integral_monomial_mul_eq_zero_of_mem_basicSet {d n : ℕ} (hn : 0 < n) {φ : TestSpace d}
    (hφ : φ ∈ basicSet d n) {α : Fin d → ℕ} (hα1 : 1 ≤ multiIndexNorm α)
    (hαn : multiIndexNorm α ≤ n) :
    (∫ x : EuclideanSpace ℝ (Fin d), (monomialEval α x : ℂ) * φ x) = 0 :=
  ((mem_basicSet_iff_of_pos hn).mp hφ).2.2.2.2.1 α hα1 hαn

theorem one_le_integral_norm_of_mem_basicSet {d n : ℕ} (hn : 0 < n) {φ : TestSpace d}
    (hφ : φ ∈ basicSet d n) :
    1 ≤ (∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖) :=
  ((mem_basicSet_iff_of_pos hn).mp hφ).2.2.2.2.2.1

theorem integral_norm_lt_of_mem_basicSet {d n : ℕ} (hn : 0 < n) {φ : TestSpace d}
    (hφ : φ ∈ basicSet d n) :
    (∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖) < 1 + ((n : ℝ)⁻¹) :=
  ((mem_basicSet_iff_of_pos hn).mp hφ).2.2.2.2.2.2

/-! ## Explicit One-Dimensional and Tensor-Product Test Functions -/

/-- Standard smooth even normalized bump function on `ℝ` supported in `[-1, 1]`. -/
private noncomputable def stdBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized smooth even bump function `η : ℝ → ℝ` with `∫ η = 1` and `support η = (-1, 1)`. -/
private noncomputable def bump1D : ℝ → ℝ :=
  stdBump1D.normed volume

private lemma bump1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump1D :=
  stdBump1D.contDiff_normed

private lemma bump1D_continuous : Continuous bump1D :=
  stdBump1D.continuous_normed

private lemma bump1D_nonneg (x : ℝ) : 0 ≤ bump1D x :=
  stdBump1D.nonneg_normed x

private lemma bump1D_even (x : ℝ) : bump1D (-x) = bump1D x :=
  stdBump1D.normed_neg x

private lemma integral_bump1D : (∫ x : ℝ, bump1D x) = 1 :=
  stdBump1D.integral_normed

private lemma bump1D_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : bump1D x = 0 := by
  have hnotMem : x ∉ Function.support bump1D := by
    unfold bump1D
    rw [stdBump1D.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
    exact hx
  exact Function.notMem_support.mp hnotMem

private lemma bump1D_hasCompactSupport : HasCompactSupport bump1D :=
  stdBump1D.hasCompactSupport_normed

private lemma integral_pow_mul_bump1D_of_odd {k : ℕ} (hk : Odd k) :
    (∫ x : ℝ, x ^ k * bump1D x) = 0 := by
  have hneg : (∫ x : ℝ, (-1 * x) ^ k * bump1D (-1 * x)) = ∫ y : ℝ, y ^ k * bump1D y := by
    rw [MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ ↦ y ^ k * bump1D y) (-1 : ℝ),
      inv_neg, inv_one, abs_neg, abs_one, one_smul]
  have hodd : (fun x : ℝ ↦ (-1 * x) ^ k * bump1D (-1 * x)) =
      fun x : ℝ ↦ -(x ^ k * bump1D x) := by
    ext x
    rw [neg_one_mul, hk.neg_pow, bump1D_even, neg_mul]
  rw [hodd, integral_neg] at hneg
  linarith

/-- Rescaled nodes $\lambda_j(t) \in (0, r)$ for $j \in \{0, \dots, K\}$:
$\lambda_0(t) = t r$ and $\lambda_j(t) = r / (j + 1)$ for $j \ge 1$. -/
private noncomputable def scaleNode (K : ℕ) (r t : ℝ) (j : Fin (K + 1)) : ℝ :=
  if j = 0 then t * r else r / ((j : ℕ) + 1 : ℝ)

private lemma scaleNode_zero (K : ℕ) (r t : ℝ) :
    scaleNode K r t 0 = t * r :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma scaleNode_of_ne_zero {K : ℕ} (r t : ℝ) {j : Fin (K + 1)} (hj : j ≠ 0) :
    scaleNode K r t j = r / ((j : ℕ) + 1 : ℝ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hj

private lemma scaleNode_pos {K : ℕ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (j : Fin (K + 1)) :
    0 < scaleNode K r t j := by
  by_cases hj : j = 0
  · subst hj
    rw [scaleNode_zero]
    positivity
  · rw [scaleNode_of_ne_zero r t hj]
    positivity

private lemma scaleNode_lt_rad {K : ℕ} {r t : ℝ} (hr : 0 < r) (ht1 : t < ((K + 2 : ℝ)⁻¹))
    (j : Fin (K + 1)) :
    scaleNode K r t j < r := by
  by_cases hj : j = 0
  · subst hj
    rw [scaleNode_zero]
    have hK : ((K + 2 : ℝ)⁻¹) < 1 := by
      rw [inv_lt_one_iff₀]
      right
      linarith [Nat.cast_nonneg (α := ℝ) K]
    nlinarith
  · rw [scaleNode_of_ne_zero r t hj]
    have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
    have hden : (1 : ℝ) < (j : ℕ) + 1 := by
      exact_mod_cast (show 1 < (j : ℕ) + 1 by omega)
    exact div_lt_self hr hden

private lemma scaleNode_inj {K : ℕ} {r t : ℝ} (hr : 0 < r) (ht1 : t < ((K + 2 : ℝ)⁻¹)) :
    Function.Injective (scaleNode K r t) := by
  intro i j hij
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · exfalso
    rw [scaleNode_zero, scaleNode_of_ne_zero r t hj] at hij
    have hj_le : ((j : ℕ) + 1 : ℝ) < K + 2 := by
      have : (j : ℕ) ≤ K := Nat.lt_succ_iff.mp j.isLt
      exact_mod_cast (show (j : ℕ) + 1 < K + 2 by omega)
    have h1 : t * r < ((K + 2 : ℝ)⁻¹) * r := mul_lt_mul_of_pos_right ht1 hr
    have h2 : ((K + 2 : ℝ)⁻¹) * r < r / ((j : ℕ) + 1 : ℝ) := by
      rw [inv_mul_eq_div]
      exact div_lt_div_of_pos_left hr (by positivity) hj_le
    linarith
  · exfalso
    rw [scaleNode_of_ne_zero r t hi, scaleNode_zero] at hij
    have hi_le : ((i : ℕ) + 1 : ℝ) < K + 2 := by
      have : (i : ℕ) ≤ K := Nat.lt_succ_iff.mp i.isLt
      exact_mod_cast (show (i : ℕ) + 1 < K + 2 by omega)
    have h1 : t * r < ((K + 2 : ℝ)⁻¹) * r := mul_lt_mul_of_pos_right ht1 hr
    have h2 : ((K + 2 : ℝ)⁻¹) * r < r / ((i : ℕ) + 1 : ℝ) := by
      rw [inv_mul_eq_div]
      exact div_lt_div_of_pos_left hr (by positivity) hi_le
    linarith
  · rw [scaleNode_of_ne_zero r t hi, scaleNode_of_ne_zero r t hj,
      div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' hr.ne', inv_inj] at hij
    have hnat : (i : ℕ) + 1 = (j : ℕ) + 1 := by exact_mod_cast hij
    exact Fin.ext (by omega)

/-- Squared nodes $u_j(t) = \lambda_j(t)^2$. -/
private noncomputable def sqNode (K : ℕ) (r t : ℝ) (j : Fin (K + 1)) : ℝ :=
  (scaleNode K r t j) ^ 2

private lemma sqNode_inj {K : ℕ} {r t : ℝ} (hr : 0 < r) (ht0 : 0 < t)
    (ht1 : t < ((K + 2 : ℝ)⁻¹)) :
    Function.Injective (sqNode K r t) := by
  intro i j hij
  have hsq : |scaleNode K r t i| = |scaleNode K r t j| :=
    abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hij)
  rw [abs_of_pos (scaleNode_pos hr ht0 i), abs_of_pos (scaleNode_pos hr ht0 j)] at hsq
  exact scaleNode_inj hr ht1 hsq

/-- Lagrange weights $c_j(t) = \prod_{i \neq j} \frac{-u_i(t)}{u_j(t) - u_i(t)}$ at $0$. -/
private noncomputable def lagrangeWeight (K : ℕ) (r t : ℝ) (j : Fin (K + 1)) : ℝ :=
  ∏ i ∈ Finset.univ.erase j, (-sqNode K r t i) / (sqNode K r t j - sqNode K r t i)

private lemma sum_lagrangeWeight_mul_pow {K : ℕ} {r t : ℝ} (hr : 0 < r) (ht0 : 0 < t)
    (ht1 : t < ((K + 2 : ℝ)⁻¹)) {m : ℕ} (hm : m ≤ K) :
    (∑ j : Fin (K + 1), lagrangeWeight K r t j * (sqNode K r t j) ^ m) =
      if m = 0 then 1 else 0 := by
  have hu : Set.InjOn (sqNode K r t) (Finset.univ : Finset (Fin (K + 1))) :=
    (sqNode_inj hr ht0 ht1).injOn
  have hdeg :
      (Polynomial.X ^ m : ℝ[X]).degree < (Finset.univ : Finset (Fin (K + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.degree_X_pow_le m)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hm))
  have hpoly : (Polynomial.X ^ m : ℝ[X]) =
      Lagrange.interpolate Finset.univ (sqNode K r t) (fun j ↦ (sqNode K r t j) ^ m) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hu hdeg fun j _ ↦ ?_
    simp
  have heval := congr_arg (Polynomial.eval (0 : ℝ)) hpoly
  rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow_eq, Lagrange.interpolate_eq_sum,
    Polynomial.eval_finsetSum] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, zero_sub, lagrangeWeight]
  rw [div_mul_eq_mul_div, mul_comm ((sqNode K r t j) ^ m), ← div_mul_eq_mul_div,
    ← Finset.prod_div_distrib]

private lemma lagrangeWeight_zero_at_zero {K : ℕ} {r : ℝ} (hr : 0 < r) :
    lagrangeWeight K r 0 0 = 1 := by
  unfold lagrangeWeight sqNode
  refine Finset.prod_eq_one fun i hi ↦ ?_
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have h0 : scaleNode K r 0 0 = 0 := by simp [scaleNode_zero]
  have hi_pos : 0 < (scaleNode K r 0 i) ^ 2 := by
    rw [scaleNode_of_ne_zero r 0 hi0]
    positivity
  rw [h0, zero_pow two_ne_zero, zero_sub, div_self (neg_ne_zero.mpr hi_pos.ne')]

private lemma lagrangeWeight_ne_zero_at_zero {K : ℕ} {r : ℝ} {j : Fin (K + 1)} (hj : j ≠ 0) :
    lagrangeWeight K r 0 j = 0 := by
  unfold lagrangeWeight sqNode
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ 0⟩) ?_
  have h0 : scaleNode K r 0 0 = 0 := by simp [scaleNode_zero]
  rw [h0, zero_pow two_ne_zero, neg_zero, zero_div]

private lemma continuousAt_sqNode {K : ℕ} (r : ℝ) (j : Fin (K + 1)) :
    ContinuousAt (fun t ↦ sqNode K r t j) 0 := by
  unfold sqNode
  by_cases hj : j = 0
  · subst hj
    simp only [scaleNode_zero]
    fun_prop
  · simp only [scaleNode_of_ne_zero r _ hj]
    exact continuousAt_const

private lemma continuousAt_lagrangeWeight {K : ℕ} {r : ℝ} (hr : 0 < r) (j : Fin (K + 1)) :
    ContinuousAt (fun t ↦ lagrangeWeight K r t j) 0 := by
  unfold lagrangeWeight
  have hprod : ∀ s : Finset (Fin (K + 1)),
      (∀ i ∈ s, i ≠ j) →
      ContinuousAt (fun t ↦ ∏ i ∈ s, (-sqNode K r t i) / (sqNode K r t j - sqNode K r t i)) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simpa using continuousAt_const
    | @insert i s hi_notMem ih =>
      intro hs
      have hij : i ≠ j := hs i (Finset.mem_insert_self i s)
      have hfactor : ContinuousAt
          (fun t ↦ (-sqNode K r t i) / (sqNode K r t j - sqNode K r t i)) 0 := by
        refine (continuousAt_sqNode r i).neg.div
          ((continuousAt_sqNode r j).sub (continuousAt_sqNode r i)) ?_
        rw [sub_ne_zero]
        unfold sqNode
        rcases eq_or_ne j 0 with rfl | hj
        · simp only [scaleNode_zero, zero_mul, zero_pow two_ne_zero, scaleNode_of_ne_zero r 0 hij]
          positivity
        · rcases eq_or_ne i 0 with rfl | hi0
          · simp only [scaleNode_zero, zero_mul, zero_pow two_ne_zero, scaleNode_of_ne_zero r 0 hj]
            positivity
          · simp only [scaleNode_of_ne_zero r 0 hj, scaleNode_of_ne_zero r 0 hi0]
            intro hsq
            have hpos_j : 0 < r / ((j : ℕ) + 1 : ℝ) := by positivity
            have hpos_i : 0 < r / ((i : ℕ) + 1 : ℝ) := by positivity
            have habs : |r / ((j : ℕ) + 1 : ℝ)| = |r / ((i : ℕ) + 1 : ℝ)| :=
              abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hsq)
            rw [abs_of_pos hpos_j, abs_of_pos hpos_i, div_eq_mul_inv, div_eq_mul_inv,
              mul_right_inj' hr.ne', inv_inj] at habs
            have hnat : (j : ℕ) + 1 = (i : ℕ) + 1 := by exact_mod_cast habs
            exact hij (Fin.ext (by omega))
      have hrest := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      have hmul : ContinuousAt (fun t ↦
          ((-sqNode K r t i) / (sqNode K r t j - sqNode K r t i)) *
            ∏ k ∈ s, (-sqNode K r t k) / (sqNode K r t j - sqNode K r t k)) 0 :=
        hfactor.mul hrest
      simpa [Finset.prod_insert hi_notMem] using hmul
  exact hprod (Finset.univ.erase j) fun i hi ↦ (Finset.mem_erase.mp hi).1

private lemma exists_good_scale_param {K : ℕ} {r ε : ℝ} (hr : 0 < r) (hε : 1 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ((K + 2 : ℝ)⁻¹) ∧
      (∑ j : Fin (K + 1), |lagrangeWeight K r t j|) < ε := by
  have hcont : ContinuousAt (fun t : ℝ ↦ ∑ j : Fin (K + 1), |lagrangeWeight K r t j|) 0 := by
    have hsum : ∀ s : Finset (Fin (K + 1)),
        ContinuousAt (fun t : ℝ ↦ ∑ j ∈ s, |lagrangeWeight K r t j|) 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using continuousAt_const
      | @insert j s hj_notMem ih =>
        have hadd : ContinuousAt
            (fun t : ℝ ↦ |lagrangeWeight K r t j| + ∑ i ∈ s, |lagrangeWeight K r t i|) 0 :=
          (continuousAt_lagrangeWeight hr j).norm.add ih
        simpa [Finset.sum_insert hj_notMem] using hadd
    exact hsum Finset.univ
  have hat0 : (∑ j : Fin (K + 1), |lagrangeWeight K r 0 j|) = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (K + 1))),
      lagrangeWeight_zero_at_zero hr, abs_one]
    have hrest : (∑ j ∈ Finset.univ.erase (0 : Fin (K + 1)), |lagrangeWeight K r 0 j|) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [lagrangeWeight_ne_zero_at_zero (Finset.mem_erase.mp hj).1, abs_zero]
    rw [hrest, add_zero]
  have hlt0 : (∑ j : Fin (K + 1), |lagrangeWeight K r 0 j|) < ε := by
    rw [hat0]
    exact hε
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (∑ j : Fin (K + 1), |lagrangeWeight K r t j|) < ε :=
    hcont.eventually (Iio_mem_nhds hlt0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let t : ℝ := min (δ / 2) ((K + 3 : ℝ)⁻¹)
  have ht_pos : 0 < t := by
    refine lt_min (half_pos hδ_pos) ?_
    positivity
  have ht_lt_K : t < ((K + 2 : ℝ)⁻¹) := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have ht_dist : dist t 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  exact ⟨t, ht_pos, ht_lt_K, hδ ht_dist⟩

/-- One-dimensional test function $\psi(x) = \sum_{j=0}^K c_j \lambda_j^{-1} \eta(x / \lambda_j)$
with vanishing moments up to order $N$, support in $(-r, r)$, $\int \psi = 1$, and
$\int |\psi| < \varepsilon$. -/
private noncomputable def bumpCombo1D (K : ℕ) (r t x : ℝ) : ℝ :=
  ∑ j : Fin (K + 1), lagrangeWeight K r t j * (scaleNode K r t j)⁻¹ *
    bump1D (x / scaleNode K r t j)

private lemma bumpCombo1D_contDiff (K : ℕ) (r t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpCombo1D K r t) := by
  unfold bumpCombo1D
  have hsum : ∀ s : Finset (Fin (K + 1)),
      ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ ∑ j ∈ s, lagrangeWeight K r t j * (scaleNode K r t j)⁻¹ *
        bump1D (x / scaleNode K r t j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using contDiff_const
    | @insert j s hj_notMem ih =>
      have hterm : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
          lagrangeWeight K r t j * (scaleNode K r t j)⁻¹ * bump1D (x / scaleNode K r t j)) :=
        contDiff_const.mul (bump1D_contDiff.comp (contDiff_id.div_const _))
      have hadd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
          (lagrangeWeight K r t j * (scaleNode K r t j)⁻¹ * bump1D (x / scaleNode K r t j)) +
            ∑ l ∈ s, lagrangeWeight K r t l * (scaleNode K r t l)⁻¹ *
              bump1D (x / scaleNode K r t l)) :=
        hterm.add ih
      simpa [Finset.sum_insert hj_notMem] using hadd
  exact hsum Finset.univ

private lemma bumpCombo1D_continuous (K : ℕ) (r t : ℝ) :
    Continuous (bumpCombo1D K r t) :=
  (bumpCombo1D_contDiff K r t).continuous

private lemma bumpCombo1D_even (K : ℕ) (r t x : ℝ) :
    bumpCombo1D K r t (-x) = bumpCombo1D K r t x := by
  unfold bumpCombo1D
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_div, bump1D_even]

private lemma bumpCombo1D_eq_zero_of_rad_le_abs {K : ℕ} {r t x : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (ht1 : t < ((K + 2 : ℝ)⁻¹)) (hx : r ≤ |x|) :
    bumpCombo1D K r t x = 0 := by
  unfold bumpCombo1D
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hlam_pos : 0 < scaleNode K r t j := scaleNode_pos hr ht0 j
  have hlam_lt : scaleNode K r t j < r := scaleNode_lt_rad hr ht1 j
  have habs : 1 ≤ |x / scaleNode K r t j| := by
    rw [abs_div, abs_of_pos hlam_pos, one_le_div hlam_pos]
    exact hlam_lt.le.trans hx
  rw [bump1D_eq_zero_of_one_le_abs habs, mul_zero]

private lemma bumpCombo1D_hasCompactSupport {K : ℕ} {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (ht1 : t < ((K + 2 : ℝ)⁻¹)) :
    HasCompactSupport (bumpCombo1D K r t) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -r) (b := r)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have hlt : |x| < r := by
    by_contra hge
    push Not at hge
    exact hx (bumpCombo1D_eq_zero_of_rad_le_abs hr ht0 ht1 hge)
  exact abs_le.mp hlt.le

private lemma hasCompactSupport_bump1D_div {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (fun x : ℝ ↦ bump1D (x / a)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -a) (b := a)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have hlt : |x / a| < 1 := by
    by_contra hge
    push Not at hge
    exact hx (bump1D_eq_zero_of_one_le_abs hge)
  rw [abs_div, abs_of_pos ha, div_lt_one ha] at hlt
  exact abs_le.mp hlt.le

private lemma integrable_finset_sum_of_integrable {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi_notMem ih =>
    have hi : Integrable (f i) volume := hf i (Finset.mem_insert_self i s)
    have hs := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : Integrable (fun x : ℝ ↦ f i x + ∑ j ∈ s, f j x) volume := hi.add hs
    simpa [Finset.sum_insert hi_notMem] using hadd

private lemma integral_finset_sum_of_integrable {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi_notMem ih =>
    have hi : Integrable (f i) volume := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, Integrable (f j) volume := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : Integrable (fun x : ℝ ↦ ∑ j ∈ s, f j x) volume :=
      integrable_finset_sum_of_integrable s f hs
    simp only [Finset.sum_insert hi_notMem]
    rw [MeasureTheory.integral_add hi hsum, ih hs]

private lemma integral_pow_mul_bumpCombo1D {K : ℕ} {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (k : ℕ) :
    (∫ x : ℝ, x ^ k * bumpCombo1D K r t x) =
      (∑ j : Fin (K + 1), lagrangeWeight K r t j * (scaleNode K r t j) ^ k) *
        ∫ y : ℝ, y ^ k * bump1D y := by
  have hterm_int : ∀ j : Fin (K + 1),
      Integrable (fun x : ℝ ↦ lagrangeWeight K r t j * (scaleNode K r t j)⁻¹ *
        (x ^ k * bump1D (x / scaleNode K r t j))) volume := by
    intro j
    have hcomp : HasCompactSupport (fun x : ℝ ↦ bump1D (x / scaleNode K r t j)) :=
      hasCompactSupport_bump1D_div (scaleNode_pos hr ht0 j)
    have hcont : Continuous (fun x : ℝ ↦ x ^ k * bump1D (x / scaleNode K r t j)) :=
      (continuous_pow k).mul (bump1D_continuous.comp (continuous_id.div_const _))
    exact (hcont.integrable_of_hasCompactSupport hcomp.mul_left).const_mul _
  have hfun : (fun x : ℝ ↦ x ^ k * bumpCombo1D K r t x) =
      fun x : ℝ ↦ ∑ j : Fin (K + 1), lagrangeWeight K r t j * (scaleNode K r t j)⁻¹ *
        (x ^ k * bump1D (x / scaleNode K r t j)) := by
    ext x
    unfold bumpCombo1D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, integral_finset_sum_of_integrable _ _ fun j _ ↦ hterm_int j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlam : 0 < scaleNode K r t j := scaleNode_pos hr ht0 j
  have hscale : (fun x : ℝ ↦ x ^ k * bump1D (x / scaleNode K r t j)) =
      fun x : ℝ ↦ (scaleNode K r t j) ^ k *
        ((x / scaleNode K r t j) ^ k * bump1D (x / scaleNode K r t j)) := by
    ext x
    rw [div_pow]
    field_simp [hlam.ne']
  rw [integral_const_mul, hscale, integral_const_mul,
    MeasureTheory.Measure.integral_comp_div (fun y : ℝ ↦ y ^ k * bump1D y) (scaleNode K r t j),
    smul_eq_mul, abs_of_pos hlam]
  field_simp [hlam.ne']

private lemma integral_bumpCombo1D {K : ℕ} {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (ht1 : t < ((K + 2 : ℝ)⁻¹)) :
    (∫ x : ℝ, bumpCombo1D K r t x) = 1 := by
  have h0 := integral_pow_mul_bumpCombo1D (K := K) hr ht0 0
  simp only [pow_zero, one_mul, mul_one, integral_bump1D] at h0
  have hsum := sum_lagrangeWeight_mul_pow hr ht0 ht1 (Nat.zero_le K)
  simp only [pow_zero, mul_one, ↓reduceIte] at hsum
  rw [h0, hsum]

private lemma integral_pow_mul_bumpCombo1D_eq_zero {N : ℕ} {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (ht1 : t < (((N / 2 : ℕ) : ℝ) + 2)⁻¹) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (∫ x : ℝ, x ^ k * bumpCombo1D (N / 2) r t x) = 0 := by
  rw [integral_pow_mul_bumpCombo1D hr ht0 k]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · have hm1 : 1 ≤ m := by omega
    have hmK : m ≤ N / 2 := by omega
    have hsum := sum_lagrangeWeight_mul_pow hr ht0 ht1 hmK
    rw [ite_eq_right_iff.mpr (by omega)] at hsum
    have hpow : (∑ j : Fin (N / 2 + 1), lagrangeWeight (N / 2) r t j *
        (scaleNode (N / 2) r t j) ^ (m + m)) =
        ∑ j : Fin (N / 2 + 1), lagrangeWeight (N / 2) r t j * (sqNode (N / 2) r t j) ^ m := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      unfold sqNode
      rw [← pow_mul, two_mul]
    rw [hpow, hsum, zero_mul]
  · rw [integral_pow_mul_bump1D_of_odd hodd, mul_zero]

private lemma one_le_integral_abs_bumpCombo1D {K : ℕ} {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (ht1 : t < ((K + 2 : ℝ)⁻¹)) :
    1 ≤ ∫ x : ℝ, |bumpCombo1D K r t x| := by
  calc
    (1 : ℝ) = |∫ x : ℝ, bumpCombo1D K r t x| := by rw [integral_bumpCombo1D hr ht0 ht1, abs_one]
    _ ≤ ∫ x : ℝ, |bumpCombo1D K r t x| := abs_integral_le_integral_abs

private lemma integral_abs_bumpCombo1D_le {K : ℕ} {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (ht1 : t < ((K + 2 : ℝ)⁻¹)) :
    (∫ x : ℝ, |bumpCombo1D K r t x|) ≤ ∑ j : Fin (K + 1), |lagrangeWeight K r t j| := by
  have hint_abs : Integrable (fun x : ℝ ↦ |bumpCombo1D K r t x|) volume :=
    (bumpCombo1D_continuous K r t).norm.integrable_of_hasCompactSupport
      (bumpCombo1D_hasCompactSupport hr ht0 ht1).norm
  have hterm_int : ∀ j : Fin (K + 1),
      Integrable (fun x : ℝ ↦ |lagrangeWeight K r t j| * (scaleNode K r t j)⁻¹ *
        bump1D (x / scaleNode K r t j)) volume := by
    intro j
    have hcomp : HasCompactSupport (fun x : ℝ ↦ bump1D (x / scaleNode K r t j)) :=
      hasCompactSupport_bump1D_div (scaleNode_pos hr ht0 j)
    have hcont : Continuous (fun x : ℝ ↦ bump1D (x / scaleNode K r t j)) :=
      bump1D_continuous.comp (continuous_id.div_const _)
    exact (hcont.integrable_of_hasCompactSupport hcomp).const_mul _
  have hsum_int : Integrable (fun x : ℝ ↦ ∑ j : Fin (K + 1),
      |lagrangeWeight K r t j| * (scaleNode K r t j)⁻¹ * bump1D (x / scaleNode K r t j)) volume :=
    integrable_finset_sum_of_integrable _ _ fun j _ ↦ hterm_int j
  have hpoint : ∀ x : ℝ, |bumpCombo1D K r t x| ≤ ∑ j : Fin (K + 1),
      |lagrangeWeight K r t j| * (scaleNode K r t j)⁻¹ * bump1D (x / scaleNode K r t j) := by
    intro x
    unfold bumpCombo1D
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hlam : 0 ≤ (scaleNode K r t j)⁻¹ := inv_nonneg.mpr (scaleNode_pos hr ht0 j).le
    have hb : 0 ≤ bump1D (x / scaleNode K r t j) := bump1D_nonneg _
    rw [abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_nonneg hb]
  calc
    (∫ x : ℝ, |bumpCombo1D K r t x|)
      ≤ ∫ x : ℝ, ∑ j : Fin (K + 1),
          |lagrangeWeight K r t j| * (scaleNode K r t j)⁻¹ * bump1D (x / scaleNode K r t j) :=
        integral_mono hint_abs hsum_int hpoint
    _ = ∑ j : Fin (K + 1), ∫ x : ℝ,
          |lagrangeWeight K r t j| * (scaleNode K r t j)⁻¹ * bump1D (x / scaleNode K r t j) :=
        integral_finset_sum_of_integrable _ _ fun j _ ↦ hterm_int j
    _ = ∑ j : Fin (K + 1), |lagrangeWeight K r t j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlam : 0 < scaleNode K r t j := scaleNode_pos hr ht0 j
        rw [integral_const_mul,
          MeasureTheory.Measure.integral_comp_div bump1D (scaleNode K r t j),
          smul_eq_mul, abs_of_pos hlam, integral_bump1D, mul_one, mul_assoc,
          inv_mul_cancel₀ hlam.ne', mul_one]

/-- Tensor product $\Psi(x) = \prod_{i=1}^d \psi(x_i) \in \mathbb{C}$ on $\mathbb{R}^d$. -/
private noncomputable def tensorBumpFn (d K : ℕ) (r t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ i : Fin d, (bumpCombo1D K r t (x i) : ℂ)

private lemma tensorBumpFn_contDiff (d K : ℕ) (r t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (tensorBumpFn d K r t) := by
  unfold tensorBumpFn
  have hprod : ∀ s : Finset (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i ∈ s, (bumpCombo1D K r t (x i) : ℂ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using contDiff_const
    | @insert i s hi_notMem ih =>
      let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        PiLp.proj (2 : ENNReal) (fun _ : Fin d ↦ ℝ) i
      have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
        proj.contDiff
      have hterm : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦
          (bumpCombo1D K r t (x i) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((bumpCombo1D_contDiff K r t).comp hcoord)
      have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦
          (bumpCombo1D K r t (x i) : ℂ) * ∏ j ∈ s, (bumpCombo1D K r t (x j) : ℂ)) :=
        hterm.mul ih
      simpa [Finset.prod_insert hi_notMem] using hmul
  exact hprod Finset.univ

private lemma norm_euclidean_le_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin d, |x i|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin d ↦ |x i|)
        fun _ _ ↦ abs_nonneg _
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, |x i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg x]

private lemma tensorBumpFn_eq_zero_of_mul_rad_le_norm {d K : ℕ} [NeZero d] {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (ht1 : t < ((K + 2 : ℝ)⁻¹)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : (d : ℝ) * r ≤ ‖x‖) :
    tensorBumpFn d K r t x = 0 := by
  have hex : ∃ i : Fin d, r ≤ |x i| := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (NeZero.pos d))
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hall i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    linarith [norm_euclidean_le_sum_abs x]
  obtain ⟨i, hi⟩ := hex
  unfold tensorBumpFn
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [bumpCombo1D_eq_zero_of_rad_le_abs hr ht0 ht1 hi, Complex.ofReal_zero]

private lemma tensorBumpFn_hasCompactSupport {d K : ℕ} [NeZero d] {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (ht1 : t < ((K + 2 : ℝ)⁻¹)) :
    HasCompactSupport (tensorBumpFn d K r t) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ((d : ℝ) * r)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (tensorBumpFn_eq_zero_of_mul_rad_le_norm hr ht0 ht1 hgt.le)

/-- Bundled smooth compactly supported tensor-product test function in
$\mathcal{D}(\mathbb{R}^d)$. -/
private noncomputable def tensorBumpTest {d K : ℕ} [NeZero d] {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (ht1 : t < ((K + 2 : ℝ)⁻¹)) : TestSpace d :=
  TestFunction.mk (tensorBumpFn d K r t) (tensorBumpFn_contDiff d K r t)
    (tensorBumpFn_hasCompactSupport hr ht0 ht1) (Set.subset_univ _)

private lemma tensorBumpTest_apply {d K : ℕ} [NeZero d] {r t : ℝ} (hr : 0 < r)
    (ht0 : 0 < t) (ht1 : t < ((K + 2 : ℝ)⁻¹)) (x : EuclideanSpace ℝ (Fin d)) :
    tensorBumpTest hr ht0 ht1 x = ∏ i : Fin d, (bumpCombo1D K r t (x i) : ℂ) :=
  rfl

/-! ## Properties of Basic Sets (`Theorem T: Properties of Basic Sets`) -/

/-- `(i)` of `Theorem T: Properties of Basic Sets`: every basic set $\mathcal{B}_n$ in
$\mathcal{D}(\mathbb{R}^d)$ ($d \ge 1$) is nonempty. -/
theorem basicSet_nonempty (d : ℕ) [NeZero d] (n : ℕ) :
    (basicSet d n).Nonempty := by
  cases n with
  | zero =>
    exact ⟨0, trivial⟩
  | succ m =>
    let N : ℕ := m + 1
    let K : ℕ := N / 2
    let r : ℝ := ((N : ℝ) * ((d : ℝ) + 1))⁻¹
    have hd_pos : 0 < d := NeZero.pos d
    have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hN_real : (0 : ℝ) < (N : ℝ) := by positivity
    have hr : 0 < r := by positivity
    have hbase_gt_one : (1 : ℝ) < 1 + (N : ℝ)⁻¹ := by
      linarith [inv_pos.mpr hN_real]
    have hε : (1 : ℝ) < (1 + (N : ℝ)⁻¹) ^ ((d : ℝ)⁻¹) :=
      Real.one_lt_rpow hbase_gt_one (inv_pos.mpr hd_real)
    obtain ⟨t, ht0, ht1, hweights⟩ := exists_good_scale_param hr hε
    let Ψ : TestSpace d := tensorBumpTest (K := K) hr ht0 ht1
    refine ⟨Ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [tensorBumpTest_apply, ← Complex.ofReal_prod, Complex.ofReal_im]
    · intro x
      simp only [Ψ, tensorBumpTest_apply, PiLp.neg_apply, bumpCombo1D_even]
    · intro x hx
      have hN_cast : ((m + 1 : ℝ)⁻¹) = ((N : ℝ)⁻¹) := by
        dsimp [N]
        push_cast
        rfl
      have hmul_lt : (d : ℝ) * r < ((N : ℝ)⁻¹) := by
        have hpos : 0 < (N : ℝ) * ((d : ℝ) + 1) := by positivity
        calc
          (d : ℝ) * r = (d : ℝ) / ((N : ℝ) * ((d : ℝ) + 1)) := div_eq_mul_inv _ _
          _ < ((d : ℝ) + 1) / ((N : ℝ) * ((d : ℝ) + 1)) :=
              div_lt_div_of_pos_right (by linarith) hpos
          _ = ((N : ℝ)⁻¹) := by
              rw [mul_comm (N : ℝ), div_mul_cancel_left₀ (by positivity)]
      exact tensorBumpFn_eq_zero_of_mul_rad_le_norm (K := K) hr ht0 ht1
        (hmul_lt.le.trans (hN_cast ▸ hx))
    · let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      have hmp : MeasurePreserving e.symm volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
      rw [← hmp.integral_comp']
      have hprod : (fun y : Fin d → ℝ ↦ Ψ (e.symm y)) =
          fun y : Fin d → ℝ ↦ ∏ i : Fin d, (bumpCombo1D K r t (y i) : ℂ) := by
        ext y
        simp [Ψ, tensorBumpTest_apply, e]
      rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (_ : Fin d) (s : ℝ) ↦ (bumpCombo1D K r t s : ℂ))]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [integral_complex_ofReal, integral_bumpCombo1D hr ht0 ht1, Complex.ofReal_one]
    · intro α hα1 hαm
      let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      have hmp : MeasurePreserving e.symm volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
      rw [← hmp.integral_comp']
      have hprod : (fun y : Fin d → ℝ ↦
          (monomialEval α (e.symm y) : ℂ) * Ψ (e.symm y)) =
          fun y : Fin d → ℝ ↦ ∏ i : Fin d,
            ((y i ^ α i * bumpCombo1D K r t (y i) : ℝ) : ℂ) := by
        ext y
        simp [Ψ, monomialEval_apply, tensorBumpTest_apply, e, Complex.ofReal_prod,
          ← Finset.prod_mul_distrib, Complex.ofReal_mul]
      rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (i : Fin d) (s : ℝ) ↦ ((s ^ α i * bumpCombo1D K r t s : ℝ) : ℂ))]
      have hex : ∃ i : Fin d, 1 ≤ α i := by
        by_contra hall
        push Not at hall
        have hzero : multiIndexNorm α = 0 := by
          rw [multiIndexNorm_apply]
          exact Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hall i)
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [integral_complex_ofReal]
      have hi₀N : α i₀ ≤ N :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans hαm
      rw [integral_pow_mul_bumpCombo1D_eq_zero hr ht0 ht1 hi₀ hi₀N, Complex.ofReal_zero]
    · let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      have hmp : MeasurePreserving e.symm volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
      rw [← hmp.integral_comp']
      have hprod : (fun y : Fin d → ℝ ↦ ‖Ψ (e.symm y)‖) =
          fun y : Fin d → ℝ ↦ ∏ i : Fin d, |bumpCombo1D K r t (y i)| := by
        ext y
        simp [Ψ, tensorBumpTest_apply, e, norm_prod, Complex.norm_real, Real.norm_eq_abs]
      rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (_ : Fin d) (s : ℝ) ↦ |bumpCombo1D K r t s|), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      exact one_le_pow₀ (one_le_integral_abs_bumpCombo1D hr ht0 ht1)
    · let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
      have hmp : MeasurePreserving e.symm volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
      rw [← hmp.integral_comp']
      have hprod : (fun y : Fin d → ℝ ↦ ‖Ψ (e.symm y)‖) =
          fun y : Fin d → ℝ ↦ ∏ i : Fin d, |bumpCombo1D K r t (y i)| := by
        ext y
        simp [Ψ, tensorBumpTest_apply, e, norm_prod, Complex.norm_real, Real.norm_eq_abs]
      rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (_ : Fin d) (s : ℝ) ↦ |bumpCombo1D K r t s|), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      have h1d : (∫ x : ℝ, |bumpCombo1D K r t x|) < (1 + (N : ℝ)⁻¹) ^ ((d : ℝ)⁻¹) :=
        (integral_abs_bumpCombo1D_le hr ht0 ht1).trans_lt hweights
      have h1d_nonneg : 0 ≤ ∫ x : ℝ, |bumpCombo1D K r t x| :=
        integral_nonneg fun _ ↦ abs_nonneg _
      have hrpow := Real.rpow_lt_rpow h1d_nonneg h1d hd_real
      rw [Real.rpow_natCast, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hd_real.ne',
        Real.rpow_one] at hrpow
      simpa [N] using hrpow

/-- `(ii)` of `Theorem T: Properties of Basic Sets`: the basic sets form a decreasing sequence
$\mathcal{B}_0 \supseteq \mathcal{B}_1 \supseteq \mathcal{B}_2 \supseteq \cdots$. -/
theorem basicSet_antitone (d : ℕ) :
    Antitone (basicSet d) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  cases n with
  | zero =>
    exact Set.subset_univ _
  | succ m =>
    intro φ hφ
    rw [mem_basicSet_succ_iff] at hφ ⊢
    obtain ⟨him, hsym, hsupp, hint, hmom, hl1_lo, hl1_hi⟩ := hφ
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinv_lt : (((m + 1 : ℕ) : ℝ) + 1)⁻¹ < ((m : ℝ) + 1)⁻¹ := by
      push_cast
      exact inv_strictAnti₀ hm1_pos (by linarith)
    refine ⟨him, hsym, ?_, hint, ?_, hl1_lo, hl1_hi.trans (by linarith)⟩
    · intro x hx
      exact hsupp x (hinv_lt.le.trans hx)
    · intro α hα1 hαm
      exact hmom α hα1 (hαm.trans (Nat.le_succ _))

/-- `(iii)` of `Theorem T: Properties of Basic Sets`: the intersection of all basic sets in
$\mathcal{D}(\mathbb{R}^d)$ ($d \ge 1$) is empty. -/
theorem basicSet_iInter_eq_empty (d : ℕ) [NeZero d] :
    (⋂ n : ℕ, basicSet d n) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro φ hφ
  have hmem : ∀ n : ℕ, φ ∈ basicSet d n := Set.mem_iInter.mp hφ
  have hzero_ne : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → φ x = 0 := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx_pos
    rw [one_div] at hk
    have hk' : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ‖x‖ := by
      push_cast
      exact hk.le
    exact eq_zero_of_mem_basicSet_of_inv_le_norm (Nat.succ_pos k) (hmem (k + 1)) hk'
  have hzero_at_zero : φ 0 = 0 := by
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    have he₀ : e₀ ≠ 0 := by
      intro h
      have hcoord : e₀ i₀ = (0 : EuclideanSpace ℝ (Fin d)) i₀ :=
        congr_fun (congr_arg WithLp.ofLp h) i₀
      simp [e₀, EuclideanSpace.single] at hcoord
    have hcont : Filter.Tendsto (fun t : ℝ ↦ φ (t • e₀)) (𝓝[≠] 0) (𝓝 (φ 0)) := by
      have hlim : Filter.Tendsto (fun t : ℝ ↦ t • e₀) (𝓝[≠] 0) (𝓝 ((0 : ℝ) • e₀)) :=
        (continuous_id.smul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [zero_smul] at hlim
      exact φ.continuous.continuousAt.tendsto.comp hlim
    have hev : (fun t : ℝ ↦ φ (t • e₀)) =ᶠ[𝓝[≠] 0] fun _ ↦ (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      exact hzero_ne (t • e₀) (smul_ne_zero ht he₀)
    exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' hev.symm)
  have hzero_all : ∀ x : EuclideanSpace ℝ (Fin d), φ x = 0 := by
    intro x
    by_cases hx : x = 0
    · exact hx ▸ hzero_at_zero
    · exact hzero_ne x hx
  have hint0 : (∫ x : EuclideanSpace ℝ (Fin d), φ x) = 0 := by
    simp [hzero_all]
  have hint1 : (∫ x : EuclideanSpace ℝ (Fin d), φ x) = (1 : ℂ) :=
    integral_eq_one_of_mem_basicSet zero_lt_one (hmem 1)
  rw [hint0] at hint1
  exact zero_ne_one hint1

/-! ## Basic Filter and Fixed Ultrafilter on $\mathcal{D}(\mathbb{R}^d)$ -/

/-- The basic set-theoretic filter $\mathcal{F}_{\mathcal{B}}$ on $\mathcal{D}(\mathbb{R}^d)$
generated by the sequence $(\mathcal{B}_n)_{n \in \mathbb{N}}$ (`Definition D: Basic filter`). -/
@[expose] def basicSetFilter (d : ℕ) : Set (Set (TestSpace d)) :=
  {Φ : Set (TestSpace d) | ∃ n : ℕ, basicSet d n ⊆ Φ}

theorem basicSetFilter_def (d : ℕ) :
    basicSetFilter d = {Φ : Set (TestSpace d) | ∃ n : ℕ, basicSet d n ⊆ Φ} :=
  rfl

@[simp]
theorem mem_basicSetFilter_iff {d : ℕ} {Φ : Set (TestSpace d)} :
    Φ ∈ basicSetFilter d ↔ ∃ n : ℕ, basicSet d n ⊆ Φ :=
  Iff.rfl

theorem basicSet_mem_basicSetFilter (d n : ℕ) :
    basicSet d n ∈ basicSetFilter d :=
  ⟨n, Subset.rfl⟩

theorem isSetFilter_basicSetFilter (d : ℕ) [NeZero d] :
    IsSetFilter (basicSetFilter d) := by
  refine ⟨⟨basicSet d 0, basicSet_mem_basicSetFilter d 0⟩, ?_, ?_, ?_⟩
  · rintro Φ Ψ ⟨n, hn⟩ hΦΨ
    exact ⟨n, hn.trans hΦΨ⟩
  · rintro Φ Ψ ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, Set.subset_inter ?_ ?_⟩
    · exact (basicSet_antitone d (Nat.le_max_left m n)).trans hm
    · exact (basicSet_antitone d (Nat.le_max_right m n)).trans hn
  · rintro ⟨n, hn⟩
    obtain ⟨φ, hφ⟩ := basicSet_nonempty d n
    exact hn hφ

theorem isCountablyIncompleteSeq_basicSetFilter (d : ℕ) [NeZero d] :
    IsCountablyIncompleteSeq (basicSetFilter d) :=
  ⟨basicSet d, basicSet_zero d, basicSet_antitone d, basicSet_mem_basicSetFilter d,
    basicSet_iInter_eq_empty d⟩

theorem isFreeSetFilter_basicSetFilter (d : ℕ) [NeZero d] :
    IsFreeSetFilter (basicSetFilter d) :=
  (isCountablyIncompleteSeq_basicSetFilter d).isFreeSetFilter

/-- The basic filter $\mathcal{F}_{\mathcal{B}}$ on $\mathcal{D}(\mathbb{R}^d)$ viewed as a
proper Mathlib `Filter`. -/
@[expose] def basicFilter (d : ℕ) [NeZero d] : Filter (TestSpace d) :=
  (isSetFilter_basicSetFilter d).toFilter

@[simp]
theorem mem_basicFilter_iff {d : ℕ} [NeZero d] {Φ : Set (TestSpace d)} :
    Φ ∈ basicFilter d ↔ ∃ n : ℕ, basicSet d n ⊆ Φ :=
  Iff.rfl

theorem basicSet_mem_basicFilter (d : ℕ) [NeZero d] (n : ℕ) :
    basicSet d n ∈ basicFilter d :=
  basicSet_mem_basicSetFilter d n

instance instNeBotBasicFilter (d : ℕ) [NeZero d] :
    (basicFilter d).NeBot :=
  (isSetFilter_basicSetFilter d).toFilter_neBot

theorem isFree_basicFilter (d : ℕ) [NeZero d] :
    (basicFilter d).IsFree :=
  (isFreeSetFilter_iff_toFilter_isFree (isSetFilter_basicSetFilter d)).mp
    (isFreeSetFilter_basicSetFilter d)

theorem isCountablyIncomplete_basicFilter (d : ℕ) [NeZero d] :
    (basicFilter d).IsCountablyIncomplete :=
  (isCountablyIncompleteSeq_basicSetFilter d).toFilter_isCountablyIncomplete
    (isSetFilter_basicSetFilter d)

/-- A fixed ultrafilter $\mathcal{U}$ on $\mathcal{D}(\mathbb{R}^d)$ extending the basic filter
$\mathcal{F}_{\mathcal{B}}$ (`Section 4`). -/
noncomputable def basicUltrafilter (d : ℕ) [NeZero d] : Ultrafilter (TestSpace d) :=
  Classical.choose (Ultrafilter.exists_le (basicFilter d))

theorem basicUltrafilter_le (d : ℕ) [NeZero d] :
    (basicUltrafilter d : Filter (TestSpace d)) ≤ basicFilter d :=
  Classical.choose_spec (Ultrafilter.exists_le (basicFilter d))

theorem basicSet_mem_basicUltrafilter (d : ℕ) [NeZero d] (n : ℕ) :
    basicSet d n ∈ (basicUltrafilter d : Filter (TestSpace d)) :=
  basicUltrafilter_le d (basicSet_mem_basicFilter d n)

theorem basicUltrafilter_isFree (d : ℕ) [NeZero d] :
    (basicUltrafilter d : Filter (TestSpace d)).IsFree :=
  (isFree_basicFilter d).of_le (basicUltrafilter_le d)

theorem basicUltrafilter_isCountablyIncomplete (d : ℕ) [NeZero d] :
    (basicUltrafilter d : Filter (TestSpace d)).IsCountablyIncomplete := by
  rw [Filter.isCountablyIncomplete_iff]
  refine ⟨Set.range (basicSet d), Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact basicSet_mem_basicUltrafilter d n
  · rw [Set.sInter_range, basicSet_iInter_eq_empty d]
    exact (basicUltrafilter d).empty_notMem

end Papers.arxiv_0809_4322
