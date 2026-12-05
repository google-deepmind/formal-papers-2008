module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Craig Calcaterra and Axel Boldt,
"Approximating with Gaussians", arXiv:0805.3795 (v1), https://arxiv.org/abs/0805.3795.
Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Vandermonde Finite Differences and Divided Backward Differences of Gaussians

This module formalizes the finite-difference and Gaussian derivative approximation machinery of
Craig Calcaterra and Axel Boldt, *Approximating with Gaussians* (`arXiv:0805.3795v1`):

1. **Gaussian function, derivatives, and `Lp` carriers**:
   The unnormalized Gaussian `Real.gaussianFun` (`x ↦ exp (-x ^ 2)`), its smoothness
   `Real.contDiff_gaussianFun`, polynomial-times-Gaussian envelope bounds
   `Real.exists_abs_iteratedDeriv_gaussian_le`, `MemLp` and `Integrable` membership for translated
   Gaussians and all higher derivatives (`Real.memLp_gaussianTranslate`,
   `Real.integrable_gaussianTranslate`, `Real.memLp_iteratedDeriv_gaussian`,
   `Real.integrable_iteratedDeriv_gaussian`), and the `L²(ℝ)` vectors
   `MeasureTheory.gaussianTranslateLp` and `MeasureTheory.gaussianDerivLp`.
2. **General `(n + 1)`-point Vandermonde finite differences (Appendix, Section 6)**:
   The factorial-scaled Vandermonde matrix `Real.scaledVandermondeMatrix`, its exact Vandermonde
   determinant formula `Real.det_scaledVandermondeMatrix`, invertibility for distinct stencil nodes
   `Real.isUnit_det_scaledVandermondeMatrix`, the linear-system finite-difference weights
   `Real.finiteDiffCoeffs` (`Real.mulVec_finiteDiffCoeffs`, `Real.eq_finiteDiffCoeffs_of_mulVec`),
   the general `(n + 1)`-point Taylor–Lagrange finite-difference formula with explicit derivative
   remainder `Real.exists_iteratedDeriv_eq_finiteDiff_sub_error`, and the closed-form binomial
   coefficients for forward (`Real.finiteDiffCoeffs_natCast_last`) and backward
   (`Real.finiteDiffCoeffs_neg_natCast_last`, `Real.exists_iteratedDeriv_eq_backwardDiff_sub_error`)
   stencils.
3. **`L^p`, `L^2`, and uniform backward-difference approximation of Gaussian derivatives**:
   Integrability `Real.integrable_rpow_abs_iteratedDeriv_gaussian_sub_backward_diff`, the `O(t)`
   divided backward-difference bound in `L^p(ℝ)` (`Real.exists_lp_div_backward_diff_gaussian_lt`
   and `Real.isBigO_lp_div_backward_diff_gaussian`), and its `L^2(ℝ)` and global uniform
   approximation corollaries (`MeasureTheory.exists_norm_gaussianDerivLp_sub_backward_diff_lt` and
   `Real.exists_uniform_iteratedDeriv_gaussian_sub_backward_diff_lt`).

## Main declarations

* `Real.gaussianFun`: the Gaussian function `x ↦ exp (-x ^ 2)` on `ℝ`.
* `Real.contDiff_gaussianFun`: smoothness of `Real.gaussianFun` of arbitrary order.
* `Real.exists_abs_iteratedDeriv_gaussian_le`: Gaussian decay envelope
  `|dⁿ/dxⁿ exp (-x ^ 2)| ≤ C * exp (-x ^ 2 / 2)`.
* `Real.memLp_gaussianTranslate`, `Real.integrable_gaussianTranslate`,
  `Real.memLp_iteratedDeriv_gaussian`, `Real.integrable_iteratedDeriv_gaussian`: `L^p` and `L^1`
  membership of translated Gaussians and iterated Gaussian derivatives.
* `MeasureTheory.gaussianTranslateLp`, `MeasureTheory.gaussianDerivLp`: `L²(ℝ)` carriers for
  `x ↦ exp (-(x - s) ^ 2)` and `dⁿ/dxⁿ exp (-x ^ 2)`.
* `Real.scaledVandermondeMatrix`, `Real.det_scaledVandermondeMatrix`,
  `Real.isUnit_det_scaledVandermondeMatrix`: the `(n + 1) × (n + 1)` scaled Vandermonde matrix,
  its determinant, and nonsingularity for injective nodes.
* `Real.finiteDiffCoeffs`, `Real.mulVec_finiteDiffCoeffs`, `Real.eq_finiteDiffCoeffs_of_mulVec`:
  finite-difference stencil coefficients solving the scaled Vandermonde linear system.
* `Real.exists_iteratedDeriv_eq_finiteDiff_sub_error`,
  `Real.exists_iteratedDeriv_eq_backwardDiff_sub_error`: `(n + 1)`-point Taylor–Lagrange
  derivative representations with exact Lagrange remainder (general and backward-difference forms).
* `Real.finiteDiffCoeffs_natCast_last`, `Real.finiteDiffCoeffs_neg_natCast_last`: explicit
  alternating binomial formulas for forward and backward `(n + 1)`-point `n`-th derivative stencils.
* `Real.integrable_rpow_abs_iteratedDeriv_gaussian_sub_backward_diff`,
  `Real.exists_lp_div_backward_diff_gaussian_lt`,
  `Real.isBigO_lp_div_backward_diff_gaussian`: `O(t)` `L^p(ℝ)` convergence rate for divided
  backward differences of `x ↦ exp (-x ^ 2)`.
* `MeasureTheory.exists_norm_gaussianDerivLp_sub_backward_diff_lt`,
  `Real.exists_uniform_iteratedDeriv_gaussian_sub_backward_diff_lt`: `L²(ℝ)` and uniform
  approximations of `dⁿ/dxⁿ exp (-x ^ 2)` by divided backward differences of shifted Gaussians.

## Source correspondence

* Section 1 (Equation (2)): divided backward-difference expansion of Gaussian derivatives
  via `MeasureTheory.gaussianTranslateLp`, `MeasureTheory.gaussianDerivLp`, and
  `MeasureTheory.exists_norm_gaussianDerivLp_sub_backward_diff_lt`.
* Section 2, Proposition 2:
  `Real.exists_iteratedDeriv_eq_backwardDiff_sub_error`,
  `Real.integrable_rpow_abs_iteratedDeriv_gaussian_sub_backward_diff`,
  `Real.exists_lp_div_backward_diff_gaussian_lt`,
  `Real.isBigO_lp_div_backward_diff_gaussian`, and
  `Real.exists_uniform_iteratedDeriv_gaussian_sub_backward_diff_lt`.
* Section 6, Appendix (Equations (8)–(9)): `Real.scaledVandermondeMatrix`,
  `Real.det_scaledVandermondeMatrix`, `Real.isUnit_det_scaledVandermondeMatrix`,
  `Real.finiteDiffCoeffs`, `Real.mulVec_finiteDiffCoeffs`, `Real.eq_finiteDiffCoeffs_of_mulVec`,
  `Real.exists_iteratedDeriv_eq_finiteDiff_sub_error`, `Real.finiteDiffCoeffs_natCast_last`, and
  `Real.finiteDiffCoeffs_neg_natCast_last`.

## Formalization notes

* Section 2, proof of Proposition 2 (lines 412–426 of `arXiv:0805.3795v1`):
  the displayed backward-difference remainder formula writes `k^{n+1}` in place of `(-k)^{n+1}`
  (omitting the `(-1)^{n+1}` sign factor) and states that all `ξ_k` lie between `x` and
  `x + n t` rather than between `x` and `x - k t`. Documented with counterexamples
  `Real.not_exists_backwardDiff_cube_eq_positive_pow` (`g(y) = y ^ 3`, `n = 2`) and
  `Real.not_exists_backwardDiff_gaussian_xi_mem_Icc_add` (`g(y) = exp (-y ^ 2)`, `n = 1`), and
  formalized cleanly in `Real.exists_iteratedDeriv_eq_backwardDiff_sub_error`.
* Section 6, Appendix (line 1668 of `arXiv:0805.3795v1`): the evaluated
  Taylor expansion writes `∑_{i=1}^n c_i k_i^{n+1} f^{(n+1)}(ξ_i)` with lower index `i = 1`
  instead of `i = 0` (omitting `c_0 k_0^{n+1} f^{(n+1)}(ξ_0)`, which vanishes only when `k_0 = 0`).
  Documented for non-zero initial node `nodes = ![1, 2]` by
  `Real.not_exists_finiteDiff_sum_drop_zero`, and formalized cleanly in
  `Real.exists_iteratedDeriv_eq_finiteDiff_sub_error`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_0805_3795

namespace Real

/-! ### 1. Gaussian function, polynomial-envelope derivative bounds, and `L^p` membership -/

/-- The standard unnormalized Gaussian function `x ↦ exp (-x ^ 2)` on `ℝ`. -/
noncomputable def gaussianFun (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2)

/-- Unfolded function-level definition of `Real.gaussianFun`. -/
theorem gaussianFun_def : gaussianFun = fun x : ℝ ↦ Real.exp (-x ^ 2) := by
  rfl

@[simp, grind =]
theorem gaussianFun_apply (x : ℝ) : gaussianFun x = Real.exp (-x ^ 2) := by
  rfl

/-- The Gaussian function `x ↦ exp (-x ^ 2)` is `C^m`-smooth for every smoothness order `m`. -/
theorem contDiff_gaussianFun {m : WithTop ℕ∞} : ContDiff ℝ m gaussianFun := by
  rw [gaussianFun_def]
  exact Real.contDiff_exp.comp (contDiff_id.pow 2).neg

/-- The Gaussian function `x ↦ exp (-x ^ 2)` is continuous on `ℝ`. -/
theorem continuous_gaussianFun : Continuous gaussianFun :=
  (contDiff_gaussianFun (m := ⊤)).continuous

private noncomputable def gaussianDerivPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => Polynomial.derivative (gaussianDerivPoly n) - 2 * Polynomial.X * gaussianDerivPoly n

private lemma iteratedDeriv_gaussian_eq_eval_mul_exp (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x =
      (gaussianDerivPoly n).eval x * Real.exp (-x ^ 2) := by
  induction n generalizing x with
  | zero => simp [gaussianDerivPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) =
      fun y : ℝ ↦ (gaussianDerivPoly n).eval y * Real.exp (-y ^ 2) from funext ih]
    have hd_poly : HasDerivAt (fun y : ℝ ↦ (gaussianDerivPoly n).eval y)
        ((Polynomial.derivative (gaussianDerivPoly n)).eval x) x :=
      (gaussianDerivPoly n).hasDerivAt x
    have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2))
        (Real.exp (-x ^ 2) * -(2 * x ^ (2 - 1) * 1)) x :=
      ((hasDerivAt_id x).pow 2).neg.exp
    rw [(hd_poly.fun_mul hd_exp).deriv]
    simp only [gaussianDerivPoly, Nat.add_one_sub_one, pow_one, mul_one, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

private lemma abs_eval_le_sum_mul_one_add_abs_pow (P : Polynomial ℝ) (x : ℝ) :
    |P.eval x| ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (1 + |x|) ^ P.natDegree := by
  rw [P.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : |x| ^ i ≤ (1 + |x|) ^ i :=
    pow_le_pow_left₀ (abs_nonneg x) (by linarith) i
  have h2 : (1 + |x|) ^ i ≤ (1 + |x|) ^ P.natDegree :=
    pow_le_pow_right₀ (by linarith [abs_nonneg x]) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  exact h1.trans h2

/-- Every iterated derivative `dⁿ/dxⁿ exp (-x ^ 2)` is bounded in absolute value by a positive
constant multiple of the half-width Gaussian envelope `exp (-x ^ 2 / 2)`. -/
theorem exists_abs_iteratedDeriv_gaussian_le (n : ℕ) :
    ∃ C > 0, ∀ x : ℝ,
      |iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x| ≤ C * Real.exp (-x ^ 2 / 2) := by
  let P := gaussianDerivPoly n
  let m := P.natDegree
  let A : ℝ := ∑ i ∈ Finset.range (m + 1), |P.coeff i|
  let B : ℝ := (m.factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ m * Real.exp (1 / 2)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A * B + 1, by nlinarith, fun x ↦ ?_⟩
  rw [iteratedDeriv_gaussian_eq_eval_mul_exp, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpoly := abs_eval_le_sum_mul_one_add_abs_pow P x
  have hdecay : (1 + |x|) ^ m * Real.exp (-(1 / 2 : ℝ) * |x| ^ 2) ≤ B :=
    TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (a := 1 / 2) (by norm_num) m
  have hexp_split : Real.exp (-x ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * |x| ^ 2) * Real.exp (-x ^ 2 / 2) := by
    rw [← Real.exp_add, sq_abs]
    congr 1
    ring
  calc
    |P.eval x| * Real.exp (-x ^ 2)
      ≤ (A * (1 + |x|) ^ m) * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = A * ((1 + |x|) ^ m * Real.exp (-(1 / 2 : ℝ) * |x| ^ 2)) * Real.exp (-x ^ 2 / 2) := by
        rw [hexp_split]
        ring
    _ ≤ A * B * Real.exp (-x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay hA) (Real.exp_pos _).le
    _ ≤ (A * B + 1) * Real.exp (-x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma memLp_of_abs_le_const_mul_exp_neg_mul_sq {g : ℝ → ℝ} (hg : Continuous g)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (s : ℝ)
    (hbound : ∀ x : ℝ, |g x| ≤ C * Real.exp (-a * (x - s) ^ 2)) (p : ℝ≥0∞) :
    MemLp g p volume := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · simp [MemLp, hg.aestronglyMeasurable]
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine memLp_top_of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hexp_le : Real.exp (-a * (x - s) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg (x - s)]
    exact (hbound x).trans (mul_le_of_le_one_right hC hexp_le)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  rw [← integrable_norm_rpow_iff hg.aestronglyMeasurable hp₀ hp_top]
  have hdom : Integrable (fun x : ℝ ↦ C ^ p.toReal * Real.exp (-(a * p.toReal) * (x - s) ^ 2))
      volume :=
    ((integrable_exp_neg_mul_sq (mul_pos ha hq)).comp_sub_right s).const_mul (C ^ p.toReal)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
  calc
    |g x| ^ p.toReal ≤ (C * Real.exp (-a * (x - s) ^ 2)) ^ p.toReal :=
      Real.rpow_le_rpow (abs_nonneg _) (hbound x) hq.le
    _ = C ^ p.toReal * (Real.exp (-a * (x - s) ^ 2)) ^ p.toReal :=
      Real.mul_rpow hC (Real.exp_pos _).le
    _ = C ^ p.toReal * Real.exp (-(a * p.toReal) * (x - s) ^ 2) := by
      rw [← Real.exp_mul]
      congr 2
      ring

/-- Every translated Gaussian `x ↦ exp (-(x - s) ^ 2)` belongs to `L^p(ℝ)` for all `p : ℝ≥0∞`. -/
theorem memLp_gaussianTranslate (s : ℝ) (p : ℝ≥0∞) :
    MemLp (fun x : ℝ ↦ Real.exp (-(x - s) ^ 2)) p volume := by
  refine memLp_of_abs_le_const_mul_exp_neg_mul_sq (by fun_prop) zero_le_one zero_lt_one s
    (fun x ↦ ?_) p
  rw [abs_of_pos (Real.exp_pos _), one_mul, neg_one_mul]

/-- Every translated Gaussian `x ↦ exp (-(x - s) ^ 2)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_gaussianTranslate (s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(x - s) ^ 2)) volume :=
  memLp_one_iff_integrable.mp (memLp_gaussianTranslate s 1)

/-- Every iterated derivative `dⁿ/dxⁿ exp (-x ^ 2)` belongs to `L^p(ℝ)` for all `p : ℝ≥0∞`. -/
theorem memLp_iteratedDeriv_gaussian (n : ℕ) (p : ℝ≥0∞) :
    MemLp (iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2))) p volume := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_iteratedDeriv_gaussian_le n
  have hcont : Continuous (iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2))) :=
    (contDiff_gaussianFun (m := ⊤)).continuous_iteratedDeriv n (by simp)
  refine memLp_of_abs_le_const_mul_exp_neg_mul_sq hcont hC.le (by norm_num : (0 : ℝ) < 1 / 2) 0
    (fun x ↦ ?_) p
  simpa [sub_zero, div_eq_inv_mul] using hbound x

/-- Every iterated derivative `dⁿ/dxⁿ exp (-x ^ 2)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_iteratedDeriv_gaussian (n : ℕ) :
    Integrable (iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2))) volume :=
  memLp_one_iff_integrable.mp (memLp_iteratedDeriv_gaussian n 1)

end Real

namespace MeasureTheory

/-- The translated Gaussian `x ↦ exp (-(x - s) ^ 2)` packaged as an element of `L²(ℝ)`. -/
noncomputable def gaussianTranslateLp (s : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (Real.memLp_gaussianTranslate s 2).toLp (fun x : ℝ ↦ Real.exp (-(x - s) ^ 2))

/-- Explicit `MemLp.toLp` definition of `MeasureTheory.gaussianTranslateLp`. -/
theorem gaussianTranslateLp_def (s : ℝ) :
    gaussianTranslateLp s =
      (Real.memLp_gaussianTranslate s 2).toLp (fun x : ℝ ↦ Real.exp (-(x - s) ^ 2)) := by
  rfl

/-- Almost-everywhere pointwise representative of `MeasureTheory.gaussianTranslateLp`. -/
theorem coeFn_gaussianTranslateLp (s : ℝ) :
    (gaussianTranslateLp s : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ Real.exp (-(x - s) ^ 2) :=
  MemLp.coeFn_toLp (Real.memLp_gaussianTranslate s 2)

/-- The `n`-th derivative `dⁿ/dxⁿ exp (-x ^ 2)` packaged as an element of `L²(ℝ)`. -/
noncomputable def gaussianDerivLp (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (Real.memLp_iteratedDeriv_gaussian n 2).toLp
    (iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)))

/-- Explicit `MemLp.toLp` definition of `MeasureTheory.gaussianDerivLp`. -/
theorem gaussianDerivLp_def (n : ℕ) :
    gaussianDerivLp n =
      (Real.memLp_iteratedDeriv_gaussian n 2).toLp
        (iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2))) := by
  rfl

/-- Almost-everywhere pointwise representative of `MeasureTheory.gaussianDerivLp`. -/
theorem coeFn_gaussianDerivLp (n : ℕ) :
    (gaussianDerivLp n : ℝ → ℝ) =ᵐ[volume]
      iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) :=
  MemLp.coeFn_toLp (Real.memLp_iteratedDeriv_gaussian n 2)

@[simp, grind =]
theorem gaussianDerivLp_zero : gaussianDerivLp 0 = gaussianTranslateLp 0 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_gaussianDerivLp 0, coeFn_gaussianTranslateLp 0] with x hx₁ hx₂
  simp [hx₁, hx₂]

end MeasureTheory

namespace Real

/-! ### 2. General `(n + 1)`-point Vandermonde finite differences -/

/-- The `(n + 1) × (n + 1)` factorial-scaled Vandermonde matrix with `(j, i)`-entry
`nodes i ^ j / j!`, governing `(n + 1)`-point finite-difference approximations. -/
noncomputable def scaledVandermondeMatrix {n : ℕ} (nodes : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j i ↦ (nodes i) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)

/-- Unfolded `Matrix.of` definition of `Real.scaledVandermondeMatrix`. -/
theorem scaledVandermondeMatrix_def {n : ℕ} (nodes : Fin (n + 1) → ℝ) :
    scaledVandermondeMatrix nodes =
      Matrix.of fun (j i : Fin (n + 1)) ↦ (nodes i) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ) := by
  rfl

@[simp, grind =]
theorem scaledVandermondeMatrix_apply {n : ℕ} (nodes : Fin (n + 1) → ℝ) (j i : Fin (n + 1)) :
    scaledVandermondeMatrix nodes j i = (nodes i) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ) := by
  rfl

private lemma prod_fin_factorial_eq_prod_Icc :
    ∀ n : ℕ, (∏ j : Fin (n + 1), ((j : ℕ).factorial : ℝ)) =
      ∏ i ∈ Finset.Icc 2 n, (i.factorial : ℝ)
  | 0 => by simp
  | 1 => by simp [Fin.prod_univ_two]
  | n + 2 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_fin_factorial_eq_prod_Icc (n + 1)]
    have hIcc : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm]

/-- The determinant of `Real.scaledVandermondeMatrix nodes` equals the Vandermonde product
`∏_{0 ≤ i < j ≤ n} (nodes j - nodes i)` divided by `∏_{2 ≤ i ≤ n} i!`. -/
theorem det_scaledVandermondeMatrix {n : ℕ} (nodes : Fin (n + 1) → ℝ) :
    (scaledVandermondeMatrix nodes).det =
      (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (nodes j - nodes i)) /
        ∏ i ∈ Finset.Icc 2 n, (i.factorial : ℝ) := by
  have hmat : scaledVandermondeMatrix nodes =
      Matrix.of fun (j i : Fin (n + 1)) ↦
        (((j : ℕ).factorial : ℝ))⁻¹ * (Matrix.vandermonde nodes)ᵀ j i := by
    ext j i
    simp [div_eq_inv_mul]
  rw [hmat, Matrix.det_mul_column, Matrix.det_transpose, Matrix.det_vandermonde,
    Finset.prod_inv_distrib, prod_fin_factorial_eq_prod_Icc, inv_mul_eq_div]

/-- Whenever the stencil nodes `nodes` are pairwise distinct, the determinant of
`Real.scaledVandermondeMatrix nodes` is a unit in `ℝ`. -/
theorem isUnit_det_scaledVandermondeMatrix {n : ℕ} {nodes : Fin (n + 1) → ℝ}
    (hnodes : Function.Injective nodes) : IsUnit (scaledVandermondeMatrix nodes).det := by
  rw [isUnit_iff_ne_zero, det_scaledVandermondeMatrix, ← Matrix.det_vandermonde]
  refine div_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hnodes) ?_
  exact (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos i)).ne'

/-- The finite-difference coefficient vector `(scaledVandermondeMatrix nodes)⁻¹ *ᵥ Pi.single k 1`
approximating the `k`-th derivative on the `(n + 1)`-point stencil `nodes`. -/
noncomputable def finiteDiffCoeffs {n : ℕ} (nodes : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    Fin (n + 1) → ℝ :=
  (scaledVandermondeMatrix nodes)⁻¹ *ᵥ Pi.single k 1

/-- Unfolded matrix-inverse definition of `Real.finiteDiffCoeffs`. -/
theorem finiteDiffCoeffs_def {n : ℕ} (nodes : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    finiteDiffCoeffs nodes k = (scaledVandermondeMatrix nodes)⁻¹ *ᵥ Pi.single k 1 := by
  rfl

/-- For pairwise distinct stencil nodes, `Real.finiteDiffCoeffs nodes k` solves the linear system
`scaledVandermondeMatrix nodes *ᵥ c = Pi.single k 1`. -/
theorem mulVec_finiteDiffCoeffs {n : ℕ} {nodes : Fin (n + 1) → ℝ}
    (hnodes : Function.Injective nodes) (k : Fin (n + 1)) :
    scaledVandermondeMatrix nodes *ᵥ finiteDiffCoeffs nodes k = Pi.single k 1 := by
  rw [finiteDiffCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_scaledVandermondeMatrix hnodes), Matrix.one_mulVec]

/-- Uniqueness of the finite-difference coefficient vector solving
`scaledVandermondeMatrix nodes *ᵥ c = Pi.single k 1` for pairwise distinct stencil nodes. -/
theorem eq_finiteDiffCoeffs_of_mulVec {n : ℕ} {nodes : Fin (n + 1) → ℝ}
    (hnodes : Function.Injective nodes) {k : Fin (n + 1)} {c : Fin (n + 1) → ℝ}
    (hc : scaledVandermondeMatrix nodes *ᵥ c = Pi.single k 1) :
    c = finiteDiffCoeffs nodes k := by
  calc
    c = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
    _ = ((scaledVandermondeMatrix nodes)⁻¹ * scaledVandermondeMatrix nodes) *ᵥ c := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_det_scaledVandermondeMatrix hnodes)]
    _ = (scaledVandermondeMatrix nodes)⁻¹ *ᵥ (scaledVandermondeMatrix nodes *ᵥ c) := by
        rw [Matrix.mulVec_mulVec]
    _ = finiteDiffCoeffs nodes k := by rw [hc, finiteDiffCoeffs_def]

private lemma sum_finiteDiffCoeffs_mul_pow_div_factorial {n : ℕ} {nodes : Fin (n + 1) → ℝ}
    (hnodes : Function.Injective nodes) (k j : Fin (n + 1)) :
    (∑ i : Fin (n + 1),
        finiteDiffCoeffs nodes k i * ((nodes i) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ))) =
      if j = k then 1 else 0 := by
  have h := congr_fun (mulVec_finiteDiffCoeffs hnodes k) j
  simp only [Matrix.mulVec, dotProduct, scaledVandermondeMatrix_apply, Pi.single_apply] at h
  convert h using 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma exists_taylor_lagrange_step {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f)
    (x h : ℝ) :
    ∃ ξ ∈ Set.uIcc x (x + h),
      f (x + h) =
        (∑ j : Fin (n + 1),
          (h ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) * iteratedDeriv (j : ℕ) f x) +
        (h ^ (n + 1) / ((n + 1).factorial : ℝ)) * iteratedDeriv (n + 1) f ξ := by
  rcases eq_or_ne h 0 with rfl | hh
  · refine ⟨x, Set.left_mem_uIcc, ?_⟩
    rw [add_zero, zero_pow (Nat.succ_ne_zero n), zero_div, zero_mul, add_zero,
      Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      have hj_ne : (j : ℕ) ≠ 0 := Fin.val_ne_of_ne hj0
      simp [zero_pow hj_ne]
    · simp
  · have hx_ne : x ≠ x + h := fun heq ↦ hh (by linarith)
    obtain ⟨ξ, hξ_open, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hx_ne hf.contDiffOn
    refine ⟨ξ, Set.uIoo_subset_uIcc_self hξ_open, ?_⟩
    have hu : UniqueDiffOn ℝ (Set.uIcc x (x + h)) := uniqueDiffOn_uIcc hx_ne
    have htaylor : taylorWithinEval f n (Set.uIcc x (x + h)) x (x + h) =
        ∑ j : Fin (n + 1),
          (h ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) * iteratedDeriv (j : ℕ) f x := by
      rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hderiv : iteratedDerivWithin (j : ℕ) f (Set.uIcc x (x + h)) x =
          iteratedDeriv (j : ℕ) f x := by
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv hu _ Set.left_mem_uIcc]
        exact (hf.of_le (by norm_cast; omega)).contDiffAt
      rw [hderiv, add_sub_cancel_left, smul_eq_mul, inv_mul_eq_div]
    rw [htaylor, add_sub_cancel_left] at hrem
    rw [sub_eq_iff_eq_add'.mp hrem]
    ring

/-- General `(n + 1)`-point Taylor–Lagrange finite-difference formula: for any `C^{n+1}` function
`f : ℝ → ℝ`, pairwise distinct stencil nodes `nodes : Fin (n + 1) → ℝ`, derivative order
`k : Fin (n + 1)`, nonzero step `t ≠ 0`, and base point `x : ℝ`, there exist intermediate points
`ξ i ∈ uIcc x (x + nodes i * t)` expressing `f^{(k)}(x)` as the divided `(n + 1)`-point difference
minus the explicit `O(t^{n+1-k})` Lagrange remainder. -/
theorem exists_iteratedDeriv_eq_finiteDiff_sub_error {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1) f) {nodes : Fin (n + 1) → ℝ}
    (hnodes : Function.Injective nodes) (k : Fin (n + 1)) {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ∃ ξ : Fin (n + 1) → ℝ,
      (∀ i, ξ i ∈ Set.uIcc x (x + nodes i * t)) ∧
      iteratedDeriv k f x =
        (1 / t ^ (k : ℕ)) *
          (∑ i : Fin (n + 1), finiteDiffCoeffs nodes k i * f (x + nodes i * t)) -
        (t ^ (n + 1 - (k : ℕ)) / ((n + 1).factorial : ℝ)) *
          ∑ i : Fin (n + 1),
            finiteDiffCoeffs nodes k i * (nodes i) ^ (n + 1) * iteratedDeriv (n + 1) f (ξ i) := by
  choose ξ hξ_mem hξ_eq using fun i : Fin (n + 1) ↦
    exists_taylor_lagrange_step hf x (nodes i * t)
  refine ⟨ξ, hξ_mem, ?_⟩
  let c := finiteDiffCoeffs nodes k
  have hsum : (∑ i : Fin (n + 1), c i * f (x + nodes i * t)) =
      t ^ (k : ℕ) * iteratedDeriv k f x +
        (t ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          ∑ i : Fin (n + 1), c i * (nodes i) ^ (n + 1) * iteratedDeriv (n + 1) f (ξ i) := by
    calc
      (∑ i : Fin (n + 1), c i * f (x + nodes i * t))
        = ∑ i : Fin (n + 1),
            (∑ j : Fin (n + 1),
              c i * (((nodes i * t) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) *
                iteratedDeriv (j : ℕ) f x)) +
          ∑ i : Fin (n + 1),
            c i * (((nodes i * t) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
              iteratedDeriv (n + 1) f (ξ i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hξ_eq i, mul_add, Finset.mul_sum]
      _ = (∑ j : Fin (n + 1),
            (t ^ (j : ℕ) * iteratedDeriv (j : ℕ) f x) *
              ∑ i : Fin (n + 1), c i * ((nodes i) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ))) +
          (t ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            ∑ i : Fin (n + 1), c i * (nodes i) ^ (n + 1) * iteratedDeriv (n + 1) f (ξ i) := by
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_pow]
            ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_pow]
            ring
      _ = t ^ (k : ℕ) * iteratedDeriv k f x +
          (t ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            ∑ i : Fin (n + 1), c i * (nodes i) ^ (n + 1) * iteratedDeriv (n + 1) f (ξ i) := by
          congr 1
          have hcollapse : ∀ j : Fin (n + 1),
              (t ^ (j : ℕ) * iteratedDeriv (j : ℕ) f x) *
                (∑ i : Fin (n + 1), c i * ((nodes i) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ))) =
              if j = k then t ^ (k : ℕ) * iteratedDeriv k f x else 0 := by
            intro j
            rw [sum_finiteDiffCoeffs_mul_pow_div_factorial hnodes k j]
            split_ifs with hjk
            · subst hjk; ring
            · ring
          simp [hcollapse]
  have htk_ne : t ^ (k : ℕ) ≠ 0 := pow_ne_zero (k : ℕ) ht
  have hpow_split : t ^ (n + 1) = t ^ (k : ℕ) * t ^ (n + 1 - (k : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt k.isLt)]
  rw [show c = finiteDiffCoeffs nodes k from rfl] at hsum
  rw [hsum, hpow_split]
  field_simp [htk_ne]
  ring

private lemma finiteDiffCoeffs_neg {n : ℕ} {nodes : Fin (n + 1) → ℝ}
    (hnodes : Function.Injective nodes) (k : Fin (n + 1)) (i : Fin (n + 1)) :
    finiteDiffCoeffs (fun m ↦ -nodes m) k i = (-1 : ℝ) ^ (k : ℕ) * finiteDiffCoeffs nodes k i := by
  have hneg_inj : Function.Injective (fun m ↦ -nodes m) :=
    neg_injective.comp hnodes
  refine congr_fun (eq_finiteDiffCoeffs_of_mulVec hneg_inj (k := k)
    (c := fun m ↦ (-1 : ℝ) ^ (k : ℕ) * finiteDiffCoeffs nodes k m) ?_).symm i
  ext j
  have hrow : (scaledVandermondeMatrix (fun m ↦ -nodes m) *ᵥ
      fun m ↦ (-1 : ℝ) ^ (k : ℕ) * finiteDiffCoeffs nodes k m) j =
      (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (k : ℕ) *
        (scaledVandermondeMatrix nodes *ᵥ finiteDiffCoeffs nodes k) j := by
    simp only [Matrix.mulVec, dotProduct, scaledVandermondeMatrix_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [neg_pow]
    ring
  rw [hrow, mulVec_finiteDiffCoeffs hnodes k]
  by_cases hjk : j = k
  · subst hjk
    simp [← mul_pow]
  · simp [Pi.single_eq_of_ne hjk]

/-- Closed-form alternating binomial coefficients for the `(n + 1)`-point forward-difference
approximation to the `n`-th derivative (`nodes i = i`). -/
@[simp, grind =]
theorem finiteDiffCoeffs_natCast_last {n : ℕ} (i : Fin (n + 1)) :
    finiteDiffCoeffs (fun m : Fin (n + 1) ↦ (m : ℝ)) (Fin.last n) i =
      (-1 : ℝ) ^ (n - (i : ℕ)) * (Nat.choose n i : ℝ) := by
  have hinj : Function.Injective (fun m : Fin (n + 1) ↦ (m : ℝ)) :=
    fun a b hab ↦ Fin.ext (Nat.cast_injective hab)
  refine congr_fun (eq_finiteDiffCoeffs_of_mulVec hinj (k := Fin.last n)
    (c := fun m : Fin (n + 1) ↦ (-1 : ℝ) ^ (n - (m : ℕ)) * (Nat.choose n m : ℝ)) ?_).symm i
  ext j
  simp only [Matrix.mulVec, dotProduct, scaledVandermondeMatrix_apply]
  have hsum_eq : (∑ m : Fin (n + 1),
        ((m : ℝ) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) *
          ((-1 : ℝ) ^ (n - (m : ℕ)) * (Nat.choose n m : ℝ))) =
      (((j : ℕ).factorial : ℝ))⁻¹ *
        ((fwdDiff (1 : ℝ))^[n] (fun r : ℝ ↦ r ^ (j : ℕ)) 0) := by
    rw [fwdDiff_iter_eq_sum_shift,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        ((k : ℝ) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) *
          ((-1 : ℝ) ^ (n - k) * (Nat.choose n k : ℝ))) (n + 1),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    ring
  rw [hsum_eq]
  rcases Nat.lt_or_eq_of_le (Fin.le_last j) with hlt | heq
  · have hj_ne : j ≠ Fin.last n := Fin.ne_of_lt hlt
    rw [Fin.val_last] at hlt
    rw [fwdDiff_iter_pow_eq_zero_of_lt hlt, Pi.zero_apply, mul_zero, Pi.single_eq_of_ne hj_ne]
  · have hjeq : j = Fin.last n := Fin.ext heq
    subst hjeq
    simp only [Fin.val_last, fwdDiff_iter_eq_factorial, Pi.natCast_def, Pi.single_eq_same]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Closed-form alternating binomial coefficients for the `(n + 1)`-point backward-difference
approximation to the `n`-th derivative (`nodes i = -i`). -/
@[simp, grind =]
theorem finiteDiffCoeffs_neg_natCast_last {n : ℕ} (i : Fin (n + 1)) :
    finiteDiffCoeffs (fun m : Fin (n + 1) ↦ -(m : ℝ)) (Fin.last n) i =
      (-1 : ℝ) ^ (i : ℕ) * (Nat.choose n i : ℝ) := by
  have hinj : Function.Injective (fun m : Fin (n + 1) ↦ (m : ℝ)) :=
    fun a b hab ↦ Fin.ext (Nat.cast_injective hab)
  rw [finiteDiffCoeffs_neg hinj (Fin.last n) i, Fin.val_last, finiteDiffCoeffs_natCast_last]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - (i : ℕ)) = (-1 : ℝ) ^ (i : ℕ) := by
    have hsplit : n = (n - (i : ℕ)) + (i : ℕ) := (Nat.sub_add_cancel (Fin.le_last i)).symm
    conv_lhs => lhs; rw [hsplit, pow_add]
    rw [mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [← mul_assoc, hsign]

/-- Exact backward-difference Taylor–Lagrange remainder identity for `C^{n+1}` functions on `ℝ`,
specializing `Real.exists_iteratedDeriv_eq_finiteDiff_sub_error` to `nodes i = -i` and
`k = Fin.last n`. The remainder carries `(-(i : ℝ)) ^ (n + 1)` and intermediate points
`ξ i ∈ uIcc x (x - i * t)`. -/
theorem exists_iteratedDeriv_eq_backwardDiff_sub_error {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1) f) {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ∃ ξ : Fin (n + 1) → ℝ,
      (∀ i : Fin (n + 1), ξ i ∈ Set.uIcc x (x - (i : ℝ) * t)) ∧
      iteratedDeriv n f x =
        (1 / t ^ n) * ∑ i : Fin (n + 1),
          (-1 : ℝ) ^ (i : ℕ) * (Nat.choose n i : ℝ) * f (x - (i : ℝ) * t) -
        (t / ((n + 1).factorial : ℝ)) * ∑ i : Fin (n + 1),
          (-1 : ℝ) ^ (i : ℕ) * (Nat.choose n i : ℝ) * (-(i : ℝ)) ^ (n + 1) *
            iteratedDeriv (n + 1) f (ξ i) := by
  have hinj : Function.Injective (fun m : Fin (n + 1) ↦ -(m : ℝ)) :=
    neg_injective.comp fun a b hab ↦ Fin.ext (Nat.cast_injective hab)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_iteratedDeriv_eq_finiteDiff_sub_error hf hinj (Fin.last n) ht x
  refine ⟨ξ, fun i ↦ ?_, ?_⟩
  · simpa only [neg_mul, ← sub_eq_add_neg] using hξ_mem i
  · have hlast : (Fin.last n : ℕ) = n := Fin.val_last n
    have hsub1 : n + 1 - n = 1 := Nat.add_sub_cancel_left n 1
    simp only [hlast, hsub1, pow_one, finiteDiffCoeffs_neg_natCast_last, neg_mul,
      ← sub_eq_add_neg] at hξ_eq
    exact hξ_eq

/-- Counterexample for the missing `(-1) ^ (n + 1)` sign factor in the backward-difference remainder
display of Section 2 (proof of Proposition 2, `arXiv:0805.3795v1`, lines 412–425): for `n = 2`,
`g(y) = y ^ 3`, `x = 0`, and `t = 1`, replacing `(-k) ^ (n + 1)` by `k ^ (n + 1)` fails for every
`ξ : Fin 3 → ℝ`. -/
theorem not_exists_backwardDiff_cube_eq_positive_pow :
    let g : ℝ → ℝ := fun y ↦ y ^ 3
    ¬ ∃ ξ : Fin 3 → ℝ,
      iteratedDeriv 2 g 0 =
        (1 / (1 : ℝ) ^ 2) * ∑ k : Fin 3,
          (-1 : ℝ) ^ (k : ℕ) * (Nat.choose 2 k : ℝ) * g (0 - (k : ℝ) * 1) -
        (1 / ((2 + 1).factorial : ℝ)) * ∑ k : Fin 3,
          (-1 : ℝ) ^ (k : ℕ) * (Nat.choose 2 k : ℝ) * (k : ℝ) ^ (2 + 1) *
            iteratedDeriv (2 + 1) g (ξ k) := by
  intro g ⟨ξ, hξ⟩
  have hd1 : iteratedDeriv 1 g = fun y : ℝ ↦ 3 * y ^ 2 := by
    funext y
    rw [iteratedDeriv_one]
    exact ((hasDerivAt_pow 3 y).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 g = fun y : ℝ ↦ 6 * y := by
    funext y
    rw [iteratedDeriv_succ, hd1]
    exact (((hasDerivAt_pow 2 y).const_mul 3).congr_deriv (by ring)).deriv
  have hd3 : ∀ y : ℝ, iteratedDeriv 3 g y = 6 := fun y ↦ by
    rw [iteratedDeriv_succ, hd2]
    exact (((hasDerivAt_id y).const_mul 6).congr_deriv (by ring)).deriv
  rw [hd2] at hξ
  dsimp only at hξ
  rw [mul_zero] at hξ
  simp_rw [hd3, Fin.sum_univ_three] at hξ
  dsimp [g] at hξ
  norm_num [Nat.factorial] at hξ

/-- Counterexample for the intermediate-point interval in the backward-difference remainder display
of Section 2 (proof of Proposition 2, `arXiv:0805.3795v1`, lines 412–426): for `g(y) = exp (-y ^
2)`,
`n = 1`, `x = 1`, and `t = 1`, no `ξ : Fin 2 → ℝ` with `ξ k ∈ [x, x + n * t] = [1, 2]` satisfies
the displayed identity. -/
theorem not_exists_backwardDiff_gaussian_xi_mem_Icc_add :
    let g : ℝ → ℝ := fun y ↦ Real.exp (-y ^ 2)
    ¬ ∃ ξ : Fin 2 → ℝ, (∀ k : Fin 2, ξ k ∈ Set.Icc (1 : ℝ) (1 + (1 : ℝ) * 1)) ∧
      iteratedDeriv 1 g 1 =
        (1 / (1 : ℝ) ^ 1) * ∑ k : Fin 2,
          (-1 : ℝ) ^ (k : ℕ) * (Nat.choose 1 k : ℝ) * g (1 - (k : ℝ) * 1) -
        (1 / ((1 + 1).factorial : ℝ)) * ∑ k : Fin 2,
          (-1 : ℝ) ^ (k : ℕ) * (Nat.choose 1 k : ℝ) * (k : ℝ) ^ (1 + 1) *
            iteratedDeriv (1 + 1) g (ξ k) := by
  intro g ⟨ξ, hξ_mem, hξ⟩
  have hd1 : iteratedDeriv 1 g 1 = -2 * Real.exp (-1) := by
    dsimp [g]
    rw [iteratedDeriv_gaussian_eq_eval_mul_exp]
    simp [gaussianDerivPoly]
  have hd2_pos : 0 < iteratedDeriv 2 g (ξ 1) := by
    dsimp [g]
    rw [iteratedDeriv_gaussian_eq_eval_mul_exp]
    have heval2 : (gaussianDerivPoly 2).eval (ξ 1) = 4 * (ξ 1) ^ 2 - 2 := by
      simp [gaussianDerivPoly]
      ring
    rw [heval2]
    have hge1 : (1 : ℝ) ≤ ξ 1 := (hξ_mem 1).1
    have hcoeff_pos : 0 < 4 * (ξ 1) ^ 2 - 2 := by nlinarith
    exact mul_pos hcoeff_pos (Real.exp_pos _)
  rw [hd1] at hξ
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hξ
  dsimp [g] at hξ
  norm_num [Nat.factorial] at hξ
  have hlt : 3 * Real.exp (-1) < 1 := by linarith
  have hexp_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [hexp_inv] at hlt
  have h3_lt : 3 < Real.exp 1 := by
    have h := mul_lt_mul_of_pos_right hlt (Real.exp_pos 1)
    rwa [mul_assoc, inv_mul_cancel₀ (Real.exp_pos 1).ne', mul_one, one_mul] at h
  linarith [Real.exp_one_lt_d9]

/-- Counterexample for the omitted `i = 0` remainder term in the Section 6 Appendix
finite-difference identity (`arXiv:0805.3795v1`, line 1668): for `n = 1`, `k = 1`, distinct
nodes `nodes = ![1, 2]`, `f(y) = y ^ 2`, `x = 0`, and `t = 1`, omitting the `i = 0` term from the
remainder sum fails for every `ξ : Fin 2 → ℝ`, whereas summing from `i = 0` matches
`Real.exists_iteratedDeriv_eq_finiteDiff_sub_error`. -/
theorem not_exists_finiteDiff_sum_drop_zero :
    let nodes : Fin 2 → ℝ := ![1, 2]
    let f : ℝ → ℝ := fun y ↦ y ^ 2
    let c := finiteDiffCoeffs nodes (Fin.last 1)
    Function.Injective nodes ∧ ContDiff ℝ 2 f ∧
      ¬ ∃ ξ : Fin 2 → ℝ,
        ∑ i : Fin 2, c i * f (0 + nodes i * 1) =
          (1 : ℝ) ^ 1 * iteratedDeriv 1 f 0 +
            ((1 : ℝ) ^ 2 / ((1 + 1).factorial : ℝ)) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ)),
                c i * (nodes i) ^ 2 * iteratedDeriv 2 f (ξ i) := by
  intro nodes f c
  have hinj : Function.Injective nodes := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [nodes]
  have hcont : ContDiff ℝ 2 f := contDiff_id.pow 2
  refine ⟨hinj, hcont, fun ⟨ξ, hξ⟩ ↦ ?_⟩
  have hc_eq : c = ![-1, 1] := by
    refine (eq_finiteDiffCoeffs_of_mulVec hinj (k := Fin.last 1) (c := ![-1, 1]) ?_).symm
    ext j
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, scaledVandermondeMatrix_apply, nodes, Fin.sum_univ_two]
    norm_num
  have hd1 : iteratedDeriv 1 f = fun y : ℝ ↦ 2 * y := by
    funext y
    rw [iteratedDeriv_one]
    exact ((hasDerivAt_pow 2 y).congr_deriv (by ring)).deriv
  have hd2 : ∀ y : ℝ, iteratedDeriv 2 f y = 2 := fun y ↦ by
    rw [iteratedDeriv_succ, hd1]
    exact (((hasDerivAt_id y).const_mul 2).congr_deriv (by ring)).deriv
  rw [hd1] at hξ
  simp_rw [hd2] at hξ
  rw [hc_eq] at hξ
  have hfilter : (Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ))) = {1} := by decide
  rw [hfilter, Finset.sum_singleton] at hξ
  simp [Fin.sum_univ_two, nodes, f, Nat.factorial] at hξ
  norm_num at hξ

/-! ### 3. Divided backward-difference approximation of Gaussian derivatives -/

private lemma memLp_gaussian_backward_diff_error (n : ℕ) (t : ℝ) (q : ℝ≥0∞) :
    MemLp (fun x : ℝ ↦
      iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
        (1 / t ^ n) * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) *
            Real.exp (-(x - (k : ℝ) * t) ^ 2)) q volume := by
  have hsum : MemLp (fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(x - (k : ℝ) * t) ^ 2)) q volume := by
    simpa only [mul_assoc] using
      memLp_finsetSum (Finset.range (n + 1)) fun k _ ↦
        (memLp_gaussianTranslate ((k : ℝ) * t) q).const_mul
          ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ))
  exact (memLp_iteratedDeriv_gaussian n q).sub (hsum.const_mul (1 / t ^ n))

/-- For every derivative order `n : ℕ`, step `t : ℝ`, and exponent `0 < p`, the `p`-th power of
the pointwise error between `dⁿ/dxⁿ exp (-x ^ 2)` and its `(n + 1)`-point divided backward
difference is Lebesgue integrable on `ℝ`. -/
theorem integrable_rpow_abs_iteratedDeriv_gaussian_sub_backward_diff
    (n : ℕ) (t : ℝ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ ↦
      |iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
        (1 / t ^ n) * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) *
            Real.exp (-(x - (k : ℝ) * t) ^ 2)| ^ p) volume := by
  have hmem := memLp_gaussian_backward_diff_error n t (ENNReal.ofReal p)
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint := hmem.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hint

private lemma abs_sub_le_of_mem_uIcc {a b z : ℝ} (hz : z ∈ Set.uIcc a b) :
    |z - a| ≤ |b - a| := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hz
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith [hz.2]
  · rw [Set.uIcc_of_ge hba] at hz
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hba)]
    linarith [hz.1]

private lemma exists_pointwise_backward_diff_gaussian_bound (n : ℕ) :
    ∃ B > 0, ∀ {t : ℝ}, t ≠ 0 → |t| < 1 → ∀ x : ℝ,
      |iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
        (1 / t ^ n) * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(x - (k : ℝ) * t) ^ 2)| ≤
        (B * |t|) * Real.exp (-x ^ 2 / 4) := by
  obtain ⟨M, hM, hM_bound⟩ := exists_abs_iteratedDeriv_gaussian_le (n + 1)
  let A : ℝ := (M * Real.exp ((n : ℝ) ^ 2 / 2) / ((n + 1).factorial : ℝ)) *
    ∑ i : Fin (n + 1), (Nat.choose n i : ℝ) * (i : ℝ) ^ (n + 1)
  have hA_nn : 0 ≤ A := by
    dsimp [A]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)
  refine ⟨A + 1, by linarith, fun {t} ht ht1 x ↦ ?_⟩
  have hinj : Function.Injective (fun i : Fin (n + 1) ↦ -(i : ℝ)) :=
    neg_injective.comp fun a b hab ↦ Fin.ext (Nat.cast_injective hab)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    exists_iteratedDeriv_eq_finiteDiff_sub_error
      (contDiff_gaussianFun (m := (n + 1 : ℕ))) hinj (Fin.last n) ht x
  have hdiff_eq : iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
      (1 / t ^ n) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(x - (k : ℝ) * t) ^ 2) =
      -(t / ((n + 1).factorial : ℝ)) * ∑ i : Fin (n + 1),
        ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose n i : ℝ)) * (-(i : ℝ)) ^ (n + 1) *
          iteratedDeriv (n + 1) (fun y : ℝ ↦ Real.exp (-y ^ 2)) (ξ i) := by
    have hsum_rew : (∑ i : Fin (n + 1),
          finiteDiffCoeffs (fun m : Fin (n + 1) ↦ -(m : ℝ)) (Fin.last n) i *
            gaussianFun (x + -(i : ℝ) * t)) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(x - (k : ℝ) * t) ^ 2) := by
      simp_rw [finiteDiffCoeffs_neg_natCast_last, gaussianFun_apply]
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(x + -(k : ℝ) * t) ^ 2))
        (n + 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have harg : x + -(k : ℝ) * t = x - (k : ℝ) * t := by ring
      rw [harg]
    have hlast : (Fin.last n : ℕ) = n := Fin.val_last n
    have hexp_sub : n + 1 - n = 1 := Nat.add_sub_cancel_left n 1
    rw [hsum_rew, hlast, hexp_sub, pow_one] at hξ_eq
    simp only [gaussianFun_def, finiteDiffCoeffs_neg_natCast_last] at hξ_eq
    rw [hξ_eq]
    ring
  rw [hdiff_eq, abs_mul, abs_neg, abs_div, Nat.abs_cast]
  have hterm : ∀ i : Fin (n + 1),
      |((-1 : ℝ) ^ (i : ℕ) * (Nat.choose n i : ℝ)) * (-(i : ℝ)) ^ (n + 1) *
          iteratedDeriv (n + 1) (fun y : ℝ ↦ Real.exp (-y ^ 2)) (ξ i)| ≤
        ((Nat.choose n i : ℝ) * (i : ℝ) ^ (n + 1)) *
          (M * Real.exp ((n : ℝ) ^ 2 / 2) * Real.exp (-x ^ 2 / 4)) := by
    intro i
    have hdist : |ξ i - x| ≤ (n : ℝ) := by
      have hu := abs_sub_le_of_mem_uIcc (hξ_mem i)
      have h1 : |x + -(i : ℝ) * t - x| = (i : ℝ) * |t| := by
        rw [add_sub_cancel_left, abs_mul, abs_neg, Nat.abs_cast]
      have hi_le : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Fin.le_last i)
      calc
        |ξ i - x| ≤ (i : ℝ) * |t| := h1 ▸ hu
        _ ≤ (i : ℝ) * 1 := mul_le_mul_of_nonneg_left ht1.le (Nat.cast_nonneg _)
        _ ≤ (n : ℝ) := by linarith
    have hsq_dist : (x - ξ i) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have habs : |x - ξ i| ≤ (n : ℝ) := by rwa [abs_sub_comm]
      have hp := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa only [sq_abs] using hp
    have hexp_shift : Real.exp (-ξ i ^ 2 / 2) ≤
        Real.exp ((n : ℝ) ^ 2 / 2) * Real.exp (-x ^ 2 / 4) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hquad : x ^ 2 ≤ 2 * (x - ξ i) ^ 2 + 2 * ξ i ^ 2 := by
        nlinarith [sq_nonneg ((x - ξ i) - ξ i)]
      linarith
    have hderiv_le : |iteratedDeriv (n + 1) (fun y : ℝ ↦ Real.exp (-y ^ 2)) (ξ i)| ≤
        M * Real.exp ((n : ℝ) ^ 2 / 2) * Real.exp (-x ^ 2 / 4) :=
      (hM_bound (ξ i)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp_shift hM.le)
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_pow, abs_neg, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hderiv_le (by positivity)
  have hsum_le : |∑ i : Fin (n + 1),
        ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose n i : ℝ)) * (-(i : ℝ)) ^ (n + 1) *
          iteratedDeriv (n + 1) (fun y : ℝ ↦ Real.exp (-y ^ 2)) (ξ i)| ≤
      (∑ i : Fin (n + 1), (Nat.choose n i : ℝ) * (i : ℝ) ^ (n + 1)) *
        (M * Real.exp ((n : ℝ) ^ 2 / 2) * Real.exp (-x ^ 2 / 4)) := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
  calc
    |t| / ((n + 1).factorial : ℝ) * |∑ i : Fin (n + 1),
        ((-1 : ℝ) ^ (i : ℕ) * (Nat.choose n i : ℝ)) * (-(i : ℝ)) ^ (n + 1) *
          iteratedDeriv (n + 1) (fun y : ℝ ↦ Real.exp (-y ^ 2)) (ξ i)|
      ≤ (|t| / ((n + 1).factorial : ℝ)) *
          ((∑ i : Fin (n + 1), (Nat.choose n i : ℝ) * (i : ℝ) ^ (n + 1)) *
            (M * Real.exp ((n : ℝ) ^ 2 / 2) * Real.exp (-x ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (A * |t|) * Real.exp (-x ^ 2 / 4) := by
        dsimp [A]
        ring
    _ ≤ ((A + 1) * |t|) * Real.exp (-x ^ 2 / 4) := by
        have ht_nn : 0 ≤ |t| := abs_nonneg t
        exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

/-- The `L^p(ℝ)` norm of the difference between `dⁿ/dxⁿ exp (-x ^ 2)` and its `(n + 1)`-point
divided backward difference is `O(t)` as `t → 0` (`t ≠ 0`), for every `n : ℕ` and `0 < p`. -/
theorem exists_lp_div_backward_diff_gaussian_lt (n : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ K > 0, ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ →
      |(∫ x : ℝ, |iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
        (1 / t ^ n) * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) *
            Real.exp (-(x - (k : ℝ) * t) ^ 2)| ^ p) ^ (1 / p)| < K * |t| := by
  obtain ⟨B, hB, hB_pt⟩ := exists_pointwise_backward_diff_gaussian_bound n
  let Ip : ℝ := ∫ x : ℝ, Real.exp (-(p / 4) * x ^ 2)
  have hIp_pos : 0 < Ip := by
    dsimp [Ip]
    rw [integral_gaussian (p / 4)]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity))
  refine ⟨B * Ip ^ (1 / p) + 1, by positivity, 1, zero_lt_one, fun t ht_pos ht_lt ↦ ?_⟩
  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
  let err : ℝ → ℝ := fun x ↦
    iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
      (1 / t ^ n) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(x - (k : ℝ) * t) ^ 2)
  have hint_lhs : Integrable (fun x : ℝ ↦ |err x| ^ p) volume :=
    integrable_rpow_abs_iteratedDeriv_gaussian_sub_backward_diff n t hp
  have hint_rhs : Integrable (fun x : ℝ ↦ (B * |t|) ^ p * Real.exp (-(p / 4) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < p / 4)).const_mul ((B * |t|) ^ p)
  have hpt_rpow : ∀ x : ℝ, |err x| ^ p ≤ (B * |t|) ^ p * Real.exp (-(p / 4) * x ^ 2) := by
    intro x
    calc
      |err x| ^ p ≤ ((B * |t|) * Real.exp (-x ^ 2 / 4)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (hB_pt ht_ne ht_lt x) hp.le
      _ = (B * |t|) ^ p * (Real.exp (-x ^ 2 / 4)) ^ p :=
        Real.mul_rpow (by positivity) (Real.exp_pos _).le
      _ = (B * |t|) ^ p * Real.exp (-(p / 4) * x ^ 2) := by
        rw [← Real.exp_mul]
        congr 2
        ring
  have hint_nonneg : 0 ≤ ∫ x : ℝ, |err x| ^ p :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hint_le : (∫ x : ℝ, |err x| ^ p) ≤ (B * |t|) ^ p * Ip := by
    simpa only [integral_const_mul] using integral_mono hint_lhs hint_rhs hpt_rpow
  have hrpow_nonneg : 0 ≤ (∫ x : ℝ, |err x| ^ p) ^ (1 / p) :=
    Real.rpow_nonneg hint_nonneg (1 / p)
  rw [abs_of_nonneg hrpow_nonneg]
  calc
    (∫ x : ℝ, |err x| ^ p) ^ (1 / p)
      ≤ ((B * |t|) ^ p * Ip) ^ (1 / p) :=
        Real.rpow_le_rpow hint_nonneg hint_le (by positivity)
    _ = ((B * |t|) ^ p) ^ (1 / p) * Ip ^ (1 / p) :=
        Real.mul_rpow (by positivity) hIp_pos.le
    _ = (B * Ip ^ (1 / p)) * |t| := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one]
        ring
    _ < (B * Ip ^ (1 / p) + 1) * |t| :=
        mul_lt_mul_of_pos_right (by linarith) ht_pos

/-- Asymptotic `IsBigO` formulation of the `L^p(ℝ)` divided backward-difference bound for
`dⁿ/dxⁿ exp (-x ^ 2)` on the punctured neighborhood filter `𝓝[≠] 0`. -/
theorem isBigO_lp_div_backward_diff_gaussian (n : ℕ) {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦
      (∫ x : ℝ, |iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
        (1 / t ^ n) * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) *
            Real.exp (-(x - (k : ℝ) * t) ^ 2)| ^ p) ^ (1 / p))
      =O[nhdsWithin 0 {0}ᶜ] id := by
  obtain ⟨K, _, δ, hδ, hbound⟩ := exists_lp_div_backward_diff_gaussian_lt n hp
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ), self_mem_nhdsWithin]
    with t ht_ball ht_ne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
  rw [Set.mem_compl_singleton_iff] at ht_ne
  simpa only [Real.norm_eq_abs, id_eq] using (hbound t (abs_pos.mpr ht_ne) ht_ball).le

/-- Uniform approximation of `dⁿ/dxⁿ exp (-x ^ 2)` across all `x : ℝ` by `(n + 1)`-point divided
backward differences of shifted Gaussians as `t → 0` (`t ≠ 0`). -/
theorem exists_uniform_iteratedDeriv_gaussian_sub_backward_diff_lt
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ → ∀ x : ℝ,
      |iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
        ∑ k ∈ Finset.range (n + 1),
          (((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) / t ^ n) *
            Real.exp (-(x - (k : ℝ) * t) ^ 2)| < ε := by
  obtain ⟨B, hB, hB_pt⟩ := exists_pointwise_backward_diff_gaussian_bound n
  refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hB), fun t ht ht_lt x ↦ ?_⟩
  have ht1 : |t| < 1 := ht_lt.trans_le (min_le_left _ _)
  have htB : |t| < ε / B := ht_lt.trans_le (min_le_right _ _)
  have hsum_eq : (∑ k ∈ Finset.range (n + 1),
        (((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) / t ^ n) *
          Real.exp (-(x - (k : ℝ) * t) ^ 2)) =
      (1 / t ^ n) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(x - (k : ℝ) * t) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hexp_le : Real.exp (-x ^ 2 / 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  rw [hsum_eq]
  calc
    |iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
        (1 / t ^ n) * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(x - (k : ℝ) * t) ^ 2)|
      ≤ (B * |t|) * Real.exp (-x ^ 2 / 4) := hB_pt ht ht1 x
    _ ≤ (B * |t|) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ < B * (ε / B) := by rw [mul_one]; exact mul_lt_mul_of_pos_left htB hB
    _ = ε := mul_div_cancel₀ ε hB.ne'

end Real

namespace MeasureTheory

/-- Approximation of `gaussianDerivLp n` in `L²(ℝ)` norm by `(n + 1)`-point divided backward
differences of translated Gaussians `gaussianTranslateLp (k * t)` for small `t ≠ 0`. -/
theorem exists_norm_gaussianDerivLp_sub_backward_diff_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ‖gaussianDerivLp n - ∑ k ∈ Finset.range (n + 1),
        (((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) / t ^ n) •
          gaussianTranslateLp ((k : ℝ) * t)‖ < ε := by
  obtain ⟨K, hK, δ, hδ, hbound⟩ :=
    Real.exists_lp_div_backward_diff_gaussian_lt n (p := 2) zero_lt_two
  refine ⟨min δ (ε / K), lt_min hδ (div_pos hε hK), fun t ht ht_lt ↦ ?_⟩
  have ht_δ : |t| < δ := ht_lt.trans_le (min_le_left _ _)
  have ht_K : |t| < ε / K := ht_lt.trans_le (min_le_right _ _)
  let u : Lp ℝ 2 (volume : Measure ℝ) :=
    gaussianDerivLp n - ∑ k ∈ Finset.range (n + 1),
      (((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) / t ^ n) • gaussianTranslateLp ((k : ℝ) * t)
  let err : ℝ → ℝ := fun x ↦
    iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
      (1 / t ^ n) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * Real.exp (-(x - (k : ℝ) * t) ^ 2)
  have hu_ae : (u : ℝ → ℝ) =ᵐ[volume] err := by
    have hsum_ae : ⇑(∑ k ∈ Finset.range (n + 1),
        (((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) / t ^ n) • gaussianTranslateLp ((k : ℝ) * t))
        =ᵐ[volume] fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          (((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) / t ^ n) *
            Real.exp (-(x - (k : ℝ) * t) ^ 2) := by
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      filter_upwards [Filter.eventually_all.mpr fun k : Fin (n + 1) ↦
        (Lp.coeFn_smul (((-1 : ℝ) ^ (k : ℕ) * (Nat.choose n (k : ℕ) : ℝ)) / t ^ n)
          (gaussianTranslateLp ((k : ℝ) * t))).trans
          ((coeFn_gaussianTranslateLp ((k : ℝ) * t)).const_smul _)] with x hx
      rw [Finset.sum_apply, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ hx k
    filter_upwards [Lp.coeFn_sub (gaussianDerivLp n) _, coeFn_gaussianDerivLp n, hsum_ae]
      with x hsub hderiv hsum
    rw [hsub, Pi.sub_apply, hderiv, hsum]
    dsimp [err]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hmem_err : MemLp err 2 volume := by
    refine (Lp.memLp u).ae_eq hu_ae
  have hnorm_eq : ‖u‖ = (∫ x : ℝ, |err x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hu_ae,
      hmem_err.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, one_div, Real.norm_eq_abs]
    refine ENNReal.toReal_ofReal (Real.rpow_nonneg ?_ _)
    exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) 2
  change ‖u‖ < ε
  rw [hnorm_eq]
  have hlt := hbound t (abs_pos.mpr ht) ht_δ
  have hnonneg : 0 ≤ (∫ x : ℝ, |err x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
    Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) 2) _
  rw [abs_of_nonneg hnonneg] at hlt
  calc
    (∫ x : ℝ, |err x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      < K * |t| := hlt
    _ < K * (ε / K) := mul_lt_mul_of_pos_left ht_K hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

end MeasureTheory

end Papers.arxiv_0805_3795
