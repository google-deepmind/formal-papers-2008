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

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp

import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Hermite and Gaussian-Derivative Expansions in `L²(ℝ)`

This module formalizes the orthogonal Hermite basis formulas, the Gaussian-derivative
expansion coefficients, and the `L²(ℝ)` convergence results from Section 2 of Calcaterra
and Boldt, "Approximating with Gaussians" (`arXiv:0805.3795v1`), including the
`L²`-weighted regime, compact interval truncation `[-M, M]`, and the Christoffel--Darboux,
Sobolev, and Sonin--Pólya kernel estimates for `TauCeti.hermiteFunction`.

## Main declarations

* `Real.physHermite`: physicists' Hermite polynomials defined via Rodrigues' formula
  `H_n(x) = (-1)^n e^{x^2} (d^n/dx^n)(e^{-x^2})`.
* `Real.iteratedDeriv_exp_neg_sq`, `Real.physHermite_eq_sqrt_two_pow_hermite`,
  `Real.iteratedDeriv_exp_neg_sq_eq_physHermite`: bridges between iterated Gaussian
  derivatives, `Real.physHermite`, and Mathlib's `Polynomial.hermite`.
* `Real.integral_physHermite_mul_physHermite_exp_neg_sq`: Gaussian-weighted orthogonality
  of `Real.physHermite`.
* `Real.paperHermiteFun`, `Real.paperHermiteFun_eq_hermiteFunction`: equivalence of the
  paper's normalized Hermite functions with `TauCeti.hermiteFunction`.
* `Real.paperHermiteCoeff`, `MeasureTheory.paperHermiteCoeff_eq_inner_hermiteFunctionLp`,
  `MeasureTheory.hasSum_paperHermiteCoeff_hermiteFunctionLp`: orthonormal Hermite
  expansion in `Lp ℝ 2 (volume : Measure ℝ)`.
* `Real.hermiteDerivCoeff`, `Real.hermiteDerivCoeff_mul_iteratedDeriv_exp_neg_sq`:
  Gaussian-derivative expansion coefficients `b_n` and their pointwise Hermite bridge.
* `MeasureTheory.gaussianIteratedDerivLp`: canonical `L²(ℝ)` packaging of
  `x ↦ (d^n/dx^n)(e^{-x^2})`.
* `MeasureTheory.tendsto_hermiteDerivCoeff_sum_of_memLp`: `L²(ℝ)` convergence of the
  Gaussian-derivative partial sums when `x ↦ f(x) e^{x^2/2}` lies in `L²(ℝ)`.
* `MeasureTheory.tendsto_indicator_Icc_lp`, `MeasureTheory.exists_indicator_Icc_lp_approx`,
  `MeasureTheory.tendsto_hermiteDerivCoeff_indicator_Icc_sum`: `L²(ℝ)` convergence under
  compact cutoff `[-M, M]`.
* `Real.christoffel_darboux_hermiteFunction`, `Real.hermiteFunction_sq_le_two_mul_sqrt`,
  `Real.hermiteFunction_sq_le_div_sqrt_of_abs_le`: Christoffel--Darboux identity, global
  Sobolev bound, and Sonin--Pólya bulk bound for `TauCeti.hermiteFunction`.

## Source correspondence

* `AppGaussCalcaterraBoldt.tex`, Section 2 (lines 240--376):
  - Rodrigues definition `H_n` and basis `h_n` (lines 268--275): `Real.physHermite`,
    `Real.paperHermiteFun`, `Real.paperHermiteFun_eq_hermiteFunction`.
  - Equation (3) (lines 278--285):
    `Real.integral_physHermite_mul_physHermite_exp_neg_sq`.
  - Equation (4) (lines 286--305): `Real.paperHermiteCoeff`,
    `MeasureTheory.paperHermiteCoeff_eq_inner_hermiteFunctionLp`,
    `MeasureTheory.hasSum_paperHermiteCoeff_hermiteFunctionLp`.
  - Equation (5) and Gaussian-derivative series (lines 255--263, 319--375):
    `Real.hermiteDerivCoeff`, `Real.hermiteDerivCoeff_eq_paperHermiteCoeff`,
    `Real.hermiteDerivCoeff_mul_iteratedDeriv_exp_neg_sq`,
    `MeasureTheory.tendsto_hermiteDerivCoeff_sum_of_memLp`,
    `MeasureTheory.tendsto_indicator_Icc_lp`,
    `MeasureTheory.tendsto_hermiteDerivCoeff_indicator_Icc_sum`.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

namespace Papers.arxiv_0805_3795

namespace Real

/-! ### 1. Physicists' Hermite polynomials and orthonormal Hermite functions -/

/-- The `n`-th physicists' Hermite polynomial on `ℝ`, defined via Rodrigues' formula
`H_n(x) = (-1)^n e^{x^2} (d^n/dx^n)(e^{-y^2})(x)`. -/
noncomputable def physHermite (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x

/-- Function-level definitional equation for `Real.physHermite`. -/
theorem physHermite_def (n : ℕ) :
    physHermite n =
      fun x : ℝ ↦
        (-1 : ℝ) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
  unfold physHermite; rfl

@[simp, grind =]
theorem physHermite_apply (n : ℕ) (x : ℝ) :
    physHermite n x =
      (-1 : ℝ) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
  unfold physHermite; rfl

private lemma iterate_deriv_comp_mul_left (g : ℝ → ℝ) (c : ℝ) (n : ℕ) (x : ℝ) :
    deriv^[n] (fun y : ℝ ↦ g (c * y)) x = c ^ n * deriv^[n] g (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    have ih_fun : deriv^[k] (fun y : ℝ ↦ g (c * y)) = fun y : ℝ ↦ c ^ k * deriv^[k] g (c * y) :=
      funext ih
    rw [Function.iterate_succ_apply', ih_fun, deriv_const_mul_field, deriv_comp_mul_left,
      smul_eq_mul, Function.iterate_succ_apply', pow_succ]
    ring

/-- Explicit formula for the `n`-th derivative of `y ↦ e^{-y^2}` in terms of Mathlib's
probabilists' Hermite polynomial `Polynomial.hermite`. -/
theorem iteratedDeriv_exp_neg_sq (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x =
      (-1 : ℝ) ^ n * (Real.sqrt 2) ^ n *
        aeval (x * Real.sqrt 2) (hermite n) * Real.exp (-x ^ 2) := by
  have hfun : (fun y : ℝ ↦ Real.exp (-y ^ 2)) =
      fun y : ℝ ↦ Real.exp (-((Real.sqrt 2 * y) ^ 2 / 2)) := by
    funext y
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hx : -((Real.sqrt 2 * x) ^ 2 / 2) = -x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [iteratedDeriv_eq_iterate, hfun,
    iterate_deriv_comp_mul_left (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) (Real.sqrt 2) n x,
    Polynomial.deriv_gaussian_eq_hermite_mul_gaussian, hx, mul_comm (Real.sqrt 2) x]
  ring

/-- The Rodrigues-defined physicists' Hermite function `Real.physHermite n x` equals
`(√2)^n He_n(x √2)` for all `n : ℕ` and `x : ℝ`. -/
theorem physHermite_eq_sqrt_two_pow_hermite (n : ℕ) (x : ℝ) :
    physHermite n x = (Real.sqrt 2) ^ n * aeval (x * Real.sqrt 2) (hermite n) := by
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have hexp : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  rw [physHermite_apply, iteratedDeriv_exp_neg_sq]
  calc (-1 : ℝ) ^ n * Real.exp (x ^ 2) *
        ((-1 : ℝ) ^ n * (Real.sqrt 2) ^ n *
          aeval (x * Real.sqrt 2) (hermite n) * Real.exp (-x ^ 2))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) *
          ((Real.sqrt 2) ^ n * aeval (x * Real.sqrt 2) (hermite n)) := by ring
    _ = (Real.sqrt 2) ^ n * aeval (x * Real.sqrt 2) (hermite n) := by
        rw [hsign, hexp, one_mul, one_mul]

/-- Rodrigues' relation solved for the `n`-th Gaussian derivative:
`(d^n/dx^n)(e^{-x^2}) = (-1)^n H_n(x) e^{-x^2}`. -/
theorem iteratedDeriv_exp_neg_sq_eq_physHermite (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x =
      (-1 : ℝ) ^ n * physHermite n x * Real.exp (-x ^ 2) := by
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have hexp : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  rw [physHermite_apply]
  calc iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) *
          iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
        rw [hsign, hexp, one_mul, one_mul]
    _ = (-1 : ℝ) ^ n *
          ((-1 : ℝ) ^ n * Real.exp (x ^ 2) *
            iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x) *
          Real.exp (-x ^ 2) := by ring

/-- Gaussian-weighted orthogonality of the physicists' Hermite polynomials:
`∫ x, H_m(x) H_n(x) e^{-x^2} dx = n! 2^n √π δ_{m, n}`. -/
theorem integral_physHermite_mul_physHermite_exp_neg_sq (m n : ℕ) :
    ∫ x : ℝ, physHermite m x * physHermite n x * Real.exp (-x ^ 2) =
      if m = n then (n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi else 0 := by
  have hpt : (fun x : ℝ ↦ physHermite m x * physHermite n x * Real.exp (-x ^ 2)) =
      fun x : ℝ ↦ ((Real.sqrt 2) ^ m * (Real.sqrt 2) ^ n) *
        ((TauCeti.hermiteDilated m).eval x * (TauCeti.hermiteDilated n).eval x *
          Real.exp (-x ^ 2)) := by
    funext x
    rw [physHermite_eq_sqrt_two_pow_hermite, physHermite_eq_sqrt_two_pow_hermite,
      TauCeti.eval_hermiteDilated, TauCeti.eval_hermiteDilated]
    ring
  rw [hpt, integral_const_mul,
    TauCeti.integral_hermiteDilated_mul_hermiteDilated_mul_gaussianWeight]
  split_ifs with hmn
  · subst hmn
    have hpow : (Real.sqrt 2) ^ m * (Real.sqrt 2) ^ m = (2 : ℝ) ^ m := by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← mul_assoc, hpow]
    ring
  · simp

/-- The `n`-th normalized Hermite basis function in physicists' normalization:
`h_n(x) = (n! 2^n √π)^{-1/2} H_n(x) e^{-x^2 / 2}`. -/
noncomputable def paperHermiteFun (n : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) *
    physHermite n x * Real.exp (-(x ^ 2 / 2))

/-- Function-level definitional equation for `Real.paperHermiteFun`. -/
theorem paperHermiteFun_def (n : ℕ) :
    paperHermiteFun n =
      fun x : ℝ ↦
        (1 / Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) *
          physHermite n x * Real.exp (-(x ^ 2 / 2)) := by
  unfold paperHermiteFun; rfl

@[simp, grind =]
theorem paperHermiteFun_apply (n : ℕ) (x : ℝ) :
    paperHermiteFun n x =
      (1 / Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) *
        physHermite n x * Real.exp (-(x ^ 2 / 2)) := by
  unfold paperHermiteFun; rfl

private lemma sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma sqrt_phys_norm_eq (n : ℕ) :
    Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi) =
      (Real.sqrt 2) ^ n * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
  have h1 : (n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi =
      (2 : ℝ) ^ n * ((n.factorial : ℝ) * Real.sqrt Real.pi) := by ring
  rw [h1, Real.sqrt_mul (by positivity), sqrt_two_pow]

private lemma sqrt_phys_norm_pos (n : ℕ) :
    0 < Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi) := by
  refine Real.sqrt_pos.mpr ?_
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- The paper's normalized Hermite basis function `Real.paperHermiteFun n` coincides pointwise
with `TauCeti.hermiteFunction n`. -/
theorem paperHermiteFun_eq_hermiteFunction (n : ℕ) (x : ℝ) :
    paperHermiteFun n x = TauCeti.hermiteFunction n x := by
  rw [paperHermiteFun_apply, physHermite_eq_sqrt_two_pow_hermite, sqrt_phys_norm_eq,
    TauCeti.hermiteFunction_def]
  have hs2 : (Real.sqrt 2) ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hN : Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n
  field_simp

/-- Pointwise `L²(ℝ)` orthonormality of `Real.paperHermiteFun`. -/
theorem integral_paperHermiteFun_mul_paperHermiteFun (m n : ℕ) :
    ∫ x : ℝ, paperHermiteFun m x * paperHermiteFun n x = if m = n then 1 else 0 := by
  simp_rw [paperHermiteFun_eq_hermiteFunction]
  exact TauCeti.integral_hermiteFunction_mul_hermiteFunction m n

/-- The `n`-th Hermite expansion coefficient of `g : ℝ → ℝ`:
`c_n(g) = (n! 2^n √π)^{-1/2} ∫ x, g(x) H_n(x) e^{-x^2 / 2} dx`. -/
noncomputable def paperHermiteCoeff (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) *
    ∫ x : ℝ, g x * physHermite n x * Real.exp (-(x ^ 2 / 2))

/-- Function-level definitional equation for `Real.paperHermiteCoeff`. -/
theorem paperHermiteCoeff_def (g : ℝ → ℝ) :
    paperHermiteCoeff g =
      fun n : ℕ ↦
        (1 / Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) *
          ∫ x : ℝ, g x * physHermite n x * Real.exp (-(x ^ 2 / 2)) := by
  unfold paperHermiteCoeff; rfl

@[simp, grind =]
theorem paperHermiteCoeff_apply (g : ℝ → ℝ) (n : ℕ) :
    paperHermiteCoeff g n =
      (1 / Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) *
        ∫ x : ℝ, g x * physHermite n x * Real.exp (-(x ^ 2 / 2)) := by
  unfold paperHermiteCoeff; rfl

/-- Integral representation of `Real.paperHermiteCoeff` against `TauCeti.hermiteFunction`. -/
theorem paperHermiteCoeff_eq_integral_hermiteFunction (g : ℝ → ℝ) (n : ℕ) :
    paperHermiteCoeff g n = ∫ x : ℝ, g x * TauCeti.hermiteFunction n x := by
  rw [paperHermiteCoeff_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← paperHermiteFun_eq_hermiteFunction, paperHermiteFun_apply]
  ring

/-! ### 2. Gaussian-derivative expansion coefficients -/

/-- The `n`-th Gaussian-derivative expansion coefficient of `f : ℝ → ℝ`:
`b_n(f) = (n! 2^n √π)^{-1} ∫ x, f(x) e^{x^2} (d^n/dx^n)(e^{-x^2}) dx`. -/
noncomputable def hermiteDerivCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) *
    ∫ x : ℝ, f x * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x

/-- Function-level definitional equation for `Real.hermiteDerivCoeff`. -/
theorem hermiteDerivCoeff_def (f : ℝ → ℝ) :
    hermiteDerivCoeff f =
      fun n : ℕ ↦
        (1 / ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) *
          ∫ x : ℝ, f x * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
  unfold hermiteDerivCoeff; rfl

@[simp, grind =]
theorem hermiteDerivCoeff_apply (f : ℝ → ℝ) (n : ℕ) :
    hermiteDerivCoeff f n =
      (1 / ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) *
        ∫ x : ℝ, f x * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
  unfold hermiteDerivCoeff; rfl

private lemma iteratedDeriv_exp_neg_sq_eq_hermiteFunction (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x =
      (-1 : ℝ) ^ n * Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi) *
        Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x := by
  rw [← paperHermiteFun_eq_hermiteFunction, paperHermiteFun_apply,
    iteratedDeriv_exp_neg_sq_eq_physHermite]
  have hpos : Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi) ≠ 0 :=
    (sqrt_phys_norm_pos n).ne'
  have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (-1 : ℝ) ^ n * physHermite n x * Real.exp (-x ^ 2)
      = (-1 : ℝ) ^ n * physHermite n x *
          (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2))) := by rw [hexp]
    _ = (-1 : ℝ) ^ n * Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi) *
          Real.exp (-(x ^ 2 / 2)) *
          (1 / Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi) *
            physHermite n x * Real.exp (-(x ^ 2 / 2))) := by
        field_simp

/-- Relation between the Gaussian-derivative coefficient `Real.hermiteDerivCoeff f n` and the
Hermite coefficient `Real.paperHermiteCoeff` of `x ↦ f(x) e^{x^2 / 2}`:
`b_n(f) = c_n(f · e^{x^2 / 2}) · (-1)^n / √(n! 2^n √π)`. -/
theorem hermiteDerivCoeff_eq_paperHermiteCoeff (f : ℝ → ℝ) (n : ℕ) :
    hermiteDerivCoeff f n =
      paperHermiteCoeff (fun x : ℝ ↦ f x * Real.exp (x ^ 2 / 2)) n *
        ((-1 : ℝ) ^ n / Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) := by
  let c : ℝ := (n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi
  have hc_pos : 0 < c := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc_pos.le
  have hpt : (fun x : ℝ ↦
        f x * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x) =
      fun x : ℝ ↦ (-1 : ℝ) ^ n * Real.sqrt c *
        (f x * Real.exp (x ^ 2 / 2) * TauCeti.hermiteFunction n x) := by
    funext x
    rw [iteratedDeriv_exp_neg_sq_eq_hermiteFunction]
    have hexp : Real.exp (x ^ 2) * Real.exp (-(x ^ 2 / 2)) = Real.exp (x ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc f x * Real.exp (x ^ 2) *
          ((-1 : ℝ) ^ n * Real.sqrt c * Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x)
        = (-1 : ℝ) ^ n * Real.sqrt c *
            (f x * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2 / 2))) *
              TauCeti.hermiteFunction n x) := by ring
      _ = (-1 : ℝ) ^ n * Real.sqrt c *
            (f x * Real.exp (x ^ 2 / 2) * TauCeti.hermiteFunction n x) := by rw [hexp]
  change (1 / c) * _ = _ * ((-1 : ℝ) ^ n / Real.sqrt c)
  rw [paperHermiteCoeff_eq_integral_hermiteFunction, hpt, integral_const_mul]
  have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  have hc_ne : c ≠ 0 := hc_pos.ne'
  field_simp
  rw [hsq]

/-- Pointwise bridge from each Gaussian-derivative mode `b_n(f) · (d^n/dx^n)(e^{-x^2})` to the
weighted Hermite mode `e^{-x^2 / 2} ⟨f · e^{y^2 / 2}, ψ_n⟩ ψ_n(x)`. -/
theorem hermiteDerivCoeff_mul_iteratedDeriv_exp_neg_sq (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    hermiteDerivCoeff f n * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x =
      Real.exp (-(x ^ 2 / 2)) *
        (∫ y : ℝ, f y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction n y) *
        TauCeti.hermiteFunction n x := by
  rw [hermiteDerivCoeff_eq_paperHermiteCoeff, paperHermiteCoeff_eq_integral_hermiteFunction,
    iteratedDeriv_exp_neg_sq_eq_hermiteFunction]
  have hpos : Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi) ≠ 0 :=
    (sqrt_phys_norm_pos n).ne'
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  set I := ∫ y : ℝ, f y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction n y
  set s := Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)
  calc I * ((-1 : ℝ) ^ n / s) *
        ((-1 : ℝ) ^ n * s * Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x)
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (s / s) *
          (Real.exp (-(x ^ 2 / 2)) * I * TauCeti.hermiteFunction n x) := by ring
    _ = Real.exp (-(x ^ 2 / 2)) * I * TauCeti.hermiteFunction n x := by
        rw [hsign, div_self hpos, one_mul, one_mul]

/-! ### 3. Analytic identities and bounds for Hermite functions -/

/-- **Christoffel--Darboux identity** for the orthonormal Hermite functions
`TauCeti.hermiteFunction`. -/
theorem christoffel_darboux_hermiteFunction (N : ℕ) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range (N + 1),
        TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k y =
      Real.sqrt (((N : ℝ) + 1) / 2) *
        (TauCeti.hermiteFunction (N + 1) x * TauCeti.hermiteFunction N y -
          TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N + 1) y) := by
  let T : ℕ → ℝ := fun k ↦ Real.sqrt ((k : ℝ) / 2) *
    (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction (k - 1) y -
      TauCeti.hermiteFunction (k - 1) x * TauCeti.hermiteFunction k y)
  have hstep : ∀ k : ℕ,
      (x - y) * (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k y) =
        T (k + 1) - T k := fun k ↦ by
    have hx := TauCeti.mul_hermiteFunction k x
    have hy := TauCeti.mul_hermiteFunction k y
    simp only [T, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    linear_combination TauCeti.hermiteFunction k y * hx - TauCeti.hermiteFunction k x * hy
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ ↦ hstep k), Finset.sum_range_sub T (N + 1)]
  simp [T]

private lemma memLp_two_deriv_hermiteFunction (n : ℕ) :
    MemLp (deriv (TauCeti.hermiteFunction n)) 2 volume := by
  have hfun : deriv (TauCeti.hermiteFunction n) = fun x : ℝ ↦
      Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x :=
    funext fun x ↦ TauCeti.deriv_hermiteFunction n x
  rw [hfun]
  exact ((TauCeti.memLp_two_hermiteFunction (n - 1)).const_mul _).sub
    ((TauCeti.memLp_two_hermiteFunction (n + 1)).const_mul _)

private lemma continuous_deriv_hermiteFunction (n : ℕ) :
    Continuous (deriv (TauCeti.hermiteFunction n)) := by
  have hfun : deriv (TauCeti.hermiteFunction n) = fun x : ℝ ↦
      Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x -
        Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x :=
    funext fun x ↦ TauCeti.deriv_hermiteFunction n x
  rw [hfun]
  exact ((TauCeti.continuous_hermiteFunction (n - 1)).const_mul _).sub
    ((TauCeti.continuous_hermiteFunction (n + 1)).const_mul _)

private lemma integral_deriv_hermiteFunction_sq (n : ℕ) :
    ∫ x : ℝ, (deriv (TauCeti.hermiteFunction n) x) ^ 2 = (2 * (n : ℝ) + 1) / 2 := by
  set a : ℝ := Real.sqrt ((n : ℝ) / 2)
  set b : ℝ := Real.sqrt (((n : ℝ) + 1) / 2)
  have ha2 : a ^ 2 = (n : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = ((n : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
  have h1 : Integrable (fun x : ℝ ↦
      TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n - 1) x) volume :=
    (TauCeti.memLp_two_hermiteFunction (n - 1)).integrable_mul
      (TauCeti.memLp_two_hermiteFunction (n - 1))
  have h2 : Integrable (fun x : ℝ ↦
      TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n + 1) x) volume :=
    (TauCeti.memLp_two_hermiteFunction (n - 1)).integrable_mul
      (TauCeti.memLp_two_hermiteFunction (n + 1))
  have h3 : Integrable (fun x : ℝ ↦
      TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n + 1) x) volume :=
    (TauCeti.memLp_two_hermiteFunction (n + 1)).integrable_mul
      (TauCeti.memLp_two_hermiteFunction (n + 1))
  have h1a : Integrable (fun x : ℝ ↦
      a ^ 2 * (TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n - 1) x)) volume :=
    h1.const_mul (a ^ 2)
  have h2ab : Integrable (fun x : ℝ ↦
      2 * a * b * (TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n + 1) x))
      volume :=
    h2.const_mul (2 * a * b)
  have h3b : Integrable (fun x : ℝ ↦
      b ^ 2 * (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n + 1) x)) volume :=
    h3.const_mul (b ^ 2)
  have hsub : Integrable (fun x : ℝ ↦
      a ^ 2 * (TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n - 1) x) -
        2 * a * b * (TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n + 1) x))
      volume :=
    h1a.sub h2ab
  have hpt : (fun x : ℝ ↦ (deriv (TauCeti.hermiteFunction n) x) ^ 2) = fun x : ℝ ↦
      (a ^ 2 * (TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n - 1) x) -
        2 * a * b * (TauCeti.hermiteFunction (n - 1) x * TauCeti.hermiteFunction (n + 1) x)) +
        b ^ 2 * (TauCeti.hermiteFunction (n + 1) x * TauCeti.hermiteFunction (n + 1) x) := by
    funext x
    rw [TauCeti.deriv_hermiteFunction]
    ring
  have hne : n - 1 ≠ n + 1 := by omega
  rw [hpt, integral_add hsub h3b, integral_sub h1a h2ab, integral_const_mul, integral_const_mul,
    integral_const_mul, TauCeti.integral_hermiteFunction_mul_hermiteFunction,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction, ite_eq_left rfl, ite_eq_right hne,
    ite_eq_left rfl, ha2, hb2]
  ring

/-- **Global 1D Sobolev bound** for the orthonormal Hermite functions:
`(ψ_n(y))^2 ≤ 2 √(2n + 1)` for all `n : ℕ` and `y : ℝ`. -/
theorem hermiteFunction_sq_le_two_mul_sqrt (n : ℕ) (y : ℝ) :
    (TauCeti.hermiteFunction n y) ^ 2 ≤ 2 * Real.sqrt (2 * (n : ℝ) + 1) := by
  set σ : ℝ := Real.sqrt (2 * (n : ℝ) + 1)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_ge_one : 1 ≤ σ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hσ_sq : σ ^ 2 = 2 * (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hψ_sq_int : Integrable (fun x : ℝ ↦ (TauCeti.hermiteFunction n x) ^ 2) volume :=
    (TauCeti.memLp_two_hermiteFunction n).integrable_sq
  have hψ'_sq_int : Integrable (fun x : ℝ ↦ (deriv (TauCeti.hermiteFunction n) x) ^ 2) volume :=
    (memLp_two_deriv_hermiteFunction n).integrable_sq
  have hψ_sq_val : ∫ x : ℝ, (TauCeti.hermiteFunction n x) ^ 2 = 1 := by
    simpa [sq] using TauCeti.integral_hermiteFunction_mul_hermiteFunction n n
  have ha_exists : ∃ a ∈ Icc (y - 3) y, (TauCeti.hermiteFunction n a) ^ 2 ≤ (1 / 2) * σ := by
    by_contra! hgt
    have hlow : ∀ a ∈ Icc (y - 3) y, (1 / 2 : ℝ) ≤ (TauCeti.hermiteFunction n a) ^ 2 := by
      intro a ha
      have h1 := hgt a ha
      nlinarith
    have hcont_sq : Continuous (fun a : ℝ ↦ (TauCeti.hermiteFunction n a) ^ 2) :=
      (TauCeti.continuous_hermiteFunction n).pow 2
    have hle_int : ∫ a in (y - 3)..y, (1 / 2 : ℝ) ≤
        ∫ a in (y - 3)..y, (TauCeti.hermiteFunction n a) ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hcont_sq.intervalIntegrable (y - 3) y) hlow
    have hconst : ∫ a in (y - 3)..y, (1 / 2 : ℝ) = 3 / 2 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hupper : ∫ a in (y - 3)..y, (TauCeti.hermiteFunction n a) ^ 2 ≤ 1 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← hψ_sq_val]
      exact setIntegral_le_integral hψ_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    linarith
  rcases ha_exists with ⟨a, ⟨_, hay⟩, ha_bd⟩
  have hftc : (TauCeti.hermiteFunction n y) ^ 2 - (TauCeti.hermiteFunction n a) ^ 2 =
      ∫ x in a..y, 2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x := by
    have hcont_prod : Continuous
        (fun x : ℝ ↦ 2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x) :=
      ((TauCeti.continuous_hermiteFunction n).const_mul 2).mul (continuous_deriv_hermiteFunction n)
    simpa only [sq] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ TauCeti.hermiteFunction n t * TauCeti.hermiteFunction n t)
        (fun x _ ↦ by
          have hd := (TauCeti.hasDerivAt_hermiteFunction n x).congr_deriv
            (TauCeti.deriv_hermiteFunction n x).symm
          exact (hd.mul hd).congr_deriv
            (by rw [two_mul, add_mul, mul_comm (TauCeti.hermiteFunction n x) _]))
        (hcont_prod.intervalIntegrable a y)).symm
  have hdom_int : Integrable
      (fun x : ℝ ↦ σ * (TauCeti.hermiteFunction n x) ^ 2 +
        σ⁻¹ * (deriv (TauCeti.hermiteFunction n) x) ^ 2) volume :=
    (hψ_sq_int.const_mul σ).add (hψ'_sq_int.const_mul σ⁻¹)
  have hpt_amgm : ∀ x : ℝ,
      |2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x| ≤
        σ * (TauCeti.hermiteFunction n x) ^ 2 +
          σ⁻¹ * (deriv (TauCeti.hermiteFunction n) x) ^ 2 := by
    intro x
    set u := |TauCeti.hermiteFunction n x|
    set v := |deriv (TauCeti.hermiteFunction n) x|
    have habs : |2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x| =
        2 * u * v := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hu2 : u ^ 2 = (TauCeti.hermiteFunction n x) ^ 2 := sq_abs _
    have hv2 : v ^ 2 = (deriv (TauCeti.hermiteFunction n) x) ^ 2 := sq_abs _
    rw [habs, ← hu2, ← hv2]
    have hsq_nonneg : 0 ≤ (σ * u - v) ^ 2 := sq_nonneg _
    have hmul : σ * (2 * u * v) ≤ σ * (σ * u ^ 2 + σ⁻¹ * v ^ 2) := by
      have hinv : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ_pos.ne'
      nlinarith
    exact le_of_mul_le_mul_left hmul hσ_pos
  have hint_prod : Integrable
      (fun x : ℝ ↦ 2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x) volume :=
    hdom_int.mono' (((TauCeti.continuous_hermiteFunction n).const_mul 2).mul
      (continuous_deriv_hermiteFunction n)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hpt_amgm x)
  have hint_bd : ∫ x in a..y,
      2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x ≤ (3 / 2) * σ := by
    rw [intervalIntegral.integral_of_le hay]
    calc ∫ x in Ioc a y, 2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x
        ≤ ‖∫ x in Ioc a y,
            2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self _
      _ ≤ ∫ x in Ioc a y,
            ‖2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, ‖2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x‖ :=
          setIntegral_le_integral hint_prod.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ ∫ x : ℝ, (σ * (TauCeti.hermiteFunction n x) ^ 2 +
            σ⁻¹ * (deriv (TauCeti.hermiteFunction n) x) ^ 2) :=
          integral_mono hint_prod.norm hdom_int fun x ↦ by
            simpa only [Real.norm_eq_abs] using hpt_amgm x
      _ = σ * (∫ x : ℝ, (TauCeti.hermiteFunction n x) ^ 2) +
            σ⁻¹ * (∫ x : ℝ, (deriv (TauCeti.hermiteFunction n) x) ^ 2) := by
          rw [integral_add (hψ_sq_int.const_mul σ) (hψ'_sq_int.const_mul σ⁻¹),
            integral_const_mul, integral_const_mul]
      _ = (3 / 2) * σ := by
          rw [hψ_sq_val, integral_deriv_hermiteFunction_sq, ← hσ_sq]
          have hne : σ ≠ 0 := hσ_pos.ne'
          field_simp
          ring
  linarith

private noncomputable def soninPolyaEnergy (n : ℕ) (x : ℝ) : ℝ :=
  (TauCeti.hermiteFunction n x) ^ 2 +
    (deriv (TauCeti.hermiteFunction n) x) ^ 2 / ((2 * (n : ℝ) + 1) - x ^ 2)

private lemma hasDerivAt_soninPolyaEnergy (n : ℕ) {x : ℝ}
    (hx : x ^ 2 < 2 * (n : ℝ) + 1) :
    HasDerivAt (soninPolyaEnergy n)
      (2 * x * (deriv (TauCeti.hermiteFunction n) x) ^ 2 /
        ((2 * (n : ℝ) + 1) - x ^ 2) ^ 2) x := by
  let lam : ℝ := 2 * (n : ℝ) + 1
  have hden : lam - x ^ 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
  have hd1 := (TauCeti.hasDerivAt_hermiteFunction n x).congr_deriv
    (TauCeti.deriv_hermiteFunction n x).symm
  have hψ2 : HasDerivAt (fun t : ℝ ↦ (TauCeti.hermiteFunction n t) ^ 2)
      (2 * TauCeti.hermiteFunction n x * deriv (TauCeti.hermiteFunction n) x) x := by
    simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hd1.fun_pow 2
  have hd2 := TauCeti.hasDerivAt_deriv_hermiteFunction n x
  have hψ'2 : HasDerivAt (fun t : ℝ ↦ (deriv (TauCeti.hermiteFunction n) t) ^ 2)
      (2 * deriv (TauCeti.hermiteFunction n) x *
        ((x ^ 2 - lam) * TauCeti.hermiteFunction n x)) x := by
    simpa [lam, Nat.cast_ofNat, pow_one, mul_assoc] using hd2.fun_pow 2
  have hv : HasDerivAt (fun t : ℝ ↦ lam - t ^ 2) (-2 * x) x := by
    simpa [lam] using (hasDerivAt_pow 2 x).const_sub lam
  have hquot := hψ'2.div hv hden
  exact (hψ2.add hquot).congr_deriv (by field_simp [hden]; ring)

private lemma soninPolyaEnergy_mono {n : ℕ} {x z : ℝ}
    (hx0 : 0 ≤ x) (hxz : x ≤ z) (hz : z < Real.sqrt (2 * (n : ℝ) + 1)) :
    soninPolyaEnergy n x ≤ soninPolyaEnergy n z := by
  let lam : ℝ := 2 * (n : ℝ) + 1
  have hlam_pos : 0 < lam := by positivity
  have ht_lt : ∀ t ∈ uIcc x z, t ^ 2 < lam := by
    intro t ht
    rw [uIcc_of_le hxz] at ht
    have ht0 : 0 ≤ t := hx0.trans ht.1
    have hlt_sqrt : t < Real.sqrt lam := lt_of_le_of_lt ht.2 hz
    have hsq : t ^ 2 < (Real.sqrt lam) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg ht0, abs_of_pos (Real.sqrt_pos.mpr hlam_pos)])
    rwa [Real.sq_sqrt hlam_pos.le] at hsq
  have hftc : soninPolyaEnergy n z - soninPolyaEnergy n x =
      ∫ t in x..z, 2 * t * (deriv (TauCeti.hermiteFunction n) t) ^ 2 / (lam - t ^ 2) ^ 2 := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_).symm
    · exact hasDerivAt_soninPolyaEnergy n (ht_lt t ht)
    · refine (ContinuousOn.div ?_ ?_ ?_).intervalIntegrable
      · exact ((continuous_const.mul continuous_id).mul
          ((continuous_deriv_hermiteFunction n).pow 2)).continuousOn
      · exact ((continuous_const.sub (continuous_id.pow 2)).pow 2).continuousOn
      · intro t ht
        exact pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt (ht_lt t ht)))
  have hnonneg : 0 ≤ ∫ t in x..z,
      2 * t * (deriv (TauCeti.hermiteFunction n) t) ^ 2 / (lam - t ^ 2) ^ 2 := by
    refine intervalIntegral.integral_nonneg hxz fun t ht ↦ ?_
    have ht0 : 0 ≤ t := hx0.trans ht.1
    positivity
  linarith

/-- **Sonin--Pólya bulk bound** for the orthonormal Hermite functions: for every `n : ℕ` and
`|x| ≤ (3 / 4) √(2n + 1)`, `(ψ_n(x))^2 ≤ 26 / √(2n + 1)`. -/
theorem hermiteFunction_sq_le_div_sqrt_of_abs_le (n : ℕ) {x : ℝ}
    (hx : |x| ≤ (3 / 4) * Real.sqrt (2 * (n : ℝ) + 1)) :
    (TauCeti.hermiteFunction n x) ^ 2 ≤ 26 / Real.sqrt (2 * (n : ℝ) + 1) := by
  let lam : ℝ := 2 * (n : ℝ) + 1
  let σ : ℝ := Real.sqrt lam
  have hlam_pos : 0 < lam := by positivity
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hlam_pos
  have hσ_sq : σ ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  suffices hnonneg_x : ∀ u : ℝ, 0 ≤ u → u ≤ (3 / 4) * σ →
      (TauCeti.hermiteFunction n u) ^ 2 ≤ 26 / σ by
    have hsq_abs : (TauCeti.hermiteFunction n x) ^ 2 = (TauCeti.hermiteFunction n |x|) ^ 2 := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
      · rw [abs_of_nonpos hx0, TauCeti.hermiteFunction_neg, mul_pow]
        have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul]; simp
        rw [h1, one_mul]
    rw [hsq_abs]
    exact hnonneg_x |x| (abs_nonneg x) hx
  intro u hu0 hu
  have hab : (3 / 4) * σ ≤ (7 / 8) * σ := by linarith
  have hEu_le_ψ : (TauCeti.hermiteFunction n u) ^ 2 ≤ soninPolyaEnergy n u := by
    have hu_sq : u ^ 2 < lam := by
      have h1 : u < σ := by linarith
      calc u ^ 2 < σ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hu0, abs_of_pos hσ_pos])
        _ = lam := hσ_sq
    have hterm : 0 ≤ (deriv (TauCeti.hermiteFunction n) u) ^ 2 / (lam - u ^ 2) :=
      div_nonneg (sq_nonneg _) (sub_pos.mpr hu_sq).le
    dsimp only [soninPolyaEnergy]
    linarith
  have hpt_on : ∀ z ∈ Icc ((3 / 4) * σ) ((7 / 8) * σ), soninPolyaEnergy n u ≤
      (TauCeti.hermiteFunction n z) ^ 2 +
        (64 / (15 * lam)) * (deriv (TauCeti.hermiteFunction n) z) ^ 2 := by
    intro z hz
    have hzb_lt : z < σ := by linarith [hz.2]
    have hmono : soninPolyaEnergy n u ≤ soninPolyaEnergy n z :=
      soninPolyaEnergy_mono hu0 (hu.trans hz.1) hzb_lt
    have hz0 : 0 ≤ z := hu0.trans (hu.trans hz.1)
    have hz_sq : z ^ 2 ≤ (49 / 64) * lam := by
      calc z ^ 2 ≤ ((7 / 8) * σ) ^ 2 :=
            pow_le_pow_left₀ hz0 hz.2 2
        _ = (49 / 64) * σ ^ 2 := by ring
        _ = (49 / 64) * lam := by rw [hσ_sq]
    have hden_ge : (15 / 64) * lam ≤ lam - z ^ 2 := by linarith
    have hden_pos : 0 < (15 / 64) * lam := by positivity
    have hdiv_le : (deriv (TauCeti.hermiteFunction n) z) ^ 2 / (lam - z ^ 2) ≤
        (deriv (TauCeti.hermiteFunction n) z) ^ 2 / ((15 / 64) * lam) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_ge
    have hrew : (deriv (TauCeti.hermiteFunction n) z) ^ 2 / ((15 / 64) * lam) =
        (64 / (15 * lam)) * (deriv (TauCeti.hermiteFunction n) z) ^ 2 := by
      field_simp [hlam_pos.ne']
    have hEz : soninPolyaEnergy n z =
        (TauCeti.hermiteFunction n z) ^ 2 +
          (deriv (TauCeti.hermiteFunction n) z) ^ 2 / (lam - z ^ 2) := rfl
    linarith
  have hψ_sq_int : Integrable (fun z : ℝ ↦ (TauCeti.hermiteFunction n z) ^ 2) volume :=
    (TauCeti.memLp_two_hermiteFunction n).integrable_sq
  have hψ'_sq_int : Integrable (fun z : ℝ ↦ (deriv (TauCeti.hermiteFunction n) z) ^ 2) volume :=
    (memLp_two_deriv_hermiteFunction n).integrable_sq
  have hdom_int : Integrable (fun z : ℝ ↦ (TauCeti.hermiteFunction n z) ^ 2 +
      (64 / (15 * lam)) * (deriv (TauCeti.hermiteFunction n) z) ^ 2) volume :=
    hψ_sq_int.add (hψ'_sq_int.const_mul _)
  have hcont_dom : Continuous (fun z : ℝ ↦ (TauCeti.hermiteFunction n z) ^ 2 +
      (64 / (15 * lam)) * (deriv (TauCeti.hermiteFunction n) z) ^ 2) :=
    ((TauCeti.continuous_hermiteFunction n).pow 2).add
      (((continuous_deriv_hermiteFunction n).pow 2).const_mul _)
  have hint_le : (1 / 8) * σ * soninPolyaEnergy n u ≤ 47 / 15 := by
    have hconst : ∫ _ in ((3 / 4) * σ)..((7 / 8) * σ), soninPolyaEnergy n u =
        (1 / 8) * σ * soninPolyaEnergy n u := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    calc ∫ _ in ((3 / 4) * σ)..((7 / 8) * σ), soninPolyaEnergy n u
        ≤ ∫ z in ((3 / 4) * σ)..((7 / 8) * σ), ((TauCeti.hermiteFunction n z) ^ 2 +
            (64 / (15 * lam)) * (deriv (TauCeti.hermiteFunction n) z) ^ 2) :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (hcont_dom.intervalIntegrable _ _) hpt_on
      _ = ∫ z in Ioc ((3 / 4) * σ) ((7 / 8) * σ), ((TauCeti.hermiteFunction n z) ^ 2 +
            (64 / (15 * lam)) * (deriv (TauCeti.hermiteFunction n) z) ^ 2) :=
          intervalIntegral.integral_of_le hab
      _ ≤ ∫ z : ℝ, ((TauCeti.hermiteFunction n z) ^ 2 +
            (64 / (15 * lam)) * (deriv (TauCeti.hermiteFunction n) z) ^ 2) :=
          setIntegral_le_integral hdom_int (Eventually.of_forall fun z ↦ by positivity)
      _ = (∫ z : ℝ, (TauCeti.hermiteFunction n z) ^ 2) +
            (64 / (15 * lam)) * ∫ z : ℝ, (deriv (TauCeti.hermiteFunction n) z) ^ 2 := by
          rw [integral_add hψ_sq_int (hψ'_sq_int.const_mul _), integral_const_mul]
      _ = 47 / 15 := by
          have h1 : ∫ z : ℝ, (TauCeti.hermiteFunction n z) ^ 2 = 1 := by
            simpa [sq] using TauCeti.integral_hermiteFunction_mul_hermiteFunction n n
          rw [h1, integral_deriv_hermiteFunction_sq]
          have hne : lam ≠ 0 := hlam_pos.ne'
          change 1 + 64 / (15 * lam) * (lam / 2) = 47 / 15
          field_simp
          ring
  rw [le_div_iff₀ hσ_pos]
  nlinarith

end Real

namespace MeasureTheory

/-! ### 4. `L²(ℝ)` Hermite expansion, Gaussian-derivative convergence, and `[-M, M]` cutoff -/

private lemma lp_norm_sq_eq_integral_sq (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖u‖ ^ 2 = ∫ x : ℝ, (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [sq]

private lemma norm_sq_toLp_eq_integral_sq {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    ‖hg.toLp g‖ ^ 2 = ∫ x : ℝ, (g x) ^ 2 := by
  rw [lp_norm_sq_eq_integral_sq]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- `Real.paperHermiteCoeff` respects almost-everywhere equality with respect to Lebesgue
measure. -/
theorem paperHermiteCoeff_congr_ae {g₁ g₂ : ℝ → ℝ} (h : g₁ =ᵐ[volume] g₂) (n : ℕ) :
    Real.paperHermiteCoeff g₁ n = Real.paperHermiteCoeff g₂ n := by
  rw [Real.paperHermiteCoeff_apply, Real.paperHermiteCoeff_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- `Real.hermiteDerivCoeff` respects almost-everywhere equality with respect to Lebesgue
measure. -/
theorem hermiteDerivCoeff_congr_ae {f₁ f₂ : ℝ → ℝ} (h : f₁ =ᵐ[volume] f₂) (n : ℕ) :
    Real.hermiteDerivCoeff f₁ n = Real.hermiteDerivCoeff f₂ n := by
  rw [Real.hermiteDerivCoeff_apply, Real.hermiteDerivCoeff_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- For every `g ∈ L²(ℝ)`, the paper's `n`-th Hermite coefficient `Real.paperHermiteCoeff g n`
equals the `L²(ℝ)` inner product `⟪ψ_n, g⟫`. -/
theorem paperHermiteCoeff_eq_inner_hermiteFunctionLp (g : Lp ℝ 2 (volume : Measure ℝ)) (n : ℕ) :
    Real.paperHermiteCoeff g n = inner ℝ (TauCeti.hermiteFunctionLp ℝ n) g := by
  rw [Real.paperHermiteCoeff_eq_integral_hermiteFunction, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_hermiteFunctionLp_real n] with x hx
  rw [hx]
  simp [mul_comm]

/-- Orthonormal Hermite series expansion in `L²(ℝ)`: every `g : Lp ℝ 2 (volume : Measure ℝ)` is
the unconditional `L²` sum `∑' n, Real.paperHermiteCoeff g n • ψ_n`. -/
theorem hasSum_paperHermiteCoeff_hermiteFunctionLp (g : Lp ℝ 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℕ ↦ Real.paperHermiteCoeff g n • TauCeti.hermiteFunctionLp ℝ n) g := by
  simp_rw [paperHermiteCoeff_eq_inner_hermiteFunctionLp]
  exact TauCeti.hasSum_hermiteFunctionLp_expansion g

private lemma exp_neg_half_sq_le_one (x : ℝ) : Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])

private lemma memLp_two_exp_neg_half_sq_mul {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    MemLp (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) * u x) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) * u x) volume :=
    ((Real.continuous_exp.comp (((continuous_id.pow 2).div_const 2).neg)).aestronglyMeasurable).mul
      hu.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine hu.integrable_sq.mono' (hmeas.pow 2) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  have hle : (Real.exp (-(x ^ 2 / 2))) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-(x ^ 2 / 2)), exp_neg_half_sq_le_one x]
  nlinarith [sq_nonneg (u x)]

/-- Every iterated derivative `x ↦ (d^n/dx^n)(e^{-x^2})` belongs to `L²(ℝ)`. -/
theorem memLp_two_iteratedDeriv_exp_neg_sq (n : ℕ) :
    MemLp (iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2))) 2 volume := by
  have hfun : iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) = fun x : ℝ ↦
      ((-1 : ℝ) ^ n * Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)) *
        (Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x) := by
    funext x
    rw [Real.iteratedDeriv_exp_neg_sq_eq_physHermite, ← Real.paperHermiteFun_eq_hermiteFunction,
      Real.paperHermiteFun_apply]
    have hpos : Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi) ≠ 0 := by
      refine (Real.sqrt_pos.mpr ?_).ne'
      have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      positivity
    have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]
    field_simp
  rw [hfun]
  exact (memLp_two_exp_neg_half_sq_mul (TauCeti.memLp_two_hermiteFunction n)).const_mul _

/-- Canonical packaging of the `n`-th Gaussian derivative `x ↦ (d^n/dx^n)(e^{-x^2})` as a vector
in `Lp ℝ 2 (volume : Measure ℝ)`. -/
noncomputable def gaussianIteratedDerivLp (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_two_iteratedDeriv_exp_neg_sq n).toLp (iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)))

/-- Definitional equation for `MeasureTheory.gaussianIteratedDerivLp`. -/
theorem gaussianIteratedDerivLp_def (n : ℕ) :
    gaussianIteratedDerivLp n =
      (memLp_two_iteratedDeriv_exp_neg_sq n).toLp
        (iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2))) := by
  unfold gaussianIteratedDerivLp; rfl

/-- Almost-everywhere representative of `MeasureTheory.gaussianIteratedDerivLp n`. -/
theorem coeFn_gaussianIteratedDerivLp (n : ℕ) :
    (gaussianIteratedDerivLp n : ℝ → ℝ) =ᵐ[volume]
      iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) :=
  MemLp.coeFn_toLp _

private lemma coeFn_finset_sum_lp {ι : Type*} (s : Finset ι)
    (v : ι → Lp ℝ 2 (volume : Measure ℝ)) :
    ((∑ i ∈ s, v i : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ ∑ i ∈ s, v i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    simp only [Finset.sum_empty]
    exact hx
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (v a) (∑ i ∈ s, v i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

/-- If `f ∈ L²(ℝ)` satisfies `x ↦ f(x) e^{x^2 / 2} ∈ L²(ℝ)`, then the Gaussian-derivative
partial sums `∑_{k = 0}^N b_k(f) d_k` converge to `f` in `L²(ℝ)` as `N → ∞`. -/
theorem tendsto_hermiteDerivCoeff_sum_of_memLp (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : MemLp (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) 2 volume)
    {d : ℕ → Lp ℝ 2 (volume : Measure ℝ)}
    (hd : ∀ k : ℕ, (d k : ℝ → ℝ) =ᵐ[volume] iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2))) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • d k)
      atTop (𝓝 f) := by
  set g : Lp ℝ 2 (volume : Measure ℝ) :=
    hf.toLp (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2))
  have hg_coe : (g : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2) :=
    hf.coeFn_toLp
  let P : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun N ↦
    ∑ k ∈ Finset.range (N + 1),
      inner ℝ (TauCeti.hermiteFunctionLp ℝ k) g • TauCeti.hermiteFunctionLp ℝ k
  have hP_tendsto : Tendsto P atTop (𝓝 g) :=
    ((TauCeti.hasSum_hermiteFunctionLp_expansion g).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hinner_eq : ∀ k : ℕ, inner ℝ (TauCeti.hermiteFunctionLp ℝ k) g =
      ∫ y : ℝ, (f : ℝ → ℝ) y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y := by
    intro k
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp_real k, hg_coe] with y hy1 hy2
    rw [hy1, hy2]
    simp [mul_comm, mul_left_comm]
  let S : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun N ↦
    ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • d k
  have hnorm_le : ∀ N : ℕ, ‖S N - f‖ ≤ ‖P N - g‖ := by
    intro N
    have hSN_ae : (S N : ℝ → ℝ) =ᵐ[volume]
        fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) * (P N : ℝ → ℝ) x := by
      have h1 := coeFn_finset_sum_lp (Finset.range (N + 1))
        (fun k ↦ Real.hermiteDerivCoeff f k • d k)
      have h2 := coeFn_finset_sum_lp (Finset.range (N + 1))
        (fun k ↦ inner ℝ (TauCeti.hermiteFunctionLp ℝ k) g • TauCeti.hermiteFunctionLp ℝ k)
      have hall_d : ∀ᵐ x : ℝ ∂volume, ∀ k ∈ Finset.range (N + 1),
          (Real.hermiteDerivCoeff f k • d k : Lp ℝ 2 volume) x =
            Real.hermiteDerivCoeff f k * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
        rw [eventually_all_finset]
        intro k _
        filter_upwards [Lp.coeFn_smul (Real.hermiteDerivCoeff f k) (d k), hd k] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      have hall_ψ : ∀ᵐ x : ℝ ∂volume, ∀ k ∈ Finset.range (N + 1),
          (inner ℝ (TauCeti.hermiteFunctionLp ℝ k) g • TauCeti.hermiteFunctionLp ℝ k :
            Lp ℝ 2 volume) x =
            inner ℝ (TauCeti.hermiteFunctionLp ℝ k) g * TauCeti.hermiteFunction k x := by
        rw [eventually_all_finset]
        intro k _
        filter_upwards [Lp.coeFn_smul (inner ℝ (TauCeti.hermiteFunctionLp ℝ k) g)
          (TauCeti.hermiteFunctionLp ℝ k), TauCeti.coeFn_hermiteFunctionLp_real k] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      filter_upwards [h1, h2, hall_d, hall_ψ] with x hx1 hx2 hxd hxψ
      rw [hx1, hx2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hxd k hk, hxψ k hk, hinner_eq k, Real.hermiteDerivCoeff_mul_iteratedDeriv_exp_neg_sq]
      ring
    have hdiff_ae : ((S N - f : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
        fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) * ((P N - g : Lp ℝ 2 volume) : ℝ → ℝ) x := by
      filter_upwards [Lp.coeFn_sub (S N) f, Lp.coeFn_sub (P N) g, hSN_ae, hg_coe]
        with x hsub1 hsub2 hxS hxg
      have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]; simp
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hxS, hxg]
      calc Real.exp (-(x ^ 2 / 2)) * (P N : ℝ → ℝ) x - f x
          = Real.exp (-(x ^ 2 / 2)) * (P N : ℝ → ℝ) x -
              f x * (Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2)) := by
            rw [hexp, mul_one]
        _ = Real.exp (-(x ^ 2 / 2)) *
              ((P N : ℝ → ℝ) x - f x * Real.exp (x ^ 2 / 2)) := by ring
    have hsq_le : ‖S N - f‖ ^ 2 ≤ ‖P N - g‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral_sq, lp_norm_sq_eq_integral_sq]
      have hcongr : ∫ x : ℝ, ((S N - f : Lp ℝ 2 volume) x) ^ 2 =
          ∫ x : ℝ, (Real.exp (-(x ^ 2 / 2)) * ((P N - g : Lp ℝ 2 volume) x)) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hdiff_ae] with x hx
        rw [hx]
      rw [hcongr]
      refine integral_mono
        (memLp_two_exp_neg_half_sq_mul (Lp.memLp (P N - g))).integrable_sq
        (Lp.memLp (P N - g)).integrable_sq fun x ↦ ?_
      rw [mul_pow]
      have hle : (Real.exp (-(x ^ 2 / 2))) ^ 2 ≤ 1 := by
        nlinarith [Real.exp_pos (-(x ^ 2 / 2)), exp_neg_half_sq_le_one x]
      nlinarith [sq_nonneg ((P N - g : Lp ℝ 2 volume) x)]
    nlinarith [norm_nonneg (S N - f), norm_nonneg (P N - g)]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hP_tendsto ⊢
  exact squeeze_zero (fun N ↦ norm_nonneg _) hnorm_le hP_tendsto

/-- Specialization of `MeasureTheory.tendsto_hermiteDerivCoeff_sum_of_memLp` to
`MeasureTheory.gaussianIteratedDerivLp`. -/
theorem tendsto_hermiteDerivCoeff_gaussianIteratedDerivLp_of_memLp
    (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : MemLp (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) 2 volume) :
    Tendsto
      (fun N : ℕ ↦
        ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • gaussianIteratedDerivLp k)
      atTop (𝓝 f) :=
  tendsto_hermiteDerivCoeff_sum_of_memLp f hf coeFn_gaussianIteratedDerivLp

/-- Truncating any `f ∈ L²(ℝ)` to `[-M, M]` produces a function whose Gaussian-weighted product
`x ↦ (f · χ_{[-M, M]})(x) e^{x^2 / 2}` lies in `L²(ℝ)`. -/
theorem memLp_two_indicator_Icc_mul_exp_half_sq
    (f : Lp ℝ 2 (volume : Measure ℝ)) (M : ℝ) :
    MemLp (fun x : ℝ ↦ Set.indicator (Icc (-M) M) (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2))
      2 volume := by
  have hind : MemLp (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) 2 volume :=
    (Lp.memLp f).indicator (measurableSet_Icc : MeasurableSet (Icc (-M) M)).nullMeasurableSet
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Set.indicator (Icc (-M) M) (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) volume :=
    hind.aestronglyMeasurable.mul
      (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2)).aestronglyMeasurable
  refine (hind.norm.const_mul (Real.exp (M ^ 2 / 2))).mono' hmeas
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc (-M) M
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs]
    have hM0 : 0 ≤ M := by linarith [hx.1, hx.2]
    have hx2 : x ^ 2 ≤ M ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hM0, abs_le]; exact ⟨hx.1, hx.2⟩)
    have hexp : Real.exp (x ^ 2 / 2) ≤ Real.exp (M ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith [abs_nonneg (f x)]
  · simp [Set.indicator_of_notMem hx]

/-- Truncating any `f ∈ L²(ℝ)` to `[-M, M]` produces a function whose Gaussian-weighted product
`x ↦ (f · χ_{[-M, M]})(x) e^{x^2 / 2}` is Lebesgue integrable on `ℝ`. -/
theorem integrable_indicator_Icc_mul_exp_half_sq
    (f : Lp ℝ 2 (volume : Measure ℝ)) (M : ℝ) :
    Integrable (fun x : ℝ ↦ Set.indicator (Icc (-M) M) (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2))
      volume := by
  have h1 : MemLp
      (fun x : ℝ ↦ Set.indicator (Icc (-M) M) (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) 2 volume :=
    memLp_two_indicator_Icc_mul_exp_half_sq f M
  have h2 : MemLp (Set.indicator (Icc (-M) M) (fun _ : ℝ ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 (measurableSet_Icc : MeasurableSet (Icc (-M) M)).nullMeasurableSet 1
      (Or.inr (measure_Icc_lt_top (a := -M) (b := M)).ne)
  refine (h1.integrable_mul h2).congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc (-M) M <;> simp [hx]

/-- As `M → ∞`, the compact interval truncations `f · χ_{[-M, M]}` converge to `f` in
`Lp ℝ 2 (volume : Measure ℝ)`. -/
theorem tendsto_indicator_Icc_lp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto
      (fun M : ℝ ↦
        ((Lp.memLp f).indicator
          (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
          (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)))
      atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ → ℝ → ℝ := fun M x ↦ (Set.indicator (Icc (-M) M)ᶜ (f : ℝ → ℝ) x) ^ 2
  have hnorm_eq : ∀ M : ℝ,
      ‖((Lp.memLp f).indicator
          (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
          (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) - f‖ =
        Real.sqrt (∫ x : ℝ, g M x) := by
    intro M
    have hsq : ‖((Lp.memLp f).indicator
        (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
        (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) - f‖ ^ 2 = ∫ x : ℝ, g M x := by
      rw [lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
        (((Lp.memLp f).indicator
          (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
          (Set.indicator (Icc (-M) M) (f : ℝ → ℝ))) f,
        ((Lp.memLp f).indicator
          (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
      by_cases hx : x ∈ Icc (-M) M <;> simp [g, hx]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  simp_rw [hnorm_eq]
  have hint : Tendsto (fun M : ℝ ↦ ∫ x : ℝ, g M x) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ (f x) ^ 2) ?_ ?_
      (Lp.memLp f).integrable_sq ?_
    · refine Eventually.of_forall fun M ↦ ?_
      have hs : NullMeasurableSet (Icc (-M) M)ᶜ volume :=
        (measurableSet_Icc (a := -M) (b := M)).compl.nullMeasurableSet
      exact (((Lp.memLp f).indicator hs).integrable_sq).aestronglyMeasurable
    · refine Eventually.of_forall fun M ↦ Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ Icc (-M) M <;> simp [g, hx, sq_nonneg]
    · refine Eventually.of_forall fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |x|] with M hM
      have hx : x ∈ Icc (-M) M := by
        rw [abs_lt] at hM
        exact ⟨hM.1.le, hM.2.le⟩
      simp [g, hx]
  have hlim := (Real.continuous_sqrt.continuousAt.tendsto).comp hint
  rw [integral_zero, Real.sqrt_zero] at hlim
  exact hlim.congr (fun _ ↦ rfl)

/-- For every `f ∈ L²(ℝ)` and `ε > 0`, there exists `M > 0` such that `f · χ_{[-M, M]}` is
within `ε` of `f` in `L²(ℝ)` and `(f · χ_{[-M, M]}) e^{x^2 / 2}` belongs to `L²(ℝ) ∩ L¹(ℝ)`. -/
theorem exists_indicator_Icc_lp_approx (f : Lp ℝ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0,
      ‖f - ((Lp.memLp f).indicator
          (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
          (Set.indicator (Icc (-M) M) (f : ℝ → ℝ))‖ < ε ∧
        MemLp (fun x : ℝ ↦ Set.indicator (Icc (-M) M) (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2))
          2 volume ∧
        Integrable (fun x : ℝ ↦ Set.indicator (Icc (-M) M) (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2))
          volume := by
  have ht := Metric.tendsto_atTop.mp (tendsto_indicator_Icc_lp f) ε hε
  obtain ⟨M₀, hM₀⟩ := ht
  refine ⟨max M₀ 1, by positivity, ?_,
    memLp_two_indicator_Icc_mul_exp_half_sq f (max M₀ 1),
    integrable_indicator_Icc_mul_exp_half_sq f (max M₀ 1)⟩
  have hd := hM₀ (max M₀ 1) (le_max_left M₀ 1)
  rwa [dist_eq_norm, norm_sub_rev] at hd

/-- For every `f ∈ L²(ℝ)` and every cutoff `M : ℝ`, the Gaussian-derivative expansion with
coefficients `Real.hermiteDerivCoeff (Set.indicator (Set.Icc (-M) M) f) k` converges in `L²(ℝ)`
to `f · χ_{[-M, M]}`. -/
theorem tendsto_hermiteDerivCoeff_indicator_Icc_sum (f : Lp ℝ 2 (volume : Measure ℝ)) (M : ℝ)
    {d : ℕ → Lp ℝ 2 (volume : Measure ℝ)}
    (hd : ∀ k : ℕ, (d k : ℝ → ℝ) =ᵐ[volume] iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2))) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
        Real.hermiteDerivCoeff (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) k • d k)
      atTop
      (𝓝 (((Lp.memLp f).indicator
        (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
        (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)))) := by
  set fM := ((Lp.memLp f).indicator
    (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
    (Set.indicator (Icc (-M) M) (f : ℝ → ℝ))
  have hfM_ae : (fM : ℝ → ℝ) =ᵐ[volume] Set.indicator (Icc (-M) M) (f : ℝ → ℝ) :=
    ((Lp.memLp f).indicator
      (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).coeFn_toLp
  have hfM_memLp : MemLp (fun x : ℝ ↦ (fM : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) 2 volume := by
    refine (memLp_two_indicator_Icc_mul_exp_half_sq f M).ae_eq ?_
    filter_upwards [hfM_ae] with x hx
    rw [hx]
  have hcoeff : ∀ k : ℕ,
      Real.hermiteDerivCoeff (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) k =
        Real.hermiteDerivCoeff fM k :=
    fun k ↦ (hermiteDerivCoeff_congr_ae hfM_ae k).symm
  simp_rw [hcoeff]
  exact tendsto_hermiteDerivCoeff_sum_of_memLp fM hfM_memLp hd

/-- Unconditional `L²(ℝ)` approximation of any `f ∈ L²(ℝ)` via compact truncation `[-M, M]`
followed by the Gaussian-derivative expansion. -/
theorem exists_hermiteDerivCoeff_indicator_Icc_sum_approx
    (f : Lp ℝ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∃ N : ℕ,
      ‖f - ((Lp.memLp f).indicator
        (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
        (Set.indicator (Icc (-M) M) (f : ℝ → ℝ))‖ < ε ∧
      ‖f - ∑ k ∈ Finset.range (N + 1),
        Real.hermiteDerivCoeff (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) k •
          gaussianIteratedDerivLp k‖ < ε := by
  obtain ⟨M, hM_pos, hM_err, _, _⟩ := exists_indicator_Icc_lp_approx f (half_pos hε)
  set fM := ((Lp.memLp f).indicator
    (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
    (Set.indicator (Icc (-M) M) (f : ℝ → ℝ))
  have ht := Metric.tendsto_atTop.mp
    (tendsto_hermiteDerivCoeff_indicator_Icc_sum f M coeFn_gaussianIteratedDerivLp)
    (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := ht
  refine ⟨M, hM_pos, N, by linarith, ?_⟩
  have hN_err := hN N le_rfl
  rw [dist_eq_norm, norm_sub_rev] at hN_err
  set SN := ∑ k ∈ Finset.range (N + 1),
    Real.hermiteDerivCoeff (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) k •
      gaussianIteratedDerivLp k
  calc ‖f - SN‖ = ‖(f - fM) + (fM - SN)‖ := by congr 1; abel
    _ ≤ ‖f - fM‖ + ‖fM - SN‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hM_err hN_err
    _ = ε := add_halves ε

end MeasureTheory

end Papers.arxiv_0805_3795
