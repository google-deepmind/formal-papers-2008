module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoping Xu, "Quadratic-Argument Approach
   to Nonlinear Schrodinger Equation and Coupled Ones", arXiv:0806.4929 (v1),
   https://arxiv.org/abs/0806.4929v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
public import Papers.arxiv_0806_4929.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_0806_4929.Reductions
import Papers.arxiv_0806_4929.SpecialFunctions
import Papers.arxiv_0806_4929.Symmetries

/-!
# Stationary, Periodic, Elliptic, and Boosted Solutions of the Coupled Cubic NLS System

This module formalizes the stationary and harmonic-in-time exact solution families of the coupled
two-dimensional cubic nonlinear Schrödinger system together with their rotated, dilated, and
Galilean-boosted counterparts in Section 3 (Cases 1 and 2) of Xiaoping Xu, `arXiv:0806.4929v1`.

## Main declarations

* `cramer_coupled_balance`, `cramer_coupled_balance_neg`: Cramer's rule algebraic amplitude-balance
  identities for nondegenerate coupling determinants `a₁ b₂ - a₂ b₁ ≠ 0`.
* `solvesCoupledNLSAt_thm31_inv_x`, `solvesCoupledNLSAt_thm31_radial`,
  `solvesCoupledNLSAt_thm31_tan`, `solvesCoupledNLSAt_thm31_sec`, `solvesCoupledNLSAt_thm31_coth`,
  `solvesCoupledNLSAt_thm31_csch`, `solvesCoupledNLSAt_thm31_sn`, `solvesCoupledNLSAt_thm31_cn`,
  `solvesCoupledNLSAt_thm31_dn`, `solvesCoupledNLSAt_thm31_sin_cos`,
  `solvesCoupledNLSAt_thm31_cosh_sinh`: all eleven exact coupled solution families of rational,
  radial, trigonometric, hyperbolic, Jacobi elliptic, and degenerate-determinant resonant type.
* `not_solvesCoupledNLSAt_thm31_dn_printed`: smooth counterexample to the printed `c₁` dispersion
  coefficient in the second component's phase of the `\mathrm{dn}` pair.
* `solvesCoupledNLSAt_rem32_inv_rotated`, `solvesCoupledNLSAt_rem32_cosh_sinh_rotated`,
  `solvesCoupledNLSAt_rem32_radial_boosted`, `not_solvesCoupledNLSAt_rem32_printed`:
  symmetry-generated coupled solutions and counterexample to the printed boosted radial pair.
* `exists_thm31_strict_pos_radicands`: non-degenerate joint non-vacuity witness with nonvanishing
  determinant, strictly positive radicands, and nonzero wave amplitudes.

## Source correspondence

* `main.tex` (`arXiv:0806.4929v1`): Section 3, Case 1 eqs.
  `(3.8)`–`(3.11)` (lines 499–511), Case 2 & Theorem 3.1 eqs. `(3.12)`–`(3.37)` (lines 513–608),
  and Remark 3.2 eqs. `(3.38)`–`(3.42)` (lines 610–630).

## Formalization notes

1. `main.tex` line 601, eq. `(3.35)`: `\varphi` prints `e^{(2 - m^2) c_1 t i}` instead of
   `e^{(2 - m^2) c_2 t i}` (`solvesCoupledNLSAt_thm31_dn`,
   `not_solvesCoupledNLSAt_thm31_dn_printed`).
2. `main.tex` lines 625–630, eqs. `(3.41)`–`(3.42)`: phases print `+(d_1^2 + d_3^2) t` instead of
   `-(d_1^2 + d_3^2) t` and denominators print `(y - d_2 t + d_4)^2` instead of
   `(y - d_3 t + d_4)^2` (`solvesCoupledNLSAt_rem32_radial_boosted`,
   `not_solvesCoupledNLSAt_rem32_printed`). See
   `Papers/arxiv_0806_4929/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0806_4929

open Complex Filter
open scoped Topology

section CramerAndHelpers

/-- Cramer's rule identity for the coupled amplitude-balance linear system when
`a₁ * b₂ - a₂ * b₁ ≠ 0`. -/
theorem cramer_coupled_balance {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    let S₁ := 2 * (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)
    let S₂ := 2 * (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)
    a₁ * S₁ + b₁ * S₂ + 2 * c₁ = 0 ∧ a₂ * S₁ + b₂ * S₂ + 2 * c₂ = 0 := by
  intro S₁ S₂; dsimp only [S₁, S₂]; constructor <;>
    (apply mul_right_cancel₀ hdet; simp only [add_mul, zero_mul, mul_div_assoc',
      div_mul_cancel₀ _ hdet]; ring)

/-- Cramer's rule identity for the negated coupled amplitude-balance linear system when
`a₁ * b₂ - a₂ * b₁ ≠ 0`. -/
theorem cramer_coupled_balance_neg {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    let S₁ := 2 * (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁)
    let S₂ := 2 * (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)
    a₁ * S₁ + b₁ * S₂ - 2 * c₁ = 0 ∧ a₂ * S₁ + b₂ * S₂ - 2 * c₂ = 0 := by
  intro S₁ S₂; dsimp only [S₁, S₂]; constructor <;>
    (apply mul_right_cancel₀ hdet; simp only [add_mul, sub_mul, zero_mul,
      mul_div_assoc', div_mul_cancel₀ _ hdet]; ring)

private lemma sq_eq_one_of_sign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ε ^ 2 = 1 := by
  rcases hε with rfl | rfl <;> norm_num

private lemma solvesCoupledNLSAt_congr_eq {a₁ b₁ c₁ a₂ b₂ c₂ t x y : ℝ}
    {ψ₁ ψ₂ φ₁ φ₂ : ℝ → ℝ → ℝ → ℂ} (h : SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ ψ₁ φ₁ t x y)
    (hψ : ψ₁ = ψ₂) (hφ : φ₁ = φ₂) : SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ ψ₂ φ₂ t x y :=
  hψ ▸ hφ ▸ h

private lemma coupled_stationary_ode {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ S₁ S₂ m₀ s β : ℝ} {F : ℝ → ℝ}
    {t x y : ℝ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (hb1 : a₁ * S₁ + b₁ * S₂ + s * (2 * c₁) = 0) (hb2 : a₂ * S₁ + b₂ * S₂ + s * (2 * c₂) = 0)
    (hF : ContDiffAt ℝ 2 F x) (hode : deriv (deriv F) x = (s * 2 * m₀ ^ 2) * F x ^ 3 + β * F x) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (polarWave (fun _ x _ ↦ (m₀ * ε₁ * Real.sqrt S₁) * F x) (fun t _ _ ↦ (β * c₁) * t))
      (polarWave (fun _ x _ ↦ (m₀ * ε₂ * Real.sqrt S₂) * F x) (fun t _ _ ↦ (β * c₂) * t))
      t x y := by
  refine solvesCoupledNLSAt_stationary_profile hF hode (by ring) ?_ (by ring) ?_ <;>
    rw [mul_pow, mul_pow, sq_eq_one_of_sign hε₁, mul_pow, mul_pow, sq_eq_one_of_sign hε₂,
      Real.sq_sqrt hS₁, Real.sq_sqrt hS₂]
  · linear_combination m₀ ^ 2 * hb1
  · linear_combination m₀ ^ 2 * hb2

private lemma pos_balance {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) :
    let S₁ := 2 * (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)
    let S₂ := 2 * (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)
    0 ≤ S₁ ∧ 0 ≤ S₂ ∧
      a₁ * S₁ + b₁ * S₂ + 1 * (2 * c₁) = 0 ∧ a₂ * S₁ + b₂ * S₂ + 1 * (2 * c₂) = 0 := by
  obtain ⟨h1, h2⟩ := cramer_coupled_balance (c₁ := c₁) (c₂ := c₂) hdet
  exact ⟨by rw [mul_div_assoc]; exact mul_nonneg zero_le_two hr₁,
    by rw [mul_div_assoc]; exact mul_nonneg zero_le_two hr₂, by linarith, by linarith⟩

private lemma neg_balance {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) :
    let S₁ := 2 * (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁)
    let S₂ := 2 * (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)
    0 ≤ S₁ ∧ 0 ≤ S₂ ∧
      a₁ * S₁ + b₁ * S₂ + (-1) * (2 * c₁) = 0 ∧ a₂ * S₁ + b₂ * S₂ + (-1) * (2 * c₂) = 0 := by
  obtain ⟨h1, h2⟩ := cramer_coupled_balance_neg (c₁ := c₁) (c₂ := c₂) hdet
  exact ⟨by rw [mul_div_assoc]; exact mul_nonneg zero_le_two hr₁,
    by rw [mul_div_assoc]; exact mul_nonneg zero_le_two hr₂, by linarith, by linarith⟩

end CramerAndHelpers

section StationaryAndEllipticSolutions

/-- Stationary rational `1 / x` solution pair of the coupled two-dimensional cubic nonlinear
Schrödinger system away from `x = 0` when `a₁ b₂ - a₂ b₁ ≠ 0` and both radicands are nonnegative. -/
theorem solvesCoupledNLSAt_thm31_inv_x {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (hx : x ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun _ x _ ↦
        (ε₁ : ℂ) / (x : ℂ) * (Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) : ℂ))
      (fun _ x _ ↦
        (ε₂ : ℂ) / (x : ℂ) * (Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) : ℂ))
      t x y := by
  obtain ⟨hS₁, hS₂, hb1, hb2⟩ := pos_balance hdet hr₁ hr₂
  refine solvesCoupledNLSAt_congr_eq (coupled_stationary_ode (m₀ := 1) (s := 1) (β := 0)
    (F := fun u ↦ 1 / u) hε₁ hε₂ hS₁ hS₂ hb1 hb2 (contDiffAt_inv_self hx)
    (by rw [deriv_deriv_inv_self hx]; ring)) ?_ ?_ <;> (ext τ u v; rw [polarWave_def]; simp; ring)

/-- Stationary radial inverse-distance solution pair of the coupled two-dimensional cubic nonlinear
Schrödinger system away from `x^2 + y^2 = 0` when `a₁ b₂ - a₂ b₁ ≠ 0` and both radicands are
nonnegative. -/
theorem solvesCoupledNLSAt_thm31_radial {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun _ x y ↦ (ε₁ : ℂ) *
        (Real.sqrt ((b₁ * c₂ - b₂ * c₁) / ((a₁ * b₂ - a₂ * b₁) * (x ^ 2 + y ^ 2))) : ℂ))
      (fun _ x y ↦ (ε₂ : ℂ) *
        (Real.sqrt ((a₂ * c₁ - a₁ * c₂) / ((a₁ * b₂ - a₂ * b₁) * (x ^ 2 + y ^ 2))) : ℂ))
      t x y := by
  set C₁ := (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)
  set C₂ := (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)
  obtain ⟨hb1, hb2⟩ := cramer_coupled_balance (c₁ := c₁) (c₂ := c₂) hdet
  rw [mul_div_assoc, mul_div_assoc] at hb1 hb2
  have hc1 : c₁ + a₁ * C₁ + b₁ * C₂ = 0 := by dsimp only [C₁, C₂]; linarith
  have hc2 : c₂ + a₂ * C₁ + b₂ * C₂ = 0 := by dsimp only [C₁, C₂]; linarith
  have hxy0 : (x - 0) ^ 2 + (y - 0) ^ 2 ≠ 0 := by simpa using hxy
  have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) hxy.symm
  have hlap_mul : ∀ {C : ℝ}, 0 ≤ C → ∀ ε : ℝ,
      planarLaplacian (fun p : ℝ × ℝ ↦ ε * Real.sqrt (C / (p.1 ^ 2 + p.2 ^ 2))) x y =
        ε * (Real.sqrt (C / (x ^ 2 + y ^ 2)) / (x ^ 2 + y ^ 2)) := fun {C} hC ε ↦ by
    have hcd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Real.sqrt (C / (p.1 ^ 2 + p.2 ^ 2))) (x, y) := by
      simpa only [sub_zero] using contDiffAt_sqrt_div_shifted hC hxy0
    have hu : ContDiffAt ℝ 2 (fun s ↦ Real.sqrt (C / (s ^ 2 + y ^ 2))) x :=
      ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ Real.sqrt (C / (p.1 ^ 2 + p.2 ^ 2)))
        (f := fun s ↦ (s, y)) x hcd (by fun_prop)
    have hv : ContDiffAt ℝ 2 (fun s ↦ Real.sqrt (C / (x ^ 2 + s ^ 2))) y :=
      ContDiffAt.comp (g := fun p : ℝ × ℝ ↦ Real.sqrt (C / (p.1 ^ 2 + p.2 ^ 2)))
        (f := fun s ↦ (x, s)) y hcd (by fun_prop)
    have hl := laplacian2D_sqrt_div_shifted (C := C) hC hxy0
    simp only [sub_zero, planarLaplacian_def] at hl ⊢
    rw [deriv_deriv_const_mul hu, deriv_deriv_const_mul hv, ← mul_add, hl]
  have hsol := solvesCoupledNLSAt_stationary_2d (a₁ := a₁) (b₁ := b₁) (c₁ := c₁) (a₂ := a₂)
    (b₂ := b₂) (c₂ := c₂) (k₁ := 0) (k₂ := 0) (t := t)
    (ζ₁ := fun p ↦ ε₁ * Real.sqrt (C₁ / (p.1 ^ 2 + p.2 ^ 2)))
    (ζ₂ := fun p ↦ ε₂ * Real.sqrt (C₂ / (p.1 ^ 2 + p.2 ^ 2)))
    (contDiffAt_const.mul (by simpa only [sub_zero] using contDiffAt_sqrt_div_shifted hr₁ hxy0))
    (contDiffAt_const.mul (by simpa only [sub_zero] using contDiffAt_sqrt_div_shifted hr₂ hxy0))
    ?_ ?_
  · refine solvesCoupledNLSAt_congr_eq hsol ?_ ?_ <;> (ext τ u v; rw [polarWave_def, div_div]; simp)
  · rw [hlap_mul hr₁ ε₁]; dsimp only
    rw [mul_pow, mul_pow, sq_eq_one_of_sign hε₁, sq_eq_one_of_sign hε₂,
      Real.sq_sqrt (div_nonneg hr₁ hpos.le), Real.sq_sqrt (div_nonneg hr₂ hpos.le)]
    linear_combination (ε₁ * Real.sqrt (C₁ / (x ^ 2 + y ^ 2)) / (x ^ 2 + y ^ 2)) * hc1
  · rw [hlap_mul hr₂ ε₂]; dsimp only
    rw [mul_pow, mul_pow, sq_eq_one_of_sign hε₁, sq_eq_one_of_sign hε₂,
      Real.sq_sqrt (div_nonneg hr₁ hpos.le), Real.sq_sqrt (div_nonneg hr₂ hpos.le)]
    linear_combination (ε₂ * Real.sqrt (C₂ / (x ^ 2 + y ^ 2)) / (x ^ 2 + y ^ 2)) * hc2

/-- Periodic `\tan x` coupled solution pair away from zeros of `\cos x` when `a₁ b₂ - a₂ b₁ ≠ 0`
and both amplitude radicands are nonnegative. -/
theorem solvesCoupledNLSAt_thm31_tan {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (hx : Real.cos x ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (ε₁ : ℂ) * (Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp ((2 * c₁ * t : ℂ) * I) * (Real.tan x : ℂ))
      (fun t x _ ↦ (ε₂ : ℂ) * (Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp ((2 * c₂ * t : ℂ) * I) * (Real.tan x : ℂ)) t x y := by
  obtain ⟨hS₁, hS₂, hb1, hb2⟩ := pos_balance hdet hr₁ hr₂
  refine solvesCoupledNLSAt_congr_eq (coupled_stationary_ode (m₀ := 1) (s := 1) (β := 2)
    (F := Real.tan) hε₁ hε₂ hS₁ hS₂ hb1 hb2 (contDiffAt_tan hx) (by rw [deriv_deriv_tan hx]; ring))
    ?_ ?_ <;> (ext τ u v; rw [polarWave_def]; push_cast; ring)

/-- Periodic `\sec x = (\cos x)⁻¹` coupled solution pair away from zeros of `\cos x` when
`a₁ b₂ - a₂ b₁ ≠ 0` and both amplitude radicands are nonnegative. -/
theorem solvesCoupledNLSAt_thm31_sec {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (hx : Real.cos x ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (ε₁ : ℂ) * (Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp ((-c₁ * t : ℂ) * I) * ((Real.cos x)⁻¹ : ℂ))
      (fun t x _ ↦ (ε₂ : ℂ) * (Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp ((-c₂ * t : ℂ) * I) * ((Real.cos x)⁻¹ : ℂ)) t x y := by
  obtain ⟨hS₁, hS₂, hb1, hb2⟩ := pos_balance hdet hr₁ hr₂
  refine solvesCoupledNLSAt_congr_eq (coupled_stationary_ode (m₀ := 1) (s := 1) (β := -1)
    (F := fun u ↦ (Real.cos u)⁻¹) hε₁ hε₂ hS₁ hS₂ hb1 hb2 (contDiffAt_inv_cos hx)
    (by rw [deriv_deriv_inv_cos hx]; ring)) ?_ ?_ <;>
    (ext τ u v; rw [polarWave_def]; push_cast; ring)

/-- Hyperbolic `\coth x` coupled solution pair away from `x = 0` when `a₁ b₂ - a₂ b₁ ≠ 0` and both
amplitude radicands are nonnegative. -/
theorem solvesCoupledNLSAt_thm31_coth {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (hx : x ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (ε₁ : ℂ) * (Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp ((-2 * c₁ * t : ℂ) * I) * (Real.coth x : ℂ))
      (fun t x _ ↦ (ε₂ : ℂ) * (Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp ((-2 * c₂ * t : ℂ) * I) * (Real.coth x : ℂ)) t x y := by
  obtain ⟨hS₁, hS₂, hb1, hb2⟩ := pos_balance hdet hr₁ hr₂
  refine solvesCoupledNLSAt_congr_eq (coupled_stationary_ode (m₀ := 1) (s := 1) (β := -2)
    (F := Real.coth) hε₁ hε₂ hS₁ hS₂ hb1 hb2 (contDiffAt_coth hx)
    (by rw [deriv_deriv_coth hx]; ring)) ?_ ?_ <;> (ext τ u v; rw [polarWave_def]; push_cast; ring)

/-- Hyperbolic `\mathrm{csch}\, x = (\sinh x)⁻¹` coupled solution pair away from `x = 0` when
`a₁ b₂ - a₂ b₁ ≠ 0` and both amplitude radicands are nonnegative. -/
theorem solvesCoupledNLSAt_thm31_csch {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (hx : x ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (ε₁ : ℂ) * (Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp ((c₁ * t : ℂ) * I) * ((Real.sinh x)⁻¹ : ℂ))
      (fun t x _ ↦ (ε₂ : ℂ) * (Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp ((c₂ * t : ℂ) * I) * ((Real.sinh x)⁻¹ : ℂ)) t x y := by
  obtain ⟨hS₁, hS₂, hb1, hb2⟩ := pos_balance hdet hr₁ hr₂
  refine solvesCoupledNLSAt_congr_eq (coupled_stationary_ode (m₀ := 1) (s := 1) (β := 1)
    (F := fun u ↦ (Real.sinh u)⁻¹) hε₁ hε₂ hS₁ hS₂ hb1 hb2 (contDiffAt_inv_sinh hx)
    (by rw [deriv_deriv_inv_sinh hx]; ring)) ?_ ?_ <;>
    (ext τ u v; rw [polarWave_def]; push_cast; ring)

/-- Global Jacobi elliptic `\mathrm{sn}(x, m)` coupled solution pair for every real modulus `m` when
`a₁ b₂ - a₂ b₁ ≠ 0` and both positive-branch amplitude radicands are nonnegative. -/
theorem solvesCoupledNLSAt_thm31_sn {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ m t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (m : ℂ) * (ε₁ : ℂ) *
        (Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp ((-(1 + m ^ 2) * c₁ * t : ℂ) * I) * (TauCeti.Real.jacobiSnExt m x : ℂ))
      (fun t x _ ↦ (m : ℂ) * (ε₂ : ℂ) *
        (Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp ((-(1 + m ^ 2) * c₂ * t : ℂ) * I) *
        (TauCeti.Real.jacobiSnExt m x : ℂ)) t x y := by
  obtain ⟨hS₁, hS₂, hb1, hb2⟩ := pos_balance hdet hr₁ hr₂
  refine solvesCoupledNLSAt_congr_eq (coupled_stationary_ode (m₀ := m) (s := 1) (β := -(1 + m ^ 2))
    (F := TauCeti.Real.jacobiSnExt m) hε₁ hε₂ hS₁ hS₂ hb1 hb2 (contDiff_jacobiSnExt m).contDiffAt
    (by rw [deriv_deriv_jacobiSnExt m x]; ring)) ?_ ?_ <;>
    (ext τ u v; rw [polarWave_def]; push_cast; ring)

/-- Global Jacobi elliptic `\mathrm{cn}(x, m)` coupled solution pair for every real modulus `m` when
`a₁ b₂ - a₂ b₁ ≠ 0` and both negated-branch amplitude radicands are nonnegative. -/
theorem solvesCoupledNLSAt_thm31_cn {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ m t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (m : ℂ) * (ε₁ : ℂ) *
        (Real.sqrt (2 * (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp (((2 * m ^ 2 - 1) * c₁ * t : ℂ) * I) * (TauCeti.Real.jacobiCnExt m x : ℂ))
      (fun t x _ ↦ (m : ℂ) * (ε₂ : ℂ) *
        (Real.sqrt (2 * (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp (((2 * m ^ 2 - 1) * c₂ * t : ℂ) * I) *
        (TauCeti.Real.jacobiCnExt m x : ℂ)) t x y := by
  obtain ⟨hS₁, hS₂, hb1, hb2⟩ := neg_balance hdet hr₁ hr₂
  refine solvesCoupledNLSAt_congr_eq (coupled_stationary_ode (m₀ := m) (s := -1)
    (β := 2 * m ^ 2 - 1) (F := TauCeti.Real.jacobiCnExt m) hε₁ hε₂ hS₁ hS₂ hb1 hb2
    (contDiff_jacobiCnExt m).contDiffAt (by rw [deriv_deriv_jacobiCnExt m x]; ring)) ?_ ?_ <;>
    (ext τ u v; rw [polarWave_def]; push_cast; ring)

/-- Repaired global Jacobi elliptic `\mathrm{dn}(x, m)` coupled solution pair for every real
modulus `m` with dispersion coefficient `c₂` in the second component's phase
`e^{(2 - m^2) c_2 t i}`. -/
theorem solvesCoupledNLSAt_thm31_dn {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ m t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (ε₁ : ℂ) *
        (Real.sqrt (2 * (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp (((2 - m ^ 2) * c₁ * t : ℂ) * I) * (TauCeti.Real.jacobiDnExt m x : ℂ))
      (fun t x _ ↦ (ε₂ : ℂ) *
        (Real.sqrt (2 * (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
        Complex.exp (((2 - m ^ 2) * c₂ * t : ℂ) * I) *
        (TauCeti.Real.jacobiDnExt m x : ℂ)) t x y := by
  obtain ⟨hS₁, hS₂, hb1, hb2⟩ := neg_balance hdet hr₁ hr₂
  refine solvesCoupledNLSAt_congr_eq (coupled_stationary_ode (m₀ := 1) (s := -1) (β := 2 - m ^ 2)
    (F := TauCeti.Real.jacobiDnExt m) hε₁ hε₂ hS₁ hS₂ hb1 hb2 (contDiff_jacobiDnExt m).contDiffAt
    (by rw [deriv_deriv_jacobiDnExt m x]; ring)) ?_ ?_ <;>
    (ext τ u v; rw [polarWave_def]; push_cast; ring)

/-- Smooth counterexample at `(a₁, b₁, c₁, a₂, b₂, c₂) = (1, 1, 1, 1, 3, 2)` (where
`a₁ b₂ - a₂ b₁ = 2 ≠ 0`, both negated-branch radicands equal `1 / 2 > 0`, and `c₁ ≠ c₂`), `m = 0`,
and `(t, x, y) = (0, 0, 0)` refuting the printed coefficient `c₁` in the second component's phase
of the `\mathrm{dn}` pair. -/
theorem not_solvesCoupledNLSAt_thm31_dn_printed :
    let a₁ : ℝ := 1; let b₁ : ℝ := 1; let c₁ : ℝ := 1
    let a₂ : ℝ := 1; let b₂ : ℝ := 3; let c₂ : ℝ := 2; let m : ℝ := 0
    a₁ * b₂ - a₂ * b₁ ≠ 0 ∧ 0 < (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁) ∧
      0 < (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁) ∧ c₁ ≠ c₂ ∧
      ¬ SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
        (fun t x _ ↦ (1 : ℂ) *
          (Real.sqrt (2 * (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
          Complex.exp (((2 - m ^ 2) * c₁ * t : ℂ) * I) * (TauCeti.Real.jacobiDnExt m x : ℂ))
        (fun t x _ ↦ (1 : ℂ) *
          (Real.sqrt (2 * (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) : ℂ) *
          Complex.exp (((2 - m ^ 2) * c₁ * t : ℂ) * I) * (TauCeti.Real.jacobiDnExt m x : ℂ))
        0 0 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun hpr ↦ ?_⟩
  let η : ℝ → ℝ → ℝ → ℝ := fun _ x _ ↦ TauCeti.Real.jacobiDnExt 0 x
  have hrep : SolvesCoupledNLSAt 1 1 1 1 3 2
      (polarWave η (fun t _ _ ↦ 2 * t)) (polarWave η (fun t _ _ ↦ 4 * t)) 0 0 0 := by
    refine solvesCoupledNLSAt_congr_eq (solvesCoupledNLSAt_thm31_dn (a₁ := 1) (b₁ := 1) (c₁ := 1)
      (a₂ := 1) (b₂ := 3) (c₂ := 2) (ε₁ := 1) (ε₂ := 1) (m := 0) (Or.inl rfl) (Or.inl rfl)
      (by norm_num) (by norm_num) (by norm_num)) ?_ ?_ <;>
      (ext t x y; rw [polarWave_def]; dsimp only [η]; norm_num)
  have hpr' : SolvesCoupledNLSAt 1 1 1 1 3 2
      (polarWave η (fun t _ _ ↦ 2 * t)) (polarWave η (fun t _ _ ↦ 2 * t)) 0 0 0 := by
    refine solvesCoupledNLSAt_congr_eq hpr ?_ ?_ <;>
      (ext t x y; rw [polarWave_def]; dsimp only [η]; norm_num)
  have hη : ContDiffAt ℝ 2 (uncurry3 η) (0, 0, 0) :=
    (contDiff_jacobiDnExt 0).contDiffAt.comp (0, 0, 0) contDiffAt_snd.fst
  have hμ (k : ℝ) : ContDiffAt ℝ 2 (uncurry3 fun t _ _ : ℝ ↦ k * t) (0, 0, 0) := by
    rw [uncurry3_def]; fun_prop
  have ht (k : ℝ) : partialT (fun t _ _ : ℝ ↦ k * t) 0 0 0 = k := by
    rw [partialT_def]; exact (((hasDerivAt_id (0 : ℝ)).const_mul k).congr_deriv (by ring)).deriv
  have hd1 := ((solvesCoupledNLSAt_polarWave_iff hη (hμ 2) hη (hμ 4)).mp hrep).2.2.2
  have hd2 := ((solvesCoupledNLSAt_polarWave_iff hη (hμ 2) hη (hμ 2)).mp hpr').2.2.2
  rw [polarDispersionCoupled2_def, ht 4, partialX_def, partialY_def, deriv_const] at hd1
  rw [polarDispersionCoupled2_def, ht 2, partialX_def, partialY_def, deriv_const] at hd2
  dsimp only [η] at hd1 hd2; rw [TauCeti.Real.jacobiDnExt_zero 0] at hd1 hd2; linarith

/-- Degenerate-determinant trigonometric `(d \ell \sin x, \ell \cos x)` coupled solution pair when
`b₁ = a₁ d^2` and `b₂ = a₂ d^2`. -/
theorem solvesCoupledNLSAt_thm31_sin_cos {a₁ b₁ c₁ a₂ b₂ c₂ d ℓ t x y : ℝ}
    (hb₁ : b₁ = a₁ * d ^ 2) (hb₂ : b₂ = a₂ * d ^ 2) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦
        (d : ℂ) * (ℓ : ℂ) * Complex.exp (((a₁ * (d * ℓ) ^ 2 - c₁) * t : ℂ) * I) * (Real.sin x : ℂ))
      (fun t x _ ↦
        (ℓ : ℂ) * Complex.exp (((a₂ * (d * ℓ) ^ 2 - c₂) * t : ℂ) * I) * (Real.cos x : ℂ))
      t x y := by
  have hd_sin : deriv (deriv Real.sin) x = -Real.sin x := by rw [Real.deriv_sin, Real.deriv_cos]
  have hd_cos : deriv (deriv Real.cos) x = -Real.cos x := by
    rw [show deriv Real.cos = fun u ↦ -Real.sin u from funext fun u ↦ (Real.hasDerivAt_cos u).deriv]
    exact (Real.hasDerivAt_sin x).neg.deriv
  have hpyth := Real.sin_sq_add_cos_sq x
  have hsol := solvesCoupledNLSAt_stationary_2d (a₁ := a₁) (b₁ := b₁) (c₁ := c₁) (a₂ := a₂)
    (b₂ := b₂) (c₂ := c₂) (k₁ := a₁ * (d * ℓ) ^ 2 - c₁) (k₂ := a₂ * (d * ℓ) ^ 2 - c₂) (t := t)
    (ζ₁ := fun p ↦ (d * ℓ) * Real.sin p.1) (ζ₂ := fun p ↦ ℓ * Real.cos p.1)
    (contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp (x, y) contDiffAt_fst))
    (contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.comp (x, y) contDiffAt_fst)) ?_ ?_
  · refine solvesCoupledNLSAt_congr_eq hsol ?_ ?_ <;>
      · ext τ u v; rw [polarWave_def]; push_cast; ring
  · rw [planarLaplacian_def]; dsimp only
    rw [deriv_deriv_const_mul Real.contDiff_sin.contDiffAt,
      show deriv (deriv fun _ : ℝ ↦ (d * ℓ) * Real.sin x) y = 0 by simp, add_zero, hd_sin, hb₁]
    linear_combination a₁ * d ^ 3 * ℓ ^ 3 * Real.sin x * hpyth
  · rw [planarLaplacian_def]; dsimp only
    rw [deriv_deriv_const_mul Real.contDiff_cos.contDiffAt,
      show deriv (deriv fun _ : ℝ ↦ ℓ * Real.cos x) y = 0 by simp, add_zero, hd_cos, hb₂]
    linear_combination a₂ * d ^ 2 * ℓ ^ 3 * Real.cos x * hpyth

/-- Degenerate-determinant hyperbolic `(d \ell \cosh x, \ell \sinh x)` coupled solution pair when
`b₁ = -a₁ d^2` and `b₂ = -a₂ d^2`. -/
theorem solvesCoupledNLSAt_thm31_cosh_sinh {a₁ b₁ c₁ a₂ b₂ c₂ d ℓ t x y : ℝ}
    (hb₁ : b₁ = -a₁ * d ^ 2) (hb₂ : b₂ = -a₂ * d ^ 2) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦
        (d : ℂ) * (ℓ : ℂ) * Complex.exp (((a₁ * (d * ℓ) ^ 2 + c₁) * t : ℂ) * I) * (Real.cosh x : ℂ))
      (fun t x _ ↦
        (ℓ : ℂ) * Complex.exp (((a₂ * (d * ℓ) ^ 2 + c₂) * t : ℂ) * I) * (Real.sinh x : ℂ))
      t x y := by
  have hd_cosh : deriv (deriv Real.cosh) x = Real.cosh x := by rw [Real.deriv_cosh, Real.deriv_sinh]
  have hd_sinh : deriv (deriv Real.sinh) x = Real.sinh x := by rw [Real.deriv_sinh, Real.deriv_cosh]
  have hpyth := Real.cosh_sq_sub_sinh_sq x
  have hsol := solvesCoupledNLSAt_stationary_2d (a₁ := a₁) (b₁ := b₁) (c₁ := c₁) (a₂ := a₂)
    (b₂ := b₂) (c₂ := c₂) (k₁ := a₁ * (d * ℓ) ^ 2 + c₁) (k₂ := a₂ * (d * ℓ) ^ 2 + c₂) (t := t)
    (ζ₁ := fun p ↦ (d * ℓ) * Real.cosh p.1) (ζ₂ := fun p ↦ ℓ * Real.sinh p.1)
    (contDiffAt_const.mul (Real.contDiff_cosh.contDiffAt.comp (x, y) contDiffAt_fst))
    (contDiffAt_const.mul (Real.contDiff_sinh.contDiffAt.comp (x, y) contDiffAt_fst)) ?_ ?_
  · refine solvesCoupledNLSAt_congr_eq hsol ?_ ?_ <;>
      · ext τ u v; rw [polarWave_def]; push_cast; ring
  · rw [planarLaplacian_def]; dsimp only
    rw [deriv_deriv_const_mul Real.contDiff_cosh.contDiffAt,
      show deriv (deriv fun _ : ℝ ↦ (d * ℓ) * Real.cosh x) y = 0 by simp, add_zero, hd_cosh, hb₁]
    linear_combination a₁ * d ^ 3 * ℓ ^ 3 * Real.cosh x * hpyth
  · rw [planarLaplacian_def]; dsimp only
    rw [deriv_deriv_const_mul Real.contDiff_sinh.contDiffAt,
      show deriv (deriv fun _ : ℝ ↦ ℓ * Real.sinh x) y = 0 by simp, add_zero, hd_sinh, hb₂]
    linear_combination a₂ * d ^ 2 * ℓ ^ 3 * Real.sinh x * hpyth

end StationaryAndEllipticSolutions

section SymmetryGeneratedAndNonVacuity

/-- Spatially rotated and phase-shifted rational `1 / (x \cos d₁ + y \sin d₁)` coupled solution
pair obtained via `coupledSymmetryT1Psi` and `coupledSymmetryT1Phi`. -/
theorem solvesCoupledNLSAt_rem32_inv_rotated {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ d₁ d₂ d₃ t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁))
    (hxy : x * Real.cos d₁ + y * Real.sin d₁ ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun _ x y ↦ (ε₁ : ℂ) * Complex.exp ((d₂ : ℂ) * I) /
        ((x : ℂ) * (Real.cos d₁ : ℂ) + (y : ℂ) * (Real.sin d₁ : ℂ)) *
        (Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) : ℂ))
      (fun _ x y ↦ (ε₂ : ℂ) * Complex.exp ((d₃ : ℂ) * I) /
        ((x : ℂ) * (Real.cos d₁ : ℂ) + (y : ℂ) * (Real.sin d₁ : ℂ)) *
        (Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) : ℂ)) t x y := by
  have h := solvesCoupledNLSAt_coupledSymmetryT1 (d := 1) (d₁ := d₁) (d₂ := 0) (d₃ := d₂)
    (d₄ := d₃) (t := t) (x := x) (y := y)
    (solvesCoupledNLSAt_thm31_inv_x hε₁ hε₂ hdet hr₁ hr₂ (by simpa using hxy))
  refine solvesCoupledNLSAt_congr_eq h ?_ ?_
  · ext τ u v; rw [coupledSymmetryT1Psi_def, symmetryT1_def]; simp; ring
  · ext τ u v; rw [coupledSymmetryT1Phi_def, symmetryT1_def]; simp; ring

/-- Rotated, parabolically scaled, and phase-shifted hyperbolic `(\cosh, \sinh)` coupled solution
pair when `b₁ = -a₁ d^2` and `b₂ = -a₂ d^2`. -/
theorem solvesCoupledNLSAt_rem32_cosh_sinh_rotated {a₁ b₁ c₁ a₂ b₂ c₂ d ℓ d₁ d₂ d₃ d₄ t x y : ℝ}
    (hb₁ : b₁ = -a₁ * d ^ 2) (hb₂ : b₂ = -a₂ * d ^ 2) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ (d : ℂ) * (d₂ : ℂ) * (ℓ : ℂ) *
        Complex.exp ((((a₁ * (d * ℓ) ^ 2 + c₁) * d₂ ^ 2 * t + d₃ : ℝ) : ℂ) * I) *
        (Real.cosh (d₂ * (x * Real.cos d₁ + y * Real.sin d₁)) : ℂ))
      (fun t x y ↦ (d₂ : ℂ) * (ℓ : ℂ) *
        Complex.exp ((((a₂ * (d * ℓ) ^ 2 + c₂) * d₂ ^ 2 * t + d₄ : ℝ) : ℂ) * I) *
        (Real.sinh (d₂ * (x * Real.cos d₁ + y * Real.sin d₁)) : ℂ)) t x y := by
  have h := solvesCoupledNLSAt_coupledSymmetryT1 (a₁ := a₁) (b₁ := b₁) (c₁ := c₁) (a₂ := a₂)
    (b₂ := b₂) (c₂ := c₂) (d := d₂) (d₁ := d₁) (d₂ := 0) (d₃ := d₃) (d₄ := d₄) (t := t)
    (x := x) (y := y) (solvesCoupledNLSAt_thm31_cosh_sinh (c₁ := c₁) (c₂ := c₂) (ℓ := ℓ)
      (t := d₂ ^ 2 * t + 0) (x := d₂ * (x * Real.cos d₁ + y * Real.sin d₁))
      (y := d₂ * (-x * Real.sin d₁ + y * Real.cos d₁)) hb₁ hb₂)
  refine solvesCoupledNLSAt_congr_eq h ?_ ?_
  · ext τ u v; rw [coupledSymmetryT1Psi_def, symmetryT1_def]
    symm; rw [show (((a₁ * (d * ℓ) ^ 2 + c₁) * d₂ ^ 2 * τ + d₃ : ℝ) : ℂ) * I =
      (d₃ : ℂ) * I + ((a₁ * (d * ℓ) ^ 2 + c₁ : ℂ) * ((d₂ ^ 2 * τ + 0 : ℝ) : ℂ) * I) by
      push_cast; ring, Complex.exp_add]; ring
  · ext τ u v; rw [coupledSymmetryT1Phi_def, symmetryT1_def]
    symm; rw [show (((a₂ * (d * ℓ) ^ 2 + c₂) * d₂ ^ 2 * τ + d₄ : ℝ) : ℂ) * I =
      (d₄ : ℂ) * I + ((a₂ * (d * ℓ) ^ 2 + c₂ : ℂ) * ((d₂ ^ 2 * τ + 0 : ℝ) : ℂ) * I) by
      push_cast; ring, Complex.exp_add]; ring

/-- Repaired Galilean-boosted and spatially translated radial inverse-distance coupled solution pair
with `-(d₁^2 + d₃^2) t` in both phases and `(y - d₃ t + d₄)^2` in both denominators. -/
theorem solvesCoupledNLSAt_rem32_radial_boosted {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ d₁ d₂ d₃ d₄ t x y : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁))
    (hxy : (x - d₁ * t + d₂) ^ 2 + (y - d₃ * t + d₄) ^ 2 ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ (ε₁ : ℂ) *
        Complex.exp ((((2 * (d₁ * x + d₃ * y) - (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c₁) : ℝ) : ℂ) * I) *
        (Real.sqrt ((b₁ * c₂ - b₂ * c₁) / ((a₁ * b₂ - a₂ * b₁) *
          ((x - d₁ * t + d₂) ^ 2 + (y - d₃ * t + d₄) ^ 2))) : ℂ))
      (fun t x y ↦ (ε₂ : ℂ) *
        Complex.exp ((((2 * (d₁ * x + d₃ * y) - (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c₂) : ℝ) : ℂ) * I) *
        (Real.sqrt ((a₂ * c₁ - a₁ * c₂) / ((a₁ * b₂ - a₂ * b₁) *
          ((x - d₁ * t + d₂) ^ 2 + (y - d₃ * t + d₄) ^ 2))) : ℂ)) t x y := by
  have h := solvesCoupledNLSAt_coupledSymmetryT2 (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (d₄ := d₄)
    hc₁ hc₂ (solvesCoupledNLSAt_thm31_radial (t := t) hε₁ hε₂ hdet hr₁ hr₂ hxy)
  refine solvesCoupledNLSAt_congr_eq h ?_ ?_
  · ext τ u v; rw [coupledSymmetryT2Psi_def, symmetryT2_def]; ring
  · ext τ u v; rw [coupledSymmetryT2Phi_def, symmetryT2_def]; ring

/-- Concrete counterexample on valid parameters (`a₁ b₂ - a₂ b₁ = -3 ≠ 0`, `c₁ = c₂ = 3 ≠ 0`, both
radicands equal to `1 > 0`, and denominator equal to `1 ≠ 0`) refuting the printed Galilean-boosted
radial pair with `+(d₁^2 + d₃^2) t` in the phase and `(y - d₂ t + d₄)^2` in the denominator. -/
theorem not_solvesCoupledNLSAt_rem32_printed :
    let a₁ : ℝ := -1; let b₁ : ℝ := -2; let c₁ : ℝ := 3
    let a₂ : ℝ := -2; let b₂ : ℝ := -1; let c₂ : ℝ := 3
    let d₁ : ℝ := 2; let d₂ : ℝ := 0; let d₃ : ℝ := 0; let d₄ : ℝ := 1
    a₁ * b₂ - a₂ * b₁ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      0 < (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁) ∧
      0 < (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁) ∧
      (0 - d₁ * 0 + d₂) ^ 2 + (0 - d₂ * 0 + d₄) ^ 2 ≠ 0 ∧
      ¬ SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
        (fun t x y ↦ (1 : ℂ) *
          Complex.exp ((((2 * (d₁ * x + d₃ * y) + (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c₁) : ℝ) : ℂ) * I) *
          (Real.sqrt ((b₁ * c₂ - b₂ * c₁) / ((a₁ * b₂ - a₂ * b₁) *
            ((x - d₁ * t + d₂) ^ 2 + (y - d₂ * t + d₄) ^ 2))) : ℂ))
        (fun t x y ↦ (1 : ℂ) *
          Complex.exp ((((2 * (d₁ * x + d₃ * y) + (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c₂) : ℝ) : ℂ) * I) *
          (Real.sqrt ((a₂ * c₁ - a₁ * c₂) / ((a₁ * b₂ - a₂ * b₁) *
            ((x - d₁ * t + d₂) ^ 2 + (y - d₂ * t + d₄) ^ 2))) : ℂ)) 0 0 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun hpr ↦ ?_⟩
  let ξ : ℝ → ℝ → ℝ → ℝ := fun t x y ↦ (Real.sqrt ((x - 2 * t) ^ 2 + (y + 1) ^ 2))⁻¹
  let φs (s : ℝ) : ℝ → ℝ → ℝ → ℝ := fun t x _ ↦ (x + s * t) / 3
  have hrad (t x y : ℝ) : (-2 * (3 : ℝ) - -1 * 3) /
      ((-1 * -1 - -2 * -2) * ((x - 2 * t + 0) ^ 2 + (y - 0 * t + 1) ^ 2)) =
      ((x - 2 * t) ^ 2 + (y + 1) ^ 2)⁻¹ := by
    rw [show (-2 * (3 : ℝ) - -1 * 3) = -3 * 1 by norm_num,
      show (-1 * (-1 : ℝ) - -2 * -2) = -3 by norm_num,
      mul_div_mul_left _ _ (by norm_num : (-3 : ℝ) ≠ 0), one_div]; ring_nf
  have hrep : SolvesCoupledNLSAt (-1) (-2) 3 (-2) (-1) 3
      (polarWave ξ (φs (-1))) (polarWave ξ (φs (-1))) 0 0 0 := by
    refine solvesCoupledNLSAt_congr_eq (solvesCoupledNLSAt_rem32_radial_boosted (a₁ := -1)
      (b₁ := -2) (c₁ := 3) (a₂ := -2) (b₂ := -1) (c₂ := 3) (ε₁ := 1) (ε₂ := 1) (d₁ := 2) (d₂ := 0)
      (d₃ := 0) (d₄ := 1) (Or.inl rfl) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)) ?_ ?_ <;>
      (ext t x y; rw [polarWave_def]; dsimp only [ξ, φs]
       rw [hrad t x y, Real.sqrt_inv]; push_cast; ring_nf)
  have hpr' : SolvesCoupledNLSAt (-1) (-2) 3 (-2) (-1) 3
      (polarWave ξ (φs 1)) (polarWave ξ (φs 1)) 0 0 0 := by
    refine solvesCoupledNLSAt_congr_eq hpr ?_ ?_ <;>
      (ext t x y; rw [polarWave_def]; dsimp only [ξ, φs]
       rw [hrad t x y, Real.sqrt_inv]; push_cast; ring_nf)
  have hξ : ContDiffAt ℝ 2 (uncurry3 ξ) (0, 0, 0) :=
    ((show ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ (p.2.1 - 2 * p.1) ^ 2 + (p.2.2 + 1) ^ 2) (0, 0, 0)
      by fun_prop).sqrt (by norm_num)).inv (by norm_num)
  have hφ (s : ℝ) : ContDiffAt ℝ 2 (uncurry3 (φs s)) (0, 0, 0) := by rw [uncurry3_def]; fun_prop
  have hd_rep := ((solvesCoupledNLSAt_polarWave_iff hξ (hφ (-1)) hξ (hφ (-1))).mp hrep).2.1
  have hd_pr := ((solvesCoupledNLSAt_polarWave_iff hξ (hφ 1) hξ (hφ 1)).mp hpr').2.1
  have hpx : partialX (φs 1) 0 0 0 = partialX (φs (-1)) 0 0 0 := by
    rw [partialX_def, partialX_def]; congr 1; ext u; dsimp [φs]; ring
  have hpy : partialY (φs 1) 0 0 0 = partialY (φs (-1)) 0 0 0 := by
    rw [partialY_def, partialY_def]; congr 1; ext v; dsimp [φs]; ring
  have hpt (s : ℝ) : partialT (φs s) 0 0 0 = s / 3 := by
    rw [partialT_def]
    exact (((((hasDerivAt_const (0 : ℝ) (0 : ℝ)).add
      ((hasDerivAt_id 0).const_mul s)).div_const 3).congr_deriv (by ring))).deriv
  have hξ0 : ξ 0 0 0 = 1 := by dsimp [ξ]; norm_num
  rw [polarDispersionCoupled_def, hpt (-1), hξ0] at hd_rep
  rw [polarDispersionCoupled_def, hpx, hpy, hpt 1, hξ0] at hd_pr
  linarith

/-- Explicit non-degenerate joint non-vacuity witness for the coupled stationary solution families:
there exist nonzero real parameters `(a₁, b₁, c₁, a₂, b₂, c₂)` with `a₁ b₂ - a₂ b₁ ≠ 0`, strictly
positive amplitude radicands, and a classical `C^2` coupled solution pair `(ψ, φ)` with nonvanishing
amplitudes in both components. -/
theorem exists_thm31_strict_pos_radicands :
    ∃ (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (ψ φ : ℝ → ℝ → ℝ → ℂ),
      a₁ * b₂ - a₂ * b₁ ≠ 0 ∧ 0 < (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁) ∧
        0 < (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁) ∧ ψ 0 1 0 ≠ 0 ∧ φ 0 1 0 ≠ 0 ∧
        SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ ψ φ 0 1 0 := by
  have hne : ((1 : ℂ) / (1 : ℂ) *
      (Real.sqrt (2 * (-2 * 3 - -1 * 3) / (-1 * -1 - -2 * -2)) : ℂ)) ≠ 0 := by norm_num
  exact ⟨-1, -2, 3, -2, -1, 3, _, _, by norm_num, by norm_num, by norm_num, hne, hne,
    solvesCoupledNLSAt_thm31_inv_x (ε₁ := 1) (ε₂ := 1) (Or.inl rfl) (Or.inl rfl)
      (by norm_num) (by norm_num) (by norm_num) one_ne_zero⟩

end SymmetryGeneratedAndNonVacuity

end Papers.arxiv_0806_4929
