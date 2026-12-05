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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_0806_4929.Reductions
import Papers.arxiv_0806_4929.Symmetries

/-!
# Stationary, Cylindrical, and Anisotropic Exact Solutions of the Single 2D Cubic NLS Equation

This module formalizes the exact classical `C^2` solutions of the two-dimensional cubic nonlinear
Schrödinger equation derived in Cases 1, 2, and 3 of Section 2 in Xiaoping Xu, `arXiv:0806.4929v1`,
together with their Lie point-symmetry orbits and concrete counterexamples to two printed Galilean
phase sign discrepancies.

## Main declarations

* `solvesNLSAt_thm21_inv_x`, `solvesNLSAt_thm21_radial`, `solvesNLSAt_thm21_tan`,
  `solvesNLSAt_thm21_sec`, `solvesNLSAt_thm21_coth`, `solvesNLSAt_thm21_csch`,
  `solvesNLSAt_thm21_sn`, `solvesNLSAt_thm21_cn`, `solvesNLSAt_thm21_dn`: all nine stationary-phase
  rational, radial, trigonometric, hyperbolic, and Jacobi elliptic wave solutions.
* `solvesNLSAt_rem22_rotated`, `solvesNLSAt_rem22_boosted`, `not_solvesNLSAt_rem22_printed`:
  rotated and Galilean-boosted rational waves and counterexample to the printed `+` phase sign.
* `solvesNLSAt_thm23_cylindrical`, `solvesNLSAt_thm23_anisotropic`: cylindrical and two-center
  anisotropic quadratic-phase wave solutions on their positive-time domains.
* `solvesNLSAt_rem24_rotated`, `solvesNLSAt_rem24_boosted`, `not_solvesNLSAt_rem24_printed`:
  dilated-rotated and Galilean-boosted cylindrical waves and counterexample to the printed `+`
  phase sign.

## Source correspondence

* `main.tex` (`arXiv:0806.4929v1`):
  - Section 2, Case 1, eqs. `(2.7)`–`(2.26)` and Theorem 2.1 (lines 251–303):
    `solvesNLSAt_thm21_inv_x`, `solvesNLSAt_thm21_radial`, `solvesNLSAt_thm21_tan`,
    `solvesNLSAt_thm21_sec`, `solvesNLSAt_thm21_coth`, `solvesNLSAt_thm21_csch`,
    `solvesNLSAt_thm21_sn`, `solvesNLSAt_thm21_cn`, `solvesNLSAt_thm21_dn`.
  - Section 2, Remark 2.2, eqs. `(2.27)`–`(2.28)` (lines 305–315): `solvesNLSAt_rem22_rotated`,
    `solvesNLSAt_rem22_boosted`, `not_solvesNLSAt_rem22_printed`.
  - Section 2, Cases 2–3, eqs. `(2.29)`–`(2.41)` and Theorem 2.3 (lines 317–367):
    `solvesNLSAt_thm23_cylindrical`, `solvesNLSAt_thm23_anisotropic`.
  - Section 2, Remark 2.4, eqs. `(2.42)`–`(2.43)` (lines 369–379): `solvesNLSAt_rem24_rotated`
    (generalizing `d_1 ≠ 0`), `solvesNLSAt_rem24_boosted`, `not_solvesNLSAt_rem24_printed`.

## Formalization notes

1. In `main.tex` line 313, eq. `(2.28)` prints `+(d_3^2 + d_4^2) t` instead of `-(d_3^2 + d_4^2) t`
   in the Galilean boost phase (`not_solvesNLSAt_rem22_printed`).
2. In `main.tex` line 377, eq. `(2.43)` prints `+(d_5^2 + d_6^2) t` instead of `-(d_5^2 + d_6^2) t`
   in the Galilean boost phase (`not_solvesNLSAt_rem24_printed`). See
   `Papers/arxiv_0806_4929/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0806_4929

open Complex Filter
open scoped Topology

section Helpers

private lemma neg_two_mul_div_nonneg {a c : ℝ} (hac : a * c < 0) : 0 ≤ -(2 * c / a) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne
  rw [show 2 * c / a = 2 * (a * c) / a ^ 2 by field_simp [ha]]
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg a))

private lemma two_mul_div_nonneg {a c : ℝ} (hac : 0 < a * c) : 0 ≤ 2 * c / a := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne'
  rw [show 2 * c / a = 2 * (a * c) / a ^ 2 by field_simp [ha]]
  exact div_nonneg (by linarith) (sq_nonneg a)

private lemma solvesNLSAt_congr_forall {a c : ℝ} {ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (h : ∀ τ u v, ψ₁ τ u v = ψ₂ τ u v) (hsol : SolvesNLSAt a c ψ₂ t x y) :
    SolvesNLSAt a c ψ₁ t x y :=
  (solvesNLSAt_congr_nhds (Filter.Eventually.of_forall fun p ↦ h p.1 p.2.1 p.2.2)).mpr hsol

private lemma solvesNLSAt_case1_focusing {a c β : ℝ} {F : ℝ → ℝ} {t x y : ℝ}
    (hac : a * c < 0) (hF : ContDiffAt ℝ 2 F x)
    (hode : deriv (deriv F) x = 2 * F x ^ 3 + β * F x) :
    SolvesNLSAt a c
      (fun τ u _ ↦ Complex.exp (((β * c * τ : ℝ) : ℂ) * I) *
        (Real.sqrt (-(2 * c / a)) : ℂ) * (F u : ℂ)) t x y := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne
  refine solvesNLSAt_congr_forall
    (fun τ u _ ↦ by simp only [polarWave_def, add_zero]; push_cast; ring)
    (solvesNLSAt_stationary_profile (a := a) (c := c) (b := β * c) (d := 0)
      (ι := Real.sqrt (-(2 * c / a))) (α := 2) (β := β) hF hode (by ring)
      (by rw [Real.sq_sqrt (neg_two_mul_div_nonneg hac)]; field_simp [ha]; ring))

private lemma not_solvesNLSAt_exp_time_mul {a c ω : ℝ} {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hsol : SolvesNLSAt a c ψ t x y) (hω : ω ≠ 0) (hψ : ψ t x y ≠ 0) :
    ¬ SolvesNLSAt a c
      (fun τ u v ↦ Complex.exp (((ω * τ : ℝ) : ℂ) * I) * ψ τ u v) t x y := by
  intro hbad
  rw [solvesNLSAt_iff] at hsol hbad
  rcases hsol with ⟨hcd, hres⟩
  rcases hbad with ⟨_, hres_bad⟩
  let E : ℝ → ℂ := fun τ ↦ Complex.exp (((ω * τ : ℝ) : ℂ) * I)
  have hE_deriv : HasDerivAt E ((ω : ℂ) * I * E t) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    exact (((h1.ofReal_comp).mul_const I).cexp).congr_deriv (by ring)
  have hψ_t : HasDerivAt (fun τ ↦ ψ τ x y) (partialT ψ t x y) t := by
    have hemb : HasDerivAt (fun τ : ℝ ↦ (τ, (x, y))) (1, (0, 0)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, y))
    rw [partialT_eq_fderiv (hcd.differentiableAt (by norm_num))]
    exact (hcd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hemb
  have hpt : partialT (fun τ u v ↦ E τ * ψ τ u v) t x y =
      (ω : ℂ) * I * E t * ψ t x y + E t * partialT ψ t x y := by
    rw [partialT_def]; exact (hE_deriv.mul hψ_t).deriv
  have hpx : ∀ u, partialX (fun τ ξ v ↦ E τ * ψ τ ξ v) t u y = E t * partialX ψ t u y := fun u ↦ by
    simp [partialX_def, deriv_const_mul_field]
  have hpy : ∀ v, partialY (fun τ u η ↦ E τ * ψ τ u η) t x v = E t * partialY ψ t x v := fun v ↦ by
    simp [partialY_def, deriv_const_mul_field]
  have hlap : transverseLaplacian (fun τ u v ↦ E τ * ψ τ u v) t x y =
      E t * transverseLaplacian ψ t x y := by
    rw [transverseLaplacian_def, partialXX_def, partialYY_def, funext hpx, funext hpy,
      deriv_const_mul_field, deriv_const_mul_field, ← partialXX_def, ← partialYY_def,
      transverseLaplacian_def, mul_add]
  have hnorm : ‖E t * ψ t x y‖ ^ 2 = ‖ψ t x y‖ ^ 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [nlsResidual_def, hpt, hlap, hnorm] at hres_bad
  rw [nlsResidual_def] at hres
  have hzero : -(ω : ℂ) * E t * ψ t x y = 0 := by
    linear_combination hres_bad - E t * hres - (ω : ℂ) * E t * ψ t x y * Complex.I_mul_I
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hω))
    (Complex.exp_ne_zero _)) hψ hzero

end Helpers

section StationarySolutions

/-- Stationary rational wave `(1 / x) \sqrt{-2 c / a}` solving the two-dimensional cubic nonlinear
Schrödinger equation when `a * c < 0` and `x \ne 0`. -/
theorem solvesNLSAt_thm21_inv_x {a c x : ℝ} (hac : a * c < 0) (hx : x ≠ 0) (t y : ℝ) :
    SolvesNLSAt a c
      (fun _ x _ ↦ (1 / (x : ℂ)) * (Real.sqrt (-(2 * c / a)) : ℂ)) t x y :=
  solvesNLSAt_congr_forall (fun _ _ _ ↦ by simp; ring)
    (solvesNLSAt_case1_focusing (β := 0) hac (contDiffAt_inv_self hx)
      (by rw [deriv_deriv_inv_self hx]; ring))

/-- Stationary radially symmetric inverse-distance wave `\sqrt{-c / (a (x^2 + y^2))}` solving the
two-dimensional cubic nonlinear Schrödinger equation when `a * c < 0` away from the origin. -/
theorem solvesNLSAt_thm21_radial {a c x y : ℝ} (hac : a * c < 0) (hxy : x ^ 2 + y ^ 2 ≠ 0)
    (t : ℝ) :
    SolvesNLSAt a c
      (fun _ x y ↦ (Real.sqrt (-c / (a * (x ^ 2 + y ^ 2))) : ℂ)) t x y := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne
  have hC : 0 ≤ -c / a := by
    have h2 := neg_two_mul_div_nonneg hac
    rw [show -(2 * c / a) = 2 * (-c / a) by ring] at h2
    linarith
  have hr : (x - 0) ^ 2 + (y - 0) ^ 2 ≠ 0 := by simpa using hxy
  let ζ : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt ((-c / a) / ((p.1 - 0) ^ 2 + (p.2 - 0) ^ 2))
  refine solvesNLSAt_congr_forall (fun _ _ _ ↦ by simp [polarWave_def, div_div])
    (solvesNLSAt_stationary_2d (b := 0) (d := 0) (contDiffAt_sqrt_div_shifted hC hr) ?_)
  rw [laplacian2D_sqrt_div_shifted hC hr]
  set Z : ℝ := Real.sqrt ((-c / a) / ((x - 0) ^ 2 + (y - 0) ^ 2))
  have hsq : Z ^ 2 = (-c / a) / ((x - 0) ^ 2 + (y - 0) ^ 2) :=
    Real.sq_sqrt (div_nonneg hC (by positivity))
  rw [show Z ^ 3 = Z ^ 2 * Z by ring, hsq, sub_zero, sub_zero]
  field_simp [ha, hxy]; ring

/-- Stationary-envelope tangent wave `e^{2 c t i} \sqrt{-2 c / a} \tan x` solving the
two-dimensional cubic nonlinear Schrödinger equation when `a * c < 0` and `\cos x \ne 0`. -/
theorem solvesNLSAt_thm21_tan {a c x : ℝ} (hac : a * c < 0) (hx : Real.cos x ≠ 0) (t y : ℝ) :
    SolvesNLSAt a c
      (fun t x _ ↦ Complex.exp ((2 * c * t : ℂ) * I) *
        (Real.sqrt (-(2 * c / a)) : ℂ) * (Real.tan x : ℂ)) t x y := by
  simpa using solvesNLSAt_case1_focusing (β := 2) (t := t) (y := y) hac (contDiffAt_tan hx)
    (by rw [deriv_deriv_tan hx]; ring)

/-- Stationary-envelope secant wave `e^{-c t i} \sqrt{-2 c / a} (\cos x)⁻¹` solving the
two-dimensional cubic nonlinear Schrödinger equation when `a * c < 0` and `\cos x \ne 0`. -/
theorem solvesNLSAt_thm21_sec {a c x : ℝ} (hac : a * c < 0) (hx : Real.cos x ≠ 0) (t y : ℝ) :
    SolvesNLSAt a c
      (fun t x _ ↦ Complex.exp (-(c * t : ℂ) * I) *
        (Real.sqrt (-(2 * c / a)) : ℂ) * ((Real.cos x)⁻¹ : ℂ)) t x y := by
  simpa using solvesNLSAt_case1_focusing (β := -1) (t := t) (y := y) hac (contDiffAt_inv_cos hx)
    (by rw [deriv_deriv_inv_cos hx]; ring)

/-- Stationary-envelope hyperbolic cotangent wave `e^{-2 c t i} \sqrt{-2 c / a} \coth x` solving the
two-dimensional cubic nonlinear Schrödinger equation when `a * c < 0` and `x \ne 0`. -/
theorem solvesNLSAt_thm21_coth {a c x : ℝ} (hac : a * c < 0) (hx : x ≠ 0) (t y : ℝ) :
    SolvesNLSAt a c
      (fun t x _ ↦ Complex.exp (-(2 * c * t : ℂ) * I) *
        (Real.sqrt (-(2 * c / a)) : ℂ) * (Real.coth x : ℂ)) t x y := by
  simpa [neg_mul] using solvesNLSAt_case1_focusing (β := -2) (t := t) (y := y) hac
    (contDiffAt_coth hx) (by rw [deriv_deriv_coth hx]; ring)

/-- Stationary-envelope hyperbolic cosecant wave `e^{c t i} \sqrt{-2 c / a} (\sinh x)⁻¹` solving the
two-dimensional cubic nonlinear Schrödinger equation when `a * c < 0` and `x \ne 0`. -/
theorem solvesNLSAt_thm21_csch {a c x : ℝ} (hac : a * c < 0) (hx : x ≠ 0) (t y : ℝ) :
    SolvesNLSAt a c
      (fun t x _ ↦ Complex.exp ((c * t : ℂ) * I) *
        (Real.sqrt (-(2 * c / a)) : ℂ) * ((Real.sinh x)⁻¹ : ℂ)) t x y := by
  simpa using solvesNLSAt_case1_focusing (β := 1) (t := t) (y := y) hac (contDiffAt_inv_sinh hx)
    (by rw [deriv_deriv_inv_sinh hx]; ring)

/-- Stationary-envelope Jacobi `\mathrm{sn}` wave
`m e^{-(1 + m^2) c t i} \sqrt{-2 c / a} \mathrm{sn}(x, m)` solving the two-dimensional cubic
nonlinear Schrödinger equation for `a * c < 0` and arbitrary real modulus `m`. -/
theorem solvesNLSAt_thm21_sn {a c : ℝ} (hac : a * c < 0) (m t x y : ℝ) :
    SolvesNLSAt a c
      (fun t x _ ↦ (m : ℂ) * Complex.exp (-((1 + m ^ 2) * c * t : ℂ) * I) *
        (Real.sqrt (-(2 * c / a)) : ℂ) * (TauCeti.Real.jacobiSnExt m x : ℂ)) t x y := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne
  refine solvesNLSAt_congr_forall (fun τ u _ ↦ ?_)
    (solvesNLSAt_stationary_profile (a := a) (c := c) (b := -(1 + m ^ 2) * c) (d := 0)
      (ι := m * Real.sqrt (-(2 * c / a))) (α := 2 * m ^ 2) (β := -(1 + m ^ 2))
      (contDiff_jacobiSnExt m).contDiffAt (by rw [deriv_deriv_jacobiSnExt m x]; ring) (by ring)
      (by rw [mul_pow, Real.sq_sqrt (neg_two_mul_div_nonneg hac)]; field_simp [ha]; ring))
  simp only [polarWave_def, add_zero]
  rw [show (((-(1 + m ^ 2) * c * τ : ℝ) : ℂ) * I) = -((1 + m ^ 2) * c * τ : ℂ) * I by
    push_cast; ring]
  push_cast; ring

/-- Stationary-envelope Jacobi `\mathrm{cn}` wave
`m e^{(2 m^2 - 1) c t i} \sqrt{2 c / a} \mathrm{cn}(x, m)` solving the two-dimensional cubic
nonlinear Schrödinger equation for `0 < a * c` and arbitrary real modulus `m`. -/
theorem solvesNLSAt_thm21_cn {a c : ℝ} (hac : 0 < a * c) (m t x y : ℝ) :
    SolvesNLSAt a c
      (fun t x _ ↦ (m : ℂ) * Complex.exp (((2 * m ^ 2 - 1) * c * t : ℂ) * I) *
        (Real.sqrt (2 * c / a) : ℂ) * (TauCeti.Real.jacobiCnExt m x : ℂ)) t x y := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne'
  refine solvesNLSAt_congr_forall (fun τ u _ ↦ ?_)
    (solvesNLSAt_stationary_profile (a := a) (c := c) (b := (2 * m ^ 2 - 1) * c) (d := 0)
      (ι := m * Real.sqrt (2 * c / a)) (α := -2 * m ^ 2) (β := 2 * m ^ 2 - 1)
      (contDiff_jacobiCnExt m).contDiffAt (deriv_deriv_jacobiCnExt m x) (by ring)
      (by rw [mul_pow, Real.sq_sqrt (two_mul_div_nonneg hac)]; field_simp [ha]; ring))
  simp only [polarWave_def, add_zero]
  rw [show ((((2 * m ^ 2 - 1) * c * τ : ℝ) : ℂ) * I) = ((2 * m ^ 2 - 1) * c * τ : ℂ) * I by
    push_cast; ring]
  push_cast; ring

/-- Stationary-envelope Jacobi `\mathrm{dn}` wave
`e^{(2 - m^2) c t i} \sqrt{2 c / a} \mathrm{dn}(x, m)` solving the two-dimensional cubic nonlinear
Schrödinger equation for `0 < a * c` and arbitrary real modulus `m`. -/
theorem solvesNLSAt_thm21_dn {a c : ℝ} (hac : 0 < a * c) (m t x y : ℝ) :
    SolvesNLSAt a c
      (fun t x _ ↦ Complex.exp (((2 - m ^ 2) * c * t : ℂ) * I) *
        (Real.sqrt (2 * c / a) : ℂ) * (TauCeti.Real.jacobiDnExt m x : ℂ)) t x y := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne'
  refine solvesNLSAt_congr_forall (fun τ u _ ↦ ?_)
    (solvesNLSAt_stationary_profile (a := a) (c := c) (b := (2 - m ^ 2) * c) (d := 0)
      (ι := Real.sqrt (2 * c / a)) (α := -2) (β := 2 - m ^ 2)
      (contDiff_jacobiDnExt m).contDiffAt (deriv_deriv_jacobiDnExt m x) (by ring)
      (by rw [Real.sq_sqrt (two_mul_div_nonneg hac)]; field_simp [ha]; ring))
  simp only [polarWave_def, add_zero]
  rw [show ((((2 - m ^ 2) * c * τ : ℝ) : ℂ) * I) = ((2 - m ^ 2) * c * τ : ℂ) * I by
    push_cast; ring]
  push_cast; ring

/-- Rotated and phase-shifted stationary rational wave
`e^{d_2 i} / (x \cos d_1 + y \sin d_1) \sqrt{-2 c / a}` solving the two-dimensional cubic nonlinear
Schrödinger equation when `a * c < 0` away from the line `x \cos d_1 + y \sin d_1 = 0`. -/
theorem solvesNLSAt_rem22_rotated {a c d₁ x y : ℝ} (hac : a * c < 0)
    (hxy : x * Real.cos d₁ + y * Real.sin d₁ ≠ 0) (d₂ t : ℝ) :
    SolvesNLSAt a c
      (fun _ x y ↦ Complex.exp ((d₂ : ℂ) * I) /
        ((x * Real.cos d₁ + y * Real.sin d₁ : ℝ) : ℂ) *
        (Real.sqrt (-(2 * c / a)) : ℂ)) t x y :=
  solvesNLSAt_congr_forall (fun _ _ _ ↦ by simp [symmetryT1_def, div_eq_mul_inv]; ring)
    (solvesNLSAt_symmetryT1 (d := 1) (d₁ := d₁) (d₂ := 0) (d₃ := d₂)
      (solvesNLSAt_thm21_inv_x hac (by simpa using hxy) _ _))

/-- Galilean-boosted and translated rational wave with repaired `-(d_3^2 + d_4^2) t` phase term
solving the two-dimensional cubic nonlinear Schrödinger equation when `a * c < 0`. -/
theorem solvesNLSAt_rem22_boosted {a c d₁ d₂ d₃ d₄ d₅ t x y : ℝ} (hac : a * c < 0)
    (hden : (x - d₃ * t) * Real.cos d₁ + (y - d₄ * t) * Real.sin d₁ + d₅ ≠ 0) :
    SolvesNLSAt a c
      (fun t x y ↦
        Complex.exp ((((2 * (d₃ * x + d₄ * y) - (d₃ ^ 2 + d₄ ^ 2) * t + d₂) / (4 * c) : ℝ) :
            ℂ) * I) /
          (((x - d₃ * t) * Real.cos d₁ + (y - d₄ * t) * Real.sin d₁ + d₅ : ℝ) : ℂ) *
          (Real.sqrt (-(2 * c / a)) : ℂ)) t x y := by
  have hc : c ≠ 0 := right_ne_zero_of_mul hac.ne
  have hshift : ∀ τ u v : ℝ,
      (u - d₃ * τ + d₅ * Real.cos d₁) * Real.cos d₁ +
        (v - d₄ * τ + d₅ * Real.sin d₁) * Real.sin d₁ =
        (u - d₃ * τ) * Real.cos d₁ + (v - d₄ * τ) * Real.sin d₁ + d₅ := fun τ u v ↦ by
    linear_combination d₅ * Real.cos_sq_add_sin_sq d₁
  refine solvesNLSAt_congr_forall (fun τ u v ↦ ?_)
    (solvesNLSAt_symmetryT2 (d₁ := d₃) (d₂ := d₅ * Real.cos d₁) (d₃ := d₄)
      (d₄ := d₅ * Real.sin d₁) hc
      (solvesNLSAt_rem22_rotated hac (by rwa [hshift]) (d₂ / (4 * c)) t))
  rw [symmetryT2_def, hshift,
    show Complex.exp ((((2 * (d₃ * u + d₄ * v) - (d₃ ^ 2 + d₄ ^ 2) * τ + d₂) / (4 * c) : ℝ) :
        ℂ) * I) =
      Complex.exp ((((2 * (d₃ * u + d₄ * v) - (d₃ ^ 2 + d₄ ^ 2) * τ) / (4 * c) : ℝ) : ℂ) * I) *
        Complex.exp (((d₂ / (4 * c) : ℝ) : ℂ) * I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

/-- Concrete intended-domain counterexample refuting the literal `+(d_3^2 + d_4^2) t` phase term in
the Galilean-boosted rational wave formula. -/
theorem not_solvesNLSAt_rem22_printed :
    let a : ℝ := -2; let c : ℝ := 1; let d₁ : ℝ := 0; let d₂ : ℝ := 0
    let d₃ : ℝ := 1; let d₄ : ℝ := 0; let d₅ : ℝ := 0
    a * c < 0 ∧ (1 - d₃ * 0) * Real.cos d₁ + (0 - d₄ * 0) * Real.sin d₁ + d₅ ≠ 0 ∧
      ¬ SolvesNLSAt a c (fun t x y ↦
        Complex.exp ((((2 * (d₃ * x + d₄ * y) + (d₃ ^ 2 + d₄ ^ 2) * t + d₂) / (4 * c) : ℝ) :
            ℂ) * I) /
          (((x - d₃ * t) * Real.cos d₁ + (y - d₄ * t) * Real.sin d₁ + d₅ : ℝ) : ℂ) *
          (Real.sqrt (-(2 * c / a)) : ℂ)) 0 1 0 := by
  dsimp only
  have hac : (-2 : ℝ) * 1 < 0 := by norm_num
  have hden : (1 - 1 * (0 : ℝ)) * Real.cos 0 + (0 - 0 * 0) * Real.sin 0 + 0 ≠ 0 := by norm_num
  refine ⟨hac, hden, mt (solvesNLSAt_congr_forall fun τ u v ↦ ?_)
    (not_solvesNLSAt_exp_time_mul (ω := 1 / 2)
      (solvesNLSAt_rem22_boosted (d₂ := 0) hac hden) (by norm_num)
      (by simp [Real.cos_zero, Real.sin_zero]))⟩
  rw [show Complex.exp ((((2 * (1 * u + 0 * v) + (1 ^ 2 + 0 ^ 2) * τ + 0) / (4 * 1) : ℝ) :
        ℂ) * I) =
      Complex.exp ((((1 / 2 : ℝ) * τ : ℝ) : ℂ) * I) *
        Complex.exp ((((2 * (1 * u + 0 * v) - (1 ^ 2 + 0 ^ 2) * τ + 0) / (4 * 1) : ℝ) :
          ℂ) * I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

end StationarySolutions

section CylindricalAndAnisotropic

private lemma hasDerivAt_inv_sqrt_sub {t d : ℝ} (ht : 0 < t - d) :
    HasDerivAt (fun τ : ℝ ↦ (Real.sqrt (τ - d))⁻¹)
      (-1 / (2 * (t - d) * Real.sqrt (t - d))) t := by
  have hrt : Real.sqrt (t - d) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine ((((hasDerivAt_id t).sub_const d).sqrt ht.ne').inv hrt).congr_deriv ?_
  dsimp only [id_eq]
  have hsq : Real.sqrt (t - d) ^ 2 = t - d := Real.sq_sqrt ht.le
  field_simp [hrt, ht.ne']; rw [hsq]

private lemma hasDerivAt_inv_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ (Real.sqrt τ)⁻¹) (-1 / (2 * t * Real.sqrt t)) t := by
  simpa only [sub_zero] using hasDerivAt_inv_sqrt_sub (t := t) (d := 0) (by simpa using ht)

/-- Cylindrical quadratic-phase wave `b t^{a b^2 i - 1/2} \exp(x^2 i / (4 c t))` solving the
two-dimensional cubic nonlinear Schrödinger equation for `c \ne 0` and `0 < t`. -/
theorem solvesNLSAt_thm23_cylindrical {c t : ℝ} (hc : c ≠ 0) (ht : 0 < t) (a b x y : ℝ) :
    SolvesNLSAt a c (fun t x _ ↦ (b : ℂ) * (t : ℂ) ^ ((a : ℂ) * (b : ℂ) ^ 2 * I - 1 / 2) *
      Complex.exp ((x : ℂ) ^ 2 * I / (4 * (c : ℂ) * (t : ℂ)))) t x y := by
  let ξ : ℝ → ℝ → ℝ → ℝ := fun τ _ _ ↦ b * (Real.sqrt τ)⁻¹
  let φ : ℝ → ℝ → ℝ → ℝ := fun τ u _ ↦ u ^ 2 / (4 * c * τ) + a * b ^ 2 * Real.log τ
  refine (solvesNLSAt_congr_nhds (ψ₂ := polarWave ξ φ) ?_).mpr ?_
  · filter_upwards [(continuousAt_fst (p := (t, x, y))).eventually (isOpen_Ioi.mem_nhds ht)]
      with ⟨τ, u, _⟩ hτ
    dsimp only [Set.mem_preimage, Set.mem_Ioi] at hτ
    simp only [uncurry3_apply, polarWave_def, ξ, φ]
    rw [show (a : ℂ) * (b : ℂ) ^ 2 = ((a * b ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ofReal_cpow_mul_I_sub_half hτ (a * b ^ 2),
      show (((u ^ 2 / (4 * c * τ) + a * b ^ 2 * Real.log τ : ℝ) : ℂ) * I) =
        ((a * b ^ 2 * Real.log τ : ℝ) : ℂ) * I +
          (u : ℂ) ^ 2 * I / (4 * (c : ℂ) * (τ : ℂ)) by push_cast; ring, Complex.exp_add]
    push_cast; ring
  · have h4ct : 4 * c * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc) ht.ne'
    have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hξ_cd : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y) :=
      (contDiffAt_const (c := b)).mul ((contDiffAt_fst.sqrt ht.ne').inv hrt)
    have hφ_cd : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y) :=
      ((contDiffAt_snd.fst.pow 2).div ((contDiffAt_const (c := 4 * c)).mul contDiffAt_fst) h4ct).add
        ((contDiffAt_const (c := a * b ^ 2)).mul (contDiffAt_fst.log ht.ne'))
    rw [solvesNLSAt_polarWave_iff hξ_cd hφ_cd]
    have hξ_t : partialT ξ t x y = -b / (2 * t * Real.sqrt t) := by
      rw [partialT_def]; exact (((hasDerivAt_inv_sqrt ht).const_mul b).congr_deriv (by ring)).deriv
    have hφ_x : ∀ u, partialX φ t u y = u / (2 * c * t) := fun u ↦ by
      rw [partialX_def]
      refine (((((hasDerivAt_pow 2 u).div_const (4 * c * t)).add_const _)).congr_deriv ?_).deriv
      field_simp [hc, ht.ne']; ring
    have hφ_lap : transverseLaplacian φ t x y = 1 / (2 * c * t) := by
      rw [transverseLaplacian_def, partialXX_def, partialYY_def, funext hφ_x,
        show (fun v ↦ partialY φ t x v) = fun _ ↦ 0 by ext v; simp [partialY_def, φ],
        deriv_const, add_zero]
      simp_rw [div_eq_mul_inv, deriv_mul_const_field, deriv_id'']
    have hφ_t : partialT φ t x y = -x ^ 2 / (4 * c * t ^ 2) + a * b ^ 2 / t := by
      rw [partialT_def, show (fun τ ↦ φ τ x y) =
        fun τ ↦ (x ^ 2 / (4 * c)) * τ⁻¹ + (a * b ^ 2) * Real.log τ by ext τ; dsimp [φ]; ring]
      refine ((((hasDerivAt_inv ht.ne').const_mul _).add
        ((Real.hasDerivAt_log ht.ne').const_mul _)).congr_deriv ?_).deriv
      field_simp [hc, ht.ne']
    refine ⟨?_, ?_⟩
    · rw [polarTransport_def, hξ_t, hφ_lap, show partialX ξ t x y = 0 by simp [partialX_def, ξ],
        show partialY ξ t x y = 0 by simp [partialY_def, ξ]]
      dsimp only [ξ]; field_simp [hc, ht.ne', hrt]; ring
    · rw [polarDispersionSingle_def, hφ_t, hφ_x x,
        show partialY φ t x y = 0 by simp [partialY_def, φ],
        show transverseLaplacian ξ t x y = 0 by
          simp [transverseLaplacian_def, partialXX_def, partialYY_def, partialX_def, partialY_def,
            ξ]]
      dsimp only [ξ]
      have h3t : (Real.sqrt t)⁻¹ ^ 3 = t⁻¹ * (Real.sqrt t)⁻¹ := by
        rw [inv_pow, pow_succ, Real.sq_sqrt ht.le, mul_inv]
      rw [mul_pow, h3t]; field_simp [hc, ht.ne', hrt]; ring

/-- Two-center anisotropic quadratic-phase wave
`b t^{-a b^2 i / d - 1/2} (t - d)^{a b^2 i / d - 1/2} \exp(x^2 i / (4 c t) + y^2 i / (4 c (t - d)))`
solving the two-dimensional cubic nonlinear Schrödinger equation for `c \ne 0`, `d \ne 0`, `0 < t`,
and `0 < t - d`. -/
theorem solvesNLSAt_thm23_anisotropic {c d t : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (ht : 0 < t) (htd : 0 < t - d) (a b x y : ℝ) :
    SolvesNLSAt a c (fun t x y ↦
      (b : ℂ) * (t : ℂ) ^ (-(a : ℂ) * (b : ℂ) ^ 2 * I / (d : ℂ) - 1 / 2) *
        ((t : ℂ) - (d : ℂ)) ^ ((a : ℂ) * (b : ℂ) ^ 2 * I / (d : ℂ) - 1 / 2) *
        Complex.exp ((x : ℂ) ^ 2 * I / (4 * (c : ℂ) * (t : ℂ)) +
          (y : ℂ) ^ 2 * I / (4 * (c : ℂ) * ((t : ℂ) - (d : ℂ))))) t x y := by
  let ξ : ℝ → ℝ → ℝ → ℝ := fun τ _ _ ↦ b * (Real.sqrt τ)⁻¹ * (Real.sqrt (τ - d))⁻¹
  let φ : ℝ → ℝ → ℝ → ℝ := fun τ u v ↦
    u ^ 2 / (4 * c * τ) + v ^ 2 / (4 * c * (τ - d)) +
      (a * b ^ 2 / d) * (Real.log (τ - d) - Real.log τ)
  have hopen : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, x, y), 0 < p.1 ∧ 0 < p.1 - d :=
    ((continuousAt_fst (p := (t, x, y))).eventually (isOpen_Ioi.mem_nhds ht)).and
      (((continuousAt_fst (p := (t, x, y))).sub continuousAt_const).eventually
        (isOpen_Ioi.mem_nhds htd))
  refine (solvesNLSAt_congr_nhds (ψ₂ := polarWave ξ φ) ?_).mpr ?_
  · filter_upwards [hopen] with ⟨τ, u, v⟩ ⟨hτ, hτd⟩
    dsimp only at hτ hτd; simp only [uncurry3_apply, polarWave_def, ξ, φ]
    rw [show -(a : ℂ) * (b : ℂ) ^ 2 * I / (d : ℂ) = ((-a * b ^ 2 / d : ℝ) : ℂ) * I by
          push_cast; ring,
      show (a : ℂ) * (b : ℂ) ^ 2 * I / (d : ℂ) = ((a * b ^ 2 / d : ℝ) : ℂ) * I by
          push_cast; ring,
      show ((τ : ℂ) - (d : ℂ)) = ((τ - d : ℝ) : ℂ) by push_cast; ring,
      ofReal_cpow_mul_I_sub_half hτ (-a * b ^ 2 / d),
      ofReal_cpow_mul_I_sub_half hτd (a * b ^ 2 / d)]
    have hexp :
        Complex.exp (((-a * b ^ 2 / d * Real.log τ : ℝ) : ℂ) * I) *
          Complex.exp (((a * b ^ 2 / d * Real.log (τ - d) : ℝ) : ℂ) * I) *
          Complex.exp ((u : ℂ) ^ 2 * I / (4 * (c : ℂ) * (τ : ℂ)) +
            (v : ℂ) ^ 2 * I / (4 * (c : ℂ) * ((τ - d : ℝ) : ℂ))) =
        Complex.exp (((u ^ 2 / (4 * c * τ) + v ^ 2 / (4 * c * (τ - d)) +
          (a * b ^ 2 / d) * (Real.log (τ - d) - Real.log τ) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; push_cast; ring
  · have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hrtd : Real.sqrt (t - d) ≠ 0 := (Real.sqrt_pos.mpr htd).ne'
    have h4ct : 4 * c * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc) ht.ne'
    have h4ctd : 4 * c * (t - d) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc) htd.ne'
    have hsub : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.1 - d) (t, x, y) :=
      contDiffAt_fst.sub (contDiffAt_const (c := d))
    have hξ_cd : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y) :=
      ((contDiffAt_const (c := b)).mul ((contDiffAt_fst.sqrt ht.ne').inv hrt)).mul
        ((hsub.sqrt htd.ne').inv hrtd)
    have hφ_cd : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y) :=
      (((contDiffAt_snd.fst.pow 2).div ((contDiffAt_const (c := 4 * c)).mul contDiffAt_fst)
        h4ct).add
        ((contDiffAt_snd.snd.pow 2).div ((contDiffAt_const (c := 4 * c)).mul hsub) h4ctd)).add
        ((contDiffAt_const (c := a * b ^ 2 / d)).mul
          ((hsub.log htd.ne').sub (contDiffAt_fst.log ht.ne')))
    rw [solvesNLSAt_polarWave_iff hξ_cd hφ_cd]
    have hξ_t : partialT ξ t x y = -ξ t x y * (1 / (2 * t) + 1 / (2 * (t - d))) := by
      rw [partialT_def]
      refine ((((hasDerivAt_inv_sqrt ht).const_mul b).mul
        (hasDerivAt_inv_sqrt_sub htd)).congr_deriv ?_).deriv
      dsimp only [ξ]; field_simp [ht.ne', htd.ne', hrt, hrtd]; ring
    have hφ_x : ∀ u, partialX φ t u y = u / (2 * c * t) := fun u ↦ by
      rw [partialX_def]
      refine ((((((hasDerivAt_pow 2 u).div_const (4 * c * t)).add_const _).add_const
        _)).congr_deriv ?_).deriv
      field_simp [hc, ht.ne']; ring
    have hφ_y : ∀ v, partialY φ t x v = v / (2 * c * (t - d)) := fun v ↦ by
      rw [partialY_def]
      refine ((((((hasDerivAt_pow 2 v).div_const (4 * c * (t - d))).const_add _).add_const
        _)).congr_deriv ?_).deriv
      field_simp [hc, htd.ne']; ring
    have hφ_lap : transverseLaplacian φ t x y = 1 / (2 * c * t) + 1 / (2 * c * (t - d)) := by
      rw [transverseLaplacian_def, partialXX_def, partialYY_def, funext hφ_x, funext hφ_y]
      simp_rw [div_eq_mul_inv, deriv_mul_const_field, deriv_id'']
    have hφ_t : partialT φ t x y =
        -x ^ 2 / (4 * c * t ^ 2) - y ^ 2 / (4 * c * (t - d) ^ 2) + a * b ^ 2 / (t * (t - d)) := by
      rw [partialT_def, show (fun τ ↦ φ τ x y) =
        fun τ ↦ (x ^ 2 / (4 * c)) * τ⁻¹ + (y ^ 2 / (4 * c)) * (τ - d)⁻¹ +
          (a * b ^ 2 / d) * (Real.log (τ - d) - Real.log τ) by
        ext τ; dsimp [φ]; simp only [div_eq_mul_inv, mul_inv, mul_assoc]]
      have hinv_d : HasDerivAt (fun τ : ℝ ↦ (τ - d)⁻¹) (-1 / (t - d) ^ 2) t :=
        ((hasDerivAt_id t).sub_const d).inv htd.ne'
      have hlog_d : HasDerivAt (fun τ : ℝ ↦ Real.log (τ - d)) (t - d)⁻¹ t := by
        simpa using ((hasDerivAt_id t).sub_const d).log htd.ne'
      refine (((((hasDerivAt_inv ht.ne').const_mul _).add (hinv_d.const_mul _)).add
        ((hlog_d.sub (Real.hasDerivAt_log ht.ne')).const_mul _)).congr_deriv ?_).deriv
      field_simp [hc, hd, ht.ne', htd.ne']; ring
    refine ⟨?_, ?_⟩
    · rw [polarTransport_def, hξ_t, hφ_lap, show partialX ξ t x y = 0 by simp [partialX_def, ξ],
        show partialY ξ t x y = 0 by simp [partialY_def, ξ]]
      field_simp [hc, ht.ne', htd.ne']; ring
    · rw [polarDispersionSingle_def, hφ_t, hφ_x x, hφ_y y,
        show transverseLaplacian ξ t x y = 0 by
          simp [transverseLaplacian_def, partialXX_def, partialYY_def, partialX_def, partialY_def,
            ξ]]
      dsimp only [ξ]
      have h3t : (Real.sqrt t)⁻¹ ^ 3 = t⁻¹ * (Real.sqrt t)⁻¹ := by
        rw [inv_pow, pow_succ, Real.sq_sqrt ht.le, mul_inv]
      have h3d : (Real.sqrt (t - d))⁻¹ ^ 3 = (t - d)⁻¹ * (Real.sqrt (t - d))⁻¹ := by
        rw [inv_pow, pow_succ, Real.sq_sqrt htd.le, mul_inv]
      rw [mul_pow, mul_pow, h3t, h3d]; field_simp [hc, ht.ne', htd.ne', hrt, hrtd]; ring

/-- Parabolically dilated, rotated, and phase-shifted cylindrical wave solving the two-dimensional
cubic nonlinear Schrödinger equation when `c \ne 0` and `0 < d_1^2 t + d_4`. -/
theorem solvesNLSAt_rem24_rotated {c d₁ d₄ t : ℝ} (hc : c ≠ 0) (ht : 0 < d₁ ^ 2 * t + d₄)
    (a d d₂ d₃ x y : ℝ) :
    SolvesNLSAt a c
      (fun t x y ↦
        (d : ℂ) * (d₁ : ℂ) * ((d₁ ^ 2 * t + d₄ : ℝ) : ℂ) ^ ((a : ℂ) * (d : ℂ) ^ 2 * I - 1 / 2) *
          Complex.exp
            ((((d₁ ^ 2 * (x * Real.cos d₂ + y * Real.sin d₂) ^ 2 /
                (4 * c * (d₁ ^ 2 * t + d₄)) + d₃) : ℝ) : ℂ) * I)) t x y := by
  refine solvesNLSAt_congr_forall (fun τ u v ↦ ?_)
    (solvesNLSAt_symmetryT1 (a := a) (d := d₁) (d₁ := d₂) (d₂ := d₄) (d₃ := d₃)
      (solvesNLSAt_thm23_cylindrical hc ht a d _ _))
  rw [symmetryT1_def,
    show ((((d₁ ^ 2 * (u * Real.cos d₂ + v * Real.sin d₂) ^ 2 /
        (4 * c * (d₁ ^ 2 * τ + d₄)) + d₃) : ℝ) : ℂ) * I) =
      (d₃ : ℂ) * I + ((d₁ * (u * Real.cos d₂ + v * Real.sin d₂) : ℝ) : ℂ) ^ 2 * I /
        (4 * (c : ℂ) * ((d₁ ^ 2 * τ + d₄ : ℝ) : ℂ)) by push_cast; ring,
    Complex.exp_add]
  ring

/-- Galilean-boosted dilated cylindrical wave with repaired `-(d_5^2 + d_6^2) t` phase term solving
the two-dimensional cubic nonlinear Schrödinger equation when `c \ne 0` and `0 < d_1^2 t + d_4`. -/
theorem solvesNLSAt_rem24_boosted {c d₁ d₄ t : ℝ} (hc : c ≠ 0) (ht : 0 < d₁ ^ 2 * t + d₄)
    (a d d₂ d₃ d₅ d₆ d₇ x y : ℝ) :
    SolvesNLSAt a c
      (fun t x y ↦
        (d : ℂ) * (d₁ : ℂ) * ((d₁ ^ 2 * t + d₄ : ℝ) : ℂ) ^ ((a : ℂ) * (d : ℂ) ^ 2 * I - 1 / 2) *
          Complex.exp
            (((d₁ ^ 2 * ((x - d₅ * t) * Real.cos d₂ + (y - d₆ * t) * Real.sin d₂ + d₇) ^ 2 /
                (4 * c * (d₁ ^ 2 * t + d₄)) : ℝ) : ℂ) * I) *
          Complex.exp
            ((((2 * (d₅ * x + d₆ * y) - (d₅ ^ 2 + d₆ ^ 2) * t) / (4 * c) + d₃ : ℝ) : ℂ) * I))
      t x y := by
  have hshift : ∀ τ u v : ℝ,
      (u - d₅ * τ + d₇ * Real.cos d₂) * Real.cos d₂ +
        (v - d₆ * τ + d₇ * Real.sin d₂) * Real.sin d₂ =
        (u - d₅ * τ) * Real.cos d₂ + (v - d₆ * τ) * Real.sin d₂ + d₇ := fun τ u v ↦ by
    linear_combination d₇ * Real.cos_sq_add_sin_sq d₂
  refine solvesNLSAt_congr_forall (fun τ u v ↦ ?_)
    (solvesNLSAt_symmetryT2 (a := a) (d₁ := d₅) (d₂ := d₇ * Real.cos d₂) (d₃ := d₆)
      (d₄ := d₇ * Real.sin d₂) hc (solvesNLSAt_rem24_rotated hc ht a d d₂ d₃ _ _))
  rw [symmetryT2_def, hshift,
    show ((((d₁ ^ 2 * ((u - d₅ * τ) * Real.cos d₂ + (v - d₆ * τ) * Real.sin d₂ + d₇) ^ 2 /
        (4 * c * (d₁ ^ 2 * τ + d₄)) + d₃) : ℝ) : ℂ) * I) =
      (((d₁ ^ 2 * ((u - d₅ * τ) * Real.cos d₂ + (v - d₆ * τ) * Real.sin d₂ + d₇) ^ 2 /
        (4 * c * (d₁ ^ 2 * τ + d₄)) : ℝ) : ℂ) * I) + ((d₃ : ℂ) * I) by push_cast; ring,
    show ((((2 * (d₅ * u + d₆ * v) - (d₅ ^ 2 + d₆ ^ 2) * τ) / (4 * c) + d₃ : ℝ) : ℂ) * I) =
      ((((2 * (d₅ * u + d₆ * v) - (d₅ ^ 2 + d₆ ^ 2) * τ) / (4 * c) : ℝ) : ℂ) * I) +
        ((d₃ : ℂ) * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_add]
  ring

/-- Concrete intended-domain counterexample refuting the literal `+(d_5^2 + d_6^2) t` phase term in
the Galilean-boosted cylindrical wave formula. -/
theorem not_solvesNLSAt_rem24_printed :
    let a : ℝ := 1; let c : ℝ := 1; let d : ℝ := 1; let d₁ : ℝ := 1; let d₂ : ℝ := 0
    let d₃ : ℝ := 0; let d₄ : ℝ := 1; let d₅ : ℝ := 1; let d₆ : ℝ := 0; let d₇ : ℝ := 0
    a ≠ 0 ∧ c ≠ 0 ∧ 0 < d₁ ^ 2 * 0 + d₄ ∧
      ¬ SolvesNLSAt a c (fun t x y ↦
        (d : ℂ) * (d₁ : ℂ) *
          ((d₁ ^ 2 * t + d₄ : ℝ) : ℂ) ^ ((a : ℂ) * (d : ℂ) ^ 2 * I - 1 / 2) *
          Complex.exp
            (((d₁ ^ 2 * ((x - d₅ * t) * Real.cos d₂ + (y - d₆ * t) * Real.sin d₂ + d₇) ^ 2 /
                (4 * c * (d₁ ^ 2 * t + d₄)) : ℝ) : ℂ) * I) *
          Complex.exp
            ((((2 * (d₅ * x + d₆ * y) + (d₅ ^ 2 + d₆ ^ 2) * t) / (4 * c) + d₃ : ℝ) : ℂ) * I))
        0 0 0 := by
  dsimp only
  refine ⟨one_ne_zero, one_ne_zero, by norm_num, mt (solvesNLSAt_congr_forall fun τ u v ↦ ?_)
    (not_solvesNLSAt_exp_time_mul (ω := 1 / 2)
      (solvesNLSAt_rem24_boosted (c := 1) (d₁ := 1) (d₄ := 1) (t := 0)
        one_ne_zero (by norm_num) 1 1 0 0 1 0 0 0 0) (by norm_num) (by simp))⟩
  rw [show Complex.exp ((((2 * (1 * u + 0 * v) + (1 ^ 2 + 0 ^ 2) * τ) / (4 * 1) + 0 : ℝ) :
        ℂ) * I) =
      Complex.exp ((((1 / 2 : ℝ) * τ : ℝ) : ℂ) * I) *
        Complex.exp ((((2 * (1 * u + 0 * v) - (1 ^ 2 + 0 ^ 2) * τ) / (4 * 1) + 0 : ℝ) :
          ℂ) * I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

end CylindricalAndAnisotropic

end Papers.arxiv_0806_4929
