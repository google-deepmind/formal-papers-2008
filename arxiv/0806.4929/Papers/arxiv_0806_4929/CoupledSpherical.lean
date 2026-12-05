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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_0806_4929.Reductions

/-!
# Coupled Spherical-Phase Exact Solutions of the Two-Dimensional Cubic NLS System

This module formalizes all exact coupled spherical-phase solutions of the two-dimensional cubic
nonlinear Schrödinger system derived via the lens similarity reduction in Section 3, Case 6 of
Xiaoping Xu, `arXiv:0806.4929v1`, proved under standard Lean axioms.

## Main declarations

* `solvesCoupledNLSAt_thm36_sin_cos`, `solvesCoupledNLSAt_thm36_cosh_sinh`: resonant coupled
  spherical-phase trigonometric `(\sin, \cos)` and hyperbolic `(\cosh, \sinh)` wave families for
  `b₁ = \pm a₁ d^2` and `b₂ = \pm a₂ d^2`.
* `solvesCoupledNLSAt_thm37_rational`, `solvesCoupledNLSAt_thm37_radial`: nondegenerate coupled
  spherical-phase rational linear-wave and moving radial inverse-distance families for
  `a₁ b₂ - a₂ b₁ ≠ 0`.
* `solvesCoupledNLSAt_thm37_tan`, `solvesCoupledNLSAt_thm37_sec`,
  `solvesCoupledNLSAt_thm37_coth`, `solvesCoupledNLSAt_thm37_csch`: nondegenerate coupled
  spherical-phase trigonometric and hyperbolic wave families (`\tan`, `\sec`, `\coth`,
  `\mathrm{csch}`).
* `solvesCoupledNLSAt_thm37_sn`, `solvesCoupledNLSAt_thm37_cn`, `solvesCoupledNLSAt_thm37_dn`:
  nondegenerate coupled spherical-phase Jacobi elliptic wave families (`\mathrm{sn}`,
  `\mathrm{cn}`, `\mathrm{dn}`) across all real moduli `m`.
* `exists_coupledSpherical_nontrivial_solutions`: concrete non-vacuity witnesses with nonzero
  amplitudes in both components across resonant trigonometric, radial, and classical elliptic
  regimes.

## Source correspondence

* `main.tex` (`arXiv:0806.4929v1`), Section 3, Case 6
  (lines 776–965, eqs. `(3.74)`–`(3.117)`):
  - Eqs. `(3.74)`–`(3.83)`, `(3.91)`–`(3.93)`: spherical lens reductions in
    `Papers.arxiv_0806_4929.Reductions`.
  - Theorem 3.6, eqs. `(3.84)`–`(3.85)` (lines 817–826): `solvesCoupledNLSAt_thm36_sin_cos`.
  - Theorem 3.6, eqs. `(3.86)`–`(3.87)` (lines 827–833): `solvesCoupledNLSAt_thm36_cosh_sinh`.
  - Theorem 3.7, eqs. `(3.88)`, `(3.100)`–`(3.101)`: `solvesCoupledNLSAt_thm37_rational`.
  - Theorem 3.7, eqs. `(3.89)`–`(3.90)`, `(3.102)`–`(3.103)`: `solvesCoupledNLSAt_thm37_radial`.
  - Theorem 3.7, eqs. `(3.94)`–`(3.95)`, `(3.104)`–`(3.107)`: `solvesCoupledNLSAt_thm37_tan`,
    `solvesCoupledNLSAt_thm37_sec`.
  - Theorem 3.7, eqs. `(3.94)`, `(3.96)`, `(3.108)`–`(3.111)`: `solvesCoupledNLSAt_thm37_coth`,
    `solvesCoupledNLSAt_thm37_csch`.
  - Theorem 3.7, eqs. `(3.97)`–`(3.99)`, `(3.112)`–`(3.117)`: `solvesCoupledNLSAt_thm37_sn`,
    `solvesCoupledNLSAt_thm37_cn`, `solvesCoupledNLSAt_thm37_dn`.
-/

public section

namespace Papers.arxiv_0806_4929

open Complex Filter
open scoped Topology

section Helpers

private lemma sq_eq_one_of_sign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ε ^ 2 = 1 := by
  rcases hε with rfl | rfl <;> norm_num

private lemma coupled_polarWave_congr {a₁ b₁ c₁ a₂ b₂ c₂ t x y : ℝ}
    {ξ φ η μ φ' μ' : ℝ → ℝ → ℝ → ℝ}
    (hφ : ∀ τ u v, φ τ u v = φ' τ u v) (hμ : ∀ τ u v, μ τ u v = μ' τ u v)
    (h : SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ (polarWave ξ φ) (polarWave η μ) t x y) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ (ξ t x y : ℂ) * Complex.exp ((φ' t x y : ℂ) * I))
      (fun t x y ↦ (η t x y : ℂ) * Complex.exp ((μ' t x y : ℂ) * I)) t x y := by
  refine (solvesCoupledNLSAt_congr_nhds (Filter.Eventually.of_forall fun p ↦ ?_)
    (Filter.Eventually.of_forall fun p ↦ ?_)).mp h <;>
    rw [uncurry3_apply, uncurry3_apply, polarWave_def]
  · rw [hφ]
  · rw [hμ]

private lemma cramer_coupled_neg {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    a₁ * ((b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) +
        b₁ * ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) = -c₁ ∧
      a₂ * ((b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) +
        b₂ * ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) = -c₂ := by
  constructor <;> · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring

private lemma cramer_coupled_pos {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    a₁ * ((b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) +
        b₁ * ((a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) = c₁ ∧
      a₂ * ((b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) +
        b₂ * ((a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) = c₂ := by
  constructor <;> · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring

private lemma cramer_iota_sq_neg {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ γ ℓ₁ ℓ₂ : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) :
    let R₁ := 2 * (b₁ * c₂ - b₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (a₁ * b₂ - a₂ * b₁)
    let R₂ := 2 * (a₂ * c₁ - a₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (a₁ * b₂ - a₂ * b₁)
    a₁ * (γ * ε₁ * Real.sqrt R₁) ^ 2 + b₁ * (γ * ε₂ * Real.sqrt R₂) ^ 2 =
        -2 * c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * γ ^ 2 ∧
      a₂ * (γ * ε₁ * Real.sqrt R₁) ^ 2 + b₂ * (γ * ε₂ * Real.sqrt R₂) ^ 2 =
        -2 * c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * γ ^ 2 := by
  intro R₁ R₂
  have hR₁ : R₁ = 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * ((b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) := by
    dsimp [R₁]; ring
  have hR₂ : R₂ = 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * ((a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) := by
    dsimp [R₂]; ring
  obtain ⟨hc₁_eq, hc₂_eq⟩ := cramer_coupled_neg (c₁ := c₁) (c₂ := c₂) hdet
  rw [mul_pow, mul_pow, sq_eq_one_of_sign hε₁, mul_one, Real.sq_sqrt (by rw [hR₁]; positivity),
    mul_pow, mul_pow, sq_eq_one_of_sign hε₂, mul_one, Real.sq_sqrt (by rw [hR₂]; positivity),
    hR₁, hR₂]
  exact ⟨by linear_combination 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * γ ^ 2 * hc₁_eq,
    by linear_combination 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * γ ^ 2 * hc₂_eq⟩

private lemma cramer_iota_sq_pos {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ γ ℓ₁ ℓ₂ : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hr₁ : 0 ≤ (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) :
    let R₁ := 2 * (b₂ * c₁ - b₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (a₁ * b₂ - a₂ * b₁)
    let R₂ := 2 * (a₁ * c₂ - a₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / (a₁ * b₂ - a₂ * b₁)
    a₁ * (γ * ε₁ * Real.sqrt R₁) ^ 2 + b₁ * (γ * ε₂ * Real.sqrt R₂) ^ 2 =
        2 * c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * γ ^ 2 ∧
      a₂ * (γ * ε₁ * Real.sqrt R₁) ^ 2 + b₂ * (γ * ε₂ * Real.sqrt R₂) ^ 2 =
        2 * c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * γ ^ 2 := by
  intro R₁ R₂
  have hR₁ : R₁ = 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * ((b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) := by
    dsimp [R₁]; ring
  have hR₂ : R₂ = 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * ((a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) := by
    dsimp [R₂]; ring
  obtain ⟨hc₁_eq, hc₂_eq⟩ := cramer_coupled_pos (c₁ := c₁) (c₂ := c₂) hdet
  rw [mul_pow, mul_pow, sq_eq_one_of_sign hε₁, mul_one, Real.sq_sqrt (by rw [hR₁]; positivity),
    mul_pow, mul_pow, sq_eq_one_of_sign hε₂, mul_one, Real.sq_sqrt (by rw [hR₂]; positivity),
    hR₁, hR₂]
  exact ⟨by linear_combination 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * γ ^ 2 * hc₁_eq,
    by linear_combination 2 * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * γ ^ 2 * hc₂_eq⟩

private lemma deriv_deriv_sin (s : ℝ) : deriv (deriv Real.sin) s = -Real.sin s := by
  rw [show deriv Real.sin = Real.cos from funext fun u ↦ (Real.hasDerivAt_sin u).deriv]
  exact (Real.hasDerivAt_cos s).deriv

private lemma deriv_deriv_cos (s : ℝ) : deriv (deriv Real.cos) s = -Real.cos s := by
  rw [show deriv Real.cos = fun u ↦ -Real.sin u from funext fun u ↦ (Real.hasDerivAt_cos u).deriv]
  exact (Real.hasDerivAt_sin s).neg.deriv

private lemma deriv_deriv_cosh (s : ℝ) : deriv (deriv Real.cosh) s = Real.cosh s := by
  rw [show deriv Real.cosh = Real.sinh from funext fun u ↦ (Real.hasDerivAt_cosh u).deriv]
  exact (Real.hasDerivAt_sinh s).deriv

private lemma deriv_deriv_sinh (s : ℝ) : deriv (deriv Real.sinh) s = Real.sinh s := by
  rw [show deriv Real.sinh = Real.cosh from funext fun u ↦ (Real.hasDerivAt_sinh u).deriv]
  exact (Real.hasDerivAt_cosh s).deriv

private lemma planarLaplacian_smul {ζ : ℝ × ℝ → ℝ} {γ u v : ℝ} (hζ : ContDiffAt ℝ 2 ζ (u, v)) :
    planarLaplacian (fun p ↦ γ * ζ p) u v = γ * planarLaplacian ζ u v := by
  have hu : ContDiffAt ℝ 2 (fun s ↦ ζ (s, v)) u :=
    ContDiffAt.comp (f := fun s ↦ (s, v)) u hζ (by fun_prop)
  have hv : ContDiffAt ℝ 2 (fun s ↦ ζ (u, s)) v :=
    ContDiffAt.comp (f := fun s ↦ (u, s)) v hζ (by fun_prop)
  rw [planarLaplacian_def, planarLaplacian_def, deriv_deriv_const_mul hu, deriv_deriv_const_mul hv,
    ← mul_add]

private lemma solvesCoupled_wave_unit_neg {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ ℓ₁ ℓ₂ ℓ₃ β t x y : ℝ}
    {F : ℝ → ℝ} {φ' μ' : ℝ → ℝ → ℝ → ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (ht : t ≠ 0)
    (hF : ContDiffAt ℝ 2 F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))
    (hode : deriv (deriv F) ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) =
      2 * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 3 + β * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))
    (hφ : ∀ τ u v, (u ^ 2 + v ^ 2) / (4 * c₁ * τ) - (c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * β) / τ = φ' τ u v)
    (hμ : ∀ τ u v, (u ^ 2 + v ^ 2) / (4 * c₂ * τ) - (c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * β) / τ = μ' τ u v) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((ε₁ * Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t : ℝ) : ℂ) *
        Complex.exp ((φ' t x y : ℂ) * I))
      (fun t x y ↦ ((ε₂ * Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t : ℝ) : ℂ) *
        Complex.exp ((μ' t x y : ℂ) * I)) t x y := by
  obtain ⟨ha₁, ha₂⟩ := cramer_iota_sq_neg (c₁ := c₁) (c₂ := c₂) (γ := 1) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂)
    hε₁ hε₂ hdet hr₁ hr₂
  simp only [one_mul, one_pow, mul_one] at ha₁ ha₂
  exact coupled_polarWave_congr hφ hμ (solvesCoupledNLSAt_spherical_wave_profile
    (α := 2) (β := β) ht hc₁ hc₂ hF hode (by ring) (by linarith) (by ring) (by linarith))

end Helpers

section ResonantCoupledSpherical

/-- Exact coupled spherical-phase trigonometric wave family `(\psi, \varphi)` with `(\sin, \cos)`
profiles in the similarity variable `(\ell_1 x + \ell_2 y + \ell_3 t) / t` when `b_1 = a_1 d^2` and
`b_2 = a_2 d^2`, solving the coupled two-dimensional cubic nonlinear Schrödinger system for all
nonzero dispersion coefficients `c_1, c_2` and propagation coordinates `t \ne 0`. -/
theorem solvesCoupledNLSAt_thm36_sin_cos {a₁ b₁ c₁ a₂ b₂ c₂ d ℓ ℓ₁ ℓ₂ ℓ₃ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hb₁ : b₁ = a₁ * d ^ 2) (hb₂ : b₂ = a₂ * d ^ 2)
    (ht : t ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((d * ℓ * Real.sin ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) +
          (c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) - a₁ * (d * ℓ) ^ 2) / t : ℝ) : ℂ) * I))
      (fun t x y ↦ ((ℓ * Real.cos ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) +
          (c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) - a₂ * (d * ℓ) ^ 2) / t : ℝ) : ℂ) * I)) t x y := by
  set ω := (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t
  refine coupled_polarWave_congr
    (φ := fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₁ * t) -
      (a₁ * (d * ℓ) ^ 2 - c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2)) / t)
    (μ := fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₂ * t) -
      (a₂ * (d * ℓ) ^ 2 - c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2)) / t)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring) ?_
  exact solvesCoupledNLSAt_spherical_two_wave_profiles
    (F₁ := fun s ↦ (d * ℓ) * Real.sin s) (F₂ := fun s ↦ ℓ * Real.cos s) ht hc₁ hc₂
    (contDiffAt_const.mul Real.contDiff_sin.contDiffAt)
    (contDiffAt_const.mul Real.contDiff_cos.contDiffAt)
    (by rw [deriv_deriv_const_mul Real.contDiff_sin.contDiffAt, deriv_deriv_sin, hb₁]
        linear_combination (a₁ * d ^ 3 * ℓ ^ 3 * Real.sin ω) * Real.sin_sq_add_cos_sq ω)
    (by rw [deriv_deriv_const_mul Real.contDiff_cos.contDiffAt, deriv_deriv_cos, hb₂]
        linear_combination (a₂ * d ^ 2 * ℓ ^ 3 * Real.cos ω) * Real.sin_sq_add_cos_sq ω)

/-- Exact coupled spherical-phase hyperbolic wave family `(\psi, \varphi)` with `(\cosh, \sinh)`
profiles in the similarity variable `(\ell_1 x + \ell_2 y + \ell_3 t) / t` when `b_1 = -a_1 d^2`
and `b_2 = -a_2 d^2`, solving the coupled two-dimensional cubic nonlinear Schrödinger system for
all nonzero dispersion coefficients `c_1, c_2` and propagation coordinates `t \ne 0`. -/
theorem solvesCoupledNLSAt_thm36_cosh_sinh {a₁ b₁ c₁ a₂ b₂ c₂ d ℓ ℓ₁ ℓ₂ ℓ₃ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hb₁ : b₁ = -a₁ * d ^ 2) (hb₂ : b₂ = -a₂ * d ^ 2)
    (ht : t ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((d * ℓ * Real.cosh ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) -
          (c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) + a₁ * (d * ℓ) ^ 2) / t : ℝ) : ℂ) * I))
      (fun t x y ↦ ((ℓ * Real.sinh ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) -
          (c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) + a₂ * (d * ℓ) ^ 2) / t : ℝ) : ℂ) * I)) t x y := by
  set ω := (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t
  refine coupled_polarWave_congr
    (φ := fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₁ * t) -
      (c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) + a₁ * (d * ℓ) ^ 2) / t)
    (μ := fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₂ * t) -
      (c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) + a₂ * (d * ℓ) ^ 2) / t)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) ?_
  exact solvesCoupledNLSAt_spherical_two_wave_profiles
    (F₁ := fun s ↦ (d * ℓ) * Real.cosh s) (F₂ := fun s ↦ ℓ * Real.sinh s) ht hc₁ hc₂
    (contDiffAt_const.mul Real.contDiff_cosh.contDiffAt)
    (contDiffAt_const.mul Real.contDiff_sinh.contDiffAt)
    (by rw [deriv_deriv_const_mul Real.contDiff_cosh.contDiffAt, deriv_deriv_cosh, hb₁]
        linear_combination (a₁ * d ^ 3 * ℓ ^ 3 * Real.cosh ω) * Real.cosh_sq_sub_sinh_sq ω)
    (by rw [deriv_deriv_const_mul Real.contDiff_sinh.contDiffAt, deriv_deriv_sinh, hb₂]
        linear_combination (a₂ * d ^ 2 * ℓ ^ 3 * Real.sinh ω) * Real.cosh_sq_sub_sinh_sq ω)

end ResonantCoupledSpherical

section NondegenerateCoupledSpherical

/-- Exact coupled spherical-phase rational wave solution with reciprocal linear-form amplitude
`(\ell_1 x + \ell_2 y + \ell_3 t)^{-1}` and pure lens quadratic phase `(x^2 + y^2) / (4 c_j t)` for
nondegenerate cubic coupling `a_1 b_2 - a_2 b_1 \ne 0`. -/
theorem solvesCoupledNLSAt_thm37_rational {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ ℓ₁ ℓ₂ ℓ₃ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (ht : t ≠ 0)
    (hden : ℓ₁ * x + ℓ₂ * y + ℓ₃ * t ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((ε₁ * Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) / (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) : ℝ) : ℂ) * I))
      (fun t x y ↦ ((ε₂ * Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) / (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) : ℝ) : ℂ) * I)) t x y := by
  have hω : (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t ≠ 0 := div_ne_zero hden ht
  have hsol := solvesCoupled_wave_unit_neg (F := fun u ↦ 1 / u) (β := 0)
    (φ' := fun τ u v ↦ (u ^ 2 + v ^ 2) / (4 * c₁ * τ))
    (μ' := fun τ u v ↦ (u ^ 2 + v ^ 2) / (4 * c₂ * τ))
    hc₁ hc₂ hε₁ hε₂ hdet hr₁ hr₂ ht (contDiffAt_inv_self hω)
    (by rw [deriv_deriv_inv_self hω]; ring) (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
  refine (solvesCoupledNLSAt_congr_nhds ?_ ?_).mp hsol <;>
  · filter_upwards [continuousAt_fst.eventually_ne ht] with ⟨τ, u, v⟩ hτ
    rw [uncurry3_apply, uncurry3_apply]; congr 1
    exact congrArg Complex.ofReal (by field_simp [hτ])

/-- Exact coupled spherical-phase radial inverse-distance wave solution centered along the ray
`(d_1 t, d_2 t)` with pure lens quadratic phase `(x^2 + y^2) / (4 c_j t)` for nondegenerate cubic
coupling `a_1 b_2 - a_2 b_1 \ne 0` and all `t \ne 0`. -/
theorem solvesCoupledNLSAt_thm37_radial {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ d₁ d₂ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (ht : t ≠ 0)
    (hxy : (x - d₁ * t) ^ 2 + (y - d₂ * t) ^ 2 ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((ε₁ * Real.sqrt ((b₁ * c₂ - b₂ * c₁) /
          ((a₁ * b₂ - a₂ * b₁) * ((x - d₁ * t) ^ 2 + (y - d₂ * t) ^ 2))) : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) : ℝ) : ℂ) * I))
      (fun t x y ↦ ((ε₂ * Real.sqrt ((a₂ * c₁ - a₁ * c₂) /
          ((a₁ * b₂ - a₂ * b₁) * ((x - d₁ * t) ^ 2 + (y - d₂ * t) ^ 2))) : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) : ℝ) : ℂ) * I)) t x y := by
  let C₁ := (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁)
  let C₂ := (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)
  let σ : ℝ := if 0 < t then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by by_cases h : 0 < t <;> simp [σ, h]
  have hrad_eq : ∀ {τ : ℝ} (u v : ℝ), τ ≠ 0 →
      (u / τ - d₁) ^ 2 + (v / τ - d₂) ^ 2 = ((u - d₁ * τ) ^ 2 + (v - d₂ * τ) ^ 2) / τ ^ 2 := by
    intro τ u v hτ; field_simp [hτ]
  have hrad : (x / t - d₁) ^ 2 + (y / t - d₂) ^ 2 ≠ 0 := by
    rw [hrad_eq x y ht]; exact div_ne_zero hxy (pow_ne_zero 2 ht)
  set D := (x / t - d₁) ^ 2 + (y / t - d₂) ^ 2
  have hrad_pos : 0 < D := lt_of_le_of_ne (by positivity) hrad.symm
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (C₁ / ((p.1 - d₁) ^ 2 + (p.2 - d₂) ^ 2))
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (C₂ / ((p.1 - d₁) ^ 2 + (p.2 - d₂) ^ 2))
  obtain ⟨hc₁_eq, hc₂_eq⟩ := cramer_coupled_neg (c₁ := c₁) (c₂ := c₂) hdet
  have hsq₁ : ((σ * ε₁) * g₁ (x / t, y / t)) ^ 2 = C₁ / D := by
    rw [mul_pow, mul_pow, sq_eq_one_of_sign hσ, sq_eq_one_of_sign hε₁, one_mul, one_mul,
      Real.sq_sqrt (div_nonneg hr₁ hrad_pos.le)]
  have hsq₂ : ((σ * ε₂) * g₂ (x / t, y / t)) ^ 2 = C₂ / D := by
    rw [mul_pow, mul_pow, sq_eq_one_of_sign hσ, sq_eq_one_of_sign hε₂, one_mul, one_mul,
      Real.sq_sqrt (div_nonneg hr₂ hrad_pos.le)]
  have hsol := solvesCoupledNLSAt_spherical_similarity
    (a₁ := a₁) (b₁ := b₁) (c₁ := c₁) (a₂ := a₂) (b₂ := b₂) (c₂ := c₂) (k₁ := 0) (k₂ := 0)
    (ζ₁ := fun p ↦ (σ * ε₁) * g₁ p) (ζ₂ := fun p ↦ (σ * ε₂) * g₂ p)
    (t := t) (x := x) (y := y) ht hc₁ hc₂
    (contDiffAt_const.mul (contDiffAt_sqrt_div_shifted hr₁ hrad))
    (contDiffAt_const.mul (contDiffAt_sqrt_div_shifted hr₂ hrad))
    (by rw [planarLaplacian_smul (contDiffAt_sqrt_div_shifted hr₁ hrad),
          laplacian2D_sqrt_div_shifted hr₁ hrad, hsq₁, hsq₂]
        exact (by linear_combination (σ * ε₁ * g₁ (x / t, y / t) / D) * hc₁_eq :
          -0 * ((σ * ε₁) * g₁ (x / t, y / t)) + c₁ * ((σ * ε₁) * (g₁ (x / t, y / t) / D)) +
            (a₁ * (C₁ / D) + b₁ * (C₂ / D)) * ((σ * ε₁) * g₁ (x / t, y / t)) = 0))
    (by rw [planarLaplacian_smul (contDiffAt_sqrt_div_shifted hr₂ hrad),
          laplacian2D_sqrt_div_shifted hr₂ hrad, hsq₁, hsq₂]
        exact (by linear_combination (σ * ε₂ * g₂ (x / t, y / t) / D) * hc₂_eq :
          -0 * ((σ * ε₂) * g₂ (x / t, y / t)) + c₂ * ((σ * ε₂) * (g₂ (x / t, y / t) / D)) +
            (a₂ * (C₁ / D) + b₂ * (C₂ / D)) * ((σ * ε₂) * g₂ (x / t, y / t)) = 0))
  have hστ : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, x, y), p.1 ≠ 0 ∧ σ * |p.1| / p.1 = 1 := by
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · have hlt : ¬ (0 < t) := not_lt.mpr ht_neg.le
      filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds ht_neg)] with p (hp : p.1 < 0)
      exact ⟨hp.ne, by simp [σ, hlt, abs_of_neg hp, div_self hp.ne]⟩
    · filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds ht_pos)] with p (hp : 0 < p.1)
      exact ⟨hp.ne', by simp [σ, ht_pos, abs_of_pos hp, div_self hp.ne']⟩
  have hamp : ∀ (ε num : ℝ) {τ : ℝ} (u v : ℝ), τ ≠ 0 → σ * |τ| / τ = 1 →
      (σ * ε) * Real.sqrt ((num / (a₁ * b₂ - a₂ * b₁)) /
          ((u / τ - d₁) ^ 2 + (v / τ - d₂) ^ 2)) / τ =
        ε * Real.sqrt (num / ((a₁ * b₂ - a₂ * b₁) * ((u - d₁ * τ) ^ 2 + (v - d₂ * τ) ^ 2))) := by
    intro ε num τ u v hτ hsign
    rw [hrad_eq u v hτ, div_div_eq_mul_div, mul_comm _ (τ ^ 2), mul_div_assoc (τ ^ 2), div_div,
      Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq_eq_abs,
      show (σ * ε) * (|τ| * Real.sqrt (num / ((a₁ * b₂ - a₂ * b₁) *
          ((u - d₁ * τ) ^ 2 + (v - d₂ * τ) ^ 2)))) / τ =
        ε * (σ * |τ| / τ) * Real.sqrt (num / ((a₁ * b₂ - a₂ * b₁) *
          ((u - d₁ * τ) ^ 2 + (v - d₂ * τ) ^ 2))) by ring, hsign, mul_one]
  refine (solvesCoupledNLSAt_congr_nhds ?_ ?_).mp hsol
  · filter_upwards [hστ] with ⟨τ, u, v⟩ ⟨hτ, hsign⟩
    rw [uncurry3_apply, uncurry3_apply, polarWave_def, zero_div, sub_zero]
    exact congrArg (· * _) (congrArg Complex.ofReal (hamp ε₁ (b₁ * c₂ - b₂ * c₁) u v hτ hsign))
  · filter_upwards [hστ] with ⟨τ, u, v⟩ ⟨hτ, hsign⟩
    rw [uncurry3_apply, uncurry3_apply, polarWave_def, zero_div, sub_zero]
    exact congrArg (· * _) (congrArg Complex.ofReal (hamp ε₂ (a₂ * c₁ - a₁ * c₂) u v hτ hsign))

/-- Exact coupled spherical-phase tangent wave solution in the similarity variable
`(\ell_1 x + \ell_2 y + \ell_3 t) / t` away from zeros of `\cos` for nondegenerate cubic coupling
`a_1 b_2 - a_2 b_1 \ne 0`. -/
theorem solvesCoupledNLSAt_thm37_tan {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ ℓ₁ ℓ₂ ℓ₃ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (ht : t ≠ 0)
    (hcos : Real.cos ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((ε₁ * Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * Real.tan ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) -
          2 * c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      (fun t x y ↦ ((ε₂ * Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * Real.tan ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) -
          2 * c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I)) t x y :=
  solvesCoupled_wave_unit_neg (β := 2) hc₁ hc₂ hε₁ hε₂ hdet hr₁ hr₂ ht (contDiffAt_tan hcos)
    (by rw [deriv_deriv_tan hcos]; ring) (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)

/-- Exact coupled spherical-phase secant wave solution in the similarity variable
`(\ell_1 x + \ell_2 y + \ell_3 t) / t` away from zeros of `\cos` for nondegenerate cubic coupling
`a_1 b_2 - a_2 b_1 \ne 0`. -/
theorem solvesCoupledNLSAt_thm37_sec {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ ℓ₁ ℓ₂ ℓ₃ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (ht : t ≠ 0)
    (hcos : Real.cos ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((ε₁ * Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * (Real.cos ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))⁻¹ / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) +
          c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      (fun t x y ↦ ((ε₂ * Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * (Real.cos ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))⁻¹ / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) +
          c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I)) t x y :=
  solvesCoupled_wave_unit_neg (F := fun u ↦ (Real.cos u)⁻¹) (β := -1) hc₁ hc₂ hε₁ hε₂ hdet
    hr₁ hr₂ ht (contDiffAt_inv_cos hcos) (by rw [deriv_deriv_inv_cos hcos]; ring)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)

/-- Exact coupled spherical-phase hyperbolic cotangent wave solution in the similarity variable
`(\ell_1 x + \ell_2 y + \ell_3 t) / t` away from `\ell_1 x + \ell_2 y + \ell_3 t = 0` for
nondegenerate cubic coupling `a_1 b_2 - a_2 b_1 \ne 0`. -/
theorem solvesCoupledNLSAt_thm37_coth {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ ℓ₁ ℓ₂ ℓ₃ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (ht : t ≠ 0)
    (hden : ℓ₁ * x + ℓ₂ * y + ℓ₃ * t ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((ε₁ * Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * Real.coth ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) +
          2 * c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      (fun t x y ↦ ((ε₂ * Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * Real.coth ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) +
          2 * c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I)) t x y := by
  have hω : (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t ≠ 0 := div_ne_zero hden ht
  exact solvesCoupled_wave_unit_neg (β := -2) hc₁ hc₂ hε₁ hε₂ hdet hr₁ hr₂ ht
    (contDiffAt_coth hω) (by rw [deriv_deriv_coth hω]; ring)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)

/-- Exact coupled spherical-phase hyperbolic cosecant wave solution in the similarity variable
`(\ell_1 x + \ell_2 y + \ell_3 t) / t` away from `\ell_1 x + \ell_2 y + \ell_3 t = 0` for
nondegenerate cubic coupling `a_1 b_2 - a_2 b_1 \ne 0`. -/
theorem solvesCoupledNLSAt_thm37_csch {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ ℓ₁ ℓ₂ ℓ₃ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (ht : t ≠ 0)
    (hden : ℓ₁ * x + ℓ₂ * y + ℓ₃ * t ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((ε₁ * Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * (Real.sinh ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))⁻¹ / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) -
          c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      (fun t x y ↦ ((ε₂ * Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * (Real.sinh ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))⁻¹ / t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) -
          c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I)) t x y := by
  have hω : (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t ≠ 0 := div_ne_zero hden ht
  exact solvesCoupled_wave_unit_neg (F := fun u ↦ (Real.sinh u)⁻¹) (β := 1) hc₁ hc₂ hε₁ hε₂
    hdet hr₁ hr₂ ht (contDiffAt_inv_sinh hω) (by rw [deriv_deriv_inv_sinh hω]; ring)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)

/-- Exact coupled spherical-phase Jacobi `\mathrm{sn}` wave solution in the similarity variable
`(\ell_1 x + \ell_2 y + \ell_3 t) / t` for every real modulus `m` and nondegenerate cubic coupling
`a_1 b_2 - a_2 b_1 \ne 0`. -/
theorem solvesCoupledNLSAt_thm37_sn {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ m ℓ₁ ℓ₂ ℓ₃ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₁ * c₂ - b₂ * c₁) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₂ * c₁ - a₁ * c₂) / (a₁ * b₂ - a₂ * b₁)) (ht : t ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((m * ε₁ * Real.sqrt (2 * (b₁ * c₂ - b₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * TauCeti.Real.jacobiSnExt m ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) /
            t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) +
          c₁ * (1 + m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      (fun t x y ↦ ((m * ε₂ * Real.sqrt (2 * (a₂ * c₁ - a₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * TauCeti.Real.jacobiSnExt m ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) /
            t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) +
          c₂ * (1 + m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I)) t x y := by
  obtain ⟨ha₁, ha₂⟩ := cramer_iota_sq_neg (c₁ := c₁) (c₂ := c₂) (γ := m) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂)
    hε₁ hε₂ hdet hr₁ hr₂
  refine coupled_polarWave_congr
    (φ := fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₁ * t) -
      (-c₁ * (1 + m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2)) / t)
    (μ := fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₂ * t) -
      (-c₂ * (1 + m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2)) / t)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring) ?_
  exact solvesCoupledNLSAt_spherical_wave_profile (α := 2 * m ^ 2) (β := -(1 + m ^ 2))
    ht hc₁ hc₂ (contDiff_jacobiSnExt m).contDiffAt
    (by rw [deriv_deriv_jacobiSnExt]; ring) (by ring) (by linarith) (by ring) (by linarith)

/-- Exact coupled spherical-phase Jacobi `\mathrm{cn}` wave solution in the similarity variable
`(\ell_1 x + \ell_2 y + \ell_3 t) / t` for every real modulus `m` and nondegenerate cubic coupling
`a_1 b_2 - a_2 b_1 \ne 0`. -/
theorem solvesCoupledNLSAt_thm37_cn {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ m ℓ₁ ℓ₂ ℓ₃ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) (ht : t ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((m * ε₁ * Real.sqrt (2 * (b₂ * c₁ - b₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * TauCeti.Real.jacobiCnExt m ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) /
            t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) -
          c₁ * (2 * m ^ 2 - 1) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      (fun t x y ↦ ((m * ε₂ * Real.sqrt (2 * (a₁ * c₂ - a₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * TauCeti.Real.jacobiCnExt m ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) /
            t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) -
          c₂ * (2 * m ^ 2 - 1) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I)) t x y := by
  obtain ⟨ha₁, ha₂⟩ := cramer_iota_sq_pos (c₁ := c₁) (c₂ := c₂) (γ := m) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂)
    hε₁ hε₂ hdet hr₁ hr₂
  refine coupled_polarWave_congr
    (φ := fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₁ * t) -
      (c₁ * (2 * m ^ 2 - 1) * (ℓ₁ ^ 2 + ℓ₂ ^ 2)) / t)
    (μ := fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₂ * t) -
      (c₂ * (2 * m ^ 2 - 1) * (ℓ₁ ^ 2 + ℓ₂ ^ 2)) / t)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) ?_
  exact solvesCoupledNLSAt_spherical_wave_profile (α := -2 * m ^ 2) (β := 2 * m ^ 2 - 1)
    ht hc₁ hc₂ (contDiff_jacobiCnExt m).contDiffAt
    (deriv_deriv_jacobiCnExt m _) (by ring) (by linarith) (by ring) (by linarith)

/-- Exact coupled spherical-phase Jacobi `\mathrm{dn}` wave solution in the similarity variable
`(\ell_1 x + \ell_2 y + \ell_3 t) / t` for every real modulus `m` and nondegenerate cubic coupling
`a_1 b_2 - a_2 b_1 \ne 0`. -/
theorem solvesCoupledNLSAt_thm37_dn {a₁ b₁ c₁ a₂ b₂ c₂ ε₁ ε₂ m ℓ₁ ℓ₂ ℓ₃ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) (hr₁ : 0 ≤ (b₂ * c₁ - b₁ * c₂) / (a₁ * b₂ - a₂ * b₁))
    (hr₂ : 0 ≤ (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁)) (ht : t ≠ 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ ((ε₁ * Real.sqrt (2 * (b₂ * c₁ - b₁ * c₂) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * TauCeti.Real.jacobiDnExt m ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) /
            t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₁ * t) +
          c₁ * (m ^ 2 - 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      (fun t x y ↦ ((ε₂ * Real.sqrt (2 * (a₁ * c₂ - a₂ * c₁) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) /
          (a₁ * b₂ - a₂ * b₁)) * TauCeti.Real.jacobiDnExt m ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) /
            t : ℝ) : ℂ) *
        Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c₂ * t) +
          c₂ * (m ^ 2 - 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I)) t x y := by
  obtain ⟨ha₁, ha₂⟩ := cramer_iota_sq_pos (c₁ := c₁) (c₂ := c₂) (γ := 1) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂)
    hε₁ hε₂ hdet hr₁ hr₂
  simp only [one_mul, one_pow, mul_one] at ha₁ ha₂
  refine coupled_polarWave_congr
    (φ := fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₁ * t) -
      (c₁ * (2 - m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2)) / t)
    (μ := fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₂ * t) -
      (c₂ * (2 - m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2)) / t)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring) ?_
  exact solvesCoupledNLSAt_spherical_wave_profile (α := -2) (β := 2 - m ^ 2)
    ht hc₁ hc₂ (contDiff_jacobiDnExt m).contDiffAt
    (deriv_deriv_jacobiDnExt m _) (by ring) (by linarith) (by ring) (by linarith)

end NondegenerateCoupledSpherical

section NonVacuity

/-- Concrete non-vacuity witnesses instantiating the resonant trigonometric spherical-phase family,
the nondegenerate moving radial spherical-phase family, and the classical-modulus (`m = 1 / 2`)
Jacobi elliptic `\mathrm{cn}` spherical-phase family at nonzero spatial points with strictly
nonzero wave amplitudes in both components. -/
theorem exists_coupledSpherical_nontrivial_solutions :
    (∃ ψ₁ φ₁ : ℝ → ℝ → ℝ → ℂ,
      SolvesCoupledNLSAt 1 1 1 2 2 1 ψ₁ φ₁ 1 (1 / 2) 0 ∧
        ψ₁ 1 (1 / 2) 0 ≠ 0 ∧ φ₁ 1 (1 / 2) 0 ≠ 0) ∧
    (∃ ψ₂ φ₂ : ℝ → ℝ → ℝ → ℂ,
      SolvesCoupledNLSAt (-2) 1 1 1 (-2) 1 ψ₂ φ₂ 1 1 0 ∧ ψ₂ 1 1 0 ≠ 0 ∧ φ₂ 1 1 0 ≠ 0) ∧
    (∃ x₀ : ℝ, ∃ ψ₃ φ₃ : ℝ → ℝ → ℝ → ℂ, x₀ ≠ 0 ∧
      SolvesCoupledNLSAt 2 (-1) 1 (-1) 2 1 ψ₃ φ₃ 1 x₀ 0 ∧ ψ₃ 1 x₀ 0 ≠ 0 ∧ φ₃ 1 x₀ 0 ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨_, _, solvesCoupledNLSAt_thm36_sin_cos (d := 1) (ℓ := 1) (ℓ₁ := 1) (ℓ₂ := 0) (ℓ₃ := 0)
      one_ne_zero one_ne_zero (by norm_num) (by norm_num) one_ne_zero, ?_, ?_⟩
    · simp only [one_mul, zero_mul, add_zero, div_one, ne_eq, mul_eq_zero, ofReal_eq_zero,
        Complex.exp_ne_zero, or_false]
      exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])).ne'
    · simp only [one_mul, zero_mul, add_zero, div_one, ne_eq, mul_eq_zero, ofReal_eq_zero,
        Complex.exp_ne_zero, or_false]
      exact (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩).ne'
  · refine ⟨_, _, solvesCoupledNLSAt_thm37_radial (ε₁ := 1) (ε₂ := 1) (d₁ := 0) (d₂ := 0)
      one_ne_zero one_ne_zero (Or.inl rfl) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
      one_ne_zero (by norm_num), ?_, ?_⟩ <;>
    · simp only [one_mul, ne_eq, mul_eq_zero, ofReal_eq_zero, Complex.exp_ne_zero, or_false]
      exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  · have hm : ((1 / 2 : ℝ)) ^ 2 < 1 := by norm_num
    have hcirc : (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    obtain ⟨x₀, hsn₀, hcn₀⟩ := TauCeti.Real.exists_jacobiSnExt_cnExt_eq_of_sq_lt_one hm hcirc
    have hx₀ : x₀ ≠ 0 := by
      intro h0
      rw [h0, TauCeti.Real.jacobiSnExt_zero] at hsn₀
      have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      linarith
    refine ⟨x₀, _, _, hx₀, solvesCoupledNLSAt_thm37_cn (ε₁ := 1) (ε₂ := 1) (m := 1 / 2)
      (ℓ₁ := 1) (ℓ₂ := 0) (ℓ₃ := 0) one_ne_zero one_ne_zero (Or.inl rfl) (Or.inl rfl)
      (by norm_num) (by norm_num) (by norm_num) one_ne_zero, ?_, ?_⟩ <;>
    · simp only [one_mul, zero_mul, add_zero, div_one, hcn₀]
      refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
      rw [ne_eq, ofReal_eq_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne')
        (by norm_num)

end NonVacuity

end Papers.arxiv_0806_4929
