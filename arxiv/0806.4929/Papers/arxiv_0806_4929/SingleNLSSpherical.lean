module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoping Xu, "Quadratic-Argument Approach
   to Nonlinear Schrodinger Equation and Coupled Ones", arXiv:0806.4929 (v1),
   https://arxiv.org/abs/0806.4929v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0806_4929.SingleNLS

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_0806_4929.Reductions
import Papers.arxiv_0806_4929.Symmetries

/-!
# Spherical Lens Similarity Exact Solutions of the Single 2D Cubic NLS Equation

This module formalizes the exact classical `C^2` solutions of the two-dimensional cubic nonlinear
Schrödinger equation derived via the spherical quadratic-phase lens ansatz in Case 4 of Section 2
in Xiaoping Xu, `arXiv:0806.4929v1`, together with its Galilean boost orbit, a concrete
counterexample to the printed boost phase sign discrepancy, and non-vacuity witnesses across all
Section 2 solution families.

## Main declarations

* `solvesNLSAt_case4_const_zeta`: spatially constant similarity-amplitude spherical wave.
* `solvesNLSAt_thm25_rational`, `solvesNLSAt_thm25_radial`, `solvesNLSAt_thm25_tan`,
  `solvesNLSAt_thm25_sec`, `solvesNLSAt_thm25_coth`, `solvesNLSAt_thm25_csch`,
  `solvesNLSAt_thm25_sn`, `solvesNLSAt_thm25_cn`, `solvesNLSAt_thm25_dn`: all nine spherical
  quadratic-phase rational, shifted-radial, trigonometric, hyperbolic, and Jacobi elliptic waves.
* `solvesNLSAt_rem26_boosted`, `not_solvesNLSAt_rem26_printed`: Galilean-boosted spherical rational
  wave with repaired `-(d_1^2 + d_3^2) t` phase term and counterexample to the printed `+` sign.
* `exists_singleNLS_nontrivial_solutions`: intended-domain non-vacuity sanity check exhibiting
  nonzero wave solutions across the stationary, cylindrical, anisotropic, and spherical families.

## Source correspondence

* `main.tex` (`arXiv:0806.4929v1`):
  - Section 2, Case 4, eqs. `(2.44)`–`(2.58)` (lines 381–424): `solvesNLSAt_case4_const_zeta`
    (eq. `(2.47)`).
  - Section 2, Theorem 2.5, eqs. `(2.59)`–`(2.67)` (lines 426–455): `solvesNLSAt_thm25_rational`,
    `solvesNLSAt_thm25_radial`, `solvesNLSAt_thm25_tan`, `solvesNLSAt_thm25_sec`,
    `solvesNLSAt_thm25_coth`, `solvesNLSAt_thm25_csch`, `solvesNLSAt_thm25_sn`,
    `solvesNLSAt_thm25_cn`, `solvesNLSAt_thm25_dn` (generalizing `(\ell_1, \ell_2) \ne (0, 0)`).
  - Section 2, Remark 2.6, eq. `(2.68)` (lines 457–462): `solvesNLSAt_rem26_boosted`,
    `not_solvesNLSAt_rem26_printed`.

## Formalization notes

In `main.tex` line 459, eq. `(2.68)` prints `+(d_1^2 + d_3^2) t` instead of `-(d_1^2 + d_3^2) t` in
the Galilean boost phase (`not_solvesNLSAt_rem26_printed`). See
`Papers/arxiv_0806_4929/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0806_4929

open Complex Filter
open scoped Topology

section Helpers

private lemma neg_two_wave_div_nonneg {a c : ℝ} (hac : a * c < 0) (ℓ₁ ℓ₂ : ℝ) :
    0 ≤ -(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne
  rw [show 2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a = 2 * (a * c) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a ^ 2 by
    field_simp [ha]]
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (sq_nonneg a))

private lemma two_wave_div_nonneg {a c : ℝ} (hac : 0 < a * c) (ℓ₁ ℓ₂ : ℝ) :
    0 ≤ 2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne'
  rw [show 2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a = 2 * (a * c) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a ^ 2 by
    field_simp [ha]]
  exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg a)

private lemma solvesNLSAt_congr_forall' {a c : ℝ} {ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (h : ∀ τ u v, ψ₁ τ u v = ψ₂ τ u v) (hsol : SolvesNLSAt a c ψ₂ t x y) :
    SolvesNLSAt a c ψ₁ t x y :=
  (solvesNLSAt_congr_nhds (Filter.Eventually.of_forall fun p ↦ h p.1 p.2.1 p.2.2)).mpr hsol

private lemma solvesNLSAt_case4_focusing {a c ℓ₁ ℓ₂ ℓ₃ β : ℝ} {F : ℝ → ℝ} {t x y : ℝ}
    (hac : a * c < 0) (ht : t ≠ 0)
    (hF : ContDiffAt ℝ 2 F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))
    (hode : deriv (deriv F) ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) =
      2 * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 3 + β * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t)) :
    SolvesNLSAt a c
      (fun τ u v ↦
        (Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)) : ℂ) * (1 / (τ : ℂ)) *
          (F ((ℓ₁ * u + ℓ₂ * v + ℓ₃ * τ) / τ) : ℂ) *
          Complex.exp ((((u ^ 2 + v ^ 2) / (4 * c * τ) -
            (c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * β) / τ : ℝ) : ℂ) * I)) t x y := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne
  have hc : c ≠ 0 := right_ne_zero_of_mul hac.ne
  refine solvesNLSAt_congr_forall' (fun τ u v ↦ by simp only [polarWave_def]; push_cast; ring)
    (solvesNLSAt_spherical_wave_profile (a := a) (c := c) (b := c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * β)
      (ι := Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a))) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃)
      (α := 2) (β := β) ht hc hF hode (by ring)
      (by rw [Real.sq_sqrt (neg_two_wave_div_nonneg hac ℓ₁ ℓ₂)]; field_simp [ha]; ring))

private lemma not_solvesNLSAt_exp_time_mul' {a c ω : ℝ} {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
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

section SphericalSolutions

/-- Spatially constant similarity-amplitude spherical wave
`(d / t) \exp(((x^2 + y^2) / (4 c t) - a d^2 / t) i)` solving the two-dimensional cubic nonlinear
Schrödinger equation when `c \ne 0` and `t \ne 0`. -/
theorem solvesNLSAt_case4_const_zeta {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) (a d x y : ℝ) :
    SolvesNLSAt a c
      (fun t x y ↦
        ((d / t : ℝ) : ℂ) *
          Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c * t) - a * d ^ 2 / t : ℝ) : ℂ) * I)) t x y :=
  solvesNLSAt_congr_forall' (fun _ _ _ ↦ by rw [polarWave_def])
    (solvesNLSAt_spherical_similarity (ζ := fun _ : ℝ × ℝ ↦ d) (b := a * d ^ 2) ht hc
      contDiffAt_const (by simp [planarLaplacian_def]; ring))

/-- Spherical quadratic-phase rational wave solving the two-dimensional cubic nonlinear Schrödinger
equation when `a * c < 0`, `t \ne 0`, and `\ell_1 x + \ell_2 y + \ell_3 t \ne 0`. -/
theorem solvesNLSAt_thm25_rational {a c ℓ₁ ℓ₂ ℓ₃ t x y : ℝ} (hac : a * c < 0) (ht : t ≠ 0)
    (hden : ℓ₁ * x + ℓ₂ * y + ℓ₃ * t ≠ 0) :
    SolvesNLSAt a c
      (fun t x y ↦
        (1 / ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t : ℝ) : ℂ)) *
          (Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)) : ℂ) *
          Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c * t) : ℝ) : ℂ) * I)) t x y := by
  have hω : (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t ≠ 0 := div_ne_zero hden ht
  have hsol := solvesNLSAt_case4_focusing (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) (β := 0) hac ht
    (contDiffAt_inv_self hω) (by rw [deriv_deriv_inv_self hω]; ring)
  refine (solvesNLSAt_congr_nhds ?_).mpr hsol
  filter_upwards [(continuousAt_fst (p := (t, x, y))).eventually_ne ht] with ⟨τ, u, v⟩ hτ
  dsimp only at hτ
  simp only [uncurry3_apply, mul_zero, zero_div, sub_zero]
  have hdiv : (1 / (τ : ℂ)) * (((1 / ((ℓ₁ * u + ℓ₂ * v + ℓ₃ * τ) / τ) : ℝ) : ℂ)) =
      1 / ((ℓ₁ * u + ℓ₂ * v + ℓ₃ * τ : ℝ) : ℂ) := by
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    push_cast; field_simp [hτC]
  linear_combination (Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)) : ℂ) *
    Complex.exp ((((u ^ 2 + v ^ 2) / (4 * c * τ) : ℝ) : ℂ) * I) * hdiv.symm

/-- Spherical quadratic-phase shifted inverse-distance wave
`\sqrt{-c / (a ((x - \ell_4 t)^2 + (y - \ell_5 t)^2))} \exp((x^2 + y^2) i / (4 c t))` solving the
two-dimensional cubic nonlinear Schrödinger equation when `a * c < 0`, `t \ne 0`, and
`(x - \ell_4 t)^2 + (y - \ell_5 t)^2 \ne 0`. -/
theorem solvesNLSAt_thm25_radial {a c ℓ₄ ℓ₅ t x y : ℝ} (hac : a * c < 0) (ht : t ≠ 0)
    (hxy : (x - ℓ₄ * t) ^ 2 + (y - ℓ₅ * t) ^ 2 ≠ 0) :
    SolvesNLSAt a c
      (fun t x y ↦
        (Real.sqrt (-c / (a * ((x - ℓ₄ * t) ^ 2 + (y - ℓ₅ * t) ^ 2))) : ℂ) *
          Complex.exp ((((x ^ 2 + y ^ 2) / (4 * c * t) : ℝ) : ℂ) * I)) t x y := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne
  have hc : c ≠ 0 := right_ne_zero_of_mul hac.ne
  have hC : 0 ≤ -c / a := by
    have h1 := neg_two_wave_div_nonneg hac 1 0
    rw [show -(2 * c * (1 ^ 2 + 0 ^ 2) / a) = 2 * (-c / a) by ring] at h1
    linarith
  have hr_eq : ∀ {τ u v : ℝ}, τ ≠ 0 →
      (u / τ - ℓ₄) ^ 2 + (v / τ - ℓ₅) ^ 2 = ((u - ℓ₄ * τ) ^ 2 + (v - ℓ₅ * τ) ^ 2) / τ ^ 2 := by
    intro τ u v hτ; field_simp [hτ]
  have hr : (x / t - ℓ₄) ^ 2 + (y / t - ℓ₅) ^ 2 ≠ 0 := by
    rw [hr_eq ht]; exact div_ne_zero hxy (pow_ne_zero 2 ht)
  let ζ₀ : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt ((-c / a) / ((p.1 - ℓ₄) ^ 2 + (p.2 - ℓ₅) ^ 2))
  have hζ₀ : ContDiffAt ℝ 2 ζ₀ (x / t, y / t) := contDiffAt_sqrt_div_shifted hC hr
  have hpde₀ : -0 * ζ₀ (x / t, y / t) + c * planarLaplacian ζ₀ (x / t) (y / t) +
      a * ζ₀ (x / t, y / t) ^ 3 = 0 := by
    rw [laplacian2D_sqrt_div_shifted hC hr]
    set Z : ℝ := Real.sqrt ((-c / a) / ((x / t - ℓ₄) ^ 2 + (y / t - ℓ₅) ^ 2))
    have hsq : Z ^ 2 = (-c / a) / ((x / t - ℓ₄) ^ 2 + (y / t - ℓ₅) ^ 2) :=
      Real.sq_sqrt (div_nonneg hC (by positivity))
    rw [show Z ^ 3 = Z ^ 2 * Z by ring, hsq]
    field_simp [ha, hr]; ring
  have hval : ∀ {τ u v : ℝ}, τ ≠ 0 →
      ζ₀ (u / τ, v / τ) =
        Real.sqrt (-c / (a * ((u - ℓ₄ * τ) ^ 2 + (v - ℓ₅ * τ) ^ 2))) * |τ| := by
    intro τ u v hτ
    have hrad_nonneg : 0 ≤ -c / (a * ((u - ℓ₄ * τ) ^ 2 + (v - ℓ₅ * τ) ^ 2)) := by
      rw [show -c / (a * ((u - ℓ₄ * τ) ^ 2 + (v - ℓ₅ * τ) ^ 2)) =
        (-c / a) / ((u - ℓ₄ * τ) ^ 2 + (v - ℓ₅ * τ) ^ 2) by rw [div_div]]
      exact div_nonneg hC (by positivity)
    dsimp only [ζ₀]
    rw [hr_eq hτ, show (-c / a) / (((u - ℓ₄ * τ) ^ 2 + (v - ℓ₅ * τ) ^ 2) / τ ^ 2) =
      (-c / (a * ((u - ℓ₄ * τ) ^ 2 + (v - ℓ₅ * τ) ^ 2))) * τ ^ 2 by field_simp [hτ],
      Real.sqrt_mul hrad_nonneg, Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · refine (solvesNLSAt_congr_nhds ?_).mpr
      (solvesNLSAt_spherical_similarity (ζ := fun p ↦ -ζ₀ p) (b := 0) ht hc hζ₀.neg ?_)
    · filter_upwards [(continuousAt_fst (p := (t, x, y))).eventually (isOpen_Iio.mem_nhds ht_neg)]
        with ⟨τ, u, v⟩ hτ
      dsimp only [Set.mem_preimage, Set.mem_Iio] at hτ
      simp only [uncurry3_apply, polarWave_def, zero_div, sub_zero, hval hτ.ne, abs_of_neg hτ]
      congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hτ.ne]
    · have hu : ContDiffAt ℝ 2 (fun s ↦ ζ₀ (s, y / t)) (x / t) :=
        ContDiffAt.comp (g := ζ₀) (f := fun s : ℝ ↦ (s, y / t)) (x / t) hζ₀
          (contDiffAt_id.prodMk contDiffAt_const)
      have hv : ContDiffAt ℝ 2 (fun s ↦ ζ₀ (x / t, s)) (y / t) :=
        ContDiffAt.comp (g := ζ₀) (f := fun s : ℝ ↦ (x / t, s)) (y / t) hζ₀
          (contDiffAt_const.prodMk contDiffAt_id)
      have hlap_neg : planarLaplacian (fun p ↦ -ζ₀ p) (x / t) (y / t) =
          -planarLaplacian ζ₀ (x / t) (y / t) := by
        rw [planarLaplacian_def, planarLaplacian_def,
          show (fun s ↦ -ζ₀ (s, y / t)) = fun s ↦ (-1) * ζ₀ (s, y / t) by ext; ring,
          show (fun s ↦ -ζ₀ (x / t, s)) = fun s ↦ (-1) * ζ₀ (x / t, s) by ext; ring,
          deriv_deriv_const_mul hu, deriv_deriv_const_mul hv]
        ring
      rw [hlap_neg]; linear_combination -hpde₀
  · refine (solvesNLSAt_congr_nhds ?_).mpr
      (solvesNLSAt_spherical_similarity (ζ := ζ₀) (b := 0) ht hc hζ₀ hpde₀)
    filter_upwards [(continuousAt_fst (p := (t, x, y))).eventually (isOpen_Ioi.mem_nhds ht_pos)]
      with ⟨τ, u, v⟩ hτ
    dsimp only [Set.mem_preimage, Set.mem_Ioi] at hτ
    simp only [uncurry3_apply, polarWave_def, zero_div, sub_zero, hval hτ.ne', abs_of_pos hτ]
    congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']

/-- Spherical quadratic-phase tangent wave solving the two-dimensional cubic nonlinear Schrödinger
equation when `a * c < 0`, `t \ne 0`, and `\cos((\ell_1 x + \ell_2 y + \ell_3 t) / t) \ne 0`. -/
theorem solvesNLSAt_thm25_tan {a c ℓ₁ ℓ₂ ℓ₃ t x y : ℝ} (hac : a * c < 0) (ht : t ≠ 0)
    (hcos : Real.cos ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ≠ 0) :
    SolvesNLSAt a c
      (fun t x y ↦
        (Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)) : ℂ) * (1 / (t : ℂ)) *
          (Real.tan ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) : ℂ) *
          Complex.exp
            ((((x ^ 2 + y ^ 2) / (4 * c * t) - 2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      t x y :=
  solvesNLSAt_congr_forall'
    (fun τ u v ↦ by
      rw [show 2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) = c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * 2 by ring])
    (solvesNLSAt_case4_focusing (β := 2) hac ht (contDiffAt_tan hcos)
      (by rw [deriv_deriv_tan hcos]; ring))

/-- Spherical quadratic-phase secant wave solving the two-dimensional cubic nonlinear Schrödinger
equation when `a * c < 0`, `t \ne 0`, and `\cos((\ell_1 x + \ell_2 y + \ell_3 t) / t) \ne 0`. -/
theorem solvesNLSAt_thm25_sec {a c ℓ₁ ℓ₂ ℓ₃ t x y : ℝ} (hac : a * c < 0) (ht : t ≠ 0)
    (hcos : Real.cos ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ≠ 0) :
    SolvesNLSAt a c
      (fun t x y ↦
        (Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)) : ℂ) * (1 / (t : ℂ)) *
          (((Real.cos ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))⁻¹ : ℝ) : ℂ) *
          Complex.exp
            ((((x ^ 2 + y ^ 2) / (4 * c * t) + c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      t x y :=
  solvesNLSAt_congr_forall'
    (fun _ _ _ ↦ by congr 2; congr 1; push_cast; ring)
    (solvesNLSAt_case4_focusing (β := -1) hac ht (contDiffAt_inv_cos hcos)
      (by rw [deriv_deriv_inv_cos hcos]; ring))

/-- Spherical quadratic-phase hyperbolic cotangent wave solving the two-dimensional cubic nonlinear
Schrödinger equation when `a * c < 0`, `t \ne 0`, and `\ell_1 x + \ell_2 y + \ell_3 t \ne 0`. -/
theorem solvesNLSAt_thm25_coth {a c ℓ₁ ℓ₂ ℓ₃ t x y : ℝ} (hac : a * c < 0) (ht : t ≠ 0)
    (hden : ℓ₁ * x + ℓ₂ * y + ℓ₃ * t ≠ 0) :
    SolvesNLSAt a c
      (fun t x y ↦
        (Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)) : ℂ) * (1 / (t : ℂ)) *
          (Real.coth ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) : ℂ) *
          Complex.exp
            ((((x ^ 2 + y ^ 2) / (4 * c * t) + 2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      t x y := by
  have hω : (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t ≠ 0 := div_ne_zero hden ht
  refine solvesNLSAt_congr_forall'
    (fun τ u v ↦ by congr 2; congr 1; push_cast; ring)
    (solvesNLSAt_case4_focusing (β := -2) hac ht (contDiffAt_coth hω)
      (by rw [deriv_deriv_coth hω]; ring))

/-- Spherical quadratic-phase hyperbolic cosecant wave solving the two-dimensional cubic nonlinear
Schrödinger equation when `a * c < 0`, `t \ne 0`, and `\ell_1 x + \ell_2 y + \ell_3 t \ne 0`. -/
theorem solvesNLSAt_thm25_csch {a c ℓ₁ ℓ₂ ℓ₃ t x y : ℝ} (hac : a * c < 0) (ht : t ≠ 0)
    (hden : ℓ₁ * x + ℓ₂ * y + ℓ₃ * t ≠ 0) :
    SolvesNLSAt a c
      (fun t x y ↦
        (Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)) : ℂ) * (1 / (t : ℂ)) *
          (((Real.sinh ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))⁻¹ : ℝ) : ℂ) *
          Complex.exp
            ((((x ^ 2 + y ^ 2) / (4 * c * t) - c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      t x y := by
  have hω : (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t ≠ 0 := div_ne_zero hden ht
  refine solvesNLSAt_congr_forall'
    (fun τ u v ↦ by congr 2; congr 1; push_cast; ring)
    (solvesNLSAt_case4_focusing (β := 1) hac ht (contDiffAt_inv_sinh hω)
      (by rw [deriv_deriv_inv_sinh hω]; ring))

/-- Spherical quadratic-phase Jacobi `\mathrm{sn}` wave solving the two-dimensional cubic nonlinear
Schrödinger equation for `a * c < 0`, `t \ne 0`, and arbitrary real modulus `m`. -/
theorem solvesNLSAt_thm25_sn {a c t : ℝ} (hac : a * c < 0) (ht : t ≠ 0)
    (ℓ₁ ℓ₂ ℓ₃ m x y : ℝ) :
    SolvesNLSAt a c
      (fun t x y ↦
        (m : ℂ) * (Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)) : ℂ) * (1 / (t : ℂ)) *
          (TauCeti.Real.jacobiSnExt m ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) : ℂ) *
          Complex.exp
            ((((x ^ 2 + y ^ 2) / (4 * c * t) +
              c * (1 + m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      t x y := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne
  have hc : c ≠ 0 := right_ne_zero_of_mul hac.ne
  refine solvesNLSAt_congr_forall' (fun τ u v ↦ ?_)
    (solvesNLSAt_spherical_wave_profile (a := a) (c := c)
      (b := -c * (1 + m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2))
      (ι := m * Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)))
      (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) (α := 2 * m ^ 2) (β := -(1 + m ^ 2)) ht hc
      (contDiff_jacobiSnExt m).contDiffAt (by rw [deriv_deriv_jacobiSnExt m]; ring) (by ring)
      (by rw [mul_pow, Real.sq_sqrt (neg_two_wave_div_nonneg hac ℓ₁ ℓ₂)]; field_simp [ha]; ring))
  simp only [polarWave_def]
  rw [show (u ^ 2 + v ^ 2) / (4 * c * τ) + c * (1 + m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / τ =
    (u ^ 2 + v ^ 2) / (4 * c * τ) - (-c * (1 + m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2)) / τ by ring]
  push_cast; ring

/-- Spherical quadratic-phase Jacobi `\mathrm{cn}` wave solving the two-dimensional cubic nonlinear
Schrödinger equation for `0 < a * c`, `t \ne 0`, and arbitrary real modulus `m`. -/
theorem solvesNLSAt_thm25_cn {a c t : ℝ} (hac : 0 < a * c) (ht : t ≠ 0)
    (ℓ₁ ℓ₂ ℓ₃ m x y : ℝ) :
    SolvesNLSAt a c
      (fun t x y ↦
        (m : ℂ) * (Real.sqrt (2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a) : ℂ) * (1 / (t : ℂ)) *
          (TauCeti.Real.jacobiCnExt m ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) : ℂ) *
          Complex.exp
            ((((x ^ 2 + y ^ 2) / (4 * c * t) -
              c * (2 * m ^ 2 - 1) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      t x y := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne'
  have hc : c ≠ 0 := right_ne_zero_of_mul hac.ne'
  refine solvesNLSAt_congr_forall' (fun τ u v ↦ ?_)
    (solvesNLSAt_spherical_wave_profile (a := a) (c := c)
      (b := c * (2 * m ^ 2 - 1) * (ℓ₁ ^ 2 + ℓ₂ ^ 2))
      (ι := m * Real.sqrt (2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a))
      (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) (α := -2 * m ^ 2) (β := 2 * m ^ 2 - 1) ht hc
      (contDiff_jacobiCnExt m).contDiffAt (deriv_deriv_jacobiCnExt m _) (by ring)
      (by rw [mul_pow, Real.sq_sqrt (two_wave_div_nonneg hac ℓ₁ ℓ₂)]; field_simp [ha]; ring))
  simp only [polarWave_def]; push_cast; ring

/-- Spherical quadratic-phase Jacobi `\mathrm{dn}` wave solving the two-dimensional cubic nonlinear
Schrödinger equation for `0 < a * c`, `t \ne 0`, and arbitrary real modulus `m`. -/
theorem solvesNLSAt_thm25_dn {a c t : ℝ} (hac : 0 < a * c) (ht : t ≠ 0)
    (ℓ₁ ℓ₂ ℓ₃ m x y : ℝ) :
    SolvesNLSAt a c
      (fun t x y ↦
        (Real.sqrt (2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a) : ℂ) * (1 / (t : ℂ)) *
          (TauCeti.Real.jacobiDnExt m ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) : ℂ) *
          Complex.exp
            ((((x ^ 2 + y ^ 2) / (4 * c * t) -
              c * (2 - m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / t : ℝ) : ℂ) * I))
      t x y := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac.ne'
  have hc : c ≠ 0 := right_ne_zero_of_mul hac.ne'
  refine solvesNLSAt_congr_forall' (fun τ u v ↦ ?_)
    (solvesNLSAt_spherical_wave_profile (a := a) (c := c)
      (b := c * (2 - m ^ 2) * (ℓ₁ ^ 2 + ℓ₂ ^ 2))
      (ι := Real.sqrt (2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a))
      (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ℓ₃ := ℓ₃) (α := -2) (β := 2 - m ^ 2) ht hc
      (contDiff_jacobiDnExt m).contDiffAt (deriv_deriv_jacobiDnExt m _) (by ring)
      (by rw [Real.sq_sqrt (two_wave_div_nonneg hac ℓ₁ ℓ₂)]; field_simp [ha]; ring))
  simp only [polarWave_def]; push_cast; ring

/-- Galilean-boosted spherical rational wave with repaired `-(d_1^2 + d_3^2) t` phase term solving
the two-dimensional cubic nonlinear Schrödinger equation when `a * c < 0`, `t \ne 0`, and
`\ell_1 (x - d_1 t + d_2) + \ell_2 (y - d_3 t + d_4) + \ell_3 t \ne 0`. -/
theorem solvesNLSAt_rem26_boosted {a c ℓ₁ ℓ₂ ℓ₃ d₁ d₂ d₃ d₄ t x y : ℝ}
    (hac : a * c < 0) (ht : t ≠ 0)
    (hden : ℓ₁ * (x - d₁ * t + d₂) + ℓ₂ * (y - d₃ * t + d₄) + ℓ₃ * t ≠ 0) :
    SolvesNLSAt a c
      (fun t x y ↦
        Complex.exp ((((2 * (d₁ * x + d₃ * y) - (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c) : ℝ) : ℂ) * I) *
          (Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)) : ℂ) /
          ((ℓ₁ * (x - d₁ * t + d₂) + ℓ₂ * (y - d₃ * t + d₄) + ℓ₃ * t : ℝ) : ℂ) *
          Complex.exp
            (((((x - d₁ * t + d₂) ^ 2 + (y - d₃ * t + d₄) ^ 2) / (4 * c * t) : ℝ) : ℂ) * I))
      t x y :=
  solvesNLSAt_congr_forall' (fun _ _ _ ↦ by simp [symmetryT2_def, div_eq_mul_inv]; ring)
    (solvesNLSAt_symmetryT2 (right_ne_zero_of_mul hac.ne) (solvesNLSAt_thm25_rational hac ht hden))

/-- Concrete intended-domain counterexample refuting the literal `+(d_1^2 + d_3^2) t` phase term in
the Galilean-boosted spherical rational wave formula. -/
theorem not_solvesNLSAt_rem26_printed :
    let a : ℝ := -2; let c : ℝ := 1; let ℓ₁ : ℝ := 1; let ℓ₂ : ℝ := 0; let ℓ₃ : ℝ := 0
    let d₁ : ℝ := 1; let d₂ : ℝ := 0; let d₃ : ℝ := 0; let d₄ : ℝ := 0
    a * c < 0 ∧ (ℓ₁, ℓ₂) ≠ (0, 0) ∧ (1 : ℝ) ≠ 0 ∧
      ℓ₁ * (2 - d₁ * 1 + d₂) + ℓ₂ * (0 - d₃ * 1 + d₄) + ℓ₃ * 1 ≠ 0 ∧
      ¬ SolvesNLSAt a c (fun t x y ↦
        Complex.exp ((((2 * (d₁ * x + d₃ * y) + (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c) : ℝ) : ℂ) * I) *
          (Real.sqrt (-(2 * c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) / a)) : ℂ) /
          ((ℓ₁ * (x - d₁ * t + d₂) + ℓ₂ * (y - d₃ * t + d₄) + ℓ₃ * t : ℝ) : ℂ) *
          Complex.exp
            (((((x - d₁ * t + d₂) ^ 2 + (y - d₃ * t + d₄) ^ 2) / (4 * c * t) : ℝ) : ℂ) * I))
        1 2 0 := by
  dsimp only
  have hac : (-2 : ℝ) * 1 < 0 := by norm_num
  have hden : 1 * (2 - 1 * (1 : ℝ) + 0) + 0 * (0 - 0 * 1 + 0) + 0 * 1 ≠ 0 := by norm_num
  refine ⟨hac, by simp, one_ne_zero, hden, mt (solvesNLSAt_congr_forall' fun τ u v ↦ ?_)
    (not_solvesNLSAt_exp_time_mul' (ω := 1 / 2)
      (solvesNLSAt_rem26_boosted hac one_ne_zero hden) (by norm_num) (by
        have hpos : (0 : ℝ) < -(2 * 1 * (1 ^ 2 + 0 ^ 2) / -2) := by norm_num
        have hrt : (Real.sqrt (-(2 * 1 * (1 ^ 2 + 0 ^ 2) / -2)) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
        have hdenC : ((1 * (2 - 1 * (1 : ℝ) + 0) + 0 * (0 - 0 * 1 + 0) + 0 * 1 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hden
        exact mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hrt) hdenC)
          (Complex.exp_ne_zero _)))⟩
  rw [show Complex.exp ((((2 * (1 * u + 0 * v) + (1 ^ 2 + 0 ^ 2) * τ) / (4 * 1) : ℝ) : ℂ) * I) =
      Complex.exp ((((1 / 2 : ℝ) * τ : ℝ) : ℂ) * I) *
        Complex.exp ((((2 * (1 * u + 0 * v) - (1 ^ 2 + 0 ^ 2) * τ) / (4 * 1) : ℝ) : ℂ) * I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

/-- Non-vacuity witness exhibiting smooth classical solutions with strictly nonzero wave values
across the stationary, cylindrical, anisotropic, and spherical solution families of the
two-dimensional cubic nonlinear Schrödinger equation. -/
theorem exists_singleNLS_nontrivial_solutions :
    (∃ ψ : ℝ → ℝ → ℝ → ℂ, SolvesNLSAt 2 1 ψ 1 0 0 ∧ ψ 1 0 0 ≠ 0) ∧
      (∃ ψ : ℝ → ℝ → ℝ → ℂ, SolvesNLSAt 1 1 ψ 2 1 1 ∧ ψ 2 1 1 ≠ 0) ∧
      (∃ ψ : ℝ → ℝ → ℝ → ℂ, SolvesNLSAt (-2) 1 ψ 1 2 0 ∧ ψ 1 2 0 ≠ 0) ∧
      (∃ ψ : ℝ → ℝ → ℝ → ℂ, SolvesNLSAt 2 1 ψ 1 0 0 ∧ ψ 1 0 0 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨_, solvesNLSAt_thm21_cn (a := 2) (c := 1) (by norm_num) (1 / 2) 1 0 0, ?_⟩
    simp
  · refine ⟨_, solvesNLSAt_thm23_anisotropic (c := 1) (d := 1) (t := 2)
      one_ne_zero one_ne_zero (by norm_num) (by norm_num) 1 1 1 1, ?_⟩
    have hcp1 : ((2 : ℂ)) ^ (-(1 : ℂ) * (1 : ℂ) ^ 2 * I / (1 : ℂ) - 1 / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
    have hcp2 : ((2 : ℂ) - (1 : ℂ)) ^ ((1 : ℂ) * (1 : ℂ) ^ 2 * I / (1 : ℂ) - 1 / 2) ≠ 0 := by
      rw [show ((2 : ℂ) - 1) = 1 by ring, Complex.one_cpow]; exact one_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero hcp1) hcp2) (Complex.exp_ne_zero _)
  · refine ⟨_, solvesNLSAt_thm25_rational (a := -2) (c := 1) (ℓ₁ := 1) (ℓ₂ := 0) (ℓ₃ := 0)
      (t := 1) (x := 2) (y := 0) (by norm_num) one_ne_zero (by norm_num), ?_⟩
    have hrt : (Real.sqrt (-(2 * 1 * (1 ^ 2 + 0 ^ 2) / -2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) hrt) (Complex.exp_ne_zero _)
  · refine ⟨_, solvesNLSAt_thm25_dn (a := 2) (c := 1) (t := 1) (by norm_num) one_ne_zero
      1 0 0 (1 / 2) 0 0, ?_⟩
    simp

end SphericalSolutions

end Papers.arxiv_0806_4929
