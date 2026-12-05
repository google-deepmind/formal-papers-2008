module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoping Xu, "Quadratic-Argument Approach
   to Nonlinear Schrodinger Equation and Coupled Ones", arXiv:0806.4929 (v1),
   https://arxiv.org/abs/0806.4929v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0806_4929.Defs
public import Papers.arxiv_0806_4929.SpecialFunctions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polar Wave Reductions, Stationary Profiles, and Spherical Lens Similarity Engines

This module establishes the polar amplitude-phase calculus and PDE equivalence theorems, stationary
profile reductions, and spherical lens similarity reductions for the single and coupled
two-dimensional cubic nonlinear Schrödinger equations in Xiaoping Xu, `arXiv:0806.4929v1`.
Special-function cubic ODEs, separatrix limits, and shifted inverse-distance Laplacian identities
are re-exported from `Papers.arxiv_0806_4929.SpecialFunctions`.

## Main declarations

* `contDiffAt_polarWave`, `partialT_polarWave`, `partialX_polarWave`, `partialY_polarWave`,
  `partialXX_polarWave`, `partialYY_polarWave`, `transverseLaplacian_polarWave`: `C^2` regularity
  and coordinate derivatives of `polarWave`.
* `polarTransport`, `polarDispersionSingle`, `polarDispersionCoupled`, `polarDispersionCoupled2`,
  `nlsResidual_polarWave`, `solvesNLSAt_polarWave_iff`, `coupledResidual1_polarWave`,
  `coupledResidual2_polarWave`, `solvesCoupledNLSAt_polarWave_iff`: real transport-dispersion
  equivalences for single and coupled equations.
* `solvesNLSAt_stationary_2d`, `solvesNLSAt_stationary_profile`, `solvesCoupledNLSAt_stationary_2d`,
  `solvesCoupledNLSAt_stationary_profile`: stationary profile reduction engines.
* `solvesNLSAt_spherical_similarity`, `solvesCoupledNLSAt_spherical_similarity`,
  `solvesNLSAt_spherical_wave_profile`, `solvesCoupledNLSAt_spherical_two_wave_profiles`,
  `solvesCoupledNLSAt_spherical_wave_profile`: spherical lens similarity and wave-profile engines.

## Source correspondence

* `main.tex` (`arXiv:0806.4929v1`): Section 2, eqs. `(2.1)`–`(2.8)`
  (lines 221–258) and `(2.44)`–`(2.51)` (lines 381–407); Section 3, eqs. `(3.1)`–`(3.15)`
  (lines 471–530) and `(3.74)`–`(3.83)` (lines 776–815).

## Formalization notes

No statement discrepancies occur in the polar and lens reduction identities of this module; see
`Papers.arxiv_0806_4929.SpecialFunctions` and `Papers/arxiv_0806_4929/README.md`
(`## Formalization Notes`) for eq. `(2.14)`.
-/

public section

namespace Papers.arxiv_0806_4929

open Complex Filter
open scoped Topology

section PolarDecomposition

private lemma hasDerivAt_polar1D {g h : ℝ → ℝ} {s : ℝ}
    (hg : DifferentiableAt ℝ g s) (hh : DifferentiableAt ℝ h s) :
    HasDerivAt (fun u ↦ (g u : ℂ) * Complex.exp ((h u : ℂ) * I))
      ((((deriv g s : ℝ) : ℂ) + I * (g s : ℂ) * ((deriv h s : ℝ) : ℂ)) *
        Complex.exp ((h s : ℂ) * I)) s :=
  ((hg.hasDerivAt.ofReal_comp).mul ((hh.hasDerivAt.ofReal_comp.mul_const I).cexp)).congr_deriv
    (by ring)

private lemma deriv_deriv_polar1D {g h : ℝ → ℝ} {s : ℝ}
    (hg : ContDiffAt ℝ 2 g s) (hh : ContDiffAt ℝ 2 h s) :
    deriv (deriv (fun u ↦ (g u : ℂ) * Complex.exp ((h u : ℂ) * I))) s =
      (((deriv (deriv g) s - g s * deriv h s ^ 2 : ℝ) : ℂ) +
        I * ((2 * deriv g s * deriv h s + g s * deriv (deriv h) s : ℝ) : ℂ)) *
        Complex.exp ((h s : ℂ) * I) := by
  have hg_ev := (hg.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have hh_ev := (hh.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have hd1 : deriv (fun u ↦ (g u : ℂ) * Complex.exp ((h u : ℂ) * I)) =ᶠ[𝓝 s]
      fun u ↦ ((((deriv g u : ℝ) : ℂ) + I * (g u : ℂ) * ((deriv h u : ℝ) : ℂ)) *
        Complex.exp ((h u : ℂ) * I)) := by
    filter_upwards [hg_ev, hh_ev] with u hgu hhu; exact (hasDerivAt_polar1D hgu hhu).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  have hg' := ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hh' := ((hh.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hA := hg'.ofReal_comp.add
    (((hg.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp.const_mul I).mul hh'.ofReal_comp)
  have hB := (((hh.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp).mul_const I).cexp
  refine ((hA.mul hB).congr_deriv ?_).deriv
  simp only [Pi.add_apply, Pi.mul_apply]; push_cast
  linear_combination (g s : ℂ) * ((deriv h s : ℝ) : ℂ) ^ 2 * Complex.exp ((h s : ℂ) * I) * I_sq

/-- If real amplitude `\xi` and real phase `\phi` are `C^2` at `(t, x, y)`, then
`polarWave \xi \phi` is `C^2` over `ℝ` at `(t, x, y)`. -/
theorem contDiffAt_polarWave {ξ φ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y)) (hφ : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y)) :
    ContDiffAt ℝ 2 (uncurry3 (polarWave ξ φ)) (t, x, y) := by
  have hξC : ContDiffAt ℝ 2 (fun p ↦ ((uncurry3 ξ p : ℝ) : ℂ)) (t, x, y) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (t, x, y) hξ
  have hφC : ContDiffAt ℝ 2 (fun p ↦ ((uncurry3 φ p : ℝ) : ℂ) * I) (t, x, y) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (t, x, y) hφ).mul (contDiffAt_const (c := I))
  exact (hξC.mul hφC.cexp).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ polarWave_def ξ φ p.1 p.2.1 p.2.2)

/-- First propagation derivative `\psi_t = (\xi_t + i \xi \phi_t) e^{i \phi}` of a polar wave. -/
theorem partialT_polarWave {ξ φ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : DifferentiableAt ℝ (uncurry3 ξ) (t, x, y))
    (hφ : DifferentiableAt ℝ (uncurry3 φ) (t, x, y)) :
    partialT (polarWave ξ φ) t x y =
      (((partialT ξ t x y : ℝ) : ℂ) + I * (ξ t x y : ℂ) * ((partialT φ t x y : ℝ) : ℂ)) *
        Complex.exp ((φ t x y : ℂ) * I) := by
  rw [partialT_def, partialT_def, partialT_def]; simp_rw [polarWave_def]
  exact (hasDerivAt_polar1D
    (DifferentiableAt.comp (g := uncurry3 ξ) (f := fun τ : ℝ ↦ (τ, x, y)) t hξ (by fun_prop))
    (DifferentiableAt.comp (g := uncurry3 φ) (f := fun τ : ℝ ↦ (τ, x, y)) t hφ
      (by fun_prop))).deriv

/-- First `x`-derivative `\psi_x = (\xi_x + i \xi \phi_x) e^{i \phi}` of a polar wave. -/
theorem partialX_polarWave {ξ φ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : DifferentiableAt ℝ (uncurry3 ξ) (t, x, y))
    (hφ : DifferentiableAt ℝ (uncurry3 φ) (t, x, y)) :
    partialX (polarWave ξ φ) t x y =
      (((partialX ξ t x y : ℝ) : ℂ) + I * (ξ t x y : ℂ) * ((partialX φ t x y : ℝ) : ℂ)) *
        Complex.exp ((φ t x y : ℂ) * I) := by
  rw [partialX_def, partialX_def, partialX_def]; simp_rw [polarWave_def]
  exact (hasDerivAt_polar1D
    (DifferentiableAt.comp (g := uncurry3 ξ) (f := fun u : ℝ ↦ (t, u, y)) x hξ (by fun_prop))
    (DifferentiableAt.comp (g := uncurry3 φ) (f := fun u : ℝ ↦ (t, u, y)) x hφ
      (by fun_prop))).deriv

/-- First `y`-derivative `\psi_y = (\xi_y + i \xi \phi_y) e^{i \phi}` of a polar wave. -/
theorem partialY_polarWave {ξ φ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : DifferentiableAt ℝ (uncurry3 ξ) (t, x, y))
    (hφ : DifferentiableAt ℝ (uncurry3 φ) (t, x, y)) :
    partialY (polarWave ξ φ) t x y =
      (((partialY ξ t x y : ℝ) : ℂ) + I * (ξ t x y : ℂ) * ((partialY φ t x y : ℝ) : ℂ)) *
        Complex.exp ((φ t x y : ℂ) * I) := by
  rw [partialY_def, partialY_def, partialY_def]; simp_rw [polarWave_def]
  exact (hasDerivAt_polar1D
    (DifferentiableAt.comp (g := uncurry3 ξ) (f := fun v : ℝ ↦ (t, x, v)) y hξ (by fun_prop))
    (DifferentiableAt.comp (g := uncurry3 φ) (f := fun v : ℝ ↦ (t, x, v)) y hφ
      (by fun_prop))).deriv

/-- Second `x`-derivative `\psi_{xx} = (\xi_{xx} - \xi \phi_x^2 + i (2 \xi_x \phi_x +
\xi \phi_{xx})) e^{i \phi}` of a `C^2` polar wave. -/
theorem partialXX_polarWave {ξ φ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y)) (hφ : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y)) :
    partialXX (polarWave ξ φ) t x y =
      (((partialXX ξ t x y - ξ t x y * partialX φ t x y ^ 2 : ℝ) : ℂ) +
        I * ((2 * partialX ξ t x y * partialX φ t x y + ξ t x y * partialXX φ t x y : ℝ) : ℂ)) *
        Complex.exp ((φ t x y : ℂ) * I) := by
  simp_rw [partialXX_def, partialX_def, polarWave_def]
  exact deriv_deriv_polar1D
    (ContDiffAt.comp (g := uncurry3 ξ) (f := fun u : ℝ ↦ (t, u, y)) x hξ (by fun_prop))
    (ContDiffAt.comp (g := uncurry3 φ) (f := fun u : ℝ ↦ (t, u, y)) x hφ (by fun_prop))

/-- Second `y`-derivative `\psi_{yy} = (\xi_{yy} - \xi \phi_y^2 + i (2 \xi_y \phi_y +
\xi \phi_{yy})) e^{i \phi}` of a `C^2` polar wave. -/
theorem partialYY_polarWave {ξ φ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y)) (hφ : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y)) :
    partialYY (polarWave ξ φ) t x y =
      (((partialYY ξ t x y - ξ t x y * partialY φ t x y ^ 2 : ℝ) : ℂ) +
        I * ((2 * partialY ξ t x y * partialY φ t x y + ξ t x y * partialYY φ t x y : ℝ) : ℂ)) *
        Complex.exp ((φ t x y : ℂ) * I) := by
  simp_rw [partialYY_def, partialY_def, polarWave_def]
  exact deriv_deriv_polar1D
    (ContDiffAt.comp (g := uncurry3 ξ) (f := fun v : ℝ ↦ (t, x, v)) y hξ (by fun_prop))
    (ContDiffAt.comp (g := uncurry3 φ) (f := fun v : ℝ ↦ (t, x, v)) y hφ (by fun_prop))

/-- Transverse Laplacian of a `C^2` polar wave decomposed into real and imaginary parts. -/
theorem transverseLaplacian_polarWave {ξ φ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y)) (hφ : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y)) :
    transverseLaplacian (polarWave ξ φ) t x y =
      (((transverseLaplacian ξ t x y -
          ξ t x y * (partialX φ t x y ^ 2 + partialY φ t x y ^ 2) : ℝ) : ℂ) +
        I * ((2 * partialX ξ t x y * partialX φ t x y + 2 * partialY ξ t x y * partialY φ t x y +
          ξ t x y * transverseLaplacian φ t x y : ℝ) : ℂ)) * Complex.exp ((φ t x y : ℂ) * I) := by
  rw [transverseLaplacian_def, partialXX_polarWave hξ hφ, partialYY_polarWave hξ hφ,
    transverseLaplacian_def, transverseLaplacian_def]; push_cast; ring

/-- Real amplitude-transport residual `\xi_t + c (2 \xi_x \phi_x + 2 \xi_y \phi_y +
\xi (\phi_{xx} + \phi_{yy}))` associated with a polar wave. -/
noncomputable def polarTransport (c : ℝ) (ξ φ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  partialT ξ t x y + c * (2 * partialX ξ t x y * partialX φ t x y +
    2 * partialY ξ t x y * partialY φ t x y + ξ t x y * transverseLaplacian φ t x y)

/-- Definitional unfolding of `polarTransport`. -/
theorem polarTransport_def (c : ℝ) (ξ φ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    polarTransport c ξ φ t x y = partialT ξ t x y + c * (2 * partialX ξ t x y * partialX φ t x y +
      2 * partialY ξ t x y * partialY φ t x y + ξ t x y * transverseLaplacian φ t x y) := by rfl

/-- Real dispersion-nonlinearity residual `-\xi (\phi_t + c (\phi_x^2 + \phi_y^2)) +
c (\xi_{xx} + \xi_{yy}) + a \xi^3` for the single cubic nonlinear Schrödinger equation. -/
noncomputable def polarDispersionSingle (a c : ℝ) (ξ φ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  -ξ t x y * (partialT φ t x y + c * (partialX φ t x y ^ 2 + partialY φ t x y ^ 2)) +
    c * transverseLaplacian ξ t x y + a * ξ t x y ^ 3

/-- Definitional unfolding of `polarDispersionSingle`. -/
theorem polarDispersionSingle_def (a c : ℝ) (ξ φ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    polarDispersionSingle a c ξ φ t x y =
      -ξ t x y * (partialT φ t x y + c * (partialX φ t x y ^ 2 + partialY φ t x y ^ 2)) +
        c * transverseLaplacian ξ t x y + a * ξ t x y ^ 3 := by rfl

/-- Real dispersion-nonlinearity residual `-\xi (\phi_t + c_1 (\phi_x^2 + \phi_y^2)) +
c_1 (\xi_{xx} + \xi_{yy}) + (a_1 \xi^2 + b_1 \eta^2) \xi` for the first coupled equation. -/
noncomputable def polarDispersionCoupled (a₁ b₁ c₁ : ℝ)
    (ξ φ η : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  -ξ t x y * (partialT φ t x y + c₁ * (partialX φ t x y ^ 2 + partialY φ t x y ^ 2)) +
    c₁ * transverseLaplacian ξ t x y + (a₁ * ξ t x y ^ 2 + b₁ * η t x y ^ 2) * ξ t x y

/-- Definitional unfolding of `polarDispersionCoupled`. -/
theorem polarDispersionCoupled_def (a₁ b₁ c₁ : ℝ) (ξ φ η : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    polarDispersionCoupled a₁ b₁ c₁ ξ φ η t x y =
      -ξ t x y * (partialT φ t x y + c₁ * (partialX φ t x y ^ 2 + partialY φ t x y ^ 2)) +
        c₁ * transverseLaplacian ξ t x y + (a₁ * ξ t x y ^ 2 + b₁ * η t x y ^ 2) * ξ t x y := by rfl

/-- Real dispersion-nonlinearity residual `-\eta (\mu_t + c_2 (\mu_x^2 + \mu_y^2)) +
c_2 (\eta_{xx} + \eta_{yy}) + (a_2 \xi^2 + b_2 \eta^2) \eta` for the second coupled equation. -/
noncomputable def polarDispersionCoupled2 (a₂ b₂ c₂ : ℝ)
    (ξ η μ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  -η t x y * (partialT μ t x y + c₂ * (partialX μ t x y ^ 2 + partialY μ t x y ^ 2)) +
    c₂ * transverseLaplacian η t x y + (a₂ * ξ t x y ^ 2 + b₂ * η t x y ^ 2) * η t x y

/-- Definitional unfolding of `polarDispersionCoupled2`. -/
theorem polarDispersionCoupled2_def (a₂ b₂ c₂ : ℝ) (ξ η μ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    polarDispersionCoupled2 a₂ b₂ c₂ ξ η μ t x y =
      -η t x y * (partialT μ t x y + c₂ * (partialX μ t x y ^ 2 + partialY μ t x y ^ 2)) +
        c₂ * transverseLaplacian η t x y + (a₂ * ξ t x y ^ 2 + b₂ * η t x y ^ 2) * η t x y := by rfl

/-- Component-swap identity relating `polarDispersionCoupled2` to `polarDispersionCoupled`. -/
theorem polarDispersionCoupled2_eq (a₂ b₂ c₂ : ℝ) (ξ η μ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    polarDispersionCoupled2 a₂ b₂ c₂ ξ η μ t x y = polarDispersionCoupled b₂ a₂ c₂ η μ ξ t x y := by
  rw [polarDispersionCoupled2_def, polarDispersionCoupled_def]; ring

private lemma real_add_I_mul_exp_eq_zero_iff (R T θ : ℝ) :
    ((R : ℂ) + I * (T : ℂ)) * Complex.exp ((θ : ℂ) * I) = 0 ↔ T = 0 ∧ R = 0 := by
  rw [mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), Complex.ext_iff]; simp [and_comm]

/-- Decomposition of `nlsResidual` on a `C^2` polar wave into dispersion and transport parts. -/
theorem nlsResidual_polarWave {a c : ℝ} {ξ φ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y)) (hφ : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y)) :
    nlsResidual a c (polarWave ξ φ) t x y =
      ((polarDispersionSingle a c ξ φ t x y : ℂ) + I * (polarTransport c ξ φ t x y : ℂ)) *
        Complex.exp ((φ t x y : ℂ) * I) := by
  rw [nlsResidual_def,
    partialT_polarWave (hξ.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num)),
    transverseLaplacian_polarWave hξ hφ, norm_polarWave_sq, polarWave_def,
    polarDispersionSingle_def, polarTransport_def]; push_cast
  linear_combination (ξ t x y : ℂ) * ((partialT φ t x y : ℝ) : ℂ) *
    Complex.exp ((φ t x y : ℂ) * I) * I_sq

/-- `polarWave \xi \phi` with `C^2` real amplitude and phase solves the single equation at
`(t, x, y)` if and only if both `polarTransport` and `polarDispersionSingle` vanish there. -/
theorem solvesNLSAt_polarWave_iff {a c : ℝ} {ξ φ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y)) (hφ : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y)) :
    SolvesNLSAt a c (polarWave ξ φ) t x y ↔
      polarTransport c ξ φ t x y = 0 ∧ polarDispersionSingle a c ξ φ t x y = 0 := by
  rw [solvesNLSAt_iff, and_iff_right (contDiffAt_polarWave hξ hφ), nlsResidual_polarWave hξ hφ,
    real_add_I_mul_exp_eq_zero_iff]

/-- Decomposition of `coupledResidual1` on `C^2` polar waves. -/
theorem coupledResidual1_polarWave {a₁ b₁ c₁ : ℝ} {ξ φ η μ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y)) (hφ : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y)) :
    coupledResidual1 a₁ b₁ c₁ (polarWave ξ φ) (polarWave η μ) t x y =
      ((polarDispersionCoupled a₁ b₁ c₁ ξ φ η t x y : ℂ) +
        I * (polarTransport c₁ ξ φ t x y : ℂ)) * Complex.exp ((φ t x y : ℂ) * I) := by
  rw [coupledResidual1_def,
    partialT_polarWave (hξ.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num)),
    transverseLaplacian_polarWave hξ hφ, norm_polarWave_sq, norm_polarWave_sq, polarWave_def,
    polarDispersionCoupled_def, polarTransport_def]; push_cast
  linear_combination (ξ t x y : ℂ) * ((partialT φ t x y : ℝ) : ℂ) *
    Complex.exp ((φ t x y : ℂ) * I) * I_sq

/-- Decomposition of `coupledResidual2` on `C^2` polar waves. -/
theorem coupledResidual2_polarWave {a₂ b₂ c₂ : ℝ} {ξ φ η μ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hη : ContDiffAt ℝ 2 (uncurry3 η) (t, x, y)) (hμ : ContDiffAt ℝ 2 (uncurry3 μ) (t, x, y)) :
    coupledResidual2 a₂ b₂ c₂ (polarWave ξ φ) (polarWave η μ) t x y =
      ((polarDispersionCoupled2 a₂ b₂ c₂ ξ η μ t x y : ℂ) +
        I * (polarTransport c₂ η μ t x y : ℂ)) * Complex.exp ((μ t x y : ℂ) * I) := by
  rw [coupledResidual2_def,
    partialT_polarWave (hη.differentiableAt (by norm_num)) (hμ.differentiableAt (by norm_num)),
    transverseLaplacian_polarWave hη hμ, norm_polarWave_sq, norm_polarWave_sq, polarWave_def,
    polarDispersionCoupled2_def, polarTransport_def]; push_cast
  linear_combination (η t x y : ℂ) * ((partialT μ t x y : ℝ) : ℂ) *
    Complex.exp ((μ t x y : ℂ) * I) * I_sq

/-- For `C^2` real amplitudes and phases, `(polarWave \xi \phi, polarWave \eta \mu)` solves the
coupled system at `(t, x, y)` if and only if both transport and both dispersion residuals vanish. -/
theorem solvesCoupledNLSAt_polarWave_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    {ξ φ η μ : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hξ : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y)) (hφ : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y))
    (hη : ContDiffAt ℝ 2 (uncurry3 η) (t, x, y)) (hμ : ContDiffAt ℝ 2 (uncurry3 μ) (t, x, y)) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ (polarWave ξ φ) (polarWave η μ) t x y ↔
      polarTransport c₁ ξ φ t x y = 0 ∧ polarDispersionCoupled a₁ b₁ c₁ ξ φ η t x y = 0 ∧
        polarTransport c₂ η μ t x y = 0 ∧ polarDispersionCoupled2 a₂ b₂ c₂ ξ η μ t x y = 0 := by
  rw [solvesCoupledNLSAt_iff, and_iff_right (contDiffAt_polarWave hξ hφ),
    and_iff_right (contDiffAt_polarWave hη hμ), coupledResidual1_polarWave hξ hφ,
    coupledResidual2_polarWave hη hμ, real_add_I_mul_exp_eq_zero_iff,
    real_add_I_mul_exp_eq_zero_iff, and_assoc]

end PolarDecomposition

section MasterPDEReductions

private lemma stationary_polar_calc {c k d : ℝ} {ζ : ℝ × ℝ → ℝ} {t x y : ℝ}
    (hζ : ContDiffAt ℝ 2 ζ (x, y)) :
    let ξ : ℝ → ℝ → ℝ → ℝ := fun _ u v ↦ ζ (u, v)
    let φ : ℝ → ℝ → ℝ → ℝ := fun τ _ _ ↦ k * τ + d
    ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y) ∧ ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y) ∧
      polarTransport c ξ φ t x y = 0 ∧
      partialT φ t x y + c * (partialX φ t x y ^ 2 + partialY φ t x y ^ 2) = k ∧
      transverseLaplacian ξ t x y = planarLaplacian ζ x y := by
  intro ξ φ
  refine ⟨hζ.comp (t, x, y) contDiffAt_snd, by rw [uncurry3_def]; fun_prop, ?_, ?_, ?_⟩
  · simp [ξ, φ, polarTransport_def, partialT_def, partialX_def, partialY_def,
      transverseLaplacian_def, partialXX_def, partialYY_def]
  · have hk : partialT φ t x y = k := by
      rw [partialT_def]
      exact ((((hasDerivAt_id t).const_mul k).add_const d).congr_deriv (by ring)).deriv
    rw [hk, partialX_def, partialY_def, deriv_const, deriv_const]; ring
  · simp [ξ, transverseLaplacian_def, partialXX_def, partialYY_def, partialX_def, partialY_def,
      planarLaplacian_def]

/-- Stationary two-dimensional profile reduction for the single equation with phase `b t + d`. -/
theorem solvesNLSAt_stationary_2d {a c b d : ℝ} {ζ : ℝ × ℝ → ℝ} {t x y : ℝ}
    (hζ : ContDiffAt ℝ 2 ζ (x, y))
    (hpde : -b * ζ (x, y) + c * planarLaplacian ζ x y + a * ζ (x, y) ^ 3 = 0) :
    SolvesNLSAt a c (polarWave (fun _ x y ↦ ζ (x, y)) (fun t _ _ ↦ b * t + d)) t x y := by
  obtain ⟨hξ, hφ, htr, heik, hlap⟩ := stationary_polar_calc (c := c) (k := b) (d := d) (t := t) hζ
  rw [solvesNLSAt_polarWave_iff hξ hφ]; refine ⟨htr, ?_⟩
  rw [polarDispersionSingle_def, heik, hlap]; linarith

/-- Stationary one-dimensional profile reduction for the single cubic nonlinear Schrödinger
equation under a cubic second-derivative ODE `F''(x) = \alpha F(x)^3 + \beta F(x)`. -/
theorem solvesNLSAt_stationary_profile {a c b d ι α β : ℝ} {F : ℝ → ℝ} {t x y : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hode : deriv (deriv F) x = α * F x ^ 3 + β * F x)
    (hb : -b + c * β = 0) (ha : c * α + a * ι ^ 2 = 0) :
    SolvesNLSAt a c (polarWave (fun _ x _ ↦ ι * F x) (fun t _ _ ↦ b * t + d)) t x y := by
  refine solvesNLSAt_stationary_2d (ζ := fun p : ℝ × ℝ ↦ ι * F p.1)
    (contDiffAt_const.mul (hF.comp (x, y) contDiffAt_fst)) ?_
  rw [planarLaplacian_def]; dsimp only
  rw [deriv_deriv_const_mul hF, show deriv (deriv fun _ : ℝ ↦ ι * F x) y = 0 by simp,
    add_zero, hode]; linear_combination (ι * F x) * hb + (ι * F x ^ 3) * ha

/-- Stationary two-dimensional profile reduction for the coupled system with phases `k₁ t, k₂ t`. -/
theorem solvesCoupledNLSAt_stationary_2d {a₁ b₁ c₁ a₂ b₂ c₂ k₁ k₂ : ℝ}
    {ζ₁ ζ₂ : ℝ × ℝ → ℝ} {t x y : ℝ}
    (hζ₁ : ContDiffAt ℝ 2 ζ₁ (x, y)) (hζ₂ : ContDiffAt ℝ 2 ζ₂ (x, y))
    (hpde₁ : -k₁ * ζ₁ (x, y) + c₁ * planarLaplacian ζ₁ x y +
      (a₁ * ζ₁ (x, y) ^ 2 + b₁ * ζ₂ (x, y) ^ 2) * ζ₁ (x, y) = 0)
    (hpde₂ : -k₂ * ζ₂ (x, y) + c₂ * planarLaplacian ζ₂ x y +
      (a₂ * ζ₁ (x, y) ^ 2 + b₂ * ζ₂ (x, y) ^ 2) * ζ₂ (x, y) = 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (polarWave (fun _ x y ↦ ζ₁ (x, y)) (fun t _ _ ↦ k₁ * t))
      (polarWave (fun _ x y ↦ ζ₂ (x, y)) (fun t _ _ ↦ k₂ * t)) t x y := by
  have h1 := stationary_polar_calc (c := c₁) (k := k₁) (d := 0) (t := t) hζ₁
  have h2 := stationary_polar_calc (c := c₂) (k := k₂) (d := 0) (t := t) hζ₂
  simp only [add_zero] at h1 h2
  obtain ⟨hξ, hφ, htr₁, heik₁, hlap₁⟩ := h1; obtain ⟨hη, hμ, htr₂, heik₂, hlap₂⟩ := h2
  rw [solvesCoupledNLSAt_polarWave_iff hξ hφ hη hμ]; refine ⟨htr₁, ?_, htr₂, ?_⟩
  · rw [polarDispersionCoupled_def, heik₁, hlap₁]; linarith
  · rw [polarDispersionCoupled2_def, heik₂, hlap₂]; linarith

/-- Stationary one-dimensional profile reduction for the coupled system under a shared cubic
second-derivative ODE `F''(x) = \alpha F(x)^3 + \beta F(x)`. -/
theorem solvesCoupledNLSAt_stationary_profile {a₁ b₁ c₁ a₂ b₂ c₂ k₁ k₂ ι₁ ι₂ α β : ℝ}
    {F : ℝ → ℝ} {t x y : ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hode : deriv (deriv F) x = α * F x ^ 3 + β * F x)
    (hk₁ : -k₁ + c₁ * β = 0) (ha₁ : c₁ * α + a₁ * ι₁ ^ 2 + b₁ * ι₂ ^ 2 = 0)
    (hk₂ : -k₂ + c₂ * β = 0) (ha₂ : c₂ * α + a₂ * ι₁ ^ 2 + b₂ * ι₂ ^ 2 = 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (polarWave (fun _ x _ ↦ ι₁ * F x) (fun t _ _ ↦ k₁ * t))
      (polarWave (fun _ x _ ↦ ι₂ * F x) (fun t _ _ ↦ k₂ * t)) t x y := by
  refine solvesCoupledNLSAt_stationary_2d
    (ζ₁ := fun p : ℝ × ℝ ↦ ι₁ * F p.1) (ζ₂ := fun p : ℝ × ℝ ↦ ι₂ * F p.1)
    (contDiffAt_const.mul (hF.comp (x, y) contDiffAt_fst))
    (contDiffAt_const.mul (hF.comp (x, y) contDiffAt_fst)) ?_ ?_
  · rw [planarLaplacian_def]; dsimp only
    rw [deriv_deriv_const_mul hF, show deriv (deriv fun _ : ℝ ↦ ι₁ * F x) y = 0 by simp,
      add_zero, hode]; linear_combination (ι₁ * F x) * hk₁ + (ι₁ * F x ^ 3) * ha₁
  · rw [planarLaplacian_def]; dsimp only
    rw [deriv_deriv_const_mul hF, show deriv (deriv fun _ : ℝ ↦ ι₂ * F x) y = 0 by simp,
      add_zero, hode]; linear_combination (ι₂ * F x) * hk₂ + (ι₂ * F x ^ 3) * ha₂

private lemma lens_amplitude_phase_calc {c b : ℝ} {ζ : ℝ × ℝ → ℝ} {t x y : ℝ}
    (ht : t ≠ 0) (hc : c ≠ 0) (hζ : ContDiffAt ℝ 2 ζ (x / t, y / t)) :
    let ξ : ℝ → ℝ → ℝ → ℝ := fun τ u v ↦ ζ (u / τ, v / τ) / τ
    let φ : ℝ → ℝ → ℝ → ℝ := fun τ u v ↦ (u ^ 2 + v ^ 2) / (4 * c * τ) - b / τ
    ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y) ∧ ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y) ∧
      polarTransport c ξ φ t x y = 0 ∧
      partialT φ t x y + c * (partialX φ t x y ^ 2 + partialY φ t x y ^ 2) = b / t ^ 2 ∧
      transverseLaplacian ξ t x y = planarLaplacian ζ (x / t) (y / t) / t ^ 3 := by
  intro ξ φ
  have h4ct : 4 * c * t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc) ht
  have hσ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ (p.2.1 / p.1, p.2.2 / p.1)) (t, x, y) :=
    (contDiffAt_snd.fst.div contDiffAt_fst ht).prodMk (contDiffAt_snd.snd.div contDiffAt_fst ht)
  have hξ_cd : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y) := (hζ.comp (t, x, y) hσ).div contDiffAt_fst ht
  have hφ_cd : ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y) :=
    (((contDiffAt_snd.fst.pow 2).add (contDiffAt_snd.snd.pow 2)).div
      ((contDiffAt_const (c := 4 * c)).mul contDiffAt_fst) h4ct).sub
      ((contDiffAt_const (c := b)).div contDiffAt_fst ht)
  have hφ_t : partialT φ t x y = -(x ^ 2 + y ^ 2) / (4 * c * t ^ 2) + b / t ^ 2 := by
    rw [partialT_def, show (fun τ ↦ φ τ x y) =
      fun τ ↦ ((x ^ 2 + y ^ 2) / (4 * c)) * τ⁻¹ - b * τ⁻¹ by ext τ; dsimp [φ]; ring]
    refine ((((hasDerivAt_inv ht).const_mul _).sub ((hasDerivAt_inv ht).const_mul b)).congr_deriv
      ?_).deriv; field_simp [hc, ht]; ring
  have hφ_x (u : ℝ) : partialX φ t u y = u / (2 * c * t) := by
    rw [partialX_def]; refine (((((hasDerivAt_pow 2 u).add_const (y ^ 2)).div_const
      (4 * c * t)).sub_const (b / t)).congr_deriv ?_).deriv; field_simp [hc, ht]; ring
  have hφ_y (v : ℝ) : partialY φ t x v = v / (2 * c * t) := by
    rw [partialY_def]; refine (((((hasDerivAt_pow 2 v).const_add (x ^ 2)).div_const
      (4 * c * t)).sub_const (b / t)).congr_deriv ?_).deriv; field_simp [hc, ht]; ring
  have hφ_lap : transverseLaplacian φ t x y = 1 / (c * t) := by
    rw [transverseLaplacian_def, partialXX_def, partialYY_def, funext hφ_x, funext hφ_y]
    simp_rw [div_eq_mul_inv, deriv_mul_const_field, deriv_id'']; field_simp [hc, ht]; ring
  have hζ_fd := (hζ.differentiableAt (by norm_num)).hasFDerivAt
  have hγt : HasDerivAt (fun τ : ℝ ↦ (x / τ, y / τ)) (-x / t ^ 2, -y / t ^ 2) t :=
    (((hasDerivAt_const t x).div (hasDerivAt_id t) ht).congr_deriv
      (by dsimp only [id_eq]; field_simp [ht]; ring)).prodMk
      (((hasDerivAt_const t y).div (hasDerivAt_id t) ht).congr_deriv
        (by dsimp only [id_eq]; field_simp [ht]; ring))
  have hdt_ζ : deriv (fun τ ↦ ζ (x / τ, y / τ)) t =
      fderiv ℝ ζ (x / t, y / t) (-x / t ^ 2, -y / t ^ 2) := (hζ_fd.comp_hasDerivAt t hγt).deriv
  have hdx_ζ : deriv (fun u ↦ ζ (u / t, y / t)) x = fderiv ℝ ζ (x / t, y / t) (1 / t, 0) :=
    (hζ_fd.comp_hasDerivAt x (((hasDerivAt_id x).div_const t).prodMk (hasDerivAt_const x _))).deriv
  have hdy_ζ : deriv (fun v ↦ ζ (x / t, v / t)) y = fderiv ℝ ζ (x / t, y / t) (0, 1 / t) :=
    (hζ_fd.comp_hasDerivAt y ((hasDerivAt_const y _).prodMk ((hasDerivAt_id y).div_const t))).deriv
  have hξ_t : partialT ξ t x y =
      (fderiv ℝ ζ (x / t, y / t) (-x / t ^ 2, -y / t ^ 2) * t - ζ (x / t, y / t)) / t ^ 2 := by
    have hdt_diff : DifferentiableAt ℝ (fun τ ↦ ζ (x / τ, y / τ)) t :=
      DifferentiableAt.comp (g := ζ) (f := fun τ : ℝ ↦ (x / τ, y / τ)) t
        hζ_fd.differentiableAt hγt.differentiableAt
    rw [partialT_def, show (fun τ ↦ ξ τ x y) = (fun τ ↦ ζ (x / τ, y / τ)) / id from rfl,
      deriv_div hdt_diff differentiableAt_id ht, hdt_ζ, deriv_id]; dsimp only [id_eq]; ring
  have hξ_x : partialX ξ t x y = fderiv ℝ ζ (x / t, y / t) (1 / t, 0) / t := by
    rw [partialX_def]; dsimp only [ξ]; rw [deriv_div_const, hdx_ζ]
  have hξ_y : partialY ξ t x y = fderiv ℝ ζ (x / t, y / t) (0, 1 / t) / t := by
    rw [partialY_def]; dsimp only [ξ]; rw [deriv_div_const, hdy_ζ]
  have htr : polarTransport c ξ φ t x y = 0 := by
    rw [polarTransport_def, hξ_t, hξ_x, hξ_y, hφ_x x, hφ_y y, hφ_lap]
    have hlin : fderiv ℝ ζ (x / t, y / t) (-x / t ^ 2, -y / t ^ 2) +
        (x / t) * fderiv ℝ ζ (x / t, y / t) (1 / t, 0) +
        (y / t) * fderiv ℝ ζ (x / t, y / t) (0, 1 / t) = 0 := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← ContinuousLinearMap.map_smul,
        ← ContinuousLinearMap.map_smul, ← map_add, ← map_add,
        show ((-x / t ^ 2, -y / t ^ 2) : ℝ × ℝ) + (x / t) • ((1 / t, 0) : ℝ × ℝ) +
          (y / t) • ((0, 1 / t) : ℝ × ℝ) = 0 by ext <;> simp <;> ring, map_zero]
    dsimp [ξ]; field_simp [hc, ht] at hlin ⊢; linarith
  have heik : partialT φ t x y + c * (partialX φ t x y ^ 2 + partialY φ t x y ^ 2) = b / t ^ 2 := by
    rw [hφ_t, hφ_x x, hφ_y y]; field_simp [hc, ht]; ring
  have hlap : transverseLaplacian ξ t x y = planarLaplacian ζ (x / t) (y / t) / t ^ 3 := by
    have hg1 : ContDiffAt ℝ 2 (fun s ↦ ζ (s, y / t)) (t⁻¹ * x + 0) := by
      rw [add_zero, inv_mul_eq_div]; exact hζ.comp (x / t) (contDiffAt_id.prodMk contDiffAt_const)
    have hg2 : ContDiffAt ℝ 2 (fun s ↦ ζ (x / t, s)) (t⁻¹ * y + 0) := by
      rw [add_zero, inv_mul_eq_div]; exact hζ.comp (y / t) (contDiffAt_const.prodMk contDiffAt_id)
    have hxx : partialXX ξ t x y = deriv (deriv (fun s ↦ ζ (s, y / t))) (x / t) / t ^ 3 := by
      rw [partialXX_def]; simp_rw [partialX_def, show (fun u ↦ ξ t u y) =
        fun u ↦ t⁻¹ * ζ (t⁻¹ * u + 0, y / t) by ext u; dsimp [ξ]; ring]
      rw [deriv_deriv_comp_affine (g := fun s ↦ ζ (s, y / t)) hg1, add_zero, inv_mul_eq_div]
      field_simp [ht]
    have hyy : partialYY ξ t x y = deriv (deriv (fun s ↦ ζ (x / t, s))) (y / t) / t ^ 3 := by
      rw [partialYY_def]; simp_rw [partialY_def, show (fun v ↦ ξ t x v) =
        fun v ↦ t⁻¹ * ζ (x / t, t⁻¹ * v + 0) by ext v; dsimp [ξ]; ring]
      rw [deriv_deriv_comp_affine (g := fun s ↦ ζ (x / t, s)) hg2, add_zero, inv_mul_eq_div]
      field_simp [ht]
    rw [transverseLaplacian_def, hxx, hyy, planarLaplacian_def, add_div]
  exact ⟨hξ_cd, hφ_cd, htr, heik, hlap⟩

/-- Spherical lens similarity reduction for the single cubic nonlinear Schrödinger equation. -/
theorem solvesNLSAt_spherical_similarity {a c b : ℝ} {ζ : ℝ × ℝ → ℝ} {t x y : ℝ}
    (ht : t ≠ 0) (hc : c ≠ 0) (hζ : ContDiffAt ℝ 2 ζ (x / t, y / t))
    (hpde : -b * ζ (x / t, y / t) + c * planarLaplacian ζ (x / t) (y / t) +
      a * ζ (x / t, y / t) ^ 3 = 0) :
    SolvesNLSAt a c (polarWave (fun t x y ↦ ζ (x / t, y / t) / t)
      (fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c * t) - b / t)) t x y := by
  obtain ⟨hξ, hφ, htr, heik, hlap⟩ := lens_amplitude_phase_calc (b := b) ht hc hζ
  rw [solvesNLSAt_polarWave_iff hξ hφ]; refine ⟨htr, ?_⟩
  rw [polarDispersionSingle_def, heik, hlap]; field_simp [ht]; linarith

/-- Spherical lens similarity reduction for the coupled cubic nonlinear Schrödinger system. -/
theorem solvesCoupledNLSAt_spherical_similarity {a₁ b₁ c₁ a₂ b₂ c₂ k₁ k₂ : ℝ}
    {ζ₁ ζ₂ : ℝ × ℝ → ℝ} {t x y : ℝ} (ht : t ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hζ₁ : ContDiffAt ℝ 2 ζ₁ (x / t, y / t)) (hζ₂ : ContDiffAt ℝ 2 ζ₂ (x / t, y / t))
    (hpde₁ : -k₁ * ζ₁ (x / t, y / t) + c₁ * planarLaplacian ζ₁ (x / t) (y / t) +
      (a₁ * ζ₁ (x / t, y / t) ^ 2 + b₁ * ζ₂ (x / t, y / t) ^ 2) * ζ₁ (x / t, y / t) = 0)
    (hpde₂ : -k₂ * ζ₂ (x / t, y / t) + c₂ * planarLaplacian ζ₂ (x / t) (y / t) +
      (a₂ * ζ₁ (x / t, y / t) ^ 2 + b₂ * ζ₂ (x / t, y / t) ^ 2) * ζ₂ (x / t, y / t) = 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (polarWave (fun t x y ↦ ζ₁ (x / t, y / t) / t)
        (fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₁ * t) - k₁ / t))
      (polarWave (fun t x y ↦ ζ₂ (x / t, y / t) / t)
        (fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₂ * t) - k₂ / t)) t x y := by
  obtain ⟨hξ, hφ, htr₁, heik₁, hlap₁⟩ := lens_amplitude_phase_calc (b := k₁) ht hc₁ hζ₁
  obtain ⟨hη, hμ, htr₂, heik₂, hlap₂⟩ := lens_amplitude_phase_calc (b := k₂) ht hc₂ hζ₂
  rw [solvesCoupledNLSAt_polarWave_iff hξ hφ hη hμ]; refine ⟨htr₁, ?_, htr₂, ?_⟩
  · rw [polarDispersionCoupled_def, heik₁, hlap₁]; field_simp [ht]; linarith
  · rw [polarDispersionCoupled2_def, heik₂, hlap₂]; field_simp [ht]; linarith

private lemma polarWave_affine_eventuallyEq (G : ℝ → ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℝ)
    (φ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) (ht : t ≠ 0) :
    uncurry3 (polarWave (fun τ u v ↦ G (ℓ₁ * (u / τ) + ℓ₂ * (v / τ) + ℓ₃) / τ) φ)
      =ᶠ[𝓝 (t, x, y)]
    uncurry3 (polarWave (fun τ u v ↦ G ((ℓ₁ * u + ℓ₂ * v + ℓ₃ * τ) / τ) / τ) φ) := by
  filter_upwards [continuousAt_fst.eventually_ne ht] with ⟨τ, u, v⟩ hp
  rw [uncurry3_apply, uncurry3_apply, polarWave_def, polarWave_def]; congr 1; congr 1
  rw [show ℓ₁ * (u / τ) + ℓ₂ * (v / τ) + ℓ₃ = (ℓ₁ * u + ℓ₂ * v + ℓ₃ * τ) / τ by field_simp [hp]]

/-- Spherical wave-profile single-equation reduction in the similarity wave variable. -/
theorem solvesNLSAt_spherical_wave_profile {a c b ι ℓ₁ ℓ₂ ℓ₃ α β : ℝ} {F : ℝ → ℝ} {t x y : ℝ}
    (ht : t ≠ 0) (hc : c ≠ 0) (hF : ContDiffAt ℝ 2 F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))
    (hode : deriv (deriv F) ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) =
      α * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 3 + β * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))
    (hb : -b + c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * β = 0) (ha : c * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * α + a * ι ^ 2 = 0) :
    SolvesNLSAt a c (polarWave (fun t x y ↦ ι * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t)
      (fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c * t) - b / t)) t x y := by
  have hω : ℓ₁ * (x / t) + ℓ₂ * (y / t) + ℓ₃ = (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t := by field_simp [ht]
  have hF' : ContDiffAt ℝ 2 F (ℓ₁ * (x / t) + ℓ₂ * (y / t) + ℓ₃) := hω.symm ▸ hF
  refine (solvesNLSAt_congr_nhds
    (polarWave_affine_eventuallyEq (fun s ↦ ι * F s) ℓ₁ ℓ₂ ℓ₃ _ t x y ht)).mp ?_
  refine solvesNLSAt_spherical_similarity (ζ := fun p : ℝ × ℝ ↦ ι * F (ℓ₁ * p.1 + ℓ₂ * p.2 + ℓ₃))
    ht hc (contDiffAt_const.mul (hF'.comp (x / t, y / t) (by fun_prop))) ?_
  rw [planarLaplacian_affine_profile (G := fun s ↦ ι * F s) (contDiffAt_const.mul hF'),
    deriv_deriv_const_mul hF', hω, hode]
  linear_combination (ι * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t)) * hb +
    (ι * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 3) * ha

/-- Spherical two-profile coupled reduction in the similarity wave variable. -/
theorem solvesCoupledNLSAt_spherical_two_wave_profiles
    {a₁ b₁ c₁ a₂ b₂ c₂ k₁ k₂ ℓ₁ ℓ₂ ℓ₃ : ℝ} {F₁ F₂ : ℝ → ℝ} {t x y : ℝ}
    (ht : t ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hF₁ : ContDiffAt ℝ 2 F₁ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))
    (hF₂ : ContDiffAt ℝ 2 F₂ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))
    (hpde₁ : -k₁ * F₁ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) +
      c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * deriv (deriv F₁) ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) +
      (a₁ * F₁ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 2 +
        b₁ * F₂ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 2) *
        F₁ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) = 0)
    (hpde₂ : -k₂ * F₂ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) +
      c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * deriv (deriv F₂) ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) +
      (a₂ * F₁ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 2 +
        b₂ * F₂ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 2) *
        F₂ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) = 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (polarWave (fun t x y ↦ F₁ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t)
        (fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₁ * t) - k₁ / t))
      (polarWave (fun t x y ↦ F₂ ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t)
        (fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₂ * t) - k₂ / t)) t x y := by
  have hω : ℓ₁ * (x / t) + ℓ₂ * (y / t) + ℓ₃ = (ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t := by field_simp [ht]
  refine (solvesCoupledNLSAt_congr_nhds (polarWave_affine_eventuallyEq F₁ ℓ₁ ℓ₂ ℓ₃ _ t x y ht)
    (polarWave_affine_eventuallyEq F₂ ℓ₁ ℓ₂ ℓ₃ _ t x y ht)).mp ?_
  refine solvesCoupledNLSAt_spherical_similarity
    (ζ₁ := fun p : ℝ × ℝ ↦ F₁ (ℓ₁ * p.1 + ℓ₂ * p.2 + ℓ₃))
    (ζ₂ := fun p : ℝ × ℝ ↦ F₂ (ℓ₁ * p.1 + ℓ₂ * p.2 + ℓ₃)) ht hc₁ hc₂
    ((hω.symm ▸ hF₁).comp (x / t, y / t) (by fun_prop))
    ((hω.symm ▸ hF₂).comp (x / t, y / t) (by fun_prop)) ?_ ?_
  · rw [planarLaplacian_affine_profile (hω.symm ▸ hF₁), hω]; linarith
  · rw [planarLaplacian_affine_profile (hω.symm ▸ hF₂), hω]; linarith

/-- Spherical wave-profile reduction for the coupled system under a shared cubic ODE. -/
theorem solvesCoupledNLSAt_spherical_wave_profile
    {a₁ b₁ c₁ a₂ b₂ c₂ k₁ k₂ ι₁ ι₂ ℓ₁ ℓ₂ ℓ₃ α β : ℝ} {F : ℝ → ℝ} {t x y : ℝ}
    (ht : t ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hF : ContDiffAt ℝ 2 F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))
    (hode : deriv (deriv F) ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) =
      α * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 3 + β * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t))
    (hk₁ : -k₁ + c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * β = 0)
    (ha₁ : c₁ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * α + a₁ * ι₁ ^ 2 + b₁ * ι₂ ^ 2 = 0)
    (hk₂ : -k₂ + c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * β = 0)
    (ha₂ : c₂ * (ℓ₁ ^ 2 + ℓ₂ ^ 2) * α + a₂ * ι₁ ^ 2 + b₂ * ι₂ ^ 2 = 0) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (polarWave (fun t x y ↦ ι₁ * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t)
        (fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₁ * t) - k₁ / t))
      (polarWave (fun t x y ↦ ι₂ * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) / t)
        (fun t x y ↦ (x ^ 2 + y ^ 2) / (4 * c₂ * t) - k₂ / t)) t x y := by
  refine solvesCoupledNLSAt_spherical_two_wave_profiles
    (F₁ := fun s ↦ ι₁ * F s) (F₂ := fun s ↦ ι₂ * F s) ht hc₁ hc₂
    (contDiffAt_const.mul hF) (contDiffAt_const.mul hF) ?_ ?_
  · rw [deriv_deriv_const_mul hF, hode]; linear_combination
      (ι₁ * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t)) * hk₁ +
      (ι₁ * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 3) * ha₁
  · rw [deriv_deriv_const_mul hF, hode]; linear_combination
      (ι₂ * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t)) * hk₂ +
      (ι₂ * F ((ℓ₁ * x + ℓ₂ * y + ℓ₃ * t) / t) ^ 3) * ha₂

end MasterPDEReductions

end Papers.arxiv_0806_4929
