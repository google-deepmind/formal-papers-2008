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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Point Symmetries and Invariance of the Single and Coupled Cubic NLS Equations

This module proves the Lie point-symmetry invariance theorems for the single and coupled
two-dimensional cubic nonlinear Schrödinger equations in Section 1 of Xiaoping Xu,
`arXiv:0806.4929v1`, together with smooth global counterexamples for two printed discrepancies.

## Main declarations

* `Papers.arxiv_0806_4929.solvesNLSAt_symmetryT1`,
  `Papers.arxiv_0806_4929.solvesCoupledNLSAt_coupledSymmetryT1`: parabolic dilation, spatial
  rotation, time shift, and constant phase invariance.
* `Papers.arxiv_0806_4929.solvesNLSAt_symmetryT2`,
  `Papers.arxiv_0806_4929.solvesCoupledNLSAt_coupledSymmetryT2`: Galilean boost and spatial
  translation invariance for nonzero dispersion coefficients.
* `Papers.arxiv_0806_4929.not_solvesCoupledNLSAt_coupledSymmetryT2Printed`: global plane-wave
  counterexample to the literal `+` phase sign in `coupledSymmetryT2PhiPrinted`.
* `Papers.arxiv_0806_4929.solvesCoupledNLSAt_swap`,
  `Papers.arxiv_0806_4929.not_solvesCoupledNLSAt_swap_printed`: repaired component-exchange
  symmetry `(a₁, b₁, c₁) ↔ (b₂, a₂, c₂)` and counterexample to `(a₁, b₁, c₁) ↔ (a₂, b₂, c₂)`.

## Source correspondence

* `main.tex` (`arXiv:0806.4929v1`):
  - Section 1, eq. `(1.4)` (lines 165–171): `solvesNLSAt_symmetryT1` (generalizing `d ≠ 0`).
  - Section 1, eq. `(1.5)` (lines 168–171): `solvesNLSAt_symmetryT2`.
  - Section 1, eqs. `(1.6)`–`(1.7)` (lines 185–190): `solvesCoupledNLSAt_coupledSymmetryT1`
    (generalizing `d ≠ 0`).
  - Section 1, eqs. `(1.8)`–`(1.9)` (lines 191–195): `solvesCoupledNLSAt_coupledSymmetryT2`,
    `not_solvesCoupledNLSAt_coupledSymmetryT2Printed`.
  - Section 1, eq. `(1.10)` (lines 198–199): `solvesCoupledNLSAt_swap`,
    `not_solvesCoupledNLSAt_swap_printed`.

## Formalization notes

1. In `main.tex` line 193, eq. `(1.9)` prints `+(d_1^2 + d_3^2) t` instead of `-(d_1^2 + d_3^2) t`
   in `T_2(\varphi)` (`not_solvesCoupledNLSAt_coupledSymmetryT2Printed`).
2. In `main.tex` lines 198–199, eq. `(1.10)` prints `(\psi, a_1, b_1, c_1) ↔ (\varphi, a_2, b_2,
   c_2)` instead of `(\psi, a_1, b_1, c_1) ↔ (\varphi, b_2, a_2, c_2)`
   (`not_solvesCoupledNLSAt_swap_printed`). See `Papers/arxiv_0806_4929/README.md`
   (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0806_4929

open Complex Filter

section PhaseAndAffineHelpers

private def swapXY (g : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ := g t y x

private theorem contDiffAt_swapXY {g : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hg : ContDiffAt ℝ 2 (uncurry3 g) (t, x, y)) :
    ContDiffAt ℝ 2 (uncurry3 (swapXY g)) (t, y, x) := by
  have hS : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ (p.1, (p.2.2, p.2.1))) := by fun_prop
  exact hg.comp (t, y, x) hS.contDiffAt

private theorem hasDerivAt_slice_x {g : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hg : DifferentiableAt ℝ (uncurry3 g) (t, x, y)) :
    HasDerivAt (fun ξ ↦ g t ξ y) (partialX g t x y) x := by
  have hemb : HasDerivAt (fun ξ : ℝ ↦ (t, (ξ, y))) (0, (1, 0)) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  rw [partialX_eq_fderiv hg]; exact hg.hasFDerivAt.comp_hasDerivAt x hemb

private theorem hasDerivAt_partialX_slice_x {g : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hg : ContDiffAt ℝ 2 (uncurry3 g) (t, x, y)) :
    HasDerivAt (fun ξ ↦ partialX g t ξ y) (partialXX g t x y) x := by
  have hdiff : ∀ᶠ p in nhds (t, x, y), DifferentiableAt ℝ (uncurry3 g) p :=
    (hg.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hcont : ContinuousAt (fun ξ : ℝ ↦ (t, ξ, y)) x := by fun_prop
  have heq : (fun ξ ↦ partialX g t ξ y) =ᶠ[nhds x]
      fun ξ ↦ fderiv ℝ (uncurry3 g) (t, ξ, y) (0, (1, 0)) :=
    (Tendsto.eventually hcont hdiff).mono fun ξ hξ ↦ partialX_eq_fderiv hξ
  have hemb : HasDerivAt (fun ξ : ℝ ↦ (t, (ξ, y))) (0, (1, 0)) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have hcomp : HasDerivAt (fun ξ ↦ fderiv ℝ (uncurry3 g) (t, ξ, y) (0, (1, 0)))
      (partialXX g t x y) x := by
    rw [partialXX_eq_fderiv_fderiv hg]
    exact (hg.hasFDerivAt_fderiv_apply (by norm_num) (0, (1, 0))).comp_hasDerivAt x hemb
  exact hcomp.congr_of_eventuallyEq heq

private noncomputable def phaseFactor (κ : ℂ) (kₜ kₓ kᵧ t x y : ℝ) : ℂ :=
  κ * Complex.exp (((kₜ * t + kₓ * x + kᵧ * y : ℝ) : ℂ) * I)

private noncomputable def phaseMul (κ : ℂ) (kₜ kₓ kᵧ : ℝ) (g : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  phaseFactor κ kₜ kₓ kᵧ t x y * g t x y

private theorem contDiffAt_phaseMul (κ : ℂ) (kₜ kₓ kᵧ : ℝ) {g : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hg : ContDiffAt ℝ 2 (uncurry3 g) (t, x, y)) :
    ContDiffAt ℝ 2 (uncurry3 (phaseMul κ kₜ kₓ kᵧ g)) (t, x, y) := by
  have hreal : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ kₜ * p.1 + kₓ * p.2.1 + kᵧ * p.2.2) := by
    fun_prop
  exact (contDiff_const.mul (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp hreal).mul contDiff_const))).contDiffAt.mul hg

private theorem hasDerivAt_cexp_aff (κ : ℂ) (a b s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ κ * Complex.exp (((a * τ + b : ℝ) : ℂ) * I))
      ((a : ℂ) * I * (κ * Complex.exp (((a * s + b : ℝ) : ℂ) * I))) s := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ a * τ + b) (a * 1 + 0) s :=
    ((hasDerivAt_id s).const_mul a).add (hasDerivAt_const s b)
  rw [mul_one, add_zero] at h1
  have h2 : HasDerivAt (fun τ : ℝ ↦ κ * Complex.exp (((a * τ + b : ℝ) : ℂ) * I))
      (0 * Complex.exp (((a * s + b : ℝ) : ℂ) * I) +
        κ * (Complex.exp (((a * s + b : ℝ) : ℂ) * I) * ((a : ℂ) * I))) s :=
    (hasDerivAt_const s κ).mul (((h1.ofReal_comp).mul_const I).cexp)
  convert h2 using 1; ring

private theorem hasDerivAt_phaseFactor_x (κ : ℂ) (kₜ kₓ kᵧ t x y : ℝ) :
    HasDerivAt (fun ξ ↦ phaseFactor κ kₜ kₓ kᵧ t ξ y)
      ((kₓ : ℂ) * I * phaseFactor κ kₜ kₓ kᵧ t x y) x := by
  have heq : (fun ξ ↦ phaseFactor κ kₜ kₓ kᵧ t ξ y) =
      fun ξ ↦ κ * Complex.exp (((kₓ * ξ + (kₜ * t + kᵧ * y) : ℝ) : ℂ) * I) := by
    ext ξ; simp only [phaseFactor]; congr 3; ring
  rw [heq]; convert hasDerivAt_cexp_aff κ kₓ (kₜ * t + kᵧ * y) x using 1
  simp only [phaseFactor]; congr 3; ring

private theorem partialT_phaseMul (κ : ℂ) (kₜ kₓ kᵧ : ℝ) {g : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hg : DifferentiableAt ℝ (uncurry3 g) (t, x, y)) :
    partialT (phaseMul κ kₜ kₓ kᵧ g) t x y =
      phaseFactor κ kₜ kₓ kᵧ t x y * ((kₜ : ℂ) * I * g t x y + partialT g t x y) := by
  have ht : HasDerivAt (fun τ ↦ phaseFactor κ kₜ kₓ kᵧ τ x y)
      ((kₜ : ℂ) * I * phaseFactor κ kₜ kₓ kᵧ t x y) t := by
    simpa only [phaseFactor, add_assoc] using hasDerivAt_cexp_aff κ kₜ (kₓ * x + kᵧ * y) t
  have hemb : HasDerivAt (fun τ : ℝ ↦ (τ, (x, y))) (1, (0, 0)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, y))
  have hg' : HasDerivAt (fun τ ↦ g τ x y) (partialT g t x y) t := by
    rw [partialT_eq_fderiv hg]; exact hg.hasFDerivAt.comp_hasDerivAt t hemb
  have h : HasDerivAt (fun τ ↦ phaseMul κ kₜ kₓ kᵧ g τ x y)
      (((kₜ : ℂ) * I * phaseFactor κ kₜ kₓ kᵧ t x y) * g t x y +
        phaseFactor κ kₜ kₓ kᵧ t x y * partialT g t x y) t := ht.mul hg'
  rw [partialT_def, h.deriv]; ring

private theorem partialX_phaseMul (κ : ℂ) (kₜ kₓ kᵧ : ℝ) {g : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hg : DifferentiableAt ℝ (uncurry3 g) (t, x, y)) :
    partialX (phaseMul κ kₜ kₓ kᵧ g) t x y =
      phaseFactor κ kₜ kₓ kᵧ t x y * ((kₓ : ℂ) * I * g t x y + partialX g t x y) := by
  have h : HasDerivAt (fun ξ ↦ phaseMul κ kₜ kₓ kᵧ g t ξ y)
      (((kₓ : ℂ) * I * phaseFactor κ kₜ kₓ kᵧ t x y) * g t x y +
        phaseFactor κ kₜ kₓ kᵧ t x y * partialX g t x y) x :=
    (hasDerivAt_phaseFactor_x κ kₜ kₓ kᵧ t x y).mul (hasDerivAt_slice_x hg)
  rw [partialX_def, h.deriv]; ring

private theorem partialXX_phaseMul (κ : ℂ) (kₜ kₓ kᵧ : ℝ) {g : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hg : ContDiffAt ℝ 2 (uncurry3 g) (t, x, y)) :
    partialXX (phaseMul κ kₜ kₓ kᵧ g) t x y = phaseFactor κ kₜ kₓ kᵧ t x y *
      (-((kₓ ^ 2 : ℝ) : ℂ) * g t x y + 2 * (kₓ : ℂ) * I * partialX g t x y +
        partialXX g t x y) := by
  have hdiff : ∀ᶠ p in nhds (t, x, y), DifferentiableAt ℝ (uncurry3 g) p :=
    (hg.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hcont : ContinuousAt (fun ξ : ℝ ↦ (t, ξ, y)) x := by fun_prop
  have heq : (fun ξ ↦ partialX (phaseMul κ kₜ kₓ kᵧ g) t ξ y) =ᶠ[nhds x]
      fun ξ ↦ phaseFactor κ kₜ kₓ kᵧ t ξ y * ((kₓ : ℂ) * I * g t ξ y + partialX g t ξ y) :=
    (Tendsto.eventually hcont hdiff).mono fun ξ hξ ↦ partialX_phaseMul κ kₜ kₓ kᵧ hξ
  have hmul : HasDerivAt (fun ξ ↦ (kₓ : ℂ) * I * g t ξ y)
      (0 * g t x y + (kₓ : ℂ) * I * partialX g t x y) x :=
    (hasDerivAt_const x ((kₓ : ℂ) * I)).mul (hasDerivAt_slice_x (hg.differentiableAt (by norm_num)))
  have hprod : HasDerivAt
      (fun ξ ↦ phaseFactor κ kₜ kₓ kᵧ t ξ y * ((kₓ : ℂ) * I * g t ξ y + partialX g t ξ y))
      (((kₓ : ℂ) * I * phaseFactor κ kₜ kₓ kᵧ t x y) * ((kₓ : ℂ) * I * g t x y + partialX g t x y) +
        phaseFactor κ kₜ kₓ kᵧ t x y *
          ((0 * g t x y + (kₓ : ℂ) * I * partialX g t x y) + partialXX g t x y)) x :=
    (hasDerivAt_phaseFactor_x κ kₜ kₓ kᵧ t x y).mul (hmul.add (hasDerivAt_partialX_slice_x hg))
  rw [partialXX_def, Filter.EventuallyEq.deriv_eq heq, hprod.deriv]; push_cast
  linear_combination phaseFactor κ kₜ kₓ kᵧ t x y * (kₓ : ℂ) ^ 2 * g t x y * Complex.I_mul_I

private theorem partialYY_phaseMul (κ : ℂ) (kₜ kₓ kᵧ : ℝ) {g : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hg : ContDiffAt ℝ 2 (uncurry3 g) (t, x, y)) :
    partialYY (phaseMul κ kₜ kₓ kᵧ g) t x y = phaseFactor κ kₜ kₓ kᵧ t x y *
      (-((kᵧ ^ 2 : ℝ) : ℂ) * g t x y + 2 * (kᵧ : ℂ) * I * partialY g t x y +
        partialYY g t x y) := by
  have hswap : swapXY (phaseMul κ kₜ kₓ kᵧ g) = phaseMul κ kₜ kᵧ kₓ (swapXY g) := by
    ext τ η ξ; simp only [swapXY, phaseMul, phaseFactor]
    rw [show kₜ * τ + kₓ * ξ + kᵧ * η = kₜ * τ + kᵧ * η + kₓ * ξ by ring]
  have hyy : ∀ f : ℝ → ℝ → ℝ → ℂ, partialYY f t x y = partialXX (swapXY f) t y x := fun f ↦ by
    rw [partialYY_def, partialXX_def]; congr 1; ext η; rw [partialY_def, partialX_def]; rfl
  have hy : partialX (swapXY g) t y x = partialY g t x y := by rw [partialX_def, partialY_def]; rfl
  rw [hyy, hswap, partialXX_phaseMul κ kₜ kᵧ kₓ (contDiffAt_swapXY hg), hy, ← hyy g]
  simp only [swapXY, phaseFactor,
    show kₜ * t + kᵧ * y + kₓ * x = kₜ * t + kₓ * x + kᵧ * y by ring]

private def affinePrecomp (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (c₀ : ℝ × ℝ × ℝ)
    (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ := uncurry3 ψ (L (t, x, y) + c₀)

private theorem contDiffAt_affinePrecomp (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (c₀ : ℝ × ℝ × ℝ)
    {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ} (hψ : ContDiffAt ℝ 2 (uncurry3 ψ) (L (t, x, y) + c₀)) :
    ContDiffAt ℝ 2 (uncurry3 (affinePrecomp L c₀ ψ)) (t, x, y) :=
  hψ.comp (t, x, y) ((L.contDiff.add contDiff_const : ContDiff ℝ 2 fun q ↦ L q + c₀)).contDiffAt

private theorem fderiv_affineMap (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (c₀ p : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q ↦ L q + c₀) p = L := by
  have h : HasFDerivAt (fun q ↦ L q + c₀) (L + 0) p :=
    (L.hasFDerivAt (x := p)).add (hasFDerivAt_const c₀ p)
  rw [add_zero] at h; exact h.fderiv

private theorem fderiv_affinePrecomp_apply (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (c₀ : ℝ × ℝ × ℝ)
    {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ} (hψ : ContDiffAt ℝ 2 (uncurry3 ψ) (L (t, x, y) + c₀))
    (v : ℝ × ℝ × ℝ) : fderiv ℝ (uncurry3 (affinePrecomp L c₀ ψ)) (t, x, y) v =
      fderiv ℝ (uncurry3 ψ) (L (t, x, y) + c₀) (L v) := by
  have hcd : ContDiff ℝ 2 (fun q ↦ L q + c₀) := L.contDiff.add contDiff_const
  change fderiv ℝ (uncurry3 ψ ∘ fun q ↦ L q + c₀) (t, x, y) v = _
  rw [fderiv_comp (t, x, y) (hψ.differentiableAt (by norm_num))
    (hcd.contDiffAt.differentiableAt (by norm_num)), fderiv_affineMap,
    ContinuousLinearMap.comp_apply]

private theorem fderiv_fderiv_affinePrecomp_apply (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (c₀ : ℝ × ℝ × ℝ) {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hψ : ContDiffAt ℝ 2 (uncurry3 ψ) (L (t, x, y) + c₀)) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (uncurry3 (affinePrecomp L c₀ ψ))) (t, x, y) v v =
      fderiv ℝ (fderiv ℝ (uncurry3 ψ)) (L (t, x, y) + c₀) (L v) (L v) := by
  let φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ L q + c₀
  have haff : ContDiffAt ℝ 2 φ (t, x, y) := (L.contDiff.add contDiff_const).contDiffAt
  have hψφ : ContDiffAt ℝ 2 (uncurry3 ψ) (φ (t, x, y)) := hψ
  have hf2 : fderiv ℝ (fderiv ℝ φ) (t, x, y) = 0 := by
    rw [show fderiv ℝ φ = fun _ ↦ L from funext (fderiv_affineMap L c₀)]
    exact fderiv_const_apply L
  change fderiv ℝ (fderiv ℝ (uncurry3 ψ ∘ φ)) (t, x, y) v v = _
  rw [TauCeti.fderiv_fderiv_comp_apply hψφ haff, fderiv_affineMap, hf2,
    zero_apply, zero_apply, map_zero, add_zero]

end PhaseAndAffineHelpers

section SymmetryT1

private noncomputable def t1LinearMap (d d₁ : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  let πt := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let πx := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let πy := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  ((d ^ 2) • πt).prod ((d • (Real.cos d₁ • πx + Real.sin d₁ • πy)).prod
    (d • ((-Real.sin d₁) • πx + Real.cos d₁ • πy)))

private theorem t1Affine_apply (d d₁ d₂ t x y : ℝ) :
    t1LinearMap d d₁ (t, x, y) + (d₂, (0, 0)) = (d ^ 2 * t + d₂,
      (d * (x * Real.cos d₁ + y * Real.sin d₁), d * (-x * Real.sin d₁ + y * Real.cos d₁))) := by
  ext <;> simp [t1LinearMap] <;> ring

private theorem symmetryT1_eq_phaseMul (d d₁ d₂ d₃ : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) :
    symmetryT1 d d₁ d₂ d₃ ψ = phaseMul ((d : ℂ) * Complex.exp ((d₃ : ℂ) * I)) 0 0 0
      (affinePrecomp (t1LinearMap d d₁) (d₂, (0, 0)) ψ) := by
  ext t x y; simp [symmetryT1_def, phaseMul, phaseFactor, affinePrecomp, t1Affine_apply]

private theorem contDiffAt_symmetryT1 {d d₁ d₂ d₃ : ℝ} {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hψ : ContDiffAt ℝ 2 (uncurry3 ψ) (d ^ 2 * t + d₂, d * (x * Real.cos d₁ + y * Real.sin d₁),
      d * (-x * Real.sin d₁ + y * Real.cos d₁))) :
    ContDiffAt ℝ 2 (uncurry3 (symmetryT1 d d₁ d₂ d₃ ψ)) (t, x, y) := by
  have hA : ContDiffAt ℝ 2 (uncurry3 ψ) (t1LinearMap d d₁ (t, x, y) + (d₂, (0, 0))) := by
    rwa [t1Affine_apply]
  rw [symmetryT1_eq_phaseMul]; exact contDiffAt_phaseMul _ 0 0 0 (contDiffAt_affinePrecomp _ _ hA)

private theorem norm_symmetryT1_sq (d d₁ d₂ d₃ : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    ‖symmetryT1 d d₁ d₂ d₃ ψ t x y‖ ^ 2 = d ^ 2 *
      ‖ψ (d ^ 2 * t + d₂) (d * (x * Real.cos d₁ + y * Real.sin d₁))
        (d * (-x * Real.sin d₁ + y * Real.cos d₁))‖ ^ 2 := by
  rw [symmetryT1_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, sq_abs]

private theorem schrodingerPotential_symmetryT1 (c : ℝ) {d d₁ d₂ : ℝ} (d₃ V : ℝ)
    {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ} :
    let t' := d ^ 2 * t + d₂
    let x' := d * (x * Real.cos d₁ + y * Real.sin d₁)
    let y' := d * (-x * Real.sin d₁ + y * Real.cos d₁)
    ContDiffAt ℝ 2 (uncurry3 ψ) (t', x', y') →
      I * partialT ψ t' x' y' + (c : ℂ) * transverseLaplacian ψ t' x' y' +
          (V : ℂ) * ψ t' x' y' = 0 →
      I * partialT (symmetryT1 d d₁ d₂ d₃ ψ) t x y +
        (c : ℂ) * transverseLaplacian (symmetryT1 d d₁ d₂ d₃ ψ) t x y +
        ((d ^ 2 * V : ℝ) : ℂ) * symmetryT1 d d₁ d₂ d₃ ψ t x y = 0 := by
  intro t' x' y' hψ hres
  have hψA : ContDiffAt ℝ 2 (uncurry3 ψ) (t1LinearMap d d₁ (t, x, y) + (d₂, (0, 0))) := by
    rwa [t1Affine_apply]
  let g := affinePrecomp (t1LinearMap d d₁) (d₂, (0, 0)) ψ
  have hg : ContDiffAt ℝ 2 (uncurry3 g) (t, x, y) := contDiffAt_affinePrecomp _ _ hψA
  have hg_pt : partialT g t x y = ((d ^ 2 : ℝ) : ℂ) * partialT ψ t' x' y' := by
    rw [partialT_eq_fderiv (hg.differentiableAt (by norm_num)), fderiv_affinePrecomp_apply _ _ hψA]
    have hlt : t1LinearMap d d₁ (1, (0, 0)) = (d ^ 2) • ((1, (0, 0)) : ℝ × ℝ × ℝ) := by
      ext <;> simp [t1LinearMap]
    rw [hlt, map_smul, Complex.real_smul, t1Affine_apply,
      ← partialT_eq_fderiv (hψ.differentiableAt (by norm_num))]
  have hg_lap : partialXX g t x y + partialYY g t x y =
      ((d ^ 2 : ℝ) : ℂ) * transverseLaplacian ψ t' x' y' := by
    rw [partialXX_eq_fderiv_fderiv hg, partialYY_eq_fderiv_fderiv hg,
      fderiv_fderiv_affinePrecomp_apply _ _ hψA, fderiv_fderiv_affinePrecomp_apply _ _ hψA,
      t1Affine_apply]
    have hlx : t1LinearMap d d₁ (0, (1, 0)) = (d * Real.cos d₁) • ((0, (1, 0)) : ℝ × ℝ × ℝ) -
        (d * Real.sin d₁) • ((0, (0, 1)) : ℝ × ℝ × ℝ) := by ext <;> simp [t1LinearMap]
    have hly : t1LinearMap d d₁ (0, (0, 1)) = (d * Real.sin d₁) • ((0, (1, 0)) : ℝ × ℝ × ℝ) +
        (d * Real.cos d₁) • ((0, (0, 1)) : ℝ × ℝ × ℝ) := by ext <;> simp [t1LinearMap]
    rw [hlx, hly]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, Complex.real_smul]
    rw [transverseLaplacian_def, partialXX_eq_fderiv_fderiv hψ, partialYY_eq_fderiv_fderiv hψ]
    have htrig : ((Real.cos d₁ : ℂ) ^ 2 + (Real.sin d₁ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq d₁
    push_cast at htrig ⊢
    linear_combination (d : ℂ) ^ 2 *
      (fderiv ℝ (fderiv ℝ (uncurry3 ψ)) (t', x', y') (0, (1, 0)) (0, (1, 0)) +
        fderiv ℝ (fderiv ℝ (uncurry3 ψ)) (t', x', y') (0, (0, 1)) (0, (0, 1))) * htrig
  let κ : ℂ := (d : ℂ) * Complex.exp ((d₃ : ℂ) * I)
  have hg_val : affinePrecomp (t1LinearMap d d₁) (d₂, (0, 0)) ψ t x y = ψ t' x' y' := by
    simp [affinePrecomp, t1Affine_apply, t', x', y']
  rw [symmetryT1_eq_phaseMul, partialT_phaseMul κ 0 0 0 (hg.differentiableAt (by norm_num)),
    transverseLaplacian_def, partialXX_phaseMul κ 0 0 0 hg, partialYY_phaseMul κ 0 0 0 hg]
  simp only [phaseMul, phaseFactor, κ, hg_val, zero_mul, add_zero, Complex.ofReal_zero,
    Complex.exp_zero, mul_one]
  rw [hg_pt]; push_cast at hg_lap hres ⊢
  linear_combination (d : ℂ) * Complex.exp ((d₃ : ℂ) * I) * (c : ℂ) * hg_lap +
    (d : ℂ) ^ 3 * Complex.exp ((d₃ : ℂ) * I) * hres

/-- Invariance of the coupled two-dimensional cubic nonlinear Schrödinger system under the
parabolic dilation, spatial rotation, time translation, and independent constant phase operators
`coupledSymmetryT1Psi` and `coupledSymmetryT1Phi` for arbitrary real parameters. -/
theorem solvesCoupledNLSAt_coupledSymmetryT1
    {a₁ b₁ c₁ a₂ b₂ c₂ d d₁ d₂ d₃ d₄ : ℝ} {ψ φ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (h : SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ ψ φ (d ^ 2 * t + d₂)
      (d * (x * Real.cos d₁ + y * Real.sin d₁))
      (d * (-x * Real.sin d₁ + y * Real.cos d₁))) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (coupledSymmetryT1Psi d d₁ d₂ d₃ ψ) (coupledSymmetryT1Phi d d₁ d₂ d₄ φ) t x y := by
  rw [funext₃ (coupledSymmetryT1Psi_def d d₁ d₂ d₃ ψ),
    funext₃ (coupledSymmetryT1Phi_def d d₁ d₂ d₄ φ), solvesCoupledNLSAt_iff]
  rw [solvesCoupledNLSAt_iff] at h; rcases h with ⟨hcdψ, hcdφ, hres1, hres2⟩
  refine ⟨contDiffAt_symmetryT1 hcdψ, contDiffAt_symmetryT1 hcdφ, ?_, ?_⟩
  · rw [coupledResidual1_def, norm_symmetryT1_sq, norm_symmetryT1_sq]
    rw [coupledResidual1_def] at hres1
    have h1 := schrodingerPotential_symmetryT1 c₁ d₃ _ hcdψ hres1
    push_cast at h1 ⊢; linear_combination h1
  · rw [coupledResidual2_def, norm_symmetryT1_sq, norm_symmetryT1_sq]
    rw [coupledResidual2_def] at hres2
    have h2 := schrodingerPotential_symmetryT1 c₂ d₄ _ hcdφ hres2
    push_cast at h2 ⊢; linear_combination h2

/-- Invariance of the single two-dimensional cubic nonlinear Schrödinger equation under the
parabolic dilation, spatial rotation, time translation, and constant phase operator `symmetryT1`
for arbitrary real parameters `d, d₁, d₂, d₃`. -/
theorem solvesNLSAt_symmetryT1 {a c d d₁ d₂ d₃ : ℝ} {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hψ : SolvesNLSAt a c ψ (d ^ 2 * t + d₂)
      (d * (x * Real.cos d₁ + y * Real.sin d₁))
      (d * (-x * Real.sin d₁ + y * Real.cos d₁))) :
    SolvesNLSAt a c (symmetryT1 d d₁ d₂ d₃ ψ) t x y := by
  rw [solvesNLSAt_iff] at hψ ⊢; rcases hψ with ⟨hcd, hres⟩
  refine ⟨contDiffAt_symmetryT1 hcd, ?_⟩
  rw [nlsResidual_def, norm_symmetryT1_sq]; rw [nlsResidual_def] at hres
  have h := schrodingerPotential_symmetryT1 c d₃
    (a * ‖ψ (d ^ 2 * t + d₂) (d * (x * Real.cos d₁ + y * Real.sin d₁))
      (d * (-x * Real.sin d₁ + y * Real.cos d₁))‖ ^ 2)
    hcd (by push_cast at hres ⊢; linear_combination hres)
  push_cast at h ⊢; linear_combination h

end SymmetryT1

section SymmetryT2

private noncomputable def t2LinearMap (d₁ d₃ : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  let πt := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let πx := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let πy := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  πt.prod ((πx - d₁ • πt).prod (πy - d₃ • πt))

private theorem t2Affine_apply (d₁ d₂ d₃ d₄ t x y : ℝ) :
    t2LinearMap d₁ d₃ (t, x, y) + (0, (d₂, d₄)) = (t, (x - d₁ * t + d₂, y - d₃ * t + d₄)) := by
  ext <;> simp [t2LinearMap]

private theorem symmetryT2_eq_phaseMul (c d₁ d₂ d₃ d₄ : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) :
    symmetryT2 c d₁ d₂ d₃ d₄ ψ = phaseMul 1 (-(d₁ ^ 2 + d₃ ^ 2) / (4 * c)) (d₁ / (2 * c))
      (d₃ / (2 * c)) (affinePrecomp (t2LinearMap d₁ d₃) (0, (d₂, d₄)) ψ) := by
  ext t x y
  rw [symmetryT2_def, phaseMul, phaseFactor, one_mul, affinePrecomp, t2Affine_apply, uncurry3_apply]
  congr 2; rw [show (2 * (d₁ * x + d₃ * y) - (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c) =
    -(d₁ ^ 2 + d₃ ^ 2) / (4 * c) * t + d₁ / (2 * c) * x + d₃ / (2 * c) * y by ring]

private theorem contDiffAt_symmetryT2 {c d₁ d₂ d₃ d₄ : ℝ} {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hψ : ContDiffAt ℝ 2 (uncurry3 ψ) (t, x - d₁ * t + d₂, y - d₃ * t + d₄)) :
    ContDiffAt ℝ 2 (uncurry3 (symmetryT2 c d₁ d₂ d₃ d₄ ψ)) (t, x, y) := by
  have hB : ContDiffAt ℝ 2 (uncurry3 ψ) (t2LinearMap d₁ d₃ (t, x, y) + (0, (d₂, d₄))) := by
    rwa [t2Affine_apply]
  rw [symmetryT2_eq_phaseMul]; exact contDiffAt_phaseMul 1 _ _ _ (contDiffAt_affinePrecomp _ _ hB)

private theorem norm_symmetryT2_sq (c d₁ d₂ d₃ d₄ : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    ‖symmetryT2 c d₁ d₂ d₃ d₄ ψ t x y‖ ^ 2 = ‖ψ t (x - d₁ * t + d₂) (y - d₃ * t + d₄)‖ ^ 2 := by
  rw [symmetryT2_def, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem schrodingerPotential_symmetryT2 {c d₁ d₂ d₃ d₄ : ℝ} (V : ℝ) (hc : c ≠ 0)
    {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ} :
    let x' := x - d₁ * t + d₂
    let y' := y - d₃ * t + d₄
    ContDiffAt ℝ 2 (uncurry3 ψ) (t, x', y') →
      I * partialT ψ t x' y' + (c : ℂ) * transverseLaplacian ψ t x' y' + (V : ℂ) * ψ t x' y' = 0 →
      I * partialT (symmetryT2 c d₁ d₂ d₃ d₄ ψ) t x y +
        (c : ℂ) * transverseLaplacian (symmetryT2 c d₁ d₂ d₃ d₄ ψ) t x y +
        (V : ℂ) * symmetryT2 c d₁ d₂ d₃ d₄ ψ t x y = 0 := by
  intro x' y' hψ hres
  have hψB : ContDiffAt ℝ 2 (uncurry3 ψ) (t2LinearMap d₁ d₃ (t, x, y) + (0, (d₂, d₄))) := by
    rwa [t2Affine_apply]
  let g := affinePrecomp (t2LinearMap d₁ d₃) (0, (d₂, d₄)) ψ
  have hg : ContDiffAt ℝ 2 (uncurry3 g) (t, x, y) := contDiffAt_affinePrecomp _ _ hψB
  have hg0 : DifferentiableAt ℝ (uncurry3 g) (t, x, y) := hg.differentiableAt (by norm_num)
  have hψ0 : DifferentiableAt ℝ (uncurry3 ψ) (t, x', y') := hψ.differentiableAt (by norm_num)
  have hlt : t2LinearMap d₁ d₃ (1, (0, 0)) = ((1, (0, 0)) : ℝ × ℝ × ℝ) -
      d₁ • ((0, (1, 0)) : ℝ × ℝ × ℝ) - d₃ • ((0, (0, 1)) : ℝ × ℝ × ℝ) := by
    ext <;> simp [t2LinearMap]
  have hlx : t2LinearMap d₁ d₃ (0, (1, 0)) = (0, (1, 0)) := by ext <;> simp [t2LinearMap]
  have hly : t2LinearMap d₁ d₃ (0, (0, 1)) = (0, (0, 1)) := by ext <;> simp [t2LinearMap]
  have hg_pt : partialT g t x y =
      partialT ψ t x' y' - (d₁ : ℂ) * partialX ψ t x' y' - (d₃ : ℂ) * partialY ψ t x' y' := by
    rw [partialT_eq_fderiv hg0, fderiv_affinePrecomp_apply _ _ hψB, t2Affine_apply, hlt,
      map_sub, map_sub, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
      ← partialT_eq_fderiv hψ0, ← partialX_eq_fderiv hψ0, ← partialY_eq_fderiv hψ0]
  have hg_px : partialX g t x y = partialX ψ t x' y' := by
    rw [partialX_eq_fderiv hg0, fderiv_affinePrecomp_apply _ _ hψB, t2Affine_apply, hlx,
      ← partialX_eq_fderiv hψ0]
  have hg_py : partialY g t x y = partialY ψ t x' y' := by
    rw [partialY_eq_fderiv hg0, fderiv_affinePrecomp_apply _ _ hψB, t2Affine_apply, hly,
      ← partialY_eq_fderiv hψ0]
  have hg_pxx : partialXX g t x y = partialXX ψ t x' y' := by
    rw [partialXX_eq_fderiv_fderiv hg, fderiv_fderiv_affinePrecomp_apply _ _ hψB, t2Affine_apply,
      hlx, ← partialXX_eq_fderiv_fderiv hψ]
  have hg_pyy : partialYY g t x y = partialYY ψ t x' y' := by
    rw [partialYY_eq_fderiv_fderiv hg, fderiv_fderiv_affinePrecomp_apply _ _ hψB, t2Affine_apply,
      hly, ← partialYY_eq_fderiv_fderiv hψ]
  have hg_val : affinePrecomp (t2LinearMap d₁ d₃) (0, (d₂, d₄)) ψ t x y = ψ t x' y' := by
    simp [affinePrecomp, t2Affine_apply, x', y']
  rw [symmetryT2_eq_phaseMul,
    partialT_phaseMul 1 (-(d₁ ^ 2 + d₃ ^ 2) / (4 * c)) (d₁ / (2 * c)) (d₃ / (2 * c)) hg0,
    transverseLaplacian_def,
    partialXX_phaseMul 1 (-(d₁ ^ 2 + d₃ ^ 2) / (4 * c)) (d₁ / (2 * c)) (d₃ / (2 * c)) hg,
    partialYY_phaseMul 1 (-(d₁ ^ 2 + d₃ ^ 2) / (4 * c)) (d₁ / (2 * c)) (d₃ / (2 * c)) hg,
    hg_pt, hg_px, hg_py, hg_pxx, hg_pyy]
  simp only [phaseMul, g, hg_val]; rw [transverseLaplacian_def] at hres
  set E := phaseFactor 1 (-(d₁ ^ 2 + d₃ ^ 2) / (4 * c)) (d₁ / (2 * c)) (d₃ / (2 * c)) t x y
  have hcℂ : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  push_cast; field_simp [hcℂ]
  linear_combination
    16 * (c : ℂ) * E * hres - 4 * E * ((d₁ : ℂ) ^ 2 + (d₃ : ℂ) ^ 2) * ψ t x' y' * Complex.I_mul_I

/-- Invariance of the coupled two-dimensional cubic nonlinear Schrödinger system with nonzero
dispersion coefficients `c₁ ≠ 0` and `c₂ ≠ 0` under the Galilean boost and spatial translation
operators `coupledSymmetryT2Psi` and `coupledSymmetryT2Phi`. -/
theorem solvesCoupledNLSAt_coupledSymmetryT2
    {a₁ b₁ c₁ a₂ b₂ c₂ d₁ d₂ d₃ d₄ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {ψ φ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (h : SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ ψ φ t (x - d₁ * t + d₂) (y - d₃ * t + d₄)) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (coupledSymmetryT2Psi c₁ d₁ d₂ d₃ d₄ ψ)
      (coupledSymmetryT2Phi c₂ d₁ d₂ d₃ d₄ φ) t x y := by
  rw [funext₃ (coupledSymmetryT2Psi_def c₁ d₁ d₂ d₃ d₄ ψ),
    funext₃ (coupledSymmetryT2Phi_def c₂ d₁ d₂ d₃ d₄ φ), solvesCoupledNLSAt_iff]
  rw [solvesCoupledNLSAt_iff] at h; rcases h with ⟨hcdψ, hcdφ, hres1, hres2⟩
  refine ⟨contDiffAt_symmetryT2 hcdψ, contDiffAt_symmetryT2 hcdφ, ?_, ?_⟩
  · rw [coupledResidual1_def, norm_symmetryT2_sq, norm_symmetryT2_sq]
    rw [coupledResidual1_def] at hres1; exact schrodingerPotential_symmetryT2 _ hc₁ hcdψ hres1
  · rw [coupledResidual2_def, norm_symmetryT2_sq, norm_symmetryT2_sq]
    rw [coupledResidual2_def] at hres2; exact schrodingerPotential_symmetryT2 _ hc₂ hcdφ hres2

/-- Invariance of the single two-dimensional cubic nonlinear Schrödinger equation with nonzero
dispersion coefficient `c ≠ 0` under the Galilean boost and spatial translation operator
`symmetryT2`. -/
theorem solvesNLSAt_symmetryT2 {a c d₁ d₂ d₃ d₄ : ℝ} (hc : c ≠ 0)
    {ψ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hψ : SolvesNLSAt a c ψ t (x - d₁ * t + d₂) (y - d₃ * t + d₄)) :
    SolvesNLSAt a c (symmetryT2 c d₁ d₂ d₃ d₄ ψ) t x y := by
  rw [solvesNLSAt_iff] at hψ ⊢; rcases hψ with ⟨hcd, hres⟩
  refine ⟨contDiffAt_symmetryT2 hcd, ?_⟩
  rw [nlsResidual_def, norm_symmetryT2_sq]; rw [nlsResidual_def] at hres
  have h := schrodingerPotential_symmetryT2
    (a * ‖ψ t (x - d₁ * t + d₂) (y - d₃ * t + d₄)‖ ^ 2) hc hcd
    (by push_cast at hres ⊢; linear_combination hres)
  push_cast at h ⊢; linear_combination h

end SymmetryT2

section SwapAndCounterexamples

/-- Component-exchange symmetry of the coupled two-dimensional cubic nonlinear Schrödinger system:
exchanging `\psi` and `\varphi` preserves classical `C^2` solutions if and only if `(a₁, b₁, c₁)`
is exchanged with `(b₂, a₂, c₂)`. -/
theorem solvesCoupledNLSAt_swap {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} {ψ φ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ} :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ ψ φ t x y ↔
      SolvesCoupledNLSAt b₂ a₂ c₂ b₁ a₁ c₁ φ ψ t x y := by
  have h12 : coupledResidual1 b₂ a₂ c₂ φ ψ t x y = coupledResidual2 a₂ b₂ c₂ ψ φ t x y := by
    rw [coupledResidual1_def, coupledResidual2_def,
      add_comm (b₂ * ‖φ t x y‖ ^ 2) (a₂ * ‖ψ t x y‖ ^ 2)]
  have h21 : coupledResidual2 b₁ a₁ c₁ φ ψ t x y = coupledResidual1 a₁ b₁ c₁ ψ φ t x y := by
    rw [coupledResidual2_def, coupledResidual1_def,
      add_comm (b₁ * ‖φ t x y‖ ^ 2) (a₁ * ‖ψ t x y‖ ^ 2)]
  rw [solvesCoupledNLSAt_iff, solvesCoupledNLSAt_iff, h12, h21]; tauto

private theorem expPlaneWave_stats (kₜ kₓ t x y : ℝ) :
    let u : ℝ → ℝ → ℝ → ℂ := fun τ ξ _ ↦ Complex.exp (((kₜ * τ + kₓ * ξ : ℝ) : ℂ) * I)
    ContDiffAt ℝ 2 (uncurry3 u) (t, x, y) ∧ partialT u t x y = (kₜ : ℂ) * I * u t x y ∧
      transverseLaplacian u t x y = -((kₓ ^ 2 : ℝ) : ℂ) * u t x y := by
  dsimp only
  have heq : (fun τ ξ _ : ℝ ↦ Complex.exp (((kₜ * τ + kₓ * ξ : ℝ) : ℂ) * I)) =
      phaseMul 1 kₜ kₓ 0 (fun _ _ _ ↦ 1) := by ext τ ξ _; simp [phaseMul, phaseFactor]
  have h1 : ContDiffAt ℝ 2 (uncurry3 fun _ _ _ : ℝ ↦ (1 : ℂ)) (t, x, y) := contDiffAt_const
  refine ⟨by rw [heq]; exact contDiffAt_phaseMul 1 kₜ kₓ 0 h1, ?_, ?_⟩
  · rw [heq, partialT_phaseMul 1 kₜ kₓ 0 (differentiableAt_const (1 : ℂ)), partialT_const]
    simp [phaseFactor]; ring
  · rw [heq, transverseLaplacian_def, partialXX_phaseMul 1 kₜ kₓ 0 h1,
      partialYY_phaseMul 1 kₜ kₓ 0 h1, partialX_const, partialY_const,
      partialXX_const, partialYY_const]
    simp [phaseFactor]; ring

/-- Explicit smooth global plane-wave counterexample with nonzero dispersion and nonlinearity
parameters showing that the literal `+(d_1^2 + d_3^2) t` sign in `coupledSymmetryT2PhiPrinted`
fails to preserve solutions of the coupled two-dimensional cubic nonlinear Schrödinger system. -/
theorem not_solvesCoupledNLSAt_coupledSymmetryT2Printed :
    let ψ : ℝ → ℝ → ℝ → ℂ := fun t _ _ ↦ Complex.exp (((2 * t : ℝ) : ℂ) * I)
    let φ : ℝ → ℝ → ℝ → ℂ := fun t _ _ ↦ Complex.exp (((2 * t : ℝ) : ℂ) * I)
    (∀ t x y, SolvesCoupledNLSAt 1 1 1 1 1 1 ψ φ t x y) ∧
      ¬ SolvesCoupledNLSAt 1 1 1 1 1 1
        (coupledSymmetryT2Psi 1 1 0 0 0 ψ) (coupledSymmetryT2PhiPrinted 1 1 0 0 0 φ) 0 0 0 := by
  dsimp only
  have hpw : (fun t _ _ : ℝ ↦ Complex.exp (((2 * t : ℝ) : ℂ) * I)) =
      fun τ ξ _ : ℝ ↦ Complex.exp (((2 * τ + 0 * ξ : ℝ) : ℂ) * I) := by ext; simp
  refine ⟨fun t x y ↦ ?_, ?_⟩
  · obtain ⟨hcd, hpt, hlap⟩ := expPlaneWave_stats 2 0 t x y
    rw [hpw, solvesCoupledNLSAt_iff]
    have hres : coupledResidual1 1 1 1
        (fun τ ξ _ ↦ Complex.exp (((2 * τ + 0 * ξ : ℝ) : ℂ) * I))
        (fun τ ξ _ ↦ Complex.exp (((2 * τ + 0 * ξ : ℝ) : ℂ) * I)) t x y = 0 := by
      rw [coupledResidual1_def, hpt, hlap, Complex.norm_exp_ofReal_mul_I]; push_cast
      linear_combination 2 * Complex.exp ((2 * (t : ℂ) + 0 * (x : ℂ)) * I) * Complex.I_mul_I
    refine ⟨hcd, hcd, hres, ?_⟩
    rw [coupledResidual2_def]; rw [coupledResidual1_def] at hres; exact hres
  · intro hsol
    rw [solvesCoupledNLSAt_iff] at hsol; rcases hsol with ⟨_, _, _, hres2⟩
    have hφp : coupledSymmetryT2PhiPrinted 1 1 0 0 0
        (fun t _ _ ↦ Complex.exp (((2 * t : ℝ) : ℂ) * I)) =
        fun τ ξ _ ↦ Complex.exp ((((9 / 4) * τ + (1 / 2) * ξ : ℝ) : ℂ) * I) := by
      ext t x _; rw [coupledSymmetryT2PhiPrinted_def, ← Complex.exp_add]; push_cast; ring_nf
    obtain ⟨_, hpt, hlap⟩ := expPlaneWave_stats (9 / 4) (1 / 2) 0 0 0
    rw [hφp, coupledResidual2_def, hpt, hlap, coupledSymmetryT2Psi_def, symmetryT2_def,
      norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I] at hres2
    push_cast at hres2; simp only [mul_zero, add_zero, zero_mul, Complex.exp_zero] at hres2
    have hne : (-(1 / 2 : ℂ)) = 0 := by linear_combination hres2 - (9 / 4 : ℂ) * Complex.I_mul_I
    norm_num at hne

/-- Explicit smooth global counterexample with nonzero dispersion and nonlinearity parameters
showing that exchanging `(\psi, a₁, b₁, c₁)` with `(\varphi, a₂, b₂, c₂)` without transposing
`a_j` and `b_j` fails to preserve solutions of the coupled two-dimensional cubic nonlinear
Schrödinger system. -/
theorem not_solvesCoupledNLSAt_swap_printed :
    let ψ : ℝ → ℝ → ℝ → ℂ := fun t _ _ ↦ Complex.exp ((t : ℂ) * I)
    let φ : ℝ → ℝ → ℝ → ℂ := fun _ _ _ ↦ 0
    (∀ t x y, SolvesCoupledNLSAt 1 2 1 3 4 1 ψ φ t x y) ∧
      ¬ SolvesCoupledNLSAt 3 4 1 1 2 1 φ ψ 0 0 0 := by
  dsimp only
  have hψ_eq : (fun t _ _ : ℝ ↦ Complex.exp ((t : ℂ) * I)) =
      fun τ ξ _ : ℝ ↦ Complex.exp (((1 * τ + 0 * ξ : ℝ) : ℂ) * I) := by ext; simp
  refine ⟨fun t x y ↦ ?_, ?_⟩
  · obtain ⟨hcd, hpt, hlap⟩ := expPlaneWave_stats 1 0 t x y
    rw [hψ_eq, solvesCoupledNLSAt_iff]
    refine ⟨hcd, contDiffAt_const, ?_, by simp [coupledResidual2_def]⟩
    rw [coupledResidual1_def, hpt, hlap, Complex.norm_exp_ofReal_mul_I, norm_zero]; push_cast
    linear_combination Complex.exp ((1 * (t : ℂ) + 0 * (x : ℂ)) * I) * Complex.I_mul_I
  · intro hsol
    rw [hψ_eq, solvesCoupledNLSAt_iff] at hsol; rcases hsol with ⟨_, _, _, hres2⟩
    obtain ⟨_, hpt, hlap⟩ := expPlaneWave_stats 1 0 0 0 0
    rw [coupledResidual2_def, hpt, hlap, norm_zero, Complex.norm_exp_ofReal_mul_I] at hres2
    push_cast at hres2; simp only [mul_zero, add_zero, zero_mul, Complex.exp_zero] at hres2
    have h1 : (1 : ℂ) = 0 := by linear_combination hres2 - Complex.I_mul_I
    exact one_ne_zero h1

end SwapAndCounterexamples

end Papers.arxiv_0806_4929
