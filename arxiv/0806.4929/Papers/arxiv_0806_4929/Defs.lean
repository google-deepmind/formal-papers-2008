module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoping Xu, "Quadratic-Argument Approach
   to Nonlinear Schrodinger Equation and Coupled Ones", arXiv:0806.4929 (v1),
   https://arxiv.org/abs/0806.4929v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Core Definitions for the Two-Dimensional Cubic Nonlinear Schrödinger Equations

This module defines the coordinate differential operators, classical `C^2` solution predicates,
Euclidean Laplacian bridge, polar amplitude-phase representation, complex-power identities on the
positive real ray, and point-symmetry operators for the single and coupled two-dimensional cubic
nonlinear Schrödinger equations studied in Xiaoping Xu, `arXiv:0806.4929v1`.

## Main declarations

* `Papers.arxiv_0806_4929.uncurry3`: uncurried map `ℝ × ℝ × ℝ → α` associated with a function
  `f : ℝ → ℝ → ℝ → α` of propagation variable `t` and transverse coordinates `(x, y)`.
* `Papers.arxiv_0806_4929.partialT`, `partialX`, `partialY`, `partialXX`, `partialYY`,
  `transverseLaplacian`: first and second coordinate partial derivatives and planar Laplacian.
* `Papers.arxiv_0806_4929.transverseLaplacian_eq_laplacian`: identification of
  `transverseLaplacian` with `InnerProductSpace.laplacian` on `EuclideanSpace ℝ (Fin 2)` for `C^2`
  fields.
* `Papers.arxiv_0806_4929.nlsResidual`, `SolvesNLSAt`: residual and classical `C^2` pointwise
  solution predicate for the two-dimensional cubic nonlinear Schrödinger equation.
* `Papers.arxiv_0806_4929.coupledResidual1`, `coupledResidual2`, `SolvesCoupledNLSAt`: residuals
  and classical `C^2` pointwise solution predicate for the coupled two-dimensional cubic nonlinear
  Schrödinger system.
* `Papers.arxiv_0806_4929.polarWave`: polar amplitude-phase representation `ξ(t, x, y) e^{i φ}`.
* `Papers.arxiv_0806_4929.symmetryT1`, `symmetryT2`, `coupledSymmetryT1Psi`,
  `coupledSymmetryT1Phi`, `coupledSymmetryT2Psi`, `coupledSymmetryT2Phi`: scaling-rotation and
  Galilean boost symmetry operators.

## Source correspondence

* `main.tex` (`arXiv:0806.4929v1`):
  - Section 1, eq. `(1.1)` (lines 97–104): `nlsResidual`, `SolvesNLSAt`.
  - Section 1, eqs. `(1.2)`–`(1.3)` (lines 120–127): `coupledResidual1`, `coupledResidual2`,
    `SolvesCoupledNLSAt`.
  - Section 1, smoothness convention (lines 157–160, 202–206): `ContDiffAt ℝ 2 (uncurry3 ·)`
    requirement inside `SolvesNLSAt` and `SolvesCoupledNLSAt`.
  - Section 1, eqs. `(1.4)`–`(1.9)` (lines 163–195): `symmetryT1`, `symmetryT2`,
    `coupledSymmetryT1Psi`, `coupledSymmetryT1Phi`, `coupledSymmetryT2Psi`, `coupledSymmetryT2Phi`,
    `coupledSymmetryT2PhiPrinted`.
  - Section 2, eq. `(2.1)` (line 222) and Section 3, eq. `(3.1)` (line 472): `polarWave`.

## Formalization notes

In `main.tex` line 193, eq. `(1.9)` prints `+(d_1^2 + d_3^2) t` in the phase of `T_2(φ)` rather
than `-(d_1^2 + d_3^2) t` as in eqs. `(1.5)` and `(1.8)`. Both the repaired operator
`coupledSymmetryT2Phi` and the printed operator `coupledSymmetryT2PhiPrinted` are defined here so
that invariance of the repair and a concrete counterexample to the printed sign can be proved in
`Symmetries.lean`. See `Papers/arxiv_0806_4929/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0806_4929

open Complex Filter InnerProductSpace Laplacian

section Uncurry

variable {α : Type*}

/-- Uncurried representation `(t, (x, y)) ↦ f t x y` on `ℝ × ℝ × ℝ` of a function of one
propagation variable and two transverse spatial variables. -/
@[expose]
def uncurry3 (f : ℝ → ℝ → ℝ → α) (p : ℝ × ℝ × ℝ) : α :=
  f p.1 p.2.1 p.2.2

theorem uncurry3_def (f : ℝ → ℝ → ℝ → α) :
    uncurry3 f = fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2 := by
  rfl

@[simp]
theorem uncurry3_apply (f : ℝ → ℝ → ℝ → α) (t x y : ℝ) :
    uncurry3 f (t, x, y) = f t x y := by
  rfl

@[simp]
theorem uncurry3_zero [Zero α] : uncurry3 (fun _ _ _ : ℝ ↦ (0 : α)) = 0 := by
  rfl

end Uncurry

section DifferentialOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First partial derivative with respect to the propagation variable `t`. -/
noncomputable def partialT (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) : E :=
  deriv (fun τ ↦ f τ x y) t

theorem partialT_def (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) :
    partialT f t x y = deriv (fun τ ↦ f τ x y) t := by
  rfl

/-- First partial derivative with respect to the first transverse spatial coordinate `x`. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) : E :=
  deriv (fun ξ ↦ f t ξ y) x

theorem partialX_def (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) :
    partialX f t x y = deriv (fun ξ ↦ f t ξ y) x := by
  rfl

/-- First partial derivative with respect to the second transverse spatial coordinate `y`. -/
noncomputable def partialY (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) : E :=
  deriv (fun η ↦ f t x η) y

theorem partialY_def (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) :
    partialY f t x y = deriv (fun η ↦ f t x η) y := by
  rfl

/-- Second partial derivative with respect to the first transverse spatial coordinate `x`. -/
noncomputable def partialXX (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) : E :=
  deriv (fun ξ ↦ partialX f t ξ y) x

theorem partialXX_def (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) :
    partialXX f t x y = deriv (fun ξ ↦ partialX f t ξ y) x := by
  rfl

/-- Second partial derivative with respect to the second transverse spatial coordinate `y`. -/
noncomputable def partialYY (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) : E :=
  deriv (fun η ↦ partialY f t x η) y

theorem partialYY_def (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) :
    partialYY f t x y = deriv (fun η ↦ partialY f t x η) y := by
  rfl

/-- Transverse two-dimensional Laplacian `f_{xx} + f_{yy}` in the `(x, y)` plane. -/
noncomputable def transverseLaplacian (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) : E :=
  partialXX f t x y + partialYY f t x y

theorem transverseLaplacian_def (f : ℝ → ℝ → ℝ → E) (t x y : ℝ) :
    transverseLaplacian f t x y = partialXX f t x y + partialYY f t x y := by
  rfl

@[simp]
theorem partialT_const (v : E) (t x y : ℝ) : partialT (fun _ _ _ ↦ v) t x y = 0 := by
  exact deriv_const t v

@[simp]
theorem partialX_const (v : E) (t x y : ℝ) : partialX (fun _ _ _ ↦ v) t x y = 0 := by
  exact deriv_const x v

@[simp]
theorem partialY_const (v : E) (t x y : ℝ) : partialY (fun _ _ _ ↦ v) t x y = 0 := by
  exact deriv_const y v

@[simp]
theorem partialXX_const (v : E) (t x y : ℝ) : partialXX (fun _ _ _ ↦ v) t x y = 0 := by
  rw [partialXX_def]
  simp [partialX_const]

@[simp]
theorem partialYY_const (v : E) (t x y : ℝ) : partialYY (fun _ _ _ ↦ v) t x y = 0 := by
  rw [partialYY_def]
  simp [partialY_const]

@[simp]
theorem transverseLaplacian_const (v : E) (t x y : ℝ) :
    transverseLaplacian (fun _ _ _ ↦ v) t x y = 0 := by
  rw [transverseLaplacian_def, partialXX_const, partialYY_const, add_zero]

/-- Local congruence of `partialT` under eventual equality of `uncurry3`. -/
theorem partialT_congr_nhds {f g : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (h : uncurry3 f =ᶠ[nhds (t, x, y)] uncurry3 g) :
    partialT f t x y = partialT g t x y := by
  have h1 : ContinuousAt (fun τ : ℝ ↦ (τ, x, y)) t := by fun_prop
  exact Filter.EventuallyEq.deriv_eq (h.comp_tendsto h1)

/-- Local congruence of `partialX` under eventual equality of `uncurry3`. -/
theorem partialX_congr_nhds {f g : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (h : uncurry3 f =ᶠ[nhds (t, x, y)] uncurry3 g) :
    partialX f t x y = partialX g t x y := by
  have h1 : ContinuousAt (fun ξ : ℝ ↦ (t, ξ, y)) x := by fun_prop
  exact Filter.EventuallyEq.deriv_eq (h.comp_tendsto h1)

/-- Local congruence of `partialY` under eventual equality of `uncurry3`. -/
theorem partialY_congr_nhds {f g : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (h : uncurry3 f =ᶠ[nhds (t, x, y)] uncurry3 g) :
    partialY f t x y = partialY g t x y := by
  have h1 : ContinuousAt (fun η : ℝ ↦ (t, x, η)) y := by fun_prop
  exact Filter.EventuallyEq.deriv_eq (h.comp_tendsto h1)

/-- Local congruence of `partialXX` under eventual equality of `uncurry3`. -/
theorem partialXX_congr_nhds {f g : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (h : uncurry3 f =ᶠ[nhds (t, x, y)] uncurry3 g) :
    partialXX f t x y = partialXX g t x y := by
  have hopen : ∀ᶠ p in nhds (t, x, y), uncurry3 f =ᶠ[nhds p] uncurry3 g := h.eventually_nhds
  have h1 : ContinuousAt (fun ξ : ℝ ↦ (t, ξ, y)) x := by fun_prop
  have hpx : (fun ξ ↦ partialX f t ξ y) =ᶠ[nhds x] fun ξ ↦ partialX g t ξ y :=
    (Tendsto.eventually h1 hopen).mono fun ξ hξ ↦ partialX_congr_nhds hξ
  exact Filter.EventuallyEq.deriv_eq hpx

/-- Local congruence of `partialYY` under eventual equality of `uncurry3`. -/
theorem partialYY_congr_nhds {f g : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (h : uncurry3 f =ᶠ[nhds (t, x, y)] uncurry3 g) :
    partialYY f t x y = partialYY g t x y := by
  have hopen : ∀ᶠ p in nhds (t, x, y), uncurry3 f =ᶠ[nhds p] uncurry3 g := h.eventually_nhds
  have h1 : ContinuousAt (fun η : ℝ ↦ (t, x, η)) y := by fun_prop
  have hpy : (fun η ↦ partialY f t x η) =ᶠ[nhds y] fun η ↦ partialY g t x η :=
    (Tendsto.eventually h1 hopen).mono fun η hη ↦ partialY_congr_nhds hη
  exact Filter.EventuallyEq.deriv_eq hpy

/-- Local congruence of `transverseLaplacian` under eventual equality of `uncurry3`. -/
theorem transverseLaplacian_congr_nhds {f g : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (h : uncurry3 f =ᶠ[nhds (t, x, y)] uncurry3 g) :
    transverseLaplacian f t x y = transverseLaplacian g t x y := by
  rw [transverseLaplacian_def, transverseLaplacian_def, partialXX_congr_nhds h,
    partialYY_congr_nhds h]

/-- First partial derivative `partialT` expressed via the Fréchet derivative of `uncurry3`. -/
theorem partialT_eq_fderiv {f : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (t, x, y)) :
    partialT f t x y = fderiv ℝ (uncurry3 f) (t, x, y) (1, (0, 0)) := by
  have hemb : HasDerivAt (fun τ : ℝ ↦ (τ, (x, y))) (1, (0, 0)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, y))
  exact (hf.hasFDerivAt.comp_hasDerivAt t hemb).deriv

/-- First partial derivative `partialX` expressed via the Fréchet derivative of `uncurry3`. -/
theorem partialX_eq_fderiv {f : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (t, x, y)) :
    partialX f t x y = fderiv ℝ (uncurry3 f) (t, x, y) (0, (1, 0)) := by
  have hemb : HasDerivAt (fun ξ : ℝ ↦ (t, (ξ, y))) (0, (1, 0)) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact (hf.hasFDerivAt.comp_hasDerivAt x hemb).deriv

/-- First partial derivative `partialY` expressed via the Fréchet derivative of `uncurry3`. -/
theorem partialY_eq_fderiv {f : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (hf : DifferentiableAt ℝ (uncurry3 f) (t, x, y)) :
    partialY f t x y = fderiv ℝ (uncurry3 f) (t, x, y) (0, (0, 1)) := by
  have hemb : HasDerivAt (fun η : ℝ ↦ (t, (x, η))) (0, (0, 1)) y :=
    (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact (hf.hasFDerivAt.comp_hasDerivAt y hemb).deriv

/-- Second partial derivative `partialXX` expressed via the second Fréchet derivative of
`uncurry3` for a `C^2` function. -/
theorem partialXX_eq_fderiv_fderiv {f : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (t, x, y)) :
    partialXX f t x y =
      fderiv ℝ (fderiv ℝ (uncurry3 f)) (t, x, y) (0, (1, 0)) (0, (1, 0)) := by
  have hdiff : ∀ᶠ p in nhds (t, x, y), DifferentiableAt ℝ (uncurry3 f) p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have h1 : ContinuousAt (fun ξ : ℝ ↦ (t, ξ, y)) x := by fun_prop
  have heq : (fun ξ ↦ partialX f t ξ y) =ᶠ[nhds x]
      fun ξ ↦ fderiv ℝ (uncurry3 f) (t, ξ, y) (0, (1, 0)) :=
    (Tendsto.eventually h1 hdiff).mono fun ξ hξ ↦ partialX_eq_fderiv hξ
  rw [partialXX_def, Filter.EventuallyEq.deriv_eq heq]
  have hfd : HasFDerivAt (fun p ↦ fderiv ℝ (uncurry3 f) p (0, (1, 0)))
      ((fderiv ℝ (fderiv ℝ (uncurry3 f)) (t, x, y)).flip (0, (1, 0))) (t, x, y) :=
    hf.hasFDerivAt_fderiv_apply (by norm_num) (0, (1, 0))
  have hemb : HasDerivAt (fun ξ : ℝ ↦ (t, (ξ, y))) (0, (1, 0)) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact (hfd.comp_hasDerivAt x hemb).deriv

/-- Second partial derivative `partialYY` expressed via the second Fréchet derivative of
`uncurry3` for a `C^2` function. -/
theorem partialYY_eq_fderiv_fderiv {f : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (t, x, y)) :
    partialYY f t x y =
      fderiv ℝ (fderiv ℝ (uncurry3 f)) (t, x, y) (0, (0, 1)) (0, (0, 1)) := by
  have hdiff : ∀ᶠ p in nhds (t, x, y), DifferentiableAt ℝ (uncurry3 f) p :=
    (hf.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have h1 : ContinuousAt (fun η : ℝ ↦ (t, x, η)) y := by fun_prop
  have heq : (fun η ↦ partialY f t x η) =ᶠ[nhds y]
      fun η ↦ fderiv ℝ (uncurry3 f) (t, x, η) (0, (0, 1)) :=
    (Tendsto.eventually h1 hdiff).mono fun η hη ↦ partialY_eq_fderiv hη
  rw [partialYY_def, Filter.EventuallyEq.deriv_eq heq]
  have hfd : HasFDerivAt (fun p ↦ fderiv ℝ (uncurry3 f) p (0, (0, 1)))
      ((fderiv ℝ (fderiv ℝ (uncurry3 f)) (t, x, y)).flip (0, (0, 1))) (t, x, y) :=
    hf.hasFDerivAt_fderiv_apply (by norm_num) (0, (0, 1))
  have hemb : HasDerivAt (fun η : ℝ ↦ (t, (x, η))) (0, (0, 1)) y :=
    (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact (hfd.comp_hasDerivAt y hemb).deriv

/-- For a `C^2` field, `transverseLaplacian f t x y` coincides with the canonical Euclidean
Laplacian `Δ` on `EuclideanSpace ℝ (Fin 2)` evaluated at `(x, y)`. -/
theorem transverseLaplacian_eq_laplacian {f : ℝ → ℝ → ℝ → E} {t x y : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry3 f) (t, x, y)) :
    transverseLaplacian f t x y =
      Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ f t (q 0) (q 1)) (WithLp.toLp 2 ![x, y]) := by
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ :=
    (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1))
  let emb : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ := (fun _ ↦ (t, (0, 0))) + ⇑L
  have hemb_eq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ f t (q 0) (q 1)) = uncurry3 f ∘ emb := by
    ext q
    simp [emb, L, uncurry3]
  have hq₀ : emb q₀ = (t, x, y) := by
    ext <;> simp [emb, L, q₀]
  have hemb_cd : ContDiff ℝ 2 emb := contDiff_const.add L.contDiff
  have hf_emb : ContDiffAt ℝ 2 (uncurry3 f) (emb q₀) := by rwa [hq₀]
  have hfderiv_emb : ∀ q, fderiv ℝ emb q = L := fun q ↦ by
    simpa using ((hasFDerivAt_const (t, (0, 0)) q).add (L.hasFDerivAt (x := q))).fderiv
  have hfderiv2_emb : fderiv ℝ (fderiv ℝ emb) q₀ = 0 := by
    rw [show fderiv ℝ emb = fun _ ↦ L from funext hfderiv_emb]
    exact fderiv_const_apply L
  rw [hemb_eq,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (uncurry3 f ∘ emb) (EuclideanSpace.basisFun (Fin 2) ℝ)) q₀,
    Fin.sum_univ_two, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [TauCeti.fderiv_fderiv_comp_apply hf_emb hemb_cd.contDiffAt,
    TauCeti.fderiv_fderiv_comp_apply hf_emb hemb_cd.contDiffAt]
  rw [hq₀, hfderiv_emb q₀, hfderiv2_emb]
  have hb0 : L (EuclideanSpace.basisFun (Fin 2) ℝ 0) = (0, (1, 0)) := by
    ext <;> simp [L, EuclideanSpace.basisFun_apply]
  have hb1 : L (EuclideanSpace.basisFun (Fin 2) ℝ 1) = (0, (0, 1)) := by
    ext <;> simp [L, EuclideanSpace.basisFun_apply]
  rw [hb0, hb1, transverseLaplacian_def, partialXX_eq_fderiv_fderiv hf,
    partialYY_eq_fderiv_fderiv hf]
  simp

end DifferentialOperators

section EquationsAndSymmetries

/-- Pointwise residual `i \psi_t + c (\psi_{xx} + \psi_{yy}) + a |\psi|^2 \psi` of the
two-dimensional cubic nonlinear Schrödinger equation. -/
noncomputable def nlsResidual (a c : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  I * partialT ψ t x y + (c : ℂ) * transverseLaplacian ψ t x y +
    (a : ℂ) * ((‖ψ t x y‖ ^ 2 : ℝ) : ℂ) * ψ t x y

theorem nlsResidual_def (a c : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    nlsResidual a c ψ t x y =
      I * partialT ψ t x y + (c : ℂ) * transverseLaplacian ψ t x y +
        (a : ℂ) * ((‖ψ t x y‖ ^ 2 : ℝ) : ℂ) * ψ t x y := by
  rfl

/-- Classical `C^2` solution predicate at `(t, x, y)` for the two-dimensional cubic nonlinear
Schrödinger equation `i \psi_t + c (\psi_{xx} + \psi_{yy}) + a |\psi|^2 \psi = 0`. -/
def SolvesNLSAt (a c : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : Prop :=
  ContDiffAt ℝ 2 (uncurry3 ψ) (t, x, y) ∧ nlsResidual a c ψ t x y = 0

@[simp]
theorem solvesNLSAt_iff (a c : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    SolvesNLSAt a c ψ t x y ↔
      ContDiffAt ℝ 2 (uncurry3 ψ) (t, x, y) ∧ nlsResidual a c ψ t x y = 0 := by
  rfl

/-- The identically zero field solves the two-dimensional cubic nonlinear Schrödinger equation
everywhere. -/
theorem solvesNLSAt_zero (a c t x y : ℝ) :
    SolvesNLSAt a c (fun _ _ _ ↦ 0) t x y := by
  rw [solvesNLSAt_iff]
  refine ⟨contDiffAt_const, ?_⟩
  simp [nlsResidual_def]

/-- Local congruence of `SolvesNLSAt` under eventual equality on a neighborhood of `(t, x, y)`. -/
theorem solvesNLSAt_congr_nhds {a c : ℝ} {ψ₁ ψ₂ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (h : uncurry3 ψ₁ =ᶠ[nhds (t, x, y)] uncurry3 ψ₂) :
    SolvesNLSAt a c ψ₁ t x y ↔ SolvesNLSAt a c ψ₂ t x y := by
  have hpt : ψ₁ t x y = ψ₂ t x y := h.eq_of_nhds
  have hcd : ContDiffAt ℝ 2 (uncurry3 ψ₁) (t, x, y) ↔ ContDiffAt ℝ 2 (uncurry3 ψ₂) (t, x, y) :=
    ⟨fun hc ↦ hc.congr_of_eventuallyEq h.symm, fun hc ↦ hc.congr_of_eventuallyEq h⟩
  rw [solvesNLSAt_iff, solvesNLSAt_iff, hcd, nlsResidual_def, nlsResidual_def,
    partialT_congr_nhds h, transverseLaplacian_congr_nhds h, hpt]

/-- Equivalent formulation of `SolvesNLSAt` using the canonical Euclidean Laplacian `Δ` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem solvesNLSAt_iff_laplacian (a c : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    SolvesNLSAt a c ψ t x y ↔
      ContDiffAt ℝ 2 (uncurry3 ψ) (t, x, y) ∧
        I * partialT ψ t x y +
            (c : ℂ) * Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ ψ t (q 0) (q 1))
              (WithLp.toLp 2 ![x, y]) +
            (a : ℂ) * ((‖ψ t x y‖ ^ 2 : ℝ) : ℂ) * ψ t x y = 0 := by
  rw [solvesNLSAt_iff]
  refine and_congr_right fun hcd ↦ ?_
  rw [nlsResidual_def, transverseLaplacian_eq_laplacian hcd]

/-- Pointwise residual `i \psi_t + c_1 (\psi_{xx} + \psi_{yy}) +
(a_1 |\psi|^2 + b_1 |\varphi|^2) \psi` of the first coupled cubic nonlinear Schrödinger
equation. -/
noncomputable def coupledResidual1 (a₁ b₁ c₁ : ℝ)
    (ψ φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  I * partialT ψ t x y + (c₁ : ℂ) * transverseLaplacian ψ t x y +
    (((a₁ * ‖ψ t x y‖ ^ 2 + b₁ * ‖φ t x y‖ ^ 2 : ℝ) : ℂ)) * ψ t x y

theorem coupledResidual1_def (a₁ b₁ c₁ : ℝ) (ψ φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    coupledResidual1 a₁ b₁ c₁ ψ φ t x y =
      I * partialT ψ t x y + (c₁ : ℂ) * transverseLaplacian ψ t x y +
        (((a₁ * ‖ψ t x y‖ ^ 2 + b₁ * ‖φ t x y‖ ^ 2 : ℝ) : ℂ)) * ψ t x y := by
  rfl

/-- Pointwise residual `i \varphi_t + c_2 (\varphi_{xx} + \varphi_{yy}) +
(a_2 |\psi|^2 + b_2 |\varphi|^2) \varphi` of the second coupled cubic nonlinear Schrödinger
equation. -/
noncomputable def coupledResidual2 (a₂ b₂ c₂ : ℝ)
    (ψ φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  I * partialT φ t x y + (c₂ : ℂ) * transverseLaplacian φ t x y +
    (((a₂ * ‖ψ t x y‖ ^ 2 + b₂ * ‖φ t x y‖ ^ 2 : ℝ) : ℂ)) * φ t x y

theorem coupledResidual2_def (a₂ b₂ c₂ : ℝ) (ψ φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    coupledResidual2 a₂ b₂ c₂ ψ φ t x y =
      I * partialT φ t x y + (c₂ : ℂ) * transverseLaplacian φ t x y +
        (((a₂ * ‖ψ t x y‖ ^ 2 + b₂ * ‖φ t x y‖ ^ 2 : ℝ) : ℂ)) * φ t x y := by
  rfl

/-- Classical `C^2` solution predicate at `(t, x, y)` for the coupled two-dimensional cubic
nonlinear Schrödinger system. -/
def SolvesCoupledNLSAt (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (ψ φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : Prop :=
  ContDiffAt ℝ 2 (uncurry3 ψ) (t, x, y) ∧
    ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y) ∧
    coupledResidual1 a₁ b₁ c₁ ψ φ t x y = 0 ∧
    coupledResidual2 a₂ b₂ c₂ ψ φ t x y = 0

@[simp]
theorem solvesCoupledNLSAt_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (ψ φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ ψ φ t x y ↔
      ContDiffAt ℝ 2 (uncurry3 ψ) (t, x, y) ∧
        ContDiffAt ℝ 2 (uncurry3 φ) (t, x, y) ∧
        coupledResidual1 a₁ b₁ c₁ ψ φ t x y = 0 ∧
        coupledResidual2 a₂ b₂ c₂ ψ φ t x y = 0 := by
  rfl

/-- The identically zero pair solves the coupled two-dimensional cubic nonlinear Schrödinger system
everywhere. -/
theorem solvesCoupledNLSAt_zero (a₁ b₁ c₁ a₂ b₂ c₂ t x y : ℝ) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) t x y := by
  rw [solvesCoupledNLSAt_iff]
  refine ⟨contDiffAt_const, contDiffAt_const, ?_, ?_⟩ <;>
    simp [coupledResidual1_def, coupledResidual2_def]

/-- Local congruence of `SolvesCoupledNLSAt` under eventual equality of both components on a
neighborhood of `(t, x, y)`. -/
theorem solvesCoupledNLSAt_congr_nhds {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    {ψ₁ ψ₂ φ₁ φ₂ : ℝ → ℝ → ℝ → ℂ} {t x y : ℝ}
    (hψ : uncurry3 ψ₁ =ᶠ[nhds (t, x, y)] uncurry3 ψ₂)
    (hφ : uncurry3 φ₁ =ᶠ[nhds (t, x, y)] uncurry3 φ₂) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ ψ₁ φ₁ t x y ↔
      SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂ ψ₂ φ₂ t x y := by
  have hptψ : ψ₁ t x y = ψ₂ t x y := hψ.eq_of_nhds
  have hptφ : φ₁ t x y = φ₂ t x y := hφ.eq_of_nhds
  have hcdψ : ContDiffAt ℝ 2 (uncurry3 ψ₁) (t, x, y) ↔ ContDiffAt ℝ 2 (uncurry3 ψ₂) (t, x, y) :=
    ⟨fun hc ↦ hc.congr_of_eventuallyEq hψ.symm, fun hc ↦ hc.congr_of_eventuallyEq hψ⟩
  have hcdφ : ContDiffAt ℝ 2 (uncurry3 φ₁) (t, x, y) ↔ ContDiffAt ℝ 2 (uncurry3 φ₂) (t, x, y) :=
    ⟨fun hc ↦ hc.congr_of_eventuallyEq hφ.symm, fun hc ↦ hc.congr_of_eventuallyEq hφ⟩
  rw [solvesCoupledNLSAt_iff, solvesCoupledNLSAt_iff, hcdψ, hcdφ,
    coupledResidual1_def, coupledResidual1_def, coupledResidual2_def, coupledResidual2_def,
    partialT_congr_nhds hψ, partialT_congr_nhds hφ, transverseLaplacian_congr_nhds hψ,
    transverseLaplacian_congr_nhds hφ, hptψ, hptφ]

/-- Polar wave representation `\xi(t, x, y) \exp(i \phi(t, x, y))` with real amplitude `\xi` and
real phase `\phi`. -/
noncomputable def polarWave (ξ φ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℂ :=
  (ξ t x y : ℂ) * Complex.exp ((φ t x y : ℂ) * I)

theorem polarWave_def (ξ φ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    polarWave ξ φ t x y = (ξ t x y : ℂ) * Complex.exp ((φ t x y : ℂ) * I) := by
  rfl

@[simp]
theorem norm_polarWave_sq (ξ φ : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    ‖polarWave ξ φ t x y‖ ^ 2 = ξ t x y ^ 2 := by
  rw [polarWave_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]

/-- For a positive real base `0 < s` and real exponent coefficient `α`, the complex power
`(s : ℂ) ^ ((α : ℂ) * I)` equals `Complex.exp (((α * Real.log s : ℝ) : ℂ) * I)`. -/
theorem ofReal_cpow_mul_I {s : ℝ} (hs : 0 < s) (α : ℝ) :
    (s : ℂ) ^ ((α : ℂ) * I) = Complex.exp (((α * Real.log s : ℝ) : ℂ) * I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),
    ← Complex.ofReal_log hs.le]
  push_cast
  ring_nf

/-- For a positive real base `0 < s` and real exponent coefficient `α`, the complex power
`(s : ℂ) ^ ((α : ℂ) * I - 1 / 2)` equals `((1 / √s : ℝ) : ℂ) * exp((α log s) i)`. -/
theorem ofReal_cpow_mul_I_sub_half {s : ℝ} (hs : 0 < s) (α : ℝ) :
    (s : ℂ) ^ ((α : ℂ) * I - 1 / 2) =
      ((1 / Real.sqrt s : ℝ) : ℂ) * Complex.exp (((α * Real.log s : ℝ) : ℂ) * I) := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [Complex.cpow_def_of_ne_zero hs_ne, ← Complex.ofReal_log hs.le]
  have hexp_half : Complex.exp ((-((Real.log s : ℂ) / 2))) = ((1 / Real.sqrt s : ℝ) : ℂ) := by
    have hsqrt : Real.sqrt s = Real.exp (Real.log s / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs]
      ring_nf
    rw [show -((Real.log s : ℂ) / 2) = (((-(Real.log s / 2)) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_neg, ← hsqrt, one_div]
  have hsplit : (Real.log s : ℂ) * (↑α * I - 1 / 2) =
      -((Real.log s : ℂ) / 2) + ((α * Real.log s : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, hexp_half]

/-- Parabolic dilation, spatial rotation, time shift, and constant phase transformation `T_1` for
the single two-dimensional cubic nonlinear Schrödinger equation. -/
noncomputable def symmetryT1 (d d₁ d₂ d₃ : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  (d : ℂ) * Complex.exp ((d₃ : ℂ) * I) *
    ψ (d ^ 2 * t + d₂) (d * (x * Real.cos d₁ + y * Real.sin d₁))
      (d * (-x * Real.sin d₁ + y * Real.cos d₁))

theorem symmetryT1_def (d d₁ d₂ d₃ : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    symmetryT1 d d₁ d₂ d₃ ψ t x y =
      (d : ℂ) * Complex.exp ((d₃ : ℂ) * I) *
        ψ (d ^ 2 * t + d₂) (d * (x * Real.cos d₁ + y * Real.sin d₁))
          (d * (-x * Real.sin d₁ + y * Real.cos d₁)) := by
  rfl

/-- Galilean boost and spatial translation transformation `T_2` for the single two-dimensional
cubic nonlinear Schrödinger equation. -/
noncomputable def symmetryT2 (c d₁ d₂ d₃ d₄ : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  Complex.exp ((((2 * (d₁ * x + d₃ * y) - (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c) : ℝ) : ℂ) * I) *
    ψ t (x - d₁ * t + d₂) (y - d₃ * t + d₄)

theorem symmetryT2_def (c d₁ d₂ d₃ d₄ : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    symmetryT2 c d₁ d₂ d₃ d₄ ψ t x y =
      Complex.exp ((((2 * (d₁ * x + d₃ * y) - (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c) : ℝ) : ℂ) * I) *
        ψ t (x - d₁ * t + d₂) (y - d₃ * t + d₄) := by
  rfl

/-- First component `T_1(\psi)` of the parabolic dilation, spatial rotation, and phase symmetry of
the coupled two-dimensional cubic nonlinear Schrödinger system. -/
noncomputable def coupledSymmetryT1Psi (d d₁ d₂ d₃ : ℝ)
    (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  symmetryT1 d d₁ d₂ d₃ ψ t x y

theorem coupledSymmetryT1Psi_def (d d₁ d₂ d₃ : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    coupledSymmetryT1Psi d d₁ d₂ d₃ ψ t x y = symmetryT1 d d₁ d₂ d₃ ψ t x y := by
  rfl

/-- Second component `T_1(\varphi)` of the parabolic dilation, spatial rotation, and phase symmetry
of the coupled two-dimensional cubic nonlinear Schrödinger system. -/
noncomputable def coupledSymmetryT1Phi (d d₁ d₂ d₄ : ℝ)
    (φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  symmetryT1 d d₁ d₂ d₄ φ t x y

theorem coupledSymmetryT1Phi_def (d d₁ d₂ d₄ : ℝ) (φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    coupledSymmetryT1Phi d d₁ d₂ d₄ φ t x y = symmetryT1 d d₁ d₂ d₄ φ t x y := by
  rfl

/-- First component `T_2(\psi)` of the Galilean boost symmetry of the coupled two-dimensional cubic
nonlinear Schrödinger system. -/
noncomputable def coupledSymmetryT2Psi (c₁ d₁ d₂ d₃ d₄ : ℝ)
    (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  symmetryT2 c₁ d₁ d₂ d₃ d₄ ψ t x y

theorem coupledSymmetryT2Psi_def (c₁ d₁ d₂ d₃ d₄ : ℝ) (ψ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    coupledSymmetryT2Psi c₁ d₁ d₂ d₃ d₄ ψ t x y = symmetryT2 c₁ d₁ d₂ d₃ d₄ ψ t x y := by
  rfl

/-- Repaired second component `T_2(\varphi)` of the Galilean boost symmetry of the coupled
two-dimensional cubic nonlinear Schrödinger system, with `-(d_1^2 + d_3^2) t` in the phase. -/
noncomputable def coupledSymmetryT2Phi (c₂ d₁ d₂ d₃ d₄ : ℝ)
    (φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  symmetryT2 c₂ d₁ d₂ d₃ d₄ φ t x y

theorem coupledSymmetryT2Phi_def (c₂ d₁ d₂ d₃ d₄ : ℝ) (φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    coupledSymmetryT2Phi c₂ d₁ d₂ d₃ d₄ φ t x y = symmetryT2 c₂ d₁ d₂ d₃ d₄ φ t x y := by
  rfl

/-- Literal transcription of the printed formula for `T_2(\varphi)` with `+(d_1^2 + d_3^2) t` in
the phase, used to exhibit a counterexample to the printed sign. -/
noncomputable def coupledSymmetryT2PhiPrinted (c₂ d₁ d₂ d₃ d₄ : ℝ)
    (φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) : ℂ :=
  Complex.exp ((((2 * (d₁ * x + d₃ * y) + (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c₂) : ℝ) : ℂ) * I) *
    φ t (x - d₁ * t + d₂) (y - d₃ * t + d₄)

theorem coupledSymmetryT2PhiPrinted_def (c₂ d₁ d₂ d₃ d₄ : ℝ)
    (φ : ℝ → ℝ → ℝ → ℂ) (t x y : ℝ) :
    coupledSymmetryT2PhiPrinted c₂ d₁ d₂ d₃ d₄ φ t x y =
      Complex.exp ((((2 * (d₁ * x + d₃ * y) + (d₁ ^ 2 + d₃ ^ 2) * t) / (4 * c₂) : ℝ) : ℂ) * I) *
        φ t (x - d₁ * t + d₂) (y - d₃ * t + d₄) := by
  rfl

end EquationsAndSymmetries

end Papers.arxiv_0806_4929
