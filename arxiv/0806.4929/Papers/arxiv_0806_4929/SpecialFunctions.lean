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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Special-Function Cubic ODEs, Inverse-Distance Laplacian, and Separatrix Limits

This module proves `C^2` regularity, autonomous cubic second-derivative differential equations,
two-sided hyperbolic separatrix limits, and shifted two-dimensional inverse-distance Laplacian
identities for the profile functions used to construct exact solutions of the single and coupled
two-dimensional cubic nonlinear Schrödinger equations in Xiaoping Xu, `arXiv:0806.4929v1`.

## Main declarations

* `Papers.arxiv_0806_4929.contDiffAt_inv_self`, `deriv_deriv_inv_self`: `C^2` regularity and
  cubic second-derivative identity `(1 / s)'' = 2 (1 / s)^3` for `s ≠ 0`.
* `Papers.arxiv_0806_4929.contDiffAt_tan`, `deriv_deriv_tan`, `contDiffAt_inv_cos`,
  `deriv_deriv_inv_cos`: `C^2` regularity and cubic second-derivative identities for `\tan` and
  `\sec` away from zeros of `\cos`.
* `Papers.arxiv_0806_4929.contDiffAt_coth`, `deriv_deriv_coth`, `contDiffAt_inv_sinh`,
  `deriv_deriv_inv_sinh`: `C^2` regularity and cubic second-derivative identities for `\coth` and
  `\mathrm{csch}` away from `0`.
* `Papers.arxiv_0806_4929.contDiff_jacobiSnExt`, `contDiff_jacobiCnExt`, `contDiff_jacobiDnExt`,
  `deriv_deriv_jacobiSnExt`, `deriv_deriv_jacobiCnExt`, `deriv_deriv_jacobiDnExt`: global `C^2`
  regularity and cubic second-derivative ODEs for `jacobiSnExt`, `jacobiCnExt`, and `jacobiDnExt`
  across all real moduli.
* `Papers.arxiv_0806_4929.not_deriv_deriv_jacobiCnExt_printed`,
  `exists_sq_lt_one_not_deriv_deriv_jacobiCnExt_printed`: counterexamples to the printed quadratic
  exponent in the `\mathrm{cn}` second-derivative formula at `m = 1` and at `m = 1 / 2`.
* `Papers.arxiv_0806_4929.tendsto_jacobiSnExt_nhds_one`, `tendsto_jacobiCnExt_nhds_one`,
  `tendsto_jacobiDnExt_nhds_one`: two-sided hyperbolic separatrix limits as `m → 1`.
* `Papers.arxiv_0806_4929.planarLaplacian`, `contDiffAt_inv_sqrt_shifted`,
  `laplacian2D_inv_sqrt_shifted`, `contDiffAt_sqrt_div_shifted`, `laplacian2D_sqrt_div_shifted`:
  two-dimensional Laplacian of shifted inverse-distance profiles.

## Source correspondence

* `main.tex` (`arXiv:0806.4929v1`):
  - Section 2, eq. `(2.9)` (lines 260–261): `contDiffAt_inv_self`, `deriv_deriv_inv_self`,
    `contDiffAt_inv_sqrt_shifted`, `laplacian2D_inv_sqrt_shifted`, `contDiffAt_sqrt_div_shifted`,
    `laplacian2D_sqrt_div_shifted`.
  - Section 2, eq. `(2.10)` (lines 264–265): `contDiffAt_tan`, `deriv_deriv_tan`,
    `contDiffAt_inv_cos`, `deriv_deriv_inv_cos`.
  - Section 2, eq. `(2.11)` (lines 266–267): `contDiffAt_coth`, `deriv_deriv_coth`,
    `contDiffAt_inv_sinh`, `deriv_deriv_inv_sinh`.
  - Section 2, eqs. `(2.12)`–`(2.15)` (lines 269–273): `contDiff_jacobiSnExt`,
    `contDiff_jacobiCnExt`, `contDiff_jacobiDnExt`, `deriv_deriv_jacobiSnExt`,
    `deriv_deriv_jacobiCnExt`, `deriv_deriv_jacobiDnExt`.
  - Section 2, eq. `(2.16)` (lines 275–276): `tendsto_jacobiSnExt_nhds_one`,
    `tendsto_jacobiCnExt_nhds_one`, `tendsto_jacobiDnExt_nhds_one`.

## Formalization notes

In `main.tex` line 272, eq. `(2.14)` prints `{(\mathrm{cn}\, s)'}' = -2 m^2 \mathrm{cn}^2 s +
(2 m^2 - 1) \mathrm{cn}\, s` with exponent `2` on the leading `\mathrm{cn}` term instead of `3`
(subsequent solution formulas `(2.22)`, `(2.26)`, `(2.57)`, `(2.66)`, `(3.21)`, `(3.33)`–`(3.34)`,
`(3.98)`, and `(3.114)`–`(3.115)` use the cubic identity). Both the repaired cubic identity
`deriv_deriv_jacobiCnExt` and concrete counterexamples `not_deriv_deriv_jacobiCnExt_printed` (at
`m = 1, s = 1`) and `exists_sq_lt_one_not_deriv_deriv_jacobiCnExt_printed` (at `m = 1 / 2` in the
classical regime `0 < m` and `m ^ 2 < 1`) are proved below. See
`Papers/arxiv_0806_4929/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0806_4929

open Filter
open scoped Topology

/-- The reciprocal function `u ↦ 1 / u` is `C^2` at every nonzero real point `s`. -/
theorem contDiffAt_inv_self {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ 2 (fun u : ℝ ↦ 1 / u) s :=
  contDiffAt_const.div contDiffAt_id hs

/-- Second derivative `(1 / s)'' = 2 (1 / s)^3` at every nonzero real point `s`. -/
theorem deriv_deriv_inv_self {s : ℝ} (hs : s ≠ 0) :
    deriv (deriv (fun u : ℝ ↦ 1 / u)) s = 2 * (1 / s) ^ 3 := by
  have hd1 : deriv (fun u : ℝ ↦ 1 / u) =ᶠ[𝓝 s] fun u : ℝ ↦ -(u ^ 2)⁻¹ := by
    rw [funext one_div]
    filter_upwards [isOpen_ne.mem_nhds hs] with u hu
    exact (hasDerivAt_inv hu).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  refine ((((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs)).neg).congr_deriv ?_).deriv
  field_simp [hs]
  ring

/-- The real tangent function is `C^2` at every point `s` where `\cos s \ne 0`. -/
theorem contDiffAt_tan {s : ℝ} (hcos : Real.cos s ≠ 0) :
    ContDiffAt ℝ 2 Real.tan s := by
  rw [funext Real.tan_eq_sin_div_cos]
  exact Real.contDiff_sin.contDiffAt.div Real.contDiff_cos.contDiffAt hcos

/-- Cubic second-derivative identity `(\tan s)'' = 2 (\tan^3 s + \tan s)` where `\cos s \ne 0`. -/
theorem deriv_deriv_tan {s : ℝ} (hcos : Real.cos s ≠ 0) :
    deriv (deriv Real.tan) s = 2 * (Real.tan s ^ 3 + Real.tan s) := by
  have htan_deriv : ∀ {u : ℝ}, Real.cos u ≠ 0 →
      HasDerivAt Real.tan (Real.tan u ^ 2 + 1) u := by
    intro u hu
    refine (Real.hasDerivAt_tan hu).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hu]
    linarith [Real.sin_sq_add_cos_sq u]
  have hd1 : deriv Real.tan =ᶠ[𝓝 s] fun u ↦ Real.tan u ^ 2 + 1 := by
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hcos] with u hu
    exact (htan_deriv hu).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  refine ((((htan_deriv hcos).pow 2).add (hasDerivAt_const s (1 : ℝ))).congr_deriv ?_).deriv
  ring

/-- The secant function `u ↦ (\cos u)⁻¹` is `C^2` at every point `s` where `\cos s \ne 0`. -/
theorem contDiffAt_inv_cos {s : ℝ} (hcos : Real.cos s ≠ 0) :
    ContDiffAt ℝ 2 (fun u : ℝ ↦ (Real.cos u)⁻¹) s :=
  Real.contDiff_cos.contDiffAt.inv hcos

/-- Cubic second-derivative identity `((\cos s)⁻¹)'' = 2 ((\cos s)⁻¹)^3 - (\cos s)⁻¹` where
`\cos s \ne 0`. -/
theorem deriv_deriv_inv_cos {s : ℝ} (hcos : Real.cos s ≠ 0) :
    deriv (deriv fun u : ℝ ↦ (Real.cos u)⁻¹) s =
      2 * (Real.cos s)⁻¹ ^ 3 - (Real.cos s)⁻¹ := by
  have hsec_deriv : ∀ {u : ℝ}, Real.cos u ≠ 0 →
      HasDerivAt (fun v : ℝ ↦ (Real.cos v)⁻¹) (Real.tan u * (Real.cos u)⁻¹) u := by
    intro u hu
    refine ((Real.hasDerivAt_cos u).inv hu).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hu]
  have hd1 : deriv (fun v : ℝ ↦ (Real.cos v)⁻¹) =ᶠ[𝓝 s]
      fun u ↦ Real.tan u * (Real.cos u)⁻¹ := by
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hcos] with u hu
    exact (hsec_deriv hu).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  refine (((Real.hasDerivAt_tan hcos).mul (hsec_deriv hcos)).congr_deriv ?_).deriv
  rw [Real.tan_eq_sin_div_cos]
  have hpyth := Real.sin_sq_add_cos_sq s
  field_simp [hcos]
  linear_combination hpyth

/-- The hyperbolic cotangent `Real.coth` is `C^2` at every nonzero real point `s`. -/
theorem contDiffAt_coth {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ 2 Real.coth s := by
  rw [funext Real.coth_def]
  exact Real.contDiff_cosh.contDiffAt.div Real.contDiff_sinh.contDiffAt (Real.sinh_ne_zero.mpr hs)

/-- Cubic second-derivative identity `(\coth s)'' = 2 (\coth^3 s - \coth s)` for `s \ne 0`. -/
theorem deriv_deriv_coth {s : ℝ} (hs : s ≠ 0) :
    deriv (deriv Real.coth) s = 2 * (Real.coth s ^ 3 - Real.coth s) := by
  have hcoth_deriv : ∀ {u : ℝ}, u ≠ 0 → HasDerivAt Real.coth (1 - Real.coth u ^ 2) u := by
    intro u hu
    refine (Real.hasDerivAt_coth hu).congr_deriv ?_
    rw [neg_div, ← Real.coth_sq_sub_one hu]
    ring
  have hd1 : deriv Real.coth =ᶠ[𝓝 s] fun u ↦ 1 - Real.coth u ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hs] with u hu
    exact (hcoth_deriv hu).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  refine (((hasDerivAt_const s (1 : ℝ)).sub ((hcoth_deriv hs).pow 2)).congr_deriv ?_).deriv
  ring

/-- The hyperbolic cosecant `u ↦ (\sinh u)⁻¹` is `C^2` at every nonzero real point `s`. -/
theorem contDiffAt_inv_sinh {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ 2 (fun u : ℝ ↦ (Real.sinh u)⁻¹) s :=
  Real.contDiff_sinh.contDiffAt.inv (Real.sinh_ne_zero.mpr hs)

/-- Cubic second-derivative identity `((\sinh s)⁻¹)'' = 2 ((\sinh s)⁻¹)^3 + (\sinh s)⁻¹` for
`s \ne 0`. -/
theorem deriv_deriv_inv_sinh {s : ℝ} (hs : s ≠ 0) :
    deriv (deriv fun u : ℝ ↦ (Real.sinh u)⁻¹) s =
      2 * (Real.sinh s)⁻¹ ^ 3 + (Real.sinh s)⁻¹ := by
  have hcsch_deriv : ∀ {u : ℝ}, u ≠ 0 →
      HasDerivAt (fun v : ℝ ↦ (Real.sinh v)⁻¹) (-Real.coth u * (Real.sinh u)⁻¹) u := by
    intro u hu
    have hsh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
    refine ((Real.hasDerivAt_sinh u).inv hsh).congr_deriv ?_
    rw [Real.coth_def]
    field_simp [hsh]
  have hd1 : deriv (fun v : ℝ ↦ (Real.sinh v)⁻¹) =ᶠ[𝓝 s]
      fun u ↦ -Real.coth u * (Real.sinh u)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hs] with u hu
    exact (hcsch_deriv hu).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  refine ((((Real.hasDerivAt_coth hs).neg).mul (hcsch_deriv hs)).congr_deriv ?_).deriv
  simp only [Pi.neg_apply, Real.coth_def]
  have hsh : Real.sinh s ≠ 0 := Real.sinh_ne_zero.mpr hs
  have hpyth := Real.cosh_sq_sub_sinh_sq s
  field_simp [hsh]
  linear_combination hpyth

/-- The extended Jacobi elliptic function `jacobiSnExt m` is globally `C^2` on `ℝ` for every real
modulus `m`. -/
theorem contDiff_jacobiSnExt (m : ℝ) : ContDiff ℝ 2 (TauCeti.Real.jacobiSnExt m) :=
  contDiff_iff_contDiffAt.mpr fun u ↦ (TauCeti.Real.analyticAt_jacobiSnExt m u).contDiffAt

/-- The extended Jacobi elliptic function `jacobiCnExt m` is globally `C^2` on `ℝ` for every real
modulus `m`. -/
theorem contDiff_jacobiCnExt (m : ℝ) : ContDiff ℝ 2 (TauCeti.Real.jacobiCnExt m) :=
  contDiff_iff_contDiffAt.mpr fun u ↦ (TauCeti.Real.analyticAt_jacobiCnExt m u).contDiffAt

/-- The extended Jacobi elliptic function `jacobiDnExt m` is globally `C^2` on `ℝ` for every real
modulus `m`. -/
theorem contDiff_jacobiDnExt (m : ℝ) : ContDiff ℝ 2 (TauCeti.Real.jacobiDnExt m) :=
  contDiff_iff_contDiffAt.mpr fun u ↦ (TauCeti.Real.analyticAt_jacobiDnExt m u).contDiffAt

/-- Universal cubic second-derivative ODE `(\mathrm{sn}\, s)'' = 2 m^2 \mathrm{sn}^3 s -
(1 + m^2) \mathrm{sn}\, s` for every real modulus `m` and argument `s`. -/
theorem deriv_deriv_jacobiSnExt (m s : ℝ) :
    deriv (deriv (TauCeti.Real.jacobiSnExt m)) s =
      2 * m ^ 2 * TauCeti.Real.jacobiSnExt m s ^ 3 -
        (1 + m ^ 2) * TauCeti.Real.jacobiSnExt m s := by
  have hd1 : deriv (TauCeti.Real.jacobiSnExt m) =
      fun u ↦ TauCeti.Real.jacobiCnExt m u * TauCeti.Real.jacobiDnExt m u :=
    funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiSnExt m u).deriv
  rw [hd1]
  refine (((TauCeti.Real.hasDerivAt_jacobiCnExt m s).mul
    (TauCeti.Real.hasDerivAt_jacobiDnExt m s)).congr_deriv ?_).deriv
  have h1 := TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq m s
  have h2 := TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq m s
  linear_combination -(m ^ 2 * TauCeti.Real.jacobiSnExt m s) * h1 -
    TauCeti.Real.jacobiSnExt m s * h2

/-- Repaired universal cubic second-derivative ODE `(\mathrm{cn}\, s)'' = -2 m^2 \mathrm{cn}^3 s +
(2 m^2 - 1) \mathrm{cn}\, s` for every real modulus `m` and argument `s`. -/
theorem deriv_deriv_jacobiCnExt (m s : ℝ) :
    deriv (deriv (TauCeti.Real.jacobiCnExt m)) s =
      -2 * m ^ 2 * TauCeti.Real.jacobiCnExt m s ^ 3 +
        (2 * m ^ 2 - 1) * TauCeti.Real.jacobiCnExt m s := by
  have hd1 : deriv (TauCeti.Real.jacobiCnExt m) =
      fun u ↦ -TauCeti.Real.jacobiSnExt m u * TauCeti.Real.jacobiDnExt m u :=
    funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiCnExt m u).deriv
  rw [hd1]
  refine ((((TauCeti.Real.hasDerivAt_jacobiSnExt m s).neg).mul
    (TauCeti.Real.hasDerivAt_jacobiDnExt m s)).congr_deriv ?_).deriv
  simp only [Pi.neg_apply]
  have h1 := TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq m s
  have h2 := TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq m s
  linear_combination (2 * m ^ 2 * TauCeti.Real.jacobiCnExt m s) * h1 -
    TauCeti.Real.jacobiCnExt m s * h2

/-- Counterexample at `m = 1, s = 1` showing that replacing `\mathrm{cn}^3` by `\mathrm{cn}^2` in
the second derivative of `jacobiCnExt` is false. -/
theorem not_deriv_deriv_jacobiCnExt_printed :
    deriv (deriv (TauCeti.Real.jacobiCnExt 1)) 1 ≠
      -2 * (1 : ℝ) ^ 2 * TauCeti.Real.jacobiCnExt 1 1 ^ 2 +
        (2 * (1 : ℝ) ^ 2 - 1) * TauCeti.Real.jacobiCnExt 1 1 := by
  rw [deriv_deriv_jacobiCnExt 1 1]
  intro h
  have hc_val : TauCeti.Real.jacobiCnExt 1 1 = (Real.cosh 1)⁻¹ :=
    TauCeti.Real.jacobiCnExt_of_sq_eq_one (by norm_num) 1
  have hc_pos : 0 < TauCeti.Real.jacobiCnExt 1 1 := by
    rw [hc_val]
    exact inv_pos.mpr (Real.cosh_pos 1)
  have hc_lt : TauCeti.Real.jacobiCnExt 1 1 < 1 := by
    rw [hc_val]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr one_ne_zero)
  have hfac : TauCeti.Real.jacobiCnExt 1 1 ^ 2 * (1 - TauCeti.Real.jacobiCnExt 1 1) = 0 := by
    linarith
  exact (mul_pos (sq_pos_of_pos hc_pos) (sub_pos.mpr hc_lt)).ne' hfac

/-- Classical-modulus counterexample (`0 < m` and `m ^ 2 < 1`, witnessed at `m = 1 / 2`) showing
that replacing `\mathrm{cn}^3` by `\mathrm{cn}^2` in the second derivative of `jacobiCnExt` fails
inside the classical elliptic regime. -/
theorem exists_sq_lt_one_not_deriv_deriv_jacobiCnExt_printed :
    ∃ m s : ℝ, m ^ 2 < 1 ∧ 0 < m ∧
      deriv (deriv (TauCeti.Real.jacobiCnExt m)) s ≠
        -2 * m ^ 2 * TauCeti.Real.jacobiCnExt m s ^ 2 +
          (2 * m ^ 2 - 1) * TauCeti.Real.jacobiCnExt m s := by
  have hm : ((1 / 2 : ℝ)) ^ 2 < 1 := by norm_num
  have hcirc : (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨s, -, hcn⟩ := TauCeti.Real.exists_jacobiSnExt_cnExt_eq_of_sq_lt_one hm hcirc
  refine ⟨1 / 2, s, hm, by norm_num, ?_⟩
  rw [deriv_deriv_jacobiCnExt, hcn]
  norm_num

/-- Universal cubic second-derivative ODE `(\mathrm{dn}\, s)'' = -2 \mathrm{dn}^3 s +
(2 - m^2) \mathrm{dn}\, s` for every real modulus `m` and argument `s`. -/
theorem deriv_deriv_jacobiDnExt (m s : ℝ) :
    deriv (deriv (TauCeti.Real.jacobiDnExt m)) s =
      -2 * TauCeti.Real.jacobiDnExt m s ^ 3 +
        (2 - m ^ 2) * TauCeti.Real.jacobiDnExt m s := by
  have hd1 : deriv (TauCeti.Real.jacobiDnExt m) =
      fun u ↦ (-m ^ 2 * TauCeti.Real.jacobiSnExt m u) * TauCeti.Real.jacobiCnExt m u :=
    funext fun u ↦ (TauCeti.Real.hasDerivAt_jacobiDnExt m u).deriv
  rw [hd1]
  refine ((((TauCeti.Real.hasDerivAt_jacobiSnExt m s).const_mul (-m ^ 2)).mul
    (TauCeti.Real.hasDerivAt_jacobiCnExt m s)).congr_deriv ?_).deriv
  have h1 := TauCeti.Real.jacobiSnExt_sq_add_jacobiCnExt_sq m s
  have h2 := TauCeti.Real.jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq m s
  linear_combination -(m ^ 2 * TauCeti.Real.jacobiDnExt m s) * h1 +
    (2 * TauCeti.Real.jacobiDnExt m s) * h2

private lemma tendsto_nhds_of_lt_gt {f : ℝ → ℝ} {a L : ℝ} (ha : f a = L)
    (hlt : Tendsto f (𝓝[<] a) (𝓝 L)) (hgt : Tendsto f (𝓝[>] a) (𝓝 L)) :
    Tendsto f (𝓝 a) (𝓝 L) := by
  have hc : ContinuousAt f a := by
    rw [continuousAt_iff_continuous_left_right, ← continuousWithinAt_Iio_iff_Iic,
      ← continuousWithinAt_Ioi_iff_Ici]
    exact ⟨show Tendsto f (𝓝[<] a) (𝓝 (f a)) by rwa [ha],
      show Tendsto f (𝓝[>] a) (𝓝 (f a)) by rwa [ha]⟩
  exact ha ▸ hc.tendsto

private lemma tendsto_inv_nhdsGT_one : Tendsto Inv.inv (𝓝[>] (1 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with m (hm : 1 < m)
    exact inv_lt_one_of_one_lt₀ hm

private lemma tendsto_jacobiAm_inv_mul_nhdsGT_one (s : ℝ) :
    Tendsto (fun m : ℝ ↦ TauCeti.Real.jacobiAm m⁻¹ (m * s))
      (𝓝[>] 1) (𝓝 (Real.arcsin (Real.tanh s))) := by
  have h1 : Tendsto (fun m : ℝ ↦ dist (m * s) s) (𝓝[>] 1) (𝓝 0) := by
    have hm : Tendsto (fun m : ℝ ↦ m * s) (𝓝[>] (1 : ℝ)) (𝓝 (1 * s)) :=
      ((tendsto_id (x := 𝓝 (1 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const s
    rw [one_mul] at hm
    simpa using hm.dist (tendsto_const_nhds (x := s))
  have h2 : Tendsto
      (fun m : ℝ ↦ dist (TauCeti.Real.jacobiAm m⁻¹ s) (Real.arcsin (Real.tanh s)))
      (𝓝[>] 1) (𝓝 0) := by
    have ham := (TauCeti.Real.tendsto_jacobiAm_nhdsLT_one s).comp tendsto_inv_nhdsGT_one
    simpa using ham.dist (tendsto_const_nhds (x := Real.arcsin (Real.tanh s)))
  have hsum : Tendsto
      (fun m : ℝ ↦ dist (m * s) s +
        dist (TauCeti.Real.jacobiAm m⁻¹ s) (Real.arcsin (Real.tanh s)))
      (𝓝[>] 1) (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) hsum)
  have hlip : dist (TauCeti.Real.jacobiAm m⁻¹ (m * s)) (TauCeti.Real.jacobiAm m⁻¹ s) ≤
      dist (m * s) s := by
    simpa using (TauCeti.Real.lipschitzWith_jacobiAm m⁻¹).dist_le_mul (m * s) s
  exact (dist_triangle _ (TauCeti.Real.jacobiAm m⁻¹ s) _).trans (add_le_add_left hlip _)

private lemma eventually_sq_lt_one_nhdsLT : ∀ᶠ m : ℝ in 𝓝[<] 1, m ^ 2 < 1 := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun m hm ↦ ⟨hm.1, hm.2⟩⟩
  filter_upwards [hIoo] with m hm
  nlinarith [hm.1, hm.2]

private lemma eventually_one_lt_sq_nhdsGT : ∀ᶠ m : ℝ in 𝓝[>] 1, 1 < m ^ 2 := by
  filter_upwards [self_mem_nhdsWithin] with m (hm : 1 < m)
  nlinarith

/-- Two-sided hyperbolic separatrix limit `\lim_{m \to 1} \mathrm{sn}(s, m) = \tanh s` for the
extended Jacobi elliptic function `jacobiSnExt`. -/
theorem tendsto_jacobiSnExt_nhds_one (s : ℝ) :
    Tendsto (fun m ↦ TauCeti.Real.jacobiSnExt m s) (𝓝 1) (𝓝 (Real.tanh s)) := by
  refine tendsto_nhds_of_lt_gt (by simp) ?_ ?_
  · refine (TauCeti.Real.tendsto_jacobiSn_nhdsLT_one s).congr' ?_
    filter_upwards [eventually_sq_lt_one_nhdsLT] with m hm
    exact (TauCeti.Real.jacobiSnExt_of_sq_lt_one hm s).symm
  · have hsn : Tendsto (fun m : ℝ ↦ TauCeti.Real.jacobiSn m⁻¹ (m * s))
        (𝓝[>] 1) (𝓝 (Real.tanh s)) := by
      simp_rw [TauCeti.Real.jacobiSn_def]
      simpa only [Function.comp_def,
          Real.sin_arcsin (Real.neg_one_lt_tanh s).le (Real.tanh_lt_one s).le] using
        Real.continuous_sin.continuousAt.tendsto.comp (tendsto_jacobiAm_inv_mul_nhdsGT_one s)
    have hinv : Tendsto (fun m : ℝ ↦ m⁻¹) (𝓝[>] 1) (𝓝 1) := by
      simpa using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    refine (by simpa using hinv.mul hsn :
      Tendsto (fun m : ℝ ↦ m⁻¹ * TauCeti.Real.jacobiSn m⁻¹ (m * s))
        (𝓝[>] 1) (𝓝 (Real.tanh s))).congr' ?_
    filter_upwards [eventually_one_lt_sq_nhdsGT] with m hm
    exact (TauCeti.Real.jacobiSnExt_of_one_lt_sq hm s).symm

/-- Two-sided hyperbolic separatrix limit `\lim_{m \to 1} \mathrm{cn}(s, m) = (\cosh s)⁻¹` for the
extended Jacobi elliptic function `jacobiCnExt`. -/
theorem tendsto_jacobiCnExt_nhds_one (s : ℝ) :
    Tendsto (fun m ↦ TauCeti.Real.jacobiCnExt m s) (𝓝 1) (𝓝 ((Real.cosh s)⁻¹)) := by
  refine tendsto_nhds_of_lt_gt (by simp) ?_ ?_
  · have hlt := TauCeti.Real.tendsto_jacobiCn_nhdsLT_one s
    rw [one_div] at hlt
    refine hlt.congr' ?_
    filter_upwards [eventually_sq_lt_one_nhdsLT] with m hm
    exact (TauCeti.Real.jacobiCnExt_of_sq_lt_one hm s).symm
  · have hsn : Tendsto (fun m : ℝ ↦ TauCeti.Real.jacobiSn m⁻¹ (m * s))
        (𝓝[>] 1) (𝓝 (Real.tanh s)) := by
      simp_rw [TauCeti.Real.jacobiSn_def]
      simpa only [Function.comp_def,
          Real.sin_arcsin (Real.neg_one_lt_tanh s).le (Real.tanh_lt_one s).le] using
        Real.continuous_sin.continuousAt.tendsto.comp (tendsto_jacobiAm_inv_mul_nhdsGT_one s)
    have hinv : Tendsto (fun m : ℝ ↦ m⁻¹) (𝓝[>] 1) (𝓝 1) := by
      simpa using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hdn : Tendsto (fun m : ℝ ↦ TauCeti.Real.jacobiDn m⁻¹ (m * s))
        (𝓝[>] 1) (𝓝 ((Real.cosh s)⁻¹)) := by
      simp_rw [TauCeti.Real.jacobiDn_def]
      simpa only [one_pow, one_mul, Real.sqrt_one_sub_tanh_sq] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hinv.pow 2).mul (hsn.pow 2))).sqrt
    refine hdn.congr' ?_
    filter_upwards [eventually_one_lt_sq_nhdsGT] with m hm
    exact (TauCeti.Real.jacobiCnExt_of_one_lt_sq hm s).symm

/-- Two-sided hyperbolic separatrix limit `\lim_{m \to 1} \mathrm{dn}(s, m) = (\cosh s)⁻¹` for the
extended Jacobi elliptic function `jacobiDnExt`. -/
theorem tendsto_jacobiDnExt_nhds_one (s : ℝ) :
    Tendsto (fun m ↦ TauCeti.Real.jacobiDnExt m s) (𝓝 1) (𝓝 ((Real.cosh s)⁻¹)) := by
  refine tendsto_nhds_of_lt_gt (by simp) ?_ ?_
  · have hlt := TauCeti.Real.tendsto_jacobiDn_nhdsLT_one s
    rw [one_div] at hlt
    refine hlt.congr' ?_
    filter_upwards [eventually_sq_lt_one_nhdsLT] with m hm
    exact (TauCeti.Real.jacobiDnExt_of_sq_lt_one hm s).symm
  · have hcn : Tendsto (fun m : ℝ ↦ TauCeti.Real.jacobiCn m⁻¹ (m * s))
        (𝓝[>] 1) (𝓝 ((Real.cosh s)⁻¹)) := by
      simp_rw [TauCeti.Real.jacobiCn_def]
      simpa only [Function.comp_def, Real.cos_arcsin, Real.sqrt_one_sub_tanh_sq] using
        Real.continuous_cos.continuousAt.tendsto.comp (tendsto_jacobiAm_inv_mul_nhdsGT_one s)
    refine hcn.congr' ?_
    filter_upwards [eventually_one_lt_sq_nhdsGT] with m hm
    exact (TauCeti.Real.jacobiDnExt_of_one_lt_sq hm s).symm

/-- Second derivative of a scaled composition `u ↦ \gamma g(\alpha u + \delta)` for `C^2` `g`. -/
theorem deriv_deriv_comp_affine {g : ℝ → ℝ} {γ α δ s : ℝ}
    (hg : ContDiffAt ℝ 2 g (α * s + δ)) :
    deriv (deriv (fun u ↦ γ * g (α * u + δ))) s = γ * α ^ 2 * deriv (deriv g) (α * s + δ) := by
  have hg_ev := (hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hlin : ContinuousAt (fun u : ℝ ↦ α * u + δ) s := by fun_prop
  have hd1 : deriv (fun u ↦ γ * g (α * u + δ)) =ᶠ[𝓝 s] fun u ↦ (γ * α) * deriv g (α * u + δ) := by
    filter_upwards [hlin.eventually hg_ev] with u hu
    have haff : HasDerivAt (fun v : ℝ ↦ α * v + δ) α u := by
      simpa using ((hasDerivAt_id u).const_mul α).add_const δ
    exact (((hu.hasDerivAt.comp u haff).const_mul γ).congr_deriv (by ring)).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  have hg' := ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have haff : HasDerivAt (fun v : ℝ ↦ α * v + δ) α s := by
    simpa using ((hasDerivAt_id s).const_mul α).add_const δ
  exact (((hg'.comp s haff).const_mul (γ * α)).congr_deriv (by ring)).deriv

/-- Second derivative of a constant multiple `u ↦ \gamma g(u)` for `C^2` `g`. -/
theorem deriv_deriv_const_mul {g : ℝ → ℝ} {γ s : ℝ} (hg : ContDiffAt ℝ 2 g s) :
    deriv (deriv (fun u ↦ γ * g u)) s = γ * deriv (deriv g) s := by
  simpa only [one_mul, add_zero, one_pow, mul_one] using
    deriv_deriv_comp_affine (γ := γ) (α := 1) (δ := 0) (s := s) (by rwa [one_mul, add_zero])

/-- Two-dimensional Laplacian `\zeta_{uu} + \zeta_{vv}` of a planar profile `\zeta : ℝ × ℝ → ℝ`. -/
noncomputable def planarLaplacian (ζ : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (deriv (fun s ↦ ζ (s, v))) u + deriv (deriv (fun s ↦ ζ (u, s))) v

/-- Definitional unfolding of `planarLaplacian`. -/
theorem planarLaplacian_def (ζ : ℝ × ℝ → ℝ) (u v : ℝ) :
    planarLaplacian ζ u v =
      deriv (deriv (fun s ↦ ζ (s, v))) u + deriv (deriv (fun s ↦ ζ (u, s))) v := by rfl

/-- Two-dimensional Laplacian of an affine planar wave `p ↦ G(\ell_1 p.1 + \ell_2 p.2 + \ell_3)`. -/
theorem planarLaplacian_affine_profile {G : ℝ → ℝ} {ℓ₁ ℓ₂ ℓ₃ u v : ℝ}
    (hG : ContDiffAt ℝ 2 G (ℓ₁ * u + ℓ₂ * v + ℓ₃)) :
    planarLaplacian (fun p : ℝ × ℝ ↦ G (ℓ₁ * p.1 + ℓ₂ * p.2 + ℓ₃)) u v =
      (ℓ₁ ^ 2 + ℓ₂ ^ 2) * deriv (deriv G) (ℓ₁ * u + ℓ₂ * v + ℓ₃) := by
  have h1 : ContDiffAt ℝ 2 G (ℓ₁ * u + (ℓ₂ * v + ℓ₃)) := by ring_nf at hG ⊢; exact hG
  have h2 : ContDiffAt ℝ 2 G (ℓ₂ * v + (ℓ₁ * u + ℓ₃)) := by ring_nf at hG ⊢; exact hG
  rw [planarLaplacian_def,
    show (fun s ↦ G (ℓ₁ * s + ℓ₂ * v + ℓ₃)) = fun s ↦ 1 * G (ℓ₁ * s + (ℓ₂ * v + ℓ₃)) by
      ext s; ring_nf,
    show (fun s ↦ G (ℓ₁ * u + ℓ₂ * s + ℓ₃)) = fun s ↦ 1 * G (ℓ₂ * s + (ℓ₁ * u + ℓ₃)) by
      ext s; ring_nf, deriv_deriv_comp_affine h1, deriv_deriv_comp_affine h2]; ring_nf

private lemma planarLaplacian_const_mul {ζ : ℝ × ℝ → ℝ} {γ u v : ℝ}
    (hζ : ContDiffAt ℝ 2 ζ (u, v)) :
    planarLaplacian (fun p ↦ γ * ζ p) u v = γ * planarLaplacian ζ u v := by
  have hu : ContDiffAt ℝ 2 (fun s ↦ ζ (s, v)) u :=
    ContDiffAt.comp (f := fun s ↦ (s, v)) u hζ (by fun_prop)
  have hv : ContDiffAt ℝ 2 (fun s ↦ ζ (u, s)) v :=
    ContDiffAt.comp (f := fun s ↦ (u, s)) v hζ (by fun_prop)
  rw [planarLaplacian_def, planarLaplacian_def, deriv_deriv_const_mul hu, deriv_deriv_const_mul hv,
    ← mul_add]

private lemma deriv_deriv_inv_sqrt_shifted_slice {x₀ c x : ℝ} (hr : (x - x₀) ^ 2 + c ^ 2 ≠ 0) :
    deriv (deriv (fun s : ℝ ↦ 1 / Real.sqrt ((s - x₀) ^ 2 + c ^ 2))) x =
      -(1 / Real.sqrt ((x - x₀) ^ 2 + c ^ 2)) ^ 3 +
        3 * (x - x₀) ^ 2 * (1 / Real.sqrt ((x - x₀) ^ 2 + c ^ 2)) ^ 5 := by
  have hslice : ∀ {s : ℝ}, (s - x₀) ^ 2 + c ^ 2 ≠ 0 →
      HasDerivAt (fun u : ℝ ↦ (Real.sqrt ((u - x₀) ^ 2 + c ^ 2))⁻¹)
        (-(s - x₀) * (Real.sqrt ((s - x₀) ^ 2 + c ^ 2))⁻¹ ^ 3) s := fun {s} hs ↦ by
    have hrt_ne := (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hs.symm)).ne'
    have hsq : HasDerivAt (fun u : ℝ ↦ (u - x₀) ^ 2 + c ^ 2) (2 * (s - x₀)) s := by
      simpa using (((hasDerivAt_id s).sub_const x₀).pow 2).add_const (c ^ 2)
    exact ((hsq.sqrt hs).inv hrt_ne).congr_deriv (by field_simp [hrt_ne])
  simp_rw [one_div]
  have hcont : ContinuousAt (fun s : ℝ ↦ (s - x₀) ^ 2 + c ^ 2) x := by fun_prop
  have hd1 : deriv (fun u : ℝ ↦ (Real.sqrt ((u - x₀) ^ 2 + c ^ 2))⁻¹) =ᶠ[𝓝 x]
      fun s ↦ -(s - x₀) * (Real.sqrt ((s - x₀) ^ 2 + c ^ 2))⁻¹ ^ 3 := by
    filter_upwards [hcont.eventually_ne hr] with s hs; exact (hslice hs).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1]
  refine (((((hasDerivAt_id x).sub_const x₀).neg).mul ((hslice hr).pow 3)).congr_deriv ?_).deriv
  simp only [Pi.neg_apply, id_eq, Pi.pow_apply]; ring

/-- Shifted planar inverse-distance `p ↦ 1 / √((p.1 - x₀)^2 + (p.2 - y₀)^2)` is `C^2` away from
`(x₀, y₀)`. -/
theorem contDiffAt_inv_sqrt_shifted {x₀ y₀ x y : ℝ} (hr : (x - x₀) ^ 2 + (y - y₀) ^ 2 ≠ 0) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ 1 / Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2)) (x, y) := by
  have hq : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2) (x, y) := by fun_prop
  exact contDiffAt_const.div (hq.sqrt hr)
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hr.symm)).ne'

/-- Planar Laplacian identity `g_{xx} + g_{yy} = g^3` for the shifted inverse-distance profile
`g(x, y) = 1 / √((x - x₀)^2 + (y - y₀)^2)` away from `(x₀, y₀)`. -/
theorem laplacian2D_inv_sqrt_shifted {x₀ y₀ x y : ℝ} (hr : (x - x₀) ^ 2 + (y - y₀) ^ 2 ≠ 0) :
    planarLaplacian (fun p : ℝ × ℝ ↦ 1 / Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2)) x y =
      (1 / Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2)) ^ 3 := by
  have hpos : 0 < (x - x₀) ^ 2 + (y - y₀) ^ 2 := lt_of_le_of_ne (by positivity) hr.symm
  have hr_swap : (y - y₀) ^ 2 + (x - x₀) ^ 2 ≠ 0 := by rwa [add_comm]
  rw [planarLaplacian_def]; dsimp only
  rw [show (fun s : ℝ ↦ 1 / Real.sqrt ((x - x₀) ^ 2 + (s - y₀) ^ 2)) =
      fun s ↦ 1 / Real.sqrt ((s - y₀) ^ 2 + (x - x₀) ^ 2) by ext s; rw [add_comm],
    deriv_deriv_inv_sqrt_shifted_slice hr, deriv_deriv_inv_sqrt_shifted_slice hr_swap,
    add_comm ((y - y₀) ^ 2)]
  have hsq : ((x - x₀) ^ 2 + (y - y₀) ^ 2) *
      (1 / Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2)) ^ 2 = 1 := by
    rw [one_div, inv_pow, Real.sq_sqrt hpos.le, mul_inv_cancel₀ hr]
  linear_combination 3 * (1 / Real.sqrt ((x - x₀) ^ 2 + (y - y₀) ^ 2)) ^ 3 * hsq

/-- Scaled shifted inverse-distance `p ↦ √(C / ((p.1 - x₀)^2 + (p.2 - y₀)^2))` is `C^2` away from
`(x₀, y₀)` for every `0 ≤ C`. -/
theorem contDiffAt_sqrt_div_shifted {C x₀ y₀ x y : ℝ} (hC : 0 ≤ C)
    (hr : (x - x₀) ^ 2 + (y - y₀) ^ 2 ≠ 0) :
    ContDiffAt ℝ 2
      (fun p : ℝ × ℝ ↦ Real.sqrt (C / ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2))) (x, y) := by
  rw [show (fun p : ℝ × ℝ ↦ Real.sqrt (C / ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2))) =
    fun p ↦ Real.sqrt C * (1 / Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2)) by
    ext p; rw [Real.sqrt_div hC, div_eq_mul_one_div]]
  exact contDiffAt_const.mul (contDiffAt_inv_sqrt_shifted hr)

/-- Planar Laplacian identity `Δg(x, y) = g(x, y) / ((x - x₀)^2 + (y - y₀)^2)` for
`g(x, y) = √(C / ((x - x₀)^2 + (y - y₀)^2))` with `0 ≤ C` away from `(x₀, y₀)`. -/
theorem laplacian2D_sqrt_div_shifted {C x₀ y₀ x y : ℝ} (hC : 0 ≤ C)
    (hr : (x - x₀) ^ 2 + (y - y₀) ^ 2 ≠ 0) :
    planarLaplacian (fun p : ℝ × ℝ ↦ Real.sqrt (C / ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2))) x y =
      Real.sqrt (C / ((x - x₀) ^ 2 + (y - y₀) ^ 2)) / ((x - x₀) ^ 2 + (y - y₀) ^ 2) := by
  rw [show (fun p : ℝ × ℝ ↦ Real.sqrt (C / ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2))) =
    fun p ↦ Real.sqrt C * (1 / Real.sqrt ((p.1 - x₀) ^ 2 + (p.2 - y₀) ^ 2)) by
    ext p; rw [Real.sqrt_div hC, div_eq_mul_one_div],
    planarLaplacian_const_mul (contDiffAt_inv_sqrt_shifted hr),
    laplacian2D_inv_sqrt_shifted hr, Real.sqrt_div hC]
  have hpos : 0 < (x - x₀) ^ 2 + (y - y₀) ^ 2 := lt_of_le_of_ne (by positivity) hr.symm
  field_simp [hr, (Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]

end Papers.arxiv_0806_4929
