module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Aliev, A. M. Aliev, "Investigation of
   solutions of boundary value problems for a composite type equation with non-local boundary
   conditions", arXiv:0807.1697 (v1), https://arxiv.org/abs/0807.1697. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0807_1697.Defs
public import Papers.arxiv_0807_1697.FundamentalSolution

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Green-Slit Integration Engine for Composite Solutions

Internal Green-identity engine on vertical-convex domains `D` for composite solutions
`IsCompositeSolution D u` paired with Cauchy-Riemann kernels away from the vertical slit
`x₁ = ξ₁`, together with classical derivative identities for `∂_{x₂} u`, `V`, and `K₂`.

## Main declarations

* `Papers.«arxiv-0807.1697».continuousOn_fundamentalKernelC_sub`
* `Papers.«arxiv-0807.1697».continuousOn_fundamentalKernelDeriv2C_sub`
* `Papers.«arxiv-0807.1697».derivX1_fundamentalKernelC_sub`
* `Papers.«arxiv-0807.1697».derivX2_fundamentalKernelC_sub`
* `Papers.«arxiv-0807.1697».hasDerivAt_fundamentalKernelC_sub_fst`
* `Papers.«arxiv-0807.1697».hasDerivAt_fundamentalKernelC_sub_snd`
* `Papers.«arxiv-0807.1697».hasDerivAt_fundamentalKernelDeriv2C_sub`
* `Papers.«arxiv-0807.1697».green_slit_integral_eq`

## Source correspondence

* `arXiv:0807.1697v1`, Necessary conditions (equations `(7)`, `(8)`).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### Classical partial derivatives of `∂_{x₂} u`, `V`, and `K₂` -/

private lemma hasDerivAt_pair_fst (y : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (⟨t, y⟩ : ℂ)) 1 x := by
  have h : (fun t : ℝ ↦ (⟨t, y⟩ : ℂ)) = fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I := by
    ext t; apply Complex.ext <;> simp
  rw [h]
  exact ((Complex.ofRealCLM.hasDerivAt).add_const _).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_pair_snd (x : ℝ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (⟨x, t⟩ : ℂ)) Complex.I y := by
  have h : (fun t : ℝ ↦ (⟨x, t⟩ : ℂ)) = fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I := by
    ext t; apply Complex.ext <;> simp
  rw [h]
  exact ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (x : ℂ)).congr_deriv
    (by simp)

/-- Inside `D.interiorRegion`, `derivX2 u` is ℝ-differentiable when `IsCompositeSolution D u`. -/
theorem differentiableAt_derivX2_of_isCompositeSolution {D : VerticalConvexDomain}
    {u : ℂ → ℂ} (hu : IsCompositeSolution D u) {z : ℂ} (hz : z ∈ D.interiorRegion) :
    DifferentiableAt ℝ (derivX2 u) z := by
  have hc : ContDiffAt ℝ 2 u z :=
    (hu.1 z hz).contDiffAt (D.isOpen_interiorRegion.mem_nhds hz)
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ u) z := hc.fderiv_right (by norm_num)
  have hw : ContDiffAt ℝ 1 (derivX2 u) z := by
    have heq : derivX2 u = fun w ↦ (fderiv ℝ u w) Complex.I := funext (derivX2_apply u)
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.contDiffAt.comp z hfd
  exact hw.differentiableAt one_ne_zero

/-- Inside `D.interiorRegion`, first partial derivatives of `derivX2 u` are continuous. -/
theorem continuousOn_derivX2_interior {D : VerticalConvexDomain}
    {u : ℂ → ℂ} (hu : IsCompositeSolution D u) :
    ContinuousOn (derivX1 (derivX2 u)) D.interiorRegion ∧
      ContinuousOn (derivX2 (derivX2 u)) D.interiorRegion := by
  have hc : ContDiffOn ℝ 1 (fderiv ℝ u) D.interiorRegion :=
    hu.1.fderiv_of_isOpen D.isOpen_interiorRegion (by norm_num)
  have hw : ContDiffOn ℝ 1 (derivX2 u) D.interiorRegion := by
    have heq : derivX2 u = fun w ↦ (fderiv ℝ u w) Complex.I := funext (derivX2_apply u)
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hc
  have hfdw : ContinuousOn (fderiv ℝ (derivX2 u)) D.interiorRegion :=
    (hw.fderiv_of_isOpen (m := 0) D.isOpen_interiorRegion (by norm_num)).continuousOn
  refine ⟨?_, ?_⟩
  · have heq : derivX1 (derivX2 u) = fun w ↦ fderiv ℝ (derivX2 u) w 1 :=
      funext (derivX1_apply (derivX2 u))
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hfdw
  · have heq : derivX2 (derivX2 u) = fun w ↦ fderiv ℝ (derivX2 u) w Complex.I :=
      funext (derivX2_apply (derivX2 u))
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp_continuousOn hfdw

/-- Horizontal derivative of `derivX2 u` at an interior point `z ∈ D.interiorRegion`. -/
theorem hasDerivAt_derivX2_fst {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {z : ℂ} (hz : z ∈ D.interiorRegion) :
    HasDerivAt (fun t : ℝ ↦ derivX2 u ⟨t, z.im⟩) (derivX1 (derivX2 u) z) z.re := by
  have hd := (differentiableAt_derivX2_of_isCompositeSolution hu hz).hasFDerivAt
  have hcomp := hd.comp_hasDerivAt z.re (hasDerivAt_pair_fst z.im z.re)
  rw [derivX1_apply]
  exact hcomp

/-- Vertical derivative of `derivX2 u` at an interior point `z ∈ D.interiorRegion`. -/
theorem hasDerivAt_derivX2_snd {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {z : ℂ} (hz : z ∈ D.interiorRegion) :
    HasDerivAt (fun t : ℝ ↦ derivX2 u ⟨z.re, t⟩) (derivX2 (derivX2 u) z) z.im := by
  have hd := (differentiableAt_derivX2_of_isCompositeSolution hu hz).hasFDerivAt
  have hcomp := hd.comp_hasDerivAt z.im (hasDerivAt_pair_snd z.re z.im)
  rw [derivX2_apply]
  exact hcomp

/-- Continuity of `z ↦ fundamentalKernelC (z - ξ)` off the vertical slit `z.re = ξ.re`. -/
theorem continuousOn_fundamentalKernelC_sub (ξ : ℂ) :
    ContinuousOn (fun z : ℂ ↦ fundamentalKernelC (z - ξ)) {z : ℂ | z.re ≠ ξ.re} := by
  intro z hz
  have hre : (z - ξ).re ≠ 0 := sub_ne_zero.mpr hz
  have hpos : (z - ξ).re ^ 2 + (z - ξ).im ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hre) (sq_nonneg _)).ne'
  have h1 : ContinuousAt (fun w : ℂ ↦ Real.log ((w - ξ).re ^ 2 + (w - ξ).im ^ 2)) z :=
    ContinuousAt.log (by fun_prop) hpos
  have h2 : ContinuousAt (fun w : ℂ ↦ Real.arctan ((w - ξ).im / (w - ξ).re)) z :=
    Real.continuous_arctan.continuousAt.comp
      ((Complex.continuous_im.comp (continuous_id.sub continuous_const)).continuousAt.div
        (Complex.continuous_re.comp (continuous_id.sub continuous_const)).continuousAt hre)
  have hfun : (fun w : ℂ ↦ fundamentalKernelC (w - ξ)) = fun w : ℂ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * (Real.log ((w - ξ).re ^ 2 + (w - ξ).im ^ 2) : ℂ) -
          Complex.I * (Real.arctan ((w - ξ).im / (w - ξ).re) : ℂ)) := by
    ext w
    rw [fundamentalKernelC_apply, fundamentalKernel_def]
  rw [hfun]
  exact (((Complex.continuous_ofReal.continuousAt.comp h1).const_mul _).sub
    ((Complex.continuous_ofReal.continuousAt.comp h2).const_mul _)).const_mul
      _ |>.continuousWithinAt

/-- Continuity of `z ↦ fundamentalKernelDeriv2C (z - ξ)` away from `ξ`. -/
theorem continuousOn_fundamentalKernelDeriv2C_sub (ξ : ℂ) :
    ContinuousOn (fun z : ℂ ↦ fundamentalKernelDeriv2C (z - ξ)) {z : ℂ | z ≠ ξ} := by
  have heq : (fun z : ℂ ↦ fundamentalKernelDeriv2C (z - ξ)) = fun z : ℂ ↦
      (2 * Real.pi : ℂ)⁻¹ * (((z - ξ).im : ℂ) + Complex.I * ((z - ξ).re : ℂ))⁻¹ := by
    ext z; rw [fundamentalKernelDeriv2C_apply]
  rw [heq]
  refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun z hz h0 ↦ ?_)
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, Complex.zero_im, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, sub_zero, add_zero, Complex.zero_re] at him hre
  exact hz (sub_eq_zero.mp (Complex.ext him hre))

private lemma inv_im_add_I_re (y₁ y₂ : ℝ) (hy₁ : y₁ ≠ 0) :
    ((y₂ : ℂ) + Complex.I * (y₁ : ℂ))⁻¹ =
      ((y₂ : ℂ) - Complex.I * (y₁ : ℂ)) / ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2) := by
  have hpos : (y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2 ≠ 0 := by
    have h : 0 < y₁ ^ 2 + y₂ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hy₁) (sq_nonneg y₂)
    exact_mod_cast h.ne'
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_div_assoc', div_eq_one_iff_eq hpos]
  linear_combination -(y₁ : ℂ) ^ 2 * Complex.I_sq

private lemma differentiableAt_fundamentalKernelC_sub {ξ z : ℂ} (hz : z.re ≠ ξ.re) :
    DifferentiableAt ℝ (fun w : ℂ ↦ fundamentalKernelC (w - ξ)) z := by
  have hre : (z - ξ).re ≠ 0 := sub_ne_zero.mpr hz
  have hpos : (z - ξ).re ^ 2 + (z - ξ).im ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hre) (sq_nonneg _)).ne'
  have hsub_d : DifferentiableAt ℝ (fun w : ℂ ↦ w - ξ) z := differentiableAt_id.sub_const ξ
  have hre_d : DifferentiableAt ℝ (fun w : ℂ ↦ (w - ξ).re) z :=
    (Complex.reCLM.hasFDerivAt.comp z hsub_d.hasFDerivAt).differentiableAt
  have him_d : DifferentiableAt ℝ (fun w : ℂ ↦ (w - ξ).im) z :=
    (Complex.imCLM.hasFDerivAt.comp z hsub_d.hasFDerivAt).differentiableAt
  have hlog : DifferentiableAt ℝ (fun w : ℂ ↦ Real.log ((w - ξ).re ^ 2 + (w - ξ).im ^ 2)) z :=
    ((hre_d.pow 2).add (him_d.pow 2)).log hpos
  have harc : DifferentiableAt ℝ (fun w : ℂ ↦ Real.arctan ((w - ξ).im / (w - ξ).re)) z :=
    (him_d.mul (hre_d.inv hre)).arctan
  have hfun : (fun w : ℂ ↦ fundamentalKernelC (w - ξ)) = fun w : ℂ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * (Real.log ((w - ξ).re ^ 2 + (w - ξ).im ^ 2) : ℂ) -
          Complex.I * (Real.arctan ((w - ξ).im / (w - ξ).re) : ℂ)) := by
    ext w; rw [fundamentalKernelC_apply, fundamentalKernel_def]
  rw [hfun]
  exact (((Complex.ofRealCLM.differentiableAt.comp z hlog).const_mul _).sub
    ((Complex.ofRealCLM.differentiableAt.comp z harc).const_mul _)).const_mul _

/-- Horizontal derivative of `z ↦ fundamentalKernelC (z - ξ)` for `z.re ≠ ξ.re`. -/
theorem hasDerivAt_fundamentalKernelC_sub_fst {ξ z : ℂ} (hz : z.re ≠ ξ.re) :
    HasDerivAt (fun t : ℝ ↦ fundamentalKernelC (⟨t, z.im⟩ - ξ))
      (Complex.I * fundamentalKernelDeriv2C (z - ξ)) z.re := by
  set y₁ := z.re - ξ.re
  set y₂ := z.im - ξ.im
  have hy₁ : y₁ ≠ 0 := sub_ne_zero.mpr hz
  have hpos : 0 < y₁ ^ 2 + y₂ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hy₁) (sq_nonneg y₂)
  have hsub_re : ∀ t : ℝ, (⟨t, z.im⟩ - ξ).re = t - ξ.re := fun t ↦ by simp
  have hsub_im : ∀ t : ℝ, (⟨t, z.im⟩ - ξ).im = y₂ := fun t ↦ by simp [y₂]
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((t - ξ.re) ^ 2 + y₂ ^ 2))
      (2 * y₁ / (y₁ ^ 2 + y₂ ^ 2)) z.re := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - ξ.re) ^ 2 + y₂ ^ 2) (2 * y₁) z.re := by
      have ht := ((hasDerivAt_id z.re).sub_const ξ.re).pow 2
      simpa [y₁] using ht.add_const (y₂ ^ 2)
    exact (h1.log hpos.ne').congr_deriv (by ring)
  have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan (y₂ / (t - ξ.re)))
      (-y₂ / (y₁ ^ 2 + y₂ ^ 2)) z.re := by
    have hinv : HasDerivAt (fun t : ℝ ↦ y₂ / (t - ξ.re)) (-y₂ / y₁ ^ 2) z.re := by
      have h1 := ((hasDerivAt_id z.re).sub_const ξ.re).inv hy₁
      refine (h1.const_mul y₂).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [div_eq_mul_inv]) |>.congr_deriv ?_
      dsimp [y₁]; ring
    refine hinv.arctan.congr_deriv ?_
    dsimp [y₁]; field_simp [hy₁]
  have hC : HasDerivAt (fun t : ℝ ↦ fundamentalKernelC (⟨t, z.im⟩ - ξ))
      ((2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * ((2 * y₁ / (y₁ ^ 2 + y₂ ^ 2) : ℝ) : ℂ) -
          Complex.I * ((-y₂ / (y₁ ^ 2 + y₂ ^ 2) : ℝ) : ℂ))) z.re := by
    have hfun : (fun t : ℝ ↦ fundamentalKernelC (⟨t, z.im⟩ - ξ)) = fun t : ℝ ↦
        (2 * Real.pi : ℂ)⁻¹ *
          ((1 / 2 : ℂ) * (Real.log ((t - ξ.re) ^ 2 + y₂ ^ 2) : ℂ) -
            Complex.I * (Real.arctan (y₂ / (t - ξ.re)) : ℂ)) := by
      ext t; rw [fundamentalKernelC_apply, fundamentalKernel_def, hsub_re, hsub_im]
    rw [hfun]
    exact (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.re hlog).const_mul _).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.re harc).const_mul _)).const_mul _
  refine hC.congr_deriv ?_
  rw [fundamentalKernelDeriv2C_apply, show (z - ξ).im = y₂ from rfl, show (z - ξ).re = y₁ from rfl,
    inv_im_add_I_re y₁ y₂ hy₁]
  push_cast
  have h1 : (y₁ : ℂ) + Complex.I * (y₂ : ℂ) = Complex.I * ((y₂ : ℂ) - Complex.I * (y₁ : ℂ)) := by
    linear_combination (y₁ : ℂ) * Complex.I_sq
  calc (2 * (Real.pi : ℂ))⁻¹ *
        ((1 / 2 : ℂ) * (2 * (y₁ : ℂ) / ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2)) -
          Complex.I * (-(y₂ : ℂ) / ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2)))
      = (2 * (Real.pi : ℂ))⁻¹ * (((y₁ : ℂ) + Complex.I * (y₂ : ℂ)) /
          ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2)) := by ring
    _ = Complex.I * ((2 * (Real.pi : ℂ))⁻¹ *
          (((y₂ : ℂ) - Complex.I * (y₁ : ℂ)) / ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2))) := by
        rw [h1]; ring

/-- Vertical derivative of `z ↦ fundamentalKernelC (z - ξ)` for `z.re ≠ ξ.re`. -/
theorem hasDerivAt_fundamentalKernelC_sub_snd {ξ z : ℂ} (hz : z.re ≠ ξ.re) :
    HasDerivAt (fun t : ℝ ↦ fundamentalKernelC (⟨z.re, t⟩ - ξ))
      (fundamentalKernelDeriv2C (z - ξ)) z.im := by
  set y₁ := z.re - ξ.re
  set y₂ := z.im - ξ.im
  have hy₁ : y₁ ≠ 0 := sub_ne_zero.mpr hz
  have hpos : 0 < y₁ ^ 2 + y₂ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hy₁) (sq_nonneg y₂)
  have hsub_re : ∀ t : ℝ, (⟨z.re, t⟩ - ξ).re = y₁ := fun t ↦ by simp [y₁]
  have hsub_im : ∀ t : ℝ, (⟨z.re, t⟩ - ξ).im = t - ξ.im := fun t ↦ by simp
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (y₁ ^ 2 + (t - ξ.im) ^ 2))
      (2 * y₂ / (y₁ ^ 2 + y₂ ^ 2)) z.im := by
    have h1 : HasDerivAt (fun t : ℝ ↦ y₁ ^ 2 + (t - ξ.im) ^ 2) (2 * y₂) z.im := by
      have ht := ((hasDerivAt_id z.im).sub_const ξ.im).pow 2
      simpa [y₂] using ht.const_add (y₁ ^ 2)
    exact (h1.log hpos.ne').congr_deriv (by ring)
  have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - ξ.im) / y₁))
      (y₁ / (y₁ ^ 2 + y₂ ^ 2)) z.im := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - ξ.im) / y₁) y₁⁻¹ z.im := by
      simpa [one_div] using ((hasDerivAt_id z.im).sub_const ξ.im).div_const y₁
    refine h1.arctan.congr_deriv ?_
    dsimp [y₂]; field_simp [hy₁]
  have hC : HasDerivAt (fun t : ℝ ↦ fundamentalKernelC (⟨z.re, t⟩ - ξ))
      ((2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * ((2 * y₂ / (y₁ ^ 2 + y₂ ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y₁ / (y₁ ^ 2 + y₂ ^ 2) : ℝ) : ℂ))) z.im := by
    have hfun : (fun t : ℝ ↦ fundamentalKernelC (⟨z.re, t⟩ - ξ)) = fun t : ℝ ↦
        (2 * Real.pi : ℂ)⁻¹ *
          ((1 / 2 : ℂ) * (Real.log (y₁ ^ 2 + (t - ξ.im) ^ 2) : ℂ) -
            Complex.I * (Real.arctan ((t - ξ.im) / y₁) : ℂ)) := by
      ext t; rw [fundamentalKernelC_apply, fundamentalKernel_def, hsub_re, hsub_im]
    rw [hfun]
    exact (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.im hlog).const_mul _).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.im harc).const_mul _)).const_mul _
  refine hC.congr_deriv ?_
  rw [fundamentalKernelDeriv2C_apply, show (z - ξ).im = y₂ from rfl, show (z - ξ).re = y₁ from rfl,
    inv_im_add_I_re y₁ y₂ hy₁]
  push_cast
  ring

/-- `derivX1 (fun w ↦ fundamentalKernelC (w - ξ)) z = i K₂(z - ξ)` for `z.re ≠ ξ.re`. -/
theorem derivX1_fundamentalKernelC_sub {ξ z : ℂ} (hz : z.re ≠ ξ.re) :
    derivX1 (fun w ↦ fundamentalKernelC (w - ξ)) z =
      Complex.I * fundamentalKernelDeriv2C (z - ξ) := by
  have hcomp := (differentiableAt_fundamentalKernelC_sub hz).hasFDerivAt.comp_hasDerivAt z.re
    (hasDerivAt_pair_fst z.im z.re)
  have heq : (fun t : ℝ ↦ fundamentalKernelC (⟨t, z.im⟩ - ξ)) =
      (fun w ↦ fundamentalKernelC (w - ξ)) ∘ fun t : ℝ ↦ (⟨t, z.im⟩ : ℂ) := rfl
  rw [← heq] at hcomp
  rw [derivX1_apply]
  exact hcomp.unique (hasDerivAt_fundamentalKernelC_sub_fst hz)

/-- `derivX2 (fun w ↦ fundamentalKernelC (w - ξ)) z = K₂(z - ξ)` for `z.re ≠ ξ.re`. -/
theorem derivX2_fundamentalKernelC_sub {ξ z : ℂ} (hz : z.re ≠ ξ.re) :
    derivX2 (fun w ↦ fundamentalKernelC (w - ξ)) z = fundamentalKernelDeriv2C (z - ξ) := by
  have hcomp := (differentiableAt_fundamentalKernelC_sub hz).hasFDerivAt.comp_hasDerivAt z.im
    (hasDerivAt_pair_snd z.re z.im)
  have heq : (fun t : ℝ ↦ fundamentalKernelC (⟨z.re, t⟩ - ξ)) =
      (fun w ↦ fundamentalKernelC (w - ξ)) ∘ fun t : ℝ ↦ (⟨z.re, t⟩ : ℂ) := rfl
  rw [← heq] at hcomp
  rw [derivX2_apply]
  exact hcomp.unique (hasDerivAt_fundamentalKernelC_sub_snd hz)

/-- Horizontal and vertical derivatives of `z ↦ fundamentalKernelDeriv2C (z - ξ)` for `z ≠ ξ`. -/
theorem hasDerivAt_fundamentalKernelDeriv2C_sub {ξ z : ℂ} (hz : z ≠ ξ) :
    HasDerivAt (fun t : ℝ ↦ fundamentalKernelDeriv2C (⟨t, z.im⟩ - ξ))
        (-Complex.I * (2 * Real.pi : ℂ)⁻¹ *
          (((z.im - ξ.im : ℝ) : ℂ) + Complex.I * ((z.re - ξ.re : ℝ) : ℂ))⁻¹ ^ 2) z.re ∧
      HasDerivAt (fun t : ℝ ↦ fundamentalKernelDeriv2C (⟨z.re, t⟩ - ξ))
        (-(2 * Real.pi : ℂ)⁻¹ *
          (((z.im - ξ.im : ℝ) : ℂ) + Complex.I * ((z.re - ξ.re : ℝ) : ℂ))⁻¹ ^ 2) z.im := by
  have hne : ((z.im - ξ.im : ℝ) : ℂ) + Complex.I * ((z.re - ξ.re : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.zero_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, sub_zero, add_zero, Complex.zero_re] at him hre
    exact hz (Complex.ext (sub_eq_zero.mp him) (sub_eq_zero.mp hre))
  constructor
  · have hg : HasDerivAt
        (fun t : ℝ ↦ ((z.im - ξ.im : ℝ) : ℂ) + Complex.I * ((t - ξ.re : ℝ) : ℂ))
        Complex.I z.re := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ((t - ξ.re : ℝ) : ℂ)) 1 z.re :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.re ((hasDerivAt_id z.re).sub_const ξ.re)
      exact ((h1.const_mul Complex.I).const_add (((z.im - ξ.im : ℝ) : ℂ))).congr_deriv
        (by simp)
    have hi := (hg.inv hne).const_mul (2 * Real.pi : ℂ)⁻¹
    refine hi.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · rw [fundamentalKernelDeriv2C_apply]; simp
    · rw [div_eq_mul_inv, ← inv_pow]; ring
  · have hg : HasDerivAt
        (fun t : ℝ ↦ ((t - ξ.im : ℝ) : ℂ) + Complex.I * ((z.re - ξ.re : ℝ) : ℂ))
        1 z.im := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ((t - ξ.im : ℝ) : ℂ)) 1 z.im :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.im ((hasDerivAt_id z.im).sub_const ξ.im)
      exact (h1.add_const (Complex.I * ((z.re - ξ.re : ℝ) : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hi := (hg.inv hne).const_mul (2 * Real.pi : ℂ)⁻¹
    refine hi.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · rw [fundamentalKernelDeriv2C_apply]; simp
    · rw [div_eq_mul_inv, ← inv_pow]; ring

/-! ### General Green-slit identity on a `VerticalConvexDomain` -/

private lemma green_slab_interval_eq {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ₁ p q η : ℝ} (hpq : p ≤ q)
    (hp : D.a₁ < p) (hq : q < D.b₁) (hnoξ : ∀ x₁ ∈ Set.Icc p q, x₁ ≠ ξ₁)
    (hη_pos : 0 < η) (hη_lt : ∀ x₁ ∈ Set.Icc p q, D.γ₁ x₁ + η < D.γ₂ x₁ - η)
    {K K₁ K₂ : ℂ → ℂ}
    (hKc : ContinuousOn K {z : ℂ | z.re ≠ ξ₁})
    (hK₁c : ContinuousOn K₁ {z : ℂ | z.re ≠ ξ₁})
    (hdK₁ : ∀ z : ℂ, z.re ≠ ξ₁ → HasDerivAt (fun t : ℝ ↦ K ⟨t, z.im⟩) (K₁ z) z.re)
    (hdK₂ : ∀ z : ℂ, z.re ≠ ξ₁ → HasDerivAt (fun t : ℝ ↦ K ⟨z.re, t⟩) (K₂ z) z.im)
    (hcr : ∀ z : ℂ, z.re ≠ ξ₁ → K₂ z + Complex.I * K₁ z = 0) :
    (∫ x₁ in p..q,
      derivX2 u ⟨x₁, D.γ₁ x₁ + η⟩ * K ⟨x₁, D.γ₁ x₁ + η⟩ *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
        derivX2 u ⟨x₁, D.γ₂ x₁ - η⟩ * K ⟨x₁, D.γ₂ x₁ - η⟩ *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) =
      (∫ x₂ in (D.γ₁ q + η)..(D.γ₂ q - η), Complex.I * derivX2 u ⟨q, x₂⟩ * K ⟨q, x₂⟩) -
        ∫ x₂ in (D.γ₁ p + η)..(D.γ₂ p - η), Complex.I * derivX2 u ⟨p, x₂⟩ * K ⟨p, x₂⟩ := by
  let w := derivX2 u
  let r : ℝ → ℝ := fun x₁ ↦ D.γ₁ x₁ + η
  let s : ℝ → ℝ := fun x₁ ↦ D.γ₂ x₁ - η
  let F : ℝ → ℝ → ℂ := fun x₂ x₁ ↦ Complex.I * w ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩
  let Ft : ℝ → ℝ → ℂ := fun x₂ x₁ ↦
    Complex.I * (derivX1 w ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩ + w ⟨x₁, x₂⟩ * K₁ ⟨x₁, x₂⟩)
  let I : ℝ → ℂ := fun x₁ ↦ ∫ x₂ in (r x₁)..(s x₁), F x₂ x₁
  let I' : ℝ → ℂ := fun x₁ ↦
    w ⟨x₁, r x₁⟩ * K ⟨x₁, r x₁⟩ * (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
      w ⟨x₁, s x₁⟩ * K ⟨x₁, s x₁⟩ * (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))
  have hsub_pq : Set.Icc p q ⊆ Set.Ioo D.a₁ D.b₁ := fun x hx ↦ ⟨hp.trans_le hx.1, hx.2.trans_lt hq⟩
  have hsub_Icc : Set.Icc p q ⊆ Set.Icc D.a₁ D.b₁ :=
    fun x hx ↦ ⟨(hp.le).trans hx.1, hx.2.trans hq.le⟩
  have hr_cont : ContinuousOn r (Set.Icc p q) :=
    (D.continuous_lower.mono hsub_Icc).add continuousOn_const
  have hs_cont : ContinuousOn s (Set.Icc p q) :=
    (D.continuous_upper.mono hsub_Icc).sub continuousOn_const
  have hlocal : ∀ t₀ ∈ Set.Icc p q, ∃ A B δ' : ℝ,
      0 < δ' ∧
      (∀ x₂ ∈ Set.Icc A B, ∀ x₁ ∈ Set.Icc (max p (t₀ - δ')) (min q (t₀ + δ')),
        (⟨x₁, x₂⟩ : ℂ) ∈ D.interiorRegion ∧ x₁ ≠ ξ₁) ∧
      (∀ x₁ ∈ Set.Icc (max p (t₀ - δ')) (min q (t₀ + δ')),
        r x₁ ∈ Set.Ioo A B ∧ s x₁ ∈ Set.Ioo A B) := by
    intro t₀ ht₀
    set A := r t₀ - η / 2
    set B := s t₀ + η / 2
    have hγ₁t₀ : D.γ₁ t₀ < A := by dsimp [A, r]; linarith
    have hγ₂t₀ : B < D.γ₂ t₀ := by dsimp [B, s]; linarith
    have hAt₀ : A < r t₀ := by dsimp [A]; linarith
    have hBt₀ : s t₀ < B := by dsimp [B]; linarith
    have hrt₀_lt : r t₀ < s t₀ := hη_lt t₀ ht₀
    have hc1 : ContinuousWithinAt D.γ₁ (Set.Icc p q) t₀ :=
      (D.continuous_lower.mono hsub_Icc) t₀ ht₀
    have hc2 : ContinuousWithinAt D.γ₂ (Set.Icc p q) t₀ :=
      (D.continuous_upper.mono hsub_Icc) t₀ ht₀
    have hev1 : ∀ᶠ x₁ in 𝓝[Set.Icc p q] t₀, D.γ₁ x₁ < A :=
      hc1.eventually (isOpen_Iio.mem_nhds hγ₁t₀)
    have hev2 : ∀ᶠ x₁ in 𝓝[Set.Icc p q] t₀, B < D.γ₂ x₁ :=
      hc2.eventually (isOpen_Ioi.mem_nhds hγ₂t₀)
    have hevr : ∀ᶠ x₁ in 𝓝[Set.Icc p q] t₀, r x₁ ∈ Set.Ioo A B :=
      (hr_cont t₀ ht₀).eventually (isOpen_Ioo.mem_nhds ⟨hAt₀, hrt₀_lt.trans hBt₀⟩)
    have hevs : ∀ᶠ x₁ in 𝓝[Set.Icc p q] t₀, s x₁ ∈ Set.Ioo A B :=
      (hs_cont t₀ ht₀).eventually (isOpen_Ioo.mem_nhds ⟨hAt₀.trans hrt₀_lt, hBt₀⟩)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
      (((hev1.and hev2).and (hevr.and hevs)))
    refine ⟨A, B, δ / 2, half_pos hδpos, fun x₂ hx₂ x₁ hx₁ ↦ ?_, fun x₁ hx₁ ↦ ?_⟩
    · have hx₁_pq : x₁ ∈ Set.Icc p q :=
        ⟨le_trans (le_max_left _ _) hx₁.1, le_trans hx₁.2 (min_le_left _ _)⟩
      have hx₁_ball : x₁ ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : t₀ - δ / 2 ≤ x₁ := le_trans (le_max_right _ _) hx₁.1
        have h2 : x₁ ≤ t₀ + δ / 2 := le_trans hx₁.2 (min_le_right _ _)
        constructor <;> linarith
      have hprop := hδ ⟨hx₁_ball, hx₁_pq⟩
      have hmem : (⟨x₁, x₂⟩ : ℂ) ∈ D.interiorRegion := by
        rw [D.mem_interiorRegion_iff]
        exact ⟨hsub_pq hx₁_pq, ⟨hprop.1.1.trans_le hx₂.1, hx₂.2.trans_lt hprop.1.2⟩⟩
      exact ⟨hmem, hnoξ x₁ hx₁_pq⟩
    · have hx₁_pq : x₁ ∈ Set.Icc p q :=
        ⟨le_trans (le_max_left _ _) hx₁.1, le_trans hx₁.2 (min_le_left _ _)⟩
      have hx₁_ball : x₁ ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : t₀ - δ / 2 ≤ x₁ := le_trans (le_max_right _ _) hx₁.1
        have h2 : x₁ ≤ t₀ + δ / 2 := le_trans hx₁.2 (min_le_right _ _)
        constructor <;> linarith
      exact (hδ ⟨hx₁_ball, hx₁_pq⟩).2
  have hI_cont : ContinuousOn I (Set.Icc p q) := by
    intro t₀ ht₀
    obtain ⟨A, B, δ', hδ', hbox, hrs_sub⟩ := hlocal t₀ ht₀
    let t₁ := max p (t₀ - δ')
    let t₂ := min q (t₀ + δ')
    have ht₀_sub : t₀ ∈ Set.Icc t₁ t₂ :=
      ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
    have ht_sub : Set.Icc t₁ t₂ ⊆ Set.Icc p q :=
      fun x hx ↦ ⟨le_trans (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩
    have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc A B ×ˢ Set.Icc t₁ t₂) := by
      have hmap : Continuous (fun q : ℝ × ℝ ↦ (⟨q.2, q.1⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk continuous_fst)
      have hw_c : ContinuousOn (fun q : ℝ × ℝ ↦ w ⟨q.2, q.1⟩)
          (Set.Icc A B ×ˢ Set.Icc t₁ t₂) :=
        hu.2.2.2.1.comp hmap.continuousOn fun q hq ↦
          interior_subset (hbox q.1 hq.1 q.2 hq.2).1
      have hK_c : ContinuousOn (fun q : ℝ × ℝ ↦ K ⟨q.2, q.1⟩)
          (Set.Icc A B ×ˢ Set.Icc t₁ t₂) :=
        hKc.comp hmap.continuousOn fun q hq ↦ (hbox q.1 hq.1 q.2 hq.2).2
      exact (continuousOn_const.mul hw_c).mul hK_c
    have hI_sub : ContinuousOn I (Set.Icc t₁ t₂) :=
      intervalIntegral.continuousOn_integral_of_continuousOn hF_cont (hr_cont.mono ht_sub)
        (hs_cont.mono ht_sub) (fun x hx ↦ Set.Ioo_subset_Icc_self (hrs_sub x hx).1)
        (fun x hx ↦ Set.Ioo_subset_Icc_self (hrs_sub x hx).2)
    have hmem : Set.Icc t₁ t₂ ∈ 𝓝[Set.Icc p q] t₀ := by
      rw [Metric.mem_nhdsWithin_iff]
      refine ⟨δ', hδ', fun x hx ↦ ?_⟩
      have hx_ball : x ∈ Metric.ball t₀ δ' := hx.1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx_ball
      exact ⟨max_le hx.2.1 (by linarith [hx_ball.1]), le_min hx.2.2 (by linarith [hx_ball.2])⟩
    exact (hI_sub t₀ ht₀_sub).mono_left (nhdsWithin_le_iff.mpr hmem)
  have hI_deriv : ∀ t₀ ∈ Set.Ioo p q, HasDerivAt I (I' t₀) t₀ := by
    intro t₀ ht₀
    obtain ⟨A, B, δ', hδ', hbox, hrs_sub⟩ := hlocal t₀ (Set.Ioo_subset_Icc_self ht₀)
    set δ₀ := min δ' (min (t₀ - p) (q - t₀))
    have hδ₀ : 0 < δ₀ := lt_min hδ' (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    have hsub_t : Set.Icc (t₀ - δ₀) (t₀ + δ₀) ⊆
        Set.Icc (max p (t₀ - δ')) (min q (t₀ + δ')) := by
      intro x hx
      refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩ <;> linarith [hx.1, hx.2,
        min_le_left δ' (min (t₀ - p) (q - t₀)), min_le_right δ' (min (t₀ - p) (q - t₀)),
        min_le_left (t₀ - p) (q - t₀), min_le_right (t₀ - p) (q - t₀)]
    have hmap : Continuous (fun q : ℝ × ℝ ↦ (⟨q.2, q.1⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk continuous_fst)
    have hF_c : ContinuousOn (Function.uncurry F)
        (Set.Icc A B ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)) := by
      have hw_c : ContinuousOn (fun q : ℝ × ℝ ↦ w ⟨q.2, q.1⟩)
          (Set.Icc A B ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)) :=
        hu.2.2.2.1.comp hmap.continuousOn fun q hq ↦
          interior_subset (hbox q.1 hq.1 q.2 (hsub_t hq.2)).1
      have hK_c : ContinuousOn (fun q : ℝ × ℝ ↦ K ⟨q.2, q.1⟩)
          (Set.Icc A B ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)) :=
        hKc.comp hmap.continuousOn fun q hq ↦ (hbox q.1 hq.1 q.2 (hsub_t hq.2)).2
      exact (continuousOn_const.mul hw_c).mul hK_c
    have hFt_c : ContinuousOn (Function.uncurry Ft)
        (Set.Icc A B ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)) := by
      have hw_c : ContinuousOn (fun q : ℝ × ℝ ↦ w ⟨q.2, q.1⟩)
          (Set.Icc A B ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)) :=
        hu.2.2.2.1.comp hmap.continuousOn fun q hq ↦
          interior_subset (hbox q.1 hq.1 q.2 (hsub_t hq.2)).1
      have hdw_c : ContinuousOn (fun q : ℝ × ℝ ↦ derivX1 w ⟨q.2, q.1⟩)
          (Set.Icc A B ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)) :=
        (continuousOn_derivX2_interior hu).1.comp hmap.continuousOn fun q hq ↦
          (hbox q.1 hq.1 q.2 (hsub_t hq.2)).1
      have hK_c : ContinuousOn (fun q : ℝ × ℝ ↦ K ⟨q.2, q.1⟩)
          (Set.Icc A B ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)) :=
        hKc.comp hmap.continuousOn fun q hq ↦ (hbox q.1 hq.1 q.2 (hsub_t hq.2)).2
      have hK₁_c : ContinuousOn (fun q : ℝ × ℝ ↦ K₁ ⟨q.2, q.1⟩)
          (Set.Icc A B ×ˢ Set.Icc (t₀ - δ₀) (t₀ + δ₀)) :=
        hK₁c.comp hmap.continuousOn fun q hq ↦ (hbox q.1 hq.1 q.2 (hsub_t hq.2)).2
      exact continuousOn_const.mul ((hdw_c.mul hK_c).add (hw_c.mul hK₁_c))
    have hderiv_x1 : ∀ x₂ ∈ Set.Icc A B, ∀ x₁ ∈ Set.Icc (t₀ - δ₀) (t₀ + δ₀),
        HasDerivAt (fun τ ↦ F x₂ τ) (Ft x₂ x₁) x₁ := fun x₂ hx₂ x₁ hx₁ ↦ by
      have hpt := hbox x₂ hx₂ x₁ (hsub_t hx₁)
      have hw1 : HasDerivAt (fun τ : ℝ ↦ w ⟨τ, x₂⟩) (derivX1 w ⟨x₁, x₂⟩) x₁ :=
        hasDerivAt_derivX2_fst hu hpt.1
      have hK1 : HasDerivAt (fun τ : ℝ ↦ K ⟨τ, x₂⟩) (K₁ ⟨x₁, x₂⟩) x₁ :=
        hdK₁ ⟨x₁, x₂⟩ hpt.2
      exact (((hw1.mul hK1).const_mul Complex.I).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp only [F, Pi.mul_apply]; ring)).congr_deriv
        (by dsimp only [Ft])
    have hr_mem : ∀ᶠ t in 𝓝 t₀, r t ∈ Set.Icc A B := by
      filter_upwards [Icc_mem_nhds (sub_lt_self t₀ hδ₀) (lt_add_of_pos_right t₀ hδ₀)] with t ht
      exact Set.Ioo_subset_Icc_self (hrs_sub t (hsub_t ht)).1
    have hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Set.Icc A B := by
      filter_upwards [Icc_mem_nhds (sub_lt_self t₀ hδ₀) (lt_add_of_pos_right t₀ hδ₀)] with t ht
      exact Set.Ioo_subset_Icc_self (hrs_sub t (hsub_t ht)).2
    have ht₀_oo : t₀ ∈ Set.Ioo D.a₁ D.b₁ := hsub_pq (Set.Ioo_subset_Icc_self ht₀)
    have hr_d : HasDerivAt r (deriv D.γ₁ t₀) t₀ :=
      (D.differentiable_lower t₀ ht₀_oo).hasDerivAt.add_const η
    have hs_d : HasDerivAt s (deriv D.γ₂ t₀) t₀ :=
      (D.differentiable_upper t₀ ht₀_oo).hasDerivAt.sub_const η
    have hleib := intervalIntegral.hasDerivAt_integral_smul_of_continuousOn
      (F := F) (Ft := Ft) hδ₀ hF_c hFt_c hderiv_x1 hr_mem hs_mem hr_d hs_d
    have ht₀_mem : t₀ ∈ Set.Icc (t₀ - δ₀) (t₀ + δ₀) := ⟨by linarith, by linarith⟩
    have hr_s : r t₀ ∈ Set.Icc A B := Set.Ioo_subset_Icc_self (hrs_sub t₀ (hsub_t ht₀_mem)).1
    have hs_s : s t₀ ∈ Set.Icc A B := Set.Ioo_subset_Icc_self (hrs_sub t₀ (hsub_t ht₀_mem)).2
    have hinner : ∫ x₂ in (r t₀)..(s t₀), Ft x₂ t₀ =
        w ⟨t₀, r t₀⟩ * K ⟨t₀, r t₀⟩ - w ⟨t₀, s t₀⟩ * K ⟨t₀, s t₀⟩ := by
      have hsub_rs : Set.Icc (r t₀) (s t₀) ⊆ Set.Icc A B := Set.Icc_subset_Icc hr_s.1 hs_s.2
      have hG_c : ContinuousOn (fun x₂ ↦ -(w ⟨t₀, x₂⟩ * K ⟨t₀, x₂⟩))
          (Set.Icc (r t₀) (s t₀)) := by
        have hmap1 : Continuous (fun x₂ : ℝ ↦ (⟨t₀, x₂⟩ : ℂ)) :=
          Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
        exact ((hu.2.2.2.1.comp hmap1.continuousOn fun x₂ hx₂ ↦
            interior_subset (hbox x₂ (hsub_rs hx₂) t₀ (hsub_t ht₀_mem)).1).mul
          (hKc.comp hmap1.continuousOn fun x₂ hx₂ ↦
            (hbox x₂ (hsub_rs hx₂) t₀ (hsub_t ht₀_mem)).2)).neg
      have hG_d : ∀ x₂ ∈ Set.Ioo (r t₀) (s t₀),
          HasDerivAt (fun τ ↦ -(w ⟨t₀, τ⟩ * K ⟨t₀, τ⟩)) (Ft x₂ t₀) x₂ := fun x₂ hx₂ ↦ by
        have hpt := hbox x₂ (hsub_rs (Set.Ioo_subset_Icc_self hx₂)) t₀ (hsub_t ht₀_mem)
        have hw2 := hasDerivAt_derivX2_snd hu hpt.1
        have hK2 := hdK₂ ⟨t₀, x₂⟩ hpt.2
        have hpde := hu.2.2.2.2 ⟨t₀, x₂⟩ hpt.1
        rw [compositeOp_def] at hpde
        have hcr_pt := hcr ⟨t₀, x₂⟩ hpt.2
        refine (hw2.mul hK2).neg.congr_deriv ?_
        dsimp only [Ft, w]
        linear_combination -(K ⟨t₀, x₂⟩) * hpde - (derivX2 u ⟨t₀, x₂⟩) * hcr_pt
      have hFt_ii : IntervalIntegrable (fun x₂ ↦ Ft x₂ t₀) volume (r t₀) (s t₀) := by
        have hsub' : Set.uIcc (r t₀) (s t₀) ⊆ Set.Icc A B := by
          rw [Set.uIcc_of_le (hη_lt t₀ (Set.Ioo_subset_Icc_self ht₀)).le]
          exact hsub_rs
        exact ((hFt_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun x₂ hx₂ ↦ ⟨hsub' hx₂, ht₀_mem⟩)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (hη_lt t₀ (Set.Ioo_subset_Icc_self ht₀)).le hG_c hG_d hFt_ii
      rw [hftc]
      ring
    refine hleib.congr_deriv ?_
    rw [hinner]
    dsimp only [F, I', w]
    simp only [Complex.real_smul]
    ring
  have hI'_int : IntervalIntegrable I' volume p q := by
    have hmap_r : ContinuousOn (fun x₁ ↦ (⟨x₁, r x₁⟩ : ℂ)) (Set.Icc p q) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk hr_cont)
    have hmap_s : ContinuousOn (fun x₁ ↦ (⟨x₁, s x₁⟩ : ℂ)) (Set.Icc p q) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk hs_cont)
    have hreg_mem : ∀ x₁ ∈ Set.Icc p q,
        (⟨x₁, r x₁⟩ : ℂ) ∈ D.interiorRegion ∧ (⟨x₁, s x₁⟩ : ℂ) ∈ D.interiorRegion := by
      intro x₁ hx₁
      have hx₁_oo := hsub_pq hx₁
      have hlt := hη_lt x₁ hx₁
      constructor <;> rw [D.mem_interiorRegion_iff] <;> exact ⟨hx₁_oo, ⟨by linarith, by linarith⟩⟩
    have hwKr : ContinuousOn (fun x₁ ↦ w ⟨x₁, r x₁⟩ * K ⟨x₁, r x₁⟩) (Set.Icc p q) :=
      (hu.2.2.2.1.comp hmap_r fun x₁ hx₁ ↦ interior_subset (hreg_mem x₁ hx₁).1).mul
        (hKc.comp hmap_r fun x₁ hx₁ ↦ hnoξ x₁ hx₁)
    have hwKs : ContinuousOn (fun x₁ ↦ w ⟨x₁, s x₁⟩ * K ⟨x₁, s x₁⟩) (Set.Icc p q) :=
      (hu.2.2.2.1.comp hmap_s fun x₁ hx₁ ↦ interior_subset (hreg_mem x₁ hx₁).2).mul
        (hKc.comp hmap_s fun x₁ hx₁ ↦ hnoξ x₁ hx₁)
    have hγ₁_ii : IntervalIntegrable (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))
        volume p q := by
      have hd : IntegrableOn (fun x₁ : ℝ ↦ ((deriv D.γ₁ x₁ : ℝ) : ℂ)) (Set.Icc p q) :=
        Complex.ofRealCLM.integrable_comp (D.integrable_deriv_lower.mono_set hsub_Icc)
      have hii : IntervalIntegrable (fun x₁ : ℝ ↦ ((deriv D.γ₁ x₁ : ℝ) : ℂ)) volume p q :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).2 hd
      exact intervalIntegrable_const.sub (hii.const_mul Complex.I)
    have hγ₂_ii : IntervalIntegrable (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))
        volume p q := by
      have hd : IntegrableOn (fun x₁ : ℝ ↦ ((deriv D.γ₂ x₁ : ℝ) : ℂ)) (Set.Icc p q) :=
        Complex.ofRealCLM.integrable_comp (D.integrable_deriv_upper.mono_set hsub_Icc)
      have hii : IntervalIntegrable (fun x₁ : ℝ ↦ ((deriv D.γ₂ x₁ : ℝ) : ℂ)) volume p q :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).2 hd
      exact intervalIntegrable_const.sub (hii.const_mul Complex.I)
    have h1 := hγ₁_ii.continuousOn_mul (by rw [Set.uIcc_of_le hpq]; exact hwKr)
    have h2 := hγ₂_ii.continuousOn_mul (by rw [Set.uIcc_of_le hpq]; exact hwKs)
    exact (h1.congr fun x₁ _ ↦ by ring).sub (h2.congr fun x₁ _ ↦ by ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hI_cont hI_deriv hI'_int

private lemma green_interval_eq_of_cr {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ₁ p q : ℝ} (hpq : p ≤ q)
    (hp : D.a₁ < p) (hq : q < D.b₁) (hnoξ : ∀ x₁ ∈ Set.Icc p q, x₁ ≠ ξ₁)
    {K K₁ K₂ : ℂ → ℂ}
    (hKc : ContinuousOn K {z : ℂ | z.re ≠ ξ₁})
    (hK₁c : ContinuousOn K₁ {z : ℂ | z.re ≠ ξ₁})
    (hdK₁ : ∀ z : ℂ, z.re ≠ ξ₁ → HasDerivAt (fun t : ℝ ↦ K ⟨t, z.im⟩) (K₁ z) z.re)
    (hdK₂ : ∀ z : ℂ, z.re ≠ ξ₁ → HasDerivAt (fun t : ℝ ↦ K ⟨z.re, t⟩) (K₂ z) z.im)
    (hcr : ∀ z : ℂ, z.re ≠ ξ₁ → K₂ z + Complex.I * K₁ z = 0) :
    (∫ x₁ in p..q,
      derivX2 u (D.lowerGraph x₁) * K (D.lowerGraph x₁) *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
        derivX2 u (D.upperGraph x₁) * K (D.upperGraph x₁) *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) =
      (∫ x₂ in (D.γ₁ q)..(D.γ₂ q), Complex.I * derivX2 u ⟨q, x₂⟩ * K ⟨q, x₂⟩) -
        ∫ x₂ in (D.γ₁ p)..(D.γ₂ p), Complex.I * derivX2 u ⟨p, x₂⟩ * K ⟨p, x₂⟩ := by
  have hsub_Icc : Set.Icc p q ⊆ Set.Icc D.a₁ D.b₁ :=
    fun x hx ↦ ⟨(hp.le).trans hx.1, hx.2.trans hq.le⟩
  have hsub_oo : Set.Icc p q ⊆ Set.Ioo D.a₁ D.b₁ := fun x hx ↦ ⟨hp.trans_le hx.1, hx.2.trans_lt hq⟩
  have hgap_c : ContinuousOn (fun x₁ ↦ D.γ₂ x₁ - D.γ₁ x₁) (Set.Icc p q) :=
    (D.continuous_upper.mono hsub_Icc).sub (D.continuous_lower.mono hsub_Icc)
  obtain ⟨x₀, hx₀, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨p, Set.left_mem_Icc.mpr hpq⟩ hgap_c
  set m := D.γ₂ x₀ - D.γ₁ x₀
  have hm_pos : 0 < m := sub_pos.mpr (D.lower_lt_upper x₀ (hsub_oo hx₀))
  have hm_le : ∀ x₁ ∈ Set.Icc p q, m ≤ D.γ₂ x₁ - D.γ₁ x₁ :=
    fun x₁ hx₁ ↦ isMinOn_iff.mp hx₀_min x₁ hx₁
  let R := TauCeti.Green.verticalRegion p q D.γ₁ D.γ₂
  have hR_comp : IsCompact R :=
    TauCeti.Green.isCompact_verticalRegion (D.continuous_lower.mono hsub_Icc)
      (D.continuous_upper.mono hsub_Icc)
  have hR_sub_D : R ⊆ D.region := fun z hz ↦ by
    rw [TauCeti.Green.mem_verticalRegion] at hz
    rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
    exact ⟨hsub_Icc hz.1, hz.2⟩
  have hR_noξ : R ⊆ {z : ℂ | z.re ≠ ξ₁} := fun z hz ↦ by
    rw [TauCeti.Green.mem_verticalRegion] at hz
    exact hnoξ z.1 hz.1
  have hwK_c : ContinuousOn (fun z : ℂ ↦ derivX2 u z * K z) R :=
    (hu.2.2.2.1.mono hR_sub_D).mul (hKc.mono hR_noξ)
  have hR_ne : R.Nonempty := ⟨D.lowerGraph p, by
    rw [TauCeti.Green.mem_verticalRegion]
    have hlt := D.lower_lt_upper p (hsub_oo (Set.left_mem_Icc.mpr hpq))
    exact ⟨Set.left_mem_Icc.mpr hpq, le_rfl, hlt.le⟩⟩
  obtain ⟨zM, _, hzM⟩ := hR_comp.exists_isMaxOn hR_ne hwK_c.norm
  set M := max ‖derivX2 u zM * K zM‖ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ z ∈ R, ‖derivX2 u z * K z‖ ≤ M :=
    fun z hz ↦ (isMaxOn_iff.mp hzM z hz).trans (le_max_left _ _)
  let Fη : ℝ → ℝ → ℂ := fun η x₁ ↦
    derivX2 u ⟨x₁, D.γ₁ x₁ + η⟩ * K ⟨x₁, D.γ₁ x₁ + η⟩ *
        (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
      derivX2 u ⟨x₁, D.γ₂ x₁ - η⟩ * K ⟨x₁, D.γ₂ x₁ - η⟩ *
        (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))
  let F0 : ℝ → ℂ := fun x₁ ↦
    derivX2 u (D.lowerGraph x₁) * K (D.lowerGraph x₁) *
        (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
      derivX2 u (D.upperGraph x₁) * K (D.upperGraph x₁) *
        (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))
  let h_bound : ℝ → ℝ := fun x₁ ↦ M * (1 + |deriv D.γ₁ x₁|) + M * (1 + |deriv D.γ₂ x₁|)
  have h_bound_int : IntervalIntegrable h_bound volume p q := by
    have h1 : IntervalIntegrable (fun x₁ : ℝ ↦ M * (1 + |deriv D.γ₁ x₁|)) volume p q :=
      (intervalIntegrable_const.add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hpq).2
          (D.integrable_deriv_lower.mono_set hsub_Icc).norm)).const_mul M
    have h2 : IntervalIntegrable (fun x₁ : ℝ ↦ M * (1 + |deriv D.γ₂ x₁|)) volume p q :=
      (intervalIntegrable_const.add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hpq).2
          (D.integrable_deriv_upper.mono_set hsub_Icc).norm)).const_mul M
    exact h1.add h2
  have h_lhs_lim : Tendsto (fun η : ℝ ↦ ∫ x₁ in p..q, Fη η x₁) (𝓝[>] 0)
      (𝓝 (∫ x₁ in p..q, F0 x₁)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence h_bound ?_ ?_
      h_bound_int ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hm_pos)] with η hη
      have hr_c : ContinuousOn (fun x₁ ↦ D.γ₁ x₁ + η) (Set.Icc p q) :=
        (D.continuous_lower.mono hsub_Icc).add continuousOn_const
      have hs_c : ContinuousOn (fun x₁ ↦ D.γ₂ x₁ - η) (Set.Icc p q) :=
        (D.continuous_upper.mono hsub_Icc).sub continuousOn_const
      have hmap_r : ContinuousOn (fun x₁ ↦ (⟨x₁, D.γ₁ x₁ + η⟩ : ℂ)) (Set.Icc p q) :=
        Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (continuousOn_id.prodMk hr_c)
      have hmap_s : ContinuousOn (fun x₁ ↦ (⟨x₁, D.γ₂ x₁ - η⟩ : ℂ)) (Set.Icc p q) :=
        Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (continuousOn_id.prodMk hs_c)
      have hr_mem : ∀ x₁ ∈ Set.Icc p q, (⟨x₁, D.γ₁ x₁ + η⟩ : ℂ) ∈ R := fun x₁ hx₁ ↦ by
        rw [TauCeti.Green.mem_verticalRegion]
        exact ⟨hx₁, by linarith [hη.1], by linarith [hm_le x₁ hx₁, hη.2]⟩
      have hs_mem : ∀ x₁ ∈ Set.Icc p q, (⟨x₁, D.γ₂ x₁ - η⟩ : ℂ) ∈ R := fun x₁ hx₁ ↦ by
        rw [TauCeti.Green.mem_verticalRegion]
        exact ⟨hx₁, by linarith [hm_le x₁ hx₁, hη.2], by linarith [hη.1]⟩
      have h1m : AEStronglyMeasurable
          (fun x₁ ↦ derivX2 u ⟨x₁, D.γ₁ x₁ + η⟩ * K ⟨x₁, D.γ₁ x₁ + η⟩ *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)))
          (volume.restrict (Set.uIoc p q)) := by
        rw [Set.uIoc_of_le hpq]
        have hc : ContinuousOn (fun x₁ ↦ derivX2 u ⟨x₁, D.γ₁ x₁ + η⟩ * K ⟨x₁, D.γ₁ x₁ + η⟩)
            (Set.Icc p q) := hwK_c.comp hmap_r hr_mem
        have ha1 : AEStronglyMeasurable (fun x₁ ↦ 1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))
            (volume.restrict (Set.Ioc p q)) :=
          aestronglyMeasurable_const.sub (aestronglyMeasurable_const.mul
            (Complex.ofRealCLM.integrable_comp
              (D.integrable_deriv_lower.mono_set
                (Set.Ioc_subset_Icc_self.trans hsub_Icc))).aestronglyMeasurable)
        exact (hc.mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc).mul ha1
      have h2m : AEStronglyMeasurable
          (fun x₁ ↦ derivX2 u ⟨x₁, D.γ₂ x₁ - η⟩ * K ⟨x₁, D.γ₂ x₁ - η⟩ *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ)))
          (volume.restrict (Set.uIoc p q)) := by
        rw [Set.uIoc_of_le hpq]
        have hc : ContinuousOn (fun x₁ ↦ derivX2 u ⟨x₁, D.γ₂ x₁ - η⟩ * K ⟨x₁, D.γ₂ x₁ - η⟩)
            (Set.Icc p q) := hwK_c.comp hmap_s hs_mem
        have ha2 : AEStronglyMeasurable (fun x₁ ↦ 1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))
            (volume.restrict (Set.Ioc p q)) :=
          aestronglyMeasurable_const.sub (aestronglyMeasurable_const.mul
            (Complex.ofRealCLM.integrable_comp
              (D.integrable_deriv_upper.mono_set
                (Set.Ioc_subset_Icc_self.trans hsub_Icc))).aestronglyMeasurable)
        exact (hc.mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc).mul ha2
      exact h1m.sub h2m
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hm_pos)] with η hη
      filter_upwards with x₁
      intro hx₁
      rw [Set.uIoc_of_le hpq] at hx₁
      have hx₁_cc : x₁ ∈ Set.Icc p q := Set.Ioc_subset_Icc_self hx₁
      have hr_mem : (⟨x₁, D.γ₁ x₁ + η⟩ : ℂ) ∈ R := by
        rw [TauCeti.Green.mem_verticalRegion]
        exact ⟨hx₁_cc, by linarith [hη.1], by linarith [hm_le x₁ hx₁_cc, hη.2]⟩
      have hs_mem : (⟨x₁, D.γ₂ x₁ - η⟩ : ℂ) ∈ R := by
        rw [TauCeti.Green.mem_verticalRegion]
        exact ⟨hx₁_cc, by linarith [hm_le x₁ hx₁_cc, hη.2], by linarith [hη.1]⟩
      have h1 : ‖derivX2 u ⟨x₁, D.γ₁ x₁ + η⟩ * K ⟨x₁, D.γ₁ x₁ + η⟩ *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))‖ ≤ M * (1 + |deriv D.γ₁ x₁|) := by
        rw [norm_mul]
        refine mul_le_mul (hM_bd _ hr_mem) ?_ (norm_nonneg _) hM_nn
        calc ‖1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ = 1 + |deriv D.γ₁ x₁| := by
              rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖derivX2 u ⟨x₁, D.γ₂ x₁ - η⟩ * K ⟨x₁, D.γ₂ x₁ - η⟩ *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))‖ ≤ M * (1 + |deriv D.γ₂ x₁|) := by
        rw [norm_mul]
        refine mul_le_mul (hM_bd _ hs_mem) ?_ (norm_nonneg _) hM_nn
        calc ‖1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ)‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ = 1 + |deriv D.γ₂ x₁| := by
              rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    · filter_upwards with x₁
      intro hx₁
      rw [Set.uIoc_of_le hpq] at hx₁
      have hx₁_cc : x₁ ∈ Set.Icc p q := Set.Ioc_subset_Icc_self hx₁
      have hr_tend : Tendsto (fun η : ℝ ↦ (⟨x₁, D.γ₁ x₁ + η⟩ : ℂ)) (𝓝[>] 0)
          (𝓝[R] (D.lowerGraph x₁)) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have hc : Continuous (fun η : ℝ ↦ (⟨x₁, D.γ₁ x₁ + η⟩ : ℂ)) :=
            Complex.equivRealProdCLM.symm.continuous.comp
              (continuous_const.prodMk (continuous_const.add continuous_id))
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (half_pos hm_pos)] with η hη
          rw [TauCeti.Green.mem_verticalRegion]
          exact ⟨hx₁_cc, by linarith [hη.1], by linarith [hm_le x₁ hx₁_cc, hη.2]⟩
      have hs_tend : Tendsto (fun η : ℝ ↦ (⟨x₁, D.γ₂ x₁ - η⟩ : ℂ)) (𝓝[>] 0)
          (𝓝[R] (D.upperGraph x₁)) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have hc : Continuous (fun η : ℝ ↦ (⟨x₁, D.γ₂ x₁ - η⟩ : ℂ)) :=
            Complex.equivRealProdCLM.symm.continuous.comp
              (continuous_const.prodMk (continuous_const.sub continuous_id))
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (half_pos hm_pos)] with η hη
          rw [TauCeti.Green.mem_verticalRegion]
          exact ⟨hx₁_cc, by linarith [hm_le x₁ hx₁_cc, hη.2], by linarith [hη.1]⟩
      have hr_mem_R : D.lowerGraph x₁ ∈ R := by
        rw [TauCeti.Green.mem_verticalRegion]
        exact ⟨hx₁_cc, le_rfl, (D.lower_lt_upper x₁ (hsub_oo hx₁_cc)).le⟩
      have hs_mem_R : D.upperGraph x₁ ∈ R := by
        rw [TauCeti.Green.mem_verticalRegion]
        exact ⟨hx₁_cc, (D.lower_lt_upper x₁ (hsub_oo hx₁_cc)).le, le_rfl⟩
      have hlim1 := (hwK_c (D.lowerGraph x₁) hr_mem_R).tendsto.comp hr_tend
      have hlim2 := (hwK_c (D.upperGraph x₁) hs_mem_R).tendsto.comp hs_tend
      exact (hlim1.mul_const _).sub (hlim2.mul_const _)
  have h_vert_lim : ∀ x₁ ∈ Set.Icc p q,
      Tendsto (fun η : ℝ ↦
        ∫ x₂ in (D.γ₁ x₁ + η)..(D.γ₂ x₁ - η), Complex.I * derivX2 u ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩)
        (𝓝[>] 0)
        (𝓝 (∫ x₂ in (D.γ₁ x₁)..(D.γ₂ x₁), Complex.I * derivX2 u ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩)) := by
    intro x₁ hx₁
    have hlt_x : D.γ₁ x₁ < D.γ₂ x₁ := D.lower_lt_upper x₁ (hsub_oo hx₁)
    have hf_c : ContinuousOn (fun x₂ : ℝ ↦ Complex.I * derivX2 u ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩)
        (Set.Icc (D.γ₁ x₁) (D.γ₂ x₁)) := by
      have hmap : Continuous (fun x₂ : ℝ ↦ (⟨x₁, x₂⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
      have hw_c : ContinuousOn (fun x₂ : ℝ ↦ derivX2 u ⟨x₁, x₂⟩) (Set.Icc (D.γ₁ x₁) (D.γ₂ x₁)) :=
        hu.2.2.2.1.comp hmap.continuousOn fun x₂ hx₂ ↦
          hR_sub_D (TauCeti.Green.mem_verticalRegion.mpr ⟨hx₁, hx₂⟩)
      have hK_c : ContinuousOn (fun x₂ : ℝ ↦ K ⟨x₁, x₂⟩) (Set.Icc (D.γ₁ x₁) (D.γ₂ x₁)) :=
        hKc.comp hmap.continuousOn fun x₂ hx₂ ↦
          hR_noξ (TauCeti.Green.mem_verticalRegion.mpr ⟨hx₁, hx₂⟩)
      exact (continuousOn_const.mul hw_c).mul hK_c
    have hf_on : IntegrableOn (fun x₂ : ℝ ↦ Complex.I * derivX2 u ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩)
        (Set.uIcc (D.γ₁ x₁) (D.γ₂ x₁)) volume := by
      rw [Set.uIcc_of_le hlt_x.le]
      exact hf_c.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hf_on
    have ht1 : Tendsto (fun η : ℝ ↦ D.γ₂ x₁ - η) (𝓝[>] 0)
        (𝓝[Set.uIcc (D.γ₁ x₁) (D.γ₂ x₁)] (D.γ₂ x₁)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hsub : Continuous (fun η : ℝ ↦ D.γ₂ x₁ - η) := by fun_prop
        simpa only [sub_zero] using
          (hsub.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (half_pos hm_pos)] with η hη
        rw [Set.uIcc_of_le hlt_x.le]
        exact ⟨by linarith [hm_le x₁ hx₁, hη.2], by linarith [hη.1]⟩
    have ht2 : Tendsto (fun η : ℝ ↦ D.γ₁ x₁ + η) (𝓝[>] 0)
        (𝓝[Set.uIcc (D.γ₁ x₁) (D.γ₂ x₁)] (D.γ₁ x₁)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hadd : Continuous (fun η : ℝ ↦ D.γ₁ x₁ + η) := by fun_prop
        simpa only [add_zero] using
          (hadd.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (half_pos hm_pos)] with η hη
        rw [Set.uIcc_of_le hlt_x.le]
        exact ⟨by linarith [hη.1], by linarith [hm_le x₁ hx₁, hη.2]⟩
    have hL1 : Tendsto (fun η : ℝ ↦
        ∫ x₂ in (D.γ₁ x₁)..(D.γ₂ x₁ - η), Complex.I * derivX2 u ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩)
        (𝓝[>] 0)
        (𝓝 (∫ x₂ in (D.γ₁ x₁)..(D.γ₂ x₁), Complex.I * derivX2 u ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩)) :=
      (hprim (D.γ₂ x₁) Set.right_mem_uIcc).tendsto.comp ht1
    have hL2 : Tendsto (fun η : ℝ ↦
        ∫ x₂ in (D.γ₁ x₁)..(D.γ₁ x₁ + η), Complex.I * derivX2 u ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hprim (D.γ₁ x₁) Set.left_mem_uIcc).tendsto.comp ht2
      simpa only [Function.comp_def, intervalIntegral.integral_same] using h0
    have hL : Tendsto (fun η : ℝ ↦
        (∫ x₂ in (D.γ₁ x₁)..(D.γ₂ x₁ - η), Complex.I * derivX2 u ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩) -
          ∫ x₂ in (D.γ₁ x₁)..(D.γ₁ x₁ + η), Complex.I * derivX2 u ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩)
        (𝓝[>] 0)
        (𝓝 (∫ x₂ in (D.γ₁ x₁)..(D.γ₂ x₁), Complex.I * derivX2 u ⟨x₁, x₂⟩ * K ⟨x₁, x₂⟩)) := by
      simpa only [sub_zero] using hL1.sub hL2
    refine hL.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hm_pos)] with η hη
    have hmem1 : D.γ₁ x₁ + η ∈ Set.Icc (D.γ₁ x₁) (D.γ₂ x₁) :=
      ⟨by linarith [hη.1], by linarith [hm_le x₁ hx₁, hη.2]⟩
    have hmem2 : D.γ₂ x₁ - η ∈ Set.Icc (D.γ₁ x₁) (D.γ₂ x₁) :=
      ⟨by linarith [hm_le x₁ hx₁, hη.2], by linarith [hη.1]⟩
    have hii1 := (hf_c.mono
      (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hlt_x.le) hmem1)).intervalIntegrable (μ := volume)
    have hii2 := (hf_c.mono (Set.uIcc_subset_Icc hmem1 hmem2)).intervalIntegrable (μ := volume)
    rw [← intervalIntegral.integral_add_adjacent_intervals hii1 hii2]
    ring
  have h_rhs_lim := (h_vert_lim q (Set.right_mem_Icc.mpr hpq)).sub
    (h_vert_lim p (Set.left_mem_Icc.mpr hpq))
  refine tendsto_nhds_unique (h_lhs_lim.congr' ?_) h_rhs_lim
  filter_upwards [Ioo_mem_nhdsGT (half_pos hm_pos)] with η hη
  exact green_slab_interval_eq hu hpq hp hq hnoξ hη.1
    (fun x₁ hx₁ ↦ by linarith [hm_le x₁ hx₁, hη.2]) hKc hK₁c hdK₁ hdK₂ hcr

/-- Slit Green identity on `[D.a₁, ξ₁ - ε] ∪ [ξ₁ + ε, D.b₁]` for any `IsCompositeSolution D u`
and any Cauchy-Riemann kernel pair `(K, K₁, K₂)` regular off `z.re = ξ₁`. -/
theorem green_slit_integral_eq {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ₁ ε : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (min (ξ₁ - D.a₁) (D.b₁ - ξ₁)))
    {K K₁ K₂ : ℂ → ℂ}
    (hKc : ContinuousOn K {z : ℂ | z.re ≠ ξ₁})
    (hK₁c : ContinuousOn K₁ {z : ℂ | z.re ≠ ξ₁})
    (hdK₁ : ∀ z : ℂ, z.re ≠ ξ₁ → HasDerivAt (fun t : ℝ ↦ K ⟨t, z.im⟩) (K₁ z) z.re)
    (hdK₂ : ∀ z : ℂ, z.re ≠ ξ₁ → HasDerivAt (fun t : ℝ ↦ K ⟨z.re, t⟩) (K₂ z) z.im)
    (hcr : ∀ z : ℂ, z.re ≠ ξ₁ → K₂ z + Complex.I * K₁ z = 0) :
    let F : ℝ → ℂ := fun x₁ ↦
      derivX2 u (D.lowerGraph x₁) * K (D.lowerGraph x₁) *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
        derivX2 u (D.upperGraph x₁) * K (D.upperGraph x₁) *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))
    IntervalIntegrable F volume D.a₁ (ξ₁ - ε) ∧
      IntervalIntegrable F volume (ξ₁ + ε) D.b₁ ∧
      ((∫ x₁ in D.a₁..(ξ₁ - ε), F x₁) + ∫ x₁ in (ξ₁ + ε)..D.b₁, F x₁ =
        (∫ x₂ in (D.γ₁ (ξ₁ - ε))..(D.γ₂ (ξ₁ - ε)),
            Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * K ⟨ξ₁ - ε, x₂⟩) -
          ∫ x₂ in (D.γ₁ (ξ₁ + ε))..(D.γ₂ (ξ₁ + ε)),
            Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * K ⟨ξ₁ + ε, x₂⟩) := by
  intro F
  have hε_a : D.a₁ < ξ₁ - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
  have hε_b : ξ₁ + ε < D.b₁ := by linarith [hε.2.trans_le (min_le_right _ _)]
  have h_ii : ∀ a b : ℝ, D.a₁ ≤ a → b ≤ D.b₁ → a ≤ b →
      (∀ x₁ ∈ Set.Icc a b, x₁ ≠ ξ₁) → IntervalIntegrable F volume a b := by
    intro a b ha hb hab hnoξ
    have hsub : Set.Icc a b ⊆ Set.Icc D.a₁ D.b₁ := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hmap_r : ContinuousOn D.lowerGraph (Set.Icc a b) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk (D.continuous_lower.mono hsub))
    have hmap_s : ContinuousOn D.upperGraph (Set.Icc a b) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk (D.continuous_upper.mono hsub))
    have hwKr : ContinuousOn (fun x₁ ↦ derivX2 u (D.lowerGraph x₁) * K (D.lowerGraph x₁))
        (Set.Icc a b) :=
      (hu.2.2.2.1.comp hmap_r fun x₁ hx₁ ↦ D.lowerGraph_mem_region (hsub hx₁)).mul
        (hKc.comp hmap_r fun x₁ hx₁ ↦ hnoξ x₁ hx₁)
    have hwKs : ContinuousOn (fun x₁ ↦ derivX2 u (D.upperGraph x₁) * K (D.upperGraph x₁))
        (Set.Icc a b) :=
      (hu.2.2.2.1.comp hmap_s fun x₁ hx₁ ↦ D.upperGraph_mem_region (hsub hx₁)).mul
        (hKc.comp hmap_s fun x₁ hx₁ ↦ hnoξ x₁ hx₁)
    have hγ₁_ii : IntervalIntegrable (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))
        volume a b := by
      have hd : IntegrableOn (fun x₁ : ℝ ↦ ((deriv D.γ₁ x₁ : ℝ) : ℂ)) (Set.Icc a b) :=
        Complex.ofRealCLM.integrable_comp (D.integrable_deriv_lower.mono_set hsub)
      exact intervalIntegrable_const.sub
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hd).const_mul Complex.I)
    have hγ₂_ii : IntervalIntegrable (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))
        volume a b := by
      have hd : IntegrableOn (fun x₁ : ℝ ↦ ((deriv D.γ₂ x₁ : ℝ) : ℂ)) (Set.Icc a b) :=
        Complex.ofRealCLM.integrable_comp (D.integrable_deriv_upper.mono_set hsub)
      exact intervalIntegrable_const.sub
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hd).const_mul Complex.I)
    have h1 := hγ₁_ii.continuousOn_mul (by rw [Set.uIcc_of_le hab]; exact hwKr)
    have h2 := hγ₂_ii.continuousOn_mul (by rw [Set.uIcc_of_le hab]; exact hwKs)
    exact (h1.congr fun x₁ _ ↦ by ring).sub (h2.congr fun x₁ _ ↦ by ring)
  have h_iiL : IntervalIntegrable F volume D.a₁ (ξ₁ - ε) :=
    h_ii D.a₁ (ξ₁ - ε) le_rfl (by linarith [hξ₁.2, hε.1]) hε_a.le
      (fun x₁ hx₁ ↦ by linarith [hx₁.2, hε.1])
  have h_iiR : IntervalIntegrable F volume (ξ₁ + ε) D.b₁ :=
    h_ii (ξ₁ + ε) D.b₁ (by linarith [hξ₁.1, hε.1]) le_rfl hε_b.le
      (fun x₁ hx₁ ↦ by linarith [hx₁.1, hε.1])
  refine ⟨h_iiL, h_iiR, ?_⟩
  have h_left : (∫ x₁ in D.a₁..(ξ₁ - ε), F x₁) =
      ∫ x₂ in (D.γ₁ (ξ₁ - ε))..(D.γ₂ (ξ₁ - ε)),
        Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * K ⟨ξ₁ - ε, x₂⟩ := by
    have hRL := TauCeti.Green.isCompact_verticalRegion (a := D.a₁) (b := ξ₁ - ε)
      (D.continuous_lower.mono (Set.Icc_subset_Icc le_rfl (by linarith [hξ₁.2, hε.1])))
      (D.continuous_upper.mono (Set.Icc_subset_Icc le_rfl (by linarith [hξ₁.2, hε.1])))
    have hRL_sub : TauCeti.Green.verticalRegion D.a₁ (ξ₁ - ε) D.γ₁ D.γ₂ ⊆ D.region := fun z hz ↦ by
      rw [TauCeti.Green.mem_verticalRegion] at hz
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      exact ⟨⟨hz.1.1, hz.1.2.trans (by linarith [hξ₁.2, hε.1])⟩, hz.2⟩
    have hRL_noξ : TauCeti.Green.verticalRegion D.a₁ (ξ₁ - ε) D.γ₁ D.γ₂ ⊆ {z : ℂ | z.re ≠ ξ₁} :=
      fun z hz h0 ↦ by rw [TauCeti.Green.mem_verticalRegion] at hz; linarith [hz.1.2, hε.1, h0]
    have hRL_c : ContinuousOn (fun z : ℂ ↦ Complex.I * derivX2 u z * K z)
        (TauCeti.Green.verticalRegion D.a₁ (ξ₁ - ε) D.γ₁ D.γ₂) :=
      (continuousOn_const.mul (hu.2.2.2.1.mono hRL_sub)).mul (hKc.mono hRL_noξ)
    have hRL_ne : (TauCeti.Green.verticalRegion D.a₁ (ξ₁ - ε) D.γ₁ D.γ₂).Nonempty :=
      ⟨D.lowerGraph D.a₁, by
        rw [TauCeti.Green.mem_verticalRegion]
        exact ⟨Set.left_mem_Icc.mpr hε_a.le, le_rfl,
          D.lower_le_upper (Set.left_mem_Icc.mpr D.hab.le)⟩⟩
    obtain ⟨zL, _, hzL⟩ := hRL.exists_isMaxOn hRL_ne hRL_c.norm
    set ML := max ‖Complex.I * derivX2 u zL * K zL‖ 0
    have hML_bd : ∀ z ∈ TauCeti.Green.verticalRegion D.a₁ (ξ₁ - ε) D.γ₁ D.γ₂,
        ‖Complex.I * derivX2 u z * K z‖ ≤ ML :=
      fun z hz ↦ (isMaxOn_iff.mp hzL z hz).trans (le_max_left _ _)
    have hI0_tend : Tendsto (fun p : ℝ ↦
        ∫ x₂ in (D.γ₁ p)..(D.γ₂ p), Complex.I * derivX2 u ⟨p, x₂⟩ * K ⟨p, x₂⟩)
        (𝓝[Set.Ioo D.a₁ (ξ₁ - ε)] D.a₁) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun p : ℝ ↦ ML * (D.γ₂ p - D.γ₁ p)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp
        have hple := D.lower_le_upper ⟨hp.1.le, hp.2.le.trans (by linarith [hξ₁.2, hε.1])⟩
        calc ‖∫ x₂ in (D.γ₁ p)..(D.γ₂ p), Complex.I * derivX2 u ⟨p, x₂⟩ * K ⟨p, x₂⟩‖
            ≤ ML * |D.γ₂ p - D.γ₁ p| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun x₂ hx₂ ↦ by
                rw [Set.uIoc_of_le hple] at hx₂
                exact hML_bd _ (TauCeti.Green.mem_verticalRegion.mpr
                  ⟨⟨hp.1.le, hp.2.le⟩, hx₂.1.le, hx₂.2⟩)
          _ = ML * (D.γ₂ p - D.γ₁ p) := by rw [abs_of_nonneg (sub_nonneg.mpr hple)]
      · have hc2 : ContinuousWithinAt D.γ₂ (Set.Icc D.a₁ D.b₁) D.a₁ :=
          D.continuous_upper D.a₁ (Set.left_mem_Icc.mpr D.hab.le)
        have hc1 : ContinuousWithinAt D.γ₁ (Set.Icc D.a₁ D.b₁) D.a₁ :=
          D.continuous_lower D.a₁ (Set.left_mem_Icc.mpr D.hab.le)
        have hsub_nhds : Set.Ioo D.a₁ (ξ₁ - ε) ⊆ Set.Icc D.a₁ D.b₁ :=
          fun p hp ↦ ⟨hp.1.le, hp.2.le.trans (by linarith [hξ₁.2, hε.1])⟩
        have hgap := (tendsto_const_nhds (x := ML)).mul
          ((hc2.mono hsub_nhds).tendsto.sub (hc1.mono hsub_nhds).tendsto)
        simpa [D.lower_eq_upper_left] using hgap
    have h_iiL_on : IntegrableOn F (Set.uIcc D.a₁ (ξ₁ - ε)) volume := by
      rw [Set.uIcc_of_le hε_a.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hε_a.le).1 h_iiL
    have hprim := intervalIntegral.continuousOn_primitive_interval_left h_iiL_on
    have h_lhs_tend : Tendsto (fun p : ℝ ↦ ∫ x₁ in p..(ξ₁ - ε), F x₁)
        (𝓝[Set.Ioo D.a₁ (ξ₁ - ε)] D.a₁) (𝓝 (∫ x₁ in D.a₁..(ξ₁ - ε), F x₁)) := by
      have hsub_u : Set.Ioo D.a₁ (ξ₁ - ε) ⊆ Set.uIcc D.a₁ (ξ₁ - ε) := by
        rw [Set.uIcc_of_le hε_a.le]; exact Set.Ioo_subset_Icc_self
      exact ((hprim D.a₁ Set.left_mem_uIcc).mono hsub_u).tendsto
    have h_rhs_tend : Tendsto (fun p : ℝ ↦
        (∫ x₂ in (D.γ₁ (ξ₁ - ε))..(D.γ₂ (ξ₁ - ε)),
            Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * K ⟨ξ₁ - ε, x₂⟩) -
          ∫ x₂ in (D.γ₁ p)..(D.γ₂ p), Complex.I * derivX2 u ⟨p, x₂⟩ * K ⟨p, x₂⟩)
        (𝓝[Set.Ioo D.a₁ (ξ₁ - ε)] D.a₁)
        (𝓝 (∫ x₂ in (D.γ₁ (ξ₁ - ε))..(D.γ₂ (ξ₁ - ε)),
            Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * K ⟨ξ₁ - ε, x₂⟩)) := by
      simpa using tendsto_const_nhds.sub hI0_tend
    have : (𝓝[Set.Ioo D.a₁ (ξ₁ - ε)] D.a₁).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo hε_a.ne |>.symm ▸ Set.left_mem_Icc.mpr hε_a.le)
    refine tendsto_nhds_unique h_lhs_tend (h_rhs_tend.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (green_interval_eq_of_cr hu hp.2.le hp.1 (by linarith [hξ₁.2, hε.1])
      (fun x₁ hx₁ ↦ by linarith [hx₁.2, hε.1]) hKc hK₁c hdK₁ hdK₂ hcr).symm
  have h_right : (∫ x₁ in (ξ₁ + ε)..D.b₁, F x₁) =
      -(∫ x₂ in (D.γ₁ (ξ₁ + ε))..(D.γ₂ (ξ₁ + ε)),
        Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * K ⟨ξ₁ + ε, x₂⟩) := by
    have hRR := TauCeti.Green.isCompact_verticalRegion (a := ξ₁ + ε) (b := D.b₁)
      (D.continuous_lower.mono (Set.Icc_subset_Icc (by linarith [hξ₁.1, hε.1]) le_rfl))
      (D.continuous_upper.mono (Set.Icc_subset_Icc (by linarith [hξ₁.1, hε.1]) le_rfl))
    have hRR_sub : TauCeti.Green.verticalRegion (ξ₁ + ε) D.b₁ D.γ₁ D.γ₂ ⊆ D.region := fun z hz ↦ by
      rw [TauCeti.Green.mem_verticalRegion] at hz
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      exact ⟨⟨(by linarith [hξ₁.1, hε.1, hz.1.1] : D.a₁ ≤ z.re), hz.1.2⟩, hz.2⟩
    have hRR_noξ : TauCeti.Green.verticalRegion (ξ₁ + ε) D.b₁ D.γ₁ D.γ₂ ⊆ {z : ℂ | z.re ≠ ξ₁} :=
      fun z hz h0 ↦ by rw [TauCeti.Green.mem_verticalRegion] at hz; linarith [hz.1.1, hε.1, h0]
    have hRR_c : ContinuousOn (fun z : ℂ ↦ Complex.I * derivX2 u z * K z)
        (TauCeti.Green.verticalRegion (ξ₁ + ε) D.b₁ D.γ₁ D.γ₂) :=
      (continuousOn_const.mul (hu.2.2.2.1.mono hRR_sub)).mul (hKc.mono hRR_noξ)
    have hRR_ne : (TauCeti.Green.verticalRegion (ξ₁ + ε) D.b₁ D.γ₁ D.γ₂).Nonempty :=
      ⟨D.lowerGraph D.b₁, by
        rw [TauCeti.Green.mem_verticalRegion]
        exact ⟨Set.right_mem_Icc.mpr hε_b.le, le_rfl,
          D.lower_le_upper (Set.right_mem_Icc.mpr D.hab.le)⟩⟩
    obtain ⟨zR, _, hzR⟩ := hRR.exists_isMaxOn hRR_ne hRR_c.norm
    set MR := max ‖Complex.I * derivX2 u zR * K zR‖ 0
    have hMR_bd : ∀ z ∈ TauCeti.Green.verticalRegion (ξ₁ + ε) D.b₁ D.γ₁ D.γ₂,
        ‖Complex.I * derivX2 u z * K z‖ ≤ MR :=
      fun z hz ↦ (isMaxOn_iff.mp hzR z hz).trans (le_max_left _ _)
    have hI0_tend : Tendsto (fun q : ℝ ↦
        ∫ x₂ in (D.γ₁ q)..(D.γ₂ q), Complex.I * derivX2 u ⟨q, x₂⟩ * K ⟨q, x₂⟩)
        (𝓝[Set.Ioo (ξ₁ + ε) D.b₁] D.b₁) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun q : ℝ ↦ MR * (D.γ₂ q - D.γ₁ q)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q hq
        have hq_mem : q ∈ Set.Icc D.a₁ D.b₁ := ⟨by linarith [hξ₁.1, hε.1, hq.1], hq.2.le⟩
        have hqle' := D.lower_le_upper hq_mem
        calc ‖∫ x₂ in (D.γ₁ q)..(D.γ₂ q), Complex.I * derivX2 u ⟨q, x₂⟩ * K ⟨q, x₂⟩‖
            ≤ MR * |D.γ₂ q - D.γ₁ q| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun x₂ hx₂ ↦ by
                rw [Set.uIoc_of_le hqle'] at hx₂
                exact hMR_bd _ (TauCeti.Green.mem_verticalRegion.mpr
                  ⟨⟨hq.1.le, hq.2.le⟩, hx₂.1.le, hx₂.2⟩)
          _ = MR * (D.γ₂ q - D.γ₁ q) := by rw [abs_of_nonneg (sub_nonneg.mpr hqle')]
      · have hc2 : ContinuousWithinAt D.γ₂ (Set.Icc D.a₁ D.b₁) D.b₁ :=
          D.continuous_upper D.b₁ (Set.right_mem_Icc.mpr D.hab.le)
        have hc1 : ContinuousWithinAt D.γ₁ (Set.Icc D.a₁ D.b₁) D.b₁ :=
          D.continuous_lower D.b₁ (Set.right_mem_Icc.mpr D.hab.le)
        have hsub_nhds : Set.Ioo (ξ₁ + ε) D.b₁ ⊆ Set.Icc D.a₁ D.b₁ :=
          fun q hq ↦ ⟨by linarith [hξ₁.1, hε.1, hq.1], hq.2.le⟩
        have hgap := (tendsto_const_nhds (x := MR)).mul
          ((hc2.mono hsub_nhds).tendsto.sub (hc1.mono hsub_nhds).tendsto)
        simpa [D.lower_eq_upper_right] using hgap
    have h_iiR_on : IntegrableOn F (Set.uIcc (ξ₁ + ε) D.b₁) volume := by
      rw [Set.uIcc_of_le hε_b.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hε_b.le).1 h_iiR
    have hprim := intervalIntegral.continuousOn_primitive_interval h_iiR_on
    have h_lhs_tend : Tendsto (fun q : ℝ ↦ ∫ x₁ in (ξ₁ + ε)..q, F x₁)
        (𝓝[Set.Ioo (ξ₁ + ε) D.b₁] D.b₁) (𝓝 (∫ x₁ in (ξ₁ + ε)..D.b₁, F x₁)) := by
      have hsub_u : Set.Ioo (ξ₁ + ε) D.b₁ ⊆ Set.uIcc (ξ₁ + ε) D.b₁ := by
        rw [Set.uIcc_of_le hε_b.le]; exact Set.Ioo_subset_Icc_self
      exact ((hprim D.b₁ Set.right_mem_uIcc).mono hsub_u).tendsto
    have h_rhs_tend : Tendsto (fun q : ℝ ↦
        (∫ x₂ in (D.γ₁ q)..(D.γ₂ q), Complex.I * derivX2 u ⟨q, x₂⟩ * K ⟨q, x₂⟩) -
          ∫ x₂ in (D.γ₁ (ξ₁ + ε))..(D.γ₂ (ξ₁ + ε)),
            Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * K ⟨ξ₁ + ε, x₂⟩)
        (𝓝[Set.Ioo (ξ₁ + ε) D.b₁] D.b₁)
        (𝓝 (-(∫ x₂ in (D.γ₁ (ξ₁ + ε))..(D.γ₂ (ξ₁ + ε)),
            Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * K ⟨ξ₁ + ε, x₂⟩))) := by
      simpa using hI0_tend.sub tendsto_const_nhds
    have : (𝓝[Set.Ioo (ξ₁ + ε) D.b₁] D.b₁).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo hε_b.ne |>.symm ▸ Set.right_mem_Icc.mpr hε_b.le)
    refine tendsto_nhds_unique h_lhs_tend (h_rhs_tend.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (green_interval_eq_of_cr hu hq.1.le (by linarith [hξ₁.1, hε.1]) hq.2
      (fun x₁ hx₁ ↦ by linarith [hx₁.1, hε.1]) hKc hK₁c hdK₁ hdK₂ hcr).symm
  rw [h_left, h_right]
  ring

end Papers.arxiv_0807_1697

end
