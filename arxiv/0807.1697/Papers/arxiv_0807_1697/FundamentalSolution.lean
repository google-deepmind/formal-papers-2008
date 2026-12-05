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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.LineDeriv
public import TauCeti.Analysis.Distribution.TensorProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

/-!
# Fundamental Solution of the Composite-Type Operator `(1)`

Formalizes equations `(3)`–`(6)` and Theorem 1 of `arXiv:0807.1697v1` in `𝓓'(ℝ × ℝ, ℂ)`:

* The translation-invariant fundamental kernel
  `V(y₁, y₂) = (2π)⁻¹ ((1/2) log(y₁² + y₂²) - i arctan(y₂ / y₁))` (`fundamentalKernel`).
* Equation `(5)`: `∂_{e₂} V = (2π)⁻¹ (y₂ + i y₁)⁻¹` in `𝓓'(ℝ × ℝ, ℂ)`.
* Equation `(4)` (with corrected partial derivative `∂_{e₁}`):
  `(∂_{e₂} + i ∂_{e₁}) V = δ₀(y₁) ⊗ ((1/2) sign(y₂))` in `𝓓'(ℝ × ℝ, ℂ)`.
* **Theorem 1**: `(∂_{e₂}² + i ∂_{e₁} ∂_{e₂}) V = δ_{(0, 0)}` in `𝓓'(ℝ × ℝ, ℂ)`.
* Analysis of the literal `(6)` integral `∫₀^{x₂} (t - ξ₂ + i(x₁ - ξ₁))⁻¹ dt` (`literalKernel6`),
  showing it is not translation-invariant and fails `(4)` on `{x₁ ≠ ξ₁}`.

## Main declarations

* `Papers.«arxiv-0807.1697».fundamentalKernel`, `Papers.«arxiv-0807.1697».fundamentalKernelC`
* `Papers.«arxiv-0807.1697».fundamentalKernelDeriv2`,
  `Papers.«arxiv-0807.1697».fundamentalKernelDeriv2C`
* `Papers.«arxiv-0807.1697».fundamentalDist`, `Papers.«arxiv-0807.1697».signDist`
* `Papers.«arxiv-0807.1697».lineDerivOp_fundamentalDist_e2`
* `Papers.«arxiv-0807.1697».cauchyRiemann_fundamentalDist`
* `Papers.«arxiv-0807.1697».theorem_one_fundamentalSolution`
* `Papers.«arxiv-0807.1697».literalKernel6`
* `Papers.«arxiv-0807.1697».literalKernel6_not_translation_invariant`
* `Papers.«arxiv-0807.1697».literalKernel6_fails_eq4`

## Source correspondence

* `arXiv:0807.1697v1`, Fundamental solution (equations `(4)`–`(6)`, Theorem 1).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`) for equation `(4)`'s
second-term derivative typo (`∂x₂` instead of `∂x₁`) and literal `(6)`'s `∫₀^{x₂}` limit.
-/

@[expose] public section

noncomputable section

open Complex Distribution Filter LineDeriv MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions Real

namespace Papers.arxiv_0807_1697

/-! ### Translation-invariant fundamental kernel and its local integrability -/

/-- Translation-invariant fundamental kernel `V : ℝ × ℝ → ℂ` for `(1)` in `(y₁, y₂)` coordinates:
`V(y₁, y₂) = (2π)⁻¹ ((1/2) log(y₁² + y₂²) - i arctan(y₂ / y₁))`. -/
def fundamentalKernel (y : ℝ × ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ((1 / 2 : ℂ) * (Real.log (y.1 ^ 2 + y.2 ^ 2) : ℂ) -
      Complex.I * (Real.arctan (y.2 / y.1) : ℂ))

/-- Complex-coordinate form of `fundamentalKernel`. -/
def fundamentalKernelC (z : ℂ) : ℂ := fundamentalKernel (z.re, z.im)

/-- Equation `(5)` kernel `(2π)⁻¹ (y₂ + i y₁)⁻¹` away from the origin. -/
def fundamentalKernelDeriv2 (y : ℝ × ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ((y.2 : ℂ) + Complex.I * (y.1 : ℂ))⁻¹

/-- Complex-coordinate form of `fundamentalKernelDeriv2`. -/
def fundamentalKernelDeriv2C (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ((z.im : ℂ) + Complex.I * (z.re : ℂ))⁻¹

theorem fundamentalKernel_def (y : ℝ × ℝ) :
    fundamentalKernel y = (2 * Real.pi : ℂ)⁻¹ *
      ((1 / 2 : ℂ) * (Real.log (y.1 ^ 2 + y.2 ^ 2) : ℂ) -
        Complex.I * (Real.arctan (y.2 / y.1) : ℂ)) := rfl

theorem fundamentalKernelC_apply (z : ℂ) :
    fundamentalKernelC z = fundamentalKernel (z.re, z.im) := rfl

theorem fundamentalKernelDeriv2_def (y : ℝ × ℝ) :
    fundamentalKernelDeriv2 y = (2 * Real.pi : ℂ)⁻¹ * ((y.2 : ℂ) + Complex.I * (y.1 : ℂ))⁻¹ := rfl

theorem fundamentalKernelDeriv2C_apply (z : ℂ) :
    fundamentalKernelDeriv2C z = (2 * Real.pi : ℂ)⁻¹ * ((z.im : ℂ) + Complex.I * (z.re : ℂ))⁻¹ :=
  rfl

private lemma log_norm_eq_half_log_sum_sq (y : ℝ × ℝ) :
    Real.log (y.1 ^ 2 + y.2 ^ 2) = 2 * Real.log ‖(⟨y.1, y.2⟩ : ℂ)‖ := by
  have hnormSq : ‖(⟨y.1, y.2⟩ : ℂ)‖ ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [← hnormSq, Real.log_pow, Nat.cast_ofNat]

theorem locallyIntegrable_fundamentalKernel : LocallyIntegrable fundamentalKernel volume := by
  have hlogC : LocallyIntegrable (fun z : ℂ ↦ Real.log ‖z‖) volume := by
    have h := TauCeti.locallyIntegrable_planarNewtonianKernel.smul (-(2 * Real.pi))
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, TauCeti.planarNewtonianKernel_def]
    field_simp [Real.pi_ne_zero]
  have hlog : LocallyIntegrable (fun y : ℝ × ℝ ↦ Real.log (y.1 ^ 2 + y.2 ^ 2)) volume := by
    have h1 : LocallyIntegrable (fun y : ℝ × ℝ ↦ Real.log ‖(⟨y.1, y.2⟩ : ℂ)‖) volume := by
      refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
      have hK' : IsCompact (Complex.measurableEquivRealProd.symm '' K) :=
        hK.image Complex.equivRealProdCLM.symm.continuous
      have hint := hlogC.integrableOn_isCompact hK'
      have hmp := Complex.volume_preserving_equiv_real_prod.symm
      have hcomp := (hmp.integrableOn_comp_preimage
        Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hint
      have hpre : Complex.measurableEquivRealProd.symm ⁻¹'
          (Complex.measurableEquivRealProd.symm '' K) = K :=
        Complex.measurableEquivRealProd.symm.injective.preimage_image K
      rw [hpre] at hcomp
      exact hcomp
    refine (h1.smul (2 : ℝ)).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (log_norm_eq_half_log_sum_sq y).symm
  have harc : LocallyIntegrable (fun y : ℝ × ℝ ↦ Real.arctan (y.2 / y.1)) volume := by
    refine (locallyIntegrable_const (Real.pi / 2)).mono ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact (Real.continuous_arctan.measurable.comp
        (measurable_snd.div measurable_fst)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
  have hlogC' : LocallyIntegrable (fun y : ℝ × ℝ ↦ (Real.log (y.1 ^ 2 + y.2 ^ 2) : ℂ)) volume :=
    locallyIntegrable_iff.mpr fun K hK ↦
      Complex.ofRealCLM.integrable_comp (hlog.integrableOn_isCompact hK)
  have harcC' : LocallyIntegrable (fun y : ℝ × ℝ ↦ (Real.arctan (y.2 / y.1) : ℂ)) volume :=
    locallyIntegrable_iff.mpr fun K hK ↦
      Complex.ofRealCLM.integrable_comp (harc.integrableOn_isCompact hK)
  have hcomb : LocallyIntegrable (fun y : ℝ × ℝ ↦
      ((2 * Real.pi : ℂ)⁻¹ * (1 / 2 : ℂ)) * (Real.log (y.1 ^ 2 + y.2 ^ 2) : ℂ) -
        ((2 * Real.pi : ℂ)⁻¹ * Complex.I) * (Real.arctan (y.2 / y.1) : ℂ)) volume :=
    locallyIntegrable_iff.mpr fun K hK ↦
      ((hlogC'.integrableOn_isCompact hK).const_mul _).sub
        ((harcC'.integrableOn_isCompact hK).const_mul _)
  refine hcomb.congr (Eventually.of_forall fun y ↦ ?_)
  rw [fundamentalKernel_def]
  ring

theorem locallyIntegrable_fundamentalKernelDeriv2 :
    LocallyIntegrable fundamentalKernelDeriv2 volume := by
  have hnorm : ∀ y : ℝ × ℝ, ‖fundamentalKernelDeriv2 y‖ =
      ‖fderiv ℝ TauCeti.planarNewtonianKernel ⟨y.1, y.2⟩‖ := fun y ↦ by
    rw [fundamentalKernelDeriv2_def, norm_mul, norm_inv, norm_inv, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      TauCeti.norm_fderiv_planarNewtonianKernel, Complex.norm_def, Complex.norm_def]
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    ring_nf
  have hfd : LocallyIntegrable (fun y : ℝ × ℝ ↦
      fderiv ℝ TauCeti.planarNewtonianKernel ⟨y.1, y.2⟩) volume := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    have hK' : IsCompact (Complex.measurableEquivRealProd.symm '' K) :=
      hK.image Complex.equivRealProdCLM.symm.continuous
    have hint := TauCeti.locallyIntegrable_fderiv_planarNewtonianKernel.integrableOn_isCompact hK'
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have hcomp := (hmp.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hint
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹'
        (Complex.measurableEquivRealProd.symm '' K) = K :=
      Complex.measurableEquivRealProd.symm.injective.preimage_image K
    rw [hpre] at hcomp
    exact hcomp
  have hfd_norm : LocallyIntegrable (fun y : ℝ × ℝ ↦
      ‖fderiv ℝ TauCeti.planarNewtonianKernel ⟨y.1, y.2⟩‖) volume :=
    locallyIntegrable_iff.mpr fun K hK ↦ (hfd.integrableOn_isCompact hK).norm
  refine (hfd_norm.congr (Eventually.of_forall fun y ↦ (hnorm y).symm)).mono ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by
      change Measurable (fun y : ℝ × ℝ ↦
        (2 * Real.pi : ℂ)⁻¹ * ((y.2 : ℂ) + Complex.I * (y.1 : ℂ))⁻¹)
      fun_prop))
  · exact Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]

/-! ### Classical derivatives of `fundamentalKernel` away from `y₁ = 0` -/

private lemma inv_y2_add_I_y1 (y₁ y₂ : ℝ) (hy₁ : y₁ ≠ 0) :
    ((y₂ : ℂ) + Complex.I * (y₁ : ℂ))⁻¹ =
      ((y₂ : ℂ) - Complex.I * (y₁ : ℂ)) / ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2) := by
  have hpos : (y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2 ≠ 0 := by
    have h : 0 < y₁ ^ 2 + y₂ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hy₁) (sq_nonneg y₂)
    exact_mod_cast h.ne'
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_div_assoc', div_eq_one_iff_eq hpos]
  linear_combination -(y₁ : ℂ) ^ 2 * Complex.I_sq

private lemma hasDerivAt_fundamentalKernel_snd {y₁ y₂ : ℝ} (hy₁ : y₁ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ fundamentalKernel (y₁, t)) (fundamentalKernelDeriv2 (y₁, y₂)) y₂ := by
  have hpos : 0 < y₁ ^ 2 + y₂ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hy₁) (sq_nonneg y₂)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (y₁ ^ 2 + t ^ 2))
      (2 * y₂ / (y₁ ^ 2 + y₂ ^ 2)) y₂ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ y₁ ^ 2 + t ^ 2) (2 * y₂) y₂ := by
      refine (((hasDerivAt_pow 2 y₂).const_add (y₁ ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by ring)).congr_deriv (by ring)
    exact (h1.log hpos.ne').congr_deriv (by ring)
  have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / y₁))
      (y₁ / (y₁ ^ 2 + y₂ ^ 2)) y₂ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / y₁) y₁⁻¹ y₂ := by
      simpa [one_div] using (hasDerivAt_id y₂).div_const y₁
    refine (h1.arctan).congr_deriv ?_
    field_simp [hy₁]
  have hC : HasDerivAt (fun t : ℝ ↦ fundamentalKernel (y₁, t))
      ((2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * ((2 * y₂ / (y₁ ^ 2 + y₂ ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y₁ / (y₁ ^ 2 + y₂ ^ 2) : ℝ) : ℂ))) y₂ := by
    simp only [fundamentalKernel_def]
    exact (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y₂ hlog).const_mul (1 / 2 : ℂ)).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y₂ harc).const_mul Complex.I)).const_mul _
  refine hC.congr_deriv ?_
  rw [fundamentalKernelDeriv2_def, inv_y2_add_I_y1 y₁ y₂ hy₁]
  push_cast
  ring

private lemma hasDerivAt_fundamentalKernel_fst {y₁ y₂ : ℝ} (hy₁ : y₁ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ fundamentalKernel (s, y₂))
      (Complex.I * fundamentalKernelDeriv2 (y₁, y₂)) y₁ := by
  have hpos : 0 < y₁ ^ 2 + y₂ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hy₁) (sq_nonneg y₂)
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s ^ 2 + y₂ ^ 2))
      (2 * y₁ / (y₁ ^ 2 + y₂ ^ 2)) y₁ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y₂ ^ 2) (2 * y₁) y₁ := by
      refine (((hasDerivAt_pow 2 y₁).add_const (y₂ ^ 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by ring)
    exact (h1.log hpos.ne').congr_deriv (by ring)
  have harc : HasDerivAt (fun s : ℝ ↦ Real.arctan (y₂ / s))
      (-y₂ / (y₁ ^ 2 + y₂ ^ 2)) y₁ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ y₂ / s) (-y₂ / y₁ ^ 2) y₁ := by
      refine ((hasDerivAt_inv hy₁).const_mul y₂).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp [div_eq_mul_inv]) |>.congr_deriv ?_
      ring
    refine (h1.arctan).congr_deriv ?_
    field_simp [hy₁]
  have hC : HasDerivAt (fun s : ℝ ↦ fundamentalKernel (s, y₂))
      ((2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * ((2 * y₁ / (y₁ ^ 2 + y₂ ^ 2) : ℝ) : ℂ) -
          Complex.I * ((-y₂ / (y₁ ^ 2 + y₂ ^ 2) : ℝ) : ℂ))) y₁ := by
    simp only [fundamentalKernel_def]
    exact (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y₁ hlog).const_mul (1 / 2 : ℂ)).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y₁ harc).const_mul Complex.I)).const_mul _
  refine hC.congr_deriv ?_
  rw [fundamentalKernelDeriv2_def, inv_y2_add_I_y1 y₁ y₂ hy₁]
  push_cast
  calc (2 * (Real.pi : ℂ))⁻¹ *
        ((1 / 2 : ℂ) * (2 * (y₁ : ℂ) / ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2)) -
          Complex.I * (-(y₂ : ℂ) / ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2)))
      = (2 * (Real.pi : ℂ))⁻¹ * (((y₁ : ℂ) + Complex.I * (y₂ : ℂ)) /
          ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2)) := by ring
    _ = (2 * (Real.pi : ℂ))⁻¹ * ((Complex.I * ((y₂ : ℂ) - Complex.I * (y₁ : ℂ))) /
          ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2)) := by
        have h1 : (y₁ : ℂ) + Complex.I * (y₂ : ℂ) =
            Complex.I * ((y₂ : ℂ) - Complex.I * (y₁ : ℂ)) := by
          linear_combination (y₁ : ℂ) * Complex.I_sq
        rw [h1]
    _ = Complex.I * ((2 * (Real.pi : ℂ))⁻¹ * (((y₂ : ℂ) - Complex.I * (y₁ : ℂ)) /
          ((y₁ : ℂ) ^ 2 + (y₂ : ℂ) ^ 2))) := by ring

private lemma tendsto_fundamentalKernel_right {y₂ : ℝ} (hy₂ : y₂ ≠ 0) :
    Tendsto (fun ε : ℝ ↦ fundamentalKernel (ε, y₂)) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * (Real.log (y₂ ^ 2) : ℂ) -
          Complex.I * ((Real.sign y₂ * (Real.pi / 2) : ℝ) : ℂ)))) := by
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log (ε ^ 2 + y₂ ^ 2)) (𝓝[>] 0)
      (𝓝 (Real.log (y₂ ^ 2))) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.log (ε ^ 2 + y₂ ^ 2)) :=
      ((continuous_pow 2).add continuous_const).log fun x ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_iff.mpr hy₂)).ne'
    simpa only [zero_pow two_ne_zero, zero_add] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have harc : Tendsto (fun ε : ℝ ↦ Real.arctan (y₂ / ε)) (𝓝[>] 0)
      (𝓝 (Real.sign y₂ * (Real.pi / 2))) := by
    rcases lt_or_gt_of_ne hy₂ with hneg | hpos
    · rw [Real.sign_of_neg hneg, neg_one_mul]
      refine (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp ?_
      have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      exact (Tendsto.const_mul_atTop_of_neg hneg hinv).congr fun ε ↦ (div_eq_mul_inv y₂ ε).symm
    · rw [Real.sign_of_pos hpos, one_mul]
      refine (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp ?_
      have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      exact (hinv.const_mul_atTop hpos).congr fun ε ↦ (div_eq_mul_inv y₂ ε).symm
  simp only [fundamentalKernel_def]
  exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog).const_mul (1 / 2 : ℂ)).sub
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp harc).const_mul Complex.I)).const_mul _

private lemma tendsto_fundamentalKernel_left {y₂ : ℝ} (hy₂ : y₂ ≠ 0) :
    Tendsto (fun ε : ℝ ↦ fundamentalKernel (-ε, y₂)) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * (Real.log (y₂ ^ 2) : ℂ) +
          Complex.I * ((Real.sign y₂ * (Real.pi / 2) : ℝ) : ℂ)))) := by
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log ((-ε) ^ 2 + y₂ ^ 2)) (𝓝[>] 0)
      (𝓝 (Real.log (y₂ ^ 2))) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.log ((-ε) ^ 2 + y₂ ^ 2)) :=
      ((continuous_neg.pow 2).add continuous_const).log fun x ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg (-x)) (sq_pos_iff.mpr hy₂)).ne'
    simpa only [neg_zero, zero_pow two_ne_zero, zero_add] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have harc : Tendsto (fun ε : ℝ ↦ Real.arctan (y₂ / (-ε))) (𝓝[>] 0)
      (𝓝 (-(Real.sign y₂ * (Real.pi / 2)))) := by
    rcases lt_or_gt_of_ne hy₂ with hneg | hpos
    · rw [Real.sign_of_neg hneg, neg_one_mul, neg_neg]
      have h1 : Tendsto (fun ε : ℝ ↦ y₂ / (-ε)) (𝓝[>] 0) atTop := by
        have := tendsto_inv_nhdsGT_zero.const_mul_atTop (neg_pos.mpr hneg)
        exact this.congr fun ε ↦ by ring
      exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h1
    · rw [Real.sign_of_pos hpos, one_mul]
      have h1 : Tendsto (fun ε : ℝ ↦ y₂ / (-ε)) (𝓝[>] 0) atBot := by
        have := Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hpos) tendsto_inv_nhdsGT_zero
        exact this.congr fun ε ↦ by ring
      exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp h1
  simp only [fundamentalKernel_def]
  have heq := (((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog).const_mul
      (1 / 2 : ℂ)).sub
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp harc).const_mul Complex.I)).const_mul
    (2 * Real.pi : ℂ)⁻¹
  simp only [Function.comp_def, Complex.ofReal_neg, mul_neg, sub_neg_eq_add] at heq ⊢
  exact heq

/-! ### Distributional identities `(4)`, `(5)`, and Theorem 1 -/

/-- The fundamental distribution `T_V ∈ 𝓓'(ℝ × ℝ, ℂ)` induced by `fundamentalKernel`. -/
def fundamentalDist : 𝓓'((⊤ : Opens (ℝ × ℝ)), ℂ) :=
  Distribution.ofFun ⊤ fundamentalKernel volume ⊤

/-- The symmetric Heaviside distribution `e(y₂) = (1/2) sign(y₂)` in `𝓓'(ℝ, ℂ)`. -/
def signDist : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  (1 / 2 : ℂ) • Distribution.ofFun ⊤ (fun t : ℝ ↦ (Real.sign t : ℂ)) volume ⊤

private lemma locallyIntegrable_sign_ofReal :
    LocallyIntegrable (fun t : ℝ ↦ (Real.sign t : ℂ)) volume := by
  refine (locallyIntegrable_const (1 : ℝ)).mono ?_ ?_
  · have hmeas : Measurable (fun t : ℝ ↦ Real.sign t) := by
      have h : (fun t : ℝ ↦ Real.sign t) =
          fun t : ℝ ↦ if t < 0 then (-1 : ℝ) else if 0 < t then 1 else 0 := by
        ext t; rfl
      rw [h]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_const measurable_const)
    exact (Complex.continuous_ofReal.measurable.comp hmeas).aestronglyMeasurable
  · exact Eventually.of_forall fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one]
      rcases Real.sign_apply_eq t with h | h | h <;> simp [h]

private lemma lineDerivOp_signDist :
    ∂_{(1 : ℝ)} signDist = Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (0 : ℝ)) := by
  ext φ
  rw [lineDerivOp_apply_apply, signDist, map_neg, smul_apply,
    ofFun_apply (locallyIntegrable_sign_ofReal.locallyIntegrableOn _), mapCLM_apply, delta_apply,
    Complex.ofRealCLM_apply]
  obtain ⟨R, hRpos, hR⟩ := φ.hasCompactSupport.exists_pos_le_norm
  have hsupp : ∀ t : ℝ, R ≤ |t| → φ t = 0 := fun t ht ↦ hR t (by simpa [Real.norm_eq_abs] using ht)
  have hderiv_supp : ∀ t : ℝ, R + 1 ≤ |t| → ∂_{(1 : ℝ)} φ t = 0 := fun t ht ↦ by
    have hnb : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds
        (by linarith : R < |t|)] with s hs
      exact hsupp s hs.le
    rw [TestFunction.lineDerivOp_one_apply_eq_deriv, hnb.deriv_eq]
    simp
  have hint_pos : ∫ t in (0 : ℝ)..(R + 1), (∂_{(1 : ℝ)} φ t : ℂ) = -(φ 0 : ℂ) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (R + 1),
        HasDerivAt (fun s : ℝ ↦ (φ s : ℂ)) (∂_{(1 : ℝ)} φ t : ℂ) t := fun t _ ↦ by
      rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (φ.contDiff.differentiable (by simp) t).hasDerivAt
    have hii : IntervalIntegrable (fun t : ℝ ↦ (∂_{(1 : ℝ)} φ t : ℂ)) volume 0 (R + 1) :=
      (Complex.continuous_ofReal.comp (∂_{(1 : ℝ)} φ).continuous).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii,
      hsupp (R + 1) (by rw [abs_of_pos (by linarith)]; linarith)]
    simp
  have hint_neg : ∫ t in (-(R + 1))..(0 : ℝ), (∂_{(1 : ℝ)} φ t : ℂ) = (φ 0 : ℂ) := by
    have hd : ∀ t ∈ Set.uIcc (-(R + 1)) (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ (φ s : ℂ)) (∂_{(1 : ℝ)} φ t : ℂ) t := fun t _ ↦ by
      rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (φ.contDiff.differentiable (by simp) t).hasDerivAt
    have hii : IntervalIntegrable (fun t : ℝ ↦ (∂_{(1 : ℝ)} φ t : ℂ)) volume (-(R + 1)) 0 :=
      (Complex.continuous_ofReal.comp (∂_{(1 : ℝ)} φ).continuous).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii,
      hsupp (-(R + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)]
    simp
  have hint_all : Integrable (fun t : ℝ ↦ (∂_{(1 : ℝ)} φ t : ℝ) • (Real.sign t : ℂ)) volume :=
    locallyIntegrable_sign_ofReal.integrable_smul_left_of_hasCompactSupport
      (∂_{(1 : ℝ)} φ).continuous (∂_{(1 : ℝ)} φ).hasCompactSupport
  have hint_split : (∫ t : ℝ, (∂_{(1 : ℝ)} φ t : ℝ) • (Real.sign t : ℂ)) =
      (∫ t in (-(R + 1))..(0 : ℝ), (∂_{(1 : ℝ)} φ t : ℝ) • (Real.sign t : ℂ)) +
        ∫ t in (0 : ℝ)..(R + 1), (∂_{(1 : ℝ)} φ t : ℝ) • (Real.sign t : ℂ) := by
    have hIoc : (∫ t : ℝ, (∂_{(1 : ℝ)} φ t : ℝ) • (Real.sign t : ℂ)) =
        ∫ t in Set.Ioc (-(R + 1)) (R + 1), (∂_{(1 : ℝ)} φ t : ℝ) • (Real.sign t : ℂ) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      have hge : R + 1 ≤ |t| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h.le
      simp [hderiv_supp t hge]
    rw [hIoc, ← intervalIntegral.integral_of_le (by linarith : -(R + 1) ≤ R + 1)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      hint_all.intervalIntegrable hint_all.intervalIntegrable).symm
  have hleft : (∫ t in (-(R + 1))..(0 : ℝ), (∂_{(1 : ℝ)} φ t : ℝ) • (Real.sign t : ℂ)) =
      -(∫ t in (-(R + 1))..(0 : ℝ), (∂_{(1 : ℝ)} φ t : ℂ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht0 htmem
    rw [Set.uIoc_of_le (by linarith)] at htmem
    have hlt : t < 0 := lt_of_le_of_ne htmem.2 ht0
    simp [Real.sign_of_neg hlt, Complex.real_smul]
  have hright : (∫ t in (0 : ℝ)..(R + 1), (∂_{(1 : ℝ)} φ t : ℝ) • (Real.sign t : ℂ)) =
      ∫ t in (0 : ℝ)..(R + 1), (∂_{(1 : ℝ)} φ t : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t htmem
    rw [Set.uIoc_of_le (by linarith)] at htmem
    simp [Real.sign_of_pos htmem.1, Complex.real_smul]
  rw [hint_split, hleft, hright, hint_neg, hint_pos]
  simp only [smul_eq_mul]
  ring

/-- **Equation `(5)`**: `∂_{e₂} V = (2π)⁻¹ (y₂ + i y₁)⁻¹` in `𝓓'(ℝ × ℝ, ℂ)`. -/
theorem lineDerivOp_fundamentalDist_e2 :
    ∂_{((0, 1) : ℝ × ℝ)} fundamentalDist =
      Distribution.ofFun ⊤ fundamentalKernelDeriv2 volume ⊤ := by
  ext φ
  rw [lineDerivOp_apply_apply, fundamentalDist,
    ofFun_apply (locallyIntegrable_fundamentalKernel.locallyIntegrableOn _),
    ofFun_apply (locallyIntegrable_fundamentalKernelDeriv2.locallyIntegrableOn _)]
  obtain ⟨R, hRpos, hR⟩ := φ.hasCompactSupport.exists_pos_le_norm
  have hsupp : ∀ y : ℝ × ℝ, R ≤ ‖y‖ → φ y = 0 := fun y hy ↦ hR y (by simpa using hy)
  have hsupp_d : ∀ y : ℝ × ℝ, R + 1 ≤ ‖y‖ → ∂_{((0, 1) : ℝ × ℝ)} φ y = 0 := fun y hy ↦ by
    have hnb : (φ : ℝ × ℝ → ℝ) =ᶠ[𝓝 y] 0 := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds
        (by linarith : R < ‖y‖)] with p hp
      exact hsupp p hp.le
    rw [TestFunction.lineDerivOp_apply_eq_fderiv, hnb.fderiv_eq]
    simp
  have hint1 : Integrable (fun y : ℝ × ℝ ↦ ∂_{((0, 1) : ℝ × ℝ)} φ y • fundamentalKernel y) volume :=
    locallyIntegrable_fundamentalKernel.integrable_smul_left_of_hasCompactSupport
      (∂_{((0, 1) : ℝ × ℝ)} φ).continuous (∂_{((0, 1) : ℝ × ℝ)} φ).hasCompactSupport
  have hint2 : Integrable (fun y : ℝ × ℝ ↦ φ y • fundamentalKernelDeriv2 y) volume :=
    locallyIntegrable_fundamentalKernelDeriv2.integrable_smul_left_of_hasCompactSupport
      φ.continuous φ.hasCompactSupport
  simp only [FunLike.coe_neg, Pi.neg_apply, neg_smul, integral_neg]
  rw [Measure.volume_eq_prod] at hint1 hint2 ⊢
  rw [integral_prod _ hint1, integral_prod _ hint2, ← integral_neg]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ y₁ : ℝ ∂volume, y₁ ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with y₁ hy₁
  have hsupp_row : ∀ y₂ : ℝ, R + 1 ≤ |y₂| →
      φ (y₁, y₂) = 0 ∧ ∂_{((0, 1) : ℝ × ℝ)} φ (y₁, y₂) = 0 := fun y₂ hy₂ ↦ by
    have hnorm : R + 1 ≤ ‖(y₁, y₂)‖ :=
      hy₂.trans (by simp [Real.norm_eq_abs])
    exact ⟨hsupp (y₁, y₂) (by linarith), hsupp_d (y₁, y₂) hnorm⟩
  have hleft_row : -(∫ y₂ : ℝ, ∂_{((0, 1) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) =
      -(∫ y₂ in (-(R + 1))..(R + 1),
        ∂_{((0, 1) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) := by
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y₂ hy₂ ↦ ?_).symm
    have hge : R + 1 ≤ |y₂| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy₂
      rcases hy₂ with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h.le
    simp [(hsupp_row y₂ hge).2]
  have hright_row : (∫ y₂ : ℝ, φ (y₁, y₂) • fundamentalKernelDeriv2 (y₁, y₂)) =
      ∫ y₂ in (-(R + 1))..(R + 1), φ (y₁, y₂) • fundamentalKernelDeriv2 (y₁, y₂) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y₂ hy₂ ↦ ?_).symm
    have hge : R + 1 ≤ |y₂| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy₂
      rcases hy₂ with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h.le
    simp [(hsupp_row y₂ hge).1]
  rw [hleft_row, hright_row]
  have hprod_deriv : ∀ y₂ ∈ Set.uIcc (-(R + 1)) (R + 1),
      HasDerivAt (fun t : ℝ ↦ (φ (y₁, t) : ℂ) * fundamentalKernel (y₁, t))
        ((∂_{((0, 1) : ℝ × ℝ)} φ (y₁, y₂) : ℂ) * fundamentalKernel (y₁, y₂) +
          (φ (y₁, y₂) : ℂ) * fundamentalKernelDeriv2 (y₁, y₂)) y₂ := fun y₂ _ ↦ by
    have hφ : HasDerivAt (fun t : ℝ ↦ (φ (y₁, t) : ℂ))
        (∂_{((0, 1) : ℝ × ℝ)} φ (y₁, y₂) : ℂ) y₂ := by
      rw [TestFunction.lineDerivOp_apply_eq_fderiv]
      have hfd := (φ.contDiff.differentiable (by simp) (y₁, y₂)).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ (y₁, t)) (0, (1 : ℝ)) y₂ :=
        (hasDerivAt_const y₂ y₁).prodMk (hasDerivAt_id y₂)
      exact (Complex.ofRealCLM.hasFDerivAt.comp (y₁, y₂) hfd).comp_hasDerivAt y₂ hline
    exact hφ.mul (hasDerivAt_fundamentalKernel_snd hy₁)
  have hc1 : Continuous (fun t : ℝ ↦
      (∂_{((0, 1) : ℝ × ℝ)} φ (y₁, t) : ℂ) * fundamentalKernel (y₁, t)) :=
    (Complex.continuous_ofReal.comp ((∂_{((0, 1) : ℝ × ℝ)} φ).continuous.comp
      (continuous_const.prodMk continuous_id))).mul
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_fundamentalKernel_snd hy₁).continuousAt)
  have hc2 : Continuous (fun t : ℝ ↦
      (φ (y₁, t) : ℂ) * fundamentalKernelDeriv2 (y₁, t)) := by
    refine (Complex.continuous_ofReal.comp
      (φ.continuous.comp (continuous_const.prodMk continuous_id))).mul ?_
    simp only [fundamentalKernelDeriv2]
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t ht ↦ ?_)
    have him := congrArg Complex.im ht
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add] at him
    exact hy₁ him
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
    ((hc1.add hc2).continuousOn.intervalIntegrable)
  have hbd_r : φ (y₁, R + 1) = 0 := (hsupp_row (R + 1) (by rw [abs_of_pos (by linarith)])).1
  have hbd_l : φ (y₁, -(R + 1)) = 0 :=
    (hsupp_row (-(R + 1)) (by rw [abs_neg, abs_of_pos (by linarith)])).1
  rw [hbd_r, hbd_l, Complex.ofReal_zero, zero_mul, zero_mul, sub_self] at hftc
  rw [intervalIntegral.integral_add hc1.continuousOn.intervalIntegrable
    hc2.continuousOn.intervalIntegrable] at hftc
  have hneg : ∫ t in (-(R + 1))..(R + 1),
      (∂_{((0, 1) : ℝ × ℝ)} φ (y₁, t) : ℂ) * fundamentalKernel (y₁, t) =
      -(∫ t in (-(R + 1))..(R + 1), (φ (y₁, t) : ℂ) * fundamentalKernelDeriv2 (y₁, t)) :=
    eq_neg_of_add_eq_zero_left hftc
  simpa only [Complex.real_smul, neg_neg] using congrArg Neg.neg hneg

private lemma lineDerivOp_fundamentalDist_e1_apply (φ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)) :
    (∂_{((1, 0) : ℝ × ℝ)} fundamentalDist) φ =
      (∫ y : ℝ × ℝ, φ y • (Complex.I * fundamentalKernelDeriv2 y)) -
        (Complex.I / 2 : ℂ) * ∫ y₂ : ℝ, (φ (0, y₂) : ℂ) * (Real.sign y₂ : ℂ) := by
  rw [lineDerivOp_apply_apply, fundamentalDist,
    ofFun_apply (locallyIntegrable_fundamentalKernel.locallyIntegrableOn _)]
  obtain ⟨R, hRpos, hR⟩ := φ.hasCompactSupport.exists_pos_le_norm
  have hsupp : ∀ y : ℝ × ℝ, R ≤ ‖y‖ → φ y = 0 := fun y hy ↦ hR y (by simpa using hy)
  have hsupp_d : ∀ y : ℝ × ℝ, R + 1 ≤ ‖y‖ → ∂_{((1, 0) : ℝ × ℝ)} φ y = 0 := fun y hy ↦ by
    have hnb : (φ : ℝ × ℝ → ℝ) =ᶠ[𝓝 y] 0 := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds
        (by linarith : R < ‖y‖)] with p hp
      exact hsupp p hp.le
    rw [TestFunction.lineDerivOp_apply_eq_fderiv, hnb.fderiv_eq]
    simp
  have hint1 : Integrable (fun y : ℝ × ℝ ↦ ∂_{((1, 0) : ℝ × ℝ)} φ y • fundamentalKernel y) volume :=
    locallyIntegrable_fundamentalKernel.integrable_smul_left_of_hasCompactSupport
      (∂_{((1, 0) : ℝ × ℝ)} φ).continuous (∂_{((1, 0) : ℝ × ℝ)} φ).hasCompactSupport
  have hint2 : Integrable (fun y : ℝ × ℝ ↦ φ y • (Complex.I * fundamentalKernelDeriv2 y)) volume :=
    (locallyIntegrable_fundamentalKernelDeriv2.smul
      Complex.I).integrable_smul_left_of_hasCompactSupport
      φ.continuous φ.hasCompactSupport
  have hint_slice : Integrable (fun y₂ : ℝ ↦ (φ (0, y₂) : ℂ) * (Real.sign y₂ : ℂ)) volume := by
    have hφ0 : Continuous (fun y₂ : ℝ ↦ φ (0, y₂)) :=
      φ.continuous.comp (continuous_const.prodMk continuous_id)
    have hcs0 : HasCompactSupport (fun y₂ : ℝ ↦ φ (0, y₂)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(R + 1)) (b := R + 1)) ?_
      intro y₂ hy₂
      by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hge : R + 1 ≤ |y₂| := by
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h.le
      have hnorm : R ≤ ‖((0 : ℝ), y₂)‖ :=
        (by linarith : R ≤ R + 1).trans (hge.trans (by simp [Real.norm_eq_abs]))
      exact hy₂ (hsupp ((0 : ℝ), y₂) hnorm)
    simpa [Complex.real_smul] using
      locallyIntegrable_sign_ofReal.integrable_smul_left_of_hasCompactSupport hφ0 hcs0
  simp only [FunLike.coe_neg, Pi.neg_apply, neg_smul, integral_neg]
  rw [Measure.volume_eq_prod] at hint1 hint2 ⊢
  rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2,
    ← integral_const_mul, ← integral_sub hint2.integral_prod_right (hint_slice.const_mul _),
    ← integral_neg]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ y₂ : ℝ ∂volume, y₂ ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne] with y₂ hy₂
  have hsupp_col : ∀ y₁ : ℝ, R + 1 ≤ |y₁| →
      φ (y₁, y₂) = 0 ∧ ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) = 0 := fun y₁ hy₁ ↦ by
    have hnorm : R + 1 ≤ ‖(y₁, y₂)‖ :=
      hy₁.trans (by simp [Real.norm_eq_abs])
    exact ⟨hsupp (y₁, y₂) (by linarith), hsupp_d (y₁, y₂) hnorm⟩
  -- Bound on `‖V(y₁, y₂)‖` and `‖K₂(y₁, y₂)‖` for `y₁ ∈ [-(R+1), R+1]` when `y₂ ≠ 0`.
  have hV_bd : ∃ MV ≥ (0 : ℝ), ∀ y₁ ∈ Set.Icc (-(R + 1)) (R + 1),
      ‖fundamentalKernel (y₁, y₂)‖ ≤ MV := by
    have hlog_c : Continuous (fun y₁ : ℝ ↦ Real.log (y₁ ^ 2 + y₂ ^ 2)) :=
      ((continuous_pow 2).add continuous_const).log fun y₁ ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg y₁) (sq_pos_iff.mpr hy₂)).ne'
    obtain ⟨ML, hML⟩ := isCompact_Icc.bddAbove_image hlog_c.abs.continuousOn
    refine ⟨(2 * Real.pi)⁻¹ * ((1 / 2) * max ML 0 + Real.pi / 2), by positivity, fun y₁ hy₁ ↦ ?_⟩
    rw [fundamentalKernel_def, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖(1 / 2 : ℂ) * (Real.log (y₁ ^ 2 + y₂ ^ 2) : ℂ) -
          Complex.I * (Real.arctan (y₂ / y₁) : ℂ)‖
        ≤ ‖(1 / 2 : ℂ) * (Real.log (y₁ ^ 2 + y₂ ^ 2) : ℂ)‖ +
            ‖Complex.I * (Real.arctan (y₂ / y₁) : ℂ)‖ := norm_sub_le _ _
      _ ≤ (1 / 2) * max ML 0 + Real.pi / 2 := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          gcongr
          · exact (hML ⟨y₁, hy₁, rfl⟩).trans (le_max_left _ _)
          · exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le
  obtain ⟨MV, hMV, hMV_bd⟩ := hV_bd
  obtain ⟨MD, hMD⟩ := isCompact_Icc.bddAbove_image
    ((∂_{((1, 0) : ℝ × ℝ)} φ).continuous.comp
      (continuous_id.prodMk (continuous_const (y := y₂)))).norm.continuousOn
  have hD_bd : ∀ y₁ ∈ Set.Icc (-(R + 1)) (R + 1), |∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂)| ≤ max MD 0 :=
    fun y₁ hy₁ ↦ by
      have h : ‖∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂)‖ ≤ max MD 0 :=
        (hMD ⟨y₁, hy₁, rfl⟩).trans (le_max_left MD 0)
      simpa only [Real.norm_eq_abs] using h
  have hV_int : IntervalIntegrable
      (fun y₁ : ℝ ↦ ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂))
      volume (-(R + 1)) (R + 1) := by
    have hm : AEStronglyMeasurable
        (fun y₁ : ℝ ↦ ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂))
        (volume.restrict (Set.uIoc (-(R + 1)) (R + 1))) := by
      have hmeas1 : Measurable (fun y₁ : ℝ ↦ ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂)) :=
        ((∂_{((1, 0) : ℝ × ℝ)} φ).continuous.comp
          (continuous_id.prodMk continuous_const)).measurable
      have hmeas2 : Measurable (fun y₁ : ℝ ↦ fundamentalKernel (y₁, y₂)) := by
        unfold fundamentalKernel
        fun_prop
      exact (hmeas1.smul hmeas2).aestronglyMeasurable
    refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := max MD 0 * MV)) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y₁ hy₁
    rw [Set.uIoc_of_le (by linarith)] at hy₁
    have hy₁' : y₁ ∈ Set.Icc (-(R + 1)) (R + 1) := ⟨hy₁.1.le, hy₁.2⟩
    rw [norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) hMV)]
    exact mul_le_mul (hD_bd y₁ hy₁') (hMV_bd y₁ hy₁') (norm_nonneg _) (le_max_right _ _)
  have hK_cont : Continuous (fun y₁ : ℝ ↦
      (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) := by
    refine (Complex.continuous_ofReal.comp
      (φ.continuous.comp (continuous_id.prodMk continuous_const))).mul ?_
    refine continuous_const.mul
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y₁ ht ↦ ?_))
    have hre := congrArg Complex.re ht
    dsimp only at hre
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re] at hre
    simp only [Complex.ofReal_re] at hre
    exact hy₂ (by linarith)
  have hK_int : IntervalIntegrable
      (fun y₁ : ℝ ↦ (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂)))
      volume (-(R + 1)) (R + 1) := hK_cont.continuousOn.intervalIntegrable
  -- For `ε ∈ (0, R + 1)`, apply FTC on `[-(R+1), -ε]` and `[ε, R+1]`.
  have hftc_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (R + 1),
      -(∫ y₁ in (-(R + 1))..(R + 1),
          ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) =
        (∫ y₁ in (-(R + 1))..(R + 1),
          (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) -
          (∫ y₁ in (-ε)..ε, ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) -
          (∫ y₁ in (-ε)..ε, (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) +
          ((φ (ε, y₂) : ℂ) * fundamentalKernel (ε, y₂) -
            (φ (-ε, y₂) : ℂ) * fundamentalKernel (-ε, y₂)) := by
    intro ε hε
    have hsplit1 : (∫ y₁ in (-(R + 1))..(R + 1),
          ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) =
        (∫ y₁ in (-(R + 1))..(-ε), ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) +
        (∫ y₁ in (-ε)..ε, ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) +
        (∫ y₁ in ε..(R + 1), ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) := by
      have hi_a : IntervalIntegrable
          (fun y₁ : ℝ ↦ ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂))
          volume (-(R + 1)) (-ε) :=
        hV_int.mono_set (by
          rw [Set.uIcc_of_le (by linarith [hε.2]), Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc le_rfl (by linarith [hε.1, hε.2]))
      have hi_b : IntervalIntegrable
          (fun y₁ : ℝ ↦ ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂))
          volume (-ε) ε :=
        hV_int.mono_set (by
          rw [Set.uIcc_of_le (by linarith [hε.1]), Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc (by linarith [hε.2]) (by linarith [hε.2]))
      have hi_c : IntervalIntegrable
          (fun y₁ : ℝ ↦ ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂))
          volume ε (R + 1) :=
        hV_int.mono_set (by
          rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc (by linarith [hε.1, hε.2]) le_rfl)
      have hi_ab : IntervalIntegrable
          (fun y₁ : ℝ ↦ ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂))
          volume (-(R + 1)) ε :=
        hV_int.mono_set (by
          rw [Set.uIcc_of_le (by linarith [hε.1, hε.2]), Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc le_rfl hε.2.le)
      rw [intervalIntegral.integral_add_adjacent_intervals hi_a hi_b,
        intervalIntegral.integral_add_adjacent_intervals hi_ab hi_c]
    have hsplit2 : (∫ y₁ in (-(R + 1))..(R + 1),
          (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) =
        (∫ y₁ in (-(R + 1))..(-ε),
          (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) +
        (∫ y₁ in (-ε)..ε, (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) +
        (∫ y₁ in ε..(R + 1),
          (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) := by
      have hk_a := hK_cont.intervalIntegrable (μ := volume) (-(R + 1)) (-ε)
      have hk_b := hK_cont.intervalIntegrable (μ := volume) (-ε) ε
      have hk_c := hK_cont.intervalIntegrable (μ := volume) ε (R + 1)
      have hk_ab := hK_cont.intervalIntegrable (μ := volume) (-(R + 1)) ε
      rw [intervalIntegral.integral_add_adjacent_intervals hk_a hk_b,
        intervalIntegral.integral_add_adjacent_intervals hk_ab hk_c]
    have hftc_side : ∀ a b : ℝ, a ≤ b → (∀ s ∈ Set.Icc a b, s ≠ 0) →
        ∫ s in a..b, ((∂_{((1, 0) : ℝ × ℝ)} φ (s, y₂) : ℂ) * fundamentalKernel (s, y₂) +
          (φ (s, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (s, y₂))) =
          (φ (b, y₂) : ℂ) * fundamentalKernel (b, y₂) -
            (φ (a, y₂) : ℂ) * fundamentalKernel (a, y₂) := by
      intro a b hab hne0
      have hd : ∀ s ∈ Set.uIcc a b,
          HasDerivAt (fun t : ℝ ↦ (φ (t, y₂) : ℂ) * fundamentalKernel (t, y₂))
            ((∂_{((1, 0) : ℝ × ℝ)} φ (s, y₂) : ℂ) * fundamentalKernel (s, y₂) +
              (φ (s, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (s, y₂))) s := by
        intro s hs
        rw [Set.uIcc_of_le hab] at hs
        have hφ : HasDerivAt (fun t : ℝ ↦ (φ (t, y₂) : ℂ))
            (∂_{((1, 0) : ℝ × ℝ)} φ (s, y₂) : ℂ) s := by
          rw [TestFunction.lineDerivOp_apply_eq_fderiv]
          have hfd := (φ.contDiff.differentiable (by simp) (s, y₂)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℝ ↦ (t, y₂)) ((1 : ℝ), 0) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s y₂)
          exact (Complex.ofRealCLM.hasFDerivAt.comp (s, y₂) hfd).comp_hasDerivAt s hline
        exact hφ.mul (hasDerivAt_fundamentalKernel_fst (hne0 s hs))
      have hc_ab : ContinuousOn (fun s : ℝ ↦
          (∂_{((1, 0) : ℝ × ℝ)} φ (s, y₂) : ℂ) * fundamentalKernel (s, y₂) +
            (φ (s, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (s, y₂))) (Set.Icc a b) := by
        refine ContinuousOn.add ?_ hK_cont.continuousOn
        refine (Complex.continuous_ofReal.comp ((∂_{((1, 0) : ℝ × ℝ)} φ).continuous.comp
          (continuous_id.prodMk continuous_const))).continuousOn.mul fun s hs ↦ ?_
        exact (hasDerivAt_fundamentalKernel_fst (hne0 s hs)).continuousAt.continuousWithinAt
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_ab.intervalIntegrable_of_Icc hab)
    have hL := hftc_side (-(R + 1)) (-ε) (by linarith [hε.2]) fun s hs ↦ by linarith [hs.2, hε.1]
    have hR' := hftc_side ε (R + 1) hε.2.le fun s hs ↦ by linarith [hs.1, hε.1]
    have hcL1 : IntervalIntegrable
        (fun s : ℝ ↦ (∂_{((1, 0) : ℝ × ℝ)} φ (s, y₂) : ℂ) * fundamentalKernel (s, y₂))
        volume (-(R + 1)) (-ε) := by
      simpa only [Complex.real_smul] using hV_int.mono_set
        (by rw [Set.uIcc_of_le (by linarith [hε.2]), Set.uIcc_of_le (by linarith)]
            exact Set.Icc_subset_Icc le_rfl (by linarith [hε.1, hε.2]))
    have hcR1 : IntervalIntegrable
        (fun s : ℝ ↦ (∂_{((1, 0) : ℝ × ℝ)} φ (s, y₂) : ℂ) * fundamentalKernel (s, y₂))
        volume ε (R + 1) := by
      simpa only [Complex.real_smul] using hV_int.mono_set
        (by rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le (by linarith)]
            exact Set.Icc_subset_Icc (by linarith [hε.1, hε.2]) le_rfl)
    rw [intervalIntegral.integral_add hcL1 hK_cont.continuousOn.intervalIntegrable] at hL
    rw [intervalIntegral.integral_add hcR1 hK_cont.continuousOn.intervalIntegrable] at hR'
    have hbd_r : φ (R + 1, y₂) = 0 := (hsupp_col (R + 1) (by rw [abs_of_pos (by linarith)])).1
    have hbd_l : φ (-(R + 1), y₂) = 0 :=
      (hsupp_col (-(R + 1)) (by rw [abs_neg, abs_of_pos (by linarith)])).1
    rw [hbd_l, Complex.ofReal_zero, zero_mul, sub_zero] at hL
    rw [hbd_r, Complex.ofReal_zero, zero_mul, zero_sub] at hR'
    rw [hsplit1, hsplit2]
    simp only [Complex.real_smul] at hL hR' ⊢
    linear_combination -hL - hR'
  -- Pass `ε → 0⁺`.
  have hlim_V0 : Tendsto (fun ε : ℝ ↦
      ∫ y₁ in (-ε)..ε, ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by
        simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
          nhdsWithin_le_nhds).const_mul (2 * (max MD 0 * MV)))
    filter_upwards [Ioo_mem_nhdsGT hRpos] with ε hε
    have hε' : ε ∈ Set.Ioo (0 : ℝ) (R + 1) := ⟨hε.1, by linarith [hε.2]⟩
    have hbd : ∀ y₁ ∈ Set.uIoc (-ε) ε,
        ‖∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)‖ ≤ max MD 0 * MV := by
      intro y₁ hy₁
      rw [Set.uIoc_of_le (by linarith [hε.1])] at hy₁
      have hy₁' : y₁ ∈ Set.Icc (-(R + 1)) (R + 1) :=
        ⟨by linarith [hy₁.1, hε'.2], by linarith [hy₁.2, hε'.2]⟩
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hD_bd y₁ hy₁') (hMV_bd y₁ hy₁') (norm_nonneg _) (le_max_right _ _)
    calc ‖∫ y₁ in (-ε)..ε, ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)‖
        ≤ (max MD 0 * MV) * |ε - (-ε)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = 2 * (max MD 0 * MV) * ε := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith [hε.1])]; ring
  have hlim_K0 : Tendsto (fun ε : ℝ ↦
      ∫ y₁ in (-ε)..ε, (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨MK, hMK⟩ := isCompact_Icc.bddAbove_image hK_cont.norm.continuousOn
    refine squeeze_zero_norm' ?_
      (by
        simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
          nhdsWithin_le_nhds).const_mul (2 * max MK 0))
    filter_upwards [Ioo_mem_nhdsGT hRpos] with ε hε
    have hbd : ∀ y₁ ∈ Set.uIoc (-ε) ε,
        ‖(φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))‖ ≤ max MK 0 := by
      intro y₁ hy₁
      rw [Set.uIoc_of_le (by linarith [hε.1])] at hy₁
      have hy₁' : y₁ ∈ Set.Icc (-(R + 1)) (R + 1) :=
        ⟨by linarith [hy₁.1, hε.2], by linarith [hy₁.2, hε.2]⟩
      exact (hMK ⟨y₁, hy₁', rfl⟩).trans (le_max_left _ _)
    calc ‖∫ y₁ in (-ε)..ε,
            (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))‖
        ≤ max MK 0 * |ε - (-ε)| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = 2 * max MK 0 * ε := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith [hε.1])]; ring
  have hlim_jump : Tendsto (fun ε : ℝ ↦
      (φ (ε, y₂) : ℂ) * fundamentalKernel (ε, y₂) -
        (φ (-ε, y₂) : ℂ) * fundamentalKernel (-ε, y₂))
      (𝓝[>] 0) (𝓝 (-(Complex.I / 2 : ℂ) * ((φ (0, y₂) : ℂ) * (Real.sign y₂ : ℂ)))) := by
    have hφ_r : Tendsto (fun ε : ℝ ↦ (φ (ε, y₂) : ℂ)) (𝓝[>] 0) (𝓝 (φ (0, y₂) : ℂ)) :=
      ((Complex.continuous_ofReal.comp
        (φ.continuous.comp (continuous_id.prodMk continuous_const))).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hφ_l : Tendsto (fun ε : ℝ ↦ (φ (-ε, y₂) : ℂ)) (𝓝[>] 0) (𝓝 (φ (0, y₂) : ℂ)) := by
      have h0 : Tendsto (fun ε : ℝ ↦ (φ (-ε, y₂) : ℂ)) (𝓝[>] 0) (𝓝 (φ (-0, y₂) : ℂ)) :=
        ((Complex.continuous_ofReal.comp
          (φ.continuous.comp (continuous_neg.prodMk
            (continuous_const (y := y₂))))).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa only [neg_zero] using h0
    have hprod := (hφ_r.mul (tendsto_fundamentalKernel_right hy₂)).sub
      (hφ_l.mul (tendsto_fundamentalKernel_left hy₂))
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have heq : (φ (0, y₂) : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
          ((1 / 2 : ℂ) * (Real.log (y₂ ^ 2) : ℂ) -
            Complex.I * ((Real.sign y₂ * (Real.pi / 2) : ℝ) : ℂ))) -
        (φ (0, y₂) : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
          ((1 / 2 : ℂ) * (Real.log (y₂ ^ 2) : ℂ) +
            Complex.I * ((Real.sign y₂ * (Real.pi / 2) : ℝ) : ℂ))) =
        -(Complex.I / 2 : ℂ) * ((φ (0, y₂) : ℂ) * (Real.sign y₂ : ℂ)) := by
      push_cast
      field_simp [hpi]
      ring
    rwa [heq] at hprod
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      (∫ y₁ in (-(R + 1))..(R + 1),
        (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) -
        (∫ y₁ in (-ε)..ε, ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) -
        (∫ y₁ in (-ε)..ε, (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) +
        ((φ (ε, y₂) : ℂ) * fundamentalKernel (ε, y₂) -
          (φ (-ε, y₂) : ℂ) * fundamentalKernel (-ε, y₂)))
      (𝓝[>] 0)
      (𝓝 ((∫ y₁ in (-(R + 1))..(R + 1),
          (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) -
          (Complex.I / 2 : ℂ) * ((φ (0, y₂) : ℂ) * (Real.sign y₂ : ℂ)))) := by
    convert ((tendsto_const_nhds.sub hlim_V0).sub hlim_K0).add hlim_jump using 2
    ring
  have hconst_lim : Tendsto (fun _ : ℝ ↦
      -(∫ y₁ in (-(R + 1))..(R + 1),
        ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)))
      (𝓝[>] 0)
      (𝓝 (-(∫ y₁ in (-(R + 1))..(R + 1),
        ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)))) := tendsto_const_nhds
  have hfinal_bdd := tendsto_nhds_unique hconst_lim
    (hlim_rhs.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < R + 1)] with ε hε
      exact (hftc_eps ε hε).symm))
  have hL_full : -(∫ y₁ : ℝ, ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) =
      -(∫ y₁ in (-(R + 1))..(R + 1),
        ∂_{((1, 0) : ℝ × ℝ)} φ (y₁, y₂) • fundamentalKernel (y₁, y₂)) := by
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y₁ hy₁ ↦ ?_).symm
    have hge : R + 1 ≤ |y₁| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy₁
      rcases hy₁ with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h.le
    simp [(hsupp_col y₁ hge).2]
  have hR_full : (∫ y₁ : ℝ, φ (y₁, y₂) • (Complex.I * fundamentalKernelDeriv2 (y₁, y₂))) =
      ∫ y₁ in (-(R + 1))..(R + 1),
        (φ (y₁, y₂) : ℂ) * (Complex.I * fundamentalKernelDeriv2 (y₁, y₂)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y₁ hy₁ ↦ ?_).symm
    have hge : R + 1 ≤ |y₁| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy₁
      rcases hy₁ with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h.le
    simp [(hsupp_col y₁ hge).1]
  rw [hL_full, hR_full, hfinal_bdd]

/-- **Equation `(4)`** (with corrected second-term derivative `∂_{e₁}`):
`(∂_{e₂} + i ∂_{e₁}) V = δ₀(y₁) ⊗ ((1/2) sign(y₂))` in `𝓓'(ℝ × ℝ, ℂ)`. -/
theorem cauchyRiemann_fundamentalDist :
    ∂_{((0, 1) : ℝ × ℝ)} fundamentalDist + Complex.I • ∂_{((1, 0) : ℝ × ℝ)} fundamentalDist =
      (Distribution.mapCLM Complex.ofRealCLM
          (Distribution.delta (Ω := (⊤ : Opens ℝ)) (0 : ℝ))).tensorProduct
        signDist (by simp) := by
  have hV : ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) =
      ((⊤ : Opens ℝ) : Set ℝ) ×ˢ ((⊤ : Opens ℝ) : Set ℝ) := by simp
  have hU : (Distribution.mapCLM Complex.ofRealCLM
        (Distribution.delta (Ω := (⊤ : Opens ℝ)) (0 : ℝ))).tensorProduct
      signDist hV.subset =
      ∂_{((0, 1) : ℝ × ℝ)} fundamentalDist + Complex.I • ∂_{((1, 0) : ℝ × ℝ)} fundamentalDist := by
    refine Distribution.tensorProduct_eq _ _ hV fun φ ψ ↦ ?_
    rw [add_apply, smul_apply, lineDerivOp_fundamentalDist_e2,
      ofFun_apply (locallyIntegrable_fundamentalKernelDeriv2.locallyIntegrableOn _),
      lineDerivOp_fundamentalDist_e1_apply, mapCLM_apply, delta_apply, Complex.ofRealCLM_apply,
      signDist, smul_apply, ofFun_apply (locallyIntegrable_sign_ofReal.locallyIntegrableOn _)]
    have hprod_int : (∫ y : ℝ × ℝ, TestFunction.prodSMulCLM ψ hV.symm.subset φ y •
        (Complex.I * fundamentalKernelDeriv2 y)) =
        Complex.I * ∫ y : ℝ × ℝ, TestFunction.prodSMulCLM ψ hV.symm.subset φ y •
          fundamentalKernelDeriv2 y := by
      simp_rw [Complex.real_smul, ← mul_assoc, mul_comm _ Complex.I, mul_assoc,
        ← integral_const_mul]
    rw [hprod_int, smul_eq_mul]
    have hI_sq : Complex.I * Complex.I = -1 := Complex.I_mul_I
    set A : ℂ := ∫ y : ℝ × ℝ,
      TestFunction.prodSMulCLM ψ hV.symm.subset φ y • fundamentalKernelDeriv2 y
    have hslice : (∫ y₂ : ℝ, (TestFunction.prodSMulCLM ψ hV.symm.subset φ (0, y₂) : ℂ) *
        (Real.sign y₂ : ℂ)) =
        (φ 0 : ℂ) * ∫ y₂ : ℝ, ψ y₂ • (Real.sign y₂ : ℂ) := by
      simp only [TestFunction.prodSMulCLM_apply, smul_eq_mul, Complex.real_smul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y₂ ↦ ?_)
      dsimp only
      rw [Complex.ofReal_mul]
      ring
    rw [hslice]
    simp only [Complex.real_smul, smul_eq_mul]
    set B : ℂ := (φ 0 : ℂ) * ∫ y₂ : ℝ, (ψ y₂ : ℂ) * (Real.sign y₂ : ℂ)
    rw [show (φ 0 : ℂ) * ((1 / 2 : ℂ) * ∫ x : ℝ, (ψ x : ℂ) * (Real.sign x : ℂ)) =
        (1 / 2 : ℂ) * B by dsimp only [B]; ring]
    linear_combination (A - B / 2) * hI_sq
  exact hU.symm

/-- **Theorem 1**: `(∂_{e₂}² + i ∂_{e₁} ∂_{e₂}) V = δ_{(0, 0)}` in `𝓓'(ℝ × ℝ, ℂ)`. -/
theorem theorem_one_fundamentalSolution :
    ∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} fundamentalDist) +
      Complex.I • ∂_{((1, 0) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} fundamentalDist) =
      Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (0, 0)) := by
  have hcomm : ∂_{((0, 1) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} fundamentalDist) =
      ∂_{((1, 0) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} fundamentalDist) := by
    ext φ
    rw [lineDerivOp_apply_apply, lineDerivOp_apply_apply,
      lineDerivOp_apply_apply, lineDerivOp_apply_apply]
    simp only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, map_neg, neg_neg]
    simp only [← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivOp_comm]
  have hdiff : ∂_{((0, 1) : ℝ × ℝ)} (∂_{((0, 1) : ℝ × ℝ)} fundamentalDist) +
      Complex.I • ∂_{((0, 1) : ℝ × ℝ)} (∂_{((1, 0) : ℝ × ℝ)} fundamentalDist) =
      ∂_{((0, 1) : ℝ × ℝ)}
        ((Distribution.mapCLM Complex.ofRealCLM
            (Distribution.delta (Ω := (⊤ : Opens ℝ)) (0 : ℝ))).tensorProduct
          signDist (by simp)) := by
    ext φ
    have h0 := congrArg (fun T : 𝓓'((⊤ : Opens (ℝ × ℝ)), ℂ) ↦ T (-(∂_{((0, 1) : ℝ × ℝ)} φ)))
      cauchyRiemann_fundamentalDist
    simpa [lineDerivOp_apply_apply] using h0
  rw [hcomm] at hdiff
  rw [hdiff, lineDerivOp_tensorProduct]
  have h0_zero :
      ∂_{(0 : ℝ)} ((Distribution.mapCLM Complex.ofRealCLM
        (Distribution.delta (Ω := (⊤ : Opens ℝ)) (0 : ℝ))) : 𝓓'((⊤ : Opens ℝ), ℂ)) = 0 := by
    ext ψ
    rw [lineDerivOp_apply_apply]
    simp
  rw [h0_zero, lineDerivOp_signDist]
  have hzero_tensor :
      (0 : 𝓓'((⊤ : Opens ℝ), ℂ)).tensorProduct signDist (by simp) =
        (0 : 𝓓'((⊤ : Opens (ℝ × ℝ)), ℂ)) := by
    ext χ
    rw [tensorProduct_apply, Distribution.complexPairing_apply, zero_apply, zero_apply]
    simp
  rw [hzero_tensor, zero_add, tensorProduct_delta]

/-! ### Failure of literal `(6)` (`∫₀^{x₂}`) for translation-invariance and `(4)` -/

/-- Literal `(6)` integral kernel with lower limit `0` and upper limit `x.2`:
`U_lit(x, ξ) = (2π)⁻¹ ∫₀^{x₂} (t - ξ₂ + i(x₁ - ξ₁))⁻¹ dt`. -/
def literalKernel6 (x ξ : ℝ × ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ t in (0 : ℝ)..x.2, ((t - ξ.2 : ℂ) + Complex.I * (x.1 - ξ.1 : ℂ))⁻¹

theorem literalKernel6_def (x ξ : ℝ × ℝ) :
    literalKernel6 x ξ = (2 * Real.pi : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..x.2, ((t - ξ.2 : ℂ) + Complex.I * (x.1 - ξ.1 : ℂ))⁻¹ := rfl

/-- Literal `(6)` is not translation-invariant (`U_lit(x + a, ξ + a) ≠ U_lit(x, ξ)`). -/
theorem literalKernel6_not_translation_invariant :
    literalKernel6 (1, 0) (0, 1) ≠ literalKernel6 (1, 1) (0, 2) := by
  have h0 : literalKernel6 (1, 0) (0, 1) = 0 := by
    simp [literalKernel6]
  rw [h0]
  intro heq
  have hint0 : ∫ t in (0 : ℝ)..1,
      (((t - 2 : ℝ) : ℂ) + Complex.I)⁻¹ = 0 := by
    have h1 := congrArg (fun z : ℂ ↦ (2 * Real.pi : ℂ) * z) heq.symm
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    simpa [literalKernel6, mul_assoc, hpi] using h1
  have hre_eq : ∫ t in (0 : ℝ)..1, (t - 2) / ((t - 2) ^ 2 + 1) = 0 := by
    have hre := congrArg Complex.re hint0
    have hc : ContinuousOn (fun t : ℝ ↦ (((t - 2 : ℝ) : ℂ) + Complex.I)⁻¹) (Set.Icc 0 1) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun t _ ht ↦ ?_
      have him := congrArg Complex.im ht
      simp at him
    have hi : IntervalIntegrable (fun t : ℝ ↦ (((t - 2 : ℝ) : ℂ) + Complex.I)⁻¹) volume 0 1 :=
      hc.intervalIntegrable_of_Icc zero_le_one
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi,
      Complex.zero_re] at hre
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hre
    simp only [Complex.reCLM_apply, Complex.inv_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, add_zero, Complex.normSq_apply, Complex.add_im, Complex.ofReal_im,
      Complex.I_im, zero_add]
    ring
  have hpos_int : 0 < ∫ t in (0 : ℝ)..1, (2 - t) / ((t - 2) ^ 2 + 1) := by
    have hc : ContinuousOn (fun t : ℝ ↦ (2 - t) / ((t - 2) ^ 2 + 1)) (Set.Icc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn.div (by fun_prop)
        fun t _ ↦ by positivity
    refine intervalIntegral.integral_pos zero_lt_one hc
      (fun t ht ↦ div_nonneg (by linarith [ht.2]) (by positivity)) ⟨0, by norm_num, by norm_num⟩
  have hneg_int : ∫ t in (0 : ℝ)..1, (t - 2) / ((t - 2) ^ 2 + 1) < 0 := by
    have hneg : (∫ t in (0 : ℝ)..1, (t - 2) / ((t - 2) ^ 2 + 1)) =
        -(∫ t in (0 : ℝ)..1, (2 - t) / ((t - 2) ^ 2 + 1)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    linarith
  linarith

/-- Literal `(6)` fails `(4)` on `{x₁ ≠ ξ₁}`: at `ξ = (0, 1)` and `x = (1, 0)`,
`(∂_{x₂} + i ∂_{x₁}) U_lit(·, ξ) (1, 0) = (2π (-1 + i))⁻¹ ≠ 0`. -/
theorem literalKernel6_fails_eq4 :
    HasDerivAt (fun x₂ : ℝ ↦ literalKernel6 (1, x₂) (0, 1))
        ((2 * Real.pi : ℂ)⁻¹ * (-1 + Complex.I)⁻¹) 0 ∧
      HasDerivAt (fun x₁ : ℝ ↦ literalKernel6 (x₁, 0) (0, 1)) 0 1 ∧
      (2 * Real.pi : ℂ)⁻¹ * (-1 + Complex.I)⁻¹ + Complex.I * 0 ≠ 0 := by
  have hd2 : HasDerivAt (fun x₂ : ℝ ↦ literalKernel6 (1, x₂) (0, 1))
      ((2 * Real.pi : ℂ)⁻¹ * (-1 + Complex.I)⁻¹) 0 := by
    have hc : Continuous (fun t : ℝ ↦ ((t - 1 : ℂ) + Complex.I)⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) fun t ht ↦ ?_
      have him := congrArg Complex.im ht
      simp at him
    have hi := intervalIntegral.integral_hasDerivAt_right
      (a := (0 : ℝ)) (b := (0 : ℝ))
      (f := fun t : ℝ ↦ ((t - 1 : ℂ) + Complex.I)⁻¹)
      (hc.intervalIntegrable 0 0)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt
    have hi' := hi.const_mul (2 * Real.pi : ℂ)⁻¹
    refine hi'.congr_of_eventuallyEq (Eventually.of_forall fun x₂ ↦ ?_) |>.congr_deriv ?_
    · simp [literalKernel6]
    · simp
  have hd1 : HasDerivAt (fun x₁ : ℝ ↦ literalKernel6 (x₁, 0) (0, 1)) 0 1 := by
    have hfun : (fun x₁ : ℝ ↦ literalKernel6 (x₁, 0) (0, 1)) = fun _ ↦ 0 := by
      ext x₁; simp [literalKernel6]
    rw [hfun]
    exact hasDerivAt_const 1 0
  refine ⟨hd2, hd1, ?_⟩
  rw [mul_zero, add_zero]
  refine mul_ne_zero
    (inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (inv_ne_zero fun h ↦ ?_)
  have hre := congrArg Complex.re h
  simp at hre

end Papers.arxiv_0807_1697
