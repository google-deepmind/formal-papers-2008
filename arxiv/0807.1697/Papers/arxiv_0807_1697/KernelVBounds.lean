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

public import PaperLib.Analysis.Fourier.TruncatedHilbert
public import Papers.arxiv_0807_1697.Defs
public import Papers.arxiv_0807_1697.FundamentalSolution

import PaperLib.Analysis.FourierRestriction.SokhotskiPlemelj
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_0807_1697.GraphKernelBounds
import Papers.arxiv_0807_1697.KernelSplit
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Fundamental `V`-Kernel Principal Value Existence and Pointwise Continuity

Defines the boundary-to-boundary fundamental kernel `kernelV` and its Cauchy principal value
`kernelVPV`, proving pointwise logarithmic bounds, global `[a₁, b₁]` integrability, classical
`x₁`-differentiability away from the diagonal, existence of `kernelVPV`, and pointwise continuity
`ξ₁ ↦ kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁` away from `η₁`.

## Main declarations

* `Papers.«arxiv-0807.1697».kernelV`, `Papers.«arxiv-0807.1697».kernelVPV`
* `Papers.«arxiv-0807.1697».norm_kernelV_le`, `Papers.«arxiv-0807.1697».integrableOn_kernelV`
* `Papers.«arxiv-0807.1697».hasDerivAt_kernelV`
* `Papers.«arxiv-0807.1697».hasCauchyPV_kernelV`
* `Papers.«arxiv-0807.1697».continuousAt_kernelVPV`

## Source correspondence

* `arXiv:0807.1697v1`, Regularization (equations `(14)`, `(15)`, Theorem 3).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### Definitions and basic logarithmic bounds for `kernelV` -/

/-- Fundamental kernel `V` evaluated between a source boundary graph `γ_src` at `η₁` and a target
boundary graph `γ_target` at `x₁`: `V(η₁ - x₁, γ_src η₁ - γ_target x₁)`. -/
def kernelV (γ_target γ_src : ℝ → ℝ) (η₁ x₁ : ℝ) : ℂ :=
  fundamentalKernelC (⟨η₁, γ_src η₁⟩ - ⟨x₁, γ_target x₁⟩)

/-- Definitional formula for `kernelV`. -/
theorem kernelV_def (γ_target γ_src : ℝ → ℝ) (η₁ x₁ : ℝ) :
    kernelV γ_target γ_src η₁ x₁ =
      fundamentalKernelC (⟨η₁, γ_src η₁⟩ - ⟨x₁, γ_target x₁⟩) := by
  rfl

@[simp]
theorem kernelV_apply (γ_target γ_src : ℝ → ℝ) (η₁ x₁ : ℝ) :
    kernelV γ_target γ_src η₁ x₁ =
      fundamentalKernelC (⟨η₁, γ_src η₁⟩ - ⟨x₁, γ_target x₁⟩) := by
  rfl

/-- Symmetric Cauchy principal value of `x₁ ↦ kernelV γ_target γ_src η₁ x₁ / (x₁ - ξ₁)` on
`Set.Icc a₁ b₁`. -/
def kernelVPV (a₁ b₁ : ℝ) (γ_target γ_src : ℝ → ℝ) (ξ₁ η₁ : ℝ) : ℂ :=
  cauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
    kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁

/-- Definitional formula for `kernelVPV`. -/
theorem kernelVPV_def (a₁ b₁ : ℝ) (γ_target γ_src : ℝ → ℝ) (ξ₁ η₁ : ℝ) :
    kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁ =
      cauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
        kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ := by
  rfl

private lemma norm_fundamentalKernel_le {y₁ y₂ R : ℝ} (hR_nn : 0 ≤ R) (hy₁ : y₁ ≠ 0)
    (hR : y₁ ^ 2 + y₂ ^ 2 ≤ R ^ 2) :
    ‖fundamentalKernel (y₁, y₂)‖ ≤
      (2 * Real.pi)⁻¹ * (|Real.log (|y₁|)| + Real.log (max R 1) + Real.pi / 2) := by
  have hy₁_pos : 0 < y₁ ^ 2 := sq_pos_iff.mpr hy₁
  have hsum_pos : 0 < y₁ ^ 2 + y₂ ^ 2 := add_pos_of_pos_of_nonneg hy₁_pos (sq_nonneg y₂)
  have hmax1 : 1 ≤ max R 1 := le_max_right R 1
  have hRmax : R ^ 2 ≤ (max R 1) ^ 2 := by
    nlinarith [le_max_left R 1, hR_nn]
  have hlog_lo : 2 * Real.log |y₁| ≤ Real.log (y₁ ^ 2 + y₂ ^ 2) := by
    rw [show 2 * Real.log |y₁| = Real.log (y₁ ^ 2) by
      rw [← sq_abs y₁, Real.log_pow, Nat.cast_ofNat]]
    exact Real.log_le_log hy₁_pos (le_add_of_nonneg_right (sq_nonneg y₂))
  have hlog_hi : Real.log (y₁ ^ 2 + y₂ ^ 2) ≤ 2 * Real.log (max R 1) := by
    have h1 := Real.log_le_log hsum_pos (hR.trans hRmax)
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlog_abs : |Real.log (y₁ ^ 2 + y₂ ^ 2)| ≤
      2 * |Real.log (|y₁|)| + 2 * Real.log (max R 1) := by
    have hnn : 0 ≤ 2 * Real.log (max R 1) := mul_nonneg zero_le_two (Real.log_nonneg hmax1)
    rw [abs_le]
    constructor <;> linarith [neg_le_abs (Real.log |y₁|), abs_nonneg (Real.log |y₁|)]
  rw [fundamentalKernel_def, norm_mul, norm_inv,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri : ‖(1 / 2 : ℂ) * (Real.log (y₁ ^ 2 + y₂ ^ 2) : ℂ) -
      Complex.I * (Real.arctan (y₂ / y₁) : ℂ)‖ ≤
      ‖(1 / 2 : ℂ) * (Real.log (y₁ ^ 2 + y₂ ^ 2) : ℂ)‖ +
        ‖Complex.I * (Real.arctan (y₂ / y₁) : ℂ)‖ := norm_sub_le _ _
  have ht1 : ‖(1 / 2 : ℂ) * (Real.log (y₁ ^ 2 + y₂ ^ 2) : ℂ)‖ ≤
      |Real.log (|y₁|)| + Real.log (max R 1) := by
    rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs]
    linarith
  have ht2 : ‖Complex.I * (Real.arctan (y₂ / y₁) : ℂ)‖ ≤ Real.pi / 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.abs_arctan_lt_pi_div_two _).le
  linarith

/-- Uniform pointwise logarithmic bound for `kernelV γ_target γ_src η₁ x₁` on `[a₁, b₁]` away
from `x₁ = η₁`. -/
theorem norm_kernelV_le {γ_target γ_src : ℝ → ℝ} {a₁ b₁ : ℝ} (hab : a₁ ≤ b₁)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ η₁ ∈ Set.Icc a₁ b₁, ∀ x₁ ∈ Set.Icc a₁ b₁, x₁ ≠ η₁ →
      ‖kernelV γ_target γ_src η₁ x₁‖ ≤ (2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀) := by
  obtain ⟨z1, _, hz1⟩ := isCompact_Icc.exists_isMaxOn ⟨a₁, Set.left_mem_Icc.mpr hab⟩ hgt_cont.norm
  obtain ⟨z2, _, hz2⟩ := isCompact_Icc.exists_isMaxOn ⟨a₁, Set.left_mem_Icc.mpr hab⟩ hgs_cont.norm
  set M1 := max |γ_target z1| 0
  set M2 := max |γ_src z2| 0
  set R := max ((b₁ - a₁) + M1 + M2 + 1) 1
  have hR : 1 ≤ R := le_max_right _ _
  refine ⟨Real.log R + Real.pi / 2, add_nonneg (Real.log_nonneg hR) (by positivity),
    fun η₁ hη₁ x₁ hx₁ hne ↦ ?_⟩
  have h1 : |η₁ - x₁| ≤ b₁ - a₁ :=
    abs_sub_le_iff.mpr ⟨by linarith [hη₁.2, hx₁.1], by linarith [hη₁.1, hx₁.2]⟩
  have h2 : |γ_src η₁ - γ_target x₁| ≤ M1 + M2 := by
    have ha1 : |γ_target x₁| ≤ M1 := (isMaxOn_iff.mp hz1 x₁ hx₁).trans (le_max_left _ _)
    have ha2 : |γ_src η₁| ≤ M2 := (isMaxOn_iff.mp hz2 η₁ hη₁).trans (le_max_left _ _)
    linarith [abs_sub (γ_src η₁) (γ_target x₁)]
  have hsq : (η₁ - x₁) ^ 2 + (γ_src η₁ - γ_target x₁) ^ 2 ≤ R ^ 2 := by
    have hsum : |η₁ - x₁| + |γ_src η₁ - γ_target x₁| ≤ R :=
      (add_le_add h1 h2).trans (by dsimp [R]; linarith [le_max_left ((b₁ - a₁) + M1 + M2 + 1) 1])
    have ha : (η₁ - x₁) ^ 2 ≤ |η₁ - x₁| ^ 2 := by rw [sq_abs]
    have hb : (γ_src η₁ - γ_target x₁) ^ 2 ≤ |γ_src η₁ - γ_target x₁| ^ 2 := by rw [sq_abs]
    nlinarith [abs_nonneg (η₁ - x₁), abs_nonneg (γ_src η₁ - γ_target x₁)]
  have hbd := norm_fundamentalKernel_le (zero_le_one.trans hR) (sub_ne_zero.mpr (Ne.symm hne)) hsq
  have hmax_eq : max R 1 = R := max_eq_left hR
  rw [hmax_eq] at hbd
  simpa only [kernelV_apply, fundamentalKernelC_apply, Complex.sub_re, Complex.sub_im,
    add_assoc] using hbd

/-- Slicewise integrability of `x₁ ↦ kernelV γ_target γ_src η₁ x₁` on `[a₁, b₁]` for every
`η₁ ∈ [a₁, b₁]`. -/
theorem integrableOn_kernelV {γ_target γ_src : ℝ → ℝ} {a₁ b₁ : ℝ} (hab : a₁ ≤ b₁)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    {η₁ : ℝ} (hη₁ : η₁ ∈ Set.Icc a₁ b₁) :
    IntegrableOn (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁) (Set.Icc a₁ b₁) := by
  obtain ⟨K₀, hK₀, hbd⟩ := norm_kernelV_le hab hgt_cont hgs_cont
  have hlog := (abs_log_integral_uniform_bound a₁ b₁).1 η₁
  have hdom : IntegrableOn (fun x₁ : ℝ ↦ (2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀))
      (Set.Icc a₁ b₁) :=
    (hlog.add (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul (2 * Real.pi)⁻¹
  refine hdom.mono' ?_ ?_
  · have hc : ContinuousOn (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁)
        (Set.Icc a₁ b₁ \ {η₁}) := by
      intro x₁ hx₁
      have hne : (η₁ - x₁) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx₁.2)
      have hpos : (η₁ - x₁) ^ 2 + (γ_src η₁ - γ_target x₁) ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hne) (sq_nonneg _)).ne'
      have hγ_cw : ContinuousWithinAt γ_target (Set.Icc a₁ b₁ \ {η₁}) x₁ :=
        (hgt_cont x₁ hx₁.1).mono Set.sdiff_subset
      have h1 : ContinuousWithinAt
          (fun t : ℝ ↦ Real.log ((η₁ - t) ^ 2 + (γ_src η₁ - γ_target t) ^ 2))
          (Set.Icc a₁ b₁ \ {η₁}) x₁ :=
        (((continuous_const.sub continuous_id).continuousWithinAt.pow 2).add
          ((continuousWithinAt_const.sub hγ_cw).pow 2)).log hpos
      have h2 : ContinuousWithinAt
          (fun t : ℝ ↦ Real.arctan ((γ_src η₁ - γ_target t) / (η₁ - t)))
          (Set.Icc a₁ b₁ \ {η₁}) x₁ :=
        Real.continuous_arctan.continuousAt.comp_continuousWithinAt
          ((continuousWithinAt_const.sub hγ_cw).div
            (continuous_const.sub continuous_id).continuousWithinAt hne)
      have heq : (fun t : ℝ ↦ kernelV γ_target γ_src η₁ t) = fun t : ℝ ↦
          (2 * Real.pi : ℂ)⁻¹ *
            ((1 / 2 : ℂ) * (Real.log ((η₁ - t) ^ 2 + (γ_src η₁ - γ_target t) ^ 2) : ℂ) -
              Complex.I * (Real.arctan ((γ_src η₁ - γ_target t) / (η₁ - t)) : ℂ)) := by
        ext t; simp [kernelV_apply, fundamentalKernelC_apply, fundamentalKernel_def]
      rw [heq]
      exact (((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h1).const_mul _).sub
        ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h2).const_mul
          _)).const_mul _
    have hae : (Set.Icc a₁ b₁ \ {η₁} : Set ℝ) =ᵐ[volume] Set.Icc a₁ b₁ := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton η₁)] with x hx
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa using hx⟩⟩
    rw [Measure.restrict_congr_set hae.symm]
    exact hc.aestronglyMeasurable (measurableSet_Icc.diff (measurableSet_singleton η₁))
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton η₁))] with x₁ hx₁ hne
    exact hbd η₁ hη₁ x₁ hx₁ (by simpa using hne)

/-! ### Classical derivative, PV existence, and continuity of `kernelVPV` -/

/-- Classical `x₁`-derivative of `x₁ ↦ kernelV γ_target γ_src η₁ x₁` away from `x₁ = η₁`:
`d/dx₁ V(η₁ - x₁, γ_src η₁ - γ_target x₁) =`
`  -(i + γ_target'(x₁)) K₂(⟨η₁, γ_src η₁⟩ - ⟨x₁, γ_target x₁⟩)`. -/
theorem hasDerivAt_kernelV {γ_target γ_src : ℝ → ℝ} {η₁ t : ℝ} (hne : t ≠ η₁)
    (hdiff : DifferentiableAt ℝ γ_target t) :
    HasDerivAt (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁)
      (-(Complex.I + ((deriv γ_target t : ℝ) : ℂ)) *
        fundamentalKernelDeriv2C (⟨η₁, γ_src η₁⟩ - ⟨t, γ_target t⟩)) t := by
  set a := η₁ - t
  set b := γ_src η₁ - γ_target t
  set m := deriv γ_target t
  set d := a ^ 2 + b ^ 2
  have ha_ne : a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hd_pos : 0 < d := add_pos_of_pos_of_nonneg (sq_pos_iff.mpr ha_ne) (sq_nonneg b)
  have hy₁ : HasDerivAt (fun x₁ : ℝ ↦ η₁ - x₁) (-1) t :=
    ((hasDerivAt_id t).const_sub η₁).congr_deriv (by ring)
  have hy₂ : HasDerivAt (fun x₁ : ℝ ↦ γ_src η₁ - γ_target x₁) (-m) t :=
    (hdiff.hasDerivAt.const_sub (γ_src η₁)).congr_deriv (by simp [m])
  have hsum : HasDerivAt (fun x₁ : ℝ ↦ (η₁ - x₁) ^ 2 + (γ_src η₁ - γ_target x₁) ^ 2)
      (-2 * (a + b * m)) t := by
    have h1 := ((hy₁.pow 2).add (hy₂.pow 2))
    refine h1.congr_deriv ?_
    dsimp [a, b]; ring
  have hlog : HasDerivAt
      (fun x₁ : ℝ ↦ Real.log ((η₁ - x₁) ^ 2 + (γ_src η₁ - γ_target x₁) ^ 2))
      (-2 * (a + b * m) / d) t := (hsum.log hd_pos.ne')
  have hquot : HasDerivAt (fun x₁ : ℝ ↦ (γ_src η₁ - γ_target x₁) / (η₁ - x₁))
      ((-m * a + b) / a ^ 2) t := by
    refine (hy₂.div hy₁ ha_ne).congr_deriv ?_
    dsimp [a, b]; ring
  have harc : HasDerivAt
      (fun x₁ : ℝ ↦ Real.arctan ((γ_src η₁ - γ_target x₁) / (η₁ - x₁)))
      ((-m * a + b) / d) t := by
    refine hquot.arctan.congr_deriv ?_
    dsimp only [a, b, d]
    field_simp [show η₁ - t ≠ 0 from ha_ne]
  have hC : HasDerivAt (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁)
      ((2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * ((-2 * (a + b * m) / d : ℝ) : ℂ) -
          Complex.I * (((-m * a + b) / d : ℝ) : ℂ))) t := by
    have heq : (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁) = fun x₁ : ℝ ↦
        (2 * Real.pi : ℂ)⁻¹ *
          ((1 / 2 : ℂ) * (Real.log ((η₁ - x₁) ^ 2 + (γ_src η₁ - γ_target x₁) ^ 2) : ℂ) -
            Complex.I * (Real.arctan ((γ_src η₁ - γ_target x₁) / (η₁ - x₁)) : ℂ)) := by
      ext x₁; simp [kernelV_apply, fundamentalKernelC_apply, fundamentalKernel_def]
    rw [heq]
    exact (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlog).const_mul _).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t harc).const_mul _)).const_mul _
  refine hC.congr_deriv ?_
  rw [fundamentalKernelDeriv2C_apply]
  have hd_C : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hinv : ((b : ℂ) + Complex.I * (a : ℂ))⁻¹ =
      ((b : ℂ) - Complex.I * (a : ℂ)) / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_div_assoc', div_eq_one_iff_eq hd_C]
    linear_combination -(a : ℂ) ^ 2 * Complex.I_sq
  have hre : ((⟨η₁, γ_src η₁⟩ - ⟨t, γ_target t⟩ : ℂ).im : ℂ) +
      Complex.I * ((⟨η₁, γ_src η₁⟩ - ⟨t, γ_target t⟩ : ℂ).re : ℂ) =
      (b : ℂ) + Complex.I * (a : ℂ) := by
    simp [a, b]
  rw [hre, hinv]
  dsimp only [d]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma cauchyPV_indicator_one_div_sub {A B ξ₁ : ℝ} (hA : A < ξ₁) (hB : ξ₁ < B) :
    HasCauchyPV ((Set.Icc A B).indicator fun x₁ : ℝ ↦ (1 : ℂ) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      ((Real.log (B - ξ₁) - Real.log (ξ₁ - A) : ℝ) : ℂ) := by
  set r := min (ξ₁ - A) (B - ξ₁) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hA) (sub_pos.mpr hB))
  have ha : A ≤ ξ₁ - r := by
    have := div_le_div_of_nonneg_right (min_le_left (ξ₁ - A) (B - ξ₁)) zero_le_two
    dsimp [r]; linarith
  have hb : ξ₁ + r ≤ B := by
    have := div_le_div_of_nonneg_right (min_le_right (ξ₁ - A) (B - ξ₁)) zero_le_two
    dsimp [r]; linarith
  have hpv := hasCauchyPV_indicator_div_sub_of_lipschitz (g := fun _ ↦ (1 : ℂ))
    hr ha hb continuousOn_const ⟨0, fun _ _ ↦ by simp⟩
  have hmid : (∫ x₁ in (ξ₁ - r)..(ξ₁ + r), ((1 : ℂ) - 1) / ((x₁ - ξ₁ : ℝ) : ℂ)) = 0 := by
    simp
  have hL : (∫ x₁ in A..(ξ₁ - r), (1 : ℂ) / ((x₁ - ξ₁ : ℝ) : ℂ)) =
      ((Real.log r - Real.log (ξ₁ - A) : ℝ) : ℂ) := by
    have hcomp : (∫ x₁ in A..(ξ₁ - r), (x₁ - ξ₁ : ℝ)⁻¹) =
        Real.log r - Real.log (ξ₁ - A) := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun t : ℝ ↦ t⁻¹) ξ₁ (a := A) (b := ξ₁ - r)
      rw [show (ξ₁ - r) - ξ₁ = -r by ring] at h1
      rw [h1, integral_inv (fun h0 ↦ by
        rw [Set.uIcc_of_le (by linarith : A - ξ₁ ≤ -r)] at h0
        linarith [h0.2, hr]), Real.log_div (neg_ne_zero.mpr hr.ne') (by linarith : A - ξ₁ ≠ 0),
        Real.log_neg_eq_log, show A - ξ₁ = -(ξ₁ - A) by ring, Real.log_neg_eq_log]
    have hcast : (∫ x₁ in A..(ξ₁ - r), (1 : ℂ) / ((x₁ - ξ₁ : ℝ) : ℂ)) =
        ((∫ x₁ in A..(ξ₁ - r), (x₁ - ξ₁ : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x₁ _ ↦ by simp
    rw [hcast, hcomp]
  have hR : (∫ x₁ in (ξ₁ + r)..B, (1 : ℂ) / ((x₁ - ξ₁ : ℝ) : ℂ)) =
      ((Real.log (B - ξ₁) - Real.log r : ℝ) : ℂ) := by
    have hcomp : (∫ x₁ in (ξ₁ + r)..B, (x₁ - ξ₁ : ℝ)⁻¹) =
        Real.log (B - ξ₁) - Real.log r := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun t : ℝ ↦ t⁻¹) ξ₁ (a := ξ₁ + r) (b := B)
      rw [show (ξ₁ + r) - ξ₁ = r by ring] at h1
      rw [h1, integral_inv (fun h0 ↦ by
        rw [Set.uIcc_of_le (by linarith : r ≤ B - ξ₁)] at h0
        linarith [h0.1, hr]), Real.log_div (by linarith) hr.ne']
    have hcast : (∫ x₁ in (ξ₁ + r)..B, (1 : ℂ) / ((x₁ - ξ₁ : ℝ) : ℂ)) =
        ((∫ x₁ in (ξ₁ + r)..B, (x₁ - ξ₁ : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x₁ _ ↦ by simp
    rw [hcast, hcomp]
  rw [hL, hmid, hR] at hpv
  convert hpv using 1
  push_cast
  ring

private lemma continuous_secantV_prod {f' : ℝ → ℂ} {A B c d : ℝ} (hAB : A ≤ B)
    (hcd_AB : Set.Icc c d ⊆ Set.Icc A B) (hf'_cont : ContinuousOn f' (Set.Icc A B)) :
    Continuous (fun p : Set.Icc c d × Set.Icc A B ↦
      ∫ t in (0 : ℝ)..1, f' ((1 - t) * (p.1 : ℝ) + t * (p.2 : ℝ))) := by
  obtain ⟨zf, _, hzf⟩ := isCompact_Icc.exists_isMaxOn ⟨A, Set.left_mem_Icc.mpr hAB⟩ hf'_cont.norm
  set Mf := max ‖f' zf‖ 0
  let F : Set.Icc c d × Set.Icc A B → ℝ → ℂ :=
    fun p t ↦ f' ((1 - t) * (p.1 : ℝ) + t * (p.2 : ℝ))
  refine intervalIntegral.continuous_of_dominated_interval (F := F) (bound := fun _ ↦ Mf)
    (a := 0) (b := 1) ?_ ?_ intervalIntegrable_const ?_
  · intro p
    have hmap : ContinuousOn (fun t : ℝ ↦ (1 - t) * (p.1 : ℝ) + t * (p.2 : ℝ)) (Set.Icc 0 1) := by
      fun_prop
    have hc : ContinuousOn (F p) (Set.Icc 0 1) :=
      hf'_cont.comp hmap fun t ht ↦ ⟨by nlinarith [(hcd_AB p.1.2).1, p.2.2.1, ht.1, ht.2],
        by nlinarith [(hcd_AB p.1.2).2, p.2.2.2, ht.1, ht.2]⟩
    rw [Set.uIoc_of_le zero_le_one]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro p
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hm : (1 - t) * (p.1 : ℝ) + t * (p.2 : ℝ) ∈ Set.Icc A B :=
      ⟨by nlinarith [(hcd_AB p.1.2).1, p.2.2.1, ht.1, ht.2],
        by nlinarith [(hcd_AB p.1.2).2, p.2.2.2, ht.1, ht.2]⟩
    exact (isMaxOn_iff.mp hzf _ hm).trans (le_max_left _ _)
  · filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmap : Continuous (fun p : Set.Icc c d × Set.Icc A B ↦
        (1 - t) * (p.1 : ℝ) + t * (p.2 : ℝ)) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).add
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
    exact hf'_cont.comp_continuous hmap fun p ↦
      ⟨by nlinarith [(hcd_AB p.1.2).1, p.2.2.1, ht.1, ht.2],
        by nlinarith [(hcd_AB p.1.2).2, p.2.2.2, ht.1, ht.2]⟩

private lemma hasCauchyPV_kernelV_split {γ_target γ_src : ℝ → ℝ} {a₁ b₁ A B ξ₁ η₁ : ℝ}
    (haA : a₁ ≤ A) (hAξ : A < ξ₁) (hξB : ξ₁ < B) (hBb : B ≤ b₁)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hη₁ : η₁ ∈ Set.Icc a₁ b₁)
    (hdiff : ∀ x ∈ Set.Icc A B, DifferentiableAt ℝ γ_target x)
    (hderiv_cont : ContinuousOn (deriv γ_target) (Set.Icc A B))
    (havoid : ∀ x ∈ Set.Icc A B, x ≠ η₁) :
    let f := fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁
    let f' := fun x₁ : ℝ ↦ -(Complex.I + ((deriv γ_target x₁ : ℝ) : ℂ)) *
      fundamentalKernelDeriv2C (⟨η₁, γ_src η₁⟩ - ⟨x₁, γ_target x₁⟩)
    let sec := fun x₁ : ℝ ↦ ∫ t in (0 : ℝ)..1, f' ((1 - t) * ξ₁ + t * x₁)
    HasCauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      ((∫ x₁ in a₁..A, f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) +
        (∫ x₁ in A..B, sec x₁) +
        f ξ₁ * ((Real.log (B - ξ₁) - Real.log (ξ₁ - A) : ℝ) : ℂ) +
        (∫ x₁ in B..b₁, f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))) := by
  intro f f' sec
  have hab : a₁ ≤ b₁ := by linarith
  have hAB : A ≤ B := by linarith
  have hξ_AB : ξ₁ ∈ Set.Icc A B := ⟨hAξ.le, hξB.le⟩
  have hsub_AB : Set.Icc A B ⊆ Set.Icc a₁ b₁ := Set.Icc_subset_Icc haA hBb
  have hf_int := integrableOn_kernelV hab hgt_cont hgs_cont hη₁
  have hinv_L : ContinuousOn (fun x₁ : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) (Set.Icc a₁ A) :=
    ContinuousOn.inv₀
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
      fun x₁ hx₁ h0 ↦ by have := Complex.ofReal_eq_zero.mp h0; linarith [hx₁.2, hAξ]
  have hinv_R : ContinuousOn (fun x₁ : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) (Set.Icc B b₁) :=
    ContinuousOn.inv₀
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
      fun x₁ hx₁ h0 ↦ by have := Complex.ofReal_eq_zero.mp h0; linarith [hx₁.1, hξB]
  have hi_L_Icc : IntegrableOn (fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) (Set.Icc a₁ A) := by
    have hm := (hf_int.mono_set (Set.Icc_subset_Icc le_rfl (by linarith))).mul_continuousOn
      hinv_L isCompact_Icc
    refine hm.congr_fun (fun x₁ _ ↦ ?_) measurableSet_Icc
    dsimp only [f]; rw [div_eq_mul_inv]
  have hi_R_Icc : IntegrableOn (fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) (Set.Icc B b₁) := by
    have hm := (hf_int.mono_set (Set.Icc_subset_Icc (by linarith) le_rfl)).mul_continuousOn
      hinv_R isCompact_Icc
    refine hm.congr_fun (fun x₁ _ ↦ ?_) measurableSet_Icc
    dsimp only [f]; rw [div_eq_mul_inv]
  have hi_L : Integrable ((Set.Ico a₁ A).indicator fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) :=
    (hi_L_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have hi_R : Integrable ((Set.Ioc B b₁).indicator fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) :=
    (hi_R_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hpv_L : HasCauchyPV ((Set.Ico a₁ A).indicator fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      ξ₁ (∫ x₁ in a₁..A, f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) := by
    have h := HasCauchyPV.of_integrable hi_L ξ₁
    rwa [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le haA] at h
  have hpv_R : HasCauchyPV ((Set.Ioc B b₁).indicator fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      ξ₁ (∫ x₁ in B..b₁, f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) := by
    have h := HasCauchyPV.of_integrable hi_R ξ₁
    rwa [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hBb] at h
  have hf'_cont : ContinuousOn f' (Set.Icc A B) := by
    have hmap : ContinuousOn (fun x₁ : ℝ ↦ (⟨x₁, γ_target x₁⟩ : ℂ)) (Set.Icc A B) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk (hgt_cont.mono hsub_AB))
    have hK : ContinuousOn (fun x₁ : ℝ ↦
        fundamentalKernelDeriv2C (⟨η₁, γ_src η₁⟩ - ⟨x₁, γ_target x₁⟩)) (Set.Icc A B) := by
      have hne : ∀ x₁ ∈ Set.Icc A B, (⟨η₁, γ_src η₁⟩ - ⟨x₁, γ_target x₁⟩ : ℂ) ≠ 0 :=
        fun x₁ hx₁ h0 ↦ havoid x₁ hx₁ (sub_eq_zero.mp (by simpa using congrArg Complex.re h0)).symm
      exact ((continuousOn_fundamentalKernelDeriv2C_sub 0).comp
        (continuousOn_const.sub hmap) fun x₁ hx₁ ↦ by simpa using hne x₁ hx₁).congr
        fun x₁ _ ↦ by simp
    exact (continuousOn_const.add
      (Complex.continuous_ofReal.comp_continuousOn hderiv_cont)).neg.mul hK
  have hsec_eq : ∀ x₁ ∈ Set.Icc A B, x₁ ≠ ξ₁ →
      sec x₁ = (f x₁ - f ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    intro x₁ hx₁ hx_ne
    have hseg_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (1 - t) * ξ₁ + t * x₁ ∈ Set.Icc A B := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ⟨by nlinarith [hξ_AB.1, hx₁.1, ht.1, ht.2], by nlinarith [hξ_AB.2, hx₁.2, ht.1, ht.2]⟩
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ f ((1 - τ) * ξ₁ + τ * x₁))
          (((x₁ - ξ₁ : ℝ) : ℂ) * f' ((1 - t) * ξ₁ + t * x₁)) t := by
      intro t ht
      have hm := hseg_mem t ht
      have hlin : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * ξ₁ + τ * x₁) (x₁ - ξ₁) t := by
        refine ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const ξ₁).add
          ((hasDerivAt_id t).mul_const x₁)).congr_deriv ?_
        ring
      have hf_at := hasDerivAt_kernelV (γ_src := γ_src) (havoid _ hm) (hdiff _ hm)
      refine (hf_at.hasFDerivAt.comp_hasDerivAt t hlin).congr_deriv ?_
      simp [f', Complex.real_smul, mul_comm]
    have hii : IntervalIntegrable
        (fun t : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ) * f' ((1 - t) * ξ₁ + t * x₁)) volume 0 1 := by
      have hmap : ContinuousOn (fun t : ℝ ↦ (1 - t) * ξ₁ + t * x₁) (Set.Icc 0 1) := by fun_prop
      have hc : ContinuousOn (fun t : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ) * f' ((1 - t) * ξ₁ + t * x₁))
          (Set.Icc 0 1) :=
        continuousOn_const.mul (hf'_cont.comp hmap fun t ht ↦ hseg_mem t (by
          rwa [Set.uIcc_of_le zero_le_one]))
      exact hc.intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii
    simp only [sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero] at hftc
    rw [intervalIntegral.integral_const_mul, mul_comm] at hftc
    have hneC : ((x₁ - ξ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx_ne)
    exact eq_div_of_mul_eq hneC hftc
  have hsec_cont : ContinuousOn sec (Set.Icc A B) := by
    have hprod := continuous_secantV_prod hAB Subset.rfl hf'_cont
    exact continuousOn_iff_continuous_domRestrict.mpr
      (hprod.comp (continuous_const.prodMk continuous_id) : Continuous (fun x₁ : Set.Icc A B ↦
        ∫ t in (0 : ℝ)..1, f' ((1 - t) * (⟨ξ₁, hξ_AB⟩ : Set.Icc A B).1 + t * (x₁ : ℝ))))
  have hi_sec : Integrable ((Set.Icc A B).indicator sec) :=
    hsec_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hpv_sec : HasCauchyPV ((Set.Icc A B).indicator sec) ξ₁ (∫ x₁ in A..B, sec x₁) := by
    have h := HasCauchyPV.of_integrable hi_sec ξ₁
    rwa [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hAB] at h
  have hpv_c : HasCauchyPV ((Set.Icc A B).indicator fun x₁ : ℝ ↦ f ξ₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (f ξ₁ * ((Real.log (B - ξ₁) - Real.log (ξ₁ - A) : ℝ) : ℂ)) := by
    refine (HasCauchyPV.const_mul (f ξ₁) (cauchyPV_indicator_one_div_sub hAξ hξB)).congr_ae ?_
    filter_upwards with x₁
    by_cases hx : x₁ ∈ Set.Icc A B <;> simp [Set.indicator, hx, div_eq_mul_inv]
  have hint_c : ∀ᶠ η in 𝓝[>] 0, IntegrableOn
      ((Set.Icc A B).indicator fun x₁ : ℝ ↦ f ξ₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      {x₁ : ℝ | η < |ξ₁ - x₁|} := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet]
    set S := Set.Icc A B ∩ {x₁ : ℝ | η < |ξ₁ - x₁|}
    have hfin : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top⟩
    have hmeas : AEStronglyMeasurable (fun x₁ : ℝ ↦ f ξ₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
        (volume.restrict S) :=
      (measurable_const.div (Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
    refine Integrable.of_bound hmeas (‖f ξ₁‖ / η) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.inter
      (isOpen_lt continuous_const (continuous_abs.comp
        (continuous_const.sub continuous_id))).measurableSet)] with x₁ hx₁
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm x₁ ξ₁]
    exact div_le_div₀ (norm_nonneg _) le_rfl hη hx₁.2.le
  have hpv_mid : HasCauchyPV ((Set.Icc A B).indicator fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      ((∫ x₁ in A..B, sec x₁) + f ξ₁ * ((Real.log (B - ξ₁) - Real.log (ξ₁ - A) : ℝ) : ℂ)) := by
    refine (hpv_sec.add hpv_c (Eventually.of_forall fun _ ↦ hi_sec.integrableOn)
      hint_c).congr_of_eventuallyEq fun x₁ hx₁ ↦ ?_
    by_cases hx : x₁ ∈ Set.Icc A B
    · simp only [Set.indicator_of_mem hx]
      rw [hsec_eq x₁ hx hx₁]
      ring
    · simp [Set.indicator_of_notMem hx]
  have hint_mid : ∀ᶠ η in 𝓝[>] 0, IntegrableOn
      ((Set.Icc A B).indicator fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      {x₁ : ℝ | η < |ξ₁ - x₁|} := by
    have h_ae : ∀ᶠ η in 𝓝[>] (0 : ℝ),
        (fun x₁ ↦ ((Set.Icc A B).indicator sec x₁ +
          (Set.Icc A B).indicator (fun x₁ ↦ f ξ₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) x₁)) =ᵐ[volume.restrict
          {x₁ : ℝ | η < |ξ₁ - x₁|}]
        (Set.Icc A B).indicator fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      filter_upwards [ae_restrict_mem (isOpen_lt continuous_const (continuous_abs.comp
        (continuous_const.sub continuous_id))).measurableSet] with x₁ hx₁
      have hx_ne : x₁ ≠ ξ₁ := fun h0 ↦ by simp [h0] at hx₁; linarith
      by_cases hx : x₁ ∈ Set.Icc A B
      · simp only [Set.indicator_of_mem hx, hsec_eq x₁ hx hx_ne]; ring
      · simp [Set.indicator_of_notMem hx]
    filter_upwards [hint_c, h_ae] with η h1 h2
    exact (hi_sec.integrableOn.add h1).congr h2
  have hint_LR : ∀ᶠ η in 𝓝[>] 0, IntegrableOn (fun x₁ ↦
      (Set.Ico a₁ A).indicator (fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) x₁ +
      (Set.Icc A B).indicator (fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) x₁)
      {x₁ : ℝ | η < |ξ₁ - x₁|} := by
    filter_upwards [hint_mid] with η hmid
    exact hi_L.integrableOn.add hmid
  have hpv_tot := (hpv_L.add hpv_mid (Eventually.of_forall fun _ ↦ hi_L.integrableOn) hint_mid).add
    hpv_R hint_LR (Eventually.of_forall fun _ ↦ hi_R.integrableOn)
  rw [← add_assoc (∫ x₁ in a₁..A, f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))] at hpv_tot
  refine hpv_tot.congr_ae (ae_of_all _ fun x₁ ↦ ?_)
  by_cases h1 : x₁ < A
  · by_cases ha1 : a₁ ≤ x₁
    · have m1 : x₁ ∈ Set.Ico a₁ A := ⟨ha1, h1⟩
      have m2 : x₁ ∉ Set.Icc A B := fun h ↦ by linarith [h.1]
      have m3 : x₁ ∉ Set.Ioc B b₁ := fun h ↦ by linarith [h.1, hAB]
      have m0 : x₁ ∈ Set.Icc a₁ b₁ := ⟨ha1, by linarith⟩
      simp [m1, m2, m3, m0]
    · have m1 : x₁ ∉ Set.Ico a₁ A := fun h ↦ ha1 h.1
      have m2 : x₁ ∉ Set.Icc A B := fun h ↦ ha1 (haA.trans h.1)
      have m3 : x₁ ∉ Set.Ioc B b₁ := fun h ↦ ha1 (by linarith [h.1])
      have m0 : x₁ ∉ Set.Icc a₁ b₁ := fun h ↦ ha1 h.1
      simp [m1, m2, m3, m0]
  · have hgeA : A ≤ x₁ := not_lt.mp h1
    by_cases h2 : x₁ ≤ B
    · have m1 : x₁ ∉ Set.Ico a₁ A := fun h ↦ by linarith [h.2]
      have m2 : x₁ ∈ Set.Icc A B := ⟨hgeA, h2⟩
      have m3 : x₁ ∉ Set.Ioc B b₁ := fun h ↦ by linarith [h.1]
      have m0 : x₁ ∈ Set.Icc a₁ b₁ := ⟨haA.trans hgeA, h2.trans hBb⟩
      simp [m1, m2, m3, m0]
    · have hgtB : B < x₁ := not_le.mp h2
      by_cases hb1 : x₁ ≤ b₁
      · have m1 : x₁ ∉ Set.Ico a₁ A := fun h ↦ by linarith [h.2, hAB]
        have m2 : x₁ ∉ Set.Icc A B := fun h ↦ by linarith [h.2]
        have m3 : x₁ ∈ Set.Ioc B b₁ := ⟨hgtB, hb1⟩
        have m0 : x₁ ∈ Set.Icc a₁ b₁ := ⟨by linarith, hb1⟩
        simp [m1, m2, m3, m0]
      · have m1 : x₁ ∉ Set.Ico a₁ A := fun h ↦ by linarith [h.2, hAB]
        have m2 : x₁ ∉ Set.Icc A B := fun h ↦ by linarith [h.2]
        have m3 : x₁ ∉ Set.Ioc B b₁ := fun h ↦ hb1 h.2
        have m0 : x₁ ∉ Set.Icc a₁ b₁ := fun h ↦ hb1 h.2
        simp [m1, m2, m3, m0]

/-- Existence of the Cauchy principal value `kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁` for every
interior `ξ₁ ∈ (a₁, b₁)` and `η₁ ∈ [a₁, b₁]` away from `ξ₁`. -/
theorem hasCauchyPV_kernelV {γ_target γ_src : ℝ → ℝ} {a₁ b₁ ξ₁ η₁ α : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁) (hη₁ : η₁ ∈ Set.Icc a₁ b₁) (hη_ne : η₁ ≠ ξ₁) (hα : 0 < α)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hgt_h : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ C ≥ (0 : ℝ), ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
      |deriv γ_target x - deriv γ_target y| ≤ C * |x - y| ^ α) :
    HasCauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
      kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁) := by
  set δ₀ := min (min (ξ₁ - a₁) (b₁ - ξ₁)) |η₁ - ξ₁| / 4
  have hδ₀ : 0 < δ₀ := lt_min (lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2))
    (abs_pos.mpr (sub_ne_zero.mpr hη_ne)) |> (div_pos · (by norm_num))
  set A := ξ₁ - 2 * δ₀
  set B := ξ₁ + 2 * δ₀
  have hδ_le1 : δ₀ ≤ (ξ₁ - a₁) / 4 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_le2 : δ₀ ≤ (b₁ - ξ₁) / 4 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hδ_le3 : δ₀ ≤ |η₁ - ξ₁| / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have haA : a₁ < A := by dsimp [A]; linarith
  have hBb : B < b₁ := by dsimp [B]; linarith
  have hsub_Ioo : Set.Icc A B ⊆ Set.Ioo a₁ b₁ := fun x hx ↦ ⟨haA.trans_le hx.1, hx.2.trans_lt hBb⟩
  have hderiv_cont : ContinuousOn (deriv γ_target) (Set.Icc A B) :=
    (continuousOn_deriv_of_holder hα hgt_h).mono hsub_Ioo
  have havoid : ∀ x ∈ Set.Icc A B, x ≠ η₁ := fun x hx heq ↦ by
    subst heq
    have h1 : |x - ξ₁| ≤ 2 * δ₀ := abs_sub_le_iff.mpr ⟨by dsimp [B] at hx; linarith [hx.2],
      by dsimp [A] at hx; linarith [hx.1]⟩
    linarith
  have hpv := hasCauchyPV_kernelV_split (ξ₁ := ξ₁) haA.le (by dsimp [A]; linarith)
    (by dsimp [B]; linarith) hBb.le hgt_cont hgs_cont hη₁
    (fun x hx ↦ hgt_diff x (hsub_Ioo hx)) hderiv_cont havoid
  rw [kernelVPV_def, show cauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
      kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ = _ from hpv.cauchyPV_eq]
  exact hpv

/-- Continuity of `ξ₁ ↦ kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁` at every interior `ξ₀ ∈ (a₁, b₁)`
away from `η₁`. -/
theorem continuousAt_kernelVPV {γ_target γ_src : ℝ → ℝ} {a₁ b₁ ξ₀ η₁ α : ℝ}
    (hξ₀ : ξ₀ ∈ Set.Ioo a₁ b₁) (hη₁ : η₁ ∈ Set.Icc a₁ b₁) (hη_ne : η₁ ≠ ξ₀) (hα : 0 < α)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hgt_h : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ C ≥ (0 : ℝ), ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
      |deriv γ_target x - deriv γ_target y| ≤ C * |x - y| ^ α) :
    ContinuousAt (fun ξ₁ : ℝ ↦ kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁) ξ₀ := by
  set δ₀ := min (min (ξ₀ - a₁) (b₁ - ξ₀)) |η₁ - ξ₀| / 4
  have hδ₀ : 0 < δ₀ := lt_min (lt_min (sub_pos.mpr hξ₀.1) (sub_pos.mpr hξ₀.2))
    (abs_pos.mpr (sub_ne_zero.mpr hη_ne)) |> (div_pos · (by norm_num))
  set A := ξ₀ - 2 * δ₀
  set B := ξ₀ + 2 * δ₀
  set c := ξ₀ - δ₀
  set d := ξ₀ + δ₀
  have hδ_le1 : δ₀ ≤ (ξ₀ - a₁) / 4 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_le2 : δ₀ ≤ (b₁ - ξ₀) / 4 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hδ_le3 : δ₀ ≤ |η₁ - ξ₀| / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have haA : a₁ < A := by dsimp [A]; linarith
  have hBb : B < b₁ := by dsimp [B]; linarith
  have hsub_Ioo : Set.Icc A B ⊆ Set.Ioo a₁ b₁ := fun x hx ↦ ⟨haA.trans_le hx.1, hx.2.trans_lt hBb⟩
  have hsub_AB : Set.Icc A B ⊆ Set.Icc a₁ b₁ := hsub_Ioo.trans Set.Ioo_subset_Icc_self
  have hderiv_cont : ContinuousOn (deriv γ_target) (Set.Icc A B) :=
    (continuousOn_deriv_of_holder hα hgt_h).mono hsub_Ioo
  have havoid : ∀ x ∈ Set.Icc A B, x ≠ η₁ := fun x hx heq ↦ by
    subst heq
    have h1 : |x - ξ₀| ≤ 2 * δ₀ := abs_sub_le_iff.mpr ⟨by dsimp [B] at hx; linarith [hx.2],
      by dsimp [A] at hx; linarith [hx.1]⟩
    linarith
  let f : ℝ → ℂ := fun x₁ ↦ kernelV γ_target γ_src η₁ x₁
  let f' : ℝ → ℂ := fun x₁ ↦ -(Complex.I + ((deriv γ_target x₁ : ℝ) : ℂ)) *
    fundamentalKernelDeriv2C (⟨η₁, γ_src η₁⟩ - ⟨x₁, γ_target x₁⟩)
  have hf'_cont : ContinuousOn f' (Set.Icc A B) := by
    have hmap : ContinuousOn (fun x₁ : ℝ ↦ (⟨x₁, γ_target x₁⟩ : ℂ)) (Set.Icc A B) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk (hgt_cont.mono hsub_AB))
    have hK : ContinuousOn (fun x₁ : ℝ ↦
        fundamentalKernelDeriv2C (⟨η₁, γ_src η₁⟩ - ⟨x₁, γ_target x₁⟩)) (Set.Icc A B) := by
      have hne : ∀ x₁ ∈ Set.Icc A B, (⟨η₁, γ_src η₁⟩ - ⟨x₁, γ_target x₁⟩ : ℂ) ≠ 0 :=
        fun x₁ hx₁ h0 ↦ havoid x₁ hx₁ (sub_eq_zero.mp (by simpa using congrArg Complex.re h0)).symm
      exact ((continuousOn_fundamentalKernelDeriv2C_sub 0).comp
        (continuousOn_const.sub hmap) fun x₁ hx₁ ↦ by simpa using hne x₁ hx₁).congr
        fun x₁ _ ↦ by simp
    exact (continuousOn_const.add
      (Complex.continuous_ofReal.comp_continuousOn hderiv_cont)).neg.mul hK
  have hcd_AB : Set.Icc c d ⊆ Set.Icc A B := Set.Icc_subset_Icc (by dsimp [c, A]; linarith)
    (by dsimp [d, B]; linarith)
  have hcd_le : c ≤ d := by dsimp [c, d]; linarith
  have hξ₀_cd : ξ₀ ∈ Set.Icc c d := ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
  have hf_int := integrableOn_kernelV (by linarith : a₁ ≤ b₁) hgt_cont hgs_cont hη₁
  have hc_L : ContinuousOn (fun ξ₁ : ℝ ↦ ∫ x₁ in a₁..A, f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      (Set.Icc c d) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun x₁ ↦ ‖f x₁‖ / δ₀) (a := a₁) (b := A) ?_ ?_ ?_ ?_
    · intro ξ₁
      have hm_f : AEStronglyMeasurable f (volume.restrict (Set.Ioc a₁ A)) :=
        (hf_int.mono_set (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc le_rfl (by linarith)))).aestronglyMeasurable
      have hm_inv : AEStronglyMeasurable (fun x₁ : ℝ ↦ ((x₁ - (ξ₁ : ℝ) : ℝ) : ℂ)⁻¹)
          (volume.restrict (Set.Ioc a₁ A)) :=
        (Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const)).measurable.inv.aestronglyMeasurable
      rw [Set.uIoc_of_le haA.le]
      exact (hm_f.mul hm_inv).congr (.of_forall fun x₁ ↦ by simp [div_eq_mul_inv])
    · intro ξ₁
      filter_upwards with x₁ hx₁
      rw [Set.uIoc_of_le haA.le] at hx₁
      have hden : δ₀ ≤ |x₁ - (ξ₁ : ℝ)| := by
        have h1 : (x₁ : ℝ) ≤ A := hx₁.2
        have h2 : c ≤ (ξ₁ : ℝ) := ξ₁.2.1
        rw [abs_of_neg (by dsimp [A, c] at h1 h2 ⊢; linarith)]
        dsimp [A, c] at h1 h2 ⊢; linarith
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div₀ (norm_nonneg _) le_rfl hδ₀ hden
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haA.le]
      exact ((hf_int.mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc le_rfl (by linarith)))).norm).div_const δ₀
    · filter_upwards with x₁ hx₁
      rw [Set.uIoc_of_le haA.le] at hx₁
      refine continuous_const.div
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)) fun ξ₁ ↦ ?_
      have h1 : x₁ ≤ A := hx₁.2
      have h2 : c ≤ (ξ₁ : ℝ) := ξ₁.2.1
      exact Complex.ofReal_ne_zero.mpr (by dsimp [A, c] at h1 h2 ⊢; linarith)
  have hc_R : ContinuousOn (fun ξ₁ : ℝ ↦ ∫ x₁ in B..b₁, f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      (Set.Icc c d) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun x₁ ↦ ‖f x₁‖ / δ₀) (a := B) (b := b₁) ?_ ?_ ?_ ?_
    · intro ξ₁
      have hm_f : AEStronglyMeasurable f (volume.restrict (Set.Ioc B b₁)) :=
        (hf_int.mono_set (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc (by linarith) le_rfl))).aestronglyMeasurable
      have hm_inv : AEStronglyMeasurable (fun x₁ : ℝ ↦ ((x₁ - (ξ₁ : ℝ) : ℝ) : ℂ)⁻¹)
          (volume.restrict (Set.Ioc B b₁)) :=
        (Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const)).measurable.inv.aestronglyMeasurable
      rw [Set.uIoc_of_le hBb.le]
      exact (hm_f.mul hm_inv).congr (.of_forall fun x₁ ↦ by simp [div_eq_mul_inv])
    · intro ξ₁
      filter_upwards with x₁ hx₁
      rw [Set.uIoc_of_le hBb.le] at hx₁
      have hden : δ₀ ≤ |x₁ - (ξ₁ : ℝ)| := by
        have h1 : B < x₁ := hx₁.1
        have h2 : (ξ₁ : ℝ) ≤ d := ξ₁.2.2
        rw [abs_of_pos (by dsimp [B, d] at h1 h2 ⊢; linarith)]
        dsimp [B, d] at h1 h2 ⊢; linarith
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div₀ (norm_nonneg _) le_rfl hδ₀ hden
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hBb.le]
      exact ((hf_int.mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc (by linarith) le_rfl))).norm).div_const δ₀
    · filter_upwards with x₁ hx₁
      rw [Set.uIoc_of_le hBb.le] at hx₁
      refine continuous_const.div
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)) fun ξ₁ ↦ ?_
      have h1 : B < x₁ := hx₁.1
      have h2 : (ξ₁ : ℝ) ≤ d := ξ₁.2.2
      exact Complex.ofReal_ne_zero.mpr (by dsimp [B, d] at h1 h2 ⊢; linarith)
  have hc_mid : ContinuousOn (fun ξ₁ : ℝ ↦
      ∫ x₁ in A..B, ∫ t in (0 : ℝ)..1, f' ((1 - t) * ξ₁ + t * x₁)) (Set.Icc c d) := by
    have hAB : A ≤ B := by dsimp [A, B]; linarith
    have hprod := continuous_secantV_prod hAB hcd_AB hf'_cont
    obtain ⟨zf, _, hzf⟩ := isCompact_Icc.exists_isMaxOn ⟨ξ₀, hcd_AB hξ₀_cd⟩ hf'_cont.norm
    set Mf := max ‖f' zf‖ 0
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ Mf)
      (a := A) (b := B) ?_ ?_ intervalIntegrable_const ?_
    · intro ξ₁
      have hsec_x : ContinuousOn
          (fun x₁ : ℝ ↦ ∫ t in (0 : ℝ)..1, f' ((1 - t) * (ξ₁ : ℝ) + t * x₁)) (Set.Icc A B) :=
        continuousOn_iff_continuous_domRestrict.mpr
          (hprod.comp (continuous_const.prodMk continuous_id))
      rw [Set.uIoc_of_le hAB]
      exact (hsec_x.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro ξ₁
      filter_upwards with x₁ hx₁
      rw [Set.uIoc_of_le hAB] at hx₁
      have hx₁_AB : x₁ ∈ Set.Icc A B := Set.Ioc_subset_Icc_self hx₁
      calc ‖∫ t in (0 : ℝ)..1, f' ((1 - t) * (ξ₁ : ℝ) + t * x₁)‖
          ≤ Mf * |1 - (0 : ℝ)| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
            rw [Set.uIoc_of_le zero_le_one] at ht
            have hm : (1 - t) * (ξ₁ : ℝ) + t * x₁ ∈ Set.Icc A B :=
              ⟨by nlinarith [(hcd_AB ξ₁.2).1, hx₁_AB.1, ht.1, ht.2],
                by nlinarith [(hcd_AB ξ₁.2).2, hx₁_AB.2, ht.1, ht.2]⟩
            exact (isMaxOn_iff.mp hzf _ hm).trans (le_max_left _ _)
        _ = Mf := by simp
    · filter_upwards with x₁ hx₁
      rw [Set.uIoc_of_le hAB] at hx₁
      exact hprod.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : Set.Icc c d ↦
        (⟨x₁, Set.Ioc_subset_Icc_self hx₁⟩ : Set.Icc A B)))
  have hc_log : ContinuousOn (fun ξ₁ : ℝ ↦
      f ξ₁ * ((Real.log (B - ξ₁) - Real.log (ξ₁ - A) : ℝ) : ℂ)) (Set.Icc c d) := by
    have hf_cont : ContinuousOn f (Set.Icc c d) := fun ξ₁ hξ₁ ↦
      (hasDerivAt_kernelV (havoid ξ₁ (hcd_AB hξ₁)) (hgt_diff ξ₁ (hsub_Ioo (hcd_AB hξ₁))))
        |>.continuousAt.continuousWithinAt
    have hlog1 : ContinuousOn (fun ξ₁ : ℝ ↦ Real.log (B - ξ₁)) (Set.Icc c d) :=
      ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun ξ₁ hξ₁ ↦
        by dsimp [B, d] at hξ₁ ⊢; linarith [hξ₁.2]
    have hlog2 : ContinuousOn (fun ξ₁ : ℝ ↦ Real.log (ξ₁ - A)) (Set.Icc c d) :=
      ContinuousOn.log (continuous_id.sub continuous_const).continuousOn fun ξ₁ hξ₁ ↦
        by dsimp [A, c] at hξ₁ ⊢; linarith [hξ₁.1]
    exact hf_cont.mul (Complex.continuous_ofReal.comp_continuousOn (hlog1.sub hlog2))
  have hc_sum := ((hc_L.add hc_mid).add hc_log).add hc_R
  have hcongr : Set.EqOn (fun ξ₁ : ℝ ↦ kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁)
      (fun ξ₁ : ℝ ↦ (∫ x₁ in a₁..A, f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) +
        (∫ x₁ in A..B, ∫ t in (0 : ℝ)..1, f' ((1 - t) * ξ₁ + t * x₁)) +
        f ξ₁ * ((Real.log (B - ξ₁) - Real.log (ξ₁ - A) : ℝ) : ℂ) +
        (∫ x₁ in B..b₁, f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))) (Set.Icc c d) := by
    intro ξ₁ hξ₁
    have hAξ : A < ξ₁ := by dsimp [A, c] at hξ₁ ⊢; linarith [hξ₁.1]
    have hξB : ξ₁ < B := by dsimp [B, d] at hξ₁ ⊢; linarith [hξ₁.2]
    exact (hasCauchyPV_kernelV_split haA.le hAξ hξB hBb.le hgt_cont hgs_cont hη₁
      (fun x hx ↦ hgt_diff x (hsub_Ioo hx)) hderiv_cont havoid).cauchyPV_eq
  exact (hc_sum.congr hcongr ξ₀ hξ₀_cd).continuousAt
    (Icc_mem_nhds (by dsimp [c]; linarith) (by dsimp [d]; linarith))

end Papers.arxiv_0807_1697

end
