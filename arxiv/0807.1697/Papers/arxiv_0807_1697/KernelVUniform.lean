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
public import Papers.arxiv_0807_1697.KernelVBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Papers.arxiv_0807_1697.FundamentalSolution
import Papers.arxiv_0807_1697.GraphKernelBounds
import Papers.arxiv_0807_1697.KernelSplit
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Uniform Logarithmic Principal-Value Bounds for `kernelV`

Establishes the uniform-in-`(ξ₁, η₁, δ)` `O(1 + |log |η₁ - ξ₁||)` estimate for the truncated
Cauchy principal value `cauchyPVTrunc` of `x₁ ↦ kernelV γ_target γ_src η₁ x₁ / (x₁ - ξ₁)` and
its limit `kernelVPV` across every compact interior subinterval `[c, d] ⊂ (a₁, b₁)`.

## Main declarations

* `Papers.«arxiv-0807.1697».norm_cauchyPVTrunc_kernelV_le`
* `Papers.«arxiv-0807.1697».norm_kernelVPV_le`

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

private lemma measurableSet_annulus_V (ξ δ r : ℝ) :
    MeasurableSet {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r} :=
  ((isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet).inter
    ((isClosed_le (continuous_abs.comp (continuous_const.sub continuous_id)) continuous_const)
      |>.measurableSet)

private lemma measurableSet_outer_V (a₁ b₁ ξ δ r : ℝ) :
    MeasurableSet (Set.Icc a₁ b₁ ∩ {x : ℝ | δ < |ξ - x| ∧ r < |ξ - x|}) :=
  measurableSet_Icc.inter
    (((isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
      |>.measurableSet).inter
      ((isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
        |>.measurableSet))

private lemma isFiniteMeasure_annulus_V (ξ δ r : ℝ) :
    IsFiniteMeasure (volume.restrict {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r}) := by
  have hsub : {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r} ⊆ Set.Icc (ξ - r) (ξ + r) := fun x hx ↦ by
    have h := abs_sub_le_iff.mp hx.2; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact ⟨by rw [Measure.restrict_apply_univ]
            exact lt_of_le_of_lt (measure_mono hsub) measure_Icc_lt_top⟩

private lemma continuousOn_inv_sub_annulus_V (ξ δ r : ℝ) (hδ : 0 < δ) :
    ContinuousOn (fun x₁ : ℝ ↦ ((x₁ - ξ : ℝ) : ℂ)⁻¹)
      {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r} :=
  ContinuousOn.inv₀
    (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
    fun x₁ hx₁ h0 ↦ by
      have h0' : x₁ - ξ = 0 := Complex.ofReal_eq_zero.mp h0
      have hx1 := hx₁.1
      rw [sub_eq_zero.mp h0', sub_self, abs_zero] at hx1
      linarith

private lemma integral_const_div_sub_annulus_zero (ξ δ r : ℝ) (hδ : 0 < δ) (c : ℂ) :
    IntegrableOn (fun x : ℝ ↦ c / ((x - ξ : ℝ) : ℂ)) {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r} ∧
      ∫ x in {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r}, c / ((x - ξ : ℝ) : ℂ) = 0 := by
  set S : Set ℝ := {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r}
  have hS_meas : MeasurableSet S := measurableSet_annulus_V ξ δ r
  have hS_sub : S ⊆ Set.Icc (ξ - r) (ξ + r) := fun x hx ↦ by
    have h := abs_sub_le_iff.mp hx.2; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hS_sub) measure_Icc_lt_top⟩
  have hreal_int : IntegrableOn (fun x : ℝ ↦ 1 / (ξ - x)) S := by
    refine Integrable.of_bound
      ((measurable_const.div (measurable_const.sub measurable_id)).aestronglyMeasurable) (1 / δ) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    rw [Real.norm_eq_abs, one_div, one_div, abs_inv]
    exact inv_anti₀ hδ hx.1.le
  have hint : IntegrableOn (fun x : ℝ ↦ c / ((x - ξ : ℝ) : ℂ)) S := by
    refine Integrable.of_bound
      ((measurable_const.div (Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable) (‖c‖ / δ) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm x ξ]
    exact div_le_div₀ (norm_nonneg _) le_rfl hδ hx.1.le
  refine ⟨hint, ?_⟩
  have heq : (fun x : ℝ ↦ c / ((x - ξ : ℝ) : ℂ)) = fun x : ℝ ↦
      (-c) * (((1 / (ξ - x) : ℝ) : ℂ)) := by
    ext x
    by_cases hx : x = ξ
    · subst hx; simp
    · have h1 : (x : ℂ) - ξ ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hx)
      have h2 : (ξ : ℂ) - x ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm hx))
      push_cast
      field_simp [h1, h2]
      ring
  rw [heq, integral_const_mul]
  have hc_real : ∫ x in S, ((1 / (ξ - x) : ℝ) : ℂ) =
      ((∫ x in S, (1 / (ξ - x) : ℝ) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hreal_int
  rw [hc_real, integral_inv_sub_annulus ξ δ r, Complex.ofReal_zero, mul_zero]

private lemma arctan_div_eq_sign {y₁ y₂ : ℝ} (hy₂ : 0 < y₂) :
    Real.arctan (y₂ / y₁) = Real.sign y₁ * (Real.pi / 2) - Real.arctan (y₁ / y₂) := by
  rcases lt_trichotomy y₁ 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, neg_one_mul]
    have h := Real.arctan_div_add_arctan_div (div_pos hy₂ (neg_pos.mpr hneg))
    rw [div_neg, Real.arctan_neg, neg_div, Real.arctan_neg] at h
    linarith
  · simp
  · rw [Real.sign_of_pos hpos, one_mul]
    have h := Real.arctan_div_add_arctan_div (div_pos hy₂ hpos)
    linarith

private lemma abs_log_one_add_sq_sub_le (a b : ℝ) :
    |Real.log (1 + a ^ 2) - Real.log (1 + b ^ 2)| ≤ |a - b| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.log (1 + s ^ 2)) (2 * t / (1 + t ^ 2)) t :=
    fun t ↦ (((hasDerivAt_pow 2 t).const_add 1).log (by positivity)).congr_deriv (by ring)
  have hbd : ∀ t : ℝ, ‖deriv (fun s : ℝ ↦ Real.log (1 + s ^ 2)) t‖ ≤ (1 : ℝ) := fun t ↦ by
    rw [(hd t).deriv, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos,
      abs_of_pos (by positivity : 0 < 1 + t ^ 2), div_le_one (by positivity)]
    nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hd t).differentiableAt) (fun t _ ↦ hbd t) (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using hmv

private lemma abs_arctan_sub_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have hbd : ∀ t : ℝ, ‖deriv Real.arctan t‖ ≤ (1 : ℝ) := fun t ↦ by
    rw [Real.deriv_arctan, Real.norm_eq_abs, abs_div, abs_one,
      abs_of_pos (by positivity : 0 < 1 + t ^ 2), div_le_one (by positivity)]
    linarith [sq_nonneg t]
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ Real.differentiableAt_arctan t) (fun t _ ↦ hbd t) (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using hmv

private lemma abs_log_sub_le_of_le {A₀ u v : ℝ} (hA₀ : 0 < A₀) (hu : A₀ ≤ u) (hv : A₀ ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / A₀ := by
  have hbd : ∀ t ∈ Set.Ici A₀, ‖deriv Real.log t‖ ≤ A₀⁻¹ := fun t ht ↦ by
    rw [Real.deriv_log, Real.norm_eq_abs, abs_inv, abs_of_pos (hA₀.trans_le ht)]
    exact inv_anti₀ hA₀ ht
  have hmv := (convex_Ici A₀).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ Real.differentiableAt_log (hA₀.trans_le ht).ne') hbd hv hu
  simpa only [Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using hmv

private lemma continuousOn_of_holderOn {f : ℝ → ℝ} {s : Set ℝ} {C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α)
    (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ C * |x - y| ^ α) : ContinuousOn f s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨min 1 ((ε / (C + 1)) ^ α⁻¹),
    lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε (by linarith)) _), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hle1 : |y - x| ≤ (ε / (C + 1)) ^ α⁻¹ := hdist.le.trans (min_le_right _ _)
  have hpow : |y - x| ^ α ≤ ε / (C + 1) := by
    calc |y - x| ^ α ≤ ((ε / (C + 1)) ^ α⁻¹) ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) hle1 hα.le
      _ = ε / (C + 1) := by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne',
          Real.rpow_one]
  calc |f y - f x| ≤ C * |y - x| ^ α := hf y hy x hx
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hpow hC
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_right (lt_add_one C) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma integral_Icc_abs_sub_rpow_eq {ξ₁ r₁ α : ℝ} (hr₁ : 0 < r₁) (hα : 0 < α) :
    ∫ x₁ in Set.Icc (ξ₁ - r₁) (ξ₁ + r₁), |x₁ - ξ₁| ^ (α - 1) = 2 * r₁ ^ α / α := by
  have hint_pos : ∫ t in (0 : ℝ)..r₁, t ^ (α - 1) = r₁ ^ α / α := by
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      show α - 1 + 1 = α by ring]
  have hL : ∫ x₁ in (ξ₁ - r₁)..ξ₁, |x₁ - ξ₁| ^ (α - 1) = r₁ ^ α / α := by
    have hcongr : ∫ x₁ in (ξ₁ - r₁)..ξ₁, |x₁ - ξ₁| ^ (α - 1) =
        ∫ x₁ in (ξ₁ - r₁)..ξ₁, (ξ₁ - x₁) ^ (α - 1) :=
      intervalIntegral.integral_congr fun x₁ hx₁ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hx₁
        rw [abs_of_nonpos (sub_nonpos.mpr hx₁.2), neg_sub]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ (α - 1)) ξ₁
      (a := ξ₁ - r₁) (b := ξ₁)
    rw [sub_self, show ξ₁ - (ξ₁ - r₁) = r₁ by ring] at hcomp
    rw [hcongr, hcomp, hint_pos]
  have hR : ∫ x₁ in ξ₁..(ξ₁ + r₁), |x₁ - ξ₁| ^ (α - 1) = r₁ ^ α / α := by
    have hcongr : ∫ x₁ in ξ₁..(ξ₁ + r₁), |x₁ - ξ₁| ^ (α - 1) =
        ∫ x₁ in ξ₁..(ξ₁ + r₁), (x₁ - ξ₁) ^ (α - 1) :=
      intervalIntegral.integral_congr fun x₁ hx₁ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hx₁
        rw [abs_of_nonneg (sub_nonneg.mpr hx₁.1)]
    have hcomp := intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ (α - 1)) ξ₁
      (a := ξ₁) (b := ξ₁ + r₁)
    rw [sub_self, show (ξ₁ + r₁) - ξ₁ = r₁ by ring] at hcomp
    rw [hcongr, hcomp, hint_pos]
  have hii_L : IntervalIntegrable (fun x₁ : ℝ ↦ |x₁ - ξ₁| ^ (α - 1)) volume (ξ₁ - r₁) ξ₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
      (integrableOn_rpow_abs_sub (by linarith) hα)
  have hii_R : IntervalIntegrable (fun x₁ : ℝ ↦ |x₁ - ξ₁| ^ (α - 1)) volume ξ₁ (ξ₁ + r₁) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
      (integrableOn_rpow_abs_sub (by linarith) hα)
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : ξ₁ - r₁ ≤ ξ₁ + r₁),
    ← intervalIntegral.integral_add_adjacent_intervals hii_L hii_R, hL, hR]
  · ring

private lemma inner_far_eta_le {γ_target γ_src : ℝ → ℝ} {a₁ b₁ c' d' ξ₁ η₁ δ r₁ Mt : ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hac' : a₁ < c') (hd'b : d' < b₁)
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hMt : ∀ x ∈ Set.Icc c' d', |deriv γ_target x| ≤ Mt) (hMt_nn : 0 ≤ Mt)
    (hsub : Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) ⊆ Set.Icc c' d')
    (hη_far : 2 * r₁ < |η₁ - ξ₁|) :
    IntegrableOn (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
        {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁} ∧
      ‖∫ x₁ in {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁},
          kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤
        (1 + Mt) / Real.pi := by
  set S : Set ℝ := {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁}
  set f : ℝ → ℂ := fun x₁ ↦ kernelV γ_target γ_src η₁ x₁
  have hS_meas : MeasurableSet S := measurableSet_annulus_V ξ₁ δ r₁
  have hS_sub : S ⊆ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) := fun x hx ↦ by
    have h := abs_sub_le_iff.mp hx.2; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcd_Ioo : Set.Icc c' d' ⊆ Set.Ioo a₁ b₁ := fun x hx ↦
    ⟨hac'.trans_le hx.1, hx.2.trans_lt hd'b⟩
  have havoid : ∀ x ∈ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁), r₁ ≤ |η₁ - x| := fun x hx ↦ by
    have hx1 : |x - ξ₁| ≤ r₁ := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have htri' : |η₁ - ξ₁| - |x - ξ₁| ≤ |η₁ - x| := by
      have := abs_sub_abs_le_abs_sub (η₁ - ξ₁) (x - ξ₁)
      rw [show (η₁ - ξ₁) - (x - ξ₁) = η₁ - x by ring] at this
      linarith [le_abs_self (|η₁ - ξ₁| - |x - ξ₁|)]
    linarith
  have havoid_ne : ∀ x ∈ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁), x ≠ η₁ := fun x hx ↦
    (sub_ne_zero.mp (abs_ne_zero.mp (ne_of_gt (lt_of_lt_of_le hr₁ (havoid x hx))))).symm
  have hdiff_seg : DifferentiableOn ℝ f (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) := fun x hx ↦
    (hasDerivAt_kernelV (havoid_ne x hx)
      (hgt_diff x (hcd_Ioo (hsub hx)))).differentiableAt.differentiableWithinAt
  have hbd_deriv : ∀ x ∈ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁),
      ‖fderivWithin ℝ f (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) x‖ ≤ (1 + Mt) / (2 * Real.pi * r₁) := by
    intro x hx
    have hne : x ≠ η₁ := havoid_ne x hx
    have hd := hasDerivAt_kernelV (γ_src := γ_src) hne (hgt_diff x (hcd_Ioo (hsub hx)))
    have h_uq : UniqueDiffWithinAt ℝ (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) x :=
      uniqueDiffOn_Icc (by linarith : ξ₁ - r₁ < ξ₁ + r₁) x hx
    rw [hd.differentiableAt.hasFDerivAt.hasFDerivWithinAt.fderivWithin h_uq, hd.hasFDerivAt.fderiv]
    have h1m : ‖-(Complex.I + ((deriv γ_target x : ℝ) : ℂ))‖ ≤ 1 + Mt := by
      rw [norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add le_rfl (hMt x (hsub hx))
    have hK : ‖fundamentalKernelDeriv2C (⟨η₁, γ_src η₁⟩ - ⟨x, γ_target x⟩)‖ ≤
        (2 * Real.pi * r₁)⁻¹ := by
      rw [fundamentalKernelDeriv2C_apply, norm_mul, norm_inv, norm_inv,
        show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_sub]
      have hre : r₁ ≤ ‖(γ_src η₁ : ℂ) - (γ_target x : ℂ) +
          Complex.I * ((η₁ : ℂ) - (x : ℂ))‖ := by
        have h1 := Complex.abs_im_le_norm
          ((γ_src η₁ : ℂ) - (γ_target x : ℂ) + Complex.I * ((η₁ : ℂ) - (x : ℂ)))
        have him : ((γ_src η₁ : ℂ) - (γ_target x : ℂ) +
            Complex.I * ((η₁ : ℂ) - (x : ℂ))).im = η₁ - x := by
          simp
        rw [him] at h1
        exact (havoid x hx).trans h1
      calc (2 * Real.pi)⁻¹ * ‖_‖⁻¹ ≤ (2 * Real.pi)⁻¹ * r₁⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hr₁ hre) (by positivity)
        _ = (2 * Real.pi * r₁)⁻¹ := by ring
    have hderiv_bd : ‖-(Complex.I + ((deriv γ_target x : ℝ) : ℂ)) *
          fundamentalKernelDeriv2C (⟨η₁, γ_src η₁⟩ - ⟨x, γ_target x⟩)‖ ≤
        (1 + Mt) / (2 * Real.pi * r₁) := by
      calc ‖-(Complex.I + ((deriv γ_target x : ℝ) : ℂ)) *
            fundamentalKernelDeriv2C (⟨η₁, γ_src η₁⟩ - ⟨x, γ_target x⟩)‖
          = ‖-(Complex.I + ((deriv γ_target x : ℝ) : ℂ))‖ *
              ‖fundamentalKernelDeriv2C (⟨η₁, γ_src η₁⟩ - ⟨x, γ_target x⟩)‖ := norm_mul _ _
        _ ≤ (1 + Mt) * (2 * Real.pi * r₁)⁻¹ :=
            mul_le_mul h1m hK (norm_nonneg _) (by positivity)
        _ = (1 + Mt) / (2 * Real.pi * r₁) := by rw [div_eq_mul_inv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hderiv_bd (norm_nonneg v)
  have hlip : ∀ x₁ ∈ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁),
      ‖f x₁ - f ξ₁‖ ≤ ((1 + Mt) / (2 * Real.pi * r₁)) * |x₁ - ξ₁| := fun x₁ hx₁ ↦ by
    have hξ_mid : ξ₁ ∈ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) := ⟨by linarith, by linarith⟩
    have h1 := (convex_Icc (ξ₁ - r₁) (ξ₁ + r₁)).norm_image_sub_le_of_norm_fderivWithin_le
      hdiff_seg hbd_deriv hξ_mid hx₁
    simpa only [Real.norm_eq_abs] using h1
  have hf_cont : ContinuousOn f (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) := fun x hx ↦
    (hdiff_seg x hx).continuousWithinAt
  have hfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_annulus_V ξ₁ δ r₁
  have hinv_cont : ContinuousOn (fun x₁ : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) S :=
    continuousOn_inv_sub_annulus_V ξ₁ δ r₁ hδ
  have hf_int_S : IntegrableOn f S := (hf_cont.integrableOn_Icc).mono_set hS_sub
  have hint_S : IntegrableOn (fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) S := by
    have hmeas : AEStronglyMeasurable (fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
        (volume.restrict S) :=
      (hf_int_S.aestronglyMeasurable.mul
        (hinv_cont.aestronglyMeasurable hS_meas)).congr (.of_forall fun x ↦ by
          simp [div_eq_mul_inv])
    obtain ⟨xf, _, hxf⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨ξ₁, ⟨by linarith, by linarith⟩⟩ hf_cont.norm
    set Mf := max ‖f xf‖ 0
    refine Integrable.of_bound hmeas (Mf / δ) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x₁ hx₁
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm x₁ ξ₁]
    exact div_le_div₀ (le_max_right _ _)
      ((isMaxOn_iff.mp hxf x₁ (hS_sub hx₁)).trans (le_max_left _ _)) hδ hx₁.1.le
  refine ⟨hint_S, ?_⟩
  obtain ⟨hc_int, hc_zero⟩ := integral_const_div_sub_annulus_zero ξ₁ δ r₁ hδ (f ξ₁)
  have hsub_eq : ∫ x₁ in S, f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) =
      ∫ x₁ in S, (f x₁ - f ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    rw [show (fun x₁ : ℝ ↦ (f x₁ - f ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) =
        fun x₁ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) - f ξ₁ / ((x₁ - ξ₁ : ℝ) : ℂ) from
        funext fun x₁ ↦ sub_div _ _ _,
      integral_sub hint_S hc_int, hc_zero, sub_zero]
  rw [hsub_eq]
  have hnorm_bd : ∀ᵐ x₁ ∂(volume.restrict S),
      ‖(f x₁ - f ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤ (1 + Mt) / (2 * Real.pi * r₁) := by
    filter_upwards [ae_restrict_mem hS_meas] with x₁ hx₁
    have hne : x₁ ≠ ξ₁ := fun h0 ↦ by have h1 := hx₁.1; subst h0; simp at h1; linarith
    have hxp : 0 < |x₁ - ξ₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right (hlip x₁ (hS_sub hx₁)) hxp.le).trans_eq
      (mul_div_cancel_right₀ _ hxp.ne')
  have hsub_int : IntegrableOn (fun x₁ : ℝ ↦ (f x₁ - f ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) S :=
    (hint_S.sub hc_int).congr_fun (fun _ _ ↦ by simp [sub_div]) hS_meas
  have hfin_Icc : volume (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) < ⊤ := measure_Icc_lt_top
  have hle_const : ∫ x₁ in S, ‖(f x₁ - f ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤
      ((1 + Mt) / (2 * Real.pi * r₁)) * volume.real (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) := by
    have h1 := setIntegral_mono_ae_restrict hsub_int.norm
      (integrableOn_const (hs := (measure_mono hS_sub).trans_lt hfin_Icc |>.ne)) hnorm_bd
    have h2 : ∫ _ in S, ((1 + Mt) / (2 * Real.pi * r₁)) =
        ((1 + Mt) / (2 * Real.pi * r₁)) * volume.real S := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hvol : volume.real S ≤ volume.real (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) :=
      measureReal_mono hS_sub hfin_Icc.ne
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hvol (by positivity))
  have hvol_eq : volume.real (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) = 2 * r₁ := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  calc ‖∫ x₁ in S, (f x₁ - f ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖
      ≤ ∫ x₁ in S, ‖(f x₁ - f ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ((1 + Mt) / (2 * Real.pi * r₁)) * volume.real (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) := hle_const
    _ = (1 + Mt) / Real.pi := by rw [hvol_eq]; field_simp [hr₁.ne', Real.pi_ne_zero]

private lemma outer_annulus_kernelV_le {γ_target γ_src : ℝ → ℝ} {a₁ b₁ η₁ r₁ K₀ B₀ : ℝ}
    (ξ₁ δ : ℝ) (hab : a₁ ≤ b₁) (hr₁ : 0 < r₁)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hη₁ : η₁ ∈ Set.Icc a₁ b₁) (hK₀ : 0 ≤ K₀)
    (hbd : ∀ η ∈ Set.Icc a₁ b₁, ∀ x ∈ Set.Icc a₁ b₁, x ≠ η →
      ‖kernelV γ_target γ_src η x‖ ≤ (2 * Real.pi)⁻¹ * (|Real.log (|η - x|)| + K₀))
    (hB₀ : ∫ x₁ in Set.Icc a₁ b₁, |Real.log (|η₁ - x₁|)| ≤ B₀) :
    IntegrableOn (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
        (Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ r₁ < |ξ₁ - x₁|}) ∧
      ‖∫ x₁ in Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ r₁ < |ξ₁ - x₁|},
          kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤
        r₁⁻¹ * (2 * Real.pi)⁻¹ * (B₀ + K₀ * (b₁ - a₁)) := by
  set S : Set ℝ := Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ r₁ < |ξ₁ - x₁|}
  have hS_meas : MeasurableSet S := measurableSet_outer_V a₁ b₁ ξ₁ δ r₁
  have hf_int := integrableOn_kernelV hab hgt_cont hgs_cont hη₁
  have hm_f : AEStronglyMeasurable (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁)
      (volume.restrict S) :=
    (hf_int.mono_set Set.inter_subset_left).aestronglyMeasurable
  have hm_inv : AEStronglyMeasurable (fun x₁ : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹)
      (volume.restrict S) :=
    (Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).measurable.inv.aestronglyMeasurable
  have hdom_Icc : IntegrableOn
      (fun x₁ : ℝ ↦ r₁⁻¹ * ((2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀))) (Set.Icc a₁ b₁) :=
    (((abs_log_integral_uniform_bound a₁ b₁).1 η₁).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul (2 * Real.pi)⁻¹ |>.const_mul
      r₁⁻¹
  have hdom : IntegrableOn
      (fun x₁ : ℝ ↦ r₁⁻¹ * ((2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀))) S :=
    hdom_Icc.mono_set Set.inter_subset_left
  have hint : IntegrableOn (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) S := by
    refine hdom.mono' ((hm_f.mul hm_inv).congr (.of_forall fun x₁ ↦ by simp [div_eq_mul_inv])) ?_
    filter_upwards [ae_restrict_mem hS_meas,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton η₁))] with x₁ hx₁ hne
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm x₁ ξ₁, div_eq_mul_inv,
      mul_comm _ (|ξ₁ - x₁|⁻¹)]
    exact mul_le_mul (inv_anti₀ hr₁ hx₁.2.2.le) (hbd η₁ hη₁ x₁ hx₁.1 (by simpa using hne))
      (norm_nonneg _) (by positivity)
  refine ⟨hint, ?_⟩
  calc ‖∫ x₁ in S, kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)‖
      ≤ ∫ x₁ in S, ‖kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x₁ in S, r₁⁻¹ * ((2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀)) := by
        refine setIntegral_mono_ae_restrict hint.norm hdom ?_
        filter_upwards [ae_restrict_mem hS_meas,
          ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton η₁))] with x₁ hx₁ hne
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm x₁ ξ₁, div_eq_mul_inv,
          mul_comm _ (|ξ₁ - x₁|⁻¹)]
        exact mul_le_mul (inv_anti₀ hr₁ hx₁.2.2.le) (hbd η₁ hη₁ x₁ hx₁.1 (by simpa using hne))
          (norm_nonneg _) (by positivity)
    _ ≤ ∫ x₁ in Set.Icc a₁ b₁, r₁⁻¹ * ((2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀)) :=
        setIntegral_mono_set hdom_Icc (.of_forall fun _ ↦ by positivity)
          Set.inter_subset_left.eventuallySubset
    _ = r₁⁻¹ * (2 * Real.pi)⁻¹ *
          ((∫ x₁ in Set.Icc a₁ b₁, |Real.log (|η₁ - x₁|)|) + K₀ * (b₁ - a₁)) := by
        rw [integral_const_mul, integral_const_mul,
          integral_add ((abs_log_integral_uniform_bound a₁ b₁).1 η₁)
            (integrableOn_const (hs := measure_Icc_lt_top.ne)),
          setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm (b₁ - a₁) K₀, mul_assoc]
    _ ≤ r₁⁻¹ * (2 * Real.pi)⁻¹ * (B₀ + K₀ * (b₁ - a₁)) := by
        gcongr

private lemma cauchyPVTrunc_indicator_eq_add_annulus_outer {g : ℝ → ℂ} {a₁ b₁ ξ₁ δ r₁ : ℝ}
    (hsub : Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) ⊆ Set.Icc a₁ b₁)
    (hint_in : IntegrableOn (fun x₁ : ℝ ↦ g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁})
    (hint_out : IntegrableOn (fun x₁ : ℝ ↦ g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      (Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ r₁ < |ξ₁ - x₁|})) :
    cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ =
      (∫ x₁ in {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁}, g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) +
        ∫ x₁ in Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ r₁ < |ξ₁ - x₁|},
          g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) := by
  set S_in : Set ℝ := {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁}
  set S_out : Set ℝ := Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ r₁ < |ξ₁ - x₁|}
  have hunion : {x₁ : ℝ | δ < |ξ₁ - x₁|} ∩ Set.Icc a₁ b₁ = S_in ∪ S_out := by
    ext x₁
    simp only [S_in, S_out, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hδ1, hx⟩
      rcases le_or_gt |ξ₁ - x₁| r₁ with hle | hgt
      · exact Or.inl ⟨hδ1, hle⟩
      · exact Or.inr ⟨hx, hδ1, hgt⟩
    · rintro (⟨hδ1, hle⟩ | ⟨hx, hδ1, _⟩)
      · have hab := abs_sub_le_iff.mp hle
        exact ⟨hδ1, hsub ⟨by linarith [hab.1], by linarith [hab.2]⟩⟩
      · exact ⟨hδ1, hx⟩
  have hdisj : Disjoint S_in S_out := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2.2
  rw [cauchyPVTrunc_def, setIntegral_indicator measurableSet_Icc, hunion,
    setIntegral_union hdisj (measurableSet_outer_V a₁ b₁ ξ₁ δ r₁) hint_in hint_out]

private lemma inner_near_diag_le {γ : ℝ → ℝ} {a₁ b₁ c' d' ξ₁ η₁ δ r₁ α C C_log : ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hac' : a₁ < c') (hd'b : d' < b₁) (hC_nn : 0 ≤ C) (hα : 0 < α)
    (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_h : ∀ x ∈ Set.Icc c' d', ∀ y ∈ Set.Icc c' d', |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α)
    (hsub : Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) ⊆ Set.Icc c' d')
    (hη_mem : η₁ ∈ Set.Icc c' d') (hη_ne : η₁ ≠ ξ₁)
    (hC_log : |∫ x₁ in {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁}, Real.log |η₁ - x₁| / (x₁ - ξ₁)| ≤
      C_log) :
    IntegrableOn (fun x₁ : ℝ ↦ kernelV γ γ η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
        {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁} ∧
      ‖∫ x₁ in {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁},
          kernelV γ γ η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤
        C_log / (2 * Real.pi) + (3 * C * r₁ ^ α) / (2 * Real.pi * α) := by
  set S : Set ℝ := {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁}
  have hS_meas : MeasurableSet S := measurableSet_annulus_V ξ₁ δ r₁
  have hS_sub : S ⊆ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) := fun x hx ↦ by
    have h := abs_sub_le_iff.mp hx.2; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcd_Ioo : Set.Icc c' d' ⊆ Set.Ioo a₁ b₁ := fun x hx ↦
    ⟨hac'.trans_le hx.1, hx.2.trans_lt hd'b⟩
  have hcd_le : c' ≤ d' := hη_mem.1.trans hη_mem.2
  have hξ_mem : ξ₁ ∈ Set.Icc c' d' := hsub ⟨by linarith, by linarith⟩
  have hderiv_cont : ContinuousOn (deriv γ) (Set.Icc c' d') :=
    continuousOn_of_holderOn hC_nn hα hγ_h
  let q : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..1, deriv γ ((1 - t) * η₁ + t * x)
  have hq_holder : ∀ x ∈ Set.Icc c' d', ∀ y ∈ Set.Icc c' d', |q x - q y| ≤ C * |x - y| ^ α := by
    intro x hx y hy
    have hii_fn : ∀ z ∈ Set.Icc c' d',
        IntervalIntegrable (fun t : ℝ ↦ deriv γ ((1 - t) * η₁ + t * z)) volume 0 1 := fun z hz ↦ by
      have hmap : ContinuousOn (fun t : ℝ ↦ (1 - t) * η₁ + t * z) (Set.Icc 0 1) := by fun_prop
      exact (hderiv_cont.comp hmap fun t ht ↦ ⟨by nlinarith [hη_mem.1, hz.1, ht.1, ht.2],
        by nlinarith [hη_mem.2, hz.2, ht.1, ht.2]⟩).intervalIntegrable_of_Icc zero_le_one
    have hdiff_ii : IntervalIntegrable (fun t : ℝ ↦ deriv γ ((1 - t) * η₁ + t * x) -
        deriv γ ((1 - t) * η₁ + t * y)) volume 0 1 := (hii_fn x hx).sub (hii_fn y hy)
    rw [← intervalIntegral.integral_sub (hii_fn x hx) (hii_fn y hy)]
    calc |∫ t in (0 : ℝ)..1, (deriv γ ((1 - t) * η₁ + t * x) -
          deriv γ ((1 - t) * η₁ + t * y))|
        = ‖∫ t in (0 : ℝ)..1, (deriv γ ((1 - t) * η₁ + t * x) -
            deriv γ ((1 - t) * η₁ + t * y))‖ := (Real.norm_eq_abs _).symm
      _ ≤ (C * |x - y| ^ α) * |1 - (0 : ℝ)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht0 : 0 ≤ t := ht.1.le
          have ht1 : t ≤ 1 := ht.2
          have hm1 : (1 - t) * η₁ + t * x ∈ Set.Icc c' d' :=
            ⟨by nlinarith [hη_mem.1, hx.1], by nlinarith [hη_mem.2, hx.2]⟩
          have hm2 : (1 - t) * η₁ + t * y ∈ Set.Icc c' d' :=
            ⟨by nlinarith [hη_mem.1, hy.1], by nlinarith [hη_mem.2, hy.2]⟩
          have hd_le : |((1 - t) * η₁ + t * x) - ((1 - t) * η₁ + t * y)| ≤ |x - y| := by
            rw [show ((1 - t) * η₁ + t * x) - ((1 - t) * η₁ + t * y) = t * (x - y) by ring,
              abs_mul, abs_of_nonneg ht0]
            exact mul_le_of_le_one_left (abs_nonneg _) ht1
          rw [Real.norm_eq_abs]
          exact (hγ_h _ hm1 _ hm2).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) hd_le hα.le) hC_nn)
      _ = C * |x - y| ^ α := by simp
  have hq_eq : ∀ x ∈ Set.Icc c' d', x ≠ η₁ → (γ η₁ - γ x) / (η₁ - x) = q x := by
    intro x hx hx_ne
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (1 - t) * η₁ + t * x ∈ Set.Icc c' d' := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ⟨by nlinarith [hη_mem.1, hx.1, ht.1, ht.2], by nlinarith [hη_mem.2, hx.2, ht.1, ht.2]⟩
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ γ ((1 - τ) * η₁ + τ * x))
          ((x - η₁) * deriv γ ((1 - t) * η₁ + t * x)) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * η₁ + τ * x) (x - η₁) t :=
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const η₁).add
          ((hasDerivAt_id t).mul_const x)).congr_deriv (by ring)
      exact ((hγ_diff _ (hcd_Ioo (hseg t ht))).hasDerivAt.comp t hlin).congr_deriv (by ring)
    have hii : IntervalIntegrable (fun t : ℝ ↦ (x - η₁) * deriv γ ((1 - t) * η₁ + t * x))
        volume 0 1 := by
      have hmap : ContinuousOn (fun t : ℝ ↦ (1 - t) * η₁ + t * x) (Set.Icc 0 1) := by fun_prop
      exact (continuousOn_const.mul (hderiv_cont.comp hmap fun t ht ↦
        hseg t (by rwa [Set.uIcc_of_le zero_le_one]))).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii
    simp only [sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero] at hftc
    rw [intervalIntegral.integral_const_mul] at hftc
    have h1 : (γ x - γ η₁) / (x - η₁) = q x := by
      dsimp only [q]
      rw [← hftc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hx_ne)]
    rw [← h1]
    have hne' : η₁ - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx_ne)
    have hne'' : x - η₁ ≠ 0 := sub_ne_zero.mpr hx_ne
    field_simp [hne', hne'']
    ring
  let R : ℝ → ℂ := fun x ↦ (2 * Real.pi : ℂ)⁻¹ *
    ((1 / 2 : ℂ) * (Real.log (1 + q x ^ 2) : ℂ) - Complex.I * (Real.arctan (q x) : ℂ))
  have hq_cont : ContinuousOn q (Set.Icc c' d') := continuousOn_of_holderOn hC_nn hα hq_holder
  have hR_cont : ContinuousOn R (Set.Icc c' d') := by
    have h1q : ContinuousOn (fun x ↦ Real.log (1 + q x ^ 2)) (Set.Icc c' d') :=
      ContinuousOn.log (continuousOn_const.add (hq_cont.pow 2)) fun x _ ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (q x))).ne'
    refine continuousOn_const.mul
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h1q)).sub
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_arctan.comp_continuousOn hq_cont))))
  have hdecomp : ∀ x₁ ∈ S, x₁ ≠ η₁ →
      kernelV γ γ η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * (((Real.log |η₁ - x₁| / (x₁ - ξ₁) : ℝ) : ℂ)) +
          R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    intro x₁ hx₁ hx₁_ne
    have hq_x := hq_eq x₁ (hsub (hS_sub hx₁)) hx₁_ne
    have hy₁_ne : η₁ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx₁_ne)
    have hy₂_eq : γ η₁ - γ x₁ = (η₁ - x₁) * q x₁ := by
      rw [← hq_x, mul_div_cancel₀ _ hy₁_ne]
    have hsum_eq : (η₁ - x₁) ^ 2 + (γ η₁ - γ x₁) ^ 2 = |η₁ - x₁| ^ 2 * (1 + q x₁ ^ 2) := by
      rw [hy₂_eq, sq_abs]; ring
    have hlog_eq : (1 / 2 : ℝ) * Real.log ((η₁ - x₁) ^ 2 + (γ η₁ - γ x₁) ^ 2) =
        Real.log |η₁ - x₁| + (1 / 2 : ℝ) * Real.log (1 + q x₁ ^ 2) := by
      rw [hsum_eq, Real.log_mul (sq_pos_iff.mpr (abs_ne_zero.mpr hy₁_ne)).ne' (by positivity),
        Real.log_pow, Nat.cast_ofNat]
      ring
    have hkv : kernelV γ γ η₁ x₁ = (2 * Real.pi : ℂ)⁻¹ * (Real.log |η₁ - x₁| : ℂ) + R x₁ := by
      dsimp only [R]
      rw [kernelV_apply, fundamentalKernelC_apply, fundamentalKernel_def, Complex.sub_re,
        Complex.sub_im, hq_x]
      have hlogC : (1 / 2 : ℂ) * (Real.log ((η₁ - x₁) ^ 2 + (γ η₁ - γ x₁) ^ 2) : ℂ) =
          (Real.log |η₁ - x₁| : ℂ) + (1 / 2 : ℂ) * (Real.log (1 + q x₁ ^ 2) : ℂ) := by
        have h := congrArg (fun r : ℝ ↦ (r : ℂ)) hlog_eq
        push_cast at h ⊢
        exact h
      rw [hlogC]
      ring
    rw [hkv, add_div]
    push_cast
    ring
  have hlog_int_C : IntegrableOn
      (fun x₁ : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * (((Real.log |η₁ - x₁| / (x₁ - ξ₁) : ℝ) : ℂ))) S :=
    (Complex.ofRealCLM.integrable_comp (integrableOn_annulus_log_div hδ)).const_mul _
  have hfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_annulus_V ξ₁ δ r₁
  have hinv_cont : ContinuousOn (fun x₁ : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) S :=
    continuousOn_inv_sub_annulus_V ξ₁ δ r₁ hδ
  have hR_int : IntegrableOn (fun x₁ : ℝ ↦ R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) S := by
    have hR_cont_mid := hR_cont.mono hsub
    obtain ⟨xr, _, hxr⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨ξ₁, ⟨by linarith, by linarith⟩⟩ hR_cont_mid.norm
    set Mr := max ‖R xr‖ 0
    have hmeas : AEStronglyMeasurable (fun x₁ : ℝ ↦ R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
        (volume.restrict S) :=
      (((hR_cont_mid.mono hS_sub).aestronglyMeasurable hS_meas).mul
        (hinv_cont.aestronglyMeasurable hS_meas)).congr
        (.of_forall fun _ ↦ by simp [div_eq_mul_inv])
    refine Integrable.of_bound hmeas (Mr / δ) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x₁ hx₁
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm x₁ ξ₁]
    exact div_le_div₀ (le_max_right _ _)
      ((isMaxOn_iff.mp hxr x₁ (hS_sub hx₁)).trans (le_max_left _ _)) hδ hx₁.1.le
  have hae : (fun x₁ : ℝ ↦ kernelV γ γ η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) =ᵐ[volume.restrict S]
      fun x₁ : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * (((Real.log |η₁ - x₁| / (x₁ - ξ₁) : ℝ) : ℂ)) +
        R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem hS_meas,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton η₁))] with x₁ hx₁ hne
    exact hdecomp x₁ hx₁ (by simpa using hne)
  have hint_S : IntegrableOn (fun x₁ : ℝ ↦ kernelV γ γ η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) S :=
    (hlog_int_C.add hR_int).congr hae.symm
  refine ⟨hint_S, ?_⟩
  obtain ⟨hRξ_int, hRξ_zero⟩ := integral_const_div_sub_annulus_zero ξ₁ δ r₁ hδ (R ξ₁)
  have hR_sub_int : IntegrableOn (fun x₁ : ℝ ↦ (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) S :=
    (hR_int.sub hRξ_int).congr_fun (fun _ _ ↦ (sub_div _ _ _).symm) hS_meas
  have hsplit_val : ∫ x₁ in S, kernelV γ γ η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ((∫ x₁ in S, Real.log |η₁ - x₁| / (x₁ - ξ₁) : ℝ) : ℂ) +
        ∫ x₁ in S, (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    have heq_R : ∫ x₁ in S, R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) =
        ∫ x₁ in S, (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ) := by
      rw [show (fun x₁ : ℝ ↦ (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) =
          fun x₁ ↦ R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) - R ξ₁ / ((x₁ - ξ₁ : ℝ) : ℂ) from
          funext fun x₁ ↦ sub_div _ _ _,
        integral_sub hR_int hRξ_int, hRξ_zero, sub_zero]
    have hc_real : ∫ x₁ in S, ((Real.log |η₁ - x₁| / (x₁ - ξ₁) : ℝ) : ℂ) =
        ((∫ x₁ in S, Real.log |η₁ - x₁| / (x₁ - ξ₁) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (integrableOn_annulus_log_div hδ)
    rw [integral_congr_ae hae, integral_add hlog_int_C hR_int, integral_const_mul,
      hc_real, heq_R]
  have hlog_bd : ‖(2 * Real.pi : ℂ)⁻¹ *
      ((∫ x₁ in S, Real.log |η₁ - x₁| / (x₁ - ξ₁) : ℝ) : ℂ)‖ ≤ C_log / (2 * Real.pi) := by
    rw [norm_mul, norm_inv,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)],
      Complex.norm_real, Real.norm_eq_abs, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hC_log (by positivity)
  have hR_lip : ∀ x₁ ∈ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁),
      ‖R x₁ - R ξ₁‖ ≤ (3 * C / (4 * Real.pi)) * |x₁ - ξ₁| ^ α := by
    intro x₁ hx₁
    have hq_diff := hq_holder x₁ (hsub hx₁) ξ₁ hξ_mem
    have hlog_d : |Real.log (1 + q x₁ ^ 2) - Real.log (1 + q ξ₁ ^ 2)| ≤ C * |x₁ - ξ₁| ^ α :=
      (abs_log_one_add_sq_sub_le (q x₁) (q ξ₁)).trans hq_diff
    have harc_d : |Real.arctan (q x₁) - Real.arctan (q ξ₁)| ≤ C * |x₁ - ξ₁| ^ α :=
      (abs_arctan_sub_le (q x₁) (q ξ₁)).trans hq_diff
    have heq_sub : R x₁ - R ξ₁ = (2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * ((Real.log (1 + q x₁ ^ 2) - Real.log (1 + q ξ₁ ^ 2) : ℝ) : ℂ) -
          Complex.I * ((Real.arctan (q x₁) - Real.arctan (q ξ₁) : ℝ) : ℂ)) := by
      dsimp only [R]; push_cast; ring
    rw [heq_sub, norm_mul, norm_inv,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    have hnorm_in : ‖(1 / 2 : ℂ) * ((Real.log (1 + q x₁ ^ 2) -
          Real.log (1 + q ξ₁ ^ 2) : ℝ) : ℂ) -
          Complex.I * ((Real.arctan (q x₁) - Real.arctan (q ξ₁) : ℝ) : ℂ)‖ ≤
        (3 / 2 : ℝ) * (C * |x₁ - ξ₁| ^ α) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Complex.norm_real, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * ((3 / 2 : ℝ) * (C * |x₁ - ξ₁| ^ α)) :=
          mul_le_mul_of_nonneg_left hnorm_in (by positivity)
      _ = (3 * C / (4 * Real.pi)) * |x₁ - ξ₁| ^ α := by ring
  have hdom_Icc : IntegrableOn (fun x₁ : ℝ ↦ (3 * C / (4 * Real.pi)) * |x₁ - ξ₁| ^ (α - 1))
      (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) :=
    (integrableOn_rpow_abs_sub (by linarith) hα).const_mul _
  have hR_bd : ‖∫ x₁ in S, (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤
      (3 * C * r₁ ^ α) / (2 * Real.pi * α) := by
    have hpt_bd : ∀ᵐ x₁ ∂(volume.restrict S),
        ‖(R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤
          (3 * C / (4 * Real.pi)) * |x₁ - ξ₁| ^ (α - 1) := by
      filter_upwards [ae_restrict_mem hS_meas] with x₁ hx₁
      have hne : x₁ ≠ ξ₁ := fun h0 ↦ by have h1 := hx₁.1; subst h0; simp at h1; linarith
      have hx_pos : 0 < |x₁ - ξ₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
      calc ‖R x₁ - R ξ₁‖ * |x₁ - ξ₁|⁻¹
          ≤ ((3 * C / (4 * Real.pi)) * |x₁ - ξ₁| ^ α) * |x₁ - ξ₁|⁻¹ :=
            mul_le_mul_of_nonneg_right (hR_lip x₁ (hS_sub hx₁)) (by positivity)
        _ = (3 * C / (4 * Real.pi)) * |x₁ - ξ₁| ^ (α - 1) := by
            rw [Real.rpow_sub hx_pos, Real.rpow_one, div_eq_mul_inv]; ring
    calc ‖∫ x₁ in S, (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖
        ≤ ∫ x₁ in S, ‖(R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x₁ in S, (3 * C / (4 * Real.pi)) * |x₁ - ξ₁| ^ (α - 1) :=
          setIntegral_mono_ae_restrict hR_sub_int.norm (hdom_Icc.mono_set hS_sub) hpt_bd
      _ ≤ ∫ x₁ in Set.Icc (ξ₁ - r₁) (ξ₁ + r₁),
            (3 * C / (4 * Real.pi)) * |x₁ - ξ₁| ^ (α - 1) :=
          setIntegral_mono_set hdom_Icc (.of_forall fun _ ↦ by positivity) hS_sub.eventuallySubset
      _ = (3 * C / (4 * Real.pi)) * (2 * r₁ ^ α / α) := by
          rw [integral_const_mul, integral_Icc_abs_sub_rpow_eq hr₁ hα]
      _ = (3 * C * r₁ ^ α) / (2 * Real.pi * α) := by
          field_simp [Real.pi_ne_zero, hα.ne']; ring
  rw [hsplit_val]
  exact (norm_add_le _ _).trans (add_le_add hlog_bd hR_bd)

private lemma inner_near_offdiag_le {γ_target γ_src : ℝ → ℝ}
    {c' d' ξ₁ η₁ δ r₁ Mt M_tot gap s₀ : ℝ}
    (hr₁ : 0 < r₁) (hδ : 0 < δ) (hgap : 0 < gap) (hMt_nn : 0 ≤ Mt) (hM_tot_nn : 0 ≤ M_tot)
    (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hgt_lip : ∀ x ∈ Set.Icc c' d', ∀ y ∈ Set.Icc c' d', |γ_target x - γ_target y| ≤ Mt * |x - y|)
    (hM_tot : ∀ x ∈ Set.Icc c' d', |γ_src η₁ - γ_target x| ≤ M_tot)
    (hsub : Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) ⊆ Set.Icc c' d')
    (hη_near : |η₁ - ξ₁| ≤ 2 * r₁) (hη_ne : η₁ ≠ ξ₁)
    (hgap_near : ∀ x₁ ∈ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁), gap ≤ s₀ * (γ_src η₁ - γ_target x₁)) :
    IntegrableOn (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
        {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁} ∧
      ‖∫ x₁ in {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁},
          kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤
        (2 * r₁ * ((2 * Real.pi)⁻¹ * ((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2) +
            (M_tot + 2 * r₁ * Mt) / gap ^ 2)) + |Real.log r₁| / 2) +
          (1 / 2 : ℝ) * |Real.log (|η₁ - ξ₁|)| := by
  set S : Set ℝ := {x₁ : ℝ | δ < |ξ₁ - x₁| ∧ |ξ₁ - x₁| ≤ r₁}
  have hS_meas : MeasurableSet S := measurableSet_annulus_V ξ₁ δ r₁
  have hS_sub : S ⊆ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) := fun x hx ↦ by
    have h := abs_sub_le_iff.mp hx.2; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hs0_sq : s₀ ^ 2 = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
  have hs0_abs : |s₀| = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
  let u : ℝ → ℝ := fun x ↦ (η₁ - x) ^ 2 + (γ_src η₁ - γ_target x) ^ 2
  let y₂p : ℝ → ℝ := fun x ↦ s₀ * (γ_src η₁ - γ_target x)
  let R : ℝ → ℂ := fun x ↦ (2 * Real.pi : ℂ)⁻¹ *
    ((1 / 2 : ℂ) * (Real.log (u x) : ℂ) +
      Complex.I * (s₀ : ℂ) * (Real.arctan ((η₁ - x) / y₂p x) : ℂ))
  have hR_lip : ∀ x₁ ∈ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁),
      ‖R x₁ - R ξ₁‖ ≤ (2 * Real.pi)⁻¹ * ((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2) +
          (M_tot + 2 * r₁ * Mt) / gap ^ 2) * |x₁ - ξ₁| := by
    intro x₁ hx₁
    have hξ₁_mid : ξ₁ ∈ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) := ⟨by linarith, by linarith⟩
    have hx₁_cd : x₁ ∈ Set.Icc c' d' := hsub hx₁
    have hξ₁_cd : ξ₁ ∈ Set.Icc c' d' := hsub hξ₁_mid
    have hy₂_x : gap ≤ y₂p x₁ := hgap_near x₁ hx₁
    have hy₂_ξ : gap ≤ y₂p ξ₁ := hgap_near ξ₁ hξ₁_mid
    have hu_x : gap ^ 2 ≤ u x₁ := by
      have hsq : gap ^ 2 ≤ y₂p x₁ ^ 2 := by nlinarith
      have hy₂_sq : y₂p x₁ ^ 2 = (γ_src η₁ - γ_target x₁) ^ 2 := by
        dsimp only [y₂p]; rw [mul_pow, hs0_sq, one_mul]
      dsimp only [u]; linarith [sq_nonneg (η₁ - x₁)]
    have hu_ξ : gap ^ 2 ≤ u ξ₁ := by
      have hsq : gap ^ 2 ≤ y₂p ξ₁ ^ 2 := by nlinarith
      have hy₂_sq : y₂p ξ₁ ^ 2 = (γ_src η₁ - γ_target ξ₁) ^ 2 := by
        dsimp only [y₂p]; rw [mul_pow, hs0_sq, one_mul]
      dsimp only [u]; linarith [sq_nonneg (η₁ - ξ₁)]
    have hu_diff : |u x₁ - u ξ₁| ≤ (5 * r₁ + 2 * M_tot * Mt) * |x₁ - ξ₁| := by
      have h1 : |(η₁ - x₁) ^ 2 - (η₁ - ξ₁) ^ 2| ≤ 5 * r₁ * |x₁ - ξ₁| := by
        have hid : (η₁ - x₁) ^ 2 - (η₁ - ξ₁) ^ 2 =
            (ξ₁ - x₁) * (2 * (η₁ - ξ₁) - (x₁ - ξ₁)) := by ring
        have hx1_r : |x₁ - ξ₁| ≤ r₁ :=
          abs_sub_le_iff.mpr ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
        have hb : |2 * (η₁ - ξ₁) - (x₁ - ξ₁)| ≤ 5 * r₁ := by
          have htri : |2 * (η₁ - ξ₁) - (x₁ - ξ₁)| ≤ |2 * (η₁ - ξ₁)| + |x₁ - ξ₁| := by
            simpa only [sub_eq_add_neg, abs_neg] using
              abs_add_le (2 * (η₁ - ξ₁)) (-(x₁ - ξ₁))
          have htwo : |(2 : ℝ)| = 2 := abs_of_pos two_pos
          rw [abs_mul, htwo] at htri
          linarith
        rw [hid, abs_mul, abs_sub_comm ξ₁ x₁]
        calc |x₁ - ξ₁| * |2 * (η₁ - ξ₁) - (x₁ - ξ₁)| ≤ |x₁ - ξ₁| * (5 * r₁) :=
              mul_le_mul_of_nonneg_left hb (abs_nonneg _)
          _ = 5 * r₁ * |x₁ - ξ₁| := by ring
      have h2 : |(γ_src η₁ - γ_target x₁) ^ 2 - (γ_src η₁ - γ_target ξ₁) ^ 2| ≤
          2 * M_tot * Mt * |x₁ - ξ₁| := by
        have hid : (γ_src η₁ - γ_target x₁) ^ 2 - (γ_src η₁ - γ_target ξ₁) ^ 2 =
            (γ_target ξ₁ - γ_target x₁) *
              ((γ_src η₁ - γ_target x₁) + (γ_src η₁ - γ_target ξ₁)) := by ring
        have hgt := hgt_lip ξ₁ hξ₁_cd x₁ hx₁_cd
        rw [abs_sub_comm ξ₁ x₁] at hgt
        have hsum : |(γ_src η₁ - γ_target x₁) + (γ_src η₁ - γ_target ξ₁)| ≤ 2 * M_tot := by
          linarith [abs_add_le (γ_src η₁ - γ_target x₁) (γ_src η₁ - γ_target ξ₁),
            hM_tot x₁ hx₁_cd, hM_tot ξ₁ hξ₁_cd]
        rw [hid, abs_mul]
        calc |γ_target ξ₁ - γ_target x₁| *
              |(γ_src η₁ - γ_target x₁) + (γ_src η₁ - γ_target ξ₁)|
            ≤ (Mt * |x₁ - ξ₁|) * (2 * M_tot) := mul_le_mul hgt hsum (abs_nonneg _) (by positivity)
          _ = 2 * M_tot * Mt * |x₁ - ξ₁| := by ring
      have htri : |u x₁ - u ξ₁| ≤ |(η₁ - x₁) ^ 2 - (η₁ - ξ₁) ^ 2| +
          |(γ_src η₁ - γ_target x₁) ^ 2 - (γ_src η₁ - γ_target ξ₁) ^ 2| := by
        dsimp only [u]
        rw [show ((η₁ - x₁) ^ 2 + (γ_src η₁ - γ_target x₁) ^ 2) -
            ((η₁ - ξ₁) ^ 2 + (γ_src η₁ - γ_target ξ₁) ^ 2) =
            ((η₁ - x₁) ^ 2 - (η₁ - ξ₁) ^ 2) +
              ((γ_src η₁ - γ_target x₁) ^ 2 - (γ_src η₁ - γ_target ξ₁) ^ 2) by ring]
        exact abs_add_le _ _
      linarith
    have hlog_bd : |Real.log (u x₁) - Real.log (u ξ₁)| ≤
        ((5 * r₁ + 2 * M_tot * Mt) / gap ^ 2) * |x₁ - ξ₁| := by
      calc |Real.log (u x₁) - Real.log (u ξ₁)| ≤ |u x₁ - u ξ₁| / gap ^ 2 :=
            abs_log_sub_le_of_le (sq_pos_of_pos hgap) hu_x hu_ξ
        _ ≤ ((5 * r₁ + 2 * M_tot * Mt) * |x₁ - ξ₁|) / gap ^ 2 :=
            div_le_div_of_nonneg_right hu_diff (sq_nonneg _)
        _ = ((5 * r₁ + 2 * M_tot * Mt) / gap ^ 2) * |x₁ - ξ₁| := by ring
    have harc_bd : |Real.arctan ((η₁ - x₁) / y₂p x₁) - Real.arctan ((η₁ - ξ₁) / y₂p ξ₁)| ≤
        ((M_tot + 2 * r₁ * Mt) / gap ^ 2) * |x₁ - ξ₁| := by
      have hy_x_pos : 0 < y₂p x₁ := hgap.trans_le hy₂_x
      have hy_ξ_pos : 0 < y₂p ξ₁ := hgap.trans_le hy₂_ξ
      have hfrac : (η₁ - x₁) / y₂p x₁ - (η₁ - ξ₁) / y₂p ξ₁ =
          ((ξ₁ - x₁) * y₂p ξ₁ + (η₁ - ξ₁) * (y₂p ξ₁ - y₂p x₁)) / (y₂p x₁ * y₂p ξ₁) := by
        field_simp [hy_x_pos.ne', hy_ξ_pos.ne']; ring
      have hnum : |(ξ₁ - x₁) * y₂p ξ₁ + (η₁ - ξ₁) * (y₂p ξ₁ - y₂p x₁)| ≤
          (M_tot + 2 * r₁ * Mt) * |x₁ - ξ₁| := by
        have hy_ξ_bd : |y₂p ξ₁| ≤ M_tot := by
          dsimp only [y₂p]; rw [abs_mul, hs0_abs, one_mul]; exact hM_tot ξ₁ hξ₁_cd
        have hy_diff : |y₂p ξ₁ - y₂p x₁| ≤ Mt * |x₁ - ξ₁| := by
          dsimp only [y₂p]
          rw [show s₀ * (γ_src η₁ - γ_target ξ₁) - s₀ * (γ_src η₁ - γ_target x₁) =
              s₀ * (γ_target x₁ - γ_target ξ₁) by ring, abs_mul, hs0_abs, one_mul]
          exact hgt_lip x₁ hx₁_cd ξ₁ hξ₁_cd
        calc |(ξ₁ - x₁) * y₂p ξ₁ + (η₁ - ξ₁) * (y₂p ξ₁ - y₂p x₁)|
            ≤ |(ξ₁ - x₁) * y₂p ξ₁| + |(η₁ - ξ₁) * (y₂p ξ₁ - y₂p x₁)| := abs_add_le _ _
          _ = |ξ₁ - x₁| * |y₂p ξ₁| + |η₁ - ξ₁| * |y₂p ξ₁ - y₂p x₁| := by
              rw [abs_mul (ξ₁ - x₁) (y₂p ξ₁), abs_mul (η₁ - ξ₁) (y₂p ξ₁ - y₂p x₁)]
          _ ≤ |x₁ - ξ₁| * M_tot + (2 * r₁) * (Mt * |x₁ - ξ₁|) := by
              rw [abs_sub_comm ξ₁ x₁]
              exact add_le_add (mul_le_mul_of_nonneg_left hy_ξ_bd (abs_nonneg _))
                (mul_le_mul hη_near hy_diff (abs_nonneg _) (by positivity))
          _ = (M_tot + 2 * r₁ * Mt) * |x₁ - ξ₁| := by ring
      have hden : gap ^ 2 ≤ y₂p x₁ * y₂p ξ₁ := by nlinarith
      calc |Real.arctan ((η₁ - x₁) / y₂p x₁) - Real.arctan ((η₁ - ξ₁) / y₂p ξ₁)|
          ≤ |(η₁ - x₁) / y₂p x₁ - (η₁ - ξ₁) / y₂p ξ₁| := abs_arctan_sub_le _ _
        _ = |(ξ₁ - x₁) * y₂p ξ₁ + (η₁ - ξ₁) * (y₂p ξ₁ - y₂p x₁)| / (y₂p x₁ * y₂p ξ₁) := by
            rw [hfrac, abs_div, abs_of_pos (mul_pos hy_x_pos hy_ξ_pos)]
        _ ≤ ((M_tot + 2 * r₁ * Mt) * |x₁ - ξ₁|) / gap ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hgap) hden
        _ = ((M_tot + 2 * r₁ * Mt) / gap ^ 2) * |x₁ - ξ₁| := by ring
    have heq_sub : R x₁ - R ξ₁ = (2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * ((Real.log (u x₁) - Real.log (u ξ₁) : ℝ) : ℂ) +
          Complex.I * (s₀ : ℂ) * ((Real.arctan ((η₁ - x₁) / y₂p x₁) -
            Real.arctan ((η₁ - ξ₁) / y₂p ξ₁) : ℝ) : ℂ)) := by
      dsimp only [R]; push_cast; ring
    rw [heq_sub, norm_mul, norm_inv,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    have hnorm_in : ‖(1 / 2 : ℂ) * ((Real.log (u x₁) - Real.log (u ξ₁) : ℝ) : ℂ) +
          Complex.I * (s₀ : ℂ) * ((Real.arctan ((η₁ - x₁) / y₂p x₁) -
            Real.arctan ((η₁ - ξ₁) / y₂p ξ₁) : ℝ) : ℂ)‖ ≤
        ((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2) +
          (M_tot + 2 * r₁ * Mt) / gap ^ 2) * |x₁ - ξ₁| := by
      have hlog2 : (1 / 2 : ℝ) * |Real.log (u x₁) - Real.log (u ξ₁)| ≤
          ((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2)) * |x₁ - ξ₁| := by
        calc (1 / 2 : ℝ) * |Real.log (u x₁) - Real.log (u ξ₁)|
            ≤ (1 / 2 : ℝ) * (((5 * r₁ + 2 * M_tot * Mt) / gap ^ 2) * |x₁ - ξ₁|) :=
              mul_le_mul_of_nonneg_left hlog_bd (by norm_num)
          _ = ((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2)) * |x₁ - ξ₁| := by ring
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Complex.norm_real, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, hs0_abs, one_mul]
      linarith
    calc (2 * Real.pi)⁻¹ * ‖_‖
        ≤ (2 * Real.pi)⁻¹ * (((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2) +
            (M_tot + 2 * r₁ * Mt) / gap ^ 2) * |x₁ - ξ₁|) :=
          mul_le_mul_of_nonneg_left hnorm_in (by positivity)
      _ = (2 * Real.pi)⁻¹ * ((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2) +
            (M_tot + 2 * r₁ * Mt) / gap ^ 2) * |x₁ - ξ₁| := by ring
  have hdecomp : ∀ x₁ ∈ S, x₁ ≠ η₁ →
      kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) =
        -(Complex.I * (s₀ : ℂ) / 4) * (((Real.sign (η₁ - x₁) / (x₁ - ξ₁) : ℝ) : ℂ)) +
          R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    intro x₁ hx₁ _
    have hy₂_pos : 0 < y₂p x₁ := hgap.trans_le (hgap_near x₁ (hS_sub hx₁))
    have harc_id : Real.arctan ((γ_src η₁ - γ_target x₁) / (η₁ - x₁)) =
        s₀ * (Real.sign (η₁ - x₁) * (Real.pi / 2) - Real.arctan ((η₁ - x₁) / y₂p x₁)) := by
      have hy₂_eq : γ_src η₁ - γ_target x₁ = s₀ * y₂p x₁ := by
        dsimp only [y₂p]; rw [← mul_assoc, ← sq, hs0_sq, one_mul]
      rw [← arctan_div_eq_sign hy₂_pos, hy₂_eq, mul_div_assoc]
      rcases hs₀ with rfl | rfl <;> simp
    have hkv : kernelV γ_target γ_src η₁ x₁ =
        -(Complex.I * (s₀ : ℂ) / 4) * (Real.sign (η₁ - x₁) : ℂ) + R x₁ := by
      dsimp only [R, u]
      rw [kernelV_apply, fundamentalKernelC_apply, fundamentalKernel_def, Complex.sub_re,
        Complex.sub_im, harc_id]
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi0]
      ring
    rw [hkv, add_div]
    push_cast
    ring
  have hsign := integral_annulus_sign_div_le (ξ := ξ₁) (r := r₁) (δ := δ) (η := η₁) hr₁ hδ hη_ne
  have hsign_int_C : IntegrableOn (fun x₁ : ℝ ↦ -(Complex.I * (s₀ : ℂ) / 4) *
      (((Real.sign (η₁ - x₁) / (x₁ - ξ₁) : ℝ) : ℂ))) S :=
    (Complex.ofRealCLM.integrable_comp hsign.1).const_mul _
  have hfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_annulus_V ξ₁ δ r₁
  have hinv_cont : ContinuousOn (fun x₁ : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) S :=
    continuousOn_inv_sub_annulus_V ξ₁ δ r₁ hδ
  have hgt_cont_mid : ContinuousOn γ_target (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) :=
    continuousOn_of_holderOn hMt_nn one_pos fun x hx y hy ↦ by
      simpa only [Real.rpow_one] using hgt_lip x (hsub hx) y (hsub hy)
  have hu_cont : ContinuousOn u (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) :=
    ((continuousOn_const.sub continuousOn_id).pow 2).add
      ((continuousOn_const.sub hgt_cont_mid).pow 2)
  have hy₂p_cont : ContinuousOn y₂p (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) :=
    continuousOn_const.mul (continuousOn_const.sub hgt_cont_mid)
  have hR_cont : ContinuousOn R (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) := by
    have hlog_c : ContinuousOn (fun x ↦ Real.log (u x)) (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) :=
      hu_cont.log fun x hx ↦ by
        have hy2 := hgap.trans_le (hgap_near x hx)
        have hy2sq : y₂p x ^ 2 = (γ_src η₁ - γ_target x) ^ 2 := by
          dsimp only [y₂p]; rw [mul_pow, hs0_sq, one_mul]
        have hu_pos : 0 < u x := by
          dsimp only [u]; linarith [sq_nonneg (η₁ - x), sq_pos_of_pos hy2]
        exact hu_pos.ne'
    have harc_c : ContinuousOn (fun x ↦ Real.arctan ((η₁ - x) / y₂p x))
        (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) :=
      Real.continuous_arctan.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).div hy₂p_cont fun x hx ↦
          (hgap.trans_le (hgap_near x hx)).ne')
    refine continuousOn_const.mul
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hlog_c)).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn harc_c)))
  have hR_int : IntegrableOn (fun x₁ : ℝ ↦ R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) S := by
    obtain ⟨xr, _, hxr⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨ξ₁, ⟨by linarith, by linarith⟩⟩ hR_cont.norm
    set Mr := max ‖R xr‖ 0
    have hmeas : AEStronglyMeasurable (fun x₁ : ℝ ↦ R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
        (volume.restrict S) :=
      (((hR_cont.mono hS_sub).aestronglyMeasurable hS_meas).mul
        (hinv_cont.aestronglyMeasurable hS_meas)).congr
        (.of_forall fun _ ↦ by simp [div_eq_mul_inv])
    refine Integrable.of_bound hmeas (Mr / δ) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x₁ hx₁
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm x₁ ξ₁]
    exact div_le_div₀ (le_max_right _ _)
      ((isMaxOn_iff.mp hxr x₁ (hS_sub hx₁)).trans (le_max_left _ _)) hδ hx₁.1.le
  have hae : (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) =ᵐ[volume.restrict S]
      fun x₁ : ℝ ↦ -(Complex.I * (s₀ : ℂ) / 4) *
        (((Real.sign (η₁ - x₁) / (x₁ - ξ₁) : ℝ) : ℂ)) + R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem hS_meas,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton η₁))] with x₁ hx₁ hne
    exact hdecomp x₁ hx₁ (by simpa using hne)
  have hint_S : IntegrableOn (fun x₁ : ℝ ↦ kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) S :=
    (hsign_int_C.add hR_int).congr hae.symm
  refine ⟨hint_S, ?_⟩
  obtain ⟨hRξ_int, hRξ_zero⟩ := integral_const_div_sub_annulus_zero ξ₁ δ r₁ hδ (R ξ₁)
  have hR_sub_int : IntegrableOn (fun x₁ : ℝ ↦ (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) S :=
    (hR_int.sub hRξ_int).congr_fun (fun _ _ ↦ (sub_div _ _ _).symm) hS_meas
  have hsplit_val : ∫ x₁ in S, kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) =
      -(Complex.I * (s₀ : ℂ) / 4) *
        ((∫ x₁ in S, Real.sign (η₁ - x₁) / (x₁ - ξ₁) : ℝ) : ℂ) +
        ∫ x₁ in S, (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    have heq_R : ∫ x₁ in S, R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) =
        ∫ x₁ in S, (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ) := by
      rw [show (fun x₁ : ℝ ↦ (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) =
          fun x₁ ↦ R x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) - R ξ₁ / ((x₁ - ξ₁ : ℝ) : ℂ) from
          funext fun x₁ ↦ sub_div _ _ _,
        integral_sub hR_int hRξ_int, hRξ_zero, sub_zero]
    have hc_real : ∫ x₁ in S, ((Real.sign (η₁ - x₁) / (x₁ - ξ₁) : ℝ) : ℂ) =
        ((∫ x₁ in S, Real.sign (η₁ - x₁) / (x₁ - ξ₁) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hsign.1
    rw [integral_congr_ae hae, integral_add hsign_int_C hR_int, integral_const_mul,
      hc_real, heq_R]
  have hsign_bd : ‖-(Complex.I * (s₀ : ℂ) / 4) *
      ((∫ x₁ in S, Real.sign (η₁ - x₁) / (x₁ - ξ₁) : ℝ) : ℂ)‖ ≤
      |Real.log r₁| / 2 + (1 / 2 : ℝ) * |Real.log (|η₁ - ξ₁|)| := by
    have hcoeff : ‖-(Complex.I * (s₀ : ℂ) / 4)‖ = 1 / 4 := by
      rw [norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hs0_abs]
      norm_num
    have hlog_bound : (if |η₁ - ξ₁| ≤ r₁ then 2 * Real.log (r₁ / |η₁ - ξ₁|) else 0) ≤
        2 * |Real.log r₁| + 2 * |Real.log (|η₁ - ξ₁|)| := by
      split_ifs with hle
      · have hη_pos : 0 < |η₁ - ξ₁| := abs_pos.mpr (sub_ne_zero.mpr hη_ne)
        rw [Real.log_div hr₁.ne' hη_pos.ne']
        linarith [le_abs_self (Real.log r₁), neg_le_abs (Real.log (|η₁ - ξ₁|))]
      · positivity
    rw [norm_mul, hcoeff, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hsign.2.trans hlog_bound
    linarith
  set L0 := (2 * Real.pi)⁻¹ * ((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2) +
      (M_tot + 2 * r₁ * Mt) / gap ^ 2)
  have hL0 : 0 ≤ L0 := by positivity
  have hR_bd : ‖∫ x₁ in S, (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤ 2 * r₁ * L0 := by
    have hpt_bd : ∀ᵐ x₁ ∂(volume.restrict S),
        ‖(R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤ L0 := by
      filter_upwards [ae_restrict_mem hS_meas] with x₁ hx₁
      have hne : x₁ ≠ ξ₁ := fun h0 ↦ by have h1 := hx₁.1; subst h0; simp at h1; linarith
      have hx_pos : 0 < |x₁ - ξ₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact (div_le_div_of_nonneg_right (hR_lip x₁ (hS_sub hx₁)) hx_pos.le).trans_eq
        (mul_div_cancel_right₀ L0 hx_pos.ne')
    have hfin_Icc : volume (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) < ⊤ := measure_Icc_lt_top
    have hle_const : ∫ x₁ in S, ‖(R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖ ≤
        L0 * volume.real (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) := by
      have h1 := setIntegral_mono_ae_restrict hR_sub_int.norm
        (integrableOn_const (hs := (measure_mono hS_sub).trans_lt hfin_Icc |>.ne)) hpt_bd
      have h2 : ∫ _ in S, L0 = L0 * volume.real S := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hvol : volume.real S ≤ volume.real (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) :=
        measureReal_mono hS_sub hfin_Icc.ne
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hvol hL0)
    have hvol_eq : volume.real (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) = 2 * r₁ := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    calc ‖∫ x₁ in S, (R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖
        ≤ ∫ x₁ in S, ‖(R x₁ - R ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ L0 * volume.real (Set.Icc (ξ₁ - r₁) (ξ₁ + r₁)) := hle_const
      _ = 2 * r₁ * L0 := by rw [hvol_eq]; ring
  rw [hsplit_val]
  have hcomb := (norm_add_le _ _).trans (add_le_add hsign_bd hR_bd)
  linarith

private lemma norm_cauchyPVTrunc_kernelV_offdiag_le {γ_target γ_src : ℝ → ℝ}
    {a₁ b₁ c d α s₀ : ℝ}
    (hac : a₁ < c) (hcd : c ≤ d) (hdb : d < b₁) (hα : 0 < α)
    (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hgt_h : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c' d', ∀ y ∈ Set.Icc c' d',
        |deriv γ_target x - deriv γ_target y| ≤ C * |x - y| ^ α)
    (hs₀_pos : ∀ x ∈ Set.Ioo a₁ b₁, 0 < s₀ * (γ_src x - γ_target x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ₁ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc a₁ b₁, η₁ ≠ ξ₁ → ∀ δ : ℝ, 0 < δ →
      ‖cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
        kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ‖ ≤
        K * (1 + |Real.log (|η₁ - ξ₁|)|) := by
  have hab : a₁ ≤ b₁ := by linarith
  set c' := (a₁ + c) / 2
  set d' := (d + b₁) / 2
  have hac' : a₁ < c' := by dsimp [c']; linarith
  have hcc' : c' < c := by dsimp [c']; linarith
  have hd'd : d < d' := by dsimp [d']; linarith
  have hd'b : d' < b₁ := by dsimp [d']; linarith
  have hc'd' : c' ≤ d' := by linarith
  have hcd'_Ioo : Set.Icc c' d' ⊆ Set.Ioo a₁ b₁ := fun x hx ↦
    ⟨hac'.trans_le hx.1, hx.2.trans_lt hd'b⟩
  have hcd'_Icc : Set.Icc c' d' ⊆ Set.Icc a₁ b₁ := hcd'_Ioo.trans Set.Ioo_subset_Icc_self
  obtain ⟨K₀, hK₀, hV_bd⟩ := norm_kernelV_le hab hgt_cont hgs_cont
  obtain ⟨B₀, hB₀, hlog_bd⟩ := (abs_log_integral_uniform_bound a₁ b₁).2
  have hgt_d_cont : ContinuousOn (deriv γ_target) (Set.Icc c' d') :=
    (continuousOn_deriv_of_holder hα hgt_h).mono hcd'_Ioo
  obtain ⟨zt, _, hzt⟩ := isCompact_Icc.exists_isMaxOn ⟨c', Set.left_mem_Icc.mpr hc'd'⟩
    hgt_d_cont.norm
  set Mt := max |deriv γ_target zt| 0
  have hMt_nn : 0 ≤ Mt := le_max_right _ _
  have hMt : ∀ x ∈ Set.Icc c' d', |deriv γ_target x| ≤ Mt := fun x hx ↦
    (isMaxOn_iff.mp hzt x hx).trans (le_max_left _ _)
  have hgt_lip := mvt_lip_bound hac' hd'b hgt_diff hMt
  obtain ⟨zg_s, _, hzg_s⟩ := isCompact_Icc.exists_isMaxOn ⟨a₁, Set.left_mem_Icc.mpr hab⟩
    hgs_cont.norm
  obtain ⟨zg_t, _, hzg_t⟩ := isCompact_Icc.exists_isMaxOn ⟨a₁, Set.left_mem_Icc.mpr hab⟩
    hgt_cont.norm
  set M_tot := max |γ_src zg_s| 0 + max |γ_target zg_t| 0
  have hM_tot_nn : 0 ≤ M_tot := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hM_tot : ∀ η₁ ∈ Set.Icc a₁ b₁, ∀ x ∈ Set.Icc c' d', |γ_src η₁ - γ_target x| ≤ M_tot := by
    intro η₁ hη₁ x hx
    have h1 : |γ_src η₁| ≤ max |γ_src zg_s| 0 :=
      (isMaxOn_iff.mp hzg_s η₁ hη₁).trans (le_max_left _ _)
    have h2 : |γ_target x| ≤ max |γ_target zg_t| 0 :=
      (isMaxOn_iff.mp hzg_t x (hcd'_Icc hx)).trans (le_max_left _ _)
    linarith [abs_sub (γ_src η₁) (γ_target x)]
  have hgap_cont : ContinuousOn (fun x : ℝ ↦ s₀ * (γ_src x - γ_target x)) (Set.Icc c' d') :=
    continuousOn_const.mul ((hgs_cont.mono hcd'_Icc).sub (hgt_cont.mono hcd'_Icc))
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨c', Set.left_mem_Icc.mpr hc'd'⟩ hgap_cont
  set gap₀ := s₀ * (γ_src z_min - γ_target z_min)
  have hgap₀_pos : 0 < gap₀ := hs₀_pos z_min (hcd'_Ioo hz_min_mem)
  have hgap₀_min : ∀ x ∈ Set.Icc c' d', gap₀ ≤ s₀ * (γ_src x - γ_target x) := fun x hx ↦
    isMinOn_iff.mp hz_min x hx
  have hunif : UniformContinuousOn γ_src (Set.Icc c' d') :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hgs_cont.mono hcd'_Icc)
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ :=
    Metric.uniformContinuousOn_iff.mp hunif (gap₀ / 4) (by positivity)
  set r₁ := min (min (c - c') (d' - d) / 3) (min (δ_s / 3) (gap₀ / (4 * (Mt + 1))))
  have hr₁ : 0 < r₁ :=
    lt_min (div_pos (lt_min (sub_pos.mpr hcc') (sub_pos.mpr hd'd)) (by norm_num))
      (lt_min (div_pos hδ_s_pos (by norm_num)) (div_pos hgap₀_pos (by positivity)))
  set gap := gap₀ / 2
  have hgap : 0 < gap := half_pos hgap₀_pos
  set C_out := r₁⁻¹ * (2 * Real.pi)⁻¹ * (B₀ + K₀ * (b₁ - a₁))
  set C_near_c := 2 * r₁ * ((2 * Real.pi)⁻¹ * ((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2) +
      (M_tot + 2 * r₁ * Mt) / gap ^ 2)) + |Real.log r₁| / 2
  set K_const := max (C_out + max ((1 + Mt) / Real.pi) C_near_c) 0
  set K := max K_const (1 / 2 : ℝ)
  have hK_nn : 0 ≤ K := le_trans (by norm_num) (le_max_right K_const (1 / 2 : ℝ))
  refine ⟨K, hK_nn, fun ξ₁ hξ₁ η₁ hη₁ hη_ne δ hδ ↦ ?_⟩
  have h3r1 : 3 * r₁ ≤ min (c - c') (d' - d) := by
    have h := min_le_left (min (c - c') (d' - d) / 3) (min (δ_s / 3) (gap₀ / (4 * (Mt + 1))))
    dsimp only [r₁] at h ⊢
    linarith
  have hr1_c : 3 * r₁ ≤ c - c' := h3r1.trans (min_le_left _ _)
  have hr1_d : 3 * r₁ ≤ d' - d := h3r1.trans (min_le_right _ _)
  have hsub_mid : Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) ⊆ Set.Icc c' d' := fun x hx ↦
    ⟨by linarith [hξ₁.1, hx.1, hr1_c, hr₁], by linarith [hξ₁.2, hx.2, hr1_d, hr₁]⟩
  have hsub_ab : Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) ⊆ Set.Icc a₁ b₁ := hsub_mid.trans hcd'_Icc
  have hout := outer_annulus_kernelV_le ξ₁ δ hab hr₁ hgt_cont hgs_cont hη₁ hK₀ hV_bd
    (hlog_bd η₁ hη₁)
  rcases lt_or_ge (2 * r₁) |η₁ - ξ₁| with hfar | hnear
  · have hin := inner_far_eta_le (γ_src := γ_src) hr₁ hδ hac' hd'b hgt_diff hMt hMt_nn hsub_mid hfar
    have hnorm : ‖cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
        kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ‖ ≤
        (1 + Mt) / Real.pi + r₁⁻¹ * (2 * Real.pi)⁻¹ * (B₀ + K₀ * (b₁ - a₁)) := by
      rw [cauchyPVTrunc_indicator_eq_add_annulus_outer hsub_ab hin.1 hout.1]
      exact (norm_add_le _ _).trans (add_le_add hin.2 hout.2)
    have hK_le : ‖cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
        kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ‖ ≤ K := by
      have h1 : (1 + Mt) / Real.pi ≤ max ((1 + Mt) / Real.pi) C_near_c := le_max_left _ _
      have h2 : C_out + max ((1 + Mt) / Real.pi) C_near_c ≤ K_const := le_max_left _ _
      have h3 : K_const ≤ K := le_max_left _ _
      linarith
    have h1_le : 1 ≤ 1 + |Real.log (|η₁ - ξ₁|)| := le_add_of_nonneg_right (abs_nonneg _)
    calc ‖cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
          kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ‖
        ≤ K := hK_le
      _ ≤ K * (1 + |Real.log (|η₁ - ξ₁|)|) := le_mul_of_one_le_right hK_nn h1_le
  · have hη_abs := abs_sub_le_iff.mp hnear
    have hη_mid : η₁ ∈ Set.Icc c' d' :=
      ⟨by linarith [hξ₁.1, hη_abs.2, hr1_c, hr₁], by linarith [hξ₁.2, hη_abs.1, hr1_d, hr₁]⟩
    have hξ_mid : ξ₁ ∈ Set.Icc c' d' := hsub_mid ⟨by linarith, by linarith⟩
    have hη_dist_δ : |η₁ - ξ₁| < δ_s := by
      have h1 : r₁ ≤ δ_s / 3 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hsrc_diff : |γ_src η₁ - γ_src ξ₁| < gap₀ / 4 := by
      simpa only [Real.dist_eq] using hδ_s η₁ hη_mid ξ₁ hξ_mid hη_dist_δ
    have hr1_gap : Mt * r₁ ≤ gap₀ / 4 := by
      have h1 : r₁ ≤ gap₀ / (4 * (Mt + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : Mt * r₁ ≤ Mt * (gap₀ / (4 * (Mt + 1))) := mul_le_mul_of_nonneg_left h1 hMt_nn
      have h3 : Mt * (gap₀ / (4 * (Mt + 1))) ≤ gap₀ / 4 := by
        rw [show Mt * (gap₀ / (4 * (Mt + 1))) = (Mt / (Mt + 1)) * (gap₀ / 4) by field_simp]
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [div_le_one (by positivity)]; linarith
      exact h2.trans h3
    have hgap_near : ∀ x₁ ∈ Set.Icc (ξ₁ - r₁) (ξ₁ + r₁),
        gap ≤ s₀ * (γ_src η₁ - γ_target x₁) := by
      intro x₁ hx₁
      have hx₁_mid := hsub_mid hx₁
      have hxt_diff : |γ_target x₁ - γ_target ξ₁| ≤ Mt * r₁ := by
        have hx1_r : |x₁ - ξ₁| ≤ r₁ :=
          abs_sub_le_iff.mpr ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
        exact (hgt_lip x₁ hx₁_mid ξ₁ hξ_mid).trans (mul_le_mul_of_nonneg_left hx1_r hMt_nn)
      have hs0_abs : |s₀| = 1 := by rcases hs₀ with rfl | rfl <;> norm_num
      have hdiff_s : |s₀ * (γ_src η₁ - γ_target x₁) - s₀ * (γ_src ξ₁ - γ_target ξ₁)| ≤
          gap₀ / 2 := by
        rw [show s₀ * (γ_src η₁ - γ_target x₁) - s₀ * (γ_src ξ₁ - γ_target ξ₁) =
            s₀ * ((γ_src η₁ - γ_src ξ₁) - (γ_target x₁ - γ_target ξ₁)) by ring,
          abs_mul, hs0_abs, one_mul]
        have htri := abs_sub (γ_src η₁ - γ_src ξ₁) (γ_target x₁ - γ_target ξ₁)
        linarith
      dsimp only [gap]
      linarith [(abs_le.mp hdiff_s).1, hgap₀_min ξ₁ hξ_mid]
    have hin := inner_near_offdiag_le hr₁ hδ hgap hMt_nn hM_tot_nn hs₀ hgt_lip (hM_tot η₁ hη₁)
      hsub_mid hnear hη_ne hgap_near
    have hnorm : ‖cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
        kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ‖ ≤
        (2 * r₁ * ((2 * Real.pi)⁻¹ * ((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2) +
            (M_tot + 2 * r₁ * Mt) / gap ^ 2)) + |Real.log r₁| / 2) +
          (1 / 2 : ℝ) * |Real.log (|η₁ - ξ₁|)| +
          r₁⁻¹ * (2 * Real.pi)⁻¹ * (B₀ + K₀ * (b₁ - a₁)) := by
      rw [cauchyPVTrunc_indicator_eq_add_annulus_outer hsub_ab hin.1 hout.1]
      exact (norm_add_le _ _).trans (add_le_add hin.2 hout.2)
    have h1 : C_near_c ≤ max ((1 + Mt) / Real.pi) C_near_c := le_max_right _ _
    have h2 : C_out + max ((1 + Mt) / Real.pi) C_near_c ≤ K_const := le_max_left _ _
    have h3 : K_const ≤ K := le_max_left _ _
    have h4 : (1 / 2 : ℝ) ≤ K := le_max_right _ _
    have hsum_K : C_near_c + C_out ≤ K := by linarith
    have hlog_nn : 0 ≤ |Real.log (|η₁ - ξ₁|)| := abs_nonneg _
    dsimp only [C_out, C_near_c] at hsum_K
    calc ‖cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
          kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ‖
        ≤ (2 * r₁ * ((2 * Real.pi)⁻¹ * ((5 * r₁ + 2 * M_tot * Mt) / (2 * gap ^ 2) +
            (M_tot + 2 * r₁ * Mt) / gap ^ 2)) + |Real.log r₁| / 2) +
          (1 / 2 : ℝ) * |Real.log (|η₁ - ξ₁|)| +
          r₁⁻¹ * (2 * Real.pi)⁻¹ * (B₀ + K₀ * (b₁ - a₁)) := hnorm
      _ ≤ K + K * |Real.log (|η₁ - ξ₁|)| := by
          linarith [mul_le_mul_of_nonneg_right h4 hlog_nn]
      _ = K * (1 + |Real.log (|η₁ - ξ₁|)|) := by ring

/-- Uniform-in-`(ξ₁, η₁, δ)` `O(1 + |log |η₁ - ξ₁||)` estimate for the truncated Cauchy principal
value `cauchyPVTrunc` of `x₁ ↦ kernelV γ_target γ_src η₁ x₁ / (x₁ - ξ₁)` across every compact
interior subinterval `[c, d] ⊂ (a₁, b₁)` when `γ_src = γ_target` or the two graphs are strictly
separated on `(a₁, b₁)`. -/
theorem norm_cauchyPVTrunc_kernelV_le {γ_target γ_src : ℝ → ℝ} {a₁ b₁ c d α : ℝ}
    (hac : a₁ < c) (hdb : d < b₁) (hα : 0 < α)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hgt_h : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c' d', ∀ y ∈ Set.Icc c' d',
        |deriv γ_target x - deriv γ_target y| ≤ C * |x - y| ^ α)
    (hsep : γ_src = γ_target ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_target x < γ_src x) ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_src x < γ_target x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ₁ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc a₁ b₁, η₁ ≠ ξ₁ → ∀ δ : ℝ, 0 < δ →
      ‖cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
        kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ‖ ≤
        K * (1 + |Real.log (|η₁ - ξ₁|)|) := by
  rcases lt_or_ge d c with hdc | hcd
  · exact ⟨0, le_rfl, fun ξ₁ hξ₁ ↦ False.elim (by linarith [hξ₁.1, hξ₁.2, hdc])⟩
  rcases hsep with rfl | hlt | hgt
  · have hab : a₁ ≤ b₁ := by linarith
    set c' := (a₁ + c) / 2
    set d' := (d + b₁) / 2
    have hac' : a₁ < c' := by dsimp [c']; linarith
    have hcc' : c' < c := by dsimp [c']; linarith
    have hd'd : d < d' := by dsimp [d']; linarith
    have hd'b : d' < b₁ := by dsimp [d']; linarith
    have hc'd' : c' ≤ d' := by linarith
    have hcd'_Ioo : Set.Icc c' d' ⊆ Set.Ioo a₁ b₁ := fun x hx ↦
      ⟨hac'.trans_le hx.1, hx.2.trans_lt hd'b⟩
    obtain ⟨K₀, hK₀, hV_bd⟩ := norm_kernelV_le hab hgt_cont hgt_cont
    obtain ⟨B₀, _, hlog_bd⟩ := (abs_log_integral_uniform_bound a₁ b₁).2
    obtain ⟨C_log, hC_log_pos, hC_log_bd⟩ := integral_annulus_log_div_le
    obtain ⟨C_h, hC_h_nn, hC_h⟩ := hgt_h c' d' hac' hd'b
    have hgt_d_cont : ContinuousOn (deriv γ_src) (Set.Icc c' d') :=
      (continuousOn_deriv_of_holder hα hgt_h).mono hcd'_Ioo
    obtain ⟨zt, _, hzt⟩ := isCompact_Icc.exists_isMaxOn ⟨c', Set.left_mem_Icc.mpr hc'd'⟩
      hgt_d_cont.norm
    set Mt := max |deriv γ_src zt| 0
    have hMt_nn : 0 ≤ Mt := le_max_right _ _
    have hMt : ∀ x ∈ Set.Icc c' d', |deriv γ_src x| ≤ Mt := fun x hx ↦
      (isMaxOn_iff.mp hzt x hx).trans (le_max_left _ _)
    set r₁ := min (c - c') (d' - d) / 3
    have hr₁ : 0 < r₁ := div_pos (lt_min (sub_pos.mpr hcc') (sub_pos.mpr hd'd)) (by norm_num)
    set C_out := r₁⁻¹ * (2 * Real.pi)⁻¹ * (B₀ + K₀ * (b₁ - a₁))
    set C_diag := C_log / (2 * Real.pi) + (3 * C_h * r₁ ^ α) / (2 * Real.pi * α)
    set K := max (C_out + max ((1 + Mt) / Real.pi) C_diag) 0
    have hK_nn : 0 ≤ K := le_max_right _ _
    refine ⟨K, hK_nn, fun ξ₁ hξ₁ η₁ hη₁ hη_ne δ hδ ↦ ?_⟩
    have h3r1 : 3 * r₁ ≤ min (c - c') (d' - d) := by dsimp only [r₁]; linarith
    have hr1_c : 3 * r₁ ≤ c - c' := h3r1.trans (min_le_left _ _)
    have hr1_d : 3 * r₁ ≤ d' - d := h3r1.trans (min_le_right _ _)
    have hsub_mid : Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) ⊆ Set.Icc c' d' := fun x hx ↦
      ⟨by linarith [hξ₁.1, hx.1, hr1_c, hr₁], by linarith [hξ₁.2, hx.2, hr1_d, hr₁]⟩
    have hsub_ab : Set.Icc (ξ₁ - r₁) (ξ₁ + r₁) ⊆ Set.Icc a₁ b₁ :=
      hsub_mid.trans (hcd'_Ioo.trans Set.Ioo_subset_Icc_self)
    have hout := outer_annulus_kernelV_le ξ₁ δ hab hr₁ hgt_cont hgt_cont hη₁ hK₀ hV_bd
      (hlog_bd η₁ hη₁)
    have hK_le : ‖cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
        kernelV γ_src γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ‖ ≤ K := by
      rcases lt_or_ge (2 * r₁) |η₁ - ξ₁| with hfar | hnear
      · have hin := inner_far_eta_le (γ_src := γ_src) hr₁ hδ hac' hd'b hgt_diff hMt hMt_nn
          hsub_mid hfar
        rw [cauchyPVTrunc_indicator_eq_add_annulus_outer hsub_ab hin.1 hout.1]
        have hnorm := (norm_add_le _ _).trans (add_le_add hin.2 hout.2)
        have h1 : (1 + Mt) / Real.pi ≤ max ((1 + Mt) / Real.pi) C_diag := le_max_left _ _
        have h2 : C_out + max ((1 + Mt) / Real.pi) C_diag ≤ K := le_max_left _ _
        linarith
      · have hη_abs := abs_sub_le_iff.mp hnear
        have hη_mid : η₁ ∈ Set.Icc c' d' :=
          ⟨by linarith [hξ₁.1, hη_abs.2, hr1_c, hr₁], by linarith [hξ₁.2, hη_abs.1, hr1_d, hr₁]⟩
        have hin := inner_near_diag_le hr₁ hδ hac' hd'b hC_h_nn hα hgt_diff hC_h hsub_mid hη_mid
          hη_ne (hC_log_bd ξ₁ r₁ δ η₁ hr₁ hδ hη_ne)
        rw [cauchyPVTrunc_indicator_eq_add_annulus_outer hsub_ab hin.1 hout.1]
        have hnorm := (norm_add_le _ _).trans (add_le_add hin.2 hout.2)
        have h1 : C_diag ≤ max ((1 + Mt) / Real.pi) C_diag := le_max_right _ _
        have h2 : C_out + max ((1 + Mt) / Real.pi) C_diag ≤ K := le_max_left _ _
        linarith
    exact hK_le.trans (le_mul_of_one_le_right hK_nn (le_add_of_nonneg_right (abs_nonneg _)))
  · exact norm_cauchyPVTrunc_kernelV_offdiag_le hac hcd hdb hα (Or.inl rfl)
      hgt_cont hgs_cont hgt_diff hgt_h fun x hx ↦ by simpa using sub_pos.mpr (hlt x hx)
  · exact norm_cauchyPVTrunc_kernelV_offdiag_le hac hcd hdb hα (Or.inr rfl)
      hgt_cont hgs_cont hgt_diff hgt_h fun x hx ↦ by
        rw [neg_one_mul, neg_sub]; exact sub_pos.mpr (hgt x hx)

/-- Uniform `O(1 + |log |η₁ - ξ₁||)` pointwise bound for `kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁`
across every compact interior subinterval `[c, d] ⊂ (a₁, b₁)`. -/
theorem norm_kernelVPV_le {γ_target γ_src : ℝ → ℝ} {a₁ b₁ c d α : ℝ}
    (hac : a₁ < c) (hdb : d < b₁) (hα : 0 < α)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hgt_h : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c' d', ∀ y ∈ Set.Icc c' d',
        |deriv γ_target x - deriv γ_target y| ≤ C * |x - y| ^ α)
    (hsep : γ_src = γ_target ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_target x < γ_src x) ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_src x < γ_target x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ₁ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc a₁ b₁, η₁ ≠ ξ₁ →
      ‖kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁‖ ≤ K * (1 + |Real.log (|η₁ - ξ₁|)|) := by
  obtain ⟨K, hK_nn, hK⟩ := norm_cauchyPVTrunc_kernelV_le hac hdb hα hgt_cont hgs_cont
    hgt_diff hgt_h hsep
  refine ⟨K, hK_nn, fun ξ₁ hξ₁ η₁ hη₁ hη_ne ↦ ?_⟩
  have hξ_Ioo : ξ₁ ∈ Set.Ioo a₁ b₁ := ⟨hac.trans_le hξ₁.1, hξ₁.2.trans_lt hdb⟩
  have hpv := hasCauchyPV_kernelV hξ_Ioo hη₁ hη_ne hα hgt_cont hgs_cont hgt_diff hgt_h
  rw [hasCauchyPV_def] at hpv
  exact le_of_tendsto hpv.norm (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hK ξ₁ hξ₁ η₁ hη₁ hη_ne δ hδ)

end Papers.arxiv_0807_1697

end
