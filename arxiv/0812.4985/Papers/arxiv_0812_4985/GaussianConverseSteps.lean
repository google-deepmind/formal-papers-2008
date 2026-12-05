module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Chung, S. Sridharan, S. Vishwanath, C.
   S. Hwang, "On the Capacity of Partially Cognitive Radios", arXiv:0812.4985 (v1),
   https://arxiv.org/abs/0812.4985. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0812_4985.GaussianConverseEntropy
public import Papers.arxiv_0812_4985.GaussianOuterBound
public import Papers.arxiv_0812_4985.DMCMarkov

import PaperLib.InformationTheory.Entropy.Euclidean
import PaperLib.InformationTheory.FisherInformation.StamInequality
import PaperLib.InformationTheory.KullbackLeibler.VariationalEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Operational Finite-Blocklength Converse Bounds for the Gaussian Channel

Develops the closedness of `gaussianOuterRegion` and the finite-blocklength operational Fano,
data-processing, Jensen, Gaussian convolution, and finite-mixture entropy helpers for the
Gaussian weak partially cognitive radio channel (`arXiv:0812.4985v1`, Section III.B, Theorem 2).

## Main declarations

- **Closedness of $\mathcal{R}_{out}$**: `continuousOn_gaussianOuterR0Bound`,
  `continuousOn_gaussianOuterSumBound`, `continuousOn_gaussianOuterR2Bound`,
  `isCompact_biUnion_gaussianOuterSlice`, `gaussianOuterRegion_isClosed`.
- **Fano, Jensen, and Gaussian convolution helpers**:
  `shannonEntropyReal_sub_fano_le_toReal_mutualInfo`,
  `add_shannonEntropyReal_sub_fano_le_toReal_mutualInfo_prod`, `avg_binEntropy_le`, `avg_log_le`,
  `half_log_two_pi_exp_le_diffEntropy_conv_gaussianReal`,
  `inv_nat_mul_relDiffEntropy_finGaussMix_le`,
  `integral_finGaussPrefixPost_comp_finGaussPrefixMix`,
  `sum_sub_sq_eq_sum_sub_mean_sq_add`, `anova_prod_avg_sq`.
- **Operational Fano and finite Gaussian mixture helpers**: `shannonEntropyReal_uniformFintype`,
  `finGaussMix_real_event`, `finGaussMix_comp_eq_prod`, `uniformFintype_prod_toMeasure`,
  `relDiffEntropy_finGaussMix_add_const`, `gaussCode_r0_sum_fano_entropies`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_0812_4985

/-! ### 1. Closedness of `gaussianOuterRegion` -/

section OuterRegionClosed

private lemma gaussianOuterR0Bound_le_max {P₁ P₂ b α β : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    gaussianOuterR0Bound P₁ P₂ b α β ≤
      2⁻¹ * Real.log (1 + (P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (P₁ * P₂))) := by
  rw [gaussianOuterR0Bound_def]
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hden : 1 ≤ 1 + b ^ 2 * α * P₂ := by
    linarith [mul_nonneg (mul_nonneg (sq_nonneg b) hα.1) hP₂]
  have hnum_le : β * P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂) ≤
      P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (P₁ * P₂) := by
    have h1 : β * P₁ ≤ 1 * P₁ := mul_le_mul_of_nonneg_right hβ.2 hP₁
    have h2 : b ^ 2 * (1 - α) * P₂ ≤ b ^ 2 * 1 * P₂ := by
      have : (1 - α) * P₂ ≤ 1 * P₂ := mul_le_mul_of_nonneg_right (by linarith [hα.1]) hP₂
      nlinarith [sq_nonneg b]
    have h3 : β * (1 - α) * P₁ * P₂ ≤ 1 * 1 * P₁ * P₂ := by
      have hba : β * (1 - α) ≤ 1 := by nlinarith [hβ.1, hβ.2, hα.1, hα.2]
      have hpp : 0 ≤ P₁ * P₂ := mul_nonneg hP₁ hP₂
      calc β * (1 - α) * P₁ * P₂ = (β * (1 - α)) * (P₁ * P₂) := by ring
        _ ≤ 1 * (P₁ * P₂) := mul_le_mul_of_nonneg_right hba hpp
        _ = 1 * 1 * P₁ * P₂ := by ring
    have hsq : Real.sqrt (β * (1 - α) * P₁ * P₂) ≤ Real.sqrt (P₁ * P₂) := by
      simpa using Real.sqrt_le_sqrt h3
    linarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 2 * b)]
  have hdiv_le :
      (β * P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) /
        (1 + b ^ 2 * α * P₂) ≤ P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (P₁ * P₂) := by
    rw [div_le_iff₀ (by linarith)]
    have hnum_nn : 0 ≤ β * P₁ + b ^ 2 * (1 - α) * P₂ +
        2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂) := by
      have := hβ.1; positivity
    calc β * P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)
        ≤ (β * P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) *
            (1 + b ^ 2 * α * P₂) := le_mul_of_one_le_right hnum_nn hden
      _ ≤ (P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (P₁ * P₂)) * (1 + b ^ 2 * α * P₂) :=
          mul_le_mul_of_nonneg_right hnum_le (by linarith)
  have hlog : Real.log (1 + (β * P₁ + b ^ 2 * (1 - α) * P₂ +
      2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) / (1 + b ^ 2 * α * P₂)) ≤
      Real.log (1 + (P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (P₁ * P₂))) := by
    refine Real.log_le_log ?_ (by linarith)
    have := hβ.1; have := hα.1; positivity
  linarith

private lemma gaussianOuterSumBound_le_max {P₁ P₂ b α β : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb : 0 ≤ b) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    gaussianOuterSumBound P₁ P₂ b α β ≤
      2⁻¹ * Real.log (1 + (P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (P₁ * P₂))) := by
  have hle : gaussianOuterSumBound P₁ P₂ b α β ≤ gaussianOuterSumBound P₁ P₂ b α 1 := by
    rw [gaussianOuterSumBound_def, gaussianOuterSumBound_def]
    have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have hden : 0 < 1 + b ^ 2 * α * P₂ := by have := hα.1; positivity
    have hsq : Real.sqrt (β * (1 - α) * P₁ * P₂) ≤ Real.sqrt (1 * (1 - α) * P₁ * P₂) :=
      Real.sqrt_le_sqrt (by
        have : 0 ≤ (1 - α) * P₁ * P₂ := mul_nonneg (mul_nonneg h1mα hP₁) hP₂
        calc β * (1 - α) * P₁ * P₂ = β * ((1 - α) * P₁ * P₂) := by ring
          _ ≤ 1 * ((1 - α) * P₁ * P₂) := mul_le_mul_of_nonneg_right hβ.2 this
          _ = 1 * (1 - α) * P₁ * P₂ := by ring)
    have hdiv : (P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) /
        (1 + b ^ 2 * α * P₂) ≤
        (P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (1 * (1 - α) * P₁ * P₂)) /
          (1 + b ^ 2 * α * P₂) :=
      div_le_div_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 2 * b)]) hden.le
    have hnum0 : 0 ≤ P₁ + b ^ 2 * (1 - α) * P₂ + 2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂) := by
      positivity
    have hlog : Real.log (1 + (P₁ + b ^ 2 * (1 - α) * P₂ +
        2 * b * Real.sqrt (β * (1 - α) * P₁ * P₂)) / (1 + b ^ 2 * α * P₂)) ≤
        Real.log (1 + (P₁ + b ^ 2 * (1 - α) * P₂ +
        2 * b * Real.sqrt (1 * (1 - α) * P₁ * P₂)) / (1 + b ^ 2 * α * P₂)) :=
      Real.log_le_log (by linarith [div_nonneg hnum0 hden.le]) (by linarith)
    linarith
  have hsum_eq : gaussianOuterSumBound P₁ P₂ b α 1 = gaussianOuterR0Bound P₁ P₂ b α 1 := by
    rw [gaussianOuterSumBound_def, gaussianOuterR0Bound_def, one_mul, one_mul]
  rw [hsum_eq] at hle
  exact hle.trans (gaussianOuterR0Bound_le_max hP₁ hP₂ hb hα ⟨zero_le_one, le_rfl⟩)

private lemma gaussianOuterR2Bound_le_max {P₂ α : ℝ} (hP₂ : 0 ≤ P₂)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    gaussianOuterR2Bound P₂ α ≤ 2⁻¹ * Real.log (1 + P₂) := by
  rw [gaussianOuterR2Bound_def]
  have hmul : α * P₂ ≤ 1 * P₂ := mul_le_mul_of_nonneg_right hα.2 hP₂
  have hlog : Real.log (1 + α * P₂) ≤ Real.log (1 + P₂) :=
    Real.log_le_log (by linarith [mul_nonneg hα.1 hP₂]) (by linarith)
  linarith

/-- Continuity of `gaussianOuterR0Bound P₁ P₂ b` on `[0, 1] × [0, 1]`. -/
theorem continuousOn_gaussianOuterR0Bound (P₁ P₂ b : ℝ) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb : 0 ≤ b) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussianOuterR0Bound P₁ P₂ b p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hden_pos : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 < 1 + b ^ 2 * p.1 * P₂ := by
    intro p hp; have := hp.1.1; positivity
  have hnum_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      0 ≤ p.2 * P₁ + b ^ 2 * (1 - p.1) * P₂ +
        2 * b * Real.sqrt (p.2 * (1 - p.1) * P₁ * P₂) := by
    intro p hp; have := hp.2.1; have := sub_nonneg.mpr hp.1.2; positivity
  simp_rw [gaussianOuterR0Bound_def]
  refine continuousOn_const.mul (ContinuousOn.log (continuousOn_const.add ?_) fun p hp ↦ ?_)
  · refine ContinuousOn.div ?_ (by fun_prop) fun p hp ↦ (hden_pos p hp).ne'
    have hsqrt : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 * (1 - p.1) * P₁ * P₂))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      Continuous.continuousOn (by fun_prop)
    exact (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 * P₁ + b ^ 2 * (1 - p.1) * P₂) _).add
      (continuousOn_const.mul hsqrt)
  · have := div_nonneg (hnum_nn p hp) (hden_pos p hp).le
    linarith

/-- Continuity of `gaussianOuterSumBound P₁ P₂ b` on `[0, 1] × [0, 1]`. -/
theorem continuousOn_gaussianOuterSumBound (P₁ P₂ b : ℝ) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb : 0 ≤ b) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussianOuterSumBound P₁ P₂ b p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hden_pos : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 < 1 + b ^ 2 * p.1 * P₂ := by
    intro p hp; have := hp.1.1; positivity
  have hnum_nn : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      0 ≤ P₁ + b ^ 2 * (1 - p.1) * P₂ +
        2 * b * Real.sqrt (p.2 * (1 - p.1) * P₁ * P₂) := by
    intro p hp; have := hp.2.1; have := sub_nonneg.mpr hp.1.2; positivity
  simp_rw [gaussianOuterSumBound_def]
  refine continuousOn_const.mul (ContinuousOn.log (continuousOn_const.add ?_) fun p hp ↦ ?_)
  · refine ContinuousOn.div ?_ (by fun_prop) fun p hp ↦ (hden_pos p hp).ne'
    have hsqrt : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 * (1 - p.1) * P₁ * P₂))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      Continuous.continuousOn (by fun_prop)
    exact (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ P₁ + b ^ 2 * (1 - p.1) * P₂) _).add
      (continuousOn_const.mul hsqrt)
  · have := div_nonneg (hnum_nn p hp) (hden_pos p hp).le
    linarith

/-- Continuity of `gaussianOuterR2Bound P₂` on `[0, 1] × [0, 1]`. -/
theorem continuousOn_gaussianOuterR2Bound (P₂ : ℝ) (hP₂ : 0 ≤ P₂) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussianOuterR2Bound P₂ p.1)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  simp_rw [gaussianOuterR2Bound_def]
  refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun p hp ↦ ?_)
  have := hp.1.1; positivity

/-- For $P_1, P_2, b \ge 0$, the union of outer slices over $(\alpha, \beta) \in [0, 1]^2$ is
compact in $\mathbb{R}^3$. -/
theorem isCompact_biUnion_gaussianOuterSlice {P₁ P₂ b : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hb : 0 ≤ b) (μ : ℝ) :
    IsCompact (⋃ α ∈ Set.Icc (0 : ℝ) 1, ⋃ β ∈ Set.Icc (0 : ℝ) 1,
      gaussianOuterSlice P₁ P₂ b μ α β) := by
  set I2 : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  set M₁ : ℝ := 2⁻¹ * Real.log (1 + (P₁ + b ^ 2 * P₂ + 2 * b * Real.sqrt (P₁ * P₂)))
  set M₂ : ℝ := 2⁻¹ * Real.log (1 + P₂)
  set box : Set (ℝ × ℝ × ℝ) := Set.Icc 0 M₁ ×ˢ (Set.Icc 0 M₁ ×ˢ Set.Icc 0 M₂)
  have hI2_comp : IsCompact I2 := isCompact_Icc.prod isCompact_Icc
  have hbox_comp : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let g : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ × ℝ := fun x ↦
    (x.2.1 - gaussianOuterR0Bound P₁ P₂ b x.1.1 x.1.2,
      (x.2.1 + x.2.2.1) - gaussianOuterSumBound P₁ P₂ b x.1.1 x.1.2,
      x.2.2.2 - gaussianOuterR2Bound P₂ x.1.1,
      μ * x.2.1 - x.2.2.1)
  let T : Set (ℝ × ℝ × ℝ × ℝ) := Set.Iic 0 ×ˢ (Set.Iic 0 ×ˢ (Set.Iic 0 ×ˢ Set.Iic 0))
  set S : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) := (I2 ×ˢ box) ∩ g ⁻¹' T
  have hcont_g : ContinuousOn g (I2 ×ˢ box) := by
    have hf₀ : ContinuousOn
        (fun x : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ gaussianOuterR0Bound P₁ P₂ b x.1.1 x.1.2)
        (I2 ×ˢ box) :=
      (continuousOn_gaussianOuterR0Bound P₁ P₂ b hP₁ hP₂ hb).comp
        continuousOn_fst (fun _ hx ↦ hx.1)
    have hfs : ContinuousOn
        (fun x : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ gaussianOuterSumBound P₁ P₂ b x.1.1 x.1.2)
        (I2 ×ˢ box) :=
      (continuousOn_gaussianOuterSumBound P₁ P₂ b hP₁ hP₂ hb).comp
        continuousOn_fst (fun _ hx ↦ hx.1)
    have hf₂ : ContinuousOn
        (fun x : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ gaussianOuterR2Bound P₂ x.1.1) (I2 ×ˢ box) :=
      (continuousOn_gaussianOuterR2Bound P₂ hP₂).comp continuousOn_fst (fun _ hx ↦ hx.1)
    exact ((continuous_fst.comp continuous_snd).continuousOn.sub hf₀).prodMk
      ((((continuous_fst.comp continuous_snd).add
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn.sub hfs).prodMk
      (((continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn.sub hf₂).prodMk
      ((continuous_const.mul (continuous_fst.comp continuous_snd)).continuousOn.sub
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn)))
  have hT_closed : IsClosed T :=
    isClosed_Iic.prod (isClosed_Iic.prod (isClosed_Iic.prod isClosed_Iic))
  have hS_closed : IsClosed S :=
    hcont_g.preimage_isClosed_of_isClosed (hI2_comp.isClosed.prod hbox_comp.isClosed) hT_closed
  have hS_comp : IsCompact S :=
    IsCompact.of_isClosed_subset (hI2_comp.prod hbox_comp) hS_closed (fun _ hx ↦ hx.1)
  have himg : Prod.snd '' S =
      ⋃ α ∈ Set.Icc (0 : ℝ) 1, ⋃ β ∈ Set.Icc (0 : ℝ) 1,
        gaussianOuterSlice P₁ P₂ b μ α β := by
    ext R
    simp only [Set.mem_image, S, Set.mem_inter_iff, Set.mem_preimage, T, g, Set.mem_prod,
      Set.mem_Iic, sub_nonpos, Set.mem_iUnion, exists_prop, mem_gaussianOuterSlice_iff]
    constructor
    · rintro ⟨⟨⟨α, β⟩, y⟩, ⟨⟨⟨hα, hβ⟩, ⟨⟨hy1, _⟩, ⟨hy21, _⟩, ⟨hy22, _⟩⟩⟩, h0, hs, h2, hμ⟩, rfl⟩
      exact ⟨α, hα, β, hβ, hy1, hy21, hy22, h0, hs, h2, hμ⟩
    · rintro ⟨α, hα, β, hβ, hR0, hR1, hR2, h0, hs, h2, hμ⟩
      have h0M : R.1 ≤ M₁ := h0.trans (gaussianOuterR0Bound_le_max hP₁ hP₂ hb hα hβ)
      have h1M : R.2.1 ≤ M₁ := by
        have hsum_le : R.1 + R.2.1 ≤ M₁ :=
          hs.trans (gaussianOuterSumBound_le_max hP₁ hP₂ hb hα hβ)
        linarith
      have h2M : R.2.2 ≤ M₂ := h2.trans (gaussianOuterR2Bound_le_max hP₂ hα)
      exact ⟨((α, β), R), ⟨⟨⟨hα, hβ⟩, ⟨⟨hR0, h0M⟩, ⟨hR1, h1M⟩, ⟨hR2, h2M⟩⟩⟩, h0, hs, h2, hμ⟩,
        rfl⟩
  rw [← himg]
  exact hS_comp.image continuous_snd

/-- For $P_1, P_2, b \ge 0$, `gaussianOuterRegion P₁ P₂ b μ` is closed in $\mathbb{R}^3$. -/
theorem gaussianOuterRegion_isClosed {P₁ P₂ b : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hb : 0 ≤ b)
    (μ : ℝ) : IsClosed (gaussianOuterRegion P₁ P₂ b μ) := by
  rw [gaussianOuterRegion_def]
  exact (isCompact_biUnion_gaussianOuterSlice hP₁ hP₂ hb μ).convexHull.isClosed

end OuterRegionClosed

/-! ### 2. Continuous-Observation Fano, Data Processing, Jensen, and Gaussian Helpers -/

section FanoAndJensenHelpers

private lemma isProbMeasure_map_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma mutualInfo_compProd_map_prod_id_le
    {F Y : Type*} [MeasurableSpace F] [MeasurableSpace Y]
    (μ : Measure F) [IsProbabilityMeasure μ] (κ : Kernel F Y) [IsMarkovKernel κ]
    {dec : Y → F} (hdec : Measurable dec) :
    mutualInfo ((μ ⊗ₘ κ).map (Prod.map id dec)) ≤ mutualInfo (μ ⊗ₘ κ) := by
  let P := μ ⊗ₘ κ
  let f : F × Y → F × F := Prod.map id dec
  have hf : Measurable f := measurable_id.prodMap hdec
  let Q := P.map f
  have hfst : Q.fst = P.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst hf]
    rfl
  have hsnd : Q.snd = P.snd.map dec := by
    rw [Measure.snd, Measure.map_map measurable_snd hf, Measure.snd,
      Measure.map_map hdec measurable_snd]
    rfl
  have hprod : Q.fst.prod Q.snd = (P.fst.prod P.snd).map f := by
    rw [hfst, hsnd]
    nth_rw 1 [← Measure.map_id (μ := P.fst)]
    rw [Measure.map_prod_map P.fst P.snd measurable_id hdec]
  rw [mutualInfo_def, mutualInfo_def, hprod]
  exact klDiv_map_le (μ := P) (ν := P.fst.prod P.snd) hf

private lemma map_prod_id_fst
    {F Y : Type*} [MeasurableSpace F] [MeasurableSpace Y]
    (μ : Measure F) [IsProbabilityMeasure μ] (κ : Kernel F Y) [IsMarkovKernel κ]
    {dec : Y → F} (hdec : Measurable dec) :
    ((μ ⊗ₘ κ).map (Prod.map id dec)).map Prod.fst = μ := by
  rw [Measure.map_map measurable_fst (measurable_id.prodMap hdec)]
  have hcomp : Prod.fst ∘ Prod.map (id : F → F) dec = Prod.fst := rfl
  rw [hcomp, ← Measure.fst, Measure.fst_compProd]

/-- **Continuous-observation Fano + Data Processing inequality**: for any finite input alphabet
`F`, arbitrary measurable output space `Y`, Markov kernel `κ : Kernel F Y` with finite mutual
information, and measurable decoder `dec : Y → F`,
`H(X) - (h₂(P_e) + P_e log |F|) ≤ I(X; Y)`. -/
theorem shannonEntropyReal_sub_fano_le_toReal_mutualInfo
    {F Y : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace Y] (μ : Measure F) [IsProbabilityMeasure μ]
    (κ : Kernel F Y) [IsMarkovKernel κ] {dec : Y → F} (hdec : Measurable dec)
    (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ∞) :
    let e : ℝ := (μ ⊗ₘ κ).real {q : F × Y | dec q.2 ≠ q.1}
    shannonEntropyReal μ - (Real.binEntropy e + e * Real.log (Fintype.card F)) ≤
      (mutualInfo (μ ⊗ₘ κ)).toReal := by
  intro e
  have hne : Nonempty F := by
    by_contra h
    let _ : IsEmpty F := not_nonempty_iff.mp h
    have hu := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at hu
    exact zero_ne_one hu
  have : NeZero (Fintype.card F) := ⟨Fintype.card_ne_zero⟩
  let Q : Measure (F × F) := (μ ⊗ₘ κ).map (Prod.map id dec)
  have hf : Measurable (Prod.map (id : F → F) dec) := measurable_id.prodMap hdec
  have : IsProbabilityMeasure Q := isProbMeasure_map_meas hf
  have hle_mi : (mutualInfo Q).toReal ≤ (mutualInfo (μ ⊗ₘ κ)).toReal :=
    ENNReal.toReal_mono hmi (mutualInfo_compProd_map_prod_id_le μ κ hdec)
  have hmi_rv : (mutualInfo Q).toReal =
      shannonEntropyRVReal Prod.fst Q - condEntropyRVReal Prod.fst Prod.snd Q := by
    have hq : mutualInfo Q = mutualInfoRV Prod.fst Prod.snd Q := by
      rw [mutualInfoRV_def]; simp
    rw [hq]
    exact toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hfst : shannonEntropyRVReal Prod.fst Q = shannonEntropyReal μ := by
    rw [shannonEntropyRVReal_def, map_prod_id_fst μ κ hdec]
  let eqF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let eMeas : F ≃ᵐ Fin (Fintype.card F) :=
    ⟨eqF, Measurable.of_discrete, Measurable.of_discrete⟩
  have hcond_eq : condEntropyRVReal Prod.fst Prod.snd Q =
      condEntropyRVReal (eMeas ∘ Prod.fst) Prod.snd Q :=
    (condEntropyRVReal_comp_equiv_left eMeas measurable_fst.aemeasurable
      measurable_snd.aemeasurable).symm
  have hfano := condEntropyRVReal_le_binEntropy_add_mul_log_card
    (U := eMeas ∘ Prod.fst) (V := Prod.snd) (P := Q)
    (eMeas.measurable.comp measurable_fst).aemeasurable measurable_snd.aemeasurable
    (gHat := eMeas) Measurable.of_discrete
  have herr_eq : Q.real {p : F × F | eMeas (Prod.snd p) ≠ (eMeas ∘ Prod.fst) p} = e := by
    have hset : {p : F × F | eMeas (Prod.snd p) ≠ (eMeas ∘ Prod.fst) p} =
        {p : F × F | p.2 ≠ p.1} := by
      ext p
      simp [eMeas.injective.ne_iff]
    have hs : MeasurableSet {p : F × F | p.2 ≠ p.1} :=
      (Set.to_countable {p : F × F | p.2 ≠ p.1}).measurableSet
    rw [hset, Measure.real, Measure.map_apply hf hs]
    rfl
  rw [herr_eq] at hfano
  linarith

private lemma condEntropyRVReal_le_of_eq {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (h : Y → Z) (hh : Measurable h) (heq : W = h ∘ V) :
    condEntropyRVReal U V P ≤ condEntropyRVReal U W P := by
  subst heq
  exact condEntropyRVReal_le_comp_right hU hV hh

private lemma condEntropyRVReal_prod_fano_le
    {Ω : Type*} [MeasurableSpace Ω] {M₀ M₁ : ℕ} [NeZero M₀] [NeZero M₁]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (U₀ : Ω → Fin M₀) (U₁ : Ω → Fin M₁) (V₀ : Ω → Fin M₀) (V₁ : Ω → Fin M₁)
    (hU₀ : Measurable U₀) (hU₁ : Measurable U₁) (hV₀ : Measurable V₀) (hV₁ : Measurable V₁) :
    condEntropyRVReal (fun ω ↦ (U₀ ω, U₁ ω)) (fun ω ↦ (V₀ ω, V₁ ω)) Q ≤
      (Real.binEntropy (Q.real {ω | V₀ ω ≠ U₀ ω}) +
          Q.real {ω | V₀ ω ≠ U₀ ω} * Real.log (M₀ : ℝ)) +
        (Real.binEntropy (Q.real {ω | V₁ ω ≠ U₁ ω}) +
          Q.real {ω | V₁ ω ≠ U₁ ω} * Real.log (M₁ : ℝ)) := by
  have hsplit : condEntropyRVReal (fun ω ↦ (U₀ ω, U₁ ω)) (fun ω ↦ (V₀ ω, V₁ ω)) Q =
      condEntropyRVReal U₁ (fun ω ↦ (V₀ ω, V₁ ω)) Q +
        condEntropyRVReal U₀ (fun ω ↦ (U₁ ω, (V₀ ω, V₁ ω))) Q :=
    condEntropyRVReal_prod_left hU₀.aemeasurable hU₁.aemeasurable
      (hV₀.prodMk hV₁).aemeasurable
  have hce1 : condEntropyRVReal U₁ (fun ω ↦ (V₀ ω, V₁ ω)) Q ≤
      condEntropyRVReal U₁ V₁ Q :=
    condEntropyRVReal_le_of_eq hU₁.aemeasurable (hV₀.prodMk hV₁).aemeasurable
      Prod.snd measurable_snd rfl
  have hce0 : condEntropyRVReal U₀ (fun ω ↦ (U₁ ω, (V₀ ω, V₁ ω))) Q ≤
      condEntropyRVReal U₀ V₀ Q :=
    condEntropyRVReal_le_of_eq hU₀.aemeasurable
      (hU₁.prodMk (hV₀.prodMk hV₁)).aemeasurable
      (Prod.fst ∘ Prod.snd) (measurable_fst.comp measurable_snd) rfl
  have hfano0 : condEntropyRVReal U₀ V₀ Q ≤
      Real.binEntropy (Q.real {ω | V₀ ω ≠ U₀ ω}) +
        Q.real {ω | V₀ ω ≠ U₀ ω} * Real.log (M₀ : ℝ) := by
    simpa only [id_eq] using condEntropyRVReal_le_binEntropy_add_mul_log_card
      (U := U₀) (V := V₀) (P := Q) hU₀.aemeasurable hV₀.aemeasurable
      (gHat := id) measurable_id
  have hfano1 : condEntropyRVReal U₁ V₁ Q ≤
      Real.binEntropy (Q.real {ω | V₁ ω ≠ U₁ ω}) +
        Q.real {ω | V₁ ω ≠ U₁ ω} * Real.log (M₁ : ℝ) := by
    simpa only [id_eq] using condEntropyRVReal_le_binEntropy_add_mul_log_card
      (U := U₁) (V := V₁) (P := Q) hU₁.aemeasurable hV₁.aemeasurable
      (gHat := id) measurable_id
  linarith

/-- **Two-message product Fano bound**: for uniform independent `(W₀, W₁) : Fin M₀ × Fin M₁`,
Markov kernel `κ : Kernel (Fin M₀ × Fin M₁) Y` with finite mutual information, and measurable
decoder `dec : Y → Fin M₀ × Fin M₁`,
`(1 - e₀) log M₀ + (1 - e₁) log M₁ - (h₂(e₀) + h₂(e₁)) ≤ I(W₀, W₁; Y)`. -/
theorem add_shannonEntropyReal_sub_fano_le_toReal_mutualInfo_prod
    {M₀ M₁ : ℕ} [NeZero M₀] [NeZero M₁] {Y : Type*} [MeasurableSpace Y]
    (μ : Measure (Fin M₀ × Fin M₁)) [IsProbabilityMeasure μ]
    (κ : Kernel (Fin M₀ × Fin M₁) Y) [IsMarkovKernel κ]
    {dec : Y → Fin M₀ × Fin M₁} (hdec : Measurable dec)
    (hmi : mutualInfo (μ ⊗ₘ κ) ≠ ∞)
    (hμ : μ = (PMF.uniformFintype (Fin M₀ × Fin M₁)).toMeasure) :
    let e₀ : ℝ := (μ ⊗ₘ κ).real {q : (Fin M₀ × Fin M₁) × Y | (dec q.2).1 ≠ q.1.1}
    let e₁ : ℝ := (μ ⊗ₘ κ).real {q : (Fin M₀ × Fin M₁) × Y | (dec q.2).2 ≠ q.1.2}
    (1 - e₀) * Real.log (M₀ : ℝ) + (1 - e₁) * Real.log (M₁ : ℝ) -
        (Real.binEntropy e₀ + Real.binEntropy e₁) ≤
      (mutualInfo (μ ⊗ₘ κ)).toReal := by
  intro e₀ e₁
  have hf : Measurable (Prod.map (id : Fin M₀ × Fin M₁ → Fin M₀ × Fin M₁) dec) :=
    measurable_id.prodMap hdec
  let Q : Measure ((Fin M₀ × Fin M₁) × (Fin M₀ × Fin M₁)) := (μ ⊗ₘ κ).map (Prod.map id dec)
  have : IsProbabilityMeasure Q := isProbMeasure_map_meas hf
  have hle_mi : (mutualInfo Q).toReal ≤ (mutualInfo (μ ⊗ₘ κ)).toReal :=
    ENNReal.toReal_mono hmi (mutualInfo_compProd_map_prod_id_le μ κ hdec)
  have hmi_rv : (mutualInfo Q).toReal =
      shannonEntropyRVReal Prod.fst Q - condEntropyRVReal Prod.fst Prod.snd Q := by
    have hq : mutualInfo Q = mutualInfoRV Prod.fst Prod.snd Q := by
      rw [mutualInfoRV_def]; simp
    rw [hq]
    exact toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hfst : shannonEntropyRVReal Prod.fst Q = Real.log (M₀ : ℝ) + Real.log (M₁ : ℝ) := by
    rw [shannonEntropyRVReal_def, map_prod_id_fst μ κ hdec, hμ, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin M₀ × Fin M₁))).mpr rfl,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    exact Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne M₀))
      (Nat.cast_ne_zero.mpr (NeZero.ne M₁))
  have hcond_le := condEntropyRVReal_prod_fano_le Q
    (fun q ↦ q.1.1) (fun q ↦ q.1.2) (fun q ↦ q.2.1) (fun q ↦ q.2.2)
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have he0_eq : Q.real {q | q.2.1 ≠ q.1.1} = e₀ := by
    have hs : MeasurableSet {q : (Fin M₀ × Fin M₁) × (Fin M₀ × Fin M₁) | q.2.1 ≠ q.1.1} :=
      (Set.to_countable _).measurableSet
    rw [Measure.real, Measure.map_apply hf hs]
    rfl
  have he1_eq : Q.real {q | q.2.2 ≠ q.1.2} = e₁ := by
    have hs : MeasurableSet {q : (Fin M₀ × Fin M₁) × (Fin M₀ × Fin M₁) | q.2.2 ≠ q.1.2} :=
      (Set.to_countable _).measurableSet
    rw [Measure.real, Measure.map_apply hf hs]
    rfl
  rw [he0_eq, he1_eq] at hcond_le
  have halg : (1 - e₀) * Real.log (M₀ : ℝ) + (1 - e₁) * Real.log (M₁ : ℝ) -
      (Real.binEntropy e₀ + Real.binEntropy e₁) =
      (Real.log (M₀ : ℝ) + Real.log (M₁ : ℝ)) -
        ((Real.binEntropy e₀ + e₀ * Real.log (M₀ : ℝ)) +
          (Real.binEntropy e₁ + e₁ * Real.log (M₁ : ℝ))) := by ring
  linarith

/-- **Uniform finite Jensen inequality for binary entropy**:
`(|ι|⁻¹ ∑ i, h₂(e_i)) ≤ h₂(|ι|⁻¹ ∑ i, e_i)` for `e_i ∈ [0, 1]`. -/
theorem avg_binEntropy_le {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι → ℝ)
    (he : ∀ i, e i ∈ Set.Icc (0 : ℝ) 1) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.binEntropy (e i)) ≤
      Real.binEntropy ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, e i) := by
  have h := Real.strictConcave_binEntropy.neg.convexOn.map_sum_le
    (t := Finset.univ) (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) (p := e)
    (fun _ _ ↦ by positivity)
    (by simp [Fintype.card_ne_zero])
    (fun i _ ↦ he i)
  simp only [Pi.neg_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff,
    ← Finset.mul_sum] at h
  exact h

/-- **Uniform finite Jensen inequality for `Real.log`**:
`(|ι|⁻¹ ∑ i, log(f_i)) ≤ log(|ι|⁻¹ ∑ i, f_i)` for `0 < f_i`. -/
theorem avg_log_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.log (f i)) ≤
      Real.log ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) := by
  have h := strictConcaveOn_log_Ioi.neg.convexOn.map_sum_le
    (t := Finset.univ) (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) (p := f)
    (fun _ _ ↦ by positivity)
    (by simp [Fintype.card_ne_zero])
    (fun i _ ↦ hf i)
  simp only [Pi.neg_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff,
    ← Finset.mul_sum] at h
  exact h

private lemma comp_gaussianMeanKernel_realToEuclideanFin1 (P : Measure ℝ) :
    gaussianMeanKernel realToEuclideanFin1 realToEuclideanFin1.continuous.measurable 1 ∘ₘ P =
      (P ∗ gaussianReal 0 1).map realToEuclideanFin1 := by
  have he : Measurable realToEuclideanFin1 := realToEuclideanFin1.continuous.measurable
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply he hs,
    Measure.conv, Measure.map_apply measurable_add (he hs),
    Measure.prod_apply (measurable_add (he hs))]
  refine lintegral_congr fun x ↦ ?_
  rw [gaussianMeanKernel_apply, ← map_realToEuclideanFin1_gaussianReal x, Measure.map_apply he hs]
  have hshift : gaussianReal x 1 = (gaussianReal 0 1).map (fun z ↦ x + z) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [hshift, Measure.map_apply (measurable_const_add x) (he hs)]
  rfl

/-- **Gaussian convolution differential-entropy lower bound**: convolving any square-integrable
probability measure `P` on `ℝ` with `𝒩(0, 1)` yields differential entropy at least
`2⁻¹ * log(2πe)`. -/
theorem half_log_two_pi_exp_le_diffEntropy_conv_gaussianReal
    {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2 P) :
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) ≤
      (diffEntropy (P ∗ gaussianReal 0 1)).toReal := by
  have he : Measurable realToEuclideanFin1 := realToEuclideanFin1.continuous.measurable
  let κ : Kernel ℝ (EuclideanSpace ℝ (Fin 1)) := gaussianMeanKernel realToEuclideanFin1 he 1
  have h2_emb : MemLp realToEuclideanFin1 2 P :=
    h2.continuousLinearMap_comp realToEuclideanFin1.toContinuousLinearMap
  have h2_comp : MemLp id 2 (κ ∘ₘ P) :=
    memLp_id_two_comp_gaussianMeanKernel he h2_emb 1
  have hae : ∀ᵐ x ∂P, relDiffEntropy volume (κ x) ≠ ⊥ := ae_of_all _ fun x ↦ by
    rw [gaussianMeanKernel_apply, relDiffEntropy_multivariateGaussian_one]
    exact EReal.coe_ne_bot _
  have hint : Integrable (fun x ↦ (relDiffEntropy volume (κ x)).toReal) P := by
    have hc : (fun x ↦ (relDiffEntropy volume (κ x)).toReal) =
        fun _ ↦ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) := funext fun x ↦ by
      rw [gaussianMeanKernel_apply, toReal_relDiffEntropy_multivariateGaussian_one,
        Fintype.card_fin, Nat.cast_one, one_mul]
    rw [hc]
    exact integrable_const _
  have hmi := toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal h2_comp hae hint
  have hmi_nn : 0 ≤ (mutualInfo (P ⊗ₘ κ)).toReal := ENNReal.toReal_nonneg
  have hcond : condDiffEntropyReal volume P κ = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1) := by
    rw [condDiffEntropyReal_gaussianMeanKernel_one, Fintype.card_fin, Nat.cast_one, one_mul]
  have hmarg : (relDiffEntropy volume (κ ∘ₘ P)).toReal =
      (diffEntropy (P ∗ gaussianReal 0 1)).toReal := by
    rw [comp_gaussianMeanKernel_realToEuclideanFin1, relDiffEntropy_map_realToEuclideanFin1]
  linarith

private lemma map_eval_finGaussMix_eq_conv
    {F : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (μ : Measure F) {n : ℕ} (h : F → (Fin n → ℝ)) (i : Fin n) :
    (finGaussMix μ (fun x ↦ WithLp.toLp 2 (h x))).map (fun y ↦ y i) =
      (μ.map (fun x ↦ h x i)) ∗ gaussianReal 0 1 := by
  have hproj_m : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hadd_m : Measurable (fun p : F × (Fin n → ℝ) ↦ WithLp.toLp 2 fun j ↦ h p.1 j + p.2 j) :=
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval fun j ↦
      ((measurable_of_finite fun x ↦ h x j).comp measurable_fst).add
        ((measurable_pi_apply j).comp measurable_snd))
  rw [← map_add_gaussNoiseMeasure_eq_finGaussMix μ h, Measure.map_map hproj_m hadd_m]
  have hpi : (gaussNoiseMeasure n).map (fun z : Fin n → ℝ ↦ z i) = gaussianReal 0 1 := by
    rw [gaussNoiseMeasure_def]
    ext s hs
    rw [Measure.map_apply (measurable_pi_apply i) hs]
    have hpre : (fun z : Fin n → ℝ ↦ z i) ⁻¹' s =
        Set.univ.pi (Function.update (fun _ : Fin n ↦ Set.univ) i s) := by
      ext z
      simp [Function.update_apply]
    rw [hpre, Measure.pi_pi, Finset.prod_eq_single i
      (fun j _ hj ↦ by simp [Function.update_of_ne hj]) (by simp)]
    simp
  rw [Measure.conv, ← hpi, Measure.map_prod_map μ (gaussNoiseMeasure n)
    (measurable_of_finite _) (measurable_pi_apply i),
    Measure.map_map measurable_add
      ((measurable_of_finite fun x ↦ h x i).prodMap (measurable_pi_apply i))]
  rfl

private lemma integral_sub_sq_conv_gaussianReal_one
    {F : Type*} [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (μ : Measure F) [IsProbabilityMeasure μ] (f : F → ℝ) (c : ℝ) :
    ∫ y, (y - c) ^ 2 ∂((μ.map f) ∗ gaussianReal 0 1) = (∫ x, (f x - c) ^ 2 ∂μ) + 1 := by
  let _ := Fintype.ofFinite F
  set P := μ.map f
  set G := gaussianReal (0 : ℝ) (1 : ℝ≥0)
  have hf_m : Measurable f := measurable_of_finite f
  have hP_prob : IsProbabilityMeasure P := isProbMeasure_map_meas hf_m
  rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
  have hP2 : MemLp (fun x : ℝ ↦ x - c) 2 P := by
    rw [memLp_map_measure_iff (by fun_prop) hf_m.aemeasurable]
    exact MemLp.of_discrete
  have hG2 : MemLp id 2 G := memLp_id_gaussianReal 2
  have h1 : Integrable (fun q : ℝ × ℝ ↦ (q.1 - c) ^ 2) (P.prod G) :=
    (hP2.comp_fst (ν := G)).integrable_sq
  have h2 : Integrable (fun q : ℝ × ℝ ↦ 2 * ((q.1 - c) * q.2)) (P.prod G) :=
    ((hP2.comp_fst (ν := G)).integrable_mul (hG2.comp_snd (μ := P))).const_mul 2
  have h12 : Integrable (fun q : ℝ × ℝ ↦ (q.1 - c) ^ 2 + 2 * ((q.1 - c) * q.2)) (P.prod G) :=
    h1.add h2
  have h3 : Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2) (P.prod G) :=
    (hG2.comp_snd (μ := P)).integrable_sq
  have hexp : ∀ q : ℝ × ℝ, ((q.1 + q.2) - c) ^ 2 =
      ((q.1 - c) ^ 2 + 2 * ((q.1 - c) * q.2)) + q.2 ^ 2 := fun q ↦ by ring
  simp_rw [hexp]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul]
  have hi1 : ∫ q : ℝ × ℝ, (q.1 - c) ^ 2 ∂(P.prod G) = ∫ x, (f x - c) ^ 2 ∂μ := by
    have h := integral_prod_mul (μ := P) (ν := G) (fun x ↦ (x - c) ^ 2) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
    rw [h, integral_map hf_m.aemeasurable (by fun_prop)]
  have hi2 : ∫ q : ℝ × ℝ, (q.1 - c) * q.2 ∂(P.prod G) = 0 := by
    rw [integral_prod_mul (μ := P) (ν := G) (fun x ↦ x - c) (fun z : ℝ ↦ z)]
    simp [G, integral_id_gaussianReal]
  have hi3 : ∫ q : ℝ × ℝ, q.2 ^ 2 ∂(P.prod G) = 1 := by
    have h := integral_prod_mul (μ := P) (ν := G) (fun _ ↦ (1 : ℝ)) (fun z : ℝ ↦ z ^ 2)
    simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at h
    have hid := integral_sub_sq_eq_variance_add_sq hG2 0
    simp only [sub_zero, G, variance_id_gaussianReal, NNReal.coe_one, integral_id_gaussianReal,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hid
    rw [h, hid]
  rw [hi1, hi2, hi3]
  ring

/-- **Marginal Gaussian differential-entropy upper bound for finite Gaussian mixtures**:
if `∫ x, (h x i - c i)^2 ∂μ ≤ v i` for each coordinate `i : Fin n` (`1 ≤ n`), then
`n⁻¹ h(finGaussMix μ h) ≤ 2⁻¹ log(2πe (1 + n⁻¹ ∑ i, v i))`. -/
theorem inv_nat_mul_relDiffEntropy_finGaussMix_le
    {F : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (μ : Measure F) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    (h : F → (Fin n → ℝ)) (c v : Fin n → ℝ)
    (hv : ∀ i, ∫ x, (h x i - c i) ^ 2 ∂μ ≤ v i) :
    (n : ℝ)⁻¹ * (relDiffEntropy volume (finGaussMix μ (fun x ↦ WithLp.toLp 2 (h x)))).toReal ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, v i)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set Q := finGaussMix μ (fun x ↦ WithLp.toLp 2 (h x))
  have hsub := relDiffEntropy_le_sum_marginals (Q := Q) (finGaussMix_memLp_two μ _)
    (finGaussMix_relDiffEntropy_ne_bot μ _)
  have hi_le : ∀ i : Fin n, (diffEntropy (Q.map fun y ↦ y i)).toReal ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + v i)) := by
    intro i
    rw [map_eval_finGaussMix_eq_conv μ h i]
    set Pi := μ.map (fun x ↦ h x i)
    have hPi_prob : IsProbabilityMeasure Pi := isProbMeasure_map_meas (measurable_of_finite _)
    have hPi2 : MemLp id 2 Pi := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id (measurable_of_finite _).aemeasurable]
      exact MemLp.of_discrete
    have hconv2 : MemLp id 2 (Pi ∗ gaussianReal 0 1) :=
      memLp_id_two_conv_gaussianReal hPi2 1
    have hbot : diffEntropy (Pi ∗ gaussianReal 0 1) ≠ ⊥ := by
      have hneg := diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy hPi2 zero_lt_one
      rw [Real.toNNReal_one] at hneg
      rw [hneg]
      exact EReal.coe_ne_bot _
    have hvar_pos : 0 < Var[id; Pi ∗ gaussianReal 0 1] := by
      refine (variance_nonneg id _).lt_of_ne' fun h0 ↦ ?_
      exact hbot (diffEntropy_of_variance_id_eq_zero hconv2 h0)
    have hvar_le : Var[id; Pi ∗ gaussianReal 0 1] ≤ 1 + v i := by
      have hid := integral_sub_sq_eq_variance_add_sq hconv2 (c i)
      have hsq_nn : 0 ≤ ((∫ x, x ∂(Pi ∗ gaussianReal 0 1)) - c i) ^ 2 := sq_nonneg _
      have hint_eq := integral_sub_sq_conv_gaussianReal_one μ (fun x ↦ h x i) (c i)
      have hvi := hv i
      linarith
    have hlem2 := lemma2_diffEntropy_le_gaussian_condVar hconv2 hvar_pos hbot
    have hlog_le : Real.log (2 * Real.pi * Real.exp 1 * Var[id; Pi ∗ gaussianReal 0 1]) ≤
        Real.log (2 * Real.pi * Real.exp 1 * (1 + v i)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hvar_le (by positivity))
    linarith
  have hv_pos : ∀ i : Fin n, 0 < 1 + v i := fun i ↦ by
    have h0 : 0 ≤ ∫ x, (h x i - c i) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    linarith [hv i]
  have hsum_le : (n : ℝ)⁻¹ * (relDiffEntropy volume Q).toReal ≤
      2⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (2 * Real.pi * Real.exp 1 * (1 + v i))) := by
    have hs1 : ∑ i : Fin n, (diffEntropy (Q.map fun y ↦ y i)).toReal ≤
        ∑ i : Fin n, 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (1 + v i)) :=
      Finset.sum_le_sum fun i _ ↦ hi_le i
    rw [← Finset.mul_sum] at hs1
    have hs2 := mul_le_mul_of_nonneg_left (hsub.trans hs1) (inv_nonneg.mpr hn_pos.le)
    linarith
  have hjensen := avg_log_le (fun i : Fin n ↦ 2 * Real.pi * Real.exp 1 * (1 + v i))
    fun i ↦ by have := hv_pos i; positivity
  rw [Fintype.card_fin] at hjensen
  have havg_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * Real.pi * Real.exp 1 * (1 + v i)) =
      2 * Real.pi * Real.exp 1 * (1 + (n : ℝ)⁻¹ * ∑ i : Fin n, v i) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [havg_eq] at hjensen
  linarith

/-- **Finite centering identity**:
`∑ i, (w i - c)^2 = ∑ i, (w i - m)^2 + |ι| * (m - c)^2` where `m = |ι|⁻¹ ∑ i, w i`. -/
theorem sum_sub_sq_eq_sum_sub_mean_sq_add {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (c : ℝ) :
    let m : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, w i
    ∑ i : ι, (w i - c) ^ 2 =
      (∑ i : ι, (w i - m) ^ 2) + (Fintype.card ι : ℝ) * (m - c) ^ 2 := by
  intro m
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : ∀ i : ι, (w i - c) ^ 2 =
      (w i - m) ^ 2 + 2 * (m - c) * (w i - m) + (m - c) ^ 2 := fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hzero : ∑ i : ι, (w i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show (Fintype.card ι : ℝ) * m = ∑ i : ι, w i by
        dsimp only [m]; rw [mul_inv_cancel_left₀ hcard],
      sub_self]
  rw [hzero, mul_zero, add_zero]

/-- **Finite two-way ANOVA identity** on `ι × κ`: total centered variance splits into average
conditional variance plus variance of the conditional mean. -/
theorem anova_prod_avg_sq {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (w : ι × κ → ℝ) :
    let mCond : ι → ℝ := fun i ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, w (i, j)
    let mTot : ℝ := (Fintype.card (ι × κ) : ℝ)⁻¹ * ∑ p : ι × κ, w p
    (Fintype.card (ι × κ) : ℝ)⁻¹ * ∑ p : ι × κ, (w p - mTot) ^ 2 =
      ((Fintype.card (ι × κ) : ℝ)⁻¹ * ∑ i : ι, ∑ j : κ, (w (i, j) - mCond i) ^ 2) +
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (mCond i - mTot) ^ 2) := by
  intro mCond mTot
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard : (Fintype.card (ι × κ) : ℝ) = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  have hinner : ∀ i : ι, ∑ j : κ, (w (i, j) - mTot) ^ 2 =
      (∑ j : κ, (w (i, j) - mCond i) ^ 2) + (Fintype.card κ : ℝ) * (mCond i - mTot) ^ 2 :=
    fun i ↦ sum_sub_sq_eq_sum_sub_mean_sq_add (fun j ↦ w (i, j)) mTot
  rw [Fintype.sum_prod_type]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, hcard]
  congr 1
  field_simp [hι, hκ]

end FanoAndJensenHelpers

/-! ### 3. Operational Fano and Finite Gaussian Mixture Helpers -/

section OperationalFanoMixtureHelpers

/-- Shannon entropy of the uniform distribution on a nonempty finite type `F` equals `log |F|`. -/
theorem shannonEntropyReal_uniformFintype (F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] [MeasurableSingletonClass F] :
    shannonEntropyReal (PMF.uniformFintype F).toMeasure = Real.log (Fintype.card F : ℝ) := by
  rw [shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]

/-- Real-valued event probability under a finite Gaussian mixture `finGaussMix μ g`. -/
theorem finGaussMix_real_event
    {F : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (μ : Measure F) [IsProbabilityMeasure μ] {n : ℕ}
    (g : F → Fin n → ℝ) {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) :
    (finGaussMix μ (fun w ↦ WithLp.toLp 2 (g w))).real E =
      ∑ w : F, μ.real {w} * (gaussNoiseMeasure n).real
        {z : Fin n → ℝ | WithLp.toLp 2 (fun i ↦ g w i + z i) ∈ E} := by
  let φ : F × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ WithLp.toLp 2 fun i ↦ g p.1 i + p.2 i
  have hφ : Measurable φ := (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
    (Measurable.of_eval fun i ↦ ((measurable_of_finite fun w ↦ g w i).comp
      measurable_fst).add ((measurable_pi_apply i).comp measurable_snd))
  rw [← map_add_gaussNoiseMeasure_eq_finGaussMix μ g, Measure.real,
    Measure.map_apply hφ hE, Measure.prod_apply (hφ hE), lintegral_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ENNReal.toReal_mul, mul_comm]
  rfl

/-- Composition of a finite Gaussian mixture kernel with a finite mixing measure equals the
product mixture `finGaussMix (μA.prod μB)`. -/
theorem finGaussMix_comp_eq_prod {A B : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μA : Measure A) (μB : Measure B)
    {n : ℕ} (f : A → B → EuclideanSpace ℝ (Fin n)) :
    (Kernel.mk (fun a ↦ finGaussMix μB (f a)) Measurable.of_discrete) ∘ₘ μA =
      finGaussMix (μA.prod μB) (fun p ↦ f p.1 p.2) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), finGaussMix_def,
    Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype, lintegral_fintype,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [Kernel.coe_mk]
  rw [finGaussMix_def, Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [gaussianMeanKernel_apply, gaussianMeanKernel_apply, ← Set.singleton_prod_singleton,
    Measure.prod_prod]
  ring

/-- The uniform probability measure on a product of nonempty finite types equals the product of
the marginal uniform measures. -/
theorem uniformFintype_prod_toMeasure {A B : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] :
    (PMF.uniformFintype (A × B)).toMeasure =
      (PMF.uniformFintype A).toMeasure.prod (PMF.uniformFintype B).toMeasure := by
  rw [Measure.ext_iff_singleton]
  rintro ⟨a, b⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, b)),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr
      Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]

/-- Translation invariance of relative differential entropy for finite Gaussian mixtures. -/
theorem relDiffEntropy_finGaussMix_add_const {F : Type*} [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (μ : Measure F) [IsProbabilityMeasure μ] {n : ℕ}
    (f : F → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) :
    relDiffEntropy volume (finGaussMix μ (fun x ↦ f x + c)) =
      relDiffEntropy volume (finGaussMix μ f) := by
  have hmap : (finGaussMix μ f).map (fun y ↦ y + c) = finGaussMix μ (fun x ↦ f x + c) := by
    ext s hs
    rw [Measure.map_apply (measurable_add_const c) hs, finGaussMix_def, finGaussMix_def,
      Measure.bind_apply ((measurable_add_const c) hs) (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype, lintegral_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [gaussianMeanKernel_apply, gaussianMeanKernel_apply]
    have haff := TauCeti.Probability.map_affine_multivariateGaussian (f x)
      (Matrix.PosDef.one (n := Fin n)).posSemidef (1 : Matrix (Fin n) (Fin n) ℝ) c
    have hlin : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y + c) = fun y ↦ y + c := by
      funext y; ext k; simp
    have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) * 1 *
        (1 : Matrix (Fin n) (Fin n) ℝ).transpose = 1 := by simp
    rw [hlin, hmat] at haff
    have hfx : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (f x) + c = f x + c :=
      congrFun hlin (f x)
    rw [hfx] at haff
    rw [← haff, Measure.map_apply (measurable_add_const c) hs]
  rw [← hmap, relDiffEntropy_volume_map_add_const]

/-- **Operational Fano entropy bounds for Receiver 1 (`ISIT_ver.tex:272-295`)**: relates the
Fano-adjusted rates for `(W₀, W₁)` to the finite Gaussian mixture differential entropies of `Y₁^n`.
-/
theorem gaussCode_r0_sum_fano_entropies
    {M₀ M₁ M₂ n : ℕ} [NeZero M₀] [NeZero M₁] [NeZero M₂] (hn : 1 ≤ n)
    (b : ℝ) (C : PartiallyCognitiveCode M₀ M₁ M₂ n ℝ ℝ ℝ ℝ) (hdec₁ : Measurable C.dec₁) :
    let μ₂ := (PMF.uniformFintype (Fin M₂)).toMeasure
    let μ₀₂ := (PMF.uniformFintype (Fin M₀ × Fin M₂)).toMeasure
    let μ₀₁₂ := (PMF.uniformFintype (Fin M₀ × Fin M₁ × Fin M₂)).toMeasure
    let g₁ : Fin M₀ → Fin M₁ → Fin M₂ → (Fin n → ℝ) :=
      fun w₀ w₁ w₂ i ↦ C.enc₁ (w₀, w₁) i + b * C.enc₂ (w₀, w₂) i
    let hCond : ℝ := ((n * M₀ * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
      (relDiffEntropy volume (finGaussMix μ₂ (fun w₂ ↦ WithLp.toLp 2 (g₁ w₀ w₁ w₂)))).toReal
    (1 - gaussErrProb₀ b C) * blockRate M₀ n -
        (n : ℝ)⁻¹ * Real.binEntropy (gaussErrProb₀ b C) ≤
      ((n * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (relDiffEntropy volume (finGaussMix μ₀₂
        (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal - hCond ∧
    (1 - gaussErrProb₀ b C) * blockRate M₀ n +
        (1 - gaussErrProb₁ b C) * blockRate M₁ n -
        (n : ℝ)⁻¹ * (Real.binEntropy (gaussErrProb₀ b C) +
          Real.binEntropy (gaussErrProb₁ b C)) ≤
      (n : ℝ)⁻¹ * (relDiffEntropy volume (finGaussMix μ₀₁₂
        (fun w ↦ WithLp.toLp 2 (g₁ w.1 w.2.1 w.2.2)))).toReal - hCond := by
  intro μ₂ μ₀₂ μ₀₁₂ g₁ hCond
  set μ₀ := (PMF.uniformFintype (Fin M₀)).toMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₀)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₂)
  have hmeas₀ : ∀ w₀ : Fin M₀, μ₀.real {w₀} = (M₀ : ℝ)⁻¹ := fun w₀ ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w₀),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hmeas₂ : ∀ w₂ : Fin M₂, μ₂.real {w₂} = (M₂ : ℝ)⁻¹ := fun w₂ ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w₂),
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  let κ : Fin M₀ → Fin M₁ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun w₀ w₁ ↦ finGaussMix μ₂ (fun w₂ ↦ WithLp.toLp 2 (g₁ w₀ w₁ w₂))
  have hκ_prob : ∀ w₀ w₁, IsProbabilityMeasure (κ w₀ w₁) :=
    fun w₀ w₁ ↦ instIsProbabilityMeasureFinGaussMix μ₂ _
  let κ₀ : Fin M₁ → Kernel (Fin M₀) (EuclideanSpace ℝ (Fin n)) :=
    fun w₁ ↦ Kernel.mk (fun w₀ ↦ κ w₀ w₁) Measurable.of_discrete
  let _ (w₁ : Fin M₁) : IsMarkovKernel (κ₀ w₁) := ⟨fun w₀ ↦ hκ_prob w₀ w₁⟩
  let dec₀ : EuclideanSpace ℝ (Fin n) → Fin M₀ := fun y ↦ (C.dec₁ (WithLp.ofLp y)).1
  have hdec₀ : Measurable dec₀ :=
    measurable_fst.comp (hdec₁.comp (WithLp.measurable_ofLp 2 _))
  let e₀ : Fin M₁ → ℝ := fun w₁ ↦
    (μ₀ ⊗ₘ κ₀ w₁).real {q : Fin M₀ × EuclideanSpace ℝ (Fin n) | dec₀ q.2 ≠ q.1}
  have he₀_eval : ∀ w₁ : Fin M₁, e₀ w₁ = ((M₀ : ℝ) * (M₂ : ℝ))⁻¹ * ∑ w₀ : Fin M₀, ∑ w₂ : Fin M₂,
      (gaussNoiseMeasure n).real {z₁ : Fin n → ℝ | (C.dec₁ fun i ↦
        gaussianChannelY₁ b (C.enc₁ (w₀, w₁) i) (C.enc₂ (w₀, w₂) i) (z₁ i)).1 ≠ w₀} := by
    intro w₁
    have hE : MeasurableSet {q : Fin M₀ × EuclideanSpace ℝ (Fin n) | dec₀ q.2 ≠ q.1} :=
      ((hdec₀.comp measurable_snd).prodMk measurable_fst)
        (Set.to_countable {p : Fin M₀ × Fin M₀ | p.1 ≠ p.2}).measurableSet
    rw [show e₀ w₁ = (μ₀ ⊗ₘ κ₀ w₁).real _ from rfl, Measure.real,
      Measure.compProd_apply hE, lintegral_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    have hfib : ∀ w₀ : Fin M₀, (κ₀ w₁ w₀).real (Prod.mk w₀ ⁻¹'
        {q : Fin M₀ × EuclideanSpace ℝ (Fin n) | dec₀ q.2 ≠ q.1}) =
        (M₂ : ℝ)⁻¹ * ∑ w₂ : Fin M₂, (gaussNoiseMeasure n).real {z₁ : Fin n → ℝ |
          (C.dec₁ fun i ↦
            gaussianChannelY₁ b (C.enc₁ (w₀, w₁) i) (C.enc₂ (w₀, w₂) i) (z₁ i)).1 ≠ w₀} := by
      intro w₀
      rw [show κ₀ w₁ w₀ = finGaussMix μ₂ (fun w₂ ↦ WithLp.toLp 2 (g₁ w₀ w₁ w₂)) from rfl,
        finGaussMix_real_event μ₂ (g₁ w₀ w₁) (measurable_prodMk_left hE)]
      simp_rw [hmeas₂, ← Finset.mul_sum]
      rfl
    simp_rw [ENNReal.toReal_mul, mul_comm _ ((μ₀ _).toReal)]
    change ∑ w₀ : Fin M₀, μ₀.real {w₀} * (κ₀ w₁ w₀).real
      (Prod.mk w₀ ⁻¹' {q : Fin M₀ × EuclideanSpace ℝ (Fin n) | dec₀ q.2 ≠ q.1}) = _
    simp_rw [hmeas₀, hfib, ← Finset.mul_sum]
    ring
  have he₀_avg : ((Fintype.card (Fin M₁) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, e₀ w₁) = gaussErrProb₀ b C := by
    simp_rw [he₀_eval, ← Finset.mul_sum]
    rw [gaussErrProb₀_eq_avg b C hdec₁]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (w₁ : Fin M₁) (w₂ : Fin M₂) ↦ _)]
    rw [Fintype.card_fin]
    field_simp [hM₀_pos.ne', hM₁_pos.ne', hM₂_pos.ne']
  have hcomp₀ : ∀ w₁ : Fin M₁, κ₀ w₁ ∘ₘ μ₀ =
      finGaussMix μ₀₂ (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)) := by
    intro w₁
    rw [show μ₀₂ = μ₀.prod μ₂ from uniformFintype_prod_toMeasure]
    exact finGaussMix_comp_eq_prod μ₀ μ₂ (fun w₀ w₂ ↦ WithLp.toLp 2 (g₁ w₀ w₁ w₂))
  have hmi₀ : ∀ w₁ : Fin M₁, mutualInfo (μ₀ ⊗ₘ κ₀ w₁) ≠ ∞ ∧
      (mutualInfo (μ₀ ⊗ₘ κ₀ w₁)).toReal =
        (relDiffEntropy volume (finGaussMix μ₀₂
          (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal -
        (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, (relDiffEntropy volume (κ w₀ w₁)).toReal := by
    intro w₁
    have h2 : MemLp id 2 (κ₀ w₁ ∘ₘ μ₀) := by rw [hcomp₀ w₁]; exact finGaussMix_memLp_two μ₀₂ _
    have hae : ∀ᵐ w₀ ∂μ₀, relDiffEntropy volume (κ₀ w₁ w₀) ≠ ⊥ :=
      ae_of_all _ fun w₀ ↦ finGaussMix_relDiffEntropy_ne_bot μ₂ _
    have hint : Integrable (fun w₀ ↦ (relDiffEntropy volume (κ₀ w₁ w₀)).toReal) μ₀ :=
      Integrable.of_finite
    refine ⟨(mutualInfo_compProd_ne_top_and_relDiffEntropy_ne_bot h2 hae hint).1, ?_⟩
    rw [toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal h2 hae hint, hcomp₀ w₁,
      condDiffEntropyReal_def, integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, hmeas₀, ← Finset.mul_sum]
    rfl
  have hr₀_bound : (1 - gaussErrProb₀ b C) * blockRate M₀ n -
      (n : ℝ)⁻¹ * Real.binEntropy (gaussErrProb₀ b C) ≤
      ((n * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (relDiffEntropy volume (finGaussMix μ₀₂
        (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal - hCond := by
    have hj := avg_binEntropy_le e₀ fun w₁ ↦
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    rw [he₀_avg] at hj
    have hpt : ∀ w₁ : Fin M₁, (1 - e₀ w₁) * Real.log (M₀ : ℝ) - Real.binEntropy (e₀ w₁) ≤
        (relDiffEntropy volume (finGaussMix μ₀₂
          (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal -
        (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, (relDiffEntropy volume (κ w₀ w₁)).toReal := by
      intro w₁
      have hf := shannonEntropyReal_sub_fano_le_toReal_mutualInfo μ₀ (κ₀ w₁) hdec₀ (hmi₀ w₁).1
      rw [shannonEntropyReal_uniformFintype, Fintype.card_fin, (hmi₀ w₁).2] at hf
      change Real.log (M₀ : ℝ) - (Real.binEntropy (e₀ w₁) + e₀ w₁ * Real.log (M₀ : ℝ)) ≤ _ at hf
      linarith
    have hs := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun w₁ _ ↦ hpt w₁) (inv_nonneg.mpr hM₁_pos.le)
    rw [Fintype.card_fin] at hj
    have hlhs : (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁,
        ((1 - e₀ w₁) * Real.log (M₀ : ℝ) - Real.binEntropy (e₀ w₁)) =
        (1 - gaussErrProb₀ b C) * Real.log (M₀ : ℝ) -
          (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁, Real.binEntropy (e₀ w₁) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Fintype.card_fin] at he₀_avg
      rw [← he₀_avg]
      field_simp [hM₁_pos.ne']
    have hrhs : (n : ℝ)⁻¹ * ((M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁,
        ((relDiffEntropy volume (finGaussMix μ₀₂
          (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal -
          (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, (relDiffEntropy volume (κ w₀ w₁)).toReal)) =
        ((n * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (relDiffEntropy volume (finGaussMix μ₀₂
          (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal - hCond := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      dsimp only [hCond, κ]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne']
    have hdiv := mul_le_mul_of_nonneg_left (by linarith :
      (1 - gaussErrProb₀ b C) * Real.log (M₀ : ℝ) - Real.binEntropy (gaussErrProb₀ b C) ≤
        (M₁ : ℝ)⁻¹ * ∑ w₁ : Fin M₁,
          ((relDiffEntropy volume (finGaussMix μ₀₂
            (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal -
            (M₀ : ℝ)⁻¹ * ∑ w₀ : Fin M₀, (relDiffEntropy volume (κ w₀ w₁)).toReal))
      (inv_nonneg.mpr hn_pos.le)
    rw [hrhs] at hdiv
    rw [blockRate_def]
    calc (1 - gaussErrProb₀ b C) * (Real.log (M₀ : ℝ) / (n : ℝ)) -
          (n : ℝ)⁻¹ * Real.binEntropy (gaussErrProb₀ b C)
        = (n : ℝ)⁻¹ * ((1 - gaussErrProb₀ b C) * Real.log (M₀ : ℝ) -
            Real.binEntropy (gaussErrProb₀ b C)) := by ring
      _ ≤ ((n * M₁ : ℕ) : ℝ)⁻¹ * ∑ w₁ : Fin M₁, (relDiffEntropy volume (finGaussMix μ₀₂
            (fun p ↦ WithLp.toLp 2 (g₁ p.1 w₁ p.2)))).toReal - hCond := hdiv
  let μ₀₁ := (PMF.uniformFintype (Fin M₀ × Fin M₁)).toMeasure
  let κ₁ : Kernel (Fin M₀ × Fin M₁) (EuclideanSpace ℝ (Fin n)) :=
    Kernel.mk (fun p ↦ κ p.1 p.2) Measurable.of_discrete
  let _ : IsMarkovKernel κ₁ := ⟨fun p ↦ hκ_prob p.1 p.2⟩
  let dec₁' : EuclideanSpace ℝ (Fin n) → Fin M₀ × Fin M₁ := fun y ↦ C.dec₁ (WithLp.ofLp y)
  have hdec₁' : Measurable dec₁' := hdec₁.comp (WithLp.measurable_ofLp 2 _)
  have hcomp₁ : κ₁ ∘ₘ μ₀₁ =
      finGaussMix μ₀₁₂ (fun w ↦ WithLp.toLp 2 (g₁ w.1 w.2.1 w.2.2)) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), finGaussMix_def,
      Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype, lintegral_fintype]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₀ _ ↦ Finset.sum_congr rfl fun w₁ _ ↦ ?_
    dsimp only [κ₁, Kernel.coe_mk, κ]
    rw [finGaussMix_def, Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
    rw [gaussianMeanKernel_apply, gaussianMeanKernel_apply]
    have hm : μ₂ {w₂} * μ₀₁ {(w₀, w₁)} = μ₀₁₂ {(w₀, w₁, w₂)} := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w₂),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (w₀, w₁)),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (w₀, w₁, w₂)),
        PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply]
      simp_rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      rw [← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne M₂)))
        (Or.inr (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M₀))
          (Nat.cast_ne_zero.mpr (NeZero.ne M₁)))),
        mul_comm (M₂ : ℝ≥0∞), mul_assoc]
    rw [mul_assoc, hm]
  have hmeas₀₁ : ∀ p : Fin M₀ × Fin M₁, μ₀₁.real {p} = ((M₀ : ℝ) * (M₁ : ℝ))⁻¹ := fun p ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p),
      PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
  have hmi₁ : mutualInfo (μ₀₁ ⊗ₘ κ₁) ≠ ∞ ∧
      (mutualInfo (μ₀₁ ⊗ₘ κ₁)).toReal =
        (relDiffEntropy volume (finGaussMix μ₀₁₂
          (fun w ↦ WithLp.toLp 2 (g₁ w.1 w.2.1 w.2.2)))).toReal -
        ((M₀ : ℝ) * (M₁ : ℝ))⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
          (relDiffEntropy volume (κ w₀ w₁)).toReal := by
    have h2 : MemLp id 2 (κ₁ ∘ₘ μ₀₁) := by rw [hcomp₁]; exact finGaussMix_memLp_two μ₀₁₂ _
    have hae : ∀ᵐ p ∂μ₀₁, relDiffEntropy volume (κ₁ p) ≠ ⊥ :=
      ae_of_all _ fun p ↦ finGaussMix_relDiffEntropy_ne_bot μ₂ _
    have hint : Integrable (fun p ↦ (relDiffEntropy volume (κ₁ p)).toReal) μ₀₁ :=
      Integrable.of_finite
    refine ⟨(mutualInfo_compProd_ne_top_and_relDiffEntropy_ne_bot h2 hae hint).1, ?_⟩
    rw [toReal_mutualInfo_compProd_eq_sub_condDiffEntropyReal h2 hae hint, hcomp₁,
      condDiffEntropyReal_def, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp_rw [smul_eq_mul, hmeas₀₁, ← Finset.mul_sum]
    rfl
  have hcomp_real : ∀ E : Set ((Fin M₀ × Fin M₁) × EuclideanSpace ℝ (Fin n)), MeasurableSet E →
      (μ₀₁ ⊗ₘ κ₁).real E = ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ *
        ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁, ∑ w₂ : Fin M₂, (gaussNoiseMeasure n).real
          {z₁ : Fin n → ℝ | ((w₀, w₁), WithLp.toLp 2 fun i ↦ g₁ w₀ w₁ w₂ i + z₁ i) ∈ E} := by
    intro E hE
    rw [Measure.real, Measure.compProd_apply hE, lintegral_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    have hfib : ∀ p : Fin M₀ × Fin M₁,
        ((κ₁ p) (Prod.mk p ⁻¹' E) * μ₀₁ {p}).toReal =
        ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ))⁻¹ * ∑ w₂ : Fin M₂, (gaussNoiseMeasure n).real
          {z₁ : Fin n → ℝ | (p, WithLp.toLp 2 fun i ↦ g₁ p.1 p.2 w₂ i + z₁ i) ∈ E} := by
      intro p
      rw [ENNReal.toReal_mul, mul_comm]
      change μ₀₁.real {p} * (κ₁ p).real (Prod.mk p ⁻¹' E) = _
      rw [hmeas₀₁ p,
        show κ₁ p = finGaussMix μ₂ (fun w₂ ↦ WithLp.toLp 2 (g₁ p.1 p.2 w₂)) from rfl,
        finGaussMix_real_event μ₂ (g₁ p.1 p.2) (measurable_prodMk_left hE)]
      simp_rw [hmeas₂, ← Finset.mul_sum, Set.mem_preimage]
      ring
    simp_rw [hfib, Fintype.sum_prod_type, ← Finset.mul_sum]
  have he₁_0 : (μ₀₁ ⊗ₘ κ₁).real {q | (dec₁' q.2).1 ≠ q.1.1} = gaussErrProb₀ b C := by
    have hE : MeasurableSet
        {q : (Fin M₀ × Fin M₁) × EuclideanSpace ℝ (Fin n) | (dec₁' q.2).1 ≠ q.1.1} :=
      ((measurable_fst.comp hdec₁').comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst)
        (Set.to_countable {p : Fin M₀ × Fin M₀ | p.1 ≠ p.2}).measurableSet
    rw [hcomp_real _ hE, gaussErrProb₀_eq_avg b C hdec₁]
    simp_rw [Fintype.sum_prod_type, Set.mem_ofPred_eq, dec₁', g₁, gaussianChannelY₁_apply]
  have he₁_1 : (μ₀₁ ⊗ₘ κ₁).real {q | (dec₁' q.2).2 ≠ q.1.2} = gaussErrProb₁ b C := by
    have hE : MeasurableSet
        {q : (Fin M₀ × Fin M₁) × EuclideanSpace ℝ (Fin n) | (dec₁' q.2).2 ≠ q.1.2} :=
      ((measurable_snd.comp hdec₁').comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
        (Set.to_countable {p : Fin M₁ × Fin M₁ | p.1 ≠ p.2}).measurableSet
    rw [hcomp_real _ hE, gaussErrProb₁_eq_avg b C hdec₁]
    simp_rw [Fintype.sum_prod_type, Set.mem_ofPred_eq, dec₁', g₁, gaussianChannelY₁_apply]
  refine ⟨hr₀_bound, ?_⟩
  have hf := add_shannonEntropyReal_sub_fano_le_toReal_mutualInfo_prod μ₀₁ κ₁ hdec₁' hmi₁.1 rfl
  rw [he₁_0, he₁_1, hmi₁.2] at hf
  have hdiv := mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hn_pos.le)
  have hrhs_eq : (n : ℝ)⁻¹ * ((relDiffEntropy volume (finGaussMix μ₀₁₂
      (fun w ↦ WithLp.toLp 2 (g₁ w.1 w.2.1 w.2.2)))).toReal -
      ((M₀ : ℝ) * (M₁ : ℝ))⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
        (relDiffEntropy volume (κ w₀ w₁)).toReal) =
      (n : ℝ)⁻¹ * (relDiffEntropy volume (finGaussMix μ₀₁₂
        (fun w ↦ WithLp.toLp 2 (g₁ w.1 w.2.1 w.2.2)))).toReal - hCond := by
    dsimp only [hCond, κ]
    rw [Nat.cast_mul, Nat.cast_mul]
    field_simp [hn_pos.ne', hM₀_pos.ne', hM₁_pos.ne']
  rw [blockRate_def, blockRate_def]
  calc (1 - gaussErrProb₀ b C) * (Real.log (M₀ : ℝ) / (n : ℝ)) +
        (1 - gaussErrProb₁ b C) * (Real.log (M₁ : ℝ) / (n : ℝ)) -
        (n : ℝ)⁻¹ * (Real.binEntropy (gaussErrProb₀ b C) + Real.binEntropy (gaussErrProb₁ b C))
      = (n : ℝ)⁻¹ * ((1 - gaussErrProb₀ b C) * Real.log (M₀ : ℝ) +
          (1 - gaussErrProb₁ b C) * Real.log (M₁ : ℝ) -
          (Real.binEntropy (gaussErrProb₀ b C) + Real.binEntropy (gaussErrProb₁ b C))) := by ring
    _ ≤ (n : ℝ)⁻¹ * ((relDiffEntropy volume (finGaussMix μ₀₁₂
          (fun w ↦ WithLp.toLp 2 (g₁ w.1 w.2.1 w.2.2)))).toReal -
          ((M₀ : ℝ) * (M₁ : ℝ))⁻¹ * ∑ w₀ : Fin M₀, ∑ w₁ : Fin M₁,
            (relDiffEntropy volume (κ w₀ w₁)).toReal) := hdiv
    _ = (n : ℝ)⁻¹ * (relDiffEntropy volume (finGaussMix μ₀₁₂
          (fun w ↦ WithLp.toLp 2 (g₁ w.1 w.2.1 w.2.2)))).toReal - hCond := hrhs_eq

end OperationalFanoMixtureHelpers

end Papers.arxiv_0812_4985

end

