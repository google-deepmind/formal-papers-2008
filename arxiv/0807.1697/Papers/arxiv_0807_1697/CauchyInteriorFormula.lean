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
public import Papers.arxiv_0807_1697.GreenSlab

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Interior Cauchy-Type Representation of `∂_{x₂} u`

Derives the interior integral representation formula for `derivX2 u ξ` (`ξ ∈ D.interiorRegion`)
for any classical composite solution `IsCompositeSolution D u` on a vertical-convex domain `D`:

`derivX2 u ξ = ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) * K₂(γ₂ - ξ) (1 - i γ₂')`
`  - ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) * K₂(γ₁ - ξ) (1 - i γ₁')`.

## Main declarations

* `Papers.«arxiv-0807.1697».intervalIntegrable_greenBoundary_K2_interior`
* `Papers.«arxiv-0807.1697».cauchy_formula_interior_derivX2`

## Source correspondence

* `arXiv:0807.1697v1`, Necessary conditions (equations `(9)`–`(12)`).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### Interval integrability of the `K₂` boundary integrals -/

private lemma intervalIntegrable_K2_graph {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc D.a₁ D.b₁))
    (hγ_mem : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, (⟨x₁, γ x₁⟩ : ℂ) ∈ D.region)
    (hγ_d_int : IntegrableOn (deriv γ) (Set.Icc D.a₁ D.b₁))
    {ξ : ℂ} (hγ_ne : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, (⟨x₁, γ x₁⟩ : ℂ) ≠ ξ) :
    IntervalIntegrable (fun x₁ : ℝ ↦
      derivX2 u ⟨x₁, γ x₁⟩ * fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ξ) *
        (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))) volume D.a₁ D.b₁ := by
  have hmap : ContinuousOn (fun x₁ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ)) (Set.Icc D.a₁ D.b₁) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (continuousOn_id.prodMk hγ_cont)
  have hcont : ContinuousOn (fun x₁ : ℝ ↦
      derivX2 u ⟨x₁, γ x₁⟩ * fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ξ)) (Set.Icc D.a₁ D.b₁) :=
    (hu.2.2.2.1.comp hmap hγ_mem).mul
      ((continuousOn_fundamentalKernelDeriv2C_sub ξ).comp hmap hγ_ne)
  have hd : IntegrableOn (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))
      (Set.Icc D.a₁ D.b₁) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((Complex.ofRealCLM.integrable_comp hγ_d_int).const_mul Complex.I)
  have hγ_ii : IntervalIntegrable (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))
      volume D.a₁ D.b₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2 hd
  exact (hγ_ii.continuousOn_mul (by rwa [Set.uIcc_of_le D.hab.le])).congr fun x₁ _ ↦ by ring

/-- Interval integrability of both `K₂`-kernel boundary terms on `[D.a₁, D.b₁]` for any interior
point `ξ ∈ D.interiorRegion`. -/
theorem intervalIntegrable_greenBoundary_K2_interior {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ : ℂ} (hξ : ξ ∈ D.interiorRegion) :
    IntervalIntegrable (fun x₁ : ℝ ↦
      derivX2 u (D.lowerGraph x₁) * fundamentalKernelDeriv2C (D.lowerGraph x₁ - ξ) *
        (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) volume D.a₁ D.b₁ ∧
    IntervalIntegrable (fun x₁ : ℝ ↦
      derivX2 u (D.upperGraph x₁) * fundamentalKernelDeriv2C (D.upperGraph x₁ - ξ) *
        (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) volume D.a₁ D.b₁ := by
  rw [D.mem_interiorRegion_iff] at hξ
  refine ⟨intervalIntegrable_K2_graph hu D.continuous_lower
      (fun x₁ hx₁ ↦ D.lowerGraph_mem_region hx₁) D.integrable_deriv_lower
      (fun x₁ _ heq ↦ ?_),
    intervalIntegrable_K2_graph hu D.continuous_upper
      (fun x₁ hx₁ ↦ D.upperGraph_mem_region hx₁) D.integrable_deriv_upper
      (fun x₁ _ heq ↦ ?_)⟩
  · have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only at hre him
    rw [hre] at him
    linarith [hξ.2.1, him]
  · have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only at hre him
    rw [hre] at him
    linarith [hξ.2.2, him]

/-! ### Slit-limit helpers for `K₂` -/

private lemma eps_mem_Icc_domain {D : VerticalConvexDomain} {ξ₁ δ ε : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) (hδ_mem : δ < min (ξ₁ - D.a₁) (D.b₁ - ξ₁))
    (hε : ε ∈ Set.Ioo 0 δ) :
    ξ₁ - ε ∈ Set.Icc D.a₁ D.b₁ ∧ ξ₁ + ε ∈ Set.Icc D.a₁ D.b₁ ∧
      ξ₁ - ε ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ) ∧ ξ₁ + ε ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ) ∧
      ε ≠ 0 := by
  have hε_lt : ε < min (ξ₁ - D.a₁) (D.b₁ - ξ₁) := hε.2.trans hδ_mem
  refine ⟨⟨by linarith [hε_lt.trans_le (min_le_left _ _)], by linarith [hξ₁.2, hε.1]⟩,
    ⟨by linarith [hξ₁.1, hε.1], by linarith [hε_lt.trans_le (min_le_right _ _)]⟩,
    ⟨by linarith [hε.1, hε.2], by linarith [hε.1, hε.2]⟩,
    ⟨by linarith [hε.1, hε.2], by linarith [hε.1, hε.2]⟩, hε.1.ne'⟩

private lemma tendsto_slit_split_K2 {F : ℝ → ℂ} {a b ξ₁ : ℝ} (hab : a < b)
    (hξ₁ : ξ₁ ∈ Set.Ioo a b) (hF_ii : IntervalIntegrable F volume a b) :
    Tendsto (fun ε : ℝ ↦ (∫ x₁ in a..(ξ₁ - ε), F x₁) + ∫ x₁ in (ξ₁ + ε)..b, F x₁)
      (𝓝[>] 0) (𝓝 (∫ x₁ in a..b, F x₁)) := by
  set m₁ := min (ξ₁ - a) (b - ξ₁)
  have hm₁ : 0 < m₁ := lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2)
  have hsub_lim : Tendsto (fun ε : ℝ ↦
      (∫ x₁ in a..b, F x₁) - ∫ x₁ in (ξ₁ - ε)..(ξ₁ + ε), F x₁)
      (𝓝[>] 0) (𝓝 (∫ x₁ in a..b, F x₁)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ∫ x₁ in (ξ₁ - ε)..(ξ₁ + ε), F x₁) (𝓝[>] 0) (𝓝 0) := by
      have hF_on : IntegrableOn F (Set.Icc a b) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 hF_ii
      have h_eq : Tendsto (fun ε : ℝ ↦
          ∫ x₁ in Set.Icc a b, (Set.Ioc (ξ₁ - ε) (ξ₁ + ε)).indicator F x₁)
          (𝓝[>] 0) (𝓝 (∫ _ in Set.Icc a b, (0 : ℂ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x₁ ↦ ‖F x₁‖) ?_ ?_ hF_on.norm ?_
        · filter_upwards [Ioo_mem_nhdsGT hm₁] with _ _
          exact hF_on.aestronglyMeasurable.indicator measurableSet_Ioc
        · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun x₁ ↦ ?_
          by_cases hx : x₁ ∈ Set.Ioc (ξ₁ - ε) (ξ₁ + ε) <;> simp [hx]
        · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))]
            with x₁ hx₁
          have hne : x₁ ≠ ξ₁ := by simpa using hx₁
          have hpos : 0 < |x₁ - ξ₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
          have hnot : x₁ ∉ Set.Ioc (ξ₁ - ε) (ξ₁ + ε) := fun hmem ↦ by
            have habs : |x₁ - ξ₁| ≤ ε := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
            linarith [hε.2]
          simp [hnot]
      rw [integral_zero] at h_eq
      refine h_eq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
      have hsub_ε : Set.Ioc (ξ₁ - ε) (ξ₁ + ε) ⊆ Set.Icc a b := fun x hx ↦
        ⟨by linarith [hx.1, hε.2.trans_le (min_le_left _ _)],
         by linarith [hx.2, hε.2.trans_le (min_le_right _ _)]⟩
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub_ε,
        intervalIntegral.integral_of_le (by linarith [hε.1])]
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine hsub_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
  have hmem_m : ξ₁ - ε ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab.le]
    exact ⟨by linarith [hε.2.trans_le (min_le_left _ _)], by linarith [hξ₁.2, hε.1]⟩
  have hmem_p : ξ₁ + ε ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab.le]
    exact ⟨by linarith [hξ₁.1, hε.1], by linarith [hε.2.trans_le (min_le_right _ _)]⟩
  have h1 := hF_ii.mono_set (Set.uIcc_subset_uIcc_left hmem_m)
  have h2 := hF_ii.mono_set (Set.uIcc_subset_uIcc hmem_m hmem_p)
  have h3 := hF_ii.mono_set (Set.uIcc_subset_uIcc_right hmem_p)
  have hsum1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hsum2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  rw [← hsum1] at hsum2
  linear_combination -hsum2

private lemma continuous_K2_vertical (s ξ₂ : ℝ) (hs : s ≠ 0) :
    Continuous (fun x₂ : ℝ ↦ fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩) := by
  have h : (fun x₂ : ℝ ↦ fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩) =
      fun x₂ ↦ fundamentalKernelDeriv2C (⟨s, x₂⟩ - ⟨0, ξ₂⟩) := by
    ext x₂; congr 1; apply Complex.ext <;> simp
  rw [h]
  refine (continuousOn_fundamentalKernelDeriv2C_sub ⟨0, ξ₂⟩).comp_continuous
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
    fun x₂ heq ↦ hs (by simpa using congrArg Complex.re heq)

private lemma continuousOn_K2_vertical_interval {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {t s ξ₂ a b : ℝ} (ht : t ∈ Set.Icc D.a₁ D.b₁)
    (hs : s ≠ 0) (ha : D.γ₁ t ≤ a) (hb : b ≤ D.γ₂ t) :
    ContinuousOn (fun x₂ ↦ Complex.I * derivX2 u ⟨t, x₂⟩ * fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩)
      (Set.Icc a b) :=
  (continuousOn_const.mul (hu.2.2.2.1.comp
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    fun x₂ hx₂ ↦ by
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      exact ⟨ht, ha.trans hx₂.1, hx₂.2.trans hb⟩)).mul
    (continuous_K2_vertical s ξ₂ hs).continuousOn

private lemma norm_K2_eq (y₁ y₂ : ℝ) :
    ‖fundamentalKernelDeriv2C ⟨y₁, y₂⟩‖ = (2 * Real.pi * Real.sqrt (y₁ ^ 2 + y₂ ^ 2))⁻¹ := by
  rw [fundamentalKernelDeriv2C_apply, norm_mul, norm_inv, norm_inv]
  have hpi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hden : ‖(y₂ : ℂ) + Complex.I * (y₁ : ℂ)‖ = Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
    rw [show (y₂ : ℂ) + Complex.I * (y₁ : ℂ) = (⟨y₂, y₁⟩ : ℂ) by apply Complex.ext <;> simp,
      Complex.norm_def, Complex.normSq_apply]
    congr 1; ring
  rw [hpi, hden]
  simp only [mul_inv]

private lemma norm_K2_le_inv_abs_im {y₁ y₂ δ : ℝ} (hδ : 0 < δ) (hy₂ : δ ≤ |y₂|) :
    ‖fundamentalKernelDeriv2C ⟨y₁, y₂⟩‖ ≤ (2 * Real.pi * δ)⁻¹ := by
  rw [norm_K2_eq y₁ y₂]
  refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsq : δ ^ 2 ≤ y₁ ^ 2 + y₂ ^ 2 := by
    have h1 : δ ^ 2 ≤ y₂ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hδ])
    linarith [sq_nonneg y₁]
  simpa [Real.sqrt_sq hδ.le] using Real.sqrt_le_sqrt hsq

private lemma complex_I_mul_K2_diff (ε y₂ : ℝ) (hε : ε ≠ 0) :
    Complex.I * (fundamentalKernelDeriv2C ⟨-ε, y₂⟩ - fundamentalKernelDeriv2C ⟨ε, y₂⟩) =
      -(Real.pi : ℂ)⁻¹ * ((ε / (y₂ ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
  have hden : (y₂ : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
    have : 0 < y₂ ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hε)
    exact_mod_cast this.ne'
  have hneg : (y₂ : ℂ) - Complex.I * (ε : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.ofReal_re, Complex.zero_im] at him
    exact hε (by linarith)
  have hpos : (y₂ : ℂ) + Complex.I * (ε : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.ofReal_re, Complex.zero_im] at him
    exact hε him
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [fundamentalKernelDeriv2C_apply, fundamentalKernelDeriv2C_apply]
  push_cast
  rw [mul_neg, ← sub_eq_add_neg]
  field_simp [hpi0, hneg, hpos, hden]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma tendsto_K2_slit (y₂ : ℝ) (hy₂ : y₂ ≠ 0) :
    Tendsto (fun ε : ℝ ↦ fundamentalKernelDeriv2C ⟨-ε, y₂⟩) (𝓝[>] 0)
        (𝓝 (fundamentalKernelDeriv2C ⟨0, y₂⟩)) ∧
      Tendsto (fun ε : ℝ ↦ fundamentalKernelDeriv2C ⟨ε, y₂⟩) (𝓝[>] 0)
        (𝓝 (fundamentalKernelDeriv2C ⟨0, y₂⟩)) := by
  have hne_pt : (⟨0, y₂⟩ : ℂ) ≠ 0 := fun h0 ↦ hy₂ (by simpa using congrArg Complex.im h0)
  have hcK2 : ContinuousAt (fun z : ℂ ↦ fundamentalKernelDeriv2C z) ⟨0, y₂⟩ := by
    have hc := (continuousOn_fundamentalKernelDeriv2C_sub 0 ⟨0, y₂⟩
      (by simpa using hne_pt)).continuousAt (isOpen_ne.mem_nhds (by simpa using hne_pt))
    simpa only [sub_zero] using hc
  refine ⟨hcK2.tendsto.comp ?_, hcK2.tendsto.comp ?_⟩
  · have hc : Continuous (fun ε : ℝ ↦ (⟨-ε, y₂⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_neg.prodMk continuous_const)
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · have hc : Continuous (fun ε : ℝ ↦ (⟨ε, y₂⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_outer_lower_slit_zero {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ₁ ξ₂ δ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁)
    (hδ_pos : 0 < δ) (hδ_mem : δ < min (ξ₁ - D.a₁) (D.b₁ - ξ₁))
    (hγ₁_gap : ∀ t ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ), D.γ₁ t < ξ₂ - δ)
    (hγ₂_gap : ∀ t ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ), ξ₂ + δ < D.γ₂ t) :
    Tendsto (fun ε : ℝ ↦
        (∫ x₂ in (D.γ₁ (ξ₁ - ε))..(ξ₂ - δ),
            Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) -
          ∫ x₂ in (D.γ₁ (ξ₁ + ε))..(ξ₂ - δ),
            Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨z1, _, hz1⟩ := isCompact_Icc.exists_isMinOn
    ⟨D.a₁, Set.left_mem_Icc.mpr D.hab.le⟩ D.continuous_lower
  obtain ⟨z2, _, hz2⟩ := isCompact_Icc.exists_isMaxOn
    ⟨D.a₁, Set.left_mem_Icc.mpr D.hab.le⟩ D.continuous_upper
  set B := max |D.γ₁ z1| |D.γ₂ z2| + |ξ₂ - δ| + 1
  have hγ_bd : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, -B ≤ D.γ₁ x₁ ∧ ξ₂ - δ ≤ B := fun x₁ hx₁ ↦ by
    have hlo : D.γ₁ z1 ≤ D.γ₁ x₁ := isMinOn_iff.mp hz1 x₁ hx₁
    have h1 := neg_abs_le (D.γ₁ z1)
    have h2 := le_abs_self (ξ₂ - δ)
    exact ⟨by linarith [le_max_left |D.γ₁ z1| |D.γ₂ z2|, abs_nonneg (ξ₂ - δ)],
      by linarith [abs_nonneg (D.γ₁ z1), abs_nonneg (D.γ₂ z2),
        le_max_left |D.γ₁ z1| |D.γ₂ z2|]⟩
  obtain ⟨zw, _, hzw⟩ := D.isCompact_region.exists_isMaxOn
    ⟨D.lowerGraph D.a₁, D.lowerGraph_mem_region (Set.left_mem_Icc.mpr D.hab.le)⟩
    hu.2.2.2.1.norm
  set Mw := max ‖derivX2 u zw‖ 0
  have hMw_nn : 0 ≤ Mw := le_max_right _ _
  have hMw_bd : ∀ z ∈ D.region, ‖derivX2 u z‖ ≤ Mw :=
    fun z hz ↦ (isMaxOn_iff.mp hzw z hz).trans (le_max_left _ _)
  set C_dom := 2 * Mw * (2 * Real.pi * δ)⁻¹
  let dom : ℝ → ℝ := (Set.Icc (-B) B).indicator (fun _ ↦ C_dom)
  have hdom_int : Integrable dom volume :=
    (integrableOn_const (C := C_dom) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  let g_eps : ℝ → ℝ → ℂ := fun ε x₂ ↦
    (Set.Ioc (D.γ₁ (ξ₁ - ε)) (ξ₂ - δ)).indicator
      (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) x₂ -
    (Set.Ioc (D.γ₁ (ξ₁ + ε)) (ξ₂ - δ)).indicator
      (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) x₂
  have hm₁ : 0 < min (ξ₁ - D.a₁) (D.b₁ - ξ₁) :=
    lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2)
  have h_tend : Tendsto (fun ε : ℝ ↦ ∫ x₂ : ℝ, g_eps ε x₂) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      obtain ⟨hε₁, hε₂, hξm_in, hξp_in, hε_ne⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
      have h1 : IntegrableOn (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ *
            fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) (Set.Ioc (D.γ₁ (ξ₁ - ε)) (ξ₂ - δ)) :=
        (continuousOn_K2_vertical_interval hu hε₁ (neg_ne_zero.mpr hε_ne) le_rfl
          (by linarith [hγ₂_gap (ξ₁ - ε) hξm_in])).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have h2 : IntegrableOn (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ *
            fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) (Set.Ioc (D.γ₁ (ξ₁ + ε)) (ξ₂ - δ)) :=
        (continuousOn_K2_vertical_interval hu hε₂ hε_ne le_rfl
          (by linarith [hγ₂_gap (ξ₁ + ε) hξp_in])).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      exact (h1.integrable_indicator measurableSet_Ioc).aestronglyMeasurable.sub
        (h2.integrable_indicator measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      obtain ⟨hε₁, hε₂, hξm_in, hξp_in, _⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
      have hb1 := hγ_bd (ξ₁ - ε) hε₁
      have hb2 := hγ_bd (ξ₁ + ε) hε₂
      refine Eventually.of_forall fun x₂ ↦ ?_
      by_cases hxB : x₂ ∈ Set.Icc (-B) B
      · have hterm : ∀ (t s : ℝ), t ∈ Set.Icc D.a₁ D.b₁ → t ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ) →
            x₂ ∈ Set.Ioc (D.γ₁ t) (ξ₂ - δ) →
            ‖Complex.I * derivX2 u ⟨t, x₂⟩ * fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩‖ ≤
              Mw * (2 * Real.pi * δ)⁻¹ := by
          intro t s ht htδ hmem_t
          have hmem_D : (⟨t, x₂⟩ : ℂ) ∈ D.region := by
            rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
            exact ⟨ht, hmem_t.1.le, hmem_t.2.trans (by linarith [hγ₂_gap t htδ])⟩
          have him_ge : δ ≤ |x₂ - ξ₂| := by
            rw [abs_of_neg (by linarith [hmem_t.2])]; linarith [hmem_t.2]
          calc ‖Complex.I * derivX2 u ⟨t, x₂⟩ * fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩‖
              = ‖derivX2 u ⟨t, x₂⟩‖ * ‖fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩‖ := by
                rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
            _ ≤ Mw * (2 * Real.pi * δ)⁻¹ :=
                mul_le_mul (hMw_bd _ hmem_D) (norm_K2_le_inv_abs_im hδ_pos him_ge)
                  (norm_nonneg _) hMw_nn
        have htL : ‖(Set.Ioc (D.γ₁ (ξ₁ - ε)) (ξ₂ - δ)).indicator
            (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩)
            x₂‖ ≤ Mw * (2 * Real.pi * δ)⁻¹ := by
          by_cases hm : x₂ ∈ Set.Ioc (D.γ₁ (ξ₁ - ε)) (ξ₂ - δ)
          · rw [Set.indicator_of_mem hm]
            exact hterm (ξ₁ - ε) (-ε) hε₁ hξm_in hm
          · rw [Set.indicator_of_notMem hm, norm_zero]; positivity
        have htR : ‖(Set.Ioc (D.γ₁ (ξ₁ + ε)) (ξ₂ - δ)).indicator
            (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩)
            x₂‖ ≤ Mw * (2 * Real.pi * δ)⁻¹ := by
          by_cases hm : x₂ ∈ Set.Ioc (D.γ₁ (ξ₁ + ε)) (ξ₂ - δ)
          · rw [Set.indicator_of_mem hm]
            exact hterm (ξ₁ + ε) ε hε₂ hξp_in hm
          · rw [Set.indicator_of_notMem hm, norm_zero]; positivity
        have hdom_eq : dom x₂ = 2 * (Mw * (2 * Real.pi * δ)⁻¹) := by
          dsimp only [dom]; rw [Set.indicator_of_mem hxB]; dsimp only [C_dom]; ring
        rw [hdom_eq]; exact (norm_sub_le _ _).trans (by linarith)
      · have hmL : x₂ ∉ Set.Ioc (D.γ₁ (ξ₁ - ε)) (ξ₂ - δ) := fun hm ↦
          hxB ⟨hb1.1.trans hm.1.le, hm.2.trans hb1.2⟩
        have hmR : x₂ ∉ Set.Ioc (D.γ₁ (ξ₁ + ε)) (ξ₂ - δ) := fun hm ↦
          hxB ⟨hb2.1.trans hm.1.le, hm.2.trans hb2.2⟩
        dsimp only [g_eps, dom]
        rw [Set.indicator_of_notMem hmL, Set.indicator_of_notMem hmR,
          Set.indicator_of_notMem hxB, sub_zero, norm_zero]
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (D.γ₁ ξ₁))] with x₂ hne_γ₁
      have hne1 : x₂ ≠ D.γ₁ ξ₁ := by simpa using hne_γ₁
      have ht_m : Tendsto (fun ε : ℝ ↦ ξ₁ - ε) (𝓝[>] 0) (𝓝[Set.Icc D.a₁ D.b₁] ξ₁) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hc : Continuous (fun ε : ℝ ↦ ξ₁ - ε) := by fun_prop
          simpa only [sub_zero] using
            (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
          exact ⟨by linarith [hε.2.trans_le (min_le_left _ _)], by linarith [hξ₁.2, hε.1]⟩
      have ht_p : Tendsto (fun ε : ℝ ↦ ξ₁ + ε) (𝓝[>] 0) (𝓝[Set.Icc D.a₁ D.b₁] ξ₁) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hc : Continuous (fun ε : ℝ ↦ ξ₁ + ε) := by fun_prop
          simpa only [add_zero] using
            (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
          exact ⟨by linarith [hξ₁.1, hε.1], by linarith [hε.2.trans_le (min_le_right _ _)]⟩
      have hc1_m := (D.continuous_lower ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_m
      have hc1_p := (D.continuous_lower ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_p
      by_cases hx_hi : ξ₂ - δ < x₂
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε _
        dsimp only [g_eps]
        rw [Set.indicator_of_notMem (fun hm ↦ by linarith [hm.2]),
          Set.indicator_of_notMem (fun hm ↦ by linarith [hm.2]), sub_zero]
      · push Not at hx_hi
        rcases lt_or_gt_of_ne hne1 with hx_lt | hx_gt
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hc1_m.eventually (isOpen_Ioi.mem_nhds hx_lt),
            hc1_p.eventually (isOpen_Ioi.mem_nhds hx_lt)] with ε h1 h2
          dsimp only [Function.comp_def] at h1 h2
          dsimp only [g_eps]
          rw [Set.indicator_of_notMem (fun hm ↦ by linarith [hm.1, h1]),
            Set.indicator_of_notMem (fun hm ↦ by linarith [hm.1, h2]), sub_zero]
        · have hξ_in : ξ₁ ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ) := ⟨by linarith, by linarith⟩
          have hz_mem : (⟨ξ₁, x₂⟩ : ℂ) ∈ D.region := by
            rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
            exact ⟨Set.Ioo_subset_Icc_self hξ₁, hx_gt.le,
              hx_hi.trans (by linarith [hγ₂_gap ξ₁ hξ_in])⟩
          have hpt_m : Tendsto (fun ε : ℝ ↦ (⟨ξ₁ - ε, x₂⟩ : ℂ)) (𝓝[>] 0)
              (𝓝[D.region] ⟨ξ₁, x₂⟩) := by
            rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
            · have hc : Continuous (fun ε : ℝ ↦ (⟨ξ₁ - ε, x₂⟩ : ℂ)) :=
                Complex.equivRealProdCLM.symm.continuous.comp
                  ((continuous_const.sub continuous_id).prodMk continuous_const)
              simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT hδ_pos, hc1_m.eventually (isOpen_Iio.mem_nhds hx_gt)]
                with ε hε h1
              dsimp only [Function.comp_def] at h1
              obtain ⟨hε₁, _, hξm_in, _, _⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
              rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
              exact ⟨hε₁, h1.le, hx_hi.trans (by linarith [hγ₂_gap (ξ₁ - ε) hξm_in])⟩
          have hpt_p : Tendsto (fun ε : ℝ ↦ (⟨ξ₁ + ε, x₂⟩ : ℂ)) (𝓝[>] 0)
              (𝓝[D.region] ⟨ξ₁, x₂⟩) := by
            rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
            · have hc : Continuous (fun ε : ℝ ↦ (⟨ξ₁ + ε, x₂⟩ : ℂ)) :=
                Complex.equivRealProdCLM.symm.continuous.comp
                  ((continuous_const.add continuous_id).prodMk continuous_const)
              simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT hδ_pos, hc1_p.eventually (isOpen_Iio.mem_nhds hx_gt)]
                with ε hε h1
              dsimp only [Function.comp_def] at h1
              obtain ⟨_, hε₂, _, hξp_in, _⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
              rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
              exact ⟨hε₂, h1.le, hx_hi.trans (by linarith [hγ₂_gap (ξ₁ + ε) hξp_in])⟩
          have hw_m := (hu.2.2.2.1 ⟨ξ₁, x₂⟩ hz_mem).tendsto.comp hpt_m
          have hw_p := (hu.2.2.2.1 ⟨ξ₁, x₂⟩ hz_mem).tendsto.comp hpt_p
          obtain ⟨hK_m, hK_p⟩ := tendsto_K2_slit (x₂ - ξ₂) (by linarith [hx_hi])
          have hdiff := ((hw_m.const_mul Complex.I).mul hK_m).sub
            ((hw_p.const_mul Complex.I).mul hK_p)
          rw [sub_self] at hdiff
          refine hdiff.congr' ?_
          filter_upwards [hc1_m.eventually (isOpen_Iio.mem_nhds hx_gt),
            hc1_p.eventually (isOpen_Iio.mem_nhds hx_gt)] with ε h1 h2
          dsimp only [Function.comp_def] at h1 h2
          dsimp only [g_eps]
          rw [Set.indicator_of_mem (show x₂ ∈ Set.Ioc _ _ from ⟨h1, hx_hi⟩),
            Set.indicator_of_mem (show x₂ ∈ Set.Ioc _ _ from ⟨h2, hx_hi⟩)]
          rfl
  rw [integral_zero] at h_tend
  refine h_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  obtain ⟨hε₁, hε₂, hξm_in, hξp_in, hε_ne⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
  have hle1 : D.γ₁ (ξ₁ - ε) ≤ ξ₂ - δ := (hγ₁_gap (ξ₁ - ε) hξm_in).le
  have hle2 : D.γ₁ (ξ₁ + ε) ≤ ξ₂ - δ := (hγ₁_gap (ξ₁ + ε) hξp_in).le
  have h1 : IntegrableOn (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ *
        fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) (Set.Ioc (D.γ₁ (ξ₁ - ε)) (ξ₂ - δ)) :=
    (continuousOn_K2_vertical_interval hu hε₁ (neg_ne_zero.mpr hε_ne) le_rfl
      (by linarith [hγ₂_gap (ξ₁ - ε) hξm_in])).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ *
        fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) (Set.Ioc (D.γ₁ (ξ₁ + ε)) (ξ₂ - δ)) :=
    (continuousOn_K2_vertical_interval hu hε₂ hε_ne le_rfl
      (by linarith [hγ₂_gap (ξ₁ + ε) hξp_in])).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  dsimp only [g_eps]
  rw [integral_sub (h1.integrable_indicator measurableSet_Ioc)
    (h2.integrable_indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle2]

private lemma tendsto_outer_upper_slit_zero {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ₁ ξ₂ δ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁)
    (hδ_pos : 0 < δ) (hδ_mem : δ < min (ξ₁ - D.a₁) (D.b₁ - ξ₁))
    (hγ₁_gap : ∀ t ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ), D.γ₁ t < ξ₂ - δ)
    (hγ₂_gap : ∀ t ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ), ξ₂ + δ < D.γ₂ t) :
    Tendsto (fun ε : ℝ ↦
        (∫ x₂ in (ξ₂ + δ)..(D.γ₂ (ξ₁ - ε)),
            Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) -
          ∫ x₂ in (ξ₂ + δ)..(D.γ₂ (ξ₁ + ε)),
            Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨z1, _, hz1⟩ := isCompact_Icc.exists_isMinOn
    ⟨D.a₁, Set.left_mem_Icc.mpr D.hab.le⟩ D.continuous_lower
  obtain ⟨z2, _, hz2⟩ := isCompact_Icc.exists_isMaxOn
    ⟨D.a₁, Set.left_mem_Icc.mpr D.hab.le⟩ D.continuous_upper
  set B := max |D.γ₁ z1| |D.γ₂ z2| + |ξ₂ + δ| + 1
  have hγ_bd : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, -B ≤ ξ₂ + δ ∧ D.γ₂ x₁ ≤ B := fun x₁ hx₁ ↦ by
    have hhi : D.γ₂ x₁ ≤ D.γ₂ z2 := isMaxOn_iff.mp hz2 x₁ hx₁
    have h1 := neg_abs_le (ξ₂ + δ)
    have h2 := le_abs_self (D.γ₂ z2)
    exact ⟨by linarith [abs_nonneg (D.γ₁ z1), abs_nonneg (D.γ₂ z2),
        le_max_right |D.γ₁ z1| |D.γ₂ z2|],
      by linarith [le_max_right |D.γ₁ z1| |D.γ₂ z2|, abs_nonneg (ξ₂ + δ)]⟩
  obtain ⟨zw, _, hzw⟩ := D.isCompact_region.exists_isMaxOn
    ⟨D.lowerGraph D.a₁, D.lowerGraph_mem_region (Set.left_mem_Icc.mpr D.hab.le)⟩
    hu.2.2.2.1.norm
  set Mw := max ‖derivX2 u zw‖ 0
  have hMw_nn : 0 ≤ Mw := le_max_right _ _
  have hMw_bd : ∀ z ∈ D.region, ‖derivX2 u z‖ ≤ Mw :=
    fun z hz ↦ (isMaxOn_iff.mp hzw z hz).trans (le_max_left _ _)
  set C_dom := 2 * Mw * (2 * Real.pi * δ)⁻¹
  let dom : ℝ → ℝ := (Set.Icc (-B) B).indicator (fun _ ↦ C_dom)
  have hdom_int : Integrable dom volume :=
    (integrableOn_const (C := C_dom) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  let g_eps : ℝ → ℝ → ℂ := fun ε x₂ ↦
    (Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ - ε))).indicator
      (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) x₂ -
    (Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ + ε))).indicator
      (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) x₂
  have hm₁ : 0 < min (ξ₁ - D.a₁) (D.b₁ - ξ₁) :=
    lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2)
  have h_tend : Tendsto (fun ε : ℝ ↦ ∫ x₂ : ℝ, g_eps ε x₂) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      obtain ⟨hε₁, hε₂, hξm_in, hξp_in, hε_ne⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
      have h1 : IntegrableOn (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ *
            fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) (Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ - ε))) :=
        (continuousOn_K2_vertical_interval hu hε₁ (neg_ne_zero.mpr hε_ne)
          (by linarith [hγ₁_gap (ξ₁ - ε) hξm_in]) le_rfl).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have h2 : IntegrableOn (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ *
            fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) (Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ + ε))) :=
        (continuousOn_K2_vertical_interval hu hε₂ hε_ne
          (by linarith [hγ₁_gap (ξ₁ + ε) hξp_in]) le_rfl).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      exact (h1.integrable_indicator measurableSet_Ioc).aestronglyMeasurable.sub
        (h2.integrable_indicator measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      obtain ⟨hε₁, hε₂, hξm_in, hξp_in, _⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
      have hb1 := hγ_bd (ξ₁ - ε) hε₁
      have hb2 := hγ_bd (ξ₁ + ε) hε₂
      refine Eventually.of_forall fun x₂ ↦ ?_
      by_cases hxB : x₂ ∈ Set.Icc (-B) B
      · have hterm : ∀ (t s : ℝ), t ∈ Set.Icc D.a₁ D.b₁ → t ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ) →
            x₂ ∈ Set.Ioc (ξ₂ + δ) (D.γ₂ t) →
            ‖Complex.I * derivX2 u ⟨t, x₂⟩ * fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩‖ ≤
              Mw * (2 * Real.pi * δ)⁻¹ := by
          intro t s ht htδ hmem_t
          have hmem_D : (⟨t, x₂⟩ : ℂ) ∈ D.region := by
            rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
            exact ⟨ht, (show D.γ₁ t ≤ ξ₂ + δ by linarith [hγ₁_gap t htδ]).trans hmem_t.1.le,
              hmem_t.2⟩
          have him_ge : δ ≤ |x₂ - ξ₂| := by
            rw [abs_of_pos (by linarith [hmem_t.1])]; linarith [hmem_t.1]
          calc ‖Complex.I * derivX2 u ⟨t, x₂⟩ * fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩‖
              = ‖derivX2 u ⟨t, x₂⟩‖ * ‖fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩‖ := by
                rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
            _ ≤ Mw * (2 * Real.pi * δ)⁻¹ :=
                mul_le_mul (hMw_bd _ hmem_D) (norm_K2_le_inv_abs_im hδ_pos him_ge)
                  (norm_nonneg _) hMw_nn
        have htL : ‖(Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ - ε))).indicator
            (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩)
            x₂‖ ≤ Mw * (2 * Real.pi * δ)⁻¹ := by
          by_cases hm : x₂ ∈ Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ - ε))
          · rw [Set.indicator_of_mem hm]
            exact hterm (ξ₁ - ε) (-ε) hε₁ hξm_in hm
          · rw [Set.indicator_of_notMem hm, norm_zero]; positivity
        have htR : ‖(Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ + ε))).indicator
            (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩)
            x₂‖ ≤ Mw * (2 * Real.pi * δ)⁻¹ := by
          by_cases hm : x₂ ∈ Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ + ε))
          · rw [Set.indicator_of_mem hm]
            exact hterm (ξ₁ + ε) ε hε₂ hξp_in hm
          · rw [Set.indicator_of_notMem hm, norm_zero]; positivity
        have hdom_eq : dom x₂ = 2 * (Mw * (2 * Real.pi * δ)⁻¹) := by
          dsimp only [dom]; rw [Set.indicator_of_mem hxB]; dsimp only [C_dom]; ring
        rw [hdom_eq]; exact (norm_sub_le _ _).trans (by linarith)
      · have hmL : x₂ ∉ Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ - ε)) := fun hm ↦
          hxB ⟨hb1.1.trans hm.1.le, hm.2.trans hb1.2⟩
        have hmR : x₂ ∉ Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ + ε)) := fun hm ↦
          hxB ⟨hb2.1.trans hm.1.le, hm.2.trans hb2.2⟩
        dsimp only [g_eps, dom]
        rw [Set.indicator_of_notMem hmL, Set.indicator_of_notMem hmR,
          Set.indicator_of_notMem hxB, sub_zero, norm_zero]
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (D.γ₂ ξ₁))] with x₂ hne_γ₂
      have hne2 : x₂ ≠ D.γ₂ ξ₁ := by simpa using hne_γ₂
      have ht_m : Tendsto (fun ε : ℝ ↦ ξ₁ - ε) (𝓝[>] 0) (𝓝[Set.Icc D.a₁ D.b₁] ξ₁) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hc : Continuous (fun ε : ℝ ↦ ξ₁ - ε) := by fun_prop
          simpa only [sub_zero] using
            (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
          exact ⟨by linarith [hε.2.trans_le (min_le_left _ _)], by linarith [hξ₁.2, hε.1]⟩
      have ht_p : Tendsto (fun ε : ℝ ↦ ξ₁ + ε) (𝓝[>] 0) (𝓝[Set.Icc D.a₁ D.b₁] ξ₁) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hc : Continuous (fun ε : ℝ ↦ ξ₁ + ε) := by fun_prop
          simpa only [add_zero] using
            (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
          exact ⟨by linarith [hξ₁.1, hε.1], by linarith [hε.2.trans_le (min_le_right _ _)]⟩
      have hc2_m := (D.continuous_upper ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_m
      have hc2_p := (D.continuous_upper ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_p
      by_cases hx_lo : x₂ ≤ ξ₂ + δ
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε _
        dsimp only [g_eps]
        rw [Set.indicator_of_notMem (fun hm ↦ by linarith [hm.1]),
          Set.indicator_of_notMem (fun hm ↦ by linarith [hm.1]), sub_zero]
      · push Not at hx_lo
        rcases lt_or_gt_of_ne hne2 with hx_lt | hx_gt
        · have hξ_in : ξ₁ ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ) := ⟨by linarith, by linarith⟩
          have hz_mem : (⟨ξ₁, x₂⟩ : ℂ) ∈ D.region := by
            rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
            exact ⟨Set.Ioo_subset_Icc_self hξ₁,
              (show D.γ₁ ξ₁ ≤ ξ₂ + δ by linarith [hγ₁_gap ξ₁ hξ_in]).trans hx_lo.le, hx_lt.le⟩
          have hpt_m : Tendsto (fun ε : ℝ ↦ (⟨ξ₁ - ε, x₂⟩ : ℂ)) (𝓝[>] 0)
              (𝓝[D.region] ⟨ξ₁, x₂⟩) := by
            rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
            · have hc : Continuous (fun ε : ℝ ↦ (⟨ξ₁ - ε, x₂⟩ : ℂ)) :=
                Complex.equivRealProdCLM.symm.continuous.comp
                  ((continuous_const.sub continuous_id).prodMk continuous_const)
              simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT hδ_pos, hc2_m.eventually (isOpen_Ioi.mem_nhds hx_lt)]
                with ε hε h2
              dsimp only [Function.comp_def] at h2
              obtain ⟨hε₁, _, hξm_in, _, _⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
              rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
              exact ⟨hε₁,
                (show D.γ₁ (ξ₁ - ε) ≤ ξ₂ + δ by linarith [hγ₁_gap (ξ₁ - ε) hξm_in]).trans hx_lo.le,
                h2.le⟩
          have hpt_p : Tendsto (fun ε : ℝ ↦ (⟨ξ₁ + ε, x₂⟩ : ℂ)) (𝓝[>] 0)
              (𝓝[D.region] ⟨ξ₁, x₂⟩) := by
            rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
            · have hc : Continuous (fun ε : ℝ ↦ (⟨ξ₁ + ε, x₂⟩ : ℂ)) :=
                Complex.equivRealProdCLM.symm.continuous.comp
                  ((continuous_const.add continuous_id).prodMk continuous_const)
              simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT hδ_pos, hc2_p.eventually (isOpen_Ioi.mem_nhds hx_lt)]
                with ε hε h2
              dsimp only [Function.comp_def] at h2
              obtain ⟨_, hε₂, _, hξp_in, _⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
              rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
              exact ⟨hε₂,
                (show D.γ₁ (ξ₁ + ε) ≤ ξ₂ + δ by linarith [hγ₁_gap (ξ₁ + ε) hξp_in]).trans hx_lo.le,
                h2.le⟩
          have hw_m := (hu.2.2.2.1 ⟨ξ₁, x₂⟩ hz_mem).tendsto.comp hpt_m
          have hw_p := (hu.2.2.2.1 ⟨ξ₁, x₂⟩ hz_mem).tendsto.comp hpt_p
          obtain ⟨hK_m, hK_p⟩ := tendsto_K2_slit (x₂ - ξ₂) (by linarith [hx_lo])
          have hdiff := ((hw_m.const_mul Complex.I).mul hK_m).sub
            ((hw_p.const_mul Complex.I).mul hK_p)
          rw [sub_self] at hdiff
          refine hdiff.congr' ?_
          filter_upwards [hc2_m.eventually (isOpen_Ioi.mem_nhds hx_lt),
            hc2_p.eventually (isOpen_Ioi.mem_nhds hx_lt)] with ε h1 h2
          dsimp only [Function.comp_def] at h1 h2
          dsimp only [g_eps]
          rw [Set.indicator_of_mem (show x₂ ∈ Set.Ioc _ _ from ⟨hx_lo, h1.le⟩),
            Set.indicator_of_mem (show x₂ ∈ Set.Ioc _ _ from ⟨hx_lo, h2.le⟩)]
          rfl
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hc2_m.eventually (isOpen_Iio.mem_nhds hx_gt),
            hc2_p.eventually (isOpen_Iio.mem_nhds hx_gt)] with ε h1 h2
          dsimp only [Function.comp_def] at h1 h2
          dsimp only [g_eps]
          rw [Set.indicator_of_notMem (fun hm ↦ by linarith [hm.2, h1]),
            Set.indicator_of_notMem (fun hm ↦ by linarith [hm.2, h2]), sub_zero]
  rw [integral_zero] at h_tend
  refine h_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  obtain ⟨hε₁, hε₂, hξm_in, hξp_in, hε_ne⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
  have hle1 : ξ₂ + δ ≤ D.γ₂ (ξ₁ - ε) := (hγ₂_gap (ξ₁ - ε) hξm_in).le
  have hle2 : ξ₂ + δ ≤ D.γ₂ (ξ₁ + ε) := (hγ₂_gap (ξ₁ + ε) hξp_in).le
  have h1 : IntegrableOn (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ *
        fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) (Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ - ε))) :=
    (continuousOn_K2_vertical_interval hu hε₁ (neg_ne_zero.mpr hε_ne)
      (by linarith [hγ₁_gap (ξ₁ - ε) hξm_in]) le_rfl).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ *
        fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) (Set.Ioc (ξ₂ + δ) (D.γ₂ (ξ₁ + ε))) :=
    (continuousOn_K2_vertical_interval hu hε₂ hε_ne
      (by linarith [hγ₁_gap (ξ₁ + ε) hξp_in]) le_rfl).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  dsimp only [g_eps]
  rw [integral_sub (h1.integrable_indicator measurableSet_Ioc)
    (h2.integrable_indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hle1, intervalIntegral.integral_of_le hle2]

private lemma tendsto_middle_slit_neg_derivX2 {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ₁ ξ₂ δ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁)
    (hδ_pos : 0 < δ) (hδ_mem : δ < min (ξ₁ - D.a₁) (D.b₁ - ξ₁))
    (hγ₁_gap : ∀ t ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ), D.γ₁ t < ξ₂ - δ)
    (hγ₂_gap : ∀ t ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ), ξ₂ + δ < D.γ₂ t)
    (hball : Metric.closedBall (⟨ξ₁, ξ₂⟩ : ℂ) (2 * δ) ⊆ D.interiorRegion) :
    Tendsto (fun ε : ℝ ↦
        (∫ x₂ in (ξ₂ - δ)..(ξ₂ + δ),
            Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) -
          ∫ x₂ in (ξ₂ - δ)..(ξ₂ + δ),
            Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩)
      (𝓝[>] 0) (𝓝 (-derivX2 u ⟨ξ₁, ξ₂⟩)) := by
  let ξ : ℂ := ⟨ξ₁, ξ₂⟩
  have hw_cd : ContDiffOn ℝ 1 (derivX2 u) D.interiorRegion := by
    have hc : ContDiffOn ℝ 1 (fderiv ℝ u) D.interiorRegion :=
      hu.1.fderiv_of_isOpen D.isOpen_interiorRegion (by norm_num)
    have heq : derivX2 u = fun w ↦ (fderiv ℝ u w) Complex.I := funext (derivX2_apply u)
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hc
  have hfdw : ContinuousOn (fderiv ℝ (derivX2 u)) D.interiorRegion :=
    (hw_cd.fderiv_of_isOpen (m := 0) D.isOpen_interiorRegion (by norm_num)).continuousOn
  obtain ⟨zL, _, hzL⟩ := (isCompact_closedBall ξ (2 * δ)).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (by positivity)) (hfdw.mono hball).norm
  set L := max ‖fderiv ℝ (derivX2 u) zL‖ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hLip : ∀ z ∈ Metric.closedBall ξ (2 * δ), ‖derivX2 u z - derivX2 u ξ‖ ≤ L * ‖z - ξ‖ := by
    intro z hz
    have h1 := (convex_closedBall ξ (2 * δ)).norm_image_sub_le_of_norm_fderiv_le (C := L)
      (fun w hw ↦ differentiableAt_derivX2_of_isCompositeSolution hu (hball hw))
      (fun w hw ↦ (isMaxOn_iff.mp hzL w hw).trans (le_max_left _ (0 : ℝ)))
      (Metric.mem_closedBall_self (by positivity)) hz
    simpa [dist_eq_norm] using h1
  have h_err : Tendsto (fun ε : ℝ ↦
      ∫ x₂ in Set.Ioc (ξ₂ - δ) (ξ₂ + δ),
        (Complex.I * (derivX2 u ⟨ξ₁ - ε, x₂⟩ - derivX2 u ξ) *
            fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩ -
          Complex.I * (derivX2 u ⟨ξ₁ + ε, x₂⟩ - derivX2 u ξ) *
            fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩))
      (𝓝[>] 0) (𝓝 0) := by
    have h_zero : (0 : ℂ) = ∫ _ in Set.Ioc (ξ₂ - δ) (ξ₂ + δ), (0 : ℂ) := by simp
    rw [h_zero]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L / Real.pi) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      obtain ⟨hε₁, hε₂, hξm_in, hξp_in, hε_ne⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
      have hsub1 : ContinuousOn (fun x₂ ↦ Complex.I * (derivX2 u ⟨ξ₁ - ε, x₂⟩ - derivX2 u ξ) *
            fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) (Set.Icc (ξ₂ - δ) (ξ₂ + δ)) :=
        ((continuousOn_const.mul ((hu.2.2.2.1.comp
          (Complex.equivRealProdCLM.symm.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousOn
          fun x₂ hx₂ ↦ by
            rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
            exact ⟨hε₁, (hγ₁_gap _ hξm_in).le.trans hx₂.1,
              hx₂.2.trans (hγ₂_gap _ hξm_in).le⟩).sub
          continuousOn_const)).mul (continuous_K2_vertical (-ε) ξ₂
          (neg_ne_zero.mpr hε_ne)).continuousOn)
      have hsub2 : ContinuousOn (fun x₂ ↦ Complex.I * (derivX2 u ⟨ξ₁ + ε, x₂⟩ - derivX2 u ξ) *
            fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) (Set.Icc (ξ₂ - δ) (ξ₂ + δ)) :=
        ((continuousOn_const.mul ((hu.2.2.2.1.comp
          (Complex.equivRealProdCLM.symm.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousOn
          fun x₂ hx₂ ↦ by
            rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
            exact ⟨hε₂, (hγ₁_gap _ hξp_in).le.trans hx₂.1,
              hx₂.2.trans (hγ₂_gap _ hξp_in).le⟩).sub
          continuousOn_const)).mul
          (continuous_K2_vertical ε ξ₂ hε_ne).continuousOn)
      exact ((hsub1.sub hsub2).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono_set volume Set.Ioc_subset_Icc_self)
    · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₂ hx₂
      have hbd_pt : ∀ s : ℝ, |s| = ε →
          ‖Complex.I * (derivX2 u ⟨ξ₁ + s, x₂⟩ - derivX2 u ξ) *
              fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩‖ ≤ L * (2 * Real.pi)⁻¹ := by
        intro s hs
        have hsnz : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs; linarith [hε.1]
        have hs_le : |s| ≤ δ := by rw [hs]; exact hε.2.le
        have hdiff_eq : (⟨ξ₁ + s, x₂⟩ : ℂ) - ξ = ⟨s, x₂ - ξ₂⟩ := by
          apply Complex.ext <;> simp [ξ]
        have hnorm_pt : ‖(⟨ξ₁ + s, x₂⟩ : ℂ) - ξ‖ = Real.sqrt (s ^ 2 + (x₂ - ξ₂) ^ 2) := by
          rw [hdiff_eq, Complex.norm_def, Complex.normSq_apply]; simp [← sq]
        have hsq_le : s ^ 2 + (x₂ - ξ₂) ^ 2 ≤ (2 * δ) ^ 2 := by
          have hs2 : s ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hδ_pos])
          have hy_abs : |x₂ - ξ₂| ≤ δ := abs_le.mpr ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
          have hy2 : (x₂ - ξ₂) ^ 2 ≤ δ ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos hδ_pos]; exact hy_abs)
          nlinarith [sq_nonneg δ]
        have hmem_cb : (⟨ξ₁ + s, x₂⟩ : ℂ) ∈ Metric.closedBall ξ (2 * δ) := by
          rw [Metric.mem_closedBall, dist_eq_norm, hnorm_pt]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
        have hpos_r : 0 < Real.sqrt (s ^ 2 + (x₂ - ξ₂) ^ 2) :=
          Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hsnz) (sq_nonneg _))
        calc ‖Complex.I * (derivX2 u ⟨ξ₁ + s, x₂⟩ - derivX2 u ξ) *
              fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩‖
            = ‖derivX2 u ⟨ξ₁ + s, x₂⟩ - derivX2 u ξ‖ * ‖fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩‖ := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
          _ ≤ (L * ‖(⟨ξ₁ + s, x₂⟩ : ℂ) - ξ‖) * ‖fundamentalKernelDeriv2C ⟨s, x₂ - ξ₂⟩‖ :=
              mul_le_mul (hLip _ hmem_cb) le_rfl (norm_nonneg _)
                (mul_nonneg hL_nn (norm_nonneg _))
          _ = (L * Real.sqrt (s ^ 2 + (x₂ - ξ₂) ^ 2)) *
                (2 * Real.pi * Real.sqrt (s ^ 2 + (x₂ - ξ₂) ^ 2))⁻¹ := by
              rw [hnorm_pt, norm_K2_eq s (x₂ - ξ₂)]
          _ = L * (2 * Real.pi)⁻¹ := by
              have hr0 : Real.sqrt (s ^ 2 + (x₂ - ξ₂) ^ 2) ≠ 0 := hpos_r.ne'
              field_simp [hr0]
      have hL1 := hbd_pt (-ε) (by rw [abs_neg, abs_of_pos hε.1])
      have hR1 := hbd_pt ε (abs_of_pos hε.1)
      simp only [← sub_eq_add_neg] at hL1
      refine (norm_sub_le _ _).trans ?_
      have hsum : L * (2 * Real.pi)⁻¹ + L * (2 * Real.pi)⁻¹ = L / Real.pi := by ring
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₂))] with x₂ hx₂ hx₂_ne
      have hx₂_sub : x₂ - ξ₂ ≠ 0 := sub_ne_zero.mpr (by simpa using hx₂_ne)
      have hξ_in : ξ₁ ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ) := ⟨by linarith, by linarith⟩
      have hz_mem : (⟨ξ₁, x₂⟩ : ℂ) ∈ D.region := by
        rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
        exact ⟨Set.Ioo_subset_Icc_self hξ₁,
          (hγ₁_gap ξ₁ hξ_in).le.trans hx₂.1.le, hx₂.2.trans (hγ₂_gap ξ₁ hξ_in).le⟩
      have hpt_m : Tendsto (fun ε : ℝ ↦ (⟨ξ₁ - ε, x₂⟩ : ℂ)) (𝓝[>] 0) (𝓝[D.region] ⟨ξ₁, x₂⟩) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hc : Continuous (fun ε : ℝ ↦ (⟨ξ₁ - ε, x₂⟩ : ℂ)) :=
            Complex.equivRealProdCLM.symm.continuous.comp
              ((continuous_const.sub continuous_id).prodMk continuous_const)
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
          obtain ⟨hε₁, _, hξm_in, _, _⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
          rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
          exact ⟨hε₁, (hγ₁_gap (ξ₁ - ε) hξm_in).le.trans hx₂.1.le,
            hx₂.2.trans (hγ₂_gap (ξ₁ - ε) hξm_in).le⟩
      have hpt_p : Tendsto (fun ε : ℝ ↦ (⟨ξ₁ + ε, x₂⟩ : ℂ)) (𝓝[>] 0) (𝓝[D.region] ⟨ξ₁, x₂⟩) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hc : Continuous (fun ε : ℝ ↦ (⟨ξ₁ + ε, x₂⟩ : ℂ)) :=
            Complex.equivRealProdCLM.symm.continuous.comp
              ((continuous_const.add continuous_id).prodMk continuous_const)
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
          obtain ⟨_, hε₂, _, hξp_in, _⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
          rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
          exact ⟨hε₂, (hγ₁_gap (ξ₁ + ε) hξp_in).le.trans hx₂.1.le,
            hx₂.2.trans (hγ₂_gap (ξ₁ + ε) hξp_in).le⟩
      have hw_m := ((hu.2.2.2.1 ⟨ξ₁, x₂⟩ hz_mem).tendsto.comp hpt_m).sub
        (tendsto_const_nhds (x := derivX2 u ξ))
      have hw_p := ((hu.2.2.2.1 ⟨ξ₁, x₂⟩ hz_mem).tendsto.comp hpt_p).sub
        (tendsto_const_nhds (x := derivX2 u ξ))
      obtain ⟨hK_m, hK_p⟩ := tendsto_K2_slit (x₂ - ξ₂) hx₂_sub
      have hdiff := ((hw_m.const_mul Complex.I).mul hK_m).sub
        ((hw_p.const_mul Complex.I).mul hK_p)
      simpa [Function.comp_def, sub_self] using hdiff
  have h_main : Tendsto (fun ε : ℝ ↦
      -(Real.pi : ℂ)⁻¹ * derivX2 u ξ *
        (((∫ x₂ in (ξ₂ - δ)..(ξ₂ + δ), ε / ((x₂ - ξ₂) ^ 2 + ε ^ 2) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (-derivX2 u ξ)) := by
    have h_int_eq : ∀ ε > (0 : ℝ),
        ∫ x₂ in (ξ₂ - δ)..(ξ₂ + δ), ε / ((x₂ - ξ₂) ^ 2 + ε ^ 2) =
          2 * Real.arctan (δ / ε) := by
      intro ε hε
      have hshift : ∫ x₂ in (ξ₂ - δ)..(ξ₂ + δ), ε / ((x₂ - ξ₂) ^ 2 + ε ^ 2) =
          ∫ y in (-δ)..δ, ε / (y ^ 2 + ε ^ 2) := by
        simpa using intervalIntegral.integral_comp_sub_right
          (fun y : ℝ ↦ ε / (y ^ 2 + ε ^ 2)) ξ₂ (a := ξ₂ - δ) (b := ξ₂ + δ)
      have heq_f : (∫ y in (-δ)..δ, ε / (y ^ 2 + ε ^ 2)) =
          ε * ∫ y in (-δ)..δ, (ε ^ 2 + y ^ 2)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by rw [div_eq_mul_inv, add_comm]
      rw [hshift, heq_f, integral_inv_sq_add_sq hε.ne', mul_inv_cancel_left₀ hε.ne',
        neg_div, Real.arctan_neg]
      ring
    have harc : Tendsto (fun ε : ℝ ↦ 2 * Real.arctan (δ / ε)) (𝓝[>] 0) (𝓝 Real.pi) := by
      have ht := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (Tendsto.const_mul_atTop hδ_pos tendsto_inv_nhdsGT_zero)
      have ht2 := ht.const_mul 2
      simp only [Function.comp_def, ← div_eq_mul_inv] at ht2
      rwa [mul_div_cancel₀ _ two_ne_zero] at ht2
    have hlim : Tendsto (fun ε : ℝ ↦
        -(Real.pi : ℂ)⁻¹ * derivX2 u ξ *
          (((∫ x₂ in (ξ₂ - δ)..(ξ₂ + δ), ε / ((x₂ - ξ₂) ^ 2 + ε ^ 2) : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 (-(Real.pi : ℂ)⁻¹ * derivX2 u ξ * (Real.pi : ℂ))) := by
      refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp harc).const_mul
        (-(Real.pi : ℂ)⁻¹ * derivX2 u ξ)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      dsimp only [Function.comp_def]
      rw [h_int_eq ε hε]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rwa [show -(Real.pi : ℂ)⁻¹ * derivX2 u ξ * (Real.pi : ℂ) = -derivX2 u ξ by
      field_simp [hpi0]] at hlim
  have hsum := h_main.add h_err
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  obtain ⟨hε₁, hε₂, hξm_in, hξp_in, hε_ne⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
  have hi_L : IntervalIntegrable (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ *
      fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) volume (ξ₂ - δ) (ξ₂ + δ) :=
    (continuousOn_K2_vertical_interval hu hε₁ (neg_ne_zero.mpr hε_ne)
      (hγ₁_gap (ξ₁ - ε) hξm_in).le (hγ₂_gap (ξ₁ - ε) hξm_in).le).intervalIntegrable_of_Icc
      (by linarith)
  have hi_R : IntervalIntegrable (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ *
      fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) volume (ξ₂ - δ) (ξ₂ + δ) :=
    (continuousOn_K2_vertical_interval hu hε₂ hε_ne
      (hγ₁_gap (ξ₁ + ε) hξp_in).le (hγ₂_gap (ξ₁ + ε) hξp_in).le).intervalIntegrable_of_Icc
      (by linarith)
  have hi_m : IntervalIntegrable (fun x₂ ↦
      -(Real.pi : ℂ)⁻¹ * derivX2 u ξ * ((ε / ((x₂ - ξ₂) ^ 2 + ε ^ 2) : ℝ) : ℂ))
      volume (ξ₂ - δ) (ξ₂ + δ) := by
    have hc : Continuous fun x₂ : ℝ ↦ ε / ((x₂ - ξ₂) ^ 2 + ε ^ 2) :=
      continuous_const.div (by fun_prop) fun x₂ ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε.1)).ne'
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hc)).intervalIntegrable _ _
  have hi_e : IntervalIntegrable (fun x₂ ↦
      Complex.I * (derivX2 u ⟨ξ₁ - ε, x₂⟩ - derivX2 u ξ) *
          fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩ -
        Complex.I * (derivX2 u ⟨ξ₁ + ε, x₂⟩ - derivX2 u ξ) *
          fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) volume (ξ₂ - δ) (ξ₂ + δ) := by
    have hsplit : (fun x₂ : ℝ ↦
        Complex.I * (derivX2 u ⟨ξ₁ - ε, x₂⟩ - derivX2 u ξ) *
            fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩ -
          Complex.I * (derivX2 u ⟨ξ₁ + ε, x₂⟩ - derivX2 u ξ) *
            fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) = fun x₂ ↦
        (Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩ -
          Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) -
        (-(Real.pi : ℂ)⁻¹ * derivX2 u ξ * ((ε / ((x₂ - ξ₂) ^ 2 + ε ^ 2) : ℝ) : ℂ)) := by
      ext x₂
      rw [mul_assoc (-(Real.pi : ℂ)⁻¹) (derivX2 u ξ), mul_comm (derivX2 u ξ), ← mul_assoc,
        ← complex_I_mul_K2_diff ε (x₂ - ξ₂) hε_ne]
      ring
    rw [hsplit]
    exact (hi_L.sub hi_R).sub hi_m
  rw [← intervalIntegral.integral_of_le (by linarith : ξ₂ - δ ≤ ξ₂ + δ),
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi_m hi_e, ← intervalIntegral.integral_sub hi_L hi_R]
  refine intervalIntegral.integral_congr fun x₂ _ ↦ ?_
  have hd := complex_I_mul_K2_diff ε (x₂ - ξ₂) hε_ne
  linear_combination -(derivX2 u ξ) * hd

/-! ### Main Interior Cauchy Formula -/

/-- **Interior Cauchy-type representation formula for `∂_{x₂} u`**: for any classical composite
solution `u` (`IsCompositeSolution D u`) on a `VerticalConvexDomain` and any `ξ ∈ D.interiorRegion`,
`derivX2 u ξ = ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) * K₂(γ₂ - ξ) (1 - i γ₂')`
`  - ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) * K₂(γ₁ - ξ) (1 - i γ₁')`. -/
theorem cauchy_formula_interior_derivX2 {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ : ℂ} (hξ : ξ ∈ D.interiorRegion) :
    derivX2 u ξ =
      (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) *
        fundamentalKernelDeriv2C (D.upperGraph x₁ - ξ) *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) -
      (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) *
        fundamentalKernelDeriv2C (D.lowerGraph x₁ - ξ) *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) := by
  have hξ_mem := hξ
  rw [D.mem_interiorRegion_iff] at hξ_mem
  rcases hξ_mem with ⟨hξ₁, hξ₂_lo, hξ₂_hi⟩
  set ξ₁ := ξ.re
  set ξ₂ := ξ.im
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp D.isOpen_interiorRegion ξ hξ
  have hcont1 := (D.continuous_lower ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto
  have hcont2 := (D.continuous_upper ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont1
    ((ξ₂ - D.γ₁ ξ₁) / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont2
    ((D.γ₂ ξ₁ - ξ₂) / 2) (by linarith)
  set δ := min (min (r₀ / 4) (min (ξ₁ - D.a₁) (D.b₁ - ξ₁) / 2))
    (min (min (δ₁ / 2) (δ₂ / 2)) (min ((ξ₂ - D.γ₁ ξ₁) / 4) ((D.γ₂ ξ₁ - ξ₂) / 4)))
  have hm₁ : 0 < ξ₁ - D.a₁ := sub_pos.mpr hξ₁.1
  have hm₂ : 0 < D.b₁ - ξ₁ := sub_pos.mpr hξ₁.2
  have hg₁ : 0 < ξ₂ - D.γ₁ ξ₁ := sub_pos.mpr hξ₂_lo
  have hg₂ : 0 < D.γ₂ ξ₁ - ξ₂ := sub_pos.mpr hξ₂_hi
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_r0 : 2 * δ < r₀ := by
    have h1 : δ ≤ r₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ_mem : δ < min (ξ₁ - D.a₁) (D.b₁ - ξ₁) := by
    have h1 : δ ≤ min (ξ₁ - D.a₁) (D.b₁ - ξ₁) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hball : Metric.closedBall (⟨ξ₁, ξ₂⟩ : ℂ) (2 * δ) ⊆ D.interiorRegion := fun z hz ↦ by
    have hz' : z ∈ Metric.ball ξ r₀ := by
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hz).trans_lt hδ_r0
    exact hball₀ hz'
  have hsub_Icc : Set.Icc (ξ₁ - δ) (ξ₁ + δ) ⊆ Set.Icc D.a₁ D.b₁ := fun t ht ↦
    ⟨by linarith [ht.1, hδ_mem.le.trans (min_le_left _ _)],
     by linarith [ht.2, hδ_mem.le.trans (min_le_right _ _)]⟩
  have hγ₁_gap : ∀ t ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ), D.γ₁ t < ξ₂ - δ := fun t ht ↦ by
    have hd1 : δ ≤ δ₁ / 2 :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have hdt : dist t ξ₁ < δ₁ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h1 := hδ₁_spec (hsub_Icc ht) hdt
    rw [Real.dist_eq, abs_lt] at h1
    have hd2 : δ ≤ (ξ₂ - D.γ₁ ξ₁) / 4 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith [h1.2]
  have hγ₂_gap : ∀ t ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ), ξ₂ + δ < D.γ₂ t := fun t ht ↦ by
    have hd1 : δ ≤ δ₂ / 2 :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    have hdt : dist t ξ₁ < δ₂ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have h2 := hδ₂_spec (hsub_Icc ht) hdt
    rw [Real.dist_eq, abs_lt] at h2
    have hd2 : δ ≤ (D.γ₂ ξ₁ - ξ₂) / 4 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith [h2.1]
  obtain ⟨hii_lo, hii_hi⟩ := intervalIntegrable_greenBoundary_K2_interior hu hξ
  let F : ℝ → ℂ := fun x₁ ↦
    derivX2 u (D.lowerGraph x₁) * fundamentalKernelDeriv2C (D.lowerGraph x₁ - ξ) *
        (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
      derivX2 u (D.upperGraph x₁) * fundamentalKernelDeriv2C (D.upperGraph x₁ - ξ) *
        (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))
  have hF_ii : IntervalIntegrable F volume D.a₁ D.b₁ := hii_lo.sub hii_hi
  have hKc : ContinuousOn (fun z ↦ fundamentalKernelDeriv2C (z - ξ)) {z : ℂ | z.re ≠ ξ₁} :=
    (continuousOn_fundamentalKernelDeriv2C_sub ξ).mono fun z hz h0 ↦
      hz (congrArg Complex.re h0)
  have hK₁c : ContinuousOn (fun z ↦ -Complex.I * (2 * Real.pi : ℂ)⁻¹ *
      (((z.im - ξ₂ : ℝ) : ℂ) + Complex.I * ((z.re - ξ₁ : ℝ) : ℂ))⁻¹ ^ 2) {z : ℂ | z.re ≠ ξ₁} := by
    refine continuousOn_const.mul (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop)
      fun z hz h0 ↦ ?_) 2)
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.ofReal_re, Complex.zero_im] at him
    exact hz (sub_eq_zero.mp him)
  have hdK₁ : ∀ z : ℂ, z.re ≠ ξ₁ →
      HasDerivAt (fun t : ℝ ↦ fundamentalKernelDeriv2C (⟨t, z.im⟩ - ξ))
        (-Complex.I * (2 * Real.pi : ℂ)⁻¹ *
          (((z.im - ξ₂ : ℝ) : ℂ) + Complex.I * ((z.re - ξ₁ : ℝ) : ℂ))⁻¹ ^ 2) z.re :=
    fun z hz ↦ (hasDerivAt_fundamentalKernelDeriv2C_sub (ξ := ξ) (z := z)
      (fun h0 ↦ hz (congrArg Complex.re h0))).1
  have hdK₂ : ∀ z : ℂ, z.re ≠ ξ₁ →
      HasDerivAt (fun t : ℝ ↦ fundamentalKernelDeriv2C (⟨z.re, t⟩ - ξ))
        (-(2 * Real.pi : ℂ)⁻¹ *
          (((z.im - ξ₂ : ℝ) : ℂ) + Complex.I * ((z.re - ξ₁ : ℝ) : ℂ))⁻¹ ^ 2) z.im :=
    fun z hz ↦ (hasDerivAt_fundamentalKernelDeriv2C_sub (ξ := ξ) (z := z)
      (fun h0 ↦ hz (congrArg Complex.re h0))).2
  have hcr : ∀ z : ℂ, z.re ≠ ξ₁ →
      (-(2 * Real.pi : ℂ)⁻¹ *
          (((z.im - ξ₂ : ℝ) : ℂ) + Complex.I * ((z.re - ξ₁ : ℝ) : ℂ))⁻¹ ^ 2) +
        Complex.I * (-Complex.I * (2 * Real.pi : ℂ)⁻¹ *
          (((z.im - ξ₂ : ℝ) : ℂ) + Complex.I * ((z.re - ξ₁ : ℝ) : ℂ))⁻¹ ^ 2) = 0 := by
    intro z _; rw [← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I]; ring
  have h_lhs_tend := tendsto_slit_split_K2 D.hab hξ₁ hF_ii
  have h_low := tendsto_outer_lower_slit_zero hu hξ₁ hδ_pos hδ_mem hγ₁_gap hγ₂_gap
  have h_mid := tendsto_middle_slit_neg_derivX2 hu hξ₁ hδ_pos hδ_mem hγ₁_gap hγ₂_gap hball
  have h_upp := tendsto_outer_upper_slit_zero hu hξ₁ hδ_pos hδ_mem hγ₁_gap hγ₂_gap
  have h_rhs_tend : Tendsto (fun ε : ℝ ↦
      (∫ x₂ in (D.γ₁ (ξ₁ - ε))..(D.γ₂ (ξ₁ - ε)),
          Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) -
        ∫ x₂ in (D.γ₁ (ξ₁ + ε))..(D.γ₂ (ξ₁ + ε)),
          Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩)
      (𝓝[>] 0) (𝓝 (-derivX2 u ξ)) := by
    have hcomb := (h_low.add h_mid).add h_upp
    rw [zero_add, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    obtain ⟨hε₁, hε₂, hξm_in, hξp_in, hε_ne⟩ := eps_mem_Icc_domain hξ₁ hδ_mem hε
    have hL1 : IntervalIntegrable (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ *
          fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) volume (D.γ₁ (ξ₁ - ε)) (ξ₂ - δ) :=
      (continuousOn_K2_vertical_interval hu hε₁ (neg_ne_zero.mpr hε_ne) le_rfl
        (by linarith [hγ₂_gap (ξ₁ - ε) hξm_in])).intervalIntegrable_of_Icc
        (hγ₁_gap (ξ₁ - ε) hξm_in).le
    have hL2 : IntervalIntegrable (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ *
          fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) volume (ξ₂ - δ) (ξ₂ + δ) :=
      (continuousOn_K2_vertical_interval hu hε₁ (neg_ne_zero.mpr hε_ne)
        (hγ₁_gap (ξ₁ - ε) hξm_in).le (hγ₂_gap (ξ₁ - ε) hξm_in).le).intervalIntegrable_of_Icc
        (by linarith)
    have hL3 : IntervalIntegrable (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ *
          fundamentalKernelDeriv2C ⟨-ε, x₂ - ξ₂⟩) volume (ξ₂ + δ) (D.γ₂ (ξ₁ - ε)) :=
      (continuousOn_K2_vertical_interval hu hε₁ (neg_ne_zero.mpr hε_ne)
        (by linarith [hγ₁_gap (ξ₁ - ε) hξm_in]) le_rfl).intervalIntegrable_of_Icc
        (hγ₂_gap (ξ₁ - ε) hξm_in).le
    have hR1 : IntervalIntegrable (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ *
          fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) volume (D.γ₁ (ξ₁ + ε)) (ξ₂ - δ) :=
      (continuousOn_K2_vertical_interval hu hε₂ hε_ne le_rfl
        (by linarith [hγ₂_gap (ξ₁ + ε) hξp_in])).intervalIntegrable_of_Icc
        (hγ₁_gap (ξ₁ + ε) hξp_in).le
    have hR2 : IntervalIntegrable (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ *
          fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) volume (ξ₂ - δ) (ξ₂ + δ) :=
      (continuousOn_K2_vertical_interval hu hε₂ hε_ne
        (hγ₁_gap (ξ₁ + ε) hξp_in).le (hγ₂_gap (ξ₁ + ε) hξp_in).le).intervalIntegrable_of_Icc
        (by linarith)
    have hR3 : IntervalIntegrable (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ *
          fundamentalKernelDeriv2C ⟨ε, x₂ - ξ₂⟩) volume (ξ₂ + δ) (D.γ₂ (ξ₁ + ε)) :=
      (continuousOn_K2_vertical_interval hu hε₂ hε_ne
        (by linarith [hγ₁_gap (ξ₁ + ε) hξp_in]) le_rfl).intervalIntegrable_of_Icc
        (hγ₂_gap (ξ₁ + ε) hξp_in).le
    have hL_sum1 := intervalIntegral.integral_add_adjacent_intervals hL1 hL2
    have hL_sum2 := intervalIntegral.integral_add_adjacent_intervals (hL1.trans hL2) hL3
    have hR_sum1 := intervalIntegral.integral_add_adjacent_intervals hR1 hR2
    have hR_sum2 := intervalIntegral.integral_add_adjacent_intervals (hR1.trans hR2) hR3
    rw [← hL_sum1] at hL_sum2
    rw [← hR_sum1] at hR_sum2
    linear_combination hL_sum2 - hR_sum2
  have h_eq : (∫ x₁ in D.a₁..D.b₁, F x₁) = -derivX2 u ξ := by
    have : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
    refine tendsto_nhds_unique h_lhs_tend (h_rhs_tend.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2))] with ε hε
    have hgr := (green_slit_integral_eq hu hξ₁ hε hKc hK₁c hdK₁ hdK₂ hcr).2.2
    rw [hgr]
    refine congrArg₂ (· - ·)
      (intervalIntegral.integral_congr fun x₂ _ ↦ by
        simp [show (⟨ξ₁ - ε, x₂⟩ : ℂ) - ξ = ⟨-ε, x₂ - ξ₂⟩ by
          apply Complex.ext <;> simp [ξ₁, ξ₂]])
      (intervalIntegral.integral_congr fun x₂ _ ↦ by
        simp [show (⟨ξ₁ + ε, x₂⟩ : ℂ) - ξ = ⟨ε, x₂ - ξ₂⟩ by
          apply Complex.ext <;> simp [ξ₁, ξ₂]])
  have h_sub : (∫ x₁ in D.a₁..D.b₁, F x₁) =
      (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) *
        fundamentalKernelDeriv2C (D.lowerGraph x₁ - ξ) *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) -
      (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) *
        fundamentalKernelDeriv2C (D.upperGraph x₁ - ξ) *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) :=
    intervalIntegral.integral_sub hii_lo hii_hi
  linear_combination -(h_eq.symm.trans h_sub)

end Papers.arxiv_0807_1697

end
