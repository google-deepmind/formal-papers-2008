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

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_0807_1697.FundamentalSolution
import Papers.arxiv_0807_1697.GraphKernelBounds
import Papers.arxiv_0807_1697.KernelSplit
import Papers.arxiv_0807_1697.KernelVUniform

/-!
# Interchange of Cauchy Principal Value and Integration for `kernelV`

Proves the Fubini/dominated-convergence interchange theorem (`hasCauchyPV_kernelV_integral`)
between the symmetric Cauchy principal value in `x₁` and the boundary integral in `η₁`, together
with a unified radial-bound `L¹`-continuity criterion (`l1_continuousOn_of_interior_radial_bound`)
and interior `[c, d] ⊂ (a₁, b₁)` continuity (`continuousOn_kernelVPV_integral`,
`continuousOn_kernelV_integral`) for `L¹([a₁, b₁])` densities that are locally bounded on
`(a₁, b₁)`.

## Main declarations

* `Papers.«arxiv-0807.1697».integrableOn_kernelV_integral_div_sub`
* `Papers.«arxiv-0807.1697».integrableOn_mul_kernelVPV`
* `Papers.«arxiv-0807.1697».integrableOn_mul_kernelV`
* `Papers.«arxiv-0807.1697».hasCauchyPV_kernelV_integral`
* `Papers.«arxiv-0807.1697».l1_continuousOn_of_interior_radial_bound`
* `Papers.«arxiv-0807.1697».continuousOn_integral_of_interior_radial_bound`
* `Papers.«arxiv-0807.1697».l1_continuousOn_mul_of_log_bound`
* `Papers.«arxiv-0807.1697».l1_continuousOn_kernelVPV`
* `Papers.«arxiv-0807.1697».continuousOn_kernelVPV_integral`
* `Papers.«arxiv-0807.1697».l1_continuousOn_kernelV`
* `Papers.«arxiv-0807.1697».continuousOn_kernelV_integral`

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

/-! ### Measurability, product integrability, and `L¹`-log domination helpers -/

private lemma measurableSet_outer_gt (ξ δ : ℝ) : MeasurableSet {x₁ : ℝ | δ < |ξ - x₁|} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet

private lemma measurable_abs_log_abs_sub (ξ₁ : ℝ) :
    Measurable fun η₁ : ℝ ↦ |Real.log (|η₁ - ξ₁|)| :=
  continuous_abs.measurable.comp
    (Real.measurable_log.comp (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)

private lemma kernelV_eq_formula (γ_target γ_src : ℝ → ℝ) (η₁ x₁ : ℝ) :
    kernelV γ_target γ_src η₁ x₁ = (2 * Real.pi : ℂ)⁻¹ *
      ((1 / 2 : ℂ) * (Real.log ((η₁ - x₁) ^ 2 + (γ_src η₁ - γ_target x₁) ^ 2) : ℂ) -
        Complex.I * (Real.arctan ((γ_src η₁ - γ_target x₁) / (η₁ - x₁)) : ℂ)) := by
  simp [kernelV_apply, fundamentalKernelC_apply, fundamentalKernel_def]

private lemma aestronglyMeasurable_kernelV_prod {γ_target γ_src : ℝ → ℝ} {a₁ b₁ : ℝ}
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    {T : Set ℝ} (hT_sub : T ⊆ Set.Icc a₁ b₁) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ kernelV γ_target γ_src p.1 p.2)
      ((volume.restrict (Set.Icc a₁ b₁)).prod (volume.restrict T)) := by
  have hm_src : AEMeasurable (fun p : ℝ × ℝ ↦ γ_src p.1)
      ((volume.restrict (Set.Icc a₁ b₁)).prod (volume.restrict T)) :=
    (hgs_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hm_tgt : AEMeasurable (fun p : ℝ × ℝ ↦ γ_target p.2)
      ((volume.restrict (Set.Icc a₁ b₁)).prod (volume.restrict T)) :=
    ((hgt_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono_set _ hT_sub)).aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hm_dx : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 - p.2)
      ((volume.restrict (Set.Icc a₁ b₁)).prod (volume.restrict T)) :=
    (measurable_fst.sub measurable_snd).aemeasurable
  have hm_dy : AEMeasurable (fun p : ℝ × ℝ ↦ γ_src p.1 - γ_target p.2)
      ((volume.restrict (Set.Icc a₁ b₁)).prod (volume.restrict T)) := hm_src.sub hm_tgt
  have hm_log : AEMeasurable
      (fun p : ℝ × ℝ ↦ Real.log ((p.1 - p.2) ^ 2 + (γ_src p.1 - γ_target p.2) ^ 2))
      ((volume.restrict (Set.Icc a₁ b₁)).prod (volume.restrict T)) :=
    Real.measurable_log.comp_aemeasurable ((hm_dx.pow_const 2).add (hm_dy.pow_const 2))
  have hm_arc : AEMeasurable
      (fun p : ℝ × ℝ ↦ Real.arctan ((γ_src p.1 - γ_target p.2) / (p.1 - p.2)))
      ((volume.restrict (Set.Icc a₁ b₁)).prod (volume.restrict T)) :=
    Real.continuous_arctan.measurable.comp_aemeasurable (hm_dy.div hm_dx)
  have hm_tot : AEMeasurable (fun p : ℝ × ℝ ↦ kernelV γ_target γ_src p.1 p.2)
      ((volume.restrict (Set.Icc a₁ b₁)).prod (volume.restrict T)) := by
    have heq : (fun p : ℝ × ℝ ↦ kernelV γ_target γ_src p.1 p.2) = fun p : ℝ × ℝ ↦
        (2 * Real.pi : ℂ)⁻¹ *
          ((1 / 2 : ℂ) * (Real.log ((p.1 - p.2) ^ 2 + (γ_src p.1 - γ_target p.2) ^ 2) : ℂ) -
            Complex.I * (Real.arctan ((γ_src p.1 - γ_target p.2) / (p.1 - p.2)) : ℂ)) :=
      funext fun p ↦ kernelV_eq_formula γ_target γ_src p.1 p.2
    rw [heq]
    exact (((Complex.continuous_ofReal.measurable.comp_aemeasurable hm_log).const_mul _).sub
      ((Complex.continuous_ofReal.measurable.comp_aemeasurable hm_arc).const_mul _)).const_mul _
  exact hm_tot.aestronglyMeasurable

private lemma continuousOn_kernelV_slice {γ_target γ_src : ℝ → ℝ} {a₁ b₁ ξ₁ : ℝ}
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁)) :
    ContinuousOn (fun η₁ : ℝ ↦ kernelV γ_target γ_src η₁ ξ₁) (Set.Icc a₁ b₁ \ {ξ₁}) := by
  intro η₁ hη₁
  have hne : η₁ - ξ₁ ≠ 0 := sub_ne_zero.mpr hη₁.2
  have hpos : (η₁ - ξ₁) ^ 2 + (γ_src η₁ - γ_target ξ₁) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hne) (sq_nonneg _)).ne'
  have hγ_cw : ContinuousWithinAt γ_src (Set.Icc a₁ b₁ \ {ξ₁}) η₁ :=
    (hgs_cont η₁ hη₁.1).mono Set.sdiff_subset
  have h1 : ContinuousWithinAt
      (fun t : ℝ ↦ Real.log ((t - ξ₁) ^ 2 + (γ_src t - γ_target ξ₁) ^ 2))
      (Set.Icc a₁ b₁ \ {ξ₁}) η₁ :=
    (((continuous_id.sub continuous_const).continuousWithinAt.pow 2).add
      ((hγ_cw.sub continuousWithinAt_const).pow 2)).log hpos
  have h2 : ContinuousWithinAt
      (fun t : ℝ ↦ Real.arctan ((γ_src t - γ_target ξ₁) / (t - ξ₁)))
      (Set.Icc a₁ b₁ \ {ξ₁}) η₁ :=
    Real.continuous_arctan.continuousAt.comp_continuousWithinAt
      ((hγ_cw.sub continuousWithinAt_const).div
        (continuous_id.sub continuous_const).continuousWithinAt hne)
  have heq : (fun t : ℝ ↦ kernelV γ_target γ_src t ξ₁) = fun t : ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * (Real.log ((t - ξ₁) ^ 2 + (γ_src t - γ_target ξ₁) ^ 2) : ℂ) -
          Complex.I * (Real.arctan ((γ_src t - γ_target ξ₁) / (t - ξ₁)) : ℂ)) :=
    funext fun t ↦ kernelV_eq_formula γ_target γ_src t ξ₁
  rw [heq]
  exact (((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h1).const_mul _).sub
    ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h2).const_mul _)).const_mul _

private lemma continuousAt_kernelV_first {γ_target γ_src : ℝ → ℝ} {a₁ b₁ ξ₀ η₁ : ℝ}
    (hξ₀ : ξ₀ ∈ Set.Ioo a₁ b₁) (hη_ne : η₁ ≠ ξ₀)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁)) :
    ContinuousAt (fun ξ₁ : ℝ ↦ kernelV γ_target γ_src η₁ ξ₁) ξ₀ := by
  have hγ_at : ContinuousAt γ_target ξ₀ := hgt_cont.continuousAt (Icc_mem_nhds hξ₀.1 hξ₀.2)
  have hne : η₁ - ξ₀ ≠ 0 := sub_ne_zero.mpr hη_ne
  have hpos : (η₁ - ξ₀) ^ 2 + (γ_src η₁ - γ_target ξ₀) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hne) (sq_nonneg _)).ne'
  have h1 : ContinuousAt (fun ξ₁ : ℝ ↦ Real.log ((η₁ - ξ₁) ^ 2 + (γ_src η₁ - γ_target ξ₁) ^ 2))
      ξ₀ :=
    (((continuousAt_const.sub continuousAt_id).pow 2).add
      ((continuousAt_const.sub hγ_at).pow 2)).log hpos
  have h2 : ContinuousAt (fun ξ₁ : ℝ ↦ Real.arctan ((γ_src η₁ - γ_target ξ₁) / (η₁ - ξ₁))) ξ₀ :=
    Real.continuous_arctan.continuousAt.comp
      ((continuousAt_const.sub hγ_at).div (continuousAt_const.sub continuousAt_id) hne)
  have heq : (fun ξ₁ : ℝ ↦ kernelV γ_target γ_src η₁ ξ₁) = fun ξ₁ : ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * (Real.log ((η₁ - ξ₁) ^ 2 + (γ_src η₁ - γ_target ξ₁) ^ 2) : ℂ) -
          Complex.I * (Real.arctan ((γ_src η₁ - γ_target ξ₁) / (η₁ - ξ₁)) : ℂ)) :=
    funext fun ξ₁ ↦ kernelV_eq_formula γ_target γ_src η₁ ξ₁
  rw [heq]
  exact (((Complex.continuous_ofReal.continuousAt.comp h1).const_mul _).sub
    ((Complex.continuous_ofReal.continuousAt.comp h2).const_mul _)).const_mul _

private lemma abs_log_le_max_of_mem {r₁ r₂ t : ℝ} (hr₁ : 0 < r₁) (ht1 : r₁ ≤ |t|)
    (ht2 : |t| ≤ r₂) : |Real.log (|t|)| ≤ max |Real.log r₁| |Real.log r₂| := by
  have h1 : Real.log r₁ ≤ Real.log |t| := Real.log_le_log hr₁ ht1
  have h2 : Real.log |t| ≤ Real.log r₂ := Real.log_le_log (hr₁.trans_le ht1) ht2
  rw [abs_le]
  exact ⟨by linarith [neg_le_abs (Real.log r₁), le_max_left |Real.log r₁| |Real.log r₂|],
    by linarith [le_abs_self (Real.log r₂), le_max_right |Real.log r₁| |Real.log r₂|]⟩

private lemma integrableOn_mul_log_bound_of_interior {g : ℝ → ℂ} {a₁ b₁ ξ₁ C₀ : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁) (hC₀ : 0 ≤ C₀)
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁))
    (hg_loc : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c d, ‖g η₁‖ ≤ M) :
    IntegrableOn (fun η₁ : ℝ ↦ ‖g η₁‖ * (C₀ * (1 + |Real.log (|η₁ - ξ₁|)|)))
      (Set.Icc a₁ b₁) := by
  set c' := (a₁ + ξ₁) / 2
  set d' := (ξ₁ + b₁) / 2
  have hac' : a₁ < c' := by dsimp [c']; linarith [hξ₁.1]
  have hc'ξ : c' < ξ₁ := by dsimp [c']; linarith [hξ₁.1]
  have hξd' : ξ₁ < d' := by dsimp [d']; linarith [hξ₁.2]
  have hd'b : d' < b₁ := by dsimp [d']; linarith [hξ₁.2]
  set δ := min (ξ₁ - c') (d' - ξ₁)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hc'ξ) (sub_pos.mpr hξd')
  set B_out := C₀ * (1 + max |Real.log δ| |Real.log (b₁ - a₁)|)
  have hB_out_nn : 0 ≤ B_out := mul_nonneg hC₀ (by positivity)
  have hmeas_mul : ∀ s : Set ℝ, s ⊆ Set.Icc a₁ b₁ →
      AEStronglyMeasurable (fun η₁ : ℝ ↦ ‖g η₁‖ * (C₀ * (1 + |Real.log (|η₁ - ξ₁|)|)))
        (volume.restrict s) := fun s hs ↦
    ((hg_int.mono_set hs).norm.aestronglyMeasurable.mul
      ((measurable_const.mul (measurable_const.add
        (measurable_abs_log_abs_sub ξ₁))).aestronglyMeasurable))
  have houter : ∀ p q : ℝ, a₁ ≤ p → q ≤ b₁ → (∀ η₁ ∈ Set.Icc p q, δ ≤ |η₁ - ξ₁|) →
      IntegrableOn (fun η₁ : ℝ ↦ ‖g η₁‖ * (C₀ * (1 + |Real.log (|η₁ - ξ₁|)|)))
        (Set.Icc p q) := by
    intro p q hp hq hfar
    have hdom : IntegrableOn (fun η₁ : ℝ ↦ ‖g η₁‖ * B_out) (Set.Icc p q) :=
      (hg_int.mono_set (Set.Icc_subset_Icc hp hq)).norm.mul_const B_out
    refine hdom.mono' (hmeas_mul _ (Set.Icc_subset_Icc hp hq)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with η₁ hη₁
    have hle_ab : |η₁ - ξ₁| ≤ b₁ - a₁ := abs_sub_le_iff.mpr
      ⟨by linarith [hp, hη₁.2, hξ₁.1], by linarith [hq, hη₁.1, hξ₁.2]⟩
    have hlog := abs_log_le_max_of_mem hδ (hfar η₁ hη₁) hle_ab
    have hnn : 0 ≤ ‖g η₁‖ * (C₀ * (1 + |Real.log (|η₁ - ξ₁|)|)) := by positivity
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hC₀) (norm_nonneg _)
  have hL := houter a₁ c' le_rfl (by linarith) fun η₁ hη₁ ↦ by
    rw [abs_of_nonpos (by linarith [hη₁.2, hc'ξ]), neg_sub]
    exact (min_le_left _ _).trans (by linarith [hη₁.2])
  have hR := houter d' b₁ (by linarith) le_rfl fun η₁ hη₁ ↦ by
    rw [abs_of_nonneg (by linarith [hη₁.1, hξd'])]
    exact (min_le_right _ _).trans (by linarith [hη₁.1])
  have hMid : IntegrableOn (fun η₁ : ℝ ↦ ‖g η₁‖ * (C₀ * (1 + |Real.log (|η₁ - ξ₁|)|)))
      (Set.Icc c' d') := by
    obtain ⟨M0, hM0⟩ := hg_loc c' d' hac' hd'b
    set M := max M0 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hlog_int : IntegrableOn (fun η₁ : ℝ ↦ M * (C₀ * (1 + |Real.log (|η₁ - ξ₁|)|)))
        (Set.Icc c' d') := by
      have h1 := ((abs_log_integral_uniform_bound a₁ b₁).1 ξ₁).mono_set
        (Set.Icc_subset_Icc hac'.le hd'b.le)
      have h2 : IntegrableOn (fun η₁ : ℝ ↦ |Real.log (|η₁ - ξ₁|)|) (Set.Icc c' d') :=
        h1.congr_fun (fun η₁ _ ↦ by simp only [abs_sub_comm]) measurableSet_Icc
      exact IntegrableOn.congr_fun
        (((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add h2).const_mul
          C₀ |>.const_mul M)
        (fun _ _ ↦ rfl) measurableSet_Icc
    refine hlog_int.mono' (hmeas_mul _ (Set.Icc_subset_Icc hac'.le hd'b.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with η₁ hη₁
    have hnn : 0 ≤ ‖g η₁‖ * (C₀ * (1 + |Real.log (|η₁ - ξ₁|)|)) := by positivity
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right ((hM0 η₁ hη₁).trans (le_max_left _ _)) (by positivity)
  have hun : Set.Icc a₁ b₁ = Set.Icc a₁ c' ∪ Set.Icc c' d' ∪ Set.Icc d' b₁ := by
    ext η₁; simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · intro h
      rcases le_or_gt η₁ c' with h1 | h1
      · exact Or.inl (Or.inl ⟨h.1, h1⟩)
      · rcases le_or_gt η₁ d' with h2 | h2
        · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
        · exact Or.inr ⟨h2.le, h.2⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hun]
  exact (hL.union hMid).union hR

/-! ### Product integrability, Fubini interchange, and `HasCauchyPV` for `∫ g kernelV` -/

private lemma integrable_kernelV_prod_div_sub {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ}
    {a₁ b₁ ξ₁ δ : ℝ} (hab : a₁ ≤ b₁) (hδ : 0 < δ)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁)) :
    let S := Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |ξ₁ - x₁|}
    Integrable (fun p : ℝ × ℝ ↦ g p.1 * kernelV γ_target γ_src p.1 p.2 / ((p.2 - ξ₁ : ℝ) : ℂ))
      ((volume.restrict (Set.Icc a₁ b₁)).prod (volume.restrict S)) := by
  intro S
  set μ₁ := volume.restrict (Set.Icc a₁ b₁)
  set μ₂ := volume.restrict S
  have hS_meas : MeasurableSet S := measurableSet_Icc.inter (measurableSet_outer_gt ξ₁ δ)
  have hfin₁ : IsFiniteMeasure μ₁ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hfin₂ : IsFiniteMeasure μ₂ :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top⟩
  set F : ℝ × ℝ → ℂ := fun p ↦ g p.1 * kernelV γ_target γ_src p.1 p.2 / ((p.2 - ξ₁ : ℝ) : ℂ)
  have hm_F : AEStronglyMeasurable F (μ₁.prod μ₂) := by
    have hm_g : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1) (μ₁.prod μ₂) :=
      hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hm_V : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ kernelV γ_target γ_src p.1 p.2)
        (μ₁.prod μ₂) := aestronglyMeasurable_kernelV_prod hgt_cont hgs_cont Set.inter_subset_left
    have hm_inv : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ((p.2 - ξ₁ : ℝ) : ℂ)⁻¹) (μ₁.prod μ₂) :=
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).measurable.inv.comp
        measurable_snd).aestronglyMeasurable
    refine ((hm_g.mul hm_V).mul hm_inv).congr (.of_forall fun p ↦ ?_)
    simp [F, div_eq_mul_inv]
  obtain ⟨K₀, hK₀, hV_bd⟩ := norm_kernelV_le hab hgt_cont hgs_cont
  obtain ⟨B₀, hB₀, hlog_bd⟩ := (abs_log_integral_uniform_bound a₁ b₁).2
  set C_tot : ℝ := δ⁻¹ * (2 * Real.pi)⁻¹ * (B₀ + K₀ * (b₁ - a₁))
  have hm_inv₂ : AEStronglyMeasurable (fun x₁ : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) μ₂ :=
    (Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).measurable.inv.aestronglyMeasurable
  have hslice_meas : ∀ η₁ ∈ Set.Icc a₁ b₁, AEStronglyMeasurable (fun x₁ ↦ F (η₁, x₁)) μ₂ :=
    fun η₁ hη₁ ↦ by
      have hV_int := integrableOn_kernelV hab hgt_cont hgs_cont hη₁
      refine (((hV_int.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono_set _ Set.inter_subset_left)).const_mul (g η₁)).mul
          hm_inv₂).congr (.of_forall fun x₁ ↦ ?_)
      simp [F, div_eq_mul_inv]
  have hslice_dom : ∀ η₁ : ℝ, IntegrableOn
      (fun x₁ : ℝ ↦ δ⁻¹ * ‖g η₁‖ * ((2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀)))
      (Set.Icc a₁ b₁) := fun η₁ ↦
    (((abs_log_integral_uniform_bound a₁ b₁).1 η₁).add
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul (2 * Real.pi)⁻¹
      |>.const_mul (δ⁻¹ * ‖g η₁‖)
  have hslice_ae_bd : ∀ η₁ ∈ Set.Icc a₁ b₁, ∀ᵐ x₁ ∂μ₂, ‖F (η₁, x₁)‖ ≤
      δ⁻¹ * ‖g η₁‖ * ((2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀)) := fun η₁ hη₁ ↦ by
    filter_upwards [ae_restrict_mem hS_meas,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton η₁))] with x₁ hx₁ hne
    have hV_x := hV_bd η₁ hη₁ x₁ hx₁.1 (by simpa using hne)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm x₁ ξ₁, div_eq_mul_inv,
      mul_comm _ |ξ₁ - x₁|⁻¹, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hx₁.2.le) (norm_nonneg _)) hV_x
      (norm_nonneg _) (by positivity)
  have hslice_int : ∀ᵐ η₁ ∂μ₁, Integrable (fun x₁ ↦ F (η₁, x₁)) μ₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with η₁ hη₁
    exact ((hslice_dom η₁).mono_set Set.inter_subset_left).mono'
      (hslice_meas η₁ hη₁) (hslice_ae_bd η₁ hη₁)
  have houter_int : Integrable (fun η₁ ↦ ∫ x₁, ‖F (η₁, x₁)‖ ∂μ₂) μ₁ := by
    have hmeas : AEStronglyMeasurable (fun η₁ ↦ ∫ x₁, ‖F (η₁, x₁)‖ ∂μ₂) μ₁ :=
      hm_F.norm.integral_prod_right'
    refine (hg_int.norm.const_mul C_tot).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with η₁ hη₁
    have hdom_Icc := hslice_dom η₁
    have hbd_ae := hslice_ae_bd η₁ hη₁
    have hle1 : ∫ x₁, ‖F (η₁, x₁)‖ ∂μ₂ ≤ ∫ x₁ in Set.Icc a₁ b₁,
        δ⁻¹ * ‖g η₁‖ * ((2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀)) := by
      have h_int_fn : Integrable (fun x₁ ↦ ‖F (η₁, x₁)‖) μ₂ :=
        ((hdom_Icc.mono_set Set.inter_subset_left).mono' (hslice_meas η₁ hη₁).norm (by
          filter_upwards [hbd_ae] with x₁ hx₁
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hx₁))
      calc ∫ x₁, ‖F (η₁, x₁)‖ ∂μ₂
          ≤ ∫ x₁, δ⁻¹ * ‖g η₁‖ * ((2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀)) ∂μ₂ :=
            integral_mono_ae h_int_fn (hdom_Icc.mono_set Set.inter_subset_left) hbd_ae
        _ ≤ ∫ x₁ in Set.Icc a₁ b₁,
              δ⁻¹ * ‖g η₁‖ * ((2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀)) :=
            setIntegral_mono_set hdom_Icc (.of_forall fun _ ↦ by positivity)
              Set.inter_subset_left.eventuallySubset
    have heq_Icc : ∫ x₁ in Set.Icc a₁ b₁,
          δ⁻¹ * ‖g η₁‖ * ((2 * Real.pi)⁻¹ * (|Real.log (|η₁ - x₁|)| + K₀)) =
        δ⁻¹ * ‖g η₁‖ * (2 * Real.pi)⁻¹ *
          ((∫ x₁ in Set.Icc a₁ b₁, |Real.log (|η₁ - x₁|)|) + K₀ * (b₁ - a₁)) := by
      rw [integral_const_mul, integral_const_mul,
        integral_add ((abs_log_integral_uniform_bound a₁ b₁).1 η₁)
          (integrableOn_const (hs := measure_Icc_lt_top.ne)),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm (b₁ - a₁) K₀]
      ring
    have hnn_int : 0 ≤ ∫ x₁, ‖F (η₁, x₁)‖ ∂μ₂ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn_int]
    calc ∫ x₁, ‖F (η₁, x₁)‖ ∂μ₂
        ≤ δ⁻¹ * ‖g η₁‖ * (2 * Real.pi)⁻¹ *
            ((∫ x₁ in Set.Icc a₁ b₁, |Real.log (|η₁ - x₁|)|) + K₀ * (b₁ - a₁)) :=
          hle1.trans_eq heq_Icc
      _ ≤ δ⁻¹ * ‖g η₁‖ * (2 * Real.pi)⁻¹ * (B₀ + K₀ * (b₁ - a₁)) := by
          have := hlog_bd η₁ hη₁
          gcongr
      _ = C_tot * ‖g η₁‖ := by dsimp only [C_tot]; ring
  exact (MeasureTheory.integrable_prod_iff hm_F).mpr ⟨hslice_int, houter_int⟩

/-- For any `L¹([a₁, b₁])` density `g` and `δ > 0`, the excised function
`x₁ ↦ (∫ η₁ in a₁..b₁, g η₁ * kernelV γ_target γ_src η₁ x₁) / (x₁ - ξ₁)` is integrable on
`Set.Icc a₁ b₁ ∩ {x₁ | δ < |ξ₁ - x₁|}`. -/
theorem integrableOn_kernelV_integral_div_sub {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ}
    {a₁ b₁ ξ₁ δ : ℝ} (hab : a₁ ≤ b₁) (hδ : 0 < δ)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁)) :
    IntegrableOn (fun x₁ : ℝ ↦
      (∫ η₁ in a₁..b₁, g η₁ * kernelV γ_target γ_src η₁ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ))
      (Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |ξ₁ - x₁|}) := by
  have hprod := integrable_kernelV_prod_div_sub (ξ₁ := ξ₁) hab hδ hgt_cont hgs_cont hg_int
  have hint_right : IntegrableOn (fun x₁ : ℝ ↦
      ∫ η₁ in Set.Icc a₁ b₁, g η₁ * kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      (Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |ξ₁ - x₁|}) :=
    hprod.integral_prod_right
  refine hint_right.congr_fun (fun x₁ _ ↦ ?_)
    (measurableSet_Icc.inter (measurableSet_outer_gt ξ₁ δ))
  simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_div]

private lemma cauchyPVTrunc_kernelV_integral_eq {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ}
    {a₁ b₁ ξ₁ δ : ℝ} (hab : a₁ ≤ b₁) (hδ : 0 < δ)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁)) :
    cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
        (∫ η₁ in a₁..b₁, g η₁ * kernelV γ_target γ_src η₁ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ =
      ∫ η₁ in Set.Icc a₁ b₁, g η₁ * cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
        kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ := by
  have hprod := integrable_kernelV_prod_div_sub (ξ₁ := ξ₁) hab hδ hgt_cont hgs_cont hg_int
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun η₁ x₁ ↦ g η₁ * kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) hprod
  have hlhs : cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
      (∫ η₁ in a₁..b₁, g η₁ * kernelV γ_target γ_src η₁ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ =
      ∫ x₁ in Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |ξ₁ - x₁|},
        ∫ η₁ in Set.Icc a₁ b₁,
          g η₁ * kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    rw [cauchyPVTrunc_def, setIntegral_indicator measurableSet_Icc, Set.inter_comm]
    refine setIntegral_congr_fun (measurableSet_Icc.inter (measurableSet_outer_gt ξ₁ δ))
      fun x₁ _ ↦ ?_
    rw [MeasureTheory.integral_div, intervalIntegral.integral_of_le hab,
      integral_Icc_eq_integral_Ioc]
  rw [hlhs, ← hswap]
  refine setIntegral_congr_fun measurableSet_Icc fun η₁ _ ↦ ?_
  rw [cauchyPVTrunc_def, setIntegral_indicator measurableSet_Icc, Set.inter_comm,
    ← integral_const_mul]
  refine setIntegral_congr_fun ((measurableSet_outer_gt ξ₁ δ).inter measurableSet_Icc)
    fun x₁ _ ↦ ?_
  ring

private lemma aestronglyMeasurable_cauchyPVTrunc_kernelV {γ_target γ_src : ℝ → ℝ}
    {a₁ b₁ ξ₁ δ : ℝ} (hab : a₁ ≤ b₁) (hδ : 0 < δ)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁)) :
    AEStronglyMeasurable (fun η₁ : ℝ ↦ cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
      kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ)
      (volume.restrict (Set.Icc a₁ b₁)) := by
  have hprod := integrable_kernelV_prod_div_sub (g := fun _ ↦ (1 : ℂ)) (ξ₁ := ξ₁)
    hab hδ hgt_cont hgs_cont (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine hprod.aestronglyMeasurable.integral_prod_right'.congr (.of_forall fun η₁ ↦ ?_)
  dsimp only
  rw [cauchyPVTrunc_def, setIntegral_indicator measurableSet_Icc, Set.inter_comm]
  refine setIntegral_congr_fun ((measurableSet_outer_gt ξ₁ δ).inter measurableSet_Icc)
    fun x₁ _ ↦ by simp

private lemma aestronglyMeasurable_kernelVPV {γ_target γ_src : ℝ → ℝ} {a₁ b₁ ξ₁ α : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁) (hα : 0 < α)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hgt_h : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
        |deriv γ_target x - deriv γ_target y| ≤ C * |x - y| ^ α) :
    AEStronglyMeasurable (fun η₁ : ℝ ↦ kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁)
      (volume.restrict (Set.Icc a₁ b₁)) := by
  have hab : a₁ ≤ b₁ := (hξ₁.1.trans hξ₁.2).le
  let G : ℝ → ℝ → ℂ := fun δ η₁ ↦ if 0 < δ then
    cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
      kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ else 0
  have hm_G : ∀ δ : ℝ, AEStronglyMeasurable (G δ) (volume.restrict (Set.Icc a₁ b₁)) := fun δ ↦ by
    by_cases hδ : 0 < δ
    · simpa only [G, hδ, ↓reduceIte] using
        aestronglyMeasurable_cauchyPVTrunc_kernelV hab hδ hgt_cont hgs_cont
    · simp only [G, hδ, ↓reduceIte]
      exact aestronglyMeasurable_zero
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) hm_G ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with η₁ hη₁ hne
  have hpv := hasCauchyPV_kernelV hξ₁ hη₁ (by simpa using hne) hα hgt_cont hgs_cont hgt_diff hgt_h
  rw [hasCauchyPV_def] at hpv
  refine hpv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  simp [G, hδ]

/-- Slicewise integrability of `η₁ ↦ g η₁ * kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁` on `[a₁, b₁]`
for every interior point `ξ₁ ∈ (a₁, b₁)`. -/
theorem integrableOn_mul_kernelVPV {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ} {a₁ b₁ ξ₁ α : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁) (hα : 0 < α)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hgt_h : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ_target x - deriv γ_target y| ≤ C * |x - y| ^ α)
    (hsep : γ_src = γ_target ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_target x < γ_src x) ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_src x < γ_target x))
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁))
    (hg_loc : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c d, ‖g η₁‖ ≤ M) :
    IntegrableOn (fun η₁ : ℝ ↦ g η₁ * kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁) (Set.Icc a₁ b₁) := by
  obtain ⟨K, hK_nn, hK⟩ := norm_kernelVPV_le hξ₁.1 hξ₁.2 hα hgt_cont hgs_cont hgt_diff hgt_h hsep
  have hm_VPV := aestronglyMeasurable_kernelVPV hξ₁ hα hgt_cont hgs_cont hgt_diff hgt_h
  have hdom := integrableOn_mul_log_bound_of_interior hξ₁ hK_nn hg_int hg_loc
  refine hdom.mono' (hg_int.aestronglyMeasurable.mul hm_VPV) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with η₁ hη₁ hne
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hK ξ₁ ⟨le_rfl, le_rfl⟩ η₁ hη₁ (by simpa using hne))
    (norm_nonneg _)

/-- Slicewise integrability of `η₁ ↦ g η₁ * kernelV γ_target γ_src η₁ ξ₁` on `[a₁, b₁]` for every
interior point `ξ₁ ∈ (a₁, b₁)`. -/
theorem integrableOn_mul_kernelV {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ} {a₁ b₁ ξ₁ : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁))
    (hg_loc : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c d, ‖g η₁‖ ≤ M) :
    IntegrableOn (fun η₁ : ℝ ↦ g η₁ * kernelV γ_target γ_src η₁ ξ₁) (Set.Icc a₁ b₁) := by
  have hab : a₁ ≤ b₁ := (hξ₁.1.trans hξ₁.2).le
  obtain ⟨K₀, hK₀, hV⟩ := norm_kernelV_le hab hgt_cont hgs_cont
  set K := max (2 * Real.pi)⁻¹ ((2 * Real.pi)⁻¹ * K₀)
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  have hm_V : AEStronglyMeasurable (fun η₁ : ℝ ↦ kernelV γ_target γ_src η₁ ξ₁)
      (volume.restrict (Set.Icc a₁ b₁)) := by
    have hae : (Set.Icc a₁ b₁ \ {ξ₁} : Set ℝ) =ᵐ[volume] Set.Icc a₁ b₁ := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton ξ₁)] with η₁ hη₁
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa using hη₁⟩⟩
    rw [Measure.restrict_congr_set hae.symm]
    exact (continuousOn_kernelV_slice hgs_cont).aestronglyMeasurable
      (measurableSet_Icc.diff (measurableSet_singleton ξ₁))
  have hdom := integrableOn_mul_log_bound_of_interior hξ₁ hK_nn hg_int hg_loc
  refine hdom.mono' (hg_int.aestronglyMeasurable.mul hm_V) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with η₁ hη₁ hne
  have hne' : η₁ ≠ ξ₁ := by simpa using hne
  have h1 := hV η₁ hη₁ ξ₁ (Set.Ioo_subset_Icc_self hξ₁) hne'.symm
  have h2 : (2 * Real.pi)⁻¹ * (|Real.log (|η₁ - ξ₁|)| + K₀) ≤ K * (1 + |Real.log (|η₁ - ξ₁|)|) := by
    have hlog_nn : 0 ≤ |Real.log (|η₁ - ξ₁|)| := abs_nonneg _
    have ha : (2 * Real.pi)⁻¹ ≤ K := le_max_left _ _
    have hb : (2 * Real.pi)⁻¹ * K₀ ≤ K := le_max_right _ _
    nlinarith
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)

/-- **Cauchy principal value interchange theorem** (`Theorem 3`): for `ξ₁ ∈ (a₁, b₁)` and any
`L¹([a₁, b₁])` density `g` locally bounded on `(a₁, b₁)`, the symmetric Cauchy principal value
in `x₁` commutes with the boundary integral in `η₁`:
`PV ∫ x₁, (∫ η₁, g η₁ V(η₁, x₁)) / (x₁ - ξ₁) = ∫ η₁, g η₁ * kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁`.
-/
theorem hasCauchyPV_kernelV_integral {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ} {a₁ b₁ ξ₁ α : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁) (hα : 0 < α)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hgt_h : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ_target x - deriv γ_target y| ≤ C * |x - y| ^ α)
    (hsep : γ_src = γ_target ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_target x < γ_src x) ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_src x < γ_target x))
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁))
    (hg_loc : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c d, ‖g η₁‖ ≤ M) :
    HasCauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
      (∫ η₁ in a₁..b₁, g η₁ * kernelV γ_target γ_src η₁ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (∫ η₁ in a₁..b₁, g η₁ * kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁) := by
  have hab : a₁ ≤ b₁ := (hξ₁.1.trans hξ₁.2).le
  rw [hasCauchyPV_def, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  obtain ⟨K, hK_nn, hK⟩ := norm_cauchyPVTrunc_kernelV_le hξ₁.1 hξ₁.2 hα hgt_cont hgs_cont
    hgt_diff hgt_h hsep
  let F : ℝ → ℝ → ℂ := fun δ η₁ ↦ g η₁ * cauchyPVTrunc ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
    kernelV γ_target γ_src η₁ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ δ
  have hF_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F δ) (volume.restrict (Set.Icc a₁ b₁)) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact hg_int.aestronglyMeasurable.mul
      (aestronglyMeasurable_cauchyPVTrunc_kernelV hab hδ hgt_cont hgs_cont)
  have h_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ η₁ ∂(volume.restrict (Set.Icc a₁ b₁)),
      ‖F δ η₁‖ ≤ ‖g η₁‖ * (K * (1 + |Real.log (|η₁ - ξ₁|)|)) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with η₁ hη₁ hne
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK ξ₁ ⟨le_rfl, le_rfl⟩ η₁ hη₁ (by simpa using hne) δ hδ)
      (norm_nonneg _)
  have hdom := integrableOn_mul_log_bound_of_interior hξ₁ hK_nn hg_int hg_loc
  have hlim : ∀ᵐ η₁ ∂(volume.restrict (Set.Icc a₁ b₁)),
      Tendsto (fun δ : ℝ ↦ F δ η₁) (𝓝[>] 0)
        (𝓝 (g η₁ * kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with η₁ hη₁ hne
    have hpv := hasCauchyPV_kernelV hξ₁ hη₁ (by simpa using hne) hα hgt_cont hgs_cont hgt_diff hgt_h
    rw [hasCauchyPV_def] at hpv
    exact tendsto_const_nhds.mul hpv
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun η₁ ↦ ‖g η₁‖ * (K * (1 + |Real.log (|η₁ - ξ₁|)|))) hF_meas h_bound hdom hlim
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (cauchyPVTrunc_kernelV_integral_eq hab hδ hgt_cont hgs_cont hg_int).symm

/-! ### Unified radial-bound `L¹`-continuity and interior continuity of integrals -/

private lemma tendsto_integral_Icc_radial_zero {Φ : ℝ → ℝ} (hΦ_nn : ∀ t : ℝ, 0 ≤ Φ t)
    {R : ℝ} (hR : 0 < R) (hΦ_int : IntegrableOn Φ (Set.Icc (-R) R)) :
    Tendsto (fun s : ℝ ↦ ∫ t in Set.Icc (-s) s, Φ t) (𝓝[>] 0) (𝓝 0) := by
  have heq : ∀ s ∈ Set.Icc (0 : ℝ) R,
      ∫ t in Set.Icc (-s) s, Φ t = ∫ t in Set.Icc (-R) R, (Set.Icc (-s) s).indicator Φ t := by
    intro s hs
    have hsub : Set.Icc (-s) s ⊆ Set.Icc (-R) R :=
      Set.Icc_subset_Icc (by linarith [hs.2]) hs.2
    symm
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub]
  have hm : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun t ↦ (Set.Icc (-s) s).indicator Φ t)
        (volume.restrict (Set.Icc (-R) R)) :=
    eventually_nhdsWithin_of_forall fun _ _ ↦
      hΦ_int.aestronglyMeasurable.indicator measurableSet_Icc
  have hbd : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Icc (-R) R)),
      ‖(Set.Icc (-s) s).indicator Φ t‖ ≤ Φ t :=
    eventually_nhdsWithin_of_forall fun s _ ↦ .of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun u _ ↦ hΦ_nn u) t)]
      by_cases ht : t ∈ Set.Icc (-s) s <;> simp [ht, hΦ_nn t]
  have hlim : ∀ᵐ t ∂(volume.restrict (Set.Icc (-R) R)),
      Tendsto (fun s : ℝ ↦ (Set.Icc (-s) s).indicator Φ t) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)))] with t ht
    have ht0 : 0 < |t| := abs_pos.mpr (by simpa using ht)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
    have hnot : t ∉ Set.Icc (-s) s := fun hmem ↦ by
      have : |t| ≤ s := abs_le.mpr hmem
      linarith [hs.2]
    simp [Set.indicator_of_notMem hnot]
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    Φ hm hbd hΦ_int hlim
  rw [integral_zero] at htend
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with s hs
  exact (heq s ⟨hs.1.le, hs.2.le⟩).symm

/-- Unified `L¹`-continuity theorem on compact interior subintervals `[c, d] ⊂ (a₁, b₁)` for a
kernel family `H ξ₁ η₁` obeying an interior radial bound `‖H ξ₁ η₁‖ ≤ Φ (η₁ - ξ₁)` on
`[c', d'] ⊃ [c, d]`, a fixed `L¹` dominator `G_out` on `[a₁, b₁] \ (c', d')`, and pointwise
off-diagonal continuity in `ξ₁`. -/
theorem l1_continuousOn_of_interior_radial_bound {H : ℝ → ℝ → ℂ} {Φ G_out : ℝ → ℝ}
    {a₁ b₁ c d c' d' : ℝ} (hac' : a₁ < c') (hc'c : c' < c) (hdd' : d < d') (hd'b : d' < b₁)
    (hΦ_nn : ∀ t : ℝ, 0 ≤ Φ t)
    (hΦ_int : ∀ L > 0, IntegrableOn Φ (Set.Icc (-L) L))
    (hΦ_bdd : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ →
      ∃ B : ℝ, ∀ t : ℝ, r₁ ≤ |t| → |t| ≤ r₂ → Φ t ≤ B)
    (hH_meas : ∀ ξ₁ ∈ Set.Icc c d,
      AEStronglyMeasurable (H ξ₁) (volume.restrict (Set.Icc a₁ b₁)))
    (hH_in : ∀ ξ₁ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc c' d', η₁ ≠ ξ₁ → ‖H ξ₁ η₁‖ ≤ Φ (η₁ - ξ₁))
    (hG_int : IntegrableOn G_out (Set.Icc a₁ b₁))
    (hH_out : ∀ ξ₁ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc a₁ b₁ \ Set.Ioo c' d', ‖H ξ₁ η₁‖ ≤ G_out η₁)
    (hH_cont : ∀ ξ₀ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc a₁ b₁, η₁ ≠ ξ₀ →
      ContinuousAt (fun ξ₁ ↦ H ξ₁ η₁) ξ₀) :
    ∀ ξ₀ ∈ Set.Icc c d, ∀ ε > 0, ∃ δ > 0, ∀ ξ₁ ∈ Set.Icc c d, |ξ₁ - ξ₀| < δ →
      ∫ η₁ in Set.Icc a₁ b₁, ‖H ξ₁ η₁ - H ξ₀ η₁‖ < ε := by
  intro ξ₀ hξ₀ ε hε
  have hcd : c ≤ d := hξ₀.1.trans hξ₀.2
  have hab : a₁ ≤ b₁ := by linarith
  set r_max := min (c - c') (d' - d) / 2
  have hr_max : 0 < r_max := half_pos (lt_min (sub_pos.mpr hc'c) (sub_pos.mpr hdd'))
  have htend_zero := tendsto_integral_Icc_radial_zero hΦ_nn (R := 2 * r_max) (by positivity)
    (hΦ_int (2 * r_max) (by positivity))
  have h_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ t in Set.Icc (-s) s, Φ t < ε / 8 :=
    htend_zero.eventually (gt_mem_nhds (by positivity))
  have h_ex : ∃ s ∈ Set.Ioo (0 : ℝ) r_max, ∫ t in Set.Icc (-2 * s) (2 * s), Φ t < ε / 8 := by
    obtain ⟨s', hs', hlt⟩ := (h_ev.and (Ioo_mem_nhdsGT (by positivity : 0 < 2 * r_max))).exists
    refine ⟨s' / 2, ⟨half_pos hlt.1, by linarith [hlt.2]⟩, ?_⟩
    simpa [show -2 * (s' / 2) = -s' by ring, show 2 * (s' / 2) = s' by ring] using hs'
  obtain ⟨r, ⟨hr, hr_le⟩, hr_int⟩ := h_ex
  set U := Set.Icc (ξ₀ - r) (ξ₀ + r)
  set V := Set.Icc a₁ b₁ \ U
  have hU_sub_mid : U ⊆ Set.Icc c' d' := fun η₁ hη₁ ↦ by
    have hrc : r ≤ (c - c') / 2 := hr_le.le.trans (div_le_div_of_nonneg_right (min_le_left _ _)
      zero_le_two)
    have hrd : r ≤ (d' - d) / 2 := hr_le.le.trans (div_le_div_of_nonneg_right (min_le_right _ _)
      zero_le_two)
    exact ⟨by linarith [hη₁.1, hξ₀.1], by linarith [hη₁.2, hξ₀.2]⟩
  have hU_sub_ab : U ⊆ Set.Icc a₁ b₁ :=
    hU_sub_mid.trans (Set.Icc_subset_Icc hac'.le hd'b.le)
  have hU_meas : MeasurableSet U := measurableSet_Icc
  have hV_meas : MeasurableSet V := measurableSet_Icc.diff hU_meas
  have hdisj : Disjoint U V := disjoint_sdiff_self_right
  have hunion : U ∪ V = Set.Icc a₁ b₁ := Set.union_sdiff_cancel hU_sub_ab
  have hH_int : ∀ ξ₁ ∈ Set.Icc c d, IntegrableOn (H ξ₁) (Set.Icc a₁ b₁) := by
    intro ξ₁ hξ₁
    have hmid_int : IntegrableOn (H ξ₁) (Set.Icc c' d') := by
      have hdom : IntegrableOn (fun η₁ : ℝ ↦ Φ (η₁ - ξ₁)) (Set.Icc c' d') := by
        have hmap : MeasurePreserving (fun η₁ : ℝ ↦ η₁ - ξ₁) volume volume :=
          measurePreserving_sub_right volume ξ₁
        have himg : (fun η₁ : ℝ ↦ η₁ - ξ₁) ⁻¹' Set.Icc (-(b₁ - a₁)) (b₁ - a₁) ⊇ Set.Icc c' d' := by
          intro η₁ hη₁
          exact ⟨by linarith [hη₁.1, hac', hξ₁.2, hd'b, hdd'],
            by linarith [hη₁.2, hd'b, hξ₁.1, hac', hc'c]⟩
        have h1 := (hmap.integrableOn_comp_preimage (Homeomorph.subRight ξ₁).measurableEmbedding
          (s := Set.Icc (-(b₁ - a₁)) (b₁ - a₁))).2
          (hΦ_int (b₁ - a₁) (by linarith [hac', hc'c, hcd, hdd', hd'b]))
        exact h1.mono_set himg
      refine hdom.mono' ((hH_meas ξ₁ hξ₁).mono_measure
        (Measure.restrict_mono_set _ (Set.Icc_subset_Icc hac'.le hd'b.le))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with η₁ hη₁ hne
      exact hH_in ξ₁ hξ₁ η₁ hη₁ (by simpa using hne)
    have hout_int : IntegrableOn (H ξ₁) (Set.Icc a₁ b₁ \ Set.Ioo c' d') := by
      refine (hG_int.mono_set Set.sdiff_subset).mono' ((hH_meas ξ₁ hξ₁).mono_measure
        (Measure.restrict_mono_set _ Set.sdiff_subset))
        (ae_restrict_of_forall_mem (measurableSet_Icc.diff measurableSet_Ioo) fun η₁ hη₁ ↦
          hH_out ξ₁ hξ₁ η₁ hη₁)
    have hun' : Set.Icc a₁ b₁ = Set.Icc c' d' ∪ (Set.Icc a₁ b₁ \ Set.Ioo c' d') := by
      ext η₁; simp only [Set.mem_Icc, Set.mem_union, Set.mem_sdiff, Set.mem_Ioo]
      constructor
      · intro h
        by_cases hm : c' ≤ η₁ ∧ η₁ ≤ d'
        · exact Or.inl hm
        · exact Or.inr ⟨h, fun h0 ↦ hm ⟨h0.1.le, h0.2.le⟩⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨hac'.le.trans h1, h2.trans hd'b.le⟩
        · exact h1
    rw [hun']
    exact hmid_int.union hout_int
  have hinner_bd : ∀ ξ₁ ∈ Set.Icc c d, |ξ₁ - ξ₀| < r / 2 →
      ∫ η₁ in U, ‖H ξ₁ η₁‖ < ε / 8 := by
    intro ξ₁ hξ₁ hdist
    have hU_shift_int : IntegrableOn (fun η₁ : ℝ ↦ Φ (η₁ - ξ₁)) U := by
      have hmap : MeasurePreserving (fun η₁ : ℝ ↦ η₁ - ξ₁) volume volume :=
        measurePreserving_sub_right volume ξ₁
      have hsub : U ⊆ (fun η₁ : ℝ ↦ η₁ - ξ₁) ⁻¹' Set.Icc (-2 * r) (2 * r) := fun η₁ hη₁ ↦ by
        have h1 := (abs_lt.mp hdist)
        exact ⟨by linarith [hη₁.1, h1.2], by linarith [hη₁.2, h1.1]⟩
      have h1 := (hmap.integrableOn_comp_preimage (Homeomorph.subRight ξ₁).measurableEmbedding
        (s := Set.Icc (-2 * r) (2 * r))).2 (by
          simpa [neg_mul] using hΦ_int (2 * r) (by positivity))
      exact h1.mono_set hsub
    have hle1 : ∫ η₁ in U, ‖H ξ₁ η₁‖ ≤ ∫ η₁ in U, Φ (η₁ - ξ₁) := by
      refine setIntegral_mono_ae_restrict ((hH_int ξ₁ hξ₁).mono_set hU_sub_ab).norm hU_shift_int ?_
      filter_upwards [ae_restrict_mem hU_meas,
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with η₁ hη₁ hne
      exact hH_in ξ₁ hξ₁ η₁ (hU_sub_mid hη₁) (by simpa using hne)
    have hle2 : ∫ η₁ in U, Φ (η₁ - ξ₁) ≤ ∫ t in Set.Icc (-2 * r) (2 * r), Φ t := by
      have hmap : MeasurePreserving (fun η₁ : ℝ ↦ η₁ - ξ₁) volume volume :=
        measurePreserving_sub_right volume ξ₁
      have himg : (fun η₁ : ℝ ↦ η₁ - ξ₁) '' U = Set.Icc (ξ₀ - r - ξ₁) (ξ₀ + r - ξ₁) := by
        ext t; simp only [Set.mem_image, Set.mem_Icc, U]
        exact ⟨by rintro ⟨η₁, hη₁, rfl⟩; exact ⟨by linarith [hη₁.1], by linarith [hη₁.2]⟩,
          fun ht ↦ ⟨t + ξ₁, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩⟩
      have heq : ∫ η₁ in U, Φ (η₁ - ξ₁) = ∫ t in Set.Icc (ξ₀ - r - ξ₁) (ξ₀ + r - ξ₁), Φ t := by
        rw [← himg, hmap.setIntegral_image_emb (Homeomorph.subRight ξ₁).measurableEmbedding]
      have hsub : Set.Icc (ξ₀ - r - ξ₁) (ξ₀ + r - ξ₁) ⊆ Set.Icc (-2 * r) (2 * r) := by
        have h1 := abs_lt.mp hdist
        intro t ht; exact ⟨by linarith [ht.1, h1.2], by linarith [ht.2, h1.1]⟩
      rw [heq]
      exact setIntegral_mono_set (by simpa [neg_mul] using hΦ_int (2 * r) (by positivity))
        (.of_forall hΦ_nn) hsub.eventuallySubset
    exact (hle1.trans hle2).trans_lt hr_int
  have hr_half_le : r / 2 ≤ b₁ - a₁ := by
    have h1 : r ≤ (c - c') / 2 := hr_le.le.trans (div_le_div_of_nonneg_right (min_le_left _ _)
      zero_le_two)
    linarith [hac', hdd', hd'b, hcd]
  obtain ⟨B_V, hB_V⟩ := hΦ_bdd (r / 2) (b₁ - a₁) (half_pos hr) hr_half_le
  set G_V : ℝ → ℝ := fun η₁ ↦ 2 * (max B_V 0 + ‖G_out η₁‖)
  have hG_V_int : IntegrableOn G_V V :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hG_int.norm).const_mul 2
      |>.mono_measure (Measure.restrict_mono_set _ Set.sdiff_subset)
  have houter_tend : Tendsto (fun ξ₁ : ℝ ↦ ∫ η₁ in V, ‖H ξ₁ η₁ - H ξ₀ η₁‖)
      (𝓝[Set.Icc c d] ξ₀) (𝓝 0) := by
    have hF_meas : ∀ᶠ ξ₁ in 𝓝[Set.Icc c d] ξ₀,
        AEStronglyMeasurable (fun η₁ ↦ ‖H ξ₁ η₁ - H ξ₀ η₁‖) (volume.restrict V) := by
      filter_upwards [self_mem_nhdsWithin] with ξ₁ hξ₁
      exact (((hH_meas ξ₁ hξ₁).sub (hH_meas ξ₀ hξ₀)).norm).mono_measure
        (Measure.restrict_mono_set _ Set.sdiff_subset)
    have h_ball : Set.Icc c d ∩ {ξ₁ : ℝ | |ξ₁ - ξ₀| < r / 2} ∈ 𝓝[Set.Icc c d] ξ₀ :=
      inter_mem_nhdsWithin (Set.Icc c d) (Metric.ball_mem_nhds ξ₀ (half_pos hr))
    have h_bd : ∀ᶠ ξ₁ in 𝓝[Set.Icc c d] ξ₀, ∀ᵐ η₁ ∂(volume.restrict V),
        ‖‖H ξ₁ η₁ - H ξ₀ η₁‖‖ ≤ G_V η₁ := by
      filter_upwards [h_ball] with ξ₁ ⟨hξ₁_cd, hdist⟩
      filter_upwards [ae_restrict_mem hV_meas] with η₁ hη₁
      have hη_nU : η₁ ∉ U := hη₁.2
      have hη_far0 : r < |η₁ - ξ₀| := by
        by_contra hle; exact hη_nU (abs_le.mp (not_lt.mp hle) |> fun h ↦
          ⟨by linarith [h.1], by linarith [h.2]⟩)
      have hpt_bd : ∀ ξ ∈ Set.Icc c d, |ξ - ξ₀| < r / 2 →
          ‖H ξ η₁‖ ≤ max B_V 0 + ‖G_out η₁‖ := by
        intro ξ hξ hξ_d
        by_cases hm : η₁ ∈ Set.Icc c' d'
        · have hne : η₁ ≠ ξ := fun h0 ↦ by
            rw [h0] at hη_far0
            linarith [abs_lt.mp hξ_d]
          have h1 : r / 2 ≤ |η₁ - ξ| := by
            have := abs_sub_abs_le_abs_sub (η₁ - ξ₀) (ξ - ξ₀)
            rw [show (η₁ - ξ₀) - (ξ - ξ₀) = η₁ - ξ by ring] at this
            linarith [le_abs_self (|η₁ - ξ₀| - |ξ - ξ₀|)]
          have h2 : |η₁ - ξ| ≤ b₁ - a₁ := abs_sub_le_iff.mpr
            ⟨by linarith [hη₁.1.2, hξ.1, hac', hc'c],
              by linarith [hη₁.1.1, hξ.2, hdd', hd'b]⟩
          exact ((hH_in ξ hξ η₁ hm hne).trans (hB_V _ h1 h2)).trans
            (le_add_of_le_of_nonneg (le_max_left _ _) (norm_nonneg _))
        · have hη_out : η₁ ∈ Set.Icc a₁ b₁ \ Set.Ioo c' d' :=
            ⟨hη₁.1, fun h0 ↦ hm ⟨h0.1.le, h0.2.le⟩⟩
          exact ((hH_out ξ hξ η₁ hη_out).trans (le_abs_self _)).trans
            (le_add_of_nonneg_of_le (le_max_right _ _) le_rfl)
      have h1 := hpt_bd ξ₁ hξ₁_cd hdist
      have h0 := hpt_bd ξ₀ hξ₀ (by simpa using half_pos hr)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖H ξ₁ η₁ - H ξ₀ η₁‖ ≤ ‖H ξ₁ η₁‖ + ‖H ξ₀ η₁‖ := norm_sub_le _ _
        _ ≤ G_V η₁ := by dsimp only [G_V]; linarith
    have hlim : ∀ᵐ η₁ ∂(volume.restrict V),
        Tendsto (fun ξ₁ : ℝ ↦ ‖H ξ₁ η₁ - H ξ₀ η₁‖) (𝓝[Set.Icc c d] ξ₀) (𝓝 0) := by
      filter_upwards [ae_restrict_mem hV_meas] with η₁ hη₁
      have hne : η₁ ≠ ξ₀ := fun h0 ↦ hη₁.2 (by subst h0; exact ⟨by linarith, by linarith⟩)
      have hc := (hH_cont ξ₀ hξ₀ η₁ hη₁.1 hne).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Icc c d))
      simpa using (hc.sub (tendsto_const_nhds (x := H ξ₀ η₁))).norm
    have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      G_V hF_meas h_bd hG_V_int hlim
    simpa only [integral_zero] using htend
  obtain ⟨δ₁, hδ₁, houter_lt⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp houter_tend (ε / 2) (by positivity)
  refine ⟨min δ₁ (r / 2), lt_min hδ₁ (half_pos hr), fun ξ₁ hξ₁ hdist ↦ ?_⟩
  have hd1 : dist ξ₁ ξ₀ < δ₁ := by
    rw [Real.dist_eq]
    exact hdist.trans_le (min_le_left _ _)
  have hd2 : |ξ₁ - ξ₀| < r / 2 := hdist.trans_le (min_le_right _ _)
  have hint_diff : IntegrableOn (fun η₁ : ℝ ↦ ‖H ξ₁ η₁ - H ξ₀ η₁‖) (Set.Icc a₁ b₁) :=
    ((hH_int ξ₁ hξ₁).sub (hH_int ξ₀ hξ₀)).norm
  rw [← hunion, setIntegral_union hdisj hV_meas (hint_diff.mono_set hU_sub_ab)
    (hint_diff.mono_set Set.sdiff_subset)]
  have hU_diff : ∫ η₁ in U, ‖H ξ₁ η₁ - H ξ₀ η₁‖ < ε / 2 := by
    have h1 := ((hH_int ξ₁ hξ₁).mono_set hU_sub_ab).norm
    have h0 := ((hH_int ξ₀ hξ₀).mono_set hU_sub_ab).norm
    have hle : ∫ η₁ in U, ‖H ξ₁ η₁ - H ξ₀ η₁‖ ≤
        ∫ η₁ in U, (‖H ξ₁ η₁‖ + ‖H ξ₀ η₁‖) :=
      setIntegral_mono_ae_restrict (hint_diff.mono_set hU_sub_ab) (h1.add h0)
        (.of_forall fun η₁ ↦ norm_sub_le _ _)
    rw [integral_add h1 h0] at hle
    have hb1 := hinner_bd ξ₁ hξ₁ hd2
    have hb0 := hinner_bd ξ₀ hξ₀ (by simpa using half_pos hr)
    linarith
  have hV_diff : ∫ η₁ in V, ‖H ξ₁ η₁ - H ξ₀ η₁‖ < ε / 2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using houter_lt hξ₁ hd1)
  linarith

private lemma continuousOn_integral_of_l1 {H : ℝ → ℝ → ℂ} {a₁ b₁ c d : ℝ} (hab : a₁ ≤ b₁)
    (hH_int : ∀ ξ₁ ∈ Set.Icc c d, IntegrableOn (H ξ₁) (Set.Icc a₁ b₁))
    (hl1 : ∀ ξ₀ ∈ Set.Icc c d, ∀ ε > 0, ∃ δ > 0, ∀ ξ₁ ∈ Set.Icc c d, |ξ₁ - ξ₀| < δ →
      ∫ η₁ in Set.Icc a₁ b₁, ‖H ξ₁ η₁ - H ξ₀ η₁‖ < ε) :
    ContinuousOn (fun ξ₁ : ℝ ↦ ∫ η₁ in a₁..b₁, H ξ₁ η₁) (Set.Icc c d) := by
  rw [Metric.continuousOn_iff]
  intro ξ₀ hξ₀ ε hε
  obtain ⟨δ, hδ, hlt⟩ := hl1 ξ₀ hξ₀ ε hε
  refine ⟨δ, hδ, fun ξ₁ hξ₁ hdist ↦ ?_⟩
  rw [dist_eq_norm, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← integral_sub (hH_int ξ₁ hξ₁) (hH_int ξ₀ hξ₀)]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  exact hlt ξ₁ hξ₁ (by simpa [Real.dist_eq] using hdist)

/-- Continuity of `ξ₁ ↦ ∫ η₁ in a₁..b₁, H ξ₁ η₁` on `[c, d] ⊂ (a₁, b₁)` from
`l1_continuousOn_of_interior_radial_bound`. -/
theorem continuousOn_integral_of_interior_radial_bound {H : ℝ → ℝ → ℂ} {Φ G_out : ℝ → ℝ}
    {a₁ b₁ c d c' d' : ℝ} (hac' : a₁ < c') (hc'c : c' < c) (hdd' : d < d') (hd'b : d' < b₁)
    (hΦ_nn : ∀ t : ℝ, 0 ≤ Φ t)
    (hΦ_int : ∀ L > 0, IntegrableOn Φ (Set.Icc (-L) L))
    (hΦ_bdd : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ →
      ∃ B : ℝ, ∀ t : ℝ, r₁ ≤ |t| → |t| ≤ r₂ → Φ t ≤ B)
    (hH_meas : ∀ ξ₁ ∈ Set.Icc c d,
      AEStronglyMeasurable (H ξ₁) (volume.restrict (Set.Icc a₁ b₁)))
    (hH_int : ∀ ξ₁ ∈ Set.Icc c d, IntegrableOn (H ξ₁) (Set.Icc a₁ b₁))
    (hH_in : ∀ ξ₁ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc c' d', η₁ ≠ ξ₁ → ‖H ξ₁ η₁‖ ≤ Φ (η₁ - ξ₁))
    (hG_int : IntegrableOn G_out (Set.Icc a₁ b₁))
    (hH_out : ∀ ξ₁ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc a₁ b₁ \ Set.Ioo c' d', ‖H ξ₁ η₁‖ ≤ G_out η₁)
    (hH_cont : ∀ ξ₀ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc a₁ b₁, η₁ ≠ ξ₀ →
      ContinuousAt (fun ξ₁ ↦ H ξ₁ η₁) ξ₀) :
    ContinuousOn (fun ξ₁ : ℝ ↦ ∫ η₁ in a₁..b₁, H ξ₁ η₁) (Set.Icc c d) := by
  rcases lt_or_ge d c with hdc | hcd
  · intro ξ₁ hξ₁; exact False.elim (by linarith [hξ₁.1, hξ₁.2, hdc])
  · exact continuousOn_integral_of_l1 (by linarith) hH_int
      (l1_continuousOn_of_interior_radial_bound hac' hc'c hdd' hd'b hΦ_nn hΦ_int hΦ_bdd
        hH_meas hH_in hG_int hH_out hH_cont)

/-- Slicewise integrability and `L¹([a₁, b₁])`-continuity on `[c, d] ⊂ (a₁, b₁)` for kernels
`(ξ₁, η₁) ↦ g η₁ * K ξ₁ η₁` satisfying a uniform logarithmic bound `O(1 + |log |η₁ - ξ₁||)`. -/
theorem l1_continuousOn_mul_of_log_bound {K : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    {a₁ b₁ c d : ℝ} (hac : a₁ < c) (hdb : d < b₁)
    (hK_meas : ∀ ξ₁ ∈ Set.Icc c d,
      AEStronglyMeasurable (K ξ₁) (volume.restrict (Set.Icc a₁ b₁)))
    (hK_bd : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ξ₁ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc a₁ b₁, η₁ ≠ ξ₁ →
      ‖K ξ₁ η₁‖ ≤ C₀ * (1 + |Real.log (|η₁ - ξ₁|)|))
    (hK_cont : ∀ ξ₀ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc a₁ b₁, η₁ ≠ ξ₀ →
      ContinuousAt (fun ξ₁ ↦ K ξ₁ η₁) ξ₀)
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁))
    (hg_loc : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c' d', ‖g η₁‖ ≤ M) :
    (∀ ξ₁ ∈ Set.Icc c d, IntegrableOn (fun η₁ ↦ g η₁ * K ξ₁ η₁) (Set.Icc a₁ b₁)) ∧
      ∀ ξ₀ ∈ Set.Icc c d, ∀ ε > 0, ∃ δ > 0, ∀ ξ₁ ∈ Set.Icc c d, |ξ₁ - ξ₀| < δ →
        ∫ η₁ in Set.Icc a₁ b₁, ‖g η₁ * K ξ₁ η₁ - g η₁ * K ξ₀ η₁‖ < ε := by
  rcases lt_or_ge d c with hdc | hcd
  · exact ⟨fun ξ₁ hξ₁ ↦ False.elim (by linarith [hξ₁.1, hξ₁.2, hdc]),
      fun ξ₀ hξ₀ ↦ False.elim (by linarith [hξ₀.1, hξ₀.2, hdc])⟩
  set c' := (a₁ + c) / 2
  set d' := (d + b₁) / 2
  have hac' : a₁ < c' := by dsimp [c']; linarith
  have hc'c : c' < c := by dsimp [c']; linarith
  have hdd' : d < d' := by dsimp [d']; linarith
  have hd'b : d' < b₁ := by dsimp [d']; linarith
  obtain ⟨C₀, hC₀, hK_le⟩ := hK_bd
  obtain ⟨M0, hM0⟩ := hg_loc c' d' hac' hd'b
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  set Φ : ℝ → ℝ := fun t ↦ M * C₀ * (1 + |Real.log (|t|)|)
  have hΦ_nn : ∀ t : ℝ, 0 ≤ Φ t := fun t ↦ by positivity
  have hΦ_int : ∀ L > 0, IntegrableOn Φ (Set.Icc (-L) L) := fun L _ ↦ by
    have h1 : IntegrableOn (fun t : ℝ ↦ |Real.log (|t|)|) (Set.Icc (-L) L) :=
      ((abs_log_integral_uniform_bound (-L) L).1 0).congr_fun
        (fun t _ ↦ by dsimp only; rw [zero_sub, abs_neg]) measurableSet_Icc
    exact IntegrableOn.congr_fun
      ((((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add h1).const_mul
        (M * C₀))) (fun _ _ ↦ by dsimp only [Φ, Pi.add_apply]) measurableSet_Icc
  have hΦ_bdd : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ →
      ∃ B : ℝ, ∀ t : ℝ, r₁ ≤ |t| → |t| ≤ r₂ → Φ t ≤ B := fun r₁ r₂ hr₁ _ ↦
    ⟨M * C₀ * (1 + max |Real.log r₁| |Real.log r₂|), fun t ht1 ht2 ↦
      mul_le_mul_of_nonneg_left (by linarith [abs_log_le_max_of_mem hr₁ ht1 ht2]) (by positivity)⟩
  set δ_end := min (c - c') (d' - d)
  have hδ_end : 0 < δ_end := lt_min (sub_pos.mpr hc'c) (sub_pos.mpr hdd')
  set B_out := C₀ * (1 + max |Real.log δ_end| |Real.log (b₁ - a₁)|)
  have hB_out : 0 ≤ B_out := mul_nonneg hC₀ (by positivity)
  set G_out : ℝ → ℝ := fun η₁ ↦ ‖g η₁‖ * B_out
  have hG_int : IntegrableOn G_out (Set.Icc a₁ b₁) := hg_int.norm.mul_const B_out
  have hH_int : ∀ ξ₁ ∈ Set.Icc c d,
      IntegrableOn (fun η₁ ↦ g η₁ * K ξ₁ η₁) (Set.Icc a₁ b₁) := fun ξ₁ hξ₁ ↦ by
    have hξ_Ioo : ξ₁ ∈ Set.Ioo a₁ b₁ := ⟨hac.trans_le hξ₁.1, hξ₁.2.trans_lt hdb⟩
    have hdom := integrableOn_mul_log_bound_of_interior hξ_Ioo hC₀ hg_int hg_loc
    refine hdom.mono' (hg_int.aestronglyMeasurable.mul (hK_meas ξ₁ hξ₁)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with η₁ hη₁ hne
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK_le ξ₁ hξ₁ η₁ hη₁ (by simpa using hne)) (norm_nonneg _)
  refine ⟨hH_int, l1_continuousOn_of_interior_radial_bound hac' hc'c hdd' hd'b hΦ_nn hΦ_int hΦ_bdd
    (fun ξ₁ hξ₁ ↦ hg_int.aestronglyMeasurable.mul (hK_meas ξ₁ hξ₁))
    (fun ξ₁ hξ₁ η₁ hη₁ hne ↦ by
      rw [norm_mul]
      have hg_bd : ‖g η₁‖ ≤ M := (hM0 η₁ hη₁).trans (le_max_left _ _)
      have hK1 := hK_le ξ₁ hξ₁ η₁ (Set.Icc_subset_Icc hac'.le hd'b.le hη₁) hne
      calc ‖g η₁‖ * ‖K ξ₁ η₁‖ ≤ M * (C₀ * (1 + |Real.log (|η₁ - ξ₁|)|)) :=
            mul_le_mul hg_bd hK1 (norm_nonneg _) hM
        _ = Φ (η₁ - ξ₁) := by dsimp only [Φ]; ring)
    hG_int
    (fun ξ₁ hξ₁ η₁ hη₁ ↦ by
      have hfar : δ_end ≤ |η₁ - ξ₁| := by
        rcases le_or_gt η₁ c' with h1 | h1
        · rw [abs_of_nonpos (by linarith [hξ₁.1, hc'c])]
          exact (min_le_left _ _).trans (by linarith [hξ₁.1])
        · have h2 : d' ≤ η₁ := not_lt.mp fun hlt ↦ hη₁.2 ⟨h1, hlt⟩
          rw [abs_of_nonneg (by linarith [hξ₁.2, hdd'])]
          exact (min_le_right _ _).trans (by linarith [hξ₁.2])
      have hne : η₁ ≠ ξ₁ := fun h0 ↦ by
        have : |η₁ - ξ₁| = 0 := by simp [h0]
        linarith
      have hle_ab : |η₁ - ξ₁| ≤ b₁ - a₁ := abs_sub_le_iff.mpr
        ⟨by linarith [hη₁.1.2, hξ₁.1, hac], by linarith [hη₁.1.1, hξ₁.2, hdb]⟩
      have hlog := abs_log_le_max_of_mem hδ_end hfar hle_ab
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hK_le ξ₁ hξ₁ η₁ hη₁.1 hne).trans (mul_le_mul_of_nonneg_left (by linarith) hC₀))
        (norm_nonneg _))
    (fun ξ₀ hξ₀ η₁ hη₁ hne ↦ continuousAt_const.mul (hK_cont ξ₀ hξ₀ η₁ hη₁ hne))⟩

/-- Interior `[c, d] ⊂ (a₁, b₁)` `L¹`-continuity of
`ξ₁ ↦ (η₁ ↦ g η₁ * kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁)` on `[a₁, b₁]`. -/
theorem l1_continuousOn_kernelVPV {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ} {a₁ b₁ c d α : ℝ}
    (hac : a₁ < c) (hdb : d < b₁) (hα : 0 < α)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hgt_h : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c' d', ∀ y ∈ Set.Icc c' d',
        |deriv γ_target x - deriv γ_target y| ≤ C * |x - y| ^ α)
    (hsep : γ_src = γ_target ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_target x < γ_src x) ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_src x < γ_target x))
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁))
    (hg_loc : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c' d', ‖g η₁‖ ≤ M) :
    (∀ ξ₁ ∈ Set.Icc c d, IntegrableOn
        (fun η₁ : ℝ ↦ g η₁ * kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁) (Set.Icc a₁ b₁)) ∧
      ∀ ξ₀ ∈ Set.Icc c d, ∀ ε > 0, ∃ δ > 0, ∀ ξ₁ ∈ Set.Icc c d, |ξ₁ - ξ₀| < δ →
        ∫ η₁ in Set.Icc a₁ b₁, ‖g η₁ * kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁ -
          g η₁ * kernelVPV a₁ b₁ γ_target γ_src ξ₀ η₁‖ < ε :=
  l1_continuousOn_mul_of_log_bound hac hdb
    (fun _ hξ₁ ↦ aestronglyMeasurable_kernelVPV
      ⟨hac.trans_le hξ₁.1, hξ₁.2.trans_lt hdb⟩ hα hgt_cont hgs_cont hgt_diff hgt_h)
    (norm_kernelVPV_le hac hdb hα hgt_cont hgs_cont hgt_diff hgt_h hsep)
    (fun _ hξ₀ _ hη₁ hne ↦ continuousAt_kernelVPV
      ⟨hac.trans_le hξ₀.1, hξ₀.2.trans_lt hdb⟩ hη₁ hne hα hgt_cont hgs_cont hgt_diff hgt_h)
    hg_int hg_loc

/-- Interior `[c, d] ⊂ (a₁, b₁)` continuity of `ξ₁ ↦ ∫ η₁ in a₁..b₁, g η₁ * kernelVPV ... ξ₁ η₁`
for any `L¹([a₁, b₁])` density `g` locally bounded on `(a₁, b₁)`. -/
theorem continuousOn_kernelVPV_integral {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ} {a₁ b₁ c d α : ℝ}
    (hac : a₁ < c) (hdb : d < b₁) (hα : 0 < α)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgt_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ_target x)
    (hgt_h : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c' d', ∀ y ∈ Set.Icc c' d',
        |deriv γ_target x - deriv γ_target y| ≤ C * |x - y| ^ α)
    (hsep : γ_src = γ_target ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_target x < γ_src x) ∨
      (∀ x ∈ Set.Ioo a₁ b₁, γ_src x < γ_target x))
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁))
    (hg_loc : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c' d', ‖g η₁‖ ≤ M) :
    ContinuousOn (fun ξ₁ : ℝ ↦
      ∫ η₁ in a₁..b₁, g η₁ * kernelVPV a₁ b₁ γ_target γ_src ξ₁ η₁) (Set.Icc c d) := by
  rcases lt_or_ge d c with hdc | hcd
  · intro ξ₁ hξ₁; exact False.elim (by linarith [hξ₁.1, hξ₁.2, hdc])
  have h := l1_continuousOn_kernelVPV hac hdb hα hgt_cont hgs_cont hgt_diff hgt_h hsep hg_int hg_loc
  exact continuousOn_integral_of_l1 (by linarith) h.1 h.2

/-- Interior `[c, d] ⊂ (a₁, b₁)` `L¹`-continuity of
`ξ₁ ↦ (η₁ ↦ g η₁ * kernelV γ_target γ_src η₁ ξ₁)` on `[a₁, b₁]`. -/
theorem l1_continuousOn_kernelV {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ} {a₁ b₁ c d : ℝ}
    (hac : a₁ < c) (hdb : d < b₁)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁))
    (hg_loc : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c' d', ‖g η₁‖ ≤ M) :
    (∀ ξ₁ ∈ Set.Icc c d, IntegrableOn
        (fun η₁ : ℝ ↦ g η₁ * kernelV γ_target γ_src η₁ ξ₁) (Set.Icc a₁ b₁)) ∧
      ∀ ξ₀ ∈ Set.Icc c d, ∀ ε > 0, ∃ δ > 0, ∀ ξ₁ ∈ Set.Icc c d, |ξ₁ - ξ₀| < δ →
        ∫ η₁ in Set.Icc a₁ b₁, ‖g η₁ * kernelV γ_target γ_src η₁ ξ₁ -
          g η₁ * kernelV γ_target γ_src η₁ ξ₀‖ < ε := by
  rcases lt_or_ge d c with hdc | hcd
  · exact ⟨fun ξ₁ hξ₁ ↦ False.elim (by linarith [hξ₁.1, hξ₁.2, hdc]),
      fun ξ₀ hξ₀ ↦ False.elim (by linarith [hξ₀.1, hξ₀.2, hdc])⟩
  have hab : a₁ ≤ b₁ := by linarith
  obtain ⟨K₀, hK₀, hV⟩ := norm_kernelV_le hab hgt_cont hgs_cont
  set K := max (2 * Real.pi)⁻¹ ((2 * Real.pi)⁻¹ * K₀)
  refine l1_continuousOn_mul_of_log_bound hac hdb
    (fun ξ₁ _ ↦ by
      have hae : (Set.Icc a₁ b₁ \ {ξ₁} : Set ℝ) =ᵐ[volume] Set.Icc a₁ b₁ := by
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton ξ₁)] with η₁ hη₁
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa using hη₁⟩⟩
      rw [Measure.restrict_congr_set hae.symm]
      exact (continuousOn_kernelV_slice hgs_cont).aestronglyMeasurable
        (measurableSet_Icc.diff (measurableSet_singleton ξ₁)))
    ⟨K, le_trans (by positivity) (le_max_left _ _), fun ξ₁ hξ₁ η₁ hη₁ hne ↦ by
      have h1 := hV η₁ hη₁ ξ₁ (Set.Icc_subset_Icc hac.le hdb.le hξ₁) hne.symm
      have hlog_nn : 0 ≤ |Real.log (|η₁ - ξ₁|)| := abs_nonneg _
      have ha : (2 * Real.pi)⁻¹ ≤ K := le_max_left _ _
      have hb : (2 * Real.pi)⁻¹ * K₀ ≤ K := le_max_right _ _
      exact h1.trans (by nlinarith)⟩
    (fun _ hξ₀ _ _ hne ↦ continuousAt_kernelV_first
      ⟨hac.trans_le hξ₀.1, hξ₀.2.trans_lt hdb⟩ hne hgt_cont)
    hg_int hg_loc

/-- Interior `[c, d] ⊂ (a₁, b₁)` continuity of
`ξ₁ ↦ ∫ η₁ in a₁..b₁, g η₁ * kernelV γ_target γ_src η₁ ξ₁` for any `L¹([a₁, b₁])` density `g`
locally bounded on `(a₁, b₁)`. -/
theorem continuousOn_kernelV_integral {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ} {a₁ b₁ c d : ℝ}
    (hac : a₁ < c) (hdb : d < b₁)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hg_int : IntegrableOn g (Set.Icc a₁ b₁))
    (hg_loc : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c' d', ‖g η₁‖ ≤ M) :
    ContinuousOn (fun ξ₁ : ℝ ↦
      ∫ η₁ in a₁..b₁, g η₁ * kernelV γ_target γ_src η₁ ξ₁) (Set.Icc c d) := by
  rcases lt_or_ge d c with hdc | hcd
  · intro ξ₁ hξ₁; exact False.elim (by linarith [hξ₁.1, hξ₁.2, hdc])
  have h := l1_continuousOn_kernelV hac hdb hgt_cont hgs_cont hg_int hg_loc
  exact continuousOn_integral_of_l1 (by linarith) h.1 h.2

end Papers.arxiv_0807_1697

end
