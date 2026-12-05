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
public import Papers.arxiv_0807_1697.GraphKernelBounds

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_0807_1697.FundamentalSolution
import Papers.arxiv_0807_1697.GreenSlab

/-!
# Cauchy Principal Value and Normal Limit for Constant-Density `K₂` Graph Integrals

Establishes existence of the symmetric Cauchy principal value of `graphK2Ker γ ⟨ξ₁, γ ξ₁⟩` on
`[a₁, b₁]` together with the normal approach jump `-s / 2` as `δ → 0⁺` for the shifted point
`⟨ξ₁, γ ξ₁ + s * δ⟩` (`s ∈ {1, -1}`):

* `hasCauchyPV_K2_graph_and_limit`: splits `[a₁, b₁]` into outer intervals `[a₁, c], [d, b₁]` and
  a symmetric neighborhood `[ξ₁ - ρ, ξ₁ + ρ]`, decomposes `graphK2Ker` into `tangK2Ker` plus an
  `O(|x₁ - ξ₁|^{α - 1})` integrable remainder, and combines `tangential_K2_limit` with dominated
  convergence.

## Main declarations

* `Papers.«arxiv-0807.1697».hasCauchyPV_K2_graph_and_limit`

## Source correspondence

* `arXiv:0807.1697v1`, Necessary conditions (equations `(9)`–`(12)`, Theorem 2).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-- Existence of the Cauchy principal value `L₀` of the constant-density `K₂` pullback
`graphK2Ker γ ⟨ξ₁, γ ξ₁⟩` on `[a₁, b₁]` and normal limit `L₀ - s / 2` as
`ξ_δ = ⟨ξ₁, γ ξ₁ + s * δ⟩` approaches the boundary point (`δ → 0⁺`, `s ∈ {1, -1}`). -/
theorem hasCauchyPV_K2_graph_and_limit {γ : ℝ → ℝ} {a₁ b₁ ξ₁ α s : ℝ}
    (hab : a₁ < b₁) (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁) (hα : 0 < α) (hs : s = 1 ∨ s = -1)
    (hγ_cont : ContinuousOn γ (Set.Icc a₁ b₁))
    (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_d_int : IntegrableOn (deriv γ) (Set.Icc a₁ b₁))
    (hγ_h : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α) :
    ∃ L₀ : ℂ,
      HasCauchyPV ((Set.Icc a₁ b₁).indicator (graphK2Ker γ ⟨ξ₁, γ ξ₁⟩)) ξ₁ L₀ ∧
      Tendsto (fun δ : ℝ ↦ ∫ x₁ in a₁..b₁, graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁)
        (𝓝[>] 0) (𝓝 (L₀ - (s : ℂ) / 2)) := by
  set ρ := min (ξ₁ - a₁) (b₁ - ξ₁) / 2
  have hm₁ : 0 < ξ₁ - a₁ := sub_pos.mpr hξ₁.1
  have hm₂ : 0 < b₁ - ξ₁ := sub_pos.mpr hξ₁.2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  set c := ξ₁ - ρ
  set d := ξ₁ + ρ
  have hac : a₁ < c := by
    have h1 : ρ ≤ (ξ₁ - a₁) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp [c]; linarith
  have hdb : d < b₁ := by
    have h2 : ρ ≤ (b₁ - ξ₁) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp [d]; linarith
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have hξ_cd : ξ₁ ∈ Set.Icc c d := ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
  obtain ⟨C, hC_nn, hC⟩ := hγ_h c d hac hdb
  have hγ_d_cont : ContinuousOn (deriv γ) (Set.Ioo a₁ b₁) := continuousOn_deriv_of_holder hα hγ_h
  have hsub_Ioo : Set.Icc c d ⊆ Set.Ioo a₁ b₁ := fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  set m := deriv γ ξ₁
  set C_rem := (2 * Real.pi)⁻¹ * (C + (1 + |m|) * C)
  have hrem_bd : ∀ δ ≥ (0 : ℝ), ∀ x₁ ∈ Set.Icc c d, x₁ ≠ ξ₁ →
      ‖graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ - tangK2Ker ξ₁ s m δ x₁‖ ≤
        C_rem * |x₁ - ξ₁| ^ (α - 1) := fun _ _ x₁ hx₁ hne ↦
    graphK2Ker_sub_tangK2Ker_le hac hdb hC_nn hα hγ_diff hC hξ_cd hx₁ hne
  have h_rpow_int : IntegrableOn (fun x₁ : ℝ ↦ C_rem * |x₁ - ξ₁| ^ (α - 1)) (Set.Icc c d) :=
    (integrableOn_rpow_abs_sub hcd hα).const_mul C_rem
  have h_ae_diff : (Set.Ioo c d \ {ξ₁} : Set ℝ) =ᵐ[volume] Set.Ioo c d := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton ξ₁)] with x₁ hx₁
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa using hx₁⟩⟩
  have h_ae : volume.restrict (Set.Ioo c d \ {ξ₁}) = volume.restrict (Set.Ioo c d) :=
    Measure.restrict_congr_set h_ae_diff
  have hrem0_int : IntegrableOn
      (fun x₁ : ℝ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ - tangK2Ker ξ₁ s m 0 x₁) (Set.Icc c d) := by
    refine h_rpow_int.mono' ?_ ?_
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      have hmap : ContinuousOn (fun x₁ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ)) (Set.Ioo c d) :=
        Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
          (continuousOn_id.prodMk (hγ_cont.mono (Set.Ioo_subset_Icc_self.trans
            (Set.Icc_subset_Icc hac.le hdb.le))))
      have hmeas1 : AEStronglyMeasurable
          (fun x₁ : ℝ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁) (volume.restrict (Set.Ioo c d)) := by
        simp_rw [graphK2Ker_apply]
        have hK : ContinuousOn (fun x₁ : ℝ ↦
            fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁⟩)) (Set.Ioo c d \ {ξ₁}) :=
          (continuousOn_fundamentalKernelDeriv2C_sub ⟨ξ₁, γ ξ₁⟩).comp
            (hmap.mono Set.sdiff_subset) fun x₁ hx₁ h0 ↦
            hx₁.2 (by simpa using congrArg Complex.re h0)
        have hKa : AEStronglyMeasurable (fun x₁ : ℝ ↦
            fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁⟩))
            (volume.restrict (Set.Ioo c d)) := by
          rw [← h_ae]
          exact hK.aestronglyMeasurable (measurableSet_Ioo.diff (measurableSet_singleton ξ₁))
        have hd_cont : ContinuousOn (fun x₁ : ℝ ↦ ((deriv γ x₁ : ℝ) : ℂ)) (Set.Ioo c d) :=
          (Complex.continuous_ofReal.comp_continuousOn (hγ_d_cont.mono hsub_Ioo)).mono
            Set.Ioo_subset_Icc_self
        have hda : AEStronglyMeasurable
            (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))
            (volume.restrict (Set.Ioo c d)) :=
          aestronglyMeasurable_const.sub (aestronglyMeasurable_const.mul
            (hd_cont.aestronglyMeasurable measurableSet_Ioo))
        exact hKa.mul hda
      have hmeas2 : AEStronglyMeasurable (fun x₁ : ℝ ↦ tangK2Ker ξ₁ s m 0 x₁)
          (volume.restrict (Set.Ioo c d)) := by
        have hc : ContinuousOn (fun x₁ : ℝ ↦ tangK2Ker ξ₁ s m 0 x₁) (Set.Ioo c d \ {ξ₁}) := by
          refine ContinuousOn.congr (f := fun x₁ ↦
            -(2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) ?_
            fun x₁ _ ↦ tangK2Ker_zero_eq ξ₁ s m x₁
          exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
            fun x₁ hx₁ ↦ Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx₁.2))
        rw [← h_ae]
        exact hc.aestronglyMeasurable (measurableSet_Ioo.diff (measurableSet_singleton ξ₁))
      exact hmeas1.sub hmeas2
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton ξ₁)] with x₁ hx_ne hx_in
      simpa using hrem_bd 0 le_rfl x₁ hx_in (by simpa using hx_ne)
  have h_far_L : IntegrableOn (fun x₁ : ℝ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁) (Set.Icc a₁ c) :=
    graphK2Ker_integrableOn_far hγ_cont hγ_d_int hac.le le_rfl (hcd.trans hdb.le)
      fun x₁ hx₁ h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only at hre
        dsimp [c] at hx₁
        linarith [hx₁.2]
  have h_far_R : IntegrableOn (fun x₁ : ℝ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁) (Set.Icc d b₁) :=
    graphK2Ker_integrableOn_far hγ_cont hγ_d_int hdb.le (hac.le.trans hcd) le_rfl
      fun x₁ hx₁ h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only at hre
        dsimp [d] at hx₁
        linarith [hx₁.1]
  let L_L := ∫ x₁ in a₁..c, graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁
  let L_M := ∫ x₁ in c..d, (graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ - tangK2Ker ξ₁ s m 0 x₁)
  let L_R := ∫ x₁ in d..b₁, graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁
  refine ⟨L_L + L_M + L_R, ?_, ?_⟩
  · have h_pv_T : HasCauchyPV ((Set.Icc c d).indicator (tangK2Ker ξ₁ s m 0)) ξ₁ 0 := by
      rw [hasCauchyPV_def]
      refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hρ_pos] with η hη
      rw [cauchyPVTrunc_def]
      have heq_f : (Set.Icc c d).indicator (tangK2Ker ξ₁ s m 0) =ᵐ[volume.restrict
          {x₁ : ℝ | η < |ξ₁ - x₁|}]
          (Set.Icc c d).indicator (fun x₁ ↦ -(2 * Real.pi : ℂ)⁻¹ * Complex.I *
            ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) := by
        filter_upwards with x₁
        by_cases hx : x₁ ∈ Set.Icc c d
        · simp only [Set.indicator_of_mem hx, tangK2Ker_zero_eq]
        · simp [Set.indicator_of_notMem hx]
      rw [integral_congr_ae heq_f]
      have hset : {x₁ : ℝ | η < |ξ₁ - x₁|} ∩ Set.Icc c d =
          Set.Ico c (ξ₁ - η) ∪ Set.Ioc (ξ₁ + η) d := by
        ext x₁; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union,
          Set.mem_Ico, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_abs.mp h1 with hlt | hgt
          · left; exact ⟨h2.1, by linarith⟩
          · right; exact ⟨by linarith, h2.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨lt_of_lt_of_le (by linarith) (le_abs_self _), ⟨h1, by linarith [hη.1]⟩⟩
          · exact ⟨lt_of_lt_of_le (by linarith) (neg_le_abs _), ⟨by linarith [hη.1], h2⟩⟩
      rw [setIntegral_indicator measurableSet_Icc, hset]
      have hL_ii : IntervalIntegrable (fun x₁ : ℝ ↦ -(2 * Real.pi : ℂ)⁻¹ * Complex.I *
          ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) volume c (ξ₁ - η) :=
        (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x₁ hx₁ ↦
          Complex.ofReal_ne_zero.mpr (by linarith [hx₁.2, hη.1]))).intervalIntegrable_of_Icc
          (by dsimp [c]; linarith [hη.2])
      have hR_ii : IntervalIntegrable (fun x₁ : ℝ ↦ -(2 * Real.pi : ℂ)⁻¹ * Complex.I *
          ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) volume (ξ₁ + η) d :=
        (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x₁ hx₁ ↦
          Complex.ofReal_ne_zero.mpr (by linarith [hx₁.1, hη.1]))).intervalIntegrable_of_Icc
          (by dsimp [d]; linarith [hη.2])
      have hdisj : Disjoint (Set.Ico c (ξ₁ - η)) (Set.Ioc (ξ₁ + η) d) :=
        Set.disjoint_left.mpr fun x₁ hx1 hx2 ↦ by linarith [hx1.2, hx2.1, hη.1]
      rw [setIntegral_union hdisj measurableSet_Ioc
        ((intervalIntegrable_iff_integrableOn_Ico_of_le (by dsimp [c]; linarith [hη.2])).1 hL_ii)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by dsimp [d]; linarith [hη.2])).1 hR_ii)]
      have hIco : ∫ x₁ in Set.Ico c (ξ₁ - η), -(2 * Real.pi : ℂ)⁻¹ * Complex.I *
          ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ =
          -(2 * Real.pi : ℂ)⁻¹ * Complex.I * ∫ x₁ in c..(ξ₁ - η), ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ := by
        rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
          (by dsimp [c]; linarith [hη.2]), intervalIntegral.integral_const_mul]
      have hIoc : ∫ x₁ in Set.Ioc (ξ₁ + η) d, -(2 * Real.pi : ℂ)⁻¹ * Complex.I *
          ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ =
          -(2 * Real.pi : ℂ)⁻¹ * Complex.I * ∫ x₁ in (ξ₁ + η)..d, ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ := by
        rw [← intervalIntegral.integral_of_le (by dsimp [d]; linarith [hη.2]),
          intervalIntegral.integral_const_mul]
      rw [hIco, hIoc, ← mul_add]
      have hcancel : (∫ x₁ in c..(ξ₁ - η), ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) +
          ∫ x₁ in (ξ₁ + η)..d, ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ = 0 := by
        have hsh1 := intervalIntegral.integral_comp_sub_right
          (fun t : ℝ ↦ (t : ℂ)⁻¹) ξ₁ (a := c) (b := ξ₁ - η)
        have hsh2 := intervalIntegral.integral_comp_sub_right
          (fun t : ℝ ↦ (t : ℂ)⁻¹) ξ₁ (a := ξ₁ + η) (b := d)
        simp only [c, d, sub_sub_cancel_left, add_sub_cancel_left] at hsh1 hsh2
        have hneg := intervalIntegral.integral_comp_neg (a := η) (b := ρ) (fun t : ℝ ↦ (t : ℂ)⁻¹)
        have hneg' : ∫ x in (-ρ)..(-η), (x : ℂ)⁻¹ = -∫ x in η..ρ, (x : ℂ)⁻¹ := by
          rw [← hneg, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          push_cast
          ring
        simp only [c, d]
        rw [hsh1, hsh2, hneg']
        ring
      rw [hcancel, mul_zero]
    have h_pv_sum : HasCauchyPV
        (fun x₁ : ℝ ↦ (Set.Icc a₁ c).indicator (graphK2Ker γ ⟨ξ₁, γ ξ₁⟩) x₁ +
          ((Set.Icc c d).indicator (fun x₁ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ -
              tangK2Ker ξ₁ s m 0 x₁) x₁ +
            ((Set.Icc c d).indicator (tangK2Ker ξ₁ s m 0) x₁ +
              (Set.Icc d b₁).indicator (graphK2Ker γ ⟨ξ₁, γ ξ₁⟩) x₁)))
        ξ₁ (L_L + (L_M + (0 + L_R))) := by
      have hi_L : Integrable ((Set.Icc a₁ c).indicator (graphK2Ker γ ⟨ξ₁, γ ξ₁⟩)) volume :=
        h_far_L.integrable_indicator measurableSet_Icc
      have hi_M : Integrable ((Set.Icc c d).indicator
          (fun x₁ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ - tangK2Ker ξ₁ s m 0 x₁)) volume :=
        hrem0_int.integrable_indicator measurableSet_Icc
      have hi_R : Integrable ((Set.Icc d b₁).indicator (graphK2Ker γ ⟨ξ₁, γ ξ₁⟩)) volume :=
        h_far_R.integrable_indicator measurableSet_Icc
      have hi_T : ∀ᶠ η in 𝓝[>] 0, IntegrableOn ((Set.Icc c d).indicator (tangK2Ker ξ₁ s m 0))
          {x₁ : ℝ | η < |ξ₁ - x₁|} := by
        filter_upwards [Ioo_mem_nhdsGT hρ_pos] with η hη
        rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet, Set.inter_comm]
        have hsub : {x₁ : ℝ | η < |ξ₁ - x₁|} ∩ Set.Icc c d ⊆ Set.Icc c d := Set.inter_subset_right
        have hc_on : ContinuousOn (tangK2Ker ξ₁ s m 0)
            ({x₁ : ℝ | η < |ξ₁ - x₁|} ∩ Set.Icc c d) := by
          refine ContinuousOn.congr (f := fun x₁ ↦
            -(2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) ?_
            fun x₁ _ ↦ tangK2Ker_zero_eq ξ₁ s m x₁
          exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x₁ hx₁ ↦ by
            have := hη.1.trans hx₁.1
            exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (by
              intro heq; rw [heq, sub_self, abs_zero] at this; exact lt_irrefl 0 this)))
        have hmeas : MeasurableSet ({x₁ : ℝ | η < |ξ₁ - x₁|} ∩ Set.Icc c d) :=
          (isOpen_lt continuous_const (continuous_abs.comp
            (continuous_const.sub continuous_id))).measurableSet.inter measurableSet_Icc
        have hbd : ∀ x₁ ∈ {x₁ : ℝ | η < |ξ₁ - x₁|} ∩ Set.Icc c d,
            ‖tangK2Ker ξ₁ s m 0 x₁‖ ≤ (2 * Real.pi * η)⁻¹ := fun x₁ hx₁ ↦ by
          rw [tangK2Ker_zero_eq, norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_I, mul_one,
            norm_inv, Complex.norm_real, Real.norm_eq_abs,
            show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
              rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
          rw [← mul_inv]
          refine inv_anti₀ (mul_pos (by positivity) hη.1)
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [abs_sub_comm]; exact hx₁.1.le
        refine MeasureTheory.IntegrableOn.of_bound
          ((measure_mono hsub).trans_lt measure_Icc_lt_top)
          (hc_on.aestronglyMeasurable hmeas) (2 * Real.pi * η)⁻¹ ?_
        filter_upwards [ae_restrict_mem hmeas] with x₁ hx₁
        exact hbd x₁ hx₁
      have hL_eq : ∫ x₁, (Set.Icc a₁ c).indicator (graphK2Ker γ ⟨ξ₁, γ ξ₁⟩) x₁ = L_L := by
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hac.le]
      have hM_eq : ∫ x₁, (Set.Icc c d).indicator
          (fun x₁ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ - tangK2Ker ξ₁ s m 0 x₁) x₁ = L_M := by
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hcd]
      have hR_eq : ∫ x₁, (Set.Icc d b₁).indicator (graphK2Ker γ ⟨ξ₁, γ ξ₁⟩) x₁ = L_R := by
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hdb.le]
      have hpvL := hL_eq ▸ HasCauchyPV.of_integrable hi_L ξ₁
      have hpvM := hM_eq ▸ HasCauchyPV.of_integrable hi_M ξ₁
      have hpvR := hR_eq ▸ HasCauchyPV.of_integrable hi_R ξ₁
      have hTR := h_pv_T.add hpvR hi_T
        (Eventually.of_forall fun _ ↦ hi_R.integrableOn)
      have hMTR := hpvM.add hTR (Eventually.of_forall fun _ ↦ hi_M.integrableOn)
        (hi_T.mono fun η hη ↦ hη.add hi_R.integrableOn)
      exact hpvL.add hMTR (Eventually.of_forall fun _ ↦ hi_L.integrableOn)
        (hi_T.mono fun η hη ↦ hi_M.integrableOn.add (hη.add hi_R.integrableOn))
    rw [show L_L + (L_M + (0 + L_R)) = L_L + L_M + L_R by ring] at h_pv_sum
    refine h_pv_sum.congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton c),
      compl_mem_ae_iff.2 (measure_singleton d)] with x₁ hnc hnd
    have hnc' : x₁ ≠ c := by simpa using hnc
    have hnd' : x₁ ≠ d := by simpa using hnd
    by_cases hx_ab : x₁ ∈ Set.Icc a₁ b₁
    · rw [Set.indicator_of_mem hx_ab]
      rcases lt_or_gt_of_ne hnc' with hlt_c | hgt_c
      · have hx1 : x₁ ∈ Set.Icc a₁ c := ⟨hx_ab.1, hlt_c.le⟩
        have hx2 : x₁ ∉ Set.Icc c d := fun h ↦ absurd h.1 (not_le.mpr hlt_c)
        have hx3 : x₁ ∉ Set.Icc d b₁ := fun h ↦ absurd (hcd.trans h.1) (not_le.mpr hlt_c)
        simp [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2,
          Set.indicator_of_notMem hx3]
      · rcases lt_or_gt_of_ne hnd' with hlt_d | hgt_d
        · have hx1 : x₁ ∉ Set.Icc a₁ c := fun h ↦ absurd h.2 (not_le.mpr hgt_c)
          have hx2 : x₁ ∈ Set.Icc c d := ⟨hgt_c.le, hlt_d.le⟩
          have hx3 : x₁ ∉ Set.Icc d b₁ := fun h ↦ absurd h.1 (not_le.mpr hlt_d)
          simp [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2,
            Set.indicator_of_notMem hx3]
        · have hx1 : x₁ ∉ Set.Icc a₁ c := fun h ↦ absurd (h.2.trans hcd) (not_le.mpr hgt_d)
          have hx2 : x₁ ∉ Set.Icc c d := fun h ↦ absurd h.2 (not_le.mpr hgt_d)
          have hx3 : x₁ ∈ Set.Icc d b₁ := ⟨hgt_d.le, hx_ab.2⟩
          simp [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2,
            Set.indicator_of_mem hx3]
    · have hx1 : x₁ ∉ Set.Icc a₁ c := fun h ↦ hx_ab ⟨h.1, h.2.trans (hcd.trans hdb.le)⟩
      have hx2 : x₁ ∉ Set.Icc c d := fun h ↦ hx_ab ⟨hac.le.trans h.1, h.2.trans hdb.le⟩
      have hx3 : x₁ ∉ Set.Icc d b₁ := fun h ↦ hx_ab ⟨(hac.le.trans hcd).trans h.1, h.2⟩
      simp [Set.indicator_of_notMem hx_ab, Set.indicator_of_notMem hx1,
        Set.indicator_of_notMem hx2, Set.indicator_of_notMem hx3]
  · have h_far_tend : ∀ p q : ℝ, a₁ ≤ p → q ≤ b₁ → p ≤ q → (∀ x₁ ∈ Set.Icc p q, ρ ≤ |x₁ - ξ₁|) →
        Tendsto (fun δ : ℝ ↦ ∫ x₁ in p..q, graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁)
          (𝓝[>] 0) (𝓝 (∫ x₁ in p..q, graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁)) := by
      intro p q ha hb hpq hgap
      have hsub : Set.Icc p q ⊆ Set.Icc a₁ b₁ := Set.Icc_subset_Icc ha hb
      have h_eq : ∀ δ : ℝ, ∫ x₁ in p..q, graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ =
          ∫ x₁ in Set.Ioc p q, graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ :=
        fun δ ↦ intervalIntegral.integral_of_le hpq
      simp_rw [h_eq]
      rw [intervalIntegral.integral_of_le hpq]
      let dom : ℝ → ℝ := fun x₁ ↦ (2 * Real.pi * ρ)⁻¹ * (1 + |deriv γ x₁|)
      have hdom_int : IntegrableOn dom (Set.Ioc p q) :=
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
          ((hγ_d_int.mono_set (Set.Ioc_subset_Icc_self.trans hsub)).norm)).const_mul _
      refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
      · filter_upwards [self_mem_nhdsWithin] with δ _
        refine (graphK2Ker_integrableOn_far hγ_cont hγ_d_int hpq ha hb
          fun x₁ hx₁ h0 ↦ ?_).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono_set volume Set.Ioc_subset_Icc_self)
        have hre := congrArg Complex.re h0
        simp only at hre
        have := hgap x₁ hx₁
        rw [hre, sub_self, abs_zero] at this
        linarith
      · filter_upwards [self_mem_nhdsWithin] with δ _
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₁ hx₁
        have hx₁_Icc : x₁ ∈ Set.Icc p q := Set.Ioc_subset_Icc_self hx₁
        dsimp only [dom]
        rw [graphK2Ker_apply, norm_mul, show (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, γ ξ₁ + s * δ⟩ =
            ⟨x₁ - ξ₁, γ x₁ - (γ ξ₁ + s * δ)⟩ by apply Complex.ext <;> simp]
        have hK_le : ‖fundamentalKernelDeriv2C ⟨x₁ - ξ₁, γ x₁ - (γ ξ₁ + s * δ)⟩‖ ≤
            (2 * Real.pi * ρ)⁻¹ := by
          rw [fundamentalKernelDeriv2C_apply, norm_mul, norm_inv, norm_inv,
            show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
              rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
          rw [← mul_inv]
          refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have him := Complex.abs_im_le_norm
            ((({ re := x₁ - ξ₁, im := γ x₁ - (γ ξ₁ + s * δ) } : ℂ).im : ℂ) +
              Complex.I * (({ re := x₁ - ξ₁, im := γ x₁ - (γ ξ₁ + s * δ) } : ℂ).re : ℂ))
          have him_eq : ((({ re := x₁ - ξ₁, im := γ x₁ - (γ ξ₁ + s * δ) } : ℂ).im : ℂ) +
              Complex.I * (({ re := x₁ - ξ₁, im := γ x₁ - (γ ξ₁ + s * δ) } : ℂ).re : ℂ)).im =
              x₁ - ξ₁ := by simp
          rw [him_eq] at him
          exact (hgap x₁ hx₁_Icc).trans him
        have hd_le : ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ ≤ 1 + |deriv γ x₁| :=
          (norm_sub_le _ _).trans (by
            rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
        exact mul_le_mul hK_le hd_le (norm_nonneg _) (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₁ hx₁
        have hx₁_Icc : x₁ ∈ Set.Icc p q := Set.Ioc_subset_Icc_self hx₁
        have hne : (⟨x₁, γ x₁⟩ : ℂ) ≠ ⟨ξ₁, γ ξ₁⟩ := fun h0 ↦ by
          have hre := congrArg Complex.re h0
          simp only at hre
          have := hgap x₁ hx₁_Icc
          rw [hre, sub_self, abs_zero] at this
          linarith
        have hcK : ContinuousAt (fun y : ℝ ↦ fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, y⟩))
            (γ ξ₁) := by
          have hne0 : (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, γ ξ₁⟩ ≠ 0 := sub_ne_zero.mpr hne
          have hc0 : ContinuousAt (fun z : ℂ ↦ fundamentalKernelDeriv2C z)
              (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁⟩) := by
            simpa only [sub_zero] using
              (continuousOn_fundamentalKernelDeriv2C_sub 0 _ hne0).continuousAt
                (isOpen_ne.mem_nhds hne0)
          have hf : Continuous (fun y : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, y⟩) :=
            continuous_const.sub (Complex.equivRealProdCLM.symm.continuous.comp
              (continuous_const.prodMk continuous_id))
          exact hc0.comp (f := fun y : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, y⟩)
            (hf.continuousAt (x := γ ξ₁))
        have harg : Tendsto (fun δ : ℝ ↦ γ ξ₁ + s * δ) (𝓝[>] 0) (𝓝 (γ ξ₁)) := by
          have hc : Continuous (fun δ : ℝ ↦ γ ξ₁ + s * δ) := by fun_prop
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        simp_rw [graphK2Ker_apply]
        exact (hcK.tendsto.comp harg).mul_const _
    have hL_tend := h_far_tend a₁ c le_rfl (hcd.trans hdb.le) hac.le fun x₁ hx₁ ↦ by
      rw [abs_of_neg (by dsimp [c] at hx₁; linarith [hx₁.2])]; dsimp [c] at hx₁; linarith [hx₁.2]
    have hR_tend := h_far_tend d b₁ (hac.le.trans hcd) le_rfl hdb.le fun x₁ hx₁ ↦ by
      rw [abs_of_pos (by dsimp [d] at hx₁; linarith [hx₁.1])]; dsimp [d] at hx₁; linarith [hx₁.1]
    have h_rem_tend : Tendsto (fun δ : ℝ ↦
        ∫ x₁ in c..d, (graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ - tangK2Ker ξ₁ s m δ x₁))
        (𝓝[>] 0) (𝓝 L_M) := by
      simp_rw [intervalIntegral.integral_of_le hcd]
      dsimp only [L_M]
      rw [intervalIntegral.integral_of_le hcd]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x₁ ↦ C_rem * |x₁ - ξ₁| ^ (α - 1)) ?_ ?_
        (h_rpow_int.mono_set Set.Ioc_subset_Icc_self) ?_
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ_pos : (0 : ℝ) < δ := hδ
        have hne_pt : ∀ x₁ ∈ Set.Icc c d, (⟨x₁, γ x₁⟩ : ℂ) ≠ ⟨ξ₁, γ ξ₁ + s * δ⟩ := by
          intro x₁ _ heq
          have hre := congrArg Complex.re heq
          have him := congrArg Complex.im heq
          simp only at hre him
          rw [hre] at him
          have hsδ : s * δ = 0 := by linarith
          exact mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hδ_pos.ne' hsδ
        have hc1 : ContinuousOn (fun x₁ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁) (Set.Icc c d) := by
          simp_rw [graphK2Ker_apply]
          have hmap : ContinuousOn (fun x₁ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ)) (Set.Icc c d) :=
            Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
              (continuousOn_id.prodMk (hγ_cont.mono (Set.Icc_subset_Icc hac.le hdb.le)))
          exact ((continuousOn_fundamentalKernelDeriv2C_sub ⟨ξ₁, γ ξ₁ + s * δ⟩).comp
            hmap hne_pt).mul (continuousOn_const.sub (continuousOn_const.mul
              (Complex.continuous_ofReal.comp_continuousOn (hγ_d_cont.mono hsub_Ioo))))
        have hc2 : ContinuousOn (fun x₁ ↦ tangK2Ker ξ₁ s m δ x₁) (Set.Icc c d) := by
          simp_rw [tangK2Ker_apply]
          refine (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x₁ _ h0 ↦ ?_))
          have him := congrArg Complex.im h0
          have hre := congrArg Complex.re h0
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            zero_mul, one_mul, zero_add, Complex.ofReal_re, Complex.zero_im,
            Complex.add_re, Complex.mul_re, Complex.zero_re] at him hre
          rw [him, mul_zero] at hre
          have hsδ : s * δ = 0 := by linarith
          exact mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hδ_pos.ne' hsδ
        exact ((hc1.sub hc2).aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono_set volume Set.Ioc_subset_Icc_self)
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ_pos : (0 : ℝ) < δ := hδ
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with x₁ hx₁ hx_ne
        exact hrem_bd δ hδ_pos.le x₁ (Set.Ioc_subset_Icc_self hx₁) (by simpa using hx_ne)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with x₁ hx₁ hx_ne
        have hx₁_ne : x₁ ≠ ξ₁ := by simpa using hx_ne
        have hcG : ContinuousAt
            (fun δ : ℝ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁) 0 := by
          have hne0 : (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, γ ξ₁ + s * 0⟩ ≠ 0 := fun h0 ↦
            hx₁_ne (sub_eq_zero.mp (by simpa using congrArg Complex.re h0))
          have hc0 : ContinuousAt (fun z : ℂ ↦ fundamentalKernelDeriv2C z)
              ((⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, γ ξ₁ + s * 0⟩) := by
            simpa only [sub_zero] using
              (continuousOn_fundamentalKernelDeriv2C_sub 0 _ hne0).continuousAt
                (isOpen_ne.mem_nhds hne0)
          have hf : Continuous (fun δ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, γ ξ₁ + s * δ⟩) :=
            continuous_const.sub (Complex.equivRealProdCLM.symm.continuous.comp
              (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))))
          simp_rw [graphK2Ker_apply]
          exact (hc0.comp (f := fun δ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, γ ξ₁ + s * δ⟩)
            (hf.continuousAt (x := (0 : ℝ)))).mul continuousAt_const
        have hcT : ContinuousAt (fun δ : ℝ ↦ tangK2Ker ξ₁ s m δ x₁) 0 := by
          have hne0 : ((m * (x₁ - ξ₁) - s * 0 : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ) ≠ 0 :=
            fun h0 ↦ hx₁_ne (sub_eq_zero.mp (by simpa using congrArg Complex.im h0))
          simp_rw [tangK2Ker_apply]
          refine ContinuousAt.mul continuousAt_const (ContinuousAt.inv₀ (by fun_prop) hne0)
        have ht := (hcG.tendsto.sub hcT.tendsto).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa [mul_zero] using ht
    have h_tang_tend := tangential_K2_limit ξ₁ ρ s m hρ_pos hs
    have hsum' := ((hL_tend.add (h_rem_tend.add h_tang_tend)).add hR_tend)
    refine hsum'.congr' ?_ |>.trans_eq ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ_pos : (0 : ℝ) < δ := hδ
      have hne_pt : ∀ x₁ ∈ Set.Icc a₁ b₁, (⟨x₁, γ x₁⟩ : ℂ) ≠ ⟨ξ₁, γ ξ₁ + s * δ⟩ := by
        intro x₁ _ heq
        have hre := congrArg Complex.re heq
        have him := congrArg Complex.im heq
        simp only at hre him; rw [hre] at him
        have hsδ : s * δ = 0 := by linarith
        exact mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hδ_pos.ne' hsδ
      have hii_all : IntervalIntegrable (fun x₁ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁)
          volume a₁ b₁ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2
          (graphK2Ker_integrableOn_far hγ_cont hγ_d_int hab.le le_rfl le_rfl hne_pt)
      have h1 := hii_all.mono_set (by
        rw [Set.uIcc_of_le hac.le, Set.uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc le_rfl (hcd.trans hdb.le))
      have h2 := hii_all.mono_set (by
        rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc hac.le hdb.le)
      have h3 := hii_all.mono_set (by
        rw [Set.uIcc_of_le hdb.le, Set.uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc (hac.le.trans hcd) le_rfl)
      have hT_ii : IntervalIntegrable (fun x₁ ↦ tangK2Ker ξ₁ s m δ x₁) volume c d := by
        have hc2 : ContinuousOn (fun x₁ ↦ tangK2Ker ξ₁ s m δ x₁) (Set.Icc c d) := by
          simp_rw [tangK2Ker_apply]
          refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x₁ _ h0 ↦ ?_)
          have him := congrArg Complex.im h0
          have hre := congrArg Complex.re h0
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            zero_mul, one_mul, zero_add, Complex.ofReal_re, Complex.zero_im,
            Complex.add_re, Complex.mul_re, Complex.zero_re] at him hre
          rw [him, mul_zero] at hre
          have hsδ : s * δ = 0 := by linarith
          exact mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hδ_pos.ne' hsδ
        exact hc2.intervalIntegrable_of_Icc hcd
      have hsum1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hsum2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
      have hsub := intervalIntegral.integral_add (h2.sub hT_ii) hT_ii
      simp only [sub_add_cancel] at hsub
      rw [← hsum1] at hsum2
      rw [← hsum2, hsub]
    · dsimp only [L_L, L_M, L_R]
      congr 1
      ring

end Papers.arxiv_0807_1697

end
