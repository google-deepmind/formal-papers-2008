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
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_0807_1697.CauchyInteriorFormula
import Papers.arxiv_0807_1697.GraphKernelBounds
import Papers.arxiv_0807_1697.GreenSlab
import Papers.arxiv_0807_1697.TangentialK2PV

/-!
# Boundary Normal Jump and Cauchy Principal Value for `K₂` on Lyapunov Graphs

Establishes the boundary Sokhotski--Plemelj identity `boundary_K2_PV_and_eq` for `∂_{x₂} u` on a
Lyapunov vertical domain `D`, passing the interior representation formula
`cauchy_formula_interior_derivX2` to the lower (`s = 1`) and upper (`s = -1`) boundary graphs:

* `tendsto_K2_graph_diff_zero`: shows `(∫ (g * K₂(· - ξ_δ))) - cauchyPVTrunc (g * K₂(· - ξ₀)) → 0`
  when `g` is continuous and `g ξ₁ = 0`.
* `tendsto_other_K2_graph`: dominated-convergence limit along the opposite boundary graph `γ_other`,
  using the uniform 2D Euclidean distance gap on the compact interval `[D.a₁, D.b₁]`.
* `boundary_K2_PV_and_eq`: proves `HasCauchyPV` along the singular graph `γ_sing` with value
  `I_other - (1 / 2 : ℂ) * s * derivX2 u ξ₀` (`s ∈ {1, -1}`).

## Main declarations

* `Papers.«arxiv-0807.1697».boundary_K2_PV_and_eq`

## Source correspondence

* `arXiv:0807.1697v1`, Necessary conditions (equations `(10)`, `(12)`, Theorem 2).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

private lemma cauchyPVTrunc_Icc_split (f : ℝ → ℂ) {a₁ b₁ ξ₁ δ : ℝ}
    (hδ : 0 < δ) (ha : a₁ ≤ ξ₁ - δ) (hb : ξ₁ + δ ≤ b₁)
    (hL : IntervalIntegrable f volume a₁ (ξ₁ - δ))
    (hR : IntervalIntegrable f volume (ξ₁ + δ) b₁) :
    cauchyPVTrunc ((Set.Icc a₁ b₁).indicator f) ξ₁ δ =
      (∫ x₁ in a₁..(ξ₁ - δ), f x₁) + ∫ x₁ in (ξ₁ + δ)..b₁, f x₁ := by
  rw [cauchyPVTrunc_def, setIntegral_indicator measurableSet_Icc]
  have hset : {x₁ : ℝ | δ < |ξ₁ - x₁|} ∩ Set.Icc a₁ b₁ =
      Set.Ico a₁ (ξ₁ - δ) ∪ Set.Ioc (ξ₁ + δ) b₁ := by
    ext x₁
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union,
      Set.mem_Ico, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_abs.mp h1 with hlt | hgt
      · left; exact ⟨h2.1, by linarith⟩
      · right; exact ⟨by linarith, h2.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hlt : δ < ξ₁ - x₁ := by linarith
        exact ⟨hlt.trans_le (le_abs_self _), ⟨h1, by linarith⟩⟩
      · have hlt : δ < -(ξ₁ - x₁) := by linarith
        exact ⟨hlt.trans_le (neg_le_abs _), ⟨by linarith, h2⟩⟩
  rw [hset]
  have hdisj : Disjoint (Set.Ico a₁ (ξ₁ - δ)) (Set.Ioc (ξ₁ + δ) b₁) :=
    Set.disjoint_left.mpr fun x₁ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  rw [setIntegral_union hdisj measurableSet_Ioc
    ((intervalIntegrable_iff_integrableOn_Ico_of_le ha).1 hL)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 hR),
    integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_of_le hb]

private lemma integral_sub_pv_split5 {f₁ f₀ : ℝ → ℂ} {a₁ b₁ ξ₁ r δ : ℝ}
    (hδ : 0 < δ) (hr : δ < r) (ha : a₁ ≤ ξ₁ - r) (hb : ξ₁ + r ≤ b₁)
    (h1 : IntervalIntegrable f₁ volume a₁ b₁)
    (h0L : IntervalIntegrable f₀ volume a₁ (ξ₁ - δ))
    (h0R : IntervalIntegrable f₀ volume (ξ₁ + δ) b₁) :
    (∫ x₁ in a₁..b₁, f₁ x₁) - cauchyPVTrunc ((Set.Icc a₁ b₁).indicator f₀) ξ₁ δ =
      ((∫ x₁ in (ξ₁ - δ)..(ξ₁ + δ), f₁ x₁) +
        ((∫ x₁ in (ξ₁ - r)..(ξ₁ - δ), (f₁ x₁ - f₀ x₁)) +
          ∫ x₁ in (ξ₁ + δ)..(ξ₁ + r), (f₁ x₁ - f₀ x₁))) +
        ((∫ x₁ in a₁..(ξ₁ - r), (f₁ x₁ - f₀ x₁)) +
          ∫ x₁ in (ξ₁ + r)..b₁, (f₁ x₁ - f₀ x₁)) := by
  have hab : a₁ ≤ b₁ := by linarith
  have ha_d : a₁ ≤ ξ₁ - δ := by linarith
  have hb_d : ξ₁ + δ ≤ b₁ := by linarith
  have hsp1 : ∫ x₁ in a₁..b₁, f₁ x₁ =
      ((∫ x₁ in a₁..(ξ₁ - r), f₁ x₁) + ∫ x₁ in (ξ₁ - r)..(ξ₁ - δ), f₁ x₁) +
        (∫ x₁ in (ξ₁ - δ)..(ξ₁ + δ), f₁ x₁) +
        ((∫ x₁ in (ξ₁ + δ)..(ξ₁ + r), f₁ x₁) + ∫ x₁ in (ξ₁ + r)..b₁, f₁ x₁) := by
    have ha2 : ξ₁ - r ∈ Set.uIcc a₁ b₁ := by rw [Set.uIcc_of_le hab]; exact ⟨ha, by linarith⟩
    have ha3 : ξ₁ - δ ∈ Set.uIcc a₁ b₁ := by rw [Set.uIcc_of_le hab]; exact ⟨ha_d, by linarith⟩
    have ha4 : ξ₁ + δ ∈ Set.uIcc a₁ b₁ := by rw [Set.uIcc_of_le hab]; exact ⟨by linarith, hb_d⟩
    have ha5 : ξ₁ + r ∈ Set.uIcc a₁ b₁ := by rw [Set.uIcc_of_le hab]; exact ⟨by linarith, hb⟩
    have i1 := h1.mono_set (Set.uIcc_subset_uIcc_left ha2)
    have i2 := h1.mono_set (Set.uIcc_subset_uIcc ha2 ha3)
    have i3 := h1.mono_set (Set.uIcc_subset_uIcc ha3 ha4)
    have i4 := h1.mono_set (Set.uIcc_subset_uIcc ha4 ha5)
    have i5 := h1.mono_set (Set.uIcc_subset_uIcc_right ha5)
    have s1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have s2 := intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3
    have s3 := intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4
    have s4 := intervalIntegral.integral_add_adjacent_intervals
      (((i1.trans i2).trans i3).trans i4) i5
    rw [← s1] at s2; rw [← s2] at s3; rw [← s3] at s4; linear_combination -s4
  have hmL : ξ₁ - r ∈ Set.uIcc a₁ (ξ₁ - δ) := by
    rw [Set.uIcc_of_le ha_d]; exact ⟨ha, by linarith⟩
  have hmR : ξ₁ + r ∈ Set.uIcc (ξ₁ + δ) b₁ := by
    rw [Set.uIcc_of_le hb_d]; exact ⟨by linarith, hb⟩
  have h0_1 := h0L.mono_set (Set.uIcc_subset_uIcc_left hmL)
  have h0_2 := h0L.mono_set (Set.uIcc_subset_uIcc_right hmL)
  have h0_4 := h0R.mono_set (Set.uIcc_subset_uIcc_left hmR)
  have h0_5 := h0R.mono_set (Set.uIcc_subset_uIcc_right hmR)
  have hsp0L := (intervalIntegral.integral_add_adjacent_intervals h0_1 h0_2).symm
  have hsp0R := (intervalIntegral.integral_add_adjacent_intervals h0_4 h0_5).symm
  have hpv := cauchyPVTrunc_Icc_split f₀ hδ ha_d hb_d h0L h0R
  have h1_1 := h1.mono_set (by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl (by linarith))
  have h1_2 := h1.mono_set (by
    rw [Set.uIcc_of_le (by linarith : ξ₁ - r ≤ ξ₁ - δ), Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc ha (by linarith))
  have h1_4 := h1.mono_set (by
    rw [Set.uIcc_of_le (by linarith : ξ₁ + δ ≤ ξ₁ + r), Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc (by linarith) hb)
  have h1_5 := h1.mono_set (by
    rw [Set.uIcc_of_le hb, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc (by linarith) le_rfl)
  have hdiff : ((∫ x₁ in a₁..(ξ₁ - r), f₁ x₁) - ∫ x₁ in a₁..(ξ₁ - r), f₀ x₁) +
      ((∫ x₁ in (ξ₁ - r)..(ξ₁ - δ), f₁ x₁) - ∫ x₁ in (ξ₁ - r)..(ξ₁ - δ), f₀ x₁) +
      ((∫ x₁ in (ξ₁ + δ)..(ξ₁ + r), f₁ x₁) - ∫ x₁ in (ξ₁ + δ)..(ξ₁ + r), f₀ x₁) +
      ((∫ x₁ in (ξ₁ + r)..b₁, f₁ x₁) - ∫ x₁ in (ξ₁ + r)..b₁, f₀ x₁) =
      ((∫ x₁ in (ξ₁ - r)..(ξ₁ - δ), (f₁ x₁ - f₀ x₁)) +
        ∫ x₁ in (ξ₁ + δ)..(ξ₁ + r), (f₁ x₁ - f₀ x₁)) +
      ((∫ x₁ in a₁..(ξ₁ - r), (f₁ x₁ - f₀ x₁)) +
        ∫ x₁ in (ξ₁ + r)..b₁, (f₁ x₁ - f₀ x₁)) := by
    rw [← intervalIntegral.integral_sub h1_1 h0_1,
      ← intervalIntegral.integral_sub h1_2 h0_2,
      ← intervalIntegral.integral_sub h1_4 h0_4,
      ← intervalIntegral.integral_sub h1_5 h0_5]
    ring
  rw [hpv, hsp1, hsp0L, hsp0R]
  linear_combination hdiff

private lemma tendsto_K2_graph_diff_zero {γ : ℝ → ℝ} {a₁ b₁ ξ₁ α s : ℝ} {g : ℝ → ℂ}
    (hab : a₁ < b₁) (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁) (hα : 0 < α) (hs : s = 1 ∨ s = -1)
    (hγ_cont : ContinuousOn γ (Set.Icc a₁ b₁))
    (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_d_int : IntegrableOn (deriv γ) (Set.Icc a₁ b₁))
    (hγ_h : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α)
    (hg_cont : ContinuousOn g (Set.Icc a₁ b₁)) (hg_zero : g ξ₁ = 0) :
    Tendsto (fun δ : ℝ ↦
        (∫ x₁ in a₁..b₁, g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁) -
          cauchyPVTrunc
            ((Set.Icc a₁ b₁).indicator (fun x₁ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁))
            ξ₁ δ)
      (𝓝[>] 0) (𝓝 0) := by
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
  have hsub_cd : Set.Icc c d ⊆ Set.Icc a₁ b₁ := Set.Icc_subset_Icc hac.le hdb.le
  have hsub_Ioo : Set.Icc c d ⊆ Set.Ioo a₁ b₁ := fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  have hγ_d_cont : ContinuousOn (deriv γ) (Set.Ioo a₁ b₁) := continuousOn_deriv_of_holder hα hγ_h
  obtain ⟨zM, _, hzM⟩ := isCompact_Icc.exists_isMaxOn ⟨ξ₁, ⟨by dsimp [c]; linarith,
    by dsimp [d]; linarith⟩⟩ (hγ_d_cont.mono hsub_Ioo).norm
  set M := max |deriv γ zM| 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hγ_bd : ∀ t ∈ Set.Icc c d, |deriv γ t| ≤ M := fun t ht ↦
    (isMaxOn_iff.mp hzM t ht).trans (le_max_left _ _)
  have hγ_lip : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |γ x - γ y| ≤ M * |x - y| :=
    mvt_lip_bound hac hdb hγ_diff hγ_bd
  obtain ⟨zg, _, hzg⟩ := isCompact_Icc.exists_isMaxOn
    ⟨ξ₁, Set.Ioo_subset_Icc_self hξ₁⟩ hg_cont.norm
  set Mg := max ‖g zg‖ 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hg_bd : ∀ x ∈ Set.Icc a₁ b₁, ‖g x‖ ≤ Mg :=
    fun x hx ↦ (isMaxOn_iff.mp hzg x hx).trans (le_max_left _ _)
  have hd_int : IntegrableOn (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))
      (Set.Icc a₁ b₁) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((Complex.ofRealCLM.integrable_comp hγ_d_int).const_mul Complex.I)
  set I_d : ℝ := ∫ x₁ in Set.Icc a₁ b₁, ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖
  have hI_d_nn : 0 ≤ I_d := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C_near := 2 * (M + 1) ^ 2 / Real.pi + (1 + M) / Real.pi + 1
  have hC_near_pos : 0 < C_near := by positivity
  have hcont_at : ContinuousWithinAt g (Set.Icc a₁ b₁) ξ₁ :=
    hg_cont ξ₁ (Set.Ioo_subset_Icc_self hξ₁)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousWithinAt_iff.mp hcont_at (ε / (3 * C_near))
    (by positivity)
  set r := min (ρ / 2) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hρ_pos) (half_pos hr₀_pos)
  have hr_lt_ρ : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ_pos)
  have hr_lt_r₀ : r < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀_pos)
  have hg_small : ∀ x₁ ∈ Set.Icc a₁ b₁, |x₁ - ξ₁| ≤ r → ‖g x₁‖ ≤ ε / (3 * C_near) := by
    intro x₁ hx₁ hx_le
    have hdist : dist x₁ ξ₁ < r₀ := by rw [Real.dist_eq]; exact hx_le.trans_lt hr_lt_r₀
    have h1 := hr₀ hx₁ hdist
    rw [hg_zero, dist_zero_right] at h1
    exact h1.le
  set δ_cap := min r (ε * r ^ 2 * Real.pi / (3 * (Mg * I_d + 1)))
  have hδ_cap : 0 < δ_cap := lt_min hr_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ_cap] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt_r : δ < r := hδ.2.trans_le (min_le_left _ _)
  have hδ_lt_ρ : δ < ρ := hδ_lt_r.trans hr_lt_ρ
  have hδ_bd : δ < ε * r ^ 2 * Real.pi / (3 * (Mg * I_d + 1)) :=
    hδ.2.trans_le (min_le_right _ _)
  have h_ii_gδ : IntervalIntegrable (fun x₁ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁)
      volume a₁ b₁ := by
    have hne : ∀ x₁ ∈ Set.Icc a₁ b₁, (⟨x₁, γ x₁⟩ : ℂ) ≠ ⟨ξ₁, γ ξ₁ + s * δ⟩ := by
      intro x₁ _ heq
      have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
      simp only at hre him; rw [hre] at him
      have hsδ : s * δ = 0 := by linarith
      exact mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hδ_pos.ne' hsδ
    have hmap : ContinuousOn (fun x₁ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ)) (Set.Icc a₁ b₁) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (continuousOn_id.prodMk hγ_cont)
    have hc : ContinuousOn (fun x₁ : ℝ ↦
        g x₁ * fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁ + s * δ⟩)) (Set.Icc a₁ b₁) :=
      hg_cont.mul ((continuousOn_fundamentalKernelDeriv2C_sub ⟨ξ₁, γ ξ₁ + s * δ⟩).comp hmap hne)
    have hd_ii : IntervalIntegrable (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))
        volume a₁ b₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hd_int
    exact (hd_ii.continuousOn_mul (by rwa [Set.uIcc_of_le hab.le])).congr
      fun x₁ _ ↦ by simp only [graphK2Ker_apply]; ring
  have h_int_gδ : IntegrableOn (fun x₁ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁)
      (Set.Icc a₁ b₁) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 h_ii_gδ
  have h_ii_g0_L : IntervalIntegrable (fun x₁ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁)
      volume a₁ (ξ₁ - δ) := by
    have hL := graphK2Ker_integrableOn_far (ξ := ⟨ξ₁, γ ξ₁⟩) hγ_cont hγ_d_int
      (by linarith [hac, hδ_lt_ρ] : a₁ ≤ ξ₁ - δ) le_rfl (by linarith [hdb, hδ_lt_ρ])
      fun x₁ hx₁ h0 ↦ by
        have hre := congrArg Complex.re h0; simp only at hre; linarith [hx₁.2, hδ_pos]
    have hL_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by linarith [hac, hδ_lt_ρ] : a₁ ≤ ξ₁ - δ)).2 hL
    have hsub : Set.uIcc a₁ (ξ₁ - δ) ⊆ Set.Icc a₁ b₁ := by
      rw [Set.uIcc_of_le (by linarith [hac, hδ_lt_ρ])]
      exact Set.Icc_subset_Icc le_rfl (by linarith [hdb, hδ_lt_ρ])
    exact hL_ii.continuousOn_mul (hg_cont.mono hsub)
  have h_ii_g0_R : IntervalIntegrable (fun x₁ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁)
      volume (ξ₁ + δ) b₁ := by
    have hR := graphK2Ker_integrableOn_far (ξ := ⟨ξ₁, γ ξ₁⟩) hγ_cont hγ_d_int
      (by linarith [hdb, hδ_lt_ρ] : ξ₁ + δ ≤ b₁) (by linarith [hac, hδ_lt_ρ]) le_rfl
      fun x₁ hx₁ h0 ↦ by
        have hre := congrArg Complex.re h0; simp only at hre; linarith [hx₁.1, hδ_pos]
    have hR_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by linarith [hdb, hδ_lt_ρ] : ξ₁ + δ ≤ b₁)).2 hR
    have hsub : Set.uIcc (ξ₁ + δ) b₁ ⊆ Set.Icc a₁ b₁ := by
      rw [Set.uIcc_of_le (by linarith [hdb, hδ_lt_ρ])]
      exact Set.Icc_subset_Icc (by linarith [hac, hδ_lt_ρ]) le_rfl
    exact hR_ii.continuousOn_mul (hg_cont.mono hsub)
  have h_pv_eq : cauchyPVTrunc ((Set.Icc a₁ b₁).indicator
      (fun x₁ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁)) ξ₁ δ =
      ∫ x₁ in Set.Icc a₁ b₁,
        (if δ < |x₁ - ξ₁| then g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ else 0) := by
    rw [cauchyPVTrunc_def, setIntegral_indicator measurableSet_Icc]
    have heq_s : {x₁ : ℝ | δ < |ξ₁ - x₁|} ∩ Set.Icc a₁ b₁ =
        Set.Icc a₁ b₁ ∩ {x₁ : ℝ | δ < |x₁ - ξ₁|} := by
      ext x₁; simp [abs_sub_comm, and_comm]
    rw [heq_s]
    have hmeas : MeasurableSet {x₁ : ℝ | δ < |x₁ - ξ₁|} :=
      (isOpen_lt continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
    rw [← setIntegral_indicator hmeas]
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [dist_zero_right, intervalIntegral.integral_of_le hab.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have h_diff_eq : (∫ x₁ in Set.Icc a₁ b₁, g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁) -
      cauchyPVTrunc ((Set.Icc a₁ b₁).indicator (fun x₁ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁))
        ξ₁ δ =
      ∫ x₁ in Set.Icc a₁ b₁,
        (g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ -
          if δ < |x₁ - ξ₁| then g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ else 0) := by
    rw [h_pv_eq]
    have hint_if : IntegrableOn
        (fun x₁ ↦ if δ < |x₁ - ξ₁| then g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ else 0)
        (Set.Icc a₁ b₁) := by
      have heq_on : Set.Icc a₁ b₁ = Set.Icc a₁ (ξ₁ - δ) ∪ (Set.Ioo (ξ₁ - δ) (ξ₁ + δ) ∪
          Set.Icc (ξ₁ + δ) b₁) := by
        ext x₁; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo]
        constructor
        · intro hx
          rcases le_or_gt x₁ (ξ₁ - δ) with h1 | h1
          · left; exact ⟨hx.1, h1⟩
          · rcases lt_or_ge x₁ (ξ₁ + δ) with h2 | h2
            · right; left; exact ⟨h1, h2⟩
            · right; right; exact ⟨h2, hx.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            exact ⟨by linarith [hac, hδ_lt_ρ], by linarith [hdb, hδ_lt_ρ]⟩
      rw [heq_on]
      have h2 : IntegrableOn
          (fun x₁ ↦ if δ < |x₁ - ξ₁| then g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ else 0)
          (Set.Icc a₁ (ξ₁ - δ)) := by
        have h_ae : Set.Ico a₁ (ξ₁ - δ) =ᵐ[volume] Set.Icc a₁ (ξ₁ - δ) := Ico_ae_eq_Icc
        rw [IntegrableOn, Measure.restrict_congr_set h_ae.symm]
        exact (((intervalIntegrable_iff_integrableOn_Icc_of_le
          (by linarith [hac, hδ_lt_ρ] : a₁ ≤ ξ₁ - δ)).1 h_ii_g0_L).mono_set
          Set.Ico_subset_Icc_self).congr_fun (fun x₁ hx₁ ↦ by
            have : δ < |x₁ - ξ₁| := by
              rw [abs_of_neg (by linarith [hx₁.2, hδ_pos])]; linarith [hx₁.2]
            simp [this]) measurableSet_Ico
      have h3 : IntegrableOn
          (fun x₁ ↦ if δ < |x₁ - ξ₁| then g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ else 0)
          (Set.Ioo (ξ₁ - δ) (ξ₁ + δ)) := by
        refine (integrableOn_zero).congr_fun (fun x₁ hx₁ ↦ ?_) measurableSet_Ioo
        have : ¬ (δ < |x₁ - ξ₁|) :=
          not_lt.mpr (abs_le.mpr ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩)
        simp [this]
      have h4 : IntegrableOn
          (fun x₁ ↦ if δ < |x₁ - ξ₁| then g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ else 0)
          (Set.Icc (ξ₁ + δ) b₁) := by
        have h_ae : Set.Ioc (ξ₁ + δ) b₁ =ᵐ[volume] Set.Icc (ξ₁ + δ) b₁ := Ioc_ae_eq_Icc
        rw [IntegrableOn, Measure.restrict_congr_set h_ae.symm]
        exact (((intervalIntegrable_iff_integrableOn_Icc_of_le
          (by linarith [hdb, hδ_lt_ρ] : ξ₁ + δ ≤ b₁)).1 h_ii_g0_R).mono_set
          Set.Ioc_subset_Icc_self).congr_fun (fun x₁ hx₁ ↦ by
            have : δ < |x₁ - ξ₁| := by
              rw [abs_of_pos (by linarith [hx₁.1, hδ_pos])]; linarith [hx₁.1]
            simp [this]) measurableSet_Ioc
      exact h2.union (h3.union h4)
    exact (integral_sub h_int_gδ hint_if).symm
  rw [h_diff_eq]
  have h1_bound : ∀ x₁ ∈ Set.Icc (ξ₁ - δ) (ξ₁ + δ),
      ‖g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁‖ ≤
        (ε / (3 * C_near)) * ((M + 1) ^ 2 / (Real.pi * δ)) := fun x₁ hx₁ ↦ by
    have hx_ab : x₁ ∈ Set.Icc a₁ b₁ :=
      hsub_cd ⟨by dsimp [c]; linarith [hx₁.1, hδ_lt_ρ], by dsimp [d]; linarith [hx₁.2, hδ_lt_ρ]⟩
    have hx_cd : x₁ ∈ Set.Icc c d :=
      ⟨by dsimp [c]; linarith [hx₁.1, hδ_lt_ρ], by dsimp [d]; linarith [hx₁.2, hδ_lt_ρ]⟩
    have hx_r : |x₁ - ξ₁| ≤ r :=
      abs_le.mpr ⟨by linarith [hx₁.1, hδ_lt_r], by linarith [hx₁.2, hδ_lt_r]⟩
    have hK_bd : ‖fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁ + s * δ⟩)‖ ≤
        (M + 1) / (Real.pi * δ) := by
      rw [fundamentalKernelDeriv2C_apply, norm_mul, norm_inv, norm_inv,
        show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      have hden_ge : δ / (2 * (M + 1)) ≤
          ‖((γ x₁ - (γ ξ₁ + s * δ) : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)‖ := by
        rcases le_or_gt |x₁ - ξ₁| (δ / (2 * (M + 1))) with hle | hgt
        · have hγ_diff_le : |γ x₁ - γ ξ₁| ≤ δ / 2 := by
            have hL := hγ_lip x₁ hx_cd ξ₁ ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
            calc |γ x₁ - γ ξ₁| ≤ M * |x₁ - ξ₁| := hL
              _ ≤ M * (δ / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hle hM_nn
              _ ≤ (M + 1) * (δ / (2 * (M + 1))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = δ / 2 := by field_simp [(by positivity : M + 1 ≠ 0)]
          have hs_abs : |s * δ| = δ := by
            rw [abs_mul, abs_of_pos hδ_pos]
            rcases hs with rfl | rfl <;> simp
          have hre_ge : δ / 2 ≤ |γ x₁ - (γ ξ₁ + s * δ)| := by
            have htri := abs_sub_abs_le_abs_sub (s * δ) (γ x₁ - γ ξ₁)
            rw [hs_abs, show s * δ - (γ x₁ - γ ξ₁) = -(γ x₁ - (γ ξ₁ + s * δ)) by ring,
              abs_neg] at htri
            linarith
          have hre_le := Complex.abs_re_le_norm
            (((γ x₁ - (γ ξ₁ + s * δ) : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ))
          have hre_eq : (((γ x₁ - (γ ξ₁ + s * δ) : ℝ) : ℂ) +
              Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)).re = γ x₁ - (γ ξ₁ + s * δ) := by simp
          rw [hre_eq] at hre_le
          have hdiv : δ / (2 * (M + 1)) ≤ δ / 2 :=
            div_le_div_of_nonneg_left hδ_pos.le zero_lt_two (by linarith [hM_nn])
          exact (hdiv.trans hre_ge).trans hre_le
        · have him_le := Complex.abs_im_le_norm
            (((γ x₁ - (γ ξ₁ + s * δ) : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ))
          have him_eq : (((γ x₁ - (γ ξ₁ + s * δ) : ℝ) : ℂ) +
              Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)).im = x₁ - ξ₁ := by simp
          rw [him_eq] at him_le
          exact hgt.le.trans him_le
      have h1 : (2 * Real.pi)⁻¹ *
          ‖(((⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁ + s * δ⟩ : ℂ).im : ℂ) +
            Complex.I * ((⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁ + s * δ⟩ : ℂ).re : ℂ))‖⁻¹ ≤
          (2 * Real.pi)⁻¹ * (δ / (2 * (M + 1)))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by simpa using hden_ge))
          (by positivity)
      exact h1.trans_eq (by field_simp [Real.pi_ne_zero, hδ_pos.ne'])
    have hd_bd : ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ ≤ M + 1 :=
      (norm_sub_le _ _).trans (by
        rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        linarith [hγ_bd x₁ hx_cd])
    calc ‖g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁‖
        = ‖g x₁‖ * (‖fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁ + s * δ⟩)‖ *
            ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖) := by
          rw [graphK2Ker_apply, norm_mul, norm_mul]
      _ ≤ (ε / (3 * C_near)) * (((M + 1) / (Real.pi * δ)) * (M + 1)) :=
          mul_le_mul (hg_small x₁ hx_ab hx_r)
            (mul_le_mul hK_bd hd_bd (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = (ε / (3 * C_near)) * ((M + 1) ^ 2 / (Real.pi * δ)) := by ring
  have h_mid_int : ‖∫ x₁ in (ξ₁ - δ)..(ξ₁ + δ), g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁‖ <
      ε / 3 := by
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := ξ₁ - δ) (b := ξ₁ + δ)
      (C := (ε / (3 * C_near)) * ((M + 1) ^ 2 / (Real.pi * δ)))
      fun x₁ hx₁ ↦ by
        rw [Set.uIoc_of_le (by linarith [hδ_pos])] at hx₁
        exact h1_bound x₁ (Set.Ioc_subset_Icc_self hx₁)
    rw [show |ξ₁ + δ - (ξ₁ - δ)| = 2 * δ by rw [abs_of_pos (by linarith)]; ring] at hnorm_le
    have hval : (ε / (3 * C_near)) * ((M + 1) ^ 2 / (Real.pi * δ)) * (2 * δ) =
        (ε / 3) * ((2 * (M + 1) ^ 2 / Real.pi) / C_near) := by
      field_simp [hδ_pos.ne', hC_near_pos.ne', Real.pi_ne_zero]
    rw [hval] at hnorm_le
    have hfrac : (2 * (M + 1) ^ 2 / Real.pi) / C_near < 1 := by
      rw [div_lt_one hC_near_pos]
      dsimp [C_near]
      linarith [show (0 : ℝ) ≤ (1 + M) / Real.pi by positivity]
    exact hnorm_le.trans_lt (mul_lt_of_lt_one_right (by positivity) hfrac)
  let Φ : ℝ → ℂ := fun x₁ ↦
    g x₁ * (graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ - graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁)
  have hΦ_bd : ∀ x₁ ∈ Set.Icc a₁ b₁, x₁ ≠ ξ₁ →
      ‖graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ - graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁‖ ≤
        (2 * Real.pi)⁻¹ * (δ / |x₁ - ξ₁| ^ 2) * ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ := by
    intro x₁ _ hx_ne
    have hK_diff :
        fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁ + s * δ⟩) -
          fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁⟩) =
        (2 * Real.pi : ℂ)⁻¹ *
          ((s * δ : ℂ) /
            ((((γ x₁ - (γ ξ₁ + s * δ) : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)) *
              (((γ x₁ - γ ξ₁ : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)))) := by
      have hne1 : ((γ x₁ - (γ ξ₁ + s * δ) : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, zero_add, Complex.ofReal_re, Complex.zero_im] at him
        exact hx_ne (sub_eq_zero.mp him)
      have hne2 : ((γ x₁ - γ ξ₁ : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, zero_add, Complex.ofReal_re, Complex.zero_im] at him
        exact hx_ne (sub_eq_zero.mp him)
      rw [fundamentalKernelDeriv2C_apply, fundamentalKernelDeriv2C_apply]
      simp only [Complex.sub_im, Complex.sub_re]
      push_cast at hne1 hne2 ⊢
      field_simp [hne1, hne2]
      ring
    have heq_f : graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ - graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ =
        (fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁ + s * δ⟩) -
          fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁⟩)) *
          (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)) := by
      rw [graphK2Ker_apply, graphK2Ker_apply]; ring
    rw [heq_f, norm_mul, hK_diff, norm_mul, norm_inv,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)],
      norm_div]
    have hs_abs : ‖((s : ℂ) * (δ : ℂ))‖ = δ := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hδ_pos.le]
      rcases hs with rfl | rfl <;> simp
    have hA1 : |x₁ - ξ₁| ≤
        ‖((γ x₁ - (γ ξ₁ + s * δ) : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)‖ := by
      have := Complex.abs_im_le_norm
        (((γ x₁ - (γ ξ₁ + s * δ) : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ))
      simpa using this
    have hA2 : |x₁ - ξ₁| ≤
        ‖((γ x₁ - γ ξ₁ : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)‖ := by
      have := Complex.abs_im_le_norm
        (((γ x₁ - γ ξ₁ : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ))
      simpa using this
    have hx_pos : 0 < |x₁ - ξ₁| := abs_pos.mpr (sub_ne_zero.mpr hx_ne)
    rw [hs_abs, norm_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (norm_nonneg _)
    refine div_le_div_of_nonneg_left hδ_pos.le (sq_pos_of_pos hx_pos) ?_
    rw [sq]
    exact mul_le_mul hA1 hA2 hx_pos.le (norm_nonneg _)
  have h_near_ring : ∀ p q : ℝ, ξ₁ - r ≤ p → q ≤ ξ₁ + r → p ≤ q →
      (∀ x₁ ∈ Set.Icc p q, δ ≤ |x₁ - ξ₁|) →
      IntervalIntegrable Φ volume p q →
      ‖∫ x₁ in p..q, Φ x₁‖ ≤
        (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * δ) *
          (∫ x₁ in p..q, |x₁ - ξ₁| ^ (-2 : ℝ)) := by
    intro p q hp hq hpq hgap hii
    have hsub_ab : Set.Icc p q ⊆ Set.Icc a₁ b₁ := Set.Icc_subset_Icc
      (by linarith [hac, hr_lt_ρ, hρ_pos]) (by linarith [hdb, hr_lt_ρ, hρ_pos])
    have hsub_cd' : Set.Icc p q ⊆ Set.Icc c d := Set.Icc_subset_Icc
      (by dsimp [c]; linarith [hr_lt_ρ]) (by dsimp [d]; linarith [hr_lt_ρ])
    have hii_rpow : IntervalIntegrable (fun x₁ : ℝ ↦ |x₁ - ξ₁| ^ (-2 : ℝ)) volume p q := by
      have hc : ContinuousOn (fun x₁ : ℝ ↦ |x₁ - ξ₁| ^ (-2 : ℝ)) (Set.Icc p q) := by
        refine (ContinuousOn.rpow_const (continuous_abs.comp
          (continuous_id.sub continuous_const)).continuousOn fun x₁ hx₁ ↦ Or.inl ?_)
        exact (hδ_pos.trans_le (hgap x₁ hx₁)).ne'
      exact hc.intervalIntegrable_of_Icc hpq
    calc ‖∫ x₁ in p..q, Φ x₁‖
        ≤ ∫ x₁ in p..q, ‖Φ x₁‖ := intervalIntegral.norm_integral_le_integral_norm hpq
      _ ≤ ∫ x₁ in p..q, (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * δ) *
            |x₁ - ξ₁| ^ (-2 : ℝ) := by
          refine intervalIntegral.integral_mono_on hpq hii.norm
            (hii_rpow.const_mul _) fun x₁ hx₁ ↦ ?_
          have hx_ne : x₁ ≠ ξ₁ := fun h0 ↦ by
            have := hδ_pos.trans_le (hgap x₁ hx₁); rw [h0, sub_self, abs_zero] at this; linarith
          have hx_r : |x₁ - ξ₁| ≤ r := abs_le.mpr ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
          have hd_le : ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ ≤ 1 + M :=
            (norm_sub_le _ _).trans (by
              rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              linarith [hγ_bd x₁ (hsub_cd' hx₁)])
          have hker := hΦ_bd x₁ (hsub_ab hx₁) hx_ne
          have hpow : |x₁ - ξ₁| ^ (-2 : ℝ) = (|x₁ - ξ₁| ^ 2)⁻¹ := by
            rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two]
          calc ‖Φ x₁‖
              = ‖g x₁‖ *
                  ‖graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ - graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁‖ :=
                norm_mul _ _
            _ ≤ (ε / (3 * C_near)) * ((2 * Real.pi)⁻¹ * (δ / |x₁ - ξ₁| ^ 2) * (1 + M)) :=
                mul_le_mul (hg_small x₁ (hsub_ab hx₁) hx_r)
                  (hker.trans (mul_le_mul_of_nonneg_left hd_le (by positivity)))
                  (norm_nonneg _) (by positivity)
            _ = (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * δ) *
                  |x₁ - ξ₁| ^ (-2 : ℝ) := by
                rw [hpow, div_eq_mul_inv]; ring
      _ = (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * δ) *
            ∫ x₁ in p..q, |x₁ - ξ₁| ^ (-2 : ℝ) := intervalIntegral.integral_const_mul _ _
  have hΦ_ii : ∀ p q : ℝ, a₁ ≤ p → q ≤ b₁ → p ≤ q → (∀ x₁ ∈ Set.Icc p q, δ ≤ |x₁ - ξ₁|) →
      IntervalIntegrable Φ volume p q := fun p q ha hb hpq hgap ↦ by
    have hsub_Icc : Set.Icc p q ⊆ Set.Icc a₁ b₁ := Set.Icc_subset_Icc ha hb
    have hsub : Set.uIcc p q ⊆ Set.uIcc a₁ b₁ := by
      rw [Set.uIcc_of_le hpq, Set.uIcc_of_le hab.le]; exact hsub_Icc
    have h1 : IntervalIntegrable (fun x₁ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁)
        volume p q := h_ii_gδ.mono_set hsub
    have hg0 : IntervalIntegrable (fun x₁ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁) volume p q := by
      have hK := graphK2Ker_integrableOn_far (ξ := ⟨ξ₁, γ ξ₁⟩) hγ_cont hγ_d_int hpq ha hb
        fun x₁ hx₁ heq ↦ by
          have hre := congrArg Complex.re heq
          simp only at hre
          have := hδ_pos.trans_le (hgap x₁ hx₁)
          rw [hre, sub_self, abs_zero] at this
          linarith
      have hK_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).2 hK
      exact hK_ii.continuousOn_mul (by rw [Set.uIcc_of_le hpq]; exact hg_cont.mono hsub_Icc)
    exact (h1.sub hg0).congr fun x₁ _ ↦ by dsimp [Φ]; ring
  have h_ann_L : ‖∫ x₁ in (ξ₁ - r)..(ξ₁ - δ), Φ x₁‖ ≤
      (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * 1) := by
    have hii := hΦ_ii (ξ₁ - r) (ξ₁ - δ) (by linarith [hac, hr_lt_ρ]) (by linarith [hdb, hδ_lt_ρ])
      (by linarith) (fun x₁ hx₁ ↦ by
        rw [abs_of_neg (by linarith [hx₁.2, hδ_pos])]; linarith [hx₁.2])
    have hbd := h_near_ring (ξ₁ - r) (ξ₁ - δ) le_rfl (by linarith [hδ_lt_r]) (by linarith)
      (fun x₁ hx₁ ↦ by rw [abs_of_neg (by linarith [hx₁.2, hδ_pos])]; linarith [hx₁.2]) hii
    have hint_val : ∫ x₁ in (ξ₁ - r)..(ξ₁ - δ), |x₁ - ξ₁| ^ (-2 : ℝ) = 1 / δ - 1 / r := by
      have hsh : ∫ x₁ in (ξ₁ - r)..(ξ₁ - δ), |x₁ - ξ₁| ^ (-2 : ℝ) =
          ∫ t in δ..r, t ^ (-2 : ℝ) := by
        have h1 := intervalIntegral.integral_comp_sub_right
          (fun t : ℝ ↦ |t| ^ (-2 : ℝ)) ξ₁ (a := ξ₁ - r) (b := ξ₁ - δ)
        have h2 := intervalIntegral.integral_comp_neg (a := δ) (b := r)
          (fun t : ℝ ↦ |t| ^ (-2 : ℝ))
        simp only [sub_sub_cancel_left] at h1
        rw [h1, ← h2]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hδ_lt_r.le] at ht
        rw [abs_neg, abs_of_pos (hδ_pos.trans_le ht.1)]
      rw [hsh, integral_rpow
        (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hδ_pos (hδ_pos.trans hδ_lt_r)⟩)]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
      ring
    rw [hint_val] at hbd
    refine hbd.trans (by
      have hle1 : δ * (1 / δ - 1 / r) ≤ 1 := by
        have : δ * (1 / δ - 1 / r) = 1 - δ / r := by field_simp [hδ_pos.ne', hr_pos.ne']
        linarith [show 0 ≤ δ / r by positivity]
      have : (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * δ) * (1 / δ - 1 / r) =
          (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹) * (δ * (1 / δ - 1 / r)) := by ring
      rw [this, show (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * 1) =
          (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹) * 1 by ring]
      exact mul_le_mul_of_nonneg_left hle1 (by positivity))
  have h_ann_R : ‖∫ x₁ in (ξ₁ + δ)..(ξ₁ + r), Φ x₁‖ ≤
      (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * 1) := by
    have hii := hΦ_ii (ξ₁ + δ) (ξ₁ + r) (by linarith [hac, hδ_lt_ρ]) (by linarith [hdb, hr_lt_ρ])
      (by linarith) (fun x₁ hx₁ ↦ by
        rw [abs_of_pos (by linarith [hx₁.1, hδ_pos])]; linarith [hx₁.1])
    have hbd := h_near_ring (ξ₁ + δ) (ξ₁ + r) (by linarith) le_rfl (by linarith)
      (fun x₁ hx₁ ↦ by rw [abs_of_pos (by linarith [hx₁.1, hδ_pos])]; linarith [hx₁.1]) hii
    have hint_val : ∫ x₁ in (ξ₁ + δ)..(ξ₁ + r), |x₁ - ξ₁| ^ (-2 : ℝ) = 1 / δ - 1 / r := by
      have hsh := intervalIntegral.integral_comp_sub_right
        (fun t : ℝ ↦ |t| ^ (-2 : ℝ)) ξ₁ (a := ξ₁ + δ) (b := ξ₁ + r)
      simp only [add_sub_cancel_left] at hsh
      rw [hsh]
      have hcongr : ∫ t in δ..r, |t| ^ (-2 : ℝ) = ∫ t in δ..r, t ^ (-2 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hδ_lt_r.le] at ht
        rw [abs_of_pos (hδ_pos.trans_le ht.1)]
      rw [hcongr, integral_rpow
        (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hδ_pos (hδ_pos.trans hδ_lt_r)⟩)]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
      ring
    rw [hint_val] at hbd
    refine hbd.trans (by
      have hle1 : δ * (1 / δ - 1 / r) ≤ 1 := by
        have : δ * (1 / δ - 1 / r) = 1 - δ / r := by field_simp [hδ_pos.ne', hr_pos.ne']
        linarith [show 0 ≤ δ / r by positivity]
      have : (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * δ) * (1 / δ - 1 / r) =
          (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹) * (δ * (1 / δ - 1 / r)) := by ring
      rw [this, show (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * 1) =
          (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹) * 1 by ring]
      exact mul_le_mul_of_nonneg_left hle1 (by positivity))
  have h_ann_sum : ‖(∫ x₁ in (ξ₁ - r)..(ξ₁ - δ), Φ x₁) + ∫ x₁ in (ξ₁ + δ)..(ξ₁ + r), Φ x₁‖ <
      ε / 3 := by
    have h2 : (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * 1) +
        (ε / (3 * C_near)) * ((1 + M) * (2 * Real.pi)⁻¹ * 1) =
        (ε / 3) * (((1 + M) / Real.pi) / C_near) := by
      field_simp [Real.pi_ne_zero, hC_near_pos.ne']; ring
    have hfrac : ((1 + M) / Real.pi) / C_near < 1 := by
      rw [div_lt_one hC_near_pos]
      dsimp [C_near]
      linarith [show (0 : ℝ) ≤ 2 * (M + 1) ^ 2 / Real.pi by positivity]
    exact (norm_add_le _ _).trans_lt ((add_le_add h_ann_L h_ann_R).trans_lt
      (h2 ▸ mul_lt_of_lt_one_right (by positivity) hfrac))
  have h_far_ring : ∀ p q : ℝ, a₁ ≤ p → q ≤ b₁ → p ≤ q → (∀ x₁ ∈ Set.Icc p q, r ≤ |x₁ - ξ₁|) →
      ‖∫ x₁ in p..q, Φ x₁‖ ≤
        Mg * (2 * Real.pi)⁻¹ * (δ / r ^ 2) *
          ∫ x₁ in Set.Icc p q, ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ := by
    intro p q ha hb hpq hgap
    have hsub : Set.Icc p q ⊆ Set.Icc a₁ b₁ := Set.Icc_subset_Icc ha hb
    have hii := hΦ_ii p q ha hb hpq fun x₁ hx₁ ↦ hδ_lt_r.le.trans (hgap x₁ hx₁)
    have hdn_int : IntegrableOn (fun x₁ : ℝ ↦ ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖)
        (Set.Icc p q) := (hd_int.mono_set hsub).norm
    have hdn_ii : IntervalIntegrable (fun x₁ : ℝ ↦ ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖)
        volume p q := (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).2 hdn_int
    calc ‖∫ x₁ in p..q, Φ x₁‖
        ≤ ∫ x₁ in p..q, ‖Φ x₁‖ := intervalIntegral.norm_integral_le_integral_norm hpq
      _ ≤ ∫ x₁ in p..q, Mg * (2 * Real.pi)⁻¹ * (δ / r ^ 2) *
            ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ := by
          refine intervalIntegral.integral_mono_on hpq hii.norm (hdn_ii.const_mul _)
            fun x₁ hx₁ ↦ ?_
          have hx_ne : x₁ ≠ ξ₁ := fun h0 ↦ by
            have := hr_pos.trans_le (hgap x₁ hx₁); rw [h0, sub_self, abs_zero] at this; linarith
          have hker := hΦ_bd x₁ (hsub hx₁) hx_ne
          have hsq : r ^ 2 ≤ |x₁ - ξ₁| ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos hr_pos, abs_abs]; exact hgap x₁ hx₁)
          have hdiv : δ / |x₁ - ξ₁| ^ 2 ≤ δ / r ^ 2 :=
            div_le_div_of_nonneg_left hδ_pos.le (sq_pos_of_pos hr_pos) hsq
          calc ‖Φ x₁‖
              = ‖g x₁‖ *
                  ‖graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ - graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁‖ :=
                norm_mul _ _
            _ ≤ Mg * ((2 * Real.pi)⁻¹ * (δ / r ^ 2) *
                  ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖) :=
                mul_le_mul (hg_bd x₁ (hsub hx₁))
                  (hker.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hdiv (by positivity)) (norm_nonneg _)))
                  (norm_nonneg _) hMg_nn
            _ = Mg * (2 * Real.pi)⁻¹ * (δ / r ^ 2) *
                  ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ := by ring
      _ = Mg * (2 * Real.pi)⁻¹ * (δ / r ^ 2) *
            ∫ x₁ in Set.Icc p q, ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hpq,
            Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have h_far_L := h_far_ring a₁ (ξ₁ - r) le_rfl (by linarith [hdb, hr_lt_ρ])
    (by linarith [hac, hr_lt_ρ])
    fun x₁ hx₁ ↦ by rw [abs_of_neg (by linarith [hx₁.2, hr_pos])]; linarith [hx₁.2]
  have h_far_R := h_far_ring (ξ₁ + r) b₁ (by linarith [hac, hr_lt_ρ]) le_rfl
    (by linarith [hdb, hr_lt_ρ])
    fun x₁ hx₁ ↦ by rw [abs_of_pos (by linarith [hx₁.1, hr_pos])]; linarith [hx₁.1]
  have h_far_int_le :
      (∫ x₁ in Set.Icc a₁ (ξ₁ - r), ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖) +
        (∫ x₁ in Set.Icc (ξ₁ + r) b₁, ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖) ≤ I_d := by
    have hdisj : Disjoint (Set.Icc a₁ (ξ₁ - r)) (Set.Icc (ξ₁ + r) b₁) :=
      Set.disjoint_left.mpr fun x₁ hx1 hx2 ↦ by linarith [hx1.2, hx2.1, hr_pos]
    have hsubU : Set.Icc a₁ (ξ₁ - r) ∪ Set.Icc (ξ₁ + r) b₁ ⊆ Set.Icc a₁ b₁ :=
      Set.union_subset (Set.Icc_subset_Icc le_rfl (by linarith [hdb, hr_lt_ρ]))
        (Set.Icc_subset_Icc (by linarith [hac, hr_lt_ρ]) le_rfl)
    rw [← setIntegral_union hdisj measurableSet_Icc
      (IntegrableOn.mono_set hd_int.norm (Set.Icc_subset_Icc le_rfl (by linarith [hdb, hr_lt_ρ])))
      (IntegrableOn.mono_set hd_int.norm (Set.Icc_subset_Icc (by linarith [hac, hr_lt_ρ]) le_rfl))]
    exact setIntegral_mono_set hd_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hsubU.eventuallySubset
  have h_far_sum : ‖(∫ x₁ in a₁..(ξ₁ - r), Φ x₁) + ∫ x₁ in (ξ₁ + r)..b₁, Φ x₁‖ < ε / 3 := by
    have h_add := (norm_add_le _ _).trans (add_le_add h_far_L h_far_R)
    rw [← mul_add] at h_add
    have h_le : Mg * (2 * Real.pi)⁻¹ * (δ / r ^ 2) *
        ((∫ x₁ in Set.Icc a₁ (ξ₁ - r), ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖) +
          (∫ x₁ in Set.Icc (ξ₁ + r) b₁, ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖)) ≤
        Mg * (2 * Real.pi)⁻¹ * (δ / r ^ 2) * I_d :=
      mul_le_mul_of_nonneg_left h_far_int_le (by positivity)
    have hlt_eps : Mg * (2 * Real.pi)⁻¹ * (δ / r ^ 2) * I_d < ε / 3 := by
      have hmul := (lt_div_iff₀ (by positivity : 0 < 3 * (Mg * I_d + 1))).mp hδ_bd
      have hdiv : (Mg * I_d) / (Mg * I_d + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      calc Mg * (2 * Real.pi)⁻¹ * (δ / r ^ 2) * I_d
          = ((Mg * I_d) * (δ * 3)) / (2 * Real.pi * r ^ 2 * 3) := by
            field_simp [Real.pi_ne_zero, hr_pos.ne']
        _ ≤ (Mg * I_d) * (ε * r ^ 2 * Real.pi / (Mg * I_d + 1)) /
              (2 * Real.pi * r ^ 2 * 3) := by
            gcongr
            rw [le_div_iff₀ (by positivity)]
            linarith [hmul]
        _ = (ε / 6) * ((Mg * I_d) / (Mg * I_d + 1)) := by
            field_simp [Real.pi_ne_zero, hr_pos.ne', (by positivity : Mg * I_d + 1 ≠ 0)]; ring
        _ < (ε / 6) * 1 := mul_lt_mul_of_pos_left hdiv (by positivity)
        _ < ε / 3 := by linarith
    exact h_add.trans_lt (h_le.trans_lt hlt_eps)
  have hac' : a₁ < ξ₁ - ρ := hac
  have hdb' : ξ₁ + ρ < b₁ := hdb
  have hsplit_all := integral_sub_pv_split5 hδ_pos hδ_lt_r
    (by linarith only [hac', hr_lt_ρ]) (by linarith only [hdb', hr_lt_ρ])
    h_ii_gδ h_ii_g0_L h_ii_g0_R
  have h_eq_L : (∫ x₁ in a₁..b₁, g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁) -
      cauchyPVTrunc ((Set.Icc a₁ b₁).indicator (fun x₁ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁))
        ξ₁ δ =
      ∫ x₁ in Set.Icc a₁ b₁,
        (g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ -
          if δ < |x₁ - ξ₁| then g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ else 0) := by
    rw [intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact h_diff_eq
  have hcongr : ∀ p q : ℝ,
      (∫ x₁ in p..q, (g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ -
        g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁)) = ∫ x₁ in p..q, Φ x₁ := fun p q ↦
    intervalIntegral.integral_congr fun x₁ _ ↦ by dsimp [Φ]; ring
  rw [← h_eq_L, hsplit_all, hcongr (ξ₁ - r) (ξ₁ - δ), hcongr (ξ₁ + δ) (ξ₁ + r),
    hcongr a₁ (ξ₁ - r), hcongr (ξ₁ + r) b₁]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt
    (by linarith only [h_mid_int, h_ann_sum, h_far_sum])

private lemma norm_swap_complex (a b : ℝ) :
    ‖(b : ℂ) + Complex.I * (a : ℂ)‖ = ‖(⟨a, b⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  simp [add_comm]

private lemma tendsto_other_K2_graph {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {γ : ℝ → ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc D.a₁ D.b₁))
    (hγ_mem : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, (⟨x₁, γ x₁⟩ : ℂ) ∈ D.region)
    (hγ_d_int : IntegrableOn (deriv γ) (Set.Icc D.a₁ D.b₁))
    {ξ₁ y₀ s : ℝ}
    (hgap : ∃ ρ > 0, ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, ∀ δ ∈ Set.Ioo (0 : ℝ) ρ,
      ρ ≤ ‖(⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, y₀ + s * δ⟩‖ ∧ ρ ≤ ‖(⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, y₀⟩‖) :
    Tendsto (fun δ : ℝ ↦
        ∫ x₁ in D.a₁..D.b₁, derivX2 u ⟨x₁, γ x₁⟩ * graphK2Ker γ ⟨ξ₁, y₀ + s * δ⟩ x₁)
      (𝓝[>] 0) (𝓝 (∫ x₁ in D.a₁..D.b₁, derivX2 u ⟨x₁, γ x₁⟩ * graphK2Ker γ ⟨ξ₁, y₀⟩ x₁)) := by
  obtain ⟨ρ, hρ_pos, hρ⟩ := hgap
  have hmap : ContinuousOn (fun x₁ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ)) (Set.Icc D.a₁ D.b₁) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (continuousOn_id.prodMk hγ_cont)
  obtain ⟨zw, _, hzw⟩ := D.isCompact_region.exists_isMaxOn
    ⟨D.lowerGraph D.a₁, D.lowerGraph_mem_region (Set.left_mem_Icc.mpr D.hab.le)⟩
    hu.2.2.2.1.norm
  set Mw := max ‖derivX2 u zw‖ 0
  have hMw_nn : 0 ≤ Mw := le_max_right _ _
  have hMw_bd : ∀ z ∈ D.region, ‖derivX2 u z‖ ≤ Mw :=
    fun z hz ↦ (isMaxOn_iff.mp hzw z hz).trans (le_max_left _ _)
  let dom : ℝ → ℝ := fun x₁ ↦ Mw * (2 * Real.pi * ρ)⁻¹ * (1 + |deriv γ x₁|)
  have hdom_int : IntegrableOn dom (Set.Ioc D.a₁ D.b₁) :=
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
      (IntegrableOn.mono_set hγ_d_int.norm Set.Ioc_subset_Icc_self)).const_mul _
  rw [intervalIntegral.integral_of_le D.hab.le]
  have h_eq : ∀ δ ∈ Set.Ioo (0 : ℝ) ρ,
      (∫ x₁ in D.a₁..D.b₁, derivX2 u ⟨x₁, γ x₁⟩ * graphK2Ker γ ⟨ξ₁, y₀ + s * δ⟩ x₁) =
        ∫ x₁ in Set.Ioc D.a₁ D.b₁, derivX2 u ⟨x₁, γ x₁⟩ * graphK2Ker γ ⟨ξ₁, y₀ + s * δ⟩ x₁ :=
    fun _ _ ↦ intervalIntegral.integral_of_le D.hab.le
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun δ x₁ ↦ derivX2 u ⟨x₁, γ x₁⟩ * graphK2Ker γ ⟨ξ₁, y₀ + s * δ⟩ x₁)
    dom ?_ ?_ hdom_int ?_).congr' ?_
  · filter_upwards [Ioo_mem_nhdsGT hρ_pos] with δ hδ
    have hne : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, (⟨x₁, γ x₁⟩ : ℂ) ≠ ⟨ξ₁, y₀ + s * δ⟩ := by
      intro x₁ hx₁ heq
      have hnorm := congrArg norm (sub_eq_zero.mpr heq)
      rw [norm_zero] at hnorm
      linarith [(hρ x₁ hx₁ δ hδ).1]
    have hc : ContinuousOn (fun x₁ : ℝ ↦
        derivX2 u ⟨x₁, γ x₁⟩ * fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, y₀ + s * δ⟩))
        (Set.Icc D.a₁ D.b₁) :=
      (hu.2.2.2.1.comp hmap hγ_mem).mul
        ((continuousOn_fundamentalKernelDeriv2C_sub ⟨ξ₁, y₀ + s * δ⟩).comp hmap hne)
    have hd : IntegrableOn (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))
        (Set.Icc D.a₁ D.b₁) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
        ((Complex.ofRealCLM.integrable_comp hγ_d_int).const_mul Complex.I)
    have hii : IntervalIntegrable (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))
        volume D.a₁ D.b₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2 hd
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).1
      ((hii.continuousOn_mul (by rwa [Set.uIcc_of_le D.hab.le])).congr
        fun x₁ _ ↦ by simp only [graphK2Ker_apply]; ring)).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono_set volume Set.Ioc_subset_Icc_self)
  · filter_upwards [Ioo_mem_nhdsGT hρ_pos] with δ hδ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₁ hx₁
    have hx₁_Icc : x₁ ∈ Set.Icc D.a₁ D.b₁ := Set.Ioc_subset_Icc_self hx₁
    dsimp only [dom]
    rw [graphK2Ker_apply, norm_mul, norm_mul]
    have hK_le : ‖fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, y₀ + s * δ⟩)‖ ≤
        (2 * Real.pi * ρ)⁻¹ := by
      rw [fundamentalKernelDeriv2C_apply, norm_mul, norm_inv, norm_inv,
        show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      rw [← mul_inv]
      refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hsw := norm_swap_complex (x₁ - ξ₁) (γ x₁ - (y₀ + s * δ))
      have hsub_eq : (⟨x₁ - ξ₁, γ x₁ - (y₀ + s * δ)⟩ : ℂ) = ⟨x₁, γ x₁⟩ - ⟨ξ₁, y₀ + s * δ⟩ := by
        apply Complex.ext <;> simp
      rw [hsub_eq] at hsw
      have hsw' : (((⟨x₁, γ x₁⟩ - ⟨ξ₁, y₀ + s * δ⟩ : ℂ).im : ℂ) +
          Complex.I * ((⟨x₁, γ x₁⟩ - ⟨ξ₁, y₀ + s * δ⟩ : ℂ).re : ℂ)) =
          ((γ x₁ - (y₀ + s * δ) : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ) := by
        simp [Complex.sub_im, Complex.sub_re]
      rw [hsw', hsw]
      exact (hρ x₁ hx₁_Icc δ hδ).1
    have hd_le : ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ ≤ 1 + |deriv γ x₁| :=
      (norm_sub_le _ _).trans (by
        rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
    calc ‖derivX2 u ⟨x₁, γ x₁⟩‖ *
          (‖fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, y₀ + s * δ⟩)‖ *
            ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖)
        ≤ Mw * ((2 * Real.pi * ρ)⁻¹ * (1 + |deriv γ x₁|)) :=
          mul_le_mul (hMw_bd _ (hγ_mem x₁ hx₁_Icc))
            (mul_le_mul hK_le hd_le (norm_nonneg _) (by positivity))
            (by positivity) hMw_nn
      _ = Mw * (2 * Real.pi * ρ)⁻¹ * (1 + |deriv γ x₁|) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₁ hx₁
    have hx₁_Icc : x₁ ∈ Set.Icc D.a₁ D.b₁ := Set.Ioc_subset_Icc_self hx₁
    have hne : (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, y₀⟩ ≠ 0 := fun h0 ↦ by
      have hnorm := congrArg norm h0
      rw [norm_zero] at hnorm
      linarith [(hρ x₁ hx₁_Icc (ρ / 2) ⟨by positivity, half_lt_self hρ_pos⟩).2]
    have hc0 : ContinuousAt (fun z : ℂ ↦ fundamentalKernelDeriv2C z)
        ((⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, y₀ + s * 0⟩) := by
      have hne0 : (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, y₀ + s * 0⟩ ≠ 0 := by
        simpa only [mul_zero, add_zero] using hne
      simpa only [sub_zero] using
        (continuousOn_fundamentalKernelDeriv2C_sub 0 _ hne0).continuousAt
          (isOpen_ne.mem_nhds hne0)
    have hf : Continuous (fun δ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, y₀ + s * δ⟩) :=
      continuous_const.sub (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))))
    have hcG : ContinuousAt (fun δ : ℝ ↦
        derivX2 u ⟨x₁, γ x₁⟩ * graphK2Ker γ ⟨ξ₁, y₀ + s * δ⟩ x₁) 0 := by
      simp_rw [graphK2Ker_apply]
      exact continuousAt_const.mul ((hc0.comp (f := fun δ : ℝ ↦
        (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, y₀ + s * δ⟩) (hf.continuousAt (x := (0 : ℝ)))).mul
        continuousAt_const)
    simpa [mul_zero] using hcG.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · filter_upwards [Ioo_mem_nhdsGT hρ_pos] with δ hδ
    exact (h_eq δ hδ).symm

private lemma boundary_K2_PV_and_eq_aux {D : VerticalConvexDomain} {α : ℝ}
    (hα : 0 < α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ s : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) (hs : s = 1 ∨ s = -1)
    {γ_sing γ_other : ℝ → ℝ}
    (hsing_cont : ContinuousOn γ_sing (Set.Icc D.a₁ D.b₁))
    (hsing_mem : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, (⟨x₁, γ_sing x₁⟩ : ℂ) ∈ D.region)
    (hsing_diff : ∀ x ∈ Set.Ioo D.a₁ D.b₁, DifferentiableAt ℝ γ_sing x)
    (hsing_d_int : IntegrableOn (deriv γ_sing) (Set.Icc D.a₁ D.b₁))
    (hsing_h : ∀ c d : ℝ, D.a₁ < c → d < D.b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
        |deriv γ_sing x - deriv γ_sing y| ≤ C * |x - y| ^ α)
    (hoth_cont : ContinuousOn γ_other (Set.Icc D.a₁ D.b₁))
    (hoth_mem : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, (⟨x₁, γ_other x₁⟩ : ℂ) ∈ D.region)
    (hoth_d_int : IntegrableOn (deriv γ_other) (Set.Icc D.a₁ D.b₁))
    (hgap_pt : γ_sing ξ₁ ≠ γ_other ξ₁)
    (h_mem_slab : ∀ δ : ℝ, 0 < δ → δ < D.γ₂ ξ₁ - D.γ₁ ξ₁ →
      (⟨ξ₁, γ_sing ξ₁ + s * δ⟩ : ℂ) ∈ D.interiorRegion)
    (h_interior_rel : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ x₁ in D.a₁..D.b₁,
          derivX2 u ⟨x₁, γ_sing x₁⟩ * graphK2Ker γ_sing ⟨ξ₁, γ_sing ξ₁ + s * δ⟩ x₁) =
        (∫ x₁ in D.a₁..D.b₁,
            derivX2 u ⟨x₁, γ_other x₁⟩ * graphK2Ker γ_other ⟨ξ₁, γ_sing ξ₁ + s * δ⟩ x₁) -
          (s : ℂ) * derivX2 u ⟨ξ₁, γ_sing ξ₁ + s * δ⟩) :
    HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      derivX2 u ⟨x₁, γ_sing x₁⟩ *
        fundamentalKernelDeriv2C (⟨x₁, γ_sing x₁⟩ - ⟨ξ₁, γ_sing ξ₁⟩) *
        (1 - Complex.I * ((deriv γ_sing x₁ : ℝ) : ℂ))) ξ₁
      ((∫ x₁ in D.a₁..D.b₁,
          derivX2 u ⟨x₁, γ_other x₁⟩ *
            fundamentalKernelDeriv2C (⟨x₁, γ_other x₁⟩ - ⟨ξ₁, γ_sing ξ₁⟩) *
            (1 - Complex.I * ((deriv γ_other x₁ : ℝ) : ℂ))) -
        (1 / 2 : ℂ) * (s : ℂ) * derivX2 u ⟨ξ₁, γ_sing ξ₁⟩) := by
  have hw_cont : ContinuousOn (fun x₁ : ℝ ↦ derivX2 u ⟨x₁, γ_sing x₁⟩) (Set.Icc D.a₁ D.b₁) :=
    hu.2.2.2.1.comp (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hsing_cont)) hsing_mem
  let w₀ : ℂ := derivX2 u ⟨ξ₁, γ_sing ξ₁⟩
  let g : ℝ → ℂ := fun x₁ ↦ derivX2 u ⟨x₁, γ_sing x₁⟩ - w₀
  have hg_cont : ContinuousOn g (Set.Icc D.a₁ D.b₁) := hw_cont.sub continuousOn_const
  have hg_zero : g ξ₁ = 0 := by simp [g, w₀]
  obtain ⟨L_const, hpv_const, htend_const⟩ :=
    hasCauchyPV_K2_graph_and_limit D.hab hξ₁ hα hs hsing_cont hsing_diff hsing_d_int hsing_h
  have htend_diff := tendsto_K2_graph_diff_zero D.hab hξ₁ hα hs hsing_cont hsing_diff hsing_d_int
    hsing_h hg_cont hg_zero
  have hgap_lt : D.γ₁ ξ₁ < D.γ₂ ξ₁ := D.lower_lt_upper ξ₁ hξ₁
  have hgap : ∃ ρ > 0, ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, ∀ δ ∈ Set.Ioo (0 : ℝ) ρ,
      ρ ≤ ‖(⟨x₁, γ_other x₁⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁ + s * δ⟩‖ ∧
      ρ ≤ ‖(⟨x₁, γ_other x₁⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁⟩‖ := by
    have hc_dist : ContinuousOn
        (fun x₁ : ℝ ↦ ‖(⟨x₁, γ_other x₁⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁⟩‖) (Set.Icc D.a₁ D.b₁) :=
      ((Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk hoth_cont)).sub continuousOn_const).norm
    obtain ⟨x_min, hx_min, hm_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨D.a₁, Set.left_mem_Icc.mpr D.hab.le⟩ hc_dist
    set m_min := ‖(⟨x_min, γ_other x_min⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁⟩‖
    have hm_pos : 0 < m_min := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h0 ↦ ?_)
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only at hre him
      rw [hre] at him
      exact hgap_pt him.symm
    refine ⟨m_min / 2, half_pos hm_pos, fun x₁ hx₁ δ hδ ↦ ?_⟩
    have hle_dist : m_min ≤ ‖(⟨x₁, γ_other x₁⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁⟩‖ :=
      isMinOn_iff.mp hm_min x₁ hx₁
    have hshift : ‖(⟨ξ₁, γ_sing ξ₁ + s * δ⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁⟩‖ = δ := by
      have hsub : (⟨ξ₁, γ_sing ξ₁ + s * δ⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁⟩ =
          ((s * δ : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hδ.1]
      rcases hs with rfl | rfl <;> simp
    have htri := norm_sub_norm_le
      ((⟨x₁, γ_other x₁⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁⟩)
      ((⟨ξ₁, γ_sing ξ₁ + s * δ⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁⟩)
    rw [show (⟨x₁, γ_other x₁⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁⟩ -
        ((⟨ξ₁, γ_sing ξ₁ + s * δ⟩ : ℂ) - ⟨ξ₁, γ_sing ξ₁⟩) =
        ⟨x₁, γ_other x₁⟩ - ⟨ξ₁, γ_sing ξ₁ + s * δ⟩ by ring, hshift] at htri
    exact ⟨by linarith [hδ.2], by linarith⟩
  have htend_other := tendsto_other_K2_graph hu hoth_cont hoth_mem hoth_d_int hgap
  let I_other : ℂ := ∫ x₁ in D.a₁..D.b₁, derivX2 u ⟨x₁, γ_other x₁⟩ *
    graphK2Ker γ_other ⟨ξ₁, γ_sing ξ₁⟩ x₁
  have htend_w : Tendsto (fun δ : ℝ ↦ derivX2 u ⟨ξ₁, γ_sing ξ₁ + s * δ⟩) (𝓝[>] 0) (𝓝 w₀) := by
    have ht0 : Tendsto (fun δ : ℝ ↦ (⟨ξ₁, γ_sing ξ₁ + s * δ⟩ : ℂ)) (𝓝[>] 0)
        (𝓝 (⟨ξ₁, γ_sing ξ₁⟩ : ℂ)) := by
      have hc : Continuous (fun δ : ℝ ↦ (⟨ξ₁, γ_sing ξ₁ + s * δ⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have ht_within : Tendsto (fun δ : ℝ ↦ (⟨ξ₁, γ_sing ξ₁ + s * δ⟩ : ℂ)) (𝓝[>] 0)
        (𝓝[D.region] (⟨ξ₁, γ_sing ξ₁⟩ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht0, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hgap_lt)] with δ hδ
      exact interior_subset (h_mem_slab δ hδ.1 hδ.2)
    have hmem_ξ : (⟨ξ₁, γ_sing ξ₁⟩ : ℂ) ∈ D.region :=
      hsing_mem ξ₁ (Set.Ioo_subset_Icc_self hξ₁)
    exact (hu.2.2.2.1 (⟨ξ₁, γ_sing ξ₁⟩ : ℂ) hmem_ξ).tendsto.comp ht_within
  have htend_sing : Tendsto (fun δ : ℝ ↦
      ∫ x₁ in D.a₁..D.b₁,
        derivX2 u ⟨x₁, γ_sing x₁⟩ * graphK2Ker γ_sing ⟨ξ₁, γ_sing ξ₁ + s * δ⟩ x₁)
      (𝓝[>] 0) (𝓝 (I_other - (s : ℂ) * w₀)) :=
    (htend_other.sub (htend_w.const_mul (s : ℂ))).congr'
      (h_interior_rel.mono fun _ h ↦ h.symm)
  have htend_J : Tendsto (fun δ : ℝ ↦
      ∫ x₁ in D.a₁..D.b₁, g x₁ * graphK2Ker γ_sing ⟨ξ₁, γ_sing ξ₁ + s * δ⟩ x₁)
      (𝓝[>] 0) (𝓝 ((I_other - (s : ℂ) * w₀) - w₀ * (L_const - (s : ℂ) / 2))) := by
    refine (htend_sing.sub (htend_const.const_mul w₀)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : (0 : ℝ) < δ := hδ
    have hne_pt : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, (⟨x₁, γ_sing x₁⟩ : ℂ) ≠ ⟨ξ₁, γ_sing ξ₁ + s * δ⟩ := by
      intro x₁ _ heq
      have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
      simp only at hre him; rw [hre] at him
      have hsδ : s * δ = 0 := by linarith
      exact mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hδ_pos.ne' hsδ
    have hK_ii : IntervalIntegrable (fun x₁ ↦ graphK2Ker γ_sing ⟨ξ₁, γ_sing ξ₁ + s * δ⟩ x₁)
        volume D.a₁ D.b₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
        (graphK2Ker_integrableOn_far (ξ := ⟨ξ₁, γ_sing ξ₁ + s * δ⟩)
          hsing_cont hsing_d_int D.hab.le le_rfl le_rfl hne_pt)
    have hu_ii : IntervalIntegrable (fun x₁ ↦
        derivX2 u ⟨x₁, γ_sing x₁⟩ * graphK2Ker γ_sing ⟨ξ₁, γ_sing ξ₁ + s * δ⟩ x₁)
        volume D.a₁ D.b₁ :=
      hK_ii.continuousOn_mul (by rw [Set.uIcc_of_le D.hab.le]; exact hw_cont)
    have hw_ii := hK_ii.const_mul w₀
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hu_ii hw_ii]
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    dsimp [g]; ring
  have hpv_g : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator
      (fun x₁ ↦ g x₁ * graphK2Ker γ_sing ⟨ξ₁, γ_sing ξ₁⟩ x₁))
      ξ₁ ((I_other - (1 / 2 : ℂ) * (s : ℂ) * w₀) - w₀ * L_const) := by
    rw [hasCauchyPV_def]
    have hlim_eq : ((I_other - (s : ℂ) * w₀) - w₀ * (L_const - (s : ℂ) / 2)) - 0 =
        (I_other - (1 / 2 : ℂ) * (s : ℂ) * w₀) - w₀ * L_const := by ring
    exact hlim_eq ▸ (htend_J.sub htend_diff).congr fun δ ↦ by simp
  have hpv_w0 : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator
      (fun x₁ ↦ w₀ * graphK2Ker γ_sing ⟨ξ₁, γ_sing ξ₁⟩ x₁)) ξ₁ (w₀ * L_const) := by
    refine (HasCauchyPV.const_mul w₀ hpv_const).congr_ae ?_
    filter_upwards with x₁
    by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [Set.indicator, hx]
  have h_rho : 0 < min (ξ₁ - D.a₁) (D.b₁ - ξ₁) := lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2)
  have hint_ev : ∀ {f : ℝ → ℂ}, ContinuousOn f (Set.Icc D.a₁ D.b₁) →
      ∀ᶠ η in 𝓝[>] 0, IntegrableOn ((Set.Icc D.a₁ D.b₁).indicator
        (fun x₁ ↦ f x₁ * graphK2Ker γ_sing ⟨ξ₁, γ_sing ξ₁⟩ x₁)) {x₁ : ℝ | η < |ξ₁ - x₁|} := by
    intro f hf_cont
    filter_upwards [Ioo_mem_nhdsGT h_rho] with η hη
    rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet]
    have hset : {x₁ : ℝ | η < |ξ₁ - x₁|} ∩ Set.Icc D.a₁ D.b₁ =
        Set.Ico D.a₁ (ξ₁ - η) ∪ Set.Ioc (ξ₁ + η) D.b₁ := by
      ext x₁; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union,
        Set.mem_Ico, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_abs.mp h1 with hlt | hgt
        · left; exact ⟨h2.1, by linarith⟩
        · right; exact ⟨by linarith, h2.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨lt_of_lt_of_le (by linarith) (le_abs_self _),
            ⟨h1, by linarith [hη.1, hη.2, min_le_right (ξ₁ - D.a₁) (D.b₁ - ξ₁)]⟩⟩
        · exact ⟨lt_of_lt_of_le (by linarith) (neg_le_abs _),
            ⟨by linarith [hη.1, hη.2, min_le_left (ξ₁ - D.a₁) (D.b₁ - ξ₁)], h2⟩⟩
    rw [Set.inter_comm, hset]
    have hL : IntegrableOn (fun x₁ ↦ f x₁ * graphK2Ker γ_sing ⟨ξ₁, γ_sing ξ₁⟩ x₁)
        (Set.Ico D.a₁ (ξ₁ - η)) := by
      have hK := graphK2Ker_integrableOn_far (ξ := ⟨ξ₁, γ_sing ξ₁⟩) hsing_cont hsing_d_int
        (by linarith [hη.2, min_le_left (ξ₁ - D.a₁) (D.b₁ - ξ₁)] : D.a₁ ≤ ξ₁ - η) le_rfl
        (by linarith [hη.1, hη.2, min_le_right (ξ₁ - D.a₁) (D.b₁ - ξ₁)])
        fun x₁ hx₁ h0 ↦ by
          have hre := congrArg Complex.re h0; simp only at hre; linarith [hx₁.2, hη.1]
      have hsub : Set.Ico D.a₁ (ξ₁ - η) ⊆ Set.Icc D.a₁ (ξ₁ - η) := Set.Ico_subset_Icc_self
      have hsub' : Set.Icc D.a₁ (ξ₁ - η) ⊆ Set.Icc D.a₁ D.b₁ := Set.Icc_subset_Icc le_rfl
        (by linarith [hη.1, hη.2, min_le_right (ξ₁ - D.a₁) (D.b₁ - ξ₁)])
      exact ((hK.mul_continuousOn (hf_cont.mono hsub') isCompact_Icc).congr_fun
        (fun _ _ ↦ mul_comm _ _) measurableSet_Icc).mono_set hsub
    have hR : IntegrableOn (fun x₁ ↦ f x₁ * graphK2Ker γ_sing ⟨ξ₁, γ_sing ξ₁⟩ x₁)
        (Set.Ioc (ξ₁ + η) D.b₁) := by
      have hK := graphK2Ker_integrableOn_far (ξ := ⟨ξ₁, γ_sing ξ₁⟩) hsing_cont hsing_d_int
        (by linarith [hη.2, min_le_right (ξ₁ - D.a₁) (D.b₁ - ξ₁)] : ξ₁ + η ≤ D.b₁)
        (by linarith [hη.1, hη.2, min_le_left (ξ₁ - D.a₁) (D.b₁ - ξ₁)]) le_rfl
        fun x₁ hx₁ h0 ↦ by
          have hre := congrArg Complex.re h0; simp only at hre; linarith [hx₁.1, hη.1]
      have hsub : Set.Ioc (ξ₁ + η) D.b₁ ⊆ Set.Icc (ξ₁ + η) D.b₁ := Set.Ioc_subset_Icc_self
      have hsub' : Set.Icc (ξ₁ + η) D.b₁ ⊆ Set.Icc D.a₁ D.b₁ := Set.Icc_subset_Icc
        (by linarith [hη.1, hη.2, min_le_left (ξ₁ - D.a₁) (D.b₁ - ξ₁)]) le_rfl
      exact ((hK.mul_continuousOn (hf_cont.mono hsub') isCompact_Icc).congr_fun
        (fun _ _ ↦ mul_comm _ _) measurableSet_Icc).mono_set hsub
    exact hL.union hR
  have hpv_sum := hpv_g.add hpv_w0 (hint_ev hg_cont) (hint_ev continuousOn_const)
  rw [show ((I_other - (1 / 2 : ℂ) * (s : ℂ) * w₀) - w₀ * L_const) + w₀ * L_const =
      I_other - (1 / 2 : ℂ) * (s : ℂ) * w₀ by ring] at hpv_sum
  have hval_eq : I_other - (1 / 2 : ℂ) * (s : ℂ) * w₀ =
      (∫ x₁ in D.a₁..D.b₁,
          derivX2 u ⟨x₁, γ_other x₁⟩ *
            fundamentalKernelDeriv2C (⟨x₁, γ_other x₁⟩ - ⟨ξ₁, γ_sing ξ₁⟩) *
            (1 - Complex.I * ((deriv γ_other x₁ : ℝ) : ℂ))) -
        (1 / 2 : ℂ) * (s : ℂ) * derivX2 u ⟨ξ₁, γ_sing ξ₁⟩ := by
    dsimp only [I_other, w₀]
    congr 1
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    rw [graphK2Ker_apply, mul_assoc]
  rw [hval_eq] at hpv_sum
  refine hpv_sum.congr_ae ?_
  filter_upwards with x₁
  by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁
  · simp only [Set.indicator_of_mem hx, graphK2Ker_apply, g, w₀]
    ring
  · simp [Set.indicator_of_notMem hx]

/-- **Boundary Sokhotski--Plemelj jump formula for `K₂`**: for any composite solution `u` on a
Lyapunov vertical domain `D`, any `ξ₁ ∈ (D.a₁, D.b₁)`, and `s ∈ {1, -1}` (`s = 1` on `γ₁`,
`s = -1` on `γ₂`), the symmetric Cauchy principal value along the singular boundary graph `γ_sing`
exists and equals `I_other - (1 / 2) * s * derivX2 u ξ₀`. -/
theorem boundary_K2_PV_and_eq {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let ξ₀ := if s = 1 then D.lowerGraph ξ₁ else D.upperGraph ξ₁
    let γ_sing := if s = 1 then D.γ₁ else D.γ₂
    let γ_other := if s = 1 then D.γ₂ else D.γ₁
    HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      derivX2 u ⟨x₁, γ_sing x₁⟩ * fundamentalKernelDeriv2C (⟨x₁, γ_sing x₁⟩ - ξ₀) *
        (1 - Complex.I * ((deriv γ_sing x₁ : ℝ) : ℂ))) ξ₁
      ((∫ x₁ in D.a₁..D.b₁,
          derivX2 u ⟨x₁, γ_other x₁⟩ * fundamentalKernelDeriv2C (⟨x₁, γ_other x₁⟩ - ξ₀) *
            (1 - Complex.I * ((deriv γ_other x₁ : ℝ) : ℂ))) -
        (1 / 2 : ℂ) * (s : ℂ) * derivX2 u ξ₀) := by
  have hgap_lt : D.γ₁ ξ₁ < D.γ₂ ξ₁ := D.lower_lt_upper ξ₁ hξ₁
  rcases hs with rfl | rfl
  · simp only [↓reduceIte, VerticalConvexDomain.lowerGraph_apply]
    refine boundary_K2_PV_and_eq_aux hD.1 hu hξ₁ (Or.inl rfl)
      D.continuous_lower (fun x₁ hx₁ ↦ D.lowerGraph_mem_region hx₁)
      D.differentiable_lower D.integrable_deriv_lower
      (fun c d hc hd ↦ let ⟨C, hC, hC1, _⟩ := hD.2.2.2 c d hc hd; ⟨C, hC, hC1⟩)
      D.continuous_upper (fun x₁ hx₁ ↦ D.upperGraph_mem_region hx₁)
      D.integrable_deriv_upper hgap_lt.ne ?_ ?_
    · intro δ hδ1 hδ2
      rw [D.mem_interiorRegion_iff]
      exact ⟨hξ₁, by linarith, by linarith⟩
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hgap_lt)] with δ hδ
      have hmem : (⟨ξ₁, D.γ₁ ξ₁ + 1 * δ⟩ : ℂ) ∈ D.interiorRegion := by
        rw [D.mem_interiorRegion_iff]; exact ⟨hξ₁, by linarith [hδ.1], by linarith [hδ.2]⟩
      have hcauchy := cauchy_formula_interior_derivX2 hu hmem
      have hL : (∫ x₁ in D.a₁..D.b₁,
          derivX2 u ⟨x₁, D.γ₁ x₁⟩ * graphK2Ker D.γ₁ ⟨ξ₁, D.γ₁ ξ₁ + 1 * δ⟩ x₁) =
          ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - ⟨ξ₁, D.γ₁ ξ₁ + 1 * δ⟩) *
              (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun x₁ _ ↦ by
          rw [graphK2Ker_apply, ← mul_assoc]; rfl
      have hR : (∫ x₁ in D.a₁..D.b₁,
          derivX2 u ⟨x₁, D.γ₂ x₁⟩ * graphK2Ker D.γ₂ ⟨ξ₁, D.γ₁ ξ₁ + 1 * δ⟩ x₁) =
          ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - ⟨ξ₁, D.γ₁ ξ₁ + 1 * δ⟩) *
              (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun x₁ _ ↦ by
          rw [graphK2Ker_apply, ← mul_assoc]; rfl
      rw [hL, hR, hcauchy]
      push_cast
      ring
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, VerticalConvexDomain.upperGraph_apply]
    refine boundary_K2_PV_and_eq_aux hD.1 hu hξ₁ (Or.inr rfl)
      D.continuous_upper (fun x₁ hx₁ ↦ D.upperGraph_mem_region hx₁)
      D.differentiable_upper D.integrable_deriv_upper
      (fun c d hc hd ↦ let ⟨C, hC, _, hC2⟩ := hD.2.2.2 c d hc hd; ⟨C, hC, hC2⟩)
      D.continuous_lower (fun x₁ hx₁ ↦ D.lowerGraph_mem_region hx₁)
      D.integrable_deriv_lower hgap_lt.ne' ?_ ?_
    · intro δ hδ1 hδ2
      rw [D.mem_interiorRegion_iff]
      exact ⟨hξ₁, by linarith, by linarith⟩
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hgap_lt)] with δ hδ
      have hmem : (⟨ξ₁, D.γ₂ ξ₁ + -1 * δ⟩ : ℂ) ∈ D.interiorRegion := by
        rw [D.mem_interiorRegion_iff]; exact ⟨hξ₁, by linarith [hδ.2], by linarith [hδ.1]⟩
      have hcauchy := cauchy_formula_interior_derivX2 hu hmem
      have hU : (∫ x₁ in D.a₁..D.b₁,
          derivX2 u ⟨x₁, D.γ₂ x₁⟩ * graphK2Ker D.γ₂ ⟨ξ₁, D.γ₂ ξ₁ + -1 * δ⟩ x₁) =
          ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - ⟨ξ₁, D.γ₂ ξ₁ + -1 * δ⟩) *
              (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun x₁ _ ↦ by
          rw [graphK2Ker_apply, ← mul_assoc]; rfl
      have hL : (∫ x₁ in D.a₁..D.b₁,
          derivX2 u ⟨x₁, D.γ₁ x₁⟩ * graphK2Ker D.γ₁ ⟨ξ₁, D.γ₂ ξ₁ + -1 * δ⟩ x₁) =
          ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - ⟨ξ₁, D.γ₂ ξ₁ + -1 * δ⟩) *
              (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun x₁ _ ↦ by
          rw [graphK2Ker_apply, ← mul_assoc]; rfl
      rw [hU, hL, hcauchy]
      push_cast
      ring

end Papers.arxiv_0807_1697

end
