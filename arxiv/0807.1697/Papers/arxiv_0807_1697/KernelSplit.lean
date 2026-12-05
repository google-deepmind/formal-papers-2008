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
public import Papers.arxiv_0807_1697.GraphKernelBounds

import PaperLib.Analysis.FourierRestriction.SokhotskiPlemelj
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_0807_1697.GreenSlab

/-!
# Kernel Decomposition, Trace Lipschitz Bounds, and Annulus PV Estimates

Foundational analytic building blocks for regularization `(13)`–`(15)` and Theorem 3 of
`arXiv:0807.1697v1`:

* `diagK2Rem`: the `O(|x₁ - ξ₁|^{α - 1})` remainder after splitting the pure Cauchy singularity
  `-(2π)⁻¹ i / (x₁ - ξ₁)` from `graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁`.
* `hasCauchyPV_indicator_div_sub_of_lipschitz`,
  `hasCauchyPV_indicator_div_sub_of_boundary_lipschitz`, and `phi_hilbert_continuousOn_Icc`:
  existence and closed-interval continuity of the finite-interval Hilbert transform for
  Lipschitz/`C¹` data vanishing at the endpoints.
* `lipschitzOn_lowerGraph_trace`, `lipschitzOn_upperGraph_trace`: automatic local Lipschitz
  regularity of `u(x₁, γ_k(x₁))` on `(a₁, b₁)` for every `IsCompositeSolution D u`.
* `abs_log_integral_uniform_bound`, `integral_annulus_sign_div_le`, `integrableOn_annulus_log_div`,
  and `integral_annulus_log_div_le`: uniform `L¹` and truncated principal-value annulus bounds
  for the `V`-kernel interchange.

## Main declarations

* `Papers.«arxiv-0807.1697».diagK2Rem`
* `Papers.«arxiv-0807.1697».norm_diagK2Rem_le`
* `Papers.«arxiv-0807.1697».integrableOn_diagK2Rem`
* `Papers.«arxiv-0807.1697».continuousAt_diagK2Rem`
* `Papers.«arxiv-0807.1697».hasCauchyPV_indicator_div_sub_of_lipschitz`
* `Papers.«arxiv-0807.1697».lipschitzOn_Icc_of_contDiffOn`
* `Papers.«arxiv-0807.1697».hasCauchyPV_indicator_div_sub_of_boundary_lipschitz`
* `Papers.«arxiv-0807.1697».phi_hilbert_continuousOn_Icc`
* `Papers.«arxiv-0807.1697».lipschitzOn_lowerGraph_trace`
* `Papers.«arxiv-0807.1697».lipschitzOn_upperGraph_trace`
* `Papers.«arxiv-0807.1697».abs_log_integral_uniform_bound`
* `Papers.«arxiv-0807.1697».integral_annulus_sign_div_le`
* `Papers.«arxiv-0807.1697».integrableOn_annulus_log_div`
* `Papers.«arxiv-0807.1697».integral_annulus_log_div_le`

## Source correspondence

* `arXiv:0807.1697v1`, Regularization (equations `(13)`–`(15)`, Theorem 3).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### Diagonal `K₂` decomposition and `diagK2Rem` bounds -/

/-- Regularized diagonal `K₂` remainder obtained by subtracting the Cauchy singularity
`-(2π)⁻¹ i / (x₁ - ξ₁)` from `graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁`. -/
def diagK2Rem (γ : ℝ → ℝ) (ξ₁ x₁ : ℝ) : ℂ :=
  graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ + (2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹

/-- Definitional formula for `diagK2Rem`. -/
theorem diagK2Rem_def (γ : ℝ → ℝ) (ξ₁ x₁ : ℝ) :
    diagK2Rem γ ξ₁ x₁ =
      graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ + (2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ := by
  rfl

@[simp]
theorem diagK2Rem_apply (γ : ℝ → ℝ) (ξ₁ x₁ : ℝ) :
    diagK2Rem γ ξ₁ x₁ =
      graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ + (2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ := by
  rfl

theorem graphK2Ker_eq_cauchy_add_diagK2Rem (γ : ℝ → ℝ) (ξ₁ x₁ : ℝ) :
    graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ =
      -(2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ + diagK2Rem γ ξ₁ x₁ := by
  rw [diagK2Rem_apply]; ring

/-- On any compact interior subinterval `[c, d] ⊂ (a₁, b₁)`, `diagK2Rem γ ξ₁ x₁` satisfies the
uniform weak-singularity bound `O(|x₁ - ξ₁|^{α - 1})`. -/
theorem norm_diagK2Rem_le {γ : ℝ → ℝ} {a₁ b₁ c d ξ₁ x₁ α C M : ℝ}
    (hac : a₁ < c) (hdb : d < b₁) (hC_nn : 0 ≤ C) (hα : 0 < α)
    (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_h : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α)
    (hM : ∀ x ∈ Set.Icc c d, |deriv γ x| ≤ M)
    (hξ : ξ₁ ∈ Set.Icc c d) (hx : x₁ ∈ Set.Icc c d) (hx_ne : x₁ ≠ ξ₁) :
    ‖diagK2Rem γ ξ₁ x₁‖ ≤ ((2 * Real.pi)⁻¹ * (C + (1 + M) * C)) * |x₁ - ξ₁| ^ (α - 1) := by
  have hsub := graphK2Ker_sub_tangK2Ker_le (δ := 0) (s := 1) hac hdb hC_nn hα hγ_diff hγ_h hξ hx
    hx_ne
  rw [mul_zero, add_zero, tangK2Ker_zero_eq] at hsub
  have heq : graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ -
      -(2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ = diagK2Rem γ ξ₁ x₁ := by
    rw [diagK2Rem_apply]; ring
  rw [heq] at hsub
  refine hsub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Real.rpow_nonneg (abs_nonneg _) _))
  nlinarith [hM ξ₁ hξ]

/-- Global `[a₁, b₁]` integrability of `diagK2Rem γ ξ₁` for any interior point `ξ₁ ∈ (a₁, b₁)`. -/
theorem integrableOn_diagK2Rem {γ : ℝ → ℝ} {a₁ b₁ ξ₁ α : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁) (hα : 0 < α)
    (hγ_cont : ContinuousOn γ (Set.Icc a₁ b₁))
    (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_d_int : IntegrableOn (deriv γ) (Set.Icc a₁ b₁))
    (hγ_h : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α) :
    IntegrableOn (diagK2Rem γ ξ₁) (Set.Icc a₁ b₁) := by
  set ρ := min (ξ₁ - a₁) (b₁ - ξ₁) / 2
  have hρ : 0 < ρ := half_pos (lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2))
  set c := ξ₁ - ρ
  set d := ξ₁ + ρ
  have hac : a₁ < c := by
    have hle : ρ ≤ (ξ₁ - a₁) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    dsimp [c]; linarith
  have hdb : d < b₁ := by
    have hle : ρ ≤ (b₁ - ξ₁) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    dsimp [d]; linarith
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have hsub_cd : Set.Icc c d ⊆ Set.Ioo a₁ b₁ := fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  obtain ⟨C, hC_nn, hC⟩ := hγ_h c d hac hdb
  have hγ_d_cont : ContinuousOn (deriv γ) (Set.Ioo a₁ b₁) := continuousOn_deriv_of_holder hα hγ_h
  have hξ_cd : ξ₁ ∈ Set.Icc c d := ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
  obtain ⟨zM, _, hzM⟩ := isCompact_Icc.exists_isMaxOn ⟨ξ₁, hξ_cd⟩ (hγ_d_cont.mono hsub_cd).norm
  set M := max |deriv γ zM| 0
  have hM : ∀ x ∈ Set.Icc c d, |deriv γ x| ≤ M := fun x hx ↦
    (isMaxOn_iff.mp hzM x hx).trans (le_max_left _ _)
  have hfar : ∀ p q : ℝ, a₁ ≤ p → q ≤ b₁ → p ≤ q → (∀ x ∈ Set.Icc p q, x ≠ ξ₁) →
      IntegrableOn (diagK2Rem γ ξ₁) (Set.Icc p q) := by
    intro p q ha hb hpq hne
    have hK := graphK2Ker_integrableOn_far (ξ := ⟨ξ₁, γ ξ₁⟩) hγ_cont hγ_d_int hpq ha hb
      fun x hx h0 ↦ hne x hx (sub_eq_zero.mp (by simpa [sub_eq_zero] using congrArg Complex.re h0))
    have hc_inv : ContinuousOn (fun x : ℝ ↦
        (2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x - ξ₁ : ℝ) : ℂ)⁻¹) (Set.Icc p q) :=
      continuousOn_const.mul (ContinuousOn.inv₀
        (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
        fun x hx h0 ↦ hne x hx (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)))
    refine (hK.add hc_inv.integrableOn_Icc).congr_fun ?_ measurableSet_Icc
    intro x _; simp [diagK2Rem_apply]
  have hL := hfar a₁ c le_rfl (hcd.trans hdb.le) hac.le fun x hx heq ↦ by
    have hx2 : x ≤ ξ₁ - ρ := hx.2
    linarith
  have hR := hfar d b₁ (hac.le.trans hcd) le_rfl hdb.le fun x hx heq ↦ by
    have hx1 : ξ₁ + ρ ≤ x := hx.1
    linarith
  have hMid : IntegrableOn (diagK2Rem γ ξ₁) (Set.Icc c d) := by
    set C0 := (2 * Real.pi)⁻¹ * (C + (1 + M) * C)
    have hC0_nn : 0 ≤ C0 :=
      mul_nonneg (by positivity)
        (add_nonneg hC_nn (mul_nonneg (add_nonneg zero_le_one (le_max_right _ _)) hC_nn))
    have hdom : IntegrableOn (fun x ↦ C0 * |x - ξ₁| ^ (α - 1)) (Set.Ioo c d) :=
      IntegrableOn.mono_set ((integrableOn_rpow_abs_sub (ξ₁ := ξ₁) hcd hα).const_mul C0)
        Set.Ioo_subset_Icc_self
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    refine hdom.mono' ?_ ?_
    · have hc_diff : ContinuousOn (diagK2Rem γ ξ₁) (Set.Ioo c d \ {ξ₁}) := by
        have hmap : ContinuousOn (fun x : ℝ ↦ (⟨x, γ x⟩ : ℂ)) (Set.Ioo c d \ {ξ₁}) :=
          Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
            (continuousOn_id.prodMk (hγ_cont.mono
              (Set.sdiff_subset.trans (Set.Ioo_subset_Icc_self.trans
                (Set.Icc_subset_Icc hac.le hdb.le)))))
        have hK : ContinuousOn (fun x ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x) (Set.Ioo c d \ {ξ₁}) := by
          have heq : (fun x ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x) = fun x ↦
              fundamentalKernelDeriv2C (⟨x, γ x⟩ - ⟨ξ₁, γ ξ₁⟩) *
                (1 - Complex.I * ((deriv γ x : ℝ) : ℂ)) :=
            funext (graphK2Ker_apply γ ⟨ξ₁, γ ξ₁⟩)
          rw [heq]
          refine ((continuousOn_fundamentalKernelDeriv2C_sub ⟨ξ₁, γ ξ₁⟩).comp hmap
            fun x hx h0 ↦ hx.2 (by simpa using congrArg Complex.re h0)).mul
              (continuousOn_const.sub (continuousOn_const.mul
                (Complex.continuous_ofReal.comp_continuousOn
                  (hγ_d_cont.mono (Set.sdiff_subset.trans
                    (Set.Ioo_subset_Icc_self.trans hsub_cd))))))
        have hc_inv : ContinuousOn (fun x : ℝ ↦
            (2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x - ξ₁ : ℝ) : ℂ)⁻¹) (Set.Ioo c d \ {ξ₁}) :=
          continuousOn_const.mul (ContinuousOn.inv₀
            (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
            fun x hx h0 ↦ hx.2 (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0)))
        exact (hK.add hc_inv).congr fun x _ ↦ (diagK2Rem_apply γ ξ₁ x).symm
      have hae : (Set.Ioo c d \ {ξ₁} : Set ℝ) =ᵐ[volume] Set.Ioo c d := by
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton ξ₁)] with x hx
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa using hx⟩⟩
      rw [Measure.restrict_congr_set hae.symm]
      exact hc_diff.aestronglyMeasurable (measurableSet_Ioo.diff (measurableSet_singleton ξ₁))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))] with x hx hne
      simpa only [Real.norm_of_nonneg (mul_nonneg hC0_nn
        (Real.rpow_nonneg (abs_nonneg _) _))] using
        norm_diagK2Rem_le hac hdb hC_nn hα hγ_diff hC hM hξ_cd (Set.Ioo_subset_Icc_self hx)
          (by simpa using hne)
  have hun : Set.Icc a₁ b₁ = Set.Icc a₁ c ∪ Set.Icc c d ∪ Set.Icc d b₁ := by
    ext x; simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · intro hx
      rcases le_or_gt x c with h1 | h1
      · exact Or.inl (Or.inl ⟨hx.1, h1⟩)
      · rcases le_or_gt x d with h2 | h2
        · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
        · exact Or.inr ⟨h2.le, hx.2⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
        exact ⟨by linarith, by linarith⟩
  rw [hun]
  exact (hL.union hMid).union hR

/-- Pointwise continuity of `ξ₁ ↦ diagK2Rem γ ξ₁ x₁` away from the diagonal `x₁ = ξ₀`. -/
theorem continuousAt_diagK2Rem {γ : ℝ → ℝ} {a₁ b₁ ξ₀ x₁ : ℝ}
    (hξ₀ : ξ₀ ∈ Set.Ioo a₁ b₁) (hγ_cont : ContinuousOn γ (Set.Icc a₁ b₁))
    (hx_ne : x₁ ≠ ξ₀) :
    ContinuousAt (fun ξ₁ ↦ diagK2Rem γ ξ₁ x₁) ξ₀ := by
  have hγ_at : ContinuousAt γ ξ₀ :=
    hγ_cont.continuousAt (Icc_mem_nhds hξ₀.1 hξ₀.2)
  have hpt : ContinuousAt (fun ξ₁ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₁, γ ξ₁⟩) ξ₀ :=
    continuousAt_const.sub (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      (continuousAt_id.prodMk hγ_at))
  have hne0 : (⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₀, γ ξ₀⟩ ≠ 0 := fun h0 ↦
    hx_ne (sub_eq_zero.mp (by simpa using congrArg Complex.re h0))
  have hK0 : ContinuousAt (fun z : ℂ ↦ fundamentalKernelDeriv2C z)
      ((⟨x₁, γ x₁⟩ : ℂ) - ⟨ξ₀, γ ξ₀⟩) := by
    simpa only [sub_zero] using
      (continuousOn_fundamentalKernelDeriv2C_sub 0 _ hne0).continuousAt (isOpen_ne.mem_nhds hne0)
  have hK : ContinuousAt (fun ξ₁ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁) ξ₀ := by
    have heq : (fun ξ₁ ↦ graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁) = fun ξ₁ ↦
        fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁⟩) *
          (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)) :=
      funext fun ξ₁ ↦ graphK2Ker_apply γ ⟨ξ₁, γ ξ₁⟩ x₁
    rw [heq]
    exact (hK0.comp_of_eq hpt rfl).mul continuousAt_const
  have hinv : ContinuousAt (fun ξ₁ : ℝ ↦
      (2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) ξ₀ :=
    continuousAt_const.mul (ContinuousAt.inv₀
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub continuousAt_id))
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx_ne)))
  have hsum : (fun ξ₁ ↦ diagK2Rem γ ξ₁ x₁) = fun ξ₁ ↦
      graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁ +
        (2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ :=
    funext fun ξ₁ ↦ diagK2Rem_apply γ ξ₁ x₁
  rw [hsum]
  exact hK.add hinv

/-! ### Finite-interval Cauchy principal value for Lipschitz/`C¹` data -/

/-- Existence and formula for the Cauchy principal value of `(Icc a₁ b₁).indicator (g · / (· - ξ₁))`
when `g` is continuous on `[a₁, b₁]` and locally Lipschitz near `ξ₁ ∈ (a₁, b₁)`. -/
theorem hasCauchyPV_indicator_div_sub_of_lipschitz {g : ℝ → ℂ} {a₁ b₁ ξ₁ ρ : ℝ}
    (hρ : 0 < ρ) (ha : a₁ ≤ ξ₁ - ρ) (hb : ξ₁ + ρ ≤ b₁)
    (hg_cont : ContinuousOn g (Set.Icc a₁ b₁))
    (hg_lip : ∃ M : ℝ, ∀ x ∈ Set.Icc (ξ₁ - ρ) (ξ₁ + ρ), ‖g x - g ξ₁‖ ≤ M * |x - ξ₁|) :
    HasCauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      ((∫ x₁ in a₁..(ξ₁ - ρ), g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) +
        (∫ x₁ in (ξ₁ - ρ)..(ξ₁ + ρ), (g x₁ - g ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) +
        ∫ x₁ in (ξ₁ + ρ)..b₁, g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) := by
  let f : ℝ → ℂ := fun x₁ ↦ g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)
  have hsub_mid : Set.Icc (ξ₁ - ρ) (ξ₁ + ρ) ⊆ Set.Icc a₁ b₁ := Set.Icc_subset_Icc ha hb
  have hmeas_mid : AEStronglyMeasurable g (volume.restrict (Set.Icc (ξ₁ - ρ) (ξ₁ + ρ))) :=
    (hg_cont.mono hsub_mid).aestronglyMeasurable measurableSet_Icc
  obtain ⟨M, hM⟩ := hg_lip
  have hM_mod : ∀ t ∈ Set.Icc (-ρ) ρ, ‖g (ξ₁ + t) - g ξ₁‖ ≤ M * |t| ^ (1 : ℝ) := fun t ht ↦ by
    have hmem : ξ₁ + t ∈ Set.Icc (ξ₁ - ρ) (ξ₁ + ρ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [add_sub_cancel_left, Real.rpow_one] using hM (ξ₁ + t) hmem
  have hpv_mid : HasCauchyPV ((Set.Icc (ξ₁ - ρ) (ξ₁ + ρ)).indicator f) ξ₁
      (∫ x₁ in (ξ₁ - ρ)..(ξ₁ + ρ), (g x₁ - g ξ₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) := by
    simpa only [f, Complex.ofReal_sub] using
      hasCauchyPV_div_sub_of_holder (b := 1) hρ one_pos hmeas_mid hM_mod
  have hc_L : ContinuousOn f (Set.Icc a₁ (ξ₁ - ρ)) :=
    (hg_cont.mono (Set.Icc_subset_Icc le_rfl (by linarith))).div
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
      fun x₁ hx₁ h0 ↦ by
        have hre : x₁ - ξ₁ = 0 := Complex.ofReal_eq_zero.mp h0
        linarith [hx₁.2, hρ]
  have hc_R : ContinuousOn f (Set.Icc (ξ₁ + ρ) b₁) :=
    (hg_cont.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).div
      (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
      fun x₁ hx₁ h0 ↦ by
        have hre : x₁ - ξ₁ = 0 := Complex.ofReal_eq_zero.mp h0
        linarith [hx₁.1, hρ]
  have hi_L : Integrable ((Set.Ico a₁ (ξ₁ - ρ)).indicator f) :=
    (hc_L.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have hi_R : Integrable ((Set.Ioc (ξ₁ + ρ) b₁).indicator f) :=
    (hc_R.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hpv_L : HasCauchyPV ((Set.Ico a₁ (ξ₁ - ρ)).indicator f) ξ₁
      (∫ x₁ in a₁..(ξ₁ - ρ), f x₁) := by
    have h := HasCauchyPV.of_integrable hi_L ξ₁
    rwa [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha] at h
  have hpv_R : HasCauchyPV ((Set.Ioc (ξ₁ + ρ) b₁).indicator f) ξ₁
      (∫ x₁ in (ξ₁ + ρ)..b₁, f x₁) := by
    have h := HasCauchyPV.of_integrable hi_R ξ₁
    rwa [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hb] at h
  have hint_mid : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IntegrableOn ((Set.Icc (ξ₁ - ρ) (ξ₁ + ρ)).indicator f) {x₁ : ℝ | η < |ξ₁ - x₁|} := by
    obtain ⟨xg, _, hxg⟩ := isCompact_Icc.exists_isMaxOn
      ⟨ξ₁ - ρ, Set.left_mem_Icc.mpr (by linarith)⟩ (hg_cont.mono hsub_mid).norm
    set Mg := max ‖g xg‖ 0
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet]
    set A := Set.Icc (ξ₁ - ρ) (ξ₁ + ρ) ∩ {x₁ : ℝ | η < |ξ₁ - x₁|}
    have hfin : IsFiniteMeasure (volume.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top⟩
    have hmeasA : AEStronglyMeasurable f (volume.restrict A) := by
      have hm_g : AEStronglyMeasurable g (volume.restrict A) :=
        hmeas_mid.mono_measure (Measure.restrict_mono_set volume Set.inter_subset_left)
      have hm_d_inv : AEStronglyMeasurable (fun x₁ : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹)
          (volume.restrict A) :=
        (Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const)).measurable.inv.aestronglyMeasurable
      have hmul := hm_g.mul hm_d_inv
      refine hmul.congr (.of_forall fun x₁ ↦ ?_)
      simp [f, div_eq_mul_inv]
    refine Integrable.of_bound hmeasA (Mg / η) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.inter
      (isOpen_lt continuous_const (continuous_abs.comp
        (continuous_const.sub continuous_id))).measurableSet)] with x₁ hx₁
    have hx_Icc : x₁ ∈ Set.Icc (ξ₁ - ρ) (ξ₁ + ρ) := hx₁.1
    have hx_gt : η < |ξ₁ - x₁| := hx₁.2
    have hgx : ‖g x₁‖ ≤ Mg := (isMaxOn_iff.mp hxg x₁ hx_Icc).trans (le_max_left _ _)
    have hden : η ≤ |x₁ - ξ₁| := by rw [abs_sub_comm]; exact hx_gt.le
    rw [show ‖f x₁‖ = ‖g x₁‖ / |x₁ - ξ₁| by
      simp only [f, norm_div, Complex.norm_real, Real.norm_eq_abs]]
    exact div_le_div₀ (le_max_right _ _) hgx hη hden
  have hint_L : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IntegrableOn ((Set.Ico a₁ (ξ₁ - ρ)).indicator f) {x₁ : ℝ | η < |ξ₁ - x₁|} :=
    Eventually.of_forall fun _ ↦ hi_L.integrableOn
  have hint_R : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IntegrableOn ((Set.Ioc (ξ₁ + ρ) b₁).indicator f) {x₁ : ℝ | η < |ξ₁ - x₁|} :=
    Eventually.of_forall fun _ ↦ hi_R.integrableOn
  have hint_LR : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun x₁ ↦ ((Set.Ico a₁ (ξ₁ - ρ)).indicator f x₁ +
        (Set.Icc (ξ₁ - ρ) (ξ₁ + ρ)).indicator f x₁)) {x₁ : ℝ | η < |ξ₁ - x₁|} := by
    filter_upwards [hint_L, hint_mid] with η h1 h2
    exact h1.add h2
  have hpv_sum := ((hpv_L.add hpv_mid hint_L hint_mid).add hpv_R hint_LR hint_R)
  have hsplit_eq : (fun x₁ : ℝ ↦ ((Set.Ico a₁ (ξ₁ - ρ)).indicator f x₁ +
        (Set.Icc (ξ₁ - ρ) (ξ₁ + ρ)).indicator f x₁) +
        (Set.Ioc (ξ₁ + ρ) b₁).indicator f x₁) = (Set.Icc a₁ b₁).indicator f := by
    ext x₁
    by_cases h1 : x₁ < ξ₁ - ρ
    · by_cases ha1 : a₁ ≤ x₁
      · have hm1 : x₁ ∈ Set.Ico a₁ (ξ₁ - ρ) := ⟨ha1, h1⟩
        have hm2 : x₁ ∉ Set.Icc (ξ₁ - ρ) (ξ₁ + ρ) := fun h ↦ by linarith [h.1]
        have hm3 : x₁ ∉ Set.Ioc (ξ₁ + ρ) b₁ := fun h ↦ by linarith [h.1, hρ]
        have hm0 : x₁ ∈ Set.Icc a₁ b₁ := ⟨ha1, by linarith⟩
        simp [hm1, hm2, hm3, hm0]
      · have hm1 : x₁ ∉ Set.Ico a₁ (ξ₁ - ρ) := fun h ↦ ha1 h.1
        have hm2 : x₁ ∉ Set.Icc (ξ₁ - ρ) (ξ₁ + ρ) := fun h ↦ ha1 (ha.trans h.1)
        have hm3 : x₁ ∉ Set.Ioc (ξ₁ + ρ) b₁ := fun h ↦ ha1 (by linarith [h.1])
        have hm0 : x₁ ∉ Set.Icc a₁ b₁ := fun h ↦ ha1 h.1
        simp [hm1, hm2, hm3, hm0]
    · have hge1 : ξ₁ - ρ ≤ x₁ := not_lt.mp h1
      by_cases h2 : x₁ ≤ ξ₁ + ρ
      · have hm1 : x₁ ∉ Set.Ico a₁ (ξ₁ - ρ) := fun h ↦ by linarith [h.2]
        have hm2 : x₁ ∈ Set.Icc (ξ₁ - ρ) (ξ₁ + ρ) := ⟨hge1, h2⟩
        have hm3 : x₁ ∉ Set.Ioc (ξ₁ + ρ) b₁ := fun h ↦ by linarith [h.1]
        have hm0 : x₁ ∈ Set.Icc a₁ b₁ := ⟨ha.trans hge1, h2.trans hb⟩
        simp [hm1, hm2, hm3, hm0]
      · have hgt2 : ξ₁ + ρ < x₁ := not_le.mp h2
        by_cases hb1 : x₁ ≤ b₁
        · have hm1 : x₁ ∉ Set.Ico a₁ (ξ₁ - ρ) := fun h ↦ by linarith [h.2, hρ]
          have hm2 : x₁ ∉ Set.Icc (ξ₁ - ρ) (ξ₁ + ρ) := fun h ↦ by linarith [h.2]
          have hm3 : x₁ ∈ Set.Ioc (ξ₁ + ρ) b₁ := ⟨hgt2, hb1⟩
          have hm0 : x₁ ∈ Set.Icc a₁ b₁ := ⟨by linarith, hb1⟩
          simp [hm1, hm2, hm3, hm0]
        · have hm1 : x₁ ∉ Set.Ico a₁ (ξ₁ - ρ) := fun h ↦ by linarith [h.2, hρ]
          have hm2 : x₁ ∉ Set.Icc (ξ₁ - ρ) (ξ₁ + ρ) := fun h ↦ by linarith [h.2]
          have hm3 : x₁ ∉ Set.Ioc (ξ₁ + ρ) b₁ := fun h ↦ hb1 h.2
          have hm0 : x₁ ∉ Set.Icc a₁ b₁ := fun h ↦ hb1 h.2
          simp [hm1, hm2, hm3, hm0]
  rw [hsplit_eq] at hpv_sum
  exact hpv_sum

/-- A `C¹` function on a nontrivial closed interval `[a, b]` is globally Lipschitz on `[a, b]`. -/
theorem lipschitzOn_Icc_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {a b : ℝ} (hab : a < b) (hφ : ContDiffOn ℝ 1 φ (Set.Icc a b)) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖φ x - φ y‖ ≤ M * |x - y| := by
  have hcont : ContinuousOn (fderivWithin ℝ φ (Set.Icc a b)) (Set.Icc a b) :=
    hφ.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl
  obtain ⟨zM, _, hzM⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, Set.left_mem_Icc.mpr hab.le⟩ hcont.norm
  set M := max ‖fderivWithin ℝ φ (Set.Icc a b) zM‖ 0
  refine ⟨M, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  have hbd : ∀ z ∈ Set.Icc a b, ‖fderivWithin ℝ φ (Set.Icc a b) z‖ ≤ M := fun z hz ↦
    (isMaxOn_iff.mp hzM z hz).trans (le_max_left _ _)
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_fderivWithin_le
    (hφ.differentiableOn one_ne_zero) hbd hy hx
  simpa only [Real.norm_eq_abs] using hmv

private lemma indicator_global_lipschitz {φ : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hφ_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖φ x - φ y‖ ≤ M * |x - y|)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∀ x y : ℝ, ‖(Set.Icc a b).indicator φ x - (Set.Icc a b).indicator φ y‖ ≤ M * |x - y| := by
  have haux : ∀ x ∈ Set.Icc a b, ∀ y : ℝ, y ∉ Set.Icc a b → ‖φ x‖ ≤ M * |x - y| := by
    intro x hx y hy
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with hya | hby
    · have h1 := hφ_lip x hx a (Set.left_mem_Icc.mpr hab)
      rw [hφa, sub_zero] at h1
      have hle : |x - a| ≤ |x - y| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (by linarith [hx.1])]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hle hM)
    · have h1 := hφ_lip x hx b (Set.right_mem_Icc.mpr hab)
      rw [hφb, sub_zero] at h1
      have hle : |x - b| ≤ |x - y| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (by linarith [hx.2])]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hle hM)
  intro x y
  by_cases hx : x ∈ Set.Icc a b <;> by_cases hy : y ∈ Set.Icc a b
  · simpa [hx, hy] using hφ_lip x hx y hy
  · simpa [hx, hy] using haux x hx y hy
  · simpa [hx, hy, norm_sub_rev, abs_sub_comm] using haux y hy x hx
  · simp [hx, hy, mul_nonneg hM (abs_nonneg _)]

/-- For Lipschitz boundary data `φ` on `[a, b]` vanishing at `a` and `b`, the Cauchy principal
value of `(Icc a b).indicator (φ · / (· - ξ₁))` exists at every `ξ₁ ∈ [a, b]` and equals the
regularized integral over `(-R, R)` of the globally Lipschitz zero-extension. -/
theorem hasCauchyPV_indicator_div_sub_of_boundary_lipschitz {φ : ℝ → ℂ} {a b M ξ₁ : ℝ}
    (hab : a < b) (hM : 0 ≤ M) (hξ₁ : ξ₁ ∈ Set.Icc a b)
    (hφ_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖φ x - φ y‖ ≤ M * |x - y|)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    HasCauchyPV ((Set.Icc a b).indicator fun x₁ : ℝ ↦ φ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (∫ t in (-(b - a + 1))..(b - a + 1),
        ((Set.Icc a b).indicator φ (ξ₁ + t) - (Set.Icc a b).indicator φ ξ₁) / (t : ℂ)) := by
  let φext : ℝ → ℂ := (Set.Icc a b).indicator φ
  have hglip := indicator_global_lipschitz hab.le hM hφ_lip hφa hφb
  have hcont_ext : Continuous φext := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    have hle := hglip y x
    have hlt : |y - x| < ε / (M + 1) := by simpa [Real.dist_eq] using hy
    calc dist (φext y) (φext x) = ‖φext y - φext x‖ := dist_eq_norm _ _
      _ ≤ M * |y - x| := hle
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hlt.le hM
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  set R : ℝ := b - a + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hsub_R : Set.Icc a b ⊆ Set.Icc (ξ₁ - R) (ξ₁ + R) := fun x hx ↦
    ⟨by dsimp [R]; linarith [hx.1, hξ₁.2], by dsimp [R]; linarith [hx.2, hξ₁.1]⟩
  have hind_eq : ((Set.Icc a b).indicator fun x₁ : ℝ ↦ φ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) =
      (Set.Icc (ξ₁ - R) (ξ₁ + R)).indicator fun x₁ : ℝ ↦ φext x₁ / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    ext x₁
    by_cases hx : x₁ ∈ Set.Icc a b
    · have hxR := hsub_R hx
      simp [φext, hx, hxR]
    · by_cases hxR : x₁ ∈ Set.Icc (ξ₁ - R) (ξ₁ + R)
      · simp [φext, hx, hxR]
      · simp [φext, hx, hxR]
  have hpv := hasCauchyPV_div_sub_of_holder (a := φext) (lam := ξ₁) (ρ := R) (C := M) (b := 1)
    hR one_pos hcont_ext.aestronglyMeasurable.restrict fun t _ ↦ by
      simpa [Real.rpow_one] using hglip (ξ₁ + t) ξ₁
  have hpv' : HasCauchyPV ((Set.Icc (ξ₁ - R) (ξ₁ + R)).indicator
        fun x₁ : ℝ ↦ φext x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (∫ τ in (ξ₁ - R)..(ξ₁ + R), (φext τ - φext ξ₁) / ((τ : ℂ) - ξ₁)) := by
    simpa only [Complex.ofReal_sub] using hpv
  rw [← hind_eq] at hpv'
  have hint_eq : (∫ τ in (ξ₁ - R)..(ξ₁ + R), (φext τ - φext ξ₁) / ((τ : ℂ) - ξ₁)) =
      ∫ t in (-R)..R, (φext (ξ₁ + t) - φext ξ₁) / (t : ℂ) := by
    have h1 := intervalIntegral.integral_comp_add_left
      (fun τ : ℝ ↦ (φext τ - φext ξ₁) / ((τ : ℂ) - ξ₁)) ξ₁ (a := -R) (b := R)
    rw [show ξ₁ + -R = ξ₁ - R by ring, show ξ₁ + R = ξ₁ + R by rfl] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [add_sub_cancel_left]
  rwa [hint_eq] at hpv'

/-- **Closed-interval continuity of the Hilbert transform** (`Theorem 3`): if `φ` is Lipschitz on
`[a, b]` and vanishes at both endpoints `a, b`, then
`ξ₁ ↦ cauchyPV ((Icc a b).indicator (φ · / (· - ξ₁))) ξ₁` is continuous on the entire closed
interval `Set.Icc a b` (including endpoints). -/
theorem phi_hilbert_continuousOn_Icc {φ : ℝ → ℂ} {a b M : ℝ}
    (hab : a < b) (hM : 0 ≤ M)
    (hφ_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ‖φ x - φ y‖ ≤ M * |x - y|)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ContinuousOn (fun ξ₁ : ℝ ↦
      cauchyPV ((Set.Icc a b).indicator fun x₁ : ℝ ↦ φ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁)
      (Set.Icc a b) := by
  let φext : ℝ → ℂ := (Set.Icc a b).indicator φ
  have hglip := indicator_global_lipschitz hab.le hM hφ_lip hφa hφb
  have hcont_ext : Continuous φext := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    have hlt : |y - x| < ε / (M + 1) := by simpa [Real.dist_eq] using hy
    calc dist (φext y) (φext x) = ‖φext y - φext x‖ := dist_eq_norm _ _
      _ ≤ M * |y - x| := hglip y x
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hlt.le hM
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  set R : ℝ := b - a + 1
  have hR : 0 < R := by dsimp [R]; linarith
  let F : ℝ → ℝ → ℂ := fun ξ₁ t ↦ (φext (ξ₁ + t) - φext ξ₁) / (t : ℂ)
  have hF_cont : Continuous (fun ξ₁ : ℝ ↦ ∫ t in (-R)..R, F ξ₁ t) := by
    refine intervalIntegral.continuous_of_dominated_interval
      (F := F) (bound := fun _ ↦ M) (a := -R) (b := R) ?_ ?_
      intervalIntegrable_const ?_
    · intro ξ₁
      have hm1 : Measurable (fun t : ℝ ↦ φext (ξ₁ + t) - φext ξ₁) :=
        ((hcont_ext.comp (continuous_const.add continuous_id)).sub continuous_const).measurable
      exact (hm1.div Complex.continuous_ofReal.measurable).aestronglyMeasurable
    · intro ξ₁
      filter_upwards with t _
      by_cases ht0 : t = 0
      · subst ht0; simp [F, hM]
      · have hle := hglip (ξ₁ + t) ξ₁
        rw [add_sub_cancel_left] at hle
        rw [show ‖F ξ₁ t‖ = ‖φext (ξ₁ + t) - φext ξ₁‖ / |t| by
          simp [F, Complex.norm_real, Real.norm_eq_abs]]
        exact (div_le_div_of_nonneg_right hle (abs_pos.mpr ht0).le).trans_eq
          (mul_div_cancel_right₀ M (abs_pos.mpr ht0).ne')
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht _
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using ht)
      exact ((hcont_ext.comp (continuous_id.add continuous_const)).sub hcont_ext).div_const _
  refine hF_cont.continuousOn.congr fun ξ₁ hξ₁ ↦ ?_
  exact (hasCauchyPV_indicator_div_sub_of_boundary_lipschitz hab hM hξ₁ hφ_lip hφa hφb).cauchyPV_eq

/-! ### Automatic local Lipschitz regularity of classical composite traces -/

private lemma lipschitzOn_graph_trace_aux {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
      ‖u (⟨x, if s = 1 then D.γ₁ x else D.γ₂ x⟩ : ℂ) -
        u (⟨y, if s = 1 then D.γ₁ y else D.γ₂ y⟩ : ℂ)‖ ≤ M * |x - y| := by
  rcases lt_or_ge d c with hdc | hcd
  · exact ⟨0, le_rfl, fun x hx ↦ False.elim (by linarith [hx.1, hx.2, hdc])⟩
  have hsub_Ioo : Set.Icc c d ⊆ Set.Ioo D.a₁ D.b₁ := fun t ht ↦
    ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hsub_Icc : Set.Icc c d ⊆ Set.Icc D.a₁ D.b₁ :=
    hsub_Ioo.trans Set.Ioo_subset_Icc_self
  let γ : ℝ → ℝ := if s = 1 then D.γ₁ else D.γ₂
  have hγ_diff : ∀ t ∈ Set.Ioo D.a₁ D.b₁, DifferentiableAt ℝ γ t := by
    rcases hs with rfl | rfl
    · simpa [γ] using D.differentiable_lower
    · simp only [γ, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      exact D.differentiable_upper
  have hγ_d_cont : ContinuousOn (deriv γ) (Set.Ioo D.a₁ D.b₁) := by
    refine continuousOn_deriv_of_holder hD.1 fun c' d' hc' hd' ↦ ?_
    obtain ⟨C, hC_nn, hC1, hC2⟩ := hD.2.2.2 c' d' hc' hd'
    rcases hs with rfl | rfl
    · exact ⟨C, hC_nn, by simpa [γ] using hC1⟩
    · refine ⟨C, hC_nn, ?_⟩
      simpa [γ, show (-1 : ℝ) ≠ 1 by norm_num] using hC2
  obtain ⟨zg, _, hzg⟩ := isCompact_Icc.exists_isMaxOn ⟨c, Set.left_mem_Icc.mpr hcd⟩
    (hγ_d_cont.mono hsub_Ioo).norm
  set Mg : ℝ := max |deriv γ zg| 0
  have hMg : ∀ t ∈ Set.Icc c d, |deriv γ t| ≤ Mg := fun t ht ↦
    (isMaxOn_iff.mp hzg t ht).trans (le_max_left _ _)
  let x0 : ℂ := ⟨c, D.γ₁ c⟩
  have hx0 : x0 ∈ D.region := D.lowerGraph_mem_region (hsub_Icc (Set.left_mem_Icc.mpr hcd))
  obtain ⟨z1, _, hz1⟩ := D.isCompact_region.exists_isMaxOn ⟨x0, hx0⟩ hu.2.2.1.norm
  obtain ⟨z2, _, hz2⟩ := D.isCompact_region.exists_isMaxOn ⟨x0, hx0⟩ hu.2.2.2.1.norm
  set M1 : ℝ := max ‖derivX1 u z1‖ 0
  set M2 : ℝ := max ‖derivX2 u z2‖ 0
  have hM1 : ∀ z ∈ D.region, ‖derivX1 u z‖ ≤ M1 := fun z hz ↦
    (isMaxOn_iff.mp hz1 z hz).trans (le_max_left _ _)
  have hM2 : ∀ z ∈ D.region, ‖derivX2 u z‖ ≤ M2 := fun z hz ↦
    (isMaxOn_iff.mp hz2 z hz).trans (le_max_left _ _)
  have hgap_cont : ContinuousOn (fun t : ℝ ↦ D.γ₂ t - D.γ₁ t) (Set.Icc c d) :=
    (D.continuous_upper.mono hsub_Icc).sub (D.continuous_lower.mono hsub_Icc)
  obtain ⟨zm, hzm_mem, hzm⟩ := isCompact_Icc.exists_isMinOn ⟨c, Set.left_mem_Icc.mpr hcd⟩ hgap_cont
  set gap : ℝ := D.γ₂ zm - D.γ₁ zm
  have hgap_pos : 0 < gap := sub_pos.mpr (D.lower_lt_upper zm (hsub_Ioo hzm_mem))
  set L : ℝ := M1 + Mg * M2
  have hL_nn : 0 ≤ L :=
    add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  refine ⟨L, hL_nn, fun x hx y hy ↦ ?_⟩
  have hshift_lip : ∀ δ : ℝ, 0 < δ → δ < gap →
      ‖u ⟨x, γ x + s * δ⟩ - u ⟨y, γ y + s * δ⟩‖ ≤ L * |x - y| := by
    intro δ hδ0 hδg
    let σ : ℝ → ℂ := fun t ↦ ⟨t, γ t + s * δ⟩
    have hσ_mem : ∀ t ∈ Set.Icc c d, σ t ∈ D.interiorRegion := fun t ht ↦ by
      rw [VerticalConvexDomain.mem_interiorRegion_iff]
      have hgap_t : gap ≤ D.γ₂ t - D.γ₁ t := isMinOn_iff.mp hzm t ht
      refine ⟨hsub_Ioo ht, ?_⟩
      rcases hs with rfl | rfl
      · simp only [γ, ↓reduceIte, one_mul, σ]
        exact ⟨by linarith, by linarith⟩
      · simp only [γ, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul, σ]
        exact ⟨by linarith, by linarith⟩
    have hσ_hasDeriv : ∀ t ∈ Set.Icc c d,
        HasDerivAt σ ((1 : ℂ) + ((deriv γ t : ℝ) : ℂ) * Complex.I) t := fun t ht ↦ by
      have hre : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have him : HasDerivAt (fun τ : ℝ ↦ ((γ τ + s * δ : ℝ) : ℂ) * Complex.I)
          (((deriv γ t : ℝ) : ℂ) * Complex.I) t := by
        have hγt := (hγ_diff t (hsub_Ioo ht)).hasDerivAt.add_const (s * δ)
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hγt).mul_const Complex.I
      refine (hre.add him).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
      apply Complex.ext <;> simp [σ]
    have hu_hasDeriv : ∀ t ∈ Set.Icc c d,
        HasDerivAt (fun τ : ℝ ↦ u (σ τ))
          (derivX1 u (σ t) + ((deriv γ t : ℝ) : ℂ) * derivX2 u (σ t)) t := fun t ht ↦ by
      have hu_at : DifferentiableAt ℝ u (σ t) :=
        (hu.1.contDiffAt (D.isOpen_interiorRegion.mem_nhds (hσ_mem t ht))).differentiableAt
          (by norm_num)
      have hfd := hu_at.hasFDerivAt.comp_hasDerivAt t (hσ_hasDeriv t ht)
      refine hfd.congr_deriv ?_
      have hadd := (fderiv ℝ u (σ t)).map_add (1 : ℂ) (((deriv γ t : ℝ) : ℂ) * Complex.I)
      have hsmul : (fderiv ℝ u (σ t)) (((deriv γ t : ℝ) : ℂ) * Complex.I) =
          (deriv γ t) • (fderiv ℝ u (σ t)) Complex.I := by
        rw [show ((deriv γ t : ℝ) : ℂ) * Complex.I = (deriv γ t) • Complex.I by
          rw [Complex.real_smul]]
        exact (fderiv ℝ u (σ t)).map_smul (deriv γ t) Complex.I
      rw [hadd, hsmul, Complex.real_smul, ← derivX1_apply, ← derivX2_apply]
    have hdiff_on : DifferentiableOn ℝ (fun τ : ℝ ↦ u (σ τ)) (Set.Icc c d) := fun t ht ↦
      (hu_hasDeriv t ht).differentiableAt.differentiableWithinAt
    have hbd_deriv : ∀ a b : ℝ, a ≤ b → a ∈ Set.Icc c d → b ∈ Set.Icc c d →
        ‖u (σ b) - u (σ a)‖ ≤ L * (b - a) := fun a b hab ha hb ↦ by
      have hsub_ab : Set.Icc a b ⊆ Set.Icc c d := Set.Icc_subset_Icc ha.1 hb.2
      exact norm_image_sub_le_of_norm_deriv_le_segment (hdiff_on.mono hsub_ab)
        (fun t ht ↦ by
          have ht_cd : t ∈ Set.Icc c d := hsub_ab (Set.Ico_subset_Icc_self ht)
          rw [(hu_hasDeriv t ht_cd).differentiableAt.derivWithin
            (uniqueDiffOn_Icc (lt_of_le_of_lt ht.1 ht.2) _ (Set.Ico_subset_Icc_self ht)),
            (hu_hasDeriv t ht_cd).deriv]
          have hσ_reg : σ t ∈ D.region := interior_subset (hσ_mem t ht_cd)
          have hn1 := hM1 (σ t) hσ_reg
          have hn2 := hM2 (σ t) hσ_reg
          have hng := hMg t ht_cd
          calc ‖derivX1 u (σ t) + ((deriv γ t : ℝ) : ℂ) * derivX2 u (σ t)‖
              ≤ ‖derivX1 u (σ t)‖ + ‖((deriv γ t : ℝ) : ℂ)‖ * ‖derivX2 u (σ t)‖ :=
                (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
            _ ≤ M1 + Mg * M2 := by
                rw [Complex.norm_real, Real.norm_eq_abs]
                exact add_le_add hn1 (mul_le_mul hng hn2 (norm_nonneg _) (le_max_right _ _)))
        b (Set.right_mem_Icc.mpr hab)
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev (u (σ x)), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hbd_deriv x y hxy hx hy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hbd_deriv y x hyx hy hx
  have htend_pt : ∀ t ∈ Set.Icc c d,
      Tendsto (fun δ : ℝ ↦ u ⟨t, γ t + s * δ⟩) (𝓝[>] 0) (𝓝 (u ⟨t, γ t⟩)) := by
    intro t ht
    have hgap_t : gap ≤ D.γ₂ t - D.γ₁ t := isMinOn_iff.mp hzm t ht
    have hmem_t : (⟨t, γ t⟩ : ℂ) ∈ D.region := by
      rcases hs with rfl | rfl
      · simpa [γ] using D.lowerGraph_mem_region (hsub_Icc ht)
      · simpa [γ, show (-1 : ℝ) ≠ 1 by norm_num] using D.upperGraph_mem_region (hsub_Icc ht)
    have hu_cw : ContinuousWithinAt u D.region ⟨t, γ t⟩ := hu.2.1 _ hmem_t
    have hmap_t : ContinuousAt (fun δ : ℝ ↦ (⟨t, γ t + s * δ⟩ : ℂ)) 0 :=
      Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
        (continuousAt_const.prodMk
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
    have hmem_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (⟨t, γ t + s * δ⟩ : ℂ) ∈ D.region := by
      filter_upwards [Ioo_mem_nhdsGT hgap_pos] with δ hδ
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      refine ⟨hsub_Icc ht, ?_⟩
      rcases hs with rfl | rfl
      · simp only [γ, ↓reduceIte, one_mul]; exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
      · simp only [γ, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul]
        exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    have hlim_map : Tendsto (fun δ : ℝ ↦ (⟨t, γ t + s * δ⟩ : ℂ)) (𝓝[>] 0)
        (𝓝[D.region] ⟨t, γ t⟩) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using hmap_t.tendsto.mono_left nhdsWithin_le_nhds, hmem_ev⟩
    exact hu_cw.tendsto.comp hlim_map
  have hlim_norm : Tendsto (fun δ : ℝ ↦ ‖u ⟨x, γ x + s * δ⟩ - u ⟨y, γ y + s * δ⟩‖)
      (𝓝[>] 0) (𝓝 ‖u ⟨x, γ x⟩ - u ⟨y, γ y⟩‖) :=
    ((htend_pt x hx).sub (htend_pt y hy)).norm
  have hres := le_of_tendsto hlim_norm (by
    filter_upwards [Ioo_mem_nhdsGT hgap_pos] with δ hδ
    exact hshift_lip δ hδ.1 hδ.2)
  dsimp only [γ] at hres
  by_cases hs1 : s = 1
  · simpa only [hs1, ↓reduceIte] using hres
  · simpa only [hs1, ↓reduceIte] using hres

/-- Automatic local Lipschitz regularity of the lower trace `x₁ ↦ u (D.lowerGraph x₁)` on any
compact interior subinterval `[c, d] ⊂ (D.a₁, D.b₁)` for every `IsCompositeSolution D u`. -/
theorem lipschitzOn_lowerGraph_trace {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
      ‖u (D.lowerGraph x) - u (D.lowerGraph y)‖ ≤ M * |x - y| := by
  simpa [VerticalConvexDomain.lowerGraph_apply] using
    lipschitzOn_graph_trace_aux hD hu hac hdb 1 (Or.inl rfl)

/-- Automatic local Lipschitz regularity of the upper trace `x₁ ↦ u (D.upperGraph x₁)` on any
compact interior subinterval `[c, d] ⊂ (D.a₁, D.b₁)` for every `IsCompositeSolution D u`. -/
theorem lipschitzOn_upperGraph_trace {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    ∃ M ≥ (0 : ℝ), ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d,
      ‖u (D.upperGraph x) - u (D.upperGraph y)‖ ≤ M * |x - y| := by
  simpa [VerticalConvexDomain.upperGraph_apply, show (-1 : ℝ) ≠ 1 by norm_num] using
    lipschitzOn_graph_trace_aux hD hu hac hdb (-1) (Or.inr rfl)

/-! ### Uniform logarithmic `L¹` bound and annulus principal-value estimates -/

private lemma integrableOn_abs_log_abs_Icc (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ |Real.log (|t|)|) (Set.Icc a b) := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ |Real.log (|t|)|) volume a b := by
    have hlog : IntervalIntegrable (fun t : ℝ ↦ |Real.log t|) volume a b :=
      (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).norm.congr_ae
        (by filter_upwards with t; simp [Real.norm_eq_abs])
    refine hlog.congr_ae ?_
    filter_upwards with t
    simp [Real.log_abs]
  rcases le_or_gt a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hi
  · rw [Set.Icc_eq_empty_of_lt hba]
    exact integrableOn_empty

/-- Uniform `[a₁, b₁]` integrability and `η ∈ [a₁, b₁]`-uniform `L¹` bound for
`x₁ ↦ |Real.log (|η - x₁|)|`. -/
theorem abs_log_integral_uniform_bound (a₁ b₁ : ℝ) :
    (∀ η : ℝ, IntegrableOn (fun x₁ : ℝ ↦ |Real.log (|η - x₁|)|) (Set.Icc a₁ b₁)) ∧
      ∃ B ≥ (0 : ℝ), ∀ η ∈ Set.Icc a₁ b₁,
        ∫ x₁ in Set.Icc a₁ b₁, |Real.log (|η - x₁|)| ≤ B := by
  let L : ℝ := b₁ - a₁
  have hint_all : ∀ η : ℝ,
      IntegrableOn (fun x₁ : ℝ ↦ |Real.log (|η - x₁|)|) (Set.Icc a₁ b₁) := by
    intro η
    have hmap : MeasurePreserving (fun x₁ : ℝ ↦ x₁ - η) volume volume :=
      measurePreserving_sub_right volume η
    have hpre : (fun x₁ : ℝ ↦ x₁ - η) ⁻¹' Set.Icc (a₁ - η) (b₁ - η) = Set.Icc a₁ b₁ := by
      ext x₁; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;>
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hb := (hmap.integrableOn_comp_preimage (Homeomorph.subRight η).measurableEmbedding
      (s := Set.Icc (a₁ - η) (b₁ - η))).2 (integrableOn_abs_log_abs_Icc (a₁ - η) (b₁ - η))
    rw [hpre] at hb
    refine hb.congr_fun ?_ measurableSet_Icc
    intro x₁ _; simp [abs_sub_comm η x₁]
  refine ⟨hint_all, ∫ t in Set.Icc (-L) L, |Real.log (|t|)|,
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _, fun η hη ↦ ?_⟩
  have hmap : MeasurePreserving (fun t : ℝ ↦ t + η) volume volume :=
    measurePreserving_add_right volume η
  have himg : (fun t : ℝ ↦ t + η) '' Set.Icc (a₁ - η) (b₁ - η) = Set.Icc a₁ b₁ := by
    ext x₁; simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun hx ↦ ⟨x₁ - η, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩⟩
  have heq : ∫ x₁ in Set.Icc a₁ b₁, |Real.log (|η - x₁|)| =
      ∫ t in Set.Icc (a₁ - η) (b₁ - η), |Real.log (|t|)| := by
    rw [← himg, hmap.setIntegral_image_emb (Homeomorph.addRight η).measurableEmbedding]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [show η - (t + η) = -t by ring, abs_neg]
  rw [heq]
  have hsub : Set.Icc (a₁ - η) (b₁ - η) ⊆ Set.Icc (-L) L := by
    intro t ht
    exact ⟨by dsimp [L]; linarith [ht.1, hη.2], by dsimp [L]; linarith [ht.2, hη.1]⟩
  exact setIntegral_mono_set (integrableOn_abs_log_abs_Icc (-L) L)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset

private lemma measurableSet_annulus_xi (ξ δ r : ℝ) :
    MeasurableSet {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r} :=
  ((isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet).inter
    ((isClosed_le (continuous_abs.comp (continuous_const.sub continuous_id)) continuous_const)
      |>.measurableSet)

/-- Exact `2 log(r / |η - ξ|)` bound on the symmetric annulus principal-value integral of the sign
jump `Real.sign (η - x) / (x - ξ)`. -/
theorem integral_annulus_sign_div_le {ξ r δ η : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hη : η ≠ ξ) :
    IntegrableOn (fun x : ℝ ↦ Real.sign (η - x) / (x - ξ))
        {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r} ∧
      |∫ x in {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r}, Real.sign (η - x) / (x - ξ)| ≤
        if |η - ξ| ≤ r then 2 * Real.log (r / |η - ξ|) else 0 := by
  set S : Set ℝ := {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r}
  have hS_meas : MeasurableSet S := measurableSet_annulus_xi ξ δ r
  have hS_sub : S ⊆ Set.Icc (ξ - r) (ξ + r) := fun x hx ↦ by
    have hab := abs_sub_le_iff.mp hx.2; exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono hS_sub) measure_Icc_lt_top⟩
  have hsign_meas : Measurable (fun x : ℝ ↦ Real.sign (η - x)) := by
    have heq : (fun x : ℝ ↦ Real.sign (η - x)) = fun x : ℝ ↦
        if η - x < 0 then (-1 : ℝ) else if 0 < η - x then 1 else 0 := funext fun _ ↦ rfl
    rw [heq]
    exact Measurable.ite (measurableSet_lt (measurable_const.sub measurable_id) measurable_const)
      measurable_const (Measurable.ite
        (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
        measurable_const measurable_const)
  have hint : IntegrableOn (fun x : ℝ ↦ Real.sign (η - x) / (x - ξ)) S := by
    refine Integrable.of_bound
      ((hsign_meas.div (measurable_id.sub measurable_const)).aestronglyMeasurable) (1 / δ) ?_
    filter_upwards [ae_restrict_mem hS_meas] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_sub_comm x ξ]
    have hs1 : |Real.sign (η - x)| ≤ 1 := by
      rcases Real.sign_apply_eq (η - x) with h | h | h <;> simp [h]
    exact div_le_div₀ zero_le_one hs1 hδ hx.1.le
  refine ⟨hint, ?_⟩
  rcases le_or_gt r δ with hdr | hrd
  · have hemp : S = ∅ := by
      ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; linarith
    rw [hemp, setIntegral_empty, abs_zero]
    split_ifs with hle
    · have h1 : 1 ≤ r / |η - ξ| := (one_le_div (abs_pos.mpr (sub_ne_zero.mpr hη))).mpr hle
      exact mul_nonneg zero_le_two (Real.log_nonneg h1)
    · exact le_rfl
  · by_cases hfar : r < |η - ξ|
    · simp only [not_le.mpr hfar, ↓reduceIte]
      have hcongr : ∀ x ∈ S, Real.sign (η - x) / (x - ξ) = -Real.sign (η - ξ) * (1 / (ξ - x)) := by
        intro x hx
        have hlt : |x - ξ| < |η - ξ| := by rw [abs_sub_comm]; exact hx.2.trans_lt hfar
        have hsame : Real.sign (η - x) = Real.sign (η - ξ) := by
          rcases lt_or_gt_of_ne (sub_ne_zero.mpr hη) with hneg | hpos
          · rw [abs_of_neg hneg] at hlt
            have h1 : η - x < 0 := by linarith [(abs_lt.mp hlt).1]
            rw [Real.sign_of_neg hneg, Real.sign_of_neg h1]
          · rw [abs_of_pos hpos] at hlt
            have h1 : 0 < η - x := by linarith [(abs_lt.mp hlt).2]
            rw [Real.sign_of_pos hpos, Real.sign_of_pos h1]
        rw [hsame, show x - ξ = -(ξ - x) by ring, div_neg]
        ring
      rw [setIntegral_congr_fun hS_meas hcongr, integral_const_mul,
        integral_inv_sub_annulus ξ δ r, mul_zero, abs_zero]
    · have hle : |η - ξ| ≤ r := not_lt.mp hfar
      simp only [hle, ↓reduceIte]
      set h : ℝ := η - ξ
      set a : ℝ := |h|
      have ha_pos : 0 < a := abs_pos.mpr (sub_ne_zero.mpr hη)
      have hshift : ∫ x in S, Real.sign (η - x) / (x - ξ) =
          ∫ t in {t : ℝ | δ < |t| ∧ |t| ≤ r}, Real.sign (h - t) / t := by
        have hmap : MeasurePreserving (fun t : ℝ ↦ ξ + t) volume volume :=
          measurePreserving_add_left volume ξ
        have himg : (fun t : ℝ ↦ ξ + t) '' {t : ℝ | δ < |t| ∧ |t| ≤ r} = S := by
          ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, S]
          refine ⟨by rintro ⟨t, ht, rfl⟩; simpa using ht, fun hx ↦ ⟨x - ξ, ?_, by ring⟩⟩
          simpa [abs_sub_comm x ξ] using hx
        rw [← himg, hmap.setIntegral_image_emb (Homeomorph.addLeft ξ).measurableEmbedding]
        refine setIntegral_congr_fun (measurableSet_annulus_xi 0 δ r |> fun hm ↦ by
          simpa [zero_sub, abs_neg] using hm) fun t _ ↦ ?_
        rw [show η - (ξ + t) = h - t by dsimp only [h]; ring, add_sub_cancel_left]
      rw [hshift]
      set T : Set ℝ := {t : ℝ | δ < |t| ∧ |t| ≤ r}
      set m : ℝ := max δ a
      have hm_pos : 0 < m := lt_max_of_lt_left hδ
      have hm_le : m ≤ r := max_le hrd.le hle
      set T1 : Set ℝ := {t : ℝ | δ < |t| ∧ |t| < a}
      set T2 : Set ℝ := {t : ℝ | m < |t| ∧ |t| ≤ r}
      have hT1_meas : MeasurableSet T1 :=
        (isOpen_lt continuous_const continuous_abs).measurableSet.inter
          (isOpen_lt continuous_abs continuous_const).measurableSet
      have hT2_meas : MeasurableSet T2 :=
        (isOpen_lt continuous_const continuous_abs).measurableSet.inter
          (isClosed_le continuous_abs continuous_const).measurableSet
      have hint_T : IntegrableOn (fun t : ℝ ↦ Real.sign (h - t) / t) T := by
        have hmap : MeasurePreserving (fun t : ℝ ↦ ξ + t) volume volume :=
          measurePreserving_add_left volume ξ
        have himg : (fun t : ℝ ↦ ξ + t) '' T = S := by
          ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, T, S]
          exact ⟨by rintro ⟨t, ht, rfl⟩; simpa using ht, fun hx ↦ ⟨x - ξ, by
            simpa [abs_sub_comm x ξ] using hx, by ring⟩⟩
        have hcomp := (hmap.integrableOn_comp_preimage (Homeomorph.addLeft ξ).measurableEmbedding
          (s := S)).2 hint
        have hpre : (fun t : ℝ ↦ ξ + t) ⁻¹' S = T := by
          ext t; simp [T, S]
        rw [hpre] at hcomp
        refine hcomp.congr_fun (fun t _ ↦ ?_) ?_
        · dsimp only [Function.comp_apply]
          rw [show η - (ξ + t) = h - t by dsimp only [h]; ring, add_sub_cancel_left]
        · have hm0 := measurableSet_annulus_xi 0 δ r
          simpa [T, zero_sub, abs_neg] using hm0
      have hT_split : (T : Set ℝ) =ᵐ[volume] (T1 ∪ T2 : Set ℝ) := by
        have hnull : volume ({-a, a} : Set ℝ) = 0 :=
          (Set.toFinite ({-a, a} : Set ℝ)).measure_zero volume
        filter_upwards [compl_mem_ae_iff.2 hnull] with t ht
        have hne_a : |t| ≠ a := by
          intro heq
          have : t = a ∨ t = -a := abs_eq ha_pos.le |>.mp heq
          rcases this with rfl | rfl <;> simp at ht
        simp only [T, T1, T2, m, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hne_a with hlt | hgt
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨max_lt h1 hgt, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.le.trans hle⟩
          · exact ⟨(le_max_left δ a).trans_lt h1, h2⟩
      have hdisj : Disjoint T1 T2 := Set.disjoint_left.mpr fun t h1 h2 ↦ by
        have := (le_max_right δ a).trans_lt h2.1; linarith [h1.2]
      have hT1_sub : T1 ⊆ T := fun t ht ↦ ⟨ht.1, ht.2.le.trans hle⟩
      have hT2_sub : T2 ⊆ T := fun t ht ↦ ⟨(le_max_left δ a).trans_lt ht.1, ht.2⟩
      have hI1_zero : ∫ t in T1, Real.sign (h - t) / t = 0 := by
        have hcongr1 : ∀ t ∈ T1, Real.sign (h - t) / t = Real.sign h / t := fun t ht ↦ by
          have hs : Real.sign (h - t) = Real.sign h := by
            rcases lt_or_gt_of_ne (sub_ne_zero.mpr hη) with hneg | hpos
            · have ha_eq : a = -h := abs_of_neg hneg
              have h1 : h - t < 0 := by linarith [(abs_lt.mp ht.2).1]
              rw [Real.sign_of_neg hneg, Real.sign_of_neg h1]
            · have ha_eq : a = h := abs_of_pos hpos
              have h1 : 0 < h - t := by linarith [(abs_lt.mp ht.2).2]
              rw [Real.sign_of_pos hpos, Real.sign_of_pos h1]
          rw [hs]
        rw [setIntegral_congr_fun hT1_meas hcongr1]
        have heq_neg : ∫ t in T1, Real.sign h / (-t) = ∫ t in T1, Real.sign h / t := by
          have hmap : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
            Measure.measurePreserving_neg volume
          have himg : (fun t : ℝ ↦ -t) '' T1 = T1 := by
            ext t; simp only [Set.mem_image, Set.mem_ofPred_eq, T1]
            exact ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu,
              fun ht ↦ ⟨-t, by simpa using ht, neg_neg t⟩⟩
          calc ∫ t in T1, Real.sign h / (-t)
              = ∫ t in (fun t : ℝ ↦ -t) '' T1, Real.sign h / (-t) := by rw [himg]
            _ = ∫ u in T1, Real.sign h / (-(-u)) :=
                hmap.setIntegral_image_emb (Homeomorph.neg ℝ).measurableEmbedding _ T1
            _ = ∫ u in T1, Real.sign h / u := by simp
        have hneg2 : ∫ t in T1, Real.sign h / (-t) = -(∫ t in T1, Real.sign h / t) := by
          simp_rw [div_neg]; exact integral_neg _
        linarith
      have hI2_val : ∫ t in T2, Real.sign (h - t) / t = -2 * Real.log (r / m) := by
        have hcongr2 : ∀ t ∈ T2, Real.sign (h - t) / t = -Real.sign t / t := fun t ht ↦ by
          have ha_lt : |h| < |t| := (le_max_right δ a).trans_lt ht.1
          have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at ha_lt; linarith [abs_nonneg h]
          rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
          · rw [abs_of_neg ht_neg] at ha_lt
            have h1 : 0 < h - t := by linarith [neg_le_abs h]
            rw [Real.sign_of_pos h1, Real.sign_of_neg ht_neg, neg_neg]
          · rw [abs_of_pos ht_pos] at ha_lt
            have h1 : h - t < 0 := by linarith [le_abs_self h]
            rw [Real.sign_of_neg h1, Real.sign_of_pos ht_pos]
        rw [setIntegral_congr_fun hT2_meas hcongr2]
        have hT2_eq : T2 = Set.Ico (-r) (-m) ∪ Set.Ioc m r := by
          ext t
          simp only [T2, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
          constructor
          · rintro ⟨h1, h2⟩
            rcases lt_abs.mp h1 with ht_pos | ht_neg
            · right; exact ⟨ht_pos, (abs_le.mp h2).2⟩
            · left; exact ⟨(abs_le.mp h2).1, by linarith⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have hlt : m < -t := by linarith
              exact ⟨hlt.trans_le (neg_le_abs t), abs_le.mpr ⟨h1, by linarith⟩⟩
            · exact ⟨h1.trans_le (le_abs_self t), abs_le.mpr ⟨by linarith, h2⟩⟩
        have hdisj2 : Disjoint (Set.Ico (-r) (-m)) (Set.Ioc m r) :=
          Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1, hm_pos]
        have hI_neg : IntegrableOn (fun t : ℝ ↦ -Real.sign t / t) (Set.Ico (-r) (-m)) := by
          refine ((intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)).1 ?_)
          have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (-r) (-m) :=
            intervalIntegral.intervalIntegrable_inv (fun t ht h0 ↦ by
              change t = 0 at h0
              rw [Set.uIcc_of_le (by linarith)] at ht; linarith [ht.2, hm_pos])
              continuousOn_id
          refine hinv.congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [Set.uIoc_of_le (by linarith)] at ht
          have htn : t < 0 := ht.2.trans_lt (neg_lt_zero.mpr hm_pos)
          simp [Real.sign_of_neg htn, div_eq_mul_inv]
        have hI_pos : IntegrableOn (fun t : ℝ ↦ -Real.sign t / t) (Set.Ioc m r) := by
          refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm_le).1 ?_)
          have hinv : IntervalIntegrable (fun t : ℝ ↦ -t⁻¹) volume m r :=
            (intervalIntegral.intervalIntegrable_inv (fun t ht h0 ↦ by
              change t = 0 at h0
              rw [Set.uIcc_of_le hm_le] at ht; linarith [ht.1, hm_pos])
              continuousOn_id).neg
          refine hinv.congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [Set.uIoc_of_le hm_le] at ht
          have htp : 0 < t := hm_pos.trans ht.1
          simp [Real.sign_of_pos htp, div_eq_mul_inv]
        have hvL : ∫ t in Set.Ico (-r) (-m), (-Real.sign t / t) = -Real.log (r / m) := by
          rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
          have hcongrL : ∫ t in (-r)..(-m), (-Real.sign t / t) = ∫ t in (-r)..(-m), t⁻¹ := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [Set.uIcc_of_le (by linarith)] at ht
            have htn : t < 0 := lt_of_le_of_lt ht.2 (neg_lt_zero.mpr hm_pos)
            simp [Real.sign_of_neg htn, div_eq_mul_inv]
          rw [hcongrL, integral_inv (fun h0 ↦ by
            rw [Set.uIcc_of_le (by linarith)] at h0; linarith [h0.2, hm_pos])]
          rw [neg_div_neg_eq, ← Real.log_inv, inv_div]
        have hvR : ∫ t in Set.Ioc m r, (-Real.sign t / t) = -Real.log (r / m) := by
          rw [← intervalIntegral.integral_of_le hm_le]
          have hcongrR : ∫ t in m..r, (-Real.sign t / t) = -(∫ t in m..r, t⁻¹) := by
            rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [Set.uIcc_of_le hm_le] at ht
            have htp : 0 < t := hm_pos.trans_le ht.1
            simp [Real.sign_of_pos htp, div_eq_mul_inv]
          rw [hcongrR, integral_inv (fun h0 ↦ by
            rw [Set.uIcc_of_le hm_le] at h0; linarith [h0.1, hm_pos])]
        rw [hT2_eq, setIntegral_union hdisj2 measurableSet_Ioc hI_neg hI_pos, hvL, hvR]
        ring
      have hT_int : ∫ t in T, Real.sign (h - t) / t = -2 * Real.log (r / m) := by
        rw [setIntegral_congr_set hT_split,
          setIntegral_union hdisj hT2_meas (hint_T.mono_set hT1_sub) (hint_T.mono_set hT2_sub),
          hI1_zero, zero_add, hI2_val]
      rw [hT_int, abs_mul, abs_neg, abs_of_pos two_pos]
      have hrm1 : 1 ≤ r / m := (one_le_div hm_pos).mpr hm_le
      have hrm_le : r / m ≤ r / a := div_le_div_of_nonneg_left hr.le ha_pos (le_max_right δ a)
      rw [abs_of_nonneg (Real.log_nonneg hrm1)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hrm_le) zero_le_two

private def logKernel1D (u : ℝ) : ℝ :=
  (Real.log |1 - u| - Real.log |1 + u|) / u

private lemma integrableOn_logKernel1D : IntegrableOn logKernel1D (Set.Ioi (0 : ℝ)) := by
  have hmeas : Measurable logKernel1D := by
    have hm1 : Measurable (fun u : ℝ ↦ Real.log |1 - u|) :=
      Real.measurable_log.comp (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
    have hm2 : Measurable (fun u : ℝ ↦ Real.log |1 + u|) :=
      Real.measurable_log.comp (continuous_abs.comp (continuous_const.add continuous_id)).measurable
    exact (hm1.sub hm2).div measurable_id
  have h1 : IntegrableOn logKernel1D (Set.Ioc 0 (1 / 2)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable.restrict 3 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 / 2 := hu.2
    have h1mu_pos : 0 < 1 - u := by linarith
    have h1pu_pos : 0 < 1 + u := by linarith
    have hle1 : Real.log (1 + u) ≤ u := by
      have := Real.log_le_sub_one_of_pos h1pu_pos; linarith
    have hnn1 : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
    have hle2 : -Real.log (1 - u) ≤ 2 * u := by
      rw [← Real.log_inv]
      have h1 : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
      have h2 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1mu_pos.ne']; ring
      have h3 : u / (1 - u) ≤ 2 * u := by
        rw [div_le_iff₀ h1mu_pos]; nlinarith
      linarith
    have hnp2 : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1mu_pos.le (by linarith)
    rw [Real.norm_eq_abs, logKernel1D, abs_div, abs_of_pos h1mu_pos, abs_of_pos h1pu_pos,
      abs_of_pos hu0, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [div_le_iff₀ hu0]
    linarith
  have h2 : IntegrableOn logKernel1D (Set.Ioc (1 / 2) 2) := by
    have hint_sub : IntegrableOn (fun u : ℝ ↦ Real.log |1 - u|) (Set.Ioc (1 / 2) 2) := by
      have hi0 : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u)) volume (1 / 2) 2 := by
        have h := (intervalIntegral.intervalIntegrable_log' (a := 1 - 2) (b := 1 - 1 / 2)).symm
        simpa using h.comp_sub_left 1
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ Real.log |1 - u|) volume (1 / 2) 2 :=
        hi0.congr_ae (by filter_upwards with u; simp [Real.log_abs])
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hi1
    have hint_add : IntegrableOn (fun u : ℝ ↦ Real.log |1 + u|) (Set.Ioc (1 / 2) 2) := by
      have hc : ContinuousOn (fun u : ℝ ↦ Real.log |1 + u|) (Set.Icc (1 / 2) 2) :=
        ContinuousOn.log (continuous_abs.comp (continuous_const.add continuous_id)).continuousOn
          fun u hu ↦ abs_ne_zero.mpr (by linarith [hu.1])
      exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hc_inv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.Icc (1 / 2) 2) :=
      continuousOn_id.inv₀ fun u hu ↦ show u ≠ 0 from by linarith [hu.1]
    have hmul := (hint_sub.sub hint_add).mul_continuousOn_of_subset hc_inv measurableSet_Ioc
      isCompact_Icc Set.Ioc_subset_Icc_self
    refine hmul.congr_fun ?_ measurableSet_Ioc
    intro u _; simp [logKernel1D, div_eq_mul_inv]
  have h3 : IntegrableOn logKernel1D (Set.Ioi 2) := by
    have hdom := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 2)).const_mul 4
    refine hdom.mono' hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 < u)
    have hu_pos : 0 < u := by linarith
    have hum_pos : 0 < u - 1 := by linarith
    have hup_pos : 0 < u + 1 := by linarith
    have h1mu_abs : |1 - u| = u - 1 := by rw [abs_of_neg (by linarith)]; ring
    have h1pu_abs : |1 + u| = u + 1 := by rw [add_comm 1 u, abs_of_pos hup_pos]
    have hlog_le : Real.log (u + 1) - Real.log (u - 1) ≤ 4 / u := by
      rw [← Real.log_div hup_pos.ne' hum_pos.ne']
      have h1 : Real.log ((u + 1) / (u - 1)) ≤ (u + 1) / (u - 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hup_pos hum_pos)
      have h2 : (u + 1) / (u - 1) - 1 = 2 / (u - 1) := by field_simp [hum_pos.ne']; ring
      have h3 : 2 / (u - 1) ≤ 4 / u := by
        rw [div_le_div_iff₀ hum_pos hu_pos]; nlinarith
      linarith
    have hlog_nn : 0 ≤ Real.log (u + 1) - Real.log (u - 1) :=
      sub_nonneg.mpr (Real.log_le_log hum_pos (by linarith))
    rw [Real.norm_eq_abs, logKernel1D, abs_div, h1mu_abs, h1pu_abs, abs_of_pos hu_pos,
      abs_sub_comm, abs_of_nonneg hlog_nn, div_le_iff₀ hu_pos]
    have hrpow : 4 * u ^ (-2 : ℝ) * u = 4 / u := by
      rw [show (-2 : ℝ) = -1 - 1 by norm_num, Real.rpow_sub hu_pos, Real.rpow_neg_one,
        Real.rpow_one]
      field_simp [hu_pos.ne']
    rw [hrpow]; exact hlog_le
  have hun : Set.Ioi (0 : ℝ) = Set.Ioc 0 (1 / 2) ∪ Set.Ioc (1 / 2) 2 ∪ Set.Ioi 2 := by
    ext u; simp only [Set.mem_Ioi, Set.mem_Ioc, Set.mem_union]
    constructor
    · intro hu
      rcases le_or_gt u (1 / 2) with h1 | h1
      · exact Or.inl (Or.inl ⟨hu, h1⟩)
      · rcases le_or_gt u 2 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | h1) <;> linarith
  rw [hun]
  exact (h1.union h2).union h3

/-- Integrability of `x ↦ Real.log |η - x| / (x - ξ)` on any symmetric annulus
`{x | δ < |ξ - x| ∧ |ξ - x| ≤ r}` with `0 < δ`. -/
theorem integrableOn_annulus_log_div {ξ r δ η : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun x : ℝ ↦ Real.log |η - x| / (x - ξ))
      {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r} := by
  set S : Set ℝ := {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r}
  have hS_meas : MeasurableSet S := measurableSet_annulus_xi ξ δ r
  have hS_sub : S ⊆ Set.Icc (ξ - r) (ξ + r) := fun x hx ↦ by
    have hab := abs_sub_le_iff.mp hx.2; exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  have hlog_int : IntegrableOn (fun x : ℝ ↦ |Real.log (|η - x|)|) (Set.Icc (ξ - r) (ξ + r)) :=
    (abs_log_integral_uniform_bound (ξ - r) (ξ + r)).1 η
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.log |η - x| / (x - ξ))
      (volume.restrict S) :=
    ((Real.measurable_log.comp (continuous_abs.comp
      (continuous_const.sub continuous_id)).measurable).div
        (measurable_id.sub measurable_const)).aestronglyMeasurable.restrict
  refine ((hlog_int.mono_set hS_sub).const_mul (1 / δ)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hS_meas] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_sub_comm x ξ, div_eq_mul_inv, mul_comm (1 / δ), one_div]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ hx.1.le) (abs_nonneg _)

/-- Universal `O(1)` bound on the symmetric annulus principal-value integral of
`x ↦ Real.log |η - x| / (x - ξ)` independent of `ξ`, `r > 0`, `δ > 0`, and `η ≠ ξ`. -/
theorem integral_annulus_log_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ r δ η : ℝ), 0 < r → 0 < δ → η ≠ ξ →
      |∫ x in {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r}, Real.log |η - x| / (x - ξ)| ≤ C := by
  have hnn_int : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), |logKernel1D u| :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _
  refine ⟨1 + ∫ u in Set.Ioi (0 : ℝ), |logKernel1D u|, add_pos_of_pos_of_nonneg zero_lt_one hnn_int,
    ?_⟩
  intro ξ r δ η hr hδ hη
  rcases le_or_gt r δ with hdr | hrd
  · have hemp : {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; linarith
    rw [hemp, setIntegral_empty, abs_zero]
    linarith
  · set h : ℝ := η - ξ
    set a : ℝ := |h|
    have ha_pos : 0 < a := abs_pos.mpr (sub_ne_zero.mpr hη)
    set S : Set ℝ := {x : ℝ | δ < |ξ - x| ∧ |ξ - x| ≤ r}
    set T : Set ℝ := {t : ℝ | δ < |t| ∧ |t| ≤ r}
    have hT_meas : MeasurableSet T := by
      have hm0 := measurableSet_annulus_xi 0 δ r
      simpa [T, zero_sub, abs_neg] using hm0
    have hshift : ∫ x in S, Real.log |η - x| / (x - ξ) = ∫ t in T, Real.log |h - t| / t := by
      have hmap : MeasurePreserving (fun t : ℝ ↦ ξ + t) volume volume :=
        measurePreserving_add_left volume ξ
      have himg : (fun t : ℝ ↦ ξ + t) '' T = S := by
        ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, T, S]
        exact ⟨by rintro ⟨t, ht, rfl⟩; simpa using ht, fun hx ↦ ⟨x - ξ, by
          simpa [abs_sub_comm x ξ] using hx, by ring⟩⟩
      rw [← himg, hmap.setIntegral_image_emb (Homeomorph.addLeft ξ).measurableEmbedding]
      refine setIntegral_congr_fun hT_meas fun t _ ↦ ?_
      rw [show η - (ξ + t) = h - t by dsimp only [h]; ring, add_sub_cancel_left]
    have hint_T : IntegrableOn (fun t : ℝ ↦ Real.log |h - t| / t) T := by
      have h1 := integrableOn_annulus_log_div (ξ := 0) (r := r) (δ := δ) (η := h) hδ
      have hT_eq0 : T = {x : ℝ | δ < |0 - x| ∧ |0 - x| ≤ r} := by
        ext t; simp [T]
      rw [hT_eq0]
      refine h1.congr_fun (fun t _ ↦ by simp) ?_
      exact measurableSet_annulus_xi 0 δ r
    have hT_eq : T = Set.Ico (-r) (-δ) ∪ Set.Ioc δ r := by
      ext t; simp only [T, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_abs.mp h1 with ht_pos | ht_neg
        · right; exact ⟨ht_pos, (abs_le.mp h2).2⟩
        · left; exact ⟨(abs_le.mp h2).1, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hlt : δ < -t := by linarith
          exact ⟨hlt.trans_le (neg_le_abs t), abs_le.mpr ⟨h1, by linarith⟩⟩
        · exact ⟨h1.trans_le (le_abs_self t), abs_le.mpr ⟨by linarith, h2⟩⟩
    have hdisj : Disjoint (Set.Ico (-r) (-δ)) (Set.Ioc δ r) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1, hδ]
    have hL_ii : IntervalIntegrable (fun t : ℝ ↦ Real.log |h - t| / t) volume (-r) (-δ) :=
      (intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)).2
        (hint_T.mono_set (hT_eq ▸ Set.subset_union_left))
    have hR_ii : IntervalIntegrable (fun t : ℝ ↦ Real.log |h - t| / t) volume δ r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hrd.le).2
        (hint_T.mono_set (hT_eq ▸ Set.subset_union_right))
    have hL_neg : ∫ t in Set.Ico (-r) (-δ), Real.log |h - t| / t =
        ∫ t in δ..r, (-Real.log |h + t| / t) := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hc := intervalIntegral.integral_comp_neg
        (fun t : ℝ ↦ Real.log |h - t| / t) (a := δ) (b := r)
      rw [← hc]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [sub_neg_eq_add, div_neg, neg_div]
    have hR_pos : ∫ t in Set.Ioc δ r, Real.log |h - t| / t =
        ∫ t in δ..r, Real.log |h - t| / t := (intervalIntegral.integral_of_le hrd.le).symm
    have hL_ii' : IntervalIntegrable (fun t : ℝ ↦ -Real.log |h + t| / t) volume δ r := by
      have hsub : Set.Ioc δ r ⊆ {x : ℝ | δ < |0 - x| ∧ |0 - x| ≤ r} := fun t ht ↦ by
        have htp : 0 < t := hδ.trans ht.1
        simp only [Set.mem_ofPred_eq, zero_sub, abs_neg, abs_of_pos htp]
        exact ⟨ht.1, ht.2⟩
      have h1 : IntegrableOn (fun t : ℝ ↦ -(Real.log |-h - t| / (t - 0))) (Set.Ioc δ r) :=
        ((integrableOn_annulus_log_div (ξ := 0) (r := r) (δ := δ) (η := -h) hδ).mono_set
          hsub).neg
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hrd.le).2 ?_
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
      have hlog : Real.log |-h - t| = Real.log |h + t| := by
        rw [show -h - t = -(h + t) by ring, abs_neg]
      dsimp only
      rw [sub_zero, hlog, neg_div]
    have hcomb : ∫ t in T, Real.log |h - t| / t =
        ∫ t in δ..r, (Real.log |h - t| - Real.log |h + t|) / t := by
      rw [hT_eq, setIntegral_union hdisj measurableSet_Ioc
        (hint_T.mono_set (hT_eq ▸ Set.subset_union_left))
        (hint_T.mono_set (hT_eq ▸ Set.subset_union_right)),
        hL_neg, hR_pos, ← intervalIntegral.integral_add hL_ii' hR_ii]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    have hscale_ae : ∫ t in δ..r, (Real.log |h - t| - Real.log |h + t|) / t =
        ∫ t in δ..r, (Real.log |1 - t / h| - Real.log |1 + t / h|) / t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hnull : volume ({-h, h} : Set ℝ) = 0 :=
        (Set.toFinite ({-h, h} : Set ℝ)).measure_zero volume
      filter_upwards [compl_mem_ae_iff.2 hnull] with t ht _
      have hne_m : t ≠ -h := fun heq ↦ ht (by simp [heq])
      have hne_p : t ≠ h := fun heq ↦ ht (by simp [heq])
      have hm_ne : h - t ≠ 0 := sub_ne_zero.mpr hne_p.symm
      have hp_ne : h + t ≠ 0 := fun h0 ↦ hne_m (by linarith)
      have hne0 : h ≠ 0 := sub_ne_zero.mpr hη
      have e1 : |h - t| = |h| * |1 - t / h| := by
        rw [← abs_mul]; congr 1; field_simp [hne0]
      have e2 : |h + t| = |h| * |1 + t / h| := by
        rw [← abs_mul]; congr 1; field_simp [hne0]
      have ha1 : |1 - t / h| ≠ 0 := abs_ne_zero.mpr fun h0 ↦ hm_ne (by
        have h2 : t / h = 1 := by linarith
        exact (sub_eq_zero.mpr ((div_eq_one_iff_eq hne0).mp h2).symm))
      have ha2 : |1 + t / h| ≠ 0 := abs_ne_zero.mpr fun h0 ↦ hp_ne (by
        have h2 : t / h = -1 := by linarith
        have h3 : t = -h := by rw [div_eq_iff_mul_eq hne0] at h2; linarith
        linarith)
      rw [e1, e2, Real.log_mul (abs_ne_zero.mpr hne0) ha1,
        Real.log_mul (abs_ne_zero.mpr hne0) ha2]
      ring
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ (Real.log |1 - t / h| - Real.log |1 + t / h|) / t) ha_pos.ne'
      (a := δ / a) (b := r / a)
    simp only [smul_eq_mul, mul_div_cancel₀ _ ha_pos.ne'] at hcomp
    have hrescaled : ∫ t in δ..r, (Real.log |1 - t / h| - Real.log |1 + t / h|) / t =
        (Real.sign h) * ∫ u in (δ / a)..(r / a), logKernel1D u := by
      have hm1 : ∫ t in δ..r, (Real.log |1 - t / h| - Real.log |1 + t / h|) / t =
          a * ∫ u in (δ / a)..(r / a), (Real.log |1 - a * u / h| - Real.log |1 + a * u / h|) /
            (a * u) := by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
      rw [hm1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      have hu_mem : u ∈ Set.Icc (δ / a) (r / a) := by
        rwa [Set.uIcc_of_le (div_le_div_of_nonneg_right hrd.le ha_pos.le)] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos hδ ha_pos) hu_mem.1
      have hne0 : h ≠ 0 := sub_ne_zero.mpr hη
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · have ha_eq : a = -h := abs_of_neg hneg
        have hd1 : (-h) * u / h = -u := by rw [neg_mul, neg_div, mul_div_cancel_left₀ u hne0]
        have hsub1 : (1 : ℝ) - (-u) = 1 + u := by ring
        have hadd1 : (1 : ℝ) + (-u) = 1 - u := by ring
        rw [Real.sign_of_neg hneg, ha_eq, hd1, hsub1, hadd1, logKernel1D]
        field_simp [hne0, hu_pos.ne']
        ring
      · have ha_eq : a = h := abs_of_pos hpos
        have hd1 : h * u / h = u := mul_div_cancel_left₀ u hne0
        rw [Real.sign_of_pos hpos, ha_eq, hd1, logKernel1D]
        field_simp [hne0, hu_pos.ne']
    rw [hshift, hcomb, hscale_ae, hrescaled, abs_mul]
    have hsign_abs : |Real.sign h| = 1 := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hη) with hneg | hpos
      · rw [Real.sign_of_neg hneg, abs_neg, abs_one]
      · rw [Real.sign_of_pos hpos, abs_one]
    rw [hsign_abs, one_mul]
    have hda_le : δ / a ≤ r / a := div_le_div_of_nonneg_right hrd.le ha_pos.le
    have hda_pos : 0 < δ / a := div_pos hδ ha_pos
    have hsub_Ioi : Set.Ioc (δ / a) (r / a) ⊆ Set.Ioi 0 :=
      fun u hu ↦ hda_pos.trans hu.1
    have hle_int : |∫ u in (δ / a)..(r / a), logKernel1D u| ≤
        ∫ u in Set.Ioi (0 : ℝ), |logKernel1D u| := by
      rw [intervalIntegral.integral_of_le hda_le]
      have hnorm : |∫ u in Set.Ioc (δ / a) (r / a), logKernel1D u| ≤
          ∫ u in Set.Ioc (δ / a) (r / a), |logKernel1D u| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm
            (f := logKernel1D) (μ := volume.restrict (Set.Ioc (δ / a) (r / a))))
      exact hnorm.trans (setIntegral_mono_set integrableOn_logKernel1D.abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hsub_Ioi.eventuallySubset)
    linarith

end Papers.arxiv_0807_1697

end

