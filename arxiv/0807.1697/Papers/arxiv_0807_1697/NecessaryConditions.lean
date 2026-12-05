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
public import Papers.arxiv_0807_1697.GreenIdentities

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_0807_1697.BoundaryK2Jump
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Necessary Boundary Conditions `(8)`–`(12)` and Theorem 2

Derives the singular boundary integral relations `(9)`–`(12)` and Theorem 2 of
`arXiv:0807.1697v1` for any classical composite solution `IsCompositeSolution D u` on a Lyapunov
vertical domain `IsLyapunovVerticalDomain D α`:

* Equations `(10)` and `(12)` (`necessary_cond_eq10`, `necessary_cond_eq12`) obtained by
  specializing `boundary_K2_PV_and_eq` to the lower (`s = 1`) and upper (`s = -1`) boundary graphs.
* Vertical invariance of `∂_{x₁} u - i ∂_{x₂} u` (`derivX1_sub_I_mul_derivX2_eq_vertical`) via
  Schwarz mixed-partial symmetry and `(1)`, yielding equations `(9)` and `(11)`
  (`necessary_cond_eq9`, `necessary_cond_eq11`) and `theorem_two_necessary_conditions`.

## Main declarations

* `Papers.«arxiv-0807.1697».hasCauchyPV_lowerK2_boundary`
* `Papers.«arxiv-0807.1697».necessary_cond_eq10`
* `Papers.«arxiv-0807.1697».hasCauchyPV_upperK2_boundary`
* `Papers.«arxiv-0807.1697».necessary_cond_eq12`
* `Papers.«arxiv-0807.1697».derivX1_sub_I_mul_derivX2_eq_vertical`
* `Papers.«arxiv-0807.1697».necessary_cond_eq9`
* `Papers.«arxiv-0807.1697».necessary_cond_eq11`
* `Papers.«arxiv-0807.1697».theorem_two_necessary_conditions`

## Source correspondence

* `arXiv:0807.1697v1`, Necessary conditions (equations `(8)`–`(12)`, Theorem 2).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### Equations `(10)` and `(12)`: boundary `K₂` singular integral formulas -/

/-- Existence and exact value of the symmetric Cauchy principal value of the `K₂` boundary
kernel along the lower graph `Γ₁` for `ξ₀ = D.lowerGraph ξ₁`. -/
theorem hasCauchyPV_lowerK2_boundary {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      derivX2 u (D.lowerGraph x₁) *
        fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.lowerGraph ξ₁) *
        (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) ξ₁
      ((∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - D.lowerGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) -
        (1 / 2 : ℂ) * derivX2 u (D.lowerGraph ξ₁)) := by
  simpa only [↓reduceIte, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply, Complex.ofReal_one, mul_one] using
    boundary_K2_PV_and_eq hD hu hξ₁ 1 (Or.inl rfl)

/-- **Necessary condition `(10)`**: boundary integral relation for `∂_{x₂} u` on the lower
boundary `Γ₁`. -/
theorem necessary_cond_eq10 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    derivX2 u (D.lowerGraph ξ₁) =
      2 * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - D.lowerGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) -
        2 * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.lowerGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) ξ₁ := by
  have h := (hasCauchyPV_lowerK2_boundary hD hu hξ₁).cauchyPV_eq
  rw [h]
  ring

/-- Existence and exact value of the symmetric Cauchy principal value of the `K₂` boundary
kernel along the upper graph `Γ₂` for `ξ₀ = D.upperGraph ξ₁`. -/
theorem hasCauchyPV_upperK2_boundary {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      derivX2 u (D.upperGraph x₁) *
        fundamentalKernelDeriv2C (D.upperGraph x₁ - D.upperGraph ξ₁) *
        (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) ξ₁
      ((∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.upperGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) +
        (1 / 2 : ℂ) * derivX2 u (D.upperGraph ξ₁)) := by
  have h := boundary_K2_PV_and_eq hD hu hξ₁ (-1) (Or.inr rfl)
  simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply] at h ⊢
  refine (show ((∫ x₁ in D.a₁..D.b₁,
        derivX2 u ⟨x₁, D.γ₁ x₁⟩ *
          fundamentalKernelDeriv2C (⟨x₁, D.γ₁ x₁⟩ - ⟨ξ₁, D.γ₂ ξ₁⟩) *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) -
        (1 / 2 : ℂ) * ((-1 : ℝ) : ℂ) * derivX2 u ⟨ξ₁, D.γ₂ ξ₁⟩) =
      ((∫ x₁ in D.a₁..D.b₁,
          derivX2 u ⟨x₁, D.γ₁ x₁⟩ *
            fundamentalKernelDeriv2C (⟨x₁, D.γ₁ x₁⟩ - ⟨ξ₁, D.γ₂ ξ₁⟩) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) +
        (1 / 2 : ℂ) * derivX2 u ⟨ξ₁, D.γ₂ ξ₁⟩) by push_cast; ring) ▸ h

/-- **Necessary condition `(12)`**: boundary integral relation for `∂_{x₂} u` on the upper
boundary `Γ₂`. -/
theorem necessary_cond_eq12 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    derivX2 u (D.upperGraph ξ₁) =
      2 * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - D.upperGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) ξ₁ -
        2 * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.upperGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) := by
  have h := (hasCauchyPV_upperK2_boundary hD hu hξ₁).cauchyPV_eq
  rw [h]
  ring

/-! ### Vertical transport and Equations `(9)` and `(11)` -/

/-- For any classical composite solution `u` on `D`, `∂_{x₁} u - i ∂_{x₂} u` is constant along
every vertical chord `x₁ = ξ₁`, matching at `D.lowerGraph ξ₁` and `D.upperGraph ξ₁`. -/
theorem derivX1_sub_I_mul_derivX2_eq_vertical {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    derivX1 u (D.lowerGraph ξ₁) - Complex.I * derivX2 u (D.lowerGraph ξ₁) =
      derivX1 u (D.upperGraph ξ₁) - Complex.I * derivX2 u (D.upperGraph ξ₁) := by
  let g : ℝ → ℂ := fun x₂ ↦ derivX1 u ⟨ξ₁, x₂⟩ - Complex.I * derivX2 u ⟨ξ₁, x₂⟩
  have hmap : Continuous (fun x₂ : ℝ ↦ (⟨ξ₁, x₂⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hmem_seg : ∀ x₂ ∈ Set.Icc (D.γ₁ ξ₁) (D.γ₂ ξ₁), (⟨ξ₁, x₂⟩ : ℂ) ∈ D.region :=
    fun x₂ hx₂ ↦ by
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      exact ⟨Set.Ioo_subset_Icc_self hξ₁, hx₂⟩
  have hg_cont : ContinuousOn g (Set.Icc (D.γ₁ ξ₁) (D.γ₂ ξ₁)) :=
    (hu.2.2.1.comp hmap.continuousOn hmem_seg).sub
      (continuousOn_const.mul (hu.2.2.2.1.comp hmap.continuousOn hmem_seg))
  have hpair : ∀ x₂ : ℝ, HasDerivAt (fun t : ℝ ↦ (⟨ξ₁, t⟩ : ℂ)) Complex.I x₂ := fun x₂ ↦ by
    have h : (fun t : ℝ ↦ (⟨ξ₁, t⟩ : ℂ)) = fun t : ℝ ↦ (ξ₁ : ℂ) + (t : ℂ) * Complex.I := by
      ext t; apply Complex.ext <;> simp
    rw [h]
    exact ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (ξ₁ : ℂ)).congr_deriv
      (by simp)
  have hg_deriv : ∀ x₂ ∈ Set.Ioo (D.γ₁ ξ₁) (D.γ₂ ξ₁), HasDerivAt g 0 x₂ := by
    intro x₂ hx₂
    let z : ℂ := ⟨ξ₁, x₂⟩
    have hz : z ∈ D.interiorRegion := (D.mem_interiorRegion_iff).2 ⟨hξ₁, hx₂⟩
    have hu_at : ContDiffAt ℝ 2 u z := hu.1.contDiffAt (D.isOpen_interiorRegion.mem_nhds hz)
    have hdf : DifferentiableAt ℝ (fderiv ℝ u) z :=
      (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd1_at : HasDerivAt (fun t : ℝ ↦ derivX1 u ⟨ξ₁, t⟩)
        (fderiv ℝ (fderiv ℝ u) z Complex.I 1) x₂ := by
      have hfd1 : HasFDerivAt (derivX1 u)
          ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp z hdf.hasFDerivAt
      exact hfd1.comp_hasDerivAt x₂ (hpair x₂)
    have hd2_at : HasDerivAt (fun t : ℝ ↦ derivX2 u ⟨ξ₁, t⟩)
        (fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I) x₂ := by
      have hfd2 : HasFDerivAt (derivX2 u)
          ((ContinuousLinearMap.apply ℝ ℂ Complex.I).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
        (ContinuousLinearMap.apply ℝ ℂ Complex.I).hasFDerivAt.comp z hdf.hasFDerivAt
      exact hfd2.comp_hasDerivAt x₂ (hpair x₂)
    have hsymm : fderiv ℝ (fderiv ℝ u) z Complex.I 1 = fderiv ℝ (fderiv ℝ u) z 1 Complex.I :=
      (hu_at.isSymmSndFDerivAt (by norm_num)).eq Complex.I 1
    have hc1 : derivX1 (derivX2 u) z = fderiv ℝ (fderiv ℝ u) z 1 Complex.I := by
      rw [derivX1_apply]
      exact TauCeti.fderiv_clm_apply_const_apply hdf Complex.I 1
    have hc2 : derivX2 (derivX2 u) z = fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I := by
      rw [derivX2_apply]
      exact TauCeti.fderiv_clm_apply_const_apply hdf Complex.I Complex.I
    have hpde := hu.2.2.2.2 z hz
    rw [compositeOp_def, hc1, hc2] at hpde
    refine (hd1_at.sub (hd2_at.const_mul Complex.I)).congr_deriv ?_
    rw [hsymm]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -Complex.I * hpde +
      fderiv ℝ (fderiv ℝ u) z 1 Complex.I * hI2
  let m : ℝ := (D.γ₁ ξ₁ + D.γ₂ ξ₁) / 2
  have hlt : D.γ₁ ξ₁ < D.γ₂ ξ₁ := D.lower_lt_upper ξ₁ hξ₁
  have hm : m ∈ Set.Ioo (D.γ₁ ξ₁) (D.γ₂ ξ₁) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hconst_Ioo : ∀ x₂ ∈ Set.Ioo (D.γ₁ ξ₁) (D.γ₂ ξ₁), g x₂ = g m := fun x₂ hx₂ ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hg_deriv t ht).deriv) hx₂ hm
  have hleft : g (D.γ₁ ξ₁) = g m := by
    have hmem_cl : D.γ₁ ξ₁ ∈ closure (Set.Ioo (D.γ₁ ξ₁) (D.γ₂ ξ₁)) := by
      rw [closure_Ioo hlt.ne]; exact Set.left_mem_Icc.mpr hlt.le
    have : (𝓝[Set.Ioo (D.γ₁ ξ₁) (D.γ₂ ξ₁)] (D.γ₁ ξ₁)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    exact tendsto_nhds_unique
      ((hg_cont (D.γ₁ ξ₁) (Set.left_mem_Icc.mpr hlt.le)).mono_left
        (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hconst_Ioo t ht).symm))
  have hright : g (D.γ₂ ξ₁) = g m := by
    have hmem_cl : D.γ₂ ξ₁ ∈ closure (Set.Ioo (D.γ₁ ξ₁) (D.γ₂ ξ₁)) := by
      rw [closure_Ioo hlt.ne]; exact Set.right_mem_Icc.mpr hlt.le
    have : (𝓝[Set.Ioo (D.γ₁ ξ₁) (D.γ₂ ξ₁)] (D.γ₂ ξ₁)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    exact tendsto_nhds_unique
      ((hg_cont (D.γ₂ ξ₁) (Set.right_mem_Icc.mpr hlt.le)).mono_left
        (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hconst_Ioo t ht).symm))
  exact hleft.trans hright.symm

/-- **Necessary condition `(9)`**: boundary integral relation for `∂_{x₁} u` on the lower
boundary `Γ₁`. -/
theorem necessary_cond_eq9 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    derivX1 u (D.lowerGraph ξ₁) =
      derivX1 u (D.upperGraph ξ₁) - Complex.I * derivX2 u (D.upperGraph ξ₁) -
        2 * Complex.I * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.lowerGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) ξ₁ +
        2 * Complex.I * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - D.lowerGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) := by
  have hvert := derivX1_sub_I_mul_derivX2_eq_vertical hu hξ₁
  have h10 := necessary_cond_eq10 hD hu hξ₁
  linear_combination hvert + Complex.I * h10

/-- **Necessary condition `(11)`**: boundary integral relation for `∂_{x₁} u` on the upper
boundary `Γ₂`. -/
theorem necessary_cond_eq11 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    derivX1 u (D.upperGraph ξ₁) =
      derivX1 u (D.lowerGraph ξ₁) - Complex.I * derivX2 u (D.lowerGraph ξ₁) -
        2 * Complex.I * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.upperGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) +
        2 * Complex.I * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - D.upperGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) ξ₁ := by
  have hvert := derivX1_sub_I_mul_derivX2_eq_vertical hu hξ₁
  have h12 := necessary_cond_eq12 hD hu hξ₁
  linear_combination -hvert + Complex.I * h12

/-- **Theorem 2**: every classical solution `u` of `(1)` on a Lyapunov vertical domain `D`
satisfies the five necessary boundary integral conditions `(8)`–`(12)` at every interior point
`ξ₁ ∈ (D.a₁, D.b₁)`, with the singular `K₂` integrals converging in the symmetric Cauchy principal
value sense. -/
theorem theorem_two_necessary_conditions {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    (u (D.lowerGraph ξ₁) = u (D.upperGraph ξ₁) -
      2 * (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) *
        fundamentalKernelC (D.upperGraph x₁ - D.lowerGraph ξ₁) *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) +
      2 * (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) *
        fundamentalKernelC (D.lowerGraph x₁ - D.lowerGraph ξ₁) *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)))) ∧
    (derivX1 u (D.lowerGraph ξ₁) =
      derivX1 u (D.upperGraph ξ₁) - Complex.I * derivX2 u (D.upperGraph ξ₁) -
        2 * Complex.I * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.lowerGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) ξ₁ +
        2 * Complex.I * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - D.lowerGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ)))) ∧
    (derivX2 u (D.lowerGraph ξ₁) =
      2 * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - D.lowerGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) -
        2 * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.lowerGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) ξ₁) ∧
    (derivX1 u (D.upperGraph ξ₁) =
      derivX1 u (D.lowerGraph ξ₁) - Complex.I * derivX2 u (D.lowerGraph ξ₁) -
        2 * Complex.I * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.upperGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) +
        2 * Complex.I * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - D.upperGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) ξ₁) ∧
    (derivX2 u (D.upperGraph ξ₁) =
      2 * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.upperGraph x₁) *
            fundamentalKernelDeriv2C (D.upperGraph x₁ - D.upperGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) ξ₁ -
        2 * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.upperGraph ξ₁) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)))) :=
  ⟨necessary_cond_eq8 hD hu hξ₁, necessary_cond_eq9 hD hu hξ₁, necessary_cond_eq10 hD hu hξ₁,
    necessary_cond_eq11 hD hu hξ₁, necessary_cond_eq12 hD hu hξ₁⟩

end Papers.arxiv_0807_1697

end
