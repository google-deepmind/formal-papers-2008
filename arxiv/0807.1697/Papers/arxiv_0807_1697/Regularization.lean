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
public import Papers.arxiv_0807_1697.KernelSplit
public import Papers.arxiv_0807_1697.KernelVBounds

import PaperLib.Analysis.FourierRestriction.SokhotskiPlemelj
import Papers.arxiv_0807_1697.KernelInterchange
import Papers.arxiv_0807_1697.NecessaryConditions

/-!
# Regularization of Boundary Conditions `(13)`–`(15)`

Formalizes the algebraic and principal-value regularization step of `arXiv:0807.1697v1`:

* Splitting the diagonal `K₂` singular integral in `(9)`–`(12)` into the finite-interval Hilbert
  transform plus a weakly singular `O(|x₁ - ξ₁|^{α - 1})` integral (`regularization_eq13_1`–
  `regularization_eq13_4`).
* Substitution of the non-local boundary conditions `(2)` into `(8)` and `(13)`, giving the regular
  relation `(14)` (`regularization_eq14`), the intermediate `(15)`-precursor relations, and the
  interchanged second regularized relation `(15)` (`regularization_eq15`, with the paper's
  typographical `u(x₁, γ₂(ξ₁))` corrected to `u(ξ₁, γ₂(ξ₁))`).

## Main declarations

* `Papers.«arxiv-0807.1697».hasCauchyPV_lowerDerivX2_div_sub`,
  `Papers.«arxiv-0807.1697».hasCauchyPV_upperDerivX2_div_sub`
* `Papers.«arxiv-0807.1697».regularization_eq13_1`–`regularization_eq13_4`
* `Papers.«arxiv-0807.1697».kernel14₁`, `Papers.«arxiv-0807.1697».kernel14₂`,
  `Papers.«arxiv-0807.1697».rhs14`, `Papers.«arxiv-0807.1697».regularization_eq14`
* `Papers.«arxiv-0807.1697».kernel15₁`, `Papers.«arxiv-0807.1697».kernel15₂`,
  `Papers.«arxiv-0807.1697».rhs15`, `Papers.«arxiv-0807.1697».regularization_eq15`

## Source correspondence

* `arXiv:0807.1697v1`, Regularization (equations `(13)`–`(15)`).

## Formalization notes

* Equation `(15)` contains a typographical variable swap `u(x₁, γ₂(ξ₁))` in its left-hand side
  bracket; the regularized statements use `u(ξ₁, γ₂(ξ₁))` and explicitly require `α₁, α₂ ≠ 0`
  (see `Papers/arxiv-0807.1697/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### Diagonal `K₂` splitting and Equation `(13)` -/

private lemma measurableSet_outer_gt_reg (ξ₁ δ : ℝ) :
    MeasurableSet {x₁ : ℝ | δ < |ξ₁ - x₁|} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet

private lemma continuousOn_lowerTrace {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) :
    ContinuousOn (fun x₁ : ℝ ↦ u (D.lowerGraph x₁)) (Set.Icc D.a₁ D.b₁) := by
  have hmap : ContinuousOn (fun x₁ : ℝ ↦ D.lowerGraph x₁) (Set.Icc D.a₁ D.b₁) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk D.continuous_lower)
  exact hu.2.1.comp hmap fun x₁ hx₁ ↦ D.lowerGraph_mem_region hx₁

private lemma continuousOn_upperTrace {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) :
    ContinuousOn (fun x₁ : ℝ ↦ u (D.upperGraph x₁)) (Set.Icc D.a₁ D.b₁) := by
  have hmap : ContinuousOn (fun x₁ : ℝ ↦ D.upperGraph x₁) (Set.Icc D.a₁ D.b₁) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk D.continuous_upper)
  exact hu.2.1.comp hmap fun x₁ hx₁ ↦ D.upperGraph_mem_region hx₁

private lemma continuousOn_lowerDerivX2 {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) :
    ContinuousOn (fun x₁ : ℝ ↦ derivX2 u (D.lowerGraph x₁)) (Set.Icc D.a₁ D.b₁) := by
  have hmap : ContinuousOn (fun x₁ : ℝ ↦ D.lowerGraph x₁) (Set.Icc D.a₁ D.b₁) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk D.continuous_lower)
  exact hu.2.2.2.1.comp hmap fun x₁ hx₁ ↦ D.lowerGraph_mem_region hx₁

private lemma continuousOn_upperDerivX2 {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) :
    ContinuousOn (fun x₁ : ℝ ↦ derivX2 u (D.upperGraph x₁)) (Set.Icc D.a₁ D.b₁) := by
  have hmap : ContinuousOn (fun x₁ : ℝ ↦ D.upperGraph x₁) (Set.Icc D.a₁ D.b₁) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk D.continuous_upper)
  exact hu.2.2.2.1.comp hmap fun x₁ hx₁ ↦ D.upperGraph_mem_region hx₁

private lemma integrableOn_indicator_div_sub_outer {g : ℝ → ℂ} {a₁ b₁ ξ₁ η : ℝ}
    (hη : 0 < η) (hg_cont : ContinuousOn g (Set.Icc a₁ b₁)) :
    IntegrableOn ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      {x₁ : ℝ | η < |ξ₁ - x₁|} := by
  rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet]
  rcases lt_or_ge b₁ a₁ with hba | hab
  · rw [Set.Icc_eq_empty_of_lt hba, Set.empty_inter]; exact integrableOn_empty
  obtain ⟨xg, _, hxg⟩ := isCompact_Icc.exists_isMaxOn ⟨a₁, Set.left_mem_Icc.mpr hab⟩ hg_cont.norm
  set M := max ‖g xg‖ 0
  set S := Set.Icc a₁ b₁ ∩ {x₁ : ℝ | η < |ξ₁ - x₁|}
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top⟩
  have hm_g : AEStronglyMeasurable g (volume.restrict S) :=
    (hg_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono_set _ Set.inter_subset_left)
  have hm_inv : AEStronglyMeasurable (fun x₁ : ℝ ↦ ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹) (volume.restrict S) :=
    (Complex.continuous_ofReal.comp
      (continuous_id.sub continuous_const)).measurable.inv.aestronglyMeasurable
  have hm_div : AEStronglyMeasurable (fun x₁ : ℝ ↦ g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      (volume.restrict S) :=
    (hm_g.mul hm_inv).congr (.of_forall fun x₁ ↦ by simp [div_eq_mul_inv])
  refine Integrable.of_bound hm_div (M / η) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.inter (measurableSet_outer_gt_reg ξ₁ η))]
    with x₁ hx₁
  have hgx : ‖g x₁‖ ≤ M := (isMaxOn_iff.mp hxg x₁ hx₁.1).trans (le_max_left _ _)
  have hden : η ≤ |x₁ - ξ₁| := by rw [abs_sub_comm]; exact hx₁.2.le
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div₀ (le_max_right _ _) hgx hη hden

private lemma integrableOn_mul_continuousOn {g : ℝ → ℂ} {k : ℝ → ℂ} {a₁ b₁ : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a₁ b₁)) (hk_int : IntegrableOn k (Set.Icc a₁ b₁)) :
    IntegrableOn (fun x₁ : ℝ ↦ g x₁ * k x₁) (Set.Icc a₁ b₁) := by
  have h := hk_int.mul_continuousOn hg_cont isCompact_Icc
  exact h.congr_fun (fun x₁ _ ↦ mul_comm _ _) measurableSet_Icc

private lemma cauchyPV_diag_split {γ : ℝ → ℝ} {g : ℝ → ℂ} {a₁ b₁ ξ₁ α : ℝ} {L : ℂ}
    (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁) (hα : 0 < α)
    (hγ_cont : ContinuousOn γ (Set.Icc a₁ b₁))
    (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_d_int : IntegrableOn (deriv γ) (Set.Icc a₁ b₁))
    (hγ_h : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α)
    (hg_cont : ContinuousOn g (Set.Icc a₁ b₁))
    (hpv : HasCauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
      g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁) ξ₁ L) :
    HasCauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (2 * Real.pi * Complex.I * (L - ∫ x₁ in a₁..b₁, g x₁ * diagK2Rem γ ξ₁ x₁)) ∧
    cauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
        g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁) ξ₁ =
      -(2 * Real.pi : ℂ)⁻¹ * Complex.I *
        cauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ +
        ∫ x₁ in a₁..b₁, g x₁ * diagK2Rem γ ξ₁ x₁ := by
  have hab : a₁ ≤ b₁ := (hξ₁.1.trans hξ₁.2).le
  have hrem_int : IntegrableOn (fun x₁ : ℝ ↦ g x₁ * diagK2Rem γ ξ₁ x₁) (Set.Icc a₁ b₁) :=
    integrableOn_mul_continuousOn hg_cont
      (integrableOn_diagK2Rem hξ₁ hα hγ_cont hγ_diff hγ_d_int hγ_h)
  have hrem_ind : Integrable ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ g x₁ * diagK2Rem γ ξ₁ x₁) :=
    hrem_int.integrable_indicator measurableSet_Icc
  have hpv_rem : HasCauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ g x₁ * diagK2Rem γ ξ₁ x₁)
      ξ₁ (∫ x₁ in a₁..b₁, g x₁ * diagK2Rem γ ξ₁ x₁) := by
    have h := HasCauchyPV.of_integrable hrem_ind ξ₁
    rwa [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab] at h
  have hint_ker : ∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn
      ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ g x₁ * graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ x₁)
      {x₁ : ℝ | η < |ξ₁ - x₁|} := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hdiv := (integrableOn_indicator_div_sub_outer (ξ₁ := ξ₁) hη hg_cont).const_mul
      (-(2 * Real.pi : ℂ)⁻¹ * Complex.I)
    have hsum := hdiv.add hrem_ind.integrableOn
    refine IntegrableOn.congr_fun hsum (fun x₁ _ ↦ ?_) (measurableSet_outer_gt_reg ξ₁ η)
    by_cases hx : x₁ ∈ Set.Icc a₁ b₁
    · simp only [Pi.add_apply, Set.indicator_of_mem hx, graphK2Ker_eq_cauchy_add_diagK2Rem]
      ring
    · simp [Set.indicator_of_notMem hx]
  have hint_rem : ∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn
      ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ g x₁ * diagK2Rem γ ξ₁ x₁)
      {x₁ : ℝ | η < |ξ₁ - x₁|} :=
    Eventually.of_forall fun _ ↦ hrem_ind.integrableOn
  have hpv_sub := (hpv.sub hpv_rem hint_ker hint_rem).const_mul (2 * Real.pi * Complex.I)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv_pv : HasCauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦ g x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
      ξ₁ (2 * Real.pi * Complex.I * (L - ∫ x₁ in a₁..b₁, g x₁ * diagK2Rem γ ξ₁ x₁)) := by
    refine hpv_sub.congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx : x₁ ∈ Set.Icc a₁ b₁
    · simp only [Set.indicator_of_mem hx, graphK2Ker_eq_cauchy_add_diagK2Rem]
      field_simp [hpi0]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [Set.indicator_of_notMem hx]
  refine ⟨hdiv_pv, ?_⟩
  rw [hpv.cauchyPV_eq, hdiv_pv.cauchyPV_eq]
  field_simp [hpi0]
  rw [Complex.I_sq]
  ring

private lemma hasCauchyPV_indicator_div_sub_of_contDiffOn {φ : ℝ → ℂ} {a₁ b₁ ξ₁ : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Ioo a₁ b₁) (hφ : ContDiffOn ℝ 1 φ (Set.Icc a₁ b₁)) :
    ∃ L : ℂ, HasCauchyPV ((Set.Icc a₁ b₁).indicator fun x₁ : ℝ ↦
      φ x₁ / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ L := by
  have hab : a₁ < b₁ := hξ₁.1.trans hξ₁.2
  obtain ⟨M, _, hM⟩ := lipschitzOn_Icc_of_contDiffOn hab hφ
  set ρ := min (ξ₁ - a₁) (b₁ - ξ₁) / 2
  have hρ : 0 < ρ := half_pos (lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2))
  have ha : a₁ ≤ ξ₁ - ρ := by
    have := div_le_div_of_nonneg_right (min_le_left (ξ₁ - a₁) (b₁ - ξ₁)) zero_le_two
    dsimp [ρ]; linarith [hξ₁.1]
  have hb : ξ₁ + ρ ≤ b₁ := by
    have := div_le_div_of_nonneg_right (min_le_right (ξ₁ - a₁) (b₁ - ξ₁)) zero_le_two
    dsimp [ρ]; linarith [hξ₁.2]
  exact ⟨_, hasCauchyPV_indicator_div_sub_of_lipschitz hρ ha hb (hφ.continuousOn)
    ⟨M, fun x hx ↦ hM x ⟨ha.trans hx.1, hx.2.trans hb⟩ ξ₁ (Set.Ioo_subset_Icc_self hξ₁)⟩⟩

private lemma hasCauchyPV_trace_div_sub {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    (∃ L₁ : ℂ, HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        u (D.lowerGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ L₁) ∧
      (∃ L₂ : ℂ, HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        u (D.upperGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ L₂) := by
  set ρ := min (ξ₁ - D.a₁) (D.b₁ - ξ₁) / 2
  have hρ : 0 < ρ := half_pos (lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2))
  have ha : D.a₁ < ξ₁ - ρ := by
    have := div_le_div_of_nonneg_right (min_le_left (ξ₁ - D.a₁) (D.b₁ - ξ₁)) zero_le_two
    dsimp [ρ]; linarith [hξ₁.1]
  have hb : ξ₁ + ρ < D.b₁ := by
    have := div_le_div_of_nonneg_right (min_le_right (ξ₁ - D.a₁) (D.b₁ - ξ₁)) zero_le_two
    dsimp [ρ]; linarith [hξ₁.2]
  obtain ⟨M₁, _, hM₁⟩ := lipschitzOn_lowerGraph_trace hD hu ha hb
  obtain ⟨M₂, _, hM₂⟩ := lipschitzOn_upperGraph_trace hD hu ha hb
  have hξ_mid : ξ₁ ∈ Set.Icc (ξ₁ - ρ) (ξ₁ + ρ) := ⟨by linarith, by linarith⟩
  exact ⟨⟨_, hasCauchyPV_indicator_div_sub_of_lipschitz hρ ha.le hb.le
      (continuousOn_lowerTrace hu) ⟨M₁, fun x hx ↦ hM₁ x hx ξ₁ hξ_mid⟩⟩,
    ⟨_, hasCauchyPV_indicator_div_sub_of_lipschitz hρ ha.le hb.le
      (continuousOn_upperTrace hu) ⟨M₂, fun x hx ↦ hM₂ x hx ξ₁ hξ_mid⟩⟩⟩

private lemma diag_pv_lower {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    let L := (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) *
        graphK2Ker D.γ₂ (D.lowerGraph ξ₁) x₁) - (1 / 2 : ℂ) * derivX2 u (D.lowerGraph ξ₁)
    HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      derivX2 u (D.lowerGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (2 * Real.pi * Complex.I *
        (L - ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) * diagK2Rem D.γ₁ ξ₁ x₁)) ∧
    cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        derivX2 u (D.lowerGraph x₁) *
          fundamentalKernelDeriv2C (D.lowerGraph x₁ - D.lowerGraph ξ₁) *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) ξ₁ =
      -(2 * Real.pi : ℂ)⁻¹ * Complex.I *
        cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.lowerGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ +
        ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) * diagK2Rem D.γ₁ ξ₁ x₁ := by
  have hpv0 := hasCauchyPV_lowerK2_boundary hD hu hξ₁
  have hpv1 : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      derivX2 u (D.lowerGraph x₁) * graphK2Ker D.γ₁ ⟨ξ₁, D.γ₁ ξ₁⟩ x₁) ξ₁
      ((∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) *
          graphK2Ker D.γ₂ (D.lowerGraph ξ₁) x₁) - (1 / 2 : ℂ) * derivX2 u (D.lowerGraph ξ₁)) := by
    simpa only [graphK2Ker_apply, VerticalConvexDomain.lowerGraph_apply,
      VerticalConvexDomain.upperGraph_apply, mul_assoc] using hpv0
  have hres := cauchyPV_diag_split hξ₁ hD.1 D.continuous_lower D.differentiable_lower
    D.integrable_deriv_lower (fun c d hc hd ↦ by
      obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩)
    (continuousOn_lowerDerivX2 hu) hpv1
  refine ⟨by simpa only [graphK2Ker_apply, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply, mul_assoc] using hres.1, ?_⟩
  simpa only [graphK2Ker_apply, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply, mul_assoc] using hres.2

private lemma diag_pv_upper {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    let L := (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) *
        graphK2Ker D.γ₁ (D.upperGraph ξ₁) x₁) + (1 / 2 : ℂ) * derivX2 u (D.upperGraph ξ₁)
    HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      derivX2 u (D.upperGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (2 * Real.pi * Complex.I *
        (L - ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) * diagK2Rem D.γ₂ ξ₁ x₁)) ∧
    cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        derivX2 u (D.upperGraph x₁) *
          fundamentalKernelDeriv2C (D.upperGraph x₁ - D.upperGraph ξ₁) *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) ξ₁ =
      -(2 * Real.pi : ℂ)⁻¹ * Complex.I *
        cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.upperGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ +
        ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) * diagK2Rem D.γ₂ ξ₁ x₁ := by
  have hpv0 := hasCauchyPV_upperK2_boundary hD hu hξ₁
  have hpv1 : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      derivX2 u (D.upperGraph x₁) * graphK2Ker D.γ₂ ⟨ξ₁, D.γ₂ ξ₁⟩ x₁) ξ₁
      ((∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) *
          graphK2Ker D.γ₁ (D.upperGraph ξ₁) x₁) + (1 / 2 : ℂ) * derivX2 u (D.upperGraph ξ₁)) := by
    simpa only [graphK2Ker_apply, VerticalConvexDomain.lowerGraph_apply,
      VerticalConvexDomain.upperGraph_apply, mul_assoc] using hpv0
  have hres := cauchyPV_diag_split hξ₁ hD.1 D.continuous_upper D.differentiable_upper
    D.integrable_deriv_upper (fun c d hc hd ↦ by
      obtain ⟨C, hC_nn, _, hC2⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC2⟩)
    (continuousOn_upperDerivX2 hu) hpv1
  refine ⟨by simpa only [graphK2Ker_apply, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply, mul_assoc] using hres.1, ?_⟩
  simpa only [graphK2Ker_apply, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply, mul_assoc] using hres.2

/-- Existence and exact value of the finite-interval Hilbert transform of `∂_{x₂} u|_{Γ₁}`
for any classical composite solution `u` on `D`. -/
theorem hasCauchyPV_lowerDerivX2_div_sub {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      derivX2 u (D.lowerGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (2 * Real.pi * Complex.I *
        ((∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) *
            graphK2Ker D.γ₂ (D.lowerGraph ξ₁) x₁) - (1 / 2 : ℂ) * derivX2 u (D.lowerGraph ξ₁) -
          ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) * diagK2Rem D.γ₁ ξ₁ x₁)) :=
  (diag_pv_lower hD hu hξ₁).1

/-- Existence and exact value of the finite-interval Hilbert transform of `∂_{x₂} u|_{Γ₂}`
for any classical composite solution `u` on `D`. -/
theorem hasCauchyPV_upperDerivX2_div_sub {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      derivX2 u (D.upperGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (2 * Real.pi * Complex.I *
        ((∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) *
            graphK2Ker D.γ₁ (D.upperGraph ξ₁) x₁) + (1 / 2 : ℂ) * derivX2 u (D.upperGraph ξ₁) -
          ∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) * diagK2Rem D.γ₂ ξ₁ x₁)) :=
  (diag_pv_upper hD hu hξ₁).1

/-- **Regularized necessary condition `(13)₁`**: splitting the diagonal `K₂` integral in `(9)`. -/
theorem regularization_eq13_1 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    derivX1 u (D.lowerGraph ξ₁) - derivX1 u (D.upperGraph ξ₁) +
        Complex.I * derivX2 u (D.upperGraph ξ₁) =
      -(1 / (Real.pi : ℂ)) * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.lowerGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ -
        2 * Complex.I * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.lowerGraph x₁) * diagK2Rem D.γ₁ ξ₁ x₁) +
        2 * Complex.I * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.upperGraph x₁) * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) x₁) := by
  have h9 := necessary_cond_eq9 hD hu hξ₁
  have hsplit := (diag_pv_lower hD hu hξ₁).2
  simp only [graphK2Ker_apply, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply, mul_assoc] at h9 hsplit ⊢
  rw [h9, hsplit]
  have halg : ∀ P J₁ J₂ : ℂ,
      derivX1 u { re := ξ₁, im := D.γ₂ ξ₁ } - Complex.I * derivX2 u { re := ξ₁, im := D.γ₂ ξ₁ } -
          2 * (Complex.I * (-(2 * Real.pi : ℂ)⁻¹ * (Complex.I * P) + J₁)) +
          2 * (Complex.I * J₂) -
          derivX1 u { re := ξ₁, im := D.γ₂ ξ₁ } +
          Complex.I * derivX2 u { re := ξ₁, im := D.γ₂ ξ₁ } =
        -(1 / Real.pi : ℂ) * P - 2 * (Complex.I * J₁) + 2 * (Complex.I * J₂) := by
    intro P J₁ J₂; ring_nf; rw [Complex.I_sq]; ring
  exact halg _ _ _

/-- **Regularized necessary condition `(13)₂`**: splitting the diagonal `K₂` integral in `(10)`. -/
theorem regularization_eq13_2 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    derivX2 u (D.lowerGraph ξ₁) =
      (Complex.I / (Real.pi : ℂ)) * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.lowerGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ -
        2 * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.lowerGraph x₁) * diagK2Rem D.γ₁ ξ₁ x₁) +
        2 * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.upperGraph x₁) * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) x₁) := by
  have h10 := necessary_cond_eq10 hD hu hξ₁
  have hsplit := (diag_pv_lower hD hu hξ₁).2
  simp only [graphK2Ker_apply, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply, mul_assoc] at h10 hsplit ⊢
  rw [h10, hsplit]
  ring

/-- **Regularized necessary condition `(13)₃`**: splitting the diagonal `K₂` integral in `(11)`. -/
theorem regularization_eq13_3 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    derivX1 u (D.upperGraph ξ₁) - derivX1 u (D.lowerGraph ξ₁) +
        Complex.I * derivX2 u (D.lowerGraph ξ₁) =
      (1 / (Real.pi : ℂ)) * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.upperGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ +
        2 * Complex.I * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.upperGraph x₁) * diagK2Rem D.γ₂ ξ₁ x₁) -
        2 * Complex.I * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.lowerGraph x₁) * graphK2Ker D.γ₁ (D.upperGraph ξ₁) x₁) := by
  have h11 := necessary_cond_eq11 hD hu hξ₁
  have hsplit := (diag_pv_upper hD hu hξ₁).2
  simp only [graphK2Ker_apply, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply, mul_assoc] at h11 hsplit ⊢
  rw [h11, hsplit]
  have halg : ∀ P J₂ J₁ : ℂ,
      derivX1 u { re := ξ₁, im := D.γ₁ ξ₁ } - Complex.I * derivX2 u { re := ξ₁, im := D.γ₁ ξ₁ } -
          2 * (Complex.I * J₁) +
          2 * (Complex.I * (-(2 * Real.pi : ℂ)⁻¹ * (Complex.I * P) + J₂)) -
          derivX1 u { re := ξ₁, im := D.γ₁ ξ₁ } +
          Complex.I * derivX2 u { re := ξ₁, im := D.γ₁ ξ₁ } =
        (1 / Real.pi : ℂ) * P + 2 * (Complex.I * J₂) - 2 * (Complex.I * J₁) := by
    intro P J₂ J₁; ring_nf; rw [Complex.I_sq]; ring
  exact halg _ _ _

/-- **Regularized necessary condition `(13)₄`**: splitting the diagonal `K₂` integral in `(12)`. -/
theorem regularization_eq13_4 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    derivX2 u (D.upperGraph ξ₁) =
      -(Complex.I / (Real.pi : ℂ)) * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          derivX2 u (D.upperGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ +
        2 * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.upperGraph x₁) * diagK2Rem D.γ₂ ξ₁ x₁) -
        2 * (∫ x₁ in D.a₁..D.b₁,
          derivX2 u (D.lowerGraph x₁) * graphK2Ker D.γ₁ (D.upperGraph ξ₁) x₁) := by
  have h12 := necessary_cond_eq12 hD hu hξ₁
  have hsplit := (diag_pv_upper hD hu hξ₁).2
  simp only [graphK2Ker_apply, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply, mul_assoc] at h12 hsplit ⊢
  rw [h12, hsplit]
  ring

/-! ### Definitions of the regularized integral kernels and right-hand sides `(14)` and `(15)` -/

/-- First-row `(14)` lower-trace integral kernel:
`2 α₁ (1 - i γ₁'(η₁)) V(η₁ - ξ₁, γ₁(η₁) - γ₁(ξ₁))`. -/
def kernel14₁ (D : VerticalConvexDomain) (α₁ : ℂ) (ξ₁ η₁ : ℝ) : ℂ :=
  2 * α₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₁ η₁ ξ₁

/-- Definitional formula for `kernel14₁`. -/
theorem kernel14₁_def (D : VerticalConvexDomain) (α₁ : ℂ) (ξ₁ η₁ : ℝ) :
    kernel14₁ D α₁ ξ₁ η₁ =
      2 * α₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₁ η₁ ξ₁ := by
  rfl

@[simp]
theorem kernel14₁_apply (D : VerticalConvexDomain) (α₁ : ℂ) (ξ₁ η₁ : ℝ) :
    kernel14₁ D α₁ ξ₁ η₁ =
      2 * α₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₁ η₁ ξ₁ := by
  rfl

/-- First-row `(14)` upper-trace integral kernel:
`-2 α₂ (1 - i γ₂'(η₁)) V(η₁ - ξ₁, γ₂(η₁) - γ₁(ξ₁))`. -/
def kernel14₂ (D : VerticalConvexDomain) (α₂ : ℂ) (ξ₁ η₁ : ℝ) : ℂ :=
  -2 * α₂ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₂ η₁ ξ₁

/-- Definitional formula for `kernel14₂`. -/
theorem kernel14₂_def (D : VerticalConvexDomain) (α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    kernel14₂ D α₂ ξ₁ η₁ =
      -2 * α₂ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₂ η₁ ξ₁ := by
  rfl

@[simp]
theorem kernel14₂_apply (D : VerticalConvexDomain) (α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    kernel14₂ D α₂ ξ₁ η₁ =
      -2 * α₂ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₂ η₁ ξ₁ := by
  rfl

/-- Right-hand side of the regularized boundary integral equation `(14)`. -/
def rhs14 (D : VerticalConvexDomain) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) : ℂ :=
  2 * (∫ η₁ in D.a₁..D.b₁,
      φ₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₁ η₁ ξ₁) -
    2 * (∫ η₁ in D.a₁..D.b₁,
      φ₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₂ η₁ ξ₁)

/-- Definitional formula for `rhs14`. -/
theorem rhs14_def (D : VerticalConvexDomain) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) :
    rhs14 D φ₁ φ₂ ξ₁ =
      2 * (∫ η₁ in D.a₁..D.b₁,
          φ₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₁ η₁ ξ₁) -
        2 * (∫ η₁ in D.a₁..D.b₁,
          φ₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
            kernelV D.γ₁ D.γ₂ η₁ ξ₁) := by
  rfl

@[simp]
theorem rhs14_apply (D : VerticalConvexDomain) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) :
    rhs14 D φ₁ φ₂ ξ₁ =
      2 * (∫ η₁ in D.a₁..D.b₁,
          φ₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₁ η₁ ξ₁) -
        2 * (∫ η₁ in D.a₁..D.b₁,
          φ₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
            kernelV D.γ₁ D.γ₂ η₁ ξ₁) := by
  rfl

/-- Second-row `(15)` lower-trace integral kernel (well-defined for `α₂ ≠ 0`). -/
def kernel15₁ (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) : ℂ :=
  (2 * Complex.I * α₁ / Real.pi) * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
      kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁ +
    2 * diagK2Rem D.γ₁ ξ₁ η₁ +
    (2 * α₁ / α₂) * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁

/-- Definitional formula for `kernel15₁`. -/
theorem kernel15₁_def (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    kernel15₁ D α₁ α₂ ξ₁ η₁ =
      (2 * Complex.I * α₁ / Real.pi) * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁ +
        2 * diagK2Rem D.γ₁ ξ₁ η₁ +
        (2 * α₁ / α₂) * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁ := by
  rfl

@[simp]
theorem kernel15₁_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    kernel15₁ D α₁ α₂ ξ₁ η₁ =
      (2 * Complex.I * α₁ / Real.pi) * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁ +
        2 * diagK2Rem D.γ₁ ξ₁ η₁ +
        (2 * α₁ / α₂) * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁ := by
  rfl

/-- Second-row `(15)` upper-trace integral kernel (well-defined for `α₁ ≠ 0`). -/
def kernel15₂ (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) : ℂ :=
  -(2 * Complex.I * α₂ / Real.pi) * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
      kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁ -
    (2 * α₂ / α₁) * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁ -
    2 * diagK2Rem D.γ₂ ξ₁ η₁

/-- Definitional formula for `kernel15₂`. -/
theorem kernel15₂_def (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    kernel15₂ D α₁ α₂ ξ₁ η₁ =
      -(2 * Complex.I * α₂ / Real.pi) * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁ -
        (2 * α₂ / α₁) * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁ -
        2 * diagK2Rem D.γ₂ ξ₁ η₁ := by
  rfl

@[simp]
theorem kernel15₂_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (ξ₁ η₁ : ℝ) :
    kernel15₂ D α₁ α₂ ξ₁ η₁ =
      -(2 * Complex.I * α₂ / Real.pi) * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁ -
        (2 * α₂ / α₁) * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁ -
        2 * diagK2Rem D.γ₂ ξ₁ η₁ := by
  rfl

/-- Right-hand side of the regularized boundary integral equation `(15)` (for `α₁, α₂ ≠ 0`). -/
def rhs15 (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) : ℂ :=
  φ₁ ξ₁ / α₁ + φ₂ ξ₁ / α₂ -
    (Complex.I / Real.pi) * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (φ₁ x₁ / α₁ - φ₂ x₁ / α₂) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ -
    (2 * Complex.I / Real.pi) * (∫ η₁ in D.a₁..D.b₁,
      φ₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) +
    (2 * Complex.I / Real.pi) * (∫ η₁ in D.a₁..D.b₁,
      φ₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) +
    (2 / α₁) * (∫ η₁ in D.a₁..D.b₁, φ₁ η₁ * diagK2Rem D.γ₁ ξ₁ η₁) -
    (2 / α₁) * (∫ η₁ in D.a₁..D.b₁, φ₂ η₁ * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁) -
    (2 / α₂) * (∫ η₁ in D.a₁..D.b₁, φ₂ η₁ * diagK2Rem D.γ₂ ξ₁ η₁) +
    (2 / α₂) * (∫ η₁ in D.a₁..D.b₁, φ₁ η₁ * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁)

/-- Definitional formula for `rhs15`. -/
theorem rhs15_def (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) :
    rhs15 D α₁ α₂ φ₁ φ₂ ξ₁ =
      φ₁ ξ₁ / α₁ + φ₂ ξ₁ / α₂ -
        (Complex.I / Real.pi) * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          (φ₁ x₁ / α₁ - φ₂ x₁ / α₂) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ -
        (2 * Complex.I / Real.pi) * (∫ η₁ in D.a₁..D.b₁,
          φ₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
            kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) +
        (2 * Complex.I / Real.pi) * (∫ η₁ in D.a₁..D.b₁,
          φ₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
            kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) +
        (2 / α₁) * (∫ η₁ in D.a₁..D.b₁, φ₁ η₁ * diagK2Rem D.γ₁ ξ₁ η₁) -
        (2 / α₁) * (∫ η₁ in D.a₁..D.b₁, φ₂ η₁ * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁) -
        (2 / α₂) * (∫ η₁ in D.a₁..D.b₁, φ₂ η₁ * diagK2Rem D.γ₂ ξ₁ η₁) +
        (2 / α₂) * (∫ η₁ in D.a₁..D.b₁, φ₁ η₁ * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁) := by
  rfl

@[simp]
theorem rhs15_apply (D : VerticalConvexDomain) (α₁ α₂ : ℂ) (φ₁ φ₂ : ℝ → ℂ) (ξ₁ : ℝ) :
    rhs15 D α₁ α₂ φ₁ φ₂ ξ₁ =
      φ₁ ξ₁ / α₁ + φ₂ ξ₁ / α₂ -
        (Complex.I / Real.pi) * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          (φ₁ x₁ / α₁ - φ₂ x₁ / α₂) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ -
        (2 * Complex.I / Real.pi) * (∫ η₁ in D.a₁..D.b₁,
          φ₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
            kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) +
        (2 * Complex.I / Real.pi) * (∫ η₁ in D.a₁..D.b₁,
          φ₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
            kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) +
        (2 / α₁) * (∫ η₁ in D.a₁..D.b₁, φ₁ η₁ * diagK2Rem D.γ₁ ξ₁ η₁) -
        (2 / α₁) * (∫ η₁ in D.a₁..D.b₁, φ₂ η₁ * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁) -
        (2 / α₂) * (∫ η₁ in D.a₁..D.b₁, φ₂ η₁ * diagK2Rem D.γ₂ ξ₁ η₁) +
        (2 / α₂) * (∫ η₁ in D.a₁..D.b₁, φ₁ η₁ * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁) := by
  rfl

/-! ### Equations `(14)` and `(15)` -/

private lemma integrableOn_jacMul {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Set.Icc D.a₁ D.b₁)) :
    (IntegrableOn (fun η₁ : ℝ ↦ g η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)))
        (Set.Icc D.a₁ D.b₁) ∧
      ∀ c d : ℝ, D.a₁ < c → d < D.b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c d,
        ‖g η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ))‖ ≤ M) ∧
    (IntegrableOn (fun η₁ : ℝ ↦ g η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)))
        (Set.Icc D.a₁ D.b₁) ∧
      ∀ c d : ℝ, D.a₁ < c → d < D.b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c d,
        ‖g η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ))‖ ≤ M) := by
  have hmk : ∀ {γ : ℝ → ℝ}, IntegrableOn (deriv γ) (Set.Icc D.a₁ D.b₁) →
      (∀ c d : ℝ, D.a₁ < c → d < D.b₁ → ∃ C ≥ (0 : ℝ),
        ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α) →
      IntegrableOn (fun η₁ : ℝ ↦ g η₁ * (1 - Complex.I * ((deriv γ η₁ : ℝ) : ℂ)))
        (Set.Icc D.a₁ D.b₁) ∧
      ∀ c d : ℝ, D.a₁ < c → d < D.b₁ → ∃ M : ℝ, ∀ η₁ ∈ Set.Icc c d,
        ‖g η₁ * (1 - Complex.I * ((deriv γ η₁ : ℝ) : ℂ))‖ ≤ M := by
    intro γ hγ_int hγ_h
    have hj_int : IntegrableOn (fun η₁ : ℝ ↦ 1 - Complex.I * ((deriv γ η₁ : ℝ) : ℂ))
        (Set.Icc D.a₁ D.b₁) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
        ((Complex.ofRealCLM.integrable_comp hγ_int).const_mul Complex.I)
    refine ⟨integrableOn_mul_continuousOn hg_cont hj_int, fun c d hc hd ↦ ?_⟩
    rcases lt_or_ge d c with hdc | hcd
    · exact ⟨0, fun η₁ hη₁ ↦ False.elim (by linarith [hη₁.1, hη₁.2, hdc])⟩
    have hsub : Set.Icc c d ⊆ Set.Ioo D.a₁ D.b₁ := fun η₁ hη₁ ↦
      ⟨hc.trans_le hη₁.1, hη₁.2.trans_lt hd⟩
    have hc_j : ContinuousOn (fun η₁ : ℝ ↦ g η₁ * (1 - Complex.I * ((deriv γ η₁ : ℝ) : ℂ)))
        (Set.Icc c d) :=
      (hg_cont.mono (hsub.trans Set.Ioo_subset_Icc_self)).mul
        (continuousOn_const.sub (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_deriv_of_holder hD.1 hγ_h).mono hsub))))
    obtain ⟨zm, _, hzm⟩ := isCompact_Icc.exists_isMaxOn ⟨c, Set.left_mem_Icc.mpr hcd⟩ hc_j.norm
    exact ⟨‖g zm * (1 - Complex.I * ((deriv γ zm : ℝ) : ℂ))‖,
      fun η₁ hη₁ ↦ isMaxOn_iff.mp hzm η₁ hη₁⟩
  exact ⟨hmk D.integrable_deriv_lower fun c d hc hd ↦ by
      obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩,
    hmk D.integrable_deriv_upper fun c d hc hd ↦ by
      obtain ⟨C, hC_nn, _, hC2⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC2⟩⟩

private lemma bvp_continuousOn_data {D : VerticalConvexDomain} (α₁ α₂ : ℂ) {φ₁ φ₂ : ℝ → ℂ}
    {u : ℂ → ℂ} (hbvp : SatisfiesBVP D α₁ α₂ φ₁ φ₂ u) :
    ContinuousOn φ₁ (Set.Icc D.a₁ D.b₁) ∧ ContinuousOn φ₂ (Set.Icc D.a₁ D.b₁) := by
  have hu1 : ContinuousOn (fun x₁ : ℝ ↦ derivX2 u (D.lowerGraph x₁) + α₁ * u (D.lowerGraph x₁))
      (Set.Icc D.a₁ D.b₁) :=
    (continuousOn_lowerDerivX2 hbvp.1).add
      (continuousOn_const.mul (continuousOn_lowerTrace hbvp.1))
  have hu2 : ContinuousOn (fun x₁ : ℝ ↦ derivX2 u (D.upperGraph x₁) + α₂ * u (D.upperGraph x₁))
      (Set.Icc D.a₁ D.b₁) :=
    (continuousOn_upperDerivX2 hbvp.1).add
      (continuousOn_const.mul (continuousOn_upperTrace hbvp.1))
  exact ⟨hu1.congr fun x₁ hx₁ ↦ (hbvp.2.1 x₁ hx₁).symm,
    hu2.congr fun x₁ hx₁ ↦ (hbvp.2.2 x₁ hx₁).symm⟩

/-- **Regularized equation `(14)`** in the source's `[φ_k - α_k u_k]` form. -/
theorem regularization_eq14_bvp {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {α₁ α₂ : ℂ} {φ₁ φ₂ : ℝ → ℂ} {u : ℂ → ℂ}
    (hbvp : SatisfiesBVP D α₁ α₂ φ₁ φ₂ u) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    u (D.lowerGraph ξ₁) = u (D.upperGraph ξ₁) -
      2 * (∫ x₁ in D.a₁..D.b₁, (φ₂ x₁ - α₂ * u (D.upperGraph x₁)) *
        kernelV D.γ₁ D.γ₂ x₁ ξ₁ * (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) +
      2 * (∫ x₁ in D.a₁..D.b₁, (φ₁ x₁ - α₁ * u (D.lowerGraph x₁)) *
        kernelV D.γ₁ D.γ₁ x₁ ξ₁ * (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) := by
  have h8 := necessary_cond_eq8 hD hbvp.1 hξ₁
  have hI2 : (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) *
        fundamentalKernelC (D.upperGraph x₁ - D.lowerGraph ξ₁) *
        (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) =
      ∫ x₁ in D.a₁..D.b₁, (φ₂ x₁ - α₂ * u (D.upperGraph x₁)) *
        kernelV D.γ₁ D.γ₂ x₁ ξ₁ * (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
    rw [Set.uIcc_of_le D.hab.le] at hx₁
    have hbd := hbvp.2.2 x₁ hx₁
    rw [upperBoundaryOp_apply] at hbd
    have hd : derivX2 u (D.upperGraph x₁) = φ₂ x₁ - α₂ * u (D.upperGraph x₁) := by
      linear_combination hbd
    rw [hd]
    simp only [kernelV_apply, VerticalConvexDomain.lowerGraph_apply,
      VerticalConvexDomain.upperGraph_apply]
  have hI1 : (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) *
        fundamentalKernelC (D.lowerGraph x₁ - D.lowerGraph ξ₁) *
        (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) =
      ∫ x₁ in D.a₁..D.b₁, (φ₁ x₁ - α₁ * u (D.lowerGraph x₁)) *
        kernelV D.γ₁ D.γ₁ x₁ ξ₁ * (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
    rw [Set.uIcc_of_le D.hab.le] at hx₁
    have hbd := hbvp.2.1 x₁ hx₁
    rw [lowerBoundaryOp_apply] at hbd
    have hd : derivX2 u (D.lowerGraph x₁) = φ₁ x₁ - α₁ * u (D.lowerGraph x₁) := by
      linear_combination hbd
    rw [hd]
    simp only [kernelV_apply, VerticalConvexDomain.lowerGraph_apply]
  rw [hI2, hI1] at h8
  exact h8

/-- **Regularized boundary integral equation `(14)`**:
`u₁(ξ₁) - u₂(ξ₁) + ∫ (kernel14₁ u₁ + kernel14₂ u₂) = rhs14(ξ₁)`. -/
theorem regularization_eq14 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {α₁ α₂ : ℂ} {φ₁ φ₂ : ℝ → ℂ} {u : ℂ → ℂ}
    (hbvp : SatisfiesBVP D α₁ α₂ φ₁ φ₂ u) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    u (D.lowerGraph ξ₁) - u (D.upperGraph ξ₁) +
        ∫ η₁ in D.a₁..D.b₁, (kernel14₁ D α₁ ξ₁ η₁ * u (D.lowerGraph η₁) +
          kernel14₂ D α₂ ξ₁ η₁ * u (D.upperGraph η₁)) =
      rhs14 D φ₁ φ₂ ξ₁ := by
  have h14 := regularization_eq14_bvp hD hbvp hξ₁
  obtain ⟨hφ₁_cont, hφ₂_cont⟩ := bvp_continuousOn_data α₁ α₂ hbvp
  have hu1_cont := continuousOn_lowerTrace hbvp.1
  have hu2_cont := continuousOn_upperTrace hbvp.1
  have hφ1_jm := (integrableOn_jacMul hD hφ₁_cont).1
  have hφ2_jm := (integrableOn_jacMul hD hφ₂_cont).2
  have hu1_jm := (integrableOn_jacMul hD hu1_cont).1
  have hu2_jm := (integrableOn_jacMul hD hu2_cont).2
  have hi_φ1 : IntervalIntegrable (fun η₁ ↦
      φ₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₁ η₁ ξ₁)
      volume D.a₁ D.b₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le]
    exact integrableOn_mul_kernelV hξ₁ D.continuous_lower D.continuous_lower hφ1_jm.1 hφ1_jm.2
  have hi_φ2 : IntervalIntegrable (fun η₁ ↦
      φ₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₂ η₁ ξ₁)
      volume D.a₁ D.b₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le]
    exact integrableOn_mul_kernelV hξ₁ D.continuous_lower D.continuous_upper hφ2_jm.1 hφ2_jm.2
  have hi_u1 : IntervalIntegrable (fun η₁ ↦
      u (D.lowerGraph η₁) * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
        kernelV D.γ₁ D.γ₁ η₁ ξ₁) volume D.a₁ D.b₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le]
    exact integrableOn_mul_kernelV hξ₁ D.continuous_lower D.continuous_lower hu1_jm.1 hu1_jm.2
  have hi_u2 : IntervalIntegrable (fun η₁ ↦
      u (D.upperGraph η₁) * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
        kernelV D.γ₁ D.γ₂ η₁ ξ₁) volume D.a₁ D.b₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le]
    exact integrableOn_mul_kernelV hξ₁ D.continuous_lower D.continuous_upper hu2_jm.1 hu2_jm.2
  have hi_k1 : IntervalIntegrable (fun η₁ ↦ kernel14₁ D α₁ ξ₁ η₁ * u (D.lowerGraph η₁))
      volume D.a₁ D.b₁ := by
    refine (hi_u1.const_mul (2 * α₁)).congr_ae (ae_of_all _ fun η₁ ↦ ?_)
    simp only [kernel14₁_apply]; ring
  have hi_k2 : IntervalIntegrable (fun η₁ ↦ kernel14₂ D α₂ ξ₁ η₁ * u (D.upperGraph η₁))
      volume D.a₁ D.b₁ := by
    refine (hi_u2.const_mul (-2 * α₂)).congr_ae (ae_of_all _ fun η₁ ↦ ?_)
    simp only [kernel14₂_apply]; ring
  have hsp1 : (∫ η₁ in D.a₁..D.b₁, (φ₁ η₁ - α₁ * u (D.lowerGraph η₁)) *
        kernelV D.γ₁ D.γ₁ η₁ ξ₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ))) =
      (∫ η₁ in D.a₁..D.b₁, φ₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
        kernelV D.γ₁ D.γ₁ η₁ ξ₁) -
      α₁ * (∫ η₁ in D.a₁..D.b₁, u (D.lowerGraph η₁) *
        (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₁ η₁ ξ₁) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi_φ1 (hi_u1.const_mul α₁)]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ by ring
  have hsp2 : (∫ η₁ in D.a₁..D.b₁, (φ₂ η₁ - α₂ * u (D.upperGraph η₁)) *
        kernelV D.γ₁ D.γ₂ η₁ ξ₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ))) =
      (∫ η₁ in D.a₁..D.b₁, φ₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
        kernelV D.γ₁ D.γ₂ η₁ ξ₁) -
      α₂ * (∫ η₁ in D.a₁..D.b₁, u (D.upperGraph η₁) *
        (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₂ η₁ ξ₁) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi_φ2 (hi_u2.const_mul α₂)]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ by ring
  have hk1_eq : (∫ η₁ in D.a₁..D.b₁, kernel14₁ D α₁ ξ₁ η₁ * u (D.lowerGraph η₁)) =
      2 * α₁ * (∫ η₁ in D.a₁..D.b₁, u (D.lowerGraph η₁) *
        (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₁ η₁ ξ₁) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ by simp only [kernel14₁_apply]; ring
  have hk2_eq : (∫ η₁ in D.a₁..D.b₁, kernel14₂ D α₂ ξ₁ η₁ * u (D.upperGraph η₁)) =
      -2 * α₂ * (∫ η₁ in D.a₁..D.b₁, u (D.upperGraph η₁) *
        (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelV D.γ₁ D.γ₂ η₁ ξ₁) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ by simp only [kernel14₂_apply]; ring
  rw [intervalIntegral.integral_add hi_k1 hi_k2, hk1_eq, hk2_eq, rhs14_apply]
  rw [hsp1, hsp2] at h14
  linear_combination h14

/-- First unnumbered `(15)`-precursor relation substituting `(2)` into `(13)₂`. -/
theorem regularization_eq15_precursor_lower {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {α₁ α₂ : ℂ} {φ₁ φ₂ : ℝ → ℂ} {u : ℂ → ℂ}
    (hbvp : SatisfiesBVP D α₁ α₂ φ₁ φ₂ u) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    φ₁ ξ₁ - α₁ * u (D.lowerGraph ξ₁) =
      (Complex.I / (Real.pi : ℂ)) * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          (φ₁ x₁ - α₁ * u (D.lowerGraph x₁)) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ -
        2 * (∫ x₁ in D.a₁..D.b₁, (φ₁ x₁ - α₁ * u (D.lowerGraph x₁)) * diagK2Rem D.γ₁ ξ₁ x₁) +
        2 * (∫ x₁ in D.a₁..D.b₁, (φ₂ x₁ - α₂ * u (D.upperGraph x₁)) *
          graphK2Ker D.γ₂ (D.lowerGraph ξ₁) x₁) := by
  have h13 := regularization_eq13_2 hD hbvp.1 hξ₁
  have hlow := hbvp.2.1 ξ₁ (Set.Ioo_subset_Icc_self hξ₁)
  rw [lowerBoundaryOp_apply] at hlow
  have hcongr1 : ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        derivX2 u (D.lowerGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) =
      (Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        (φ₁ x₁ - α₁ * u (D.lowerGraph x₁)) / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    ext x₁; by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁
    · have hbd := hbvp.2.1 x₁ hx; rw [lowerBoundaryOp_apply] at hbd
      have hd : derivX2 u (D.lowerGraph x₁) = φ₁ x₁ - α₁ * u (D.lowerGraph x₁) := by
        linear_combination hbd
      simp only [Set.indicator_of_mem hx, hd]
    · simp [hx]
  have hI1 : (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) * diagK2Rem D.γ₁ ξ₁ x₁) =
      ∫ x₁ in D.a₁..D.b₁, (φ₁ x₁ - α₁ * u (D.lowerGraph x₁)) * diagK2Rem D.γ₁ ξ₁ x₁ := by
    refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
    rw [Set.uIcc_of_le D.hab.le] at hx₁
    have hbd := hbvp.2.1 x₁ hx₁; rw [lowerBoundaryOp_apply] at hbd
    have hd : derivX2 u (D.lowerGraph x₁) = φ₁ x₁ - α₁ * u (D.lowerGraph x₁) := by
      linear_combination hbd
    rw [hd]
  have hI2 : (∫ x₁ in D.a₁..D.b₁,
        derivX2 u (D.upperGraph x₁) * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) x₁) =
      ∫ x₁ in D.a₁..D.b₁,
        (φ₂ x₁ - α₂ * u (D.upperGraph x₁)) * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) x₁ := by
    refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
    rw [Set.uIcc_of_le D.hab.le] at hx₁
    have hbd := hbvp.2.2 x₁ hx₁; rw [upperBoundaryOp_apply] at hbd
    have hd : derivX2 u (D.upperGraph x₁) = φ₂ x₁ - α₂ * u (D.upperGraph x₁) := by
      linear_combination hbd
    rw [hd]
  rw [hcongr1, hI1, hI2] at h13
  linear_combination -hlow + h13

/-- Second unnumbered `(15)`-precursor relation substituting `(2)` into `(13)₄`. -/
theorem regularization_eq15_precursor_upper {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {α₁ α₂ : ℂ} {φ₁ φ₂ : ℝ → ℂ} {u : ℂ → ℂ}
    (hbvp : SatisfiesBVP D α₁ α₂ φ₁ φ₂ u) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    φ₂ ξ₁ - α₂ * u (D.upperGraph ξ₁) =
      -(Complex.I / (Real.pi : ℂ)) * cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          (φ₂ x₁ - α₂ * u (D.upperGraph x₁)) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ +
        2 * (∫ x₁ in D.a₁..D.b₁, (φ₂ x₁ - α₂ * u (D.upperGraph x₁)) * diagK2Rem D.γ₂ ξ₁ x₁) -
        2 * (∫ x₁ in D.a₁..D.b₁, (φ₁ x₁ - α₁ * u (D.lowerGraph x₁)) *
          graphK2Ker D.γ₁ (D.upperGraph ξ₁) x₁) := by
  have h13 := regularization_eq13_4 hD hbvp.1 hξ₁
  have hup := hbvp.2.2 ξ₁ (Set.Ioo_subset_Icc_self hξ₁)
  rw [upperBoundaryOp_apply] at hup
  have hcongr2 : ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        derivX2 u (D.upperGraph x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) =
      (Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        (φ₂ x₁ - α₂ * u (D.upperGraph x₁)) / ((x₁ - ξ₁ : ℝ) : ℂ) := by
    ext x₁; by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁
    · have hbd := hbvp.2.2 x₁ hx; rw [upperBoundaryOp_apply] at hbd
      have hd : derivX2 u (D.upperGraph x₁) = φ₂ x₁ - α₂ * u (D.upperGraph x₁) := by
        linear_combination hbd
      simp only [Set.indicator_of_mem hx, hd]
    · simp [hx]
  have hI2 : (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) * diagK2Rem D.γ₂ ξ₁ x₁) =
      ∫ x₁ in D.a₁..D.b₁, (φ₂ x₁ - α₂ * u (D.upperGraph x₁)) * diagK2Rem D.γ₂ ξ₁ x₁ := by
    refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
    rw [Set.uIcc_of_le D.hab.le] at hx₁
    have hbd := hbvp.2.2 x₁ hx₁; rw [upperBoundaryOp_apply] at hbd
    have hd : derivX2 u (D.upperGraph x₁) = φ₂ x₁ - α₂ * u (D.upperGraph x₁) := by
      linear_combination hbd
    rw [hd]
  have hI1 : (∫ x₁ in D.a₁..D.b₁,
        derivX2 u (D.lowerGraph x₁) * graphK2Ker D.γ₁ (D.upperGraph ξ₁) x₁) =
      ∫ x₁ in D.a₁..D.b₁,
        (φ₁ x₁ - α₁ * u (D.lowerGraph x₁)) * graphK2Ker D.γ₁ (D.upperGraph ξ₁) x₁ := by
    refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
    rw [Set.uIcc_of_le D.hab.le] at hx₁
    have hbd := hbvp.2.1 x₁ hx₁; rw [lowerBoundaryOp_apply] at hbd
    have hd : derivX2 u (D.lowerGraph x₁) = φ₁ x₁ - α₁ * u (D.lowerGraph x₁) := by
      linear_combination hbd
    rw [hd]
  rw [hcongr2, hI2, hI1] at h13
  linear_combination -hup + h13

/-- **Regularized boundary integral equation `(15)`** (with the paper's typographical
`u(x₁, γ₂(ξ₁))` corrected to `u(ξ₁, γ₂(ξ₁))`): for `α₁ ≠ 0` and `α₂ ≠ 0`,
`u₁(ξ₁) + u₂(ξ₁) + ∫ (kernel15₁ u₁ + kernel15₂ u₂) = rhs15(ξ₁)`. -/
theorem regularization_eq15 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {φ₁ φ₂ : ℝ → ℂ} (hφ₁ : ContDiffOn ℝ 1 φ₁ (Set.Icc D.a₁ D.b₁))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Set.Icc D.a₁ D.b₁)) {u : ℂ → ℂ}
    (hbvp : SatisfiesBVP D α₁ α₂ φ₁ φ₂ u) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    u (D.lowerGraph ξ₁) + u (D.upperGraph ξ₁) +
        ∫ η₁ in D.a₁..D.b₁, (kernel15₁ D α₁ α₂ ξ₁ η₁ * u (D.lowerGraph η₁) +
          kernel15₂ D α₁ α₂ ξ₁ η₁ * u (D.upperGraph η₁)) =
      rhs15 D α₁ α₂ φ₁ φ₂ ξ₁ := by
  have hp1 := regularization_eq15_precursor_lower hD hbvp hξ₁
  have hp2 := regularization_eq15_precursor_upper hD hbvp hξ₁
  let u₁ : ℝ → ℂ := fun x₁ ↦ u (D.lowerGraph x₁)
  let u₂ : ℝ → ℂ := fun x₁ ↦ u (D.upperGraph x₁)
  have hu1_cont : ContinuousOn u₁ (Set.Icc D.a₁ D.b₁) := continuousOn_lowerTrace hbvp.1
  have hu2_cont : ContinuousOn u₂ (Set.Icc D.a₁ D.b₁) := continuousOn_upperTrace hbvp.1
  have hφ1_cont : ContinuousOn φ₁ (Set.Icc D.a₁ D.b₁) := hφ₁.continuousOn
  have hφ2_cont : ContinuousOn φ₂ (Set.Icc D.a₁ D.b₁) := hφ₂.continuousOn
  obtain ⟨Lφ1, hLφ1⟩ := hasCauchyPV_indicator_div_sub_of_contDiffOn hξ₁ hφ₁
  obtain ⟨Lφ2, hLφ2⟩ := hasCauchyPV_indicator_div_sub_of_contDiffOn hξ₁ hφ₂
  obtain ⟨⟨Lu1, hLu1⟩, ⟨Lu2, hLu2⟩⟩ := hasCauchyPV_trace_div_sub hD hbvp.1 hξ₁
  have ho_sub : ∀ {f : ℝ → ℂ}, ContinuousOn f (Set.Icc D.a₁ D.b₁) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn
        ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦ f x₁ / ((x₁ - ξ₁ : ℝ) : ℂ))
        {x₁ : ℝ | η < |ξ₁ - x₁|} := by
    intro f hf
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact integrableOn_indicator_div_sub_outer hη hf
  have ho_φ1 := ho_sub hφ1_cont
  have ho_φ2 := ho_sub hφ2_cont
  have ho_u1 := ho_sub hu1_cont
  have ho_u2 := ho_sub hu2_cont
  have hc_div : ∀ (c : ℂ) {f : ℝ → ℂ}, ContinuousOn f (Set.Icc D.a₁ D.b₁) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn
        ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦ (f x₁ / c) / ((x₁ - ξ₁ : ℝ) : ℂ))
        {x₁ : ℝ | η < |ξ₁ - x₁|} := fun c _ hf ↦
    ho_sub (hf.div_const c)
  have hLφ1_div : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (φ₁ x₁ / α₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ (α₁⁻¹ * Lφ1) := by
    refine (hLφ1.const_mul α₁⁻¹).congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [hx]; ring
  have hLφ2_div : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (φ₂ x₁ / α₂) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ (α₂⁻¹ * Lφ2) := by
    refine (hLφ2.const_mul α₂⁻¹).congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [hx]; ring
  have hL_diff1 : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (φ₁ x₁ - α₁ * u₁ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ (Lφ1 - α₁ * Lu1) := by
    have h1 : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        (α₁ * u₁ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ (α₁ * Lu1) := by
      refine (hLu1.const_mul α₁).congr_ae (ae_of_all _ fun x₁ ↦ ?_)
      by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [hx, u₁]; ring
    have h1_o : ∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn
        ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦ (α₁ * u₁ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ))
        {x₁ : ℝ | η < |ξ₁ - x₁|} := ho_sub (continuousOn_const.mul hu1_cont)
    refine (hLφ1.sub h1 ho_φ1 h1_o).congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [hx, u₁, sub_div]
  have hL_diff2 : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (φ₂ x₁ - α₂ * u₂ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ (Lφ2 - α₂ * Lu2) := by
    have h2 : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        (α₂ * u₂ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ (α₂ * Lu2) := by
      refine (hLu2.const_mul α₂).congr_ae (ae_of_all _ fun x₁ ↦ ?_)
      by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [hx, u₂]; ring
    have h2_o : ∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn
        ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦ (α₂ * u₂ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ))
        {x₁ : ℝ | η < |ξ₁ - x₁|} := ho_sub (continuousOn_const.mul hu2_cont)
    refine (hLφ2.sub h2 ho_φ2 h2_o).congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [hx, u₂, sub_div]
  have hLφ_diff : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (φ₁ x₁ / α₁ - φ₂ x₁ / α₂) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ (α₁⁻¹ * Lφ1 - α₂⁻¹ * Lφ2) := by
    refine (hLφ1_div.sub hLφ2_div (hc_div α₁ hφ1_cont) (hc_div α₂ hφ2_cont)).congr_ae
      (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [hx, sub_div]
  let g₁ : ℝ → ℂ := fun η₁ ↦
    (φ₁ η₁ - α₁ * u₁ η₁) * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ))
  let g₂ : ℝ → ℂ := fun η₁ ↦
    (φ₂ η₁ - α₂ * u₂ η₁) * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ))
  have hg1_jm := (integrableOn_jacMul hD (g := fun η₁ ↦ φ₁ η₁ - α₁ * u₁ η₁)
    (hφ1_cont.sub (continuousOn_const.mul hu1_cont))).1
  have hg2_jm := (integrableOn_jacMul hD (g := fun η₁ ↦ φ₂ η₁ - α₂ * u₂ η₁)
    (hφ2_cont.sub (continuousOn_const.mul hu2_cont))).2
  have hV1 := hasCauchyPV_kernelV_integral (γ_target := D.γ₁) (γ_src := D.γ₁) (g := g₁)
    hξ₁ hD.1 D.continuous_lower D.continuous_lower D.differentiable_lower
    (fun c d hc hd ↦ by obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩)
    (Or.inl rfl) hg1_jm.1 hg1_jm.2
  have hV2 := hasCauchyPV_kernelV_integral (γ_target := D.γ₁) (γ_src := D.γ₂) (g := g₂)
    hξ₁ hD.1 D.continuous_lower D.continuous_upper D.differentiable_lower
    (fun c d hc hd ↦ by obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩)
    (Or.inr (Or.inl D.lower_lt_upper)) hg2_jm.1 hg2_jm.2
  have ho_V : ∀ {γ_src : ℝ → ℝ} {g : ℝ → ℂ}, ContinuousOn γ_src (Set.Icc D.a₁ D.b₁) →
      IntegrableOn g (Set.Icc D.a₁ D.b₁) → ∀ (c : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn
        ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
          c * (∫ η₁ in D.a₁..D.b₁, g η₁ * kernelV D.γ₁ γ_src η₁ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ))
        {x₁ : ℝ | η < |ξ₁ - x₁|} := by
    intro γ_src g hgs_cont hg_int c
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hi := (integrableOn_kernelV_integral_div_sub (ξ₁ := ξ₁) D.hab.le hη
      D.continuous_lower hgs_cont hg_int).const_mul c
    rw [integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet]
    refine IntegrableOn.congr_fun hi (fun x₁ _ ↦ ?_)
      (measurableSet_Icc.inter (measurableSet_outer_gt_reg ξ₁ η))
    simp [mul_div_assoc]
  have hV1_2 : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (2 * ∫ η₁ in D.a₁..D.b₁, g₁ η₁ * kernelV D.γ₁ D.γ₁ η₁ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (2 * ∫ η₁ in D.a₁..D.b₁, g₁ η₁ * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) := by
    refine (hV1.const_mul 2).congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [hx, mul_div_assoc]
  have hV2_2 : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (2 * ∫ η₁ in D.a₁..D.b₁, g₂ η₁ * kernelV D.γ₁ D.γ₂ η₁ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (2 * ∫ η₁ in D.a₁..D.b₁, g₂ η₁ * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) := by
    refine (hV2.const_mul 2).congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [hx, mul_div_assoc]
  have hu_sub_eq : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (u₁ x₁ - u₂ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁ (Lu1 - Lu2) := by
    refine (hLu1.sub hLu2 ho_u1 ho_u2).congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁ <;> simp [hx, u₁, u₂, sub_div]
  have hV_sub : HasCauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (u₁ x₁ - u₂ x₁) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁
      (2 * (∫ η₁ in D.a₁..D.b₁, g₁ η₁ * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) -
        2 * (∫ η₁ in D.a₁..D.b₁, g₂ η₁ * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁)) := by
    have hdiff := hV1_2.sub hV2_2 (ho_V D.continuous_lower hg1_jm.1 2)
      (ho_V D.continuous_upper hg2_jm.1 2)
    refine hdiff.congr_ae ?_
    have hnull : volume ({D.a₁, D.b₁} : Set ℝ) = 0 :=
      (Set.toFinite ({D.a₁, D.b₁} : Set ℝ)).measure_zero volume
    filter_upwards [compl_mem_ae_iff.2 hnull] with x₁ hx_n
    by_cases hx : x₁ ∈ Set.Icc D.a₁ D.b₁
    · have hx_oo : x₁ ∈ Set.Ioo D.a₁ D.b₁ := by
        have hne1 : x₁ ≠ D.a₁ := fun h ↦ hx_n (by simp [h])
        have hne2 : x₁ ≠ D.b₁ := fun h ↦ hx_n (by simp [h])
        exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hne1), lt_of_le_of_ne hx.2 hne2⟩
      have h14 := regularization_eq14_bvp hD hbvp hx_oo
      simp only [Set.indicator_of_mem hx, u₁, u₂, g₁, g₂]
      have hs1 : (∫ η₁ in D.a₁..D.b₁, g₁ η₁ * kernelV D.γ₁ D.γ₁ η₁ x₁) =
          ∫ η₁ in D.a₁..D.b₁, (φ₁ η₁ - α₁ * u (D.lowerGraph η₁)) *
            kernelV D.γ₁ D.γ₁ η₁ x₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun η₁ _ ↦ by simp only [g₁, u₁]; ring
      have hs2 : (∫ η₁ in D.a₁..D.b₁, g₂ η₁ * kernelV D.γ₁ D.γ₂ η₁ x₁) =
          ∫ η₁ in D.a₁..D.b₁, (φ₂ η₁ - α₂ * u (D.upperGraph η₁)) *
            kernelV D.γ₁ D.γ₂ η₁ x₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun η₁ _ ↦ by simp only [g₂, u₂]; ring
      rw [h14, ← hs1, ← hs2]
      ring
    · simp [hx]
  have hLu_diff : Lu1 - Lu2 =
      2 * (∫ η₁ in D.a₁..D.b₁, g₁ η₁ * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) -
        2 * (∫ η₁ in D.a₁..D.b₁, g₂ η₁ * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) :=
    hu_sub_eq.unique hV_sub
  rw [hL_diff1.cauchyPV_eq] at hp1
  rw [hL_diff2.cauchyPV_eq] at hp2
  have hu1_jm := (integrableOn_jacMul hD hu1_cont).1
  have hu2_jm := (integrableOn_jacMul hD hu2_cont).2
  have hφ1_jm := (integrableOn_jacMul hD hφ1_cont).1
  have hφ2_jm := (integrableOn_jacMul hD hφ2_cont).2
  have hsplit_VPV₁ : (∫ η₁ in D.a₁..D.b₁, g₁ η₁ * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) =
      (∫ η₁ in D.a₁..D.b₁, φ₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) -
        α₁ * ∫ η₁ in D.a₁..D.b₁, u₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁ := by
    have hi1 : IntervalIntegrable (fun η₁ ↦
        φ₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) volume D.a₁ D.b₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
        (integrableOn_mul_kernelVPV hξ₁ hD.1 D.continuous_lower D.continuous_lower
          D.differentiable_lower (fun c d hc hd ↦ by
            obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩)
          (Or.inl rfl) hφ1_jm.1 hφ1_jm.2)
    have hi2 : IntervalIntegrable (fun η₁ ↦
        u₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) volume D.a₁ D.b₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
        (integrableOn_mul_kernelVPV hξ₁ hD.1 D.continuous_lower D.continuous_lower
          D.differentiable_lower (fun c d hc hd ↦ by
            obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩)
          (Or.inl rfl) hu1_jm.1 hu1_jm.2)
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 (hi2.const_mul α₁)]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ ?_
    simp only [g₁]; ring
  have hsplit_VPV₂ : (∫ η₁ in D.a₁..D.b₁, g₂ η₁ * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) =
      (∫ η₁ in D.a₁..D.b₁, φ₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) -
        α₂ * ∫ η₁ in D.a₁..D.b₁, u₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁ := by
    have hi1 : IntervalIntegrable (fun η₁ ↦
        φ₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) volume D.a₁ D.b₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
        (integrableOn_mul_kernelVPV hξ₁ hD.1 D.continuous_lower D.continuous_upper
          D.differentiable_lower (fun c d hc hd ↦ by
            obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩)
          (Or.inr (Or.inl D.lower_lt_upper)) hφ2_jm.1 hφ2_jm.2)
    have hi2 : IntervalIntegrable (fun η₁ ↦
        u₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) volume D.a₁ D.b₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
        (integrableOn_mul_kernelVPV hξ₁ hD.1 D.continuous_lower D.continuous_upper
          D.differentiable_lower (fun c d hc hd ↦ by
            obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩)
          (Or.inr (Or.inl D.lower_lt_upper)) hu2_jm.1 hu2_jm.2)
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 (hi2.const_mul α₂)]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ ?_
    simp only [g₂]; ring
  have hdiag1_φ : IntervalIntegrable (fun η₁ ↦ φ₁ η₁ * diagK2Rem D.γ₁ ξ₁ η₁) volume D.a₁ D.b₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
      (integrableOn_mul_continuousOn hφ1_cont (integrableOn_diagK2Rem hξ₁ hD.1 D.continuous_lower
        D.differentiable_lower D.integrable_deriv_lower fun c d hc hd ↦ by
          obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩))
  have hdiag1_u : IntervalIntegrable (fun η₁ ↦ u₁ η₁ * diagK2Rem D.γ₁ ξ₁ η₁) volume D.a₁ D.b₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
      (integrableOn_mul_continuousOn hu1_cont (integrableOn_diagK2Rem hξ₁ hD.1 D.continuous_lower
        D.differentiable_lower D.integrable_deriv_lower fun c d hc hd ↦ by
          obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩))
  have hdiag2_φ : IntervalIntegrable (fun η₁ ↦ φ₂ η₁ * diagK2Rem D.γ₂ ξ₁ η₁) volume D.a₁ D.b₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
      (integrableOn_mul_continuousOn hφ2_cont (integrableOn_diagK2Rem hξ₁ hD.1 D.continuous_upper
        D.differentiable_upper D.integrable_deriv_upper fun c d hc hd ↦ by
          obtain ⟨C, hC_nn, _, hC2⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC2⟩))
  have hdiag2_u : IntervalIntegrable (fun η₁ ↦ u₂ η₁ * diagK2Rem D.γ₂ ξ₁ η₁) volume D.a₁ D.b₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
      (integrableOn_mul_continuousOn hu2_cont (integrableOn_diagK2Rem hξ₁ hD.1 D.continuous_upper
        D.differentiable_upper D.integrable_deriv_upper fun c d hc hd ↦ by
          obtain ⟨C, hC_nn, _, hC2⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC2⟩))
  have hoff_12_int : IntegrableOn (fun η₁ ↦ graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁)
      (Set.Icc D.a₁ D.b₁) :=
    graphK2Ker_integrableOn_far D.continuous_upper D.integrable_deriv_upper D.hab.le le_rfl le_rfl
      fun η₁ _ h0 ↦ by
        have hre : η₁ = ξ₁ := by simpa using congrArg Complex.re h0
        subst hre
        have him : D.γ₂ η₁ = D.γ₁ η₁ := by simpa using congrArg Complex.im h0
        exact (D.lower_lt_upper η₁ hξ₁).ne' him
  have hoff_21_int : IntegrableOn (fun η₁ ↦ graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁)
      (Set.Icc D.a₁ D.b₁) :=
    graphK2Ker_integrableOn_far D.continuous_lower D.integrable_deriv_lower D.hab.le le_rfl le_rfl
      fun η₁ _ h0 ↦ by
        have hre : η₁ = ξ₁ := by simpa using congrArg Complex.re h0
        subst hre
        have him : D.γ₁ η₁ = D.γ₂ η₁ := by simpa using congrArg Complex.im h0
        exact (D.lower_lt_upper η₁ hξ₁).ne him
  have hoff12_φ : IntervalIntegrable (fun η₁ ↦ φ₂ η₁ * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁)
      volume D.a₁ D.b₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
      (integrableOn_mul_continuousOn hφ2_cont hoff_12_int)
  have hoff12_u : IntervalIntegrable (fun η₁ ↦ u₂ η₁ * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁)
      volume D.a₁ D.b₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
      (integrableOn_mul_continuousOn hu2_cont hoff_12_int)
  have hoff21_φ : IntervalIntegrable (fun η₁ ↦ φ₁ η₁ * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁)
      volume D.a₁ D.b₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
      (integrableOn_mul_continuousOn hφ1_cont hoff_21_int)
  have hoff21_u : IntervalIntegrable (fun η₁ ↦ u₁ η₁ * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁)
      volume D.a₁ D.b₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
      (integrableOn_mul_continuousOn hu1_cont hoff_21_int)
  have hsp_d1 : (∫ η₁ in D.a₁..D.b₁, (φ₁ η₁ - α₁ * u₁ η₁) * diagK2Rem D.γ₁ ξ₁ η₁) =
      (∫ η₁ in D.a₁..D.b₁, φ₁ η₁ * diagK2Rem D.γ₁ ξ₁ η₁) -
        α₁ * ∫ η₁ in D.a₁..D.b₁, u₁ η₁ * diagK2Rem D.γ₁ ξ₁ η₁ := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hdiag1_φ (hdiag1_u.const_mul α₁)]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ by ring
  have hsp_d2 : (∫ η₁ in D.a₁..D.b₁, (φ₂ η₁ - α₂ * u₂ η₁) * diagK2Rem D.γ₂ ξ₁ η₁) =
      (∫ η₁ in D.a₁..D.b₁, φ₂ η₁ * diagK2Rem D.γ₂ ξ₁ η₁) -
        α₂ * ∫ η₁ in D.a₁..D.b₁, u₂ η₁ * diagK2Rem D.γ₂ ξ₁ η₁ := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hdiag2_φ (hdiag2_u.const_mul α₂)]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ by ring
  have hsp_o12 : (∫ η₁ in D.a₁..D.b₁,
        (φ₂ η₁ - α₂ * u₂ η₁) * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁) =
      (∫ η₁ in D.a₁..D.b₁, φ₂ η₁ * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁) -
        α₂ * ∫ η₁ in D.a₁..D.b₁, u₂ η₁ * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁ := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hoff12_φ (hoff12_u.const_mul α₂)]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ by ring
  have hsp_o21 : (∫ η₁ in D.a₁..D.b₁,
        (φ₁ η₁ - α₁ * u₁ η₁) * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁) =
      (∫ η₁ in D.a₁..D.b₁, φ₁ η₁ * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁) -
        α₁ * ∫ η₁ in D.a₁..D.b₁, u₁ η₁ * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁ := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hoff21_φ (hoff21_u.const_mul α₁)]
    refine intervalIntegral.integral_congr fun η₁ _ ↦ by ring
  have hi_vpv1_u : IntervalIntegrable (fun η₁ ↦
      u₁ η₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
        kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) volume D.a₁ D.b₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
      (integrableOn_mul_kernelVPV hξ₁ hD.1 D.continuous_lower D.continuous_lower
        D.differentiable_lower (fun c d hc hd ↦ by
          obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩)
        (Or.inl rfl) hu1_jm.1 hu1_jm.2)
  have hi_vpv2_u : IntervalIntegrable (fun η₁ ↦
      u₂ η₁ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
        kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) volume D.a₁ D.b₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le D.hab.le).2
      (integrableOn_mul_kernelVPV hξ₁ hD.1 D.continuous_lower D.continuous_upper
        D.differentiable_lower (fun c d hc hd ↦ by
          obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd; exact ⟨C, hC_nn, hC1⟩)
        (Or.inr (Or.inl D.lower_lt_upper)) hu2_jm.1 hu2_jm.2)
  have hk1_int : IntervalIntegrable
      (fun η₁ ↦ kernel15₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁) volume D.a₁ D.b₁ := by
    have hsum := ((hi_vpv1_u.const_mul (2 * Complex.I * α₁ / Real.pi)).add
      (hdiag1_u.const_mul 2)).add (hoff21_u.const_mul (2 * α₁ / α₂))
    refine hsum.congr (fun η₁ _ ↦ ?_)
    simp only [kernel15₁_apply]; ring
  have hk2_int : IntervalIntegrable
      (fun η₁ ↦ kernel15₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁) volume D.a₁ D.b₁ := by
    have hsum := ((hi_vpv2_u.const_mul (-(2 * Complex.I * α₂ / Real.pi))).sub
      (hoff12_u.const_mul (2 * α₂ / α₁))).sub (hdiag2_u.const_mul 2)
    refine hsum.congr (fun η₁ _ ↦ ?_)
    simp only [kernel15₂_apply]; ring
  have hk1_eq : (∫ η₁ in D.a₁..D.b₁, kernel15₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁) =
      (2 * Complex.I * α₁ / Real.pi) * (∫ η₁ in D.a₁..D.b₁, u₁ η₁ *
        (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) +
        2 * (∫ η₁ in D.a₁..D.b₁, u₁ η₁ * diagK2Rem D.γ₁ ξ₁ η₁) +
        (2 * α₁ / α₂) * (∫ η₁ in D.a₁..D.b₁, u₁ η₁ * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁) := by
    have h1 := ((hi_vpv1_u.const_mul (2 * Complex.I * α₁ / Real.pi)).add
      (hdiag1_u.const_mul 2))
    rw [show (∫ η₁ in D.a₁..D.b₁, kernel15₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁) =
        ∫ η₁ in D.a₁..D.b₁, ((2 * Complex.I * α₁ / Real.pi) * (u₁ η₁ *
          (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) +
          2 * (u₁ η₁ * diagK2Rem D.γ₁ ξ₁ η₁)) +
          (2 * α₁ / α₂) * (u₁ η₁ * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁) from
      intervalIntegral.integral_congr fun η₁ _ ↦ by simp only [kernel15₁_apply]; ring]
    rw [intervalIntegral.integral_add h1 (hoff21_u.const_mul (2 * α₁ / α₂)),
      intervalIntegral.integral_add (hi_vpv1_u.const_mul _) (hdiag1_u.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hk2_eq : (∫ η₁ in D.a₁..D.b₁, kernel15₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁) =
      -(2 * Complex.I * α₂ / Real.pi) * (∫ η₁ in D.a₁..D.b₁, u₂ η₁ *
        (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) -
        (2 * α₂ / α₁) * (∫ η₁ in D.a₁..D.b₁, u₂ η₁ * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁) -
        2 * (∫ η₁ in D.a₁..D.b₁, u₂ η₁ * diagK2Rem D.γ₂ ξ₁ η₁) := by
    have h1 := ((hi_vpv2_u.const_mul (-(2 * Complex.I * α₂ / Real.pi))).sub
      (hoff12_u.const_mul (2 * α₂ / α₁)))
    rw [show (∫ η₁ in D.a₁..D.b₁, kernel15₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁) =
        ∫ η₁ in D.a₁..D.b₁, (-(2 * Complex.I * α₂ / Real.pi) * (u₂ η₁ *
          (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) -
          (2 * α₂ / α₁) * (u₂ η₁ * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁)) -
          2 * (u₂ η₁ * diagK2Rem D.γ₂ ξ₁ η₁) from
      intervalIntegral.integral_congr fun η₁ _ ↦ by simp only [kernel15₂_apply]; ring]
    rw [intervalIntegral.integral_sub h1 (hdiag2_u.const_mul 2),
      intervalIntegral.integral_sub (hi_vpv2_u.const_mul _) (hoff12_u.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add hk1_int hk2_int]
  change u₁ ξ₁ + u₂ ξ₁ + ((∫ η₁ in D.a₁..D.b₁, kernel15₁ D α₁ α₂ ξ₁ η₁ * u₁ η₁) +
    (∫ η₁ in D.a₁..D.b₁, kernel15₂ D α₁ α₂ ξ₁ η₁ * u₂ η₁)) = rhs15 D α₁ α₂ φ₁ φ₂ ξ₁
  rw [hk1_eq, hk2_eq, rhs15_apply, hLφ_diff.cauchyPV_eq]
  change φ₁ ξ₁ - α₁ * u₁ ξ₁ = _ at hp1
  change φ₂ ξ₁ - α₂ * u₂ ξ₁ = _ at hp2
  rw [hsp_d1, hsp_o12] at hp1
  rw [hsp_d2, hsp_o21] at hp2
  rw [hsplit_VPV₁, hsplit_VPV₂] at hLu_diff
  have hp1_div := congrArg (· / α₁) hp1
  have hp2_div := congrArg (· / α₂) hp2
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hα₁, hα₂, hpi0] at hp1_div hp2_div hLu_diff ⊢
  linear_combination -(α₂ * hp1_div) - α₁ * hp2_div + Complex.I * α₁ * α₂ * hLu_diff

end Papers.arxiv_0807_1697

end
