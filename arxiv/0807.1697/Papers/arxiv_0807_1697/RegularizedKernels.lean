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
public import Papers.arxiv_0807_1697.Regularization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_0807_1697.KernelInterchange

/-!
# Regularity of the Kernels and Forcing Terms in Theorem 3 of `arXiv:0807.1697v1`

Establishes interior `[c, d] ⊂ (a₁, b₁)` `L¹([a₁, b₁])`-continuity and forcing-term regularity for
the kernels and right-hand sides appearing in `(14)` and `(15)`:

* `l1_continuousOn_diagK2Rem` and `continuousOn_diagK2Rem_integral`: weak-singularity
  `L¹`-continuity of the diagonal remainder `diagK2Rem` via
  `l1_continuousOn_of_interior_radial_bound`.
* `l1_continuousOn_graphK2Ker_offdiag` and `continuousOn_graphK2Ker_offdiag_integral`:
  `L¹`-continuity of the off-diagonal `K₂` pullback `graphK2Ker` via uniform continuity on
  `[c, d] × [a₁, b₁]`.
* `l1_continuousOn_kernel14₁`, `l1_continuousOn_kernel14₂`, `l1_continuousOn_kernel15₁`,
  `l1_continuousOn_kernel15₂`, `continuousOn_rhs14`, `continuousOn_rhs15`, and
  `theorem_three_regularization` (Theorem 3).

## Main declarations

* `Papers.«arxiv-0807.1697».IsL1ContinuousOnIcc`
* `Papers.«arxiv-0807.1697».l1_continuousOn_diagK2Rem`
* `Papers.«arxiv-0807.1697».continuousOn_diagK2Rem_integral`
* `Papers.«arxiv-0807.1697».l1_continuousOn_graphK2Ker_offdiag`
* `Papers.«arxiv-0807.1697».continuousOn_graphK2Ker_offdiag_integral`
* `Papers.«arxiv-0807.1697».l1_continuousOn_kernel14₁`, `...kernel14₂`, `...kernel15₁`,
  `...kernel15₂`
* `Papers.«arxiv-0807.1697».continuousOn_rhs14`, `Papers.«arxiv-0807.1697».continuousOn_rhs15`
* `Papers.«arxiv-0807.1697».theorem_three_regularization`

## Source correspondence

* `arXiv:0807.1697v1`, Regularization (equations `(14)`, `(15)`, Theorem 3).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`) for equation `(15)`'s
left-hand side typo `u(x₁, γ₂(ξ₁))`, nonzero hypotheses `α₁, α₂ ≠ 0`, and endpoint-singularity
notes on `unitDiscDomain`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### `L¹([a₁, b₁])`-continuity on `[c, d]` and closure properties -/

/-- A complex kernel `K : ℝ → ℝ → ℂ` is `L¹([a₁, b₁])`-continuous on `[c, d]` when every slice
`K ξ₁` (`ξ₁ ∈ [c, d]`) is integrable on `[a₁, b₁]` and `ξ₁ ↦ K ξ₁` is continuous in
`L¹([a₁, b₁])`. -/
def IsL1ContinuousOnIcc (a₁ b₁ c d : ℝ) (K : ℝ → ℝ → ℂ) : Prop :=
  (∀ ξ₁ ∈ Set.Icc c d, IntegrableOn (K ξ₁) (Set.Icc a₁ b₁)) ∧
    ∀ ξ₀ ∈ Set.Icc c d, ∀ ε > 0, ∃ δ > 0, ∀ ξ₁ ∈ Set.Icc c d, |ξ₁ - ξ₀| < δ →
      ∫ η₁ in Set.Icc a₁ b₁, ‖K ξ₁ η₁ - K ξ₀ η₁‖ < ε

/-- Definitional formula for `IsL1ContinuousOnIcc`. -/
theorem isL1ContinuousOnIcc_def (a₁ b₁ c d : ℝ) (K : ℝ → ℝ → ℂ) :
    IsL1ContinuousOnIcc a₁ b₁ c d K =
      ((∀ ξ₁ ∈ Set.Icc c d, IntegrableOn (K ξ₁) (Set.Icc a₁ b₁)) ∧
        ∀ ξ₀ ∈ Set.Icc c d, ∀ ε > 0, ∃ δ > 0, ∀ ξ₁ ∈ Set.Icc c d, |ξ₁ - ξ₀| < δ →
          ∫ η₁ in Set.Icc a₁ b₁, ‖K ξ₁ η₁ - K ξ₀ η₁‖ < ε) := by
  rfl

@[simp]
theorem isL1ContinuousOnIcc_iff (a₁ b₁ c d : ℝ) (K : ℝ → ℝ → ℂ) :
    IsL1ContinuousOnIcc a₁ b₁ c d K ↔
      (∀ ξ₁ ∈ Set.Icc c d, IntegrableOn (K ξ₁) (Set.Icc a₁ b₁)) ∧
        ∀ ξ₀ ∈ Set.Icc c d, ∀ ε > 0, ∃ δ > 0, ∀ ξ₁ ∈ Set.Icc c d, |ξ₁ - ξ₀| < δ →
          ∫ η₁ in Set.Icc a₁ b₁, ‖K ξ₁ η₁ - K ξ₀ η₁‖ < ε := by
  rfl

theorem IsL1ContinuousOnIcc.integrableOn {a₁ b₁ c d : ℝ} {K : ℝ → ℝ → ℂ}
    (hK : IsL1ContinuousOnIcc a₁ b₁ c d K) {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Icc c d) :
    IntegrableOn (K ξ₁) (Set.Icc a₁ b₁) :=
  hK.1 ξ₁ hξ₁

theorem IsL1ContinuousOnIcc.add {a₁ b₁ c d : ℝ} {K₁ K₂ : ℝ → ℝ → ℂ}
    (hK₁ : IsL1ContinuousOnIcc a₁ b₁ c d K₁) (hK₂ : IsL1ContinuousOnIcc a₁ b₁ c d K₂) :
    IsL1ContinuousOnIcc a₁ b₁ c d (fun ξ₁ η₁ ↦ K₁ ξ₁ η₁ + K₂ ξ₁ η₁) := by
  refine ⟨fun ξ₁ hξ₁ ↦ (hK₁.1 ξ₁ hξ₁).add (hK₂.1 ξ₁ hξ₁), fun ξ₀ hξ₀ ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := hK₁.2 ξ₀ hξ₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := hK₂.2 ξ₀ hξ₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ξ₁ hξ₁ hdist ↦ ?_⟩
  have hi1 : IntegrableOn (fun η₁ ↦ ‖K₁ ξ₁ η₁ - K₁ ξ₀ η₁‖) (Set.Icc a₁ b₁) :=
    ((hK₁.1 ξ₁ hξ₁).sub (hK₁.1 ξ₀ hξ₀)).norm
  have hi2 : IntegrableOn (fun η₁ ↦ ‖K₂ ξ₁ η₁ - K₂ ξ₀ η₁‖) (Set.Icc a₁ b₁) :=
    ((hK₂.1 ξ₁ hξ₁).sub (hK₂.1 ξ₀ hξ₀)).norm
  have hi0 : IntegrableOn (fun η₁ ↦ ‖K₁ ξ₁ η₁ + K₂ ξ₁ η₁ - (K₁ ξ₀ η₁ + K₂ ξ₀ η₁)‖)
      (Set.Icc a₁ b₁) :=
    (((hK₁.1 ξ₁ hξ₁).add (hK₂.1 ξ₁ hξ₁)).sub ((hK₁.1 ξ₀ hξ₀).add (hK₂.1 ξ₀ hξ₀))).norm
  have hle : (∫ η₁ in Set.Icc a₁ b₁, ‖K₁ ξ₁ η₁ + K₂ ξ₁ η₁ - (K₁ ξ₀ η₁ + K₂ ξ₀ η₁)‖) ≤
      (∫ η₁ in Set.Icc a₁ b₁, ‖K₁ ξ₁ η₁ - K₁ ξ₀ η₁‖) +
        (∫ η₁ in Set.Icc a₁ b₁, ‖K₂ ξ₁ η₁ - K₂ ξ₀ η₁‖) := by
    rw [← integral_add hi1 hi2]
    refine setIntegral_mono_on hi0 (hi1.add hi2) measurableSet_Icc fun η₁ _ ↦ ?_
    calc ‖K₁ ξ₁ η₁ + K₂ ξ₁ η₁ - (K₁ ξ₀ η₁ + K₂ ξ₀ η₁)‖
        = ‖(K₁ ξ₁ η₁ - K₁ ξ₀ η₁) + (K₂ ξ₁ η₁ - K₂ ξ₀ η₁)‖ := by ring_nf
      _ ≤ ‖K₁ ξ₁ η₁ - K₁ ξ₀ η₁‖ + ‖K₂ ξ₁ η₁ - K₂ ξ₀ η₁‖ := norm_add_le _ _
  linarith [h1 ξ₁ hξ₁ (hdist.trans_le (min_le_left _ _)),
    h2 ξ₁ hξ₁ (hdist.trans_le (min_le_right _ _))]

theorem IsL1ContinuousOnIcc.neg {a₁ b₁ c d : ℝ} {K : ℝ → ℝ → ℂ}
    (hK : IsL1ContinuousOnIcc a₁ b₁ c d K) :
    IsL1ContinuousOnIcc a₁ b₁ c d (fun ξ₁ η₁ ↦ -K ξ₁ η₁) := by
  refine ⟨fun ξ₁ hξ₁ ↦ (hK.1 ξ₁ hξ₁).neg, fun ξ₀ hξ₀ ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hlt⟩ := hK.2 ξ₀ hξ₀ ε hε
  refine ⟨δ, hδ, fun ξ₁ hξ₁ hdist ↦ ?_⟩
  have heq : (fun η₁ ↦ ‖-K ξ₁ η₁ - -K ξ₀ η₁‖) = fun η₁ ↦ ‖K ξ₁ η₁ - K ξ₀ η₁‖ := by
    ext η₁; rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, norm_sub_rev]
  rw [heq]
  exact hlt ξ₁ hξ₁ hdist

theorem IsL1ContinuousOnIcc.sub {a₁ b₁ c d : ℝ} {K₁ K₂ : ℝ → ℝ → ℂ}
    (hK₁ : IsL1ContinuousOnIcc a₁ b₁ c d K₁) (hK₂ : IsL1ContinuousOnIcc a₁ b₁ c d K₂) :
    IsL1ContinuousOnIcc a₁ b₁ c d (fun ξ₁ η₁ ↦ K₁ ξ₁ η₁ - K₂ ξ₁ η₁) := by
  simpa only [sub_eq_add_neg] using hK₁.add hK₂.neg

theorem IsL1ContinuousOnIcc.const_mul {a₁ b₁ c d : ℝ} (m : ℂ) {K : ℝ → ℝ → ℂ}
    (hK : IsL1ContinuousOnIcc a₁ b₁ c d K) :
    IsL1ContinuousOnIcc a₁ b₁ c d (fun ξ₁ η₁ ↦ m * K ξ₁ η₁) := by
  refine ⟨fun ξ₁ hξ₁ ↦ (hK.1 ξ₁ hξ₁).const_mul m, fun ξ₀ hξ₀ ε hε ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm; exact ⟨1, zero_lt_one, fun _ _ _ ↦ by simpa⟩
  · have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
    obtain ⟨δ, hδ, hlt⟩ := hK.2 ξ₀ hξ₀ (ε / ‖m‖) (div_pos hε hm_pos)
    refine ⟨δ, hδ, fun ξ₁ hξ₁ hdist ↦ ?_⟩
    have heq : (fun η₁ ↦ ‖m * K ξ₁ η₁ - m * K ξ₀ η₁‖) =
        fun η₁ ↦ ‖m‖ * ‖K ξ₁ η₁ - K ξ₀ η₁‖ := by
      ext η₁; rw [← mul_sub, norm_mul]
    rw [heq, integral_const_mul]
    exact (mul_lt_mul_of_pos_left (hlt ξ₁ hξ₁ hdist) hm_pos).trans_eq
      (mul_div_cancel₀ ε hm_pos.ne')

private lemma continuousOn_integral_of_l1_Icc {H : ℝ → ℝ → ℂ} {a₁ b₁ c d : ℝ} (hab : a₁ ≤ b₁)
    (hH : IsL1ContinuousOnIcc a₁ b₁ c d H) :
    ContinuousOn (fun ξ₁ : ℝ ↦ ∫ η₁ in a₁..b₁, H ξ₁ η₁) (Set.Icc c d) := by
  rw [Metric.continuousOn_iff]
  intro ξ₀ hξ₀ ε hε
  obtain ⟨δ, hδ, hlt⟩ := hH.2 ξ₀ hξ₀ ε hε
  refine ⟨δ, hδ, fun ξ₁ hξ₁ hdist ↦ ?_⟩
  rw [dist_eq_norm, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← integral_sub (hH.1 ξ₁ hξ₁) (hH.1 ξ₀ hξ₀)]
  exact (norm_integral_le_integral_norm _).trans_lt
    (hlt ξ₁ hξ₁ (by simpa [Real.dist_eq] using hdist))

private lemma integrableOn_mul_continuousOn_reg {g k : ℝ → ℂ} {a₁ b₁ : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a₁ b₁)) (hk_int : IntegrableOn k (Set.Icc a₁ b₁)) :
    IntegrableOn (fun x₁ : ℝ ↦ g x₁ * k x₁) (Set.Icc a₁ b₁) := by
  have h := hk_int.mul_continuousOn hg_cont isCompact_Icc
  exact h.congr_fun (fun x₁ _ ↦ mul_comm _ _) measurableSet_Icc

private lemma integrableOn_jacMul_reg {D : VerticalConvexDomain} {α : ℝ}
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
    refine ⟨integrableOn_mul_continuousOn_reg hg_cont hj_int, fun c d hc hd ↦ ?_⟩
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

/-! ### `L¹`-continuity of `diagK2Rem` and `graphK2Ker` on `[c, d] ⊂ (a₁, b₁)` -/

/-- Interior `[c, d] ⊂ (a₁, b₁)` `L¹`-continuity of
`ξ₁ ↦ (η₁ ↦ g η₁ * diagK2Rem γ ξ₁ η₁)` on `[a₁, b₁]` for continuous `g`. -/
theorem l1_continuousOn_diagK2Rem {γ : ℝ → ℝ} {g : ℝ → ℂ} {a₁ b₁ c d α : ℝ}
    (hac : a₁ < c) (hdb : d < b₁) (hα : 0 < α)
    (hγ_cont : ContinuousOn γ (Set.Icc a₁ b₁))
    (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_d_int : IntegrableOn (deriv γ) (Set.Icc a₁ b₁))
    (hγ_h : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c' d', ∀ y ∈ Set.Icc c' d', |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α)
    (hg_cont : ContinuousOn g (Set.Icc a₁ b₁)) :
    IsL1ContinuousOnIcc a₁ b₁ c d (fun ξ₁ η₁ ↦ g η₁ * diagK2Rem γ ξ₁ η₁) := by
  rcases lt_or_ge d c with hdc | hcd
  · exact ⟨fun ξ₁ hξ₁ ↦ False.elim (by linarith [hξ₁.1, hξ₁.2, hdc]),
      fun ξ₀ hξ₀ ↦ False.elim (by linarith [hξ₀.1, hξ₀.2, hdc])⟩
  set c' := (a₁ + c) / 2
  set d' := (d + b₁) / 2
  have hac' : a₁ < c' := by dsimp [c']; linarith
  have hc'c : c' < c := by dsimp [c']; linarith
  have hdd' : d < d' := by dsimp [d']; linarith
  have hd'b : d' < b₁ := by dsimp [d']; linarith
  have hc'd' : c' ≤ d' := by linarith
  have hab : a₁ ≤ b₁ := by linarith
  have hsub' : Set.Icc c' d' ⊆ Set.Ioo a₁ b₁ := fun x hx ↦
    ⟨hac'.trans_le hx.1, hx.2.trans_lt hd'b⟩
  obtain ⟨C, hC_nn, hC⟩ := hγ_h c' d' hac' hd'b
  have hγ_d_cont : ContinuousOn (deriv γ) (Set.Ioo a₁ b₁) := continuousOn_deriv_of_holder hα hγ_h
  obtain ⟨zm, _, hzm⟩ := isCompact_Icc.exists_isMaxOn ⟨c', Set.left_mem_Icc.mpr hc'd'⟩
    (hγ_d_cont.mono hsub').norm
  set M := max |deriv γ zm| 0
  have hM : ∀ x ∈ Set.Icc c' d', |deriv γ x| ≤ M := fun x hx ↦
    (isMaxOn_iff.mp hzm x hx).trans (le_max_left _ _)
  obtain ⟨zg, _, hzg⟩ := isCompact_Icc.exists_isMaxOn ⟨a₁, Set.left_mem_Icc.mpr hab⟩ hg_cont.norm
  set Mg := max ‖g zg‖ 0
  have hMg : ∀ η₁ ∈ Set.Icc a₁ b₁, ‖g η₁‖ ≤ Mg := fun η₁ hη₁ ↦
    (isMaxOn_iff.mp hzg η₁ hη₁).trans (le_max_left _ _)
  set C0 := (2 * Real.pi)⁻¹ * (C + (1 + M) * C)
  have hC0_nn : 0 ≤ C0 :=
    mul_nonneg (by positivity)
      (add_nonneg hC_nn (mul_nonneg (add_nonneg zero_le_one (le_max_right _ _)) hC_nn))
  set Φ : ℝ → ℝ := fun t ↦ Mg * C0 * |t| ^ (α - 1)
  have hΦ_nn : ∀ t : ℝ, 0 ≤ Φ t := fun t ↦ by positivity
  have hΦ_int : ∀ L > 0, IntegrableOn Φ (Set.Icc (-L) L) := fun L _ ↦ by
    have h1 := (integrableOn_rpow_abs_sub (a := -L) (b := L) (ξ₁ := 0)
      (by linarith) hα).const_mul (Mg * C0)
    exact IntegrableOn.congr_fun h1 (fun t _ ↦ by simp [Φ]) measurableSet_Icc
  have hΦ_bdd : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ →
      ∃ B : ℝ, ∀ t : ℝ, r₁ ≤ |t| → |t| ≤ r₂ → Φ t ≤ B := fun r₁ r₂ hr₁ _ ↦ by
    refine ⟨Mg * C0 * max (r₁ ^ (α - 1)) (r₂ ^ (α - 1)), fun t ht1 ht2 ↦ ?_⟩
    have hpow : |t| ^ (α - 1) ≤ max (r₁ ^ (α - 1)) (r₂ ^ (α - 1)) := by
      rcases le_or_gt α 1 with hα1 | hα1
      · exact (Real.rpow_le_rpow_of_nonpos hr₁ ht1 (by linarith)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (abs_nonneg _) ht2 (by linarith)).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (le_max_right _ _) hC0_nn)
  set δ_end := min (c - c') (d' - d)
  have hδ_end : 0 < δ_end := lt_min (sub_pos.mpr hc'c) (sub_pos.mpr hdd')
  set G_out : ℝ → ℝ := fun η₁ ↦ Mg * ((2 * Real.pi)⁻¹ * δ_end⁻¹ * (2 + |deriv γ η₁|))
  have hG_int : IntegrableOn G_out (Set.Icc a₁ b₁) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hγ_d_int.norm).const_mul
      ((2 * Real.pi)⁻¹ * δ_end⁻¹) |>.const_mul Mg
  have hH_int : ∀ ξ₁ ∈ Set.Icc c d,
      IntegrableOn (fun η₁ : ℝ ↦ g η₁ * diagK2Rem γ ξ₁ η₁) (Set.Icc a₁ b₁) := fun ξ₁ hξ₁ ↦
    integrableOn_mul_continuousOn_reg hg_cont
      (integrableOn_diagK2Rem ⟨hac.trans_le hξ₁.1, hξ₁.2.trans_lt hdb⟩ hα
        hγ_cont hγ_diff hγ_d_int hγ_h)
  have hH_in : ∀ ξ₁ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc c' d', η₁ ≠ ξ₁ →
      ‖g η₁ * diagK2Rem γ ξ₁ η₁‖ ≤ Φ (η₁ - ξ₁) := fun ξ₁ hξ₁ η₁ hη₁ hne ↦ by
    have hξ' : ξ₁ ∈ Set.Icc c' d' := ⟨hc'c.le.trans hξ₁.1, hξ₁.2.trans hdd'.le⟩
    have hrem := norm_diagK2Rem_le hac' hd'b hC_nn hα hγ_diff hC hM hξ' hη₁ hne
    have hg_bd := hMg η₁ (Set.Icc_subset_Icc hac'.le hd'b.le hη₁)
    rw [norm_mul]
    calc ‖g η₁‖ * ‖diagK2Rem γ ξ₁ η₁‖
        ≤ Mg * (C0 * |η₁ - ξ₁| ^ (α - 1)) :=
          mul_le_mul hg_bd hrem (norm_nonneg _) (le_max_right _ _)
      _ = Φ (η₁ - ξ₁) := by dsimp only [Φ]; ring
  have hH_out : ∀ ξ₁ ∈ Set.Icc c d, ∀ η₁ ∈ Set.Icc a₁ b₁ \ Set.Ioo c' d',
      ‖g η₁ * diagK2Rem γ ξ₁ η₁‖ ≤ G_out η₁ := by
    intro ξ₁ hξ₁ η₁ hη₁
    have hfar : δ_end ≤ |η₁ - ξ₁| := by
      rcases le_or_gt η₁ c' with h1 | h1
      · rw [abs_of_nonpos (by linarith [hξ₁.1, hc'c])]
        exact (min_le_left _ _).trans (by linarith [hξ₁.1])
      · have h2 : d' ≤ η₁ := not_lt.mp fun hlt ↦ hη₁.2 ⟨h1, hlt⟩
        rw [abs_of_nonneg (by linarith [hξ₁.2, hdd'])]
        exact (min_le_right _ _).trans (by linarith [hξ₁.2])
    have hdiff_pos : 0 < |η₁ - ξ₁| := hδ_end.trans_le hfar
    have hK2_den : |η₁ - ξ₁| ≤
        ‖((⟨η₁, γ η₁⟩ - ⟨ξ₁, γ ξ₁⟩ : ℂ).im : ℂ) +
          Complex.I * ((⟨η₁, γ η₁⟩ - ⟨ξ₁, γ ξ₁⟩ : ℂ).re : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm (((⟨η₁, γ η₁⟩ - ⟨ξ₁, γ ξ₁⟩ : ℂ).im : ℂ) +
        Complex.I * ((⟨η₁, γ η₁⟩ - ⟨ξ₁, γ ξ₁⟩ : ℂ).re : ℂ))
    have hK2_bd : ‖fundamentalKernelDeriv2C (⟨η₁, γ η₁⟩ - ⟨ξ₁, γ ξ₁⟩)‖ ≤
        (2 * Real.pi)⁻¹ * δ_end⁻¹ := by
      rw [fundamentalKernelDeriv2C_apply, norm_mul, norm_inv, norm_inv,
        show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      exact mul_le_mul_of_nonneg_left
        ((inv_anti₀ hdiff_pos hK2_den).trans (inv_anti₀ hδ_end hfar)) (by positivity)
    have hjac_bd : ‖1 - Complex.I * ((deriv γ η₁ : ℝ) : ℂ)‖ ≤ 1 + |deriv γ η₁| :=
      (norm_sub_le _ _).trans (by
        rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
    have hgk_bd : ‖graphK2Ker γ ⟨ξ₁, γ ξ₁⟩ η₁‖ ≤
        (2 * Real.pi)⁻¹ * δ_end⁻¹ * (1 + |deriv γ η₁|) := by
      rw [graphK2Ker_apply, norm_mul]
      exact mul_le_mul hK2_bd hjac_bd (norm_nonneg _) (by positivity)
    have hcauchy_bd :
        ‖(2 * Real.pi : ℂ)⁻¹ * Complex.I * ((η₁ - ξ₁ : ℝ) : ℂ)⁻¹‖ ≤
          (2 * Real.pi)⁻¹ * δ_end⁻¹ := by
      rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ_end hfar) (by positivity)
    have hrem_bd : ‖diagK2Rem γ ξ₁ η₁‖ ≤
        (2 * Real.pi)⁻¹ * δ_end⁻¹ * (2 + |deriv γ η₁|) := by
      rw [diagK2Rem_apply]
      exact ((norm_add_le _ _).trans (add_le_add hgk_bd hcauchy_bd)).trans_eq (by ring)
    rw [norm_mul]
    exact mul_le_mul (hMg η₁ hη₁.1) hrem_bd (norm_nonneg _) (le_max_right _ _)
  refine ⟨hH_int, l1_continuousOn_of_interior_radial_bound hac' hc'c hdd' hd'b hΦ_nn hΦ_int hΦ_bdd
    (fun ξ₁ hξ₁ ↦ (hH_int ξ₁ hξ₁).aestronglyMeasurable) hH_in hG_int hH_out
    (fun ξ₀ hξ₀ η₁ _ hne ↦ continuousAt_const.mul
      (continuousAt_diagK2Rem ⟨hac.trans_le hξ₀.1, hξ₀.2.trans_lt hdb⟩ hγ_cont hne))⟩

/-- Interior `[c, d] ⊂ (a₁, b₁)` continuity of `ξ₁ ↦ ∫ η₁ in a₁..b₁, g η₁ * diagK2Rem γ ξ₁ η₁`
for continuous `g` on `[a₁, b₁]`. -/
theorem continuousOn_diagK2Rem_integral {γ : ℝ → ℝ} {g : ℝ → ℂ} {a₁ b₁ c d α : ℝ}
    (hac : a₁ < c) (hdb : d < b₁) (hα : 0 < α)
    (hγ_cont : ContinuousOn γ (Set.Icc a₁ b₁))
    (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_d_int : IntegrableOn (deriv γ) (Set.Icc a₁ b₁))
    (hγ_h : ∀ c' d' : ℝ, a₁ < c' → d' < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c' d', ∀ y ∈ Set.Icc c' d', |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α)
    (hg_cont : ContinuousOn g (Set.Icc a₁ b₁)) :
    ContinuousOn (fun ξ₁ : ℝ ↦ ∫ η₁ in a₁..b₁, g η₁ * diagK2Rem γ ξ₁ η₁) (Set.Icc c d) := by
  rcases lt_or_ge d c with hdc | _
  · intro ξ₁ hξ₁; exact False.elim (by linarith [hξ₁.1, hξ₁.2, hdc])
  exact continuousOn_integral_of_l1_Icc (by linarith)
    (l1_continuousOn_diagK2Rem hac hdb hα hγ_cont hγ_diff hγ_d_int hγ_h hg_cont)

/-- Interior `[c, d] ⊂ (a₁, b₁)` `L¹`-continuity of the off-diagonal `K₂` boundary pullback
`ξ₁ ↦ (η₁ ↦ g η₁ * graphK2Ker γ_src ⟨ξ₁, γ_target ξ₁⟩ η₁)` on `[a₁, b₁]`. -/
theorem l1_continuousOn_graphK2Ker_offdiag {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ}
    {a₁ b₁ c d : ℝ} (hac : a₁ < c) (hdb : d < b₁)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgs_d_int : IntegrableOn (deriv γ_src) (Set.Icc a₁ b₁))
    (hsep : ∀ x ∈ Set.Ioo a₁ b₁, γ_target x ≠ γ_src x)
    (hg_cont : ContinuousOn g (Set.Icc a₁ b₁)) :
    IsL1ContinuousOnIcc a₁ b₁ c d
      (fun ξ₁ η₁ ↦ g η₁ * graphK2Ker γ_src ⟨ξ₁, γ_target ξ₁⟩ η₁) := by
  rcases lt_or_ge d c with hdc | hcd
  · exact ⟨fun ξ₁ hξ₁ ↦ False.elim (by linarith [hξ₁.1, hξ₁.2, hdc]),
      fun ξ₀ hξ₀ ↦ False.elim (by linarith [hξ₀.1, hξ₀.2, hdc])⟩
  have hab : a₁ ≤ b₁ := by linarith
  have hsub_cd : Set.Icc c d ⊆ Set.Ioo a₁ b₁ := fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  let K₀ : ℝ × ℝ → ℂ := fun p ↦ fundamentalKernelDeriv2C (⟨p.2, γ_src p.2⟩ - ⟨p.1, γ_target p.1⟩)
  have hK₀_cont : ContinuousOn K₀ (Set.Icc c d ×ˢ Set.Icc a₁ b₁) := by
    have hsnd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Set.Icc c d ×ˢ Set.Icc a₁ b₁) :=
      continuous_snd.continuousOn
    have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Set.Icc c d ×ˢ Set.Icc a₁ b₁) :=
      continuous_fst.continuousOn
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (⟨p.2, γ_src p.2⟩ : ℂ))
        (Set.Icc c d ×ˢ Set.Icc a₁ b₁) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (hsnd.prodMk (hgs_cont.comp hsnd fun _ hp ↦ hp.2))
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (⟨p.1, γ_target p.1⟩ : ℂ))
        (Set.Icc c d ×ˢ Set.Icc a₁ b₁) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (hfst.prodMk (hgt_cont.comp hfst fun _ hp ↦ Set.Ioo_subset_Icc_self (hsub_cd hp.1)))
    have hne : ∀ p ∈ Set.Icc c d ×ˢ Set.Icc a₁ b₁,
        (⟨p.2, γ_src p.2⟩ : ℂ) - ⟨p.1, γ_target p.1⟩ ≠ 0 := fun p hp h0 ↦ by
      have hre : p.2 = p.1 := by simpa [sub_eq_zero] using congrArg Complex.re h0
      have him : γ_src p.2 = γ_target p.1 := by simpa [sub_eq_zero] using congrArg Complex.im h0
      rw [hre] at him
      exact (hsep p.1 (hsub_cd hp.1)).symm him
    exact ((continuousOn_fundamentalKernelDeriv2C_sub 0).comp (h1.sub h2) fun p hp ↦ by
      simpa [sub_zero] using hne p hp).congr fun p _ ↦ by simp [K₀]
  let w : ℝ → ℂ := fun η₁ ↦ g η₁ * (1 - Complex.I * ((deriv γ_src η₁ : ℝ) : ℂ))
  have hw_int : IntegrableOn w (Set.Icc a₁ b₁) :=
    integrableOn_mul_continuousOn_reg hg_cont
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
        ((Complex.ofRealCLM.integrable_comp hgs_d_int).const_mul Complex.I))
  have hH_int : ∀ ξ₁ ∈ Set.Icc c d,
      IntegrableOn (fun η₁ : ℝ ↦ g η₁ * graphK2Ker γ_src ⟨ξ₁, γ_target ξ₁⟩ η₁)
        (Set.Icc a₁ b₁) := fun ξ₁ hξ₁ ↦ by
    have hK_slice : ContinuousOn (fun η₁ : ℝ ↦ K₀ (ξ₁, η₁)) (Set.Icc a₁ b₁) :=
      hK₀_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun η₁ hη₁ ↦ ⟨hξ₁, hη₁⟩
    have hmul := hw_int.mul_continuousOn hK_slice isCompact_Icc
    refine hmul.congr_fun (fun η₁ _ ↦ ?_) measurableSet_Icc
    simp only [K₀, w, graphK2Ker_apply]; ring
  refine ⟨hH_int, fun ξ₀ hξ₀ ε hε ↦ ?_⟩
  have hK₀_unif : UniformContinuousOn K₀ (Set.Icc c d ×ˢ Set.Icc a₁ b₁) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK₀_cont
  let J : ℝ := ∫ η₁ in Set.Icc a₁ b₁, ‖w η₁‖
  have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  set M : ℝ := J + 1
  have hM_pos : 0 < M := by linarith
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hK₀_unif (ε / M) (div_pos hε hM_pos)
  refine ⟨δ, hδ, fun ξ₁ hξ₁ hdist ↦ ?_⟩
  have hdiff_int : IntegrableOn (fun η₁ ↦
      ‖g η₁ * graphK2Ker γ_src ⟨ξ₁, γ_target ξ₁⟩ η₁ -
        g η₁ * graphK2Ker γ_src ⟨ξ₀, γ_target ξ₀⟩ η₁‖) (Set.Icc a₁ b₁) :=
    ((hH_int ξ₁ hξ₁).sub (hH_int ξ₀ hξ₀)).norm
  have hdom_int : IntegrableOn (fun η₁ ↦ (ε / M) * ‖w η₁‖) (Set.Icc a₁ b₁) :=
    hw_int.norm.const_mul (ε / M)
  have hle : ∫ η₁ in Set.Icc a₁ b₁,
      ‖g η₁ * graphK2Ker γ_src ⟨ξ₁, γ_target ξ₁⟩ η₁ -
        g η₁ * graphK2Ker γ_src ⟨ξ₀, γ_target ξ₀⟩ η₁‖ ≤
      ∫ η₁ in Set.Icc a₁ b₁, (ε / M) * ‖w η₁‖ := by
    refine setIntegral_mono_on hdiff_int hdom_int measurableSet_Icc fun η₁ hη₁ ↦ ?_
    have hpd : dist (ξ₁, η₁) (ξ₀, η₁) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact hdist
    have hK_lt : ‖K₀ (ξ₁, η₁) - K₀ (ξ₀, η₁)‖ < ε / M := by
      simpa [dist_eq_norm] using huc (ξ₁, η₁) ⟨hξ₁, hη₁⟩ (ξ₀, η₁) ⟨hξ₀, hη₁⟩ hpd
    have heq : g η₁ * graphK2Ker γ_src ⟨ξ₁, γ_target ξ₁⟩ η₁ -
        g η₁ * graphK2Ker γ_src ⟨ξ₀, γ_target ξ₀⟩ η₁ =
        (K₀ (ξ₁, η₁) - K₀ (ξ₀, η₁)) * w η₁ := by
      simp only [K₀, w, graphK2Ker_apply]; ring
    rw [heq, norm_mul]
    exact mul_le_mul_of_nonneg_right hK_lt.le (norm_nonneg _)
  have heq_dom : ∫ η₁ in Set.Icc a₁ b₁, (ε / M) * ‖w η₁‖ = (ε / M) * J :=
    integral_const_mul _ _
  have hlt : (ε / M) * J < ε := by
    calc (ε / M) * J < (ε / M) * M := mul_lt_mul_of_pos_left (lt_add_one J) (div_pos hε hM_pos)
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  linarith

/-- Interior `[c, d] ⊂ (a₁, b₁)` continuity of
`ξ₁ ↦ ∫ η₁ in a₁..b₁, g η₁ * graphK2Ker γ_src ⟨ξ₁, γ_target ξ₁⟩ η₁` for continuous `g`. -/
theorem continuousOn_graphK2Ker_offdiag_integral {γ_target γ_src : ℝ → ℝ} {g : ℝ → ℂ}
    {a₁ b₁ c d : ℝ} (hac : a₁ < c) (hdb : d < b₁)
    (hgt_cont : ContinuousOn γ_target (Set.Icc a₁ b₁))
    (hgs_cont : ContinuousOn γ_src (Set.Icc a₁ b₁))
    (hgs_d_int : IntegrableOn (deriv γ_src) (Set.Icc a₁ b₁))
    (hsep : ∀ x ∈ Set.Ioo a₁ b₁, γ_target x ≠ γ_src x)
    (hg_cont : ContinuousOn g (Set.Icc a₁ b₁)) :
    ContinuousOn (fun ξ₁ : ℝ ↦
      ∫ η₁ in a₁..b₁, g η₁ * graphK2Ker γ_src ⟨ξ₁, γ_target ξ₁⟩ η₁) (Set.Icc c d) := by
  rcases lt_or_ge d c with hdc | _
  · intro ξ₁ hξ₁; exact False.elim (by linarith [hξ₁.1, hξ₁.2, hdc])
  exact continuousOn_integral_of_l1_Icc (by linarith)
    (l1_continuousOn_graphK2Ker_offdiag hac hdb hgt_cont hgs_cont hgs_d_int hsep hg_cont)

/-! ### `L¹`-continuity of `(14)`–`(15)` kernels and continuity of `rhs14`, `rhs15` -/

/-- Interior `[c, d] ⊂ (D.a₁, D.b₁)` `L¹`-continuity of `kernel14₁ D α₁` on `[D.a₁, D.b₁]`. -/
theorem l1_continuousOn_kernel14₁ {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ : ℂ) {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    IsL1ContinuousOnIcc D.a₁ D.b₁ c d (kernel14₁ D α₁) := by
  have hg := (integrableOn_jacMul_reg hD (g := fun _ ↦ 2 * α₁) continuousOn_const).1
  have hV := l1_continuousOn_kernelV hac hdb D.continuous_lower D.continuous_lower hg.1 hg.2
  refine ⟨fun ξ₁ hξ₁ ↦ (hV.1 ξ₁ hξ₁).congr_fun (fun η₁ _ ↦ ?_) measurableSet_Icc,
    fun ξ₀ hξ₀ ε hε ↦ ?_⟩
  · simp only [kernel14₁_apply]
  · obtain ⟨δ, hδ, hlt⟩ := hV.2 ξ₀ hξ₀ ε hε
    refine ⟨δ, hδ, fun ξ₁ hξ₁ hdist ↦ ?_⟩
    have heq : (fun η₁ ↦ ‖kernel14₁ D α₁ ξ₁ η₁ - kernel14₁ D α₁ ξ₀ η₁‖) =
        fun η₁ ↦ ‖2 * α₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
            kernelV D.γ₁ D.γ₁ η₁ ξ₁ -
          2 * α₁ * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
            kernelV D.γ₁ D.γ₁ η₁ ξ₀‖ := by
      ext η₁; simp only [kernel14₁_apply]
    rw [heq]; exact hlt ξ₁ hξ₁ hdist

/-- Interior `[c, d] ⊂ (D.a₁, D.b₁)` `L¹`-continuity of `kernel14₂ D α₂` on `[D.a₁, D.b₁]`. -/
theorem l1_continuousOn_kernel14₂ {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₂ : ℂ) {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    IsL1ContinuousOnIcc D.a₁ D.b₁ c d (kernel14₂ D α₂) := by
  have hg := (integrableOn_jacMul_reg hD (g := fun _ ↦ -2 * α₂) continuousOn_const).2
  have hV := l1_continuousOn_kernelV hac hdb D.continuous_lower D.continuous_upper hg.1 hg.2
  refine ⟨fun ξ₁ hξ₁ ↦ (hV.1 ξ₁ hξ₁).congr_fun (fun η₁ _ ↦ ?_) measurableSet_Icc,
    fun ξ₀ hξ₀ ε hε ↦ ?_⟩
  · simp only [kernel14₂_apply]
  · obtain ⟨δ, hδ, hlt⟩ := hV.2 ξ₀ hξ₀ ε hε
    refine ⟨δ, hδ, fun ξ₁ hξ₁ hdist ↦ ?_⟩
    have heq : (fun η₁ ↦ ‖kernel14₂ D α₂ ξ₁ η₁ - kernel14₂ D α₂ ξ₀ η₁‖) =
        fun η₁ ↦ ‖-2 * α₂ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
            kernelV D.γ₁ D.γ₂ η₁ ξ₁ -
          -2 * α₂ * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
            kernelV D.γ₁ D.γ₂ η₁ ξ₀‖ := by
      ext η₁; simp only [kernel14₂_apply]
    rw [heq]; exact hlt ξ₁ hξ₁ hdist

/-- Interior `[c, d] ⊂ (D.a₁, D.b₁)` `L¹`-continuity of `kernel15₁ D α₁ α₂` on `[D.a₁, D.b₁]`. -/
theorem l1_continuousOn_kernel15₁ {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    IsL1ContinuousOnIcc D.a₁ D.b₁ c d (kernel15₁ D α₁ α₂) := by
  have hg := (integrableOn_jacMul_reg hD
    (g := fun _ ↦ (2 * Complex.I * α₁ / Real.pi)) continuousOn_const).1
  have hvpv : IsL1ContinuousOnIcc D.a₁ D.b₁ c d
      (fun ξ₁ η₁ ↦ (2 * Complex.I * α₁ / Real.pi) *
        (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁) :=
    l1_continuousOn_kernelVPV hac hdb hD.1 D.continuous_lower D.continuous_lower
      D.differentiable_lower (fun c' d' hc' hd' ↦ by
        obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c' d' hc' hd'; exact ⟨C, hC_nn, hC1⟩)
      (Or.inl rfl) hg.1 hg.2
  have hdiag : IsL1ContinuousOnIcc D.a₁ D.b₁ c d (fun ξ₁ η₁ ↦ 2 * diagK2Rem D.γ₁ ξ₁ η₁) := by
    simpa using l1_continuousOn_diagK2Rem (g := fun _ ↦ (2 : ℂ)) hac hdb hD.1 D.continuous_lower
      D.differentiable_lower D.integrable_deriv_lower (fun c' d' hc' hd' ↦ by
        obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c' d' hc' hd'; exact ⟨C, hC_nn, hC1⟩)
      continuousOn_const
  have hoff : IsL1ContinuousOnIcc D.a₁ D.b₁ c d
      (fun ξ₁ η₁ ↦ (2 * α₁ / α₂) * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁) := by
    simpa [VerticalConvexDomain.upperGraph_apply] using
      l1_continuousOn_graphK2Ker_offdiag (g := fun _ ↦ (2 * α₁ / α₂)) hac hdb
        D.continuous_upper D.continuous_lower D.integrable_deriv_lower
        (fun x hx ↦ (D.lower_lt_upper x hx).ne') continuousOn_const
  have heq : kernel15₁ D α₁ α₂ = fun ξ₁ η₁ ↦
      (2 * Complex.I * α₁ / Real.pi) * (1 - Complex.I * ((deriv D.γ₁ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₁ ξ₁ η₁ +
        2 * diagK2Rem D.γ₁ ξ₁ η₁ +
        (2 * α₁ / α₂) * graphK2Ker D.γ₁ (D.upperGraph ξ₁) η₁ :=
    funext fun ξ₁ ↦ funext fun η₁ ↦ kernel15₁_apply D α₁ α₂ ξ₁ η₁
  rw [heq]
  exact (hvpv.add hdiag).add hoff

/-- Interior `[c, d] ⊂ (D.a₁, D.b₁)` `L¹`-continuity of `kernel15₂ D α₁ α₂` on `[D.a₁, D.b₁]`. -/
theorem l1_continuousOn_kernel15₂ {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    IsL1ContinuousOnIcc D.a₁ D.b₁ c d (kernel15₂ D α₁ α₂) := by
  have hg := (integrableOn_jacMul_reg hD
    (g := fun _ ↦ -(2 * Complex.I * α₂ / Real.pi)) continuousOn_const).2
  have hvpv : IsL1ContinuousOnIcc D.a₁ D.b₁ c d
      (fun ξ₁ η₁ ↦ -(2 * Complex.I * α₂ / Real.pi) *
        (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) * kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁) :=
    l1_continuousOn_kernelVPV hac hdb hD.1 D.continuous_lower D.continuous_upper
      D.differentiable_lower (fun c' d' hc' hd' ↦ by
        obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c' d' hc' hd'; exact ⟨C, hC_nn, hC1⟩)
      (Or.inr (Or.inl D.lower_lt_upper)) hg.1 hg.2
  have hoff : IsL1ContinuousOnIcc D.a₁ D.b₁ c d
      (fun ξ₁ η₁ ↦ (2 * α₂ / α₁) * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁) := by
    simpa [VerticalConvexDomain.lowerGraph_apply] using
      l1_continuousOn_graphK2Ker_offdiag (g := fun _ ↦ (2 * α₂ / α₁)) hac hdb
        D.continuous_lower D.continuous_upper D.integrable_deriv_upper
        (fun x hx ↦ (D.lower_lt_upper x hx).ne) continuousOn_const
  have hdiag : IsL1ContinuousOnIcc D.a₁ D.b₁ c d (fun ξ₁ η₁ ↦ 2 * diagK2Rem D.γ₂ ξ₁ η₁) := by
    simpa using l1_continuousOn_diagK2Rem (g := fun _ ↦ (2 : ℂ)) hac hdb hD.1 D.continuous_upper
      D.differentiable_upper D.integrable_deriv_upper (fun c' d' hc' hd' ↦ by
        obtain ⟨C, hC_nn, _, hC2⟩ := hD.2.2.2 c' d' hc' hd'; exact ⟨C, hC_nn, hC2⟩)
      continuousOn_const
  have heq : kernel15₂ D α₁ α₂ = fun ξ₁ η₁ ↦
      -(2 * Complex.I * α₂ / Real.pi) * (1 - Complex.I * ((deriv D.γ₂ η₁ : ℝ) : ℂ)) *
          kernelVPV D.a₁ D.b₁ D.γ₁ D.γ₂ ξ₁ η₁ -
        (2 * α₂ / α₁) * graphK2Ker D.γ₂ (D.lowerGraph ξ₁) η₁ -
        2 * diagK2Rem D.γ₂ ξ₁ η₁ :=
    funext fun ξ₁ ↦ funext fun η₁ ↦ kernel15₂_apply D α₁ α₂ ξ₁ η₁
  rw [heq]
  exact (hvpv.sub hoff).sub hdiag

/-- Interior `[c, d] ⊂ (D.a₁, D.b₁)` continuity of the first regularized right-hand side
`rhs14 D φ₁ φ₂` for continuous boundary data `φ₁, φ₂`. -/
theorem continuousOn_rhs14 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {φ₁ φ₂ : ℝ → ℂ}
    (hφ₁ : ContinuousOn φ₁ (Set.Icc D.a₁ D.b₁)) (hφ₂ : ContinuousOn φ₂ (Set.Icc D.a₁ D.b₁))
    {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    ContinuousOn (rhs14 D φ₁ φ₂) (Set.Icc c d) := by
  have h1 := (integrableOn_jacMul_reg hD hφ₁).1
  have h2 := (integrableOn_jacMul_reg hD hφ₂).2
  have hc1 := continuousOn_kernelV_integral hac hdb D.continuous_lower D.continuous_lower h1.1 h1.2
  have hc2 := continuousOn_kernelV_integral hac hdb D.continuous_lower D.continuous_upper h2.1 h2.2
  refine ((hc1.const_mul 2).sub (hc2.const_mul 2)).congr fun ξ₁ _ ↦ ?_
  simp only [rhs14_apply, Pi.sub_apply]

/-- Interior `[c, d] ⊂ (D.a₁, D.b₁)` continuity of the second regularized right-hand side
`rhs15 D α₁ α₂ φ₁ φ₂` for `C¹` boundary data vanishing at `D.a₁, D.b₁` (Theorem 3). -/
theorem continuousOn_rhs15 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) (α₁ α₂ : ℂ) {φ₁ φ₂ : ℝ → ℂ}
    (hφ₁ : ContDiffOn ℝ 1 φ₁ (Set.Icc D.a₁ D.b₁))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Set.Icc D.a₁ D.b₁))
    (hφ₁_end : φ₁ D.a₁ = 0 ∧ φ₁ D.b₁ = 0) (hφ₂_end : φ₂ D.a₁ = 0 ∧ φ₂ D.b₁ = 0)
    {c d : ℝ} (hac : D.a₁ < c) (hdb : d < D.b₁) :
    ContinuousOn (rhs15 D α₁ α₂ φ₁ φ₂) (Set.Icc c d) := by
  rcases lt_or_ge d c with hdc | hcd
  · intro ξ₁ hξ₁; exact False.elim (by linarith [hξ₁.1, hξ₁.2, hdc])
  have hsub : Set.Icc c d ⊆ Set.Icc D.a₁ D.b₁ := Set.Icc_subset_Icc hac.le hdb.le
  have hφ_cd : ContDiffOn ℝ 1 (fun x₁ ↦ φ₁ x₁ / α₁ - φ₂ x₁ / α₂) (Set.Icc D.a₁ D.b₁) :=
    (hφ₁.div_const α₁).sub (hφ₂.div_const α₂)
  obtain ⟨M, hM, hlip⟩ := lipschitzOn_Icc_of_contDiffOn D.hab hφ_cd
  have hpv_Icc : ContinuousOn (fun ξ₁ : ℝ ↦ cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
      (φ₁ x₁ / α₁ - φ₂ x₁ / α₂) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁) (Set.Icc D.a₁ D.b₁) :=
    phi_hilbert_continuousOn_Icc D.hab hM hlip (by simp [hφ₁_end.1, hφ₂_end.1])
      (by simp [hφ₁_end.2, hφ₂_end.2])
  have h1 := (integrableOn_jacMul_reg hD hφ₁.continuousOn).1
  have h2 := (integrableOn_jacMul_reg hD hφ₂.continuousOn).2
  have hvpv2 := continuousOn_kernelVPV_integral hac hdb hD.1 D.continuous_lower D.continuous_upper
    D.differentiable_lower (fun c' d' hc' hd' ↦ by
      obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c' d' hc' hd'; exact ⟨C, hC_nn, hC1⟩)
    (Or.inr (Or.inl D.lower_lt_upper)) h2.1 h2.2
  have hvpv1 := continuousOn_kernelVPV_integral hac hdb hD.1 D.continuous_lower D.continuous_lower
    D.differentiable_lower (fun c' d' hc' hd' ↦ by
      obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c' d' hc' hd'; exact ⟨C, hC_nn, hC1⟩)
    (Or.inl rfl) h1.1 h1.2
  have hdiag1 := continuousOn_diagK2Rem_integral hac hdb hD.1 D.continuous_lower
    D.differentiable_lower D.integrable_deriv_lower (fun c' d' hc' hd' ↦ by
      obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c' d' hc' hd'; exact ⟨C, hC_nn, hC1⟩)
    hφ₁.continuousOn
  have hdiag2 := continuousOn_diagK2Rem_integral hac hdb hD.1 D.continuous_upper
    D.differentiable_upper D.integrable_deriv_upper (fun c' d' hc' hd' ↦ by
      obtain ⟨C, hC_nn, _, hC2⟩ := hD.2.2.2 c' d' hc' hd'; exact ⟨C, hC_nn, hC2⟩)
    hφ₂.continuousOn
  have hoff12 := continuousOn_graphK2Ker_offdiag_integral hac hdb D.continuous_lower
    D.continuous_upper D.integrable_deriv_upper (fun x hx ↦ (D.lower_lt_upper x hx).ne)
    hφ₂.continuousOn
  have hoff21 := continuousOn_graphK2Ker_offdiag_integral hac hdb D.continuous_upper
    D.continuous_lower D.integrable_deriv_lower (fun x hx ↦ (D.lower_lt_upper x hx).ne')
    hφ₁.continuousOn
  have hlin : ContinuousOn (fun ξ₁ ↦ φ₁ ξ₁ / α₁ + φ₂ ξ₁ / α₂) (Set.Icc c d) :=
    ((hφ₁.continuousOn.div_const α₁).add (hφ₂.continuousOn.div_const α₂)).mono hsub
  have hc_tot :=
    (((((((hlin.sub ((hpv_Icc.mono hsub).const_mul (Complex.I / Real.pi))).sub
      (hvpv2.const_mul (2 * Complex.I / Real.pi))).add
      (hvpv1.const_mul (2 * Complex.I / Real.pi))).add
      (hdiag1.const_mul (2 / α₁))).sub
      (hoff12.const_mul (2 / α₁))).sub
      (hdiag2.const_mul (2 / α₂))).add
      (hoff21.const_mul (2 / α₂)))
  refine hc_tot.congr fun ξ₁ _ ↦ ?_
  simp only [rhs15_apply, VerticalConvexDomain.lowerGraph_apply,
    VerticalConvexDomain.upperGraph_apply, Pi.add_apply, Pi.sub_apply]

/-! ### Theorem 3: Regularity of `(14)` and `(15)` -/

/-- **Theorem 3** of `arXiv:0807.1697v1`: on a Lyapunov vertical domain `D`, whenever `α₁, α₂ ≠ 0`
and `φ₁, φ₂` are `C¹` on `[D.a₁, D.b₁]` vanishing at the endpoints `D.a₁, D.b₁`:
1. The finite-interval Hilbert transform of `φ₁ / α₁ - φ₂ / α₂` is continuous on `[D.a₁, D.b₁]`.
2. On every compact interior subinterval `[c, d] ⊂ (D.a₁, D.b₁)`, the regularized forcing terms
   `rhs14 D φ₁ φ₂` and `rhs15 D α₁ α₂ φ₁ φ₂` are continuous and all four integral kernels
   `kernel14₁, kernel14₂, kernel15₁, kernel15₂` are `L¹([D.a₁, D.b₁])`-continuous on `[c, d]`.
3. Every classical solution `u` of `(1)–(2)` satisfies the regularized system `(14)–(15)` at
   every interior point `ξ₁ ∈ (D.a₁, D.b₁)`. -/
theorem theorem_three_regularization {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {φ₁ φ₂ : ℝ → ℂ} (hφ₁ : ContDiffOn ℝ 1 φ₁ (Set.Icc D.a₁ D.b₁))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Set.Icc D.a₁ D.b₁))
    (hφ₁_end : φ₁ D.a₁ = 0 ∧ φ₁ D.b₁ = 0) (hφ₂_end : φ₂ D.a₁ = 0 ∧ φ₂ D.b₁ = 0) :
    ContinuousOn (fun ξ₁ : ℝ ↦ cauchyPV ((Set.Icc D.a₁ D.b₁).indicator fun x₁ : ℝ ↦
        (φ₁ x₁ / α₁ - φ₂ x₁ / α₂) / ((x₁ - ξ₁ : ℝ) : ℂ)) ξ₁) (Set.Icc D.a₁ D.b₁) ∧
      (∀ {c d : ℝ}, D.a₁ < c → d < D.b₁ →
        ContinuousOn (rhs14 D φ₁ φ₂) (Set.Icc c d) ∧
        ContinuousOn (rhs15 D α₁ α₂ φ₁ φ₂) (Set.Icc c d) ∧
        IsL1ContinuousOnIcc D.a₁ D.b₁ c d (kernel14₁ D α₁) ∧
        IsL1ContinuousOnIcc D.a₁ D.b₁ c d (kernel14₂ D α₂) ∧
        IsL1ContinuousOnIcc D.a₁ D.b₁ c d (kernel15₁ D α₁ α₂) ∧
        IsL1ContinuousOnIcc D.a₁ D.b₁ c d (kernel15₂ D α₁ α₂)) ∧
      (∀ {u : ℂ → ℂ}, SatisfiesBVP D α₁ α₂ φ₁ φ₂ u → ∀ ξ₁ ∈ Set.Ioo D.a₁ D.b₁,
        (u (D.lowerGraph ξ₁) - u (D.upperGraph ξ₁) +
          ∫ η₁ in D.a₁..D.b₁, (kernel14₁ D α₁ ξ₁ η₁ * u (D.lowerGraph η₁) +
            kernel14₂ D α₂ ξ₁ η₁ * u (D.upperGraph η₁)) = rhs14 D φ₁ φ₂ ξ₁) ∧
        (u (D.lowerGraph ξ₁) + u (D.upperGraph ξ₁) +
          ∫ η₁ in D.a₁..D.b₁, (kernel15₁ D α₁ α₂ ξ₁ η₁ * u (D.lowerGraph η₁) +
            kernel15₂ D α₁ α₂ ξ₁ η₁ * u (D.upperGraph η₁)) =
          rhs15 D α₁ α₂ φ₁ φ₂ ξ₁)) := by
  have hφ_cd : ContDiffOn ℝ 1 (fun x₁ ↦ φ₁ x₁ / α₁ - φ₂ x₁ / α₂) (Set.Icc D.a₁ D.b₁) :=
    (hφ₁.div_const α₁).sub (hφ₂.div_const α₂)
  obtain ⟨M, hM, hlip⟩ := lipschitzOn_Icc_of_contDiffOn D.hab hφ_cd
  refine ⟨phi_hilbert_continuousOn_Icc D.hab hM hlip (by simp [hφ₁_end.1, hφ₂_end.1])
      (by simp [hφ₁_end.2, hφ₂_end.2]),
    fun {c d} hac hdb ↦
      ⟨continuousOn_rhs14 hD hφ₁.continuousOn hφ₂.continuousOn hac hdb,
        continuousOn_rhs15 hD α₁ α₂ hφ₁ hφ₂ hφ₁_end hφ₂_end hac hdb,
        l1_continuousOn_kernel14₁ hD α₁ hac hdb,
        l1_continuousOn_kernel14₂ hD α₂ hac hdb,
        l1_continuousOn_kernel15₁ hD α₁ α₂ hac hdb,
        l1_continuousOn_kernel15₂ hD α₁ α₂ hac hdb⟩,
    fun {u} hbvp ξ₁ hξ₁ ↦
      ⟨regularization_eq14 hD hbvp hξ₁,
        regularization_eq15 hD hα₁ hα₂ hφ₁ hφ₂ hbvp hξ₁⟩⟩

end Papers.arxiv_0807_1697

end
