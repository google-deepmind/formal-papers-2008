module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0802_2211.NLSLatticeRescaling
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Oscillatory Duhamel–Grönwall Comparison, Cutoff Hamiltonian Flows, and IBP Operator

This module prepares the dynamical and analytical tools for Section 4 (`Lemma 4.1` and
`Lemma 4.2`) of Bambusi, Carati, and Penati (`arXiv:0802.2211v1`), under standard Lean axioms:

1. **Oscillatory & bootstrap-controlled Duhamel–Grönwall comparison**
   (`duhamel_gronwall_approx_osc`): extends Lemma A.3 (`duhamel_gronwall_approx`) to handle an
   oscillatory residual `R_osc` bounded only in Duhamel time integral and a bootstrap-controlled
   remainder `R_sol` depending on `z`.
2. **Smooth radial cutoff Hamiltonian flows and ODE uniqueness** (`cutoffHamFlow`,
   `hasDerivAt_cutoffHamFlow_of_norm_lt`, `eq_of_hasDerivWithinAt_hamiltonianVectorField`):
   constructs exact local-ball trajectories and uniqueness for `C²` Hamiltonians on
   finite-dimensional symplectic Hilbert spaces, plus `reflectPhase`-equivariance on `PhaseSpace`.
3. **Inverse Birkhoff shift & `Z_r` transport** (`norm_birkhoffTransformInv_le`,
   `harmonicFlow_neg_hamiltonianVectorField_of_isInNormalForm`,
   `phaseCast_hamiltonianVectorField_hamZrPBC`, `phaseCast_hamiltonianVectorField_hamZrSkew`):
   uniform inverse ball bounds, normal-form commutation with `harmonicFlow`, and Sobolev index
   transport of `X_{Z_r}`.
4. **Spectral-gap integration-by-parts operator** (`oscGapInv`, `norm_oscGapInv_le`,
   `integral_phaseRotation_freqShift_phaseCast_le`): gains `2` derivatives at the cost of
   `μ⁻² (spectralGapConst a)⁻¹` for skew-symmetric curves, enabling the full `1 / 2 < s < 5 / 2`
   DBC proof of Lemma 4.1 and Theorem 2.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

section OscillatoryDuhamel

private theorem continuousOn_unitary_comp' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E} (hU : IsUnitaryGroupGenerator A U)
    {S : Set ℝ} {F : ℝ → E} (hF : ContinuousOn F S) :
    ContinuousOn (fun s ↦ U (-s) (F s)) S := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨η₁, hη₁, hF_cont⟩ := Metric.continuousWithinAt_iff.1 (hF s₀ hs₀) (ε / 2) (half_pos hε)
  have hU_cont : Continuous fun s : ℝ ↦ U (-s) (F s₀) :=
    (hU.continuous_apply (F s₀)).comp continuous_neg
  obtain ⟨η₂, hη₂, hU_ball⟩ := Metric.continuousAt_iff.1 hU_cont.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs hdist ↦ ?_⟩
  have hd1 := hF_cont hs (hdist.trans_le (min_le_left _ _))
  have hd2 := hU_ball (hdist.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hd1 hd2 ⊢
  calc ‖U (-s) (F s) - U (-s₀) (F s₀)‖
      = ‖U (-s) (F s - F s₀) + (U (-s) (F s₀) - U (-s₀) (F s₀))‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ ‖U (-s) (F s - F s₀)‖ + ‖U (-s) (F s₀) - U (-s₀) (F s₀)‖ := norm_add_le _ _
    _ = ‖F s - F s₀‖ + ‖U (-s) (F s₀) - U (-s₀) (F s₀)‖ := by rw [hU.norm_map]
    _ < ε := by linarith

private theorem duhamel_gronwall_approx_osc_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E}
    (hU : IsUnitaryGroupGenerator A U) {P : E → E} {P' : E → E →L[ℝ] E}
    {z z_a R_sol R_a R_osc : ℝ → E} {T C ρ₁ ρ_sol ρ_a ρ_osc : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hρ₁ : 0 ≤ ρ₁) (hρs : 0 ≤ ρ_sol) (hρa : 0 ≤ ρ_a)
    (hρo : 0 ≤ ρ_osc)
    (hz : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt z (A (z t) + P (z t) + R_sol t) (Set.Icc 0 T) t)
    (hza : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt z_a (A (z_a t) + P (z_a t) - R_a t - R_osc t) (Set.Icc 0 T) t)
    (hza_norm : ∀ t ∈ Set.Icc 0 T, ‖z_a t‖ ≤ C)
    (hRs_cont : ContinuousOn R_sol (Set.Icc 0 T))
    (hRs_norm : ∀ t ∈ Set.Icc 0 T, ‖z t‖ ≤ 2 * C → ‖R_sol t‖ ≤ ρ_sol)
    (hRa_cont : ContinuousOn R_a (Set.Icc 0 T))
    (hRa_norm : ∀ t ∈ Set.Icc 0 T, ‖R_a t‖ ≤ ρ_a)
    (hRo_cont : ContinuousOn R_osc (Set.Icc 0 T))
    (hRo_int : ∀ t ∈ Set.Icc 0 T, ‖∫ s in (0 : ℝ)..t, U (-s) (R_osc s)‖ ≤ ρ_osc)
    (hP : ∀ w ∈ Metric.closedBall (0 : E) (2 * C),
      HasFDerivWithinAt P (P' w) (Metric.closedBall (0 : E) (2 * C)) w ∧
        ‖P' w‖ ≤ 3 * ρ₁ * ‖w‖ ^ 2)
    (hboot : gronwallBound (‖z 0 - z_a 0‖ + ρ_osc) (12 * ρ₁ * C ^ 2) (ρ_sol + ρ_a) T < C) :
    ∀ t ∈ Set.Icc 0 T,
      ‖z t - z_a t‖ ≤ gronwallBound (‖z 0 - z_a 0‖ + ρ_osc) (12 * ρ₁ * C ^ 2) (ρ_sol + ρ_a) t ∧
        ‖z t - z_a t‖ < C ∧ ‖z t‖ ≤ 2 * C := by
  let B : Set E := Metric.closedBall (0 : E) (2 * C)
  let L : ℝ := 12 * ρ₁ * C ^ 2
  let K0 : ℝ := ‖z 0 - z_a 0‖ + ρ_osc
  let ρ₂ : ℝ := ρ_sol + ρ_a
  have hL : 0 ≤ L := by positivity
  have hρ₂ : 0 ≤ ρ₂ := add_nonneg hρs hρa
  have hK0 : 0 ≤ K0 := add_nonneg (norm_nonneg _) hρo
  have hP_cont : ContinuousOn P B := fun w hw ↦ (hP w hw).1.continuousWithinAt
  have hP_lip : ∀ u ∈ B, ∀ v ∈ B, ‖P u - P v‖ ≤ L * ‖u - v‖ := by
    intro u hu v hv
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw ↦ (hP w hw).1) (fun w hw ↦ ?_) (convex_closedBall 0 (2 * C)) hv hu
    have hw_norm : ‖w‖ ≤ 2 * C := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hw
    calc ‖P' w‖ ≤ 3 * ρ₁ * ‖w‖ ^ 2 := (hP w hw).2
      _ ≤ 3 * ρ₁ * (2 * C) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) (by positivity)
      _ = L := by dsimp [L]; ring
  have hmono := gronwallBound_mono hK0 hρ₂ hL
  have h0_le : ‖z 0 - z_a 0‖ ≤ gronwallBound K0 L ρ₂ T := by
    have := hmono hT
    rw [gronwallBound_x0] at this
    linarith
  have h0_lt : ‖z 0 - z_a 0‖ < C := h0_le.trans_lt hboot
  have hz_cont : ContinuousOn z (Set.Icc 0 T) := fun s hs ↦ (hz s hs).continuousWithinAt
  have hza_cont : ContinuousOn z_a (Set.Icc 0 T) := fun s hs ↦ (hza s hs).continuousWithinAt
  let δ : ℝ → E := fun s ↦ z s - z_a s
  have hδ_cont : ContinuousOn δ (Set.Icc 0 T) := hz_cont.sub hza_cont
  have h_est_on : ∀ {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T),
      (∀ s ∈ Set.Icc 0 t₁, ‖δ s‖ ≤ C) →
      ∀ t ∈ Set.Icc 0 t₁, ‖δ t‖ ≤ gronwallBound K0 L ρ₂ t := by
    intro t₁ ht₁ hle_C
    have hsub₁ : Set.Icc 0 t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₁.2
    have hz_in_B : ∀ s ∈ Set.Icc 0 t₁, z s ∈ B := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖z s‖ = ‖δ s + z_a s‖ := by simp [δ]
        _ ≤ ‖δ s‖ + ‖z_a s‖ := norm_add_le _ _
        _ ≤ C + C := add_le_add (hle_C s hs) (hza_norm s (hsub₁ hs))
        _ = 2 * C := by ring
    have hza_in_B : ∀ s ∈ Set.Icc 0 t₁, z_a s ∈ B := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hza_norm s (hsub₁ hs)]
    let F_nl : ℝ → E := fun s ↦ P (z s) - P (z_a s) + R_sol s + R_a s
    let F : ℝ → E := fun s ↦ F_nl s + R_osc s
    have hFnl_cont : ContinuousOn F_nl (Set.Icc 0 t₁) :=
      (((hP_cont.comp (hz_cont.mono hsub₁) hz_in_B).sub
        (hP_cont.comp (hza_cont.mono hsub₁) hza_in_B)).add (hRs_cont.mono hsub₁)).add
          (hRa_cont.mono hsub₁)
    have hF_cont : ContinuousOn F (Set.Icc 0 t₁) := hFnl_cont.add (hRo_cont.mono hsub₁)
    have hδ_der : ∀ s ∈ Set.Icc 0 t₁, HasDerivWithinAt δ (A (δ s) + F s) (Set.Icc 0 t₁) s := by
      intro s hs
      have hd := ((hz s (hsub₁ hs)).sub (hza s (hsub₁ hs))).mono hsub₁
      convert hd using 1
      simp only [δ, F, F_nl, map_sub]
      abel
    refine norm_le_gronwallBound_of_integral_le ht₁.1 hL (hδ_cont.mono hsub₁) (fun t ht ↦ ?_)
    have ht_sub : Set.Icc 0 t ⊆ Set.Icc 0 t₁ := Set.Icc_subset_Icc_right ht.2
    have hduh := duhamel_linear_sub hU ⟨le_rfl, ht₁.1⟩ hF_cont hδ_der ht
    rw [hduh]
    have hg1_cont : ContinuousOn (fun s ↦ U (-s) (F_nl s)) (Set.Icc 0 t) :=
      (continuousOn_unitary_comp' hU hFnl_cont).mono ht_sub
    have hg2_cont : ContinuousOn (fun s ↦ U (-s) (R_osc s)) (Set.Icc 0 t) :=
      (continuousOn_unitary_comp' hU (hRo_cont.mono hsub₁)).mono ht_sub
    have hint_split : ∫ s in (0 : ℝ)..t, U (-s) (F s) =
        (∫ s in (0 : ℝ)..t, U (-s) (F_nl s)) + ∫ s in (0 : ℝ)..t, U (-s) (R_osc s) := by
      rw [show (fun s ↦ U (-s) (F s)) =
          fun s ↦ U (-s) (F_nl s) + U (-s) (R_osc s) from funext fun s ↦ by
        simp only [F, map_add]]
      exact intervalIntegral.integral_add
        (hg1_cont.intervalIntegrable_of_Icc ht.1) (hg2_cont.intervalIntegrable_of_Icc ht.1)
    have hrhs_cont : ContinuousOn (fun s ↦ L * ‖δ s‖ + ρ₂) (Set.Icc 0 t) :=
      ((continuousOn_const.mul ((hδ_cont.mono hsub₁).mono ht_sub).norm).add continuousOn_const)
    have hosc := hRo_int t (hsub₁ (ht_sub ⟨ht.1, le_rfl⟩))
    have hnl : ‖∫ s in (0 : ℝ)..t, U (-s) (F_nl s)‖ ≤ ∫ s in (0 : ℝ)..t, (L * ‖δ s‖ + ρ₂) := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      refine intervalIntegral.integral_mono_on ht.1
        (hg1_cont.norm.intervalIntegrable_of_Icc ht.1)
        (hrhs_cont.intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
      have hs₁ : s ∈ Set.Icc 0 t₁ := ht_sub hs
      have hzs : ‖z s‖ ≤ 2 * C := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hz_in_B s hs₁
      rw [hU.norm_map]
      calc ‖P (z s) - P (z_a s) + R_sol s + R_a s‖
          ≤ ‖P (z s) - P (z_a s)‖ + ‖R_sol s‖ + ‖R_a s‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ L * ‖δ s‖ + ρ_sol + ρ_a :=
            add_le_add (add_le_add (hP_lip (z s) (hz_in_B s hs₁) (z_a s) (hza_in_B s hs₁))
              (hRs_norm s (hsub₁ hs₁) hzs)) (hRa_norm s (hsub₁ hs₁))
        _ = L * ‖δ s‖ + ρ₂ := by dsimp [ρ₂]; ring
    calc ‖U t (δ 0) + U t (∫ s in (0 : ℝ)..t, U (-s) (F s))‖
        ≤ ‖U t (δ 0)‖ + ‖U t (∫ s in (0 : ℝ)..t, U (-s) (F s))‖ := norm_add_le _ _
      _ = ‖δ 0‖ + ‖∫ s in (0 : ℝ)..t, U (-s) (F s)‖ := by rw [hU.norm_map, hU.norm_map]
      _ ≤ ‖δ 0‖ + (‖∫ s in (0 : ℝ)..t, U (-s) (F_nl s)‖ +
            ‖∫ s in (0 : ℝ)..t, U (-s) (R_osc s)‖) := by
          rw [hint_split]; exact add_le_add le_rfl (norm_add_le _ _)
      _ ≤ K0 + ∫ s in (0 : ℝ)..t, (L * ‖δ s‖ + ρ₂) := by dsimp [K0]; linarith
  have h_all_le_C : ∀ t ∈ Set.Icc 0 T, ‖δ t‖ ≤ C := by
    intro t₁ ht₁
    have ht₁0 : 0 ≤ t₁ := ht₁.1
    by_contra hgt_not
    have hgt : C < ‖δ t₁‖ := lt_of_not_ge hgt_not
    let dExt : ℝ → ℝ := fun s ↦ ‖δ (Set.projIcc 0 t₁ ht₁0 s)‖
    have hdExt : Continuous dExt :=
      (hδ_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).comp_continuous
        (continuous_subtype_val.comp continuous_projIcc)
        (fun s ↦ (Set.projIcc 0 t₁ ht₁0 s).2) |>.norm
    have hdExt_eq : ∀ s ∈ Set.Icc 0 t₁, dExt s = ‖δ s‖ := fun s hs ↦ by
      dsimp [dExt]; rw [congrArg Subtype.val (Set.projIcc_of_mem ht₁0 hs)]
    let E_eq : Set ℝ := Set.Icc 0 t₁ ∩ dExt ⁻¹' {C}
    have hclosed : IsClosed E_eq := isClosed_Icc.inter (isClosed_singleton.preimage hdExt)
    obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc ht₁0
      ((hδ_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).norm) ⟨h0_lt.le, hgt.le⟩
    have hne : E_eq.Nonempty := ⟨r₀, hr₀_mem, by
      rw [Set.mem_preimage, Set.mem_singleton_iff, hdExt_eq r₀ hr₀_mem]; exact hr₀_eq⟩
    have hbdd : BddBelow E_eq := ⟨0, fun s hs ↦ hs.1.1⟩
    let t_star : ℝ := sInf E_eq
    have ht_star_mem : t_star ∈ E_eq := hclosed.csInf_mem hne hbdd
    have ht_star_Icc : t_star ∈ Set.Icc 0 T := ⟨ht_star_mem.1.1, ht_star_mem.1.2.trans ht₁.2⟩
    have ht_star_val : ‖δ t_star‖ = C := by
      have h := ht_star_mem.2
      rwa [Set.mem_preimage, Set.mem_singleton_iff, hdExt_eq t_star ht_star_mem.1] at h
    have hbefore : ∀ s ∈ Set.Icc 0 t_star, ‖δ s‖ ≤ C := by
      intro s hs
      by_contra hs_gt_not
      have hs_gt : C < ‖δ s‖ := lt_of_not_ge hs_gt_not
      have hs_sub : Set.Icc 0 s ⊆ Set.Icc 0 t₁ :=
        Set.Icc_subset_Icc_right (hs.2.trans ht_star_mem.1.2)
      obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc hs.1
        ((hδ_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).mono hs_sub).norm ⟨h0_lt.le, hs_gt.le⟩
      have hr₁_E : r₁ ∈ E_eq := ⟨hs_sub hr₁_mem, by
        rw [Set.mem_preimage, Set.mem_singleton_iff, hdExt_eq r₁ (hs_sub hr₁_mem)]; exact hr₁_eq⟩
      have hr₁_lt_s : r₁ < s := lt_of_le_of_ne hr₁_mem.2 fun heq ↦ by
        rw [heq] at hr₁_eq; linarith
      linarith [csInf_le hbdd hr₁_E, hs.2]
    have hbound_star := h_est_on ht_star_Icc hbefore t_star ⟨ht_star_Icc.1, le_rfl⟩
    have hlt_C : gronwallBound K0 L ρ₂ t_star < C :=
      (hmono ht_star_Icc.2).trans_lt hboot
    linarith
  have h_final := h_est_on ⟨hT, le_rfl⟩ h_all_le_C
  intro t ht
  have hb_t := h_final t ht
  have hlt_t : ‖δ t‖ < C := hb_t.trans_lt ((hmono ht.2).trans_lt hboot)
  have hz_t : ‖z t‖ ≤ 2 * C := by
    calc ‖z t‖ = ‖δ t + z_a t‖ := by simp [δ]
      _ ≤ ‖δ t‖ + ‖z_a t‖ := norm_add_le _ _
      _ ≤ C + C := add_le_add hlt_t.le (hza_norm t ht)
      _ = 2 * C := by ring
  exact ⟨hb_t, hlt_t, hz_t⟩

/-- Generalized two-sided Duhamel–Grönwall nonlinear comparison on `[-T, T]` accommodating both a
bootstrap-controlled remainder `R_sol` on `z` and an oscillatory remainder `R_osc` whose Duhamel
integral is bounded by `ρ_osc`. -/
theorem duhamel_gronwall_approx_osc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} {U : ℝ → E →L[ℝ] E} (hU : IsUnitaryGroupGenerator A U)
    {P : E → E} {P' : E → E →L[ℝ] E} {z z_a R_sol R_a R_osc : ℝ → E}
    {T C ρ₁ ρ_sol ρ_a ρ_osc : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hρ₁ : 0 ≤ ρ₁) (hρs : 0 ≤ ρ_sol) (hρa : 0 ≤ ρ_a)
    (hρo : 0 ≤ ρ_osc)
    (hz : ∀ t ∈ Set.Icc (-T) T,
      HasDerivWithinAt z (A (z t) + P (z t) + R_sol t) (Set.Icc (-T) T) t)
    (hza : ∀ t ∈ Set.Icc (-T) T,
      HasDerivWithinAt z_a (A (z_a t) + P (z_a t) - R_a t - R_osc t) (Set.Icc (-T) T) t)
    (hza_norm : ∀ t ∈ Set.Icc (-T) T, ‖z_a t‖ ≤ C)
    (hRs_cont : ContinuousOn R_sol (Set.Icc (-T) T))
    (hRs_norm : ∀ t ∈ Set.Icc (-T) T, ‖z t‖ ≤ 2 * C → ‖R_sol t‖ ≤ ρ_sol)
    (hRa_cont : ContinuousOn R_a (Set.Icc (-T) T))
    (hRa_norm : ∀ t ∈ Set.Icc (-T) T, ‖R_a t‖ ≤ ρ_a)
    (hRo_cont : ContinuousOn R_osc (Set.Icc (-T) T))
    (hRo_int : ∀ t ∈ Set.Icc (-T) T, ‖∫ s in (0 : ℝ)..t, U (-s) (R_osc s)‖ ≤ ρ_osc)
    (hP : ∀ w ∈ Metric.closedBall (0 : E) (2 * C),
      HasFDerivWithinAt P (P' w) (Metric.closedBall (0 : E) (2 * C)) w ∧
        ‖P' w‖ ≤ 3 * ρ₁ * ‖w‖ ^ 2)
    (hboot : gronwallBound (‖z 0 - z_a 0‖ + ρ_osc) (12 * ρ₁ * C ^ 2) (ρ_sol + ρ_a) T < C) :
    ∀ t ∈ Set.Icc (-T) T,
      ‖z t - z_a t‖ ≤ gronwallBound (‖z 0 - z_a 0‖ + ρ_osc) (12 * ρ₁ * C ^ 2) (ρ_sol + ρ_a) |t| ∧
        ‖z t - z_a t‖ < C ∧
        ‖z t‖ ≤ 2 * C ∧
        z t - z_a t = U t (z 0 - z_a 0) +
          U t (∫ s in (0 : ℝ)..t, U (-s) (P (z s) - P (z_a s) + R_sol s + R_a s + R_osc s)) := by
  have hsub_pos : Set.Icc 0 T ⊆ Set.Icc (-T) T :=
    Set.Icc_subset_Icc (neg_nonpos.2 hT) le_rfl
  have hpos := duhamel_gronwall_approx_osc_nonneg hU hT hC hρ₁ hρs hρa hρo
    (fun t ht ↦ (hz t (hsub_pos ht)).mono hsub_pos)
    (fun t ht ↦ (hza t (hsub_pos ht)).mono hsub_pos)
    (fun t ht ↦ hza_norm t (hsub_pos ht))
    (hRs_cont.mono hsub_pos) (fun t ht hzt ↦ hRs_norm t (hsub_pos ht) hzt)
    (hRa_cont.mono hsub_pos) (fun t ht ↦ hRa_norm t (hsub_pos ht))
    (hRo_cont.mono hsub_pos) (fun t ht ↦ hRo_int t (hsub_pos ht))
    hP hboot
  have hmaps_neg : Set.MapsTo Neg.neg (Set.Icc 0 T) (Set.Icc (-T) T) := fun s hs ↦
    ⟨neg_le_neg hs.2, by linarith [hs.1]⟩
  have hneg := duhamel_gronwall_approx_osc_nonneg hU.neg hT hC hρ₁ hρs hρa hρo
    (z := fun s ↦ z (-s)) (z_a := fun s ↦ z_a (-s))
    (R_sol := fun s ↦ -R_sol (-s)) (R_a := fun s ↦ -R_a (-s)) (R_osc := fun s ↦ -R_osc (-s))
    (P := fun w ↦ -P w) (P' := fun w ↦ -P' w)
    (fun s hs ↦ ((hz (-s) (hmaps_neg hs)).scomp s
      (hasDerivAt_neg s).hasDerivWithinAt hmaps_neg).congr_deriv
      (by rw [neg_apply, neg_one_smul]; abel))
    (fun s hs ↦ ((hza (-s) (hmaps_neg hs)).scomp s
      (hasDerivAt_neg s).hasDerivWithinAt hmaps_neg).congr_deriv
      (by rw [neg_apply, neg_one_smul]; abel))
    (fun s hs ↦ hza_norm (-s) (hmaps_neg hs))
    ((hRs_cont.comp continuous_neg.continuousOn hmaps_neg).neg)
    (fun s hs hzs ↦ by rw [norm_neg]; exact hRs_norm (-s) (hmaps_neg hs) hzs)
    ((hRa_cont.comp continuous_neg.continuousOn hmaps_neg).neg)
    (fun s hs ↦ by rw [norm_neg]; exact hRa_norm (-s) (hmaps_neg hs))
    ((hRo_cont.comp continuous_neg.continuousOn hmaps_neg).neg)
    (fun t ht ↦ by
      have heq : (∫ s in (0 : ℝ)..t, U (-(-s)) (-R_osc (-s))) =
          ∫ u in (0 : ℝ)..(-t), U (-u) (R_osc u) := by
        simp_rw [map_neg]
        rw [intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_neg (fun u ↦ U (-u) (R_osc u)),
          neg_zero, intervalIntegral.integral_symm, neg_neg]
      change ‖∫ s in (0 : ℝ)..t, U (-(-s)) (-R_osc (-s))‖ ≤ ρ_osc
      rw [heq]; exact hRo_int (-t) (hmaps_neg ht))
    (fun w hw ↦ ⟨(hP w hw).1.neg, by rw [norm_neg]; exact (hP w hw).2⟩)
    (by simpa only [neg_zero] using hboot)
  have hbounds : ∀ t ∈ Set.Icc (-T) T,
      ‖z t - z_a t‖ ≤
          gronwallBound (‖z 0 - z_a 0‖ + ρ_osc) (12 * ρ₁ * C ^ 2) (ρ_sol + ρ_a) |t| ∧
        ‖z t - z_a t‖ < C ∧ ‖z t‖ ≤ 2 * C := by
    intro t ht
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]; exact hpos t ⟨ht0, ht.2⟩
    · have hmt : -t ∈ Set.Icc 0 T := ⟨neg_nonneg.2 ht0, by linarith [ht.1]⟩
      have hn := hneg (-t) hmt
      rw [neg_neg, neg_zero, ← abs_of_nonpos ht0] at hn; exact hn
  have hz_cont : ContinuousOn z (Set.Icc (-T) T) := fun s hs ↦ (hz s hs).continuousWithinAt
  have hza_cont : ContinuousOn z_a (Set.Icc (-T) T) := fun s hs ↦ (hza s hs).continuousWithinAt
  have hP_cont : ContinuousOn P (Metric.closedBall (0 : E) (2 * C)) :=
    fun w hw ↦ (hP w hw).1.continuousWithinAt
  have hz_mem : ∀ s ∈ Set.Icc (-T) T, z s ∈ Metric.closedBall (0 : E) (2 * C) := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hbounds s hs).2.2
  have hza_mem : ∀ s ∈ Set.Icc (-T) T, z_a s ∈ Metric.closedBall (0 : E) (2 * C) := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [hza_norm s hs]
  let F : ℝ → E := fun s ↦ P (z s) - P (z_a s) + R_sol s + R_a s + R_osc s
  have hF_cont : ContinuousOn F (Set.Icc (-T) T) :=
    (((hP_cont.comp hz_cont hz_mem).sub (hP_cont.comp hza_cont hza_mem)).add hRs_cont).add
      hRa_cont |>.add hRo_cont
  have hδ_der : ∀ s ∈ Set.Icc (-T) T,
      HasDerivWithinAt (fun r ↦ z r - z_a r) (A (z s - z_a s) + F s) (Set.Icc (-T) T) s := by
    intro s hs; convert (hz s hs).sub (hza s hs) using 1; simp only [F, map_sub]; abel
  intro t ht
  obtain ⟨hb1, hb2, hb3⟩ := hbounds t ht
  refine ⟨hb1, hb2, hb3, duhamel_linear_sub hU ⟨neg_nonpos.2 hT, hT⟩ hF_cont hδ_der ht⟩

end OscillatoryDuhamel

section CutoffFlowsAndUniqueness

private noncomputable def smoothBallCutoff {E : Type*} [NormedAddCommGroup E] (R : ℝ) (z : E) :
    ℝ :=
  Real.smoothTransition ((4 * R ^ 2 - ‖z‖ ^ 2) / (3 * R ^ 2))

private lemma smoothBallCutoff_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) : ContDiff ℝ ∞ (smoothBallCutoff (E := E) R) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.sub (contDiff_norm_sq (E := E) ℝ)).div_const _)

private lemma smoothBallCutoff_eq_one_of_norm_le {E : Type*} [NormedAddCommGroup E]
    {R : ℝ} (hR : 0 < R) {z : E} (hz : ‖z‖ ≤ R) :
    smoothBallCutoff R z = 1 := by
  rw [smoothBallCutoff, Real.smoothTransition.eq_one_iff_one_le, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg z]

private lemma smoothBallCutoff_eq_zero_of_le_norm {E : Type*} [NormedAddCommGroup E]
    {R : ℝ} (hR : 0 < R) {z : E} (hz : 2 * R ≤ ‖z‖) :
    smoothBallCutoff R z = 0 := by
  rw [smoothBallCutoff, Real.smoothTransition.zero_iff_nonpos]
  have hsq : 4 * R ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (mul_nonneg (by norm_num) (sq_nonneg R))

/-- Smooth compactly supported radial truncation of `H : E → ℝ` agreeing with `H` on
`Metric.ball 0 R`. -/
noncomputable def truncRadialHam {E : Type*} [NormedAddCommGroup E]
    (R : ℝ) (H : E → ℝ) (z : E) : ℝ :=
  smoothBallCutoff R z * H z

private lemma truncRadialHam_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    {R : ℝ} (hR : 0 < R) (H : E → ℝ) {z : E} (hz : ‖z‖ < R) :
    truncRadialHam R H =ᶠ[nhds z] H :=
  Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)) fun _ hy ↦ by
    rw [truncRadialHam, smoothBallCutoff_eq_one_of_norm_le hR (mem_ball_zero_iff.mp hy).le, one_mul]

private lemma truncRadialHam_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : TauCeti.SymplecticForm E) {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {R : ℝ} (hR : 0 < R) :
    ∃ K, LipschitzWith K (Ω.hamiltonianVectorField (truncRadialHam R H)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcd : ContDiff ℝ 2 (truncRadialHam R H) :=
    ((smoothBallCutoff_contDiff (E := E) R).of_le (by norm_num)).mul hH
  have hsup : HasCompactSupport (truncRadialHam R H) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * R))
      fun z hz ↦ ?_
    rw [Function.mem_support] at hz; rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    exact hz (by
      change smoothBallCutoff R z * H z = 0
      rw [smoothBallCutoff_eq_zero_of_le_norm hR hlt.le, zero_mul])
  exact Ω.exists_lipschitzWith_hamiltonianVectorField hcd hsup

/-- Global Hamiltonian flow of `truncRadialHam R H` on a finite-dimensional symplectic Hilbert
space, solving `d/dt x = Ω.hamiltonianVectorField H x` whenever `‖x t‖ < R`. -/
noncomputable def cutoffHamFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : TauCeti.SymplecticForm E) {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {R : ℝ} (hR : 0 < R) : Flow ℝ E :=
  Ω.hamiltonianFlow (truncRadialHam R H) (Classical.choose_spec (truncRadialHam_lipschitz Ω hH hR))

theorem cutoffHamFlow_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : TauCeti.SymplecticForm E) {H : E → ℝ} (hH : ContDiff ℝ 2 H)
    {R : ℝ} (hR : 0 < R) (z : E) : cutoffHamFlow Ω hH hR 0 z = z :=
  (cutoffHamFlow Ω hH hR).map_zero_apply z

theorem hasDerivAt_cutoffHamFlow_of_norm_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Ω : TauCeti.SymplecticForm E)
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) {R : ℝ} (hR : 0 < R) (z₀ : E) {t : ℝ}
    (ht : ‖cutoffHamFlow Ω hH hR t z₀‖ < R) :
    HasDerivAt (fun τ ↦ cutoffHamFlow Ω hH hR τ z₀)
      (Ω.hamiltonianVectorField H (cutoffHamFlow Ω hH hR t z₀)) t := by
  have hd := Ω.hasDerivAt_hamiltonianFlow (truncRadialHam R H)
    (Classical.choose_spec (truncRadialHam_lipschitz Ω hH hR)) z₀ t
  have heq := Ω.hamiltonianVectorField_congr_of_eventuallyEq (truncRadialHam_eventuallyEq hR H ht)
  exact hd.congr_deriv heq

theorem norm_reflectPhase_eq {N : ℕ} {s σ : ℝ} (z : PhaseSpace N s σ) :
    ‖reflectPhase N s σ z‖ = ‖z‖ := by
  have hsq : ‖reflectPhase N s σ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← norm_reflectPhase]
    simp [PhaseSpace.norm_sq_eq]
  nlinarith [norm_nonneg (reflectPhase N s σ z), norm_nonneg z]
where
  norm_reflectPhase (z : PhaseSpace N s σ) :
      ‖reflectPhase N s σ z‖ ^ 2 = ‖z‖ ^ 2 := by
    have hcoeff : ∀ (u v : WeightedSeq N s σ),
        (∀ j, toSiteSeq u j = -toSiteSeq v (reflectIdx N j)) →
        ∀ k : LatticeIdx N, u.coeff k = if 1 ≤ k.1 then v.coeff k else -v.coeff k := by
      intro u v huv k
      let eR : LatticeIdx N ≃ LatticeIdx N :=
        ⟨reflectIdx N, reflectIdx N, reflectIdx_reflectIdx N, reflectIdx_reflectIdx N⟩
      rw [← ofSiteSeq_toSiteSeq u, ← ofSiteSeq_toSiteSeq v, ofSiteSeq_coeff, ofSiteSeq_coeff,
        ← Equiv.sum_comp eR]
      have h1 : (∑ x : LatticeIdx N, toSiteSeq u (eR x) * fourierBasisPBC N k (eR x)) =
          ∑ x : LatticeIdx N, -toSiteSeq v x * fourierBasisPBC N k (reflectIdx N x) :=
        Finset.sum_congr rfl fun j _ ↦ by
          change toSiteSeq u (reflectIdx N j) * fourierBasisPBC N k (reflectIdx N j) = _
          rw [huv, reflectIdx_reflectIdx]
      rw [h1]; simp_rw [fourierBasisPBC_reflectIdx]; split_ifs
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hf := hcoeff _ _ (toSiteSeq_reflectPhase_fst z)
    have hs := hcoeff _ _ (toSiteSeq_reflectPhase_snd z)
    rw [PhaseSpace.norm_sq_eq, PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq,
      WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hf]; split_ifs <;> ring
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hs]; split_ifs <;> ring

theorem cutoffHamFlow_reflectPhase {N : ℕ} {s σ : ℝ}
    {H : PhaseSpace N s σ → ℝ} (hH : ContDiff ℝ 2 H)
    (hInv : ∀ y, H (reflectPhase N s σ y) = H y) {R : ℝ} (hR : 0 < R)
    (t : ℝ) (z : PhaseSpace N s σ) :
    cutoffHamFlow (phaseSymplecticForm N s σ) hH hR t (reflectPhase N s σ z) =
      reflectPhase N s σ (cutoffHamFlow (phaseSymplecticForm N s σ) hH hR t z) := by
  have htruncInv : ∀ y, truncRadialHam R H (reflectPhase N s σ y) = truncRadialHam R H y :=
    fun y ↦ by simp only [truncRadialHam, smoothBallCutoff, norm_reflectPhase_eq, hInv]
  have hcd_trunc : ContDiff ℝ 2 (truncRadialHam R H) :=
    ((smoothBallCutoff_contDiff (E := PhaseSpace N s σ) R).of_le (by norm_num)).mul hH
  have hXeq : ∀ y, (phaseSymplecticForm N s σ).hamiltonianVectorField (truncRadialHam R H)
      (reflectPhase N s σ y) =
      reflectPhase N s σ
        ((phaseSymplecticForm N s σ).hamiltonianVectorField (truncRadialHam R H) y) := fun y ↦ by
    have hp := hamiltonianVectorField_comp_linearSymplectomorphism
      (isSymplectomorphism_reflectPhase N s σ) (hcd_trunc.differentiable (by norm_num)) y
    rw [show (fun w ↦ truncRadialHam R H (reflectPhase N s σ w)) = truncRadialHam R H from
      funext htruncInv] at hp
    have hsym := congrArg (reflectPhase N s σ) hp
    simpa [reflectPhase_symm, reflectPhase_reflectPhase] using hsym.symm
  let Rclm : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
    (reflectPhase N s σ).toLinearMap.toContinuousLinearMap
  have hL := Classical.choose_spec (truncRadialHam_lipschitz (phaseSymplecticForm N s σ) hH hR)
  have hγ : ∀ τ, HasDerivAt
      (fun τ ↦ reflectPhase N s σ (cutoffHamFlow (phaseSymplecticForm N s σ) hH hR τ z))
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (truncRadialHam R H)
        (reflectPhase N s σ (cutoffHamFlow (phaseSymplecticForm N s σ) hH hR τ z))) τ :=
    fun τ ↦ by
      have hd := Rclm.hasFDerivAt.comp_hasDerivAt τ
        ((phaseSymplecticForm N s σ).hasDerivAt_hamiltonianFlow (truncRadialHam R H) hL z τ)
      refine hd.congr_deriv ?_
      change reflectPhase N s σ ((phaseSymplecticForm N s σ).hamiltonianVectorField
        (truncRadialHam R H) (cutoffHamFlow (phaseSymplecticForm N s σ) hH hR τ z)) = _
      rw [← hXeq]
  have hu := TauCeti.eq_flowOfLipschitz hL hγ t
  rw [← TauCeti.SymplecticForm.hamiltonianFlow_eq] at hu
  change reflectPhase N s σ (cutoffHamFlow (phaseSymplecticForm N s σ) hH hR t z) =
    cutoffHamFlow (phaseSymplecticForm N s σ) hH hR t
      (reflectPhase N s σ (cutoffHamFlow (phaseSymplecticForm N s σ) hH hR 0 z)) at hu
  rw [cutoffHamFlow_zero] at hu
  exact hu.symm

theorem isSkewSymmetric_cutoffHamFlow {N : ℕ} {s σ : ℝ}
    {H : PhaseSpace N s σ → ℝ} (hH : ContDiff ℝ 2 H)
    (hInv : ∀ y, H (reflectPhase N s σ y) = H y) {R : ℝ} (hR : 0 < R)
    {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) (t : ℝ) :
    IsSkewSymmetric (cutoffHamFlow (phaseSymplecticForm N s σ) hH hR t z) := by
  rw [isSkewSymmetric_iff_reflectPhase] at hz ⊢
  rw [← cutoffHamFlow_reflectPhase hH hInv hR t z, hz]

/-- Uniqueness on `[-T, T]` for `HasDerivWithinAt` trajectories of any `C²` Hamiltonian vector
field on a finite-dimensional symplectic space. -/
theorem eq_of_hasDerivWithinAt_hamiltonianVectorField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Ω : TauCeti.SymplecticForm E)
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → E}
    (hu : ∀ t ∈ Set.Icc (-T) T,
      HasDerivWithinAt u (Ω.hamiltonianVectorField H (u t)) (Set.Icc (-T) T) t)
    (hv : ∀ t ∈ Set.Icc (-T) T,
      HasDerivWithinAt v (Ω.hamiltonianVectorField H (v t)) (Set.Icc (-T) T) t)
    (h0 : u 0 = v 0) :
    ∀ t ∈ Set.Icc (-T) T, u t = v t := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let X := Ω.hamiltonianVectorField H
  have hX_cd : ContDiff ℝ 1 X := Ω.contDiff_hamiltonianVectorField hH
  have hu_cont : ContinuousOn u (Set.Icc (-T) T) := fun t ht ↦ (hu t ht).continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc (-T) T) := fun t ht ↦ (hv t ht).continuousWithinAt
  have hne : (Set.Icc (-T) T).Nonempty := ⟨0, neg_nonpos.2 hT, hT⟩
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  let M : ℝ := max (max Mu Mv) 1
  have hmem_u : ∀ t ∈ Set.Icc (-T) T, u t ∈ Metric.closedBall (0 : E) M := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hMu t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hmem_v : ∀ t ∈ Set.Icc (-T) T, v t ∈ Metric.closedBall (0 : E) M := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hMv t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨L0, hL0⟩ := (isCompact_closedBall (0 : E) M).exists_bound_of_continuousOn
    (hX_cd.continuous_fderiv one_ne_zero).continuousOn
  let L : ℝ := max L0 0
  have hL : 0 ≤ L := le_max_right _ _
  have hX_lip : ∀ x ∈ Metric.closedBall (0 : E) M, ∀ y ∈ Metric.closedBall (0 : E) M,
      ‖X x - X y‖ ≤ L * ‖x - y‖ := fun x hx y hy ↦
    (convex_closedBall (0 : E) M).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hX_cd.differentiable one_ne_zero w)
      (fun w hw ↦ (hL0 w hw).trans (le_max_left _ _)) hy hx
  have h_nonneg : ∀ (X' : E → E), Continuous X' →
      (∀ x ∈ Metric.closedBall (0 : E) M, ∀ y ∈ Metric.closedBall (0 : E) M,
        ‖X' x - X' y‖ ≤ L * ‖x - y‖) →
      ∀ (u' v' : ℝ → E),
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u' (X' (u' t)) (Set.Icc 0 T) t) →
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt v' (X' (v' t)) (Set.Icc 0 T) t) →
      (∀ t ∈ Set.Icc 0 T, u' t ∈ Metric.closedBall (0 : E) M) →
      (∀ t ∈ Set.Icc 0 T, v' t ∈ Metric.closedBall (0 : E) M) →
      u' 0 = v' 0 →
      ∀ t ∈ Set.Icc 0 T, u' t = v' t := by
    intro X' hX'_cont hX'_lip u' v' hu' hv' hmu hmv h0' t ht
    let δ : ℝ → E := fun s ↦ u' s - v' s
    have hu'_cont : ContinuousOn u' (Set.Icc 0 T) := fun s hs ↦ (hu' s hs).continuousWithinAt
    have hv'_cont : ContinuousOn v' (Set.Icc 0 T) := fun s hs ↦ (hv' s hs).continuousWithinAt
    have hδ_cont : ContinuousOn δ (Set.Icc 0 T) := hu'_cont.sub hv'_cont
    have hδ_der : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt δ (X' (u' s) - X' (v' s)) (Set.Icc 0 T) s :=
      fun s hs ↦ (hu' s hs).sub (hv' s hs)
    have hF_cont : ContinuousOn (fun s ↦ X' (u' s) - X' (v' s)) (Set.Icc 0 T) :=
      (hX'_cont.comp_continuousOn hu'_cont).sub (hX'_cont.comp_continuousOn hv'_cont)
    have hbd : ∀ r ∈ Set.Icc 0 T, ‖δ r‖ ≤ 0 + ∫ s in (0 : ℝ)..r, (L * ‖δ s‖ + 0) := by
      intro r hr
      have hr_sub : Set.Icc 0 r ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hr.2
      have hsub' : Set.uIcc 0 r ⊆ Set.Icc 0 T := by
        rw [Set.uIcc_of_le hr.1]; exact hr_sub
      have hftc : δ r - δ 0 = ∫ s in (0 : ℝ)..r, (X' (u' s) - X' (v' s)) := by
        symm
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hδ_cont.mono hsub')
          (fun s hs ↦ ?_) ((hF_cont.mono hr_sub).intervalIntegrable_of_Icc hr.1)
        rw [min_eq_left hr.1, max_eq_right hr.1] at hs
        have hsm : s ∈ Set.Icc 0 T := hr_sub ⟨hs.1.le, hs.2.le⟩
        exact ((hδ_der s hsm).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le hr.2))).hasDerivWithinAt
      have hδ0 : δ 0 = 0 := by simp [δ, h0']
      rw [hδ0, sub_zero] at hftc
      rw [hftc, zero_add]
      refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
      refine intervalIntegral.integral_mono_on hr.1
        ((hF_cont.mono hr_sub).norm.intervalIntegrable_of_Icc hr.1)
        ((continuousOn_const.mul (hδ_cont.mono hr_sub).norm).add continuousOn_const
          |>.intervalIntegrable_of_Icc hr.1) fun s hs ↦ ?_
      rw [add_zero]
      exact hX'_lip (u' s) (hmu s (hr_sub hs)) (v' s) (hmv s (hr_sub hs))
    have hgr := norm_le_gronwallBound_of_integral_le hT hL hδ_cont hbd t ht
    rw [gronwallBound_ε0, zero_mul] at hgr
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hgr)
  have hsub_pos : Set.Icc 0 T ⊆ Set.Icc (-T) T := Set.Icc_subset_Icc (neg_nonpos.2 hT) le_rfl
  have hpos := h_nonneg X hX_cd.continuous hX_lip u v
    (fun t ht ↦ (hu t (hsub_pos ht)).mono hsub_pos)
    (fun t ht ↦ (hv t (hsub_pos ht)).mono hsub_pos)
    (fun t ht ↦ hmem_u t (hsub_pos ht)) (fun t ht ↦ hmem_v t (hsub_pos ht)) h0
  have hmaps_neg : Set.MapsTo Neg.neg (Set.Icc 0 T) (Set.Icc (-T) T) := fun s hs ↦
    ⟨neg_le_neg hs.2, by linarith [hs.1]⟩
  have hneg := h_nonneg (-X) hX_cd.continuous.neg
    (fun x hx y hy ↦ by
      calc ‖(-X) x - (-X) y‖ = ‖-(X x - X y)‖ := by
            simp only [Pi.neg_apply]; congr 1; abel
        _ = ‖X x - X y‖ := norm_neg _
        _ ≤ L * ‖x - y‖ := hX_lip x hx y hy)
    (fun s ↦ u (-s)) (fun s ↦ v (-s))
    (fun s hs ↦ ((hu (-s) (hmaps_neg hs)).scomp s
      (hasDerivAt_neg s).hasDerivWithinAt hmaps_neg).congr_deriv
      (by rw [Pi.neg_apply, neg_one_smul]))
    (fun s hs ↦ ((hv (-s) (hmaps_neg hs)).scomp s
      (hasDerivAt_neg s).hasDerivWithinAt hmaps_neg).congr_deriv
      (by rw [Pi.neg_apply, neg_one_smul]))
    (fun s hs ↦ hmem_u (-s) (hmaps_neg hs))
    (fun s hs ↦ hmem_v (-s) (hmaps_neg hs))
    (by simpa only [neg_zero] using h0)
  intro t ht
  rcases le_total 0 t with ht0 | ht0
  · exact hpos t ⟨ht0, ht.2⟩
  · have hm : -t ∈ Set.Icc 0 T := ⟨neg_nonneg.2 ht0, by linarith [ht.1]⟩
    simpa only [neg_neg] using hneg (-t) hm

end CutoffFlowsAndUniqueness

section NormalFormTransportAndIBP

/-- Inverse Birkhoff transformation norm bound `‖𝒯⁻¹ z‖ ≤ 4 ‖z‖` on the half-radius ball. -/
theorem norm_birkhoffTransformInv_le {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {H₁ H₂ : PhaseSpace N s σ → ℝ} (hH1 : IsHomogHamClass N s σ 1 H₁)
    (hH2 : IsHomogHamClass N s σ 2 H₂) {z : PhaseSpace N s σ}
    (hz : ‖z‖ < birkhoffRadius a (hamVecNorm N s σ H₁) (hamVecNorm N s σ H₂) / 2) :
    ‖birkhoffTransformInv ha0 ha1 hH1 hH2 z‖ ≤ 4 * ‖z‖ := by
  let M₁ := hamVecNorm N s σ H₁
  let M₂ := hamVecNorm N s σ H₂
  let χ₁ := birkhoffGen1 ha0 ha1 hH1
  let χ₂ := birkhoffGen2 ha0 ha1 hH1 hH2
  let hχ1 := birkhoffGen1_isHomog ha0 ha1 hH1
  let hχ2 := birkhoffGen2_isHomog ha0 ha1 hH1 hH2
  have hc0 : 0 ≤ homologicalConst a := (homologicalConst_pos ha0 ha1).le
  have hχ1_le : hamVecNorm N s σ χ₁ ≤ homologicalConst a * M₁ := by
    dsimp only [χ₁, M₁]
    rw [birkhoffGen1_def, ← hamVecNorm_neg_eq H₁]
    exact hamVecNorm_homologSol1_le ha0 ha1 hH1.neg
  have hχ2_le : hamVecNorm N s σ χ₂ ≤
      homologicalConst a * (2 * M₁ * (homologicalConst a * M₁) + M₂) := by
    have hpb := hamVecNorm_poissonBracket_le hH1 hχ1
    push_cast at hpb
    have hsm := hamVecNorm_smul_add_le (hH1.poissonBracket hχ1) hH2 (1 / 2 : ℝ)
    rw [abs_of_pos (by norm_num)] at hsm
    have hM1 : 0 ≤ M₁ := hamVecNorm_nonneg N s σ H₁
    have hc1_nn : 0 ≤ hamVecNorm N s σ χ₁ := hamVecNorm_nonneg N s σ χ₁
    have hf2_le : hamVecNorm N s σ ((1 / 2 : ℝ) •
          (phaseSymplecticForm N s σ).poissonBracket H₁ χ₁ + H₂) ≤
        2 * M₁ * (homologicalConst a * M₁) + M₂ := by
      have hpb' : hamVecNorm N s σ ((phaseSymplecticForm N s σ).poissonBracket H₁ χ₁) ≤
          4 * M₁ * (homologicalConst a * M₁) :=
        hpb.trans (by nlinarith)
      linarith
    have h2 := hamVecNorm_homologSol2_le ha0 ha1
      ((((hH1.poissonBracket (isHomogHamClass_homologSol1 ha0 ha1 hH1.neg)).smul
        (1 / 2 : ℝ)).add hH2).neg)
    rw [hamVecNorm_neg_eq] at h2
    dsimp only [χ₂]
    rw [birkhoffGen2_def]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hc0)
    rw [← birkhoffGen1_def]
    exact hf2_le
  have hmono : ∀ (r : ℕ) {m M : ℝ}, m ≤ M → lieFlowRadius r M ≤ lieFlowRadius r m := by
    intro r m M h
    rw [lieFlowRadius_def, lieFlowRadius_def, lieOuterRadius_def, lieOuterRadius_def]
    have hm : (0 : ℝ) < max 1 m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM : (0 : ℝ) < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmax := max_le_max_left 1 h
    have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hinv : (8 * ((r : ℝ) + 1) * max 1 M)⁻¹ ≤ (8 * ((r : ℝ) + 1) * max 1 m)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith)
    linarith
  have hz1 : z ∈ Metric.ball 0 (lieFlowRadius 1 (hamVecNorm N s σ χ₁)) := by
    rw [mem_ball_zero_iff]
    have hrad : birkhoffRadius a M₁ M₂ / 2 ≤ lieFlowRadius 1 (hamVecNorm N s σ χ₁) := by
      calc birkhoffRadius a M₁ M₂ / 2
          ≤ (lieFlowRadius 1 (homologicalConst a * M₁) / 2) / 2 := by
            rw [birkhoffRadius_def]
            exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        _ ≤ lieFlowRadius 1 (homologicalConst a * M₁) := by
            have := (lieFlowRadius_pos 1 (homologicalConst a * M₁)).le; linarith
        _ ≤ lieFlowRadius 1 (hamVecNorm N s σ χ₁) := hmono 1 hχ1_le
    exact hz.trans_le hrad
  have h1 : ‖lieTransformInv hχ1 z‖ ≤ 2 * ‖z‖ := lieTransformInv_norm_le (by omega) hχ1 hz1
  have hz2 : lieTransformInv hχ1 z ∈ Metric.ball 0 (lieFlowRadius 2 (hamVecNorm N s σ χ₂)) := by
    rw [mem_ball_zero_iff]
    have hrad : birkhoffRadius a M₁ M₂ ≤ lieFlowRadius 2 (hamVecNorm N s σ χ₂) := by
      calc birkhoffRadius a M₁ M₂
          ≤ lieFlowRadius 2 (homologicalConst a * (2 * M₁ * (homologicalConst a * M₁) + M₂)) / 2 :=
            by rw [birkhoffRadius_def]; exact min_le_right _ _
        _ ≤ lieFlowRadius 2 (homologicalConst a * (2 * M₁ * (homologicalConst a * M₁) + M₂)) := by
            have := (lieFlowRadius_pos 2
              (homologicalConst a * (2 * M₁ * (homologicalConst a * M₁) + M₂))).le; linarith
        _ ≤ lieFlowRadius 2 (hamVecNorm N s σ χ₂) := hmono 2 hχ2_le
    linarith
  have h2 : ‖lieTransformInv hχ2 (lieTransformInv hχ1 z)‖ ≤ 2 * ‖lieTransformInv hχ1 z‖ :=
    lieTransformInv_norm_le (by omega) hχ2 hz2
  rw [birkhoffTransformInv_def]; linarith

/-- Any normal-form homogeneous Hamiltonian `Z` (`{H₀₀, Z} = 0`) commutes with `harmonicFlow`,
and its Hamiltonian vector field is equivariant under `harmonicFlow`. -/
theorem harmonicFlow_neg_hamiltonianVectorField_of_isInNormalForm {N : ℕ} {s σ : ℝ} {r : ℕ}
    {Z : PhaseSpace N s σ → ℝ} (hZ_cl : IsHomogHamClass N s σ r Z) (hZ_nf : IsInNormalForm Z)
    (t : ℝ) (z : PhaseSpace N s σ) :
    harmonicFlow N s σ (-t)
        ((phaseSymplecticForm N s σ).hamiltonianVectorField Z (harmonicFlow N s σ t z)) =
      (phaseSymplecticForm N s σ).hamiltonianVectorField Z z := by
  have hZ_inv : ∀ τ (y : PhaseSpace N s σ), Z (harmonicFlow N s σ τ y) = Z y := fun τ y ↦ by
    rw [isInNormalForm_def] at hZ_nf
    have hd : ∀ s' : ℝ, HasDerivAt (fun s'' ↦ Z (harmonicFlow N s σ s'' y)) 0 s' := fun s' ↦ by
      simpa only [hZ_nf _, neg_zero] using hasDerivAt_comp_harmonicFlow hZ_cl.differentiable y s'
    exact is_const_of_deriv_eq_zero (fun s' ↦ (hd s').differentiableAt)
      (fun s' ↦ (hd s').deriv) τ 0 |>.trans (by simp)
  have hpb := hamiltonianVectorField_comp_linearSymplectomorphism
    (isSymplectomorphism_harmonicFlow N s σ t) hZ_cl.differentiable z
  simp only [show (fun y ↦ Z (harmonicFlow N s σ t y)) = Z from funext (hZ_inv t),
    ← LinearIsometryEquiv.toLinearEquiv_symm, LinearIsometryEquiv.coe_toLinearEquiv,
    harmonicFlow_symm] at hpb
  exact hpb.symm

private lemma homologSol1_phaseCast {N : ℕ} {s₁ σ₁ s₂ σ₂ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    {f₁ : PhaseSpace N s₁ σ₁ → ℝ} {f₂ : PhaseSpace N s₂ σ₂ → ℝ}
    (hf₁ : IsHomogHamClass N s₁ σ₁ 1 f₁) (hf₂ : IsHomogHamClass N s₂ σ₂ 1 f₂)
    (heq : ∀ z, f₂ (phaseCast N s₁ σ₁ s₂ σ₂ z) = f₁ z) (z : PhaseSpace N s₁ σ₁) :
    homologSol1 ha0 ha1 hf₂ (phaseCast N s₁ σ₁ s₂ σ₂ z) = homologSol1 ha0 ha1 hf₁ z := by
  let g : PhaseSpace N s₁ σ₁ → ℝ := fun w ↦ homologSol1 ha0 ha1 hf₂ (phaseCast N s₁ σ₁ s₂ σ₂ w)
  have hg : IsHomogHamClass N s₁ σ₁ 1 g := by
    obtain ⟨S, _, hfe⟩ :=
      (isHomogHamClass_def N s₂ σ₂ 1 _).mp (isHomogHamClass_homologSol1 ha0 ha1 hf₂)
    refine IsHomogHamClass.of_continuousMultilinear
      (S.compContinuousLinearMap (fun _ ↦ phaseCastCLM N s₁ σ₁ s₂ σ₂)) fun w ↦ ?_
    simp [g, phaseCastCLM_apply, hfe]
  have hpb : ∀ w, (phaseSymplecticForm N s₁ σ₁).poissonBracket
      (hamH0Rescaled N s₁ σ₁ a ha0) g w = f₁ w := fun w ↦ by
    have h := poissonBracket_phaseCast (N := N) (s₁ := s₁) (σ₁ := σ₁) (s₂ := s₂) (σ₂ := σ₂)
      (F := hamH0Rescaled N s₁ σ₁ a ha0) (G := g)
      (F' := hamH0Rescaled N s₂ σ₂ a ha0) (G' := homologSol1 ha0 ha1 hf₂)
      (isHomogHamClass_hamH0Rescaled N s₂ σ₂ a ha0).differentiable
      (isHomogHamClass_homologSol1 ha0 ha1 hf₂).differentiable
      (fun y ↦ by simp only [hamH0Rescaled_eq_sum_coeff, phaseCast_fst, phaseCast_snd,
        weightedCast_coeff])
      (fun _ ↦ rfl) w
    rw [← h, poissonBracket_hamH0Rescaled_homologSol1 ha0 ha1 hf₂, heq w]
  exact congrFun (eq_homologSol1_of_poissonBracket_eq ha0 ha1 hf₁ hg hpb) z

/-- `hamZrPBC` commutes with `phaseCast` across Sobolev/analytic indices. -/
theorem phaseCast_hamiltonianVectorField_hamZrPBC {N : ℕ} {s₁ σ₁ s₂ σ₂ a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) (α β : ℝ) (z : PhaseSpace N s₁ σ₁) :
    phaseCast N s₁ σ₁ s₂ σ₂
        ((phaseSymplecticForm N s₁ σ₁).hamiltonianVectorField (hamZrPBC ha0 ha1 α β) z) =
      (phaseSymplecticForm N s₂ σ₂).hamiltonianVectorField (hamZrPBC ha0 ha1 α β)
        (phaseCast N s₁ σ₁ s₂ σ₂ z) := by
  refine hamiltonianVectorField_phaseCast (isHomogHamClass_hamZrPBC ha0 ha1 α β).differentiable
    (fun w ↦ ?_) z
  simp only [hamZrPBC_def, normalFormProj2_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← phaseCast_harmonicFlow]
  set y := harmonicFlow N s₁ σ₁ t w
  let L₁ := (fromRescaledFourier N s₁ σ₁ a ha0).toLinearMap.toContinuousLinearMap
  let L₂ := (fromRescaledFourier N s₂ σ₂ a ha0).toLinearMap.toContinuousLinearMap
  have hH1_eq : ∀ u : PhaseSpace N s₁ σ₁,
      hamH1PBC α (L₂ (phaseCast N s₁ σ₁ s₂ σ₂ u)) = hamH1PBC α (L₁ u) := fun u ↦ by
    change hamH1PBC α (fromRescaledFourier N s₂ σ₂ a ha0 (phaseCast N s₁ σ₁ s₂ σ₂ u)) =
      hamH1PBC α (fromRescaledFourier N s₁ σ₁ a ha0 u)
    rw [← phaseCast_fromRescaledFourier, hamH1PBC_def, hamH1PBC_def]
    simp only [phaseCast_snd, toSiteSeq_weightedCast]
  let hH1₁ := (isHomogHamClass_hamH1PBC N s₁ σ₁ α).comp_clm L₁
  let hH1₂ := (isHomogHamClass_hamH1PBC N s₂ σ₂ α).comp_clm L₂
  have hχ1_eq : ∀ u : PhaseSpace N s₁ σ₁,
      birkhoffGen1 ha0 ha1 hH1₂ (phaseCast N s₁ σ₁ s₂ σ₂ u) = birkhoffGen1 ha0 ha1 hH1₁ u :=
    fun u ↦ by
      simp only [birkhoffGen1_def]
      exact homologSol1_phaseCast ha0 ha1 hH1₁.neg hH1₂.neg
        (fun v ↦ congrArg Neg.neg (hH1_eq v)) u
  have hpb := poissonBracket_phaseCast (N := N) (s₁ := s₁) (σ₁ := σ₁) (s₂ := s₂) (σ₂ := σ₂)
    hH1₂.differentiable (birkhoffGen1_isHomog ha0 ha1 hH1₂).differentiable hH1_eq hχ1_eq y
  have hH2_eq : hamH2 β (fromRescaledFourier N s₂ σ₂ a ha0 (phaseCast N s₁ σ₁ s₂ σ₂ y)) =
      hamH2 β (fromRescaledFourier N s₁ σ₁ a ha0 y) := by
    rw [← phaseCast_fromRescaledFourier, hamH2_def, hamH2_def]
    simp only [phaseCast_snd, toSiteSeq_weightedCast]
  have hH20_eq : hamH20PBC α β (phaseCast N s₁ σ₁ s₂ σ₂ y) = hamH20PBC α β y := by
    rw [hamH20PBC_eq_sum_site, hamH20PBC_eq_sum_site]
    simp only [phaseCast_fst, phaseCast_snd, toSiteSeq_weightedCast]
  rw [hamH21PBC_def, hamH21PBC_def]
  dsimp only
  rw [hpb, hH2_eq, hH20_eq]

/-- `hamZrSkew` commutes with `phaseCast` across Sobolev/analytic indices. -/
theorem phaseCast_hamiltonianVectorField_hamZrSkew {N : ℕ} {s₁ σ₁ s₂ σ₂ a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) (α β : ℝ) (z : PhaseSpace N s₁ σ₁) :
    phaseCast N s₁ σ₁ s₂ σ₂
        ((phaseSymplecticForm N s₁ σ₁).hamiltonianVectorField (hamZrSkew ha0 ha1 α β) z) =
      (phaseSymplecticForm N s₂ σ₂).hamiltonianVectorField (hamZrSkew ha0 ha1 α β)
        (phaseCast N s₁ σ₁ s₂ σ₂ z) := by
  refine hamiltonianVectorField_phaseCast (isHomogHamClass_hamZrSkew ha0 ha1 α β).differentiable
    (fun w ↦ ?_) z
  simp only [hamZrSkew_def, normalFormProj2_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← phaseCast_harmonicFlow]
  set y := harmonicFlow N s₁ σ₁ t w
  let L₁ := (fromRescaledFourier N s₁ σ₁ a ha0).toLinearMap.toContinuousLinearMap
  let L₂ := (fromRescaledFourier N s₂ σ₂ a ha0).toLinearMap.toContinuousLinearMap
  have hH1_eq : ∀ u : PhaseSpace N s₁ σ₁,
      hamH1Skew α (L₂ (phaseCast N s₁ σ₁ s₂ σ₂ u)) = hamH1Skew α (L₁ u) := fun u ↦ by
    change hamH1Skew α (fromRescaledFourier N s₂ σ₂ a ha0 (phaseCast N s₁ σ₁ s₂ σ₂ u)) =
      hamH1Skew α (fromRescaledFourier N s₁ σ₁ a ha0 u)
    rw [← phaseCast_fromRescaledFourier, hamH1Skew_def, hamH1Skew_def, ← phaseCast_skewProj,
      hamH1_def, hamH1_def]
    simp only [phaseCast_snd, toSiteSeq_weightedCast]
  let hH1₁ := (isHomogHamClass_hamH1Skew N s₁ σ₁ α).comp_clm L₁
  let hH1₂ := (isHomogHamClass_hamH1Skew N s₂ σ₂ α).comp_clm L₂
  have hχ1_eq : ∀ u : PhaseSpace N s₁ σ₁,
      birkhoffGen1 ha0 ha1 hH1₂ (phaseCast N s₁ σ₁ s₂ σ₂ u) = birkhoffGen1 ha0 ha1 hH1₁ u :=
    fun u ↦ by
      simp only [birkhoffGen1_def]
      exact homologSol1_phaseCast ha0 ha1 hH1₁.neg hH1₂.neg
        (fun v ↦ congrArg Neg.neg (hH1_eq v)) u
  have hpb := poissonBracket_phaseCast (N := N) (s₁ := s₁) (σ₁ := σ₁) (s₂ := s₂) (σ₂ := σ₂)
    hH1₂.differentiable (birkhoffGen1_isHomog ha0 ha1 hH1₂).differentiable hH1_eq hχ1_eq y
  have hH2_eq : hamH2 β (fromRescaledFourier N s₂ σ₂ a ha0 (phaseCast N s₁ σ₁ s₂ σ₂ y)) =
      hamH2 β (fromRescaledFourier N s₁ σ₁ a ha0 y) := by
    rw [← phaseCast_fromRescaledFourier, hamH2_def, hamH2_def]
    simp only [phaseCast_snd, toSiteSeq_weightedCast]
  have hH20_eq : hamH20Skew α β (phaseCast N s₁ σ₁ s₂ σ₂ y) = hamH20Skew α β y := by
    rw [hamH20Skew_def, hamH20Skew_def]
    have hpb1 := poissonBracket_phaseCast (N := N) (s₁ := s₁) (σ₁ := σ₁) (s₂ := s₂) (σ₂ := σ₂)
      (F := hamH1Skew α) (G := chi10Skew α) (F' := hamH1Skew α) (G' := chi10Skew α)
      (isHomogHamClass_hamH1Skew N s₂ σ₂ α).differentiable
      (isHomogHamClass_chi10Skew N s₂ σ₂ α).differentiable
      (fun u ↦ by
        rw [hamH1Skew_def, hamH1Skew_def, ← phaseCast_skewProj, hamH1_def, hamH1_def]
        simp only [phaseCast_snd, toSiteSeq_weightedCast])
      (fun u ↦ by
        rw [chi10Skew_def, chi10Skew_def, ← phaseCast_skewProj, chi10_def, chi10_def]
        simp only [phaseCast_fst, phaseCast_snd, toSiteSeq_weightedCast])
      y
    have h2p : hamH2 (N := N) (s := s₂) (σ := σ₂) β (phaseCast N s₁ σ₁ s₂ σ₂ y) =
        hamH2 β y := by
      rw [hamH2_def, hamH2_def]; simp only [phaseCast_snd, toSiteSeq_weightedCast]
    rw [hpb1, h2p]
  rw [hamH21Skew_def, hamH21Skew_def]
  dsimp only
  rw [hpb, hH2_eq, hH20_eq]

/-- `hamZrSkew` and `kgNormalFormSkew` and `kgRemainderSkew` are `reflectPhase`-invariant. -/
theorem reflectPhase_kgNormalFormSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) (z : PhaseSpace N s σ) :
    hamZrSkew ha0 ha1 α β (reflectPhase N s σ z) = hamZrSkew ha0 ha1 α β z ∧
      kgNormalFormSkew ha0 ha1 α β (reflectPhase N s σ z) = kgNormalFormSkew ha0 ha1 α β z ∧
      kgRemainderSkew ha0 ha1 α β (reflectPhase N s σ z) = kgRemainderSkew ha0 ha1 α β z := by
  let hH1 := isHomog_hamH1ResSkew N s σ a ha0 α
  let hH2 := isHomog_hamH2Res N s σ a ha0 β
  have hInv1 : ∀ y, hamH1ResSkew ha0 α (reflectPhase N s σ y) = hamH1ResSkew ha0 α y := fun y ↦ by
    rw [hamH1ResSkew_def, hamH1ResSkew_def, fromRescaledFourier_reflectPhase,
      hamH1Skew_reflectPhase]
  have hInv2 : ∀ y, hamH2Res ha0 β (reflectPhase N s σ y) = hamH2Res ha0 β y := fun y ↦ by
    rw [hamH2Res_def, hamH2Res_def, fromRescaledFourier_reflectPhase, hamH2_reflectPhase]
  have hb := birkhoff_reflectPhase ha0 ha1 hH1 hH2 hInv1 hInv2 z
  have hZeq : ∀ w, kgNormalFormSkew (N := N) (s := s) (σ := σ) ha0 ha1 α β w =
      birkhoffNormalForm ha0 ha1 (hamH2Res ha0 β) hH1 w := fun w ↦ by
    let L := (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
    let H₁' : PhaseSpace N s σ → ℝ := fun u ↦ hamH1Skew α (L u)
    let hH1' := (isHomogHamClass_hamH1Skew N s σ α).comp_clm L
    have hH1_eq : hamH1ResSkew (N := N) (s := s) (σ := σ) ha0 α = H₁' :=
      funext fun u ↦ hamH1ResSkew_def ha0 α u
    have hH2_eq : hamH2Res (N := N) (s := s) (σ := σ) ha0 β =
        fun u ↦ hamH2 β (fromRescaledFourier N s σ a ha0 u) :=
      funext (hamH2Res_def ha0 β)
    have hsol : homologSol1 ha0 ha1 hH1'.neg = homologSol1 ha0 ha1 hH1.neg :=
      eq_homologSol1_of_poissonBracket_eq ha0 ha1 hH1.neg
        (isHomogHamClass_homologSol1 ha0 ha1 hH1'.neg) fun y ↦ by
        rw [poissonBracket_hamH0Rescaled_homologSol1 ha0 ha1 hH1'.neg]
        change -H₁' y = -(hamH1ResSkew ha0 α y)
        rw [hamH1ResSkew_def]; rfl
    rw [kgNormalFormSkew_def]
    dsimp only
    rw [← birkhoffNormalForm_Skew_eq_add ha0 ha1 α β w, birkhoffNormalForm_def,
      birkhoffNormalForm_def]
    simp only [hH1_eq, hH2_eq, hsol]
    rfl
  have hZ : kgNormalFormSkew ha0 ha1 α β (reflectPhase N s σ z) =
      kgNormalFormSkew ha0 ha1 α β z := by
    rw [hZeq, hZeq]; exact hb.2.1
  have hZ0 := hamZ0Skew_reflectPhase (N := N) (s := s) (σ := σ) α β z
  have hZr : hamZrSkew ha0 ha1 α β (reflectPhase N s σ z) = hamZrSkew ha0 ha1 α β z := by
    have h1 := hZ
    rw [kgNormalFormSkew_def] at h1
    dsimp only at h1
    linarith [hZ0]
  have hR : kgRemainderSkew ha0 ha1 α β (reflectPhase N s σ z) = kgRemainderSkew ha0 ha1 α β z := by
    rw [kgRemainderSkew_def]
    exact hb.2.2.2.2.2
  exact ⟨hZr, hZ, hR⟩

theorem isSkewSymmetric_hamiltonianVectorField_hamZrSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1 / 3) (α β : ℝ) {z : PhaseSpace N s σ} (hz : IsSkewSymmetric z) :
    IsSkewSymmetric
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamZrSkew ha0 ha1 α β) z) :=
  isSkewSymmetric_hamiltonianVectorField_of_reflectPhase_eq
    (isHomogHamClass_hamZrSkew ha0 ha1 α β).differentiable
    (fun y ↦ (reflectPhase_kgNormalFormSkew ha0 ha1 α β y).1) hz

/-- Frequency decomposition `U_ω(-θ) = U_ν(-θ) ∘ harmonicFlow(-θ)` where `ω_k = 1 + ν_k`. -/
theorem phaseRotation_modeFreq_eq_comp {N : ℕ} {s σ a : ℝ} (t : ℝ) (z : PhaseSpace N s σ) :
    phaseRotation N s σ (fun k ↦ modeFreq N a k.1) t z =
      phaseRotation N s σ (fun k ↦ freqShift N a k.1) t (harmonicFlow N s σ t z) := by
  ext k
  · simp only [phaseRotation_fst_coeff, harmonicFlow_fst_coeff, harmonicFlow_snd_coeff]
    have hω : modeFreq N a k.1 * t = freqShift N a k.1 * t + t := by
      rw [freqShift_def]; ring
    rw [hω, Real.cos_add, Real.sin_add]; ring
  · simp only [phaseRotation_snd_coeff, harmonicFlow_fst_coeff, harmonicFlow_snd_coeff]
    have hω : modeFreq N a k.1 * t = freqShift N a k.1 * t + t := by
      rw [freqShift_def]; ring
    rw [hω, Real.cos_add, Real.sin_add]; ring

/-- Spectral-gap inverse rotation operator `PhaseSpace N (3/4) 0 →L[ℝ] PhaseSpace N s 0` for
`s < 5 / 2` and `a > 0`, acting on nonzero sine modes `k ≥ 1` by `ν_k⁻¹` and gaining `2` Sobolev
derivatives at cost `(spectralGapConst a)⁻¹ μ⁻²`. -/
noncomputable def oscGapInv (N : ℕ) (s a : ℝ) :
    PhaseSpace N (3 / 4 : ℝ) 0 →L[ℝ] PhaseSpace N s 0 :=
  let m : LatticeIdx N → ℝ := fun k ↦ if 1 ≤ k.1 then (freqShift N a k.1)⁻¹ else 0
  (phaseCastCLM N ((3 / 4 : ℝ) - (-2 : ℝ)) 0 s 0).comp
    ((phaseCastCLM N (3 / 4 : ℝ) 0 ((3 / 4 : ℝ) - (-2 : ℝ)) 0).comp
      (diagRotPhase N (3 / 4 : ℝ) 0 m))

theorem norm_oscGapInv_le (N : ℕ) {s a : ℝ} (hs : s < 5 / 2) (ha : 0 < a)
    (z : PhaseSpace N (3 / 4 : ℝ) 0) :
    ‖oscGapInv N s a z‖ ≤ (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * ‖z‖ := by
  let m : LatticeIdx N → ℝ := fun k ↦ if 1 ≤ k.1 then (freqShift N a k.1)⁻¹ else 0
  have hs_le : s ≤ (3 / 4 : ℝ) - (-2 : ℝ) := by linarith
  have hm : ∀ k : LatticeIdx N,
      |m k| ≤ (spectralGapConst a)⁻¹ * (latticeSpacing N * modeBracket k.1) ^ (-2 : ℝ) := by
    intro k
    dsimp only [m]
    split_ifs with hk
    · have hk0 : k.1 ≠ 0 := by omega
      have hμ : 0 < latticeSpacing N * modeBracket k.1 :=
        mul_pos (latticeSpacing_pos N) (modeBracket_pos k.1)
      have hsg : 0 < spectralGapConst a * (latticeSpacing N * modeBracket k.1) ^ 2 :=
        mul_pos (spectralGapConst_pos ha) (sq_pos_of_pos hμ)
      have hlow : spectralGapConst a * (latticeSpacing N * modeBracket k.1) ^ 2 ≤
          freqShift N a k.1 := spectralGapConst_mul_rpow_le_freqShift N ha.le hk0
      have hinv : (freqShift N a k.1)⁻¹ ≤
          (spectralGapConst a * (latticeSpacing N * modeBracket k.1) ^ 2)⁻¹ :=
        (inv_le_inv₀ (hsg.trans_le hlow) hsg).2 hlow
      rw [abs_of_nonneg (inv_nonneg.2 (freqShift_nonneg N ha.le k.1))]
      refine hinv.trans_eq ?_
      rw [mul_inv, show ((latticeSpacing N * modeBracket k.1) ^ 2)⁻¹ =
          (latticeSpacing N * modeBracket k.1) ^ (-2 : ℝ) by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hμ.le,
          Real.rpow_natCast]]
    · rw [abs_zero]
      have hsg : 0 ≤ (spectralGapConst a)⁻¹ := inv_nonneg.2 (spectralGapConst_pos ha).le
      exact mul_nonneg hsg (Real.rpow_nonneg (mul_nonneg (latticeSpacing_pos N).le
        (modeBracket_pos k.1).le) _)
  have h1 := norm_phaseCast_le (N := N) (σ₁ := 0) (σ₂ := 0) hs_le le_rfl
    (phaseCast N (3 / 4 : ℝ) 0 ((3 / 4 : ℝ) - (-2 : ℝ)) 0 (diagRotPhase N (3 / 4 : ℝ) 0 m z))
  have h2 := norm_phaseCast_diagRotPhase_le (inv_nonneg.2 (spectralGapConst_pos ha).le) m hm z
  have hμpow : (latticeSpacing N) ^ (-2 : ℝ) = (latticeSpacing N)⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (latticeSpacing_pos N).le,
      Real.rpow_natCast, inv_pow]
  rw [oscGapInv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    phaseCastCLM_apply, phaseCastCLM_apply]
  calc ‖phaseCast N ((3 / 4 : ℝ) - (-2 : ℝ)) 0 s 0
          (phaseCast N (3 / 4 : ℝ) 0 ((3 / 4 : ℝ) - (-2 : ℝ)) 0
            (diagRotPhase N (3 / 4 : ℝ) 0 m z))‖
      ≤ ‖phaseCast N (3 / 4 : ℝ) 0 ((3 / 4 : ℝ) - (-2 : ℝ)) 0
          (diagRotPhase N (3 / 4 : ℝ) 0 m z)‖ := h1
    _ ≤ (spectralGapConst a)⁻¹ * (latticeSpacing N) ^ (-2 : ℝ) * ‖z‖ := h2
    _ = (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * ‖z‖ := by rw [hμpow]

private lemma neg_phaseGenerator_oscGapInv {N : ℕ} {s a : ℝ} (ha : 0 < a)
    {y : PhaseSpace N (3 / 4 : ℝ) 0} (hy : IsSkewSymmetric y) :
    -(phaseGenerator N s 0 (fun k ↦ freqShift N a k.1) (oscGapInv N s a y)) =
      phaseCast N (3 / 4 : ℝ) 0 s 0 y := by
  have hy0 : ∀ k : LatticeIdx N, k.1 ≤ 0 → y.1.coeff k = 0 ∧ y.2.coeff k = 0 :=
    (isSkewSymmetric_iff_coeff y).1 hy
  ext k <;> simp only [PhaseSpace.neg_fst, PhaseSpace.neg_snd, WeightedSeq.neg_coeff,
      phaseGenerator_fst_coeff, phaseGenerator_snd_coeff, phaseCast_fst, phaseCast_snd,
      weightedCast_coeff, oscGapInv, ContinuousLinearMap.comp_apply, phaseCastCLM_apply,
      diagRotPhase_fst_coeff, diagRotPhase_snd_coeff]
  · by_cases hk : 1 ≤ k.1
    · have hk0 : k.1 ≠ 0 := by omega
      have hν : freqShift N a k.1 ≠ 0 := by
        have hpos : 0 < spectralGapConst a * (latticeSpacing N * modeBracket k.1) ^ 2 :=
          mul_pos (spectralGapConst_pos ha)
            (sq_pos_of_pos (mul_pos (latticeSpacing_pos N) (modeBracket_pos k.1)))
        exact (hpos.trans_le (spectralGapConst_mul_rpow_le_freqShift N ha.le hk0)).ne'
      simp only [ite_true, hk]
      field_simp [hν]
    · have hkl : k.1 ≤ 0 := by omega
      simp only [ite_false, hk, (hy0 k hkl).1]
      ring
  · by_cases hk : 1 ≤ k.1
    · have hk0 : k.1 ≠ 0 := by omega
      have hν : freqShift N a k.1 ≠ 0 := by
        have hpos : 0 < spectralGapConst a * (latticeSpacing N * modeBracket k.1) ^ 2 :=
          mul_pos (spectralGapConst_pos ha)
            (sq_pos_of_pos (mul_pos (latticeSpacing_pos N) (modeBracket_pos k.1)))
        exact (hpos.trans_le (spectralGapConst_mul_rpow_le_freqShift N ha.le hk0)).ne'
      simp only [ite_true, hk]
      field_simp [hν]
    · have hkl : k.1 ≤ 0 := by omega
      simp only [ite_false, hk, (hy0 k hkl).2]
      ring

private lemma phaseRotation_hasDerivAt_clm (N : ℕ) (s σ : ℝ) (ν : LatticeIdx N → ℝ) (θ : ℝ) :
    HasDerivAt (fun τ ↦ phaseRotation N s σ ν (-τ))
      (-((phaseGenerator N s σ ν).comp (phaseRotation N s σ ν (-θ)))) θ := by
  have h0 : ∀ τ, phaseRotation N s σ ν (-τ) =
      NormedSpace.exp ((-τ) • phaseGenerator N s σ ν) := fun τ ↦ phaseRotation_eq_exp N s σ ν (-τ)
  simp_rw [h0]
  refine ((hasDerivAt_exp_smul_const' (phaseGenerator N s σ ν) (-θ)).scomp θ
    (hasDerivAt_neg θ)).congr_deriv ?_
  rw [neg_one_smul, ← h0 θ]
  rfl

/-- Integration-by-parts Duhamel estimate for skew-symmetric curves `g : ℝ → PhaseSpace N (3/4) 0`
against the `H₀₁` dispersive rotation `phaseRotation N s 0 (fun k ↦ freqShift N a k.1) (-θ)`. -/
theorem integral_phaseRotation_freqShift_phaseCast_le (N : ℕ) {s a : ℝ} (hs : s < 5 / 2)
    (ha : 0 < a) {T : ℝ} (hT : 0 ≤ T) {g g' : ℝ → PhaseSpace N (3 / 4 : ℝ) 0}
    (hg_der : ∀ θ ∈ Set.Icc (-T) T, HasDerivAt g (g' θ) θ)
    (hg'_cont : ContinuousOn g' (Set.Icc (-T) T))
    (hg_sk : ∀ θ ∈ Set.Icc (-T) T, IsSkewSymmetric (g θ))
    {M₀ M₁ : ℝ} (hg_bd : ∀ θ ∈ Set.Icc (-T) T, ‖g θ‖ ≤ M₀)
    (hg'_bd : ∀ θ ∈ Set.Icc (-T) T, ‖g' θ‖ ≤ M₁)
    {t : ℝ} (ht : t ∈ Set.Icc (-T) T) :
    ‖∫ θ in (0 : ℝ)..t, phaseRotation N s 0 (fun k ↦ freqShift N a k.1) (-θ)
        (phaseCast N (3 / 4 : ℝ) 0 s 0 (g θ))‖ ≤
      (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * (2 * M₀ + |t| * M₁) := by
  let ν : LatticeIdx N → ℝ := fun k ↦ freqShift N a k.1
  let U₀₁ := phaseRotation N s 0 ν
  have hU₀₁ := isUnitaryGroupGenerator_phaseRotation N s 0 ν
  let f : ℝ → PhaseSpace N s 0 := fun θ ↦ oscGapInv N s a (g θ)
  have hf_der : ∀ θ ∈ Set.Icc (-T) T, HasDerivAt f (oscGapInv N s a (g' θ)) θ := fun θ hθ ↦
    (oscGapInv N s a).hasFDerivAt.comp_hasDerivAt θ (hg_der θ hθ)
  have hprod_der : ∀ θ ∈ Set.Icc (-T) T,
      HasDerivAt (fun τ ↦ U₀₁ (-τ) (f τ))
        (U₀₁ (-θ) (phaseCast N (3 / 4 : ℝ) 0 s 0 (g θ)) + U₀₁ (-θ) (oscGapInv N s a (g' θ))) θ :=
    fun θ hθ ↦ by
      have hbi := (phaseRotation_hasDerivAt_clm N s 0 ν θ).clm_apply (hf_der θ hθ)
      convert hbi using 1
      simp only [neg_apply, ContinuousLinearMap.comp_apply]
      congr 1
      have heq : -(phaseGenerator N s 0 ν (U₀₁ (-θ) (f θ))) =
          U₀₁ (-θ) (-(phaseGenerator N s 0 ν (f θ))) := by
        have hcomm : phaseGenerator N s 0 ν (U₀₁ (-θ) (f θ)) =
            U₀₁ (-θ) (phaseGenerator N s 0 ν (f θ)) := by
          have hL := (hU₀₁.hasDerivAt_left (-θ) (f θ)).deriv
          have hR := (hU₀₁.hasDerivAt_right (-θ) (f θ)).deriv
          exact hL.symm.trans hR
        rw [hcomm, map_neg]
      rw [heq, show f θ = oscGapInv N s a (g θ) from rfl,
        neg_phaseGenerator_oscGapInv ha (hg_sk θ hθ)]
  have hsub : Set.uIcc 0 t ⊆ Set.Icc (-T) T := Set.uIcc_subset_Icc ⟨neg_nonpos.2 hT, hT⟩ ht
  have hi1 : IntervalIntegrable
      (fun θ ↦ U₀₁ (-θ) (phaseCast N (3 / 4 : ℝ) 0 s 0 (g θ))) MeasureTheory.volume 0 t := by
    simp_rw [← phaseCastCLM_apply]
    exact ((continuousOn_unitary_comp' hU₀₁
      ((phaseCastCLM N (3 / 4 : ℝ) 0 s 0).continuous.comp_continuousOn
        (fun θ hθ ↦ (hg_der θ hθ).continuousAt.continuousWithinAt))).mono
      hsub).intervalIntegrable
  have hi2 : IntervalIntegrable (fun θ ↦ U₀₁ (-θ) (oscGapInv N s a (g' θ)))
      MeasureTheory.volume 0 t :=
    ((continuousOn_unitary_comp' hU₀₁
      ((oscGapInv N s a).continuous.comp_continuousOn hg'_cont)).mono hsub).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ ↦ hprod_der θ (hsub hθ)) (hi1.add hi2)
  have hsplit : ∫ θ in (0 : ℝ)..t, U₀₁ (-θ) (phaseCast N (3 / 4 : ℝ) 0 s 0 (g θ)) =
      (U₀₁ (-t) (f t) - f 0) - ∫ θ in (0 : ℝ)..t, U₀₁ (-θ) (oscGapInv N s a (g' θ)) := by
    have h0' : U₀₁ (-0) (f 0) = f 0 := by simp [U₀₁, hU₀₁.apply_zero]
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    rw [h0'] at hftc
    exact eq_sub_of_add_eq hftc
  have hK_nn : 0 ≤ (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 := by
    have := (spectralGapConst_pos ha).le; positivity
  have ht0 : ‖U₀₁ (-t) (f t)‖ ≤ (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * M₀ := by
    rw [hU₀₁.norm_map]
    exact (norm_oscGapInv_le N hs ha (g t)).trans
      (mul_le_mul_of_nonneg_left (hg_bd t ht) hK_nn)
  have hf0 : ‖f 0‖ ≤ (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * M₀ :=
    (norm_oscGapInv_le N hs ha (g 0)).trans
      (mul_le_mul_of_nonneg_left (hg_bd 0 ⟨neg_nonpos.2 hT, hT⟩) hK_nn)
  have hint_bd : ‖∫ θ in (0 : ℝ)..t, U₀₁ (-θ) (oscGapInv N s a (g' θ))‖ ≤
      (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * (|t| * M₁) := by
    have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun θ ↦ U₀₁ (-θ) (oscGapInv N s a (g' θ)))
      (C := (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * M₁) fun θ hθ ↦ by
        have hθI : θ ∈ Set.Icc (-T) T := hsub (Set.uIoc_subset_uIcc hθ)
        rw [hU₀₁.norm_map]
        exact (norm_oscGapInv_le N hs ha (g' θ)).trans
          (mul_le_mul_of_nonneg_left (hg'_bd θ hθI) hK_nn)
    rw [sub_zero] at hconst
    exact hconst.trans_eq (by ring)
  rw [hsplit]
  calc ‖(U₀₁ (-t) (f t) - f 0) - ∫ θ in (0 : ℝ)..t, U₀₁ (-θ) (oscGapInv N s a (g' θ))‖
      ≤ (‖U₀₁ (-t) (f t)‖ + ‖f 0‖) +
          ‖∫ θ in (0 : ℝ)..t, U₀₁ (-θ) (oscGapInv N s a (g' θ))‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * M₀ +
          (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * M₀ +
          (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * (|t| * M₁) := by gcongr
    _ = (spectralGapConst a)⁻¹ * (latticeSpacing N)⁻¹ ^ 2 * (2 * M₀ + |t| * M₁) := by ring

end NormalFormTransportAndIBP

end Papers.arxiv_0802_2211

end
