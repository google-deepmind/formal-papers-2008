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

public import Papers.arxiv_0802_2211.NLSBootstrap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Lemma 4.1 (`\label{tilpsi1}`) in Analytic Strip Norms

This module establishes **Lemma 4.1 (`\label{tilpsi1}`)** of Bambusi, Carati, and Penati
(`arXiv:0802.2211v1`) for periodic boundary conditions (`PBC`) in the analytic strip norm
`PhaseSpace N s σ'` (`1 / 2 < s`, `0 < σ' < σ`) for arbitrary parameters `(α, β : ℝ)` and
arbitrary `T ≥ 0`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».lemma_4_1_pbc_of_curve`: general `O(μ²)` normal-form tracking theorem
  plus Duhamel identity along any two-sided `AnalyticCircleSobolev (s + 4) σ'` NLS curve.
* `Papers.«arxiv-0802.2211».lemma_4_1_pbc_analytic`: periodic **Lemma 4.1** producing `0 < σ' < σ`
  and `PhaseSpace N s σ'` tracking for `‖φ₀‖ ≤ 1`.
* `Papers.«arxiv-0802.2211».lemma_4_1_pbc_sobolev`: periodic **Lemma 4.1** in `PhaseSpace N s σ'`
  (`0 < σ' < σ`) generalized to arbitrary amplitude `‖φ₀‖ ≤ B₀`.

## Source correspondence

* Lemma `4.1` (`(4.9)`–`(4.11)`) of `arXiv:0802.2211v1`, using the `1/2` dispersion and `1/√2`
  scaling conventions verified in `NLSLatticeRescaling.lean`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

section PBCLemma41

theorem quarticRemPBCConst_nonneg {s s₁ a : ℝ} (hs' : 1 / 2 < s - s₁) (hs : 1 / 2 < s)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    0 ≤ quarticRemPBCConst s s₁ a α β := by
  have hc1 := (cubicPBCHamConst_pos hs).le
  have hc2 := (cubicPBCHamConst_pos hs').le
  have hq1 := (quarticHamConst_pos hs).le
  have hq2 := (quarticHamConst_pos hs').le
  have hhom := (homologicalConst_pos ha0 ha1).le
  have hchi := chi1rPBCConst_nonneg hs hs' ha0 ha1
  rw [quarticRemPBCConst_def]
  positivity

/-- Curve-level periodic **Lemma 4.1**: given any two-sided NLS curve
`φ_curve : ℝ → AnalyticCircleSobolev (s + 4) σ'` on `[-(a * T), a * T]`, for `μ ≤ μ_star`, the
cutoff normal-form flow `y` exists on `[-T / μ², T / μ²]`, satisfies `‖y t - ψa t‖ ≤ C₁ μ²`
and the exact Duhamel comparison identity, and pulls back to an exact `hamTotalPBC` trajectory. -/
theorem lemma_4_1_pbc_of_curve {s σ' a α β T B_φ : ℝ} (hs : 1 / 2 < s) (hσ' : 0 ≤ σ')
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ)
    (φ_curve : ℝ → AnalyticCircleSobolev (s + 4) σ') (hφ_cont : Continuous φ_curve)
    (hφ_der : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
        (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_curve τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < s + 4) hσ' (φ_curve τ))) τ)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ) :
    let K_ψ : ℝ := Real.sqrt 2 * restrictConst s * B_φ + 1
    let K_init : ℝ :=
      16 * kgShiftConstPBC s a α β *
        (Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ)) ^ 2 +
      a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ)
    let K_err : ℝ :=
      nlsDispersionConst s a * B_φ +
      quarticRemPBCConst (s + 2) 2 a α β * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) ^ 3
    let C_1 : ℝ :=
      Real.exp (12 * kgNFConstPBC s a α β * K_ψ ^ 2 * T) *
        (K_init + (16 * kgRemConstPBC s a α β * K_ψ ^ 4 + K_err) * T)
    let R_kg : ℝ := kgRadiusPBC s a α β
    let μ_star : ℝ := min 1 (min (R_kg / (4 * K_ψ + 1)) (min
      (R_kg / (16 * Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ) + 1))
      (K_ψ / (C_1 + 1))))
    0 < μ_star ∧ 0 ≤ C_1 ∧ ∀ N : ℕ, latticeSpacing N ≤ μ_star →
      let μ := latticeSpacing N
      let T_dom := T / μ ^ 2
      let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
        (φ_curve τ)
      let z₀ : PhaseSpace N s σ' := μ • gridEmbed N hs hσ' (φ_s 0)
      let w₀ : PhaseSpace N s σ' := toRescaledFourier N s σ' a ha0.le z₀
      let y₀ : PhaseSpace N s σ' := kgTransformPBCInv ha0.le ha1 α β w₀
      let H_nf : PhaseSpace N s σ' → ℝ := fun w ↦
        hamH0Rescaled N s σ' a ha0.le w + kgNormalFormPBC ha0.le ha1 α β w +
          kgRemainderPBC ha0.le ha1 α β w
      have hH_nf : ContDiff ℝ 2 H_nf :=
        let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
        ((((contDiff_hamH0Rescaled N s σ' a ha0.le).of_le hle).add
          ((theorem_3_1_pbc N hs hσ' ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0)
            (by norm_num) α β).2.1.contDiff.of_le hle)).add
          (contDiff_kgRemainderPBC ha0.le ha1 α β
            (theorem_3_1_pbc N hs hσ' ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0)
              (by norm_num) α β).2.2.2.1)).of_le (by norm_num)
      let y : ℝ → PhaseSpace N s σ' := fun t ↦
        cutoffHamFlow (phaseSymplecticForm N s σ') hH_nf (kgRadiusPBC_pos s a α β) t y₀
      let ψa : ℝ → PhaseSpace N s σ' := nlsPsiApprox N hs hσ' a φ_s
      ∀ t ∈ Set.Icc (-T_dom) T_dom,
        y 0 = y₀ ∧ ‖y t‖ ≤ 2 * (K_ψ * μ) ∧ y t ∈ Metric.ball (0 : PhaseSpace N s σ') R_kg ∧
          HasDerivAt y ((phaseSymplecticForm N s σ').hamiltonianVectorField H_nf (y t)) t ∧
          ‖y t - ψa t‖ ≤ C_1 * μ ^ 2 ∧
          y t - ψa t =
            phaseRotation N s σ' (fun k ↦ modeFreq N a k.1) t (y₀ - ψa 0) +
              phaseRotation N s σ' (fun k ↦ modeFreq N a k.1) t
                (∫ s' in (0 : ℝ)..t,
                  phaseRotation N s σ' (fun k ↦ modeFreq N a k.1) (-s')
                    ((phaseSymplecticForm N s σ').hamiltonianVectorField
                        (kgNormalFormPBC ha0.le ha1 α β) (y s') -
                      (phaseSymplecticForm N s σ').hamiltonianVectorField
                        (kgNormalFormPBC ha0.le ha1 α β) (ψa s') +
                      (phaseSymplecticForm N s σ').hamiltonianVectorField
                        (kgRemainderPBC ha0.le ha1 α β) (y s') +
                      (nlsDispErr N hs hσ' ha0.le φ_curve s' +
                        (phaseSymplecticForm N s σ').hamiltonianVectorField
                          (hamZrPBC ha0.le ha1 α β) (ψa s')))) := by
  intro K_ψ K_init K_err C_1 R_kg μ_star
  have hs2 : 1 / 2 < s + 2 := by linarith
  have hrc_s : 0 ≤ restrictConst s := (restrictConst_pos hs).le
  have hrc_s2 : 0 ≤ restrictConst (s + 2) := (restrictConst_pos hs2).le
  have hKψ_pos : 0 < K_ψ := by dsimp [K_ψ]; positivity
  have hRkg_pos : 0 < R_kg := kgRadiusPBC_pos s a α β
  have hShift_nn : 0 ≤ kgShiftConstPBC s a α β := by
    rw [kgShiftConstPBC_def]
    have := (homologicalConst_pos ha0.le ha1).le
    have := (cubicPBCHamConst_pos hs).le
    positivity
  have hNF_nn : 0 ≤ kgNFConstPBC s a α β := by
    rw [kgNFConstPBC_def, birkhoffNormalFormConst_def]
    have := (homologicalConst_pos ha0.le ha1).le
    have := (cubicPBCHamConst_pos hs).le
    have := (quarticHamConst_pos hs).le
    positivity
  have hRem_nn : 0 ≤ kgRemConstPBC s a α β := by
    rw [kgRemConstPBC_def]
    have := (homologicalConst_pos ha0.le ha1).le
    have := (cubicPBCHamConst_pos hs).le
    have := (quarticHamConst_pos hs).le
    positivity
  have hDisp_nn : 0 ≤ nlsDispersionConst s a := nlsDispersionConst_nonneg hs ha0.le
  have hZr_nn : 0 ≤ quarticRemPBCConst (s + 2) 2 a α β :=
    quarticRemPBCConst_nonneg (by linarith) hs2 ha0.le ha1 α β
  have hKinit_nn : 0 ≤ K_init := by dsimp [K_init]; positivity
  have hKerr_nn : 0 ≤ K_err := by dsimp [K_err]; positivity
  have hC1_nn : 0 ≤ C_1 := by
    dsimp [C_1]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg hKinit_nn (mul_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hRem_nn) (pow_nonneg hKψ_pos.le 4))
        hKerr_nn) hT))
  have hμ_pos : 0 < μ_star := by
    dsimp [μ_star]
    refine lt_min zero_lt_one (lt_min (div_pos hRkg_pos (by positivity))
      (lt_min (div_pos hRkg_pos (by positivity)) (div_pos hKψ_pos (by positivity))))
  refine ⟨hμ_pos, hC1_nn, fun N hμ_le ↦ ?_⟩
  intro μ T_dom φ_s z₀ w₀ y₀ H_nf hH_nf y ψa t ht
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ_le1 : μ ≤ 1 := hμ_le.trans (min_le_left _ _)
  have hTdom_nn : 0 ≤ T_dom := div_nonneg hT (sq_nonneg _)
  have hTdom_eq : T_dom = (a * T) / (a * μ ^ 2) := by
    dsimp only [T_dom]; field_simp [ha0.ne']
  obtain ⟨-, hZ_cl, -, hT_cd, -, -, hBall⟩ :=
    theorem_3_1_pbc N hs hσ' ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0) (by norm_num) α β
  let C_ψ : ℝ := K_ψ * μ
  have hCψ_pos : 0 < C_ψ := mul_pos hKψ_pos hμ_posN
  have h2CR : 2 * C_ψ < R_kg := by
    have hμ_lt : μ ≤ R_kg / (4 * K_ψ + 1) :=
      hμ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : 4 * K_ψ * μ < (4 * K_ψ + 1) * μ :=
      mul_lt_mul_of_pos_right (lt_add_one (4 * K_ψ)) hμ_posN
    have h1' : (4 * K_ψ + 1) * μ ≤ (4 * K_ψ + 1) * (R_kg / (4 * K_ψ + 1)) :=
      mul_le_mul_of_nonneg_left hμ_lt (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h1'
    have h4 : 4 * K_ψ * μ < R_kg := h1.trans_le h1'
    dsimp [C_ψ]; linarith
  have hZ_nf : ∀ w : PhaseSpace N s σ',
      ‖fderiv ℝ ((phaseSymplecticForm N s σ').hamiltonianVectorField
        (kgNormalFormPBC ha0.le ha1 α β)) w‖ ≤ 3 * kgNFConstPBC s a α β * ‖w‖ ^ 2 :=
    (norm_fderiv_hamiltonianVectorField_le_of_ball hZ_cl hRkg_pos
      (fun z hz ↦ (hBall z hz).2.1)).2
  have hR_bd : ∀ w ∈ Metric.ball (0 : PhaseSpace N s σ') R_kg,
      ‖(phaseSymplecticForm N s σ').hamiltonianVectorField
        (kgRemainderPBC ha0.le ha1 α β) w‖ ≤ kgRemConstPBC s a α β * ‖w‖ ^ 4 :=
    fun w hw ↦ (hBall w hw).1
  have hX_split : ∀ w ∈ (Set.univ : Set (PhaseSpace N s σ')),
      (phaseSymplecticForm N s σ').hamiltonianVectorField H_nf w =
        phaseGenerator N s σ' (fun k ↦ modeFreq N a k.1) w +
          (phaseSymplecticForm N s σ').hamiltonianVectorField
            (kgNormalFormPBC ha0.le ha1 α β) w +
          (phaseSymplecticForm N s σ').hamiltonianVectorField
            (kgRemainderPBC ha0.le ha1 α β) w := fun w _ ↦ by
    have h0 := (contDiff_hamH0Rescaled N s σ' a ha0.le).differentiable (by simp) w
    have hZ := hZ_cl.differentiable w
    have hR := (contDiff_kgRemainderPBC ha0.le ha1 α β hT_cd).differentiable (by simp) w
    have h0Z : DifferentiableAt ℝ (fun y ↦ hamH0Rescaled N s σ' a ha0.le y +
        kgNormalFormPBC ha0.le ha1 α β y) w := h0.add hZ
    have ha1' := (phaseSymplecticForm N s σ').hamiltonianVectorField_const_mul_add_const_mul
      h0Z hR 1 1
    have ha2' := (phaseSymplecticForm N s σ').hamiltonianVectorField_const_mul_add_const_mul
      h0 hZ 1 1
    simp only [one_mul, one_smul] at ha1' ha2'
    have hnf_eq : H_nf = fun x ↦ (hamH0Rescaled N s σ' a ha0.le x +
        kgNormalFormPBC ha0.le ha1 α β x) + kgRemainderPBC ha0.le ha1 α β x := rfl
    rw [hnf_eq, ha1', ha2', hamiltonianVectorField_hamH0Rescaled_eq_phaseGenerator]
  let φ_s2 : ℝ → AnalyticCircleSobolev (s + 2) σ' :=
    fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl (φ_curve τ)
  let ψa_s2 : ℝ → PhaseSpace N (s + 2) σ' := nlsPsiApprox N hs2 hσ' a φ_s2
  let R_a : ℝ → PhaseSpace N s σ' := fun θ ↦
    nlsDispErr N hs hσ' ha0.le φ_curve θ +
      (phaseSymplecticForm N s σ').hamiltonianVectorField (hamZrPBC ha0.le ha1 α β) (ψa θ)
  have hX_nf_split : ∀ w : PhaseSpace N s σ',
      (phaseSymplecticForm N s σ').hamiltonianVectorField
          (kgNormalFormPBC ha0.le ha1 α β) w =
        (phaseSymplecticForm N s σ').hamiltonianVectorField (hamZ0 α β) w +
          (phaseSymplecticForm N s σ').hamiltonianVectorField (hamZrPBC ha0.le ha1 α β) w :=
    fun w ↦ by
      have ha' := (phaseSymplecticForm N s σ').hamiltonianVectorField_const_mul_add_const_mul
        ((isHomogHamClass_hamZ0 N s σ' α β).differentiable w)
        ((isHomogHamClass_hamZrPBC ha0.le ha1 α β).differentiable w) 1 1
      simp only [one_mul, one_smul] at ha'
      rw [kgNormalFormPBC_def]; exact ha'
  have hψa_der : ∀ θ ∈ Set.Icc (-T_dom) T_dom,
      HasDerivWithinAt ψa
        (phaseGenerator N s σ' (fun k ↦ modeFreq N a k.1) (ψa θ) +
          (phaseSymplecticForm N s σ').hamiltonianVectorField
            (kgNormalFormPBC ha0.le ha1 α β) (ψa θ) - R_a θ - 0)
        (Set.Icc (-T_dom) T_dom) θ := fun θ hθ ↦ by
    have hθ' : θ ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) := by
      rwa [← hTdom_eq]
    have hτ := scaled_time_mem_Icc ha0 hμ_posN hθ'
    have hd := (hasDerivAt_nlsPsiApprox N hs hσ' ha0 φ_curve hφ_der hτ).hasDerivWithinAt
      (s := Set.Icc (-T_dom) T_dom)
    refine hd.congr_deriv ?_
    rw [hX_nf_split (ψa θ), hamiltonianVectorField_hamH0Rescaled_eq_phaseGenerator]
    dsimp only [R_a]; abel
  have hψa_norm : ∀ θ ∈ Set.Icc (-T_dom) T_dom, ‖ψa θ‖ ≤ C_ψ := fun θ hθ ↦ by
    have hθ' : θ ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) := by
      rwa [← hTdom_eq]
    have hτ := scaled_time_mem_Icc ha0 hμ_posN hθ'
    have h1 := norm_nlsPsiApprox_le N hs hσ' a φ_s θ
    have h2 : ‖φ_s (a * μ ^ 2 * θ)‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
    have h3 : Real.sqrt 2 * restrictConst s * μ * B_φ ≤ C_ψ := by
      dsimp [C_ψ, K_ψ]
      have hnn : 0 ≤ Real.sqrt 2 * restrictConst s * B_φ := by positivity
      calc Real.sqrt 2 * restrictConst s * μ * B_φ
          = (Real.sqrt 2 * restrictConst s * B_φ) * μ := by ring
        _ ≤ (Real.sqrt 2 * restrictConst s * B_φ + 1) * μ :=
            mul_le_mul_of_nonneg_right (by linarith) hμ_posN.le
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by linarith))
  have hψa_cont : Continuous ψa :=
    continuous_nlsPsiApprox N hs hσ' a
      ((AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl).continuous.comp hφ_cont)
  have hRa_cont : ContinuousOn R_a (Set.Icc (-T_dom) T_dom) := by
    have hdisp_cont := continuousOn_nlsDispErr N hs hσ' ha0 φ_curve hφ_cont hφ_der
    have hzr_cont : Continuous fun θ : ℝ ↦
        (phaseSymplecticForm N s σ').hamiltonianVectorField (hamZrPBC ha0.le ha1 α β) (ψa θ) :=
      (isHomogHamClass_hamZrPBC ha0.le ha1 α β).contDiff_hamiltonianVectorField.continuous.comp
        hψa_cont
    have hcongr : Set.Icc (-T_dom) T_dom =
        Set.Icc (-((a * T) / (a * latticeSpacing N ^ 2))) ((a * T) / (a * latticeSpacing N ^ 2)) :=
      by rw [hTdom_eq]
    rw [hcongr]
    exact (hdisp_cont.add hzr_cont.continuousOn)
  have hRa_norm : ∀ θ ∈ Set.Icc (-T_dom) T_dom, ‖R_a θ‖ ≤ K_err * μ ^ 5 := fun θ hθ ↦ by
    have hθ' : θ ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) := by
      rwa [← hTdom_eq]
    have hτ := scaled_time_mem_Icc ha0 hμ_posN hθ'
    have hdisp := (norm_nlsDispErr_le N hs hσ' ha0.le φ_curve θ).trans
      (mul_le_mul_of_nonneg_left (hφ_bd _ hτ) (mul_nonneg hDisp_nn (pow_nonneg hμ_posN.le 5)))
    have hcast_ψ : phaseCast N (s + 2) σ' s σ' (ψa_s2 θ) = ψa θ := by
      have hp := phaseCast_nlsPsiApprox N hs hσ' (by linarith : s ≤ s + 2) (le_refl σ') a φ_s2 θ
      refine hp.trans ?_
      dsimp only [ψa, φ_s, φ_s2]; congr 2; ext τ k; simp
    have hzr_eq : (phaseSymplecticForm N s σ').hamiltonianVectorField
          (hamZrPBC ha0.le ha1 α β) (ψa θ) =
        phaseCast N (s + 2) σ' s σ' ((phaseSymplecticForm N (s + 2) σ').hamiltonianVectorField
          (hamZrPBC ha0.le ha1 α β) (ψa_s2 θ)) := by
      rw [phaseCast_hamiltonianVectorField_hamZrPBC ha0.le ha1 α β (ψa_s2 θ), hcast_ψ]
    have hψ2_norm : ‖ψa_s2 θ‖ ≤ Real.sqrt 2 * restrictConst (s + 2) * B_φ * μ := by
      have h1 := norm_nlsPsiApprox_le N hs2 hσ' a φ_s2 θ
      have h2 : ‖φ_s2 (a * μ ^ 2 * θ)‖ ≤ B_φ :=
        (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
    have hzr_le : ‖(phaseSymplecticForm N s σ').hamiltonianVectorField
          (hamZrPBC ha0.le ha1 α β) (ψa θ)‖ ≤
        quarticRemPBCConst (s + 2) 2 a α β * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) ^ 3 *
          μ ^ 5 := by
      have hnorm_eq : ∀ {r₁ r₂ : ℝ}, r₁ = r₂ → ∀ w : PhaseSpace N (s + 2) σ',
          ‖phaseCast N (s + 2) σ' r₁ σ' w‖ = ‖phaseCast N (s + 2) σ' r₂ σ' w‖ := by
        rintro r₁ _ rfl _; rfl
      have h1 := norm_phaseCast_hamiltonianVectorField_hamZrPBC_le N
        (by linarith : 1 / 2 < (s + 2) - 2) hσ' ha0.le ha1 (by norm_num : (0 : ℝ) ≤ 2)
        (by norm_num : (2 : ℝ) ≤ 2) α β (ψa_s2 θ)
      have hpow2 : μ ^ (2 : ℝ) = μ ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow2] at h1
      rw [hzr_eq, hnorm_eq (show s = (s + 2) - 2 by ring)]
      calc ‖phaseCast N (s + 2) σ' ((s + 2) - 2) σ' _‖
          ≤ quarticRemPBCConst (s + 2) 2 a α β * μ ^ 2 * ‖ψa_s2 θ‖ ^ 3 := h1
        _ ≤ quarticRemPBCConst (s + 2) 2 a α β * μ ^ 2 *
              (Real.sqrt 2 * restrictConst (s + 2) * B_φ * μ) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hψ2_norm 3)
              (mul_nonneg hZr_nn (sq_nonneg _))
        _ = quarticRemPBCConst (s + 2) 2 a α β *
              (Real.sqrt 2 * restrictConst (s + 2) * B_φ) ^ 3 * μ ^ 5 := by ring
    exact (norm_add_le _ _).trans ((add_le_add hdisp hzr_le).trans_eq (by dsimp [K_err]; ring))
  have hinit_le : ‖y₀ - ψa 0‖ ≤ K_init * μ ^ 2 := by
    have hψ0 : ψa 0 = z₀ := by dsimp only [ψa, z₀]; rw [nlsPsiApprox_zero]
    have hτ0 : (0 : ℝ) ∈ Set.Icc (-(a * T)) (a * T) :=
      ⟨neg_nonpos.2 (mul_nonneg ha0.le hT), mul_nonneg ha0.le hT⟩
    have hz0_bd : ‖z₀‖ ≤ Real.sqrt 2 * restrictConst s * B_φ * μ := by
      dsimp only [z₀]
      rw [norm_smul, Real.norm_of_nonneg hμ_posN.le]
      have h1 := norm_gridEmbed_le N hs hσ' (φ_s 0)
      have h2 : ‖φ_s 0‖ ≤ B_φ :=
        (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd 0 hτ0)
      calc μ * ‖gridEmbed N hs hσ' (φ_s 0)‖
          ≤ μ * (Real.sqrt 2 * restrictConst s * ‖φ_s 0‖) := mul_le_mul_of_nonneg_left h1 hμ_posN.le
        _ ≤ μ * (Real.sqrt 2 * restrictConst s * B_φ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hμ_posN.le
        _ = Real.sqrt 2 * restrictConst s * B_φ * μ := by ring
    let S_w : ℝ := Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ)
    have hSw_nn : 0 ≤ S_w := by dsimp [S_w]; positivity
    have hw0_bd : ‖w₀‖ ≤ S_w * μ :=
      (norm_toRescaledFourier_le N s σ' ha0.le z₀).trans
        ((mul_le_mul_of_nonneg_left hz0_bd (Real.sqrt_nonneg _)).trans_eq (by dsimp [S_w]; ring))
    have hw0_lt : ‖w₀‖ <
        birkhoffRadius a (hamVecNorm N s σ' (hamH1ResPBC ha0.le α))
          (hamVecNorm N s σ' (hamH2Res ha0.le β)) / 2 := by
      have hM1 : hamVecNorm N s σ' (hamH1ResPBC ha0.le α) ≤ cubicPBCHamConst s * |α| := by
        refine ((isHomog_hamH1ResPBC N s σ' a ha0.le α).hamVecNorm_le_iff _).2 fun z ↦ ?_
        rw [show (1 + 1 : ℕ) = 2 from rfl,
          show hamH1ResPBC (N := N) (s := s) (σ := σ') ha0.le α =
            fun w ↦ hamH1PBC α (fromRescaledFourier N s σ' a ha0.le w) from
            funext (hamH1ResPBC_def ha0.le α)]
        exact norm_hamiltonianVectorField_hamH1PBC_fromRescaledFourier_le N hs hσ' ha0.le α z
      have hM2 : hamVecNorm N s σ' (hamH2Res ha0.le β) ≤ quarticHamConst s * |β| := by
        refine ((isHomog_hamH2Res N s σ' a ha0.le β).hamVecNorm_le_iff _).2 fun z ↦ ?_
        rw [show (2 + 1 : ℕ) = 3 from rfl,
          show hamH2Res (N := N) (s := s) (σ := σ') ha0.le β =
            fun w ↦ hamH2 β (fromRescaledFourier N s σ' a ha0.le w) from
            funext (hamH2Res_def ha0.le β)]
        exact norm_hamiltonianVectorField_hamH2_fromRescaledFourier_le N hs hσ' ha0.le β z
      have hRad : R_kg ≤ birkhoffRadius a (hamVecNorm N s σ' (hamH1ResPBC ha0.le α))
          (hamVecNorm N s σ' (hamH2Res ha0.le β)) := by
        rw [show R_kg = birkhoffRadius a (cubicPBCHamConst s * |α|) (quarticHamConst s * |β|)
          from kgRadiusPBC_def s a α β]
        have hc0 : 0 ≤ homologicalConst a := (homologicalConst_pos ha0.le ha1).le
        have hanti : ∀ {r : ℕ} {x y : ℝ}, x ≤ y → lieFlowRadius r y ≤ lieFlowRadius r x :=
          fun {r x y} hxy ↦ by
            rw [lieFlowRadius_def, lieFlowRadius_def, lieOuterRadius_def, lieOuterRadius_def]
            have hx : 0 < 8 * ((r : ℝ) + 1) * max 1 x :=
              mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left 1 x))
            have hy : 0 < 8 * ((r : ℝ) + 1) * max 1 y :=
              mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left 1 y))
            have hle : 8 * ((r : ℝ) + 1) * max 1 x ≤ 8 * ((r : ℝ) + 1) * max 1 y :=
              mul_le_mul_of_nonneg_left (max_le_max_left 1 hxy) (by positivity)
            exact div_le_div_of_nonneg_right ((inv_le_inv₀ hy hx).2 hle) (by norm_num)
        rw [birkhoffRadius_def, birkhoffRadius_def]
        refine min_le_min
          (div_le_div_of_nonneg_right (hanti (mul_le_mul_of_nonneg_left hM1 hc0)) (by norm_num))
          (div_le_div_of_nonneg_right (hanti (mul_le_mul_of_nonneg_left ?_ hc0)) (by norm_num))
        have h1 := hamVecNorm_nonneg N s σ' (hamH1ResPBC ha0.le α)
        have hcp := (cubicPBCHamConst_pos hs).le
        refine add_le_add ?_ hM2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hM1 (by norm_num))
          (mul_le_mul_of_nonneg_left hM1 hc0) (mul_nonneg hc0 h1) (by positivity)
      have hSw_eq : 16 * S_w + 1 =
          16 * Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ) + 1 := by
        dsimp [S_w]; ring
      have hμ_w : μ ≤ R_kg / (16 * S_w + 1) := by
        rw [hSw_eq]
        exact hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h8 : S_w * μ < R_kg / 2 := by
        have hden : 0 < 16 * S_w + 1 := by positivity
        have hmul : 16 * (S_w * μ) < (16 * S_w + 1) * μ := by
          rw [← mul_assoc]
          exact mul_lt_mul_of_pos_right (by linarith) hμ_posN
        have hmul2 : (16 * S_w + 1) * μ ≤ R_kg :=
          (mul_le_mul_of_nonneg_left hμ_w hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')
        linarith
      exact hw0_bd.trans_lt (h8.trans_le (div_le_div_of_nonneg_right hRad (by norm_num)))
    have hy0_bd : ‖y₀‖ ≤ 4 * ‖w₀‖ := by
      dsimp only [y₀]
      rw [kgTransformPBCInv_def]
      exact norm_birkhoffTransformInv_le ha0.le ha1 (isHomog_hamH1ResPBC N s σ' a ha0.le α)
        (isHomog_hamH2Res N s σ' a ha0.le β) hw0_lt
    have hy0_ball : y₀ ∈ Metric.ball (0 : PhaseSpace N s σ') R_kg := by
      rw [mem_ball_zero_iff]
      have hSw_eq : 16 * S_w + 1 =
          16 * Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ) + 1 := by
        dsimp [S_w]; ring
      have hμ_w : μ ≤ R_kg / (16 * S_w + 1) := by
        rw [hSw_eq]
        exact hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hden : 0 < 16 * S_w + 1 := by positivity
      have h4 : 4 * (S_w * μ) < (16 * S_w + 1) * μ := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right (by linarith) hμ_posN
      have h4' := h4.trans_le ((mul_le_mul_of_nonneg_left hμ_w hden.le).trans_eq
        (mul_div_cancel₀ _ hden.ne'))
      exact hy0_bd.trans_lt ((mul_le_mul_of_nonneg_left hw0_bd (by norm_num)).trans_lt h4')
    have hy0_w0 : ‖y₀ - w₀‖ ≤ 16 * kgShiftConstPBC s a α β * S_w ^ 2 * μ ^ 2 := by
      have hinv := (theorem_3_1_pbc N hs hσ' ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0)
        (by norm_num) α β).2.2.2.2.2.1 w₀
      have hsh := (hBall y₀ hy0_ball).2.2.1
      rw [show kgTransformPBC ha0.le ha1 α β y₀ = w₀ from hinv.2.1] at hsh
      calc ‖y₀ - w₀‖ ≤ kgShiftConstPBC s a α β * ‖y₀‖ ^ 2 := hsh
        _ ≤ kgShiftConstPBC s a α β * (4 * ‖w₀‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy0_bd 2) hShift_nn
        _ ≤ kgShiftConstPBC s a α β * (4 * (S_w * μ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hw0_bd (by norm_num)) 2) hShift_nn
        _ = 16 * kgShiftConstPBC s a α β * S_w ^ 2 * μ ^ 2 := by ring
    let z0_hi : PhaseSpace N (s + 2) σ' := μ • gridEmbed N hs2 hσ' (φ_s2 0)
    have hcast_z0 : phaseCast N (s + 2) σ' s σ' z0_hi = z₀ := by
      dsimp only [z0_hi, z₀]
      rw [map_smul, phaseCast_gridEmbed N hs hσ' (by linarith : s ≤ s + 2) le_rfl]
      have hinc : AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl (φ_s2 0) =
          φ_s 0 := by
        ext k; simp [φ_s, φ_s2]
      rw [hinc]
    have hcast_w0 : phaseCast N (s + 2) σ' s σ'
        (toRescaledFourier N (s + 2) σ' a ha0.le z0_hi - z0_hi) = w₀ - z₀ := by
      rw [map_sub, phaseCast_toRescaledFourier, hcast_z0]
    have hz0_hi_bd : ‖z0_hi‖ ≤ Real.sqrt 2 * restrictConst (s + 2) * B_φ * μ := by
      dsimp only [z0_hi]
      rw [norm_smul, Real.norm_of_nonneg hμ_posN.le]
      have h1 := norm_gridEmbed_le N hs2 hσ' (φ_s2 0)
      have h2 : ‖φ_s2 0‖ ≤ B_φ :=
        (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd 0 hτ0)
      calc μ * ‖gridEmbed N hs2 hσ' (φ_s2 0)‖
          ≤ μ * (Real.sqrt 2 * restrictConst (s + 2) * ‖φ_s2 0‖) :=
            mul_le_mul_of_nonneg_left h1 hμ_posN.le
        _ ≤ μ * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hμ_posN.le
        _ = Real.sqrt 2 * restrictConst (s + 2) * B_φ * μ := by ring
    have hw0_z0 : ‖w₀ - z₀‖ ≤ a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * μ ^ 2 := by
      rw [← hcast_w0]
      have htr := norm_cast_toRescaledFourier_sub_le N (s := s) (σ := σ') (s₁ := 2)
        ha0.le (by norm_num) (by norm_num) z0_hi
      have hpow2 : μ ^ (2 : ℝ) = μ ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow2] at htr
      calc ‖phaseCast N (s + 2) σ' s σ' _‖ ≤ a * μ ^ 2 * ‖z0_hi‖ := htr
        _ ≤ a * μ ^ 2 * (Real.sqrt 2 * restrictConst (s + 2) * B_φ * μ) :=
            mul_le_mul_of_nonneg_left hz0_hi_bd (by positivity)
        _ = a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * (μ ^ 2 * μ) := by ring
        _ ≤ a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * (μ ^ 2 * 1) := by
            gcongr
        _ = a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * μ ^ 2 := by ring
    rw [hψ0]
    calc ‖y₀ - z₀‖ = ‖(y₀ - w₀) + (w₀ - z₀)‖ := by congr 1; abel
      _ ≤ ‖y₀ - w₀‖ + ‖w₀ - z₀‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hy0_w0 hw0_z0
      _ = K_init * μ ^ 2 := by dsimp [K_init, S_w]; ring
  have hgb_le : ∀ {t' : ℝ}, 0 ≤ t' → t' ≤ T_dom →
      gronwallBound (‖y₀ - ψa 0‖ + 0) (12 * kgNFConstPBC s a α β * C_ψ ^ 2)
        (kgRemConstPBC s a α β * (2 * C_ψ) ^ 4 + K_err * μ ^ 5) t' ≤
      C_1 * μ ^ 2 := fun {t'} _ ht'_le ↦ by
    have hL_nn : 0 ≤ 12 * kgNFConstPBC s a α β * C_ψ ^ 2 := by positivity
    have hε_nn : 0 ≤ kgRemConstPBC s a α β * (2 * C_ψ) ^ 4 + K_err * μ ^ 5 := by positivity
    have hK0 : 0 ≤ ‖y₀ - ψa 0‖ + 0 := add_nonneg (norm_nonneg _) le_rfl
    have hgr := (gronwallBound_mono hK0 hε_nn hL_nn ht'_le).trans
      (gronwallBound_le_exp_mul hK0 hL_nn hε_nn hTdom_nn)
    have hexp_eq : (12 * kgNFConstPBC s a α β * C_ψ ^ 2) * T_dom =
        12 * kgNFConstPBC s a α β * K_ψ ^ 2 * T := by
      dsimp only [C_ψ, T_dom]; field_simp [hμ_posN.ne']
    have hsrc_le : (kgRemConstPBC s a α β * (2 * C_ψ) ^ 4 + K_err * μ ^ 5) * T_dom ≤
        (16 * kgRemConstPBC s a α β * K_ψ ^ 4 + K_err) * T * μ ^ 2 := by
      have heq : (kgRemConstPBC s a α β * (2 * C_ψ) ^ 4 + K_err * μ ^ 5) * T_dom =
          (16 * kgRemConstPBC s a α β * K_ψ ^ 4 * T + K_err * T * μ) * μ ^ 2 := by
        dsimp only [C_ψ, T_dom]; field_simp [hμ_posN.ne']; ring
      rw [heq]
      have h1 : K_err * T * μ ≤ K_err * T * 1 := by gcongr
      calc (16 * kgRemConstPBC s a α β * K_ψ ^ 4 * T + K_err * T * μ) * μ ^ 2
          ≤ (16 * kgRemConstPBC s a α β * K_ψ ^ 4 * T + K_err * T * 1) * μ ^ 2 := by gcongr
        _ = (16 * kgRemConstPBC s a α β * K_ψ ^ 4 + K_err) * T * μ ^ 2 := by ring
    rw [hexp_eq] at hgr
    refine hgr.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (by simpa only [add_zero] using hinit_le) hsrc_le)
      (Real.exp_pos _).le).trans_eq ?_)
    dsimp [C_1]; ring
  have hboot : gronwallBound (‖y₀ - ψa 0‖ + 0) (12 * kgNFConstPBC s a α β * C_ψ ^ 2)
      (kgRemConstPBC s a α β * (2 * C_ψ) ^ 4 + K_err * μ ^ 5) T_dom < C_ψ := by
    have hgbT : gronwallBound (‖y₀ - ψa 0‖ + 0) (12 * kgNFConstPBC s a α β * C_ψ ^ 2)
        (kgRemConstPBC s a α β * (2 * C_ψ) ^ 4 + K_err * μ ^ 5) T_dom ≤ C_1 * μ ^ 2 :=
      hgb_le hTdom_nn le_rfl
    have hμ_c1 : μ ≤ K_ψ / (C_1 + 1) :=
      hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hlt0 : C_1 * μ < (C_1 + 1) * μ := mul_lt_mul_of_pos_right (lt_add_one C_1) hμ_posN
    have hlt1 : C_1 * μ ^ 2 < (C_1 + 1) * μ * μ := by
      calc C_1 * μ ^ 2 = (C_1 * μ) * μ := by ring
        _ < ((C_1 + 1) * μ) * μ := mul_lt_mul_of_pos_right hlt0 hμ_posN
        _ = (C_1 + 1) * μ * μ := by ring
    have hle2 : (C_1 + 1) * μ ≤ K_ψ :=
      (mul_le_mul_of_nonneg_left hμ_c1 (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    have hlt2 : (C_1 + 1) * μ * μ ≤ C_ψ := by
      simpa only [C_ψ] using mul_le_mul_of_nonneg_right hle2 hμ_posN.le
    exact hgbT.trans_lt (hlt1.trans_le hlt2)
  have hbt := cutoffHamFlow_duhamel_bootstrap hH_nf hZ_cl hTdom_nn hCψ_pos hNF_nn hRem_nn
    (by positivity) le_rfl h2CR hZ_nf hR_bd hX_split (fun _ ↦ trivial) hψa_der hψa_norm
    hRa_cont hRa_norm continuous_zero.continuousOn (fun _ _ ↦ by simp) hboot t ht
  refine ⟨cutoffHamFlow_zero _ _ _ _, hbt.1, hbt.2.1, hbt.2.2.2.1, ?_, ?_⟩
  · exact hbt.2.2.2.2.1.trans (hgb_le (abs_nonneg t) (abs_le.2 ht))
  · simpa only [add_zero] using hbt.2.2.2.2.2

/-- **Lemma 4.1 (`\label{tilpsi1}`, PBC general amplitude, `0 < σ' < σ`)**: for `1 / 2 < s`,
`0 < σ`, `0 < a < 1 / 3`, `0 ≤ T`, `0 ≤ B₀`, arbitrary `(α, β : ℝ)`, and any initial datum
`φ₀ ∈ AnalyticCircleSobolev s σ` with `‖φ₀‖ ≤ B₀`, there exists a positive strip width
`0 < σ' < σ` such that for all sufficiently fine lattices `latticeSpacing N ≤ μ_star`, the exact
normal-form Klein–Gordon trajectory `y` with `y(0) = kgTransformPBCInv (toRescaledFourier z₀)`
stays `O(μ²)`-close to `ψ^a` in `PhaseSpace N s σ'` on `[-T / μ², T / μ²]`, and its pullback
`z = fromRescaledFourier ∘ kgTransformPBC ∘ y` solves the exact periodic Klein–Gordon system with
`z(0) = z₀`. -/
theorem lemma_4_1_pbc_sobolev {s σ a α β T B₀ : ℝ} (hs : 1 / 2 < s) (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB₀ : 0 ≤ B₀)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 4) σ') (μ_star C_1 C_ψ : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 < C_ψ ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) hσ'.le (φ_an τ) x = φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let z₀ : PhaseSpace N s σ' := μ • gridEmbed N hs hσ'.le (expStripLift s s hσσ' φ₀)
        let w₀ : PhaseSpace N s σ' := toRescaledFourier N s σ' a ha0.le z₀
        let y₀ : PhaseSpace N s σ' := kgTransformPBCInv ha0.le ha1 α β w₀
        let ψa : ℝ → PhaseSpace N s σ' := nlsPsiApprox N hs hσ'.le a
          (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_an τ))
        ∃ y z : ℝ → PhaseSpace N s σ',
          y 0 = y₀ ∧ z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            ‖y t‖ ≤ 2 * (C_ψ * μ) ∧
            y t ∈ Metric.ball (0 : PhaseSpace N s σ') (kgRadiusPBC s a α β) ∧
            z t = fromRescaledFourier N s σ' a ha0.le (kgTransformPBC ha0.le ha1 α β (y t)) ∧
            HasDerivAt y ((phaseSymplecticForm N s σ').hamiltonianVectorField
              (fun w ↦ hamH0Rescaled N s σ' a ha0.le w + kgNormalFormPBC ha0.le ha1 α β w +
                kgRemainderPBC ha0.le ha1 α β w) (y t)) t ∧
            HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
              (hamTotalPBC a α β) (z t)) t ∧
            ‖y t - ψa t‖ ≤ C_1 * μ ^ 2) := by
  have hs4 : 1 / 2 < s + 4 := by linarith
  obtain ⟨σ', B_an, hσ', hσσ', hB_nn, hAn⟩ := exists_twoSidedPeriodicNLS_analytic
    (r := s + 4) (s := s) (σ := σ) (γ := nlsGamma a α β) (T₀ := a * T) (B₀ := B₀)
    hs hs4 hσ (mul_nonneg ha0.le hT) hB₀
  obtain ⟨φ, φ_an, hPDE, hφ0_eval, hUniq, hCont, hInit, hDer, hEval, hBd, -⟩ := hAn hφ₀
  have hDer' := hasDerivAt_inclusion_add_two hs4 hσ'.le φ_an hDer
  obtain ⟨hμ, hC1, hMain⟩ :=
    lemma_4_1_pbc_of_curve hs hσ'.le ha0 ha1 hT hB_nn φ_an hCont hDer' hBd
  refine ⟨σ', hσ', hσσ', φ, φ_an, _, _, Real.sqrt 2 * restrictConst s * B_an + 1, hμ, hC1,
    by have := (restrictConst_pos hs).le; positivity, hPDE, hφ0_eval, hUniq, hEval, fun N hN ↦ ?_⟩
  intro μ T_dom z₀ w₀ y₀ ψa
  let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_an τ)
  have hφs0 : φ_s 0 = expStripLift s s hσσ' φ₀ := by
    ext k
    simp only [φ_s, AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expStripLift]
  have hz₀_eq : μ • gridEmbed N hs hσ'.le (φ_s 0) = z₀ := by rw [hφs0]
  let H_nf : PhaseSpace N s σ' → ℝ := fun w ↦
    hamH0Rescaled N s σ' a ha0.le w + kgNormalFormPBC ha0.le ha1 α β w +
      kgRemainderPBC ha0.le ha1 α β w
  have hT_cd := (theorem_3_1_pbc N hs hσ'.le ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0)
    (by norm_num) α β).2.2.2.1
  have hH_nf : ContDiff ℝ 2 H_nf :=
    let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
    ((((contDiff_hamH0Rescaled N s σ' a ha0.le).of_le hle).add
      ((theorem_3_1_pbc N hs hσ'.le ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0)
        (by norm_num) α β).2.1.contDiff.of_le hle)).add
      (contDiff_kgRemainderPBC ha0.le ha1 α β hT_cd)).of_le (by norm_num)
  let y : ℝ → PhaseSpace N s σ' := fun t ↦
    cutoffHamFlow (phaseSymplecticForm N s σ') hH_nf (kgRadiusPBC_pos s a α β) t y₀
  let Φ : PhaseSpace N s σ' → PhaseSpace N s σ' :=
    fun w ↦ fromRescaledFourier N s σ' a ha0.le (kgTransformPBC ha0.le ha1 α β w)
  let z : ℝ → PhaseSpace N s σ' := fun t ↦ Φ (y t)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_fromRescaledFourier_comp ha0.le hT_cd
  have hy0_eq : y 0 = y₀ := cutoffHamFlow_zero _ _ _ _
  have hz0_eq : z 0 = z₀ := by
    dsimp only [z, Φ]
    rw [hy0_eq]
    have hgl := (theorem_3_1_pbc N hs hσ'.le ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0)
      (by norm_num) α β).2.2.2.2.2.1 w₀
    dsimp only [y₀]
    rw [hgl.2.1]
    dsimp only [w₀]
    rw [← toRescaledFourier_symm, LinearEquiv.symm_apply_apply]
  refine ⟨y, z, hy0_eq, hz0_eq, fun t ht ↦ ?_⟩
  have hm := hMain N hN t ht
  rw [hz₀_eq] at hm
  obtain ⟨-, hyn, hyb, hyder, hyerr, -⟩ := hm
  have hgl := (theorem_3_1_pbc N hs hσ'.le ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0)
    (by norm_num) α β).2.2.2.2.2.1 (y t)
  have hzder : HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
      (hamTotalPBC a α β) (z t)) t := by
    have hcomp := ((hΦ_cd.differentiable (by simp) (y t)).hasFDerivAt).comp_hasDerivAt t hyder
    exact hcomp.congr_deriv hgl.2.2.2.2
  exact ⟨hyn, hyb, rfl, hyder, hzder, hyerr⟩

/-- **Lemma 4.1 (`\label{tilpsi1}`, PBC analytic strip, `‖φ₀‖ ≤ 1`)**: for `1 / 2 < s`,
`0 < σ`, `0 < a < 1 / 3`, `0 ≤ T`, arbitrary `(α, β : ℝ)`, and any initial datum
`φ₀ ∈ AnalyticCircleSobolev s σ` with `‖φ₀‖ ≤ 1`, there exists `0 < σ' < σ` such that for all
sufficiently fine lattices `latticeSpacing N ≤ μ_star`, the exact normal-form Klein–Gordon
trajectory `y` stays `O(μ²)`-close to `ψ^a` in `PhaseSpace N s σ'` on `[-T / μ², T / μ²]` and
`z = fromRescaledFourier ∘ kgTransformPBC ∘ y` solves the exact periodic Klein–Gordon system. -/
theorem lemma_4_1_pbc_analytic {s σ a α β T : ℝ} (hs : 1 / 2 < s) (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ 1) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 4) σ') (μ_star C_1 C_ψ : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 < C_ψ ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) hσ'.le (φ_an τ) x = φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let z₀ : PhaseSpace N s σ' := μ • gridEmbed N hs hσ'.le (expStripLift s s hσσ' φ₀)
        let w₀ : PhaseSpace N s σ' := toRescaledFourier N s σ' a ha0.le z₀
        let y₀ : PhaseSpace N s σ' := kgTransformPBCInv ha0.le ha1 α β w₀
        let ψa : ℝ → PhaseSpace N s σ' := nlsPsiApprox N hs hσ'.le a
          (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_an τ))
        ∃ y z : ℝ → PhaseSpace N s σ',
          y 0 = y₀ ∧ z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            ‖y t‖ ≤ 2 * (C_ψ * μ) ∧
            y t ∈ Metric.ball (0 : PhaseSpace N s σ') (kgRadiusPBC s a α β) ∧
            z t = fromRescaledFourier N s σ' a ha0.le (kgTransformPBC ha0.le ha1 α β (y t)) ∧
            HasDerivAt y ((phaseSymplecticForm N s σ').hamiltonianVectorField
              (fun w ↦ hamH0Rescaled N s σ' a ha0.le w + kgNormalFormPBC ha0.le ha1 α β w +
                kgRemainderPBC ha0.le ha1 α β w) (y t)) t ∧
            HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
              (hamTotalPBC a α β) (z t)) t ∧
            ‖y t - ψa t‖ ≤ C_1 * μ ^ 2) :=
  lemma_4_1_pbc_sobolev hs hσ ha0 ha1 hT zero_le_one hφ₀

end PBCLemma41

end Papers.arxiv_0802_2211

end
