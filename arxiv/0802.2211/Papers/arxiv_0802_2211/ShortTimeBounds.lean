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

public import Papers.arxiv_0802_2211.NLSApproximation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-Time Asymptotic Bounds for Dirichlet and Periodic Boundary Conditions

This module proves the `O(μ^{3-b})` and `O(μ^{2+r-s})` component estimates entering the
short-time expansion of Section 4 (`(4.12)`–`(4.14)`) in Bambusi, Carati, and Penati
(`arXiv:0802.2211v1`), under standard Lean axioms:

* `Papers.«arxiv-0802.2211».norm_duhamel_integral_le_shortTime` &
  `Papers.«arxiv-0802.2211».norm_duhamel_integral_pbc_le_shortTime`: Duhamel remainder integral
  bounds `≤ (C_int T) μ^{3 - b}` for `|t| ≤ T / μ^b` (DBC and PBC).
* `Papers.«arxiv-0802.2211».norm_phaseCast_initialShift_le` &
  `Papers.«arxiv-0802.2211».norm_phaseCast_initialShift_pbc_le`: initial transformation
  cancellation `‖phaseCast (y₀ - z₀ + X_{χ₁₀}(z₀))‖ ≤ C_init μ^{2 + s₁}` (DBC and PBC).
* `Papers.«arxiv-0802.2211».norm_X_chi10Skew_nlsPsiApprox_sub_harmonicFlow_le` &
  `Papers.«arxiv-0802.2211».norm_X_chi10PBC_nlsPsiApprox_sub_harmonicFlow_le`: drift bounds
  between `X_{χ₁₀}(ψ^a(t))` and `X_{χ₁₀}(e^{it} z₀)` (DBC and PBC).
* `Papers.«arxiv-0802.2211».norm_hamiltonianVectorField_chi10PBC_sub_le` &
  `Papers.«arxiv-0802.2211».norm_phaseCast_pbcZ2_mul_le`: global quadratic Lipschitz bound on
  `X_{χ₁₀^{PBC}}` and second-order PBC remainder bound `O(μ^{2 + s₁})`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

theorem norm_duhamel_integral_le_shortTime {N : ℕ} {r a α β T B_φ b : ℝ}
    (hr1 : 1 / 2 < r) (hr2 : r < 5 / 2) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T)
    (hB_φ : 0 ≤ B_φ) (_hb0 : 0 < b) (hb1 : b < 1) (hμ1 : latticeSpacing N ≤ 1)
    (φ_curve : ℝ → AnalyticCircleSobolev (r + 4) 0) (hφ_cont : Continuous φ_curve)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ)
    (y : ℝ → PhaseSpace N r 0) (ψa : ℝ → PhaseSpace N r 0)
    (hψa_def : ψa = nlsPsiApprox N hr1 le_rfl a
      (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl (φ_curve τ)))
    (hy_cont : ContinuousOn y (Set.Icc (-(T / latticeSpacing N ^ 2)) (T / latticeSpacing N ^ 2)))
    (hy_ball : ∀ s' ∈ Set.Icc (-(T / latticeSpacing N ^ 2)) (T / latticeSpacing N ^ 2),
      y s' ∈ Metric.ball (0 : PhaseSpace N r 0) (kgRadiusDBC r a α β))
    (hy_norm : ∀ s' ∈ Set.Icc (-(T / latticeSpacing N ^ 2)) (T / latticeSpacing N ^ 2),
      ‖y s'‖ ≤ 2 * ((Real.sqrt 2 * restrictConst r * B_φ + 1) * latticeSpacing N))
    (hy_err : ∀ s' ∈ Set.Icc (-(T / latticeSpacing N ^ 2)) (T / latticeSpacing N ^ 2),
      ‖y s' - ψa s'‖ ≤ dbcLemma41Const r a α β T B_φ * latticeSpacing N ^ 2)
    {t : ℝ} (ht_short : |t| ≤ T / latticeSpacing N ^ b) :
    let μ := latticeSpacing N
    let T_dom := T / μ ^ 2
    let K_ψ := Real.sqrt 2 * restrictConst r * B_φ + 1
    let K_ψa := Real.sqrt 2 * restrictConst r * B_φ
    let C_int :=
      12 * kgNFConstDBC r a α β * K_ψ ^ 2 * dbcLemma41Const r a α β T B_φ +
        16 * kgRemConstDBC r a α β * K_ψ ^ 4 +
        nlsDispersionConst r a * B_φ +
        quarticRemDBCConst r 0 a α β * K_ψa ^ 3
    t ∈ Set.Icc (-T_dom) T_dom ∧
      ‖∫ s' in (0 : ℝ)..t, phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) (-s')
          ((phaseSymplecticForm N r 0).hamiltonianVectorField
              (kgNormalFormSkew ha0.le ha1 α β) (y s') -
            (phaseSymplecticForm N r 0).hamiltonianVectorField
              (kgNormalFormSkew ha0.le ha1 α β) (ψa s') +
            (phaseSymplecticForm N r 0).hamiltonianVectorField
              (kgRemainderSkew ha0.le ha1 α β) (y s') +
            nlsDispErr N hr1 le_rfl ha0.le φ_curve s' +
            (phaseSymplecticForm N r 0).hamiltonianVectorField
              (hamZrSkew ha0.le ha1 α β) (ψa s'))‖ ≤
        (C_int * T) * μ ^ (3 - b) := by
  intro μ T_dom K_ψ K_ψa C_int
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ2_le_b : μ ^ 2 ≤ μ ^ b := by
    rw [← Real.rpow_natCast μ 2]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ1 (by norm_num; linarith)
  have hTb_le : T / μ ^ b ≤ T_dom :=
    div_le_div_of_nonneg_left hT (sq_pos_of_pos hμ_pos) hμ2_le_b
  have ht_dom : t ∈ Set.Icc (-T_dom) T_dom := by
    have h1 := abs_le.1 (ht_short.trans hTb_le)
    exact ⟨h1.1, h1.2⟩
  refine ⟨ht_dom, ?_⟩
  have hT_cd := (theorem_3_1_dbc N hr1 hr2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < r - 0) α
    β).2.2.2.1
  have hZ_cl := (theorem_3_1_dbc N hr1 hr2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < r - 0) α
    β).2.1
  have hR_bd : ∀ z ∈ Metric.ball (0 : PhaseSpace N r 0) (kgRadiusDBC r a α β),
      ‖(phaseSymplecticForm N r 0).hamiltonianVectorField
        (kgRemainderSkew ha0.le ha1 α β) z‖ ≤ kgRemConstDBC r a α β * ‖z‖ ^ 4 := fun z hz ↦
    (theorem_3_1_dbc N hr1 hr2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < r - 0) α
      β).2.2.2.2.2.2 z hz |>.1
  have hZ_bd : ∀ z ∈ Metric.ball (0 : PhaseSpace N r 0) (kgRadiusDBC r a α β),
      ‖(phaseSymplecticForm N r 0).hamiltonianVectorField
        (kgNormalFormSkew ha0.le ha1 α β) z‖ ≤ kgNFConstDBC r a α β * ‖z‖ ^ 3 := fun z hz ↦
    (theorem_3_1_dbc N hr1 hr2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < r - 0) α
      β).2.2.2.2.2.2 z hz |>.2.1
  obtain ⟨_, hZ_df⟩ := norm_fderiv_hamiltonianVectorField_le_of_ball hZ_cl
    (kgRadiusDBC_pos r a α β) hZ_bd
  have hZ_cd : ContDiff ℝ 1
      ((phaseSymplecticForm N r 0).hamiltonianVectorField (kgNormalFormSkew ha0.le ha1 α β)) :=
    (phaseSymplecticForm N r 0).contDiff_hamiltonianVectorField (hZ_cl.contDiff.of_le (by simp))
  have hX_R_cd : ContDiff ℝ 1
      ((phaseSymplecticForm N r 0).hamiltonianVectorField (kgRemainderSkew ha0.le ha1 α β)) :=
    (phaseSymplecticForm N r 0).contDiff_hamiltonianVectorField
      ((contDiff_kgRemainderSkew ha0.le ha1 α β hT_cd).of_le (by simp))
  have hZr_cd : ContDiff ℝ 1
      ((phaseSymplecticForm N r 0).hamiltonianVectorField (hamZrSkew ha0.le ha1 α β)) :=
    (phaseSymplecticForm N r 0).contDiff_hamiltonianVectorField
      ((isHomogHamClass_hamZrSkew ha0.le ha1 α β).contDiff.of_le (by simp))
  have hψa_cont : Continuous ψa := by
    rw [hψa_def]
    exact continuous_nlsPsiApprox N hr1 le_rfl a
      ((AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl).continuous.comp
        hφ_cont)
  let G : ℝ → PhaseSpace N r 0 := fun s' ↦
    phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) (-s')
      ((phaseSymplecticForm N r 0).hamiltonianVectorField (kgNormalFormSkew ha0.le ha1 α β) (y s') -
        (phaseSymplecticForm N r 0).hamiltonianVectorField (kgNormalFormSkew ha0.le ha1 α β)
          (ψa s') +
        (phaseSymplecticForm N r 0).hamiltonianVectorField (kgRemainderSkew ha0.le ha1 α β) (y s') +
        nlsDispErr N hr1 le_rfl ha0.le φ_curve s' +
        (phaseSymplecticForm N r 0).hamiltonianVectorField (hamZrSkew ha0.le ha1 α β) (ψa s'))
  have hsub : Set.uIcc 0 t ⊆ Set.Icc (-T_dom) T_dom :=
    Set.uIcc_subset_Icc ⟨neg_nonpos.2 (div_nonneg hT (sq_nonneg _)), div_nonneg hT (sq_nonneg _)⟩
      ht_dom
  have hrc := (restrictConst_pos hr1).le
  have hC1_nn := dbcLemma41Const_nonneg (α := α) (β := β) hr1 ha0 ha1 hT hB_φ
  have hNF_nn : 0 ≤ kgNFConstDBC r a α β := by
    rw [kgNFConstDBC_def, birkhoffNormalFormConst_def]
    have := (homologicalConst_pos ha0.le ha1).le
    have := (cubicDBCHamConst_pos hr1).le
    have := (quarticHamConst_pos hr1).le
    positivity
  have hRem_nn : 0 ≤ kgRemConstDBC r a α β := by
    rw [kgRemConstDBC_def]
    have := (homologicalConst_pos ha0.le ha1).le
    have := (cubicDBCHamConst_pos hr1).le
    have := (quarticHamConst_pos hr1).le
    dsimp only; positivity
  have hDisp_nn : 0 ≤ nlsDispersionConst r a := nlsDispersionConst_nonneg hr1 ha0.le
  have hQzr_nn : 0 ≤ quarticRemDBCConst r 0 a α β :=
    quarticRemDBCConst_nonneg (by linarith) hr1 ha0.le ha1 α β
  have hCint_nn : 0 ≤ C_int := by dsimp only [C_int, K_ψ, K_ψa]; positivity
  have hμ43 : μ ^ 4 ≤ μ ^ 3 := by
    calc μ ^ 4 = μ ^ 3 * μ := by ring
      _ ≤ μ ^ 3 * 1 := by gcongr
      _ = μ ^ 3 := mul_one _
  have hμ53 : μ ^ 5 ≤ μ ^ 3 := by
    have hμ21 : μ ^ 2 ≤ 1 := by nlinarith [hμ_pos.le]
    calc μ ^ 5 = μ ^ 3 * μ ^ 2 := by ring
      _ ≤ μ ^ 3 * 1 := by gcongr
      _ = μ ^ 3 := mul_one _
  have hG_bd : ∀ s' ∈ Set.uIcc 0 t, ‖G s'‖ ≤ C_int * μ ^ 3 := fun s' hs' ↦ by
    have hs_dom : s' ∈ Set.Icc (-T_dom) T_dom := hsub hs'
    have hτ : a * μ ^ 2 * s' ∈ Set.Icc (-(a * T)) (a * T) :=
      scaled_time_mem_Icc ha0 hμ_pos
        (show s' ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
          convert hs_dom using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
    have hψ_bd : ‖ψa s'‖ ≤ K_ψa * μ := by
      rw [hψa_def]
      refine (norm_nlsPsiApprox_le N hr1 le_rfl a _ s').trans ?_
      have hinc : ‖AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl
          (φ_curve (a * μ ^ 2 * s'))‖ ≤ B_φ :=
        (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
      calc Real.sqrt 2 * restrictConst r * μ *
            ‖AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl
              (φ_curve (a * μ ^ 2 * s'))‖
          ≤ Real.sqrt 2 * restrictConst r * μ * B_φ := by gcongr
        _ = K_ψa * μ := by dsimp only [K_ψa]; ring
    have hy_s := hy_norm s' hs_dom
    have hψ_le_2K : ‖ψa s'‖ ≤ 2 * (K_ψ * μ) := by
      have hK_nn : 0 ≤ K_ψ := by dsimp only [K_ψ]; positivity
      have hKK : K_ψa ≤ K_ψ := by dsimp only [K_ψ, K_ψa]; linarith
      calc ‖ψa s'‖ ≤ K_ψa * μ := hψ_bd
        _ ≤ K_ψ * μ := mul_le_mul_of_nonneg_right hKK hμ_pos.le
        _ ≤ 2 * (K_ψ * μ) := by linarith [mul_nonneg hK_nn hμ_pos.le]
    have hZ_lip : ‖(phaseSymplecticForm N r 0).hamiltonianVectorField
          (kgNormalFormSkew ha0.le ha1 α β) (y s') -
        (phaseSymplecticForm N r 0).hamiltonianVectorField
          (kgNormalFormSkew ha0.le ha1 α β) (ψa s')‖ ≤
        12 * kgNFConstDBC r a α β * K_ψ ^ 2 * dbcLemma41Const r a α β T B_φ * μ ^ 3 := by
      have hcb := convex_closedBall (0 : PhaseSpace N r 0) (2 * (K_ψ * μ))
      have hconv := hcb.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ hZ_cd.differentiable (by simp) w)
        (fun w hw ↦ by
          rw [mem_closedBall_zero_iff] at hw
          calc ‖fderiv ℝ ((phaseSymplecticForm N r 0).hamiltonianVectorField
                (kgNormalFormSkew ha0.le ha1 α β)) w‖
              ≤ 3 * kgNFConstDBC r a α β * ‖w‖ ^ 2 := hZ_df w
            _ ≤ 3 * kgNFConstDBC r a α β * (2 * (K_ψ * μ)) ^ 2 := by gcongr
            _ = 12 * kgNFConstDBC r a α β * K_ψ ^ 2 * μ ^ 2 := by ring)
        (mem_closedBall_zero_iff.2 hψ_le_2K) (mem_closedBall_zero_iff.2 hy_s)
      calc _ ≤ 12 * kgNFConstDBC r a α β * K_ψ ^ 2 * μ ^ 2 * ‖y s' - ψa s'‖ := hconv
        _ ≤ 12 * kgNFConstDBC r a α β * K_ψ ^ 2 * μ ^ 2 *
              (dbcLemma41Const r a α β T B_φ * μ ^ 2) := by
            gcongr; exact hy_err s' hs_dom
        _ = 12 * kgNFConstDBC r a α β * K_ψ ^ 2 * dbcLemma41Const r a α β T B_φ * μ ^ 4 := by
            ring
        _ ≤ 12 * kgNFConstDBC r a α β * K_ψ ^ 2 * dbcLemma41Const r a α β T B_φ * μ ^ 3 := by
            gcongr
    have hR_s : ‖(phaseSymplecticForm N r 0).hamiltonianVectorField
          (kgRemainderSkew ha0.le ha1 α β) (y s')‖ ≤
        16 * kgRemConstDBC r a α β * K_ψ ^ 4 * μ ^ 3 := by
      calc _ ≤ kgRemConstDBC r a α β * ‖y s'‖ ^ 4 := hR_bd (y s') (hy_ball s' hs_dom)
        _ ≤ kgRemConstDBC r a α β * (2 * (K_ψ * μ)) ^ 4 := by gcongr
        _ = 16 * kgRemConstDBC r a α β * K_ψ ^ 4 * μ ^ 4 := by ring
        _ ≤ 16 * kgRemConstDBC r a α β * K_ψ ^ 4 * μ ^ 3 := by gcongr
    have hdisp_s : ‖nlsDispErr N hr1 le_rfl ha0.le φ_curve s'‖ ≤
        nlsDispersionConst r a * B_φ * μ ^ 3 := by
      have hde := norm_nlsDispErr_le N hr1 le_rfl ha0.le φ_curve s'
      calc _ ≤ nlsDispersionConst r a * μ ^ 5 * ‖φ_curve (a * μ ^ 2 * s')‖ := hde
        _ ≤ nlsDispersionConst r a * μ ^ 5 * B_φ := by gcongr; exact hφ_bd _ hτ
        _ = nlsDispersionConst r a * B_φ * μ ^ 5 := by ring
        _ ≤ nlsDispersionConst r a * B_φ * μ ^ 3 := by gcongr
    have hZr_s : ‖(phaseSymplecticForm N r 0).hamiltonianVectorField
          (hamZrSkew ha0.le ha1 α β) (ψa s')‖ ≤
        quarticRemDBCConst r 0 a α β * K_ψa ^ 3 * μ ^ 3 := by
      have hcast0 : ∀ {r' : ℝ} (hr' : r' = r) (w : PhaseSpace N r 0),
          ‖phaseCast N r 0 r' 0 w‖ = ‖w‖ := by
        rintro _ rfl w; rw [phaseCast_self]
      have hz := norm_phaseCast_hamiltonianVectorField_hamZrSkew_le N
        (by linarith : 1 / 2 < r - 0) hr2 ha0.le ha1 le_rfl α β (ψa s')
      rw [hcast0 (sub_zero r), Real.rpow_zero, mul_one] at hz
      calc _ ≤ quarticRemDBCConst r 0 a α β * ‖ψa s'‖ ^ 3 := hz
        _ ≤ quarticRemDBCConst r 0 a α β * (K_ψa * μ) ^ 3 := by gcongr
        _ = quarticRemDBCConst r 0 a α β * K_ψa ^ 3 * μ ^ 3 := by ring
    dsimp only [G]
    rw [(isUnitaryGroupGenerator_phaseRotation N r 0 _).norm_map]
    have hsum1 := (norm_add_le _ _).trans (add_le_add hZ_lip hR_s)
    have hsum2 := (norm_add_le _ _).trans (add_le_add hsum1 hdisp_s)
    have hsum3 := (norm_add_le _ _).trans (add_le_add hsum2 hZr_s)
    exact hsum3.trans_eq (by dsimp only [C_int]; ring)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := G) (C := C_int * μ ^ 3)
    (a := 0) (b := t) (fun x hx ↦ hG_bd x (Set.uIoc_subset_uIcc hx))
  have hpow_mul : μ ^ 3 * (T / μ ^ b) = T * μ ^ (3 - b) := by
    rw [Real.rpow_sub hμ_pos, show μ ^ (3 : ℝ) = μ ^ 3 from by norm_cast]; ring
  calc ‖∫ s' in (0 : ℝ)..t, G s'‖ ≤ C_int * μ ^ 3 * |t - 0| := hint
    _ = C_int * (μ ^ 3 * |t|) := by rw [sub_zero]; ring
    _ ≤ C_int * (μ ^ 3 * (T / μ ^ b)) := by gcongr
    _ = (C_int * T) * μ ^ (3 - b) := by rw [hpow_mul]; ring

theorem norm_phaseCast_initialShift_le {N : ℕ} {s r a α β B_φ : ℝ}
    (hs1 : 1 / 2 < s) (hr1 : 1 / 2 < r) (hr2 : r < 5 / 2) (hsr : s < r) (hrs1 : r ≤ s + 1)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hμ1 : latticeSpacing N ≤ 1)
    (φ₀_2 : AnalyticCircleSobolev (r + 2) 0) (hφ₀_bd : ‖φ₀_2‖ ≤ B_φ)
    {y₀ : PhaseSpace N r 0}
    (hy₀_ball : y₀ ∈ Metric.ball (0 : PhaseSpace N r 0) (kgRadiusDBC r a α β))
    (hy₀_norm : ‖y₀‖ ≤ 2 * ((Real.sqrt 2 * restrictConst r * B_φ + 1) * latticeSpacing N))
    (hy₀_eq : kgTransformSkew ha0 ha1 α β y₀ = toRescaledFourier N r 0 a ha0
      (latticeSpacing N • gridEmbed N hr1 le_rfl
        (AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl φ₀_2))) :
    let μ := latticeSpacing N
    let φ₀_r := AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl φ₀_2
    let z₀ : PhaseSpace N r 0 := μ • gridEmbed N hr1 le_rfl φ₀_r
    let K_ψ := Real.sqrt 2 * restrictConst r * B_φ + 1
    let K_ψa := Real.sqrt 2 * restrictConst r * B_φ
    let C_sh := kgShiftConstDBC r a α β * (2 * K_ψ) ^ 2 +
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ)
    let C_init :=
      chi1rDBCConst r (r - s) a * |α| * (2 * K_ψ) ^ 2 +
        kgApproxConstDBC r a α β * (2 * K_ψ) ^ 3 +
        (Real.pi / 2) * (cubicDBCHamConst r * |α|) * C_sh * (2 * K_ψ + K_ψa) +
        a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ)
    ‖phaseCast N r 0 s 0 (y₀ - z₀ +
        (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) z₀)‖ ≤
      C_init * μ ^ (2 + (r - s)) := by
  intro μ φ₀_r z₀ K_ψ K_ψa C_sh C_init
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hB_nn : 0 ≤ B_φ := (norm_nonneg _).trans hφ₀_bd
  have hrc_r := (restrictConst_pos hr1).le
  have hrc_r2 := (restrictConst_pos (by linarith : 1 / 2 < r + 2)).le
  have hcc := (cubicDBCHamConst_pos hr1).le
  have hqc := (quarticHamConst_pos hr1).le
  have hhc := (homologicalConst_pos ha0 ha1).le
  have hchi := chi1rDBCConst_nonneg hr1 (by linarith : 1 / 2 < r - (r - s)) ha0 ha1
  have hShift : 0 ≤ kgShiftConstDBC r a α β := by rw [kgShiftConstDBC_def]; positivity
  have hKap : 0 ≤ kgApproxConstDBC r a α β := by
    rw [kgApproxConstDBC_def]; dsimp only; positivity
  have hKψa_nn : 0 ≤ K_ψa := by dsimp only [K_ψa]; positivity
  have hCsh_nn : 0 ≤ C_sh := by dsimp only [C_sh]; positivity
  have hCinit_nn : 0 ≤ C_init := by dsimp only [C_init]; positivity
  have hz₀_norm : ‖z₀‖ ≤ K_ψa * μ := by
    dsimp only [z₀]
    rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
    have h1 := norm_gridEmbed_le N hr1 le_rfl φ₀_r
    have h2 : ‖φ₀_r‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans hφ₀_bd
    calc μ * ‖gridEmbed N hr1 le_rfl φ₀_r‖
        ≤ μ * (Real.sqrt 2 * restrictConst r * ‖φ₀_r‖) :=
          mul_le_mul_of_nonneg_left h1 hμ_pos.le
      _ ≤ μ * (Real.sqrt 2 * restrictConst r * B_φ) := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hw_sub_z : ‖toRescaledFourier N r 0 a ha0 z₀ - z₀‖ ≤
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ 3 := by
    let z₀_2 : PhaseSpace N (r + 2) 0 := μ • gridEmbed N (by linarith) le_rfl φ₀_2
    have hcast_z₀ : phaseCast N (r + 2) 0 r 0 z₀_2 = z₀ := by
      dsimp only [z₀_2, z₀]; rw [map_smul, phaseCast_gridEmbed]
    have hcast_diff : toRescaledFourier N r 0 a ha0 z₀ - z₀ =
        phaseCast N (r + 2) 0 r 0 (toRescaledFourier N (r + 2) 0 a ha0 z₀_2 - z₀_2) := by
      rw [map_sub, phaseCast_toRescaledFourier, hcast_z₀]
    have hbd := norm_cast_toRescaledFourier_sub_le N ha0 (s := r) (s₁ := 2) zero_le_two le_rfl z₀_2
    have hz₀_2_bd : ‖z₀_2‖ ≤ Real.sqrt 2 * restrictConst (r + 2) * B_φ * μ := by
      dsimp only [z₀_2]
      rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
      calc μ * ‖gridEmbed N (by linarith) le_rfl φ₀_2‖
          ≤ μ * (Real.sqrt 2 * restrictConst (r + 2) * ‖φ₀_2‖) :=
            mul_le_mul_of_nonneg_left (norm_gridEmbed_le N (by linarith) le_rfl φ₀_2) hμ_pos.le
        _ ≤ μ * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) := by gcongr
        _ = Real.sqrt 2 * restrictConst (r + 2) * B_φ * μ := by ring
    rw [hcast_diff]
    calc _ ≤ a * μ ^ (2 : ℝ) * ‖z₀_2‖ := hbd
      _ ≤ a * μ ^ (2 : ℝ) * (Real.sqrt 2 * restrictConst (r + 2) * B_φ * μ) := by gcongr
      _ = a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ 3 := by
            rw [Real.rpow_two]; ring
  have hy_sub_z : ‖y₀ - z₀‖ ≤ C_sh * μ ^ 2 := by
    have hsh := (theorem_3_1_dbc N hr1 hr2 ha0 ha1 le_rfl (by linarith : 1 / 2 < r - 0) α
      β).2.2.2.2.2.2 y₀ hy₀_ball |>.2.2.1
    have hsplit : y₀ - z₀ = -(kgTransformSkew ha0 ha1 α β y₀ - y₀) +
        (toRescaledFourier N r 0 a ha0 z₀ - z₀) := by
      rw [hy₀_eq]; abel
    have h1 : ‖-(kgTransformSkew ha0 ha1 α β y₀ - y₀)‖ ≤
        kgShiftConstDBC r a α β * (2 * K_ψ) ^ 2 * μ ^ 2 := by
      rw [norm_neg, norm_sub_rev]
      calc ‖y₀ - kgTransformSkew ha0 ha1 α β y₀‖ ≤ kgShiftConstDBC r a α β * ‖y₀‖ ^ 2 := hsh
        _ ≤ kgShiftConstDBC r a α β * (2 * (K_ψ * μ)) ^ 2 := by gcongr
        _ = kgShiftConstDBC r a α β * (2 * K_ψ) ^ 2 * μ ^ 2 := by ring
    have hμ32 : μ ^ 3 ≤ μ ^ 2 := by
      calc μ ^ 3 = μ ^ 2 * μ := by ring
        _ ≤ μ ^ 2 * 1 := by gcongr
        _ = μ ^ 2 := mul_one _
    rw [hsplit]
    calc _ ≤ ‖-(kgTransformSkew ha0 ha1 α β y₀ - y₀)‖ +
            ‖toRescaledFourier N r 0 a ha0 z₀ - z₀‖ := norm_add_le _ _
      _ ≤ kgShiftConstDBC r a α β * (2 * K_ψ) ^ 2 * μ ^ 2 +
            a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ 3 := add_le_add h1 hw_sub_z
      _ ≤ kgShiftConstDBC r a α β * (2 * K_ψ) ^ 2 * μ ^ 2 +
            a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ 2 := by gcongr
      _ = C_sh * μ ^ 2 := by dsimp only [C_sh]; ring
  have hsplit : y₀ - z₀ + (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) z₀ =
      -(kgTransformSkew ha0 ha1 α β y₀ -
          (y₀ + (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) y₀)) -
        ((phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) y₀ -
          (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) z₀) +
        (toRescaledFourier N r 0 a ha0 z₀ - z₀) := by
    rw [hy₀_eq]; abel
  have hμ3_le : μ ^ 3 ≤ μ ^ (2 + (r - s)) := by
    rw [← Real.rpow_natCast μ 3]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ1 (by norm_num; linarith)
  have hμ2rs : μ ^ 2 * μ ^ (r - s) = μ ^ (2 + (r - s)) := by
    rw [← Real.rpow_natCast μ 2, ← Real.rpow_add hμ_pos]; norm_cast
  have hp1 : ‖phaseCast N r 0 s 0 (-(kgTransformSkew ha0 ha1 α β y₀ -
        (y₀ + (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) y₀)))‖ ≤
      (chi1rDBCConst r (r - s) a * |α| * (2 * K_ψ) ^ 2 +
        kgApproxConstDBC r a α β * (2 * K_ψ) ^ 3) * μ ^ (2 + (r - s)) := by
    have hT := (theorem_3_1_dbc N hr1 hr2 ha0 ha1 (by linarith : 0 ≤ r - s)
      (by linarith : 1 / 2 < r - (r - s)) α β).2.2.2.2.2.2 y₀ hy₀_ball |>.2.2.2.1
    have hcast_norm : ∀ (u v : ℝ), u = v → ∀ w : PhaseSpace N r 0,
        ‖phaseCast N r 0 u 0 w‖ = ‖phaseCast N r 0 v 0 w‖ := by
      rintro u v rfl w; rfl
    rw [map_neg, norm_neg, hcast_norm s (r - (r - s)) (by ring)]
    calc _ ≤ chi1rDBCConst r (r - s) a * |α| * μ ^ (r - s) * ‖y₀‖ ^ 2 +
            kgApproxConstDBC r a α β * ‖y₀‖ ^ 3 := hT
      _ ≤ chi1rDBCConst r (r - s) a * |α| * μ ^ (r - s) * (2 * (K_ψ * μ)) ^ 2 +
            kgApproxConstDBC r a α β * (2 * (K_ψ * μ)) ^ 3 := by gcongr
      _ = chi1rDBCConst r (r - s) a * |α| * (2 * K_ψ) ^ 2 * (μ ^ 2 * μ ^ (r - s)) +
            kgApproxConstDBC r a α β * (2 * K_ψ) ^ 3 * μ ^ 3 := by ring
      _ ≤ chi1rDBCConst r (r - s) a * |α| * (2 * K_ψ) ^ 2 * μ ^ (2 + (r - s)) +
            kgApproxConstDBC r a α β * (2 * K_ψ) ^ 3 * μ ^ (2 + (r - s)) := by
          rw [hμ2rs]; gcongr
      _ = _ := by ring
  have hp2 : ‖phaseCast N r 0 s 0
        ((phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) y₀ -
          (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) z₀)‖ ≤
      (Real.pi / 2) * (cubicDBCHamConst r * |α|) * C_sh * (2 * K_ψ + K_ψa) * μ ^ (2 + (r - s)) := by
    calc _ ≤ ‖(phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) y₀ -
            (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) z₀‖ :=
          norm_phaseCast_le (by linarith) le_rfl _
      _ ≤ (Real.pi / 2) * (cubicDBCHamConst r * |α|) * ‖y₀ - z₀‖ * (‖y₀‖ + ‖z₀‖) :=
          norm_hamiltonianVectorField_chi10Skew_sub_le hr1 hr2 α y₀ z₀
      _ ≤ (Real.pi / 2) * (cubicDBCHamConst r * |α|) * (C_sh * μ ^ 2) *
            (2 * (K_ψ * μ) + K_ψa * μ) := by gcongr
      _ = ((Real.pi / 2) * (cubicDBCHamConst r * |α|) * C_sh * (2 * K_ψ + K_ψa)) * μ ^ 3 := by
          ring
      _ ≤ ((Real.pi / 2) * (cubicDBCHamConst r * |α|) * C_sh * (2 * K_ψ + K_ψa)) *
            μ ^ (2 + (r - s)) := by gcongr
  have hp3 : ‖phaseCast N r 0 s 0 (toRescaledFourier N r 0 a ha0 z₀ - z₀)‖ ≤
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ (2 + (r - s)) := by
    calc _ ≤ ‖toRescaledFourier N r 0 a ha0 z₀ - z₀‖ := norm_phaseCast_le (by linarith) le_rfl _
      _ ≤ a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ 3 := hw_sub_z
      _ ≤ a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ (2 + (r - s)) := by gcongr
  rw [hsplit, map_add, map_sub]
  have h12 := (norm_sub_le _ _).trans (add_le_add hp1 hp2)
  have h123 := (norm_add_le _ _).trans (add_le_add h12 hp3)
  exact h123.trans_eq (by dsimp only [C_init]; ring)

private lemma norm_laplacianAnalytic_le_self' {t r σ : ℝ} (h : t + 2 ≤ r)
    (u : AnalyticCircleSobolev r σ) : ‖laplacianAnalytic h u‖ ≤ ‖u‖ := by
  refine (AnalyticCircleSobolev.norm_le_of_forall_le (C := 1) fun k ↦ ?_).trans_eq (one_mul _)
  rw [one_mul, coeff_laplacianAnalytic, norm_mul, norm_neg, norm_pow, Complex.norm_intCast]
  have hk2 : |(k : ℝ)| ^ 2 ≤ modeBracket k ^ (2 : ℝ) := by
    rw [Real.rpow_two]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_modeBracket k) 2
  have hmb1 : (1 : ℝ) ≤ modeBracket k := by rw [modeBracket_def]; exact le_max_left 1 _
  have hwt : analyticWeight t σ k * |(k : ℝ)| ^ 2 ≤ analyticWeight r σ k := by
    calc analyticWeight t σ k * |(k : ℝ)| ^ 2
        ≤ analyticWeight t σ k * modeBracket k ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left hk2 (analyticWeight_nonneg t σ k)
      _ = analyticWeight (t + 2) σ k := by
          rw [analyticWeight_def, analyticWeight_def, mul_right_comm,
            ← Real.rpow_add (modeBracket_pos k)]
      _ ≤ analyticWeight r σ k := by
          rw [analyticWeight_def, analyticWeight_def]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hmb1 (by linarith)) (Real.exp_pos _).le
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hwt (norm_nonneg _)

theorem norm_X_chi10Skew_nlsPsiApprox_sub_harmonicFlow_le {N : ℕ} {r a α β T B_φ b : ℝ}
    (hr1 : 1 / 2 < r) (hr2 : r < 5 / 2) (ha0 : 0 < a) (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ)
    (_hb0 : 0 < b) (hb1 : b < 1) (hμ1 : latticeSpacing N ≤ 1)
    (φ_curve : ℝ → AnalyticCircleSobolev (r + 4) 0) (hφ_cont : Continuous φ_curve)
    (hφ_der : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : r + 2 ≤ r + 4) le_rfl
        (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (r + 2) + 2 ≤ r + 4) (φ_curve τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : r + 2 ≤ r + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < r + 4) le_rfl (φ_curve τ))) τ)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ)
    {t : ℝ} (ht_short : |t| ≤ T / latticeSpacing N ^ b) :
    let μ := latticeSpacing N
    let φ_r := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl
      (φ_curve τ)
    let ψa := nlsPsiApprox N hr1 le_rfl a φ_r
    let z₀ : PhaseSpace N r 0 := μ • gridEmbed N hr1 le_rfl (φ_r 0)
    let D_φ : ℝ := (1 / 2 : ℝ) * B_φ +
      |nlsGamma a α β| * ((2 * Real.pi)⁻¹ * mulAnalyticConst (r + 4) (r + 4) ^ 2 * B_φ ^ 3)
    let K_ψa := Real.sqrt 2 * restrictConst r * B_φ
    let C_dr := (Real.pi / 2) * (cubicDBCHamConst r * |α|) *
      (Real.sqrt 2 * restrictConst r * a * D_φ * T) * (2 * K_ψa)
    ‖(phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa t) -
        (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α)
          (harmonicFlow N r 0 t z₀)‖ ≤
      C_dr * μ ^ (3 - b) := by
  intro μ φ_r ψa z₀ D_φ K_ψa C_dr
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hr4 : 1 / 2 < r + 4 := by linarith
  have hμ2_le_b : μ ^ 2 ≤ μ ^ b := by
    rw [← Real.rpow_natCast μ 2]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ1 (by norm_num; linarith)
  have hTb_le : T / μ ^ b ≤ T / μ ^ 2 :=
    div_le_div_of_nonneg_left hT (sq_pos_of_pos hμ_pos) hμ2_le_b
  have ht_dom : t ∈ Set.Icc (-(T / μ ^ 2)) (T / μ ^ 2) := abs_le.1 (ht_short.trans hTb_le)
  have hτ : a * μ ^ 2 * t ∈ Set.Icc (-(a * T)) (a * T) :=
    scaled_time_mem_Icc ha0 hμ_pos
      (show t ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
        convert ht_dom using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
  let inc2_r := AnalyticCircleSobolev.inclusion (t := r) (s := r + 2) (τ := (0 : ℝ)) (σ := 0)
    (by linarith) le_rfl
  let inc_r2 := AnalyticCircleSobolev.inclusion (t := r + 2) (s := r + 4) (τ := (0 : ℝ)) (σ := 0)
    (by linarith) le_rfl
  let dφ_r : ℝ → AnalyticCircleSobolev r 0 := fun τ ↦
    inc2_r (-(Complex.I / 2) • laplacianAnalytic (by linarith : (r + 2) + 2 ≤ r + 4) (φ_curve τ) +
      (Complex.I * (nlsGamma a α β : ℂ)) • inc_r2 (analyticCubic hr4 le_rfl (φ_curve τ)))
  have hdφ_cont : Continuous dφ_r := by
    have hlap := (laplacianAnalytic (t := r + 2) (r := r + 4) (σ := 0)
      (by linarith)).continuous.comp hφ_cont
    have hcub := (continuous_analyticCubic hr4 le_rfl).comp hφ_cont
    exact inc2_r.continuous.comp ((hlap.const_smul (-(Complex.I / 2))).add
      ((inc_r2.continuous.comp hcub).const_smul (Complex.I * (nlsGamma a α β : ℂ))))
  have hD_nn : 0 ≤ D_φ := by
    have := (mulAnalyticConst_pos (r + 4) hr4).le
    dsimp only [D_φ]; positivity
  have hdφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖dφ_r τ‖ ≤ D_φ := fun τ hτ' ↦ by
    have h1 : ‖-(Complex.I / 2) • laplacianAnalytic (by linarith : (r + 2) + 2 ≤ r + 4)
          (φ_curve τ)‖ ≤ (1 / 2 : ℝ) * B_φ := by
      rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left
        ((norm_laplacianAnalytic_le_self' (by linarith) (φ_curve τ)).trans (hφ_bd τ hτ'))
        (by positivity)
    have h2 : ‖(Complex.I * (nlsGamma a α β : ℂ)) • inc_r2
          (analyticCubic hr4 le_rfl (φ_curve τ))‖ ≤
        |nlsGamma a α β| *
          ((2 * Real.pi)⁻¹ * mulAnalyticConst (r + 4) (r + 4) ^ 2 * B_φ ^ 3) := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans ?_
      exact (norm_analyticCubic_le hr4 le_rfl (φ_curve τ)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hφ_bd τ hτ') 3)
          (by positivity))
    exact (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans
      ((norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq rfl))
  have hsub_icc : Set.uIcc 0 (a * μ ^ 2 * t) ⊆ Set.Icc (-(a * T)) (a * T) :=
    Set.uIcc_subset_Icc ⟨neg_nonpos.2 (mul_nonneg ha0.le hT), mul_nonneg ha0.le hT⟩ hτ
  have hder_r : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt φ_r (dφ_r τ) τ := fun τ hτ' ↦ by
    have h1 := (inc2_r.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ (hφ_der τ hτ')
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun τ' ↦ ?_)
    ext k; simp [φ_r, inc2_r]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a * μ ^ 2 * t)
    (fun τ hτ' ↦ hder_r τ (hsub_icc hτ')) (hdφ_cont.intervalIntegrable 0 (a * μ ^ 2 * t))
  have hφ_diff : ‖φ_r (a * μ ^ 2 * t) - φ_r 0‖ ≤ a * D_φ * T * μ ^ (2 - b) := by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := dφ_r) (C := D_φ)
      (a := 0) (b := a * μ ^ 2 * t) fun τ hτ' ↦ hdφ_bd τ (hsub_icc (Set.uIoc_subset_uIcc hτ'))
    rw [hftc, sub_zero, abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg (sq_nonneg μ)] at hint
    have hpow_mul : μ ^ 2 * (T / μ ^ b) = T * μ ^ (2 - b) := by
      rw [Real.rpow_sub hμ_pos, show μ ^ (2 : ℝ) = μ ^ 2 from by norm_cast]; ring
    calc ‖φ_r (a * μ ^ 2 * t) - φ_r 0‖ ≤ D_φ * (a * μ ^ 2 * |t|) := hint
      _ ≤ D_φ * (a * μ ^ 2 * (T / μ ^ b)) := by gcongr
      _ = a * D_φ * (μ ^ 2 * (T / μ ^ b)) := by ring
      _ = a * D_φ * T * μ ^ (2 - b) := by rw [hpow_mul]; ring
  have hrc := (restrictConst_pos hr1).le
  have hψ_diff : ‖ψa t - harmonicFlow N r 0 t z₀‖ ≤
      (Real.sqrt 2 * restrictConst r * a * D_φ * T) * μ ^ (3 - b) := by
    have heq : ψa t - harmonicFlow N r 0 t z₀ =
        harmonicFlow N r 0 t (μ • gridEmbed N hr1 le_rfl (φ_r (a * μ ^ 2 * t) - φ_r 0)) := by
      dsimp only [ψa, z₀, μ]
      rw [nlsPsiApprox_eq_harmonicFlow]
      simp only [map_sub, map_smul, smul_sub]
    have hpow_add : μ * μ ^ (2 - b) = μ ^ (3 - b) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one μ]
      rw [← Real.rpow_add hμ_pos]
      congr 1; ring
    rw [heq, (harmonicFlow N r 0 t).norm_map, norm_smul, Real.norm_of_nonneg hμ_pos.le]
    calc μ * ‖gridEmbed N hr1 le_rfl (φ_r (a * μ ^ 2 * t) - φ_r 0)‖
        ≤ μ * (Real.sqrt 2 * restrictConst r * ‖φ_r (a * μ ^ 2 * t) - φ_r 0‖) :=
          mul_le_mul_of_nonneg_left (norm_gridEmbed_le N hr1 le_rfl _) hμ_pos.le
      _ ≤ μ * (Real.sqrt 2 * restrictConst r * (a * D_φ * T * μ ^ (2 - b))) := by gcongr
      _ = (Real.sqrt 2 * restrictConst r * a * D_φ * T) * (μ * μ ^ (2 - b)) := by ring
      _ = _ := by rw [hpow_add]
  have hψa_bd : ‖ψa t‖ ≤ K_ψa * μ := by
    have h1 := norm_nlsPsiApprox_le N hr1 le_rfl a φ_r t
    have h2 : ‖φ_r (a * μ ^ 2 * t)‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
    calc ‖ψa t‖ ≤ Real.sqrt 2 * restrictConst r * μ * ‖φ_r (a * μ ^ 2 * t)‖ := h1
      _ ≤ Real.sqrt 2 * restrictConst r * μ * B_φ := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hz₀_bd : ‖harmonicFlow N r 0 t z₀‖ ≤ K_ψa * μ := by
    rw [(harmonicFlow N r 0 t).norm_map]
    dsimp only [z₀]; rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
    have h2 : ‖φ_r 0‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans
        (hφ_bd 0 ⟨neg_nonpos.2 (mul_nonneg ha0.le hT), mul_nonneg ha0.le hT⟩)
    calc μ * ‖gridEmbed N hr1 le_rfl (φ_r 0)‖
        ≤ μ * (Real.sqrt 2 * restrictConst r * ‖φ_r 0‖) :=
          mul_le_mul_of_nonneg_left (norm_gridEmbed_le N hr1 le_rfl _) hμ_pos.le
      _ ≤ μ * (Real.sqrt 2 * restrictConst r * B_φ) := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hcc := (cubicDBCHamConst_pos hr1).le
  have hμ_le1 : μ * μ ^ (3 - b) ≤ μ ^ (3 - b) :=
    mul_le_of_le_one_left (Real.rpow_nonneg hμ_pos.le _) hμ1
  calc _ ≤ (Real.pi / 2) * (cubicDBCHamConst r * |α|) * ‖ψa t - harmonicFlow N r 0 t z₀‖ *
          (‖ψa t‖ + ‖harmonicFlow N r 0 t z₀‖) :=
        norm_hamiltonianVectorField_chi10Skew_sub_le hr1 hr2 α _ _
    _ ≤ (Real.pi / 2) * (cubicDBCHamConst r * |α|) *
          ((Real.sqrt 2 * restrictConst r * a * D_φ * T) * μ ^ (3 - b)) *
          (K_ψa * μ + K_ψa * μ) := by gcongr
    _ = C_dr * (μ * μ ^ (3 - b)) := by dsimp only [C_dr]; ring
    _ ≤ C_dr * μ ^ (3 - b) := mul_le_mul_of_nonneg_left hμ_le1 (by dsimp only [C_dr]; positivity)

section PBCShortTimeBounds

/-- Global quadratic Lipschitz bound on `X_{χ₁₀^{PBC}}` in `PhaseSpace N r σ'` for
`1 / 2 < r`, `0 ≤ σ'`:
`‖X_{χ₁₀^{PBC}}(u) - X_{χ₁₀^{PBC}}(v)‖ ≤ (π/2) G₁^{PBC}(r) |α| ‖u - v‖ (‖u‖ + ‖v‖)`. -/
theorem norm_hamiltonianVectorField_chi10PBC_sub_le {N : ℕ} {r σ' : ℝ} (hr1 : 1 / 2 < r)
    (hσ' : 0 ≤ σ') (α : ℝ) (u v : PhaseSpace N r σ') :
    ‖(phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) u -
        (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) v‖ ≤
      (Real.pi / 2) * (cubicPBCHamConst r * |α|) * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  let hH : IsHomogHamClass N r σ' 1 (chi10PBC α) := isHomogHamClass_chi10PBC N r σ' α
  obtain ⟨M, ⟨hMsymm, hM⟩, -⟩ := hH.existsUnique_symmVecField
  let K : ℝ := (Real.pi / 2) * (cubicPBCHamConst r * |α|)
  have hdiag : ∀ w : PhaseSpace N r σ', ‖M (fun _ ↦ w)‖ ≤ K * ‖w‖ ^ 2 := fun w ↦ by
    rw [← hM w]
    have hb := hH.norm_hamiltonianVectorField_le w
    have hK := hamVecNorm_chi10PBC_le N hr1 hσ' α
    refine hb.trans ?_
    simpa only [show (1 + 1 : ℕ) = 2 from rfl] using
      mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  have hdiff : (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) u -
      (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) v =
      M ![u - v, u + v] := by
    rw [hM u, hM v]
    have hsub1 : (![u - v, u + v] : Fin 2 → PhaseSpace N r σ') =
        Function.update ![u - v, u + v] 0 (u - v) := by funext i; fin_cases i <;> rfl
    have h0 : Function.update ![u - v, u + v] 0 u =
        Function.update ![u, u + v] 1 (u + v) := by funext i; fin_cases i <;> rfl
    have h1 : Function.update ![u - v, u + v] 0 v =
        Function.update ![v, u + v] 1 (u + v) := by funext i; fin_cases i <;> rfl
    have huu : Function.update ![u, u + v] 1 u = (fun _ ↦ u) := by
      funext i; fin_cases i <;> rfl
    have huv : Function.update ![u, u + v] 1 v = ![u, v] := by funext i; fin_cases i <;> rfl
    have hvu : Function.update ![v, u + v] 1 u = ![v, u] := by funext i; fin_cases i <;> rfl
    have hvv : Function.update ![v, u + v] 1 v = (fun _ ↦ v) := by
      funext i; fin_cases i <;> rfl
    have hswap : M ![v, u] = M ![u, v] := by
      have hc : (![u, v] : Fin 2 → PhaseSpace N r σ') ∘ Equiv.swap 0 1 = ![v, u] := by
        funext i; fin_cases i <;> rfl
      rw [← hc]; exact hMsymm.apply_comp (Equiv.swap 0 1) ![u, v]
    conv_rhs =>
      rw [hsub1, M.map_update_sub, h0, h1, M.map_update_add, M.map_update_add,
        huu, huv, hvu, hvv, hswap]
    abel
  rw [hdiff]
  have hop := opNorm_symmBilinear_le_of_diag M hMsymm hdiag ![u - v, u + v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hop
  have hK0 : 0 ≤ K := by
    have := (cubicPBCHamConst_pos hr1).le; dsimp only [K]; positivity
  exact hop.trans (mul_le_mul_of_nonneg_left (norm_add_le u v) (mul_nonneg hK0 (norm_nonneg _)))

/-- First-order PBC normal-form + `χ₁₀^{PBC}` correction
`z₁ = μ⁻² (y - ψ^a + X_{χ₁₀^{PBC}}(ψ^a))`. -/
@[expose] def pbcZ1NF {N : ℕ} {s σ' : ℝ} (α : ℝ) (y ψa : ℝ → PhaseSpace N s σ') (t : ℝ) :
    PhaseSpace N s σ' :=
  ((latticeSpacing N ^ 2)⁻¹) • (y t - ψa t +
    (phaseSymplecticForm N s σ').hamiltonianVectorField (chi10PBC α) (ψa t))

theorem pbcZ1NF_def {N : ℕ} {s σ' : ℝ} (α : ℝ) (y ψa : ℝ → PhaseSpace N s σ') (t : ℝ) :
    pbcZ1NF α y ψa t = ((latticeSpacing N ^ 2)⁻¹) • (y t - ψa t +
      (phaseSymplecticForm N s σ').hamiltonianVectorField (chi10PBC α) (ψa t)) := rfl

/-- PBC Duhamel remainder integral bound `≤ (C_int T) μ^{3 - b}` on `|t| ≤ T / μ^b`. -/
theorem norm_duhamel_integral_pbc_le_shortTime {N : ℕ} {r σ' a α β T B_φ b C₁ : ℝ}
    (hr1 : 1 / 2 < r) (hσ' : 0 ≤ σ') (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T)
    (hB_φ : 0 ≤ B_φ) (_hb0 : 0 < b) (hb1 : b < 1) (hC₁ : 0 ≤ C₁) (hμ1 : latticeSpacing N ≤ 1)
    (φ_curve : ℝ → AnalyticCircleSobolev (r + 4) σ') (hφ_cont : Continuous φ_curve)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ)
    (y : ℝ → PhaseSpace N r σ') (ψa : ℝ → PhaseSpace N r σ')
    (hψa_def : ψa = nlsPsiApprox N hr1 hσ' a
      (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl (φ_curve τ)))
    (hy_ball : ∀ s' ∈ Set.Icc (-(T / latticeSpacing N ^ 2)) (T / latticeSpacing N ^ 2),
      y s' ∈ Metric.ball (0 : PhaseSpace N r σ') (kgRadiusPBC r a α β))
    (hy_norm : ∀ s' ∈ Set.Icc (-(T / latticeSpacing N ^ 2)) (T / latticeSpacing N ^ 2),
      ‖y s'‖ ≤ 2 * ((Real.sqrt 2 * restrictConst r * B_φ + 1) * latticeSpacing N))
    (hy_err : ∀ s' ∈ Set.Icc (-(T / latticeSpacing N ^ 2)) (T / latticeSpacing N ^ 2),
      ‖y s' - ψa s'‖ ≤ C₁ * latticeSpacing N ^ 2)
    {t : ℝ} (ht_short : |t| ≤ T / latticeSpacing N ^ b) :
    let μ := latticeSpacing N
    let T_dom := T / μ ^ 2
    let K_ψ := Real.sqrt 2 * restrictConst r * B_φ + 1
    let K_ψa := Real.sqrt 2 * restrictConst r * B_φ
    let C_int :=
      12 * kgNFConstPBC r a α β * K_ψ ^ 2 * C₁ +
        16 * kgRemConstPBC r a α β * K_ψ ^ 4 +
        nlsDispersionConst r a * B_φ +
        quarticRemPBCConst r 0 a α β * K_ψa ^ 3
    t ∈ Set.Icc (-T_dom) T_dom ∧
      ‖∫ s' in (0 : ℝ)..t, phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) (-s')
          ((phaseSymplecticForm N r σ').hamiltonianVectorField
              (kgNormalFormPBC ha0.le ha1 α β) (y s') -
            (phaseSymplecticForm N r σ').hamiltonianVectorField
              (kgNormalFormPBC ha0.le ha1 α β) (ψa s') +
            (phaseSymplecticForm N r σ').hamiltonianVectorField
              (kgRemainderPBC ha0.le ha1 α β) (y s') +
            (nlsDispErr N hr1 hσ' ha0.le φ_curve s' +
              (phaseSymplecticForm N r σ').hamiltonianVectorField
                (hamZrPBC ha0.le ha1 α β) (ψa s')))‖ ≤
        (C_int * T) * μ ^ (3 - b) := by
  intro μ T_dom K_ψ K_ψa C_int
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ2_le_b : μ ^ 2 ≤ μ ^ b := by
    rw [← Real.rpow_natCast μ 2]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ1 (by norm_num; linarith)
  have hTb_le : T / μ ^ b ≤ T_dom :=
    div_le_div_of_nonneg_left hT (sq_pos_of_pos hμ_pos) hμ2_le_b
  have ht_dom : t ∈ Set.Icc (-T_dom) T_dom := by
    have h1 := abs_le.1 (ht_short.trans hTb_le)
    exact ⟨h1.1, h1.2⟩
  refine ⟨ht_dom, ?_⟩
  have hThm := theorem_3_1_pbc N hr1 hσ' ha0.le ha1 le_rfl (by linarith : 1 / 2 < r - 0)
    (by norm_num) α β
  have hZ_cl := hThm.2.1
  have hR_bd : ∀ z ∈ Metric.ball (0 : PhaseSpace N r σ') (kgRadiusPBC r a α β),
      ‖(phaseSymplecticForm N r σ').hamiltonianVectorField
        (kgRemainderPBC ha0.le ha1 α β) z‖ ≤ kgRemConstPBC r a α β * ‖z‖ ^ 4 := fun z hz ↦
    (hThm.2.2.2.2.2.2 z hz).1
  have hZ_bd : ∀ z ∈ Metric.ball (0 : PhaseSpace N r σ') (kgRadiusPBC r a α β),
      ‖(phaseSymplecticForm N r σ').hamiltonianVectorField
        (kgNormalFormPBC ha0.le ha1 α β) z‖ ≤ kgNFConstPBC r a α β * ‖z‖ ^ 3 := fun z hz ↦
    (hThm.2.2.2.2.2.2 z hz).2.1
  obtain ⟨_, hZ_df⟩ := norm_fderiv_hamiltonianVectorField_le_of_ball hZ_cl
    (kgRadiusPBC_pos r a α β) hZ_bd
  have hZ_cd : ContDiff ℝ 1
      ((phaseSymplecticForm N r σ').hamiltonianVectorField (kgNormalFormPBC ha0.le ha1 α β)) :=
    (phaseSymplecticForm N r σ').contDiff_hamiltonianVectorField (hZ_cl.contDiff.of_le (by simp))
  let G : ℝ → PhaseSpace N r σ' := fun s' ↦
    phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) (-s')
      ((phaseSymplecticForm N r σ').hamiltonianVectorField
          (kgNormalFormPBC ha0.le ha1 α β) (y s') -
        (phaseSymplecticForm N r σ').hamiltonianVectorField
          (kgNormalFormPBC ha0.le ha1 α β) (ψa s') +
        (phaseSymplecticForm N r σ').hamiltonianVectorField
          (kgRemainderPBC ha0.le ha1 α β) (y s') +
        (nlsDispErr N hr1 hσ' ha0.le φ_curve s' +
          (phaseSymplecticForm N r σ').hamiltonianVectorField
            (hamZrPBC ha0.le ha1 α β) (ψa s')))
  have hsub : Set.uIcc 0 t ⊆ Set.Icc (-T_dom) T_dom :=
    Set.uIcc_subset_Icc ⟨neg_nonpos.2 (div_nonneg hT (sq_nonneg _)), div_nonneg hT (sq_nonneg _)⟩
      ht_dom
  have hrc := (restrictConst_pos hr1).le
  have hNF_nn : 0 ≤ kgNFConstPBC r a α β := by
    rw [kgNFConstPBC_def, birkhoffNormalFormConst_def]
    have := (homologicalConst_pos ha0.le ha1).le
    have := (cubicPBCHamConst_pos hr1).le
    have := (quarticHamConst_pos hr1).le
    positivity
  have hRem_nn : 0 ≤ kgRemConstPBC r a α β := by
    rw [kgRemConstPBC_def]
    have := (homologicalConst_pos ha0.le ha1).le
    have := (cubicPBCHamConst_pos hr1).le
    have := (quarticHamConst_pos hr1).le
    dsimp only; positivity
  have hDisp_nn : 0 ≤ nlsDispersionConst r a := nlsDispersionConst_nonneg hr1 ha0.le
  have hQzr_nn : 0 ≤ quarticRemPBCConst r 0 a α β :=
    quarticRemPBCConst_nonneg (by linarith) hr1 ha0.le ha1 α β
  have hCint_nn : 0 ≤ C_int := by dsimp only [C_int, K_ψ, K_ψa]; positivity
  have hμ43 : μ ^ 4 ≤ μ ^ 3 := by
    calc μ ^ 4 = μ ^ 3 * μ := by ring
      _ ≤ μ ^ 3 * 1 := by gcongr
      _ = μ ^ 3 := mul_one _
  have hμ53 : μ ^ 5 ≤ μ ^ 3 := by
    have hμ21 : μ ^ 2 ≤ 1 := by nlinarith [hμ_pos.le]
    calc μ ^ 5 = μ ^ 3 * μ ^ 2 := by ring
      _ ≤ μ ^ 3 * 1 := by gcongr
      _ = μ ^ 3 := mul_one _
  have hG_bd : ∀ s' ∈ Set.uIcc 0 t, ‖G s'‖ ≤ C_int * μ ^ 3 := fun s' hs' ↦ by
    have hs_dom : s' ∈ Set.Icc (-T_dom) T_dom := hsub hs'
    have hτ : a * μ ^ 2 * s' ∈ Set.Icc (-(a * T)) (a * T) :=
      scaled_time_mem_Icc ha0 hμ_pos
        (show s' ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
          convert hs_dom using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
    have hψ_bd : ‖ψa s'‖ ≤ K_ψa * μ := by
      rw [hψa_def]
      refine (norm_nlsPsiApprox_le N hr1 hσ' a _ s').trans ?_
      have hinc : ‖AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl
          (φ_curve (a * μ ^ 2 * s'))‖ ≤ B_φ :=
        (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
      calc Real.sqrt 2 * restrictConst r * μ *
            ‖AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl
              (φ_curve (a * μ ^ 2 * s'))‖
          ≤ Real.sqrt 2 * restrictConst r * μ * B_φ := by gcongr
        _ = K_ψa * μ := by dsimp only [K_ψa]; ring
    have hy_s := hy_norm s' hs_dom
    have hψ_le_2K : ‖ψa s'‖ ≤ 2 * (K_ψ * μ) := by
      have hK_nn : 0 ≤ K_ψ := by dsimp only [K_ψ]; positivity
      have hKK : K_ψa ≤ K_ψ := by dsimp only [K_ψ, K_ψa]; linarith
      calc ‖ψa s'‖ ≤ K_ψa * μ := hψ_bd
        _ ≤ K_ψ * μ := mul_le_mul_of_nonneg_right hKK hμ_pos.le
        _ ≤ 2 * (K_ψ * μ) := by linarith [mul_nonneg hK_nn hμ_pos.le]
    have hZ_lip : ‖(phaseSymplecticForm N r σ').hamiltonianVectorField
          (kgNormalFormPBC ha0.le ha1 α β) (y s') -
        (phaseSymplecticForm N r σ').hamiltonianVectorField
          (kgNormalFormPBC ha0.le ha1 α β) (ψa s')‖ ≤
        12 * kgNFConstPBC r a α β * K_ψ ^ 2 * C₁ * μ ^ 3 := by
      have hcb := convex_closedBall (0 : PhaseSpace N r σ') (2 * (K_ψ * μ))
      have hconv := hcb.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ hZ_cd.differentiable (by simp) w)
        (fun w hw ↦ by
          rw [mem_closedBall_zero_iff] at hw
          calc ‖fderiv ℝ ((phaseSymplecticForm N r σ').hamiltonianVectorField
                (kgNormalFormPBC ha0.le ha1 α β)) w‖
              ≤ 3 * kgNFConstPBC r a α β * ‖w‖ ^ 2 := hZ_df w
            _ ≤ 3 * kgNFConstPBC r a α β * (2 * (K_ψ * μ)) ^ 2 := by gcongr
            _ = 12 * kgNFConstPBC r a α β * K_ψ ^ 2 * μ ^ 2 := by ring)
        (mem_closedBall_zero_iff.2 hψ_le_2K) (mem_closedBall_zero_iff.2 hy_s)
      calc _ ≤ 12 * kgNFConstPBC r a α β * K_ψ ^ 2 * μ ^ 2 * ‖y s' - ψa s'‖ := hconv
        _ ≤ 12 * kgNFConstPBC r a α β * K_ψ ^ 2 * μ ^ 2 * (C₁ * μ ^ 2) := by
            gcongr; exact hy_err s' hs_dom
        _ = 12 * kgNFConstPBC r a α β * K_ψ ^ 2 * C₁ * μ ^ 4 := by ring
        _ ≤ 12 * kgNFConstPBC r a α β * K_ψ ^ 2 * C₁ * μ ^ 3 := by gcongr
    have hR_s : ‖(phaseSymplecticForm N r σ').hamiltonianVectorField
          (kgRemainderPBC ha0.le ha1 α β) (y s')‖ ≤
        16 * kgRemConstPBC r a α β * K_ψ ^ 4 * μ ^ 3 := by
      calc _ ≤ kgRemConstPBC r a α β * ‖y s'‖ ^ 4 := hR_bd (y s') (hy_ball s' hs_dom)
        _ ≤ kgRemConstPBC r a α β * (2 * (K_ψ * μ)) ^ 4 := by gcongr
        _ = 16 * kgRemConstPBC r a α β * K_ψ ^ 4 * μ ^ 4 := by ring
        _ ≤ 16 * kgRemConstPBC r a α β * K_ψ ^ 4 * μ ^ 3 := by gcongr
    have hdisp_s : ‖nlsDispErr N hr1 hσ' ha0.le φ_curve s'‖ ≤
        nlsDispersionConst r a * B_φ * μ ^ 3 := by
      have hde := norm_nlsDispErr_le N hr1 hσ' ha0.le φ_curve s'
      calc _ ≤ nlsDispersionConst r a * μ ^ 5 * ‖φ_curve (a * μ ^ 2 * s')‖ := hde
        _ ≤ nlsDispersionConst r a * μ ^ 5 * B_φ := by gcongr; exact hφ_bd _ hτ
        _ = nlsDispersionConst r a * B_φ * μ ^ 5 := by ring
        _ ≤ nlsDispersionConst r a * B_φ * μ ^ 3 := by gcongr
    have hZr_s : ‖(phaseSymplecticForm N r σ').hamiltonianVectorField
          (hamZrPBC ha0.le ha1 α β) (ψa s')‖ ≤
        quarticRemPBCConst r 0 a α β * K_ψa ^ 3 * μ ^ 3 := by
      have hcast0 : ∀ {r' : ℝ} (hr' : r' = r) (w : PhaseSpace N r σ'),
          ‖phaseCast N r σ' r' σ' w‖ = ‖w‖ := by
        rintro _ rfl w; rw [phaseCast_self]
      have hz := norm_phaseCast_hamiltonianVectorField_hamZrPBC_le N
        (by linarith : 1 / 2 < r - 0) hσ' ha0.le ha1 le_rfl (by norm_num) α β (ψa s')
      rw [hcast0 (sub_zero r), Real.rpow_zero, mul_one] at hz
      calc _ ≤ quarticRemPBCConst r 0 a α β * ‖ψa s'‖ ^ 3 := hz
        _ ≤ quarticRemPBCConst r 0 a α β * (K_ψa * μ) ^ 3 := by gcongr
        _ = quarticRemPBCConst r 0 a α β * K_ψa ^ 3 * μ ^ 3 := by ring
    dsimp only [G]
    rw [(isUnitaryGroupGenerator_phaseRotation N r σ' _).norm_map]
    have hsum1 := (norm_add_le _ _).trans (add_le_add hZ_lip hR_s)
    have hsum2 := (norm_add_le _ _).trans (add_le_add hdisp_s hZr_s)
    exact ((norm_add_le _ _).trans (add_le_add hsum1 hsum2)).trans_eq (by dsimp only [C_int]; ring)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := G) (C := C_int * μ ^ 3)
    (a := 0) (b := t) (fun x hx ↦ hG_bd x (Set.uIoc_subset_uIcc hx))
  have hpow_mul : μ ^ 3 * (T / μ ^ b) = T * μ ^ (3 - b) := by
    rw [Real.rpow_sub hμ_pos, show μ ^ (3 : ℝ) = μ ^ 3 from by norm_cast]; ring
  calc ‖∫ s' in (0 : ℝ)..t, G s'‖ ≤ C_int * μ ^ 3 * |t - 0| := hint
    _ = C_int * (μ ^ 3 * |t|) := by rw [sub_zero]; ring
    _ ≤ C_int * (μ ^ 3 * (T / μ ^ b)) := by gcongr
    _ = (C_int * T) * μ ^ (3 - b) := by rw [hpow_mul]; ring

theorem norm_phaseCast_initialShift_pbc_le {N : ℕ} {s r σ' a α β B_φ : ℝ}
    (hs1 : 1 / 2 < s) (hr1 : 1 / 2 < r) (hsr : s < r) (hrs1 : r ≤ s + 1) (hσ' : 0 ≤ σ')
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hμ1 : latticeSpacing N ≤ 1)
    (φ₀_2 : AnalyticCircleSobolev (r + 2) σ') (hφ₀_bd : ‖φ₀_2‖ ≤ B_φ)
    {y₀ : PhaseSpace N r σ'}
    (hy₀_ball : y₀ ∈ Metric.ball (0 : PhaseSpace N r σ') (kgRadiusPBC r a α β))
    (hy₀_norm : ‖y₀‖ ≤ 2 * ((Real.sqrt 2 * restrictConst r * B_φ + 1) * latticeSpacing N))
    (hy₀_eq : kgTransformPBC ha0 ha1 α β y₀ = toRescaledFourier N r σ' a ha0
      (latticeSpacing N • gridEmbed N hr1 hσ'
        (AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl φ₀_2))) :
    let μ := latticeSpacing N
    let φ₀_r := AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl φ₀_2
    let z₀ : PhaseSpace N r σ' := μ • gridEmbed N hr1 hσ' φ₀_r
    let K_ψ := Real.sqrt 2 * restrictConst r * B_φ + 1
    let K_ψa := Real.sqrt 2 * restrictConst r * B_φ
    let C_sh := kgShiftConstPBC r a α β * (2 * K_ψ) ^ 2 +
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ)
    let C_init :=
      chi1rPBCConst r (r - s) a * |α| * (2 * K_ψ) ^ 2 +
        kgApproxConstPBC r a α β * (2 * K_ψ) ^ 3 +
        (Real.pi / 2) * (cubicPBCHamConst r * |α|) * C_sh * (2 * K_ψ + K_ψa) +
        a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ)
    ‖phaseCast N r σ' s σ' (y₀ - z₀ +
        (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) z₀)‖ ≤
      C_init * μ ^ (2 + (r - s)) := by
  intro μ φ₀_r z₀ K_ψ K_ψa C_sh C_init
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hB_nn : 0 ≤ B_φ := (norm_nonneg _).trans hφ₀_bd
  have hrc_r := (restrictConst_pos hr1).le
  have hrc_r2 := (restrictConst_pos (by linarith : 1 / 2 < r + 2)).le
  have hcp := (cubicPBCHamConst_pos hr1).le
  have hqc := (quarticHamConst_pos hr1).le
  have hhc := (homologicalConst_pos ha0 ha1).le
  have hchi := chi1rPBCConst_nonneg hr1 (by linarith : 1 / 2 < r - (r - s)) ha0 ha1
  have hShift : 0 ≤ kgShiftConstPBC r a α β := by rw [kgShiftConstPBC_def]; positivity
  have hKap : 0 ≤ kgApproxConstPBC r a α β := by
    rw [kgApproxConstPBC_def]; dsimp only; positivity
  have hKψa_nn : 0 ≤ K_ψa := by dsimp only [K_ψa]; positivity
  have hCsh_nn : 0 ≤ C_sh := by dsimp only [C_sh]; positivity
  have hCinit_nn : 0 ≤ C_init := by dsimp only [C_init]; positivity
  have hz₀_norm : ‖z₀‖ ≤ K_ψa * μ := by
    dsimp only [z₀]
    rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
    have h1 := norm_gridEmbed_le N hr1 hσ' φ₀_r
    have h2 : ‖φ₀_r‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans hφ₀_bd
    calc μ * ‖gridEmbed N hr1 hσ' φ₀_r‖
        ≤ μ * (Real.sqrt 2 * restrictConst r * ‖φ₀_r‖) :=
          mul_le_mul_of_nonneg_left h1 hμ_pos.le
      _ ≤ μ * (Real.sqrt 2 * restrictConst r * B_φ) := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hw_sub_z : ‖toRescaledFourier N r σ' a ha0 z₀ - z₀‖ ≤
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ 3 := by
    let z₀_2 : PhaseSpace N (r + 2) σ' := μ • gridEmbed N (by linarith) hσ' φ₀_2
    have hcast_z₀ : phaseCast N (r + 2) σ' r σ' z₀_2 = z₀ := by
      dsimp only [z₀_2, z₀]; rw [map_smul, phaseCast_gridEmbed]
    have hcast_diff : toRescaledFourier N r σ' a ha0 z₀ - z₀ =
        phaseCast N (r + 2) σ' r σ' (toRescaledFourier N (r + 2) σ' a ha0 z₀_2 - z₀_2) := by
      rw [map_sub, phaseCast_toRescaledFourier, hcast_z₀]
    have hbd := norm_cast_toRescaledFourier_sub_le N ha0 (s := r) (σ := σ') (s₁ := 2) zero_le_two
      le_rfl z₀_2
    have hz₀_2_bd : ‖z₀_2‖ ≤ Real.sqrt 2 * restrictConst (r + 2) * B_φ * μ := by
      dsimp only [z₀_2]
      rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
      calc μ * ‖gridEmbed N (by linarith) hσ' φ₀_2‖
          ≤ μ * (Real.sqrt 2 * restrictConst (r + 2) * ‖φ₀_2‖) :=
            mul_le_mul_of_nonneg_left (norm_gridEmbed_le N (by linarith) hσ' φ₀_2) hμ_pos.le
        _ ≤ μ * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) := by gcongr
        _ = Real.sqrt 2 * restrictConst (r + 2) * B_φ * μ := by ring
    rw [hcast_diff]
    calc _ ≤ a * μ ^ (2 : ℝ) * ‖z₀_2‖ := hbd
      _ ≤ a * μ ^ (2 : ℝ) * (Real.sqrt 2 * restrictConst (r + 2) * B_φ * μ) := by gcongr
      _ = a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ 3 := by
            rw [Real.rpow_two]; ring
  have hy_sub_z : ‖y₀ - z₀‖ ≤ C_sh * μ ^ 2 := by
    have hsh := (theorem_3_1_pbc N hr1 hσ' ha0 ha1 le_rfl (by linarith : 1 / 2 < r - 0)
      (by norm_num) α β).2.2.2.2.2.2 y₀ hy₀_ball |>.2.2.1
    have hsplit : y₀ - z₀ = -(kgTransformPBC ha0 ha1 α β y₀ - y₀) +
        (toRescaledFourier N r σ' a ha0 z₀ - z₀) := by
      rw [hy₀_eq]; abel
    have h1 : ‖-(kgTransformPBC ha0 ha1 α β y₀ - y₀)‖ ≤
        kgShiftConstPBC r a α β * (2 * K_ψ) ^ 2 * μ ^ 2 := by
      rw [norm_neg, norm_sub_rev]
      calc ‖y₀ - kgTransformPBC ha0 ha1 α β y₀‖ ≤ kgShiftConstPBC r a α β * ‖y₀‖ ^ 2 := hsh
        _ ≤ kgShiftConstPBC r a α β * (2 * (K_ψ * μ)) ^ 2 := by gcongr
        _ = kgShiftConstPBC r a α β * (2 * K_ψ) ^ 2 * μ ^ 2 := by ring
    have hμ32 : μ ^ 3 ≤ μ ^ 2 := by
      calc μ ^ 3 = μ ^ 2 * μ := by ring
        _ ≤ μ ^ 2 * 1 := by gcongr
        _ = μ ^ 2 := mul_one _
    rw [hsplit]
    calc _ ≤ ‖-(kgTransformPBC ha0 ha1 α β y₀ - y₀)‖ +
            ‖toRescaledFourier N r σ' a ha0 z₀ - z₀‖ := norm_add_le _ _
      _ ≤ kgShiftConstPBC r a α β * (2 * K_ψ) ^ 2 * μ ^ 2 +
            a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ 3 := add_le_add h1 hw_sub_z
      _ ≤ kgShiftConstPBC r a α β * (2 * K_ψ) ^ 2 * μ ^ 2 +
            a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ 2 := by gcongr
      _ = C_sh * μ ^ 2 := by dsimp only [C_sh]; ring
  have hsplit : y₀ - z₀ + (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) z₀ =
      -(kgTransformPBC ha0 ha1 α β y₀ -
          (y₀ + (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) y₀)) -
        ((phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) y₀ -
          (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) z₀) +
        (toRescaledFourier N r σ' a ha0 z₀ - z₀) := by
    rw [hy₀_eq]; abel
  have hμ3_le : μ ^ 3 ≤ μ ^ (2 + (r - s)) := by
    rw [← Real.rpow_natCast μ 3]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ1 (by norm_num; linarith)
  have hμ2rs : μ ^ 2 * μ ^ (r - s) = μ ^ (2 + (r - s)) := by
    rw [← Real.rpow_natCast μ 2, ← Real.rpow_add hμ_pos]; norm_cast
  have hp1 : ‖phaseCast N r σ' s σ' (-(kgTransformPBC ha0 ha1 α β y₀ -
        (y₀ + (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) y₀)))‖ ≤
      (chi1rPBCConst r (r - s) a * |α| * (2 * K_ψ) ^ 2 +
        kgApproxConstPBC r a α β * (2 * K_ψ) ^ 3) * μ ^ (2 + (r - s)) := by
    have hT := (theorem_3_1_pbc N hr1 hσ' ha0 ha1 (by linarith : 0 ≤ r - s)
      (by linarith : 1 / 2 < r - (r - s)) (by linarith : r - s ≤ 2) α β).2.2.2.2.2.2 y₀
      hy₀_ball |>.2.2.2.1
    have hcast_norm : ∀ (u v : ℝ), u = v → ∀ w : PhaseSpace N r σ',
        ‖phaseCast N r σ' u σ' w‖ = ‖phaseCast N r σ' v σ' w‖ := by
      rintro u v rfl w; rfl
    rw [map_neg, norm_neg, hcast_norm s (r - (r - s)) (by ring)]
    calc _ ≤ chi1rPBCConst r (r - s) a * |α| * μ ^ (r - s) * ‖y₀‖ ^ 2 +
            kgApproxConstPBC r a α β * ‖y₀‖ ^ 3 := hT
      _ ≤ chi1rPBCConst r (r - s) a * |α| * μ ^ (r - s) * (2 * (K_ψ * μ)) ^ 2 +
            kgApproxConstPBC r a α β * (2 * (K_ψ * μ)) ^ 3 := by gcongr
      _ = chi1rPBCConst r (r - s) a * |α| * (2 * K_ψ) ^ 2 * (μ ^ 2 * μ ^ (r - s)) +
            kgApproxConstPBC r a α β * (2 * K_ψ) ^ 3 * μ ^ 3 := by ring
      _ ≤ chi1rPBCConst r (r - s) a * |α| * (2 * K_ψ) ^ 2 * μ ^ (2 + (r - s)) +
            kgApproxConstPBC r a α β * (2 * K_ψ) ^ 3 * μ ^ (2 + (r - s)) := by
          rw [hμ2rs]; gcongr
      _ = _ := by ring
  have hp2 : ‖phaseCast N r σ' s σ'
        ((phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) y₀ -
          (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) z₀)‖ ≤
      (Real.pi / 2) * (cubicPBCHamConst r * |α|) * C_sh * (2 * K_ψ + K_ψa) *
        μ ^ (2 + (r - s)) := by
    calc _ ≤ ‖(phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) y₀ -
            (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) z₀‖ :=
          norm_phaseCast_le (by linarith) le_rfl _
      _ ≤ (Real.pi / 2) * (cubicPBCHamConst r * |α|) * ‖y₀ - z₀‖ * (‖y₀‖ + ‖z₀‖) :=
          norm_hamiltonianVectorField_chi10PBC_sub_le hr1 hσ' α y₀ z₀
      _ ≤ (Real.pi / 2) * (cubicPBCHamConst r * |α|) * (C_sh * μ ^ 2) *
            (2 * (K_ψ * μ) + K_ψa * μ) := by gcongr
      _ = ((Real.pi / 2) * (cubicPBCHamConst r * |α|) * C_sh * (2 * K_ψ + K_ψa)) * μ ^ 3 := by
          ring
      _ ≤ ((Real.pi / 2) * (cubicPBCHamConst r * |α|) * C_sh * (2 * K_ψ + K_ψa)) *
            μ ^ (2 + (r - s)) := by gcongr
  have hp3 : ‖phaseCast N r σ' s σ' (toRescaledFourier N r σ' a ha0 z₀ - z₀)‖ ≤
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ (2 + (r - s)) := by
    calc _ ≤ ‖toRescaledFourier N r σ' a ha0 z₀ - z₀‖ := norm_phaseCast_le (by linarith) le_rfl _
      _ ≤ a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ 3 := hw_sub_z
      _ ≤ a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ (2 + (r - s)) := by gcongr
  rw [hsplit, map_add, map_sub]
  have h12 := (norm_sub_le _ _).trans (add_le_add hp1 hp2)
  have h123 := (norm_add_le _ _).trans (add_le_add h12 hp3)
  exact h123.trans_eq (by dsimp only [C_init]; ring)

theorem norm_X_chi10PBC_nlsPsiApprox_sub_harmonicFlow_le {N : ℕ} {r σ' a α β T B_φ b : ℝ}
    (hr1 : 1 / 2 < r) (hσ' : 0 ≤ σ') (ha0 : 0 < a) (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ)
    (_hb0 : 0 < b) (hb1 : b < 1) (hμ1 : latticeSpacing N ≤ 1)
    (φ_curve : ℝ → AnalyticCircleSobolev (r + 4) σ') (hφ_cont : Continuous φ_curve)
    (hφ_der : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : r + 2 ≤ r + 4) le_rfl
        (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (r + 2) + 2 ≤ r + 4) (φ_curve τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : r + 2 ≤ r + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < r + 4) hσ' (φ_curve τ))) τ)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ)
    {t : ℝ} (ht_short : |t| ≤ T / latticeSpacing N ^ b) :
    let μ := latticeSpacing N
    let φ_r := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl
      (φ_curve τ)
    let ψa := nlsPsiApprox N hr1 hσ' a φ_r
    let z₀ : PhaseSpace N r σ' := μ • gridEmbed N hr1 hσ' (φ_r 0)
    let D_φ : ℝ := (1 / 2 : ℝ) * B_φ +
      |nlsGamma a α β| * ((2 * Real.pi)⁻¹ * mulAnalyticConst (r + 4) (r + 4) ^ 2 * B_φ ^ 3)
    let K_ψa := Real.sqrt 2 * restrictConst r * B_φ
    let C_dr := (Real.pi / 2) * (cubicPBCHamConst r * |α|) *
      (Real.sqrt 2 * restrictConst r * a * D_φ * T) * (2 * K_ψa)
    ‖(phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (ψa t) -
        (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α)
          (harmonicFlow N r σ' t z₀)‖ ≤
      C_dr * μ ^ (3 - b) := by
  intro μ φ_r ψa z₀ D_φ K_ψa C_dr
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hr4 : 1 / 2 < r + 4 := by linarith
  have hμ2_le_b : μ ^ 2 ≤ μ ^ b := by
    rw [← Real.rpow_natCast μ 2]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ1 (by norm_num; linarith)
  have hTb_le : T / μ ^ b ≤ T / μ ^ 2 :=
    div_le_div_of_nonneg_left hT (sq_pos_of_pos hμ_pos) hμ2_le_b
  have ht_dom : t ∈ Set.Icc (-(T / μ ^ 2)) (T / μ ^ 2) := abs_le.1 (ht_short.trans hTb_le)
  have hτ : a * μ ^ 2 * t ∈ Set.Icc (-(a * T)) (a * T) :=
    scaled_time_mem_Icc ha0 hμ_pos
      (show t ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
        convert ht_dom using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
  let inc2_r := AnalyticCircleSobolev.inclusion (t := r) (s := r + 2) (τ := σ') (σ := σ')
    (by linarith) le_rfl
  let inc_r2 := AnalyticCircleSobolev.inclusion (t := r + 2) (s := r + 4) (τ := σ') (σ := σ')
    (by linarith) le_rfl
  let dφ_r : ℝ → AnalyticCircleSobolev r σ' := fun τ ↦
    inc2_r (-(Complex.I / 2) • laplacianAnalytic (by linarith : (r + 2) + 2 ≤ r + 4) (φ_curve τ) +
      (Complex.I * (nlsGamma a α β : ℂ)) • inc_r2 (analyticCubic hr4 hσ' (φ_curve τ)))
  have hdφ_cont : Continuous dφ_r := by
    have hlap := (laplacianAnalytic (t := r + 2) (r := r + 4) (σ := σ')
      (by linarith)).continuous.comp hφ_cont
    have hcub := (continuous_analyticCubic hr4 hσ').comp hφ_cont
    exact inc2_r.continuous.comp ((hlap.const_smul (-(Complex.I / 2))).add
      ((inc_r2.continuous.comp hcub).const_smul (Complex.I * (nlsGamma a α β : ℂ))))
  have hD_nn : 0 ≤ D_φ := by
    have := (mulAnalyticConst_pos (r + 4) hr4).le
    dsimp only [D_φ]; positivity
  have hdφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖dφ_r τ‖ ≤ D_φ := fun τ hτ' ↦ by
    have h1 : ‖-(Complex.I / 2) • laplacianAnalytic (by linarith : (r + 2) + 2 ≤ r + 4)
          (φ_curve τ)‖ ≤ (1 / 2 : ℝ) * B_φ := by
      rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left
        ((norm_laplacianAnalytic_le_self' (by linarith) (φ_curve τ)).trans (hφ_bd τ hτ'))
        (by positivity)
    have h2 : ‖(Complex.I * (nlsGamma a α β : ℂ)) • inc_r2
          (analyticCubic hr4 hσ' (φ_curve τ))‖ ≤
        |nlsGamma a α β| *
          ((2 * Real.pi)⁻¹ * mulAnalyticConst (r + 4) (r + 4) ^ 2 * B_φ ^ 3) := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans ?_
      exact (norm_analyticCubic_le hr4 hσ' (φ_curve τ)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hφ_bd τ hτ') 3)
          (by positivity))
    exact (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans
      ((norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq rfl))
  have hsub_icc : Set.uIcc 0 (a * μ ^ 2 * t) ⊆ Set.Icc (-(a * T)) (a * T) :=
    Set.uIcc_subset_Icc ⟨neg_nonpos.2 (mul_nonneg ha0.le hT), mul_nonneg ha0.le hT⟩ hτ
  have hder_r : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt φ_r (dφ_r τ) τ := fun τ hτ' ↦ by
    have h1 := (inc2_r.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ (hφ_der τ hτ')
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun τ' ↦ ?_)
    ext k; simp [φ_r, inc2_r]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a * μ ^ 2 * t)
    (fun τ hτ' ↦ hder_r τ (hsub_icc hτ')) (hdφ_cont.intervalIntegrable 0 (a * μ ^ 2 * t))
  have hφ_diff : ‖φ_r (a * μ ^ 2 * t) - φ_r 0‖ ≤ a * D_φ * T * μ ^ (2 - b) := by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := dφ_r) (C := D_φ)
      (a := 0) (b := a * μ ^ 2 * t) fun τ hτ' ↦ hdφ_bd τ (hsub_icc (Set.uIoc_subset_uIcc hτ'))
    rw [hftc, sub_zero, abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg (sq_nonneg μ)] at hint
    have hpow_mul : μ ^ 2 * (T / μ ^ b) = T * μ ^ (2 - b) := by
      rw [Real.rpow_sub hμ_pos, show μ ^ (2 : ℝ) = μ ^ 2 from by norm_cast]; ring
    calc ‖φ_r (a * μ ^ 2 * t) - φ_r 0‖ ≤ D_φ * (a * μ ^ 2 * |t|) := hint
      _ ≤ D_φ * (a * μ ^ 2 * (T / μ ^ b)) := by gcongr
      _ = a * D_φ * (μ ^ 2 * (T / μ ^ b)) := by ring
      _ = a * D_φ * T * μ ^ (2 - b) := by rw [hpow_mul]; ring
  have hrc := (restrictConst_pos hr1).le
  have hψ_diff : ‖ψa t - harmonicFlow N r σ' t z₀‖ ≤
      (Real.sqrt 2 * restrictConst r * a * D_φ * T) * μ ^ (3 - b) := by
    have heq : ψa t - harmonicFlow N r σ' t z₀ =
        harmonicFlow N r σ' t (μ • gridEmbed N hr1 hσ' (φ_r (a * μ ^ 2 * t) - φ_r 0)) := by
      dsimp only [ψa, z₀, μ]
      rw [nlsPsiApprox_eq_harmonicFlow]
      simp only [map_sub, map_smul, smul_sub]
    have hpow_add : μ * μ ^ (2 - b) = μ ^ (3 - b) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one μ]
      rw [← Real.rpow_add hμ_pos]
      congr 1; ring
    rw [heq, (harmonicFlow N r σ' t).norm_map, norm_smul, Real.norm_of_nonneg hμ_pos.le]
    calc μ * ‖gridEmbed N hr1 hσ' (φ_r (a * μ ^ 2 * t) - φ_r 0)‖
        ≤ μ * (Real.sqrt 2 * restrictConst r * ‖φ_r (a * μ ^ 2 * t) - φ_r 0‖) :=
          mul_le_mul_of_nonneg_left (norm_gridEmbed_le N hr1 hσ' _) hμ_pos.le
      _ ≤ μ * (Real.sqrt 2 * restrictConst r * (a * D_φ * T * μ ^ (2 - b))) := by gcongr
      _ = (Real.sqrt 2 * restrictConst r * a * D_φ * T) * (μ * μ ^ (2 - b)) := by ring
      _ = _ := by rw [hpow_add]
  have hψa_bd : ‖ψa t‖ ≤ K_ψa * μ := by
    have h1 := norm_nlsPsiApprox_le N hr1 hσ' a φ_r t
    have h2 : ‖φ_r (a * μ ^ 2 * t)‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
    calc ‖ψa t‖ ≤ Real.sqrt 2 * restrictConst r * μ * ‖φ_r (a * μ ^ 2 * t)‖ := h1
      _ ≤ Real.sqrt 2 * restrictConst r * μ * B_φ := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hz₀_bd : ‖harmonicFlow N r σ' t z₀‖ ≤ K_ψa * μ := by
    rw [(harmonicFlow N r σ' t).norm_map]
    dsimp only [z₀]; rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
    have h2 : ‖φ_r 0‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans
        (hφ_bd 0 ⟨neg_nonpos.2 (mul_nonneg ha0.le hT), mul_nonneg ha0.le hT⟩)
    calc μ * ‖gridEmbed N hr1 hσ' (φ_r 0)‖
        ≤ μ * (Real.sqrt 2 * restrictConst r * ‖φ_r 0‖) :=
          mul_le_mul_of_nonneg_left (norm_gridEmbed_le N hr1 hσ' _) hμ_pos.le
      _ ≤ μ * (Real.sqrt 2 * restrictConst r * B_φ) := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hcp := (cubicPBCHamConst_pos hr1).le
  have hμ_le1 : μ * μ ^ (3 - b) ≤ μ ^ (3 - b) :=
    mul_le_of_le_one_left (Real.rpow_nonneg hμ_pos.le _) hμ1
  calc _ ≤ (Real.pi / 2) * (cubicPBCHamConst r * |α|) * ‖ψa t - harmonicFlow N r σ' t z₀‖ *
          (‖ψa t‖ + ‖harmonicFlow N r σ' t z₀‖) :=
        norm_hamiltonianVectorField_chi10PBC_sub_le hr1 hσ' α _ _
    _ ≤ (Real.pi / 2) * (cubicPBCHamConst r * |α|) *
          ((Real.sqrt 2 * restrictConst r * a * D_φ * T) * μ ^ (3 - b)) *
          (K_ψa * μ + K_ψa * μ) := by gcongr
    _ = C_dr * (μ * μ ^ (3 - b)) := by dsimp only [C_dr]; ring
    _ ≤ C_dr * μ ^ (3 - b) := mul_le_mul_of_nonneg_left hμ_le1 (by dsimp only [C_dr]; positivity)

private lemma norm_fromRescaled_nlsPsiApprox_pbc_sub_le (N : ℕ) {s σ' a B_φ : ℝ}
    (hs : 1 / 2 < s) (hσ' : 0 ≤ σ') (ha0 : 0 ≤ a)
    (φ_2 : ℝ → AnalyticCircleSobolev (s + 2) σ') {t : ℝ}
    (hbd : ‖φ_2 (a * latticeSpacing N ^ 2 * t)‖ ≤ B_φ) :
    let μ := latticeSpacing N
    let ψa : ℝ → PhaseSpace N s σ' := nlsPsiApprox N hs hσ' a
      (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl (φ_2 τ))
    ‖fromRescaledFourier N s σ' a ha0 (ψa t) - ψa t‖ ≤
      a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * μ ^ 3 := by
  intro μ ψa
  have hs2 : 1 / 2 < s + 2 := by linarith
  let ψa2 : ℝ → PhaseSpace N (s + 2) σ' := nlsPsiApprox N hs2 hσ' a φ_2
  have hcast : phaseCast N (s + 2) σ' s σ' (ψa2 t) = ψa t :=
    phaseCast_nlsPsiApprox N hs hσ' (by linarith : s ≤ s + 2) le_rfl a φ_2 t
  have hcast_diff : fromRescaledFourier N s σ' a ha0 (ψa t) - ψa t =
      phaseCast N (s + 2) σ' s σ'
        (fromRescaledFourier N (s + 2) σ' a ha0 (ψa2 t) - ψa2 t) := by
    rw [map_sub, phaseCast_fromRescaledFourier, hcast]
  have hres := norm_cast_fromRescaledFourier_sub_le N ha0 (s := s) (s₁ := 2) zero_le_two le_rfl
    (ψa2 t)
  have hψ2 := norm_nlsPsiApprox_le N hs2 hσ' a φ_2 t
  have hrc : 0 ≤ restrictConst (s + 2) := (restrictConst_pos hs2).le
  have hμ_nn : 0 ≤ μ := (latticeSpacing_pos N).le
  rw [hcast_diff]
  calc ‖phaseCast N (s + 2) σ' s σ'
          (fromRescaledFourier N (s + 2) σ' a ha0 (ψa2 t) - ψa2 t)‖
      ≤ a * μ ^ (2 : ℝ) * ‖ψa2 t‖ := hres
    _ ≤ a * μ ^ (2 : ℝ) * (Real.sqrt 2 * restrictConst (s + 2) * μ * B_φ) := by
          gcongr
          calc ‖ψa2 t‖ ≤ Real.sqrt 2 * restrictConst (s + 2) * μ *
                ‖φ_2 (a * μ ^ 2 * t)‖ := hψ2
            _ ≤ Real.sqrt 2 * restrictConst (s + 2) * μ * B_φ := by gcongr
    _ = a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * μ ^ 3 := by
          rw [Real.rpow_two]; ring

/-- Second-order PBC remainder estimate comparing `z = fromRescaledFourier (kgTransformPBC y)` with
`ψ^a + μ² pbcZ1NF` in `PhaseSpace N (r - s₁) σ'`. -/
theorem norm_phaseCast_pbcZ2_mul_le {N : ℕ} {r σ' s₁ a α β C_ψ C_1 B_φ : ℝ}
    (hr1 : 1 / 2 < r) (hσ' : 0 ≤ σ') (hs0 : 0 ≤ s₁) (hs1 : s₁ ≤ 1)
    (hrs : 1 / 2 < r - s₁) (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (hμ1 : latticeSpacing N ≤ 1)
    (φ_2 : ℝ → AnalyticCircleSobolev (r + 2) σ') {t : ℝ}
    (hbd : ‖φ_2 (a * latticeSpacing N ^ 2 * t)‖ ≤ B_φ)
    (y : ℝ → PhaseSpace N r σ')
    (hy_ball : y t ∈ Metric.ball (0 : PhaseSpace N r σ') (kgRadiusPBC r a α β))
    (hy_norm : ‖y t‖ ≤ 2 * (C_ψ * latticeSpacing N)) (hCψ : 0 ≤ C_ψ)
    (hC1 : 0 ≤ C_1) (herr : ‖y t - nlsPsiApprox N hr1 hσ' a
        (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl (φ_2 τ)) t‖ ≤
      C_1 * latticeSpacing N ^ 2) :
    let ψa := nlsPsiApprox N hr1 hσ' a
      (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl (φ_2 τ))
    let z := fun τ ↦ fromRescaledFourier N r σ' a ha0 (kgTransformPBC ha0 ha1 α β (y τ))
    let K_ψa : ℝ := Real.sqrt 2 * restrictConst r * B_φ
    let C_2 : ℝ :=
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) +
        a * (C_1 + kgShiftConstPBC r a α β * (2 * C_ψ) ^ 2) +
        chi1rPBCConst r s₁ a * |α| * (2 * C_ψ) ^ 2 +
        kgApproxConstPBC r a α β * (2 * C_ψ) ^ 3 +
        (Real.pi / 2) * (cubicPBCHamConst r * |α|) * C_1 * (2 * C_ψ + K_ψa)
    ‖phaseCast N r σ' (r - s₁) σ' (z t - ψa t - (latticeSpacing N ^ 2) • pbcZ1NF α y ψa t)‖ ≤
      C_2 * latticeSpacing N ^ (2 + s₁) := by
  intro ψa z K_ψa C_2
  set μ := latticeSpacing N
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_pos.ne'
  have hB_nn : 0 ≤ B_φ := (norm_nonneg _).trans hbd
  have hrc_r : 0 ≤ restrictConst r := (restrictConst_pos hr1).le
  have hrc_r2 : 0 ≤ restrictConst (r + 2) := (restrictConst_pos (by linarith : 1 / 2 < r + 2)).le
  have hKψa_nn : 0 ≤ K_ψa := by dsimp only [K_ψa]; positivity
  have hψ_bd : ‖ψa t‖ ≤ K_ψa * μ := by
    refine (norm_nlsPsiApprox_le N hr1 hσ' a _ t).trans ?_
    have hinc : ‖AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl
        (φ_2 (a * μ ^ 2 * t))‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans hbd
    calc Real.sqrt 2 * restrictConst r * μ *
          ‖AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl
            (φ_2 (a * μ ^ 2 * t))‖
        ≤ Real.sqrt 2 * restrictConst r * μ * B_φ := by gcongr
      _ = K_ψa * μ := by dsimp only [K_ψa]; ring
  have hdiff_eq : z t - ψa t - (μ ^ 2) • pbcZ1NF α y ψa t =
      (fromRescaledFourier N r σ' a ha0 (ψa t) - ψa t) +
        (fromRescaledFourier N r σ' a ha0 (y t - ψa t) - (y t - ψa t)) +
        (fromRescaledFourier N r σ' a ha0 (kgTransformPBC ha0 ha1 α β (y t) - y t) -
          (kgTransformPBC ha0 ha1 α β (y t) - y t)) +
        (kgTransformPBC ha0 ha1 α β (y t) -
          (y t + (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (y t))) +
        ((phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (y t) -
          (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (ψa t)) := by
    dsimp only [pbcZ1NF, z]
    rw [smul_smul, mul_inv_cancel₀ hμ2_ne, one_smul]
    simp only [map_sub]
    abel
  have hcast_le : ∀ w : PhaseSpace N r σ', ‖phaseCast N r σ' (r - s₁) σ' w‖ ≤ ‖w‖ := fun w ↦
    norm_phaseCast_le (by linarith) le_rfl w
  have hμ3_le : μ ^ 3 ≤ μ ^ (2 + s₁) := by
    rw [← Real.rpow_natCast μ 3]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ1 (by norm_num; linarith)
  have hμ2s1 : μ ^ 2 * μ ^ s₁ = μ ^ (2 + s₁) := by
    rw [← Real.rpow_natCast μ 2, ← Real.rpow_add hμ_pos]; norm_cast
  have hfrom_res : ∀ (C' : ℝ) (w : PhaseSpace N r σ'), 0 ≤ C' → ‖w‖ ≤ C' * μ ^ 2 →
      ‖phaseCast N r σ' (r - s₁) σ' (fromRescaledFourier N r σ' a ha0 w - w)‖ ≤
        a * C' * μ ^ (2 + s₁) := fun C' w hC' hw ↦ by
    have hcast_w : phaseCast N r σ' (r - s₁) σ' (fromRescaledFourier N r σ' a ha0 w - w) =
        phaseCast N ((r - s₁) + s₁) σ' (r - s₁) σ'
          (fromRescaledFourier N ((r - s₁) + s₁) σ' a ha0
            (phaseCast N r σ' ((r - s₁) + s₁) σ' w) -
          phaseCast N r σ' ((r - s₁) + s₁) σ' w) := by
      clear hcast_le hdiff_eq
      rw [map_sub, map_sub, phaseCast_fromRescaledFourier, phaseCast_fromRescaledFourier,
        phaseCast_comp]
    have hbound := norm_cast_fromRescaledFourier_sub_le N ha0 (s := r - s₁) (σ := σ') hs0
      (by linarith : s₁ ≤ 2) (phaseCast N r σ' ((r - s₁) + s₁) σ' w)
    have hnw : ‖phaseCast N r σ' ((r - s₁) + s₁) σ' w‖ ≤ ‖w‖ :=
      norm_phaseCast_le (by linarith) le_rfl w
    rw [hcast_w]
    calc _ ≤ a * μ ^ s₁ * ‖phaseCast N r σ' ((r - s₁) + s₁) σ' w‖ := hbound
      _ ≤ a * μ ^ s₁ * (C' * μ ^ 2) := by gcongr; exact hnw.trans hw
      _ = a * C' * (μ ^ 2 * μ ^ s₁) := by ring
      _ = a * C' * μ ^ (2 + s₁) := by rw [hμ2s1]
  have hp1 : ‖phaseCast N r σ' (r - s₁) σ' (fromRescaledFourier N r σ' a ha0 (ψa t) - ψa t)‖ ≤
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) * μ ^ (2 + s₁) :=
    ((hcast_le _).trans (norm_fromRescaled_nlsPsiApprox_pbc_sub_le N hr1 hσ' ha0 φ_2 hbd)).trans
      (mul_le_mul_of_nonneg_left hμ3_le (by positivity))
  have hp2 : ‖phaseCast N r σ' (r - s₁) σ' (fromRescaledFourier N r σ' a ha0 (y t - ψa t) -
        (y t - ψa t))‖ ≤ a * C_1 * μ ^ (2 + s₁) :=
    hfrom_res C_1 (y t - ψa t) hC1 herr
  have hp3 : ‖phaseCast N r σ' (r - s₁) σ'
        (fromRescaledFourier N r σ' a ha0 (kgTransformPBC ha0 ha1 α β (y t) - y t) -
          (kgTransformPBC ha0 ha1 α β (y t) - y t))‖ ≤
      a * (kgShiftConstPBC r a α β * (2 * C_ψ) ^ 2) * μ ^ (2 + s₁) := by
    have hsh := (theorem_3_1_pbc N hr1 hσ' ha0 ha1 le_rfl (by linarith : 1 / 2 < r - 0)
      (by norm_num) α β).2.2.2.2.2.2 (y t) hy_ball |>.2.2.1
    have hKc : 0 ≤ kgShiftConstPBC r a α β := by
      have := (homologicalConst_pos ha0 ha1).le
      have := (cubicPBCHamConst_pos hr1).le
      rw [kgShiftConstPBC_def]; positivity
    refine hfrom_res _ _ (by positivity) ?_
    rw [norm_sub_rev]
    calc ‖y t - kgTransformPBC ha0 ha1 α β (y t)‖
        ≤ kgShiftConstPBC r a α β * ‖y t‖ ^ 2 := hsh
      _ ≤ kgShiftConstPBC r a α β * (2 * (C_ψ * μ)) ^ 2 := by gcongr
      _ = kgShiftConstPBC r a α β * (2 * C_ψ) ^ 2 * μ ^ 2 := by ring
  have hp4 : ‖phaseCast N r σ' (r - s₁) σ' (kgTransformPBC ha0 ha1 α β (y t) -
        (y t + (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (y t)))‖ ≤
      (chi1rPBCConst r s₁ a * |α| * (2 * C_ψ) ^ 2 + kgApproxConstPBC r a α β * (2 * C_ψ) ^ 3) *
        μ ^ (2 + s₁) := by
    have hT := (theorem_3_1_pbc N hr1 hσ' ha0 ha1 hs0 hrs (by linarith : s₁ ≤ 2) α
      β).2.2.2.2.2.2 (y t) hy_ball |>.2.2.2.1
    have hchi_nn : 0 ≤ chi1rPBCConst r s₁ a := chi1rPBCConst_nonneg hr1 hrs ha0 ha1
    have hkap_nn : 0 ≤ kgApproxConstPBC r a α β := by
      have := (homologicalConst_pos ha0 ha1).le
      have := (cubicPBCHamConst_pos hr1).le
      have := (quarticHamConst_pos hr1).le
      rw [kgApproxConstPBC_def]; dsimp only; positivity
    calc _ ≤ chi1rPBCConst r s₁ a * |α| * μ ^ s₁ * ‖y t‖ ^ 2 +
            kgApproxConstPBC r a α β * ‖y t‖ ^ 3 := hT
      _ ≤ chi1rPBCConst r s₁ a * |α| * μ ^ s₁ * (2 * (C_ψ * μ)) ^ 2 +
            kgApproxConstPBC r a α β * (2 * (C_ψ * μ)) ^ 3 := by gcongr
      _ = chi1rPBCConst r s₁ a * |α| * (2 * C_ψ) ^ 2 * (μ ^ 2 * μ ^ s₁) +
            kgApproxConstPBC r a α β * (2 * C_ψ) ^ 3 * μ ^ 3 := by ring
      _ ≤ chi1rPBCConst r s₁ a * |α| * (2 * C_ψ) ^ 2 * μ ^ (2 + s₁) +
            kgApproxConstPBC r a α β * (2 * C_ψ) ^ 3 * μ ^ (2 + s₁) := by
          rw [hμ2s1]; gcongr
      _ = _ := by ring
  have hp5 : ‖phaseCast N r σ' (r - s₁) σ'
        ((phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (y t) -
          (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (ψa t))‖ ≤
      (Real.pi / 2) * (cubicPBCHamConst r * |α|) * C_1 * (2 * C_ψ + K_ψa) * μ ^ (2 + s₁) := by
    have hχ_lip := norm_hamiltonianVectorField_chi10PBC_sub_le hr1 hσ' α (y t) (ψa t)
    have hK0 : 0 ≤ (Real.pi / 2) * (cubicPBCHamConst r * |α|) := by
      have := (cubicPBCHamConst_pos hr1).le; positivity
    calc _ ≤ ‖(phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (y t) -
            (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (ψa t)‖ :=
          hcast_le _
      _ ≤ ((Real.pi / 2) * (cubicPBCHamConst r * |α|)) * ‖y t - ψa t‖ * (‖y t‖ + ‖ψa t‖) :=
          hχ_lip
      _ ≤ ((Real.pi / 2) * (cubicPBCHamConst r * |α|)) * (C_1 * μ ^ 2) *
            (2 * (C_ψ * μ) + K_ψa * μ) := by gcongr
      _ = ((Real.pi / 2) * (cubicPBCHamConst r * |α|) * C_1 * (2 * C_ψ + K_ψa)) * μ ^ 3 := by
          ring
      _ ≤ ((Real.pi / 2) * (cubicPBCHamConst r * |α|) * C_1 * (2 * C_ψ + K_ψa)) *
            μ ^ (2 + s₁) :=
          mul_le_mul_of_nonneg_left hμ3_le (by positivity)
  rw [hdiff_eq]
  simp only [map_add]
  have h12 : ‖phaseCast N r σ' (r - s₁) σ' (fromRescaledFourier N r σ' a ha0 (ψa t) - ψa t) +
        phaseCast N r σ' (r - s₁) σ' (fromRescaledFourier N r σ' a ha0 (y t - ψa t) -
          (y t - ψa t))‖ ≤
      (a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) + a * C_1) * μ ^ (2 + s₁) :=
    (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
  have h123 := (norm_add_le _ _).trans (add_le_add h12 hp3)
  have h1234 := (norm_add_le _ _).trans (add_le_add h123 hp4)
  have h12345 := (norm_add_le _ _).trans (add_le_add h1234 hp5)
  exact h12345.trans_eq (by dsimp only [C_2]; ring)

end PBCShortTimeBounds

end Papers.arxiv_0802_2211

end
