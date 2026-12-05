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

public import Papers.arxiv_0802_2211.ShortTimeBounds
public import Papers.arxiv_0802_2211.ShortTimeResponse

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short-Time Expansions (`(4.12)`–`(4.14)`, `(2.21)` / Theorem `2.2`)

This module proves the curve-level short-time asymptotic expansions
`Papers.«arxiv-0802.2211».shortTime_dbc_expansion_of_curve` (Dirichlet) and
`Papers.«arxiv-0802.2211».shortTime_pbc_expansion_of_curve` (periodic) in Bambusi, Carati, and
Penati (`arXiv:0802.2211v1`), under standard Lean axioms.

On `|t| ≤ T / μ^b` (`0 < b < 1`):
* For DBC (`1 / 2 < s < r < 5 / 2`, `r ≤ s + 1`), `z₁(t) = μ⁻² (z(t) - μ z^a(t))` satisfies
  `‖z₁(t) - dbcZ10(t)‖_{s,0} ≤ C_short (μ^{1 - b} + μ^{r - s})`, yielding pure `O(μ^{1 - b})`
  when `1 / 2 < s < 3 / 2` (`r = s + 1`) and when `3 / 2 ≤ s < 5 / 2` for `s - 3 / 2 < b`.
* For PBC (`1 / 2 < s`, `0 ≤ σ'`), taking `r = s + 1` (`s₁ = 1 ≤ 2`) yields
  `‖z₁(t) - pbcZ10(t)‖_{s,σ'} ≤ C_short (μ^{1 - b} + μ) ≤ 2 C_short μ^{1 - b}` for every
  `1 / 2 < s` and `0 < b < 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

/-- Curve-level short-time DBC asymptotic `(4.12)`–`(4.14)` / `(2.21)`: for `1 / 2 < s < r < 5 / 2`
(`r ≤ s + 1`), `0 < b < 1`, `0 < a < 1 / 3`, and `|t| ≤ T / μ^b`, the exact Klein–Gordon first-order
error `z₁(t) = μ⁻² (z(t) - μ z^a(t))` satisfies
`‖z₁(t) - dbcZ10(t)‖_{s,0} ≤ C (μ^{1 - b} + μ^{r - s})`. When `1 / 2 < s < 3 / 2` (`r = s + 1`),
this gives the exact `O(μ^{1 - b})` estimate of Theorem 2.2. -/
theorem shortTime_dbc_expansion_of_curve {s r b a α β T B_φ : ℝ}
    (hs1 : 1 / 2 < s) (hr1 : 1 / 2 < r) (hr2 : r < 5 / 2) (hsr : s < r) (hrs1 : r ≤ s + 1)
    (hb0 : 0 < b) (hb1 : b < 1) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ)
    (φ_curve : ℝ → AnalyticCircleSobolev (r + 4) 0) (hφ_cont : Continuous φ_curve)
    (hφ_odd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_curve τ))
    (hφ_der : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : r + 2 ≤ r + 4) le_rfl
        (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (r + 2) + 2 ≤ r + 4) (φ_curve τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : r + 2 ≤ r + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < r + 4) le_rfl (φ_curve τ))) τ)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ) :
    ∃ μ_star C_short : ℝ, 0 < μ_star ∧ 0 ≤ C_short ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ r + 4) le_rfl
          (φ_curve τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (φ_s 0)
        ∃ z : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t) ∧
          (∀ t : ℝ, |t| ≤ T / μ ^ b →
            ‖(μ ^ 2)⁻¹ • (z t - μ • nlsZApprox N hs1 le_rfl a φ_s t) -
              dbcZ10 N hs1 a α (φ_s 0) t‖ ≤
              C_short * (μ ^ (1 - b) + μ ^ (r - s))) := by
  obtain ⟨hμ_pos, _, hMain⟩ :=
    lemma_4_1_dbc_of_curve hr1 hr2 ha0 ha1 hT hB_φ φ_curve hφ_cont hφ_odd hφ_der hφ_bd
  set K_ψ := Real.sqrt 2 * restrictConst r * B_φ + 1
  set K_ψa := Real.sqrt 2 * restrictConst r * B_φ
  set C₁_base := dbcLemma41Const r a α β T B_φ
  set C_rem2 :=
    a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) +
      a * (C₁_base + kgShiftConstDBC r a α β * (2 * K_ψ) ^ 2) +
      chi1rDBCConst r (r - s) a * |α| * (2 * K_ψ) ^ 2 +
      kgApproxConstDBC r a α β * (2 * K_ψ) ^ 3 +
      (Real.pi / 2) * (cubicDBCHamConst r * |α|) * C₁_base * (2 * K_ψ + K_ψa)
  set C_sh := kgShiftConstDBC r a α β * (2 * K_ψ) ^ 2 +
    a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ)
  set C_init :=
    chi1rDBCConst r (r - s) a * |α| * (2 * K_ψ) ^ 2 +
      kgApproxConstDBC r a α β * (2 * K_ψ) ^ 3 +
      (Real.pi / 2) * (cubicDBCHamConst r * |α|) * C_sh * (2 * K_ψ + K_ψa) +
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ)
  set C_int :=
    12 * kgNFConstDBC r a α β * K_ψ ^ 2 * C₁_base +
      16 * kgRemConstDBC r a α β * K_ψ ^ 4 +
      nlsDispersionConst r a * B_φ +
      quarticRemDBCConst r 0 a α β * K_ψa ^ 3
  set D_φ : ℝ := (1 / 2 : ℝ) * B_φ +
    |nlsGamma a α β| * ((2 * Real.pi)⁻¹ * mulAnalyticConst (r + 4) (r + 4) ^ 2 * B_φ ^ 3)
  set C_dr := (Real.pi / 2) * (cubicDBCHamConst r * |α|) *
    (Real.sqrt 2 * restrictConst r * a * D_φ * T) * (2 * K_ψa)
  set C_short := (C_int * T + C_dr) + (C_rem2 + C_init)
  have hrc_r := (restrictConst_pos hr1).le
  have hrc_r2 := (restrictConst_pos (by linarith : 1 / 2 < r + 2)).le
  have hr4 : 1 / 2 < r + 4 := by linarith
  have hmul := (mulAnalyticConst_pos (r + 4) hr4).le
  have hcc := (cubicDBCHamConst_pos hr1).le
  have hqc := (quarticHamConst_pos hr1).le
  have hhc := (homologicalConst_pos ha0.le ha1).le
  have hchi := chi1rDBCConst_nonneg hr1 (by linarith : 1 / 2 < r - (r - s)) ha0.le ha1
  have hC1_nn := dbcLemma41Const_nonneg (α := α) (β := β) hr1 ha0 ha1 hT hB_φ
  have hShift : 0 ≤ kgShiftConstDBC r a α β := by rw [kgShiftConstDBC_def]; positivity
  have hKap : 0 ≤ kgApproxConstDBC r a α β := by
    rw [kgApproxConstDBC_def]; dsimp only; positivity
  have hNF_nn : 0 ≤ kgNFConstDBC r a α β := by
    rw [kgNFConstDBC_def, birkhoffNormalFormConst_def]; positivity
  have hRem_nn : 0 ≤ kgRemConstDBC r a α β := by
    rw [kgRemConstDBC_def]; dsimp only; positivity
  have hDisp_nn : 0 ≤ nlsDispersionConst r a := nlsDispersionConst_nonneg hr1 ha0.le
  have hQzr_nn : 0 ≤ quarticRemDBCConst r 0 a α β :=
    quarticRemDBCConst_nonneg (by linarith) hr1 ha0.le ha1 α β
  have hCshort_nn : 0 ≤ C_short := by
    dsimp only [C_short, C_int, C_dr, D_φ, C_rem2, C_init, C_sh, K_ψ, K_ψa]
    positivity
  refine ⟨dbcLemma41MuStar r a α β T B_φ, C_short, hμ_pos, hCshort_nn, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ1 : μ ≤ 1 := hN.trans (dbcLemma41MuStar_le_one _ _ _ _ _ _)
  let φ_r := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl (φ_curve τ)
  let z₀_r : PhaseSpace N r 0 := μ • gridEmbed N hr1 le_rfl (φ_r 0)
  let w₀_r : PhaseSpace N r 0 := toRescaledFourier N r 0 a ha0.le z₀_r
  let y₀_r : PhaseSpace N r 0 := kgTransformSkewInv ha0.le ha1 α β w₀_r
  let H_nf : PhaseSpace N r 0 → ℝ := fun w ↦
    hamH0Rescaled N r 0 a ha0.le w + kgNormalFormSkew ha0.le ha1 α β w +
      kgRemainderSkew ha0.le ha1 α β w
  have hT_cd := (theorem_3_1_dbc N hr1 hr2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < r - 0) α
    β).2.2.2.1
  have hH_nf : ContDiff ℝ 2 H_nf :=
    let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
    ((((contDiff_hamH0Rescaled N r 0 a ha0.le).of_le hle).add
      ((isHomogHamClass_kgNormalFormSkew ha0.le ha1 α β).contDiff.of_le hle)).add
      (contDiff_kgRemainderSkew ha0.le ha1 α β hT_cd)).of_le (by norm_num)
  let y : ℝ → PhaseSpace N r 0 := fun t ↦
    cutoffHamFlow (phaseSymplecticForm N r 0) hH_nf (kgRadiusDBC_pos r a α β) t y₀_r
  let Φ : PhaseSpace N r 0 → PhaseSpace N r 0 :=
    fun w ↦ fromRescaledFourier N r 0 a ha0.le (kgTransformSkew ha0.le ha1 α β w)
  let z_r : ℝ → PhaseSpace N r 0 := fun t ↦ Φ (y t)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_fromRescaledFourier_comp ha0.le hT_cd
  have hGlobal := (theorem_3_1_dbc N hr1 hr2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < r - 0) α
    β).2.2.2.2.2.1
  let ψa_r : ℝ → PhaseSpace N r 0 := nlsPsiApprox N hr1 le_rfl a φ_r
  let z : ℝ → PhaseSpace N s 0 := fun t ↦ phaseCast N r 0 s 0 (z_r t)
  have hy0_eq : y 0 = y₀_r := cutoffHamFlow_zero _ _ _ _
  have hz0_r_eq : z_r 0 = z₀_r := by
    dsimp only [z_r, Φ]; rw [hy0_eq]; dsimp only [y₀_r]
    rw [(hGlobal w₀_r).2.1]; dsimp only [w₀_r]
    rw [← toRescaledFourier_symm, LinearEquiv.symm_apply_apply]
  have hz0_eq : z 0 = z₀ := by
    dsimp only [z]; rw [hz0_r_eq]; dsimp only [z₀_r, z₀]
    rw [map_smul, phaseCast_gridEmbed N hs1 le_rfl hsr.le le_rfl]
    rw [show AnalyticCircleSobolev.inclusion hsr.le le_rfl (φ_r 0) = φ_s 0 by
      ext k; simp [φ_r, φ_s]]
  refine ⟨z, hz0_eq, fun t ht ↦ ?_, fun t ht_short ↦ ?_⟩
  · have hm := hMain N hN t ht
    obtain ⟨-, _, _, hysk, hyder, _, -⟩ := hm
    have hzsk_r : IsSkewSymmetric (z_r t) :=
      (isSkewSymmetric_fromRescaledFourier_iff ha0.le _).2 ((hGlobal (y t)).2.2.1 hysk)
    have hzder_r : HasDerivAt z_r ((phaseSymplecticForm N r 0).hamiltonianVectorField
        (hamTotal a α β) (z_r t)) t := by
      have hcomp := ((hΦ_cd.differentiable (by simp) (y t)).hasFDerivAt).comp_hasDerivAt t hyder
      exact hcomp.congr_deriv ((hGlobal (y t)).2.2.2.2.2 hysk).2.2
    have hsk_s : IsSkewSymmetric (z t) := (isSkewSymmetric_phaseCast_iff (z_r t)).2 hzsk_r
    exact ⟨hsk_s, hasDerivAt_phaseCast_hamTotal hzder_r⟩
  · have hm_fn := hMain N hN
    have hy_cont : ContinuousOn y (Set.Icc (-T_dom) T_dom) := fun s' hs' ↦
      (hm_fn s' hs').2.2.2.2.1.continuousAt.continuousWithinAt
    have hduh_int := norm_duhamel_integral_le_shortTime hr1 hr2 ha0 ha1 hT hB_φ hb0 hb1 hμ1
      φ_curve hφ_cont hφ_bd y ψa_r rfl hy_cont
      (fun s' hs' ↦ (hm_fn s' hs').2.2.1) (fun s' hs' ↦ (hm_fn s' hs').2.1)
      (fun s' hs' ↦ (hm_fn s' hs').2.2.2.2.2.1) ht_short
    obtain ⟨ht_dom, hint_bd⟩ := hduh_int
    have hm_t := hm_fn t ht_dom
    have hm_0 := hm_fn 0 ⟨neg_nonpos.2 (div_nonneg hT (sq_nonneg _)), div_nonneg hT (sq_nonneg _)⟩
    obtain ⟨-, hy_norm_t, hy_ball_t, -, -, hyerr_t, hduh_t⟩ := hm_t
    obtain ⟨hy0_val, hy_norm_0, hy_ball_0, -, -, -, -⟩ := hm_0
    let φ_2 : ℝ → AnalyticCircleSobolev (r + 2) 0 := fun τ ↦
      AnalyticCircleSobolev.inclusion (by linarith : r + 2 ≤ r + 4) le_rfl (φ_curve τ)
    have hφ_r_eq : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl
        (φ_2 τ)) = φ_r := funext fun τ ↦ by ext k; simp [φ_2, φ_r]
    have hφ20 : AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl (φ_2 0) = φ_r 0 :=
      congrFun hφ_r_eq 0
    have hτ_t : a * μ ^ 2 * t ∈ Set.Icc (-(a * T)) (a * T) :=
      scaled_time_mem_Icc ha0 hμ_posN
        (show t ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
          convert ht_dom using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
    have hbd_2t : ‖φ_2 (a * μ ^ 2 * t)‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ_t)
    have hrem2_bd := norm_phaseCast_dbcZ2NF_mul_le hr1 hr2 (by linarith : 0 ≤ r - s)
      (by linarith : r - s ≤ 1) (by linarith : 1 / 2 < r - (r - s)) ha0.le ha1 hμ1 φ_2 hbd_2t y
      hy_ball_t hy_norm_t (by positivity) hC1_nn (by simpa only [hφ_r_eq] using hyerr_t)
    have hcast_norm : ∀ (u v : ℝ), u = v → ∀ w : PhaseSpace N r 0,
        ‖phaseCast N r 0 u 0 w‖ = ‖phaseCast N r 0 v 0 w‖ := by
      rintro u v rfl w; rfl
    have hy0_rel : kgTransformSkew ha0.le ha1 α β y₀_r = w₀_r := (hGlobal w₀_r).2.1
    have hbd_20 : ‖φ_2 0‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans
        (hφ_bd 0 ⟨neg_nonpos.2 (mul_nonneg ha0.le hT), mul_nonneg ha0.le hT⟩)
    have hinit_bd := norm_phaseCast_initialShift_le hs1 hr1 hr2 hsr hrs1 ha0.le ha1 hμ1
      (φ_2 0) hbd_20 (hy0_val ▸ hy_ball_0) (hy0_val ▸ hy_norm_0)
      (by rw [hφ20]; exact hy0_rel)
    have hdr_bd := norm_X_chi10Skew_nlsPsiApprox_sub_harmonicFlow_le hr1 hr2 ha0 hT hB_φ hb0 hb1
      hμ1 φ_curve hφ_cont hφ_der hφ_bd ht_short
    have hsplit_r : z_r t - ψa_r t - (μ ^ 2) • dbcZ10 N hr1 a α (φ_r 0) t =
        (z_r t - ψa_r t - (μ ^ 2) • dbcZ1NF α y ψa_r t) +
          phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) t
            (y₀_r - ψa_r 0 + (phaseSymplecticForm N r 0).hamiltonianVectorField
              (chi10Skew α) (ψa_r 0)) +
          phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) t
            (∫ s' in (0 : ℝ)..t, phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) (-s')
              ((phaseSymplecticForm N r 0).hamiltonianVectorField
                  (kgNormalFormSkew ha0.le ha1 α β) (y s') -
                (phaseSymplecticForm N r 0).hamiltonianVectorField
                  (kgNormalFormSkew ha0.le ha1 α β) (ψa_r s') +
                (phaseSymplecticForm N r 0).hamiltonianVectorField
                  (kgRemainderSkew ha0.le ha1 α β) (y s') +
                nlsDispErr N hr1 le_rfl ha0.le φ_curve s' +
                (phaseSymplecticForm N r 0).hamiltonianVectorField
                  (hamZrSkew ha0.le ha1 α β) (ψa_r s'))) +
          ((phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa_r t) -
            (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α)
              (harmonicFlow N r 0 t z₀_r)) := by
      have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_posN.ne'
      have hψa0 : ψa_r 0 = z₀_r := nlsPsiApprox_zero N hr1 le_rfl a φ_r
      have hχ_smul : (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa_r 0) =
          (μ ^ 2) • (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α)
            (gridEmbed N hr1 le_rfl (φ_r 0)) := by
        rw [hψa0]
        exact (isHomogHamClass_chi10Skew N r 0 α).hamiltonianVectorField_smul μ _
      have hχ_t_smul : (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α)
            (harmonicFlow N r 0 t z₀_r) =
          (μ ^ 2) • (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α)
            (harmonicFlow N r 0 t (gridEmbed N hr1 le_rfl (φ_r 0))) := by
        dsimp only [z₀_r]; rw [map_smul]
        exact (isHomogHamClass_chi10Skew N r 0 α).hamiltonianVectorField_smul μ _
      have hpr : phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) t
            (y₀_r - ψa_r 0 + (phaseSymplecticForm N r 0).hamiltonianVectorField
              (chi10Skew α) (ψa_r 0)) =
          phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) t (y₀_r - ψa_r 0) +
            phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) t
              ((phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa_r 0)) :=
        map_add _ _ _
      rw [dbcZ1NF_def, dbcZ10_def]
      rw [smul_smul, mul_inv_cancel₀ hμ2_ne, one_smul, smul_sub, ← map_smul, ← hχ_smul,
        ← hχ_t_smul, hpr, hduh_t]
      abel
    have hp1 : ‖phaseCast N r 0 s 0 (z_r t - ψa_r t - (μ ^ 2) • dbcZ1NF α y ψa_r t)‖ ≤
        C_rem2 * μ ^ (2 + (r - s)) := by
      rw [hcast_norm s (r - (r - s)) (by ring)]
      simpa only [hφ_r_eq, z_r, Φ, ψa_r] using hrem2_bd
    have hp2 : ‖phaseCast N r 0 s 0 (phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) t
          (y₀_r - ψa_r 0 + (phaseSymplecticForm N r 0).hamiltonianVectorField
            (chi10Skew α) (ψa_r 0)))‖ ≤
        C_init * μ ^ (2 + (r - s)) := by
      rw [phaseCast_phaseRotation, (isUnitaryGroupGenerator_phaseRotation N s 0 _).norm_map]
      dsimp only [ψa_r]
      rw [nlsPsiApprox_zero]
      simpa only [hφ20] using hinit_bd
    have hp3 : ‖phaseCast N r 0 s 0 (phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) t
          (∫ s' in (0 : ℝ)..t, phaseRotation N r 0 (fun k ↦ modeFreq N a k.1) (-s')
            ((phaseSymplecticForm N r 0).hamiltonianVectorField
                (kgNormalFormSkew ha0.le ha1 α β) (y s') -
              (phaseSymplecticForm N r 0).hamiltonianVectorField
                (kgNormalFormSkew ha0.le ha1 α β) (ψa_r s') +
              (phaseSymplecticForm N r 0).hamiltonianVectorField
                (kgRemainderSkew ha0.le ha1 α β) (y s') +
              nlsDispErr N hr1 le_rfl ha0.le φ_curve s' +
              (phaseSymplecticForm N r 0).hamiltonianVectorField
                (hamZrSkew ha0.le ha1 α β) (ψa_r s'))))‖ ≤
        (C_int * T) * μ ^ (3 - b) :=
      (norm_phaseCast_le (by linarith) le_rfl _).trans
        (((isUnitaryGroupGenerator_phaseRotation N r 0 _).norm_map t _).le.trans hint_bd)
    have hp4 : ‖phaseCast N r 0 s 0
          ((phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α) (ψa_r t) -
            (phaseSymplecticForm N r 0).hamiltonianVectorField (chi10Skew α)
              (harmonicFlow N r 0 t z₀_r))‖ ≤
        C_dr * μ ^ (3 - b) :=
      (norm_phaseCast_le (by linarith) le_rfl _).trans hdr_bd
    have hcast_lhs : (μ ^ 2)⁻¹ • (z t - μ • nlsZApprox N hs1 le_rfl a φ_s t) -
        dbcZ10 N hs1 a α (φ_s 0) t =
        (μ ^ 2)⁻¹ • phaseCast N r 0 s 0
          (z_r t - ψa_r t - (μ ^ 2) • dbcZ10 N hr1 a α (φ_r 0) t) := by
      have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_posN.ne'
      have hψa_cast : phaseCast N r 0 s 0 (ψa_r t) = μ • nlsZApprox N hs1 le_rfl a φ_s t := by
        rw [← nlsPsiApprox_def, phaseCast_nlsPsiApprox N hs1 le_rfl hsr.le le_rfl]
        rw [show (fun τ ↦ AnalyticCircleSobolev.inclusion hsr.le le_rfl (φ_r τ)) = φ_s from
          funext fun τ ↦ by ext k; simp [φ_r, φ_s]]
      have hz10_cast : phaseCast N r 0 s 0 (dbcZ10 N hr1 a α (φ_r 0) t) =
          dbcZ10 N hs1 a α (φ_s 0) t := by
        rw [phaseCast_dbcZ10 hr1 hs1 α (φ_r 0) hsr.le t]
        rw [show AnalyticCircleSobolev.inclusion hsr.le le_rfl (φ_r 0) = φ_s 0 by
          ext k; simp [φ_r, φ_s]]
      dsimp only [z]
      rw [map_sub, map_sub, hψa_cast, map_smul, hz10_cast, smul_sub, smul_sub, smul_sub]
      congr 1
      rw [smul_smul, inv_mul_cancel₀ hμ2_ne, one_smul]
    have htot_r : ‖phaseCast N r 0 s 0
          (z_r t - ψa_r t - (μ ^ 2) • dbcZ10 N hr1 a α (φ_r 0) t)‖ ≤
        (C_int * T + C_dr) * μ ^ (3 - b) + (C_rem2 + C_init) * μ ^ (2 + (r - s)) := by
      rw [hsplit_r, map_add, map_add, map_add]
      have h12 := (norm_add_le _ _).trans (add_le_add hp1 hp2)
      have h123 := (norm_add_le _ _).trans (add_le_add h12 hp3)
      have h1234 := (norm_add_le _ _).trans (add_le_add h123 hp4)
      linarith
    rw [hcast_lhs, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg μ))]
    have hpow_b : (μ ^ 2)⁻¹ * μ ^ (3 - b) = μ ^ (1 - b) := by
      rw [← Real.rpow_natCast μ 2, ← Real.rpow_neg hμ_posN.le, ← Real.rpow_add hμ_posN]
      congr 1; norm_num; ring
    have hpow_rs : (μ ^ 2)⁻¹ * μ ^ (2 + (r - s)) = μ ^ (r - s) := by
      rw [← Real.rpow_natCast μ 2, ← Real.rpow_neg hμ_posN.le, ← Real.rpow_add hμ_posN]
      congr 1; norm_num
    have hA_nn : 0 ≤ C_int * T + C_dr := by
      dsimp only [C_int, C_dr, D_φ, K_ψ, K_ψa]; positivity
    have hB_nn : 0 ≤ C_rem2 + C_init := by
      dsimp only [C_rem2, C_init, C_sh, K_ψ, K_ψa]; positivity
    have hstep1 := mul_le_mul_of_nonneg_left htot_r (inv_nonneg.2 (sq_nonneg μ))
    rw [mul_add, mul_left_comm _ (C_int * T + C_dr), hpow_b,
      mul_left_comm _ (C_rem2 + C_init), hpow_rs] at hstep1
    have h1 : C_int * T + C_dr ≤ C_short := by dsimp only [C_short]; linarith
    have h2 : C_rem2 + C_init ≤ C_short := by dsimp only [C_short]; linarith
    have hp1' : 0 ≤ μ ^ (1 - b) := Real.rpow_nonneg hμ_posN.le _
    have hp2' : 0 ≤ μ ^ (r - s) := Real.rpow_nonneg hμ_posN.le _
    calc (μ ^ 2)⁻¹ * ‖phaseCast N r 0 s 0 (z_r t - ψa_r t - μ ^ 2 • dbcZ10 N hr1 a α (φ_r 0) t)‖
        ≤ (C_int * T + C_dr) * μ ^ (1 - b) + (C_rem2 + C_init) * μ ^ (r - s) := hstep1
      _ ≤ C_short * μ ^ (1 - b) + C_short * μ ^ (r - s) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hp1') (mul_le_mul_of_nonneg_right h2 hp2')
      _ = C_short * (μ ^ (1 - b) + μ ^ (r - s)) := (mul_add _ _ _).symm

/-- Curve-level short-time PBC asymptotic `(4.12)`–`(4.14)` / `(2.21)`: for all `1 / 2 < s`,
`0 ≤ σ'`, `0 < b < 1`, `0 < a < 1 / 3`, and `|t| ≤ T / μ^b`, taking `r = s + 1` (`s₁ = 1 ≤ 2`), the
exact periodic Klein–Gordon first-order error `z₁(t) = μ⁻² (z(t) - μ z^a(t))` satisfies
`‖z₁(t) - pbcZ10(t)‖_{s,σ'} ≤ 2 * C_short * μ^{1 - b}`. -/
theorem shortTime_pbc_expansion_of_curve {s σ' b a α β T B_φ : ℝ}
    (hs1 : 1 / 2 < s) (hσ' : 0 ≤ σ') (hb0 : 0 < b) (hb1 : b < 1) (ha0 : 0 < a) (ha1 : a < 1 / 3)
    (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ)
    (φ_curve : ℝ → AnalyticCircleSobolev ((s + 1) + 4) σ') (hφ_cont : Continuous φ_curve)
    (hφ_der : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 2 ≤ (s + 1) + 4)
        le_rfl (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : ((s + 1) + 2) + 2 ≤ (s + 1) + 4)
          (φ_curve τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 2 ≤ (s + 1) + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < (s + 1) + 4) hσ' (φ_curve τ))) τ)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ) :
    ∃ μ_star C_short : ℝ, 0 < μ_star ∧ 0 ≤ C_short ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ (s + 1) + 4) le_rfl
          (φ_curve τ)
        let z₀ : PhaseSpace N s σ' := μ • gridEmbed N hs1 hσ' (φ_s 0)
        ∃ z : ℝ → PhaseSpace N s σ',
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
              (hamTotalPBC a α β) (z t)) t) ∧
          (∀ t : ℝ, |t| ≤ T / μ ^ b →
            ‖(μ ^ 2)⁻¹ • (z t - μ • nlsZApprox N hs1 hσ' a φ_s t) -
              pbcZ10 N hs1 hσ' a α (φ_s 0) t‖ ≤
              (2 * C_short) * μ ^ (1 - b)) := by
  let r : ℝ := s + 1
  have hr1 : 1 / 2 < r := by dsimp [r]; linarith
  have hr2 : 1 / 2 < r + 2 := by dsimp [r]; linarith
  have hr4 : 1 / 2 < r + 4 := by dsimp [r]; linarith
  obtain ⟨hμ_pos, hC1_nn, hMain⟩ :=
    lemma_4_1_pbc_of_curve hr1 hσ' ha0 ha1 hT hB_φ φ_curve hφ_cont hφ_der hφ_bd
  set K_ψ := Real.sqrt 2 * restrictConst r * B_φ + 1
  set K_ψa := Real.sqrt 2 * restrictConst r * B_φ
  set K_init : ℝ :=
    16 * kgShiftConstPBC r a α β *
      (Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst r * B_φ)) ^ 2 +
    a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ)
  set K_err : ℝ :=
    nlsDispersionConst r a * B_φ +
    quarticRemPBCConst (r + 2) 2 a α β * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) ^ 3
  set C₁_base : ℝ :=
    Real.exp (12 * kgNFConstPBC r a α β * K_ψ ^ 2 * T) *
      (K_init + (16 * kgRemConstPBC r a α β * K_ψ ^ 4 + K_err) * T)
  set C_rem2 :=
    a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ) +
      a * (C₁_base + kgShiftConstPBC r a α β * (2 * K_ψ) ^ 2) +
      chi1rPBCConst r 1 a * |α| * (2 * K_ψ) ^ 2 +
      kgApproxConstPBC r a α β * (2 * K_ψ) ^ 3 +
      (Real.pi / 2) * (cubicPBCHamConst r * |α|) * C₁_base * (2 * K_ψ + K_ψa)
  set C_sh := kgShiftConstPBC r a α β * (2 * K_ψ) ^ 2 +
    a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ)
  set C_init :=
    chi1rPBCConst r 1 a * |α| * (2 * K_ψ) ^ 2 +
      kgApproxConstPBC r a α β * (2 * K_ψ) ^ 3 +
      (Real.pi / 2) * (cubicPBCHamConst r * |α|) * C_sh * (2 * K_ψ + K_ψa) +
      a * (Real.sqrt 2 * restrictConst (r + 2) * B_φ)
  set C_int :=
    12 * kgNFConstPBC r a α β * K_ψ ^ 2 * C₁_base +
      16 * kgRemConstPBC r a α β * K_ψ ^ 4 +
      nlsDispersionConst r a * B_φ +
      quarticRemPBCConst r 0 a α β * K_ψa ^ 3
  set D_φ : ℝ := (1 / 2 : ℝ) * B_φ +
    |nlsGamma a α β| * ((2 * Real.pi)⁻¹ * mulAnalyticConst (r + 4) (r + 4) ^ 2 * B_φ ^ 3)
  set C_dr := (Real.pi / 2) * (cubicPBCHamConst r * |α|) *
    (Real.sqrt 2 * restrictConst r * a * D_φ * T) * (2 * K_ψa)
  set C_short := (C_int * T + C_dr) + (C_rem2 + C_init)
  have hrc_r := (restrictConst_pos hr1).le
  have hrc_r2 := (restrictConst_pos hr2).le
  have hmul := (mulAnalyticConst_pos (r + 4) hr4).le
  have hcp := (cubicPBCHamConst_pos hr1).le
  have hqc := (quarticHamConst_pos hr1).le
  have hhc := (homologicalConst_pos ha0.le ha1).le
  have hchi := chi1rPBCConst_nonneg hr1 (by dsimp [r]; linarith : 1 / 2 < r - 1) ha0.le ha1
  have hShift : 0 ≤ kgShiftConstPBC r a α β := by rw [kgShiftConstPBC_def]; positivity
  have hKap : 0 ≤ kgApproxConstPBC r a α β := by
    rw [kgApproxConstPBC_def]; dsimp only; positivity
  have hNF_nn : 0 ≤ kgNFConstPBC r a α β := by
    rw [kgNFConstPBC_def, birkhoffNormalFormConst_def]; positivity
  have hRem_nn : 0 ≤ kgRemConstPBC r a α β := by
    rw [kgRemConstPBC_def]; dsimp only; positivity
  have hDisp_nn : 0 ≤ nlsDispersionConst r a := nlsDispersionConst_nonneg hr1 ha0.le
  have hQzr_nn : 0 ≤ quarticRemPBCConst r 0 a α β :=
    quarticRemPBCConst_nonneg (by linarith) hr1 ha0.le ha1 α β
  have hKψa_nn : 0 ≤ K_ψa := by dsimp only [K_ψa]; positivity
  have hCsh_nn : 0 ≤ C_sh := by dsimp only [C_sh]; positivity
  have hCinit_nn : 0 ≤ C_init := by dsimp only [C_init]; positivity
  have hCrem2_nn : 0 ≤ C_rem2 := by dsimp only [C_rem2]; positivity
  have hD_nn : 0 ≤ D_φ := by dsimp only [D_φ]; positivity
  have hCdr_nn : 0 ≤ C_dr := by dsimp only [C_dr]; positivity
  have hCint_nn : 0 ≤ C_int := by dsimp only [C_int]; positivity
  have hCshort_nn : 0 ≤ C_short := by dsimp only [C_short]; positivity
  refine ⟨_, C_short, hμ_pos, hCshort_nn, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ1 : μ ≤ 1 := hN.trans (min_le_left _ _)
  let φ_r := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 4) le_rfl (φ_curve τ)
  let z₀_r : PhaseSpace N r σ' := μ • gridEmbed N hr1 hσ' (φ_r 0)
  let w₀_r : PhaseSpace N r σ' := toRescaledFourier N r σ' a ha0.le z₀_r
  let y₀_r : PhaseSpace N r σ' := kgTransformPBCInv ha0.le ha1 α β w₀_r
  let H_nf : PhaseSpace N r σ' → ℝ := fun w ↦
    hamH0Rescaled N r σ' a ha0.le w + kgNormalFormPBC ha0.le ha1 α β w +
      kgRemainderPBC ha0.le ha1 α β w
  have hThm := theorem_3_1_pbc N hr1 hσ' ha0.le ha1 le_rfl (by linarith : 1 / 2 < r - 0)
    (by norm_num) α β
  have hT_cd := hThm.2.2.2.1
  have hGlobal := hThm.2.2.2.2.2.1
  have hH_nf : ContDiff ℝ 2 H_nf :=
    let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
    ((((contDiff_hamH0Rescaled N r σ' a ha0.le).of_le hle).add
      (hThm.2.1.contDiff.of_le hle)).add
      (contDiff_kgRemainderPBC ha0.le ha1 α β hT_cd)).of_le (by norm_num)
  let y : ℝ → PhaseSpace N r σ' := fun t ↦
    cutoffHamFlow (phaseSymplecticForm N r σ') hH_nf (kgRadiusPBC_pos r a α β) t y₀_r
  let Φ : PhaseSpace N r σ' → PhaseSpace N r σ' :=
    fun w ↦ fromRescaledFourier N r σ' a ha0.le (kgTransformPBC ha0.le ha1 α β w)
  let z_r : ℝ → PhaseSpace N r σ' := fun t ↦ Φ (y t)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_fromRescaledFourier_comp ha0.le hT_cd
  let ψa_r : ℝ → PhaseSpace N r σ' := nlsPsiApprox N hr1 hσ' a φ_r
  let z : ℝ → PhaseSpace N s σ' := fun t ↦ phaseCast N r σ' s σ' (z_r t)
  have hy0_eq : y 0 = y₀_r := cutoffHamFlow_zero _ _ _ _
  have hz0_r_eq : z_r 0 = z₀_r := by
    dsimp only [z_r, Φ]; rw [hy0_eq]; dsimp only [y₀_r]
    rw [(hGlobal w₀_r).2.1]; dsimp only [w₀_r]
    rw [← toRescaledFourier_symm, LinearEquiv.symm_apply_apply]
  have hz0_eq : z 0 = z₀ := by
    dsimp only [z]; rw [hz0_r_eq]; dsimp only [z₀_r, z₀]
    rw [map_smul, phaseCast_gridEmbed N hs1 hσ' (by dsimp [r]; linarith) le_rfl]
    rw [show AnalyticCircleSobolev.inclusion (by dsimp [r]; linarith : s ≤ r) le_rfl (φ_r 0) =
        φ_s 0 by ext k; simp [φ_r, φ_s]]
  refine ⟨z, hz0_eq, fun t ht ↦ ?_, fun t ht_short ↦ ?_⟩
  · have hm := hMain N hN t ht
    obtain ⟨-, _, _, hyder, _, -⟩ := hm
    have hzder_r : HasDerivAt z_r ((phaseSymplecticForm N r σ').hamiltonianVectorField
        (hamTotalPBC a α β) (z_r t)) t := by
      have hcomp := ((hΦ_cd.differentiable (by simp) (y t)).hasFDerivAt).comp_hasDerivAt t hyder
      exact hcomp.congr_deriv (hGlobal (y t)).2.2.2.2
    exact hasDerivAt_phaseCast_hamTotalPBC hzder_r
  · have hm_fn := hMain N hN
    have hduh_int := norm_duhamel_integral_pbc_le_shortTime hr1 hσ' ha0 ha1 hT hB_φ hb0 hb1
      hC1_nn hμ1 φ_curve hφ_cont hφ_bd y ψa_r rfl (fun s' hs' ↦ (hm_fn s' hs').2.2.1)
      (fun s' hs' ↦ (hm_fn s' hs').2.1) (fun s' hs' ↦ (hm_fn s' hs').2.2.2.2.1) ht_short
    obtain ⟨ht_dom, hint_bd⟩ := hduh_int
    have hm_t := hm_fn t ht_dom
    have hm_0 := hm_fn 0 ⟨neg_nonpos.2 (div_nonneg hT (sq_nonneg _)), div_nonneg hT (sq_nonneg _)⟩
    obtain ⟨-, hy_norm_t, hy_ball_t, -, hyerr_t, hduh_t⟩ := hm_t
    obtain ⟨hy0_val, hy_norm_0, hy_ball_0, -, -, -⟩ := hm_0
    let φ_2 : ℝ → AnalyticCircleSobolev (r + 2) σ' := fun τ ↦
      AnalyticCircleSobolev.inclusion (by linarith : r + 2 ≤ r + 4) le_rfl (φ_curve τ)
    have hφ_r_eq : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl
        (φ_2 τ)) = φ_r := funext fun τ ↦ by ext k; simp [φ_2, φ_r]
    have hφ20 : AnalyticCircleSobolev.inclusion (by linarith : r ≤ r + 2) le_rfl (φ_2 0) = φ_r 0 :=
      congrFun hφ_r_eq 0
    have hτ_t : a * μ ^ 2 * t ∈ Set.Icc (-(a * T)) (a * T) :=
      scaled_time_mem_Icc ha0 hμ_posN
        (show t ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
          convert ht_dom using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
    have hbd_2t : ‖φ_2 (a * μ ^ 2 * t)‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ_t)
    have hrem2_bd := norm_phaseCast_pbcZ2_mul_le hr1 hσ' zero_le_one le_rfl
      (by dsimp [r]; linarith : 1 / 2 < r - 1) ha0.le ha1 hμ1 φ_2 hbd_2t y
      hy_ball_t hy_norm_t (by positivity) hC1_nn (by simpa only [hφ_r_eq] using hyerr_t)
    have hcast_norm : ∀ (u v : ℝ), u = v → ∀ w : PhaseSpace N r σ',
        ‖phaseCast N r σ' u σ' w‖ = ‖phaseCast N r σ' v σ' w‖ := by
      rintro u v rfl w; rfl
    have hy0_rel : kgTransformPBC ha0.le ha1 α β y₀_r = w₀_r := (hGlobal w₀_r).2.1
    have hbd_20 : ‖φ_2 0‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans
        (hφ_bd 0 ⟨neg_nonpos.2 (mul_nonneg ha0.le hT), mul_nonneg ha0.le hT⟩)
    have hinit_bd := norm_phaseCast_initialShift_pbc_le hs1 hr1 (by dsimp [r]; linarith)
      (by dsimp [r]; linarith) hσ' ha0.le ha1 hμ1 (φ_2 0) hbd_20 (hy0_val ▸ hy_ball_0)
      (hy0_val ▸ hy_norm_0) (by rw [hφ20]; exact hy0_rel)
    have hdr_bd := norm_X_chi10PBC_nlsPsiApprox_sub_harmonicFlow_le hr1 hσ' ha0 hT hB_φ hb0 hb1
      hμ1 φ_curve hφ_cont hφ_der hφ_bd ht_short
    have hsplit_r : z_r t - ψa_r t - (μ ^ 2) • pbcZ10 N hr1 hσ' a α (φ_r 0) t =
        (z_r t - ψa_r t - (μ ^ 2) • pbcZ1NF α y ψa_r t) +
          phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) t
            (y₀_r - ψa_r 0 + (phaseSymplecticForm N r σ').hamiltonianVectorField
              (chi10PBC α) (ψa_r 0)) +
          phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) t
            (∫ s' in (0 : ℝ)..t, phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) (-s')
              ((phaseSymplecticForm N r σ').hamiltonianVectorField
                  (kgNormalFormPBC ha0.le ha1 α β) (y s') -
                (phaseSymplecticForm N r σ').hamiltonianVectorField
                  (kgNormalFormPBC ha0.le ha1 α β) (ψa_r s') +
                (phaseSymplecticForm N r σ').hamiltonianVectorField
                  (kgRemainderPBC ha0.le ha1 α β) (y s') +
                (nlsDispErr N hr1 hσ' ha0.le φ_curve s' +
                  (phaseSymplecticForm N r σ').hamiltonianVectorField
                    (hamZrPBC ha0.le ha1 α β) (ψa_r s')))) +
          ((phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (ψa_r t) -
            (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α)
              (harmonicFlow N r σ' t z₀_r)) := by
      have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_posN.ne'
      have hψa0 : ψa_r 0 = z₀_r := nlsPsiApprox_zero N hr1 hσ' a φ_r
      have hχ_smul : (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (ψa_r 0) =
          (μ ^ 2) • (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α)
            (gridEmbed N hr1 hσ' (φ_r 0)) := by
        rw [hψa0]
        exact (isHomogHamClass_chi10PBC N r σ' α).hamiltonianVectorField_smul μ _
      have hχ_t_smul : (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α)
            (harmonicFlow N r σ' t z₀_r) =
          (μ ^ 2) • (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α)
            (harmonicFlow N r σ' t (gridEmbed N hr1 hσ' (φ_r 0))) := by
        dsimp only [z₀_r]; rw [map_smul]
        exact (isHomogHamClass_chi10PBC N r σ' α).hamiltonianVectorField_smul μ _
      have hpr : phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) t
            (y₀_r - ψa_r 0 + (phaseSymplecticForm N r σ').hamiltonianVectorField
              (chi10PBC α) (ψa_r 0)) =
          phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) t (y₀_r - ψa_r 0) +
            phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) t
              ((phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (ψa_r 0)) :=
        map_add _ _ _
      rw [pbcZ1NF_def, pbcZ10_def]
      rw [smul_smul, mul_inv_cancel₀ hμ2_ne, one_smul, smul_sub, ← map_smul, ← hχ_smul,
        ← hχ_t_smul, hpr, hduh_t]
      abel
    have hp1 : ‖phaseCast N r σ' s σ' (z_r t - ψa_r t - (μ ^ 2) • pbcZ1NF α y ψa_r t)‖ ≤
        C_rem2 * μ ^ (2 + (1 : ℝ)) := by
      rw [hcast_norm s (r - 1) (by dsimp [r]; ring)]
      simpa only [hφ_r_eq, z_r, Φ, ψa_r] using hrem2_bd
    have hrs_eq : r - s = 1 := by dsimp [r]; ring
    have hp2 : ‖phaseCast N r σ' s σ' (phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) t
          (y₀_r - ψa_r 0 + (phaseSymplecticForm N r σ').hamiltonianVectorField
            (chi10PBC α) (ψa_r 0)))‖ ≤
        C_init * μ ^ (2 + (1 : ℝ)) := by
      rw [phaseCast_phaseRotation, (isUnitaryGroupGenerator_phaseRotation N s σ' _).norm_map]
      dsimp only [ψa_r]
      rw [nlsPsiApprox_zero]
      simpa only [hφ20, hrs_eq] using hinit_bd
    have hp3 : ‖phaseCast N r σ' s σ' (phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) t
          (∫ s' in (0 : ℝ)..t, phaseRotation N r σ' (fun k ↦ modeFreq N a k.1) (-s')
            ((phaseSymplecticForm N r σ').hamiltonianVectorField
                (kgNormalFormPBC ha0.le ha1 α β) (y s') -
              (phaseSymplecticForm N r σ').hamiltonianVectorField
                (kgNormalFormPBC ha0.le ha1 α β) (ψa_r s') +
              (phaseSymplecticForm N r σ').hamiltonianVectorField
                (kgRemainderPBC ha0.le ha1 α β) (y s') +
              (nlsDispErr N hr1 hσ' ha0.le φ_curve s' +
                (phaseSymplecticForm N r σ').hamiltonianVectorField
                  (hamZrPBC ha0.le ha1 α β) (ψa_r s')))))‖ ≤
        (C_int * T) * μ ^ (3 - b) :=
      (norm_phaseCast_le (by dsimp [r]; linarith) le_rfl _).trans
        (((isUnitaryGroupGenerator_phaseRotation N r σ' _).norm_map t _).le.trans hint_bd)
    have hp4 : ‖phaseCast N r σ' s σ'
          ((phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α) (ψa_r t) -
            (phaseSymplecticForm N r σ').hamiltonianVectorField (chi10PBC α)
              (harmonicFlow N r σ' t z₀_r))‖ ≤
        C_dr * μ ^ (3 - b) :=
      (norm_phaseCast_le (by dsimp [r]; linarith) le_rfl _).trans hdr_bd
    have hcast_lhs : (μ ^ 2)⁻¹ • (z t - μ • nlsZApprox N hs1 hσ' a φ_s t) -
        pbcZ10 N hs1 hσ' a α (φ_s 0) t =
        (μ ^ 2)⁻¹ • phaseCast N r σ' s σ'
          (z_r t - ψa_r t - (μ ^ 2) • pbcZ10 N hr1 hσ' a α (φ_r 0) t) := by
      have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_posN.ne'
      have hψa_cast : phaseCast N r σ' s σ' (ψa_r t) = μ • nlsZApprox N hs1 hσ' a φ_s t := by
        rw [← nlsPsiApprox_def, phaseCast_nlsPsiApprox N hs1 hσ' (by dsimp [r]; linarith) le_rfl]
        rw [show (fun τ ↦ AnalyticCircleSobolev.inclusion (by dsimp [r]; linarith : s ≤ r) le_rfl
            (φ_r τ)) = φ_s from funext fun τ ↦ by ext k; simp [φ_r, φ_s]]
      have hz10_cast : phaseCast N r σ' s σ' (pbcZ10 N hr1 hσ' a α (φ_r 0) t) =
          pbcZ10 N hs1 hσ' a α (φ_s 0) t := by
        rw [phaseCast_pbcZ10 hr1 hσ' hs1 hσ' α (φ_r 0) (by dsimp [r]; linarith) le_rfl t]
        rw [show AnalyticCircleSobolev.inclusion (by dsimp [r]; linarith : s ≤ r) le_rfl (φ_r 0) =
            φ_s 0 by ext k; simp [φ_r, φ_s]]
      dsimp only [z]
      rw [map_sub, map_sub, hψa_cast, map_smul, hz10_cast, smul_sub, smul_sub, smul_sub]
      congr 1
      rw [smul_smul, inv_mul_cancel₀ hμ2_ne, one_smul]
    have htot_r : ‖phaseCast N r σ' s σ'
          (z_r t - ψa_r t - (μ ^ 2) • pbcZ10 N hr1 hσ' a α (φ_r 0) t)‖ ≤
        (C_int * T + C_dr) * μ ^ (3 - b) + (C_rem2 + C_init) * μ ^ (2 + (1 : ℝ)) := by
      rw [hsplit_r, map_add, map_add, map_add]
      have h12 := (norm_add_le _ _).trans (add_le_add hp1 hp2)
      have h123 := (norm_add_le _ _).trans (add_le_add h12 hp3)
      have h1234 := (norm_add_le _ _).trans (add_le_add h123 hp4)
      exact h1234.trans_eq (by ring)
    rw [hcast_lhs, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg μ))]
    have hpow_b : (μ ^ 2)⁻¹ * μ ^ (3 - b) = μ ^ (1 - b) := by
      rw [← Real.rpow_natCast μ 2, ← Real.rpow_neg hμ_posN.le, ← Real.rpow_add hμ_posN]
      congr 1; norm_num; ring
    have hpow_1 : (μ ^ 2)⁻¹ * μ ^ (2 + (1 : ℝ)) = μ ^ (1 : ℝ) := by
      rw [← Real.rpow_natCast μ 2, ← Real.rpow_neg hμ_posN.le, ← Real.rpow_add hμ_posN]
      congr 1; norm_num
    have hA_nn : 0 ≤ C_int * T + C_dr := add_nonneg (mul_nonneg hCint_nn hT) hCdr_nn
    have hB_nn : 0 ≤ C_rem2 + C_init := add_nonneg hCrem2_nn hCinit_nn
    have hstep1 := mul_le_mul_of_nonneg_left htot_r (inv_nonneg.2 (sq_nonneg μ))
    rw [mul_add, mul_left_comm _ (C_int * T + C_dr), hpow_b,
      mul_left_comm _ (C_rem2 + C_init), hpow_1] at hstep1
    have h1 : C_int * T + C_dr ≤ C_short := le_add_of_nonneg_right hB_nn
    have h2 : C_rem2 + C_init ≤ C_short := le_add_of_nonneg_left hA_nn
    have hμ_le_b : μ ^ (1 : ℝ) ≤ μ ^ (1 - b) :=
      Real.rpow_le_rpow_of_exponent_ge hμ_posN hμ1 (by linarith)
    have hp1' : 0 ≤ μ ^ (1 - b) := Real.rpow_nonneg hμ_posN.le _
    calc (μ ^ 2)⁻¹ * ‖phaseCast N r σ' s σ'
          (z_r t - ψa_r t - μ ^ 2 • pbcZ10 N hr1 hσ' a α (φ_r 0) t)‖
        ≤ (C_int * T + C_dr) * μ ^ (1 - b) + (C_rem2 + C_init) * μ ^ (1 : ℝ) := hstep1
      _ ≤ C_short * μ ^ (1 - b) + C_short * μ ^ (1 - b) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hp1')
            ((mul_le_mul_of_nonneg_left hμ_le_b hB_nn).trans
              (mul_le_mul_of_nonneg_right h2 hp1'))
      _ = (2 * C_short) * μ ^ (1 - b) := by ring

end Papers.arxiv_0802_2211

end

