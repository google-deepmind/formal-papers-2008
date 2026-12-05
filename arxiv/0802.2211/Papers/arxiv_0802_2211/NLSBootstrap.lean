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

public import Papers.arxiv_0802_2211.NLSDuhamelComparison

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Normal-Form Flow Bootstrap and Trajectory Helpers for Section 4

This module provides the shared dynamical and analytic infrastructure for Lemma 4.1 (`PBC` and
`DBC`) of Bambusi, Carati, and Penati (`arXiv:0802.2211v1`) under standard Lean axioms:

* `Papers.«arxiv-0802.2211».hasDerivAt_phaseCast_hamTotalPBC` &
  `Papers.«arxiv-0802.2211».hasDerivAt_phaseCast_hamTotal`: transport of Klein–Gordon
  trajectories across `phaseCast`.
* `Papers.«arxiv-0802.2211».gronwallBound_le_exp_mul`: uniform exponential upper bound on
  `gronwallBound` covering both `L = 0` and `L > 0`.
* `Papers.«arxiv-0802.2211».norm_fderiv_hamiltonianVectorField_le_of_ball`: global `fderiv`
  bound `3 K ‖w‖²` for degree-`4` homogeneous Hamiltonian vector fields.
* `Papers.«arxiv-0802.2211».cutoffHamFlow_duhamel_bootstrap`: two-sided first-exit
  Duhamel–Grönwall bootstrap for `cutoffHamFlow` on `[-T_dom, T_dom]`.
* Helpers for rescaled Fourier smoothness, `nlsPsiApprox` / `nlsDispErr` continuity, and
  `AnalyticCircleSobolev` index casting.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

/-- Any `HasDerivAt` trajectory of `hamTotalPBC` transports cleanly along `phaseCast`. -/
theorem hasDerivAt_phaseCast_hamTotalPBC {N : ℕ} {s₁ σ₁ s₂ σ₂ a α β : ℝ}
    {z : ℝ → PhaseSpace N s₁ σ₁} {t : ℝ}
    (hz : HasDerivAt z ((phaseSymplecticForm N s₁ σ₁).hamiltonianVectorField
      (hamTotalPBC a α β) (z t)) t) :
    HasDerivAt (fun τ ↦ phaseCast N s₁ σ₁ s₂ σ₂ (z τ))
      ((phaseSymplecticForm N s₂ σ₂).hamiltonianVectorField (hamTotalPBC a α β)
        (phaseCast N s₁ σ₁ s₂ σ₂ (z t))) t := by
  let L : PhaseSpace N s₁ σ₁ →L[ℝ] PhaseSpace N s₂ σ₂ :=
    (phaseCast N s₁ σ₁ s₂ σ₂).toLinearMap.toContinuousLinearMap
  have hc := L.hasFDerivAt.comp_hasDerivAt t hz
  refine hc.congr_deriv ?_
  refine hamiltonianVectorField_phaseCast ((contDiff_hamTotalPBC a α β).differentiable (by simp))
    (fun w ↦ ?_) (z t)
  simp only [hamTotalPBC_def, hamH0_def, hamH00_def, hamH01_def, hamH1PBC_def, hamH2_def,
    phaseCast_fst, phaseCast_snd, toSiteSeq_weightedCast]

/-- Any `HasDerivAt` trajectory of `hamTotal` transports cleanly along `phaseCast`. -/
theorem hasDerivAt_phaseCast_hamTotal {N : ℕ} {s₁ σ₁ s₂ σ₂ a α β : ℝ}
    {z : ℝ → PhaseSpace N s₁ σ₁} {t : ℝ}
    (hz : HasDerivAt z ((phaseSymplecticForm N s₁ σ₁).hamiltonianVectorField
      (hamTotal a α β) (z t)) t) :
    HasDerivAt (fun τ ↦ phaseCast N s₁ σ₁ s₂ σ₂ (z τ))
      ((phaseSymplecticForm N s₂ σ₂).hamiltonianVectorField (hamTotal a α β)
        (phaseCast N s₁ σ₁ s₂ σ₂ (z t))) t := by
  let L : PhaseSpace N s₁ σ₁ →L[ℝ] PhaseSpace N s₂ σ₂ :=
    (phaseCast N s₁ σ₁ s₂ σ₂).toLinearMap.toContinuousLinearMap
  have hc := L.hasFDerivAt.comp_hasDerivAt t hz
  refine hc.congr_deriv ?_
  refine hamiltonianVectorField_phaseCast ((contDiff_hamTotal a α β).differentiable (by simp))
    (fun w ↦ ?_) (z t)
  simp only [hamTotal_def, hamH0_def, hamH00_def, hamH01_def, hamH1_def, hamH2_def,
    phaseCast_fst, phaseCast_snd, toSiteSeq_weightedCast]

/-- Uniform exponential bound for `gronwallBound` covering both `L = 0` and `L > 0`. -/
theorem gronwallBound_le_exp_mul {K L ε t : ℝ} (_hK : 0 ≤ K) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (_ht : 0 ≤ t) :
    gronwallBound K L ε t ≤ Real.exp (L * t) * (K + ε * t) := by
  by_cases hL0 : L = 0
  · subst hL0
    rw [gronwallBound_K0, zero_mul, Real.exp_zero, one_mul]
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    rw [gronwallBound_of_K_ne_0 hL0]
    have hexp_pos : 0 < Real.exp (L * t) := Real.exp_pos (L * t)
    have h1 : 1 - L * t ≤ Real.exp (-(L * t)) := by linarith [Real.add_one_le_exp (-(L * t))]
    have h2 : (1 - L * t) * Real.exp (L * t) ≤ 1 := by
      calc (1 - L * t) * Real.exp (L * t)
          ≤ Real.exp (-(L * t)) * Real.exp (L * t) :=
            mul_le_mul_of_nonneg_right h1 hexp_pos.le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsub : Real.exp (L * t) - 1 ≤ L * t * Real.exp (L * t) := by linarith
    have hdiv : ε / L * (Real.exp (L * t) - 1) ≤ ε * t * Real.exp (L * t) := by
      calc ε / L * (Real.exp (L * t) - 1)
          ≤ ε / L * (L * t * Real.exp (L * t)) :=
            mul_le_mul_of_nonneg_left hsub (div_nonneg hε hL)
        _ = ε * t * Real.exp (L * t) := by field_simp [hLpos.ne']
    linarith

/-- Global `fderiv` bound for a degree-`4` homogeneous Hamiltonian `Z` from a ball bound. -/
theorem norm_fderiv_hamiltonianVectorField_le_of_ball {N : ℕ} {s σ R K : ℝ}
    {Z : PhaseSpace N s σ → ℝ} (hZ : IsHomogHamClass N s σ 2 Z) (hR : 0 < R)
    (hBall : ∀ z ∈ Metric.ball (0 : PhaseSpace N s σ) R,
      ‖(phaseSymplecticForm N s σ).hamiltonianVectorField Z z‖ ≤ K * ‖z‖ ^ 3) :
    hamVecNorm N s σ Z ≤ K ∧
      ∀ w : PhaseSpace N s σ,
        ‖fderiv ℝ ((phaseSymplecticForm N s σ).hamiltonianVectorField Z) w‖ ≤ 3 * K * ‖w‖ ^ 2 := by
  have hGlob : ∀ z : PhaseSpace N s σ,
      ‖(phaseSymplecticForm N s σ).hamiltonianVectorField Z z‖ ≤ K * ‖z‖ ^ 3 := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [hZ.hamiltonianVectorField_zero]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let c : ℝ := (R / 2) / ‖z‖
      have hc : 0 < c := by positivity
      have hcz : c • z ∈ Metric.ball (0 : PhaseSpace N s σ) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.le]
        dsimp [c]; field_simp [hzn.ne']; linarith
      have hb := hBall (c • z) hcz
      rw [hZ.hamiltonianVectorField_smul, norm_smul, norm_smul, Real.norm_of_nonneg hc.le,
        Real.norm_of_nonneg (pow_nonneg hc.le 3), mul_pow] at hb
      have hc3 : 0 < c ^ 3 := pow_pos hc 3
      nlinarith
  have hNorm : hamVecNorm N s σ Z ≤ K := (hZ.hamVecNorm_le_iff K).2 hGlob
  refine ⟨hNorm, fun w ↦ ?_⟩
  obtain ⟨M, ⟨hMsymm, hM⟩, -⟩ := hZ.existsUnique_symmVecField
  have hXeq : (phaseSymplecticForm N s σ).hamiltonianVectorField Z = fun y ↦ M (fun _ ↦ y) :=
    funext hM
  have hd := hasFDerivAt_symmMultilinear_diag (d := 2) M hMsymm w
  rw [← hXeq] at hd
  rw [hd.fderiv]
  have hK0 : 0 ≤ K := (hamVecNorm_nonneg N s σ Z).trans hNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (M := 3 * K * ‖w‖ ^ 2)
    (mul_nonneg (mul_nonneg (by norm_num) hK0) (sq_nonneg _)) fun v ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.curryLeft_apply, norm_smul,
    Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ) + 1)]
  let varg : Fin 3 → PhaseSpace N s σ := Fin.cons v (fun _ : Fin 2 ↦ w)
  have hpol := norm_symmMultilinear_le_homogPolyNorm (d := 3) (by omega) M hMsymm varg
  have hprod : (∏ i : Fin 3, ‖varg i‖) = ‖v‖ * ‖w‖ ^ 2 := by
    rw [Fin.prod_univ_succ]; simp [varg]
  rw [← hXeq, ← hamVecNorm_def, hprod] at hpol
  have h1 : 3 * ‖M varg‖ ≤ 3 * (K * (‖v‖ * ‖w‖ ^ 2)) := by
    calc 3 * ‖M varg‖ ≤ 3 * (hamVecNorm N s σ Z * (‖v‖ * ‖w‖ ^ 2)) := by linarith
      _ ≤ 3 * (K * (‖v‖ * ‖w‖ ^ 2)) := by gcongr
  calc ((2 : ℝ) + 1) * ‖M varg‖ = 3 * ‖M varg‖ := by ring
    _ ≤ 3 * (K * (‖v‖ * ‖w‖ ^ 2)) := h1
    _ = 3 * K * ‖w‖ ^ 2 * ‖v‖ := by ring

theorem contDiff_kgRemainderPBC {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) (hT_cd : ContDiff ℝ ∞ (kgTransformPBC (N := N) (s := s) (σ := σ) ha0 ha1 α β)) :
    ContDiff ℝ ∞ (kgRemainderPBC (N := N) (s := s) (σ := σ) ha0 ha1 α β) := by
  have hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
  let L := (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
  let hH1' := (isHomogHamClass_hamH1PBC N s σ α).comp_clm L
  have hsol : homologSol1 ha0 ha1 hH1'.neg =
      homologSol1 ha0 ha1 (isHomog_hamH1ResPBC N s σ a ha0 α).neg :=
    eq_homologSol1_of_poissonBracket_eq ha0 ha1 (isHomog_hamH1ResPBC N s σ a ha0 α).neg
      (isHomogHamClass_homologSol1 ha0 ha1 hH1'.neg) fun y ↦ by
      rw [poissonBracket_hamH0Rescaled_homologSol1 ha0 ha1 hH1'.neg]
      change -(hamH1PBC α (L y)) = -(hamH1ResPBC ha0 α y)
      rw [hamH1ResPBC_def]; rfl
  have heq : kgRemainderPBC (N := N) (s := s) (σ := σ) ha0 ha1 α β = fun z ↦
      (hamH0Rescaled N s σ a ha0 (kgTransformPBC ha0 ha1 α β z) +
        hamH1ResPBC ha0 α (kgTransformPBC ha0 ha1 α β z) +
        hamH2Res ha0 β (kgTransformPBC ha0 ha1 α β z)) -
      hamH0Rescaled N s σ a ha0 z -
      (hamZ0 α β z + hamZrPBC ha0 ha1 α β z) := funext fun z ↦ by
    rw [kgRemainderPBC_def, birkhoffRemainder_def, ← kgTransformPBC_def,
      ← birkhoffNormalForm_PBC_eq_add ha0 ha1 α β z, birkhoffNormalForm_def,
      birkhoffNormalForm_def]
    simp only [hsol,
      show hamH1ResPBC (N := N) (s := s) (σ := σ) ha0 α = fun w ↦ hamH1PBC α (L w) from
        funext fun w ↦ by rw [hamH1ResPBC_def]; rfl,
      show hamH2Res (N := N) (s := s) (σ := σ) ha0 β =
          fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha0 w) from
        funext (hamH2Res_def ha0 β)]
    rfl
  rw [heq]
  have h1 : ContDiff ℝ ∞ fun z : PhaseSpace N s σ ↦
      hamH0Rescaled N s σ a ha0 (kgTransformPBC ha0 ha1 α β z) +
        hamH1ResPBC ha0 α (kgTransformPBC ha0 ha1 α β z) +
        hamH2Res ha0 β (kgTransformPBC ha0 ha1 α β z) :=
    ((((contDiff_hamH0Rescaled N s σ a ha0).of_le hle).comp hT_cd).add
      (((isHomog_hamH1ResPBC N s σ a ha0 α).contDiff.of_le hle).comp hT_cd)).add
      (((isHomog_hamH2Res N s σ a ha0 β).contDiff.of_le hle).comp hT_cd)
  exact (h1.sub ((contDiff_hamH0Rescaled N s σ a ha0).of_le hle)).sub
    (((isHomogHamClass_hamZ0 N s σ α β).contDiff.of_le hle).add
      ((isHomogHamClass_hamZrPBC ha0 ha1 α β).contDiff.of_le hle))

theorem isHomogHamClass_kgNormalFormSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) :
    IsHomogHamClass N s σ 2 (kgNormalFormSkew (N := N) (s := s) (σ := σ) ha0 ha1 α β) := by
  have h0 : IsHomogHamClass N s σ 2
      (fun w ↦ (α ^ 2) * hamZ0 (-1) 0 (skewProj N s σ w) + hamZ0 0 β w +
        hamZrSkew ha0 ha1 α β w) :=
    (((isHomogHamClass_hamZ0 N s σ (-1) 0).comp_clm (skewProj N s σ)).const_mul (α ^ 2) |>.add
      (isHomogHamClass_hamZ0 N s σ 0 β)).add (isHomogHamClass_hamZrSkew ha0 ha1 α β)
  convert h0 using 1
  ext w
  simp only [kgNormalFormSkew_def, hamZ0Skew_def, hamZ0_def, nlsGammaTilde_def]
  ring

theorem contDiff_kgRemainderSkew {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1 / 3)
    (α β : ℝ) (hT_cd : ContDiff ℝ ∞ (kgTransformSkew (N := N) (s := s) (σ := σ) ha0 ha1 α β)) :
    ContDiff ℝ ∞ (kgRemainderSkew (N := N) (s := s) (σ := σ) ha0 ha1 α β) := by
  have hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
  have hZ := isHomogHamClass_kgNormalFormSkew (N := N) (s := s) (σ := σ) ha0 ha1 α β
  let L := (fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap
  let hH1' := (isHomogHamClass_hamH1Skew N s σ α).comp_clm L
  have hsol : homologSol1 ha0 ha1 hH1'.neg =
      homologSol1 ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α).neg :=
    eq_homologSol1_of_poissonBracket_eq ha0 ha1 (isHomog_hamH1ResSkew N s σ a ha0 α).neg
      (isHomogHamClass_homologSol1 ha0 ha1 hH1'.neg) fun y ↦ by
      rw [poissonBracket_hamH0Rescaled_homologSol1 ha0 ha1 hH1'.neg]
      change -(hamH1Skew α (L y)) = -(hamH1ResSkew ha0 α y)
      rw [hamH1ResSkew_def]; rfl
  have heq : kgRemainderSkew (N := N) (s := s) (σ := σ) ha0 ha1 α β = fun z ↦
      (hamH0Rescaled N s σ a ha0 (kgTransformSkew ha0 ha1 α β z) +
        hamH1ResSkew ha0 α (kgTransformSkew ha0 ha1 α β z) +
        hamH2Res ha0 β (kgTransformSkew ha0 ha1 α β z)) -
      hamH0Rescaled N s σ a ha0 z - kgNormalFormSkew ha0 ha1 α β z := funext fun z ↦ by
    rw [kgRemainderSkew_def, birkhoffRemainder_def, ← kgTransformSkew_def, kgNormalFormSkew_def]
    dsimp only
    rw [← birkhoffNormalForm_Skew_eq_add ha0 ha1 α β z, birkhoffNormalForm_def,
      birkhoffNormalForm_def]
    simp only [hsol,
      show hamH1ResSkew (N := N) (s := s) (σ := σ) ha0 α = fun w ↦ hamH1Skew α (L w) from
        funext fun w ↦ by rw [hamH1ResSkew_def]; rfl,
      show hamH2Res (N := N) (s := s) (σ := σ) ha0 β =
          fun w ↦ hamH2 β (fromRescaledFourier N s σ a ha0 w) from
        funext (hamH2Res_def ha0 β)]
    rfl
  rw [heq]
  have h1 : ContDiff ℝ ∞ fun z : PhaseSpace N s σ ↦
      hamH0Rescaled N s σ a ha0 (kgTransformSkew ha0 ha1 α β z) +
        hamH1ResSkew ha0 α (kgTransformSkew ha0 ha1 α β z) +
        hamH2Res ha0 β (kgTransformSkew ha0 ha1 α β z) :=
    ((((contDiff_hamH0Rescaled N s σ a ha0).of_le hle).comp hT_cd).add
      (((isHomog_hamH1ResSkew N s σ a ha0 α).contDiff.of_le hle).comp hT_cd)).add
      (((isHomog_hamH2Res N s σ a ha0 β).contDiff.of_le hle).comp hT_cd)
  exact (h1.sub ((contDiff_hamH0Rescaled N s σ a ha0).of_le hle)).sub (hZ.contDiff.of_le hle)

theorem contDiff_fromRescaledFourier_comp {N : ℕ} {s σ a : ℝ} (ha0 : 0 ≤ a)
    {Φ : PhaseSpace N s σ → PhaseSpace N s σ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (fun w ↦ fromRescaledFourier N s σ a ha0 (Φ w)) :=
  ((fromRescaledFourier N s σ a ha0).toLinearMap.toContinuousLinearMap.contDiff).comp hΦ

lemma scaled_time_mem_Icc {a μ T θ : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hθ : θ ∈ Set.Icc (-(T / (a * μ ^ 2))) (T / (a * μ ^ 2))) :
    a * μ ^ 2 * θ ∈ Set.Icc (-T) T := by
  have ham : 0 < a * μ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · calc -T = (a * μ ^ 2) * (-(T / (a * μ ^ 2))) := by field_simp [ham.ne']
      _ ≤ (a * μ ^ 2) * θ := mul_le_mul_of_nonneg_left hθ.1 ham.le
  · calc (a * μ ^ 2) * θ ≤ (a * μ ^ 2) * (T / (a * μ ^ 2)) := mul_le_mul_of_nonneg_left hθ.2 ham.le
      _ = T := by field_simp [ham.ne']

lemma hamiltonianVectorField_hamH0Rescaled_eq_phaseGenerator (N : ℕ) (s σ a : ℝ) (ha : 0 ≤ a)
    (w : PhaseSpace N s σ) :
    (phaseSymplecticForm N s σ).hamiltonianVectorField (hamH0Rescaled N s σ a ha) w =
      phaseGenerator N s σ (fun k ↦ modeFreq N a k.1) w := by
  rw [hamiltonianVectorField_hamH0Rescaled]
  ext k <;> simp [phaseGenerator_fst_coeff, phaseGenerator_snd_coeff]

/-- Adapts the `(r - 2)` derivative hypothesis of `exists_twoSidedPeriodicNLS_*` at `r = s + 4`
to index `s + 2`. -/
theorem hasDerivAt_inclusion_add_two {s σ' γ T₀ : ℝ} (hs4 : 1 / 2 < s + 4) (hσ' : 0 ≤ σ')
    (φ_curve : ℝ → AnalyticCircleSobolev (s + 4) σ')
    (hder : ∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion
        (by linarith : (s + 4) - 2 ≤ s + 4) le_rfl (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic
          (by linarith : ((s + 4) - 2) + 2 ≤ s + 4) (φ_curve τ) +
        (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion
          (by linarith : (s + 4) - 2 ≤ s + 4) le_rfl
          (analyticCubic hs4 hσ' (φ_curve τ))) τ) :
    ∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion
        (by linarith : s + 2 ≤ s + 4) le_rfl (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic
          (by linarith : (s + 2) + 2 ≤ s + 4) (φ_curve τ) +
        (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion
          (by linarith : s + 2 ≤ s + 4) le_rfl
          (analyticCubic hs4 hσ' (φ_curve τ))) τ := by
  intro τ hτ
  let inc_cast : AnalyticCircleSobolev ((s + 4) - 2) σ' →L[ℂ] AnalyticCircleSobolev (s + 2) σ' :=
    AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ (s + 4) - 2) le_rfl
  have hc := (inc_cast.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ (hder τ hτ)
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ' ↦ ?_) |>.congr_deriv ?_
  · ext k; simp [inc_cast]
  · ext k
    simp only [ContinuousLinearMap.coe_restrictScalars', AnalyticCircleSobolev.coeff_add,
      AnalyticCircleSobolev.coeff_smul, AnalyticCircleSobolev.coeff_inclusion, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, coeff_laplacianAnalytic, inc_cast]

theorem continuous_nlsPsiApprox (N : ℕ) {r σ : ℝ} (hr : 1 / 2 < r) (hσ : 0 ≤ σ) (a : ℝ)
    {φ_sob : ℝ → AnalyticCircleSobolev r σ} (hφ : Continuous φ_sob) :
    Continuous (nlsPsiApprox N hr hσ a φ_sob) := by
  have heq : nlsPsiApprox N hr hσ a φ_sob = fun θ : ℝ ↦ latticeSpacing N • gridEmbed N hr hσ
      (Complex.exp (Complex.I * (θ : ℂ)) • φ_sob (a * latticeSpacing N ^ 2 * θ)) :=
    funext fun θ ↦ by rw [nlsPsiApprox_def, nlsZApprox_def]
  rw [heq]
  have hc : Continuous fun θ : ℝ ↦
      Complex.exp (Complex.I * (θ : ℂ)) • φ_sob (a * latticeSpacing N ^ 2 * θ) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (hφ.comp (continuous_const.mul continuous_id))
  exact ((gridEmbed N hr hσ).continuous.comp hc).const_smul (latticeSpacing N)

theorem continuousOn_nlsDispErr (N : ℕ) {s σ' a α β T : ℝ} (hs : 1 / 2 < s) (hσ' : 0 ≤ σ')
    (ha0 : 0 < a) (φ_curve : ℝ → AnalyticCircleSobolev (s + 4) σ') (hφ_cont : Continuous φ_curve)
    (hφ_der : ∀ τ ∈ Set.Icc (-T) T, HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
        (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_curve τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < s + 4) hσ' (φ_curve τ))) τ) :
    ContinuousOn (fun θ ↦ nlsDispErr N hs hσ' ha0.le φ_curve θ)
      (Set.Icc (-(T / (a * latticeSpacing N ^ 2))) (T / (a * latticeSpacing N ^ 2))) := by
  let μ := latticeSpacing N
  have hμ : 0 < μ := latticeSpacing_pos N
  let inc0 := AnalyticCircleSobolev.inclusion (t := s) (s := s + 4) (τ := σ') (σ := σ')
    (by linarith) le_rfl
  let inc1 := AnalyticCircleSobolev.inclusion (t := s) (s := s + 2) (τ := σ') (σ := σ')
    (by linarith) le_rfl
  let inc2 := AnalyticCircleSobolev.inclusion (t := s + 2) (s := s + 4) (τ := σ') (σ := σ')
    (by linarith) le_rfl
  let ψa : ℝ → PhaseSpace N s σ' :=
    nlsPsiApprox N hs hσ' a fun τ ↦ inc0 (φ_curve τ)
  let g : ℝ → PhaseSpace N s σ' := fun θ ↦
    let τ := a * μ ^ 2 * θ
    μ • gridEmbed N hs hσ' (Complex.exp (Complex.I * (θ : ℂ)) •
      ((a * μ ^ 2) • inc1 (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4)
        (φ_curve τ) + (Complex.I * (nlsGamma a α β : ℂ)) • inc2
        (analyticCubic (by linarith : 1 / 2 < s + 4) hσ' (φ_curve τ)))) +
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) • inc0 (φ_curve τ))
  have hg_cont : Continuous g := by
    have hτ : Continuous fun θ : ℝ ↦ a * μ ^ 2 * θ := continuous_const.mul continuous_id
    have hφτ : Continuous fun θ : ℝ ↦ φ_curve (a * μ ^ 2 * θ) := hφ_cont.comp hτ
    have hlap : Continuous fun θ : ℝ ↦
        laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_curve (a * μ ^ 2 * θ)) :=
      (laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4)).continuous.comp hφτ
    have hcub : Continuous fun θ : ℝ ↦
        analyticCubic (by linarith : 1 / 2 < s + 4) hσ' (φ_curve (a * μ ^ 2 * θ)) :=
      (continuous_analyticCubic (by linarith : 1 / 2 < s + 4) hσ').comp hφτ
    let hd2 : ℝ → AnalyticCircleSobolev (s + 2) σ' := fun θ ↦
      -(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4)
        (φ_curve (a * μ ^ 2 * θ)) +
      (Complex.I * (nlsGamma a α β : ℂ)) • inc2
        (analyticCubic (by linarith : 1 / 2 < s + 4) hσ' (φ_curve (a * μ ^ 2 * θ)))
    have hd2_cont : Continuous hd2 := by
      have hL : Continuous fun θ : ℝ ↦
          -(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4)
            (φ_curve (a * μ ^ 2 * θ)) := hlap.const_smul (-(Complex.I / 2))
      have hR : Continuous fun θ : ℝ ↦ (Complex.I * (nlsGamma a α β : ℂ)) •
          inc2 (analyticCubic (by linarith : 1 / 2 < s + 4) hσ' (φ_curve (a * μ ^ 2 * θ))) :=
        (inc2.continuous.comp hcub).const_smul (Complex.I * (nlsGamma a α β : ℂ))
      exact hL.add hR
    let hexp : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))
    have hexp_cont : Continuous hexp :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have h1 : Continuous fun θ : ℝ ↦ hexp θ • ((a * μ ^ 2) • inc1 (hd2 θ)) :=
      hexp_cont.smul ((inc1.continuous.comp hd2_cont).const_smul (a * μ ^ 2))
    have h2 : Continuous fun θ : ℝ ↦ (Complex.I * hexp θ) • inc0 (φ_curve (a * μ ^ 2 * θ)) :=
      (continuous_const.mul hexp_cont).smul (inc0.continuous.comp hφτ)
    exact ((gridEmbed N hs hσ').continuous.comp (h1.add h2)).const_smul μ
  have hψa_cont : Continuous ψa := continuous_nlsPsiApprox N hs hσ' a (inc0.continuous.comp hφ_cont)
  have hX0_cont : Continuous fun θ ↦
      (phaseSymplecticForm N s σ').hamiltonianVectorField
        (hamH0Rescaled N s σ' a ha0.le) (ψa θ) :=
    ((phaseSymplecticForm N s σ').contDiff_hamiltonianVectorField (n := 1)
      ((contDiff_hamH0Rescaled N s σ' a ha0.le).of_le (le_top : (1 + 1 : ℕ∞ω) ≤ ⊤))).continuous.comp
      hψa_cont
  have hZ0_cont : Continuous fun θ ↦
      (phaseSymplecticForm N s σ').hamiltonianVectorField (hamZ0 α β) (ψa θ) :=
    (isHomogHamClass_hamZ0 N s σ' α β).contDiff_hamiltonianVectorField.continuous.comp hψa_cont
  refine ((hX0_cont.add hZ0_cont).sub hg_cont).continuousOn.congr fun θ hθ ↦ ?_
  have hτ_mem : a * μ ^ 2 * θ ∈ Set.Icc (-T) T := scaled_time_mem_Icc ha0 hμ hθ
  have hda := hasDerivAt_nlsPsiApprox N hs hσ' ha0 φ_curve hφ_der hτ_mem
  have hd_g : HasDerivAt ψa (g θ) θ := by
    have hτ_der : HasDerivAt (fun r : ℝ ↦ a * μ ^ 2 * r) (a * μ ^ 2) θ := by
      simpa using (hasDerivAt_id θ).const_mul (a * μ ^ 2)
    have hφ_sub : HasDerivAt (fun r : ℝ ↦ inc0 (φ_curve (a * μ ^ 2 * r)))
        ((a * μ ^ 2) • inc1 (-(Complex.I / 2) • laplacianAnalytic
          (by linarith : (s + 2) + 2 ≤ s + 4) (φ_curve (a * μ ^ 2 * θ)) +
          (Complex.I * (nlsGamma a α β : ℂ)) • inc2
            (analyticCubic (by linarith : 1 / 2 < s + 4) hσ' (φ_curve (a * μ ^ 2 * θ))))) θ := by
      have hcomp := ((inc1.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        (a * μ ^ 2 * θ) (hφ_der _ hτ_mem)).scomp θ hτ_der
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
      ext k
      simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        AnalyticCircleSobolev.coeff_inclusion, inc0, inc1]
    have hexp_der : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
      simpa [mul_comm] using
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
          (hasDerivAt_id θ)).const_mul Complex.I).cexp
    have hsm := ((gridEmbed N hs hσ').hasFDerivAt.comp_hasDerivAt θ
      (hexp_der.smul hφ_sub)).const_smul μ
    refine hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only [ψa]
    rw [nlsPsiApprox_def, nlsZApprox_def]
    rfl
  have heq := hda.unique hd_g
  change nlsDispErr N hs hσ' ha0.le φ_curve θ =
    (phaseSymplecticForm N s σ').hamiltonianVectorField
      (hamH0Rescaled N s σ' a ha0.le) (ψa θ) +
    (phaseSymplecticForm N s σ').hamiltonianVectorField (hamZ0 α β) (ψa θ) - g θ
  rw [← heq]
  abel

/-- Two-sided first-exit Duhamel–Grönwall bootstrap for `cutoffHamFlow` on `[-T_dom, T_dom]`. -/
theorem cutoffHamFlow_duhamel_bootstrap {N : ℕ} {s σ' a : ℝ}
    {H_nf H_Z H_R : PhaseSpace N s σ' → ℝ} (hH_nf : ContDiff ℝ 2 H_nf)
    (hZ_cl : IsHomogHamClass N s σ' 2 H_Z) {R_kg C ρ₁ C_R ρ_a ρ_osc T_dom : ℝ}
    (hT : 0 ≤ T_dom) (hC : 0 < C) (hρ₁ : 0 ≤ ρ₁) (hCR : 0 ≤ C_R) (hρa : 0 ≤ ρ_a)
    (hρo : 0 ≤ ρ_osc) (h2CR : 2 * C < R_kg)
    (hZ_nf : ∀ w : PhaseSpace N s σ',
      ‖fderiv ℝ ((phaseSymplecticForm N s σ').hamiltonianVectorField H_Z) w‖ ≤
        3 * ρ₁ * ‖w‖ ^ 2)
    (hR_bd : ∀ y ∈ Metric.ball (0 : PhaseSpace N s σ') R_kg,
      ‖(phaseSymplecticForm N s σ').hamiltonianVectorField H_R y‖ ≤ C_R * ‖y‖ ^ 4)
    {S_inv : Set (PhaseSpace N s σ')}
    (hX_split : ∀ y ∈ S_inv,
      (phaseSymplecticForm N s σ').hamiltonianVectorField H_nf y =
        phaseGenerator N s σ' (fun k ↦ modeFreq N a k.1) y +
          (phaseSymplecticForm N s σ').hamiltonianVectorField H_Z y +
          (phaseSymplecticForm N s σ').hamiltonianVectorField H_R y)
    {y₀ : PhaseSpace N s σ'}
    (hS_flow : ∀ t : ℝ,
      cutoffHamFlow (phaseSymplecticForm N s σ') hH_nf (by linarith : 0 < R_kg) t y₀ ∈ S_inv)
    {ψa R_a R_osc : ℝ → PhaseSpace N s σ'}
    (hψa : ∀ t ∈ Set.Icc (-T_dom) T_dom,
      HasDerivWithinAt ψa
        (phaseGenerator N s σ' (fun k ↦ modeFreq N a k.1) (ψa t) +
          (phaseSymplecticForm N s σ').hamiltonianVectorField H_Z (ψa t) -
          R_a t - R_osc t)
        (Set.Icc (-T_dom) T_dom) t)
    (hψa_norm : ∀ t ∈ Set.Icc (-T_dom) T_dom, ‖ψa t‖ ≤ C)
    (hRa_cont : ContinuousOn R_a (Set.Icc (-T_dom) T_dom))
    (hRa_norm : ∀ t ∈ Set.Icc (-T_dom) T_dom, ‖R_a t‖ ≤ ρ_a)
    (hRo_cont : ContinuousOn R_osc (Set.Icc (-T_dom) T_dom))
    (hRo_int : ∀ t ∈ Set.Icc (-T_dom) T_dom,
      ‖∫ s' in (0 : ℝ)..t,
        phaseRotation N s σ' (fun k ↦ modeFreq N a k.1) (-s') (R_osc s')‖ ≤ ρ_osc)
    (hboot : gronwallBound (‖y₀ - ψa 0‖ + ρ_osc) (12 * ρ₁ * C ^ 2)
      (C_R * (2 * C) ^ 4 + ρ_a) T_dom < C) :
    let y : ℝ → PhaseSpace N s σ' :=
      fun t ↦ cutoffHamFlow (phaseSymplecticForm N s σ') hH_nf (by linarith : 0 < R_kg) t y₀
    ∀ t ∈ Set.Icc (-T_dom) T_dom,
      ‖y t‖ ≤ 2 * C ∧ y t ∈ Metric.ball (0 : PhaseSpace N s σ') R_kg ∧ y t ∈ S_inv ∧
        HasDerivAt y ((phaseSymplecticForm N s σ').hamiltonianVectorField H_nf (y t)) t ∧
        ‖y t - ψa t‖ ≤ gronwallBound (‖y₀ - ψa 0‖ + ρ_osc) (12 * ρ₁ * C ^ 2)
          (C_R * (2 * C) ^ 4 + ρ_a) |t| ∧
        y t - ψa t =
          phaseRotation N s σ' (fun k ↦ modeFreq N a k.1) t (y₀ - ψa 0) +
            phaseRotation N s σ' (fun k ↦ modeFreq N a k.1) t
              (∫ s' in (0 : ℝ)..t,
                phaseRotation N s σ' (fun k ↦ modeFreq N a k.1) (-s')
                  ((phaseSymplecticForm N s σ').hamiltonianVectorField H_Z (y s') -
                    (phaseSymplecticForm N s σ').hamiltonianVectorField H_Z (ψa s') +
                    (phaseSymplecticForm N s σ').hamiltonianVectorField H_R (y s') +
                    R_a s' + R_osc s')) := by
  intro y
  have hR_pos : 0 < R_kg := by linarith
  let Ω := phaseSymplecticForm N s σ'
  let A := phaseGenerator N s σ' (fun k ↦ modeFreq N a k.1)
  let U := phaseRotation N s σ' (fun k ↦ modeFreq N a k.1)
  have hU := isUnitaryGroupGenerator_phaseRotation N s σ' (fun k ↦ modeFreq N a k.1)
  let P := Ω.hamiltonianVectorField H_Z
  let P' := fderiv ℝ P
  have hP : ∀ w ∈ Metric.closedBall (0 : PhaseSpace N s σ') (2 * C),
      HasFDerivWithinAt P (P' w) (Metric.closedBall (0 : PhaseSpace N s σ') (2 * C)) w ∧
        ‖P' w‖ ≤ 3 * ρ₁ * ‖w‖ ^ 2 := fun w _ ↦
    ⟨(hZ_cl.contDiff_hamiltonianVectorField.differentiable
      (by simp) w).hasFDerivAt.hasFDerivWithinAt, hZ_nf w⟩
  have hy0_eq : y 0 = y₀ := cutoffHamFlow_zero Ω hH_nf hR_pos y₀
  have hy_cont : Continuous y :=
    (cutoffHamFlow Ω hH_nf hR_pos).continuous continuous_id continuous_const
  have hL_nn : 0 ≤ 12 * ρ₁ * C ^ 2 := by positivity
  have hε_nn : 0 ≤ C_R * (2 * C) ^ 4 + ρ_a := by positivity
  have hmono := gronwallBound_mono (add_nonneg (norm_nonneg (y₀ - ψa 0)) hρo) hε_nn hL_nn
  have hy0_lt_2C : ‖y₀‖ < 2 * C := by
    have h0_le : ‖y₀ - ψa 0‖ ≤ gronwallBound (‖y₀ - ψa 0‖ + ρ_osc)
        (12 * ρ₁ * C ^ 2) (C_R * (2 * C) ^ 4 + ρ_a) T_dom := by
      have hm := hmono hT; rw [gronwallBound_x0] at hm; linarith
    have h0_lt : ‖y₀ - ψa 0‖ < C := h0_le.trans_lt hboot
    have hψ0 : ‖ψa 0‖ ≤ C := hψa_norm 0 ⟨neg_nonpos.2 hT, hT⟩
    calc ‖y₀‖ = ‖(y₀ - ψa 0) + ψa 0‖ := by simp
      _ ≤ ‖y₀ - ψa 0‖ + ‖ψa 0‖ := norm_add_le _ _
      _ < C + C := add_lt_add_of_lt_of_le h0_lt hψ0
      _ = 2 * C := by ring
  let R_sol : ℝ → PhaseSpace N s σ' := fun s' ↦ Ω.hamiltonianVectorField H_R (y s')
  have hRs_cont_all : Continuous R_sol := by
    have hcongr : R_sol = fun s' ↦ Ω.hamiltonianVectorField H_nf (y s') - A (y s') - P (y s') :=
      funext fun s' ↦ by
        dsimp only [R_sol, P]
        have hs := hX_split (y s') (hS_flow s')
        dsimp only [Ω, A] at hs ⊢
        rw [hs]; abel
    rw [hcongr]
    exact (((Ω.contDiff_hamiltonianVectorField (n := 1) hH_nf).continuous.comp hy_cont).sub
      (A.continuous.comp hy_cont)).sub
      (hZ_cl.contDiff_hamiltonianVectorField.continuous.comp hy_cont)
  have h_run : ∀ {T₁ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁_le : T₁ ≤ T_dom)
      (hcut : ∀ τ ∈ Set.Icc (-T₁) T₁, ‖y τ‖ < R_kg),
      ∀ t ∈ Set.Icc (-T₁) T₁,
        ‖y t - ψa t‖ ≤ gronwallBound (‖y₀ - ψa 0‖ + ρ_osc) (12 * ρ₁ * C ^ 2)
          (C_R * (2 * C) ^ 4 + ρ_a) |t| ∧
          ‖y t - ψa t‖ < C ∧ ‖y t‖ ≤ 2 * C ∧
          y t - ψa t = U t (y₀ - ψa 0) +
            U t (∫ s' in (0 : ℝ)..t,
              U (-s') (P (y s') - P (ψa s') + R_sol s' + R_a s' + R_osc s')) :=
    fun {T₁} hT₁ hT₁_le hcut ↦ by
      have hsub : Set.Icc (-T₁) T₁ ⊆ Set.Icc (-T_dom) T_dom :=
        Set.Icc_subset_Icc (neg_le_neg hT₁_le) hT₁_le
      have hy_der : ∀ τ ∈ Set.Icc (-T₁) T₁,
          HasDerivWithinAt y (A (y τ) + P (y τ) + R_sol τ) (Set.Icc (-T₁) T₁) τ := fun τ hτ ↦ by
        have hd :=
          (hasDerivAt_cutoffHamFlow_of_norm_lt Ω hH_nf hR_pos y₀ (hcut τ hτ)).hasDerivWithinAt
            (s := Set.Icc (-T₁) T₁)
        refine hd.congr_deriv ?_
        have hs := hX_split (y τ) (hS_flow τ)
        dsimp only [Ω, A, P, R_sol] at hs ⊢
        rw [hs]
      have hRs_norm : ∀ τ ∈ Set.Icc (-T₁) T₁, ‖y τ‖ ≤ 2 * C → ‖R_sol τ‖ ≤ C_R * (2 * C) ^ 4 :=
        fun τ hτ hle ↦ by
          have hball : y τ ∈ Metric.ball (0 : PhaseSpace N s σ') R_kg :=
            mem_ball_zero_iff.mpr (hcut τ hτ)
          calc ‖R_sol τ‖ ≤ C_R * ‖y τ‖ ^ 4 := hR_bd (y τ) hball
            _ ≤ C_R * (2 * C) ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 4) hCR
      have hboot₁ : gronwallBound (‖y 0 - ψa 0‖ + ρ_osc) (12 * ρ₁ * C ^ 2)
          (C_R * (2 * C) ^ 4 + ρ_a) T₁ < C := by
        rw [hy0_eq]
        exact (hmono hT₁_le).trans_lt hboot
      have hduh := duhamel_gronwall_approx_osc hU hT₁ hC hρ₁
        (mul_nonneg hCR (pow_nonneg (by positivity) 4))
        hρa hρo hy_der (fun τ hτ ↦ (hψa τ (hsub hτ)).mono hsub) (fun τ hτ ↦ hψa_norm τ (hsub hτ))
        hRs_cont_all.continuousOn hRs_norm (hRa_cont.mono hsub) (fun τ hτ ↦ hRa_norm τ (hsub hτ))
        (hRo_cont.mono hsub) (fun τ hτ ↦ hRo_int τ (hsub hτ)) hP hboot₁
      simpa only [hy0_eq] using hduh
  let R_cut : ℝ := (2 * C + R_kg) / 2
  have h2C_lt_cut : 2 * C < R_cut := by dsimp [R_cut]; linarith
  have hcut_lt_R : R_cut < R_kg := by dsimp [R_cut]; linarith
  let M_sym : ℝ → ℝ := fun s' ↦ max ‖y s'‖ ‖y (-s')‖
  have hM_cont : Continuous M_sym := hy_cont.norm.max (hy_cont.comp continuous_neg).norm
  have hM0 : M_sym 0 < R_cut := by
    dsimp [M_sym]; simp only [neg_zero, max_self, hy0_eq]; exact hy0_lt_2C.trans h2C_lt_cut
  have h_all_le_cut : ∀ s' ∈ Set.Icc 0 T_dom, M_sym s' ≤ R_cut := by
    intro t₁ ht₁
    by_contra hgt_not
    have hgt : R_cut < M_sym t₁ := lt_of_not_ge hgt_not
    let dExt : ℝ → ℝ := fun s' ↦ M_sym (Set.projIcc 0 t₁ ht₁.1 s')
    have hdExt : Continuous dExt :=
      hM_cont.comp (continuous_subtype_val.comp continuous_projIcc)
    have hdExt_eq : ∀ s' ∈ Set.Icc 0 t₁, dExt s' = M_sym s' := fun s' hs ↦ by
      dsimp [dExt]; rw [congrArg Subtype.val (Set.projIcc_of_mem ht₁.1 hs)]
    let E_eq : Set ℝ := Set.Icc 0 t₁ ∩ dExt ⁻¹' {R_cut}
    have hclosed : IsClosed E_eq := isClosed_Icc.inter (isClosed_singleton.preimage hdExt)
    obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
      intermediate_value_Icc ht₁.1 hM_cont.continuousOn ⟨hM0.le, hgt.le⟩
    have hne : E_eq.Nonempty := ⟨r₀, hr₀_mem, by
      rw [Set.mem_preimage, Set.mem_singleton_iff, hdExt_eq r₀ hr₀_mem]; exact hr₀_eq⟩
    have hbdd : BddBelow E_eq := ⟨0, fun s' hs ↦ hs.1.1⟩
    let t_star : ℝ := sInf E_eq
    have ht_star_mem : t_star ∈ E_eq := hclosed.csInf_mem hne hbdd
    have ht_star_Icc : t_star ∈ Set.Icc 0 T_dom := ⟨ht_star_mem.1.1, ht_star_mem.1.2.trans ht₁.2⟩
    have ht_star_val : M_sym t_star = R_cut := by
      have h := ht_star_mem.2
      rwa [Set.mem_preimage, Set.mem_singleton_iff, hdExt_eq t_star ht_star_mem.1] at h
    have hbefore : ∀ s' ∈ Set.Icc 0 t_star, M_sym s' ≤ R_cut := by
      intro s' hs
      by_contra hs_gt_not
      have hs_gt : R_cut < M_sym s' := lt_of_not_ge hs_gt_not
      have hs_sub : Set.Icc 0 s' ⊆ Set.Icc 0 t₁ :=
        Set.Icc_subset_Icc_right (hs.2.trans ht_star_mem.1.2)
      obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ :=
        intermediate_value_Icc hs.1 hM_cont.continuousOn ⟨hM0.le, hs_gt.le⟩
      have hr₁_E : r₁ ∈ E_eq := ⟨hs_sub hr₁_mem, by
        rw [Set.mem_preimage, Set.mem_singleton_iff, hdExt_eq r₁ (hs_sub hr₁_mem)]; exact hr₁_eq⟩
      have hr₁_lt_s : r₁ < s' := lt_of_le_of_ne hr₁_mem.2 fun heq ↦ by
        rw [heq] at hr₁_eq; linarith
      linarith [csInf_le hbdd hr₁_E, hs.2]
    have hcut_star : ∀ τ ∈ Set.Icc (-t_star) t_star, ‖y τ‖ < R_kg := fun τ hτ ↦ by
      rcases le_total 0 τ with h0 | h0
      · have hm := hbefore τ ⟨h0, hτ.2⟩
        exact (le_trans (le_max_left _ _) hm).trans_lt hcut_lt_R
      · have hm := hbefore (-τ) ⟨neg_nonneg.2 h0, by linarith [hτ.1]⟩
        rw [show ‖y τ‖ = ‖y (-(-τ))‖ by rw [neg_neg]]
        exact (le_trans (le_max_right _ _) hm).trans_lt hcut_lt_R
    have hrun := h_run ht_star_Icc.1 ht_star_Icc.2 hcut_star
    have hpos_2C : ‖y t_star‖ ≤ 2 * C := (hrun t_star ⟨by linarith [ht_star_Icc.1], le_rfl⟩).2.2.1
    have hneg_2C : ‖y (-t_star)‖ ≤ 2 * C :=
      (hrun (-t_star) ⟨le_rfl, by linarith [ht_star_Icc.1]⟩).2.2.1
    have hmax_2C : M_sym t_star ≤ 2 * C := max_le hpos_2C hneg_2C
    linarith
  have hcut_all : ∀ τ ∈ Set.Icc (-T_dom) T_dom, ‖y τ‖ < R_kg := fun τ hτ ↦ by
    rcases le_total 0 τ with h0 | h0
    · exact (le_trans (le_max_left _ _) (h_all_le_cut τ ⟨h0, hτ.2⟩)).trans_lt hcut_lt_R
    · have hm := h_all_le_cut (-τ) ⟨neg_nonneg.2 h0, by linarith [hτ.1]⟩
      rw [show ‖y τ‖ = ‖y (-(-τ))‖ by rw [neg_neg]]
      exact (le_trans (le_max_right _ _) hm).trans_lt hcut_lt_R
  have hfinal := h_run hT le_rfl hcut_all
  intro t ht
  obtain ⟨hb1, -, hb3, hb4⟩ := hfinal t ht
  exact ⟨hb3, mem_ball_zero_iff.mpr (hcut_all t ht), hS_flow t,
    hasDerivAt_cutoffHamFlow_of_norm_lt Ω hH_nf hR_pos y₀ (hcut_all t ht), hb1, hb4⟩

end Papers.arxiv_0802_2211

end
