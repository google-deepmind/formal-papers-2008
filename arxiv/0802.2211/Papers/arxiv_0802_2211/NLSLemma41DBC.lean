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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet Lemma 4.1 (`\label{tilpsi1}`) Across `1 / 2 < s < 5 / 2` via Oscillatory IBP

This module establishes **Lemma 4.1 (`\label{tilpsi1}`)** of Bambusi, Carati, and Penati
(`arXiv:0802.2211v1`) for skew-symmetric Dirichlet boundary conditions (`DBC`) across the full
Sobolev range `1 / 2 < s < 5 / 2` (`σ' = 0`), under standard Lean axioms.

Because the pointwise quartic remainder estimate of Corollary `3.5` (`(3.75)`) requires
`s + 1 < 5 / 2` (`s < 3 / 2`) when losing `1` derivative directly, we factor the oscillatory term
`X_{Z_r^{skew}}(ψ^a(θ))` through `r₀ = max (9 / 4) s < 5 / 2` down to `3 / 4` and apply
spectral-gap integration by parts (`oscGapInv` / `integral_phaseRotation_freqShift_phaseCast_le`)
in the oscillatory Duhamel–Grönwall bootstrap (`cutoffHamFlow_duhamel_bootstrap`), recovering the
full `O(μ²)` normal-form tracking bound on `[-T / μ², T / μ²]` for all `1 / 2 < s < 5 / 2`.

## Main declarations

* `Papers.«arxiv-0802.2211».quarticRemDBCConst_nonneg`: nonnegativity of `quarticRemDBCConst`.
* `Papers.«arxiv-0802.2211».dbcDuhamelOscConst`, `dbcLemma41Const`, `dbcLemma41MuStar`:
  explicit `N`-independent DBC oscillatory Duhamel constants and lattice-spacing threshold.
* `Papers.«arxiv-0802.2211».lemma_4_1_dbc_of_curve`: curve-level DBC **Lemma 4.1** across
  `1 / 2 < s < 5 / 2`.
* `Papers.«arxiv-0802.2211».lemma_4_1_dbc_analytic`: DBC **Lemma 4.1** producing `0 < σ' < σ`
  analytic NLS persistence for `φ₀ ∈ AnalyticCircleSobolev s σ` (`‖φ₀‖ ≤ 1`) and any `(α, β)`.
* `Papers.«arxiv-0802.2211».lemma_4_1_dbc_sobolev`: DBC **Lemma 4.1** for arbitrary `(α, β)`
  and arbitrary initial amplitude `‖φ₀‖ ≤ B₀`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

section DBCLemma41

theorem quarticRemDBCConst_nonneg {s s₁ a : ℝ} (hs' : 1 / 2 < s - s₁) (hs : 1 / 2 < s)
    (ha0 : 0 ≤ a) (ha1 : a < 1 / 3) (α β : ℝ) :
    0 ≤ quarticRemDBCConst s s₁ a α β := by
  have hc1 := (cubicDBCHamConst_pos hs).le
  have hc2 := (cubicDBCHamConst_pos hs').le
  have hq1 := (quarticHamConst_pos hs).le
  have hq2 := (quarticHamConst_pos hs').le
  have hchi := chi1rDBCConst_nonneg hs hs' ha0 ha1
  rw [quarticRemDBCConst_def]
  positivity

private lemma isOddAnalytic_inclusion {t s τ σ : ℝ} {ht : t ≤ s} {hτσ : τ ≤ σ}
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) :
    IsOddAnalytic (AnalyticCircleSobolev.inclusion ht hτσ u) := by
  rw [isOddAnalytic_def] at hu ⊢
  intro k
  simp only [AnalyticCircleSobolev.coeff_inclusion, hu k]

private lemma norm_laplacianAnalytic_le_self {t r σ : ℝ} (h : t + 2 ≤ r)
    (u : AnalyticCircleSobolev r σ) :
    ‖laplacianAnalytic h u‖ ≤ ‖u‖ := by
  refine (AnalyticCircleSobolev.norm_le_of_forall_le (C := 1) fun k ↦ ?_).trans_eq (one_mul _)
  rw [one_mul, coeff_laplacianAnalytic, norm_mul, norm_neg, norm_pow, Complex.norm_intCast]
  have hk2 : |(k : ℝ)| ^ 2 ≤ modeBracket k ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_modeBracket k) 2
  have hmb1 : (1 : ℝ) ≤ modeBracket k := by
    rw [modeBracket_def]; exact le_max_left 1 _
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

/-- Oscillatory Duhamel integration-by-parts constant `K_osc` for DBC Lemma 4.1 across
`1 / 2 < s < 5 / 2`. -/
def dbcDuhamelOscConst (s a α β T B_φ : ℝ) : ℝ :=
  let r₀ : ℝ := max (9 / 4 : ℝ) s
  let Q_zr : ℝ := quarticRemDBCConst r₀ (r₀ - 3 / 4) a α β
  let K_u : ℝ := Real.sqrt 2 * restrictConst r₀ * B_φ
  let D_φ : ℝ := (1 / 2 : ℝ) * B_φ +
    |nlsGamma a α β| * ((2 * Real.pi)⁻¹ * mulAnalyticConst (s + 4) (s + 4) ^ 2 * B_φ ^ 3)
  let K_u' : ℝ := a * (Real.sqrt 2 * restrictConst r₀ * D_φ)
  (spectralGapConst a)⁻¹ * (2 * Q_zr * K_u ^ 3 + 3 * Q_zr * K_u' * K_u ^ 2 * T)

lemma dbcDuhamelOscConst_nonneg {s a α β T B_φ : ℝ} (hs1 : 1 / 2 < s) (ha0 : 0 < a)
    (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ) :
    0 ≤ dbcDuhamelOscConst s a α β T B_φ := by
  dsimp only [dbcDuhamelOscConst]
  have hr₀_pos : 1 / 2 < max (9 / 4 : ℝ) s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hQzr := quarticRemDBCConst_nonneg
    (by norm_num : 1 / 2 < max (9 / 4 : ℝ) s - (max (9 / 4 : ℝ) s - 3 / 4)) hr₀_pos ha0.le ha1
    α β
  have hrc := (restrictConst_pos hr₀_pos).le
  have hs4 : 1 / 2 < s + 4 := by linarith
  have hmul := (mulAnalyticConst_pos (s + 4) hs4).le
  have hsg := (spectralGapConst_pos ha0).le
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hrt2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  positivity

/-- Uniform `O(μ²)` normal-form tracking constant `C_1` for DBC Lemma 4.1. -/
def dbcLemma41Const (s a α β T B_φ : ℝ) : ℝ :=
  let K_ψ : ℝ := Real.sqrt 2 * restrictConst s * B_φ + 1
  let K_init : ℝ :=
    16 * kgShiftConstDBC s a α β *
      (Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ)) ^ 2 +
    a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ)
  let K_osc : ℝ := dbcDuhamelOscConst s a α β T B_φ
  Real.exp (12 * kgNFConstDBC s a α β * K_ψ ^ 2 * T) *
    (K_init + K_osc + (16 * kgRemConstDBC s a α β * K_ψ ^ 4 +
      nlsDispersionConst s a * B_φ) * T)

lemma dbcLemma41Const_nonneg {s a α β T B_φ : ℝ} (hs1 : 1 / 2 < s) (ha0 : 0 < a)
    (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ) :
    0 ≤ dbcLemma41Const s a α β T B_φ := by
  dsimp only [dbcLemma41Const]
  have hrc_s := (restrictConst_pos hs1).le
  have hrc_s2 := (restrictConst_pos (by linarith : 1 / 2 < s + 2)).le
  have hhc := (homologicalConst_pos ha0.le ha1).le
  have hcc := (cubicDBCHamConst_pos hs1).le
  have hqc := (quarticHamConst_pos hs1).le
  have hShift : 0 ≤ kgShiftConstDBC s a α β := by rw [kgShiftConstDBC_def]; positivity
  have hNF : 0 ≤ kgNFConstDBC s a α β := by
    rw [kgNFConstDBC_def, birkhoffNormalFormConst_def]; positivity
  have hRem : 0 ≤ kgRemConstDBC s a α β := by rw [kgRemConstDBC_def]; positivity
  have hDisp : 0 ≤ nlsDispersionConst s a := nlsDispersionConst_nonneg hs1 ha0.le
  have hOsc := dbcDuhamelOscConst_nonneg (α := α) (β := β) hs1 ha0 ha1 hT hB_φ
  positivity

/-- Maximum lattice spacing `μ_star > 0` for DBC Lemma 4.1. -/
def dbcLemma41MuStar (s a α β T B_φ : ℝ) : ℝ :=
  let K_ψ : ℝ := Real.sqrt 2 * restrictConst s * B_φ + 1
  let C_1 : ℝ := dbcLemma41Const s a α β T B_φ
  let R_kg : ℝ := kgRadiusDBC s a α β
  min 1 (min (R_kg / (4 * K_ψ + 1)) (min
    (R_kg / (16 * Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ) + 1))
    (K_ψ / (C_1 + 1))))

lemma dbcLemma41MuStar_pos {s a α β T B_φ : ℝ} (hs1 : 1 / 2 < s) (ha0 : 0 < a)
    (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ) :
    0 < dbcLemma41MuStar s a α β T B_φ := by
  dsimp only [dbcLemma41MuStar]
  have hRkg := kgRadiusDBC_pos s a α β
  have hrc := (restrictConst_pos hs1).le
  have hC1 := dbcLemma41Const_nonneg (α := α) (β := β) hs1 ha0 ha1 hT hB_φ
  have hKψ : 0 < Real.sqrt 2 * restrictConst s * B_φ + 1 := by positivity
  refine lt_min zero_lt_one (lt_min (div_pos hRkg (by positivity))
    (lt_min (div_pos hRkg (by positivity)) (div_pos hKψ (by positivity))))

lemma dbcLemma41MuStar_le_one (s a α β T B_φ : ℝ) :
    dbcLemma41MuStar s a α β T B_φ ≤ 1 :=
  min_le_left _ _

private lemma integral_hamZrSkew_nlsPsiApprox_le (N : ℕ) {s a α β T B_φ : ℝ}
    (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2) (ha0 : 0 < a) (ha1 : a < 1 / 3)
    (hT : 0 ≤ T) (_hB_φ : 0 ≤ B_φ) (hμ_le1 : latticeSpacing N ≤ 1)
    (φ_curve : ℝ → AnalyticCircleSobolev (s + 4) 0) (hφ_cont : Continuous φ_curve)
    (hφ_odd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_curve τ))
    (hφ_der : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
        (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_curve τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < s + 4) le_rfl (φ_curve τ))) τ)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ) :
    let μ := latticeSpacing N
    let T_dom := T / μ ^ 2
    let ψa : ℝ → PhaseSpace N s 0 := nlsPsiApprox N hs1 le_rfl a
      (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_curve τ))
    ∀ θ ∈ Set.Icc (-T_dom) T_dom,
      ‖∫ s' in (0 : ℝ)..θ, phaseRotation N s 0 (fun k ↦ modeFreq N a k.1) (-s')
          ((phaseSymplecticForm N s 0).hamiltonianVectorField
            (hamZrSkew ha0.le ha1 α β) (ψa s'))‖ ≤
        dbcDuhamelOscConst s a α β T B_φ * μ ^ 2 := by
  intro μ T_dom ψa θ hθ
  set r₀ : ℝ := max (9 / 4 : ℝ) s
  set Q_zr : ℝ := quarticRemDBCConst r₀ (r₀ - 3 / 4) a α β
  set K_u : ℝ := Real.sqrt 2 * restrictConst r₀ * B_φ
  set D_φ : ℝ := (1 / 2 : ℝ) * B_φ +
    |nlsGamma a α β| * ((2 * Real.pi)⁻¹ * mulAnalyticConst (s + 4) (s + 4) ^ 2 * B_φ ^ 3)
  set K_u' : ℝ := a * (Real.sqrt 2 * restrictConst r₀ * D_φ)
  have hr₀_ge : (9 / 4 : ℝ) ≤ r₀ := le_max_left _ _
  have hs_r₀ : s ≤ r₀ := le_max_right _ _
  have hr₀_pos : 1 / 2 < r₀ := by linarith
  have hr₀_lt : r₀ < 5 / 2 := max_lt (by norm_num) hs2
  have hr₀_s2 : r₀ ≤ s + 2 := max_le (by linarith) (by linarith)
  have hs4 : 1 / 2 < s + 4 := by linarith
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hTdom_nn : 0 ≤ T_dom := div_nonneg hT (sq_nonneg _)
  have hTdom_eq : T_dom = (a * T) / (a * μ ^ 2) := by
    dsimp only [T_dom]; field_simp [ha0.ne']
  have hQzr_nn : 0 ≤ Q_zr :=
    quarticRemDBCConst_nonneg (by norm_num : 1 / 2 < r₀ - (r₀ - 3 / 4)) hr₀_pos ha0.le ha1 α β
  have hKu_nn : 0 ≤ K_u := by
    have := (restrictConst_pos hr₀_pos).le; dsimp only [K_u]; positivity
  have hKu'_nn : 0 ≤ K_u' := by
    have := (restrictConst_pos hr₀_pos).le
    have := (mulAnalyticConst_pos (s + 4) hs4).le
    dsimp only [K_u', D_φ]; positivity
  let φ_r0 : ℝ → AnalyticCircleSobolev r₀ 0 := fun τ ↦
    AnalyticCircleSobolev.inclusion (by linarith : r₀ ≤ s + 4) le_rfl (φ_curve τ)
  let inc2_r0 := AnalyticCircleSobolev.inclusion (t := r₀) (s := s + 2) (τ := (0 : ℝ)) (σ := 0)
    hr₀_s2 le_rfl
  let inc_s2 := AnalyticCircleSobolev.inclusion (t := s + 2) (s := s + 4) (τ := (0 : ℝ))
    (σ := 0) (by linarith) le_rfl
  let dφ_r0 : ℝ → AnalyticCircleSobolev r₀ 0 := fun τ ↦
    inc2_r0 (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4)
        (φ_curve τ) +
      (Complex.I * (nlsGamma a α β : ℂ)) • inc_s2
        (analyticCubic hs4 le_rfl (φ_curve τ)))
  let u_mid : ℝ → PhaseSpace N r₀ 0 := fun θ' ↦
    μ • gridEmbed N hr₀_pos le_rfl (φ_r0 (a * μ ^ 2 * θ'))
  let u_mid' : ℝ → PhaseSpace N r₀ 0 := fun θ' ↦
    (a * μ ^ 3) • gridEmbed N hr₀_pos le_rfl (dφ_r0 (a * μ ^ 2 * θ'))
  have hdφ_cont : Continuous dφ_r0 := by
    have hlap := (laplacianAnalytic (t := s + 2) (r := s + 4) (σ := 0)
      (by linarith)).continuous.comp hφ_cont
    have hcub := (continuous_analyticCubic hs4 le_rfl).comp hφ_cont
    exact inc2_r0.continuous.comp ((hlap.const_smul (-(Complex.I / 2))).add
      ((inc_s2.continuous.comp hcub).const_smul (Complex.I * (nlsGamma a α β : ℂ))))
  have hdφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖dφ_r0 τ‖ ≤ D_φ := fun τ hτ ↦ by
    have h1 : ‖-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4)
          (φ_curve τ)‖ ≤ (1 / 2 : ℝ) * B_φ := by
      rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left
        ((norm_laplacianAnalytic_le_self (by linarith) (φ_curve τ)).trans (hφ_bd τ hτ))
        (by positivity)
    have h2 : ‖(Complex.I * (nlsGamma a α β : ℂ)) • inc_s2
          (analyticCubic hs4 le_rfl (φ_curve τ))‖ ≤
        |nlsGamma a α β| *
          ((2 * Real.pi)⁻¹ * mulAnalyticConst (s + 4) (s + 4) ^ 2 * B_φ ^ 3) := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans ?_
      exact (norm_analyticCubic_le hs4 le_rfl (φ_curve τ)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hφ_bd τ hτ) 3)
          (by positivity))
    exact (AnalyticCircleSobolev.norm_inclusion_le hr₀_s2 le_rfl _).trans
      ((norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq rfl))
  have hu_cont : Continuous u_mid :=
    ((gridEmbed N hr₀_pos le_rfl).continuous.comp
      ((AnalyticCircleSobolev.inclusion (by linarith : r₀ ≤ s + 4) le_rfl).continuous.comp
        (hφ_cont.comp (continuous_const.mul continuous_id)))).const_smul μ
  have hu'_cont : Continuous u_mid' :=
    ((gridEmbed N hr₀_pos le_rfl).continuous.comp
      (hdφ_cont.comp (continuous_const.mul continuous_id))).const_smul (a * μ ^ 3)
  have hu_der : ∀ θ' ∈ Set.Icc (-T_dom) T_dom, HasDerivAt u_mid (u_mid' θ') θ' :=
    fun θ' hθ' ↦ by
      have hθ'' : θ' ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) := by
        rwa [← hTdom_eq]
      have hτ := scaled_time_mem_Icc ha0 hμ_posN hθ''
      have hτ_der : HasDerivAt (fun r : ℝ ↦ a * μ ^ 2 * r) (a * μ ^ 2) θ' := by
        simpa using (hasDerivAt_id θ').const_mul (a * μ ^ 2)
      have hφr0_der := ((inc2_r0.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        (a * μ ^ 2 * θ') (hφ_der _ hτ)).scomp θ' hτ_der
      have hφr0_eq : HasDerivAt (fun r : ℝ ↦ φ_r0 (a * μ ^ 2 * r))
          ((a * μ ^ 2) • dφ_r0 (a * μ ^ 2 * θ')) θ' := by
        refine hφr0_der.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
        ext k; simp [φ_r0, inc2_r0]
      have hu0 := ((gridEmbed N hr₀_pos le_rfl).hasFDerivAt.comp_hasDerivAt θ'
        hφr0_eq).const_smul μ
      refine hu0.congr_deriv ?_
      rw [map_smul, smul_smul]; congr 1; ring
  have hu_bd : ∀ θ' ∈ Set.Icc (-T_dom) T_dom, ‖u_mid θ'‖ ≤ K_u * μ := fun θ' hθ' ↦ by
    have hθ'' : θ' ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) := by
      rwa [← hTdom_eq]
    have hτ := scaled_time_mem_Icc ha0 hμ_posN hθ''
    dsimp only [u_mid]
    rw [norm_smul, Real.norm_of_nonneg hμ_posN.le]
    have h1 := norm_gridEmbed_le N hr₀_pos le_rfl (φ_r0 (a * μ ^ 2 * θ'))
    have h2 : ‖φ_r0 (a * μ ^ 2 * θ')‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
    have hrc := (restrictConst_pos hr₀_pos).le
    calc μ * ‖gridEmbed N hr₀_pos le_rfl (φ_r0 (a * μ ^ 2 * θ'))‖
        ≤ μ * (Real.sqrt 2 * restrictConst r₀ * ‖φ_r0 (a * μ ^ 2 * θ')‖) :=
          mul_le_mul_of_nonneg_left h1 hμ_posN.le
      _ ≤ μ * (Real.sqrt 2 * restrictConst r₀ * B_φ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hμ_posN.le
      _ = K_u * μ := by dsimp only [K_u]; ring
  have hu'_bd : ∀ θ' ∈ Set.Icc (-T_dom) T_dom, ‖u_mid' θ'‖ ≤ K_u' * μ ^ 3 := fun θ' hθ' ↦ by
    have hθ'' : θ' ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) := by
      rwa [← hTdom_eq]
    have hτ := scaled_time_mem_Icc ha0 hμ_posN hθ''
    dsimp only [u_mid']
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := norm_gridEmbed_le N hr₀_pos le_rfl (dφ_r0 (a * μ ^ 2 * θ'))
    have h2 := hdφ_bd _ hτ
    have hrc := (restrictConst_pos hr₀_pos).le
    calc (a * μ ^ 3) * ‖gridEmbed N hr₀_pos le_rfl (dφ_r0 (a * μ ^ 2 * θ'))‖
        ≤ (a * μ ^ 3) * (Real.sqrt 2 * restrictConst r₀ * ‖dφ_r0 (a * μ ^ 2 * θ')‖) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (a * μ ^ 3) * (Real.sqrt 2 * restrictConst r₀ * D_φ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
      _ = K_u' * μ ^ 3 := by dsimp only [K_u']; ring
  let Z_r : HomogHamSpace N r₀ 0 2 :=
    ⟨hamZrSkew ha0.le ha1 α β, isHomogHamClass_hamZrSkew ha0.le ha1 α β⟩
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ PhaseSpace N r₀ 0)
      (PhaseSpace N (3 / 4 : ℝ) 0) := castSymmVecField N r₀ 0 (3 / 4) 0 Z_r
  have hMsymm : M.toMultilinearMap.IsSymmetric := by
    rw [MultilinearMap.isSymmetric_iff]
    intro τ v
    change M (v ∘ τ) = M v
    simp only [M, castSymmVecField_apply]
    exact congrArg (phaseCast N r₀ 0 (3 / 4) 0) (Z_r.symmVecField_spec.1.apply_comp τ v)
  have hM_norm : ‖M‖ ≤ Q_zr * μ := by
    have hcast_eq : ∀ {r₁ r₂ : ℝ}, r₁ = r₂ →
        ‖castSymmVecField N r₀ 0 r₁ 0 Z_r‖ = ‖castSymmVecField N r₀ 0 r₂ 0 Z_r‖ := by
      rintro r₁ _ rfl; rfl
    have hm1 := norm_castSymmVecField_hamZrSkew_le N
      (by norm_num : 1 / 2 < r₀ - (r₀ - 3 / 4)) hr₀_lt ha0.le ha1
      (by linarith : 0 ≤ r₀ - 3 / 4) α β
    have hrpow : μ ^ (r₀ - 3 / 4) ≤ μ := by
      calc μ ^ (r₀ - 3 / 4) ≤ μ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hμ_posN hμ_le1 (by linarith)
        _ = μ := Real.rpow_one μ
    rw [hcast_eq (show (3 / 4 : ℝ) = r₀ - (r₀ - 3 / 4) by ring)]
    calc ‖castSymmVecField N r₀ 0 (r₀ - (r₀ - 3 / 4)) 0 Z_r‖
        ≤ Q_zr * μ ^ (r₀ - 3 / 4) := hm1
      _ ≤ Q_zr * μ := mul_le_mul_of_nonneg_left hrpow hQzr_nn
  let g : ℝ → PhaseSpace N (3 / 4 : ℝ) 0 := fun θ' ↦ M (fun _ ↦ u_mid θ')
  let g' : ℝ → PhaseSpace N (3 / 4 : ℝ) 0 := fun θ' ↦
    (3 : ℝ) • M (Fin.cons (u_mid' θ') (fun _ : Fin 2 ↦ u_mid θ'))
  have hg_der : ∀ θ' ∈ Set.Icc (-T_dom) T_dom, HasDerivAt g (g' θ') θ' := fun θ' hθ' ↦ by
    have hd := (hasFDerivAt_symmMultilinear_diag (d := 2) M hMsymm (u_mid θ')).comp_hasDerivAt
      θ' (hu_der θ' hθ')
    refine hd.congr_deriv ?_
    dsimp only [g', smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.curryLeft_apply]
    norm_num
  have hg'_cont : ContinuousOn g' (Set.Icc (-T_dom) T_dom) := by
    have harg : Continuous (fun θ' ↦
        (Fin.cons (α := fun _ ↦ PhaseSpace N r₀ 0) (u_mid' θ') (fun _ : Fin 2 ↦ u_mid θ') :
          Fin 3 → PhaseSpace N r₀ 0)) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · change Continuous u_mid'; exact hu'_cont
      · change Continuous u_mid; exact hu_cont
      · change Continuous u_mid; exact hu_cont
    exact ((M.cont.comp harg).const_smul (3 : ℝ)).continuousOn
  have hg_sk : ∀ θ' ∈ Set.Icc (-T_dom) T_dom, IsSkewSymmetric (g θ') := fun θ' hθ' ↦ by
    have hθ'' : θ' ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) := by
      rwa [← hTdom_eq]
    have hτ := scaled_time_mem_Icc ha0 hμ_posN hθ''
    have hu_sk : IsSkewSymmetric (u_mid θ') := by
      have hodd := isSkewSymmetric_gridEmbed_of_isOdd (N := N) hr₀_pos le_rfl
        (u := φ_r0 (a * μ ^ 2 * θ'))
        (isOddAnalytic_inclusion (ht := by linarith) (hτσ := le_rfl) (hφ_odd _ hτ))
      rw [isSkewSymmetric_def] at hodd ⊢
      intro j; dsimp only [u_mid]
      simp [PhaseSpace.smul_fst, PhaseSpace.smul_snd, toSiteSeq_smul, (hodd j).1, (hodd j).2]
    have hx_sk := isSkewSymmetric_hamiltonianVectorField_hamZrSkew ha0.le ha1 α β hu_sk
    have hg_eq : g θ' = phaseCast N r₀ 0 (3 / 4 : ℝ) 0
        ((phaseSymplecticForm N r₀ 0).hamiltonianVectorField
          (hamZrSkew ha0.le ha1 α β) (u_mid θ')) := by
      dsimp only [g, M]
      rw [castSymmVecField_apply, Z_r.symmVecField_spec.2]
    rw [hg_eq, isSkewSymmetric_phaseCast_iff]
    exact hx_sk
  have hg_bd : ∀ θ' ∈ Set.Icc (-T_dom) T_dom, ‖g θ'‖ ≤ Q_zr * K_u ^ 3 * μ ^ 4 :=
    fun θ' hθ' ↦ by
      dsimp only [g]
      have hp := M.le_opNorm (fun _ : Fin 3 ↦ u_mid θ')
      simp only [Finset.prod_const, Finset.card_fin] at hp
      calc ‖M (fun _ ↦ u_mid θ')‖ ≤ ‖M‖ * ‖u_mid θ'‖ ^ 3 := hp
        _ ≤ (Q_zr * μ) * (K_u * μ) ^ 3 :=
            mul_le_mul hM_norm (pow_le_pow_left₀ (norm_nonneg _) (hu_bd θ' hθ') 3)
              (by positivity) (by positivity)
        _ = Q_zr * K_u ^ 3 * μ ^ 4 := by ring
  have hg'_bd : ∀ θ' ∈ Set.Icc (-T_dom) T_dom, ‖g' θ'‖ ≤ 3 * Q_zr * K_u' * K_u ^ 2 * μ ^ 6 :=
    fun θ' hθ' ↦ by
      dsimp only [g']
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hp := M.le_opNorm (Fin.cons (u_mid' θ') (fun _ : Fin 2 ↦ u_mid θ'))
      rw [Fin.prod_univ_succ] at hp
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_fin] at hp
      calc (3 : ℝ) * ‖M _‖ ≤ 3 * (‖M‖ * (‖u_mid' θ'‖ * ‖u_mid θ'‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ 3 * ((Q_zr * μ) * ((K_u' * μ ^ 3) * (K_u * μ) ^ 2)) := by
            gcongr
            · exact hu'_bd θ' hθ'
            · exact hu_bd θ' hθ'
        _ = 3 * Q_zr * K_u' * K_u ^ 2 * μ ^ 6 := by ring
  have hcongr_int :
      (∫ s' in (0 : ℝ)..θ, phaseRotation N s 0 (fun k ↦ modeFreq N a k.1) (-s')
          ((phaseSymplecticForm N s 0).hamiltonianVectorField
            (hamZrSkew ha0.le ha1 α β) (ψa s'))) =
        ∫ s' in (0 : ℝ)..θ, phaseRotation N s 0 (fun k ↦ freqShift N a k.1) (-s')
          (phaseCast N (3 / 4 : ℝ) 0 s 0 (g s')) := by
    refine intervalIntegral.integral_congr fun s' _ ↦ ?_
    rw [phaseRotation_modeFreq_eq_comp]
    congr 1
    have hψ_cast : ψa s' = phaseCast N r₀ 0 s 0 (harmonicFlow N r₀ 0 s' (u_mid s')) := by
      rw [← nlsPsiApprox_eq_harmonicFlow N hr₀_pos le_rfl a φ_r0 s',
        phaseCast_nlsPsiApprox N hs1 le_rfl hs_r₀ le_rfl]
      dsimp only [ψa, φ_r0]
      congr 2; ext τ k; simp
    have hR_eq : (phaseSymplecticForm N s 0).hamiltonianVectorField
          (hamZrSkew ha0.le ha1 α β) (ψa s') =
        phaseCast N r₀ 0 s 0 ((phaseSymplecticForm N r₀ 0).hamiltonianVectorField
          (hamZrSkew ha0.le ha1 α β) (harmonicFlow N r₀ 0 s' (u_mid s'))) := by
      rw [hψ_cast, phaseCast_hamiltonianVectorField_hamZrSkew]
    have hZr_nf : IsInNormalForm (hamZrSkew (N := N) (s := r₀) (σ := 0) ha0.le ha1 α β) := by
      rw [show hamZrSkew (N := N) (s := r₀) (σ := 0) ha0.le ha1 α β =
          normalFormProj2 (hamH21Skew ha0.le ha1 α β) from funext (hamZrSkew_def ha0.le ha1 α β)]
      exact isInNormalForm_normalFormProj2 (isHomogHamClass_hamH21Skew ha0.le ha1 α β)
    rw [hR_eq, ← phaseCast_harmonicFlow,
      harmonicFlow_neg_hamiltonianVectorField_of_isInNormalForm
        (isHomogHamClass_hamZrSkew ha0.le ha1 α β) hZr_nf s' (u_mid s')]
    have hg_eq : g s' = phaseCast N r₀ 0 (3 / 4 : ℝ) 0
        ((phaseSymplecticForm N r₀ 0).hamiltonianVectorField
          (hamZrSkew ha0.le ha1 α β) (u_mid s')) := by
      dsimp only [g, M]
      rw [castSymmVecField_apply, Z_r.symmVecField_spec.2]
    rw [hg_eq, phaseCast_comp]
  rw [hcongr_int]
  have hibp := integral_phaseRotation_freqShift_phaseCast_le N hs2 ha0 hTdom_nn hg_der hg'_cont
    hg_sk hg_bd hg'_bd hθ
  have hθ_abs : |θ| ≤ T_dom := abs_le.2 hθ
  have h1 : |θ| * (3 * Q_zr * K_u' * K_u ^ 2 * μ ^ 6) ≤
      T_dom * (3 * Q_zr * K_u' * K_u ^ 2 * μ ^ 6) :=
    mul_le_mul_of_nonneg_right hθ_abs (by positivity)
  have h2 : T_dom * (3 * Q_zr * K_u' * K_u ^ 2 * μ ^ 6) =
      3 * Q_zr * K_u' * K_u ^ 2 * T * μ ^ 4 := by
    dsimp only [T_dom]; field_simp [hμ_posN.ne']
  have h3 : (spectralGapConst a)⁻¹ * μ⁻¹ ^ 2 *
      (2 * (Q_zr * K_u ^ 3 * μ ^ 4) + 3 * Q_zr * K_u' * K_u ^ 2 * T * μ ^ 4) =
      ((spectralGapConst a)⁻¹ * (2 * Q_zr * K_u ^ 3 + 3 * Q_zr * K_u' * K_u ^ 2 * T)) *
        μ ^ 2 := by
    field_simp [hμ_posN.ne']
  have h3' : ((spectralGapConst a)⁻¹ * (2 * Q_zr * K_u ^ 3 + 3 * Q_zr * K_u' * K_u ^ 2 * T)) *
      μ ^ 2 = dbcDuhamelOscConst s a α β T B_φ * μ ^ 2 := rfl
  have hsg_nn : 0 ≤ (spectralGapConst a)⁻¹ * μ⁻¹ ^ 2 := by
    have := (spectralGapConst_pos ha0).le; positivity
  exact hibp.trans
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (h1.trans_eq h2)) hsg_nn).trans_eq
      (h3.trans h3'))

/-- Curve-level DBC **Lemma 4.1 (`\label{tilpsi1}`)**: given any odd two-sided NLS curve
`φ_curve : ℝ → AnalyticCircleSobolev (s + 4) 0` on `[-(a * T), a * T]` with `1 / 2 < s < 5 / 2`,
for `μ ≤ dbcLemma41MuStar`, the cutoff skew-symmetric normal-form flow `y` exists on
`[-T / μ², T / μ²]`, stays skew-symmetric and `O(μ²)`-close to `ψa`, and satisfies the exact
Duhamel comparison identity. -/
theorem lemma_4_1_dbc_of_curve {s a α β T B_φ : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB_φ : 0 ≤ B_φ)
    (φ_curve : ℝ → AnalyticCircleSobolev (s + 4) 0) (hφ_cont : Continuous φ_curve)
    (hφ_odd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_curve τ))
    (hφ_der : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
        (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_curve τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < s + 4) le_rfl (φ_curve τ))) τ)
    (hφ_bd : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_curve τ‖ ≤ B_φ) :
    let K_ψ : ℝ := Real.sqrt 2 * restrictConst s * B_φ + 1
    let C_1 : ℝ := dbcLemma41Const s a α β T B_φ
    let R_kg : ℝ := kgRadiusDBC s a α β
    let μ_star : ℝ := dbcLemma41MuStar s a α β T B_φ
    0 < μ_star ∧ 0 ≤ C_1 ∧ ∀ N : ℕ, latticeSpacing N ≤ μ_star →
      let μ := latticeSpacing N
      let T_dom := T / μ ^ 2
      let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
        (φ_curve τ)
      let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (φ_s 0)
      let w₀ : PhaseSpace N s 0 := toRescaledFourier N s 0 a ha0.le z₀
      let y₀ : PhaseSpace N s 0 := kgTransformSkewInv ha0.le ha1 α β w₀
      let H_nf : PhaseSpace N s 0 → ℝ := fun w ↦
        hamH0Rescaled N s 0 a ha0.le w + kgNormalFormSkew ha0.le ha1 α β w +
          kgRemainderSkew ha0.le ha1 α β w
      have hH_nf : ContDiff ℝ 2 H_nf :=
        let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
        ((((contDiff_hamH0Rescaled N s 0 a ha0.le).of_le hle).add
          ((isHomogHamClass_kgNormalFormSkew ha0.le ha1 α β).contDiff.of_le hle)).add
          (contDiff_kgRemainderSkew ha0.le ha1 α β
            (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0) α
              β).2.2.2.1)).of_le (by norm_num)
      let y : ℝ → PhaseSpace N s 0 := fun t ↦
        cutoffHamFlow (phaseSymplecticForm N s 0) hH_nf (kgRadiusDBC_pos s a α β) t y₀
      let ψa : ℝ → PhaseSpace N s 0 := nlsPsiApprox N hs1 le_rfl a φ_s
      ∀ t ∈ Set.Icc (-T_dom) T_dom,
        y 0 = y₀ ∧ ‖y t‖ ≤ 2 * (K_ψ * μ) ∧ y t ∈ Metric.ball (0 : PhaseSpace N s 0) R_kg ∧
          IsSkewSymmetric (y t) ∧
          HasDerivAt y ((phaseSymplecticForm N s 0).hamiltonianVectorField H_nf (y t)) t ∧
          ‖y t - ψa t‖ ≤ C_1 * μ ^ 2 ∧
          y t - ψa t =
            phaseRotation N s 0 (fun k ↦ modeFreq N a k.1) t (y₀ - ψa 0) +
              phaseRotation N s 0 (fun k ↦ modeFreq N a k.1) t
                (∫ s' in (0 : ℝ)..t,
                  phaseRotation N s 0 (fun k ↦ modeFreq N a k.1) (-s')
                    ((phaseSymplecticForm N s 0).hamiltonianVectorField
                        (kgNormalFormSkew ha0.le ha1 α β) (y s') -
                      (phaseSymplecticForm N s 0).hamiltonianVectorField
                        (kgNormalFormSkew ha0.le ha1 α β) (ψa s') +
                      (phaseSymplecticForm N s 0).hamiltonianVectorField
                        (kgRemainderSkew ha0.le ha1 α β) (y s') +
                      nlsDispErr N hs1 le_rfl ha0.le φ_curve s' +
                      (phaseSymplecticForm N s 0).hamiltonianVectorField
                        (hamZrSkew ha0.le ha1 α β) (ψa s'))) := by
  intro K_ψ C_1 R_kg μ_star
  refine ⟨dbcLemma41MuStar_pos hs1 ha0 ha1 hT hB_φ,
    dbcLemma41Const_nonneg hs1 ha0 ha1 hT hB_φ, fun N hμ_le ↦ ?_⟩
  intro μ T_dom φ_s z₀ w₀ y₀ H_nf hH_nf y ψa t ht
  have hs_add2 : 1 / 2 < s + 2 := by linarith
  have hrc_s : 0 ≤ restrictConst s := (restrictConst_pos hs1).le
  have hrc_s2 : 0 ≤ restrictConst (s + 2) := (restrictConst_pos hs_add2).le
  have hKψ_pos : 0 < K_ψ := by dsimp only [K_ψ]; positivity
  have hRkg_pos : 0 < R_kg := kgRadiusDBC_pos s a α β
  have hShift_nn : 0 ≤ kgShiftConstDBC s a α β := by
    rw [kgShiftConstDBC_def]
    have := (homologicalConst_pos ha0.le ha1).le
    have := (cubicDBCHamConst_pos hs1).le
    positivity
  have hNF_nn : 0 ≤ kgNFConstDBC s a α β := by
    rw [kgNFConstDBC_def, birkhoffNormalFormConst_def]
    have := (homologicalConst_pos ha0.le ha1).le
    have := (cubicDBCHamConst_pos hs1).le
    have := (quarticHamConst_pos hs1).le
    positivity
  have hRem_nn : 0 ≤ kgRemConstDBC s a α β := by
    rw [kgRemConstDBC_def]
    have := (homologicalConst_pos ha0.le ha1).le
    have := (cubicDBCHamConst_pos hs1).le
    have := (quarticHamConst_pos hs1).le
    positivity
  have hDisp_nn : 0 ≤ nlsDispersionConst s a := nlsDispersionConst_nonneg hs1 ha0.le
  have hKosc_nn : 0 ≤ dbcDuhamelOscConst s a α β T B_φ :=
    dbcDuhamelOscConst_nonneg hs1 ha0 ha1 hT hB_φ
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ_le1 : μ ≤ 1 := hμ_le.trans (min_le_left _ _)
  have hTdom_nn : 0 ≤ T_dom := div_nonneg hT (sq_nonneg _)
  have hTdom_eq : T_dom = (a * T) / (a * μ ^ 2) := by
    dsimp only [T_dom]; field_simp [ha0.ne']
  obtain ⟨-, hZ_cl, -, hT_cd, _, hGlobal, hBall⟩ :=
    theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0) α β
  set C_ψ : ℝ := K_ψ * μ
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
    dsimp only [C_ψ]; linarith
  have hZ_nf : ∀ w : PhaseSpace N s 0,
      ‖fderiv ℝ ((phaseSymplecticForm N s 0).hamiltonianVectorField
        (kgNormalFormSkew ha0.le ha1 α β)) w‖ ≤ 3 * kgNFConstDBC s a α β * ‖w‖ ^ 2 :=
    (norm_fderiv_hamiltonianVectorField_le_of_ball hZ_cl hRkg_pos
      (fun z hz ↦ (hBall z hz).2.1)).2
  have hR_bd : ∀ w ∈ Metric.ball (0 : PhaseSpace N s 0) R_kg,
      ‖(phaseSymplecticForm N s 0).hamiltonianVectorField
        (kgRemainderSkew ha0.le ha1 α β) w‖ ≤ kgRemConstDBC s a α β * ‖w‖ ^ 4 :=
    fun w hw ↦ (hBall w hw).1
  have hX_split : ∀ w ∈ {w : PhaseSpace N s 0 | IsSkewSymmetric w},
      (phaseSymplecticForm N s 0).hamiltonianVectorField H_nf w =
        phaseGenerator N s 0 (fun k ↦ modeFreq N a k.1) w +
          (phaseSymplecticForm N s 0).hamiltonianVectorField
            (kgNormalFormSkew ha0.le ha1 α β) w +
          (phaseSymplecticForm N s 0).hamiltonianVectorField
            (kgRemainderSkew ha0.le ha1 α β) w := fun w _ ↦ by
    have h0 := (contDiff_hamH0Rescaled N s 0 a ha0.le).differentiable (by simp) w
    have hZ := hZ_cl.differentiable w
    have hR := (contDiff_kgRemainderSkew ha0.le ha1 α β hT_cd).differentiable (by simp) w
    have h0Z : DifferentiableAt ℝ (fun x ↦ hamH0Rescaled N s 0 a ha0.le x +
        kgNormalFormSkew ha0.le ha1 α β x) w := h0.add hZ
    have ha1' := (phaseSymplecticForm N s 0).hamiltonianVectorField_const_mul_add_const_mul
      h0Z hR 1 1
    have ha2' := (phaseSymplecticForm N s 0).hamiltonianVectorField_const_mul_add_const_mul
      h0 hZ 1 1
    simp only [one_mul, one_smul] at ha1' ha2'
    have hnf_eq : H_nf = fun x ↦ (hamH0Rescaled N s 0 a ha0.le x +
        kgNormalFormSkew ha0.le ha1 α β x) + kgRemainderSkew ha0.le ha1 α β x := rfl
    rw [hnf_eq, ha1', ha2', hamiltonianVectorField_hamH0Rescaled_eq_phaseGenerator]
  have hτ0 : (0 : ℝ) ∈ Set.Icc (-(a * T)) (a * T) :=
    ⟨neg_nonpos.2 (mul_nonneg ha0.le hT), mul_nonneg ha0.le hT⟩
  have hy0_sk : IsSkewSymmetric y₀ := by
    have hz0_sk : IsSkewSymmetric z₀ := by
      have hodd0 : IsOddAnalytic (φ_s 0) := isOddAnalytic_inclusion (hφ_odd 0 hτ0)
      have hg := isSkewSymmetric_gridEmbed_of_isOdd (N := N) hs1 le_rfl hodd0
      rw [isSkewSymmetric_def] at hg ⊢
      intro j
      dsimp only [z₀]
      simp [PhaseSpace.smul_fst, PhaseSpace.smul_snd, toSiteSeq_smul, (hg j).1, (hg j).2]
    have hw0_sk : IsSkewSymmetric w₀ := (isSkewSymmetric_toRescaledFourier_iff ha0.le z₀).2 hz0_sk
    exact (hGlobal w₀).2.2.2.1 hw0_sk
  have hH_inv : ∀ w : PhaseSpace N s 0, H_nf (reflectPhase N s 0 w) = H_nf w := fun w ↦ by
    have href := reflectPhase_kgNormalFormSkew (N := N) (s := s) (σ := 0) ha0.le ha1 α β w
    dsimp only [H_nf]
    rw [hamH0Rescaled_reflectPhase, href.2.1, href.2.2]
  have hS_flow : ∀ τ : ℝ, y τ ∈ {w : PhaseSpace N s 0 | IsSkewSymmetric w} := fun τ ↦
    isSkewSymmetric_cutoffHamFlow hH_nf hH_inv (kgRadiusDBC_pos s a α β) hy0_sk τ
  let R_a : ℝ → PhaseSpace N s 0 := fun θ ↦ nlsDispErr N hs1 le_rfl ha0.le φ_curve θ
  let R_osc : ℝ → PhaseSpace N s 0 := fun θ ↦
    (phaseSymplecticForm N s 0).hamiltonianVectorField (hamZrSkew ha0.le ha1 α β) (ψa θ)
  have hψa_der : ∀ θ ∈ Set.Icc (-T_dom) T_dom,
      HasDerivWithinAt ψa
        (phaseGenerator N s 0 (fun k ↦ modeFreq N a k.1) (ψa θ) +
          (phaseSymplecticForm N s 0).hamiltonianVectorField
            (kgNormalFormSkew ha0.le ha1 α β) (ψa θ) - R_a θ - R_osc θ)
        (Set.Icc (-T_dom) T_dom) θ := fun θ hθ ↦ by
    have hθ' : θ ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) := by
      rwa [← hTdom_eq]
    have hτ := scaled_time_mem_Icc ha0 hμ_posN hθ'
    have hψa_sk : IsSkewSymmetric (ψa θ) :=
      isSkewSymmetric_nlsPsiApprox_of_isOdd N hs1 le_rfl a θ
        (isOddAnalytic_inclusion (hφ_odd _ hτ))
    have hX_nf_split : (phaseSymplecticForm N s 0).hamiltonianVectorField
          (kgNormalFormSkew ha0.le ha1 α β) (ψa θ) =
        (phaseSymplecticForm N s 0).hamiltonianVectorField (hamZ0 α β) (ψa θ) + R_osc θ := by
      have ha' := (phaseSymplecticForm N s 0).hamiltonianVectorField_const_mul_add_const_mul
        ((isHomogHamClass_hamZ0 N s 0 α β).differentiable (ψa θ))
        ((isHomogHamClass_hamZrSkew ha0.le ha1 α β).differentiable (ψa θ)) 1 1
      simp only [one_mul, one_smul] at ha'
      rw [((hGlobal (ψa θ)).2.2.2.2.2 hψa_sk).2.1]
      exact ha'
    have hd := (hasDerivAt_nlsPsiApprox N hs1 le_rfl ha0 φ_curve hφ_der hτ).hasDerivWithinAt
      (s := Set.Icc (-T_dom) T_dom)
    refine hd.congr_deriv ?_
    rw [hX_nf_split, hamiltonianVectorField_hamH0Rescaled_eq_phaseGenerator]
    dsimp only [R_a]; abel
  have hψa_norm : ∀ θ ∈ Set.Icc (-T_dom) T_dom, ‖ψa θ‖ ≤ C_ψ := fun θ hθ ↦ by
    have hθ' : θ ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) := by
      rwa [← hTdom_eq]
    have hτ := scaled_time_mem_Icc ha0 hμ_posN hθ'
    have h1 := norm_nlsPsiApprox_le N hs1 le_rfl a φ_s θ
    have h2 : ‖φ_s (a * μ ^ 2 * θ)‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
    have h3 : Real.sqrt 2 * restrictConst s * μ * B_φ ≤ C_ψ := by
      dsimp only [C_ψ, K_ψ]
      calc Real.sqrt 2 * restrictConst s * μ * B_φ
          = (Real.sqrt 2 * restrictConst s * B_φ) * μ := by ring
        _ ≤ (Real.sqrt 2 * restrictConst s * B_φ + 1) * μ :=
            mul_le_mul_of_nonneg_right (by linarith) hμ_posN.le
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by linarith))
  have hψa_cont : Continuous ψa :=
    continuous_nlsPsiApprox N hs1 le_rfl a
      ((AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl).continuous.comp hφ_cont)
  have hRa_cont : ContinuousOn R_a (Set.Icc (-T_dom) T_dom) := by
    have hdisp := continuousOn_nlsDispErr N hs1 le_rfl ha0 φ_curve hφ_cont hφ_der
    have hcongr : Set.Icc (-T_dom) T_dom =
        Set.Icc (-((a * T) / (a * latticeSpacing N ^ 2))) ((a * T) / (a * latticeSpacing N ^ 2)) :=
      by rw [hTdom_eq]
    rwa [hcongr]
  have hRa_norm : ∀ θ ∈ Set.Icc (-T_dom) T_dom, ‖R_a θ‖ ≤ nlsDispersionConst s a * B_φ * μ ^ 5 :=
    fun θ hθ ↦ by
      have hθ' : θ ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) := by
        rwa [← hTdom_eq]
      have hτ := scaled_time_mem_Icc ha0 hμ_posN hθ'
      exact (norm_nlsDispErr_le N hs1 le_rfl ha0.le φ_curve θ).trans
        ((mul_le_mul_of_nonneg_left (hφ_bd _ hτ)
          (mul_nonneg hDisp_nn (pow_nonneg hμ_posN.le 5))).trans_eq (by ring))
  have hRo_cont : ContinuousOn R_osc (Set.Icc (-T_dom) T_dom) :=
    ((isHomogHamClass_hamZrSkew ha0.le ha1 α β).contDiff_hamiltonianVectorField.continuous.comp
      hψa_cont).continuousOn
  have hRo_int : ∀ θ ∈ Set.Icc (-T_dom) T_dom,
      ‖∫ s' in (0 : ℝ)..θ, phaseRotation N s 0 (fun k ↦ modeFreq N a k.1) (-s') (R_osc s')‖ ≤
        dbcDuhamelOscConst s a α β T B_φ * μ ^ 2 :=
    integral_hamZrSkew_nlsPsiApprox_le N hs1 hs2 ha0 ha1 hT hB_φ hμ_le1 φ_curve hφ_cont
      hφ_odd hφ_der hφ_bd
  set K_init : ℝ :=
    16 * kgShiftConstDBC s a α β *
      (Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ)) ^ 2 +
    a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ)
  have hinit_le : ‖y₀ - ψa 0‖ ≤ K_init * μ ^ 2 := by
    have hψ0 : ψa 0 = z₀ := by dsimp only [ψa, z₀]; rw [nlsPsiApprox_zero]
    have hz0_bd : ‖z₀‖ ≤ Real.sqrt 2 * restrictConst s * B_φ * μ := by
      dsimp only [z₀]
      rw [norm_smul, Real.norm_of_nonneg hμ_posN.le]
      have h1 := norm_gridEmbed_le N hs1 le_rfl (φ_s 0)
      have h2 : ‖φ_s 0‖ ≤ B_φ :=
        (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd 0 hτ0)
      calc μ * ‖gridEmbed N hs1 le_rfl (φ_s 0)‖
          ≤ μ * (Real.sqrt 2 * restrictConst s * ‖φ_s 0‖) := mul_le_mul_of_nonneg_left h1 hμ_posN.le
        _ ≤ μ * (Real.sqrt 2 * restrictConst s * B_φ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hμ_posN.le
        _ = Real.sqrt 2 * restrictConst s * B_φ * μ := by ring
    let S_w : ℝ := Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ)
    have hSw_nn : 0 ≤ S_w := by dsimp only [S_w]; positivity
    have hw0_bd : ‖w₀‖ ≤ S_w * μ :=
      (norm_toRescaledFourier_le N s 0 ha0.le z₀).trans
        ((mul_le_mul_of_nonneg_left hz0_bd (Real.sqrt_nonneg _)).trans_eq (by dsimp [S_w]; ring))
    have hw0_lt : ‖w₀‖ <
        birkhoffRadius a (hamVecNorm N s 0 (hamH1ResSkew ha0.le α))
          (hamVecNorm N s 0 (hamH2Res ha0.le β)) / 2 := by
      have hM1 : hamVecNorm N s 0 (hamH1ResSkew ha0.le α) ≤ cubicDBCHamConst s * |α| := by
        refine ((isHomog_hamH1ResSkew N s 0 a ha0.le α).hamVecNorm_le_iff _).2 fun z ↦ ?_
        rw [show (1 + 1 : ℕ) = 2 from rfl,
          show hamH1ResSkew (N := N) (s := s) (σ := 0) ha0.le α =
            fun w ↦ hamH1Skew α (fromRescaledFourier N s 0 a ha0.le w) from
            funext (hamH1ResSkew_def ha0.le α)]
        exact norm_hamiltonianVectorField_hamH1Skew_fromRescaledFourier_le N hs1 hs2 ha0.le α z
      have hM2 : hamVecNorm N s 0 (hamH2Res ha0.le β) ≤ quarticHamConst s * |β| := by
        refine ((isHomog_hamH2Res N s 0 a ha0.le β).hamVecNorm_le_iff _).2 fun z ↦ ?_
        rw [show (2 + 1 : ℕ) = 3 from rfl,
          show hamH2Res (N := N) (s := s) (σ := 0) ha0.le β =
            fun w ↦ hamH2 β (fromRescaledFourier N s 0 a ha0.le w) from
            funext (hamH2Res_def ha0.le β)]
        exact norm_hamiltonianVectorField_hamH2_fromRescaledFourier_le N hs1 le_rfl ha0.le β z
      have hRad : R_kg ≤ birkhoffRadius a (hamVecNorm N s 0 (hamH1ResSkew ha0.le α))
          (hamVecNorm N s 0 (hamH2Res ha0.le β)) := by
        rw [show R_kg = birkhoffRadius a (cubicDBCHamConst s * |α|) (quarticHamConst s * |β|)
          from kgRadiusDBC_def s a α β]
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
        have h1 := hamVecNorm_nonneg N s 0 (hamH1ResSkew ha0.le α)
        have hcp := (cubicDBCHamConst_pos hs1).le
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
          rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by linarith) hμ_posN
        have hmul2 : (16 * S_w + 1) * μ ≤ R_kg :=
          (mul_le_mul_of_nonneg_left hμ_w hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')
        linarith
      exact hw0_bd.trans_lt (h8.trans_le (div_le_div_of_nonneg_right hRad (by norm_num)))
    have hy0_bd : ‖y₀‖ ≤ 4 * ‖w₀‖ := by
      dsimp only [y₀]
      rw [kgTransformSkewInv_def]
      exact norm_birkhoffTransformInv_le ha0.le ha1 (isHomog_hamH1ResSkew N s 0 a ha0.le α)
        (isHomog_hamH2Res N s 0 a ha0.le β) hw0_lt
    have hy0_ball : y₀ ∈ Metric.ball (0 : PhaseSpace N s 0) R_kg := by
      rw [mem_ball_zero_iff]
      have hSw_eq : 16 * S_w + 1 =
          16 * Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ) + 1 := by
        dsimp [S_w]; ring
      have hμ_w : μ ≤ R_kg / (16 * S_w + 1) := by
        rw [hSw_eq]
        exact hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hden : 0 < 16 * S_w + 1 := by positivity
      have h4 : 4 * (S_w * μ) < (16 * S_w + 1) * μ := by
        rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by linarith) hμ_posN
      have h4' := h4.trans_le ((mul_le_mul_of_nonneg_left hμ_w hden.le).trans_eq
        (mul_div_cancel₀ _ hden.ne'))
      exact hy0_bd.trans_lt ((mul_le_mul_of_nonneg_left hw0_bd (by norm_num)).trans_lt h4')
    have hy0_w0 : ‖y₀ - w₀‖ ≤ 16 * kgShiftConstDBC s a α β * S_w ^ 2 * μ ^ 2 := by
      have hinv := (hGlobal w₀).2.1
      have hsh := (hBall y₀ hy0_ball).2.2.1
      rw [show kgTransformSkew ha0.le ha1 α β y₀ = w₀ from hinv] at hsh
      calc ‖y₀ - w₀‖ ≤ kgShiftConstDBC s a α β * ‖y₀‖ ^ 2 := hsh
        _ ≤ kgShiftConstDBC s a α β * (4 * ‖w₀‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy0_bd 2) hShift_nn
        _ ≤ kgShiftConstDBC s a α β * (4 * (S_w * μ)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hw0_bd (by norm_num)) 2) hShift_nn
        _ = 16 * kgShiftConstDBC s a α β * S_w ^ 2 * μ ^ 2 := by ring
    let φ_s2 : ℝ → AnalyticCircleSobolev (s + 2) 0 := fun τ ↦
      AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl (φ_curve τ)
    let z0_hi : PhaseSpace N (s + 2) 0 := μ • gridEmbed N hs_add2 le_rfl (φ_s2 0)
    have hcast_z0 : phaseCast N (s + 2) 0 s 0 z0_hi = z₀ := by
      dsimp only [z0_hi, z₀]
      rw [map_smul, phaseCast_gridEmbed N hs1 le_rfl (by linarith : s ≤ s + 2) le_rfl]
      have hinc : AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl (φ_s2 0) =
          φ_s 0 := by ext k; simp [φ_s, φ_s2]
      rw [hinc]
    have hcast_w0 : phaseCast N (s + 2) 0 s 0
        (toRescaledFourier N (s + 2) 0 a ha0.le z0_hi - z0_hi) = w₀ - z₀ := by
      rw [map_sub, phaseCast_toRescaledFourier, hcast_z0]
    have hz0_hi_bd : ‖z0_hi‖ ≤ Real.sqrt 2 * restrictConst (s + 2) * B_φ * μ := by
      dsimp only [z0_hi]
      rw [norm_smul, Real.norm_of_nonneg hμ_posN.le]
      have h1 := norm_gridEmbed_le N hs_add2 le_rfl (φ_s2 0)
      have h2 : ‖φ_s2 0‖ ≤ B_φ :=
        (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd 0 hτ0)
      calc μ * ‖gridEmbed N hs_add2 le_rfl (φ_s2 0)‖
          ≤ μ * (Real.sqrt 2 * restrictConst (s + 2) * ‖φ_s2 0‖) :=
            mul_le_mul_of_nonneg_left h1 hμ_posN.le
        _ ≤ μ * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hμ_posN.le
        _ = Real.sqrt 2 * restrictConst (s + 2) * B_φ * μ := by ring
    have hw0_z0 : ‖w₀ - z₀‖ ≤ a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * μ ^ 2 := by
      rw [← hcast_w0]
      have htr := norm_cast_toRescaledFourier_sub_le N (s := s) (σ := 0) (s₁ := 2)
        ha0.le (by norm_num) (by norm_num) z0_hi
      have hpow2 : μ ^ (2 : ℝ) = μ ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow2] at htr
      calc ‖phaseCast N (s + 2) 0 s 0 _‖ ≤ a * μ ^ 2 * ‖z0_hi‖ := htr
        _ ≤ a * μ ^ 2 * (Real.sqrt 2 * restrictConst (s + 2) * B_φ * μ) :=
            mul_le_mul_of_nonneg_left hz0_hi_bd (by positivity)
        _ = a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * (μ ^ 2 * μ) := by ring
        _ ≤ a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * (μ ^ 2 * 1) := by gcongr
        _ = a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ) * μ ^ 2 := by ring
    rw [hψ0]
    calc ‖y₀ - z₀‖ = ‖(y₀ - w₀) + (w₀ - z₀)‖ := by congr 1; abel
      _ ≤ ‖y₀ - w₀‖ + ‖w₀ - z₀‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hy0_w0 hw0_z0
      _ = K_init * μ ^ 2 := by dsimp only [K_init, S_w]; ring
  set ρ_osc : ℝ := dbcDuhamelOscConst s a α β T B_φ * μ ^ 2
  set ρ_sol : ℝ := kgRemConstDBC s a α β * (2 * C_ψ) ^ 4
  set ρ_a : ℝ := nlsDispersionConst s a * B_φ * μ ^ 5
  have hgb_le : ∀ {t' : ℝ}, 0 ≤ t' → t' ≤ T_dom →
      gronwallBound (‖y₀ - ψa 0‖ + ρ_osc) (12 * kgNFConstDBC s a α β * C_ψ ^ 2)
        (ρ_sol + ρ_a) t' ≤ C_1 * μ ^ 2 := fun {t'} _ ht'_le ↦ by
    have hL_nn : 0 ≤ 12 * kgNFConstDBC s a α β * C_ψ ^ 2 := by positivity
    have hε_nn : 0 ≤ ρ_sol + ρ_a := by dsimp only [ρ_sol, ρ_a]; positivity
    have hK0 : 0 ≤ ‖y₀ - ψa 0‖ + ρ_osc := by dsimp only [ρ_osc]; positivity
    have hgr := (gronwallBound_mono hK0 hε_nn hL_nn ht'_le).trans
      (gronwallBound_le_exp_mul hK0 hL_nn hε_nn hTdom_nn)
    have hexp_eq : (12 * kgNFConstDBC s a α β * C_ψ ^ 2) * T_dom =
        12 * kgNFConstDBC s a α β * K_ψ ^ 2 * T := by
      dsimp only [C_ψ, T_dom]; field_simp [hμ_posN.ne']
    have hinit_tot : ‖y₀ - ψa 0‖ + ρ_osc ≤
        (K_init + dbcDuhamelOscConst s a α β T B_φ) * μ ^ 2 := by
      dsimp only [ρ_osc]
      calc ‖y₀ - ψa 0‖ + dbcDuhamelOscConst s a α β T B_φ * μ ^ 2
          ≤ K_init * μ ^ 2 + dbcDuhamelOscConst s a α β T B_φ * μ ^ 2 :=
            add_le_add hinit_le le_rfl
        _ = (K_init + dbcDuhamelOscConst s a α β T B_φ) * μ ^ 2 := by ring
    have hsrc_le : (ρ_sol + ρ_a) * T_dom ≤
        (16 * kgRemConstDBC s a α β * K_ψ ^ 4 + nlsDispersionConst s a * B_φ) * T * μ ^ 2 := by
      have heq : (ρ_sol + ρ_a) * T_dom =
          (16 * kgRemConstDBC s a α β * K_ψ ^ 4 * T +
            nlsDispersionConst s a * B_φ * T * μ) * μ ^ 2 := by
        dsimp only [ρ_sol, ρ_a, C_ψ, T_dom]; field_simp [hμ_posN.ne']; ring
      rw [heq]
      have h1 : nlsDispersionConst s a * B_φ * T * μ ≤
          nlsDispersionConst s a * B_φ * T * 1 := by gcongr
      calc (16 * kgRemConstDBC s a α β * K_ψ ^ 4 * T +
              nlsDispersionConst s a * B_φ * T * μ) * μ ^ 2
          ≤ (16 * kgRemConstDBC s a α β * K_ψ ^ 4 * T +
              nlsDispersionConst s a * B_φ * T * 1) * μ ^ 2 := by gcongr
        _ = (16 * kgRemConstDBC s a α β * K_ψ ^ 4 +
              nlsDispersionConst s a * B_φ) * T * μ ^ 2 := by ring
    rw [hexp_eq] at hgr
    refine hgr.trans ((mul_le_mul_of_nonneg_left (add_le_add hinit_tot hsrc_le)
      (Real.exp_pos _).le).trans_eq ?_)
    dsimp only [C_1, dbcLemma41Const, K_init, K_ψ]; ring
  have hboot : gronwallBound (‖y₀ - ψa 0‖ + ρ_osc) (12 * kgNFConstDBC s a α β * C_ψ ^ 2)
      (ρ_sol + ρ_a) T_dom < C_ψ := by
    have hgbT := hgb_le hTdom_nn le_rfl
    have hμ_c1 : μ ≤ K_ψ / (C_1 + 1) :=
      hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hlt0 : C_1 * μ < (C_1 + 1) * μ := mul_lt_mul_of_pos_right (lt_add_one C_1) hμ_posN
    have hlt1 : C_1 * μ ^ 2 < (C_1 + 1) * μ * μ := by
      calc C_1 * μ ^ 2 = (C_1 * μ) * μ := by ring
        _ < ((C_1 + 1) * μ) * μ := mul_lt_mul_of_pos_right hlt0 hμ_posN
        _ = (C_1 + 1) * μ * μ := by ring
    have hC1_nn : 0 ≤ C_1 := dbcLemma41Const_nonneg (α := α) (β := β) hs1 ha0 ha1 hT hB_φ
    have hle2 : (C_1 + 1) * μ ≤ K_ψ :=
      (mul_le_mul_of_nonneg_left hμ_c1 (by linarith)).trans_eq
        (mul_div_cancel₀ _ (by linarith))
    have hlt2 : (C_1 + 1) * μ * μ ≤ C_ψ := by
      simpa only [C_ψ] using mul_le_mul_of_nonneg_right hle2 hμ_posN.le
    exact hgbT.trans_lt (hlt1.trans_le hlt2)
  have hbt := cutoffHamFlow_duhamel_bootstrap (S_inv := {w : PhaseSpace N s 0 | IsSkewSymmetric w})
    hH_nf hZ_cl hTdom_nn hCψ_pos hNF_nn hRem_nn (by positivity)
    (mul_nonneg hKosc_nn (sq_nonneg μ)) h2CR hZ_nf hR_bd hX_split hS_flow
    hψa_der hψa_norm hRa_cont hRa_norm hRo_cont hRo_int hboot t ht
  exact ⟨cutoffHamFlow_zero _ _ _ _, hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2.1,
    hbt.2.2.2.2.1.trans (hgb_le (abs_nonneg t) (abs_le.2 ht)), hbt.2.2.2.2.2⟩

/-- **Lemma 4.1 (`\label{tilpsi1}`, DBC analytic strip)**: for `1 / 2 < s < 5 / 2`, `0 < σ`,
`0 < a < 1 / 3`, `0 ≤ T`, arbitrary `(α, β : ℝ)`, and odd initial datum
`φ₀ ∈ AnalyticCircleSobolev s σ` with `‖φ₀‖ ≤ 1`, there exists `0 < σ' < σ` with analytic NLS
persistence such that the normal-form skew-symmetric Klein–Gordon trajectory `y` stays `O(μ²)`-close
to `ψ^a` in `PhaseSpace N s 0` on `[-T / μ², T / μ²]`, and
`z = fromRescaledFourier ∘ kgTransformSkew ∘ y` solves the exact Dirichlet Klein–Gordon system
(`hamTotal`) while preserving `IsSkewSymmetric`. -/
theorem lemma_4_1_dbc_analytic {s σ a α β T : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (hσ : 0 < σ) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ 1) (hodd : IsOddAnalytic φ₀) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 4) σ') (μ_star C_1 C_ψ : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 < C_ψ ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) hσ'.le (φ_an τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_an τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (expToSobolevLift s s hσ φ₀)
        let w₀ : PhaseSpace N s 0 := toRescaledFourier N s 0 a ha0.le z₀
        let y₀ : PhaseSpace N s 0 := kgTransformSkewInv ha0.le ha1 α β w₀
        let ψa : ℝ → PhaseSpace N s 0 := nlsPsiApprox N hs1 le_rfl a
          (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) hσ'.le (φ_an τ))
        ∃ y z : ℝ → PhaseSpace N s 0,
          y 0 = y₀ ∧ z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            ‖y t‖ ≤ 2 * (C_ψ * μ) ∧
            y t ∈ Metric.ball (0 : PhaseSpace N s 0) (kgRadiusDBC s a α β) ∧
            IsSkewSymmetric (y t) ∧
            IsSkewSymmetric (z t) ∧
            z t = fromRescaledFourier N s 0 a ha0.le (kgTransformSkew ha0.le ha1 α β (y t)) ∧
            HasDerivAt y ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (fun w ↦ hamH0Rescaled N s 0 a ha0.le w + kgNormalFormSkew ha0.le ha1 α β w +
                kgRemainderSkew ha0.le ha1 α β w) (y t)) t ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            ‖y t - ψa t‖ ≤ C_1 * μ ^ 2) := by
  have hs4 : 1 / 2 < s + 4 := by linarith
  obtain ⟨σ', B_an, hσ', hσσ', hB_nn, hAn⟩ := exists_twoSidedPeriodicNLS_analytic
    (r := s + 4) (s := s) (σ := σ) (γ := nlsGamma a α β) (T₀ := a * T) (B₀ := 1)
    hs1 hs4 hσ (mul_nonneg ha0.le hT) zero_le_one
  obtain ⟨φ, φ_an, hPDE, hφ0_eval, hUniq, hCont, hInit, hDer, hEval, hBd, hOdd_an⟩ := hAn hφ₀
  let inc0 : AnalyticCircleSobolev (s + 4) σ' →L[ℂ] AnalyticCircleSobolev (s + 4) 0 :=
    AnalyticCircleSobolev.inclusion le_rfl hσ'.le
  let φ_0 : ℝ → AnalyticCircleSobolev (s + 4) 0 := fun τ ↦ inc0 (φ_an τ)
  have hCont0 : Continuous φ_0 := inc0.continuous.comp hCont
  have hOdd0 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_0 τ) := fun τ hτ ↦
    isOddAnalytic_inclusion (hOdd_an hodd τ hτ).1
  have hDer_s2 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
        (φ_0 τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_0 τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
            (analyticCubic hs4 le_rfl (φ_0 τ))) τ := fun τ hτ ↦ by
    have hd_an := hasDerivAt_inclusion_add_two hs4 hσ'.le φ_an hDer τ hτ
    let inc2_0 : AnalyticCircleSobolev (s + 2) σ' →L[ℂ] AnalyticCircleSobolev (s + 2) 0 :=
      AnalyticCircleSobolev.inclusion le_rfl hσ'.le
    have hcomp := (inc2_0.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hd_an
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ' ↦ ?_)).congr_deriv ?_
    · ext k; simp [inc2_0, φ_0, inc0]
    · ext k
      have hcub_an : analyticCubic hs4 le_rfl (φ_0 τ) = inc0 (analyticCubic hs4 hσ'.le (φ_an τ)) :=
        by
          apply evalPaper_injective hs4 le_rfl; ext x
          rw [evalPaper_inclusion hs4 le_rfl le_rfl hσ'.le,
            evalPaper_analyticCubic, evalPaper_analyticCubic,
            evalPaper_inclusion hs4 le_rfl le_rfl hσ'.le]
      rw [hcub_an]
      simp only [ContinuousLinearMap.coe_restrictScalars', AnalyticCircleSobolev.coeff_inclusion,
        AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, coeff_laplacianAnalytic, inc2_0, φ_0, inc0]
  have hBd0 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_0 τ‖ ≤ B_an := fun τ hτ ↦
    (AnalyticCircleSobolev.norm_inclusion_le le_rfl hσ'.le _).trans (hBd τ hτ)
  obtain ⟨hμ, hC1, hMain⟩ :=
    lemma_4_1_dbc_of_curve hs1 hs2 ha0 ha1 hT hB_nn φ_0 hCont0 hOdd0 hDer_s2 hBd0
  refine ⟨σ', hσ', hσσ', φ, φ_an, _, _, Real.sqrt 2 * restrictConst s * B_an + 1, hμ, hC1,
    by have := (restrictConst_pos hs1).le; positivity, hPDE, hφ0_eval, hUniq, hEval,
    hOdd_an hodd, fun N hN ↦ ?_⟩
  intro μ T_dom z₀ w₀ y₀ ψa
  let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_0 τ)
  have hφs_eq : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) hσ'.le
      (φ_an τ)) = φ_s := funext fun τ ↦ by ext k; simp [φ_s, φ_0, inc0]
  have hψa_eq : ψa = nlsPsiApprox N hs1 le_rfl a φ_s := by dsimp only [ψa]; rw [hφs_eq]
  have hφs0 : φ_s 0 = expToSobolevLift s s hσ φ₀ := by
    ext k
    simp only [φ_s, φ_0, inc0, AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expStripLift,
      coeff_expToSobolevLift]
  have hz₀_eq : μ • gridEmbed N hs1 le_rfl (φ_s 0) = z₀ := by rw [hφs0]
  let H_nf : PhaseSpace N s 0 → ℝ := fun w ↦
    hamH0Rescaled N s 0 a ha0.le w + kgNormalFormSkew ha0.le ha1 α β w +
      kgRemainderSkew ha0.le ha1 α β w
  have hT_cd := (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0) α
    β).2.2.2.1
  have hH_nf : ContDiff ℝ 2 H_nf :=
    let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
    ((((contDiff_hamH0Rescaled N s 0 a ha0.le).of_le hle).add
      ((isHomogHamClass_kgNormalFormSkew ha0.le ha1 α β).contDiff.of_le hle)).add
      (contDiff_kgRemainderSkew ha0.le ha1 α β hT_cd)).of_le (by norm_num)
  let y : ℝ → PhaseSpace N s 0 := fun t ↦
    cutoffHamFlow (phaseSymplecticForm N s 0) hH_nf (kgRadiusDBC_pos s a α β) t y₀
  let Φ : PhaseSpace N s 0 → PhaseSpace N s 0 :=
    fun w ↦ fromRescaledFourier N s 0 a ha0.le (kgTransformSkew ha0.le ha1 α β w)
  let z : ℝ → PhaseSpace N s 0 := fun t ↦ Φ (y t)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_fromRescaledFourier_comp ha0.le hT_cd
  have hy0_eq : y 0 = y₀ := cutoffHamFlow_zero _ _ _ _
  have hGlobal := (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0) α
    β).2.2.2.2.2.1
  have hz0_eq : z 0 = z₀ := by
    dsimp only [z, Φ]
    rw [hy0_eq]
    dsimp only [y₀]
    rw [(hGlobal w₀).2.1]
    dsimp only [w₀]
    rw [← toRescaledFourier_symm, LinearEquiv.symm_apply_apply]
  refine ⟨y, z, hy0_eq, hz0_eq, fun t ht ↦ ?_⟩
  have hm := hMain N hN t ht
  rw [hz₀_eq] at hm
  obtain ⟨-, hyn, hyb, hysk, hyder, hyerr, -⟩ := hm
  have hzsk : IsSkewSymmetric (z t) :=
    (isSkewSymmetric_fromRescaledFourier_iff ha0.le _).2 ((hGlobal (y t)).2.2.1 hysk)
  have hzder : HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
      (hamTotal a α β) (z t)) t := by
    have hcomp := ((hΦ_cd.differentiable (by simp) (y t)).hasFDerivAt).comp_hasDerivAt t hyder
    exact hcomp.congr_deriv ((hGlobal (y t)).2.2.2.2.2 hysk).2.2
  rw [hψa_eq]
  exact ⟨hyn, hyb, hysk, hzsk, rfl, hyder, hzder, hyerr⟩

/-- **Lemma 4.1 (`\label{tilpsi1}`, DBC Sobolev)**: for `1 / 2 < s < 5 / 2`, `0 < σ`,
`0 < a < 1 / 3`, `0 ≤ T`, `0 ≤ B₀`, arbitrary `(α, β : ℝ)`, and any odd initial datum
`φ₀ ∈ AnalyticCircleSobolev s σ` with `‖φ₀‖ ≤ B₀`, for all sufficiently fine lattices
`latticeSpacing N ≤ μ_star`, the normal-form skew-symmetric Klein–Gordon trajectory `y` stays
`O(μ²)`-close to `ψ^a` in `PhaseSpace N s 0` on `[-T / μ², T / μ²]` without any coupling
restriction `γ ≤ γ*`. -/
theorem lemma_4_1_dbc_sobolev {s σ a α β T B₀ : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (hσ : 0 < σ) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (_hB₀ : 0 ≤ B₀)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀) (hodd : IsOddAnalytic φ₀) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (s + 4) 0) (μ_star C_1 C_ψ : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 < C_ψ ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (expToSobolevLift s s hσ φ₀)
        let w₀ : PhaseSpace N s 0 := toRescaledFourier N s 0 a ha0.le z₀
        let y₀ : PhaseSpace N s 0 := kgTransformSkewInv ha0.le ha1 α β w₀
        let ψa : ℝ → PhaseSpace N s 0 := nlsPsiApprox N hs1 le_rfl a
          (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_sob τ))
        ∃ y z : ℝ → PhaseSpace N s 0,
          y 0 = y₀ ∧ z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            ‖y t‖ ≤ 2 * (C_ψ * μ) ∧
            y t ∈ Metric.ball (0 : PhaseSpace N s 0) (kgRadiusDBC s a α β) ∧
            IsSkewSymmetric (y t) ∧
            IsSkewSymmetric (z t) ∧
            z t = fromRescaledFourier N s 0 a ha0.le (kgTransformSkew ha0.le ha1 α β (y t)) ∧
            HasDerivAt y ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (fun w ↦ hamH0Rescaled N s 0 a ha0.le w + kgNormalFormSkew ha0.le ha1 α β w +
                kgRemainderSkew ha0.le ha1 α β w) (y t)) t ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            ‖y t - ψa t‖ ≤ C_1 * μ ^ 2) := by
  let B_φ : ℝ := nlsSobolevBound (s + 4) s σ (nlsGamma a α β) (a * T) B₀
  have hB_nn : 0 ≤ B_φ := nlsSobolevBound_nonneg _ _ _ _ _ _
  obtain ⟨φ, φ_sob, hPDE, hφ0_eval, hUniq, hCont, hInit, hDer, hEval, hBd, hOdd_sob⟩ :=
    exists_twoSidedPeriodicNLS_sobolev (r := s + 4) (γ := nlsGamma a α β) (T₀ := a * T)
      hs1 hσ (by linarith) (mul_nonneg ha0.le hT) φ₀
  have hBd' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_sob τ‖ ≤ B_φ := fun τ hτ ↦
    (hBd τ hτ).trans (nlsSobolevBound_mono_norm (s + 4) s σ (nlsGamma a α β) (a * T) hφ₀)
  have hDer' := hasDerivAt_inclusion_add_two (by linarith : 1 / 2 < s + 4) le_rfl φ_sob hDer
  have hOdd' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_sob τ) := fun τ hτ ↦
    (hOdd_sob hodd τ hτ).1
  obtain ⟨hμ, hC1, hMain⟩ :=
    lemma_4_1_dbc_of_curve hs1 hs2 ha0 ha1 hT hB_nn φ_sob hCont hOdd' hDer' hBd'
  refine ⟨φ, φ_sob, _, _, Real.sqrt 2 * restrictConst s * B_φ + 1, hμ, hC1,
    by have := (restrictConst_pos hs1).le; positivity, hPDE, hφ0_eval, hUniq, hEval,
    hOdd_sob hodd, fun N hN ↦ ?_⟩
  intro μ T_dom z₀ w₀ y₀ ψa
  let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_sob τ)
  have hφs0 : φ_s 0 = expToSobolevLift s s hσ φ₀ := by
    ext k
    simp only [φ_s, AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expToSobolevLift]
  have hz₀_eq : μ • gridEmbed N hs1 le_rfl (φ_s 0) = z₀ := by rw [hφs0]
  let H_nf : PhaseSpace N s 0 → ℝ := fun w ↦
    hamH0Rescaled N s 0 a ha0.le w + kgNormalFormSkew ha0.le ha1 α β w +
      kgRemainderSkew ha0.le ha1 α β w
  have hT_cd := (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0) α
    β).2.2.2.1
  have hH_nf : ContDiff ℝ 2 H_nf :=
    let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
    ((((contDiff_hamH0Rescaled N s 0 a ha0.le).of_le hle).add
      ((isHomogHamClass_kgNormalFormSkew ha0.le ha1 α β).contDiff.of_le hle)).add
      (contDiff_kgRemainderSkew ha0.le ha1 α β hT_cd)).of_le (by norm_num)
  let y : ℝ → PhaseSpace N s 0 := fun t ↦
    cutoffHamFlow (phaseSymplecticForm N s 0) hH_nf (kgRadiusDBC_pos s a α β) t y₀
  let Φ : PhaseSpace N s 0 → PhaseSpace N s 0 :=
    fun w ↦ fromRescaledFourier N s 0 a ha0.le (kgTransformSkew ha0.le ha1 α β w)
  let z : ℝ → PhaseSpace N s 0 := fun t ↦ Φ (y t)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_fromRescaledFourier_comp ha0.le hT_cd
  have hy0_eq : y 0 = y₀ := cutoffHamFlow_zero _ _ _ _
  have hGlobal := (theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0) α
    β).2.2.2.2.2.1
  have hz0_eq : z 0 = z₀ := by
    dsimp only [z, Φ]
    rw [hy0_eq]
    dsimp only [y₀]
    rw [(hGlobal w₀).2.1]
    dsimp only [w₀]
    rw [← toRescaledFourier_symm, LinearEquiv.symm_apply_apply]
  refine ⟨y, z, hy0_eq, hz0_eq, fun t ht ↦ ?_⟩
  have hm := hMain N hN t ht
  rw [hz₀_eq] at hm
  obtain ⟨-, hyn, hyb, hysk, hyder, hyerr, -⟩ := hm
  have hzsk : IsSkewSymmetric (z t) :=
    (isSkewSymmetric_fromRescaledFourier_iff ha0.le _).2 ((hGlobal (y t)).2.2.1 hysk)
  have hzder : HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
      (hamTotal a α β) (z t)) t := by
    have hcomp := ((hΦ_cd.differentiable (by simp) (y t)).hasFDerivAt).comp_hasDerivAt t hyder
    exact hcomp.congr_deriv ((hGlobal (y t)).2.2.2.2.2 hysk).2.2
  exact ⟨hyn, hyb, hysk, hzsk, rfl, hyder, hzder, hyerr⟩

end DBCLemma41

end Papers.arxiv_0802_2211

end
