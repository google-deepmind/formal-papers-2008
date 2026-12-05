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

public import Papers.arxiv_0802_2211.ShortTimeExpansion

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems (Theorem 2.1 and Remark 2.1)

This module establishes the long-time periodic and Dirichlet NLS approximation theorem
**Theorem 2.1 (`\label{t.22}`)** and **Remark 2.1 (`\label{r.2}`)** of Bambusi, Carati, and
Penati (`arXiv:0802.2211v1`), strictly inside `namespace Papers.«arxiv-0802.2211»` under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».theorem_2_1_pbc_analytic`, `theorem_2_1_pbc_sobolev`:
  **Theorem 2.1 (`\label{t.22}`, PBC)** in the positive analytic strip (`0 < σ' < σ`) for
  arbitrary `(α, β : ℝ)` (`1 / 2 < s`), for unit (`‖φ₀‖ ≤ 1`) and arbitrary (`‖φ₀‖ ≤ B₀`) data.
* `Papers.«arxiv-0802.2211».remark_2_1_alpha_zero_pbc_skew`,
  `Papers.«arxiv-0802.2211».remark_2_1_pbc_sobolev_dbc_subcase`:
  **Remark 2.1 (`\label{r.2}`)** invariance of skew-symmetry at `α = 0` (`V(x) = V(-x)`).
* `Papers.«arxiv-0802.2211».theorem_2_1_dbc_of_curve`,
  `Papers.«arxiv-0802.2211».theorem_2_1_dbc_analytic`, `theorem_2_1_dbc_sobolev`,
  `Papers.«arxiv-0802.2211».theorem_2_1_dbc_intrinsic`:
  **Theorem 2.1 (`\label{t.22}`, DBC)** across `1 / 2 < s < 5 / 2` (`σ' = 0`), together with the
  intrinsic `N`-site Dirichlet Hamiltonian trajectory in `DBCPhaseSpace N s 0`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

section Helpers

private lemma isOddAnalytic_inclusion_mt {t s τ σ : ℝ} {ht : t ≤ s} {hτσ : τ ≤ σ}
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) :
    IsOddAnalytic (AnalyticCircleSobolev.inclusion ht hτσ u) := by
  rw [isOddAnalytic_def] at hu ⊢
  intro k; simp only [AnalyticCircleSobolev.coeff_inclusion, hu k]

private lemma unique_hamTotalPBC {N : ℕ} {s σ' a α β T_dom : ℝ} (hT : 0 ≤ T_dom)
    {z z' : ℝ → PhaseSpace N s σ'} (hz0 : z' 0 = z 0)
    (hz : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z
      ((phaseSymplecticForm N s σ').hamiltonianVectorField (hamTotalPBC a α β) (z t)) t)
    (hz' : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
      ((phaseSymplecticForm N s σ').hamiltonianVectorField (hamTotalPBC a α β) (z' t)) t) :
    ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t :=
  eq_of_hasDerivWithinAt_hamiltonianVectorField (phaseSymplecticForm N s σ')
    ((contDiff_hamTotalPBC a α β).of_le le_top) hT
    (fun t ht ↦ (hz' t ht).hasDerivWithinAt) (fun t ht ↦ (hz t ht).hasDerivWithinAt) hz0

private lemma unique_hamTotal {N : ℕ} {s a α β T_dom : ℝ} (hT : 0 ≤ T_dom)
    {z z' : ℝ → PhaseSpace N s 0} (hz0 : z' 0 = z 0)
    (hz : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z
      ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z t)) t)
    (hz' : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
      ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) :
    ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t :=
  eq_of_hasDerivWithinAt_hamiltonianVectorField (phaseSymplecticForm N s 0)
    ((contDiff_hamTotal a α β).of_le le_top) hT
    (fun t ht ↦ (hz' t ht).hasDerivWithinAt) (fun t ht ↦ (hz t ht).hasDerivWithinAt) hz0

end Helpers

section PBCTheorem21

theorem theorem_2_1_pbc_of_curve {s σ' a α β T B_φ : ℝ} (hs : 1 / 2 < s) (hσ' : 0 ≤ σ')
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
    ∃ μ_star C : ℝ, 0 < μ_star ∧ 0 ≤ C ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
          (φ_curve τ)
        let z₀ : PhaseSpace N s σ' := μ • gridEmbed N hs hσ' (φ_s 0)
        ∃ z z₁ : ℝ → PhaseSpace N s σ',
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
              (hamTotalPBC a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs hσ' a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C) ∧
          (∀ z' : ℝ → PhaseSpace N s σ', z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s σ').hamiltonianVectorField (hamTotalPBC a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  obtain ⟨hμ_pos, hC1_nn, hMain⟩ :=
    lemma_4_1_pbc_of_curve hs hσ' ha0 ha1 hT hB_φ φ_curve hφ_cont hφ_der hφ_bd
  set K_ψ := Real.sqrt 2 * restrictConst s * B_φ + 1
  set C₁_base :=
    Real.exp (12 * kgNFConstPBC s a α β * K_ψ ^ 2 * T) *
      ((16 * kgShiftConstPBC s a α β *
          (Real.sqrt (Real.sqrt (1 + 4 * a)) * (Real.sqrt 2 * restrictConst s * B_φ)) ^ 2 +
        a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ)) +
      (16 * kgRemConstPBC s a α β * K_ψ ^ 4 +
        (nlsDispersionConst s a * B_φ +
          quarticRemPBCConst (s + 2) 2 a α β *
            (Real.sqrt 2 * restrictConst (s + 2) * B_φ) ^ 3)) * T)
  set C := Real.sqrt (Real.sqrt (1 + 4 * a)) *
      (kgShiftConstPBC s a α β * (2 * K_ψ) ^ 2 + C₁_base) +
    a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ)
  have hrc_s := (restrictConst_pos hs).le
  have hrc_s2 := (restrictConst_pos (by linarith : 1 / 2 < s + 2)).le
  have hhc := (homologicalConst_pos ha0.le ha1).le
  have hcp := (cubicPBCHamConst_pos hs).le
  have hShift : 0 ≤ kgShiftConstPBC s a α β := by rw [kgShiftConstPBC_def]; positivity
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨_, C, hμ_pos, hC_nn, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_posN.ne'
  have hμ1 : μ ≤ 1 := hN.trans (min_le_left _ _)
  let w₀ : PhaseSpace N s σ' := toRescaledFourier N s σ' a ha0.le z₀
  let y₀ : PhaseSpace N s σ' := kgTransformPBCInv ha0.le ha1 α β w₀
  let H_nf : PhaseSpace N s σ' → ℝ := fun w ↦
    hamH0Rescaled N s σ' a ha0.le w + kgNormalFormPBC ha0.le ha1 α β w +
      kgRemainderPBC ha0.le ha1 α β w
  have hThm := theorem_3_1_pbc N hs hσ' ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0)
    (by norm_num) α β
  have hT_cd := hThm.2.2.2.1
  have hGlobal := hThm.2.2.2.2.2.1
  have hH_nf : ContDiff ℝ 2 H_nf :=
    let hle : (∞ : WithTop ℕ∞) ≤ ⊤ := le_top
    ((((contDiff_hamH0Rescaled N s σ' a ha0.le).of_le hle).add
      (hThm.2.1.contDiff.of_le hle)).add
      (contDiff_kgRemainderPBC ha0.le ha1 α β hT_cd)).of_le (by norm_num)
  let y : ℝ → PhaseSpace N s σ' := fun t ↦
    cutoffHamFlow (phaseSymplecticForm N s σ') hH_nf (kgRadiusPBC_pos s a α β) t y₀
  let Φ : PhaseSpace N s σ' → PhaseSpace N s σ' :=
    fun w ↦ fromRescaledFourier N s σ' a ha0.le (kgTransformPBC ha0.le ha1 α β w)
  let z : ℝ → PhaseSpace N s σ' := fun t ↦ Φ (y t)
  let ψa : ℝ → PhaseSpace N s σ' := nlsPsiApprox N hs hσ' a φ_s
  let z₁ : ℝ → PhaseSpace N s σ' := fun t ↦ (μ ^ 2)⁻¹ • (z t - ψa t)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_fromRescaledFourier_comp ha0.le hT_cd
  have hz0_eq : z 0 = z₀ := by
    dsimp only [z, Φ, y]
    rw [cutoffHamFlow_zero]
    dsimp only [y₀]
    rw [(hGlobal w₀).2.1]
    dsimp only [w₀]
    rw [← toRescaledFourier_symm, LinearEquiv.symm_apply_apply]
  have hz_prop : ∀ t ∈ Set.Icc (-T_dom) T_dom,
      HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
        (hamTotalPBC a α β) (z t)) t ∧
      z t = μ • nlsZApprox N hs hσ' a φ_s t + μ ^ 2 • z₁ t ∧
      ‖z₁ t‖ ≤ C := fun t ht ↦ by
    obtain ⟨-, hy_norm, hy_ball, hyder, hyerr, -⟩ := hMain N hN t ht
    have hzder : HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
        (hamTotalPBC a α β) (z t)) t := by
      have hcomp := ((hΦ_cd.differentiable (by simp) (y t)).hasFDerivAt).comp_hasDerivAt t hyder
      exact hcomp.congr_deriv (hGlobal (y t)).2.2.2.2
    have hsplit : z t = μ • nlsZApprox N hs hσ' a φ_s t + μ ^ 2 • z₁ t := by
      dsimp only [z₁, ψa]
      rw [smul_smul, mul_inv_cancel₀ hμ2_ne, one_smul, nlsPsiApprox_def]
      abel
    let φ_2 : ℝ → AnalyticCircleSobolev (s + 2) σ' := fun τ ↦
      AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl (φ_curve τ)
    have hφ_s_eq : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl
        (φ_2 τ)) = φ_s := funext fun τ ↦ by ext k; simp [φ_2, φ_s]
    have hτ : a * μ ^ 2 * t ∈ Set.Icc (-(a * T)) (a * T) :=
      scaled_time_mem_Icc ha0 hμ_posN
        (show t ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
          convert ht using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
    have hbd_2t : ‖φ_2 (a * μ ^ 2 * t)‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
    have htot := norm_fromRescaledFourier_kgTransformPBC_sub_nlsPsiApprox_le hs hσ' ha0.le ha1 hμ1
      φ_2 hbd_2t hy_ball hy_norm (by simpa only [hφ_s_eq] using hyerr)
    have hz1_bd : ‖z₁ t‖ ≤ C := by
      dsimp only [z₁, ψa]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg μ))]
      calc (μ ^ 2)⁻¹ * ‖z t - nlsPsiApprox N hs hσ' a φ_s t‖
          ≤ (μ ^ 2)⁻¹ * (C * μ ^ 2) := by
            gcongr
            simpa only [hφ_s_eq, z, Φ] using htot
        _ = C := by field_simp [hμ2_ne]
    exact ⟨hzder, hsplit, hz1_bd⟩
  refine ⟨z, z₁, hz0_eq, hz_prop, fun z' hz0' hz_der' ↦
    unique_hamTotalPBC (div_nonneg hT (sq_nonneg _)) (hz0'.trans hz0_eq.symm)
      (fun t ht ↦ (hz_prop t ht).1) hz_der'⟩

/-- **Theorem 2.1 (`\label{t.22}`, PBC general amplitude, `0 < σ' < σ`)**: for `1 / 2 < s`,
`0 < σ`, `0 < a < 1 / 3`, `0 ≤ T`, `0 ≤ B₀`, arbitrary parameters `(α, β : ℝ)`, and any initial
datum `φ₀ ∈ AnalyticCircleSobolev s σ` with `‖φ₀‖ ≤ B₀`, there exists `0 < σ' < σ` such that the
unique exact periodic Klein–Gordon solution `z` satisfies `z(t) = μ z^a(t) + μ² z₁(t)` with
`‖z₁(t)‖_{s,σ'} ≤ C` uniformly on `[-T / μ², T / μ²]` for all `latticeSpacing N ≤ μ_star`. -/
theorem theorem_2_1_pbc_sobolev {s σ a α β T B₀ : ℝ} (hs : 1 / 2 < s) (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB₀ : 0 ≤ B₀)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 4) σ') (μ_star C : ℝ),
      0 < μ_star ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs hσ.le φ₀ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) hσ'.le (φ_an τ) x = φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
          (φ_an τ)
        let z₀ : PhaseSpace N s σ' := μ • gridEmbed N hs hσ'.le (expStripLift s s hσσ' φ₀)
        ∃ z z₁ : ℝ → PhaseSpace N s σ',
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
              (hamTotalPBC a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs hσ'.le a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C) ∧
          (∀ z' : ℝ → PhaseSpace N s σ', z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s σ').hamiltonianVectorField (hamTotalPBC a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  have hs4 : 1 / 2 < s + 4 := by linarith
  obtain ⟨σ', B_an, hσ', hσσ', hB_nn, hAn⟩ := exists_twoSidedPeriodicNLS_analytic
    (r := s + 4) (s := s) (σ := σ) (γ := nlsGamma a α β) (T₀ := a * T) (B₀ := B₀)
    hs hs4 hσ (mul_nonneg ha0.le hT) hB₀
  obtain ⟨φ, φ_an, hPDE, hφ0_eval, _, hCont, hInit, hDer, hEval, hBd, -⟩ := hAn hφ₀
  obtain ⟨μ_star, C, hμ, hC, hMain⟩ :=
    theorem_2_1_pbc_of_curve hs hσ'.le ha0 ha1 hT hB_nn φ_an hCont
      (hasDerivAt_inclusion_add_two hs4 hσ'.le φ_an hDer) hBd
  refine ⟨σ', hσ', hσσ', φ, φ_an, μ_star, C, hμ, hC, hPDE, hφ0_eval, hEval, fun N hN ↦ ?_⟩
  have hinc0 : AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_an 0) =
      expStripLift s s hσσ' φ₀ := by
    ext k; simp only [AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expStripLift]
  simpa only [hinc0] using hMain N hN

/-- **Theorem 2.1 (`\label{t.22}`, PBC analytic strip, `‖φ₀‖ ≤ 1`)**: for `1 / 2 < s`, `0 < σ`,
`0 < a < 1 / 3`, `0 ≤ T`, arbitrary `(α, β : ℝ)`, and any initial datum
`φ₀ ∈ AnalyticCircleSobolev s σ` with `‖φ₀‖ ≤ 1`, there exists `0 < σ' < σ` such that the unique
exact periodic Klein–Gordon solution `z` satisfies `z(t) = μ z^a(t) + μ² z₁(t)` with
`‖z₁(t)‖_{s,σ'} ≤ C` uniformly on `[-T / μ², T / μ²]` for all `latticeSpacing N ≤ μ_star`. -/
theorem theorem_2_1_pbc_analytic {s σ a α β T : ℝ} (hs : 1 / 2 < s) (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ 1) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 4) σ') (μ_star C : ℝ),
      0 < μ_star ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs hσ.le φ₀ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) hσ'.le (φ_an τ) x = φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
          (φ_an τ)
        let z₀ : PhaseSpace N s σ' := μ • gridEmbed N hs hσ'.le (expStripLift s s hσσ' φ₀)
        ∃ z z₁ : ℝ → PhaseSpace N s σ',
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
              (hamTotalPBC a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs hσ'.le a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C) ∧
          (∀ z' : ℝ → PhaseSpace N s σ', z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s σ').hamiltonianVectorField (hamTotalPBC a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) :=
  theorem_2_1_pbc_sobolev hs hσ ha0 ha1 hT zero_le_one hφ₀

end PBCTheorem21

section Remark21

/-- **Remark 2.1 (`\label{r.2}`, flow invariance)**: when `α = 0` (even on-site potential
`V(x) = V(-x)`), any `HasDerivAt` solution `z` of the periodic Klein–Gordon system `hamTotalPBC` on
`[-T_dom, T_dom]` with skew-symmetric initial datum `z(0)` remains skew-symmetric for all
`t ∈ [-T_dom, T_dom]`. -/
theorem remark_2_1_alpha_zero_pbc_skew {N : ℕ} {s σ a β T_dom : ℝ} (hT : 0 ≤ T_dom)
    {z : ℝ → PhaseSpace N s σ} (hz0 : IsSkewSymmetric (z 0))
    (hz : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamTotalPBC a 0 β) (z t)) t) :
    ∀ t ∈ Set.Icc (-T_dom) T_dom, IsSkewSymmetric (z t) := by
  let RCLM : PhaseSpace N s σ →L[ℝ] PhaseSpace N s σ :=
    (reflectPhase N s σ).toLinearMap.toContinuousLinearMap
  let z_ref : ℝ → PhaseSpace N s σ := fun t ↦ RCLM (z t)
  have hRCLM : ∀ w : PhaseSpace N s σ, RCLM w = reflectPhase N s σ w := fun w ↦ rfl
  have hz0_ref : z_ref 0 = z 0 := by
    rw [show z_ref 0 = reflectPhase N s σ (z 0) from hRCLM (z 0)]
    exact (isSkewSymmetric_iff_reflectPhase (z 0)).1 hz0
  have hz_ref_der : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z_ref
      ((phaseSymplecticForm N s σ).hamiltonianVectorField (hamTotalPBC a 0 β) (z_ref t)) t := by
    intro t ht
    have hcomp := RCLM.hasFDerivAt.comp_hasDerivAt t (hz t ht)
    refine hcomp.congr_deriv ?_
    rw [hRCLM, show z_ref t = reflectPhase N s σ (z t) from hRCLM (z t)]
    exact reflectPhase_hamiltonianVectorField
      ((contDiff_hamTotalPBC a 0 β).differentiable (by simp))
      (hamTotalPBC_zero_reflectPhase a β) (z t)
  intro t ht
  have heq := unique_hamTotalPBC hT hz0_ref hz hz_ref_der t ht
  rw [show z_ref t = reflectPhase N s σ (z t) from hRCLM (z t)] at heq
  exact (isSkewSymmetric_iff_reflectPhase (z t)).2 heq

/-- **Remark 2.1 (`\label{r.2}`, DBC as a subcase of PBC for `α = 0`)**: when `α = 0` and `φ₀` is
odd, the periodic Theorem 2.1 trajectory `z` in `PhaseSpace N s 0` preserves `IsSkewSymmetric` on
`[-T / μ², T / μ²]` and projects via `dbcProject` to the unique exact solution `dbcProject ∘ z` of
the intrinsic Dirichlet Hamiltonian system `(dbcSymplecticForm N s 0).hamiltonianVectorField
(dbcHamTotal a 0 β)` with `dbcExtend (dbcProject (z t)) = z t`. -/
theorem remark_2_1_pbc_sobolev_dbc_subcase {s σ a β T B₀ : ℝ} (hs : 1 / 2 < s) (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (_hB₀ : 0 ≤ B₀)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀) (hodd : IsOddAnalytic φ₀) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (s + 4) 0) (μ_star C : ℝ),
      0 < μ_star ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a 0 β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs hσ.le φ₀ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
          (φ_sob τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs le_rfl (expToSobolevLift s s hσ φ₀)
        ∃ z z₁ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            dbcExtend N s 0 (dbcProject N s 0 (z t)) = z t ∧
            HasDerivAt (fun τ ↦ dbcProject N s 0 (z τ))
              ((dbcSymplecticForm N s 0).hamiltonianVectorField (dbcHamTotal a 0 β)
                (dbcProject N s 0 (z t))) t ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a 0 β) (z t)) t ∧
            z t = μ • nlsZApprox N hs le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a 0 β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t) ∧
          (∀ w' : ℝ → DBCPhaseSpace N s 0, w' 0 = dbcProject N s 0 z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt w'
              ((dbcSymplecticForm N s 0).hamiltonianVectorField (dbcHamTotal a 0 β) (w' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, w' t = dbcProject N s 0 (z t))) := by
  let B_φ : ℝ := nlsSobolevBound (s + 4) s σ (nlsGamma a 0 β) (a * T) B₀
  have hB_nn : 0 ≤ B_φ := nlsSobolevBound_nonneg _ _ _ _ _ _
  obtain ⟨φ, φ_sob, hPDE, hφ0_eval, _, hCont, hInit, hDer, hEval, hBd, hOdd_sob⟩ :=
    exists_twoSidedPeriodicNLS_sobolev (r := s + 4) (γ := nlsGamma a 0 β) (T₀ := a * T)
      hs hσ (by linarith) (mul_nonneg ha0.le hT) φ₀
  have hBd' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_sob τ‖ ≤ B_φ := fun τ hτ ↦
    (hBd τ hτ).trans (nlsSobolevBound_mono_norm (s + 4) s σ (nlsGamma a 0 β) (a * T) hφ₀)
  obtain ⟨μ_star, C, hμ, hC, hMain_curve⟩ :=
    theorem_2_1_pbc_of_curve (α := 0) hs le_rfl ha0 ha1 hT hB_nn φ_sob hCont
      (hasDerivAt_inclusion_add_two (by linarith : 1 / 2 < s + 4) le_rfl φ_sob hDer) hBd'
  refine ⟨φ, φ_sob, μ_star, C, hμ, hC, hPDE, hφ0_eval, hEval, hOdd_sob hodd, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  have hinc0 : AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_sob 0) =
      expToSobolevLift s s hσ φ₀ := by
    ext k; simp only [AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expToSobolevLift]
  obtain ⟨z, z₁, hz0, hz_prop, -⟩ := by simpa only [hinc0] using hMain_curve N hN
  have hz0_sk : IsSkewSymmetric (z 0) := by
    rw [hz0]
    have hodd_lift : IsOddAnalytic (expToSobolevLift s s hσ φ₀) := by
      rw [isOddAnalytic_def] at hodd ⊢; intro k; simp [coeff_expToSobolevLift, hodd k]
    have hsk_emb := isSkewSymmetric_gridEmbed_of_isOdd (N := N) hs le_rfl hodd_lift
    rw [isSkewSymmetric_iff_reflectPhase] at hsk_emb ⊢
    rw [map_smul, hsk_emb]
  have hsk_all := remark_2_1_alpha_zero_pbc_skew (div_nonneg hT (sq_nonneg _)) hz0_sk
    (fun t ht ↦ (hz_prop t ht).1)
  have hHam_eq : hamTotal (N := N) (s := s) (σ := 0) a 0 β = hamTotalPBC a 0 β := by
    ext w; rw [hamTotal_def, hamTotalPBC_def, hamH1_zero_left, hamH1PBC_zero_left]
  have hder_total_fn : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z
      ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a 0 β) (z t)) t :=
    fun t ht ↦ by simpa only [hHam_eq] using (hz_prop t ht).1
  have hder_dbc_fn : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt (fun τ ↦ dbcProject N s 0 (z τ))
      ((dbcSymplecticForm N s 0).hamiltonianVectorField (dbcHamTotal a 0 β)
        (dbcProject N s 0 (z t))) t := fun t ht ↦ by
    have hext : dbcExtend N s 0 (dbcProject N s 0 (z t)) = z t :=
      dbcExtend_dbcProject_of_isSkewSymmetric (hsk_all t ht)
    have hcomp := (dbcProject N s 0).hasFDerivAt.comp_hasDerivAt t (hder_total_fn t ht)
    refine hcomp.congr_deriv ?_
    conv_lhs =>
      rw [← hext, hamiltonianVectorField_hamTotal_dbcExtend a 0 β (dbcProject N s 0 (z t)),
        dbcProject_dbcExtend]
  refine ⟨z, z₁, hz0, fun t ht ↦ ?_,
    fun z' hz0' hz_der' ↦ unique_hamTotal (div_nonneg hT (sq_nonneg _))
      (hz0'.trans hz0.symm) hder_total_fn hz_der',
    fun w' hw0' hw_der' ↦ eq_of_hasDerivWithinAt_hamiltonianVectorField (dbcSymplecticForm N s 0)
      ((contDiff_dbcHamTotal a 0 β).of_le le_top) (div_nonneg hT (sq_nonneg _))
      (fun t ht ↦ (hw_der' t ht).hasDerivWithinAt)
      (fun t ht ↦ (hder_dbc_fn t ht).hasDerivWithinAt)
      (hw0'.trans (congrArg (dbcProject N s 0) hz0).symm)⟩
  have hsk := hsk_all t ht
  exact ⟨hsk, dbcExtend_dbcProject_of_isSkewSymmetric hsk, hder_dbc_fn t ht, hder_total_fn t ht,
    (hz_prop t ht).2.1, (hz_prop t ht).2.2⟩

end Remark21

section DBCTheorem21

/-- Curve-level **Theorem 2.1 (`\label{t.22}`, DBC)** for any `C¹` skew-symmetric NLS curve
`φ_curve : ℝ → AnalyticCircleSobolev (s + 4) 0`. -/
theorem theorem_2_1_dbc_of_curve {s a α β T B_φ : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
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
    ∃ μ_star C : ℝ, 0 < μ_star ∧ 0 ≤ C ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
          (φ_curve τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (φ_s 0)
        ∃ z z₁ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  obtain ⟨hμ_pos, hC1_nn, hMain⟩ :=
    lemma_4_1_dbc_of_curve hs1 hs2 ha0 ha1 hT hB_φ φ_curve hφ_cont hφ_odd hφ_der hφ_bd
  set K_ψ := Real.sqrt 2 * restrictConst s * B_φ + 1
  set C₁_base := dbcLemma41Const s a α β T B_φ
  set C := Real.sqrt (Real.sqrt (1 + 4 * a)) *
      (kgShiftConstDBC s a α β * (2 * K_ψ) ^ 2 + C₁_base) +
    a * (Real.sqrt 2 * restrictConst (s + 2) * B_φ)
  have hrc_s := (restrictConst_pos hs1).le
  have hrc_s2 := (restrictConst_pos (by linarith : 1 / 2 < s + 2)).le
  have hhc := (homologicalConst_pos ha0.le ha1).le
  have hcd := (cubicDBCHamConst_pos hs1).le
  have hShift : 0 ≤ kgShiftConstDBC s a α β := by rw [kgShiftConstDBC_def]; positivity
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨dbcLemma41MuStar s a α β T B_φ, C, hμ_pos, hC_nn, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  have hμ_posN : 0 < μ := latticeSpacing_pos N
  have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_posN.ne'
  have hμ1 : μ ≤ 1 := hN.trans (dbcLemma41MuStar_le_one _ _ _ _ _ _)
  let w₀ : PhaseSpace N s 0 := toRescaledFourier N s 0 a ha0.le z₀
  let y₀ : PhaseSpace N s 0 := kgTransformSkewInv ha0.le ha1 α β w₀
  let H_nf : PhaseSpace N s 0 → ℝ := fun w ↦
    hamH0Rescaled N s 0 a ha0.le w + kgNormalFormSkew ha0.le ha1 α β w +
      kgRemainderSkew ha0.le ha1 α β w
  have hThm := theorem_3_1_dbc N hs1 hs2 ha0.le ha1 le_rfl (by linarith : 1 / 2 < s - 0) α β
  have hT_cd := hThm.2.2.2.1
  have hGlobal := hThm.2.2.2.2.2.1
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
  let ψa : ℝ → PhaseSpace N s 0 := nlsPsiApprox N hs1 le_rfl a φ_s
  let z₁ : ℝ → PhaseSpace N s 0 := fun t ↦ (μ ^ 2)⁻¹ • (z t - ψa t)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_fromRescaledFourier_comp ha0.le hT_cd
  have hz0_eq : z 0 = z₀ := by
    dsimp only [z, Φ, y]
    rw [cutoffHamFlow_zero]
    dsimp only [y₀]
    rw [(hGlobal w₀).2.1]
    dsimp only [w₀]
    rw [← toRescaledFourier_symm, LinearEquiv.symm_apply_apply]
  have hz_prop : ∀ t ∈ Set.Icc (-T_dom) T_dom,
      IsSkewSymmetric (z t) ∧
      HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
        (hamTotal a α β) (z t)) t ∧
      z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
      ‖z₁ t‖ ≤ C := fun t ht ↦ by
    obtain ⟨-, hy_norm, hy_ball, hysk, hyder, hyerr, -⟩ := hMain N hN t ht
    have hzsk : IsSkewSymmetric (z t) :=
      (isSkewSymmetric_fromRescaledFourier_iff ha0.le _).2 ((hGlobal (y t)).2.2.1 hysk)
    have hzder : HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
        (hamTotal a α β) (z t)) t := by
      have hcomp := ((hΦ_cd.differentiable (by simp) (y t)).hasFDerivAt).comp_hasDerivAt t hyder
      exact hcomp.congr_deriv ((hGlobal (y t)).2.2.2.2.2 hysk).2.2
    have hsplit : z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t := by
      dsimp only [z₁, ψa]
      rw [smul_smul, mul_inv_cancel₀ hμ2_ne, one_smul, nlsPsiApprox_def]
      abel
    let φ_2 : ℝ → AnalyticCircleSobolev (s + 2) 0 := fun τ ↦
      AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl (φ_curve τ)
    have hφ_s_eq : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 2) le_rfl
        (φ_2 τ)) = φ_s := funext fun τ ↦ by ext k; simp [φ_2, φ_s]
    have hτ : a * μ ^ 2 * t ∈ Set.Icc (-(a * T)) (a * T) :=
      scaled_time_mem_Icc ha0 hμ_posN
        (show t ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
          convert ht using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
    have hbd_2t : ‖φ_2 (a * μ ^ 2 * t)‖ ≤ B_φ :=
      (AnalyticCircleSobolev.norm_inclusion_le (by linarith) le_rfl _).trans (hφ_bd _ hτ)
    have htot := norm_fromRescaledFourier_kgTransformSkew_sub_nlsPsiApprox_le hs1 hs2 ha0.le ha1
      hμ1 φ_2 hbd_2t hy_ball hy_norm (by simpa only [hφ_s_eq] using hyerr)
    have hz1_bd : ‖z₁ t‖ ≤ C := by
      dsimp only [z₁, ψa]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg μ))]
      calc (μ ^ 2)⁻¹ * ‖z t - nlsPsiApprox N hs1 le_rfl a φ_s t‖
          ≤ (μ ^ 2)⁻¹ * (C * μ ^ 2) := by
            gcongr
            simpa only [hφ_s_eq, z, Φ] using htot
        _ = C := by field_simp [hμ2_ne]
    exact ⟨hzsk, hzder, hsplit, hz1_bd⟩
  refine ⟨z, z₁, hz0_eq, hz_prop, fun z' hz0' hz_der' ↦
    unique_hamTotal (div_nonneg hT (sq_nonneg _)) (hz0'.trans hz0_eq.symm)
      (fun t ht ↦ (hz_prop t ht).2.1) hz_der'⟩

/-- **Theorem 2.1 (`\label{t.22}`, DBC analytic strip)**: for `1 / 2 < s < 5 / 2`, `0 < σ`,
`0 < a < 1 / 3`, `0 ≤ T`, arbitrary `(α, β : ℝ)`, and odd initial datum
`φ₀ ∈ AnalyticCircleSobolev s σ` with `‖φ₀‖ ≤ 1`, there exists `0 < σ' < σ` with analytic NLS
persistence such that the exact skew-symmetric Dirichlet Klein–Gordon solution `z` satisfies
`z(t) = μ z^a(t) + μ² z₁(t)` with `‖z₁(t)‖_{s,0} ≤ C` uniformly on `[-T / μ², T / μ²]` for all
`latticeSpacing N ≤ μ_star`. -/
theorem theorem_2_1_dbc_analytic {s σ a α β T : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (hσ : 0 < σ) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ 1) (hodd : IsOddAnalytic φ₀) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 4) σ') (μ_star C : ℝ),
      0 < μ_star ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) hσ'.le (φ_an τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_an τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) hσ'.le (φ_an τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (expToSobolevLift s s hσ φ₀)
        ∃ z z₁ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  have hs4 : 1 / 2 < s + 4 := by linarith
  obtain ⟨σ', B_an, hσ', hσσ', hB_nn, hAn⟩ := exists_twoSidedPeriodicNLS_analytic
    (r := s + 4) (s := s) (σ := σ) (γ := nlsGamma a α β) (T₀ := a * T) (B₀ := 1)
    hs1 hs4 hσ (mul_nonneg ha0.le hT) zero_le_one
  obtain ⟨φ, φ_an, hPDE, hφ0_eval, _, hCont, hInit, hDer, hEval, hBd, hOdd_an⟩ := hAn hφ₀
  let inc0 : AnalyticCircleSobolev (s + 4) σ' →L[ℂ] AnalyticCircleSobolev (s + 4) 0 :=
    AnalyticCircleSobolev.inclusion le_rfl hσ'.le
  let φ_0 : ℝ → AnalyticCircleSobolev (s + 4) 0 := fun τ ↦ inc0 (φ_an τ)
  have hDer_s2 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl (φ_0 τ'))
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
          rw [evalPaper_inclusion hs4 le_rfl le_rfl hσ'.le, evalPaper_analyticCubic,
            evalPaper_analyticCubic, evalPaper_inclusion hs4 le_rfl le_rfl hσ'.le]
      rw [hcub_an]
      simp only [ContinuousLinearMap.coe_restrictScalars', AnalyticCircleSobolev.coeff_inclusion,
        AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, coeff_laplacianAnalytic, inc2_0, φ_0, inc0]
  have hBd0 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_0 τ‖ ≤ B_an := fun τ hτ ↦
    (AnalyticCircleSobolev.norm_inclusion_le le_rfl hσ'.le _).trans (hBd τ hτ)
  obtain ⟨μ_star, C, hμ, hC, hMain⟩ := theorem_2_1_dbc_of_curve hs1 hs2 ha0 ha1 hT hB_nn φ_0
    (inc0.continuous.comp hCont)
    (fun τ hτ ↦ isOddAnalytic_inclusion_mt (hOdd_an hodd τ hτ).1) hDer_s2 hBd0
  refine ⟨σ', hσ', hσσ', φ, φ_an, μ_star, C, hμ, hC, hPDE, hφ0_eval, hEval, hOdd_an hodd,
    fun N hN ↦ ?_⟩
  have hφ_eq : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_0 τ)) =
      fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) hσ'.le (φ_an τ) :=
    funext fun τ ↦ by ext k; simp [φ_0, inc0]
  have hinc0 : AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_0 0) =
      expToSobolevLift s s hσ φ₀ := by
    ext k
    simp only [φ_0, inc0, AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expStripLift,
      coeff_expToSobolevLift]
  simpa only [hφ_eq, hinc0] using hMain N hN

/-- **Theorem 2.1 (`\label{t.22}`, DBC Sobolev)**: for `1 / 2 < s < 5 / 2`, `0 < σ`,
`0 < a < 1 / 3`, `0 ≤ T`, arbitrary `(α, β : ℝ)`, and any odd `φ₀ ∈ AnalyticCircleSobolev s σ`
with `‖φ₀‖ ≤ B₀`, the exact skew-symmetric Dirichlet Klein–Gordon solution `z` satisfies
`z(t) = μ z^a(t) + μ² z₁(t)` with `‖z₁(t)‖_{s,0} ≤ C` uniformly on `[-T / μ², T / μ²]`. -/
theorem theorem_2_1_dbc_sobolev {s σ a α β T B₀ : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (hσ : 0 < σ) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (_hB₀ : 0 ≤ B₀)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀) (hodd : IsOddAnalytic φ₀) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (s + 4) 0) (μ_star C : ℝ),
      0 < μ_star ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
          (φ_sob τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (expToSobolevLift s s hσ φ₀)
        ∃ z z₁ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  let B_φ : ℝ := nlsSobolevBound (s + 4) s σ (nlsGamma a α β) (a * T) B₀
  have hB_nn : 0 ≤ B_φ := nlsSobolevBound_nonneg _ _ _ _ _ _
  obtain ⟨φ, φ_sob, hPDE, hφ0_eval, hUniq, hCont, hInit, hDer, hEval, hBd, hOdd_sob⟩ :=
    exists_twoSidedPeriodicNLS_sobolev (r := s + 4) (γ := nlsGamma a α β) (T₀ := a * T)
      hs1 hσ (by linarith) (mul_nonneg ha0.le hT) φ₀
  have hBd' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_sob τ‖ ≤ B_φ := fun τ hτ ↦
    (hBd τ hτ).trans (nlsSobolevBound_mono_norm (s + 4) s σ (nlsGamma a α β) (a * T) hφ₀)
  obtain ⟨μ_star, C, hμ, hC, hMain⟩ := theorem_2_1_dbc_of_curve hs1 hs2 ha0 ha1 hT hB_nn φ_sob
    hCont (fun τ hτ ↦ (hOdd_sob hodd τ hτ).1)
    (hasDerivAt_inclusion_add_two (by linarith : 1 / 2 < s + 4) le_rfl φ_sob hDer) hBd'
  refine ⟨φ, φ_sob, μ_star, C, hμ, hC, hPDE, hφ0_eval, hUniq, hEval, hOdd_sob hodd,
    fun N hN ↦ ?_⟩
  have hinc0 : AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_sob 0) =
      expToSobolevLift s s hσ φ₀ := by
    ext k; simp only [AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expToSobolevLift]
  simpa only [hinc0] using hMain N hN

/-- **Theorem 2.1 (`\label{t.22}`, intrinsic `DBCPhaseSpace` formulation)**: restricts the
skew-symmetric Klein–Gordon trajectory `z` of `theorem_2_1_dbc_sobolev` via `dbcProject` to the
unique exact trajectory `w = dbcProject ∘ z` of the physical `N`-site Dirichlet Hamiltonian system
`(dbcSymplecticForm N s 0).hamiltonianVectorField (dbcHamTotal a α β)` satisfying
`dbcExtend (w t) = z t` and `‖w t - μ • dbcProject (nlsZApprox ...)‖ ≤ (C / √2) μ²`. -/
theorem theorem_2_1_dbc_intrinsic {s σ a α β T B₀ : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (hσ : 0 < σ) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB₀ : 0 ≤ B₀)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀) (hodd : IsOddAnalytic φ₀) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (s + 4) 0) (μ_star C : ℝ),
      0 < μ_star ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
          (φ_sob τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (expToSobolevLift s s hσ φ₀)
        ∃ (z z₁ : ℝ → PhaseSpace N s 0) (w w₁ : ℝ → DBCPhaseSpace N s 0),
          z 0 = z₀ ∧ w 0 = dbcProject N s 0 z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
            dbcExtend N s 0 (w t) = z t ∧
            HasDerivAt w ((dbcSymplecticForm N s 0).hamiltonianVectorField
              (dbcHamTotal a α β) (w t)) t ∧
            w t = μ • dbcProject N s 0 (nlsZApprox N hs1 le_rfl a φ_s t) + μ ^ 2 • w₁ t ∧
            ‖z₁ t‖ ≤ C ∧ Real.sqrt 2 * ‖w₁ t‖ ≤ C) ∧
          (∀ w' : ℝ → DBCPhaseSpace N s 0, w' 0 = dbcProject N s 0 z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt w'
              ((dbcSymplecticForm N s 0).hamiltonianVectorField (dbcHamTotal a α β) (w' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, w' t = w t)) := by
  obtain ⟨φ, φ_sob, μ_star, C, hμ, hC, hPDE, hφ0_eval, _, hEval, hOdd, hMain⟩ :=
    theorem_2_1_dbc_sobolev hs1 hs2 hσ ha0 ha1 hT hB₀ hφ₀ hodd
  refine ⟨φ, φ_sob, μ_star, C, hμ, hC, hPDE, hφ0_eval, hEval, hOdd, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  obtain ⟨z, z₁, hz0, hz_prop, -⟩ := hMain N hN
  let w : ℝ → DBCPhaseSpace N s 0 := fun t ↦ dbcProject N s 0 (z t)
  let w₁ : ℝ → DBCPhaseSpace N s 0 := fun t ↦ dbcProject N s 0 (z₁ t)
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_pos.ne'
  have hw0 : w 0 = dbcProject N s 0 z₀ := by dsimp only [w, z₀, μ]; rw [hz0]
  have hw_prop : ∀ t ∈ Set.Icc (-T_dom) T_dom,
      IsSkewSymmetric (z t) ∧
      HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
        (hamTotal a α β) (z t)) t ∧
      z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
      dbcExtend N s 0 (w t) = z t ∧
      HasDerivAt w ((dbcSymplecticForm N s 0).hamiltonianVectorField
        (dbcHamTotal a α β) (w t)) t ∧
      w t = μ • dbcProject N s 0 (nlsZApprox N hs1 le_rfl a φ_s t) + μ ^ 2 • w₁ t ∧
      ‖z₁ t‖ ≤ C ∧ Real.sqrt 2 * ‖w₁ t‖ ≤ C := fun t ht ↦ by
    obtain ⟨hzsk, hzder, hsplit, hz1_bd⟩ := hz_prop t ht
    have hext : dbcExtend N s 0 (w t) = z t := dbcExtend_dbcProject_of_isSkewSymmetric hzsk
    have hwder : HasDerivAt w ((dbcSymplecticForm N s 0).hamiltonianVectorField
        (dbcHamTotal a α β) (w t)) t := by
      have hcomp := (dbcProject N s 0).hasFDerivAt.comp_hasDerivAt t hzder
      refine hcomp.congr_deriv ?_
      conv_lhs => rw [← hext, hamiltonianVectorField_hamTotal_dbcExtend a α β (w t),
        dbcProject_dbcExtend]
    have hw_split : w t = μ • dbcProject N s 0 (nlsZApprox N hs1 le_rfl a φ_s t) +
        μ ^ 2 • w₁ t := by
      dsimp only [w, w₁, μ, φ_s]
      conv_lhs => rw [hsplit]
      simp only [map_add, map_smul]
    have hτ : a * μ ^ 2 * t ∈ Set.Icc (-(a * T)) (a * T) :=
      scaled_time_mem_Icc ha0 hμ_pos
        (show t ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
          convert ht using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
    have hza_sk : IsSkewSymmetric (nlsZApprox N hs1 le_rfl a φ_s t) :=
      isSkewSymmetric_nlsZApprox_of_isOdd N hs1 le_rfl a t
        (isOddAnalytic_inclusion_mt (hOdd _ hτ).1)
    have hz1_eq : z₁ t = (μ ^ 2)⁻¹ • (z t - μ • nlsZApprox N hs1 le_rfl a φ_s t) := by
      rw [hsplit, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ2_ne, one_smul]
    have hz1_sk : IsSkewSymmetric (z₁ t) := by
      rw [hz1_eq, isSkewSymmetric_iff_reflectPhase, map_smul, map_sub, map_smul]
      rw [(isSkewSymmetric_iff_reflectPhase _).1 hzsk,
        (isSkewSymmetric_iff_reflectPhase _).1 hza_sk]
    have hnorm_w1 : Real.sqrt 2 * ‖w₁ t‖ ≤ C := by
      dsimp only [w₁]
      rw [← norm_dbcExtend N s 0 (dbcProject N s 0 (z₁ t)),
        dbcExtend_dbcProject_of_isSkewSymmetric hz1_sk]
      exact hz1_bd
    exact ⟨hzsk, hzder, hsplit, hext, hwder, hw_split, hz1_bd, hnorm_w1⟩
  refine ⟨z, z₁, w, w₁, hz0, hw0, hw_prop, fun w' hw0' hw_der' ↦
    eq_of_hasDerivWithinAt_hamiltonianVectorField (dbcSymplecticForm N s 0)
      ((contDiff_dbcHamTotal a α β).of_le le_top) (div_nonneg hT (sq_nonneg _))
      (fun t ht ↦ (hw_der' t ht).hasDerivWithinAt)
      (fun t ht ↦ (hw_prop t ht).2.2.2.2.1.hasDerivWithinAt) (hw0'.trans hw0.symm)⟩

end DBCTheorem21

end Papers.arxiv_0802_2211

end

