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

public import Papers.arxiv_0802_2211.MainTheorems

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 4.2 (`\label{psi1}`) and Theorem 2.2 (`\label{t.22.1}`)

This module establishes the second-order normal-form expansion **Lemma 4.2 (`\label{psi1}`)** and
the short-time Dirichlet and periodic boundary asymptotics **Theorem 2.2 (`\label{t.22.1}`)** of
Bambusi, Carati, and Penati (`arXiv:0802.2211v1`), strictly inside
`namespace Papers.«arxiv-0802.2211»` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».lemma_4_2_dbc_analytic`, `lemma_4_2_dbc_sobolev`:
  **Lemma 4.2 (`\label{psi1}`)** across `1 / 2 < s < 5 / 2` with Sobolev loss `0 ≤ s₁ ≤ 1`
  (`1 / 2 < s - s₁`), giving `‖z₁(t)‖_{s,0} ≤ C₁` and `‖z₂(t)‖_{s - s₁, 0} ≤ C₂ μ^{s₁ - 1}`.
* `Papers.«arxiv-0802.2211».lemma_4_2_dbc_low_analytic`, `lemma_4_2_dbc_low_sobolev`:
  lossless **Lemma 4.2 (`\label{psi1}`)** for `1 / 2 < s < 3 / 2`, giving uniform `O(1)` bounds
  `‖z₁(t)‖_{s,0} ≤ C₁` and `‖z₂(t)‖_{s,0} ≤ C₂`.
* `Papers.«arxiv-0802.2211».theorem_2_2_dbc_general`:
  general short-time asymptotic `‖z₁(t) - dbcZ10(t)‖_{s,0} ≤ C_short (μ^{1 - b} + μ^{r - s})` on
  `|t| ≤ T / μ^b` for any `1 / 2 < s < r < 5 / 2`, `r ≤ s + 1`, `0 < b < 1`, simultaneously with
  the global `[-T / μ², T / μ²]` Theorem 2.1 bound `‖z₁(t)‖_{s,0} ≤ C₁` on the unique `hamTotal`
  trajectory.
* `Papers.«arxiv-0802.2211».theorem_2_2_dbc_analytic`, `theorem_2_2_dbc_sobolev`:
  **Theorem 2.2 (`\label{t.22.1}`, DBC)** giving the pure `O(μ^{1 - b})` boundary estimate
  `‖z₁(t) - dbcZ10(t)‖_{s,0} ≤ C μ^{1 - b}` on `|t| ≤ T / μ^b` for all `1 / 2 < s < 5 / 2`,
  `0 < b < 1`, `s - 3 / 2 < b` (automatically covering all `0 < b < 1` when `1 / 2 < s ≤ 3 / 2`).
* `Papers.«arxiv-0802.2211».theorem_2_2_pbc_sobolev`, `theorem_2_2_pbc_analytic`:
  **Theorem 2.2 (`\label{t.22.1}`, PBC)** in the positive analytic strip (`0 < σ' < σ`) giving
  `‖z₁(t) - pbcZ10(t)‖_{s,σ'} ≤ C μ^{1 - b}` on `|t| ≤ T / μ^b` for all `1 / 2 < s`, `0 < b < 1`,
  and arbitrary `(α, β : ℝ)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_0802_2211

section Helpers

private lemma isOddAnalytic_inclusion_st {t s τ σ : ℝ} {ht : t ≤ s} {hτσ : τ ≤ σ}
    {u : AnalyticCircleSobolev s σ} (hu : IsOddAnalytic u) :
    IsOddAnalytic (AnalyticCircleSobolev.inclusion ht hτσ u) := by
  rw [isOddAnalytic_def] at hu ⊢
  intro k; simp only [AnalyticCircleSobolev.coeff_inclusion, hu k]

private lemma unique_hamTotal_st {N : ℕ} {s a α β T_dom : ℝ} (hT : 0 ≤ T_dom)
    {z z' : ℝ → PhaseSpace N s 0} (hz0 : z' 0 = z 0)
    (hz : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z
      ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z t)) t)
    (hz' : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
      ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) :
    ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t :=
  eq_of_hasDerivWithinAt_hamiltonianVectorField (phaseSymplecticForm N s 0)
    ((contDiff_hamTotal a α β).of_le le_top) hT
    (fun t ht ↦ (hz' t ht).hasDerivWithinAt) (fun t ht ↦ (hz t ht).hasDerivWithinAt) hz0

private lemma unique_hamTotalPBC_st {N : ℕ} {s σ' a α β T_dom : ℝ} (hT : 0 ≤ T_dom)
    {z z' : ℝ → PhaseSpace N s σ'} (hz0 : z' 0 = z 0)
    (hz : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z
      ((phaseSymplecticForm N s σ').hamiltonianVectorField (hamTotalPBC a α β) (z t)) t)
    (hz' : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
      ((phaseSymplecticForm N s σ').hamiltonianVectorField (hamTotalPBC a α β) (z' t)) t) :
    ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t :=
  eq_of_hasDerivWithinAt_hamiltonianVectorField (phaseSymplecticForm N s σ')
    ((contDiff_hamTotalPBC a α β).of_le le_top) hT
    (fun t ht ↦ (hz' t ht).hasDerivWithinAt) (fun t ht ↦ (hz t ht).hasDerivWithinAt) hz0

private lemma hasDerivAt_inclusion_cast_two' {t r σ' γ T₀ : ℝ} (htr : t + 2 ≤ r)
    (hσ' : 0 ≤ σ') (hr1 : 1 / 2 < r) (φ_curve : ℝ → AnalyticCircleSobolev r σ')
    (hder : ∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r) le_rfl (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (r - 2) + 2 ≤ r) (φ_curve τ) +
        (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r) le_rfl
          (analyticCubic hr1 hσ' (φ_curve τ))) τ) :
    ∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl (φ_curve τ'))
      (-(Complex.I / 2) • laplacianAnalytic htr (φ_curve τ) +
        (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl
          (analyticCubic hr1 hσ' (φ_curve τ))) τ := by
  intro τ hτ
  let inc_cast : AnalyticCircleSobolev (r - 2) σ' →L[ℂ] AnalyticCircleSobolev t σ' :=
    AnalyticCircleSobolev.inclusion (by linarith : t ≤ r - 2) le_rfl
  have hc := (inc_cast.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ (hder τ hτ)
  refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ' ↦ ?_)).congr_deriv ?_
  · ext k; simp [inc_cast]
  · ext k
    simp only [ContinuousLinearMap.coe_restrictScalars', AnalyticCircleSobolev.coeff_inclusion,
      AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, coeff_laplacianAnalytic, inc_cast]

private lemma dropStrip_curve_props {t r σ' γ T₀ : ℝ} (hσ' : 0 ≤ σ') (hr1 : 1 / 2 < r)
    (htr : t + 2 ≤ r) (φ_an : ℝ → AnalyticCircleSobolev r σ')
    (hCont : Continuous φ_an)
    (hDer : ∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r) le_rfl (φ_an τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (r - 2) + 2 ≤ r) (φ_an τ) +
        (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r) le_rfl
          (analyticCubic hr1 hσ' (φ_an τ))) τ) :
    let inc0 : AnalyticCircleSobolev r σ' →L[ℂ] AnalyticCircleSobolev r 0 :=
      AnalyticCircleSobolev.inclusion le_rfl hσ'
    let φ_0 : ℝ → AnalyticCircleSobolev r 0 := fun τ ↦ inc0 (φ_an τ)
    Continuous φ_0 ∧
      ∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt
        (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl (φ_0 τ'))
        (-(Complex.I / 2) • laplacianAnalytic htr (φ_0 τ) +
          (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion (by linarith : t ≤ r) le_rfl
            (analyticCubic hr1 le_rfl (φ_0 τ))) τ := by
  intro inc0 φ_0
  refine ⟨inc0.continuous.comp hCont, fun τ hτ ↦ ?_⟩
  have hd_an := hasDerivAt_inclusion_cast_two' htr hσ' hr1 φ_an hDer τ hτ
  let inc_t0 : AnalyticCircleSobolev t σ' →L[ℂ] AnalyticCircleSobolev t 0 :=
    AnalyticCircleSobolev.inclusion le_rfl hσ'
  have hcomp := (inc_t0.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hd_an
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ' ↦ ?_)).congr_deriv ?_
  · ext k; simp [inc_t0, φ_0, inc0]
  · ext k
    have hcub_an : analyticCubic hr1 le_rfl (φ_0 τ) = inc0 (analyticCubic hr1 hσ' (φ_an τ)) := by
      apply evalPaper_injective hr1 le_rfl; ext x
      rw [evalPaper_inclusion hr1 le_rfl le_rfl hσ', evalPaper_analyticCubic,
        evalPaper_analyticCubic, evalPaper_inclusion hr1 le_rfl le_rfl hσ']
    rw [hcub_an]
    simp only [ContinuousLinearMap.coe_restrictScalars', AnalyticCircleSobolev.coeff_inclusion,
      AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, coeff_laplacianAnalytic, inc_t0, φ_0, inc0]

end Helpers

section Lemma42

/-- **Lemma 4.2 (`\label{psi1}`, DBC analytic strip)**: for `1 / 2 < s < 5 / 2`, `0 ≤ s₁ ≤ 1` with
`1 / 2 < s - s₁`, `0 < σ`, arbitrary `(α, β : ℝ)`, and odd initial datum
`φ₀ ∈ AnalyticCircleSobolev s σ` (`‖φ₀‖ ≤ 1`), there exists `0 < σ' < σ` with analytic NLS
persistence such that the unique exact skew-symmetric `hamTotal` trajectory `z` satisfies
`z(t) = μ z^a(t) + μ² z₁(t) + μ³ z₂(t)` with `‖z₁(t)‖_{s,0} ≤ C₁` and
`‖z₂(t)‖_{s - s₁, 0} ≤ C₂ μ^{s₁ - 1}` on `[-T / μ², T / μ²]`. -/
theorem lemma_4_2_dbc_analytic {s s₁ σ a α β T : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (hs0 : 0 ≤ s₁) (hs1_le : s₁ ≤ 1) (hsr : 1 / 2 < s - s₁) (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ 1) (hodd : IsOddAnalytic φ₀) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 4) σ') (μ_star C_1 C_2 : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C_2 ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 4) hσ'.le (φ_an τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_an τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) hσ'.le
          (φ_an τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (expToSobolevLift s s hσ φ₀)
        ∃ z z₁ z₂ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t + μ ^ 3 • z₂ t ∧
            ‖z₁ t‖ ≤ C_1 ∧
            ‖phaseCast N s 0 (s - s₁) 0 (z₂ t)‖ ≤ C_2 * μ ^ (s₁ - 1)) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  have hs4 : 1 / 2 < s + 4 := by linarith
  obtain ⟨σ', B_an, hσ', hσσ', hB_nn, hAn⟩ := exists_twoSidedPeriodicNLS_analytic
    (r := s + 4) (s := s) (σ := σ) (γ := nlsGamma a α β) (T₀ := a * T) (B₀ := 1)
    hs1 hs4 hσ (mul_nonneg ha0.le hT) zero_le_one
  obtain ⟨φ, φ_an, hPDE, hφ0_eval, hUniq, hCont, hInit, hDer, hEval, hBd, hOdd_an⟩ := hAn hφ₀
  obtain ⟨hCont0, hDer_s2⟩ :=
    dropStrip_curve_props hσ'.le hs4 (by linarith : (s + 2) + 2 ≤ s + 4) φ_an hCont hDer
  let φ_0 : ℝ → AnalyticCircleSobolev (s + 4) 0 :=
    fun τ ↦ AnalyticCircleSobolev.inclusion le_rfl hσ'.le (φ_an τ)
  have hBd0 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_0 τ‖ ≤ B_an := fun τ hτ ↦
    (AnalyticCircleSobolev.norm_inclusion_le le_rfl hσ'.le _).trans (hBd τ hτ)
  obtain ⟨μ_star, C_1, C_2, hμ, hC1, hC2, hMain⟩ := lemma_4_2_dbc_of_curve_cast hs1 hs2 hs0 hs1_le
    hsr ha0 ha1 hT hB_nn φ_0 hCont0 (fun τ hτ ↦ isOddAnalytic_inclusion_st (hOdd_an hodd τ hτ).1)
    hDer_s2 hBd0
  refine ⟨σ', hσ', hσσ', φ, φ_an, μ_star, C_1, C_2, hμ, hC1, hC2, hPDE, hφ0_eval, hUniq, hEval,
    hOdd_an hodd, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  have hφ_eq : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_0 τ)) =
      φ_s := funext fun τ ↦ by ext k; simp [φ_0, φ_s]
  have hinc0 : AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_0 0) =
      expToSobolevLift s s hσ φ₀ := by
    ext k; simp only [φ_0, AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expStripLift,
      coeff_expToSobolevLift]
  obtain ⟨y, z, _, hz0, hprop⟩ := hMain N hN
  let ψa : ℝ → PhaseSpace N s 0 := nlsPsiApprox N hs1 le_rfl a φ_s
  have hz0' : z 0 = z₀ := by simpa only [hinc0] using hz0
  refine ⟨z, dbcZ1NF α y ψa, dbcZ2NF α y z ψa, hz0', fun t ht ↦ ?_,
    fun z' hz'0 hz'der ↦ unique_hamTotal_st (div_nonneg hT (sq_nonneg _)) (hz'0.trans hz0'.symm)
      (fun t ht ↦ (hprop t ht).2.2.2.1) hz'der⟩
  obtain ⟨_, hzsk, _, hzder, hsp, hz1, hz2⟩ := hprop t ht
  rw [hφ_eq] at hsp hz1 hz2
  exact ⟨hzsk, hzder, hsp, hz1, hz2⟩

/-- **Lemma 4.2 (`\label{psi1}`, DBC Sobolev)**: for `1 / 2 < s < 5 / 2`, `0 ≤ s₁ ≤ 1` with
`1 / 2 < s - s₁`, `0 < σ`, arbitrary `(α, β : ℝ)`, and odd `φ₀ ∈ AnalyticCircleSobolev s σ` with
`‖φ₀‖ ≤ B₀`, the unique exact skew-symmetric `hamTotal` trajectory `z` satisfies
`z = μ z^a + μ² z₁ + μ³ z₂` with `‖z₁(t)‖_{s,0} ≤ C₁` and `‖z₂(t)‖_{s - s₁, 0} ≤ C₂ μ^{s₁ - 1}`
on `[-T / μ², T / μ²]`. -/
theorem lemma_4_2_dbc_sobolev {s s₁ σ a α β T B₀ : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (hs0 : 0 ≤ s₁) (hs1_le : s₁ ≤ 1) (hsr : 1 / 2 < s - s₁) (hσ : 0 < σ) (ha0 : 0 < a)
    (ha1 : a < 1 / 3) (hT : 0 ≤ T) (_hB₀ : 0 ≤ B₀) {φ₀ : AnalyticCircleSobolev s σ}
    (hφ₀ : ‖φ₀‖ ≤ B₀) (hodd : IsOddAnalytic φ₀) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (s + 4) 0) (μ_star C_1 C_2 : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C_2 ∧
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
        ∃ z z₁ z₂ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t + μ ^ 3 • z₂ t ∧
            ‖z₁ t‖ ≤ C_1 ∧
            ‖phaseCast N s 0 (s - s₁) 0 (z₂ t)‖ ≤ C_2 * μ ^ (s₁ - 1)) ∧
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
  obtain ⟨μ_star, C_1, C_2, hμ, hC1, hC2, hMain⟩ := lemma_4_2_dbc_of_curve_cast hs1 hs2 hs0 hs1_le
    hsr ha0 ha1 hT hB_nn φ_sob hCont (fun τ hτ ↦ (hOdd_sob hodd τ hτ).1)
    (hasDerivAt_inclusion_add_two (by linarith : 1 / 2 < s + 4) le_rfl φ_sob hDer) hBd'
  refine ⟨φ, φ_sob, μ_star, C_1, C_2, hμ, hC1, hC2, hPDE, hφ0_eval, hUniq, hEval, hOdd_sob hodd,
    fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  have hinc0 : AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_sob 0) =
      expToSobolevLift s s hσ φ₀ := by
    ext k; simp only [AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expToSobolevLift]
  obtain ⟨y, z, _, hz0, hprop⟩ := hMain N hN
  let ψa : ℝ → PhaseSpace N s 0 := nlsPsiApprox N hs1 le_rfl a φ_s
  have hz0' : z 0 = z₀ := by simpa only [hinc0] using hz0
  refine ⟨z, dbcZ1NF α y ψa, dbcZ2NF α y z ψa, hz0', fun t ht ↦ ?_,
    fun z' hz'0 hz'der ↦ unique_hamTotal_st (div_nonneg hT (sq_nonneg _)) (hz'0.trans hz0'.symm)
      (fun t ht ↦ (hprop t ht).2.2.2.1) hz'der⟩
  obtain ⟨_, hzsk, _, hzder, hsp, hz1, hz2⟩ := hprop t ht
  exact ⟨hzsk, hzder, hsp, hz1, hz2⟩

/-- Lossless **Lemma 4.2 (`\label{psi1}`, DBC analytic strip)** for `1 / 2 < s < 3 / 2`: gives
uniform `O(1)` bounds `‖z₁(t)‖_{s,0} ≤ C₁` and `‖z₂(t)‖_{s,0} ≤ C₂` on `[-T / μ², T / μ²]` for all
`(α, β : ℝ)` and `‖φ₀‖ ≤ 1`. -/
theorem lemma_4_2_dbc_low_analytic {s σ a α β T : ℝ} (hs1 : 1 / 2 < s) (hs32 : s < 3 / 2)
    (hσ : 0 < σ) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ 1) (hodd : IsOddAnalytic φ₀) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 5) σ') (μ_star C_1 C_2 : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C_2 ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 5) hσ'.le (φ_an τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_an τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5) hσ'.le
          (φ_an τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (expToSobolevLift s s hσ φ₀)
        ∃ z z₁ z₂ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t + μ ^ 3 • z₂ t ∧
            ‖z₁ t‖ ≤ C_1 ∧ ‖z₂ t‖ ≤ C_2) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  have hs5 : 1 / 2 < s + 5 := by linarith
  obtain ⟨σ', B_an, hσ', hσσ', hB_nn, hAn⟩ := exists_twoSidedPeriodicNLS_analytic
    (r := s + 5) (s := s) (σ := σ) (γ := nlsGamma a α β) (T₀ := a * T) (B₀ := 1)
    hs1 hs5 hσ (mul_nonneg ha0.le hT) zero_le_one
  obtain ⟨φ, φ_an, hPDE, hφ0_eval, hUniq, hCont, hInit, hDer, hEval, hBd, hOdd_an⟩ := hAn hφ₀
  obtain ⟨hCont0, hDer_s3⟩ :=
    dropStrip_curve_props hσ'.le hs5 (by linarith : ((s + 1) + 2) + 2 ≤ s + 5) φ_an hCont hDer
  let φ_0 : ℝ → AnalyticCircleSobolev (s + 5) 0 :=
    fun τ ↦ AnalyticCircleSobolev.inclusion le_rfl hσ'.le (φ_an τ)
  have hBd0 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_0 τ‖ ≤ B_an := fun τ hτ ↦
    (AnalyticCircleSobolev.norm_inclusion_le le_rfl hσ'.le _).trans (hBd τ hτ)
  obtain ⟨μ_star, C_1, C_2, hμ, hC1, hC2, hMain⟩ := lemma_4_2_dbc_low_of_curve hs1 hs32 ha0 ha1 hT
    hB_nn φ_0 hCont0 (fun τ hτ ↦ isOddAnalytic_inclusion_st (hOdd_an hodd τ hτ).1) hDer_s3 hBd0
  refine ⟨σ', hσ', hσσ', φ, φ_an, μ_star, C_1, C_2, hμ, hC1, hC2, hPDE, hφ0_eval, hUniq, hEval,
    hOdd_an hodd, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  have hφ_eq : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5) le_rfl (φ_0 τ)) =
      φ_s := funext fun τ ↦ by ext k; simp [φ_0, φ_s]
  have hinc0 : AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5) le_rfl (φ_0 0) =
      expToSobolevLift s s hσ φ₀ := by
    ext k; simp only [φ_0, AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expStripLift,
      coeff_expToSobolevLift]
  obtain ⟨z, z₁, z₂, hz0, hprop⟩ := hMain N hN
  have hz0' : z 0 = z₀ := by simpa only [hinc0] using hz0
  refine ⟨z, z₁, z₂, hz0', fun t ht ↦ ?_,
    fun z' hz'0 hz'der ↦ unique_hamTotal_st (div_nonneg hT (sq_nonneg _)) (hz'0.trans hz0'.symm)
      (fun t ht ↦ (hprop t ht).2.1) hz'der⟩
  obtain ⟨hsk, hder, hsp, hz1, hz2⟩ := hprop t ht
  rw [hφ_eq] at hsp
  exact ⟨hsk, hder, hsp, hz1, hz2⟩

/-- Lossless **Lemma 4.2 (`\label{psi1}`, DBC Sobolev)** for `1 / 2 < s < 3 / 2`: gives uniform
`O(1)` bounds `‖z₁(t)‖_{s,0} ≤ C₁` and `‖z₂(t)‖_{s,0} ≤ C₂` on `[-T / μ², T / μ²]` for all
`(α, β : ℝ)` and `‖φ₀‖ ≤ B₀`. -/
theorem lemma_4_2_dbc_low_sobolev {s σ a α β T B₀ : ℝ} (hs1 : 1 / 2 < s) (hs32 : s < 3 / 2)
    (hσ : 0 < σ) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (_hB₀ : 0 ≤ B₀)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀) (hodd : IsOddAnalytic φ₀) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (s + 5) 0) (μ_star C_1 C_2 : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C_2 ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 5) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5) le_rfl
          (φ_sob τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (expToSobolevLift s s hσ φ₀)
        ∃ z z₁ z₂ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t + μ ^ 3 • z₂ t ∧
            ‖z₁ t‖ ≤ C_1 ∧ ‖z₂ t‖ ≤ C_2) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  let B_φ : ℝ := nlsSobolevBound (s + 5) s σ (nlsGamma a α β) (a * T) B₀
  have hB_nn : 0 ≤ B_φ := nlsSobolevBound_nonneg _ _ _ _ _ _
  obtain ⟨φ, φ_sob, hPDE, hφ0_eval, hUniq, hCont, hInit, hDer, hEval, hBd, hOdd_sob⟩ :=
    exists_twoSidedPeriodicNLS_sobolev (r := s + 5) (γ := nlsGamma a α β) (T₀ := a * T)
      hs1 hσ (by linarith) (mul_nonneg ha0.le hT) φ₀
  have hBd' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_sob τ‖ ≤ B_φ := fun τ hτ ↦
    (hBd τ hτ).trans (nlsSobolevBound_mono_norm (s + 5) s σ (nlsGamma a α β) (a * T) hφ₀)
  have hDer' := hasDerivAt_inclusion_cast_two' (by linarith : ((s + 1) + 2) + 2 ≤ s + 5) le_rfl
    (by linarith : 1 / 2 < s + 5) φ_sob hDer
  obtain ⟨μ_star, C_1, C_2, hμ, hC1, hC2, hMain⟩ := lemma_4_2_dbc_low_of_curve hs1 hs32 ha0 ha1 hT
    hB_nn φ_sob hCont (fun τ hτ ↦ (hOdd_sob hodd τ hτ).1) hDer' hBd'
  refine ⟨φ, φ_sob, μ_star, C_1, C_2, hμ, hC1, hC2, hPDE, hφ0_eval, hUniq, hEval, hOdd_sob hodd,
    fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  have hinc0 : AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5) le_rfl (φ_sob 0) =
      expToSobolevLift s s hσ φ₀ := by
    ext k; simp only [AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expToSobolevLift]
  obtain ⟨z, z₁, z₂, hz0, hprop⟩ := hMain N hN
  have hz0' : z 0 = z₀ := by simpa only [hinc0] using hz0
  exact ⟨z, z₁, z₂, hz0', hprop,
    fun z' hz'0 hz'der ↦ unique_hamTotal_st (div_nonneg hT (sq_nonneg _)) (hz'0.trans hz0'.symm)
      (fun t ht ↦ (hprop t ht).2.1) hz'der⟩

end Lemma42

section Theorem22

/-- General Sobolev **Theorem 2.2 (`\label{t.22.1}`, DBC)** across `1 / 2 < s < r < 5 / 2` with
`r ≤ s + 1` and `0 < b < 1`: for any odd `φ₀ ∈ AnalyticCircleSobolev s σ` (`‖φ₀‖ ≤ B₀`), the
unique skew-symmetric `hamTotal` trajectory `z` satisfies both the global Theorem 2.1 bound
`‖z₁(t)‖_{s,0} ≤ C₁` on `[-T / μ², T / μ²]` and the short-time boundary asymptotic
`‖z₁(t) - dbcZ10(t)‖_{s,0} ≤ C_short (μ^{1 - b} + μ^{r - s})` on `|t| ≤ T / μ^b`. -/
theorem theorem_2_2_dbc_general {s r b σ a α β T B₀ : ℝ} (hs1 : 1 / 2 < s) (hr1 : 1 / 2 < r)
    (hr2 : r < 5 / 2) (hsr : s < r) (hrs1 : r ≤ s + 1) (hb0 : 0 < b) (hb1 : b < 1) (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB₀ : 0 ≤ B₀)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀) (hodd : IsOddAnalytic φ₀) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (r + 4) 0) (μ_star C_1 C_short : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C_short ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < r + 4) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ r + 4) le_rfl
          (φ_sob τ)
        let φ₀_0 := expToSobolevLift s s hσ φ₀
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl φ₀_0
        ∃ z z₁ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C_1) ∧
          (∀ t : ℝ, |t| ≤ T / μ ^ b →
            ‖z₁ t - dbcZ10 N hs1 a α φ₀_0 t‖ ≤ C_short * (μ ^ (1 - b) + μ ^ (r - s))) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  obtain ⟨φ_A, φ_sob_A, μ_1, C_1, hμ1, hC1, hPDE_A, hφ0_A, _, hEval_A, hOdd_A, hMain_A⟩ :=
    theorem_2_1_dbc_sobolev hs1 (hsr.trans hr2) hσ ha0 ha1 hT hB₀ hφ₀ hodd
  let B_φ : ℝ := nlsSobolevBound (r + 4) s σ (nlsGamma a α β) (a * T) B₀
  have hB_nn : 0 ≤ B_φ := nlsSobolevBound_nonneg _ _ _ _ _ _
  obtain ⟨φ, φ_sob, hPDE, hφ0_eval, hUniq, hCont, hInit, hDer, hEval, hBd, hOdd_sob⟩ :=
    exists_twoSidedPeriodicNLS_sobolev (r := r + 4) (γ := nlsGamma a α β) (T₀ := a * T)
      hs1 hσ (by linarith) (mul_nonneg ha0.le hT) φ₀
  have hBd' : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_sob τ‖ ≤ B_φ := fun τ hτ ↦
    (hBd τ hτ).trans (nlsSobolevBound_mono_norm (r + 4) s σ (nlsGamma a α β) (a * T) hφ₀)
  have hDer' := hasDerivAt_inclusion_cast_two' (by linarith : (r + 2) + 2 ≤ r + 4) le_rfl
    (by linarith : 1 / 2 < r + 4) φ_sob hDer
  obtain ⟨μ_2, C_short, hμ2, hCs, hShort⟩ := shortTime_dbc_expansion_of_curve hs1 hr1 hr2 hsr hrs1
    hb0 hb1 ha0 ha1 hT hB_nn φ_sob hCont (fun τ hτ ↦ (hOdd_sob hodd τ hτ).1) hDer' hBd'
  have hφ_eq : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, φ_A τ x = φ τ x :=
    hPDE_A.eq_of_init_eq hPDE fun x ↦ (hφ0_A x).trans (hφ0_eval x).symm
  have hφs_eq : ∀ τ ∈ Set.Icc (-(a * T)) (a * T),
      AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_sob_A τ) =
        AnalyticCircleSobolev.inclusion (by linarith : s ≤ r + 4) le_rfl (φ_sob τ) :=
    fun τ hτ ↦ by
      apply evalPaper_injective hs1 le_rfl; ext x
      rw [evalPaper_inclusion hs1 (by linarith : s ≤ s + 4) le_rfl le_rfl,
        evalPaper_inclusion hs1 (by linarith : s ≤ r + 4) le_rfl le_rfl,
        hEval_A τ hτ x, hEval τ hτ x, hφ_eq τ hτ x]
  refine ⟨φ, φ_sob, min μ_1 μ_2, C_1, C_short, lt_min hμ1 hμ2, hC1, hCs, hPDE, hφ0_eval, hUniq,
    hEval, hOdd_sob hodd, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s φ₀_0 z₀
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_pos.ne'
  obtain ⟨z_A, z₁_A, hz0_A, hprop_A, huniq_A⟩ := hMain_A N (hN.trans (min_le_left _ _))
  obtain ⟨z_B, hz0_B, hprop_B, hshort_B⟩ := hShort N (hN.trans (min_le_right _ _))
  have hφs0 :
      AnalyticCircleSobolev.inclusion (by linarith : s ≤ r + 4) le_rfl (φ_sob 0) = φ₀_0 := by
    ext k
    simp only [φ₀_0, AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expToSobolevLift]
  have hz0_B' : z_B 0 = z₀ := by
    dsimp only [z₀, μ]
    dsimp only at hz0_B
    rw [hz0_B, hφs0]
  have hz_eq : ∀ t ∈ Set.Icc (-T_dom) T_dom, z_B t = z_A t :=
    huniq_A z_B (by simpa only [z₀, μ, φ₀_0] using hz0_B') fun t ht ↦ (hprop_B t ht).2
  have hza_eq : ∀ t ∈ Set.Icc (-T_dom) T_dom,
      nlsZApprox N hs1 le_rfl a
          (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl (φ_sob_A τ))
          t =
        nlsZApprox N hs1 le_rfl a φ_s t := fun t ht ↦ by
    have hτ : a * μ ^ 2 * t ∈ Set.Icc (-(a * T)) (a * T) :=
      scaled_time_mem_Icc ha0 hμ_pos
        (show t ∈ Set.Icc (-((a * T) / (a * μ ^ 2))) ((a * T) / (a * μ ^ 2)) by
          convert ht using 2 <;> rw [mul_div_mul_left _ _ ha0.ne'])
    rw [nlsZApprox_def, nlsZApprox_def, hφs_eq _ hτ]
  let z₁ : ℝ → PhaseSpace N s 0 := fun t ↦ (μ ^ 2)⁻¹ • (z_B t - μ • nlsZApprox N hs1 le_rfl a φ_s t)
  refine ⟨z_B, z₁, hz0_B', fun t ht ↦ ?_, fun t htb ↦ ?_,
    fun z' hz0' hzder' ↦ unique_hamTotal_st (div_nonneg hT (sq_nonneg _)) (hz0'.trans hz0_B'.symm)
      (fun t ht ↦ (hprop_B t ht).2) hzder'⟩
  · have hz1_eq : z₁ t = z₁_A t := by
      have hsp := (hprop_A t ht).2.2.1
      dsimp only [z₁]
      rw [← hz_eq t ht, hza_eq t ht] at hsp
      rw [hsp, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ2_ne, one_smul]
    have hsplit : z_B t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t := by
      dsimp only [z₁]; rw [smul_smul, mul_inv_cancel₀ hμ2_ne, one_smul]; abel
    exact ⟨(hprop_B t ht).1, (hprop_B t ht).2, hsplit, hz1_eq ▸ (hprop_A t ht).2.2.2⟩
  · dsimp only [μ, φ_s] at hφs0 ⊢
    rw [← hφs0]
    exact hshort_B t htb

/-- **Theorem 2.2 (`\label{t.22.1}`, DBC analytic strip)**: for `1 / 2 < s < 5 / 2`, `0 < b < 1`
with `s - 3 / 2 < b` (all `0 < b < 1` when `s ≤ 3 / 2`), `0 < σ`, `0 < a < 1 / 3`, `0 ≤ T`,
arbitrary `(α, β : ℝ)`, and odd `φ₀ ∈ AnalyticCircleSobolev s σ` (`‖φ₀‖ ≤ 1`), there exists
`0 < σ' < σ` with analytic NLS persistence such that the unique skew-symmetric `hamTotal`
trajectory satisfies both `‖z₁(t)‖_{s,0} ≤ C₁` on `[-T / μ², T / μ²]` and
`‖z₁(t) - dbcZ10(t)‖_{s,0} ≤ C μ^{1 - b}` on `|t| ≤ T / μ^b`. -/
theorem theorem_2_2_dbc_analytic {s b σ a α β T : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (hb0 : 0 < b) (hb1 : b < 1) (hsb : s - 3 / 2 < b) (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ 1) (hodd : IsOddAnalytic φ₀) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 5 - b) σ') (μ_star C_1 C : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 5 - b) hσ'.le (φ_an τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_an τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5 - b) hσ'.le
          (φ_an τ)
        let φ₀_0 := expToSobolevLift s s hσ φ₀
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl φ₀_0
        ∃ z z₁ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C_1) ∧
          (∀ t : ℝ, |t| ≤ T / μ ^ b →
            ‖z₁ t - dbcZ10 N hs1 a α φ₀_0 t‖ ≤ C * μ ^ (1 - b)) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  let r : ℝ := s + 1 - b
  have hr1 : 1 / 2 < r := by dsimp [r]; linarith
  have hr2 : r < 5 / 2 := by dsimp [r]; linarith
  have hsr : s < r := by dsimp [r]; linarith
  have hrs1 : r ≤ s + 1 := by dsimp [r]; linarith
  have hrb4 : 1 / 2 < s + 5 - b := by linarith
  obtain ⟨σ', B_an, hσ', hσσ', hB_nn, hAn⟩ := exists_twoSidedPeriodicNLS_analytic
    (r := s + 5 - b) (s := s) (σ := σ) (γ := nlsGamma a α β) (T₀ := a * T) (B₀ := 1)
    hs1 hrb4 hσ (mul_nonneg ha0.le hT) zero_le_one
  obtain ⟨φ, φ_an, hPDE, hφ0_eval, hUniq, hCont, hInit, hDer, hEval, hBd, hOdd_an⟩ := hAn hφ₀
  obtain ⟨hCont0, hDer_s2⟩ :=
    dropStrip_curve_props hσ'.le hrb4 (by linarith : (s + 2) + 2 ≤ s + 5 - b) φ_an hCont hDer
  obtain ⟨_, hDer_r2⟩ :=
    dropStrip_curve_props hσ'.le hrb4 (by linarith : (r + 2) + 2 ≤ s + 5 - b) φ_an hCont hDer
  let φ_0 : ℝ → AnalyticCircleSobolev (s + 5 - b) 0 :=
    fun τ ↦ AnalyticCircleSobolev.inclusion le_rfl hσ'.le (φ_an τ)
  let φ_s0 : ℝ → AnalyticCircleSobolev (s + 4) 0 :=
    fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 4 ≤ s + 5 - b) le_rfl (φ_0 τ)
  let φ_r0 : ℝ → AnalyticCircleSobolev (r + 4) 0 :=
    fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : r + 4 ≤ s + 5 - b) le_rfl (φ_0 τ)
  have hBd0 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_0 τ‖ ≤ B_an := fun τ hτ ↦
    (AnalyticCircleSobolev.norm_inclusion_le le_rfl hσ'.le _).trans (hBd τ hτ)
  have hCastCurve : ∀ (u : ℝ) (hu1 : 1 / 2 < u) (hu4 : u + 4 ≤ s + 5 - b),
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
        (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : u + 2 ≤ s + 5 - b) le_rfl
          (φ_0 τ'))
        (-(Complex.I / 2) • laplacianAnalytic (by linarith : (u + 2) + 2 ≤ s + 5 - b) (φ_0 τ) +
          (Complex.I * (nlsGamma a α β : ℂ)) •
            AnalyticCircleSobolev.inclusion (by linarith : u + 2 ≤ s + 5 - b) le_rfl
              (analyticCubic hrb4 le_rfl (φ_0 τ))) τ) →
      let ψ : ℝ → AnalyticCircleSobolev (u + 4) 0 :=
        fun τ ↦ AnalyticCircleSobolev.inclusion hu4 le_rfl (φ_0 τ)
      Continuous ψ ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (ψ τ)) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
        (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : u + 2 ≤ u + 4) le_rfl (ψ τ'))
        (-(Complex.I / 2) • laplacianAnalytic (by linarith : (u + 2) + 2 ≤ u + 4) (ψ τ) +
          (Complex.I * (nlsGamma a α β : ℂ)) •
            AnalyticCircleSobolev.inclusion (by linarith : u + 2 ≤ u + 4) le_rfl
              (analyticCubic (by linarith : 1 / 2 < u + 4) le_rfl (ψ τ))) τ) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖ψ τ‖ ≤ B_an) := by
    intro u hu1 hu4 hD ψ
    refine ⟨(AnalyticCircleSobolev.inclusion hu4 le_rfl).continuous.comp hCont0,
      fun τ hτ ↦ isOddAnalytic_inclusion_st (isOddAnalytic_inclusion_st (hOdd_an hodd τ hτ).1),
      fun τ hτ ↦ ?_,
      fun τ hτ ↦ (AnalyticCircleSobolev.norm_inclusion_le hu4 le_rfl _).trans (hBd0 τ hτ)⟩
    refine ((hD τ hτ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ' ↦ ?_)).congr_deriv
      ?_
    · ext k; simp [ψ]
    · have hcub : analyticCubic (by linarith : 1 / 2 < u + 4) le_rfl (ψ τ) =
          AnalyticCircleSobolev.inclusion hu4 le_rfl (analyticCubic hrb4 le_rfl (φ_0 τ)) := by
        symm
        exact inclusion_analyticCubic (by linarith : 1 / 2 < u + 4) hu4 le_rfl le_rfl (φ_0 τ)
      rw [hcub]
      ext k
      simp only [AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_smul,
        AnalyticCircleSobolev.coeff_inclusion, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        coeff_laplacianAnalytic, ψ]
  obtain ⟨hCs, hOs, hDs, hBs⟩ := hCastCurve s hs1 (by linarith : s + 4 ≤ s + 5 - b) hDer_s2
  obtain ⟨hCr, hOr, hDr, hBr⟩ := hCastCurve r hr1 (by linarith : r + 4 ≤ s + 5 - b) hDer_r2
  obtain ⟨μ_1, C_1, hμ1, hC1, hMain_A⟩ :=
    theorem_2_1_dbc_of_curve hs1 hs2 ha0 ha1 hT hB_nn φ_s0 hCs hOs hDs hBs
  obtain ⟨μ_2, C_short, hμ2, hCs_nn, hShort⟩ :=
    shortTime_dbc_expansion_of_curve hs1 hr1 hr2 hsr hrs1 hb0 hb1 ha0 ha1 hT hB_nn φ_r0 hCr hOr
      hDr hBr
  refine ⟨σ', hσ', hσσ', φ, φ_an, min μ_1 μ_2, C_1, 2 * C_short, lt_min hμ1 hμ2, hC1,
    by positivity, hPDE, hφ0_eval, hUniq, hEval, hOdd_an hodd, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s φ₀_0 z₀
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_pos.ne'
  have hφ_eq_s : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
      (φ_s0 τ)) = φ_s := funext fun τ ↦ by ext k; simp [φ_s0, φ_0, φ_s]
  have hφ_eq_r : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ r + 4) le_rfl
      (φ_r0 τ)) = φ_s := funext fun τ ↦ by ext k; simp [φ_r0, φ_0, φ_s]
  have hφs0 : φ_s 0 = φ₀_0 := by
    ext k; simp only [φ_s, φ₀_0, AnalyticCircleSobolev.coeff_inclusion, hInit, coeff_expStripLift,
      coeff_expToSobolevLift]
  obtain ⟨z_A, z₁_A, hz0_A, hprop_A, huniq_A⟩ := hMain_A N (hN.trans (min_le_left _ _))
  obtain ⟨z_B, hz0_B, hprop_B, hshort_B⟩ := hShort N (hN.trans (min_le_right _ _))
  rw [hφ_eq_s] at hz0_A hprop_A huniq_A
  rw [hφ_eq_r] at hz0_B hshort_B
  rw [hφs0] at hz0_A hz0_B huniq_A hshort_B
  have hz_eq : ∀ t ∈ Set.Icc (-T_dom) T_dom, z_B t = z_A t :=
    huniq_A z_B hz0_B fun t ht ↦ (hprop_B t ht).2
  let z₁ : ℝ → PhaseSpace N s 0 := fun t ↦ (μ ^ 2)⁻¹ • (z_B t - μ • nlsZApprox N hs1 le_rfl a φ_s t)
  refine ⟨z_B, z₁, hz0_B, fun t ht ↦ ?_, fun t htb ↦ ?_,
    fun z' hz0' hzder' ↦ unique_hamTotal_st (div_nonneg hT (sq_nonneg _)) (hz0'.trans hz0_B.symm)
      (fun t ht ↦ (hprop_B t ht).2) hzder'⟩
  · have hz1_eq : z₁ t = z₁_A t := by
      have hsp := (hprop_A t ht).2.2.1
      dsimp only [z₁]
      rw [← hz_eq t ht] at hsp
      rw [hsp, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ2_ne, one_smul]
    have hsplit : z_B t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t := by
      dsimp only [z₁]; rw [smul_smul, mul_inv_cancel₀ hμ2_ne, one_smul]; abel
    exact ⟨(hprop_B t ht).1, (hprop_B t ht).2, hsplit, hz1_eq ▸ (hprop_A t ht).2.2.2⟩
  · have hsb_bd : ‖z₁ t - dbcZ10 N hs1 a α φ₀_0 t‖ ≤ C_short * (μ ^ (1 - b) + μ ^ (r - s)) :=
      hshort_B t htb
    have hrs_eq : r - s = 1 - b := by dsimp [r]; ring
    rw [hrs_eq] at hsb_bd
    exact hsb_bd.trans_eq (by ring)

/-- **Theorem 2.2 (`\label{t.22.1}`, DBC Sobolev)**: for `1 / 2 < s < 5 / 2`, `0 < b < 1` with
`s - 3 / 2 < b` (automatically covering all `0 < b < 1` when `1 / 2 < s ≤ 3 / 2`), `0 < σ`,
`0 < a < 1 / 3`, `0 ≤ T`, arbitrary `(α, β : ℝ)`, and odd `φ₀ ∈ AnalyticCircleSobolev s σ` with
`‖φ₀‖ ≤ B₀`, the unique skew-symmetric `hamTotal` trajectory `z` satisfies both `‖z₁(t)‖_{s,0} ≤ C₁`
on `[-T / μ², T / μ²]` and `‖z₁(t) - dbcZ10(t)‖_{s,0} ≤ C μ^{1 - b}` on `|t| ≤ T / μ^b`. -/
theorem theorem_2_2_dbc_sobolev {s b σ a α β T B₀ : ℝ} (hs1 : 1 / 2 < s) (_hs2 : s < 5 / 2)
    (hb0 : 0 < b) (hb1 : b < 1) (hsb : s - 3 / 2 < b) (hσ : 0 < σ) (ha0 : 0 < a) (ha1 : a < 1 / 3)
    (hT : 0 ≤ T) (hB₀ : 0 ≤ B₀) {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀)
    (hodd : IsOddAnalytic φ₀) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (s + 5 - b) 0) (μ_star C_1 C : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 5 - b) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5 - b) le_rfl
          (φ_sob τ)
        let φ₀_0 := expToSobolevLift s s hσ φ₀
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl φ₀_0
        ∃ z z₁ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C_1) ∧
          (∀ t : ℝ, |t| ≤ T / μ ^ b →
            ‖z₁ t - dbcZ10 N hs1 a α φ₀_0 t‖ ≤ C * μ ^ (1 - b)) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  let r : ℝ := s + 1 - b
  have hr1 : 1 / 2 < r := by dsimp [r]; linarith
  have hr2 : r < 5 / 2 := by dsimp [r]; linarith
  have hsr : s < r := by dsimp [r]; linarith
  have hrs1 : r ≤ s + 1 := by dsimp [r]; linarith
  obtain ⟨φ, φ_sob, μ_star, C_1, C_short, hμ, hC1, hCs, hPDE, hφ0_eval, hUniq, hEval, hOdd,
      hMain⟩ :=
    theorem_2_2_dbc_general hs1 hr1 hr2 hsr hrs1 hb0 hb1 hσ ha0 ha1 hT hB₀ hφ₀ hodd
  let φ_sob' : ℝ → AnalyticCircleSobolev (s + 5 - b) 0 :=
    fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 5 - b ≤ r + 4) le_rfl (φ_sob τ)
  refine ⟨φ, φ_sob', μ_star, C_1, 2 * C_short, hμ, hC1, by positivity, hPDE, hφ0_eval, hUniq,
    fun τ hτ x ↦ ?_, fun τ hτ ↦ ⟨isOddAnalytic_inclusion_st (hOdd τ hτ).1, (hOdd τ hτ).2⟩,
    fun N hN ↦ ?_⟩
  · rw [evalPaper_inclusion, hEval τ hτ x]
  · intro μ T_dom φ_s φ₀_0 z₀
    have hφ_eq : φ_s = fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ r + 4) le_rfl
        (φ_sob τ) := funext fun τ ↦ by ext k; simp [φ_s, φ_sob']
    obtain ⟨z, z₁, hz0, hprop, hshort, huniq⟩ := hMain N hN
    refine ⟨z, z₁, hz0, fun t ht ↦ ?_, fun t htb ↦ ?_, huniq⟩
    · rw [hφ_eq]; exact hprop t ht
    · have hrs_eq : r - s = 1 - b := by dsimp [r]; ring
      exact (hshort t htb).trans_eq (by rw [hrs_eq]; ring)

/-- **Theorem 2.2 (`\label{t.22.1}`, PBC general amplitude, `0 < σ' < σ`)**: for all `1 / 2 < s`,
`0 < σ`, `0 < b < 1`, `0 < a < 1 / 3`, `0 ≤ T`, `0 ≤ B₀`, arbitrary `(α, β : ℝ)`, and any initial
datum `φ₀ ∈ AnalyticCircleSobolev s σ` with `‖φ₀‖ ≤ B₀`, there exists `0 < σ' < σ` such that the
unique exact periodic Klein–Gordon trajectory `z` satisfies both the global Theorem 2.1 bound
`‖z₁(t)‖_{s,σ'} ≤ C₁` on `[-T / μ², T / μ²]` and the short-time boundary asymptotic
`‖z₁(t) - pbcZ10(t)‖_{s,σ'} ≤ C μ^{1 - b}` on `|t| ≤ T / μ^b` for all `latticeSpacing N ≤
  μ_star`. -/
theorem theorem_2_2_pbc_sobolev {s b σ a α β T B₀ : ℝ} (hs : 1 / 2 < s) (hb0 : 0 < b)
    (hb1 : b < 1) (hσ : 0 < σ) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T) (hB₀ : 0 ≤ B₀)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 5) σ') (μ_star C_1 C : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 5) hσ'.le (φ_an τ) x = φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5) le_rfl
          (φ_an τ)
        let φ₀_lift := expStripLift s s hσσ' φ₀
        let z₀ : PhaseSpace N s σ' := μ • gridEmbed N hs hσ'.le φ₀_lift
        ∃ z z₁ : ℝ → PhaseSpace N s σ',
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
              (hamTotalPBC a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs hσ'.le a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C_1) ∧
          (∀ t : ℝ, |t| ≤ T / μ ^ b →
            ‖z₁ t - pbcZ10 N hs hσ'.le a α φ₀_lift t‖ ≤ C * μ ^ (1 - b)) ∧
          (∀ z' : ℝ → PhaseSpace N s σ', z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s σ').hamiltonianVectorField (hamTotalPBC a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  have hs5 : 1 / 2 < s + 5 := by linarith
  obtain ⟨σ', B_an, hσ', hσσ', hB_nn, hAn⟩ := exists_twoSidedPeriodicNLS_analytic
    (r := s + 5) (s := s) (σ := σ) (γ := nlsGamma a α β) (T₀ := a * T) (B₀ := B₀)
    hs hs5 hσ (mul_nonneg ha0.le hT) hB₀
  obtain ⟨φ, φ_an, hPDE, hφ0_eval, hUniq, hCont, hInit, hDer, hEval, hBd, -⟩ := hAn hφ₀
  let φ_s4 : ℝ → AnalyticCircleSobolev (s + 4) σ' :=
    fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 4 ≤ s + 5) le_rfl (φ_an τ)
  have hCont4 : Continuous φ_s4 :=
    (AnalyticCircleSobolev.inclusion (by linarith : s + 4 ≤ s + 5) le_rfl).continuous.comp hCont
  have hDer4 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl (φ_s4 τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (s + 2) + 2 ≤ s + 4) (φ_s4 τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : s + 2 ≤ s + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < s + 4) hσ'.le (φ_s4 τ))) τ := fun τ hτ ↦ by
    have hd := hasDerivAt_inclusion_cast_two' (by linarith : (s + 2) + 2 ≤ s + 5) hσ'.le hs5
      φ_an hDer τ hτ
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ' ↦ ?_)).congr_deriv ?_
    · ext k; simp [φ_s4]
    · have hcub : analyticCubic (by linarith : 1 / 2 < s + 4) hσ'.le (φ_s4 τ) =
          AnalyticCircleSobolev.inclusion (by linarith : s + 4 ≤ s + 5) le_rfl
            (analyticCubic hs5 hσ'.le (φ_an τ)) := by
        symm
        exact inclusion_analyticCubic (by linarith : 1 / 2 < s + 4)
          (by linarith : s + 4 ≤ s + 5) hσ'.le le_rfl (φ_an τ)
      rw [hcub]
      ext k
      simp only [AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_smul,
        AnalyticCircleSobolev.coeff_inclusion, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        coeff_laplacianAnalytic, φ_s4]
  have hBd4 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_s4 τ‖ ≤ B_an := fun τ hτ ↦
    (AnalyticCircleSobolev.norm_inclusion_le (by linarith : s + 4 ≤ s + 5) le_rfl _).trans
      (hBd τ hτ)
  let φ_s5 : ℝ → AnalyticCircleSobolev ((s + 1) + 4) σ' :=
    fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 4 ≤ s + 5) le_rfl (φ_an τ)
  have hCont5 : Continuous φ_s5 :=
    (AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 4 ≤ s + 5) le_rfl).continuous.comp
      hCont
  have hDer5 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), HasDerivAt
      (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion
        (by linarith : (s + 1) + 2 ≤ (s + 1) + 4) le_rfl (φ_s5 τ'))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : ((s + 1) + 2) + 2 ≤ (s + 1) + 4)
          (φ_s5 τ) +
        (Complex.I * (nlsGamma a α β : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 2 ≤ (s + 1) + 4) le_rfl
            (analyticCubic (by linarith : 1 / 2 < (s + 1) + 4) hσ'.le (φ_s5 τ))) τ := fun τ hτ ↦ by
    have hd := hasDerivAt_inclusion_cast_two' (by linarith : ((s + 1) + 2) + 2 ≤ s + 5) hσ'.le hs5
      φ_an hDer τ hτ
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ' ↦ ?_)).congr_deriv ?_
    · ext k; simp [φ_s5]
    · have hcub : analyticCubic (by linarith : 1 / 2 < (s + 1) + 4) hσ'.le (φ_s5 τ) =
          AnalyticCircleSobolev.inclusion (by linarith : (s + 1) + 4 ≤ s + 5) le_rfl
            (analyticCubic hs5 hσ'.le (φ_an τ)) := by
        symm
        exact inclusion_analyticCubic (by linarith : 1 / 2 < (s + 1) + 4)
          (by linarith : (s + 1) + 4 ≤ s + 5) hσ'.le le_rfl (φ_an τ)
      rw [hcub]
      ext k
      simp only [AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_smul,
        AnalyticCircleSobolev.coeff_inclusion, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        coeff_laplacianAnalytic, φ_s5]
  have hBd5 : ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ‖φ_s5 τ‖ ≤ B_an := fun τ hτ ↦
    (AnalyticCircleSobolev.norm_inclusion_le (by linarith : (s + 1) + 4 ≤ s + 5) le_rfl _).trans
      (hBd τ hτ)
  obtain ⟨μ_1, C_1, hμ1, hC1, hMain_A⟩ :=
    theorem_2_1_pbc_of_curve hs hσ'.le ha0 ha1 hT hB_nn φ_s4 hCont4 hDer4 hBd4
  obtain ⟨μ_2, C_short, hμ2, hCs_nn, hShort⟩ := shortTime_pbc_expansion_of_curve hs hσ'.le
    hb0 hb1 ha0 ha1 hT hB_nn φ_s5 hCont5 hDer5 hBd5
  refine ⟨σ', hσ', hσσ', φ, φ_an, min μ_1 μ_2, C_1, 2 * C_short, lt_min hμ1 hμ2, hC1,
    by positivity, hPDE, hφ0_eval, hUniq, hEval, fun N hN ↦ ?_⟩
  intro μ T_dom φ_s φ₀_lift z₀
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ2_ne : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_pos.ne'
  have hφ_eq4 : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 4) le_rfl
      (φ_s4 τ)) = φ_s := funext fun τ ↦ by ext k; simp [φ_s4, φ_s]
  have hφ_eq5 : (fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ (s + 1) + 4) le_rfl
      (φ_s5 τ)) = φ_s := funext fun τ ↦ by ext k; simp [φ_s5, φ_s]
  have hφs0 : φ_s 0 = φ₀_lift := by
    ext k; simp only [φ_s, φ₀_lift, AnalyticCircleSobolev.coeff_inclusion, hInit,
      coeff_expStripLift]
  obtain ⟨z_A, z₁_A, hz0_A, hprop_A, huniq_A⟩ := hMain_A N (hN.trans (min_le_left _ _))
  obtain ⟨z_B, hz0_B, hprop_B, hshort_B⟩ := hShort N (hN.trans (min_le_right _ _))
  rw [hφ_eq4] at hz0_A hprop_A huniq_A
  rw [hφ_eq5] at hz0_B hshort_B
  rw [hφs0] at hz0_A hz0_B huniq_A hshort_B
  have hz_eq : ∀ t ∈ Set.Icc (-T_dom) T_dom, z_B t = z_A t :=
    huniq_A z_B hz0_B hprop_B
  let z₁ : ℝ → PhaseSpace N s σ' :=
    fun t ↦ (μ ^ 2)⁻¹ • (z_B t - μ • nlsZApprox N hs hσ'.le a φ_s t)
  refine ⟨z_B, z₁, hz0_B, fun t ht ↦ ?_, fun t htb ↦ hshort_B t htb,
    fun z' hz0' hzder' ↦ unique_hamTotalPBC_st (div_nonneg hT (sq_nonneg _))
      (hz0'.trans hz0_B.symm) hprop_B hzder'⟩
  have hz1_eq : z₁ t = z₁_A t := by
    have hsp := (hprop_A t ht).2.1
    dsimp only [z₁]
    rw [← hz_eq t ht] at hsp
    rw [hsp, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ2_ne, one_smul]
  have hsplit : z_B t = μ • nlsZApprox N hs hσ'.le a φ_s t + μ ^ 2 • z₁ t := by
    dsimp only [z₁]; rw [smul_smul, mul_inv_cancel₀ hμ2_ne, one_smul]; abel
  exact ⟨hprop_B t ht, hsplit, hz1_eq ▸ (hprop_A t ht).2.2⟩

/-- **Theorem 2.2 (`\label{t.22.1}`, PBC analytic strip, `‖φ₀‖ ≤ 1`)**: for all `1 / 2 < s`,
`0 < σ`, `0 < b < 1`, `0 < a < 1 / 3`, `0 ≤ T`, arbitrary `(α, β : ℝ)`, and any initial datum
`φ₀ ∈ AnalyticCircleSobolev s σ` with `‖φ₀‖ ≤ 1`, there exists `0 < σ' < σ` such that the unique
exact periodic Klein–Gordon trajectory `z` satisfies both `‖z₁(t)‖_{s,σ'} ≤ C₁` on
`[-T / μ², T / μ²]` and `‖z₁(t) - pbcZ10(t)‖_{s,σ'} ≤ C μ^{1 - b}` on `|t| ≤ T / μ^b`. -/
theorem theorem_2_2_pbc_analytic {s b σ a α β T : ℝ} (hs : 1 / 2 < s) (hb0 : 0 < b)
    (hb1 : b < 1) (hσ : 0 < σ) (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : 0 ≤ T)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ 1) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 5) σ') (μ_star C_1 C : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 5) hσ'.le (φ_an τ) x = φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ μ_star →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5) le_rfl
          (φ_an τ)
        let φ₀_lift := expStripLift s s hσσ' φ₀
        let z₀ : PhaseSpace N s σ' := μ • gridEmbed N hs hσ'.le φ₀_lift
        ∃ z z₁ : ℝ → PhaseSpace N s σ',
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            HasDerivAt z ((phaseSymplecticForm N s σ').hamiltonianVectorField
              (hamTotalPBC a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs hσ'.le a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C_1) ∧
          (∀ t : ℝ, |t| ≤ T / μ ^ b →
            ‖z₁ t - pbcZ10 N hs hσ'.le a α φ₀_lift t‖ ≤ C * μ ^ (1 - b)) ∧
          (∀ z' : ℝ → PhaseSpace N s σ', z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s σ').hamiltonianVectorField (hamTotalPBC a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) :=
  theorem_2_2_pbc_sobolev hs hb0 hb1 hσ ha0 ha1 hT zero_le_one hφ₀

end Theorem22

end Papers.arxiv_0802_2211

end
