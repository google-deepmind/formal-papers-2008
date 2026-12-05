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

public import Papers.arxiv_0802_2211.SpectralAliasing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Optimality `(2.22)`–`(2.24)` and Joint Non-Vacuity

This module formalizes the spectral optimality theorems `(2.22)`–`(2.24)` (`\label{lsb}`,
`\label{ne.1}`–`\label{ne.2}`) and joint non-vacuity witnesses for Theorem 2.1 (`\label{t.22}`) and
Theorem 2.2 (`\label{t.22.1}`) of Bambusi, Carati, and Penati (`arXiv:0802.2211v1`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».theorem_2_2_spectral_lower_bound_sobolev`,
  `Papers.«arxiv-0802.2211».theorem_2_2_spectral_lower_bound_analytic`: `(2.24)` `k⁻³` spectral
  lower bound realized on the exact Klein–Gordon error `z₁(π/2)` in Theorem 2.2.
* `Papers.«arxiv-0802.2211».dbcZ10_sobolev_norm_unbounded`,
  `Papers.«arxiv-0802.2211».theorem_2_2_sobolev_threshold_sharp`: divergence of both `dbcZ10(π/2)`
  and the exact solution `z₁(π/2)` in `H^{r,0}` as `N → ∞` for every `r ≥ 5 / 2` (`α ≠ 0`).
* `Papers.«arxiv-0802.2211».joint_nonvacuity_sobolev`, `joint_nonvacuity_analytic`: concrete
  parameter instances simultaneously witnessing all Theorem 2.1 and Theorem 2.2 hypotheses with a
  strictly positive mode-`3` lower bound.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace

namespace Papers.arxiv_0802_2211

section SpectralOptimalityTheorems

private lemma unique_hamTotal_spec {N : ℕ} {s a α β T_dom : ℝ} (hT : 0 ≤ T_dom)
    {z z' : ℝ → PhaseSpace N s 0} (hz0 : z' 0 = z 0)
    (hz : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z
      ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z t)) t)
    (hz' : ∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
      ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) :
    ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t :=
  eq_of_hasDerivWithinAt_hamiltonianVectorField (phaseSymplecticForm N s 0)
    ((contDiff_hamTotal a α β).of_le le_top) hT
    (fun t ht ↦ (hz' t ht).hasDerivWithinAt) (fun t ht ↦ (hz t ht).hasDerivWithinAt) hz0

/-- **Theorem 2.2 spectral optimality `(2.23)`–`(2.24)` (Sobolev)**: for the benchmark odd datum
`phiZeroDatumAnalytic s σ` (`1 / 2 < s < 5 / 2`, `s - 3 / 2 < b < 1`), the exact Klein–Gordon
first-order error `z₁(π/2)` on the unique `hamTotal` trajectory satisfies both the global bound
`‖z₁(t)‖_{s,0} ≤ C₁` and the `(2.24)` mode-`k` spectral lower bound
`≥ c |α| / k³ - O(μ^{1-b} k^{-s})` for odd `3 ≤ k ≤ (N + 1) / 2`. -/
theorem theorem_2_2_spectral_lower_bound_sobolev {s b σ a α β T : ℝ} (hs1 : 1 / 2 < s)
    (hs2 : s < 5 / 2) (hb0 : 0 < b) (hb1 : b < 1) (hsb : s - 3 / 2 < b) (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : Real.pi / 2 ≤ T) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (s + 5 - b) 0) (μ_star C_1 C : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le (phiZeroDatumAnalytic s σ) x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le (phiZeroDatumAnalytic s σ) x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 5 - b) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ min μ_star 1 →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5 - b) le_rfl
          (φ_sob τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (phiZeroDatum s)
        ∃ z z₁ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C_1) ∧
          (∀ k : LatticeIdx N, Odd k.1 → 3 ≤ k.1 → 2 * k.1 ≤ N + 1 →
            (7 / (3 * Real.sqrt (2 * Real.pi))) * |α| / (k.1 : ℝ) ^ 3 -
              (Real.sqrt 2)⁻¹ * (k.1 : ℝ) ^ (-s) * (C * μ ^ (1 - b)) ≤
                Real.sqrt μ * ‖psiCoeff (z₁ (Real.pi / 2)) k‖) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  let B₀ : ℝ := Real.sqrt Real.pi * Real.exp σ
  have hB₀ : 0 ≤ B₀ := by positivity
  have hφ₀ : ‖phiZeroDatumAnalytic s σ‖ ≤ B₀ := (norm_phiZeroDatumAnalytic s σ).le
  obtain ⟨φ, φ_sob, μ_star, C_1, C, hμ, hC1, hC, hPDE, hφ0_eval, hUniq, hEval, hOdd, hMain⟩ :=
    theorem_2_2_dbc_sobolev (T := T) (α := α) (β := β) hs1 hs2 hb0 hb1 hsb hσ ha0 ha1
      (by linarith [Real.pi_pos] : 0 ≤ T) hB₀ hφ₀ (isOddAnalytic_phiZeroDatumAnalytic s σ)
  refine ⟨φ, φ_sob, μ_star, C_1, C, hμ, hC1, hC, hPDE, hφ0_eval, hUniq, hEval, hOdd,
    fun N hN ↦ ?_⟩
  intro μ T_dom φ_s z₀
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ1 : μ ≤ 1 := hN.trans (min_le_right _ _)
  obtain ⟨z, z₁, hz0, hprop, hshort, huniq⟩ := hMain N (hN.trans (min_le_left _ _))
  have hz0' : z 0 = z₀ := by simpa only [expToSobolevLift_phiZeroDatumAnalytic hσ] using hz0
  refine ⟨z, z₁, hz0', hprop, fun k hkodd hk3 hkN ↦ ?_,
    fun z' hz'0 hz'der ↦ unique_hamTotal_spec (div_nonneg (by linarith [Real.pi_pos]) (sq_nonneg _))
      (hz'0.trans hz0'.symm) (fun t ht ↦ (hprop t ht).2.1) hz'der⟩
  have htb : |Real.pi / 2| ≤ T / μ ^ b := by
    rw [abs_of_nonneg (by positivity)]
    calc Real.pi / 2 ≤ T := hT
      _ ≤ T / μ ^ b :=
        le_div_self (by linarith [Real.pi_pos]) (Real.rpow_pos_of_pos hμ_pos _)
          (Real.rpow_le_one hμ_pos.le hμ1 hb0.le)
  have hdiff := hshort (Real.pi / 2) htb
  rw [expToSobolevLift_phiZeroDatumAnalytic hσ] at hdiff
  have hlow := psiCoeff_dbcZ10_phiZeroDatum_lower_bound N hs1 hs2 ha0.le α hkodd hk3 hkN
  let err : PhaseSpace N s 0 := z₁ (Real.pi / 2) - dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)
  have hpsi_diff : Real.sqrt μ * ‖psiCoeff err k‖ ≤
      (Real.sqrt 2)⁻¹ * (k.1 : ℝ) ^ (-s) * (C * μ ^ (1 - b)) := by
    have hk_pos : (0 : ℝ) < k.1 := by exact_mod_cast (by omega : 0 < k.1)
    have hmb_eq : modeBracket k.1 = (k.1 : ℝ) := by
      rw [modeBracket_eq_abs (by omega), abs_of_pos hk_pos]
    have hmode := norm_psiCoeff_le_norm err k
    rw [hmb_eq] at hmode
    have hc : 0 < Real.sqrt 2 * (k.1 : ℝ) ^ s := by
      have := Real.rpow_pos_of_pos hk_pos s; positivity
    have hmul : Real.sqrt μ * ‖psiCoeff err k‖ ≤
        (Real.sqrt 2 * (k.1 : ℝ) ^ s)⁻¹ * ‖err‖ := by
      rw [le_inv_mul_iff₀ hc]
      calc Real.sqrt 2 * (k.1 : ℝ) ^ s * (Real.sqrt μ * ‖psiCoeff err k‖)
          = Real.sqrt 2 * Real.sqrt (latticeSpacing N) * (k.1 : ℝ) ^ s *
              ‖psiCoeff err k‖ := by dsimp only [μ]; ring
        _ ≤ ‖err‖ := hmode
    have hinv : (Real.sqrt 2 * (k.1 : ℝ) ^ s)⁻¹ = (Real.sqrt 2)⁻¹ * (k.1 : ℝ) ^ (-s) := by
      rw [mul_inv, Real.rpow_neg hk_pos.le]
    calc Real.sqrt μ * ‖psiCoeff err k‖
        ≤ (Real.sqrt 2 * (k.1 : ℝ) ^ s)⁻¹ * ‖err‖ := hmul
      _ ≤ (Real.sqrt 2 * (k.1 : ℝ) ^ s)⁻¹ * (C * μ ^ (1 - b)) := by gcongr
      _ = (Real.sqrt 2)⁻¹ * (k.1 : ℝ) ^ (-s) * (C * μ ^ (1 - b)) := by rw [hinv]
  have hsub_psi : psiCoeff (z₁ (Real.pi / 2)) k -
      psiCoeff (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k = psiCoeff err k := by
    simp only [err, psiCoeff_def, PhaseSpace.sub_fst, PhaseSpace.sub_snd, WeightedSeq.sub_coeff,
      Complex.ofReal_sub]
    ring
  have htri := norm_sub_norm_le (psiCoeff (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k)
    (psiCoeff (z₁ (Real.pi / 2)) k)
  rw [norm_sub_rev, hsub_psi] at htri
  have htri_mul := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg μ)
  nlinarith [Real.sqrt_nonneg μ]

/-- **Theorem 2.2 spectral optimality `(2.23)`–`(2.24)` (analytic strip)**: for the unit-norm
analytic initial datum `phiZeroDatumUnit s σ` with `0 < σ` and arbitrary `(α, β : ℝ)`, there
exists `0 < σ' < σ` such that the exact error `z₁(π/2)` on the unique `hamTotal` trajectory
satisfies the `(2.24)` `|α| / k³` spectral lower bound across all odd modes `3 ≤ k ≤
  (N + 1) / 2`. -/
theorem theorem_2_2_spectral_lower_bound_analytic {s b σ a α β T : ℝ} (hs1 : 1 / 2 < s)
    (hs2 : s < 5 / 2) (hb0 : 0 < b) (hb1 : b < 1) (hsb : s - 3 / 2 < b) (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1 / 3) (hT : Real.pi / 2 ≤ T) :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (s + 5 - b) σ') (μ_star C_1 C : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs1 hσ.le (phiZeroDatumUnit s σ) x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * T) ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs1 hσ.le (phiZeroDatumUnit s σ) x) →
        ∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ, ψ τ x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < s + 5 - b) hσ'.le (φ_an τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * T)) (a * T), IsOddAnalytic (φ_an τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ min μ_star 1 →
        (let μ := latticeSpacing N
        let T_dom := T / μ ^ 2
        let c := (Real.sqrt Real.pi * Real.exp σ)⁻¹
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by linarith : s ≤ s + 5 - b) hσ'.le
          (φ_an τ)
        let z₀ : PhaseSpace N s 0 := μ • gridEmbed N hs1 le_rfl (c • phiZeroDatum s)
        ∃ z z₁ : ℝ → PhaseSpace N s 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N s 0).hamiltonianVectorField
              (hamTotal a α β) (z t)) t ∧
            z t = μ • nlsZApprox N hs1 le_rfl a φ_s t + μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C_1) ∧
          (∀ k : LatticeIdx N, Odd k.1 → 3 ≤ k.1 → 2 * k.1 ≤ N + 1 →
            c ^ 2 * ((7 / (3 * Real.sqrt (2 * Real.pi))) * |α| / (k.1 : ℝ) ^ 3) -
              (Real.sqrt 2)⁻¹ * (k.1 : ℝ) ^ (-s) * (C * μ ^ (1 - b)) ≤
                Real.sqrt μ * ‖psiCoeff (z₁ (Real.pi / 2)) k‖) ∧
          (∀ z' : ℝ → PhaseSpace N s 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N s 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t)) := by
  obtain ⟨σ', hσ', hσσ', φ, φ_an, μ_star, C_1, C, hμ, hC1, hC, hPDE, hφ0_eval, hUniq, hEval,
    hOdd, hMain⟩ := theorem_2_2_dbc_analytic hs1 hs2 hb0 hb1 hsb hσ ha0 ha1
      (by linarith [Real.pi_pos])
        (norm_phiZeroDatumUnit s σ).le (isOddAnalytic_phiZeroDatumUnit s σ)
  refine ⟨σ', hσ', hσσ', φ, φ_an, μ_star, C_1, C, hμ, hC1, hC, hPDE, hφ0_eval, hUniq, hEval, hOdd,
    fun N hN ↦ ?_⟩
  intro μ T_dom c φ_s z₀
  have hμ_pos : 0 < μ := latticeSpacing_pos N
  have hμ1 : μ ≤ 1 := hN.trans (min_le_right _ _)
  obtain ⟨z, z₁, hz0, hprop, hshort, _⟩ := hMain N (hN.trans (min_le_left _ _))
  have hz0' : z 0 = z₀ := by simpa only [expToSobolevLift_phiZeroDatumUnit hσ] using hz0
  refine ⟨z, z₁, hz0', hprop, fun k hkodd hk3 hkN ↦ ?_,
    fun z' hz'0 hz'der ↦ unique_hamTotal_spec (div_nonneg (by linarith [Real.pi_pos]) (sq_nonneg _))
      (hz'0.trans hz0'.symm) (fun t ht ↦ (hprop t ht).2.1) hz'der⟩
  have htb : |Real.pi / 2| ≤ T / μ ^ b := by
    rw [abs_of_nonneg (by positivity)]
    calc Real.pi / 2 ≤ T := hT
      _ ≤ T / μ ^ b :=
        le_div_self (by linarith [Real.pi_pos]) (Real.rpow_pos_of_pos hμ_pos _)
          (Real.rpow_le_one hμ_pos.le hμ1 hb0.le)
  have hdiff := hshort (Real.pi / 2) htb
  rw [expToSobolevLift_phiZeroDatumUnit hσ, dbcZ10_real_smul] at hdiff
  have hlow_smul : c ^ 2 * ((7 / (3 * Real.sqrt (2 * Real.pi))) * |α| / (k.1 : ℝ) ^ 3) ≤
      Real.sqrt μ * ‖psiCoeff ((c ^ 2) • dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k‖ := by
    have hlow := psiCoeff_dbcZ10_phiZeroDatum_lower_bound N hs1 hs2 ha0.le α hkodd hk3 hkN
    rw [psiCoeff_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]
    calc c ^ 2 * ((7 / (3 * Real.sqrt (2 * Real.pi))) * |α| / (k.1 : ℝ) ^ 3)
        ≤ c ^ 2 * (Real.sqrt μ *
            ‖psiCoeff (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k‖) :=
          mul_le_mul_of_nonneg_left hlow (sq_nonneg c)
      _ = Real.sqrt μ *
            (c ^ 2 * ‖psiCoeff (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k‖) := by ring
  let err : PhaseSpace N s 0 :=
    z₁ (Real.pi / 2) - (c ^ 2) • dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)
  have hpsi_diff : Real.sqrt μ * ‖psiCoeff err k‖ ≤
      (Real.sqrt 2)⁻¹ * (k.1 : ℝ) ^ (-s) * (C * μ ^ (1 - b)) := by
    have hk_pos : (0 : ℝ) < k.1 := by exact_mod_cast (by omega : 0 < k.1)
    have hmb_eq : modeBracket k.1 = (k.1 : ℝ) := by
      rw [modeBracket_eq_abs (by omega), abs_of_pos hk_pos]
    have hmode := norm_psiCoeff_le_norm err k
    rw [hmb_eq] at hmode
    have hc : 0 < Real.sqrt 2 * (k.1 : ℝ) ^ s := by
      have := Real.rpow_pos_of_pos hk_pos s; positivity
    have hmul : Real.sqrt μ * ‖psiCoeff err k‖ ≤
        (Real.sqrt 2 * (k.1 : ℝ) ^ s)⁻¹ * ‖err‖ := by
      rw [le_inv_mul_iff₀ hc]
      calc Real.sqrt 2 * (k.1 : ℝ) ^ s * (Real.sqrt μ * ‖psiCoeff err k‖)
          = Real.sqrt 2 * Real.sqrt (latticeSpacing N) * (k.1 : ℝ) ^ s *
              ‖psiCoeff err k‖ := by dsimp only [μ]; ring
        _ ≤ ‖err‖ := hmode
    have hinv : (Real.sqrt 2 * (k.1 : ℝ) ^ s)⁻¹ = (Real.sqrt 2)⁻¹ * (k.1 : ℝ) ^ (-s) := by
      rw [mul_inv, Real.rpow_neg hk_pos.le]
    calc Real.sqrt μ * ‖psiCoeff err k‖
        ≤ (Real.sqrt 2 * (k.1 : ℝ) ^ s)⁻¹ * ‖err‖ := hmul
      _ ≤ (Real.sqrt 2 * (k.1 : ℝ) ^ s)⁻¹ * (C * μ ^ (1 - b)) := by gcongr
      _ = (Real.sqrt 2)⁻¹ * (k.1 : ℝ) ^ (-s) * (C * μ ^ (1 - b)) := by rw [hinv]
  have hsub_psi : psiCoeff (z₁ (Real.pi / 2)) k -
      psiCoeff ((c ^ 2) • dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k =
        psiCoeff err k := by
    simp only [err, psiCoeff_def, PhaseSpace.sub_fst, PhaseSpace.sub_snd, WeightedSeq.sub_coeff,
      Complex.ofReal_sub]
    ring
  have htri := norm_sub_norm_le
    (psiCoeff ((c ^ 2) • dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k)
    (psiCoeff (z₁ (Real.pi / 2)) k)
  rw [norm_sub_rev, hsub_psi] at htri
  have htri_mul := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg μ)
  nlinarith [Real.sqrt_nonneg μ]

private lemma exists_range_odd_sum_gt (r B : ℝ) (hr : 5 / 2 ≤ r) :
    ∃ K : ℕ, B < ∑ k ∈ Finset.range K, ((2 * k + 3 : ℕ) : ℝ) ^ (2 * r - 6) := by
  have hnot : ¬ Summable (fun k : ℕ ↦ ((2 * k + 3 : ℕ) : ℝ)⁻¹) := by
    intro hsum
    have hdiv_base : ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := fun h1 ↦
      Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 h1)
    refine hdiv_base (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hsum.mul_left 3))
    have hk : ((2 * k + 3 : ℕ) : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [show 3 * ((2 * k + 3 : ℕ) : ℝ)⁻¹ = (((2 * k + 3 : ℕ) : ℝ) / 3)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (by linarith)
  by_contra! hle
  refine hnot (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_of_sum_range_le (fun _ ↦ by positivity) hle))
  have hge1 : (1 : ℝ) ≤ ((2 * k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 3)
  rw [← Real.rpow_neg_one ((2 * k + 3 : ℕ) : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)

/-- Divergence of the discrete `H^{r,0}` norm of `dbcZ10(π/2)` for `phiZeroDatum s` across every
`r ≥ 5 / 2` when `α ≠ 0`. -/
theorem dbcZ10_sobolev_norm_unbounded {s r a α B : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (ha : 0 ≤ a) (hα : α ≠ 0) (hr : 5 / 2 ≤ r) (N₀ : ℕ) :
    ∃ N ≥ N₀, B < ‖phaseCast N s 0 r 0 (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2))‖ := by
  let c₀ : ℝ := (7 / (3 * Real.sqrt (2 * Real.pi))) * |α|
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let target : ℝ := (max B 0 + 1) ^ 2 / (2 * c₀ ^ 2)
  obtain ⟨K, hK⟩ := exists_range_odd_sum_gt r target hr
  let N : ℕ := max N₀ (2 * (2 * K + 3))
  refine ⟨N, le_max_left _ _, ?_⟩
  let w : PhaseSpace N r 0 :=
    phaseCast N s 0 r 0 (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2))
  let f : ℕ → LatticeIdx N := fun i ↦
    if hi : i < K then ⟨2 * (i : ℤ) + 3, by
      have : 2 * (2 * K + 3) ≤ N := le_max_right _ _
      omega⟩
    else ⟨3, by have : 2 * (2 * K + 3) ≤ N := le_max_right _ _; omega⟩
  have hf_inj : ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K, f i = f j → i = j := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    have hv := congrArg LatticeIdx.val hij
    simp only [f, hi, hj, ↓reduceDIte, LatticeIdx.val_mk] at hv
    omega
  let S : Finset (LatticeIdx N) := (Finset.range K).image f
  have hlow_sum : (2 * c₀ ^ 2) * ∑ i ∈ Finset.range K, ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r - 6) ≤
      ‖w‖ ^ 2 := by
    have hnorm := mul_sum_psiCoeff_sq_le_norm_sq w S
    rw [Finset.sum_image hf_inj] at hnorm
    calc (2 * c₀ ^ 2) * ∑ i ∈ Finset.range K, ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r - 6)
        = ∑ i ∈ Finset.range K,
            ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r) * (2 * (c₀ / ((2 * i + 3 : ℕ) : ℝ) ^ 3) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpos : (0 : ℝ) < ((2 * i + 3 : ℕ) : ℝ) := by positivity
          have h6 : (((2 * i + 3 : ℕ) : ℝ) ^ 3) ^ 2 = ((2 * i + 3 : ℕ) : ℝ) ^ (6 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
          rw [div_pow, h6, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
          have hadd := Real.rpow_add hpos (2 * r) (-6)
          rw [← sub_eq_add_neg] at hadd
          calc 2 * c₀ ^ 2 * ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r - 6)
              = 2 * c₀ ^ 2 * (((2 * i + 3 : ℕ) : ℝ) ^ (2 * r) *
                  ((2 * i + 3 : ℕ) : ℝ) ^ (-6 : ℝ)) := by rw [hadd]
            _ = _ := by ring
      _ ≤ latticeSpacing N * ∑ i ∈ Finset.range K,
            modeBracket (f i).1 ^ (2 * r) * (2 * ‖psiCoeff w (f i)‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hfi : (f i).1 = 2 * (i : ℤ) + 3 := by simp [f, hi]
          have hkodd : Odd (f i).1 := by rw [hfi]; exact ⟨i + 1, by ring⟩
          have hk3 : 3 ≤ (f i).1 := by rw [hfi]; omega
          have hkN : 2 * (f i).1 ≤ N + 1 := by
            have : 2 * (2 * K + 3) ≤ N := le_max_right _ _
            rw [hfi]; omega
          have hpsi_eq : psiCoeff w (f i) =
              psiCoeff (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) (f i) := by
            simp [w, psiCoeff_def]
          have hlb := psiCoeff_dbcZ10_phiZeroDatum_lower_bound N hs1 hs2 ha α hkodd hk3 hkN
          rw [← hpsi_eq, show ((f i).1 : ℝ) = ((2 * i + 3 : ℕ) : ℝ) by rw [hfi]; push_cast; ring]
            at hlb
          have hmb_eq : modeBracket (f i).1 = ((2 * i + 3 : ℕ) : ℝ) := by
            rw [modeBracket_eq_abs (by omega),
              abs_of_pos (by exact_mod_cast (by omega : 0 < (f i).1)), hfi]
            push_cast; ring
          have hlb_sq : (c₀ / ((2 * i + 3 : ℕ) : ℝ) ^ 3) ^ 2 ≤
              latticeSpacing N * ‖psiCoeff w (f i)‖ ^ 2 := by
            calc (c₀ / ((2 * i + 3 : ℕ) : ℝ) ^ 3) ^ 2
                ≤ (Real.sqrt (latticeSpacing N) * ‖psiCoeff w (f i)‖) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hlb 2
              _ = latticeSpacing N * ‖psiCoeff w (f i)‖ ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (latticeSpacing_pos N).le]
          rw [hmb_eq]
          calc ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r) * (2 * (c₀ / ((2 * i + 3 : ℕ) : ℝ) ^ 3) ^ 2)
              ≤ ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r) *
                  (2 * (latticeSpacing N * ‖psiCoeff w (f i)‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlb_sq zero_le_two)
                  (by positivity)
            _ = latticeSpacing N *
                  (((2 * i + 3 : ℕ) : ℝ) ^ (2 * r) * (2 * ‖psiCoeff w (f i)‖ ^ 2)) := by ring
      _ ≤ ‖w‖ ^ 2 := hnorm
  have hgt_sq : (max B 0 + 1) ^ 2 < ‖w‖ ^ 2 := by
    have hmul : (max B 0 + 1) ^ 2 < (2 * c₀ ^ 2) *
        ∑ k ∈ Finset.range K, ((2 * k + 3 : ℕ) : ℝ) ^ (2 * r - 6) := by
      have := mul_lt_mul_of_pos_left hK (by positivity : 0 < 2 * c₀ ^ 2)
      dsimp only [target] at this
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    exact hmul.trans_le hlow_sum
  have hlt : max B 0 + 1 < ‖w‖ :=
    (sq_lt_sq₀ (by positivity) (norm_nonneg w)).1 hgt_sq
  exact lt_of_le_of_lt (le_trans (le_max_left B 0) (by linarith)) hlt

/-- **Theorem 2.2 sharpness at `s = 5 / 2` on the unique exact trajectory `z₁(π/2)`**: for
`s = 1`, `b = 1 / 2`, `0 < a < 1 / 3`, `α ≠ 0`, `β : ℝ`, `T = π / 2`, and
`φ₀ = phiZeroDatumAnalytic 1 1`, the exact Klein–Gordon error `z₁(π/2)` on the unique `hamTotal`
trajectory has unbounded `H^{r,0}` norm as `N → ∞` for every `r ≥ 5 / 2`. -/
theorem theorem_2_2_sobolev_threshold_sharp {a α β : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 3)
    (hα : α ≠ 0) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (1 + 5 - (1 / 2)) 0)
      (μ_star C_1 : ℝ), 0 < μ_star ∧ 0 ≤ C_1 ∧
      IsTwoSidedPeriodicNLS (nlsGamma a α β) (a * (Real.pi / 2)) φ ∧
      (∀ x : ℝ, φ 0 x =
        evalPaper (by norm_num : 1 / 2 < (1 : ℝ)) zero_le_one (phiZeroDatumAnalytic 1 1) x) ∧
      (∀ τ ∈ Set.Icc (-(a * (Real.pi / 2))) (a * (Real.pi / 2)), ∀ x : ℝ,
        evalPaper (by norm_num : (1 / 2 : ℝ) < 1 + 5 - (1 / 2)) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-(a * (Real.pi / 2))) (a * (Real.pi / 2)),
        IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ (r B : ℝ), 5 / 2 ≤ r → ∀ N₀ : ℕ, ∃ N ≥ N₀, latticeSpacing N ≤ μ_star ∧
        let μ := latticeSpacing N
        let T_dom := (Real.pi / 2) / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num) le_rfl (φ_sob τ)
        let z₀ : PhaseSpace N 1 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl
          (phiZeroDatum 1)
        ∀ z' z₁' : ℝ → PhaseSpace N 1 0, z' 0 = z₀ →
          (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
            ((phaseSymplecticForm N 1 0).hamiltonianVectorField (hamTotal a α β) (z' t)) t) →
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            z' t = μ • nlsZApprox N (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl a φ_s t +
              μ ^ 2 • z₁' t) →
          (∀ t ∈ Set.Icc (-T_dom) T_dom, IsSkewSymmetric (z' t) ∧ ‖z₁' t‖ ≤ C_1) ∧
          B < ‖phaseCast N 1 0 r 0 (z₁' (Real.pi / 2))‖ := by
  obtain ⟨φ, φ_sob, μ_star, C_1, C, hμ, hC1, hC, hPDE, hφ0_eval, _, hEval, hOdd, hMain⟩ :=
    theorem_2_2_spectral_lower_bound_sobolev
      (by norm_num : 1 / 2 < (1 : ℝ)) (by norm_num : (1 : ℝ) < 5 / 2)
      (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) - 3 / 2 < 1 / 2) zero_lt_one ha0 ha1 le_rfl
      (α := α) (β := β) (T := Real.pi / 2)
  refine ⟨φ, φ_sob, min μ_star 1, C_1, lt_min hμ one_pos, hC1, hPDE, hφ0_eval, hEval, hOdd,
    fun r B hr N₀ ↦ ?_⟩
  let c₀ : ℝ := (7 / (3 * Real.sqrt (2 * Real.pi))) * |α|
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let target : ℝ := (max B 0 + 1) ^ 2 / (2 * (c₀ / 2) ^ 2)
  obtain ⟨K, hK⟩ := exists_range_odd_sum_gt r target hr
  let D_err : ℝ := (Real.sqrt 2)⁻¹ * (C + 1)
  have hD_pos : 0 < D_err := by dsimp [D_err]; positivity
  let bound_μ : ℝ := min (min μ_star 1) ((c₀ / (2 * D_err * ((2 * K + 3 : ℕ) : ℝ) ^ 3)) ^ 2)
  have hbound_pos : 0 < bound_μ := by dsimp [bound_μ]; positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Real.pi / bound_μ)
  let N' : ℕ := max (max N₀ (2 * (2 * K + 3))) M₀
  have hN'_ge_M : M₀ ≤ N' := le_max_right _ _
  have hμ'_le : latticeSpacing N' ≤ bound_μ := by
    rw [latticeSpacing_def, div_le_iff₀ (by positivity : (0 : ℝ) < (N' : ℝ) + 1)]
    have h1 : Real.pi / bound_μ < (M₀ : ℝ) := hM₀
    have h2 : (M₀ : ℝ) ≤ N' := by exact_mod_cast hN'_ge_M
    have := (div_lt_iff₀ hbound_pos).1 h1
    nlinarith
  have hμ'_main : latticeSpacing N' ≤ min μ_star 1 := hμ'_le.trans (min_le_left _ _)
  obtain ⟨z, z₁, hz0, hprop, hspec, huniq⟩ := hMain N' hμ'_main
  refine ⟨N', (le_max_left _ _).trans (le_max_left _ _), hμ'_main, ?_⟩
  intro μ' T_dom' φ_s' z₀' z' z₁' hz'0 hz'der hz'split
  have hT_dom_nn : 0 ≤ T_dom' := div_nonneg (by positivity) (sq_nonneg _)
  have hz'_eq : ∀ t ∈ Set.Icc (-T_dom') T_dom', z' t = z t := huniq z' hz'0 hz'der
  have hμ'_pos : 0 < μ' := latticeSpacing_pos N'
  have hμ'2_ne : μ' ^ 2 ≠ 0 := pow_ne_zero 2 hμ'_pos.ne'
  have hz₁'_eq : ∀ t ∈ Set.Icc (-T_dom') T_dom', z₁' t = z₁ t := fun t ht ↦ by
    have h1 := hz'split t ht
    have h2 := (hprop t ht).2.2.1
    rw [hz'_eq t ht] at h1
    have hmul : μ' ^ 2 • z₁' t = μ' ^ 2 • z₁ t := by
      calc μ' ^ 2 • z₁' t
          = (μ' • nlsZApprox N' (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl a φ_s' t +
              μ' ^ 2 • z₁' t) -
              μ' • nlsZApprox N' (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl a φ_s' t := by abel
        _ = (μ' • nlsZApprox N' (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl a φ_s' t +
              μ' ^ 2 • z₁ t) -
              μ' • nlsZApprox N' (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl a φ_s' t := by
            rw [← h1, ← h2]
        _ = μ' ^ 2 • z₁ t := by abel
    calc z₁' t = ((μ' ^ 2)⁻¹ * μ' ^ 2) • z₁' t := by rw [inv_mul_cancel₀ hμ'2_ne, one_smul]
      _ = (μ' ^ 2)⁻¹ • (μ' ^ 2 • z₁' t) := by rw [smul_smul]
      _ = (μ' ^ 2)⁻¹ • (μ' ^ 2 • z₁ t) := by rw [hmul]
      _ = ((μ' ^ 2)⁻¹ * μ' ^ 2) • z₁ t := by rw [smul_smul]
      _ = z₁ t := by rw [inv_mul_cancel₀ hμ'2_ne, one_smul]
  refine ⟨fun t ht ↦ ⟨hz'_eq t ht ▸ (hprop t ht).1, hz₁'_eq t ht ▸ (hprop t ht).2.2.2⟩, ?_⟩
  have hμ'_le_one : μ' ≤ 1 := hμ'_main.trans (min_le_right _ _)
  have hpi2_mem : Real.pi / 2 ∈ Set.Icc (-T_dom') T_dom' := by
    have hle1 : Real.pi / 2 ≤ T_dom' :=
      le_div_self (by positivity) (sq_pos_of_pos hμ'_pos)
        (by nlinarith [hμ'_pos.le, hμ'_le_one])
    exact ⟨by linarith [Real.pi_pos], hle1⟩
  rw [hz₁'_eq (Real.pi / 2) hpi2_mem]
  let w : PhaseSpace N' r 0 := phaseCast N' 1 0 r 0 (z₁ (Real.pi / 2))
  let f : ℕ → LatticeIdx N' := fun i ↦
    if hi : i < K then ⟨2 * (i : ℤ) + 3, by
      have : 2 * (2 * K + 3) ≤ N' := (le_max_right _ _).trans (le_max_left _ _)
      omega⟩
    else ⟨3, by have : 2 * (2 * K + 3) ≤ N' := (le_max_right _ _).trans (le_max_left _ _); omega⟩
  have hf_inj : ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K, f i = f j → i = j := by
    intro i hi j hj hij
    rw [Finset.mem_range] at hi hj
    have hv := congrArg LatticeIdx.val hij
    simp only [f, hi, hj, ↓reduceDIte, LatticeIdx.val_mk] at hv
    omega
  let S : Finset (LatticeIdx N') := (Finset.range K).image f
  have hsqrt_mu : Real.sqrt (latticeSpacing N') ≤
      c₀ / (2 * D_err * ((2 * K + 3 : ℕ) : ℝ) ^ 3) := by
    have hle := hμ'_le.trans (min_le_right _ _)
    exact Real.sqrt_le_iff.2 ⟨by positivity, hle⟩
  have hlow_sum : (2 * (c₀ / 2) ^ 2) *
      ∑ i ∈ Finset.range K, ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r - 6) ≤ ‖w‖ ^ 2 := by
    have hnorm := mul_sum_psiCoeff_sq_le_norm_sq w S
    rw [Finset.sum_image hf_inj] at hnorm
    calc (2 * (c₀ / 2) ^ 2) * ∑ i ∈ Finset.range K, ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r - 6)
        = ∑ i ∈ Finset.range K, ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r) *
            (2 * ((c₀ / 2) / ((2 * i + 3 : ℕ) : ℝ) ^ 3) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpos : (0 : ℝ) < ((2 * i + 3 : ℕ) : ℝ) := by positivity
          have h6 : (((2 * i + 3 : ℕ) : ℝ) ^ 3) ^ 2 = ((2 * i + 3 : ℕ) : ℝ) ^ (6 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
          conv_rhs => rw [div_pow, h6, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
          have hadd := Real.rpow_add hpos (2 * r) (-6)
          rw [← sub_eq_add_neg] at hadd
          calc 2 * (c₀ / 2) ^ 2 * ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r - 6)
              = 2 * (c₀ / 2) ^ 2 * (((2 * i + 3 : ℕ) : ℝ) ^ (2 * r) *
                  ((2 * i + 3 : ℕ) : ℝ) ^ (-6 : ℝ)) := by rw [hadd]
            _ = _ := by ring
      _ ≤ latticeSpacing N' * ∑ i ∈ Finset.range K,
            modeBracket (f i).1 ^ (2 * r) * (2 * ‖psiCoeff w (f i)‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hfi : (f i).1 = 2 * (i : ℤ) + 3 := by simp [f, hi]
          have hkodd : Odd (f i).1 := by rw [hfi]; exact ⟨i + 1, by ring⟩
          have hk3 : 3 ≤ (f i).1 := by rw [hfi]; omega
          have hkN : 2 * (f i).1 ≤ N' + 1 := by
            have : 2 * (2 * K + 3) ≤ N' := (le_max_right _ _).trans (le_max_left _ _)
            rw [hfi]; omega
          have hpsi_eq : psiCoeff w (f i) = psiCoeff (z₁ (Real.pi / 2)) (f i) := by
            simp [w, psiCoeff_def]
          have hlb := hspec (f i) hkodd hk3 hkN
          have hfi_cast : ((f i).1 : ℝ) = ((2 * i + 3 : ℕ) : ℝ) := by rw [hfi]; push_cast; ring
          have hpow_le : ((2 * i + 3 : ℕ) : ℝ) ^ 3 ≤ ((2 * K + 3 : ℕ) : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity)
              (by exact_mod_cast (by omega : 2 * i + 3 ≤ 2 * K + 3)) 3
          have hsqrt_pow :
              latticeSpacing N' ^ (1 - (1 / 2 : ℝ)) = Real.sqrt (latticeSpacing N') := by
            rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
          have hinv_ge1 : ((f i).1 : ℝ) ^ (-1 : ℝ) ≤ 1 := by
            rw [hfi_cast, Real.rpow_neg_one]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2 * i + 3))
          have herr_le : (Real.sqrt 2)⁻¹ * (f i).1 ^ (-1 : ℝ) *
              (C * latticeSpacing N' ^ (1 - (1 / 2 : ℝ))) ≤
              (c₀ / 2) / ((2 * K + 3 : ℕ) : ℝ) ^ 3 := by
            rw [hsqrt_pow]
            calc (Real.sqrt 2)⁻¹ * (f i).1 ^ (-1 : ℝ) * (C * Real.sqrt (latticeSpacing N'))
                ≤ (Real.sqrt 2)⁻¹ * 1 * ((C + 1) * Real.sqrt (latticeSpacing N')) := by
                  gcongr; linarith
              _ = D_err * Real.sqrt (latticeSpacing N') := by dsimp [D_err]; ring
              _ ≤ D_err * (c₀ / (2 * D_err * ((2 * K + 3 : ℕ) : ℝ) ^ 3)) :=
                  mul_le_mul_of_nonneg_left hsqrt_mu hD_pos.le
              _ = (c₀ / 2) / ((2 * K + 3 : ℕ) : ℝ) ^ 3 := by field_simp [hD_pos.ne']
          have herr_le' : (Real.sqrt 2)⁻¹ * (f i).1 ^ (-1 : ℝ) *
              (C * latticeSpacing N' ^ (1 - (1 / 2 : ℝ))) ≤
              (c₀ / 2) / ((2 * i + 3 : ℕ) : ℝ) ^ 3 :=
            herr_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)
          have hhalf_lb : (c₀ / 2) / ((2 * i + 3 : ℕ) : ℝ) ^ 3 ≤
              Real.sqrt (latticeSpacing N') * ‖psiCoeff w (f i)‖ := by
            rw [hfi_cast] at hlb herr_le'
            rw [hpsi_eq]
            have hhalf_eq :
                c₀ / ((2 * i + 3 : ℕ) : ℝ) ^ 3 - (c₀ / 2) / ((2 * i + 3 : ℕ) : ℝ) ^ 3 =
                  (c₀ / 2) / ((2 * i + 3 : ℕ) : ℝ) ^ 3 := by ring
            dsimp [c₀] at hhalf_eq herr_le' ⊢
            linarith
          have hmb_eq : modeBracket (f i).1 = ((2 * i + 3 : ℕ) : ℝ) := by
            rw [modeBracket_eq_abs (by omega),
              abs_of_pos (by exact_mod_cast (by omega : 0 < (f i).1)), hfi_cast]
          have hlb_sq : ((c₀ / 2) / ((2 * i + 3 : ℕ) : ℝ) ^ 3) ^ 2 ≤
              latticeSpacing N' * ‖psiCoeff w (f i)‖ ^ 2 := by
            calc ((c₀ / 2) / ((2 * i + 3 : ℕ) : ℝ) ^ 3) ^ 2
                ≤ (Real.sqrt (latticeSpacing N') * ‖psiCoeff w (f i)‖) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hhalf_lb 2
              _ = latticeSpacing N' * ‖psiCoeff w (f i)‖ ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (latticeSpacing_pos N').le]
          rw [hmb_eq]
          calc ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r) * (2 * ((c₀ / 2) / ((2 * i + 3 : ℕ) : ℝ) ^ 3) ^ 2)
              ≤ ((2 * i + 3 : ℕ) : ℝ) ^ (2 * r) *
                  (2 * (latticeSpacing N' * ‖psiCoeff w (f i)‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlb_sq zero_le_two)
                  (by positivity)
            _ = latticeSpacing N' *
                  (((2 * i + 3 : ℕ) : ℝ) ^ (2 * r) * (2 * ‖psiCoeff w (f i)‖ ^ 2)) := by ring
      _ ≤ ‖w‖ ^ 2 := hnorm
  have hgt_sq : (max B 0 + 1) ^ 2 < ‖w‖ ^ 2 := by
    have hmul : (max B 0 + 1) ^ 2 < (2 * (c₀ / 2) ^ 2) *
        ∑ k ∈ Finset.range K, ((2 * k + 3 : ℕ) : ℝ) ^ (2 * r - 6) := by
      have := mul_lt_mul_of_pos_left hK (by positivity : 0 < 2 * (c₀ / 2) ^ 2)
      dsimp only [target] at this
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    exact hmul.trans_le hlow_sum
  have hlt : max B 0 + 1 < ‖w‖ :=
    (sq_lt_sq₀ (by positivity) (norm_nonneg w)).1 hgt_sq
  exact lt_of_le_of_lt (le_trans (le_max_left B 0) (by linarith)) hlt

/-- **Joint non-vacuity (Sobolev)**: concrete parameter tuple `(s = 1, σ = 1, a = 1/6, α = 1,
β = 1, T = π/2, b = 1/2, φ₀ = phiZeroDatumAnalytic 1 1)` witnessing simultaneously all hypotheses
and conclusions of Theorems 2.1 and 2.2 (including `nlsGamma ≠ 0` and a strictly positive mode-`3`
spectral lower bound on `dbcZ10(π/2)` and on the unique trajectory `z₁(π/2)` for small `μ`). -/
theorem joint_nonvacuity_sobolev :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev (1 + 5 - (1 / 2)) 0)
      (μ_star C_1 C : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C ∧
      nlsGamma (1 / 6) 1 1 ≠ 0 ∧
      IsTwoSidedPeriodicNLS (nlsGamma (1 / 6) 1 1) ((1 / 6) * (Real.pi / 2)) φ ∧
      (∀ x : ℝ, φ 0 x =
        evalPaper (by norm_num : 1 / 2 < (1 : ℝ)) zero_le_one (phiZeroDatumAnalytic 1 1) x) ∧
      (∀ τ ∈ Set.Icc (-((1 / 6) * (Real.pi / 2))) ((1 / 6) * (Real.pi / 2)), ∀ x : ℝ,
        evalPaper (by norm_num : (1 / 2 : ℝ) < 1 + 5 - (1 / 2)) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-((1 / 6) * (Real.pi / 2))) ((1 / 6) * (Real.pi / 2)),
        IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ min μ_star 1 →
        let μ := latticeSpacing N
        let T_dom := (Real.pi / 2) / μ ^ 2
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num) le_rfl (φ_sob τ)
        let z₀ : PhaseSpace N 1 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl
          (phiZeroDatum 1)
        ∃ z z₁ : ℝ → PhaseSpace N 1 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N 1 0).hamiltonianVectorField
              (hamTotal (1 / 6) 1 1) (z t)) t ∧
            z t = μ • nlsZApprox N (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl (1 / 6) φ_s t +
              μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C_1) ∧
          (∀ k : LatticeIdx N, k.1 = 3 →
            (7 / (3 * Real.sqrt (2 * Real.pi))) / 27 -
              (Real.sqrt 2)⁻¹ / 3 * (C * μ ^ (1 / 2 : ℝ)) ≤
                Real.sqrt μ * ‖psiCoeff (z₁ (Real.pi / 2)) k‖) ∧
          (∀ z' : ℝ → PhaseSpace N 1 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N 1 0).hamiltonianVectorField
                (hamTotal (1 / 6) 1 1) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t) := by
  obtain ⟨φ, φ_sob, μ_star, C_1, C, hμ, hC1, hC, hPDE, hφ0_eval, _, hEval, hOdd, hMain⟩ :=
    theorem_2_2_spectral_lower_bound_sobolev
      (a := 1 / 6) (α := 1) (β := 1) (σ := 1) (T := Real.pi / 2)
      (by norm_num : 1 / 2 < (1 : ℝ)) (by norm_num : (1 : ℝ) < 5 / 2)
      (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) - 3 / 2 < 1 / 2) zero_lt_one (by norm_num) (by norm_num) le_rfl
  have hγ_ne : nlsGamma (1 / 6) 1 1 ≠ 0 := by rw [nlsGamma_eq]; norm_num
  refine ⟨φ, φ_sob, min μ_star (Real.pi / 6), C_1, C, lt_min hμ (by positivity), hC1, hC, hγ_ne,
    hPDE, hφ0_eval, hEval, hOdd, fun N hN ↦ ?_⟩
  have hN_main : latticeSpacing N ≤ min μ_star 1 :=
    hN.trans (min_le_min_right 1 (min_le_left _ _))
  have hμ_pi6 : latticeSpacing N ≤ Real.pi / 6 :=
    hN.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hN5 : 5 ≤ N := by
    rw [latticeSpacing_def, div_le_div_iff₀ (by positivity) (by norm_num)] at hμ_pi6
    have h6 : (6 : ℝ) ≤ (N : ℝ) + 1 := by nlinarith [Real.pi_pos]
    have h6_nat : 6 ≤ N + 1 := by exact_mod_cast h6
    omega
  obtain ⟨z, z₁, hz0, hprop, hspec, huniq⟩ := hMain N hN_main
  refine ⟨z, z₁, hz0, hprop, fun k hk3 ↦ ?_, huniq⟩
  have hsp := hspec k (by rw [hk3]; exact ⟨1, rfl⟩) (by omega) (by omega)
  have hrpow1 : (k.1 : ℝ) ^ (-1 : ℝ) = (3 : ℝ)⁻¹ := by rw [hk3]; norm_num
  have hrpow2 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hnum : (7 / (3 * Real.sqrt (2 * Real.pi))) * |(1 : ℝ)| / (k.1 : ℝ) ^ 3 =
      (7 / (3 * Real.sqrt (2 * Real.pi))) / 27 := by
    rw [hk3, abs_one, mul_one]; norm_num
  rw [hnum, hrpow1, hrpow2] at hsp
  simpa only [div_eq_mul_inv] using hsp

/-- **Joint non-vacuity (analytic strip)**: concrete parameter tuple `(s = 1, σ = 1, a = 1/6,
b = 1/2, T = π/2, α = 3, β = 1, φ₀ = phiZeroDatumUnit 1 1)` with strictly nonzero `(α, β)` and
`nlsGamma (1/6) 3 1 ≠ 0` (without tuning `β`), yielding `0 < σ' < 1` and simultaneously
witnessing all analytic-strip hypotheses and conclusions of Theorems 2.1 and 2.2 plus the mode-`3`
spectral lower bound. -/
theorem joint_nonvacuity_analytic :
    ∃ (σ' : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < 1)
      (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev (1 + 5 - (1 / 2)) σ')
      (μ_star C_1 C : ℝ),
      0 < μ_star ∧ 0 ≤ C_1 ∧ 0 ≤ C ∧
      nlsGamma (1 / 6) 3 1 ≠ 0 ∧
      IsTwoSidedPeriodicNLS (nlsGamma (1 / 6) 3 1) ((1 / 6) * (Real.pi / 2)) φ ∧
      (∀ x : ℝ, φ 0 x =
        evalPaper (by norm_num : 1 / 2 < (1 : ℝ)) zero_le_one (phiZeroDatumUnit 1 1) x) ∧
      (∀ τ ∈ Set.Icc (-((1 / 6) * (Real.pi / 2))) ((1 / 6) * (Real.pi / 2)), ∀ x : ℝ,
        evalPaper (by norm_num : (1 / 2 : ℝ) < 1 + 5 - (1 / 2)) hσ'.le (φ_an τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-((1 / 6) * (Real.pi / 2))) ((1 / 6) * (Real.pi / 2)),
        IsOddAnalytic (φ_an τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) ∧
      ∀ N : ℕ, latticeSpacing N ≤ min μ_star 1 →
        let μ := latticeSpacing N
        let T_dom := (Real.pi / 2) / μ ^ 2
        let c := (Real.sqrt Real.pi * Real.exp 1)⁻¹
        let φ_s := fun τ ↦ AnalyticCircleSobolev.inclusion (by norm_num) hσ'.le (φ_an τ)
        let z₀ : PhaseSpace N 1 0 := μ • gridEmbed N (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl
          (c • phiZeroDatum 1)
        ∃ z z₁ : ℝ → PhaseSpace N 1 0,
          z 0 = z₀ ∧
          (∀ t ∈ Set.Icc (-T_dom) T_dom,
            IsSkewSymmetric (z t) ∧
            HasDerivAt z ((phaseSymplecticForm N 1 0).hamiltonianVectorField
              (hamTotal (1 / 6) 3 1) (z t)) t ∧
            z t = μ • nlsZApprox N (by norm_num : 1 / 2 < (1 : ℝ)) le_rfl (1 / 6) φ_s t +
              μ ^ 2 • z₁ t ∧
            ‖z₁ t‖ ≤ C_1) ∧
          (∀ k : LatticeIdx N, k.1 = 3 →
            c ^ 2 * ((7 / Real.sqrt (2 * Real.pi)) / 27) -
              (Real.sqrt 2)⁻¹ / 3 * (C * μ ^ (1 / 2 : ℝ)) ≤
                Real.sqrt μ * ‖psiCoeff (z₁ (Real.pi / 2)) k‖) ∧
          (∀ z' : ℝ → PhaseSpace N 1 0, z' 0 = z₀ →
            (∀ t ∈ Set.Icc (-T_dom) T_dom, HasDerivAt z'
              ((phaseSymplecticForm N 1 0).hamiltonianVectorField
                (hamTotal (1 / 6) 3 1) (z' t)) t) →
            ∀ t ∈ Set.Icc (-T_dom) T_dom, z' t = z t) := by
  obtain ⟨σ', hσ', hσσ', φ, φ_an, μ_star, C_1, C, hμ, hC1, hC, hPDE, hφ0_eval, _, hEval, hOdd,
    hMain⟩ := theorem_2_2_spectral_lower_bound_analytic
      (a := 1 / 6) (α := 3) (β := 1) (σ := 1) (T := Real.pi / 2)
      (by norm_num : 1 / 2 < (1 : ℝ)) (by norm_num : (1 : ℝ) < 5 / 2)
      (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) - 3 / 2 < 1 / 2) zero_lt_one (by norm_num) (by norm_num) le_rfl
  have hγ_ne : nlsGamma (1 / 6) 3 1 ≠ 0 := by rw [nlsGamma_eq]; norm_num
  refine ⟨σ', hσ', hσσ', φ, φ_an, min μ_star (Real.pi / 6), C_1, C, lt_min hμ (by positivity),
    hC1, hC, hγ_ne, hPDE, hφ0_eval, hEval, hOdd, fun N hN ↦ ?_⟩
  have hN_main : latticeSpacing N ≤ min μ_star 1 :=
    hN.trans (min_le_min_right 1 (min_le_left _ _))
  have hμ_pi6 : latticeSpacing N ≤ Real.pi / 6 :=
    hN.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hN5 : 5 ≤ N := by
    rw [latticeSpacing_def, div_le_div_iff₀ (by positivity) (by norm_num)] at hμ_pi6
    have h6 : (6 : ℝ) ≤ (N : ℝ) + 1 := by nlinarith [Real.pi_pos]
    have h6_nat : 6 ≤ N + 1 := by exact_mod_cast h6
    omega
  obtain ⟨z, z₁, hz0, hprop, hspec, huniq⟩ := hMain N hN_main
  refine ⟨z, z₁, hz0, hprop, fun k hk3 ↦ ?_, huniq⟩
  have hsp := hspec k (by rw [hk3]; exact ⟨1, rfl⟩) (by omega) (by omega)
  have hrpow1 : (k.1 : ℝ) ^ (-1 : ℝ) = (3 : ℝ)⁻¹ := by rw [hk3]; norm_num
  have hrpow2 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hnum : (7 / (3 * Real.sqrt (2 * Real.pi))) * |(3 : ℝ)| / (k.1 : ℝ) ^ 3 =
      (7 / Real.sqrt (2 * Real.pi)) / 27 := by
    rw [hk3, show |(3 : ℝ)| = 3 by norm_num]; ring
  rw [hnum, hrpow1, hrpow2] at hsp
  simpa only [div_eq_mul_inv] using hsp

end SpectralOptimalityTheorems

end Papers.arxiv_0802_2211

end
