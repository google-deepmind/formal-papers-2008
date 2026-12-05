module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Rufty, "Uniqueness Theorems for Point
   Source Expansions: DIDACKS V", arXiv:0804.4436 (v1), https://arxiv.org/abs/0804.4436v1. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_0804_4436.ComplexUniqueness
public import Papers.arxiv_0804_4436.PlanarMultipoles

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Mixed Point-Source Expansions, Generalized Vandermonde Matrices, and Witnesses

This module formalizes the mixed point-source expansion analysis, Schur-complement matrix
reductions, unconditional nonsingularity and uniqueness theorems via Hermite interpolation,
display-formula counterexamples, and intended-domain and sharpness witnesses for Alan Rufty,
*Uniqueness Theorems for Point Source Expansions: DIDACKS V* (`arXiv:0804.4436v1`, Section 7).

## Main declarations

* `mixedPoleExpansion`, `mixedLogPoleExpansion`: mixed complex point-source expansions combining
  simple poles, second-order poles, and complex logarithmic terms.
* `laurent_coeff_mixedPoleExpansion`, `sum_eq_zero_of_mixedPoleExpansion_eq_zero`,
  `laurent_coeff_mixedLogPoleExpansion`, `sum_eq_zero_of_mixedLogPoleExpansion_eq_zero`:
  extraction of Laurent coefficients at infinity on `exteriorUnitDiskC`.
* `vandermondeG`, `diagN`, `diagX`, `ruftyU`, `ruftyC`: generalized Vandermonde, index,
  node-scaling, conjugation, and Schur-complement matrices, with invertibility and algebraic
  reductions (`isUnit_det_vandermondeG`, `isUnit_det_diagX`, `isUnit_det_ruftyU`,
  `ruftyC_eq_expanded`, `schur_reduction_mixedPole`, `mixedPoleExpansion_eq_zero_of_isUnit_ruftyC`,
  `mixedLogSimplePoleExpansion_eq_zero_of_isUnit_ruftyC`).
* `isUnit_det_ruftyC`, `mixedPoleExpansion_eq_zero_iff`, `mixedLogPoleExpansion_eq_zero_iff`:
  unconditional invertibility of `ruftyC` for distinct nonzero nodes via Hermite interpolation,
  resolving the invertibility question of Section 7 and establishing unconditional uniqueness for
  both mixed pole and mixed logarithmic-pole expansions.
* `erratum_Cmatrix3_counterexample`, `erratum_muEqn2_counterexample`: counterexamples to the
  printed display formulas in Section 7.
* `complex_and_planar_intended_domain_witness`, `sharpness_complexLog_zero_node`: intended-domain
  non-vacuity witness and zero-node sharpness witness for complex logarithmic expansions.

## Source correspondence

* Section 7, Eqs. (47), (62):
  `mixedPoleExpansion`, `mixedLogPoleExpansion`.
* Section 7, Eqs. (50), (68):
  `laurent_coeff_mixedPoleExpansion`, `sum_eq_zero_of_mixedPoleExpansion_eq_zero`,
  `laurent_coeff_mixedLogPoleExpansion`, `sum_eq_zero_of_mixedLogPoleExpansion_eq_zero`.
* Section 7, Eqs. (27), (52)–(59):
  `vandermondeG`, `diagN`, `diagX`, `ruftyU`, `ruftyC`, `isUnit_det_vandermondeG`,
  `isUnit_det_diagX`, `isUnit_det_ruftyU`, `ruftyC_eq_expanded`, `schur_reduction_mixedPole`,
  `mixedPoleExpansion_eq_zero_of_isUnit_ruftyC`.
* Section 7, Eqs. (69)–(71):
  `mixedLogSimplePoleExpansion_eq_zero_of_isUnit_ruftyC`, `erratum_muEqn2_counterexample`.
* Section 7, Eq. (61): `erratum_Cmatrix3_counterexample`.

## Formalization Notes

* In `arXiv:0804.4436v1`, Section 7, Eq. (61), the display formula for
  `\mathbf{C}_m` prints `- \mathbf{G}^{-1}\mathbf{N}\mathbf{G}^{-1}` instead of
  `- \mathbf{G}^{-1}\mathbf{N}\mathbf{G}`; `erratum_Cmatrix3_counterexample` exhibits an
  explicit counterexample on `N_k = 2`, `m = 1`, `z₀ = ![1/2, 1/3]`.
* In `arXiv:0804.4436v1`, Section 7, Eqs. (69), (70), and
  (71), the elimination for `\mu` omits the `\mathbf{X}` factor in the first
  block column (writing `\mathbf{G}\rho'` rather than `\mathbf{G}\mathbf{X}\rho'` or
  `\mathbf{G}\rho''` with `\rho''_k = z_k^2 \rho_k`) and consequently omits the outer
  `\mathbf{X}^{-1} \cdots \mathbf{X}` conjugation in Eq. (71);
  `erratum_muEqn2_counterexample` exhibits an explicit counterexample on `N_k = 2`,
  `z₀ = ![1/2, 1/3]`, `μ = ![1, 0]`.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped Topology NNReal Matrix

namespace Papers.arxiv_0804_4436

/-! ### Mixed Complex Expansions and Laurent Coefficient Extraction -/

/-- Mixed complex expansion combining simple poles and second-order poles at locations `z₀`. -/
noncomputable def mixedPoleExpansion {N_k : ℕ} (z₀ μ ν : Fin N_k → ℂ) (z : ℂ) : ℂ :=
  ∑ k, μ k * simplePoleBasis (z₀ k) z + ∑ k, ν k * higherPoleBasis 2 (z₀ k) z

@[simp]
theorem mixedPoleExpansion_apply {N_k : ℕ} (z₀ μ ν : Fin N_k → ℂ) (z : ℂ) :
    mixedPoleExpansion z₀ μ ν z =
      ∑ k, μ k * simplePoleBasis (z₀ k) z + ∑ k, ν k * higherPoleBasis 2 (z₀ k) z :=
  rfl

/-- Mixed complex expansion combining logarithmic terms, simple poles, and second-order poles at
locations `z₀`. -/
noncomputable def mixedLogPoleExpansion {N_k : ℕ} (z₀ ρ μ ν : Fin N_k → ℂ) (z : ℂ) : ℂ :=
  ∑ k, (ρ k * complexLogBasis (z₀ k) z + μ k * simplePoleBasis (z₀ k) z +
    ν k * higherPoleBasis 2 (z₀ k) z)

@[simp]
theorem mixedLogPoleExpansion_apply {N_k : ℕ} (z₀ ρ μ ν : Fin N_k → ℂ) (z : ℂ) :
    mixedLogPoleExpansion z₀ ρ μ ν z =
      ∑ k, (ρ k * complexLogBasis (z₀ k) z + μ k * simplePoleBasis (z₀ k) z +
        ν k * higherPoleBasis 2 (z₀ k) z) :=
  rfl

private lemma hasFPowerSeriesAt_ofScalars_of_hasSum'
    {g : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0} (hr : 0 < r) {C : ℝ}
    (hbound : ∀ n : ℕ, ‖c n‖ * (r : ℝ) ^ n ≤ C)
    (hsum : ∀ w : ℂ, ‖w‖ < r → HasSum (fun n : ℕ ↦ c n * w ^ n) (g w)) :
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  refine ⟨r, ⟨?_, ENNReal.coe_pos.mpr hr, fun {w} hw ↦ ?_⟩⟩
  · refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound C fun n ↦ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hbound n
  · rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr)] at hw
    simp_rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hsum w hw

private lemma laurent_coeffs_mixedLogPole_aux {N_k : ℕ} {z₀ ρ μ ν : Fin N_k → ℂ}
    (hz₀ : ∀ k, ‖z₀ k‖ < 1)
    (hsum : ∀ z : ℂ, 1 ≤ ‖z‖ → mixedLogPoleExpansion z₀ ρ μ ν z = 0) :
    (∀ n : ℕ, ∑ k, (ρ k * z₀ k ^ (n + 2) / ((n + 2 : ℕ) : ℂ) +
      μ k * z₀ k ^ (n + 1) + ν k * ((n + 1 : ℕ) : ℂ) * z₀ k ^ n) = 0) ∧
      ∑ k, (ρ k * z₀ k + μ k) = 0 := by
  let g : ℂ → ℂ := fun w ↦ ∑ k : Fin N_k,
    (ρ k * (- Complex.log (1 - z₀ k * w)) + μ k * (w / (1 - z₀ k * w)) +
      ν k * (w ^ 2 / (1 - z₀ k * w) ^ 2))
  let c : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | 1 => ∑ k : Fin N_k, (ρ k * z₀ k + μ k)
    | m + 2 => ∑ k : Fin N_k, (ρ k * z₀ k ^ (m + 2) / ((m + 2 : ℕ) : ℂ) +
        μ k * z₀ k ^ (m + 1) + ν k * ((m + 1 : ℕ) : ℂ) * z₀ k ^ m)
  let C : ℝ := ∑ k : Fin N_k, (‖ρ k‖ + ‖μ k‖ + ‖ν k‖)
  have hp : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    refine hasFPowerSeriesAt_ofScalars_of_hasSum' (r := 1 / 2) (by norm_num) (C := C) ?_ ?_
    · intro n
      have hr_le : ∀ m : ℕ, ((1 / 2 : ℝ≥0) : ℝ) ^ m ≤ 1 :=
        fun m ↦ pow_le_one₀ (by positivity) (by norm_num)
      rcases n with _ | _ | m
      · simp only [c, norm_zero, zero_mul]; exact Finset.sum_nonneg fun k _ ↦ by positivity
      · have h1 : ‖c 1‖ ≤ C := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          have hzk : ‖z₀ k‖ ≤ 1 := (hz₀ k).le
          calc ‖ρ k * z₀ k + μ k‖
              ≤ ‖ρ k‖ * ‖z₀ k‖ + ‖μ k‖ := by simpa [norm_mul] using norm_add_le (ρ k * z₀ k) (μ k)
            _ ≤ ‖ρ k‖ * 1 + ‖μ k‖ := by gcongr
            _ ≤ ‖ρ k‖ + ‖μ k‖ + ‖ν k‖ := by linarith [norm_nonneg (ν k)])
        calc ‖c 1‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ 1
            ≤ C * 1 := mul_le_mul h1 (hr_le 1) (by positivity)
              (Finset.sum_nonneg fun k _ ↦ by positivity)
          _ = C := mul_one _
      · have hnorm_c : ‖c (m + 2)‖ ≤
            ∑ k : Fin N_k, (‖ρ k‖ + ‖μ k‖ + ‖ν k‖ * ((m + 1 : ℕ) : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          have hzk : ‖z₀ k‖ ≤ 1 := (hz₀ k).le
          have h1' : ‖ρ k * z₀ k ^ (m + 2) / ((m + 2 : ℕ) : ℂ)‖ ≤ ‖ρ k‖ := by
            rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, mul_div_assoc]
            have hpow : ‖z₀ k‖ ^ (m + 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hzk
            have hden : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (m + 1)
            exact mul_le_of_le_one_right (norm_nonneg (ρ k))
              (div_le_one_of_le₀ (hpow.trans hden) (by positivity))
          have h2' : ‖μ k * z₀ k ^ (m + 1)‖ ≤ ‖μ k‖ := by
            rw [norm_mul, norm_pow]
            exact mul_le_of_le_one_right (norm_nonneg (μ k)) (pow_le_one₀ (norm_nonneg _) hzk)
          have h3' : ‖ν k * ((m + 1 : ℕ) : ℂ) * z₀ k ^ m‖ ≤ ‖ν k‖ * ((m + 1 : ℕ) : ℝ) := by
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hzk)
          have h12 := norm_add_le (ρ k * z₀ k ^ (m + 2) / ((m + 2 : ℕ) : ℂ)) (μ k * z₀ k ^ (m + 1))
          have h123 := norm_add_le
            (ρ k * z₀ k ^ (m + 2) / ((m + 2 : ℕ) : ℂ) + μ k * z₀ k ^ (m + 1))
            (ν k * ((m + 1 : ℕ) : ℂ) * z₀ k ^ m)
          linarith
        have hm_le : ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) ^ (m + 2) ≤ 1 := by
          have hch : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
            exact_mod_cast (by simpa using Nat.choose_le_two_pow (m + 1) 1)
          have hpow : (2 : ℝ) ^ (m + 1) * ((1 / 2 : ℝ≥0) : ℝ) ^ (m + 2) = 1 / 2 := by
            push_cast; rw [pow_succ (1 / 2 : ℝ) (m + 1), ← mul_assoc, ← mul_pow]; norm_num
          linarith [mul_le_mul_of_nonneg_right hch
            (pow_nonneg (NNReal.coe_nonneg (1 / 2 : ℝ≥0)) (m + 2))]
        calc ‖c (m + 2)‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ (m + 2)
            ≤ (∑ k : Fin N_k, (‖ρ k‖ + ‖μ k‖ + ‖ν k‖ * ((m + 1 : ℕ) : ℝ))) *
                ((1 / 2 : ℝ≥0) : ℝ) ^ (m + 2) :=
              mul_le_mul_of_nonneg_right hnorm_c (pow_nonneg (NNReal.coe_nonneg _) _)
          _ = ∑ k : Fin N_k, ((‖ρ k‖ + ‖μ k‖) * ((1 / 2 : ℝ≥0) : ℝ) ^ (m + 2) +
                ‖ν k‖ * (((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) ^ (m + 2))) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ ∑ k : Fin N_k, ((‖ρ k‖ + ‖μ k‖) * 1 + ‖ν k‖ * 1) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_; gcongr; exact hr_le (m + 2)
          _ = C := Finset.sum_congr rfl fun k _ ↦ by ring
    · intro w hw
      have hzw : ∀ k : Fin N_k, ‖z₀ k * w‖ < 1 := fun k ↦ by
        have hw1 : ‖w‖ < 1 := hw.trans (by norm_num)
        calc ‖z₀ k * w‖ = ‖z₀ k‖ * ‖w‖ := norm_mul _ _
          _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hz₀ k).le (norm_nonneg _)
          _ < 1 := by linarith
      have hs1 : ∀ k : Fin N_k, HasSum
          (fun n : ℕ ↦ (ρ k * (z₀ k ^ (n + 1) / ((n + 1 : ℕ) : ℂ))) * w ^ (n + 1))
          (ρ k * (- Complex.log (1 - z₀ k * w))) := fun k ↦ by
        refine ((Complex.hasSum_taylorSeries_neg_log' (hzw k)).mul_left (ρ k)).congr_fun fun n ↦ ?_
        simp only [div_eq_mul_inv, mul_pow]; push_cast; ring
      have hs2 : ∀ k : Fin N_k, HasSum (fun n : ℕ ↦ (μ k * z₀ k ^ n) * w ^ (n + 1))
          (μ k * (w / (1 - z₀ k * w))) := fun k ↦ by
        have h := (hasSum_choose_mul_geometric_of_norm_lt_one 0 (hzw k)).mul_left (μ k * w)
        rw [show μ k * w * (1 / (1 - z₀ k * w) ^ (0 + 1)) = μ k * (w / (1 - z₀ k * w)) by ring] at h
        refine h.congr_fun fun n ↦ ?_
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mul_pow, pow_succ]; ring
      have hs3 : ∀ k : Fin N_k, HasSum
          (fun n : ℕ ↦ (ν k * ((n + 1 : ℕ) : ℂ) * z₀ k ^ n) * w ^ (n + 2))
          (ν k * (w ^ 2 / (1 - z₀ k * w) ^ 2)) := fun k ↦ by
        have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 (hzw k)).mul_left (ν k * w ^ 2)
        rw [show ν k * w ^ 2 * (1 / (1 - z₀ k * w) ^ (1 + 1)) =
          ν k * (w ^ 2 / (1 - z₀ k * w) ^ 2) by ring] at h
        refine h.congr_fun fun n ↦ ?_
        simp only [Nat.choose_one_right, mul_pow, pow_add]; ring
      have hsum_split : HasSum
          (fun n : ℕ ↦
            (∑ k : Fin N_k, (ρ k * (z₀ k ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) +
              μ k * z₀ k ^ n)) * w ^ (n + 1) +
            (∑ k : Fin N_k, ν k * ((n + 1 : ℕ) : ℂ) * z₀ k ^ n) * w ^ (n + 2))
          (g w) := by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact hasSum_sum fun k _ ↦ ((hs1 k).add (hs2 k)).add (hs3 k) |>.congr_fun fun n ↦ by ring
      have hsummable1 : Summable
          (fun n : ℕ ↦ (∑ k : Fin N_k, (ρ k * (z₀ k ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) +
            μ k * z₀ k ^ n)) * w ^ (n + 1)) := by
        simp_rw [Finset.sum_mul]
        exact summable_sum fun k _ ↦ ((hs1 k).summable.add (hs2 k).summable).congr fun n ↦ by ring
      have hsummable2 : Summable
          (fun n : ℕ ↦ (∑ k : Fin N_k, ν k * ((n + 1 : ℕ) : ℂ) * z₀ k ^ n) * w ^ (n + 2)) := by
        simp_rw [Finset.sum_mul]; exact summable_sum fun k _ ↦ (hs3 k).summable
      have hshift1 : (∑' n : ℕ, (∑ k : Fin N_k, (ρ k * (z₀ k ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) +
          μ k * z₀ k ^ n)) * w ^ (n + 1)) =
          c 1 * w ^ 1 +
          ∑' m : ℕ, (∑ k : Fin N_k, (ρ k * (z₀ k ^ (m + 2) / ((m + 2 : ℕ) : ℂ)) +
            μ k * z₀ k ^ (m + 1))) * w ^ (m + 2) := by
        rw [Summable.tsum_eq_zero_add hsummable1]
        simp only [c, zero_add, Nat.cast_one, div_one, pow_one, pow_zero, mul_one]
      have hsum_c2 : HasSum (fun m : ℕ ↦ c (m + 2) * w ^ (m + 2)) (g w - c 1 * w ^ 1) := by
        have hadd := ((summable_nat_add_iff 1).mpr hsummable1).hasSum.add hsummable2.hasSum
        have hrew : g w - c 1 * w ^ 1 =
            (∑' m : ℕ, (∑ k : Fin N_k, (ρ k * (z₀ k ^ (m + 2) / ((m + 2 : ℕ) : ℂ)) +
              μ k * z₀ k ^ (m + 1))) * w ^ (m + 2)) +
            (∑' n : ℕ, (∑ k : Fin N_k, ν k * ((n + 1 : ℕ) : ℂ) * z₀ k ^ n) * w ^ (n + 2)) := by
          rw [← hsum_split.tsum_eq, Summable.tsum_add hsummable1 hsummable2, hshift1]; ring
        rw [hrew]
        refine hadd.congr_fun fun m ↦ ?_
        dsimp only [c]; simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [← hasSum_nat_add_iff' 2, Finset.sum_range_succ, Finset.sum_range_one]
      simpa [c] using hsum_c2
  have hg0 : g =ᶠ[𝓝 0] 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      fun w hw ↦ ?_
    rw [mem_ball_zero_iff] at hw
    by_cases hwz : w = 0
    · simp [g, hwz]
    · have hz_ge : 1 ≤ ‖w⁻¹‖ := by
        rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.mpr hwz)).mpr (hw.trans (by norm_num)).le
      have hrew : ∀ k : Fin N_k,
          ρ k * (- Complex.log (1 - z₀ k * w)) + μ k * (w / (1 - z₀ k * w)) +
            ν k * (w ^ 2 / (1 - z₀ k * w) ^ 2) =
          ρ k * complexLogBasis (z₀ k) w⁻¹ + μ k * simplePoleBasis (z₀ k) w⁻¹ +
            ν k * higherPoleBasis 2 (z₀ k) w⁻¹ := fun k ↦ by
        have hlt : ‖z₀ k‖ < ‖w⁻¹‖ := (hz₀ k).trans_le hz_ge
        have hzw_ne : (1 : ℂ) - z₀ k * w ≠ 0 := by
          intro h
          have h1 : ‖z₀ k * w‖ = 1 := by rw [sub_eq_zero] at h; rw [← h, norm_one]
          have h2 : ‖z₀ k * w‖ < 1 := by
            calc ‖z₀ k * w‖ = ‖z₀ k‖ * ‖w‖ := norm_mul _ _
              _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hz₀ k).le (norm_nonneg _)
              _ < 1 := by linarith [hw.trans (by norm_num : (1 / 2 : ℝ) < 1)]
          linarith
        rw [complexLogBasis_eq_neg_log_one_sub hlt (inv_ne_zero hwz),
          show z₀ k / w⁻¹ = z₀ k * w by field_simp [hwz],
          simplePoleBasis_apply, higherPoleBasis_apply,
          show w / (1 - z₀ k * w) = (w⁻¹ - z₀ k)⁻¹ by field_simp [hwz, hzw_ne],
          show w ^ 2 / (1 - z₀ k * w) ^ 2 = ((w⁻¹ - z₀ k) ^ 2)⁻¹ by field_simp [hwz, hzw_ne]]
      simp_rw [g, hrew]
      exact hsum w⁻¹ hz_ge
  have hc0 : c = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp (hp.eq_zero_of_eventually hg0)
  exact ⟨fun n ↦ by simpa [c] using congr_fun hc0 (n + 2), by simpa [c] using congr_fun hc0 1⟩

/-- Extraction of the higher-order Laurent coefficients at infinity for a mixed logarithmic and pole
expansion vanishing on `exteriorUnitDiskC`. -/
theorem laurent_coeff_mixedLogPoleExpansion {N_k : ℕ} {z₀ ρ μ ν : Fin N_k → ℂ}
    (hz₀ : ∀ k, ‖z₀ k‖ < 1)
    (hsum : ∀ z : ℂ, 1 ≤ ‖z‖ → mixedLogPoleExpansion z₀ ρ μ ν z = 0) :
    ∀ n : ℕ, ∑ k, (ρ k * z₀ k ^ (n + 2) / ((n + 2 : ℕ) : ℂ) +
      μ k * z₀ k ^ (n + 1) + ν k * ((n + 1 : ℕ) : ℂ) * z₀ k ^ n) = 0 :=
  (laurent_coeffs_mixedLogPole_aux hz₀ hsum).1

/-- Extraction of the `z⁻¹` residue coefficient at infinity for a mixed logarithmic and pole
expansion vanishing on `exteriorUnitDiskC`. -/
theorem sum_eq_zero_of_mixedLogPoleExpansion_eq_zero {N_k : ℕ} {z₀ ρ μ ν : Fin N_k → ℂ}
    (hz₀ : ∀ k, ‖z₀ k‖ < 1)
    (hsum : ∀ z : ℂ, 1 ≤ ‖z‖ → mixedLogPoleExpansion z₀ ρ μ ν z = 0) :
    ∑ k, (ρ k * z₀ k + μ k) = 0 :=
  (laurent_coeffs_mixedLogPole_aux hz₀ hsum).2

/-- Extraction of the higher-order Laurent coefficients at infinity for a mixed simple and
second-order pole expansion vanishing on `exteriorUnitDiskC`. -/
theorem laurent_coeff_mixedPoleExpansion {N_k : ℕ} {z₀ μ ν : Fin N_k → ℂ}
    (hz₀ : ∀ k, ‖z₀ k‖ < 1)
    (hsum : ∀ z : ℂ, 1 ≤ ‖z‖ → mixedPoleExpansion z₀ μ ν z = 0) :
    ∀ n : ℕ, ∑ k, μ k * z₀ k ^ (n + 1) + ∑ k, ν k * ((n + 1 : ℕ) : ℂ) * z₀ k ^ n = 0 := fun n ↦ by
  have hlog : ∀ z : ℂ, 1 ≤ ‖z‖ → mixedLogPoleExpansion z₀ 0 μ ν z = 0 := fun z hz ↦ by
    simpa [mixedLogPoleExpansion_apply, mixedPoleExpansion_apply, Finset.sum_add_distrib] using
      hsum z hz
  simpa [Finset.sum_add_distrib] using laurent_coeff_mixedLogPoleExpansion hz₀ hlog n

/-- Extraction of the `z⁻¹` residue coefficient at infinity for a mixed simple and second-order
pole expansion vanishing on `exteriorUnitDiskC`. -/
theorem sum_eq_zero_of_mixedPoleExpansion_eq_zero {N_k : ℕ} {z₀ μ ν : Fin N_k → ℂ}
    (hz₀ : ∀ k, ‖z₀ k‖ < 1)
    (hsum : ∀ z : ℂ, 1 ≤ ‖z‖ → mixedPoleExpansion z₀ μ ν z = 0) :
    ∑ k, μ k = 0 := by
  have hlog : ∀ z : ℂ, 1 ≤ ‖z‖ → mixedLogPoleExpansion z₀ 0 μ ν z = 0 := fun z hz ↦ by
    simpa [mixedLogPoleExpansion_apply, mixedPoleExpansion_apply, Finset.sum_add_distrib] using
      hsum z hz
  simpa using sum_eq_zero_of_mixedLogPoleExpansion_eq_zero hz₀ hlog

/-! ### Generalized Vandermonde Matrices and Schur-Complement Reductions -/

/-- Transposed Vandermonde matrix `G` with `(j, k)` entry `z₀ k ^ (j : ℕ)`. -/
def vandermondeG {N_k : ℕ} (z₀ : Fin N_k → ℂ) : Matrix (Fin N_k) (Fin N_k) ℂ :=
  (Matrix.vandermonde z₀)ᵀ

@[simp]
theorem vandermondeG_apply {N_k : ℕ} (z₀ : Fin N_k → ℂ) (j k : Fin N_k) :
    vandermondeG z₀ j k = z₀ k ^ (j : ℕ) :=
  rfl

/-- Diagonal index matrix `N = diag(1, 2, ..., N_k)`. -/
def diagN (N_k : ℕ) : Matrix (Fin N_k) (Fin N_k) ℂ :=
  Matrix.diagonal fun j : Fin N_k ↦ ((j : ℕ) + 1 : ℂ)

@[simp]
theorem diagN_apply (N_k : ℕ) (j k : Fin N_k) :
    diagN N_k j k = if j = k then ((j : ℕ) + 1 : ℂ) else 0 :=
  Matrix.diagonal_apply _ j k

/-- Diagonal node matrix `X = diag(z₀ 0, ..., z₀ (N_k - 1))`. -/
def diagX {N_k : ℕ} (z₀ : Fin N_k → ℂ) : Matrix (Fin N_k) (Fin N_k) ℂ :=
  Matrix.diagonal z₀

@[simp]
theorem diagX_apply {N_k : ℕ} (z₀ : Fin N_k → ℂ) (j k : Fin N_k) :
    diagX z₀ j k = if j = k then z₀ j else 0 :=
  Matrix.diagonal_apply z₀ j k

/-- Conjugation matrix `U = G * X ^ N_k * G⁻¹`. -/
noncomputable def ruftyU {N_k : ℕ} (z₀ : Fin N_k → ℂ) : Matrix (Fin N_k) (Fin N_k) ℂ :=
  vandermondeG z₀ * (diagX z₀) ^ N_k * (vandermondeG z₀)⁻¹

/-- Schur-complement matrix `C = N_k • I - N + U⁻¹ * N * U`. -/
noncomputable def ruftyC {N_k : ℕ} (z₀ : Fin N_k → ℂ) : Matrix (Fin N_k) (Fin N_k) ℂ :=
  (N_k : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ) - diagN N_k +
    (ruftyU z₀)⁻¹ * diagN N_k * ruftyU z₀

/-- Invertibility of `vandermondeG z₀` for injective nodes `z₀ : Fin N_k → ℂ`. -/
theorem isUnit_det_vandermondeG {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_inj : Function.Injective z₀) :
    IsUnit (vandermondeG z₀).det := by
  rw [vandermondeG, Matrix.det_transpose, Matrix.det_vandermonde]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hz₀_inj.ne (Finset.mem_Ioi.mp hj).ne'))

/-- Invertibility of `diagX z₀` for nonzero nodes `∀ k, z₀ k ≠ 0`. -/
theorem isUnit_det_diagX {N_k : ℕ} {z₀ : Fin N_k → ℂ} (hz₀_ne : ∀ k, z₀ k ≠ 0) :
    IsUnit (diagX z₀).det := by
  rw [diagX, Matrix.det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hz₀_ne k)

/-- Invertibility of `ruftyU z₀` for injective nonzero nodes `z₀ : Fin N_k → ℂ`. -/
theorem isUnit_det_ruftyU {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_inj : Function.Injective z₀) (hz₀_ne : ∀ k, z₀ k ≠ 0) :
    IsUnit (ruftyU z₀).det := by
  have hG := isUnit_det_vandermondeG hz₀_inj
  have hX := isUnit_det_diagX hz₀_ne
  rw [ruftyU, Matrix.det_mul, Matrix.det_mul, Matrix.det_pow, Matrix.det_nonsing_inv]
  exact (hG.mul (hX.pow N_k)).mul hG.ringInverse

private lemma inv_ruftyU_eq {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_inj : Function.Injective z₀) (hz₀_ne : ∀ k, z₀ k ≠ 0) :
    (ruftyU z₀)⁻¹ = vandermondeG z₀ * (diagX z₀)⁻¹ ^ N_k * (vandermondeG z₀)⁻¹ := by
  have hG := isUnit_det_vandermondeG hz₀_inj
  have hX := isUnit_det_diagX hz₀_ne
  have hcomm : Commute (diagX z₀) (diagX z₀)⁻¹ := by
    rw [Commute, SemiconjBy, Matrix.mul_nonsing_inv _ hX, Matrix.nonsing_inv_mul _ hX]
  have hpow : (diagX z₀) ^ N_k * (diagX z₀)⁻¹ ^ N_k = 1 := by
    rw [← hcomm.mul_pow, Matrix.mul_nonsing_inv _ hX, one_pow]
  refine Matrix.inv_eq_right_inv ?_
  simp only [ruftyU, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hG, ← Matrix.mul_assoc ((diagX z₀) ^ N_k),
    hpow, Matrix.one_mul, Matrix.mul_nonsing_inv _ hG]

/-- Expanded Vandermonde-diagonal formula for `ruftyC z₀`. -/
theorem ruftyC_eq_expanded {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_inj : Function.Injective z₀) (hz₀_ne : ∀ k, z₀ k ≠ 0) :
    ruftyC z₀ = (N_k : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ) - diagN N_k +
      vandermondeG z₀ * (diagX z₀)⁻¹ ^ N_k * (vandermondeG z₀)⁻¹ * diagN N_k *
        vandermondeG z₀ * (diagX z₀) ^ N_k * (vandermondeG z₀)⁻¹ := by
  rw [ruftyC, inv_ruftyU_eq hz₀_inj hz₀_ne, ruftyU]
  simp only [Matrix.mul_assoc]

private lemma diagX_pow_mulVec {N_k : ℕ} (z₀ v : Fin N_k → ℂ) (m : ℕ) (k : Fin N_k) :
    ((diagX z₀) ^ m *ᵥ v) k = z₀ k ^ m * v k := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change (Matrix.diagonal z₀ *ᵥ ((diagX z₀) ^ m *ᵥ v)) k = _
    rw [Matrix.mulVec_diagonal, ih, pow_succ']
    ring

private lemma vandermondeG_mul_diagX_pow_mulVec {N_k : ℕ} (z₀ v : Fin N_k → ℂ)
    (m : ℕ) (j : Fin N_k) :
    ((vandermondeG z₀ * (diagX z₀) ^ m) *ᵥ v) j = ∑ k, v k * z₀ k ^ (m + (j : ℕ)) := by
  rw [← Matrix.mulVec_mulVec]
  change (vandermondeG z₀ j) ⬝ᵥ ((diagX z₀) ^ m *ᵥ v) = _
  simp only [dotProduct, vandermondeG_apply, diagX_pow_mulVec]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring

private lemma diagN_mul_vandermondeG_mulVec {N_k : ℕ} (z₀ v : Fin N_k → ℂ) (j : Fin N_k) :
    ((diagN N_k * vandermondeG z₀) *ᵥ v) j =
      ∑ k, v k * (((j : ℕ) + 1 : ℕ) : ℂ) * z₀ k ^ (j : ℕ) := by
  rw [← Matrix.mulVec_mulVec, diagN, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, vandermondeG_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

private lemma diagN_add_mul_vandermondeG_mul_diagX_pow_mulVec {N_k : ℕ}
    (z₀ v : Fin N_k → ℂ) (m : ℕ) (j : Fin N_k) :
    (((diagN N_k + (m : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *
        vandermondeG z₀ * (diagX z₀) ^ m) *ᵥ v) j =
      ∑ k, v k * ((m + (j : ℕ) + 1 : ℕ) : ℂ) * z₀ k ^ (m + (j : ℕ)) := by
  simp_rw [← Matrix.mulVec_mulVec]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, diagN, Matrix.mulVec_diagonal, Matrix.mulVec_mulVec,
    vandermondeG_mul_diagX_pow_mulVec, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring

private lemma block_system_iff_forall_fin_two_mul {N_k : ℕ} (z₀ μ ν : Fin N_k → ℂ) :
    (∀ n : Fin (2 * N_k),
      ∑ k, μ k * z₀ k ^ ((n : ℕ) + 1) +
        ∑ k, ν k * (((n : ℕ) + 1 : ℕ) : ℂ) * z₀ k ^ (n : ℕ) = 0) ↔
      ((vandermondeG z₀ * diagX z₀) *ᵥ μ + (diagN N_k * vandermondeG z₀) *ᵥ ν = 0) ∧
      ((vandermondeG z₀ * (diagX z₀) ^ (N_k + 1)) *ᵥ μ +
        ((diagN N_k + (N_k : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *
          vandermondeG z₀ * (diagX z₀) ^ N_k) *ᵥ ν = 0) := by
  constructor
  · intro h
    refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
    · rw [Pi.add_apply, ← pow_one (diagX z₀), vandermondeG_mul_diagX_pow_mulVec,
        diagN_mul_vandermondeG_mulVec]
      simpa [add_comm] using h ⟨j, by omega⟩
    · rw [Pi.add_apply, vandermondeG_mul_diagX_pow_mulVec,
        diagN_add_mul_vandermondeG_mul_diagX_pow_mulVec]
      simpa [add_assoc, add_comm 1 (j : ℕ)] using h ⟨N_k + j, by omega⟩
  · rintro ⟨hA, hB⟩ n
    rcases lt_or_ge (n : ℕ) N_k with hn | hn
    · have hj := congr_fun hA ⟨n, hn⟩
      rw [Pi.add_apply, ← pow_one (diagX z₀), vandermondeG_mul_diagX_pow_mulVec,
        diagN_mul_vandermondeG_mulVec] at hj
      simpa [add_comm] using hj
    · have hj := congr_fun hB ⟨n - N_k, by omega⟩
      have h1 : ((vandermondeG z₀ * (diagX z₀) ^ (N_k + 1)) *ᵥ μ) ⟨n - N_k, by omega⟩ =
          ∑ k, μ k * z₀ k ^ ((n : ℕ) + 1) := by
        rw [vandermondeG_mul_diagX_pow_mulVec, show N_k + 1 + (n - N_k) = (n : ℕ) + 1 by omega]
      rw [Pi.add_apply, h1, diagN_add_mul_vandermondeG_mul_diagX_pow_mulVec] at hj
      simpa [Nat.add_sub_cancel' hn, add_assoc] using hj

private lemma inv_mulVec_cancel' {N_k : ℕ} (A : Matrix (Fin N_k) (Fin N_k) ℂ)
    (hA : IsUnit A.det) (v : Fin N_k → ℂ) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]

private lemma mulVec_eq_zero_iff_of_isUnit_det {N_k : ℕ} (A : Matrix (Fin N_k) (Fin N_k) ℂ)
    (hA : IsUnit A.det) (v : Fin N_k → ℂ) : A *ᵥ v = 0 ↔ v = 0 :=
  ⟨fun hv ↦ by rw [← inv_mulVec_cancel' A hA v, hv, Matrix.mulVec_zero],
    fun hv ↦ by simp [hv]⟩

private lemma ruftyU_inv_conj_mulVec {N_k : ℕ} (z₀ : Fin N_k → ℂ)
    (hU : IsUnit (ruftyU z₀).det) (c : ℂ) (w : Fin N_k → ℂ) :
    (ruftyU z₀)⁻¹ *ᵥ
      ((diagN N_k + c • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *ᵥ (ruftyU z₀ *ᵥ w)) =
      c • w + ((ruftyU z₀)⁻¹ * diagN N_k * ruftyU z₀) *ᵥ w := by
  calc (ruftyU z₀)⁻¹ *ᵥ
        ((diagN N_k + c • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *ᵥ (ruftyU z₀ *ᵥ w))
      = ((ruftyU z₀)⁻¹ * (diagN N_k + c • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *
          ruftyU z₀) *ᵥ w := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (c • (1 : Matrix (Fin N_k) (Fin N_k) ℂ) +
          (ruftyU z₀)⁻¹ * diagN N_k * ruftyU z₀) *ᵥ w := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.nonsing_inv_mul _ hU, add_comm]
    _ = c • w + ((ruftyU z₀)⁻¹ * diagN N_k * ruftyU z₀) *ᵥ w := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Schur-complement equivalence for the `2 * N_k` linear equations of a mixed simple and
second-order pole expansion. -/
theorem schur_reduction_mixedPole {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_inj : Function.Injective z₀) (hz₀_ne : ∀ k, z₀ k ≠ 0) (μ ν : Fin N_k → ℂ) :
    (∀ n : Fin (2 * N_k),
      ∑ k, μ k * z₀ k ^ ((n : ℕ) + 1) +
        ∑ k, ν k * (((n : ℕ) + 1 : ℕ) : ℂ) * z₀ k ^ (n : ℕ) = 0) ↔
      μ = -((diagX z₀)⁻¹ *ᵥ ((vandermondeG z₀)⁻¹ *ᵥ
        (diagN N_k *ᵥ (vandermondeG z₀ *ᵥ ν)))) ∧
      ruftyC z₀ *ᵥ (vandermondeG z₀ *ᵥ ν) = 0 := by
  rw [block_system_iff_forall_fin_two_mul]
  have hG := isUnit_det_vandermondeG hz₀_inj
  have hX := isUnit_det_diagX hz₀_ne
  have hU := isUnit_det_ruftyU hz₀_inj hz₀_ne
  have hGX : IsUnit (vandermondeG z₀ * diagX z₀).det := by rw [Matrix.det_mul]; exact hG.mul hX
  have h1_iff : (vandermondeG z₀ * diagX z₀) *ᵥ μ + (diagN N_k * vandermondeG z₀) *ᵥ ν = 0 ↔
      μ = -((diagX z₀)⁻¹ *ᵥ ((vandermondeG z₀)⁻¹ *ᵥ
        (diagN N_k *ᵥ (vandermondeG z₀ *ᵥ ν)))) := by
    constructor
    · intro h
      have h' : (vandermondeG z₀ * diagX z₀) *ᵥ μ = -((diagN N_k * vandermondeG z₀) *ᵥ ν) :=
        eq_neg_of_add_eq_zero_left h
      have hinv := congrArg (fun v ↦ (vandermondeG z₀ * diagX z₀)⁻¹ *ᵥ v) h'
      rw [inv_mulVec_cancel' _ hGX μ, Matrix.mulVec_neg, Matrix.mul_inv_rev] at hinv
      rw [hinv]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · rintro rfl
      rw [Matrix.mulVec_neg]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ hX,
        Matrix.mul_nonsing_inv_cancel_left _ _ hG, neg_add_cancel]
  rw [h1_iff]
  refine and_congr_right fun hμ ↦ ?_
  subst hμ
  let w : Fin N_k → ℂ := vandermondeG z₀ *ᵥ ν
  have hstep1 : (vandermondeG z₀ * (diagX z₀) ^ (N_k + 1)) *ᵥ
      (-((diagX z₀)⁻¹ *ᵥ ((vandermondeG z₀)⁻¹ *ᵥ (diagN N_k *ᵥ w)))) =
      -(ruftyU z₀ *ᵥ (diagN N_k *ᵥ w)) := by
    rw [Matrix.mulVec_neg]
    congr 1
    simp only [ruftyU, pow_succ, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hX]
  have hstep2 : ((diagN N_k + (N_k : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *
      vandermondeG z₀ * (diagX z₀) ^ N_k) *ᵥ ν =
      (diagN N_k + (N_k : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *ᵥ (ruftyU z₀ *ᵥ w) := by
    simp only [ruftyU, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]
  rw [hstep1, hstep2, ← mulVec_eq_zero_iff_of_isUnit_det (ruftyU z₀)⁻¹ (by
    rw [Matrix.det_nonsing_inv]; exact hU.ringInverse)]
  have hC : (ruftyU z₀)⁻¹ *ᵥ (-(ruftyU z₀ *ᵥ (diagN N_k *ᵥ w)) +
      (diagN N_k + (N_k : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *ᵥ (ruftyU z₀ *ᵥ w)) =
      ruftyC z₀ *ᵥ w := by
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, inv_mulVec_cancel' _ hU,
      ruftyU_inv_conj_mulVec z₀ hU (N_k : ℂ) w]
    simp only [ruftyC, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  rw [hC]

/-- Conditional uniqueness of mixed simple and second-order pole expansions on
`exteriorUnitDiskC` assuming `IsUnit (ruftyC z₀).det`. -/
theorem mixedPoleExpansion_eq_zero_of_isUnit_ruftyC {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_pos : ∀ k, 0 < ‖z₀ k‖) (hz₀_lt : ∀ k, ‖z₀ k‖ < 1)
    (hz₀_inj : Function.Injective z₀) (hC : IsUnit (ruftyC z₀).det)
    (μ ν : Fin N_k → ℂ)
    (hsum : ∀ z : ℂ, 1 ≤ ‖z‖ → mixedPoleExpansion z₀ μ ν z = 0) :
    ∀ k, μ k = 0 ∧ ν k = 0 := by
  have hz₀_ne : ∀ k, z₀ k ≠ 0 := fun k ↦ norm_pos_iff.mp (hz₀_pos k)
  have hlaurent := laurent_coeff_mixedPoleExpansion hz₀_lt hsum
  obtain ⟨hμ, hν⟩ := (schur_reduction_mixedPole hz₀_inj hz₀_ne μ ν).mp
    fun n ↦ hlaurent (n : ℕ)
  have hGw0 : vandermondeG z₀ *ᵥ ν = 0 :=
    (mulVec_eq_zero_iff_of_isUnit_det (ruftyC z₀) hC _).mp hν
  have hν0 : ν = 0 :=
    (mulVec_eq_zero_iff_of_isUnit_det (vandermondeG z₀) (isUnit_det_vandermondeG hz₀_inj) _).mp
      hGw0
  have hμ0 : μ = 0 := by simp [hμ, hν0]
  exact fun k ↦ ⟨congr_fun hμ0 k, congr_fun hν0 k⟩

/-- Conditional uniqueness of mixed logarithmic and simple-pole expansions on `exteriorUnitDiskC`
assuming `IsUnit (ruftyC z₀).det`. -/
theorem mixedLogSimplePoleExpansion_eq_zero_of_isUnit_ruftyC {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_pos : ∀ k, 0 < ‖z₀ k‖) (hz₀_lt : ∀ k, ‖z₀ k‖ < 1)
    (hz₀_inj : Function.Injective z₀) (hC : IsUnit (ruftyC z₀).det)
    (ρ μ : Fin N_k → ℂ)
    (hsum : ∀ z : ℂ, 1 ≤ ‖z‖ → mixedLogPoleExpansion z₀ ρ μ 0 z = 0) :
    ∀ k, ρ k = 0 ∧ μ k = 0 := by
  have hz₀_ne : ∀ k, z₀ k ≠ 0 := fun k ↦ norm_pos_iff.mp (hz₀_pos k)
  have hlaurent := laurent_coeff_mixedLogPoleExpansion hz₀_lt hsum
  let ρ'' : Fin N_k → ℂ := fun k ↦ z₀ k ^ 2 * ρ k
  have hG := isUnit_det_vandermondeG hz₀_inj
  have hX := isUnit_det_diagX hz₀_ne
  have hU := isUnit_det_ruftyU hz₀_inj hz₀_ne
  let w : Fin N_k → ℂ := (vandermondeG z₀ * diagX z₀) *ᵥ μ
  have hmul_eq : ∀ (m : ℕ) (j : Fin N_k),
      ((vandermondeG z₀ * (diagX z₀) ^ m) *ᵥ ρ'') j +
      (((diagN N_k + ((m + 1 : ℕ) : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *
        vandermondeG z₀ * (diagX z₀) ^ (m + 1)) *ᵥ μ) j = 0 := by
    intro m j
    have hj := hlaurent (m + (j : ℕ))
    have hden : ((m + (j : ℕ) + 2 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (m + (j : ℕ) + 1)
    have hmul := congrArg (fun x : ℂ ↦ ((m + (j : ℕ) + 2 : ℕ) : ℂ) * x) hj
    rw [mul_zero, Finset.mul_sum] at hmul
    have h1 : ((vandermondeG z₀ * (diagX z₀) ^ m) *ᵥ ρ'') j =
        ∑ k, ρ k * z₀ k ^ (m + (j : ℕ) + 2) := by
      rw [vandermondeG_mul_diagX_pow_mulVec]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [ρ'', pow_add]; ring
    have h2 : (((diagN N_k + ((m + 1 : ℕ) : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *
        vandermondeG z₀ * (diagX z₀) ^ (m + 1)) *ᵥ μ) j =
        ((m + (j : ℕ) + 2 : ℕ) : ℂ) * ∑ k, μ k * z₀ k ^ (m + (j : ℕ) + 1) := by
      rw [diagN_add_mul_vandermondeG_mul_diagX_pow_mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← hmul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.zero_apply, zero_mul, add_zero, mul_add]
    congr 1
    field_simp [hden]
  have heq1 : vandermondeG z₀ *ᵥ ρ'' =
      -((diagN N_k + (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *ᵥ w) := by
    rw [eq_neg_iff_add_eq_zero]
    ext j
    have hj := hmul_eq 0 j
    simpa only [w, Pi.add_apply, Pi.zero_apply, pow_zero, Matrix.mul_one, pow_one, zero_add,
      Nat.cast_one, one_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hj
  have hρ'' : ρ'' = -((vandermondeG z₀)⁻¹ *ᵥ
      ((diagN N_k + (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *ᵥ w)) := by
    have hinv := congrArg (fun v ↦ (vandermondeG z₀)⁻¹ *ᵥ v) heq1
    rwa [inv_mulVec_cancel' (vandermondeG z₀) hG ρ'', Matrix.mulVec_neg] at hinv
  have hU_w : (vandermondeG z₀ * (diagX z₀) ^ (N_k + 1)) *ᵥ μ = ruftyU z₀ *ᵥ w := by
    simp only [w, ruftyU, pow_succ, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hG]
  have heq2 : (vandermondeG z₀ * (diagX z₀) ^ N_k) *ᵥ ρ'' +
      (diagN N_k + ((N_k + 1 : ℕ) : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *ᵥ
        (ruftyU z₀ *ᵥ w) = 0 := by
    rw [← hU_w]
    ext j
    have hj := hmul_eq N_k j
    simp only [Pi.add_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] at hj ⊢
    exact hj
  have hCw : ruftyC z₀ *ᵥ w = 0 := by
    have hU_mul : (vandermondeG z₀ * (diagX z₀) ^ N_k) *ᵥ
        ((vandermondeG z₀)⁻¹ *ᵥ ((diagN N_k + (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *ᵥ w)) =
        ruftyU z₀ *ᵥ ((diagN N_k + (1 : Matrix (Fin N_k) (Fin N_k) ℂ)) *ᵥ w) := by
      rw [Matrix.mulVec_mulVec]; rfl
    rw [hρ'', Matrix.mulVec_neg, hU_mul] at heq2
    have hinv := congrArg (fun v ↦ (ruftyU z₀)⁻¹ *ᵥ v) heq2
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_neg, inv_mulVec_cancel' _ hU,
      ruftyU_inv_conj_mulVec z₀ hU ((N_k + 1 : ℕ) : ℂ) w,
      Matrix.add_mulVec, Matrix.one_mulVec] at hinv
    push_cast at hinv
    rw [add_smul, one_smul] at hinv
    simp only [ruftyC, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    linear_combination hinv
  have hw0 : w = 0 := (mulVec_eq_zero_iff_of_isUnit_det (ruftyC z₀) hC w).mp hCw
  have hXμ0 : diagX z₀ *ᵥ μ = 0 :=
    (mulVec_eq_zero_iff_of_isUnit_det (vandermondeG z₀) hG _).mp
      (by simpa [w, Matrix.mulVec_mulVec] using hw0)
  have hμ0 : μ = 0 := (mulVec_eq_zero_iff_of_isUnit_det (diagX z₀) hX μ).mp hXμ0
  have hρ''0 : ρ'' = 0 := by simp [hρ'', hw0]
  intro k
  have hk := congr_fun hρ''0 k
  simp only [ρ'', Pi.zero_apply, mul_eq_zero, sq_eq_zero_iff] at hk
  exact ⟨hk.resolve_left (hz₀_ne k), congr_fun hμ0 k⟩

/-! ### Unconditional Nonsingularity of `ruftyC` via Hermite Interpolation -/

private lemma eval_eq_zero_of_dvd {P : Polynomial ℂ} {a : ℂ}
    (h : Polynomial.X - Polynomial.C a ∣ P) : P.eval a = 0 := by obtain ⟨Q, rfl⟩ := h; simp

private lemma eval_derivative_eq_zero_of_sq_dvd {P : Polynomial ℂ} {a : ℂ}
    (h : (Polynomial.X - Polynomial.C a) ^ 2 ∣ P) : P.derivative.eval a = 0 := by
  obtain ⟨Q, rfl⟩ := h; simp [pow_two, mul_assoc]

private lemma eval_derivative_derivative_eq_zero_of_cube_dvd {P : Polynomial ℂ} {a : ℂ}
    (h : (Polynomial.X - Polynomial.C a) ^ 3 ∣ P) : P.derivative.derivative.eval a = 0 := by
  obtain ⟨Q, rfl⟩ := h; simp [pow_succ, mul_assoc]

private noncomputable def hermiteEval {N_k : ℕ} (z₀ ρ μ ν : Fin N_k → ℂ)
    (P : Polynomial ℂ) : ℂ :=
  ∑ k, (ρ k * P.eval (z₀ k) + μ k * P.derivative.eval (z₀ k) +
    ν k * P.derivative.derivative.eval (z₀ k))

private lemma hermiteEval_smul {N_k : ℕ} (z₀ ρ μ ν : Fin N_k → ℂ)
    (a : ℂ) (P : Polynomial ℂ) :
    hermiteEval z₀ ρ μ ν (Polynomial.C a * P) = a * hermiteEval z₀ ρ μ ν P := by
  simp only [hermiteEval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_C_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hermiteEval_sum {N_k : ℕ} (z₀ ρ μ ν : Fin N_k → ℂ)
    (s : Finset ℕ) (f : ℕ → Polynomial ℂ) :
    hermiteEval z₀ ρ μ ν (∑ i ∈ s, f i) = ∑ i ∈ s, hermiteEval z₀ ρ μ ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermiteEval]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [hermiteEval, Polynomial.eval_add, Polynomial.derivative_add, mul_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

private noncomputable def hermiteAnnihilator {N_k : ℕ} (z₀ : Fin N_k → ℂ) (k₀ : Fin N_k) :
    Polynomial ℂ :=
  ∏ j ∈ Finset.univ.erase k₀, (Polynomial.X - Polynomial.C (z₀ j))

private lemma hermiteAnnihilator_dvd {N_k : ℕ} (z₀ : Fin N_k → ℂ) {k k₀ : Fin N_k}
    (hk : k ≠ k₀) : Polynomial.X - Polynomial.C (z₀ k) ∣ hermiteAnnihilator z₀ k₀ :=
  Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)

private lemma hermiteAnnihilator_eval_ne_zero {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_inj : Function.Injective z₀) (k₀ : Fin N_k) :
    (hermiteAnnihilator z₀ k₀).eval (z₀ k₀) ≠ 0 := by
  rw [hermiteAnnihilator, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr (hz₀_inj.ne (Finset.mem_erase.mp hj).1.symm)

private lemma hermiteEval_single_of_dvd {N_k : ℕ} (z₀ ρ μ ν : Fin N_k → ℂ) (k₀ : Fin N_k)
    (P : Polynomial ℂ) (h0 : ∀ k ≠ k₀, P.eval (z₀ k) = 0)
    (h1 : ∀ k ≠ k₀, P.derivative.eval (z₀ k) = 0)
    (h2 : ∀ k ≠ k₀, ν k * P.derivative.derivative.eval (z₀ k) = 0) :
    hermiteEval z₀ ρ μ ν P =
      ρ k₀ * P.eval (z₀ k₀) + μ k₀ * P.derivative.eval (z₀ k₀) +
        ν k₀ * P.derivative.derivative.eval (z₀ k₀) :=
  Finset.sum_eq_single k₀
    (fun k _ hk ↦ by rw [h0 k hk, h1 k hk, h2 k hk]; simp)
    (fun h ↦ False.elim (h (Finset.mem_univ k₀)))

private lemma isUnit_det_of_mulVec_eq_zero {N_k : ℕ} (A : Matrix (Fin N_k) (Fin N_k) ℂ)
    (h : ∀ w : Fin N_k → ℂ, A *ᵥ w = 0 → w = 0) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp <| Matrix.mulVec_injective_iff_isUnit.mp fun u v huv ↦
    sub_eq_zero.mp (h (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))

/-- Unconditional invertibility of `ruftyC z₀` for any injective configuration of nonzero complex
nodes `z₀ : Fin N_k → ℂ`, proved via Hermite interpolation polynomials. -/
theorem isUnit_det_ruftyC {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_inj : Function.Injective z₀) (hz₀_ne : ∀ k, z₀ k ≠ 0) :
    IsUnit (ruftyC z₀).det := by
  refine isUnit_det_of_mulVec_eq_zero (ruftyC z₀) fun w hw ↦ ?_
  rcases Nat.eq_zero_or_pos N_k with rfl | hN_pos
  · exact funext fun k ↦ k.elim0
  have hG := isUnit_det_vandermondeG hz₀_inj
  let ν : Fin N_k → ℂ := (vandermondeG z₀)⁻¹ *ᵥ w
  have hw_eq : w = vandermondeG z₀ *ᵥ ν := by
    simp only [ν, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  let μ : Fin N_k → ℂ := -((diagX z₀)⁻¹ *ᵥ ((vandermondeG z₀)⁻¹ *ᵥ
    (diagN N_k *ᵥ (vandermondeG z₀ *ᵥ ν))))
  have heq : ∀ n : Fin (2 * N_k),
      ∑ k, μ k * z₀ k ^ ((n : ℕ) + 1) +
        ∑ k, ν k * (((n : ℕ) + 1 : ℕ) : ℂ) * z₀ k ^ (n : ℕ) = 0 :=
    (schur_reduction_mixedPole hz₀_inj hz₀_ne μ ν).mpr ⟨rfl, hw_eq ▸ hw⟩
  have hL_monomial : ∀ n : ℕ, n < 2 * N_k →
      hermiteEval z₀ μ ν 0 (Polynomial.X ^ (n + 1)) = 0 := fun n hn ↦ by
    simp only [hermiteEval, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
      Polynomial.eval_mul, Finset.sum_add_distrib]
    simpa [mul_comm, mul_left_comm, mul_assoc] using heq ⟨n, hn⟩
  have hL_mul_X : ∀ Q : Polynomial ℂ, Q.natDegree < 2 * N_k →
      hermiteEval z₀ μ ν 0 (Polynomial.X * Q) = 0 := fun Q hQdeg ↦ by
    rw [Q.as_sum_range' (2 * N_k) hQdeg, Finset.mul_sum, hermiteEval_sum]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial,
      show Polynomial.X * (Polynomial.C (Q.coeff n) * Polynomial.X ^ n) =
        Polynomial.C (Q.coeff n) * Polynomial.X ^ (n + 1) by rw [pow_succ']; ring,
      hermiteEval_smul, hL_monomial n (Finset.mem_range.mp hn), mul_zero]
  have hν0 : ∀ k₀ : Fin N_k, ν k₀ = 0 := by
    intro k₀
    let R := hermiteAnnihilator z₀ k₀
    let Q : Polynomial ℂ := (Polynomial.X - Polynomial.C (z₀ k₀)) * R ^ 2
    have hRdeg : R.natDegree ≤ N_k - 1 :=
      (Polynomial.natDegree_prod_le _ _).trans
        (by simp [Finset.card_erase_of_mem (Finset.mem_univ k₀)])
    have hQdeg : Q.natDegree < 2 * N_k := by
      have h1 : (Polynomial.X - Polynomial.C (z₀ k₀)).natDegree ≤ 1 := by simp
      have h2 : (R ^ 2).natDegree ≤ 2 * (N_k - 1) :=
        (Polynomial.natDegree_pow_le).trans (by omega)
      calc Q.natDegree
          ≤ (Polynomial.X - Polynomial.C (z₀ k₀)).natDegree + (R ^ 2).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + 2 * (N_k - 1) := add_le_add h1 h2
        _ < 2 * N_k := by omega
    have hdvd2 : ∀ k ≠ k₀, (Polynomial.X - Polynomial.C (z₀ k)) ^ 2 ∣ Polynomial.X * Q :=
      fun k hk ↦ dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hermiteAnnihilator_dvd z₀ hk) 2) _) _
    have hLP := hL_mul_X Q hQdeg
    rw [hermiteEval_single_of_dvd z₀ μ ν 0 k₀ (Polynomial.X * Q)
      (fun k hk ↦ eval_eq_zero_of_dvd (dvd_trans (dvd_pow_self _ (by norm_num)) (hdvd2 k hk)))
      (fun k hk ↦ eval_derivative_eq_zero_of_sq_dvd (hdvd2 k hk))
      (fun k _ ↦ by simp)] at hLP
    have hev_k0 : (Polynomial.X * Q).eval (z₀ k₀) = 0 := by simp [Q]
    have hdev_k0 : (Polynomial.X * Q).derivative.eval (z₀ k₀) =
        z₀ k₀ * (R.eval (z₀ k₀)) ^ 2 := by
      rw [show Polynomial.X * Q = (Polynomial.X - Polynomial.C (z₀ k₀)) * (Polynomial.X * R ^ 2) by
        simp only [Q]; ring]
      simp [Polynomial.eval_mul, Polynomial.eval_pow]
    rw [hev_k0, hdev_k0] at hLP
    simp only [Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero] at hLP
    exact (mul_eq_zero.mp hLP).resolve_right
      (mul_ne_zero (hz₀_ne k₀) (pow_ne_zero 2 (hermiteAnnihilator_eval_ne_zero hz₀_inj k₀)))
  have hν_vec : ν = 0 := funext hν0
  rw [hw_eq, hν_vec, Matrix.mulVec_zero]

/-! ### Unconditional Uniqueness Theorems for Mixed Expansions -/

/-- Unconditional uniqueness of mixed simple and second-order pole expansions on
`exteriorUnitDiskC` for pairwise distinct nonzero interior poles `0 < ‖z₀ k‖ < 1`. -/
theorem mixedPoleExpansion_eq_zero_iff {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_pos : ∀ k, 0 < ‖z₀ k‖) (hz₀_lt : ∀ k, ‖z₀ k‖ < 1)
    (hz₀_inj : Function.Injective z₀) (μ ν : Fin N_k → ℂ) :
    (∀ z : ℂ, 1 ≤ ‖z‖ → mixedPoleExpansion z₀ μ ν z = 0) ↔
      (∀ k, μ k = 0 ∧ ν k = 0) := by
  refine ⟨fun hsum ↦ ?_, fun h z _ ↦ ?_⟩
  · have hz₀_ne : ∀ k, z₀ k ≠ 0 := fun k ↦ norm_pos_iff.mp (hz₀_pos k)
    exact mixedPoleExpansion_eq_zero_of_isUnit_ruftyC hz₀_pos hz₀_lt hz₀_inj
      (isUnit_det_ruftyC hz₀_inj hz₀_ne) μ ν hsum
  · simp [mixedPoleExpansion_apply, fun k ↦ (h k).1, fun k ↦ (h k).2]

/-- Unconditional uniqueness of mixed logarithmic, simple-pole, and second-order pole expansions
on `exteriorUnitDiskC` for pairwise distinct nonzero interior sources `0 < ‖z₀ k‖ < 1`. -/
theorem mixedLogPoleExpansion_eq_zero_iff {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_pos : ∀ k, 0 < ‖z₀ k‖) (hz₀_lt : ∀ k, ‖z₀ k‖ < 1)
    (hz₀_inj : Function.Injective z₀) (ρ μ ν : Fin N_k → ℂ) :
    (∀ z : ℂ, 1 ≤ ‖z‖ → mixedLogPoleExpansion z₀ ρ μ ν z = 0) ↔
      (∀ k, ρ k = 0 ∧ μ k = 0 ∧ ν k = 0) := by
  refine ⟨fun hsum ↦ ?_, fun h z _ ↦ ?_⟩
  · have hz₀_ne : ∀ k, z₀ k ≠ 0 := fun k ↦ norm_pos_iff.mp (hz₀_pos k)
    have hlaurent := laurent_coeff_mixedLogPoleExpansion hz₀_lt hsum
    have hL_monomial : ∀ n : ℕ, hermiteEval z₀ ρ μ ν (Polynomial.X ^ (n + 2)) = 0 := fun n ↦ by
      have hden : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      have hmul := congrArg (fun x : ℂ ↦ ((n + 2 : ℕ) : ℂ) * x) (hlaurent n)
      rw [mul_zero, Finset.mul_sum] at hmul
      simp only [hermiteEval, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
        Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← hmul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (n + 2 - 1 : ℕ) = n + 1 by omega, show (n + 1 - 1 : ℕ) = n by omega,
        mul_add, mul_add]
      congr 1
      · congr 1
        · field_simp [hden]
        · ring
      · ring
    have hL_sq_mul : ∀ S : Polynomial ℂ, hermiteEval z₀ ρ μ ν (Polynomial.X ^ 2 * S) = 0 :=
      fun S ↦ by
        rw [S.as_sum_range, Finset.mul_sum, hermiteEval_sum]
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial,
          show Polynomial.X ^ 2 * (Polynomial.C (S.coeff n) * Polynomial.X ^ n) =
            Polynomial.C (S.coeff n) * Polynomial.X ^ (n + 2) by rw [pow_add]; ring,
          hermiteEval_smul, hL_monomial n, mul_zero]
    have hν0 : ∀ k₀ : Fin N_k, ν k₀ = 0 := by
      intro k₀
      let R := hermiteAnnihilator z₀ k₀
      let S : Polynomial ℂ := (Polynomial.X - Polynomial.C (z₀ k₀)) ^ 2 * R ^ 3
      have hdvd3 : ∀ k ≠ k₀, (Polynomial.X - Polynomial.C (z₀ k)) ^ 3 ∣ Polynomial.X ^ 2 * S :=
        fun k hk ↦ dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hermiteAnnihilator_dvd z₀ hk) 3) _) _
      have hLP := hL_sq_mul S
      rw [hermiteEval_single_of_dvd z₀ ρ μ ν k₀ (Polynomial.X ^ 2 * S)
        (fun k hk ↦ eval_eq_zero_of_dvd (dvd_trans (dvd_pow_self _ (by norm_num)) (hdvd3 k hk)))
        (fun k hk ↦ eval_derivative_eq_zero_of_sq_dvd
          (dvd_trans (pow_dvd_pow _ (by norm_num)) (hdvd3 k hk)))
        (fun k hk ↦ by rw [eval_derivative_derivative_eq_zero_of_cube_dvd (hdvd3 k hk), mul_zero])]
        at hLP
      have hdvd_k0 : (Polynomial.X - Polynomial.C (z₀ k₀)) ^ 2 ∣ Polynomial.X ^ 2 * S :=
        dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have hev_k0 := eval_eq_zero_of_dvd (dvd_trans (dvd_pow_self _ (by norm_num)) hdvd_k0)
      have hdev_k0 := eval_derivative_eq_zero_of_sq_dvd hdvd_k0
      have hddev_k0 : (Polynomial.X ^ 2 * S).derivative.derivative.eval (z₀ k₀) =
          (2 : ℂ) * (z₀ k₀ ^ 2 * (R.eval (z₀ k₀)) ^ 3) := by
        rw [show Polynomial.X ^ 2 * S =
            (Polynomial.X - Polynomial.C (z₀ k₀)) ^ 2 * (Polynomial.X ^ 2 * R ^ 3) by
          simp only [S]; ring, pow_two, mul_assoc]
        simp [Polynomial.eval_mul, Polynomial.eval_pow, two_mul]
      rw [hev_k0, hdev_k0, hddev_k0] at hLP
      simp only [mul_zero, add_zero, zero_add] at hLP
      exact (mul_eq_zero.mp hLP).resolve_right (mul_ne_zero two_ne_zero
        (mul_ne_zero (pow_ne_zero 2 (hz₀_ne k₀))
          (pow_ne_zero 3 (hermiteAnnihilator_eval_ne_zero hz₀_inj k₀))))
    have hlog : ∀ z : ℂ, 1 ≤ ‖z‖ → mixedLogPoleExpansion z₀ ρ μ 0 z = 0 := fun z hz ↦ by
      simpa [mixedLogPoleExpansion_apply, hν0] using hsum z hz
    have hρμ := mixedLogSimplePoleExpansion_eq_zero_of_isUnit_ruftyC hz₀_pos hz₀_lt hz₀_inj
      (isUnit_det_ruftyC hz₀_inj hz₀_ne) ρ μ hlog
    exact fun k ↦ ⟨(hρμ k).1, (hρμ k).2, hν0 k⟩
  · simp [mixedLogPoleExpansion_apply, fun k ↦ (h k).1, fun k ↦ (h k).2.1,
      fun k ↦ (h k).2.2]

/-! ### Section 7 Display-Formula Counterexamples and Witnesses -/

private lemma vandermondeG_two :
    vandermondeG (![(1 / 2 : ℂ), 1 / 3]) = Matrix.of ![![1, 1], ![1 / 2, 1 / 3]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagN_two : diagN 2 = Matrix.of ![![1, 0], ![0, 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num

private lemma diagX_two :
    diagX (![(1 / 2 : ℂ), 1 / 3]) = Matrix.of ![![1 / 2, 0], ![0, 1 / 3]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma vandermondeG_two_inv :
    (vandermondeG (![(1 / 2 : ℂ), 1 / 3]))⁻¹ = Matrix.of ![![-2, 6], ![3, -6]] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [vandermondeG_two]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num

private lemma diagX_two_inv :
    (diagX (![(1 / 2 : ℂ), 1 / 3]))⁻¹ = Matrix.of ![![2, 0], ![0, 3]] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagX_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma two_nodes_bounds :
    (∀ k : Fin 2, 0 < ‖(![(1 / 2 : ℂ), 1 / 3]) k‖ ∧ ‖(![(1 / 2 : ℂ), 1 / 3]) k‖ < 1) ∧
      Function.Injective (![(1 / 2 : ℂ), 1 / 3]) :=
  ⟨fun k ↦ by fin_cases k <;> norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

/-- Counterexample on `N_k = 2`, `m = 1`, and interior distinct nodes `z₀ = ![1 / 2, 1 / 3]`
showing that the display formula for `C_m` with `- G⁻¹ * N * G⁻¹` differs from the corrected
expression with `- G⁻¹ * N * G`. -/
theorem erratum_Cmatrix3_counterexample :
    ∃ (N_k m : ℕ) (z₀ : Fin N_k → ℂ),
      0 < N_k ∧ 0 < m ∧ (∀ k, 0 < ‖z₀ k‖ ∧ ‖z₀ k‖ < 1) ∧ Function.Injective z₀ ∧
        let G := vandermondeG z₀
        let N := diagN N_k
        let X := diagX z₀
        ((m * N_k : ℕ) : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ) -
            G⁻¹ * N * G⁻¹ + X⁻¹ ^ (m * N_k) * G⁻¹ * N * G * X ^ (m * N_k) ≠
          ((m * N_k : ℕ) : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ) -
            G⁻¹ * N * G + X⁻¹ ^ (m * N_k) * G⁻¹ * N * G * X ^ (m * N_k) := by
  refine ⟨2, 1, ![1 / 2, 1 / 3], by norm_num, by norm_num,
    two_nodes_bounds.1, two_nodes_bounds.2, ?_⟩
  dsimp only
  rw [vandermondeG_two_inv, diagX_two_inv, vandermondeG_two, diagN_two, diagX_two]
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  simp [Matrix.mul_apply] at h00; norm_num at h00

/-- Counterexample on `N_k = 2`, `z₀ = ![1 / 2, 1 / 3]`, and `μ = ![1, 0]` showing that the
printed elimination operator `(N_k • 1 - G⁻¹ * N * G + X⁻¹ ^ N_k * G⁻¹ * N * G * X ^ N_k)`
differs from the true Schur-complement operator `X⁻¹ * G⁻¹ * ruftyC z₀ * G * X` (which conjugates
the printed operator by `X⁻¹ ... X`). -/
theorem erratum_muEqn2_counterexample :
    ∃ (N_k : ℕ) (z₀ μ : Fin N_k → ℂ),
      0 < N_k ∧ (∀ k, 0 < ‖z₀ k‖ ∧ ‖z₀ k‖ < 1) ∧ Function.Injective z₀ ∧
        let G := vandermondeG z₀
        let N := diagN N_k
        let X := diagX z₀
        let M := (N_k : ℂ) • (1 : Matrix (Fin N_k) (Fin N_k) ℂ) -
          G⁻¹ * N * G + X⁻¹ ^ N_k * G⁻¹ * N * G * X ^ N_k
        M *ᵥ μ ≠ (X⁻¹ * G⁻¹ * ruftyC z₀ * G * X) *ᵥ μ ∧
          M *ᵥ μ ≠ (X⁻¹ * M * X) *ᵥ μ := by
  refine ⟨2, ![1 / 2, 1 / 3], ![1, 0], by norm_num,
    two_nodes_bounds.1, two_nodes_bounds.2, ?_⟩
  dsimp only
  have hz₀_ne : ∀ k : Fin 2, (![(1 / 2 : ℂ), 1 / 3]) k ≠ 0 := fun k ↦
    norm_pos_iff.mp (two_nodes_bounds.1 k).1
  rw [ruftyC_eq_expanded two_nodes_bounds.2 hz₀_ne,
    vandermondeG_two_inv, diagX_two_inv, vandermondeG_two, diagN_two, diagX_two]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h1 := congr_fun heq 1
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply, pow_two] at h1
    norm_num at h1
  · have h1 := congr_fun heq 1
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply, pow_two] at h1
    norm_num at h1

/-- Non-degenerate 2-point intended-domain witness in `ℂ` and `EuclideanSpace ℝ (Fin 2)`
satisfying all interior norm bounds `0 < ‖·‖ < 1` and injectivity hypotheses. -/
theorem complex_and_planar_intended_domain_witness :
    ∃ (z₀ : Fin 2 → ℂ) (X₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      z₀ 0 = 1 / 2 ∧ z₀ 1 = Complex.I / 3 ∧
      (∀ k, X₀ k = complexToR2 (z₀ k)) ∧
      (∀ k, 0 < ‖z₀ k‖ ∧ ‖z₀ k‖ < 1) ∧ Function.Injective z₀ ∧
      (∀ k, 0 < ‖X₀ k‖ ∧ ‖X₀ k‖ < 1) ∧ Function.Injective X₀ := by
  let z₀ : Fin 2 → ℂ := ![1 / 2, Complex.I / 3]
  have hz₀_bnd : ∀ k, 0 < ‖z₀ k‖ ∧ ‖z₀ k‖ < 1 := fun k ↦ by
    fin_cases k <;> simp [z₀] <;> norm_num
  have hz₀_inj : Function.Injective z₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [z₀, Complex.ext_iff] at hij ⊢
  refine ⟨z₀, fun k ↦ complexToR2 (z₀ k), rfl, rfl, fun _ ↦ rfl, hz₀_bnd, hz₀_inj,
    fun k ↦ by rw [complexToR2.norm_map]; exact hz₀_bnd k, complexToR2.injective.comp hz₀_inj⟩

/-- Sharpness witness for the nonzero-node hypothesis `0 < ‖z₀ k‖` in complex logarithmic
uniqueness: when `z₀ 0 = 0` (even with `∀ k, ‖z₀ k‖ < 1` and `Function.Injective z₀`), the
nonzero coefficient vector `μ = ![1, 0]` produces an identically vanishing expansion on `ℂ`. -/
theorem sharpness_complexLog_zero_node :
    ∃ (N_k : ℕ) (z₀ μ : Fin (N_k + 1) → ℂ),
      z₀ 0 = 0 ∧ (∀ k, ‖z₀ k‖ < 1) ∧ Function.Injective z₀ ∧
        (∃ k, μ k ≠ 0) ∧ (∀ z : ℂ, ∑ k, μ k * complexLogBasis (z₀ k) z = 0) := by
  refine ⟨1, ![0, 1 / 2], ![1, 0], rfl, ?_, ?_, ⟨0, by norm_num⟩, fun z ↦ ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · simp [complexLogBasis_apply]

end Papers.arxiv_0804_4436
