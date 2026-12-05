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

public import Papers.arxiv_0802_2211.ShortTimeTheorems

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Aliasing for `(2.23)`–`(2.24)` on `dbcZ10`

This module formalizes the analytic-strip benchmark initial datum `φ⁰(x) = i sin x` (`(2.23)`)
and the exact aliasing series and `(2.24)` `|α| / k³` spectral lower bound for the leading
short-time Dirichlet response `dbcZ10(π/2)` across all odd modes `3 ≤ k ≤ (N + 1) / 2` in Bambusi,
Carati, and Penati (`arXiv:0802.2211v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».phiZeroDatumAnalytic`, `phiZeroDatumUnit`: analytic-strip lifts of the
  benchmark odd purely-imaginary initial datum `φ⁰(x) = i sin x` (`(2.23)`).
* `Papers.«arxiv-0802.2211».sqrt_latticeSpacing_mul_coeff_stepSq_phiZeroDatum`: exact aliasing
  series for the discrete sine coefficient of `s_j (Im φ⁰(μ j))²`.
* `Papers.«arxiv-0802.2211».psiCoeff_dbcZ10_phiZeroDatum_lower_bound`: `(2.24)` `O(|α| / k³)`
  mode-`k` lower bound for `dbcZ10(π/2)` on all odd modes `3 ≤ k ≤ (N + 1) / 2`.
* `Papers.«arxiv-0802.2211».norm_psiCoeff_le_norm`, `mul_sum_psiCoeff_sq_le_norm_sq`: upper bounds
  relating discrete complex Fourier modes `psiCoeff w k` to the `PhaseSpace N r 0` norm `‖w‖`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal RealInnerProductSpace

namespace Papers.arxiv_0802_2211

section InitialDatum

/-- Analytic-strip benchmark initial profile `φ⁰(x) = i sin x` in `AnalyticCircleSobolev s σ`
from `(2.23)` (`\label{ne.1}`). -/
@[expose] def phiZeroDatumAnalytic (s σ : ℝ) : AnalyticCircleSobolev s σ :=
  (Complex.I * Real.sqrt Real.pi : ℂ) • trigToExpCoeff (AnalyticCircleSobolev.single 1 1)

theorem phiZeroDatumAnalytic_def (s σ : ℝ) :
    phiZeroDatumAnalytic s σ =
      (Complex.I * Real.sqrt Real.pi : ℂ) • trigToExpCoeff (AnalyticCircleSobolev.single 1 1) :=
  rfl

theorem norm_phiZeroDatumAnalytic (s σ : ℝ) :
    ‖phiZeroDatumAnalytic s σ‖ = Real.sqrt Real.pi * Real.exp σ := by
  have hsingle_sq :
      ‖(AnalyticCircleSobolev.single (s := s) (σ := σ) 1 1)‖ ^ 2 = Real.exp σ ^ 2 := by
    rw [AnalyticCircleSobolev.norm_sq_eq, tsum_eq_single (1 : ℤ)]
    · have hmb : modeBracket (1 : ℤ) = 1 := by
        rw [modeBracket_eq_abs one_ne_zero]; norm_num
      rw [AnalyticCircleSobolev.coeff_single, Pi.single_eq_same, norm_one, one_pow, mul_one,
        analyticWeight_def, hmb, Real.one_rpow, one_mul, Int.cast_one, abs_one, mul_one,
        show 2 * σ = σ + σ by ring, Real.exp_add, sq]
    · intro k hk; simp [hk]
  have hsingle : ‖(AnalyticCircleSobolev.single (s := s) (σ := σ) 1 1)‖ = Real.exp σ :=
    (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos σ).le two_ne_zero).1 hsingle_sq
  rw [phiZeroDatumAnalytic_def, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), trigToExpCoeff.norm_map, hsingle]

theorem expToSobolevLift_phiZeroDatumAnalytic {s σ : ℝ} (hσ : 0 < σ) :
    expToSobolevLift s s hσ (phiZeroDatumAnalytic s σ) = phiZeroDatum s := by
  ext k
  simp only [coeff_expToSobolevLift, phiZeroDatumAnalytic_def, phiZeroDatum_def,
    AnalyticCircleSobolev.coeff_smul, Pi.smul_apply, coeff_trigToExpCoeff,
    AnalyticCircleSobolev.coeff_single]

theorem isOddAnalytic_phiZeroDatumAnalytic (s σ : ℝ) :
    IsOddAnalytic (phiZeroDatumAnalytic s σ) := by
  have hbase : IsOddAnalytic
      (trigToExpCoeff (AnalyticCircleSobolev.single (s := s) (σ := σ) 1 1)) := by
    rw [isOddAnalytic_trigToExpCoeff_iff]
    intro k hk; rw [AnalyticCircleSobolev.coeff_single, Pi.single_eq_of_ne (by omega)]
  rw [isOddAnalytic_def] at hbase ⊢
  intro k
  simp only [phiZeroDatumAnalytic_def, AnalyticCircleSobolev.coeff_smul, Pi.smul_apply, hbase k,
    smul_neg]

theorem evalPaper_phiZeroDatumAnalytic {s σ : ℝ} (hs : 1 / 2 < s) (hσ : 0 ≤ σ) (x : ℝ) :
    evalPaper hs hσ (phiZeroDatumAnalytic s σ) x = Complex.I * Real.sin x := by
  rw [phiZeroDatumAnalytic_def, evalPaper_smul, evalPaper_trigToExpCoeff,
    tsum_eq_single (1 : ℤ) (fun k hk ↦ by simp [hk]), AnalyticCircleSobolev.coeff_single,
    Pi.single_eq_same, one_mul, realTrigBasis_of_pos zero_lt_one]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  push_cast; simp only [one_mul]; field_simp [hpi]

/-- Unit-norm analytic-strip scaling of `φ⁰(x) = i sin x` satisfying `‖phiZeroDatumUnit s σ‖ = 1`
for direct use in analytic-strip Theorems 2.1 and 2.2. -/
@[expose] def phiZeroDatumUnit (s σ : ℝ) : AnalyticCircleSobolev s σ :=
  ((Real.sqrt Real.pi * Real.exp σ)⁻¹ : ℝ) • phiZeroDatumAnalytic s σ

theorem norm_phiZeroDatumUnit (s σ : ℝ) : ‖phiZeroDatumUnit s σ‖ = 1 := by
  have hpos : 0 < Real.sqrt Real.pi * Real.exp σ :=
    mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.exp_pos σ)
  rw [phiZeroDatumUnit, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
    norm_phiZeroDatumAnalytic, inv_mul_cancel₀ hpos.ne']

theorem isOddAnalytic_phiZeroDatumUnit (s σ : ℝ) : IsOddAnalytic (phiZeroDatumUnit s σ) := by
  rw [isOddAnalytic_def]
  intro k
  simp only [phiZeroDatumUnit, AnalyticCircleSobolev.coeff_real_smul, Pi.smul_apply,
    (isOddAnalytic_def _).1 (isOddAnalytic_phiZeroDatumAnalytic s σ) k, smul_neg]

theorem expToSobolevLift_phiZeroDatumUnit {s σ : ℝ} (hσ : 0 < σ) :
    expToSobolevLift s s hσ (phiZeroDatumUnit s σ) =
      ((Real.sqrt Real.pi * Real.exp σ)⁻¹ : ℝ) • phiZeroDatum s := by
  ext k
  simp only [phiZeroDatumUnit, coeff_expToSobolevLift, AnalyticCircleSobolev.coeff_real_smul,
    Pi.smul_apply]
  rw [← coeff_expToSobolevLift s s hσ, expToSobolevLift_phiZeroDatumAnalytic hσ]

end InitialDatum

section SpectralAliasing

private def natModLatticeEquiv (N : ℕ) : ℕ × Fin (2 * N + 2) ≃ ℕ where
  toFun p := p.1 * (2 * N + 2) + p.2.1
  invFun n := (n / (2 * N + 2), ⟨n % (2 * N + 2), Nat.mod_lt n (by omega)⟩)
  left_inv p := by
    ext
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt p.2.2, zero_add]
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  right_inv n := by
    dsimp; have := Nat.div_add_mod n (2 * N + 2); linarith

private lemma sum_sqrt_latticeSpacing_mul_realTrigBasis_pos (N : ℕ) {n : ℕ} (hn : 0 < n)
    {k : LatticeIdx N} (hk : 1 ≤ k.1) :
    ∑ j : LatticeIdx N,
        Real.sqrt (latticeSpacing N) * realTrigBasis (n : ℤ) (latticeSpacing N * j.1) *
          fourierBasisPBC N k j =
      if n % (2 * N + 2) = k.1.toNat then 1
      else if n % (2 * N + 2) = 2 * N + 2 - k.1.toNat then -1
      else 0 := by
  have hk2 := k.2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set M : ℕ := 2 * N + 2
  set q : ℕ := n / M
  set r : ℕ := n % M
  have hr_lt : r < M := Nat.mod_lt n (by dsimp [M]; omega)
  have hdiv_eq : n = q * M + r := (Nat.div_add_mod n M).symm.trans (by ring)
  have hterm : ∀ j : LatticeIdx N,
      Real.sqrt (latticeSpacing N) * realTrigBasis (n : ℤ) (latticeSpacing N * j.1) =
        Real.sin ((j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1))) / Real.sqrt ((N : ℝ) + 1) :=
    fun j ↦ by
      rw [realTrigBasis_of_pos (Int.natCast_pos.2 hn), latticeSpacing_def, Real.sqrt_div hpi.le,
        Int.cast_natCast, hdiv_eq]
      have harg : ((q * M + r : ℕ) : ℝ) * (Real.pi / ((N : ℝ) + 1) * j.1) =
          (j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1)) + ((q : ℤ) * j.1 : ℤ) * (2 * Real.pi) := by
        dsimp [M]; push_cast; field_simp; ring
      rw [harg, Real.sin_add_int_mul_two_pi]
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
      field_simp [hpi_ne]
  simp_rw [hterm]
  by_cases hr0 : r = 0
  · have hno1 : (0 : ℕ) ≠ k.1.toNat := by omega
    have hno2 : (0 : ℕ) ≠ M - k.1.toNat := by dsimp [M]; omega
    rw [hr0]
    simp [hno1, hno2]
  · by_cases hrN : r = N + 1
    · have hno1 : r ≠ k.1.toNat := by omega
      have hno2 : r ≠ 2 * N + 2 - k.1.toNat := by omega
      rw [ite_eq_right hno1, ite_eq_right hno2]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have harg : (j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1)) = (j.1 : ℤ) * Real.pi := by
        rw [hrN]; push_cast; field_simp
      rw [harg, Real.sin_int_mul_pi, zero_div, zero_mul]
    · by_cases hr_le : r ≤ N
      · have hr_ge1 : 1 ≤ r := by omega
        let rIdx : LatticeIdx N := ⟨(r : ℤ), by omega⟩
        have hrIdx_pos : 1 ≤ rIdx.1 := by dsimp [rIdx]; omega
        have heq_sin : ∀ j : LatticeIdx N,
            Real.sin ((j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1))) / Real.sqrt ((N : ℝ) + 1) =
              fourierBasisPBC N rIdx j := fun j ↦ by
          rw [fourierBasisPBC_sin_part N hrIdx_pos j]; dsimp [rIdx]; push_cast; rfl
        simp_rw [heq_sin, sum_fourierBasisPBC_mul]
        have hiff : (rIdx = k) ↔ r = k.1.toNat := by
          rw [LatticeIdx.ext_iff]; dsimp [rIdx]; omega
        have hno2 : r ≠ 2 * N + 2 - k.1.toNat := by omega
        by_cases hcond : r = k.1.toNat
        · rw [ite_eq_left (hiff.2 hcond), ite_eq_left hcond]
        · rw [ite_eq_right (mt hiff.1 hcond), ite_eq_right hcond, ite_eq_right hno2]
      · have hr_gt : N + 2 ≤ r := by omega
        let r' : ℕ := 2 * N + 2 - r
        have hr'_pos : 1 ≤ r' := by dsimp [r']; omega
        have hr'_le : r' ≤ N := by dsimp [r']; omega
        let r'Idx : LatticeIdx N := ⟨(r' : ℤ), by omega⟩
        have hr'Idx_pos : 1 ≤ r'Idx.1 := by dsimp [r'Idx]; omega
        have heq_sin : ∀ j : LatticeIdx N,
            Real.sin ((j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1))) / Real.sqrt ((N : ℝ) + 1) =
              -fourierBasisPBC N r'Idx j := fun j ↦ by
          rw [fourierBasisPBC_sin_part N hr'Idx_pos j]
          have harg : (j.1 : ℝ) * r * (Real.pi / ((N : ℝ) + 1)) =
              -((j.1 : ℝ) * r'Idx.1 * (Real.pi / ((N : ℝ) + 1))) + j.1 * (2 * Real.pi) := by
            dsimp [r'Idx, r']; have hr_cast : r ≤ 2 * N + 2 := by omega
            rw [Nat.cast_sub hr_cast]; push_cast; field_simp; ring
          rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_div]
        simp_rw [heq_sin, neg_mul, Finset.sum_neg_distrib, sum_fourierBasisPBC_mul]
        have hno1 : r ≠ k.1.toNat := by omega
        have hiff : (r'Idx = k) ↔ r = 2 * N + 2 - k.1.toNat := by
          rw [LatticeIdx.ext_iff]; dsimp [r'Idx, r']; omega
        rw [ite_eq_right hno1]
        by_cases hcond : r = 2 * N + 2 - k.1.toNat
        · rw [ite_eq_left (hiff.2 hcond), ite_eq_left hcond]
        · rw [ite_eq_right (mt hiff.1 hcond), ite_eq_right hcond, neg_zero]

/-- Exact aliasing series `(2.24)` for the discrete Fourier coefficient of
`s_j (Im φ⁰(μ j))²` at positive sine modes `1 ≤ k ≤ N`. -/
theorem sqrt_latticeSpacing_mul_coeff_stepSq_phiZeroDatum (N : ℕ) {s : ℝ} (hs1 : 1 / 2 < s)
    (hs2 : s < 5 / 2) {k : LatticeIdx N} (hk : 1 ≤ k.1) :
    Real.sqrt (latticeSpacing N) *
        (ofSiteSeq N s 0 (fun j ↦ stepSeq j.1 *
          (evalPaper hs1 le_rfl (phiZeroDatum s) (latticeSpacing N * j.1)).im ^ 2)).coeff k =
      ∑' m : ℕ, (oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * m + k.1) -
        oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1)) := by
  have hk2 := k.2
  have him : ∀ x : ℝ, (evalPaper hs1 le_rfl (phiZeroDatum s) x).re = 0 := fun x ↦ by
    rw [evalPaper_phiZeroDatum]; simp
  rw [ofSiteSeq_stepSeq_im_sq_eq_restrictFn_oddStepSq hs1 hs2 (isOddAnalytic_phiZeroDatum s) him,
    coeff_restrictFn_eq_evalPaper]
  let u : AnalyticCircleSobolev s 0 := -oddStepSq hs1 hs2 (phiZeroDatum s)
  let v : AnalyticCircleSobolev s 0 := trigToExpCoeff.symm u
  have hv_coeff : ∀ n : ℤ, v.coeff n = (oddSinSqTrigCoeff n : ℂ) := fun n ↦ by
    dsimp [v, u]
    rw [map_neg, AnalyticCircleSobolev.coeff_neg, Pi.neg_apply,
      coeff_trigToExpCoeff_symm_oddStepSq_phiZeroDatum hs1 hs2 n, neg_neg]
  have hsum_Z (j : LatticeIdx N) : Summable fun n : ℤ ↦
      v.coeff n * (realTrigBasis n (latticeSpacing N * j.1) : ℂ) :=
    summable_coeff_mul_realTrigBasis hs1 le_rfl v (latticeSpacing N * j.1)
  have hsum_R (j : LatticeIdx N) : Summable fun n : ℤ ↦
      oddSinSqTrigCoeff n * realTrigBasis n (latticeSpacing N * j.1) := by
    refine (Complex.reCLM.summable (hsum_Z j)).congr fun n ↦ ?_
    change (v.coeff n * (realTrigBasis n (latticeSpacing N * j.1) : ℂ)).re = _
    rw [hv_coeff n, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsum_pos (j : LatticeIdx N) : Summable fun n : ℕ ↦
      oddSinSqTrigCoeff (n : ℤ) * realTrigBasis (n : ℤ) (latticeSpacing N * j.1) := by
    simpa only [Function.comp_def] using (hsum_R j).comp_injective Nat.cast_injective
  have hsum_neg (j : LatticeIdx N) : Summable fun n : ℕ ↦
      oddSinSqTrigCoeff (-((n : ℤ) + 1)) * realTrigBasis (-((n : ℤ) + 1))
        (latticeSpacing N * j.1) := by
    simpa only [Function.comp_def] using
      (hsum_R j).comp_injective (fun (a b : ℕ) (hab : -((a : ℤ) + 1) = -((b : ℤ) + 1)) ↦ by omega)
  have heval_site (j : LatticeIdx N) :
      (evalPaper hs1 le_rfl u (latticeSpacing N * j.1)).re =
        ∑' n : ℕ, oddSinSqTrigCoeff (n : ℤ) * realTrigBasis (n : ℤ) (latticeSpacing N * j.1) := by
    rw [show u = trigToExpCoeff v from (trigToExpCoeff.apply_symm_apply u).symm,
      evalPaper_trigToExpCoeff, Complex.re_tsum (hsum_Z j)]
    have hsplit := tsum_of_nat_of_neg_add_one
      (f := fun n : ℤ ↦ oddSinSqTrigCoeff n * realTrigBasis n (latticeSpacing N * j.1))
      (hsum_pos j) (hsum_neg j)
    have hneg_zero : (∑' n : ℕ, oddSinSqTrigCoeff (-((n : ℤ) + 1)) *
        realTrigBasis (-((n : ℤ) + 1)) (latticeSpacing N * j.1)) = 0 :=
      (tsum_congr fun n ↦ by rw [oddSinSqTrigCoeff_of_nonpos (by omega), zero_mul]).trans tsum_zero
    have hre : (∑' n : ℤ, (v.coeff n * (realTrigBasis n (latticeSpacing N * j.1) : ℂ)).re) =
        ∑' n : ℤ, oddSinSqTrigCoeff n * realTrigBasis n (latticeSpacing N * j.1) :=
      tsum_congr fun n ↦ by rw [hv_coeff n, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre, hsplit, hneg_zero, add_zero]
  have hsum_j (j : LatticeIdx N) : Summable fun n : ℕ ↦
      Real.sqrt (latticeSpacing N) *
        (oddSinSqTrigCoeff (n : ℤ) * realTrigBasis (n : ℤ) (latticeSpacing N * j.1)) *
        fourierBasisPBC N k j :=
    ((hsum_pos j).mul_left (Real.sqrt (latticeSpacing N))).mul_right (fourierBasisPBC N k j)
  have hrew : Real.sqrt (latticeSpacing N) * ∑ j : LatticeIdx N,
        (evalPaper hs1 le_rfl u (latticeSpacing N * j.1)).re * fourierBasisPBC N k j =
      ∑' n : ℕ, oddSinSqTrigCoeff (n : ℤ) * ∑ j : LatticeIdx N,
        Real.sqrt (latticeSpacing N) * realTrigBasis (n : ℤ) (latticeSpacing N * j.1) *
          fourierBasisPBC N k j := by
    rw [Finset.mul_sum]
    calc ∑ j : LatticeIdx N, Real.sqrt (latticeSpacing N) *
            ((evalPaper hs1 le_rfl u (latticeSpacing N * j.1)).re * fourierBasisPBC N k j)
        = ∑ j : LatticeIdx N, ∑' n : ℕ, Real.sqrt (latticeSpacing N) *
            (oddSinSqTrigCoeff (n : ℤ) * realTrigBasis (n : ℤ) (latticeSpacing N * j.1)) *
            fourierBasisPBC N k j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [heval_site j, ← tsum_mul_right, ← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_; ring
      _ = ∑' n : ℕ, ∑ j : LatticeIdx N, Real.sqrt (latticeSpacing N) *
            (oddSinSqTrigCoeff (n : ℤ) * realTrigBasis (n : ℤ) (latticeSpacing N * j.1)) *
            fourierBasisPBC N k j := (Summable.tsum_finsetSum fun j _ ↦ hsum_j j).symm
      _ = _ := by
          refine tsum_congr fun n ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  let F : ℕ → ℝ := fun n ↦ oddSinSqTrigCoeff (n : ℤ) * ∑ j : LatticeIdx N,
    Real.sqrt (latticeSpacing N) * realTrigBasis (n : ℤ) (latticeSpacing N * j.1) *
      fourierBasisPBC N k j
  have hF_sum : Summable F := (summable_sum fun j _ ↦ hsum_j j).congr fun n ↦ by
    dsimp only [F]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  let e := natModLatticeEquiv N
  have hFe_sum : Summable (F ∘ e) := hF_sum.comp_injective e.injective
  have hk_nat : 1 ≤ k.1.toNat ∧ k.1.toNat ≤ N := by omega
  have hr1 : k.1.toNat < 2 * N + 2 := by omega
  have hr2 : 2 * N + 2 - k.1.toNat < 2 * N + 2 := by omega
  let r₁ : Fin (2 * N + 2) := ⟨k.1.toNat, hr1⟩
  let r₂ : Fin (2 * N + 2) := ⟨2 * N + 2 - k.1.toNat, hr2⟩
  have hr_ne : r₁ ≠ r₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [r₁, r₂] at hv
    omega
  have heval_F (m : ℕ) (r : Fin (2 * N + 2)) :
      F (e (m, r)) =
        if r = r₁ then oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * m + k.1)
        else if r = r₂ then -oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1)
        else 0 := by
    by_cases h0 : e (m, r) = 0
    · have hr0 : r.1 = 0 := by
        dsimp [e, natModLatticeEquiv] at h0
        exact Nat.eq_zero_of_le_zero (h0 ▸ Nat.le_add_left _ _)
      have hm0' : m = 0 := by
        dsimp [e, natModLatticeEquiv] at h0
        have hmul : m * (2 * N + 2) = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.le_add_right _ _)
        exact (Nat.mul_eq_zero.1 hmul).resolve_right (by omega)
      have hm0 : m = 0 ∧ r.1 = 0 := ⟨hm0', hr0⟩
      have hnr1 : r ≠ r₁ := fun h ↦ by cases h; simp [r₁] at hm0; omega
      have hnr2 : r ≠ r₂ := fun h ↦ by cases h; simp [r₂] at hm0; omega
      rw [h0, ite_eq_right hnr1, ite_eq_right hnr2]
      dsimp [F]; rw [oddSinSqTrigCoeff_of_nonpos le_rfl, zero_mul]
    · have hn : 0 < e (m, r) := Nat.pos_of_ne_zero h0
      have hmod : e (m, r) % (2 * N + 2) = r.1 := by
        dsimp [e, natModLatticeEquiv]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
      dsimp [F]
      rw [sum_sqrt_latticeSpacing_mul_realTrigBasis_pos N hn hk, hmod]
      by_cases h1 : r = r₁
      · have h1v : r.1 = k.1.toNat := congrArg Fin.val h1
        have hk_cast : (k.1.toNat : ℤ) = k.1 := by omega
        rw [ite_eq_left h1v, ite_eq_left h1]
        dsimp [e, natModLatticeEquiv]; rw [h1v, hk_cast]; ring_nf
      · have h1v : r.1 ≠ k.1.toNat := fun h ↦ h1 (Fin.ext h)
        rw [ite_eq_right h1v, ite_eq_right h1]
        by_cases h2 : r = r₂
        · have h2v : r.1 = 2 * N + 2 - k.1.toNat := congrArg Fin.val h2
          have hsub_cast : ((2 * N + 2 - k.1.toNat : ℕ) : ℤ) = 2 * (N : ℤ) + 2 - k.1 := by
            have hk_le : k.1.toNat ≤ 2 * N + 2 := by omega
            rw [Nat.cast_sub hk_le]; push_cast; congr 1; omega
          rw [ite_eq_left h2v, ite_eq_left h2]
          dsimp [e, natModLatticeEquiv]; rw [h2v, hsub_cast]; ring_nf
        · have h2v : r.1 ≠ 2 * N + 2 - k.1.toNat := fun h ↦ h2 (Fin.ext h)
          rw [ite_eq_right h2v, ite_eq_right h2, mul_zero]
  have hrow_sum (r : Fin (2 * N + 2)) : Summable fun m : ℕ ↦ F (e (m, r)) :=
    hFe_sum.comp_injective fun a b hab ↦ (Prod.mk.inj hab).1
  have hprod_comm : (∑' p : ℕ × Fin (2 * N + 2), F (e p)) =
      ∑' p : Fin (2 * N + 2) × ℕ, F (e (p.2, p.1)) :=
    ((Equiv.prodComm (Fin (2 * N + 2)) ℕ).tsum_eq
      (fun p : ℕ × Fin (2 * N + 2) ↦ F (e p))).symm
  rw [hrew, show ∑' n : ℕ, F n = ∑' p : ℕ × Fin (2 * N + 2), F (e p) from (e.tsum_eq F).symm,
    hprod_comm]
  have hFe_swap : Summable fun p : Fin (2 * N + 2) × ℕ ↦ F (e (p.2, p.1)) :=
    hFe_sum.comp_injective (Equiv.prodComm (Fin (2 * N + 2)) ℕ).injective
  rw [hFe_swap.tsum_prod' (fun r ↦ hrow_sum r), tsum_fintype]
  dsimp only
  have hterm_zero : ∀ r : Fin (2 * N + 2), r ≠ r₁ → r ≠ r₂ → (∑' m : ℕ, F (e (m, r))) = 0 :=
    fun r hr1_ne hr2_ne ↦ (tsum_congr fun m ↦ by
      rw [heval_F, ite_eq_right hr1_ne, ite_eq_right hr2_ne]).trans tsum_zero
  rw [Finset.sum_eq_add r₁ r₂ hr_ne (fun r _ hr_ne_both ↦ hterm_zero r hr_ne_both.1 hr_ne_both.2)
    (fun h ↦ absurd (Finset.mem_univ r₁) h) (fun h ↦ absurd (Finset.mem_univ r₂) h)]
  have h1s : Summable fun m : ℕ ↦ oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * m + k.1) :=
    (hrow_sum r₁).congr fun m ↦ by rw [heval_F, ite_eq_left rfl]
  have h2s : Summable fun m : ℕ ↦ oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1) :=
    ((hrow_sum r₂).neg).congr fun m ↦ by
      rw [heval_F, ite_eq_right hr_ne.symm, ite_eq_left rfl, neg_neg]
  have hLHS : (∑' m : ℕ, F (e (m, r₁))) =
      ∑' m : ℕ, oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * m + k.1) :=
    tsum_congr fun m ↦ by rw [heval_F, ite_eq_left rfl]
  have hRHS : (∑' m : ℕ, F (e (m, r₂))) =
      -(∑' m : ℕ, oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1)) := by
    rw [← tsum_neg]; exact tsum_congr fun m ↦ by
      rw [heval_F, ite_eq_right hr_ne.symm, ite_eq_left rfl]
  rw [hLHS, hRHS, ← sub_eq_add_neg, ← h1s.tsum_sub h2s]

private lemma abs_tsum_aliasing_phiZeroDatum_lower_bound (N : ℕ) {k : LatticeIdx N}
    (hkodd : Odd k.1) (hk3 : 3 ≤ k.1) (hkN : 2 * k.1 ≤ N + 1) :
    (7 / Real.sqrt Real.pi) / (k.1 : ℝ) ^ 3 ≤
      |∑' m : ℕ, (oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * m + k.1) -
        oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1))| := by
  have hk2 := k.2
  have hkpos : (1 : ℤ) ≤ k.1 := by omega
  have ⟨kr, hkr⟩ := hkodd
  have hS_ser : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    have h2 : Summable fun m : ℕ ↦ ((m : ℝ) ^ (2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2)
    have h2' : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
      (summable_nat_add_iff 1).2 h2
    exact h2'.congr fun m ↦ by rw [Real.rpow_neg (by positivity)]
  have hsum_neg_pair : Summable fun m : ℕ ↦
      -(oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * m + k.1) -
        oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1)) := by
    have hdom_a : Summable fun m : ℕ ↦ |oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * m + k.1)| := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        (hS_ser.mul_left (72 / (5 * Real.sqrt Real.pi)))
      set n : ℤ := (2 * (N : ℤ) + 2) * m + k.1
      have hn_odd : Odd n := ⟨(N + 1) * m + kr, by dsimp [n]; linarith⟩
      have hn3 : 3 ≤ n := by dsimp [n]; have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N; nlinarith
      have hle := abs_oddSinSqTrigCoeff_le_of_odd hn_odd hn3
      calc |oddSinSqTrigCoeff n|
          ≤ (72 / (5 * Real.sqrt Real.pi)) / (n : ℝ) ^ 3 := hle
        _ ≤ (72 / (5 * Real.sqrt Real.pi)) * ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
            rw [div_eq_mul_inv]; gcongr
            rw [Real.rpow_neg (by positivity), inv_le_inv₀ (by positivity) (by positivity)]
            have hcube_z : (m : ℤ) + 1 ≤ n := by
              dsimp [n]; have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N; nlinarith
            have hcube : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcube_z
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
            calc ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ)
                = ((m + 1 : ℕ) : ℝ) ^ 2 := Real.rpow_two _
              _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hcube 2
              _ ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 (by omega)
    have hdom_b : Summable fun m : ℕ ↦
        |oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1)| := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        (hS_ser.mul_left (72 / (5 * Real.sqrt Real.pi)))
      set n : ℤ := (2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1
      have hn_odd : Odd n := ⟨(N + 1) * (m + 1 : ℕ) - kr - 1, by dsimp [n]; linarith⟩
      have hn3 : 3 ≤ n := by dsimp [n]; nlinarith
      have hle := abs_oddSinSqTrigCoeff_le_of_odd hn_odd hn3
      calc |oddSinSqTrigCoeff n|
          ≤ (72 / (5 * Real.sqrt Real.pi)) / (n : ℝ) ^ 3 := hle
        _ ≤ (72 / (5 * Real.sqrt Real.pi)) * ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
            rw [div_eq_mul_inv]; gcongr
            rw [Real.rpow_neg (by positivity), inv_le_inv₀ (by positivity) (by positivity)]
            have hcube_z : (m : ℤ) + 1 ≤ n := by
              dsimp [n]; have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N; nlinarith
            have hcube : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcube_z
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
            calc ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ)
                = ((m + 1 : ℕ) : ℝ) ^ 2 := Real.rpow_two _
              _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hcube 2
              _ ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 (by omega)
    exact ((Summable.of_abs hdom_a).sub (Summable.of_abs hdom_b)).neg
  have hterm_nonpos (m : ℕ) :
      oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * m + k.1) -
        oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1) ≤ 0 := by
    set a_m : ℤ := (2 * (N : ℤ) + 2) * m + k.1
    set b_m : ℤ := (2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1
    have ha_odd : Odd a_m := ⟨(N + 1) * m + kr, by dsimp [a_m]; linarith⟩
    have hb_odd : Odd b_m := ⟨(N + 1) * (m + 1 : ℕ) - kr - 1, by dsimp [b_m]; linarith⟩
    have ha3 : 3 ≤ a_m := by dsimp [a_m]; have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N; nlinarith
    have hab : a_m < b_m := by
      have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
      dsimp [a_m, b_m]; nlinarith
    have hb3 : 3 ≤ b_m := by omega
    rw [oddSinSqTrigCoeff_of_odd_pos (by omega) ha_odd,
      oddSinSqTrigCoeff_of_odd_pos (by omega) hb_odd]
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have haR : (3 : ℝ) ≤ a_m := by exact_mod_cast ha3
    have hbR : (a_m : ℝ) < b_m := by exact_mod_cast hab
    have hda : 0 < Real.sqrt Real.pi * (a_m : ℝ) * ((a_m : ℝ) ^ 2 - 4) := by
      have : 0 < (a_m : ℝ) ^ 2 - 4 := by nlinarith
      positivity
    have hdb : 0 < Real.sqrt Real.pi * (b_m : ℝ) * ((b_m : ℝ) ^ 2 - 4) := by
      have : 0 < (b_m : ℝ) ^ 2 - 4 := by nlinarith
      positivity
    have hpoly : (a_m : ℝ) * ((a_m : ℝ) ^ 2 - 4) ≤ (b_m : ℝ) * ((b_m : ℝ) ^ 2 - 4) := by
      have hdiff_pos : 0 < (b_m : ℝ) - (a_m : ℝ) := by linarith
      have hquad : 0 ≤ (b_m : ℝ) ^ 2 + (b_m : ℝ) * (a_m : ℝ) + (a_m : ℝ) ^ 2 - 4 := by nlinarith
      have hfac : (b_m : ℝ) * ((b_m : ℝ) ^ 2 - 4) - (a_m : ℝ) * ((a_m : ℝ) ^ 2 - 4) =
          ((b_m : ℝ) - (a_m : ℝ)) *
            ((b_m : ℝ) ^ 2 + (b_m : ℝ) * (a_m : ℝ) + (a_m : ℝ) ^ 2 - 4) := by ring
      linarith [mul_nonneg hdiff_pos.le hquad]
    have hdiv_le : 8 / (Real.sqrt Real.pi * (b_m : ℝ) * ((b_m : ℝ) ^ 2 - 4)) ≤
        8 / (Real.sqrt Real.pi * (a_m : ℝ) * ((a_m : ℝ) ^ 2 - 4)) := by
      refine div_le_div_of_nonneg_left (by norm_num) hda ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpoly hpi_pos.le
    linarith [show (-8 : ℝ) / (Real.sqrt Real.pi * a_m * (a_m ^ 2 - 4)) =
      -(8 / (Real.sqrt Real.pi * a_m * (a_m ^ 2 - 4))) from neg_div _ _,
      show (-8 : ℝ) / (Real.sqrt Real.pi * b_m * (b_m ^ 2 - 4)) =
      -(8 / (Real.sqrt Real.pi * b_m * (b_m ^ 2 - 4))) from neg_div _ _]
  have hm0 :
      (7 / Real.sqrt Real.pi) / (k.1 : ℝ) ^ 3 ≤
        -(oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (0 : ℕ) + k.1) -
          oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (0 + 1 : ℕ) - k.1)) := by
    have hk_pos : (0 : ℝ) < k.1 := by exact_mod_cast (by omega : 0 < k.1)
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have h0_eq : (2 * (N : ℤ) + 2) * (0 : ℕ) + k.1 = k.1 := by simp
    set b_0 : ℤ := (2 * (N : ℤ) + 2) * (0 + 1 : ℕ) - k.1
    have hb0_odd : Odd b_0 := ⟨(N + 1) * (0 + 1 : ℕ) - kr - 1, by dsimp [b_0]; linarith⟩
    have hb0_ge : 3 * k.1 ≤ b_0 := by dsimp [b_0]; omega
    have hb0_3 : 3 ≤ b_0 := by omega
    have ha_low : (8 / Real.sqrt Real.pi) / (k.1 : ℝ) ^ 3 ≤ -oddSinSqTrigCoeff k.1 := by
      have hk_neg : oddSinSqTrigCoeff k.1 < 0 := by
        rw [oddSinSqTrigCoeff_of_odd_pos (by omega) hkodd]
        have hsq : 0 < (k.1 : ℝ) ^ 2 - 4 := by
          have : (3 : ℝ) ≤ k.1 := by exact_mod_cast hk3
          nlinarith
        exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (mul_pos hpi_pos hk_pos) hsq)
      simpa [abs_of_neg hk_neg] using le_abs_oddSinSqTrigCoeff_of_odd hkodd hk3
    have hb_up : |oddSinSqTrigCoeff b_0| ≤ (8 / (15 * Real.sqrt Real.pi)) / (k.1 : ℝ) ^ 3 := by
      have h1 := abs_oddSinSqTrigCoeff_le_of_odd hb0_odd hb0_3
      have h3k : (3 : ℝ) * k.1 ≤ b_0 := by exact_mod_cast hb0_ge
      have hcube : (27 : ℝ) * (k.1 : ℝ) ^ 3 ≤ (b_0 : ℝ) ^ 3 := by
        calc (27 : ℝ) * (k.1 : ℝ) ^ 3 = (3 * (k.1 : ℝ)) ^ 3 := by ring
          _ ≤ (b_0 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h3k 3
      calc |oddSinSqTrigCoeff b_0|
          ≤ (72 / (5 * Real.sqrt Real.pi)) / (b_0 : ℝ) ^ 3 := h1
        _ ≤ (72 / (5 * Real.sqrt Real.pi)) / (27 * (k.1 : ℝ) ^ 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hcube
        _ = (8 / (15 * Real.sqrt Real.pi)) / (k.1 : ℝ) ^ 3 := by field_simp [hpi_pos.ne']; ring
    have hb_le : -oddSinSqTrigCoeff b_0 ≤ |oddSinSqTrigCoeff b_0| := neg_le_abs _
    rw [h0_eq]
    have hcoeff_cmp : (7 : ℝ) / Real.sqrt Real.pi ≤
        8 / Real.sqrt Real.pi - 8 / (15 * Real.sqrt Real.pi) := by
      rw [div_sub_div _ _ hpi_pos.ne' (by positivity),
        div_le_div_iff₀ hpi_pos (by positivity)]
      nlinarith [hpi_pos]
    calc (7 / Real.sqrt Real.pi) / (k.1 : ℝ) ^ 3
        ≤ (8 / Real.sqrt Real.pi - 8 / (15 * Real.sqrt Real.pi)) / (k.1 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right hcoeff_cmp (by positivity)
      _ = (8 / Real.sqrt Real.pi) / (k.1 : ℝ) ^ 3 -
            (8 / (15 * Real.sqrt Real.pi)) / (k.1 : ℝ) ^ 3 := by ring
      _ ≤ -oddSinSqTrigCoeff k.1 - (-oddSinSqTrigCoeff b_0) := by linarith
      _ = -(oddSinSqTrigCoeff k.1 - oddSinSqTrigCoeff b_0) := by ring
  have hsum_le : (7 / Real.sqrt Real.pi) / (k.1 : ℝ) ^ 3 ≤
      ∑' m : ℕ, -(oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * m + k.1) -
        oddSinSqTrigCoeff ((2 * (N : ℤ) + 2) * (m + 1 : ℕ) - k.1)) :=
    hm0.trans (hsum_neg_pair.le_tsum 0 fun m _ ↦ neg_nonneg.2 (hterm_nonpos m))
  rw [tsum_neg] at hsum_le
  exact hsum_le.trans (neg_le_abs _)

/-- Exact `(2.24)` spectral lower bound on `dbcZ10` at `t = π / 2` for `phiZeroDatum s` across all
odd modes `3 ≤ k ≤ (N + 1) / 2` and all `a ≥ 0`, `α : ℝ`. -/
theorem psiCoeff_dbcZ10_phiZeroDatum_lower_bound (N : ℕ) {s a : ℝ} (hs1 : 1 / 2 < s)
    (hs2 : s < 5 / 2) (_ha : 0 ≤ a) (α : ℝ) {k : LatticeIdx N} (hkodd : Odd k.1) (hk3 : 3 ≤ k.1)
    (hkN : 2 * k.1 ≤ N + 1) :
    (7 / (3 * Real.sqrt (2 * Real.pi))) * |α| / (k.1 : ℝ) ^ 3 ≤
      Real.sqrt (latticeSpacing N) *
        ‖psiCoeff (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k‖ := by
  have hkpos : 1 ≤ k.1 := by omega
  have him : ∀ x : ℝ, (evalPaper hs1 le_rfl (phiZeroDatum s) x).re = 0 := fun x ↦ by
    rw [evalPaper_phiZeroDatum]; simp
  have hpsi := congrArg norm (psiCoeff_dbcZ10_of_purelyImaginary hs1 a α
    (isOddAnalytic_phiZeroDatum s) him (Real.pi / 2) k)
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsqμ : 0 ≤ Real.sqrt (latticeSpacing N) := Real.sqrt_nonneg _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq2.le,
    Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, show (12 : ℂ) = ((12 : ℝ) : ℂ) by rfl,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_real,
    Real.norm_eq_abs] at hpsi
  have hexp_eval :
      4 * Complex.I * Complex.exp (Complex.I * (modeFreq N a k.1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) +
        3 * Complex.I * Complex.exp (2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) -
        Complex.I * Complex.exp (-2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) - 6 * Complex.I =
      4 * Complex.I * Complex.exp (Complex.I * (modeFreq N a k.1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) -
        8 * Complex.I := by
    have h1 : Complex.exp (2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      rw [show 2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    have h2 : Complex.exp (-2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
      rw [show -2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    rw [h1, h2]; ring
  have hnorm_fac : 4 ≤
      ‖4 * Complex.I * Complex.exp (Complex.I * (modeFreq N a k.1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) +
        3 * Complex.I * Complex.exp (2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) -
        Complex.I * Complex.exp (-2 * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) - 6 * Complex.I‖ := by
    rw [hexp_eval]
    have hrot : ‖4 * Complex.I *
        Complex.exp (Complex.I * (modeFreq N a k.1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))‖ = 4 := by
      rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_I, mul_one,
        show Complex.I * (modeFreq N a k.1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
          (((modeFreq N a k.1 * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h8 : ‖(8 * Complex.I : ℂ)‖ = 8 := by rw [norm_mul, norm_ofNat, Complex.norm_I, mul_one]
    have htri := norm_sub_norm_le (8 * Complex.I : ℂ)
      (4 * Complex.I * Complex.exp (Complex.I * (modeFreq N a k.1 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)))
    rw [norm_sub_rev] at htri
    linarith [htri, hrot, h8]
  have hF_low := abs_tsum_aliasing_phiZeroDatum_lower_bound N hkodd hk3 hkN
  rw [← sqrt_latticeSpacing_mul_coeff_stepSq_phiZeroDatum N hs1 hs2 hkpos, abs_mul,
    abs_of_nonneg hsqμ] at hF_low
  have hmult : Real.sqrt (latticeSpacing N) *
        (Real.sqrt 2 * ‖psiCoeff (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k‖) ≥
      (|α| / 12) * 4 * ((7 / Real.sqrt Real.pi) / (k.1 : ℝ) ^ 3) := by
    rw [hpsi]
    calc (|α| / 12) * 4 * ((7 / Real.sqrt Real.pi) / (k.1 : ℝ) ^ 3)
        ≤ (|α| / 12) * ‖4 * Complex.I * Complex.exp _ + _ - _ - 6 * Complex.I‖ *
            (Real.sqrt (latticeSpacing N) * |(ofSiteSeq N s 0 _).coeff k|) := by gcongr
      _ = Real.sqrt (latticeSpacing N) * ((|α| / 12) * ‖_‖ * |(ofSiteSeq N s 0 _).coeff k|) := by
            ring
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  calc (7 / (3 * Real.sqrt (2 * Real.pi))) * |α| / (k.1 : ℝ) ^ 3
      = (Real.sqrt 2)⁻¹ * ((|α| / 12) * 4 * ((7 / Real.sqrt Real.pi) / (k.1 : ℝ) ^ 3)) := by
          rw [h2pi]; field_simp [hsq2.ne', hpi.ne']; ring
    _ ≤ (Real.sqrt 2)⁻¹ * (Real.sqrt (latticeSpacing N) *
          (Real.sqrt 2 * ‖psiCoeff (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k‖)) :=
        mul_le_mul_of_nonneg_left hmult (inv_nonneg.2 hsq2.le)
    _ = Real.sqrt (latticeSpacing N) *
          ‖psiCoeff (dbcZ10 N hs1 a α (phiZeroDatum s) (Real.pi / 2)) k‖ := by
        field_simp [hsq2.ne']

lemma dbcZ10_real_smul (N : ℕ) {s : ℝ} (hs : 1 / 2 < s) (a α c : ℝ)
    (φ₀ : AnalyticCircleSobolev s 0) (t : ℝ) :
    dbcZ10 N hs a α (c • φ₀) t = (c ^ 2) • dbcZ10 N hs a α φ₀ t := by
  have hz : gridEmbed N hs le_rfl (c • φ₀) = c • gridEmbed N hs le_rfl φ₀ :=
    (gridEmbed N hs le_rfl).map_smul c φ₀
  rw [dbcZ10_def, dbcZ10_def, hz, map_smul,
    (isHomogHamClass_chi10Skew N s 0 α).hamiltonianVectorField_smul,
    (isHomogHamClass_chi10Skew N s 0 α).hamiltonianVectorField_smul,
    map_smul, ← smul_sub]

/-- Single-mode lower bound relating `‖psiCoeff w k‖` and the discrete `H^{r,0}` norm `‖w‖`. -/
theorem norm_psiCoeff_le_norm {N : ℕ} {r : ℝ} (w : PhaseSpace N r 0) (k : LatticeIdx N) :
    Real.sqrt 2 * Real.sqrt (latticeSpacing N) * modeBracket k.1 ^ r * ‖psiCoeff w k‖ ≤ ‖w‖ := by
  have hμ : 0 < latticeSpacing N := latticeSpacing_pos N
  have hmb : 0 < modeBracket k.1 := modeBracket_pos k.1
  have hpsi_sq : 2 * ‖psiCoeff w k‖ ^ 2 = w.1.coeff k ^ 2 + w.2.coeff k ^ 2 := by
    rw [psiCoeff_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt zero_le_two, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im, mul_zero, zero_mul, sub_zero,
      one_mul, add_zero, zero_add]
    ring
  have hwt_sq : modeBracket k.1 ^ (2 * r) = (modeBracket k.1 ^ r) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hmb.le, mul_comm]
  have hsingle : latticeSpacing N * (modeBracket k.1 ^ (2 * r) * (2 * ‖psiCoeff w k‖ ^ 2)) ≤
      ‖w‖ ^ 2 := by
    rw [PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq, ← mul_add,
      ← Finset.sum_add_distrib]
    simp only [mul_zero]
    refine mul_le_mul_of_nonneg_left ?_ hμ.le
    calc modeBracket k.1 ^ (2 * r) * (2 * ‖psiCoeff w k‖ ^ 2)
        = sobolevWeight (2 * r) 0 k.1 * w.1.coeff k ^ 2 +
            sobolevWeight (2 * r) 0 k.1 * w.2.coeff k ^ 2 := by
          rw [sobolevWeight_def, zero_mul, Real.exp_zero, mul_one, hpsi_sq]; ring
      _ ≤ ∑ m : LatticeIdx N, (sobolevWeight (2 * r) 0 m.1 * w.1.coeff m ^ 2 +
            sobolevWeight (2 * r) 0 m.1 * w.2.coeff m ^ 2) :=
          Finset.single_le_sum (fun m _ ↦ add_nonneg
            (mul_nonneg (sobolevWeight_pos _ _ _).le (sq_nonneg _))
            (mul_nonneg (sobolevWeight_pos _ _ _).le (sq_nonneg _))) (Finset.mem_univ k)
  have hsq : (Real.sqrt 2 * Real.sqrt (latticeSpacing N) * modeBracket k.1 ^ r *
      ‖psiCoeff w k‖) ^ 2 ≤ ‖w‖ ^ 2 := by
    calc (Real.sqrt 2 * Real.sqrt (latticeSpacing N) * modeBracket k.1 ^ r * ‖psiCoeff w k‖) ^ 2
        = (Real.sqrt 2 ^ 2 * Real.sqrt (latticeSpacing N) ^ 2) *
            ((modeBracket k.1 ^ r) ^ 2 * ‖psiCoeff w k‖ ^ 2) := by ring
      _ = (2 * latticeSpacing N) * (modeBracket k.1 ^ (2 * r) * ‖psiCoeff w k‖ ^ 2) := by
          rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hμ.le, ← hwt_sq]
      _ = latticeSpacing N * (modeBracket k.1 ^ (2 * r) * (2 * ‖psiCoeff w k‖ ^ 2)) := by ring
      _ ≤ ‖w‖ ^ 2 := hsingle
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg w) two_ne_zero).1 hsq

/-- Subset `Finset` lower bound relating `∑ k ∈ S, [k]^{2r} · 2 ‖psiCoeff w k‖²` and `‖w‖²`. -/
theorem mul_sum_psiCoeff_sq_le_norm_sq {N : ℕ} {r : ℝ} (w : PhaseSpace N r 0)
    (S : Finset (LatticeIdx N)) :
    latticeSpacing N * ∑ k ∈ S, modeBracket k.1 ^ (2 * r) * (2 * ‖psiCoeff w k‖ ^ 2) ≤ ‖w‖ ^ 2 := by
  have hμ : 0 ≤ latticeSpacing N := (latticeSpacing_pos N).le
  rw [PhaseSpace.norm_sq_eq, WeightedSeq.norm_sq_eq, WeightedSeq.norm_sq_eq, ← mul_add,
    ← Finset.sum_add_distrib]
  simp only [mul_zero]
  refine mul_le_mul_of_nonneg_left ?_ hμ
  calc ∑ k ∈ S, modeBracket k.1 ^ (2 * r) * (2 * ‖psiCoeff w k‖ ^ 2)
      = ∑ k ∈ S, (sobolevWeight (2 * r) 0 k.1 * w.1.coeff k ^ 2 +
          sobolevWeight (2 * r) 0 k.1 * w.2.coeff k ^ 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpsi_sq : 2 * ‖psiCoeff w k‖ ^ 2 = w.1.coeff k ^ 2 + w.2.coeff k ^ 2 := by
          rw [psiCoeff_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            div_pow, Real.sq_sqrt zero_le_two, Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im, mul_zero, zero_mul,
            sub_zero, one_mul, add_zero, zero_add]
          ring
        rw [sobolevWeight_def, zero_mul, Real.exp_zero, mul_one, hpsi_sq]; ring
    _ ≤ ∑ k : LatticeIdx N, (sobolevWeight (2 * r) 0 k.1 * w.1.coeff k ^ 2 +
          sobolevWeight (2 * r) 0 k.1 * w.2.coeff k ^ 2) :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ add_nonneg
          (mul_nonneg (sobolevWeight_pos _ _ _).le (sq_nonneg _))
          (mul_nonneg (sobolevWeight_pos _ _ _).le (sq_nonneg _))

end SpectralAliasing

end Papers.arxiv_0802_2211

end
