module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit Aharonov, Michael Ben-Or, Fernando G.
   S. L. Brandao, Or Sattath, "The Pursuit of Uniqueness: Extending Valiant-Vazirani Theorem to
   the Probabilistic and Quantum Settings", arXiv:0810.4840, https://arxiv.org/abs/0810.4840,
   DOI: https://doi.org/10.22331/q-2022-03-17-668. Original paper copyright (c) 2008 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0810_4840.HamiltonianVerifier

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0810_4840.Binomial
import Papers.arxiv_0810_4840.MarriottWatrousMix
import Papers.arxiv_0810_4840.UQMA
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# `UQMA` and `PGQMA` Containment for 1-D Local Hamiltonians

This module proves that the 1-D Unique Local Hamiltonian problem `OneDULH d hd` lies in
`PromiseUQMA` (`unique_qma.tex:980`, Lemma `ULHcomplete` containment direction) and that the
1-D Poly-Gapped Local Hamiltonian problem `OneDPGLH d hd` lies in `PromisePGQMA`
(`unique_qma.tex:1007-1011`), unconditionally for every local dimension `d ≥ 2`.

## Main results

- `OneDULH_mem_PromiseUQMA`: `OneDULH d hd ∈ PromiseUQMA (encOneDLocalHamInst d)`.
- `OneDPGLH_mem_PromisePGQMA`: `OneDPGLH d hd ∈ PromisePGQMA (encOneDPGLHInst d)`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators InnerProductSpace

section ApproximationBounds

private theorem cube_le_four_pow (L : ℕ) : L ^ 3 ≤ 4 ^ L := by
  induction L with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | k
    · norm_num
    · norm_num
    · conv_rhs => rw [pow_succ']
      have h1 : (k + 1 + 1 + 1) ^ 3 ≤ 4 * (k + 1 + 1) ^ 3 := by
        have : 0 ≤ 3 * k ^ 3 + 15 * k ^ 2 + 21 * k + 5 := by positivity
        nlinarith
      exact h1.trans (Nat.mul_le_mul_left 4 ih)

private theorem two_pow_hamPrec_ge (L : ℕ) : 256 * L ^ 3 ≤ 2 ^ hamPrec L := by
  rw [hamPrec_eq]
  have hpow : 2 ^ (2 * L + 8) = 256 * 4 ^ L := by
    rw [pow_add, pow_mul]; norm_num; ring
  rw [hpow]
  exact Nat.mul_le_mul_left 256 (cube_le_four_pow L)

private theorem norm_approxOneDHam_sub_le {d : ℕ} (inst : OneDLocalHamInst d) (L : ℕ)
    (hL_enc : (encOneDLocalHamInst d inst).length ≤ L)
    (hcap : ∀ j : Fin inst.terms.length, termNormBound inst.terms[j] ≤ (inst.normCap : ℚ))
    (φ : Qudits inst.sites d) :
    ‖(approxOneDHam L inst - evalOneDHam inst) φ‖ ≤ (1 : ℝ) / (32 * (L : ℝ)) * ‖φ‖ := by
  have hL_pos : 1 ≤ L := (one_le_encOneDLocalHamInst inst).trans hL_enc
  have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hcap_le : inst.normCap ≤ L := (normCap_le_encOneDLocalHamInst inst).trans hL_enc
  have hflat_le : (flattenHamTerms inst).length ≤ 2 * L :=
    (length_flattenHamTerms_le inst).trans (Nat.mul_le_mul_left 2 hL_enc)
  have hdiff_list : ∀ (ts : List (HamElemTerm d)),
      (∀ t ∈ ts, (t.2.2.2.1 = 0 ∨ t.2.1 ≠ t.2.2.1) ∧ |(t.2.2.2.2.2 : ℝ)| ≤ (L : ℝ)) →
      ‖((ts.map fun t =>
          ((((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℤ) : ℝ) /
            (2 : ℝ) ^ (hamPrec L) : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum -
        (ts.map fun t => ((elemTermCoeff t : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum) φ‖ ≤
      (ts.length : ℝ) * ((2 + (L : ℝ)) / (2 : ℝ) ^ (hamPrec L)) * ‖φ‖ := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hsplit :
          ((((((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℤ) : ℝ) /
              (2 : ℝ) ^ (hamPrec L) : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t +
            (ts.map fun t =>
              ((((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℤ) : ℝ) /
                (2 : ℝ) ^ (hamPrec L) : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum) -
          (((elemTermCoeff t : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t +
            (ts.map fun t =>
              ((elemTermCoeff t : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum)) φ =
          (((((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℤ) : ℝ) /
              (2 : ℝ) ^ (hamPrec L) - elemTermCoeff t : ℝ) : ℂ) •
            evalHamElemOp (n := inst.sites) t φ) +
          ((ts.map fun t =>
              ((((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℤ) : ℝ) /
                (2 : ℝ) ^ (hamPrec L) : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum -
            (ts.map fun t =>
              ((elemTermCoeff t : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum) φ := by
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          Complex.ofReal_sub, sub_smul]
        abel
      rw [hsplit]
      obtain ⟨hrc, hb⟩ := hts t List.mem_cons_self
      have h1 : ‖(((((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℤ) : ℝ) /
              (2 : ℝ) ^ (hamPrec L) - elemTermCoeff t : ℝ) : ℂ) •
            evalHamElemOp (n := inst.sites) t φ)‖ ≤
          ((2 + (L : ℝ)) / (2 : ℝ) ^ (hamPrec L)) * ‖φ‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have herr : |(approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℝ) /
            (2 : ℝ) ^ (hamPrec L) - elemTermCoeff t| ≤ (2 + (L : ℝ)) / (2 : ℝ) ^ (hamPrec L) := by
          refine (abs_approxQSqrt2_div_sub_le (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2).trans ?_
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        calc |(approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℝ) / (2 : ℝ) ^ (hamPrec L) -
              elemTermCoeff t| * ‖evalHamElemOp (n := inst.sites) t φ‖
            ≤ ((2 + (L : ℝ)) / (2 : ℝ) ^ (hamPrec L)) * ‖evalHamElemOp (n := inst.sites) t φ‖ :=
              mul_le_mul_of_nonneg_right herr (norm_nonneg _)
          _ ≤ ((2 + (L : ℝ)) / (2 : ℝ) ^ (hamPrec L)) * ‖φ‖ :=
              mul_le_mul_of_nonneg_left (norm_evalHamElemOp_le t hrc φ) (by positivity)
      have h2 := ih fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ ((2 + (L : ℝ)) / (2 : ℝ) ^ (hamPrec L)) * ‖φ‖ +
            (ts.length : ℝ) * ((2 + (L : ℝ)) / (2 : ℝ) ^ (hamPrec L)) * ‖φ‖ := add_le_add h1 h2
        _ = ((ts.length : ℝ) + 1) * ((2 + (L : ℝ)) / (2 : ℝ) ^ (hamPrec L)) * ‖φ‖ := by ring
  have hprops : ∀ t ∈ flattenHamTerms inst,
      (t.2.2.2.1 = 0 ∨ t.2.1 ≠ t.2.2.1) ∧ |(t.2.2.2.2.2 : ℝ)| ≤ (L : ℝ) := by
    intro t ht
    obtain ⟨_, hrc, hnb⟩ := mem_flattenHamTerms_props inst ht
    have hb := (hnb hcap).2.1
    have hc : (inst.normCap : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcap_le
    exact ⟨hrc, hb.trans hc⟩
  have hmain := hdiff_list (flattenHamTerms inst) hprops
  rw [← evalOneDHam_eq_sum_flatten inst] at hmain
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hfl_r : ((flattenHamTerms inst).length : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hflat_le
  have h2p_ge : 256 * (L : ℝ) ^ 3 ≤ (2 : ℝ) ^ (hamPrec L) := by
    have := two_pow_hamPrec_ge L
    exact_mod_cast this
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (hamPrec L) := by positivity
  have hL_pos_r : (0 : ℝ) < 32 * (L : ℝ) := by positivity
  calc ((flattenHamTerms inst).length : ℝ) * ((2 + (L : ℝ)) / (2 : ℝ) ^ (hamPrec L))
      ≤ (2 * (L : ℝ)) * ((2 + (L : ℝ)) / (2 : ℝ) ^ (hamPrec L)) :=
        mul_le_mul_of_nonneg_right hfl_r (by positivity)
    _ ≤ 1 / (32 * (L : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ h2p_pos hL_pos_r]
        nlinarith

private theorem abs_approxMid_sub_le (L : ℕ) (hL : 1 ≤ L) (a b : ℚ) :
    |approxMid L a b - hamClampedMid L a b| ≤ (1 : ℝ) / (32 * (L : ℝ)) := by
  refine (abs_hamMidWeight_div_sub_le L a b).trans ?_
  have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h2p_ge : 256 * (L : ℝ) ^ 3 ≤ (2 : ℝ) ^ (hamPrec L) := by
    exact_mod_cast two_pow_hamPrec_ge L
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hL2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hL3 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by nlinarith
  nlinarith

private theorem abs_approxMid_le (L : ℕ) (a b : ℚ) :
    |approxMid L a b| ≤ ((L * L + 2 : ℕ) : ℝ) := by
  rw [approxMid_eq]
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (hamPrec L) := by positivity
  rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p]
  have h := hamMidWeight_natAbs_le L a b
  have hr : ((hamMidWeight L a b).natAbs : ℝ) ≤ (((L * L + 2) * 2 ^ hamPrec L : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
  have habs : |(hamMidWeight L a b : ℝ)| = ((hamMidWeight L a b).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rwa [habs]

private theorem norm_evalOneDHam_le_sq {d : ℕ} (inst : OneDLocalHamInst d) (L : ℕ)
    (hL_enc : (encOneDLocalHamInst d inst).length ≤ L)
    (hcap : ∀ j : Fin inst.terms.length, termNormBound inst.terms[j] ≤ (inst.normCap : ℚ))
    (φ : Qudits inst.sites d) :
    ‖evalOneDHam inst φ‖ ≤ ((L * L : ℕ) : ℝ) * ‖φ‖ := by
  have ht : (inst.terms.length : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (terms_length_le_encOneDLocalHamInst inst).trans hL_enc
  have hc : (inst.normCap : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (normCap_le_encOneDLocalHamInst inst).trans hL_enc
  refine (norm_evalOneDHam_le inst hcap φ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Nat.cast_mul]
  exact mul_le_mul ht hc (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem hamClampedMid_eq_half (L : ℕ) (a b : ℚ) :
    hamClampedMid L a b =
      (max (-(((L * L : ℕ) : ℝ) + 1)) (min (((L * L : ℕ) : ℝ) + 1) (a : ℝ)) +
       max (-(((L * L : ℕ) : ℝ) + 1)) (min (((L * L : ℕ) : ℝ) + 2) (b : ℝ))) / 2 := by
  rw [hamClampedMid_eq]
  have h1 : ((L * L + 1 : ℕ) : ℝ) = ((L * L : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2 : ((L * L + 2 : ℕ) : ℝ) = ((L * L : ℕ) : ℝ) + 2 := by push_cast; ring
  rw [h1, h2]

private theorem hamClampedMid_yes_low {L : ℕ} (hL : 1 ≤ L) {a b : ℚ} {E₀ : ℝ}
    (hgap : (1 : ℝ) / (L : ℝ) ≤ (b : ℝ) - (a : ℝ))
    (hE_lo : -((L * L : ℕ) : ℝ) ≤ E₀) (hE_hi : E₀ ≤ ((L * L : ℕ) : ℝ))
    (hEa : E₀ ≤ (a : ℝ)) :
    (1 : ℝ) / (2 * (L : ℝ)) ≤ hamClampedMid L a b - E₀ := by
  have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hgap_pos : (0 : ℝ) < 1 / (L : ℝ) := by positivity
  have hhalf_le : (1 : ℝ) / (2 * (L : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [hamClampedMid_eq_half]
  set B1 : ℝ := ((L * L : ℕ) : ℝ) + 1
  set B2 : ℝ := ((L * L : ℕ) : ℝ) + 2
  have ha_gt : -B1 ≤ (a : ℝ) := by linarith
  have hb_gt : -B1 ≤ (b : ℝ) := by linarith
  rcases le_or_gt (a : ℝ) B1 with ha1 | ha1
  · rw [min_eq_right ha1, max_eq_right ha_gt]
    rcases le_or_gt (b : ℝ) B2 with hb2 | hb2
    · rw [min_eq_right hb2, max_eq_right hb_gt]
      have hdiv : (1 : ℝ) / (2 * (L : ℝ)) = ((1 : ℝ) / (L : ℝ)) / 2 := by ring
      linarith
    · rw [min_eq_left hb2.le, max_eq_right (by linarith : -B1 ≤ B2)]
      linarith
  · rw [min_eq_left ha1.le, max_eq_right (by linarith : -B1 ≤ B1)]
    have hb_ge_B1 : B1 ≤ min B2 (b : ℝ) := le_min (by linarith) (by linarith)
    have hb_cl : B1 ≤ max (-B1) (min B2 (b : ℝ)) := hb_ge_B1.trans (le_max_right _ _)
    linarith

private theorem hamClampedMid_yes_high {L : ℕ} (hL : 1 ≤ L) {a b : ℚ} {E₀ E₁ : ℝ}
    (hgap : (1 : ℝ) / (L : ℝ) ≤ (b : ℝ) - (a : ℝ))
    (hE₀_lo : -((L * L : ℕ) : ℝ) ≤ E₀) (hE₁_hi : E₁ ≤ ((L * L : ℕ) : ℝ))
    (hEa : E₀ ≤ (a : ℝ)) (hEb : (b : ℝ) < E₁) :
    (1 : ℝ) / (2 * (L : ℝ)) ≤ E₁ - hamClampedMid L a b := by
  have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hgap_pos : (0 : ℝ) < 1 / (L : ℝ) := by positivity
  rw [hamClampedMid_eq_half]
  set B1 : ℝ := ((L * L : ℕ) : ℝ) + 1
  set B2 : ℝ := ((L * L : ℕ) : ℝ) + 2
  have ha_lo : -B1 ≤ (a : ℝ) := by linarith
  have ha_hi : (a : ℝ) ≤ B1 := by linarith
  have hb_lo : -B1 ≤ (b : ℝ) := by linarith
  have hb_hi : (b : ℝ) ≤ B2 := by linarith
  rw [min_eq_right ha_hi, max_eq_right ha_lo, min_eq_right hb_hi, max_eq_right hb_lo]
  have hdiv : (1 : ℝ) / (2 * (L : ℝ)) = ((1 : ℝ) / (L : ℝ)) / 2 := by ring
  linarith

private theorem hamClampedMid_no {L : ℕ} (hL : 1 ≤ L) {a b : ℚ} {E₀ : ℝ}
    (hgap : (1 : ℝ) / (L : ℝ) ≤ (b : ℝ) - (a : ℝ))
    (hE_lo : -((L * L : ℕ) : ℝ) ≤ E₀) (hE_hi : E₀ ≤ ((L * L : ℕ) : ℝ))
    (hEb : (b : ℝ) < E₀) :
    (1 : ℝ) / (4 * (L : ℝ)) ≤ E₀ - hamClampedMid L a b := by
  have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hgap_pos : (0 : ℝ) < 1 / (L : ℝ) := by positivity
  have hq_le : (1 : ℝ) / (4 * (L : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hh_le : (1 : ℝ) / (2 * (L : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [hamClampedMid_eq_half]
  set B1 : ℝ := ((L * L : ℕ) : ℝ) + 1
  set B2 : ℝ := ((L * L : ℕ) : ℝ) + 2
  have hb_hi : (b : ℝ) ≤ B2 := by linarith
  have ha_hi : (a : ℝ) ≤ B1 := by linarith
  rw [min_eq_right ha_hi, min_eq_right hb_hi]
  rcases le_or_gt (b : ℝ) (-((L * L : ℕ) : ℝ) - 1 / (2 * (L : ℝ))) with hb_low | hb_low
  · have h1 : max (-B1) (b : ℝ) ≤ -((L * L : ℕ) : ℝ) - 1 / (2 * (L : ℝ)) :=
      max_le (by linarith) hb_low
    have h2 : max (-B1) (a : ℝ) ≤ -((L * L : ℕ) : ℝ) - 1 / (2 * (L : ℝ)) :=
      max_le (by linarith) (by linarith)
    have : (1 : ℝ) / (4 * (L : ℝ)) ≤ 1 / (2 * (L : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  · have hb_gt : -B1 ≤ (b : ℝ) := by linarith
    rw [max_eq_right hb_gt]
    rcases le_or_gt (-B1) (a : ℝ) with ha_ge | ha_lt
    · rw [max_eq_right ha_ge]
      have hdiv : (1 : ℝ) / (2 * (L : ℝ)) = ((1 : ℝ) / (L : ℝ)) / 2 := by ring
      have : (1 : ℝ) / (4 * (L : ℝ)) ≤ 1 / (2 * (L : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · rw [max_eq_left ha_lt.le]
      linarith

end ApproximationBounds

/-! ### Spectral Correspondence for `hamBaseVerifier` -/

section SpectralCorrespondence

private theorem eigenvalues_hamBaseVerifier {α : Type} {enc : α ↪ List Bool} {d : ℕ} (hd : 2 ≤ d)
    (proj : α → OneDLocalHamInst d)
    (hproj : ComputableInPolyTime proj enc (encOneDLocalHamInst d)) (a : α)
    (hL_enc : (encOneDLocalHamInst d (proj a)).length ≤ (enc a).length)
    (hv : (proj a).IsValid) :
    let L := (enc a).length
    let inst := proj a
    let V := hamBaseVerifier hd proj hproj
    let hApprox := isSymmetric_approxOneDHam L inst
    let hM := finrank_qudits inst.sites d
    let hdim := inst.one_lt_dim hd hv
    topEigenvalue (V.isSymmetric_acceptOp (enc a)) =
      (1 / 2 : ℝ) + hamBeta L * (approxMid L inst.a inst.b -
        minEigenvalue hApprox hM (by omega)) ∧
    secondEigenvalue (V.isSymmetric_acceptOp (enc a)) =
      (1 / 2 : ℝ) + hamBeta L * (approxMid L inst.a inst.b -
        secondMinEigenvalue hApprox hM hdim) := by
  intro L inst V hApprox hM hdim
  have hL_pos : 1 ≤ L := (one_le_encOneDLocalHamInst inst).trans hL_enc
  have hL_sites : inst.sites ≤ L + 1 := by
    have ht : inst.terms.length ≤ (encOneDLocalHamInst d inst).length :=
      terms_length_le_encOneDLocalHamInst inst
    have hL' : (encOneDLocalHamInst d inst).length ≤ L := hL_enc
    rw [OneDLocalHamInst.sites_eq]; omega
  let l := V.witnessLength L
  let N := 2 ^ l
  let M := d ^ inst.sites
  have hN : Module.finrank ℂ (Qubits l) = N := finrank_qubits l
  let E_iso : Qudits inst.sites d →ₗᵢ[ℂ] Qubits l := quditEmbed hd L inst.sites hL_sites
  let E : Qudits inst.sites d →ₗ[ℂ] Qubits l := E_iso.toLinearMap
  let Op : Qudits inst.sites d →ₗ[ℂ] Qudits inst.sites d :=
    (((1 / 2 : ℝ) + hamBeta L * approxMid L inst.a inst.b : ℝ) : ℂ) • LinearMap.id -
    ((hamBeta L : ℝ) : ℂ) • approxOneDHam L inst
  have hOp_eq : V.acceptOp (enc a) = E ∘ₗ Op ∘ₗ E.adjoint :=
    acceptOp_hamBaseVerifier hd proj hproj a hL_enc hv.2.2.2
  have hE_adj_E (u : Qudits inst.sites d) : E.adjoint (E u) = u := by
    apply ext_inner_right ℂ
    intro v
    rw [LinearMap.adjoint_inner_left]
    exact E_iso.inner_map_map u v
  have hMN : M ≤ N := by
    have hfin : Module.finrank ℂ (LinearMap.range E) = M := by
      rw [LinearMap.finrank_range_of_inj E_iso.injective, hM]
    have hle := Submodule.finrank_le (LinearMap.range E)
    omega
  have hneg_approx : (-approxOneDHam L inst).IsSymmetric := fun x y => by
    simp [hApprox x y]
  let bA := hneg_approx.eigenvectorBasis hM
  let E_val : Fin M → ℝ := nthMinEigenvalue hApprox hM
  have hE_mono : Monotone E_val := nthMinEigenvalue_mono hApprox hM
  have hE_eig (k : Fin M) : approxOneDHam L inst (bA k) = ((E_val k : ℝ) : ℂ) • bA k := by
    have h := hneg_approx.apply_eigenvectorBasis hM k
    have h1 := congrArg Neg.neg h
    simp only [LinearMap.neg_apply, neg_neg] at h1
    dsimp only [E_val, bA]
    rw [h1, ← neg_smul, nthMinEigenvalue_eq_neg_eigenvalues hApprox hneg_approx hM k,
      Complex.ofReal_neg]; rfl
  have hOp_eig (k : Fin M) :
      Op (bA k) = (((1 / 2 : ℝ) + hamBeta L * (approxMid L inst.a inst.b - E_val k) : ℝ) : ℂ) •
        bA k := by
    simp only [Op, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hE_eig k,
      smul_smul, ← sub_smul]
    congr 1; push_cast; ring
  have hmu_pos (k : Fin M) :
      (0 : ℝ) ≤ (1 / 2 : ℝ) + hamBeta L * (approxMid L inst.a inst.b - E_val k) := by
    have hnorm_approx (φ : Qudits inst.sites d) :
        ‖approxOneDHam L inst φ‖ ≤ (((L * L : ℕ) : ℝ) + 1) * ‖φ‖ := by
      have h1 := norm_approxOneDHam_sub_le inst L hL_enc hv.2.2.2 φ
      have h2 := norm_evalOneDHam_le_sq inst L hL_enc hv.2.2.2 φ
      have h3 : (1 : ℝ) / (32 * (L : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
        linarith
      have hsplit : approxOneDHam L inst φ =
          (approxOneDHam L inst - evalOneDHam inst) φ + evalOneDHam inst φ := by
        simp [LinearMap.sub_apply]
      rw [hsplit]
      calc ‖(approxOneDHam L inst - evalOneDHam inst) φ + evalOneDHam inst φ‖
          ≤ ‖(approxOneDHam L inst - evalOneDHam inst) φ‖ + ‖evalOneDHam inst φ‖ := norm_add_le _ _
        _ ≤ (1 / (32 * (L : ℝ))) * ‖φ‖ + ((L * L : ℕ) : ℝ) * ‖φ‖ := add_le_add h1 h2
        _ ≤ 1 * ‖φ‖ + ((L * L : ℕ) : ℝ) * ‖φ‖ := by gcongr
        _ = (((L * L : ℕ) : ℝ) + 1) * ‖φ‖ := by ring
    have hEk : |E_val k| ≤ ((L * L : ℕ) : ℝ) + 1 :=
      abs_nthMinEigenvalue_le hApprox hM hnorm_approx k
    have hmid : |approxMid L inst.a inst.b| ≤ ((L * L + 2 : ℕ) : ℝ) :=
      abs_approxMid_le L inst.a inst.b
    have hdiff_abs : |approxMid L inst.a inst.b - E_val k| ≤ 2 * ((L : ℝ) ^ 2) + 3 := by
      calc |approxMid L inst.a inst.b - E_val k|
          ≤ |approxMid L inst.a inst.b| + |E_val k| := abs_sub _ _
        _ ≤ ((L * L + 2 : ℕ) : ℝ) + (((L * L : ℕ) : ℝ) + 1) := add_le_add hmid hEk
        _ = 2 * ((L : ℝ) ^ 2) + 3 := by push_cast; ring
    have h2M : 4 * L + 4 ≤ 2 ^ hamMBits L := by
      rw [hamMBits_eq]
      have h1 : 2 * L + 2 ≤ 2 ^ Nat.clog 2 (2 * L + 2) := Nat.le_pow_clog (by norm_num) _
      rw [pow_succ]; omega
    have hden_ge : (1024 : ℝ) * ((L : ℝ) + 1) ^ 3 ≤ ((16 * 2 ^ (3 * hamMBits L) : ℕ) : ℝ) := by
      have h1 : 64 * (L + 1) ^ 3 ≤ 2 ^ (3 * hamMBits L) := by
        rw [mul_comm 3, pow_mul]
        have : 4 * (L + 1) ≤ 2 ^ hamMBits L := by omega
        calc 64 * (L + 1) ^ 3 = (4 * (L + 1)) ^ 3 := by ring
          _ ≤ (2 ^ hamMBits L) ^ 3 := Nat.pow_le_pow_left this 3
      have h2 : 1024 * (L + 1) ^ 3 ≤ 16 * 2 ^ (3 * hamMBits L) := by omega
      exact_mod_cast h2
    have hbeta_mul : hamBeta L * |approxMid L inst.a inst.b - E_val k| ≤ 1 / 2 := by
      rw [hamBeta_eq]
      rw [inv_mul_le_iff₀ (by positivity)]
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith
    have := (abs_le.mp hdiff_abs).1
    have h1 := neg_abs_le (approxMid L inst.a inst.b - E_val k)
    have h2 : -(hamBeta L * |approxMid L inst.a inst.b - E_val k|) ≤
        hamBeta L * (approxMid L inst.a inst.b - E_val k) := by
      have := mul_le_mul_of_nonneg_left h1 (hamBeta_pos L).le
      linarith
    linarith
  let S : Submodule ℂ (Qubits l) := LinearMap.range E
  have hS_dim : Module.finrank ℂ S = M := by
    rw [LinearMap.finrank_range_of_inj E_iso.injective, hM]
  have hO_dim : Module.finrank ℂ Sᗮ = N - M := by
    have := Submodule.finrank_add_finrank_orthogonal S
    omega
  let bO : OrthonormalBasis (Fin (N - M)) ℂ Sᗮ := stdOrthonormalBasis ℂ Sᗮ |>.reindex
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hO_dim]))
  let vec : Fin N → Qubits l := fun i =>
    if h : i.val < M then E (bA ⟨i.val, h⟩) else (bO ⟨i.val - M, by omega⟩ : Qubits l)
  let val : Fin N → ℝ := fun i =>
    if h : i.val < M then
      (1 / 2 : ℝ) + hamBeta L * (approxMid L inst.a inst.b - E_val ⟨i.val, h⟩)
    else 0
  have horth : Orthonormal ℂ vec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; dsimp only [vec]
      split_ifs with hi
      · change inner ℂ (E_iso (bA ⟨i.val, hi⟩)) (E_iso (bA ⟨i.val, hi⟩)) = 1
        rw [E_iso.inner_map_map, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), bA.orthonormal.1]; simp
      · rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        have hn : ‖(bO ⟨i.val - M, by omega⟩ : Qubits l)‖ = 1 := by
          change ‖Sᗮ.subtypeₗᵢ (bO ⟨i.val - M, by omega⟩)‖ = 1
          rw [Sᗮ.subtypeₗᵢ.norm_map, bO.orthonormal.1]
        rw [hn]; simp
    · rw [ite_eq_right hij]
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      dsimp only [vec]
      split_ifs with hi hj hj'
      · change inner ℂ (E_iso (bA ⟨i.val, hi⟩)) (E_iso (bA ⟨j.val, hj⟩)) = 0
        rw [E_iso.inner_map_map]
        exact bA.orthonormal.2 (by simp only [ne_eq, Fin.mk.injEq]; exact hne)
      · exact (Submodule.mem_orthogonal _ _).mp (bO _).2 _ ⟨bA _, rfl⟩
      · rw [← inner_conj_symm]
        have h0 : inner ℂ (E (bA ⟨j.val, hj'⟩)) (bO ⟨i.val - M, by omega⟩ : Qubits l) = 0 :=
          (Submodule.mem_orthogonal _ _).mp (bO _).2 _ ⟨bA _, rfl⟩
        rw [h0, map_zero]
      · exact bO.orthonormal.2 (by simp only [ne_eq, Fin.mk.injEq]; omega)
  let wBasis : OrthonormalBasis (Fin N) ℂ (Qubits l) :=
    OrthonormalBasis.mkOfOrthogonalEqBot horth (by
      rw [Submodule.orthogonal_eq_bot_iff]
      exact Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, hN]))
  have hanti : Antitone val := by
    intro i j hij
    have hle : i.val ≤ j.val := hij
    dsimp only [val]
    by_cases hi : i.val < M
    · rw [dite_eq_left hi]
      by_cases hj : j.val < M
      · rw [dite_eq_left hj]
        have := hE_mono (show (⟨i.val, hi⟩ : Fin M) ≤ ⟨j.val, hj⟩ from by
          rw [Fin.le_def]; exact hle)
        have hbp := (hamBeta_pos L).le
        nlinarith
      · rw [dite_eq_right hj]
        exact hmu_pos ⟨i.val, hi⟩
    · rw [dite_eq_right hi, dite_eq_right (by omega)]
  have heig (i : Fin N) : V.acceptOp (enc a) (wBasis i) = ((val i : ℝ) : ℂ) • wBasis i := by
    have hw : wBasis i = vec i := by simp [wBasis]
    rw [hw, hOp_eq]; dsimp only [vec, val]
    by_cases hi : i.val < M
    · rw [dite_eq_left hi, dite_eq_left hi]
      change E (Op (E.adjoint (E (bA ⟨i.val, hi⟩)))) = _
      rw [hE_adj_E, hOp_eig ⟨i.val, hi⟩, map_smul]
    · rw [dite_eq_right hi, dite_eq_right hi]
      have hker : E.adjoint (bO ⟨i.val - M, by omega⟩ : Qubits l) = 0 := by
        apply ext_inner_left ℂ; intro u
        rw [LinearMap.adjoint_inner_right, inner_zero_right]
        exact (Submodule.mem_orthogonal _ _).mp (bO _).2 _ ⟨u, rfl⟩
      change E (Op (E.adjoint (bO ⟨i.val - M, by omega⟩ : Qubits l))) = _
      rw [hker, map_zero, map_zero, Complex.ofReal_zero, zero_smul]
  have hevals := (V.isSymmetric_acceptOp (enc a)).eigenvalues_eq_of_eigenbasis hN wBasis hanti heig
  have htop : topEigenvalue (V.isSymmetric_acceptOp (enc a)) =
      (1 / 2 : ℝ) + hamBeta L * (approxMid L inst.a inst.b -
        minEigenvalue hApprox hM (by omega)) := by
    rw [topEigenvalue_eq_eigenvalues_zero, hevals]; dsimp only [val]
    rw [dite_eq_left (by omega : 0 < M)]; rfl
  have hsec : secondEigenvalue (V.isSymmetric_acceptOp (enc a)) =
      (1 / 2 : ℝ) + hamBeta L * (approxMid L inst.a inst.b -
        secondMinEigenvalue hApprox hM hdim) := by
    rw [secondEigenvalue_eq_of_one_lt _ (by omega : 1 < N), hevals]; dsimp only [val]
    rw [dite_eq_left hdim]; rfl
  exact ⟨htop, hsec⟩

end SpectralCorrespondence

/-! ### `OneDULH ∈ PromiseUQMA` and `OneDPGLH ∈ PromisePGQMA` -/

section ContainmentTheorems

/-- Unary polynomial-time half-denominator `H(L) = 1024 * (L + 1) * 8 ^ ⌈log₂(2L + 2)⌉` matching
`2 * H(L) = 16 * (L + 1) / hamBeta L`. -/
@[expose] def hamThreshHalfDen (L : ℕ) : ℕ :=
  1024 * (L + 1) * 8 ^ Nat.clog 2 (2 * L + 2)

private theorem computableInPolyTime_hamThreshHalfDen :
    ComputableInPolyTime hamThreshHalfDen encUnary encUnary := by
  have hpow : ComputableInPolyTime (fun L : ℕ => 8 ^ Nat.clog 2 (2 * L + 2)) encUnary encUnary :=
    ComputableInPolyTime.unary_pow_clog_const (by fun_prop) 8 2
  have hlin : ComputableInPolyTime (fun L : ℕ => 1024 * (L + 1)) encUnary encUnary := by fun_prop
  exact (ComputableInPolyTime.unary_mul.comp (hlin.prod hpow)).of_enc_eq fun _ => rfl

private theorem hamThreshHalfDen_pos (L : ℕ) : 1 ≤ hamThreshHalfDen L := by
  unfold hamThreshHalfDen
  have h1 : 1 ≤ 8 ^ Nat.clog 2 (2 * L + 2) := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem two_mul_hamThreshHalfDen_eq (L : ℕ) :
    ((2 * hamThreshHalfDen L : ℕ) : ℝ)⁻¹ = hamBeta L / (16 * ((L : ℝ) + 1)) := by
  have hpow : 2 ^ (3 * hamMBits L) = 8 * 8 ^ Nat.clog 2 (2 * L + 2) := by
    rw [hamMBits_eq]
    have h1 : 3 * (Nat.clog 2 (2 * L + 2) + 1) = 3 + 3 * Nat.clog 2 (2 * L + 2) := by ring
    rw [h1, pow_add, pow_mul]; norm_num
  have hnat : 2 * hamThreshHalfDen L = 16 * (L + 1) * (16 * 2 ^ (3 * hamMBits L)) := by
    unfold hamThreshHalfDen; rw [hpow]; ring
  rw [hnat, Nat.cast_mul, mul_inv, hamBeta_eq]
  push_cast
  ring

/-- **Containment direction of Lemma `ULHcomplete` (`unique_qma.tex:980`)**:
for every local dimension `d ≥ 2`, `OneDULH d hd ∈ PromiseUQMA`. -/
theorem OneDULH_mem_PromiseUQMA (d : ℕ) (hd : 2 ≤ d) :
    OneDULH d hd ∈ PromiseUQMA (encOneDLocalHamInst d) := by
  let a₁ : ℕ → ℕ := fun L => hamThreshHalfDen L - 1
  let a₂ : ℕ → ℕ := fun L => hamThreshHalfDen L + 1
  let q : ℕ → ℕ := fun L => 2 * hamThreshHalfDen L
  have hH := computableInPolyTime_hamThreshHalfDen
  have ha₁ : ComputableInPolyTime a₁ encUnary encUnary :=
    ComputableInPolyTime.unary_sub.comp (hH.prod (ComputableInPolyTime.const 1))
  have ha₂ : ComputableInPolyTime a₂ encUnary encUnary :=
    ComputableInPolyTime.unary_succ.comp hH
  have hq : ComputableInPolyTime q encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hH)
  have ha_lt : ∀ L, a₁ L < a₂ L := fun L => by
    have := hamThreshHalfDen_pos L; dsimp only [a₁, a₂]; omega
  have hq_pos : ∀ L, 0 < q L := fun L => by
    have := hamThreshHalfDen_pos L; dsimp only [q]; omega
  refine PromiseUQMAWith_subset_PromiseUQMA a₁ a₂ q ha₁ ha₂ hq ha_lt hq_pos ?_
  rw [PromiseUQMAWith_eq_PromiseUQMASpectralWith (fun L => by positivity)]
  let V := hamBaseVerifier hd (enc := encOneDLocalHamInst d) id ComputableInPolyTime.id'
  refine ⟨V, fun inst => ?_⟩
  let L := (encOneDLocalHamInst d inst).length
  have hL_pos : 1 ≤ L := one_le_encOneDLocalHamInst inst
  have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hstep_le : (1 : ℝ) / (16 * ((L : ℝ) + 1)) ≤ (1 : ℝ) / (8 * (L : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have ha₂_val : (a₂ L : ℝ) / (q L : ℝ) = (1 / 2 : ℝ) + hamBeta L / (16 * ((L : ℝ) + 1)) := by
    have hH_pos : (0 : ℝ) < (hamThreshHalfDen L : ℝ) := Nat.cast_pos.mpr (hamThreshHalfDen_pos L)
    have h1 := two_mul_hamThreshHalfDen_eq L
    dsimp only [a₂, q]
    push_cast at h1 ⊢
    rw [add_div, ← h1]
    have h2 : (hamThreshHalfDen L : ℝ) / (2 * (hamThreshHalfDen L : ℝ)) = 1 / 2 := by
      field_simp
    rw [h2, one_div, one_div]
  have ha₁_val : (a₁ L : ℝ) / (q L : ℝ) = (1 / 2 : ℝ) - hamBeta L / (16 * ((L : ℝ) + 1)) := by
    have hH1 : 1 ≤ hamThreshHalfDen L := hamThreshHalfDen_pos L
    have hH_pos : (0 : ℝ) < (hamThreshHalfDen L : ℝ) := Nat.cast_pos.mpr hH1
    have h1 := two_mul_hamThreshHalfDen_eq L
    dsimp only [a₁, q]
    rw [Nat.cast_sub hH1, Nat.cast_one]
    push_cast at h1 ⊢
    rw [sub_div, ← h1]
    have h2 : (hamThreshHalfDen L : ℝ) / (2 * (hamThreshHalfDen L : ℝ)) = 1 / 2 := by
      field_simp
    rw [h2, one_div, one_div]
  have hgap_inst (hv : inst.IsValid) : (1 : ℝ) / (L : ℝ) ≤ (inst.b : ℝ) - (inst.a : ℝ) := by
    have hg_le : (inst.invGap : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast invGap_le_length_encOneDLocalHamInst inst
    have hg_pos : (0 : ℝ) < (inst.invGap : ℝ) := Nat.cast_pos.mpr hv.2.1
    exact (one_div_le_one_div_of_le hg_pos hg_le).trans hv.2.2.1
  have hweyl (hv : inst.IsValid) (k : Fin (d ^ inst.sites)) :
      |nthMinEigenvalue (isSymmetric_approxOneDHam L inst) (finrank_qudits inst.sites d) k -
        nthMinEigenvalue (isSymmetric_evalOneDHam inst) (finrank_qudits inst.sites d) k| ≤
      (1 : ℝ) / (32 * (L : ℝ)) :=
    abs_nthMinEigenvalue_sub_le (isSymmetric_approxOneDHam L inst) (isSymmetric_evalOneDHam inst)
      (finrank_qudits inst.sites d) (norm_approxOneDHam_sub_le inst L le_rfl hv.2.2.2) k
  have hE_abs (hv : inst.IsValid) (k : Fin (d ^ inst.sites)) :
      |nthMinEigenvalue (isSymmetric_evalOneDHam inst) (finrank_qudits inst.sites d) k| ≤
        ((L * L : ℕ) : ℝ) :=
    abs_nthMinEigenvalue_le (isSymmetric_evalOneDHam inst) (finrank_qudits inst.sites d)
      (norm_evalOneDHam_le_sq inst L le_rfl hv.2.2.2) k
  constructor
  · rintro ⟨hv, hEa, hEb⟩
    obtain ⟨htop, hsec⟩ := eigenvalues_hamBaseVerifier hd id ComputableInPolyTime.id' inst le_rfl hv
    have hmid_err := abs_le.mp (abs_approxMid_sub_le L hL_pos inst.a inst.b)
    have hE0_err := abs_le.mp (hweyl hv ⟨0, by have := inst.one_lt_dim hd hv; omega⟩)
    have hE1_err := abs_le.mp (hweyl hv ⟨1, inst.one_lt_dim hd hv⟩)
    have hE0_bd := abs_le.mp (hE_abs hv ⟨0, by have := inst.one_lt_dim hd hv; omega⟩)
    have hE1_bd := abs_le.mp (hE_abs hv ⟨1, inst.one_lt_dim hd hv⟩)
    have hlow := hamClampedMid_yes_low hL_pos (hgap_inst hv) hE0_bd.1 hE0_bd.2 hEa
    have hhigh := hamClampedMid_yes_high hL_pos (hgap_inst hv) hE0_bd.1 hE1_bd.2 hEa hEb
    have hbp := (hamBeta_pos L).le
    dsimp only
    change (a₂ L : ℝ) / (q L : ℝ) ≤ _ ∧ _ ≤ (a₁ L : ℝ) / (q L : ℝ)
    rw [ha₂_val, ha₁_val, htop, hsec]
    have hmargin1 : (1 : ℝ) / (16 * ((L : ℝ) + 1)) ≤
        approxMid L inst.a inst.b -
          minEigenvalue (isSymmetric_approxOneDHam L inst) (finrank_qudits inst.sites d)
            (by have := inst.one_lt_dim hd hv; omega) := by
      have h1 : (1 : ℝ) / (8 * (L : ℝ)) ≤
          approxMid L inst.a inst.b -
            minEigenvalue (isSymmetric_approxOneDHam L inst) (finrank_qudits inst.sites d)
              (by have := inst.one_lt_dim hd hv; omega) := by
        rw [minEigenvalue_eq]
        have h32 : (1 : ℝ) / (2 * (L : ℝ)) - 1 / (32 * (L : ℝ)) - 1 / (32 * (L : ℝ)) ≥
            1 / (8 * (L : ℝ)) := by
          have hinv : (0 : ℝ) ≤ (L : ℝ)⁻¹ := by positivity
          have : (1 : ℝ) / (2 * (L : ℝ)) = (1 / 2 : ℝ) * (L : ℝ)⁻¹ := by ring
          have : (1 : ℝ) / (32 * (L : ℝ)) = (1 / 32 : ℝ) * (L : ℝ)⁻¹ := by ring
          have : (1 : ℝ) / (8 * (L : ℝ)) = (1 / 8 : ℝ) * (L : ℝ)⁻¹ := by ring
          nlinarith
        linarith [hlow, hmid_err.1, hE0_err.2]
      exact hstep_le.trans h1
    have hmargin2 : (1 : ℝ) / (16 * ((L : ℝ) + 1)) ≤
        secondMinEigenvalue (isSymmetric_approxOneDHam L inst) (finrank_qudits inst.sites d)
          (inst.one_lt_dim hd hv) - approxMid L inst.a inst.b := by
      have h1 : (1 : ℝ) / (8 * (L : ℝ)) ≤
          secondMinEigenvalue (isSymmetric_approxOneDHam L inst) (finrank_qudits inst.sites d)
            (inst.one_lt_dim hd hv) - approxMid L inst.a inst.b := by
        rw [secondMinEigenvalue_eq]
        have h32 : (1 : ℝ) / (2 * (L : ℝ)) - 1 / (32 * (L : ℝ)) - 1 / (32 * (L : ℝ)) ≥
            1 / (8 * (L : ℝ)) := by
          have hinv : (0 : ℝ) ≤ (L : ℝ)⁻¹ := by positivity
          have : (1 : ℝ) / (2 * (L : ℝ)) = (1 / 2 : ℝ) * (L : ℝ)⁻¹ := by ring
          have : (1 : ℝ) / (32 * (L : ℝ)) = (1 / 32 : ℝ) * (L : ℝ)⁻¹ := by ring
          have : (1 : ℝ) / (8 * (L : ℝ)) = (1 / 8 : ℝ) * (L : ℝ)⁻¹ := by ring
          nlinarith
        linarith [hhigh, hmid_err.2, hE1_err.1]
      exact hstep_le.trans h1
    constructor
    · have := mul_le_mul_of_nonneg_left hmargin1 hbp
      rw [mul_one_div] at this; dsimp only [L, id] at this ⊢; linarith
    · have := mul_le_mul_of_nonneg_left hmargin2 hbp
      rw [mul_one_div] at this; dsimp only [L, id] at this ⊢; linarith
  · rintro ⟨hv, hEb⟩
    obtain ⟨htop, _⟩ := eigenvalues_hamBaseVerifier hd id ComputableInPolyTime.id' inst le_rfl hv
    have hmid_err := abs_le.mp (abs_approxMid_sub_le L hL_pos inst.a inst.b)
    have hE0_err := abs_le.mp (hweyl hv ⟨0, by have := inst.one_lt_dim hd hv; omega⟩)
    have hE0_bd := abs_le.mp (hE_abs hv ⟨0, by have := inst.one_lt_dim hd hv; omega⟩)
    have hno := hamClampedMid_no hL_pos (hgap_inst hv) hE0_bd.1 hE0_bd.2 hEb
    have hbp := (hamBeta_pos L).le
    dsimp only
    change _ ≤ (a₁ L : ℝ) / (q L : ℝ)
    rw [ha₁_val, htop]
    have hmargin : (1 : ℝ) / (16 * ((L : ℝ) + 1)) ≤
        minEigenvalue (isSymmetric_approxOneDHam L inst) (finrank_qudits inst.sites d)
          (by have := inst.one_lt_dim hd hv; omega) - approxMid L inst.a inst.b := by
      have h1 : (1 : ℝ) / (8 * (L : ℝ)) ≤
          minEigenvalue (isSymmetric_approxOneDHam L inst) (finrank_qudits inst.sites d)
            (by have := inst.one_lt_dim hd hv; omega) - approxMid L inst.a inst.b := by
        rw [minEigenvalue_eq]
        have h32 : (1 : ℝ) / (4 * (L : ℝ)) - 1 / (32 * (L : ℝ)) - 1 / (32 * (L : ℝ)) ≥
            1 / (8 * (L : ℝ)) := by
          have hinv : (0 : ℝ) ≤ (L : ℝ)⁻¹ := by positivity
          have : (1 : ℝ) / (4 * (L : ℝ)) = (1 / 4 : ℝ) * (L : ℝ)⁻¹ := by ring
          have : (1 : ℝ) / (32 * (L : ℝ)) = (1 / 32 : ℝ) * (L : ℝ)⁻¹ := by ring
          have : (1 : ℝ) / (8 * (L : ℝ)) = (1 / 8 : ℝ) * (L : ℝ)⁻¹ := by ring
          nlinarith
        linarith [hno, hmid_err.2, hE0_err.1]
      exact hstep_le.trans h1
    have := mul_le_mul_of_nonneg_left hmargin hbp
    rw [mul_one_div] at this; dsimp only [L, id] at this ⊢; linarith

private theorem pglh_gap_frac_helper {L : ℕ} (hL : 1 ≤ L) :
    (1 : ℝ) / (2 * (L : ℝ)) ≤ (1 : ℝ) / (L : ℝ) - 1 / (32 * (L : ℝ)) - 1 / (32 * (L : ℝ)) := by
  have hinv : (0 : ℝ) ≤ (L : ℝ)⁻¹ := by positivity
  have h1 : (1 : ℝ) / (L : ℝ) = 1 * (L : ℝ)⁻¹ := by ring
  have h2 : (1 : ℝ) / (32 * (L : ℝ)) = (1 / 32 : ℝ) * (L : ℝ)⁻¹ := by ring
  have h3 : (1 : ℝ) / (2 * (L : ℝ)) = (1 / 2 : ℝ) * (L : ℝ)⁻¹ := by ring
  nlinarith

private theorem pglh_inv_poly_le_beta_div {L : ℕ} (hL : 1 ≤ L) :
    (((Polynomial.C 65536 * (Polynomial.X + Polynomial.C 1) ^ 4 : Polynomial ℕ).eval L : ℕ) : ℝ)⁻¹ ≤
      hamBeta L / (8 * (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hclog_le : 2 ^ hamMBits L ≤ 8 * (L + 1) := by
    rw [hamMBits_eq]
    have h1 : 2 ^ Nat.clog 2 (2 * L + 2) < 2 * (2 * L + 2) := by
      have h2 : 1 < 2 * L + 2 := by omega
      have hc : 0 < Nat.clog 2 (2 * L + 2) := Nat.clog_pos (by omega) h2
      have hlt := Nat.pow_pred_clog_lt_self 2 h2
      rw [Nat.pred_eq_sub_one] at hlt
      have hpow : 2 ^ Nat.clog 2 (2 * L + 2) = 2 * 2 ^ (Nat.clog 2 (2 * L + 2) - 1) := by
        conv_lhs => rw [show Nat.clog 2 (2 * L + 2) = (Nat.clog 2 (2 * L + 2) - 1) + 1 by omega,
          pow_succ, mul_comm]
      omega
    rw [pow_succ]; omega
  rw [hamBeta_eq]
  have h1 : 16 * 2 ^ (3 * hamMBits L) * (8 * L) ≤
      (Polynomial.C 65536 * (Polynomial.X + Polynomial.C 1) ^ 4 : Polynomial ℕ).eval L := by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    have hpow3 : 2 ^ (3 * hamMBits L) ≤ 512 * (L + 1) ^ 3 := by
      rw [mul_comm 3, pow_mul]
      calc (2 ^ hamMBits L) ^ 3 ≤ (8 * (L + 1)) ^ 3 := Nat.pow_le_pow_left hclog_le 3
        _ = 512 * (L + 1) ^ 3 := by ring
    have hLle : L ≤ L + 1 := Nat.le_succ L
    nlinarith [Nat.pow_le_pow_left hLle 3]
  have h1r : ((16 * 2 ^ (3 * hamMBits L) : ℕ) : ℝ) * (8 * (L : ℝ)) ≤
      (((Polynomial.C 65536 * (Polynomial.X + Polynomial.C 1) ^ 4 : Polynomial ℕ).eval L : ℕ) :
        ℝ) := by exact_mod_cast h1
  have hposA : (0 : ℝ) < ((16 * 2 ^ (3 * hamMBits L) : ℕ) : ℝ) * (8 * (L : ℝ)) := by positivity
  rw [div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ hposA h1r

private theorem one_lt_two_pow_hamBaseVerifier_witnessLength {α : Type} {enc : α ↪ List Bool}
    {d : ℕ} (hd : 2 ≤ d) (proj : α → OneDLocalHamInst d)
    (hproj : ComputableInPolyTime proj enc (encOneDLocalHamInst d)) (L : ℕ) :
    1 < 2 ^ (hamBaseVerifier hd proj hproj).witnessLength L := by
  have hq1 : 1 ≤ quditBits d := quditBits_pos hd
  have hwl : 1 ≤ (hamBaseVerifier hd proj hproj).witnessLength L := by
    rw [witnessLength_hamBaseVerifier]; nlinarith
  exact Nat.one_lt_pow (by omega) (by omega)

/-- **Containment direction of Lemma (`unique_qma.tex:1007-1011`)**:
for every local dimension `d ≥ 2`, `OneDPGLH d hd ∈ PromisePGQMA`. -/
theorem OneDPGLH_mem_PromisePGQMA (d : ℕ) (hd : 2 ≤ d) :
    OneDPGLH d hd ∈ PromisePGQMA (encOneDPGLHInst d) := by
  have hproj : ComputableInPolyTime (OneDPGLHInst.ham (d := d))
      (encOneDPGLHInst d) (encOneDLocalHamInst d) :=
    (ComputableInPolyTime.fst (encOneDLocalHamInst d) encRat).comp
      (ComputableInPolyTime.of_eq (f := fun inst : OneDPGLHInst d => (inst.ham, inst.delta))
        (encIn := encOneDPGLHInst d) (encOut := encPair (encOneDLocalHamInst d) encRat)
        fun _ => rfl)
  let V0 := hamBaseVerifier hd (enc := encOneDPGLHInst d) OneDPGLHInst.ham hproj
  let a₁ : ℕ → ℕ := fun L => hamThreshHalfDen L - 1
  let a₂ : ℕ → ℕ := fun L => hamThreshHalfDen L + 1
  let q : ℕ → ℕ := fun L => 2 * hamThreshHalfDen L
  let K : ℕ → ℕ := fun _ => 6
  have hH := computableInPolyTime_hamThreshHalfDen
  have ha₁ : ComputableInPolyTime a₁ encUnary encUnary :=
    ComputableInPolyTime.unary_sub.comp (hH.prod (ComputableInPolyTime.const 1))
  have ha₂ : ComputableInPolyTime a₂ encUnary encUnary :=
    ComputableInPolyTime.unary_succ.comp hH
  have hq : ComputableInPolyTime q encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hH)
  have hK : ComputableInPolyTime K encUnary encUnary := ComputableInPolyTime.const 6
  let m : ℕ → ℕ := fun L => 2 * K L * (q L) ^ 2
  let τ : ℕ → ℕ := fun L => K L * q L * (a₁ L + a₂ L)
  have hm : ComputableInPolyTime m encUnary encUnary := by
    have hq2 := ComputableInPolyTime.unary_mul.comp (hq.prod hq)
    have h2K := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hK)
    exact (ComputableInPolyTime.unary_mul.comp (h2K.prod hq2)).of_enc_eq fun L =>
      congrArg encUnary (by dsimp only [m, Function.comp_apply]; ring)
  have hτ : ComputableInPolyTime τ encUnary encUnary := by
    have hKq := ComputableInPolyTime.unary_mul.comp (hK.prod hq)
    have ha := ComputableInPolyTime.unary_add.comp (ha₁.prod ha₂)
    exact (ComputableInPolyTime.unary_mul.comp (hKq.prod ha)).of_enc_eq fun L => rfl
  let V := mwMixVerifier V0 m τ hm hτ
  let pGap : Polynomial ℕ := Polynomial.C 65536 * (Polynomial.X + Polynomial.C 1) ^ 4
  refine ⟨pGap, V, ?_, fun inst => ?_⟩
  · intro n
    simp only [pGap, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    positivity
  · let L := (encOneDPGLHInst d inst).length
    have hL_enc : (encOneDLocalHamInst d inst.ham).length ≤ L :=
      length_le_encPair_left (encOneDLocalHamInst d) encRat (inst.ham, inst.delta)
    have hL_pos : 1 ≤ L := (one_le_encOneDLocalHamInst inst.ham).trans hL_enc
    have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    have hm_pos : 0 < m L := by
      have := hamThreshHalfDen_pos L; dsimp only [m, K, q]; positivity
    have hq_pos : 0 < q L := by have := hamThreshHalfDen_pos L; dsimp only [q]; omega
    have ha_lt : a₁ L < a₂ L := by have := hamThreshHalfDen_pos L; dsimp only [a₁, a₂]; omega
    have hstep_le : (1 : ℝ) / (16 * ((L : ℝ) + 1)) ≤ (1 : ℝ) / (8 * (L : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have ha₂_val : (a₂ L : ℝ) / (q L : ℝ) = (1 / 2 : ℝ) + hamBeta L / (16 * ((L : ℝ) + 1)) := by
      have hH_pos : (0 : ℝ) < (hamThreshHalfDen L : ℝ) := Nat.cast_pos.mpr (hamThreshHalfDen_pos L)
      have h1 := two_mul_hamThreshHalfDen_eq L
      dsimp only [a₂, q]
      push_cast at h1 ⊢
      rw [add_div, ← h1]
      have h2 : (hamThreshHalfDen L : ℝ) / (2 * (hamThreshHalfDen L : ℝ)) = 1 / 2 := by
        field_simp
      rw [h2, one_div, one_div]
    have ha₁_val : (a₁ L : ℝ) / (q L : ℝ) = (1 / 2 : ℝ) - hamBeta L / (16 * ((L : ℝ) + 1)) := by
      have hH1 : 1 ≤ hamThreshHalfDen L := hamThreshHalfDen_pos L
      have hH_pos : (0 : ℝ) < (hamThreshHalfDen L : ℝ) := Nat.cast_pos.mpr hH1
      have h1 := two_mul_hamThreshHalfDen_eq L
      dsimp only [a₁, q]
      rw [Nat.cast_sub hH1, Nat.cast_one]
      push_cast at h1 ⊢
      rw [sub_div, ← h1]
      have h2 : (hamThreshHalfDen L : ℝ) / (2 * (hamThreshHalfDen L : ℝ)) = 1 / 2 := by
        field_simp
      rw [h2, one_div, one_div]
    have htop_mix :
        topEigenvalue (V.isSymmetric_acceptOp (encOneDPGLHInst d inst)) =
          (1 / 4 : ℝ) * topEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst)) +
          (3 / 4 : ℝ) * binomTail (m L) (τ L)
            (topEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst))) :=
      eigenvalues_mwMixVerifier V0 m τ hm hτ (encOneDPGLHInst d inst) hm_pos
        ⟨0, Nat.two_pow_pos _⟩
    have h1lt_wit : 1 < 2 ^ V0.witnessLength L :=
      one_lt_two_pow_hamBaseVerifier_witnessLength hd OneDPGLHInst.ham hproj L
    have hsec_mix :
        secondEigenvalue (V.isSymmetric_acceptOp (encOneDPGLHInst d inst)) =
          (1 / 4 : ℝ) * secondEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst)) +
          (3 / 4 : ℝ) * binomTail (m L) (τ L)
            (secondEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst))) := by
      rw [secondEigenvalue_eq_of_one_lt _ (show 1 < 2 ^ V.witnessLength L from h1lt_wit),
        secondEigenvalue_eq_of_one_lt _ h1lt_wit]
      exact eigenvalues_mwMixVerifier V0 m τ hm hτ (encOneDPGLHInst d inst) hm_pos
        ⟨1, h1lt_wit⟩
    have hweyl (hv : inst.IsValid) (k : Fin (d ^ inst.ham.sites)) :
        |nthMinEigenvalue (isSymmetric_approxOneDHam L inst.ham)
          (finrank_qudits inst.ham.sites d) k -
          nthMinEigenvalue (isSymmetric_evalOneDHam inst.ham) (finrank_qudits inst.ham.sites d) k| ≤
        (1 : ℝ) / (32 * (L : ℝ)) :=
      abs_nthMinEigenvalue_sub_le (isSymmetric_approxOneDHam L inst.ham)
        (isSymmetric_evalOneDHam inst.ham) (finrank_qudits inst.ham.sites d)
        (norm_approxOneDHam_sub_le inst.ham L hL_enc hv.1.2.2.2) k
    have hE_abs (hv : inst.IsValid) (k : Fin (d ^ inst.ham.sites)) :
        |nthMinEigenvalue (isSymmetric_evalOneDHam inst.ham) (finrank_qudits inst.ham.sites d) k| ≤
          ((L * L : ℕ) : ℝ) :=
      abs_nthMinEigenvalue_le (isSymmetric_evalOneDHam inst.ham) (finrank_qudits inst.ham.sites d)
        (norm_evalOneDHam_le_sq inst.ham L hL_enc hv.1.2.2.2) k
    have hgap_inst (hv : inst.IsValid) :
        (1 : ℝ) / (L : ℝ) ≤ (inst.ham.b : ℝ) - (inst.ham.a : ℝ) := by
      have hg_le : (inst.ham.invGap : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (invGap_le_length_encOneDLocalHamInst inst.ham).trans hL_enc
      have hg_pos : (0 : ℝ) < (inst.ham.invGap : ℝ) := Nat.cast_pos.mpr hv.1.2.1
      exact (one_div_le_one_div_of_le hg_pos hg_le).trans hv.1.2.2.1
    have hdelta_ge (hv : inst.IsValid) : (1 : ℝ) / (L : ℝ) ≤ (inst.delta : ℝ) := by
      have hg_le : (inst.ham.invGap : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (invGap_le_length_encOneDLocalHamInst inst.ham).trans hL_enc
      have hg_pos : (0 : ℝ) < (inst.ham.invGap : ℝ) := Nat.cast_pos.mpr hv.1.2.1
      exact (one_div_le_one_div_of_le hg_pos hg_le).trans hv.2
    have hgap_mix (hv : inst.IsValid)
        (hΔ : (inst.delta : ℝ) <
          secondMinEigenvalue (isSymmetric_evalOneDHam inst.ham) (finrank_qudits inst.ham.sites d)
            (inst.ham.one_lt_dim hd hv.1) -
          minEigenvalue (isSymmetric_evalOneDHam inst.ham) (finrank_qudits inst.ham.sites d)
            (by have := inst.ham.one_lt_dim hd hv.1; omega)) :
        ((pGap.eval L : ℕ) : ℝ)⁻¹ ≤
          topEigenvalue (V.isSymmetric_acceptOp (encOneDPGLHInst d inst)) -
            secondEigenvalue (V.isSymmetric_acceptOp (encOneDPGLHInst d inst)) := by
      obtain ⟨htop0, hsec0⟩ :=
        eigenvalues_hamBaseVerifier hd OneDPGLHInst.ham hproj inst hL_enc hv.1
      have h0b := topEigenvalue_acceptOp_bounds V0 (encOneDPGLHInst d inst)
      have h1b := secondEigenvalue_acceptOp_bounds V0 (encOneDPGLHInst d inst)
      have hle_eig : secondEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst)) ≤
          topEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst)) :=
        secondEigenvalue_le_topEigenvalue _ (V0.isPositive_acceptOp _)
      have hbt_mono := binomTail_mono (m := m L) (τ := τ L) h1b.1 hle_eig h0b.2
      have hdiff_approx : (1 : ℝ) / (2 * (L : ℝ)) ≤
          secondMinEigenvalue (isSymmetric_approxOneDHam L inst.ham)
            (finrank_qudits inst.ham.sites d) (inst.ham.one_lt_dim hd hv.1) -
          minEigenvalue (isSymmetric_approxOneDHam L inst.ham)
            (finrank_qudits inst.ham.sites d) (by have := inst.ham.one_lt_dim hd hv.1; omega) := by
        have hE0_err := abs_le.mp (hweyl hv ⟨0, by have := inst.ham.one_lt_dim hd hv.1; omega⟩)
        have hE1_err := abs_le.mp (hweyl hv ⟨1, inst.ham.one_lt_dim hd hv.1⟩)
        have hd1 := hdelta_ge hv
        rw [minEigenvalue_eq, secondMinEigenvalue_eq] at hΔ ⊢
        have h32 := pglh_gap_frac_helper hL_pos
        linarith [hΔ, hd1, hE0_err.2, hE1_err.1]
      have hp_bound : ((pGap.eval L : ℕ) : ℝ)⁻¹ ≤ hamBeta L / (8 * (L : ℝ)) :=
        pglh_inv_poly_le_beta_div hL_pos
      have hgap0 : hamBeta L / (2 * (L : ℝ)) ≤
          topEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst)) -
            secondEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst)) := by
        rw [htop0, hsec0]
        have := mul_le_mul_of_nonneg_left hdiff_approx (hamBeta_pos L).le
        rw [mul_one_div] at this; linarith
      rw [htop_mix, hsec_mix]
      have h4 : hamBeta L / (8 * (L : ℝ)) = (1 / 4 : ℝ) * (hamBeta L / (2 * (L : ℝ))) := by ring
      linarith
    constructor
    · rintro ⟨hv, hEa, hΔ⟩
      obtain ⟨htop0, _⟩ := eigenvalues_hamBaseVerifier hd OneDPGLHInst.ham hproj inst hL_enc hv.1
      have hmid_err := abs_le.mp (abs_approxMid_sub_le L hL_pos inst.ham.a inst.ham.b)
      have hE0_err := abs_le.mp (hweyl hv ⟨0, by have := inst.ham.one_lt_dim hd hv.1; omega⟩)
      have hE0_bd := abs_le.mp (hE_abs hv ⟨0, by have := inst.ham.one_lt_dim hd hv.1; omega⟩)
      have hlow := hamClampedMid_yes_low hL_pos (hgap_inst hv) hE0_bd.1 hE0_bd.2 hEa
      have htop_ge : (a₂ L : ℝ) / (q L : ℝ) ≤
          topEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst)) := by
        rw [ha₂_val, htop0]
        have hmargin : (1 : ℝ) / (16 * ((L : ℝ) + 1)) ≤
            approxMid L inst.ham.a inst.ham.b -
              minEigenvalue (isSymmetric_approxOneDHam L inst.ham)
                (finrank_qudits inst.ham.sites d)
                (by have := inst.ham.one_lt_dim hd hv.1; omega) := by
          refine hstep_le.trans ?_
          rw [minEigenvalue_eq]
          have h32 : (1 : ℝ) / (8 * (L : ℝ)) ≤
              (1 : ℝ) / (2 * (L : ℝ)) - 1 / (32 * (L : ℝ)) - 1 / (32 * (L : ℝ)) := by
            have hpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
            rw [show (1 : ℝ) / (2 * (L : ℝ)) - 1 / (32 * (L : ℝ)) - 1 / (32 * (L : ℝ)) =
                7 / (16 * (L : ℝ)) by field_simp; ring]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          linarith [hlow, hmid_err.1, hE0_err.2]
        have := mul_le_mul_of_nonneg_left hmargin (hamBeta_pos L).le
        rw [mul_one_div] at this; linarith
      have h0b := topEigenvalue_acceptOp_bounds V0 (encOneDPGLHInst d inst)
      have hbt := one_sub_le_binomTail_of_div_le (K := 6) (by omega) ha_lt hq_pos
        h0b.1 h0b.2 htop_ge
      have htop_half : (1 / 2 : ℝ) ≤
          topEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst)) := by
        have hpos : (0 : ℝ) < hamBeta L / (16 * ((L : ℝ) + 1)) := by
          have := hamBeta_pos L; positivity
        linarith [htop_ge, ha₂_val]
      refine ⟨?_, hgap_mix hv hΔ⟩
      dsimp only; rw [htop_mix]; dsimp only [m, τ, K] at hbt ⊢
      have : (1 : ℝ) - (2 * ((6 : ℕ) : ℝ))⁻¹ = 11 / 12 := by norm_num
      linarith
    · rintro ⟨hv, hEb, hΔ⟩
      obtain ⟨htop0, _⟩ := eigenvalues_hamBaseVerifier hd OneDPGLHInst.ham hproj inst hL_enc hv.1
      have hmid_err := abs_le.mp (abs_approxMid_sub_le L hL_pos inst.ham.a inst.ham.b)
      have hE0_err := abs_le.mp (hweyl hv ⟨0, by have := inst.ham.one_lt_dim hd hv.1; omega⟩)
      have hE0_bd := abs_le.mp (hE_abs hv ⟨0, by have := inst.ham.one_lt_dim hd hv.1; omega⟩)
      have hno := hamClampedMid_no hL_pos (hgap_inst hv) hE0_bd.1 hE0_bd.2 hEb
      have htop_le : topEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst)) ≤
          (a₁ L : ℝ) / (q L : ℝ) := by
        rw [ha₁_val, htop0]
        have hmargin : (1 : ℝ) / (16 * ((L : ℝ) + 1)) ≤
            minEigenvalue (isSymmetric_approxOneDHam L inst.ham)
              (finrank_qudits inst.ham.sites d) (by have := inst.ham.one_lt_dim hd hv.1; omega) -
              approxMid L inst.ham.a inst.ham.b := by
          refine hstep_le.trans ?_
          rw [minEigenvalue_eq]
          have h32 : (1 : ℝ) / (8 * (L : ℝ)) ≤
              (1 : ℝ) / (4 * (L : ℝ)) - 1 / (32 * (L : ℝ)) - 1 / (32 * (L : ℝ)) := by
            have hpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
            rw [show (1 : ℝ) / (4 * (L : ℝ)) - 1 / (32 * (L : ℝ)) - 1 / (32 * (L : ℝ)) =
                3 / (16 * (L : ℝ)) by field_simp; ring]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          linarith [hno, hmid_err.2, hE0_err.1]
        have := mul_le_mul_of_nonneg_left hmargin (hamBeta_pos L).le
        rw [mul_one_div] at this; linarith
      have h0b := topEigenvalue_acceptOp_bounds V0 (encOneDPGLHInst d inst)
      have hbt := binomTail_le_of_le_div (K := 6) (by omega) ha_lt hq_pos h0b.1 h0b.2 htop_le
      have htop_half : topEigenvalue (V0.isSymmetric_acceptOp (encOneDPGLHInst d inst)) ≤
          (1 / 2 : ℝ) := by
        have hpos : (0 : ℝ) < hamBeta L / (16 * ((L : ℝ) + 1)) := by
          have := hamBeta_pos L; positivity
        linarith [htop_le, ha₁_val]
      refine ⟨?_, hgap_mix hv hΔ⟩
      dsimp only; rw [htop_mix]; dsimp only [m, τ, K] at hbt ⊢
      have : (2 * ((6 : ℕ) : ℝ))⁻¹ = 1 / 12 := by norm_num
      linarith

end ContainmentTheorems

end Papers.arxiv_0810_4840
