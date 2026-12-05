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

public import Papers.arxiv_0810_4840.HamiltonianVerifierBase
public import Papers.arxiv_0810_4840.HamiltonianVerifierPerSeed

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Acceptance Probability and Operator Identity for `hamBaseVerifier`

This module proves `acceptProb_hamBaseVerifier` and `acceptOp_hamBaseVerifier`, establishing
the exact quadratic-form and operator identities for `hamBaseVerifier`.

## Main results

- `acceptProb_hamBaseVerifier`: exact acceptance probability identity on every valid instance.
- `isSymmetric_approxOneDHam`: symmetry of the dyadic approximate Hamiltonian.
- `acceptOp_hamBaseVerifier`: exact acceptance operator identity.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Turing.MultiTapeTM Finset
open scoped BigOperators

section AcceptanceMain

private theorem list_map_sum_eq_fin {α : Type*} (l : List α) (g : α → ℝ) :
    (l.map g).sum = ∑ i : Fin l.length, g l[i] := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (tl.length + 1) => g (a :: tl)[i]).symm

private theorem re_inner_approxOneDHam {d : ℕ} (L : ℕ) (inst : OneDLocalHamInst d)
    (φ : Qudits inst.sites d) :
    RCLike.re (inner ℂ φ (approxOneDHam L inst φ)) =
      ∑ i : Fin (flattenHamTerms inst).length,
        ((approxQSqrt2 (hamPrec L) ((flattenHamTerms inst)[i]).2.2.2.2.1
          ((flattenHamTerms inst)[i]).2.2.2.2.2 : ℝ) / (2 : ℝ) ^ (hamPrec L)) *
        RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
          ((flattenHamTerms inst)[i]) φ)) := by
  have hlist (ts : List (HamElemTerm d)) :
      RCLike.re (inner ℂ φ ((ts.map fun t =>
        ((((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℤ) : ℝ) /
          (2 : ℝ) ^ (hamPrec L) : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum φ)) =
      (ts.map fun t =>
        ((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℝ) / (2 : ℝ) ^ (hamPrec L)) *
          RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites) t φ))).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, LinearMap.smul_apply,
        inner_add_right, inner_smul_right, map_add, ih]
      congr 1
      rw [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; rfl
  rw [approxOneDHam_eq, hlist, list_map_sum_eq_fin]

private theorem hamSeed_two_pow_M_ge (L : ℕ) : 4 * L + 4 ≤ 2 ^ hamMBits L := by
  rw [hamMBits_eq]
  have h1 : 2 * L + 2 ≤ 2 ^ Nat.clog 2 (2 * L + 2) := Nat.le_pow_clog (by norm_num) (2 * L + 2)
  rw [pow_succ]; omega

private theorem hamSeed_two_pow_U_ge (L : ℕ) :
    (L * L + 2) * 2 ^ hamPrec L ≤ 2 ^ hamUBits L := by
  have h2M_ge := hamSeed_two_pow_M_ge L
  rw [hamUBits_eq]
  have h1 : 2 ^ (2 * hamMBits L + hamPrec L + 3) =
      8 * (2 ^ hamMBits L * 2 ^ hamMBits L) * 2 ^ hamPrec L := by
    rw [pow_add, pow_add, mul_comm 2 (hamMBits L), pow_mul]; ring
  rw [h1]
  refine Nat.mul_le_mul_right _ ?_
  nlinarith

private theorem hamSeed_termW_le {d : ℕ} (L : ℕ) (inst : OneDLocalHamInst d)
    (hcap_le : inst.normCap ≤ L)
    (hcap : ∀ j : Fin inst.terms.length, termNormBound inst.terms[j] ≤ (inst.normCap : ℚ))
    (t : HamElemTerm d) (ht : t ∈ flattenHamTerms inst) :
    (approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2).natAbs ≤ 2 ^ hamUBits L := by
  obtain ⟨_, _, hnb⟩ := mem_flattenHamTerms_props inst ht
  obtain ⟨_, hb_le, hcoeff_le⟩ := hnb hcap
  have herr := abs_approxQSqrt2_div_sub_le (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (hamPrec L) := by positivity
  have hL_r : (inst.normCap : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcap_le
  have habs_r : |(approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℝ)| ≤
      ((L * L + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (hamPrec L) := by
    have htri : |(approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℝ) / (2 : ℝ) ^ (hamPrec L)| ≤
        |elemTermCoeff t| + (2 + |(t.2.2.2.2.2 : ℝ)|) / (2 : ℝ) ^ (hamPrec L) := by
      have h1 := abs_sub_abs_le_abs_sub
        ((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℝ) / (2 : ℝ) ^ (hamPrec L))
        (elemTermCoeff t)
      rw [elemTermCoeff_eq] at h1 ⊢; linarith
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p] at htri
    have hmul : (|elemTermCoeff t| + (2 + |(t.2.2.2.2.2 : ℝ)|) / (2 : ℝ) ^ (hamPrec L)) *
        (2 : ℝ) ^ (hamPrec L) =
        |elemTermCoeff t| * (2 : ℝ) ^ (hamPrec L) + 2 + |(t.2.2.2.2.2 : ℝ)| := by
      field_simp; ring
    rw [hmul] at htri
    have hL2 : (L : ℝ) * (2 : ℝ) ^ (hamPrec L) + 2 + (L : ℝ) ≤
        ((L * L + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (hamPrec L) := by
      have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (hamPrec L) := by
        have hP : 3 ≤ hamPrec L := by rw [hamPrec_eq]; omega
        exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hP)
      push_cast
      rcases Nat.eq_zero_or_pos L with rfl | hpos
      · simp; nlinarith
      · have h1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hpos
        have hsq : (L : ℝ) ≤ (L : ℝ) * (L : ℝ) := by nlinarith
        nlinarith
    nlinarith
  have hnat : (approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2).natAbs ≤
      (L * L + 2) * 2 ^ hamPrec L := by
    have hcast : ((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2).natAbs : ℝ) ≤
        (((L * L + 2) * 2 ^ hamPrec L : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact_mod_cast hcast
  exact hnat.trans (hamSeed_two_pow_U_ge L)

private theorem hamSeed_avg_outer {d : ℕ} (L : ℕ) (inst : OneDLocalHamInst d)
    (hflat_le : (flattenHamTerms inst).length ≤ 2 * L) (φ : Qudits inst.sites d) :
    (∑ m : Fin (2 ^ hamMBits L),
      if hm : m.val < (flattenHamTerms inst).length then
        -((approxQSqrt2 (hamPrec L) ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.1
            ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.2 : ℝ) / 2) *
          RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
            ((flattenHamTerms inst)[m.val]'hm) φ))
      else if m.val = 2 * L then
        ((hamMidWeight L inst.a inst.b : ℝ) / 2) * ‖φ‖ ^ 2
      else 0) =
    -((2 : ℝ) ^ (hamPrec L) / 2) * RCLike.re (inner ℂ φ (approxOneDHam L inst φ)) +
    ((hamMidWeight L inst.a inst.b : ℝ) / 2) * ‖φ‖ ^ 2 := by
  have h2M_ge := hamSeed_two_pow_M_ge L
  have hsplit_m : ∀ m : Fin (2 ^ hamMBits L),
      (if hm : m.val < (flattenHamTerms inst).length then
        -((approxQSqrt2 (hamPrec L) ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.1
            ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.2 : ℝ) / 2) *
          RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
            ((flattenHamTerms inst)[m.val]'hm) φ))
      else if m.val = 2 * L then
        ((hamMidWeight L inst.a inst.b : ℝ) / 2) * ‖φ‖ ^ 2
      else 0) =
      (if hm : m.val < (flattenHamTerms inst).length then
        -((approxQSqrt2 (hamPrec L) ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.1
            ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.2 : ℝ) / 2) *
          RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
            ((flattenHamTerms inst)[m.val]'hm) φ))
      else 0) +
      (if m.val = 2 * L then ((hamMidWeight L inst.a inst.b : ℝ) / 2) * ‖φ‖ ^ 2 else 0) := by
    intro m
    by_cases hm : m.val < (flattenHamTerms inst).length
    · have hne : m.val ≠ 2 * L := by omega
      simp [hm, hne]
    · simp [hm]
  simp_rw [hsplit_m, Finset.sum_add_distrib]
  congr 1
  · have hlen_lt : (flattenHamTerms inst).length ≤ 2 ^ hamMBits L := by omega
    let eT : Fin (flattenHamTerms inst).length ↪ Fin (2 ^ hamMBits L) :=
      ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hlen_lt⟩,
        fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub :
        (∑ m : Fin (2 ^ hamMBits L),
          if hm : m.val < (flattenHamTerms inst).length then
            -((approxQSqrt2 (hamPrec L) ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.1
                ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.2 : ℝ) / 2) *
              RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
                ((flattenHamTerms inst)[m.val]'hm) φ))
          else 0) =
        ∑ m ∈ Finset.univ.map eT,
          if hm : m.val < (flattenHamTerms inst).length then
            -((approxQSqrt2 (hamPrec L) ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.1
                ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.2 : ℝ) / 2) *
              RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
                ((flattenHamTerms inst)[m.val]'hm) φ))
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm_not => ?_
      refine dite_eq_right fun hm => hm_not (Finset.mem_map.mpr ⟨⟨m.val, hm⟩, Finset.mem_univ _,
        Fin.ext rfl⟩)
    rw [hsub, Finset.sum_map, re_inner_approxOneDHam L inst φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heT : (eT i).val = i.val := rfl
    rw [dite_eq_left (by rw [heT]; exact i.isLt)]
    simp only [heT]
    have h2p : (2 : ℝ) ^ (hamPrec L) ≠ 0 := by positivity
    field_simp; rfl
  · rw [Finset.sum_eq_single (⟨2 * L, by omega⟩ : Fin (2 ^ hamMBits L))]
    · simp
    · intro m _ hne; refine ite_eq_right fun h => hne (Fin.ext h)
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem hamSeed_avg_eq {d : ℕ} (L : ℕ) (inst : OneDLocalHamInst d)
    (hflat_le : (flattenHamTerms inst).length ≤ 2 * L)
    (hcap_le : inst.normCap ≤ L)
    (hcap : ∀ j : Fin inst.terms.length, termNormBound inst.terms[j] ≤ (inst.normCap : ℚ))
    (φ : Qudits inst.sites d) :
    ((2 : ℝ) ^ hamSeedLen L)⁻¹ * ∑ seed : Fin (hamSeedLen L) → Bool, (
      let seedL := List.ofFn seed
      let m := bitsToNatLE (seedL.take (hamMBits L))
      let u := bitsToNatLE ((seedL.drop (hamMBits L)).take (hamUBits L))
      (1 / 2 : ℝ) * ‖φ‖ ^ 2 +
      if hm : m < (flattenHamTerms inst).length then
        if u < (approxQSqrt2 (hamPrec L)
            ((flattenHamTerms inst)[m]'hm).2.2.2.2.1
            ((flattenHamTerms inst)[m]'hm).2.2.2.2.2).natAbs then
          (if 0 < approxQSqrt2 (hamPrec L)
              ((flattenHamTerms inst)[m]'hm).2.2.2.2.1
              ((flattenHamTerms inst)[m]'hm).2.2.2.2.2 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
            RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
              ((flattenHamTerms inst)[m]'hm) φ))
        else 0
      else if m = 2 * L ∧ u < (hamMidWeight L inst.a inst.b).natAbs then
        (if hamMidWeight L inst.a inst.b < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) * ‖φ‖ ^ 2
      else 0) =
    (1 / 2 : ℝ) * ‖φ‖ ^ 2 -
    hamBeta L * RCLike.re (inner ℂ φ (approxOneDHam L inst φ)) +
    hamBeta L * approxMid L inst.a inst.b * ‖φ‖ ^ 2 := by
  let B := hamSeedLen L
  have hB_eq : B = hamMBits L + hamUBits L := hamSeedLen_eq L
  obtain ⟨eM, heM⟩ := bitsToNatLE_finEquiv (hamMBits L)
  obtain ⟨eU, heU⟩ := bitsToNatLE_finEquiv (hamUBits L)
  let eSplit : (Fin B → Bool) ≃ Fin (2 ^ hamMBits L) × Fin (2 ^ hamUBits L) :=
    { toFun := fun seed =>
        (eM (fun i => seed ⟨i.val, by omega⟩),
         eU (fun i => seed ⟨hamMBits L + i.val, by omega⟩))
      invFun := fun p i =>
        if h : i.val < hamMBits L then eM.symm p.1 ⟨i.val, h⟩
        else eU.symm p.2 ⟨i.val - hamMBits L, by have hi := i.isLt; omega⟩
      left_inv := fun seed => funext fun i => by
        dsimp only; split_ifs with h
        · rw [eM.symm_apply_apply]
        · rw [eU.symm_apply_apply]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨m, u⟩ => Prod.ext
        (by dsimp only
            have h1 : (fun i : Fin (hamMBits L) =>
                if h : i.val < hamMBits L then eM.symm m ⟨i.val, h⟩
                else eU.symm u ⟨i.val - hamMBits L, by omega⟩) = eM.symm m :=
              funext fun i => by rw [dite_eq_left i.isLt]
            rw [h1, eM.apply_symm_apply])
        (by dsimp only
            have h2 : (fun i : Fin (hamUBits L) =>
                if h : hamMBits L + i.val < hamMBits L then eM.symm m ⟨hamMBits L + i.val, h⟩
                else eU.symm u ⟨hamMBits L + i.val - hamMBits L, by omega⟩) = eU.symm u :=
              funext fun i => by
                rw [dite_eq_right (by omega)]
                exact congrArg (eU.symm u) (Fin.ext (by dsimp only; omega))
            rw [h2, eU.apply_symm_apply]) }
  have heSplit_m (seed : Fin B → Bool) :
      (eSplit seed).1.val = bitsToNatLE ((List.ofFn seed).take (hamMBits L)) := by
    dsimp only [eSplit, Equiv.coe_fn_mk]
    rw [heM]
    congr 1; apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_take]; omega
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, List.getElem_take]
  have heSplit_u (seed : Fin B → Bool) :
      (eSplit seed).2.val =
        bitsToNatLE (((List.ofFn seed).drop (hamMBits L)).take (hamUBits L)) := by
    dsimp only [eSplit, Equiv.coe_fn_mk]
    rw [heU]
    congr 1; apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_take, List.length_drop]; omega
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
  change ((2 : ℝ) ^ B)⁻¹ * _ = _
  rw [Fintype.sum_equiv eSplit _ (fun p : Fin (2 ^ hamMBits L) × Fin (2 ^ hamUBits L) =>
      (1 / 2 : ℝ) * ‖φ‖ ^ 2 +
      if hm : p.1.val < (flattenHamTerms inst).length then
        if p.2.val < (approxQSqrt2 (hamPrec L)
            ((flattenHamTerms inst)[p.1.val]'hm).2.2.2.2.1
            ((flattenHamTerms inst)[p.1.val]'hm).2.2.2.2.2).natAbs then
          (if 0 < approxQSqrt2 (hamPrec L)
              ((flattenHamTerms inst)[p.1.val]'hm).2.2.2.2.1
              ((flattenHamTerms inst)[p.1.val]'hm).2.2.2.2.2 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
            RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
              ((flattenHamTerms inst)[p.1.val]'hm) φ))
        else 0
      else if p.1.val = 2 * L ∧ p.2.val < (hamMidWeight L inst.a inst.b).natAbs then
        (if hamMidWeight L inst.a inst.b < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) * ‖φ‖ ^ 2
      else 0)
    (fun seed => by simp only [heSplit_m, heSplit_u])]
  rw [Fintype.sum_prod_type]
  have hmidW_le : (hamMidWeight L inst.a inst.b).natAbs ≤ 2 ^ hamUBits L :=
    (hamMidWeight_natAbs_le L inst.a inst.b).trans (hamSeed_two_pow_U_ge L)
  have htermW_le (t : HamElemTerm d) (ht : t ∈ flattenHamTerms inst) :
      (approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2).natAbs ≤ 2 ^ hamUBits L :=
    hamSeed_termW_le L inst hcap_le hcap t ht
  have hcount_u (N : ℕ) (hN : N ≤ 2 ^ hamUBits L) (c : ℝ) :
      (∑ u : Fin (2 ^ hamUBits L), if u.val < N then c else 0) = (N : ℝ) * c := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun u : Fin (2 ^ hamUBits L) => u.val < N).card = N := by
      have hbij : (Finset.univ.filter fun u : Fin (2 ^ hamUBits L) => u.val < N) =
          Finset.univ.map ⟨fun i : Fin N => ⟨i.val, lt_of_lt_of_le i.isLt hN⟩,
            fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hu => ⟨⟨u.val, hu⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    exact_mod_cast hcard
  have hsign_int (z : ℤ) :
      (z.natAbs : ℝ) * (if 0 < z then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) = -(z : ℝ) / 2 := by
    rcases lt_trichotomy 0 z with hz | rfl | hz
    · rw [ite_eq_left hz]
      have : (z.natAbs : ℝ) = (z : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz.le]
      rw [this]; ring
    · simp
    · rw [ite_eq_right (not_lt.mpr hz.le)]
      have : (z.natAbs : ℝ) = -(z : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hz.le, Int.cast_neg]
      rw [this]; ring
  have hsign_mid (z : ℤ) :
      (z.natAbs : ℝ) * (if z < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) = (z : ℝ) / 2 := by
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [ite_eq_left hz]
      have : (z.natAbs : ℝ) = -(z : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hz.le, Int.cast_neg]
      rw [this]; ring
    · simp
    · rw [ite_eq_right (not_lt.mpr hz.le)]
      have : (z.natAbs : ℝ) = (z : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz.le]
      rw [this]; ring
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hinner (m : Fin (2 ^ hamMBits L)) :
      (∑ u : Fin (2 ^ hamUBits L),
        if hm : m.val < (flattenHamTerms inst).length then
          if u.val < (approxQSqrt2 (hamPrec L)
              ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.1
              ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.2).natAbs then
            (if 0 < approxQSqrt2 (hamPrec L)
                ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.1
                ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.2 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
              RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
                ((flattenHamTerms inst)[m.val]'hm) φ))
          else 0
        else if m.val = 2 * L ∧ u.val < (hamMidWeight L inst.a inst.b).natAbs then
          (if hamMidWeight L inst.a inst.b < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) * ‖φ‖ ^ 2
        else 0) =
      if hm : m.val < (flattenHamTerms inst).length then
        -((approxQSqrt2 (hamPrec L) ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.1
            ((flattenHamTerms inst)[m.val]'hm).2.2.2.2.2 : ℝ) / 2) *
          RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
            ((flattenHamTerms inst)[m.val]'hm) φ))
      else if m.val = 2 * L then
        ((hamMidWeight L inst.a inst.b : ℝ) / 2) * ‖φ‖ ^ 2
      else 0 := by
    by_cases hm : m.val < (flattenHamTerms inst).length
    · simp only [hm, ↓reduceDIte]
      rw [hcount_u _ (htermW_le _ (List.getElem_mem hm)), ← mul_assoc, hsign_int]; ring
    · simp only [hm, ↓reduceDIte]
      by_cases hm2 : m.val = 2 * L
      · simp only [hm2, true_and, ↓reduceIte]
        rw [hcount_u _ hmidW_le, ← mul_assoc, hsign_mid]
      · simp [hm2]
  simp_rw [hinner]
  rw [hamSeed_avg_outer L inst hflat_le φ]
  have hpowB : (2 : ℝ) ^ B =
      (2 : ℝ) ^ (hamMBits L) * (2 : ℝ) ^ (hamUBits L) := by
    dsimp only [B]; rw [hamSeedLen_eq, pow_add]
  have hbeta_eq : ((2 : ℝ) ^ B)⁻¹ * ((2 : ℝ) ^ (hamPrec L) / 2) = hamBeta L := by
    dsimp only [B]; rw [hamBeta_eq, hamSeedLen_eq, hamUBits_eq]
    have h1 : (2 : ℝ) ^ (hamMBits L + (2 * hamMBits L + hamPrec L + 3)) =
        8 * (2 : ℝ) ^ (3 * hamMBits L) * (2 : ℝ) ^ (hamPrec L) := by
      have : hamMBits L + (2 * hamMBits L + hamPrec L + 3) =
          3 * hamMBits L + hamPrec L + 3 := by ring
      rw [this, pow_add, pow_add]; norm_num; ring
    rw [h1]; push_cast
    have h2 : (2 : ℝ) ^ (hamPrec L) ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ (3 * hamMBits L) ≠ 0 := by positivity
    field_simp; ring
  have hbeta_mid : ((2 : ℝ) ^ B)⁻¹ * ((hamMidWeight L inst.a inst.b : ℝ) / 2) =
      hamBeta L * approxMid L inst.a inst.b := by
    rw [approxMid_eq]
    have h2p : (2 : ℝ) ^ (hamPrec L) ≠ 0 := by positivity
    calc ((2 : ℝ) ^ B)⁻¹ * ((hamMidWeight L inst.a inst.b : ℝ) / 2)
        = (((2 : ℝ) ^ B)⁻¹ * ((2 : ℝ) ^ (hamPrec L) / 2)) *
            ((hamMidWeight L inst.a inst.b : ℝ) / (2 : ℝ) ^ (hamPrec L)) := by
          field_simp
      _ = hamBeta L * ((hamMidWeight L inst.a inst.b : ℝ) / (2 : ℝ) ^ (hamPrec L)) := by
          rw [hbeta_eq]
  have h2B_ne : (2 : ℝ) ^ B ≠ 0 := by positivity
  push_cast
  calc ((2 : ℝ) ^ B)⁻¹ *
        ((2 : ℝ) ^ hamMBits L * ((2 : ℝ) ^ hamUBits L * ((1 / 2 : ℝ) * ‖φ‖ ^ 2)) +
          (-((2 : ℝ) ^ hamPrec L / 2) * RCLike.re (inner ℂ φ (approxOneDHam L inst φ)) +
            (hamMidWeight L inst.a inst.b : ℝ) / 2 * ‖φ‖ ^ 2))
      = (((2 : ℝ) ^ B)⁻¹ * ((2 : ℝ) ^ hamMBits L * (2 : ℝ) ^ hamUBits L)) *
          ((1 / 2 : ℝ) * ‖φ‖ ^ 2) -
        (((2 : ℝ) ^ B)⁻¹ * ((2 : ℝ) ^ hamPrec L / 2)) *
          RCLike.re (inner ℂ φ (approxOneDHam L inst φ)) +
        (((2 : ℝ) ^ B)⁻¹ * ((hamMidWeight L inst.a inst.b : ℝ) / 2)) * ‖φ‖ ^ 2 := by
        ring
    _ = (1 / 2 : ℝ) * ‖φ‖ ^ 2 -
        hamBeta L * RCLike.re (inner ℂ φ (approxOneDHam L inst φ)) +
        hamBeta L * approxMid L inst.a inst.b * ‖φ‖ ^ 2 := by
        rw [← hpowB, inv_mul_cancel₀ h2B_ne, one_mul, hbeta_eq, hbeta_mid]

/-- **Exact acceptance probability of `hamBaseVerifier`** on every instance `a` with
`(encOneDLocalHamInst d (proj a)).length ≤ (enc a).length` and bounded term norms. -/
theorem acceptProb_hamBaseVerifier {α : Type} {enc : α ↪ List Bool} {d : ℕ} (hd : 2 ≤ d)
    (proj : α → OneDLocalHamInst d)
    (hproj : ComputableInPolyTime proj enc (encOneDLocalHamInst d)) (a : α)
    (hL_enc : (encOneDLocalHamInst d (proj a)).length ≤ (enc a).length)
    (hcap : ∀ j : Fin (proj a).terms.length,
      termNormBound (proj a).terms[j] ≤ ((proj a).normCap : ℚ))
    (ψ : Qubits ((hamBaseVerifier hd proj hproj).witnessLength (enc a).length)) :
    let L := (enc a).length
    let inst := proj a
    let hL_sites : inst.sites ≤ L + 1 := by
      have := terms_length_le_encOneDLocalHamInst (proj a)
      dsimp only [inst, L]
      rw [OneDLocalHamInst.sites_eq]; omega
    let φ : Qudits inst.sites d := (quditEmbed hd L inst.sites hL_sites).toLinearMap.adjoint ψ
    (hamBaseVerifier hd proj hproj).acceptProb (enc a) ψ =
      (1 / 2 : ℝ) * ‖φ‖ ^ 2 -
      hamBeta L * RCLike.re (inner ℂ φ (approxOneDHam L inst φ)) +
      hamBeta L * approxMid L inst.a inst.b * ‖φ‖ ^ 2 := by
  intro L inst hL_sites φ
  let D := mkHamBaseCircData hd proj hproj
  let V := hamBaseVerifierOf hd proj D
  let W := V.width L
  let q := quditBits d
  let B := hamSeedLen L
  let K := hamNumCtrlBits d L
  let ψ' : Qubits ((L + 1) * q) := ψ
  have hW_def : W = hamWorkBase d L + hamOracleInLen L K + D.c_or * (L + 1) ^ D.d_or +
      hamValidInLen d L + (D.validCirc (hamValidInLen d L)).code.1.length + 1 := rfl
  have hq_def : q = quditBits d := rfl
  have hB_def : B = hamSeedLen L := rfl
  have hK_def : K = hamNumCtrlBits d L := rfl
  have hL_def : L = (enc a).length := rfl
  have hinst_def : inst = proj a := rfl
  have hSeed_def : hamSeedBase d L = L + (L + 1) * q := by
    rw [hamSeedBase_eq, hamWitLen_eq, hq_def]
  have hCtrl_def : hamCtrlBase d L = hamSeedBase d L + B := by rw [hamCtrlBase_eq, hB_def]
  have hVRes_def : hamVRes d L = hamCtrlBase d L + K := by rw [hamVRes_eq, hK_def]
  have hSBase_def : hamSBase d L = hamVRes d L + 1 := rfl
  have hGBase_def : hamGBase d L = hamSBase d L + 2 * q := by rw [hamGBase_eq, hq_def]
  have hWork_def : hamWorkBase d L = hamGBase d L + 10 + 4 * q + 1 := by
    rw [hamWorkBase_eq, hq_def]
  have hK_val : K = 2 * L + 4 * q + 6 := by rw [hK_def, hamNumCtrlBits_eq, hq_def]
  have hL_pos : 1 ≤ L := (one_le_encOneDLocalHamInst inst).trans hL_enc
  have hflat_le : (flattenHamTerms inst).length ≤ 2 * L :=
    (length_flattenHamTerms_le inst).trans (Nat.mul_le_mul_left 2 hL_enc)
  have hcap_le : inst.normCap ≤ L := (normCap_le_encOneDLocalHamInst inst).trans hL_enc
  have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
      Circuit.ofPhaseCodes W (gs₁ ++ gs₂) =
        Circuit.ofPhaseCodes W gs₁ ++ Circuit.ofPhaseCodes W gs₂ :=
    fun _ _ => List.filterMap_append
  let gs234 : List GateCode :=
    ((List.range K).flatMap fun k =>
      runOracleBitCodes (hamSeedBase d L) (hamWorkBase d L) L B k (hamCtrlBase d L + k)
        (D.oracleCirc (hamOracleInLen L k)).code) ++
    runValidCheckCodes L (hamCtrlBase d L + L) (hamWorkBase d L) L q (hamVRes d L)
      (D.validCirc (hamValidInLen d L)).code ++
    swapSiteCodes L q (hamCtrlBase d L) L (hamSBase d L)
  let gs5 : List PhaseGateCode :=
    hamGadgetCodes q (hamCtrlBase d L + 2 * L + 1) (hamCtrlBase d L + 2 * L + 1 + 2 * q)
      (hamSBase d L) (hamVRes d L) (hamCtrlBase d L + 2 * L + 1 + 4 * q)
      (hamCtrlBase d L + 2 * L + 2 + 4 * q) (hamCtrlBase d L + 2 * L + 3 + 4 * q)
      (hamCtrlBase d L + 2 * L + 4 + 4 * q) (hamCtrlBase d L + 2 * L + 5 + 4 * q) (hamGBase d L)
  have hcl234 : GateCode.IsClassical W gs234 :=
    (eval_hamBaseVerifier_classicalStages hd proj D a hL_enc (fun _ => false) (fun _ => false)).1
  have hgs_eq : Circuit.ofPhaseCodes W (V.gates L) =
      Circuit.ofPhaseCodes W
        ((List.range B).map fun j => (false, (true, hamSeedBase d L + j, []))) ++
      Circuit.ofCodes W gs234 ++
      Circuit.ofPhaseCodes W gs5 := by
    change Circuit.ofPhaseCodes W (hamBaseGates d L _ _) = _
    rw [hamBaseGates_eq]
    simp only [hof_app, Circuit.ofPhaseCodes_map, List.append_assoc, gs234, gs5,
      Circuit.ofCodes, List.filterMap_append]
    rfl
  let eSeed : Fin B ↪ Fin W :=
    blockEmb (hamSeedBase d L) (by omega)
  let eWit : Fin ((L + 1) * q) ↪ Fin W := V.witnessQubits L
  have heWit_val (i : Fin ((L + 1) * q)) : (eWit i).val = i.val + L :=
    blockEmb_apply_val L (V.add_witnessLength_le L) i
  let svB : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ B
  have hsvB_sq : ‖svB‖ ^ 2 = ((2 : ℝ) ^ B)⁻¹ := by
    dsimp only [svB]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, inv_pow,
      ← pow_mul, mul_comm B 2, pow_mul, Real.sq_sqrt (by norm_num)]
  let postState (seed : Fin B → Bool) (z : Fin ((L + 1) * q) → Bool) : Fin W → Bool :=
    GateCode.classicalRun gs234 (glue eSeed seed (glue eWit z (inputState W (enc a))))
  have hstage1to4 :
      Circuit.eval (Circuit.ofPhaseCodes W
          ((List.range B).map fun j => (false, (true, hamSeedBase d L + j, []))) ++
        Circuit.ofCodes W gs234)
        (embedState eWit (inputState W (enc a)) ψ') =
      ∑ seed : Fin B → Bool, svB •
        ∑ z : Fin ((L + 1) * q) → Bool, ψ'.ofLp z • ket (postState seed z) := by
    rw [Circuit.eval_append, embedState_eq_sum, map_sum, map_sum]
    have h1 (z : Fin ((L + 1) * q) → Bool) :
        Circuit.eval (Circuit.ofCodes W gs234)
          (Circuit.eval (Circuit.ofPhaseCodes W
            ((List.range B).map fun j => (false, (true, hamSeedBase d L + j, []))))
            (ψ'.ofLp z • ket (glue eWit z (inputState W (enc a))))) =
        ∑ seed : Fin B → Bool, svB • (ψ'.ofLp z • ket (postState seed z)) := by
      rw [map_smul, map_smul,
        eval_hadamardRange_ket (W := W) (base := hamSeedBase d L) B (by omega) _
        (fun j hj => by
        have hlt : hamSeedBase d L + j < W := by omega
        rw [readBit_of_lt _ hlt, glue_of_not eWit _ _ fun i hi => by
            have := congrArg Fin.val hi; rw [heWit_val] at this; dsimp only at this; omega,
          ← readBit_fin (inputState W (enc a)) ⟨hamSeedBase d L + j, hlt⟩]
        dsimp only
        rw [readBit_inputState_of_le (by omega)])]
      rw [map_smul, map_sum, smul_comm, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun seed _ => ?_
      rw [Circuit.eval_ofCodes_ket hcl234]
    simp_rw [h1, Finset.smul_sum]
    exact Finset.sum_comm
  have hspec_seed : ∀ c ∈ gs5, c.1 = true ∨
      ¬ (hamSeedBase d L ≤ c.2.2.1 ∧ c.2.2.1 < hamSeedBase d L + B) := fun c hc => by
    rcases hamGadgetCodes_preserves_spectator (q := q) (by omega) c hc with h | h
    · exact Or.inl h
    · right; intro hb; apply h; omega
  have hsplit_seed :
      (hamBaseVerifier hd proj hproj).acceptProb (enc a) ψ =
      ((2 : ℝ) ^ B)⁻¹ * ∑ seed : Fin B → Bool,
        measureProb (Circuit.eval (Circuit.ofPhaseCodes W gs5)
          (∑ z : Fin ((L + 1) * q) → Bool, ψ'.ofLp z • ket (postState seed z))) (accepting W) := by
    change measureProb (Circuit.eval (Circuit.ofPhaseCodes W (V.gates L))
      (embedState eWit (inputState W (enc a)) ψ')) (accepting W) = _
    rw [hgs_eq, Circuit.eval_append, hstage1to4]
    have hkey_seed (seed : Fin B → Bool) (z : Fin ((L + 1) * q) → Bool) (i : Fin W)
        (hi : hamSeedBase d L ≤ i.val ∧ i.val < hamSeedBase d L + B) :
        postState seed z i = seed ⟨i.val - hamSeedBase d L, by omega⟩ := by
      have hread :
          readBit (postState seed z) i.val =
            if hamCtrlBase d L ≤ i.val ∧ i.val < hamVRes d L then
              hamControlBit d hd ((L, inst), List.ofFn seed, i.val - hamCtrlBase d L)
            else if i.val = hamVRes d L then decide (isValidQuditBits d L inst.sites z)
            else if hact : ∃ j₀ < L, ∀ j < L,
                hamControlBit d hd ((L, inst), List.ofFn seed, j) = decide (j = j₀) then
              let j₀ := Classical.choose hact
              if L + j₀ * q ≤ i.val ∧ i.val < L + (j₀ + 2) * q then false
              else if hamSBase d L ≤ i.val ∧ i.val < hamSBase d L + 2 * q then
                readBit z (j₀ * q + (i.val - hamSBase d L))
              else readBit (glue eSeed seed (glue eWit z (inputState W (enc a)))) i.val
            else readBit (glue eSeed seed (glue eWit z (inputState W (enc a)))) i.val :=
        (eval_hamBaseVerifier_classicalStages hd proj D a hL_enc seed z).2 i.val
      rw [← readBit_fin (postState seed z) i, hread, ite_eq_right (by omega),
        ite_eq_right (by omega)]
      have hX0_s : readBit (glue eSeed seed (glue eWit z (inputState W (enc a)))) i.val =
          seed ⟨i.val - hamSeedBase d L, by omega⟩ := by
        rw [readBit_of_lt _ i.isLt]
        have hfin : i = eSeed ⟨i.val - hamSeedBase d L, by omega⟩ := by
          apply Fin.ext; simp only [eSeed, blockEmb_apply_val]; omega
        conv_lhs => rw [hfin, glue_apply_emb]
      by_cases hact : ∃ j₀ < L, ∀ j < L,
          hamControlBit d hd ((L, inst), List.ofFn seed, j) = decide (j = j₀)
      · rw [dite_eq_left hact]
        have hle : (Classical.choose hact + 2) * q ≤ (L + 1) * q :=
          Nat.mul_le_mul_right q (by have := (Classical.choose_spec hact).1; omega)
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hX0_s
      · rw [dite_eq_right hact]
        exact hX0_s
    rw [measureProb_eval_sum_of_spectator
      (fun p => hamSeedBase d L ≤ p ∧ p < hamSeedBase d L + B) gs5 hspec_seed
      (fun seed => glue eSeed seed (inputState W (enc a)))
      (fun s₁ s₂ heq => funext fun j => by
        have hlt : hamSeedBase d L + j.val < W := by omega
        have h := heq ⟨hamSeedBase d L + j.val, hlt⟩ (by dsimp only; omega)
        have hfin : (⟨hamSeedBase d L + j.val, hlt⟩ : Fin W) = eSeed j := by
          apply Fin.ext; simp only [eSeed, blockEmb_apply_val]; omega
        rwa [hfin, glue_apply_emb, glue_apply_emb] at h)
      (fun seed => svB • ∑ z : Fin ((L + 1) * q) → Bool, ψ'.ofLp z • ket (postState seed z))
      (fun seed Z hZ i hi => by
        have hfin : i = eSeed ⟨i.val - hamSeedBase d L, by omega⟩ := by
          apply Fin.ext; simp only [eSeed, blockEmb_apply_val]; omega
        rw [hfin, glue_apply_emb]
        by_contra hne
        apply hZ
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
          ket_apply]
        rw [Finset.sum_eq_zero fun z _ => ?_, mul_zero]
        have hneZ : Z ≠ postState seed z := fun h =>
          hne (by rw [← hfin, h, hkey_seed seed z i hi])
        simp [hneZ])
      (accepting W)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun seed _ => ?_
    rw [map_smul, measureProb_smul, hsvB_sq]
  rw [hsplit_seed]
  have hsum_per :
      (∑ seed : Fin B → Bool,
        measureProb (Circuit.eval (Circuit.ofPhaseCodes W gs5)
          (∑ z : Fin ((L + 1) * q) → Bool, ψ'.ofLp z • ket (postState seed z))) (accepting W)) =
      ∑ seed : Fin B → Bool,
        let seedL := List.ofFn seed
        let m := bitsToNatLE (seedL.take (hamMBits L))
        let u := bitsToNatLE ((seedL.drop (hamMBits L)).take (hamUBits L))
        (1 / 2 : ℝ) * ‖φ‖ ^ 2 +
        if hm : m < (flattenHamTerms inst).length then
          if u < (approxQSqrt2 (hamPrec L)
              ((flattenHamTerms inst)[m]'hm).2.2.2.2.1
              ((flattenHamTerms inst)[m]'hm).2.2.2.2.2).natAbs then
            (if 0 < approxQSqrt2 (hamPrec L)
                ((flattenHamTerms inst)[m]'hm).2.2.2.2.1
                ((flattenHamTerms inst)[m]'hm).2.2.2.2.2 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
              RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
                ((flattenHamTerms inst)[m]'hm) φ))
          else 0
        else if m = 2 * L ∧ u < (hamMidWeight L inst.a inst.b).natAbs then
          (if hamMidWeight L inst.a inst.b < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) * ‖φ‖ ^ 2
        else 0 :=
    Finset.sum_congr rfl fun seed _ => acceptProb_hamBaseVerifier_perSeed hd proj D a hL_enc ψ' seed
  rw [hsum_per]
  exact hamSeed_avg_eq L inst hflat_le hcap_le hcap φ

/-- Symmetry of `approxOneDHam L inst`. -/
theorem isSymmetric_approxOneDHam {d : ℕ} (L : ℕ) (inst : OneDLocalHamInst d) :
    (approxOneDHam L inst).IsSymmetric := by
  rw [approxOneDHam_eq]
  have hsum_symm : ∀ (ts : List (HamElemTerm d)),
      (∀ t ∈ ts, t.2.2.2.1 = 0 ∨ t.2.1 ≠ t.2.2.1) →
      ((ts.map fun t =>
        ((((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℤ) : ℝ) /
          (2 : ℝ) ^ (hamPrec L) : ℝ) : ℂ) • evalHamElemOp (n :=
            inst.sites) t).sum).IsSymmetric := by
    intro ts hts
    induction ts with
    | nil => simp [LinearMap.IsSymmetric]
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : (evalHamElemOp (n := inst.sites) t).IsSymmetric := by
        intro u v
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct]
        conv_lhs => arg 2; ext y; rw [Pi.star_apply, mul_comm]
        conv_rhs => arg 2; ext y; rw [Pi.star_apply, mul_comm]
        by_cases hj : t.1 + 1 < inst.sites
        · simp_rw [evalHamElemOp_apply_of_lt t hj]
          by_cases hk0 : t.2.2.2.1 = 0
          · simp only [hk0, ↓reduceIte]
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> simp
          · have hne := (hts t List.mem_cons_self).resolve_left hk0
            simp only [hk0, ↓reduceIte]
            have hsymm_w (w : ℂ) :
                (∑ y : Fin inst.sites → Fin d,
                  star ((if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.1.2 then
                      w * u.ofLp (updatePair t.1 hj y t.2.2.1.1 t.2.2.1.2) else 0) +
                    (if y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2 then
                      star w * u.ofLp (updatePair t.1 hj y t.2.1.1 t.2.1.2) else 0)) * v.ofLp y) =
                ∑ y : Fin inst.sites → Fin d,
                  star (u.ofLp y) *
                    ((if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.1.2 then
                        w * v.ofLp (updatePair t.1 hj y t.2.2.1.1 t.2.2.1.2) else 0) +
                     (if y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2 then
                        star w * v.ofLp (updatePair t.1 hj y t.2.1.1 t.2.1.2) else 0)) := by
              let sw : (Fin inst.sites → Fin d) → (Fin inst.sites → Fin d) := fun y =>
                if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.1.2 then
                  updatePair t.1 hj y t.2.2.1.1 t.2.2.1.2
                else if y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2 then
                  updatePair t.1 hj y t.2.1.1 t.2.1.2
                else y
              have hsw_inv (y : Fin inst.sites → Fin d) : sw (sw y) = y := by
                dsimp only [sw]
                by_cases h1 : y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.1.2
                · rw [ite_eq_left h1]
                  have hnot : ¬ (updatePair t.1 hj y t.2.2.1.1 t.2.2.1.2 ⟨t.1, by omega⟩ = t.2.1.1 ∧
                      updatePair t.1 hj y t.2.2.1.1 t.2.2.1.2 ⟨t.1 + 1, hj⟩ = t.2.1.2) := by
                    rw [updatePair_left, updatePair_right]
                    exact fun h => hne (Prod.ext h.1.symm h.2.symm)
                  rw [ite_eq_right hnot, ite_eq_left ⟨updatePair_left .., updatePair_right ..⟩,
                    updatePair_idem, ← h1.1, ← h1.2, updatePair_self]
                · rw [ite_eq_right h1]
                  by_cases h2 : y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2
                  · rw [ite_eq_left h2, ite_eq_left ⟨updatePair_left .., updatePair_right ..⟩,
                      updatePair_idem, ← h2.1, ← h2.2, updatePair_self]
                  · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
              let τ : Equiv.Perm (Fin inst.sites → Fin d) :=
                { toFun := sw, invFun := sw, left_inv := hsw_inv, right_inv := hsw_inv }
              conv_rhs =>
                rw [← Fintype.sum_equiv τ (fun y =>
                  star (u.ofLp (τ y)) *
                    ((if (τ y) ⟨t.1, by omega⟩ = t.2.1.1 ∧ (τ y) ⟨t.1 + 1, hj⟩ = t.2.1.2 then
                        w * v.ofLp (updatePair t.1 hj (τ y) t.2.2.1.1 t.2.2.1.2) else 0) +
                     (if (τ y) ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ (τ y) ⟨t.1 + 1, hj⟩ = t.2.2.1.2 then
                        star w * v.ofLp (updatePair t.1 hj (τ y) t.2.1.1 t.2.1.2) else 0)))
                  _ (fun _ => rfl)]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases h1 : y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.1.2
              · have h2 : ¬ (y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2) :=
                  fun h => hne (Prod.ext (h1.1.symm.trans h.1) (h1.2.symm.trans h.2))
                have hτ : τ y = updatePair t.1 hj y t.2.2.1.1 t.2.2.1.2 := by
                  change sw y = _; dsimp only [sw]; rw [ite_eq_left h1]
                have hτ1 : ¬ ((τ y) ⟨t.1, by omega⟩ = t.2.1.1 ∧ (τ y) ⟨t.1 + 1, hj⟩ = t.2.1.2) := by
                  rw [hτ, updatePair_left, updatePair_right]
                  exact fun h => hne (Prod.ext h.1.symm h.2.symm)
                have hτ2 : (τ y) ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ (τ y) ⟨t.1 + 1, hj⟩ = t.2.2.1.2 := by
                  rw [hτ]; exact ⟨updatePair_left .., updatePair_right ..⟩
                have hback : updatePair t.1 hj (τ y) t.2.1.1 t.2.1.2 = y := by
                  rw [hτ, updatePair_idem, ← h1.1, ← h1.2, updatePair_self]
                rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hτ1, ite_eq_left hτ2, hback, hτ,
                  add_zero, zero_add, star_mul']
                ring
              · by_cases h2 : y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2
                · have hτ : τ y = updatePair t.1 hj y t.2.1.1 t.2.1.2 := by
                    change sw y = _; dsimp only [sw]; rw [ite_eq_right h1, ite_eq_left h2]
                  have hτ1 : (τ y) ⟨t.1, by omega⟩ = t.2.1.1 ∧ (τ y) ⟨t.1 + 1, hj⟩ = t.2.1.2 := by
                    rw [hτ]; exact ⟨updatePair_left .., updatePair_right ..⟩
                  have hτ2 : ¬ ((τ y) ⟨t.1, by omega⟩ = t.2.2.1.1 ∧
                      (τ y) ⟨t.1 + 1, hj⟩ = t.2.2.1.2) := by
                    rw [hτ, updatePair_left, updatePair_right]
                    exact fun h => hne (Prod.ext h.1 h.2)
                  have hback : updatePair t.1 hj (τ y) t.2.2.1.1 t.2.2.1.2 = y := by
                    rw [hτ, updatePair_idem, ← h2.1, ← h2.2, updatePair_self]
                  rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hτ1, ite_eq_right hτ2, hback,
                    hτ, add_zero, zero_add, star_mul', star_star]
                  ring
                · have hτ : τ y = y := by
                    change sw y = _; dsimp only [sw]; rw [ite_eq_right h1, ite_eq_right h2]
                  simp only [hτ, h1, h2, ↓reduceIte, add_zero, star_zero, zero_mul, mul_zero]
            by_cases hk1 : t.2.2.2.1 = 1
            · simp only [hk1, ↓reduceIte]
              simpa only [one_mul, star_one] using hsymm_w 1
            · simp only [hk1, ↓reduceIte]
              simpa only [RCLike.star_def, Complex.conj_I] using hsymm_w Complex.I
        · rw [evalHamElemOp_of_not_lt t hj]; simp
      intro u v
      simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [h1 u v, ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) u v]
  exact hsum_symm (flattenHamTerms inst) fun t ht => (mem_flattenHamTerms_props inst ht).2.1

/-- **Exact acceptance operator of `hamBaseVerifier`**: on every instance `a` with
`(encOneDLocalHamInst d (proj a)).length ≤ (enc a).length` and bounded term norms,
`V.acceptOp (enc a)` is the valid-qudit pullback of
`(1/2 + hamBeta L * approxMid L a b) I - hamBeta L * approxOneDHam L inst`, vanishing identically on
the invalid-qudit orthogonal complement. -/
theorem acceptOp_hamBaseVerifier {α : Type} {enc : α ↪ List Bool} {d : ℕ} (hd : 2 ≤ d)
    (proj : α → OneDLocalHamInst d)
    (hproj : ComputableInPolyTime proj enc (encOneDLocalHamInst d)) (a : α)
    (hL_enc : (encOneDLocalHamInst d (proj a)).length ≤ (enc a).length)
    (hcap : ∀ j : Fin (proj a).terms.length,
      termNormBound (proj a).terms[j] ≤ ((proj a).normCap : ℚ)) :
    let L := (enc a).length
    let inst := proj a
    let hL_sites : inst.sites ≤ L + 1 := by
      have := terms_length_le_encOneDLocalHamInst (proj a)
      dsimp only [inst, L]
      rw [OneDLocalHamInst.sites_eq]; omega
    let E := (quditEmbed hd L inst.sites hL_sites).toLinearMap
    let Op : Qudits inst.sites d →ₗ[ℂ] Qudits inst.sites d :=
      (((1 / 2 : ℝ) + hamBeta L * approxMid L inst.a inst.b : ℝ) : ℂ) • LinearMap.id -
      ((hamBeta L : ℝ) : ℂ) • approxOneDHam L inst
    (hamBaseVerifier hd proj hproj).acceptOp (enc a) = E ∘ₗ Op ∘ₗ E.adjoint := by
  intro L inst hL_sites E Op
  let V := hamBaseVerifier hd proj hproj
  let A : Qubits ((L + 1) * quditBits d) →ₗ[ℂ] Qubits ((L + 1) * quditBits d) :=
    V.acceptOp (enc a)
  let B : Qubits ((L + 1) * quditBits d) →ₗ[ℂ] Qubits ((L + 1) * quditBits d) :=
    E ∘ₗ Op ∘ₗ E.adjoint
  have hOp_symm : Op.IsSymmetric := by
    intro u v
    simp only [Op, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [isSymmetric_approxOneDHam L inst u v]
  have hA : A.IsSymmetric := V.isSymmetric_acceptOp (enc a)
  have hB : B.IsSymmetric := by
    intro u v
    change inner ℂ (E (Op (E.adjoint u))) v = inner ℂ u (E (Op (E.adjoint v)))
    rw [← LinearMap.adjoint_inner_right E, hOp_symm, LinearMap.adjoint_inner_left E]
  have hre : ∀ u : Qubits ((L + 1) * quditBits d),
      RCLike.re (inner ℂ u (A u)) = RCLike.re (inner ℂ u (B u)) := by
    intro u
    rw [show RCLike.re (inner ℂ u (A u)) =
      V.acceptProb (enc a) u from V.re_inner_acceptOp (enc a) u,
      acceptProb_hamBaseVerifier hd proj hproj a hL_enc hcap u]
    change _ = RCLike.re (inner ℂ u (E (Op (E.adjoint u))))
    rw [← LinearMap.adjoint_inner_left E]
    simp only [Op, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
      inner_smul_right, map_sub, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.re_to_complex,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    dsimp only [E, L, inst]
    ring
  have hsub : ∀ u : Qubits ((L + 1) * quditBits d), inner ℂ u ((A - B) u) = 0 := fun u => by
    have hAi : (inner ℂ u (A u)).im = 0 := by
      have hc : (starRingEnd ℂ) (inner ℂ u (A u)) = inner ℂ u (A u) := by
        rw [inner_conj_symm, hA u u]
      have hi := congrArg Complex.im hc; simp only [Complex.conj_im] at hi; linarith
    have hBi : (inner ℂ u (B u)).im = 0 := by
      have hc : (starRingEnd ℂ) (inner ℂ u (B u)) = inner ℂ u (B u) := by
        rw [inner_conj_symm, hB u u]
      have hi := congrArg Complex.im hc; simp only [Complex.conj_im] at hi; linarith
    have heq : inner ℂ u (A u) = inner ℂ u (B u) := Complex.ext (hre u) (by rw [hAi, hBi])
    simp [LinearMap.sub_apply, inner_sub_right, heq]
  have hpol : ∀ u v : Qubits ((L + 1) * quditBits d), inner ℂ u ((A - B) v) = 0 := fun u v => by
    let T := A - B
    have h1 := hsub (u + v); have h2 := hsub (u - v)
    have h3 := hsub (u + Complex.I • v); have h4 := hsub (u - Complex.I • v)
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I] at h1 h2 h3 h4
    have h4eq : (4 : ℂ) * inner ℂ u (T v) = 0 := by
      linear_combination h1 - h2 - Complex.I * h3 + Complex.I * h4 +
        (2 * inner ℂ u (T v) - 2 * inner ℂ v (T u)) * Complex.I_sq
    exact (mul_eq_zero.mp h4eq).resolve_left (by norm_num)
  refine LinearMap.ext fun v => ?_
  have hv := hpol ((A - B) v) v
  rw [inner_self_eq_zero] at hv
  exact sub_eq_zero.mp hv

end AcceptanceMain

end Papers.arxiv_0810_4840
