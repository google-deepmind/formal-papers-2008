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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_0810_4840.HamiltonianDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Polytime Entry Decomposition and Dyadic Approximation for 1-D Hamiltonians

This module builds the deterministic polynomial-time classical subroutine used by the quantum
verifiers for `OneDULH` and `OneDPGLH` (`HamiltonianContainment.lean`):

1. Binary-search integer square root `sqrtFloorOfBits` and `sqrt2Scaled P = ⌊2^P √2⌋`.
2. Sign-aware dyadic approximation `approxQSqrt2 P a b ≈ 2^P (a + b √2)` with explicit error bound.
3. Flattening of `OneDLocalHamInst d` into at most `2 * L` elementary Hermitian unit-norm terms
   `HamElemTerm d` (`diag`, `re`, `im`) whose weighted sum equals `evalOneDHam inst` exactly.
4. The polynomial-time classical control-bit oracle `hamControlBit d` mapping `(inst, seed, k)` to
   the `k`-th control bit needed by the elementary-entry Hadamard test.

## Main definitions

- `sqrtFloorOfBits`, `sqrt2Scaled`, `approxRatScaled`, `approxQSqrt2`: polynomial-time dyadic
  approximations of `ℚ[√2]` elements.
- `HamElemTerm`, `flattenHamTerms`, `evalHamElemOp`: exact decomposition of `evalOneDHam` into
  unit-norm `diag`/`re`/`im` elementary 2-site Hermitian operators.
- `hamControlBit`, `hamControlWord`: classical control bits selecting an active site, basis pair
  `(r, c)`, operator kind, sign, and validity flags from `(inst, seed)`.

## Main results

- `evalOneDHam_eq_sum_flatten`: exact operator decomposition of `evalOneDHam inst`.
- `abs_approxQSqrt2_div_sub_le`: dyadic approximation error bound.
- `computableInPolyTime_hamControlBit`: polynomial-time computability of the control-bit oracle.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### Polynomial-Time Integer Square Root and Dyadic `ℚ[√2]` Approximation -/

/-- One step of bit-by-bit binary search for `⌊√m⌋`. -/
@[expose] def sqrtStep (m acc k : ℕ) : ℕ :=
  let cand := acc + 2 ^ k
  if cand * cand ≤ m then cand else acc

/-- Bit-by-bit integer square root over `bits` binary digits (from MSB `bits - 1` down to `0`). -/
@[expose] def sqrtFloorOfBits (bits m : ℕ) : ℕ :=
  (List.range bits).reverse.foldl (sqrtStep m) 0

private theorem sqrtStep_bound (m acc k : ℕ) (h1 : acc * acc ≤ m)
    (h2 : m < (acc + 2 * 2 ^ k) * (acc + 2 * 2 ^ k)) :
    sqrtStep m acc k * sqrtStep m acc k ≤ m ∧
    m < (sqrtStep m acc k + 2 ^ k) * (sqrtStep m acc k + 2 ^ k) := by
  unfold sqrtStep
  dsimp only
  split_ifs with h
  · refine ⟨h, ?_⟩
    have heq : acc + 2 ^ k + 2 ^ k = acc + 2 * 2 ^ k := by ring
    rwa [heq]
  · exact ⟨h1, Nat.lt_of_not_ge h⟩

private theorem foldl_sqrtStep_inv (m : ℕ) : ∀ (n acc : ℕ),
    acc * acc ≤ m → m < (acc + 2 ^ n) * (acc + 2 ^ n) →
    let res := (List.range n).reverse.foldl (sqrtStep m) acc
    res * res ≤ m ∧ m < (res + 1) * (res + 1) := by
  intro n
  induction n with
  | zero =>
    intro acc h1 h2
    simpa [pow_zero] using And.intro h1 h2
  | succ n ih =>
    intro acc h1 h2
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.foldl_cons]
    have h2' : m < (acc + 2 * 2 ^ n) * (acc + 2 * 2 ^ n) := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
      rwa [← this]
    obtain ⟨hs1, hs2⟩ := sqrtStep_bound m acc n h1 h2'
    exact ih (sqrtStep m acc n) hs1 hs2

theorem sqrtFloorOfBits_spec {bits m : ℕ} (hm : m < 4 ^ bits) :
    sqrtFloorOfBits bits m * sqrtFloorOfBits bits m ≤ m ∧
    m < (sqrtFloorOfBits bits m + 1) * (sqrtFloorOfBits bits m + 1) := by
  have h2 : m < (0 + 2 ^ bits) * (0 + 2 ^ bits) := by
    rw [zero_add, ← mul_pow, show (2 : ℕ) * 2 = 4 by norm_num]; exact hm
  exact foldl_sqrtStep_inv m bits 0 (Nat.zero_le m) h2

private theorem foldl_sqrtStep_lt (m : ℕ) : ∀ (L : List ℕ) (acc B : ℕ),
    (∀ k ∈ L, k < B) → acc < 2 ^ B →
    L.foldl (sqrtStep m) acc < 2 ^ B + (L.map (2 ^ ·)).sum := by
  intro L
  induction L with
  | nil => intro acc B _ hacc; simpa using hacc
  | cons k ks ih =>
    intro acc B hL hacc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hstep : sqrtStep m acc k ≤ acc + 2 ^ k := by
      unfold sqrtStep; dsimp only; split_ifs
      · exact le_rfl
      · exact Nat.le_add_right _ _
    have htail : ∀ (L' : List ℕ) (a : ℕ), L'.foldl (sqrtStep m) a ≤ a + (L'.map (2 ^ ·)).sum := by
      intro L'
      induction L' with
      | nil => intro a; simp
      | cons j js ih' =>
        intro a
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hs : sqrtStep m a j ≤ a + 2 ^ j := by
          unfold sqrtStep; dsimp only; split_ifs
          · exact le_rfl
          · exact Nat.le_add_right _ _
        exact (ih' _).trans (by omega)
    exact (htail ks (sqrtStep m acc k)).trans_lt (by omega)

theorem sqrtFloorOfBits_prefix_le (bits m i : ℕ) :
    (((List.range bits).reverse.take i).foldl (sqrtStep m) 0) < 2 ^ bits := by
  have hsum : ∀ n, ((List.range n).map (2 ^ ·)).sum + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, pow_succ]
      omega
  have hle : ∀ (L : List ℕ) (a : ℕ), L.foldl (sqrtStep m) a ≤ a + (L.map (2 ^ ·)).sum := by
    intro L
    induction L with
    | nil => intro a; simp
    | cons j js ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hs : sqrtStep m a j ≤ a + 2 ^ j := by
        unfold sqrtStep; dsimp only; split_ifs
        · exact le_rfl
        · exact Nat.le_add_right _ _
      exact (ih _).trans (by omega)
  have htake_le : (((List.range bits).reverse.take i).map (2 ^ ·)).sum ≤
      ((List.range bits).map (2 ^ ·)).sum := by
    have hsplit := List.take_append_drop i (List.range bits).reverse
    have hrev : (((List.range bits).reverse).map (2 ^ ·)).sum =
        ((List.range bits).map (2 ^ ·)).sum := by
      rw [List.map_reverse, List.sum_reverse]
    rw [← hrev]
    conv_rhs => rw [← hsplit]
    rw [List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have h1 := hle ((List.range bits).reverse.take i) 0
  have h2 := hsum bits
  omega

theorem computableInPolyTime_sqrtFloorOfBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => sqrtFloorOfBits p.1 p.2)
      (encPair encUnary encNat) encNat := by
  have hpar : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
      (encPair encUnary encNat) encNat :=
    ComputableInPolyTime.snd encUnary encNat
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.1).reverse)
      (encPair encUnary encNat) (encList encUnary) := by
    have h1 := ComputableInPolyTime.fst encUnary encNat
    have hr : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1)
        (encPair encUnary encNat) (encList encUnary) := by fun_prop
    exact (ComputableInPolyTime.listReverse encUnary).comp hr
  have hinit : ComputableInPolyTime (fun _ : ℕ × ℕ => (0 : ℕ))
      (encPair encUnary encNat) encNat :=
    ComputableInPolyTime.const 0
  have hstep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => sqrtStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encUnary) encNat := by
    have hp1 := ComputableInPolyTime.fst (encPair encNat encNat) encUnary
    have hm := (ComputableInPolyTime.fst encNat encNat).comp hp1
    have hacc := (ComputableInPolyTime.snd encNat encNat).comp hp1
    have hk := ComputableInPolyTime.snd (encPair encNat encNat) encUnary
    have h2k : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 ^ p.2)
        (encPair (encPair encNat encNat) encUnary) encNat :=
      ComputableInPolyTime.binary_two_pow.comp hk
    have hcand : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 + 2 ^ p.2)
        (encPair (encPair encNat encNat) encUnary) encNat :=
      ComputableInPolyTime.binary_add' hacc h2k
    have hsq := ComputableInPolyTime.binary_mul' hcand hcand
    have hcond := ComputableInPolyTime.binary_le' hsq hm
    exact (ComputableInPolyTime.ite' hcond hcand hacc).of_enc_eq fun p => by
      simp [sqrtStep]
  have hB : PolyBounded (fun p : ℕ × ℕ => (encPair encUnary encNat p).length) (fun p => p.1) := by
    refine PolyBounded.of_forall_le 1 1 fun p => ?_
    have h1 := length_le_encPair_left encUnary encNat p
    have hu : (encUnary p.1).length = p.1 := by simp [encUnary_apply]
    simp only [pow_one, one_mul]
    omega
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encNat)
    (encL := encList encUnary) (encP := encNat) hpar hlist hinit hstep hB fun p i _ => ?_
  have hlt := sqrtFloorOfBits_prefix_le p.1 p.2 i
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr hlt

/-- Scaled integer approximation `⌊2^P √2⌋`. -/
@[expose] def sqrt2Scaled (P : ℕ) : ℕ :=
  sqrtFloorOfBits (P + 1) (2 * 4 ^ P)

theorem sqrt2Scaled_bounds (P : ℕ) :
    (sqrt2Scaled P : ℝ) ≤ (2 : ℝ) ^ P * Real.sqrt 2 ∧
    (2 : ℝ) ^ P * Real.sqrt 2 < (sqrt2Scaled P : ℝ) + 1 := by
  have hm : 2 * 4 ^ P < 4 ^ (P + 1) := by
    rw [pow_succ]
    have h4 : 0 < 4 ^ P := by positivity
    omega
  obtain ⟨h1, h2⟩ := sqrtFloorOfBits_spec hm
  have hsq2 : ((2 : ℝ) ^ P * Real.sqrt 2) ^ 2 = (2 * 4 ^ P : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm P 2, pow_mul]
    norm_num; ring
  have hnn : 0 ≤ (2 : ℝ) ^ P * Real.sqrt 2 := by positivity
  constructor
  · have h1r : ((sqrt2Scaled P : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ P * Real.sqrt 2) ^ 2 := by
      rw [hsq2]
      exact_mod_cast (by simpa [sqrt2Scaled, sq] using h1 : sqrt2Scaled P ^ 2 ≤ 2 * 4 ^ P)
    nlinarith [sq_nonneg ((sqrt2Scaled P : ℝ) - (2 : ℝ) ^ P * Real.sqrt 2)]
  · have h2r : ((2 : ℝ) ^ P * Real.sqrt 2) ^ 2 < ((sqrt2Scaled P : ℝ) + 1) ^ 2 := by
      rw [hsq2]
      exact_mod_cast (by simpa [sqrt2Scaled, sq] using h2 : 2 * 4 ^ P < (sqrt2Scaled P + 1) ^ 2)
    nlinarith

theorem computableInPolyTime_sqrt2Scaled :
    ComputableInPolyTime sqrt2Scaled encUnary encNat := by
  have h1 : ComputableInPolyTime (fun P : ℕ => P + 1) encUnary encUnary := by fun_prop
  have h2p : ComputableInPolyTime (fun P : ℕ => 2 * P) encUnary encUnary := by fun_prop
  have h4p : ComputableInPolyTime (fun P : ℕ => 4 ^ P) encUnary encNat := by
    refine (ComputableInPolyTime.binary_two_pow.comp h2p).of_enc_eq fun P => ?_
    congr 1
    dsimp only [Function.comp_apply]
    rw [pow_mul]
    norm_num
  have h24 : ComputableInPolyTime (fun P : ℕ => 2 * 4 ^ P) encUnary encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) h4p
  exact computableInPolyTime_sqrtFloorOfBits.comp (h1.prod h24)

/-- Sign-aware truncated integer approximation of `q * scale` (`q : ℚ`, `scale : ℕ`). -/
@[expose] def approxRatScaled (scale : ℕ) (q : ℚ) : ℤ :=
  let mag := (q.num.natAbs * scale) / q.den
  if q.num < 0 then -(mag : ℤ) else (mag : ℤ)

theorem abs_approxRatScaled_sub_lt (scale : ℕ) (q : ℚ) :
    |(approxRatScaled scale q : ℝ) - (q : ℝ) * (scale : ℝ)| < 1 := by
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  have hdiv : ((q.num.natAbs * scale / q.den : ℕ) : ℝ) * (q.den : ℝ) ≤
      (q.num.natAbs : ℝ) * (scale : ℝ) ∧
      (q.num.natAbs : ℝ) * (scale : ℝ) <
      (((q.num.natAbs * scale / q.den : ℕ) : ℝ) + 1) * (q.den : ℝ) := by
    have h1 : q.num.natAbs * scale / q.den * q.den ≤ q.num.natAbs * scale :=
      Nat.div_mul_le_self _ _
    have h2 : q.num.natAbs * scale < (q.num.natAbs * scale / q.den + 1) * q.den := by
      have := Nat.lt_div_mul_add q.pos (a := q.num.natAbs * scale)
      linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  unfold approxRatScaled
  dsimp only
  by_cases hneg : q.num < 0
  · rw [ite_eq_left hneg]
    have hna : (q.num.natAbs : ℝ) = -(q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
    rw [hq, abs_lt]
    have h1' : -((q.num.natAbs * scale / q.den : ℕ) : ℝ) - (q.num : ℝ) / (q.den : ℝ) * scale =
        ((q.num.natAbs : ℝ) * scale -
          ((q.num.natAbs * scale / q.den : ℕ) : ℝ) * (q.den : ℝ)) / (q.den : ℝ) := by
      rw [hna]; field_simp; ring
    rw [Int.cast_neg, Int.cast_natCast, h1']
    constructor
    · have : (0 : ℝ) ≤ ((q.num.natAbs : ℝ) * scale -
          ((q.num.natAbs * scale / q.den : ℕ) : ℝ) * (q.den : ℝ)) / (q.den : ℝ) :=
        div_nonneg (by linarith [hdiv.1]) hden_pos.le
      linarith
    · rw [div_lt_one hden_pos]; linarith [hdiv.2]
  · rw [ite_eq_right hneg]
    have hna : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.mp hneg)]
    rw [hq, abs_lt]
    have h1' : ((q.num.natAbs * scale / q.den : ℕ) : ℝ) - (q.num : ℝ) / (q.den : ℝ) * scale =
        (((q.num.natAbs * scale / q.den : ℕ) : ℝ) * (q.den : ℝ) -
          (q.num.natAbs : ℝ) * scale) / (q.den : ℝ) := by
      rw [hna]; field_simp
    rw [Int.cast_natCast, h1']
    constructor
    · rw [lt_div_iff₀ hden_pos]; linarith [hdiv.2]
    · have : (((q.num.natAbs * scale / q.den : ℕ) : ℝ) * (q.den : ℝ) -
          (q.num.natAbs : ℝ) * scale) / (q.den : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hdiv.1]) hden_pos.le
      linarith

theorem computableInPolyTime_approxRatScaled :
    ComputableInPolyTime (fun p : ℕ × ℚ => approxRatScaled p.1 p.2)
      (encPair encNat encRat) encIntBin := by
  have hsc := ComputableInPolyTime.fst encNat encRat
  have hq := ComputableInPolyTime.snd encNat encRat
  have hnum : ComputableInPolyTime (fun p : ℕ × ℚ => p.2.num)
      (encPair encNat encRat) encIntBin :=
    (ComputableInPolyTime.fst encIntBin encNat).comp
      (hq.of_enc_eq fun _ => rfl)
  have hden : ComputableInPolyTime (fun p : ℕ × ℚ => p.2.den)
      (encPair encNat encRat) encNat :=
    (ComputableInPolyTime.snd encIntBin encNat).comp
      (hq.of_enc_eq fun _ => rfl)
  have habs := ComputableInPolyTime.intBin_natAbs.comp hnum
  have hneg := ComputableInPolyTime.intBin_isNeg.comp hnum
  have hmag := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_mul' habs hsc) hden
  exact (ComputableInPolyTime.intBin_signMagnitude.comp (hneg.prod hmag)).of_enc_eq fun p => by
    congr 1
    simp only [Function.comp_apply, approxRatScaled, decide_eq_true_eq]

/-- Scaled integer approximation of `2^P * (a + b √2)`. -/
@[expose] def approxQSqrt2 (P : ℕ) (a b : ℚ) : ℤ :=
  approxRatScaled (2 ^ P) a + approxRatScaled (sqrt2Scaled P) b

theorem abs_approxQSqrt2_div_sub_le (P : ℕ) (a b : ℚ) :
    |(approxQSqrt2 P a b : ℝ) / (2 : ℝ) ^ P - ((a : ℝ) + (b : ℝ) * Real.sqrt 2)| ≤
      (2 + |(b : ℝ)|) / (2 : ℝ) ^ P := by
  have h2p : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have h1 := abs_approxRatScaled_sub_lt (2 ^ P) a
  push_cast at h1
  have h2 := abs_approxRatScaled_sub_lt (sqrt2Scaled P) b
  obtain ⟨hs1, hs2⟩ := sqrt2Scaled_bounds P
  have hs_err : |(sqrt2Scaled P : ℝ) - (2 : ℝ) ^ P * Real.sqrt 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hcomb : |(approxQSqrt2 P a b : ℝ) - ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * (2 : ℝ) ^ P| ≤
      2 + |(b : ℝ)| := by
    have hsplit : (approxQSqrt2 P a b : ℝ) - ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * (2 : ℝ) ^ P =
        ((approxRatScaled (2 ^ P) a : ℝ) - (a : ℝ) * (2 : ℝ) ^ P) +
        ((approxRatScaled (sqrt2Scaled P) b : ℝ) - (b : ℝ) * (sqrt2Scaled P : ℝ)) +
        (b : ℝ) * ((sqrt2Scaled P : ℝ) - (2 : ℝ) ^ P * Real.sqrt 2) := by
      unfold approxQSqrt2; push_cast; ring
    rw [hsplit]
    calc |((approxRatScaled (2 ^ P) a : ℝ) - (a : ℝ) * (2 : ℝ) ^ P) +
            ((approxRatScaled (sqrt2Scaled P) b : ℝ) - (b : ℝ) * (sqrt2Scaled P : ℝ)) +
            (b : ℝ) * ((sqrt2Scaled P : ℝ) - (2 : ℝ) ^ P * Real.sqrt 2)|
        ≤ |((approxRatScaled (2 ^ P) a : ℝ) - (a : ℝ) * (2 : ℝ) ^ P) +
            ((approxRatScaled (sqrt2Scaled P) b : ℝ) - (b : ℝ) * (sqrt2Scaled P : ℝ))| +
          |(b : ℝ) * ((sqrt2Scaled P : ℝ) - (2 : ℝ) ^ P * Real.sqrt 2)| := abs_add_le _ _
      _ ≤ |(approxRatScaled (2 ^ P) a : ℝ) - (a : ℝ) * (2 : ℝ) ^ P| +
          |(approxRatScaled (sqrt2Scaled P) b : ℝ) - (b : ℝ) * (sqrt2Scaled P : ℝ)| +
          |(b : ℝ)| * |(sqrt2Scaled P : ℝ) - (2 : ℝ) ^ P * Real.sqrt 2| := by
            rw [abs_mul]; gcongr; exact abs_add_le _ _
      _ ≤ 1 + 1 + |(b : ℝ)| * 1 := by
            nlinarith [h1, h2, hs_err, abs_nonneg (b : ℝ)]
      _ = 2 + |(b : ℝ)| := by ring
  have hdiv : (approxQSqrt2 P a b : ℝ) / (2 : ℝ) ^ P - ((a : ℝ) + (b : ℝ) * Real.sqrt 2) =
      ((approxQSqrt2 P a b : ℝ) - ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * (2 : ℝ) ^ P) /
        (2 : ℝ) ^ P := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos h2p]
  exact div_le_div_of_nonneg_right hcomb h2p.le

theorem computableInPolyTime_approxQSqrt2 :
    ComputableInPolyTime (fun p : ℕ × (ℚ × ℚ) => approxQSqrt2 p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encRat encRat)) encIntBin := by
  have hP := ComputableInPolyTime.fst encUnary (encPair encRat encRat)
  have hab := ComputableInPolyTime.snd encUnary (encPair encRat encRat)
  have ha := (ComputableInPolyTime.fst encRat encRat).comp hab
  have hb := (ComputableInPolyTime.snd encRat encRat).comp hab
  have h2P := ComputableInPolyTime.binary_two_pow.comp hP
  have hsP := computableInPolyTime_sqrt2Scaled.comp hP
  have ht1 := computableInPolyTime_approxRatScaled.comp (h2P.prod ha)
  have ht2 := computableInPolyTime_approxRatScaled.comp (hsP.prod hb)
  exact ComputableInPolyTime.intBin_add' ht1 ht2

/-! ### Exact Decomposition into Elementary `diag`/`re`/`im` Terms -/

/-- An elementary 2-site unit-norm Hermitian term `(site, r, c, kind, (a, b))`, where:
- `kind = 0`: `|r⟩⟨r|` (`r = c`) with coefficient `a + b √2`,
- `kind = 1`: `|r⟩⟨c| + |c⟩⟨r|` (`r ≠ c`) with coefficient `a + b √2`,
- `kind = 2`: `i |r⟩⟨c| - i |c⟩⟨r|` (`r ≠ c`) with coefficient `a + b √2`. -/
abbrev HamElemTerm (d : ℕ) :=
  ℕ × (Fin d × Fin d) × (Fin d × Fin d) × ℕ × (ℚ × ℚ)

/-- Encoding of `HamElemTerm d`. -/
@[expose] def encHamElemTerm (d : ℕ) : HamElemTerm d ↪ List Bool :=
  encPair encUnary
    (encPair (encPair (encFin d) (encFin d))
      (encPair (encPair (encFin d) (encFin d))
        (encPair encUnary (encPair encRat encRat))))

/-- Expand one sparse 2-site entry `e` at bond `j` into exactly 2 elementary unit-norm terms
without any rational arithmetic. -/
@[expose] def expandTwoSiteEntry {d : ℕ} (j : ℕ) (e : TwoSiteEntry d) :
    List (HamElemTerm d) :=
  if e.1 = e.2.1 then
    [(j, e.1, e.2.1, 0, (e.2.2.1, e.2.2.2.1)),
     (j, e.1, e.2.1, 0, (e.2.2.1, e.2.2.2.1))]
  else
    [(j, e.1, e.2.1, 1, (e.2.2.1, e.2.2.2.1)),
     (j, e.1, e.2.1, 2, (e.2.2.2.2.1, e.2.2.2.2.2))]

/-- Every elementary term produced by `expandTwoSiteEntry` has kind `0`, `1`, or `2`. -/
theorem kind_lt_three_of_mem_expandTwoSiteEntry {d : ℕ} {j : ℕ} {e : TwoSiteEntry d}
    {t : HamElemTerm d} (ht : t ∈ expandTwoSiteEntry j e) : t.2.2.2.1 < 3 := by
  unfold expandTwoSiteEntry at ht
  split_ifs at ht <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false] at ht;
     rcases ht with rfl | rfl <;> norm_num)

/-- Flatten all 2-site terms of `inst` into a single list of elementary Hermitian terms. -/
@[expose] def flattenHamTerms {d : ℕ} (inst : OneDLocalHamInst d) : List (HamElemTerm d) :=
  inst.terms.zipIdx.flatMap fun p => p.1.flatMap (expandTwoSiteEntry p.2)

/-- Every elementary term in `flattenHamTerms inst` has kind `0`, `1`, or `2`. -/
theorem kind_lt_three_of_mem_flattenHamTerms {d : ℕ} (inst : OneDLocalHamInst d)
    {t : HamElemTerm d} (ht : t ∈ flattenHamTerms inst) : t.2.2.2.1 < 3 := by
  unfold flattenHamTerms at ht
  obtain ⟨⟨_, j⟩, _, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨_, _, ht⟩ := List.mem_flatMap.mp ht
  exact kind_lt_three_of_mem_expandTwoSiteEntry ht

/-- Real coefficient `a + b √2` of an elementary term. -/
@[expose] noncomputable def elemTermCoeff {d : ℕ} (t : HamElemTerm d) : ℝ :=
  (t.2.2.2.2.1 : ℝ) + (t.2.2.2.2.2 : ℝ) * Real.sqrt 2

/-- Explicit formula for `elemTermCoeff`. -/
theorem elemTermCoeff_eq {d : ℕ} (t : HamElemTerm d) :
    elemTermCoeff t = (t.2.2.2.2.1 : ℝ) + (t.2.2.2.2.2 : ℝ) * Real.sqrt 2 := rfl

/-- Elementary unit-norm 2-site Hermitian operator `E(t)` acting on `Qudits n d`. -/
@[expose] noncomputable def evalHamElemOp {n d : ℕ} (t : HamElemTerm d) :
    Qudits n d →ₗ[ℂ] Qudits n d :=
  if h : t.1 + 1 < n then
    let j := t.1
    let r := t.2.1
    let c := t.2.2.1
    let k := t.2.2.2.1
    if k = 0 then
      { toFun := fun ψ => WithLp.toLp 2 fun y =>
          if y ⟨j, by omega⟩ = r.1 ∧ y ⟨j + 1, h⟩ = r.2 then ψ.ofLp y else 0
        map_add' := fun u v => by
          ext y; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun α u => by
          ext y; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
    else if k = 1 then
      { toFun := fun ψ => WithLp.toLp 2 fun y =>
          (if y ⟨j, by omega⟩ = r.1 ∧ y ⟨j + 1, h⟩ = r.2 then
            ψ.ofLp (updatePair j h y c.1 c.2) else 0) +
          (if y ⟨j, by omega⟩ = c.1 ∧ y ⟨j + 1, h⟩ = c.2 then
            ψ.ofLp (updatePair j h y r.1 r.2) else 0)
        map_add' := fun u v => by
          ext y; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun α u => by
          ext y; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
    else
      { toFun := fun ψ => WithLp.toLp 2 fun y =>
          (if y ⟨j, by omega⟩ = r.1 ∧ y ⟨j + 1, h⟩ = r.2 then
            Complex.I * ψ.ofLp (updatePair j h y c.1 c.2) else 0) +
          (if y ⟨j, by omega⟩ = c.1 ∧ y ⟨j + 1, h⟩ = c.2 then
            (-Complex.I) * ψ.ofLp (updatePair j h y r.1 r.2) else 0)
        map_add' := fun u v => by
          ext y; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun α u => by
          ext y; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
  else 0

/-- Computational-basis amplitudes of `evalHamElemOp` when `t.1 + 1 < n`. -/
theorem evalHamElemOp_apply_of_lt {n d : ℕ} (t : HamElemTerm d) (h : t.1 + 1 < n)
    (ψ : Qudits n d) (y : Fin n → Fin d) :
    (evalHamElemOp (n := n) t ψ).ofLp y =
      if t.2.2.2.1 = 0 then
        if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, h⟩ = t.2.1.2 then ψ.ofLp y else 0
      else if t.2.2.2.1 = 1 then
        (if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, h⟩ = t.2.1.2 then
          ψ.ofLp (updatePair t.1 h y t.2.2.1.1 t.2.2.1.2) else 0) +
        (if y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, h⟩ = t.2.2.1.2 then
          ψ.ofLp (updatePair t.1 h y t.2.1.1 t.2.1.2) else 0)
      else
        (if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, h⟩ = t.2.1.2 then
          Complex.I * ψ.ofLp (updatePair t.1 h y t.2.2.1.1 t.2.2.1.2) else 0) +
        (if y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, h⟩ = t.2.2.1.2 then
          (-Complex.I) * ψ.ofLp (updatePair t.1 h y t.2.1.1 t.2.1.2) else 0) := by
  unfold evalHamElemOp; rw [dite_eq_left h]; dsimp only
  by_cases hk0 : t.2.2.2.1 = 0
  · simp only [hk0, ↓reduceIte]; rfl
  · by_cases hk1 : t.2.2.2.1 = 1
    · simp only [hk1, ↓reduceIte]; rfl
    · simp only [hk0, hk1, ↓reduceIte]; rfl

/-- `evalHamElemOp` vanishes when the bond index `t.1` is out of range (`¬ t.1 + 1 < n`). -/
theorem evalHamElemOp_of_not_lt {n d : ℕ} (t : HamElemTerm d) (h : ¬ t.1 + 1 < n) :
    evalHamElemOp (n := n) t = 0 := by
  unfold evalHamElemOp; exact dite_eq_right h

theorem norm_evalHamElemOp_le {n d : ℕ} (t : HamElemTerm d)
    (hrc : t.2.2.2.1 = 0 ∨ t.2.1 ≠ t.2.2.1) (ψ : Qudits n d) :
    ‖evalHamElemOp (n := n) t ψ‖ ≤ ‖ψ‖ := by
  unfold evalHamElemOp
  by_cases hj : t.1 + 1 < n
  · rw [dite_eq_left hj]
    dsimp only
    by_cases hk0 : t.2.2.2.1 = 0
    · rw [ite_eq_left hk0, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun y _ => ?_
      change ‖if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.1.2 then ψ.ofLp y else 0‖ ^ 2
        ≤ ‖ψ.ofLp y‖ ^ 2
      split_ifs <;> simp
    · have hne : t.2.1 ≠ t.2.2.1 := hrc.resolve_left hk0
      rw [ite_eq_right hk0]
      have hdisj (y : Fin n → Fin d) :
          ¬ ((y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.1.2) ∧
             (y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2)) := by
        rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact hne (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
      have hperm_sum (α β : ℂ) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
          ‖(WithLp.toLp 2 fun y : Fin n → Fin d =>
            (if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.1.2 then
              α * ψ.ofLp (updatePair t.1 hj y t.2.2.1.1 t.2.2.1.2) else 0) +
            (if y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2 then
              β * ψ.ofLp (updatePair t.1 hj y t.2.1.1 t.2.1.2) else 0) : Qudits n d)‖ ≤ ‖ψ‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        let sw : (Fin n → Fin d) → (Fin n → Fin d) := fun y =>
          if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.1.2 then
            updatePair t.1 hj y t.2.2.1.1 t.2.2.1.2
          else if y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2 then
            updatePair t.1 hj y t.2.1.1 t.2.1.2
          else y
        have hsw_inv (y : Fin n → Fin d) : sw (sw y) = y := by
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
        let τ : Equiv.Perm (Fin n → Fin d) :=
          { toFun := sw, invFun := sw, left_inv := hsw_inv, right_inv := hsw_inv }
        rw [← Fintype.sum_equiv τ (fun y => ‖ψ.ofLp (τ y)‖ ^ 2) (fun y => ‖ψ.ofLp y‖ ^ 2)
          (fun _ => rfl)]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases h1 : y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.1.2
        · have h2 : ¬ (y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2) :=
            fun h => hdisj y ⟨h1, h⟩
          have hτ : τ y = updatePair t.1 hj y t.2.2.1.1 t.2.2.1.2 := by
            change sw y = _; dsimp only [sw]; rw [ite_eq_left h1]
          dsimp only [WithLp.ofLp_toLp]
          rw [hτ, ite_eq_left h1, ite_eq_right h2, add_zero, norm_mul, hα, one_mul]
        · by_cases h2 : y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, hj⟩ = t.2.2.1.2
          · have hτ : τ y = updatePair t.1 hj y t.2.1.1 t.2.1.2 := by
              change sw y = _; dsimp only [sw]; rw [ite_eq_right h1, ite_eq_left h2]
            dsimp only [WithLp.ofLp_toLp]
            rw [hτ, ite_eq_right h1, ite_eq_left h2, zero_add, norm_mul, hβ, one_mul]
          · simp [h1, h2]
      by_cases hk1 : t.2.2.2.1 = 1
      · rw [ite_eq_left hk1]
        have h := hperm_sum 1 1 (by simp) (by simp)
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simpa only [one_mul] using h
      · rw [ite_eq_right hk1]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        exact hperm_sum Complex.I (-Complex.I) (by simp) (by simp)
  · rw [dite_eq_right hj]; simp

theorem evalTwoSiteEntry_eq_sum_expand {n d : ℕ} (j : ℕ) (hj : j + 1 < n) (e : TwoSiteEntry d) :
    evalTwoSiteEntry (n := n) j hj e =
      ((expandTwoSiteEntry j e).map fun t =>
        ((elemTermCoeff t : ℝ) : ℂ) • evalHamElemOp (n := n) t).sum := by
  ext ψ y
  unfold expandTwoSiteEntry
  by_cases heq : e.1 = e.2.1
  · rw [ite_eq_left heq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      LinearMap.add_apply, LinearMap.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, evalTwoSiteEntry_apply, elemTermCoeff]
    rw [evalHamElemOp, dite_eq_left hj]
    simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hre : evalQSqrt2I e.2.2 + star (evalQSqrt2I e.2.2) =
        2 * (((e.2.2.1 : ℝ) + (e.2.2.2.1 : ℝ) * Real.sqrt 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [evalQSqrt2I_eq]; ring
    by_cases hy : y ⟨j, by omega⟩ = e.1.1 ∧ y ⟨j + 1, hj⟩ = e.1.2
    · have hy2 : y ⟨j, by omega⟩ = e.2.1.1 ∧ y ⟨j + 1, hj⟩ = e.2.1.2 := by rw [← heq]; exact hy
      have hupd1 : updatePair j hj y e.2.1.1 e.2.1.2 = y := by
        rw [← hy2.1, ← hy2.2, updatePair_self]
      have hupd2 : updatePair j hj y e.1.1 e.1.2 = y := by
        rw [← hy.1, ← hy.2, updatePair_self]
      rw [ite_eq_left hy, ite_eq_left hy2, hupd1, hupd2]
      calc evalQSqrt2I e.2.2 * ψ.ofLp y + star (evalQSqrt2I e.2.2) * ψ.ofLp y
          = (evalQSqrt2I e.2.2 + star (evalQSqrt2I e.2.2)) * ψ.ofLp y := by ring
        _ = _ := by rw [hre, ite_eq_left hy]; ring
    · have hy2 : ¬ (y ⟨j, by omega⟩ = e.2.1.1 ∧ y ⟨j + 1, hj⟩ = e.2.1.2) := by
        rw [← heq]; exact hy
      simp [hy, hy2]
  · rw [ite_eq_right heq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      LinearMap.add_apply, LinearMap.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, evalTwoSiteEntry_apply, elemTermCoeff]
    rw [evalHamElemOp, dite_eq_left hj, evalHamElemOp, dite_eq_left hj]
    simp only [Nat.one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    have hz : evalQSqrt2I e.2.2 =
        (((e.2.2.1 : ℝ) + (e.2.2.2.1 : ℝ) * Real.sqrt 2 : ℝ) : ℂ) +
        (((e.2.2.2.2.1 : ℝ) + (e.2.2.2.2.2 : ℝ) * Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [evalQSqrt2I_eq]
    have hzs : star (evalQSqrt2I e.2.2) =
        (((e.2.2.1 : ℝ) + (e.2.2.2.1 : ℝ) * Real.sqrt 2 : ℝ) : ℂ) +
        (((e.2.2.2.2.1 : ℝ) + (e.2.2.2.2.2 : ℝ) * Real.sqrt 2 : ℝ) : ℂ) * (-Complex.I) := by
      apply Complex.ext <;> simp [evalQSqrt2I_eq]
    rw [hzs, hz]
    split_ifs <;> ring

theorem evalOneDHam_eq_sum_flatten {d : ℕ} (inst : OneDLocalHamInst d) :
    evalOneDHam inst =
      ((flattenHamTerms inst).map fun t =>
        ((elemTermCoeff t : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum := by
  rw [evalOneDHam_eq_sum]
  unfold flattenHamTerms
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  have hlen : (inst.terms.zipIdx.map (List.sum ∘ fun p =>
      (p.1.flatMap (expandTwoSiteEntry p.2)).map fun t =>
        ((elemTermCoeff t : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t)).length =
      inst.terms.length := by simp
  rw [← Fin.sum_univ_getElem]
  refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j => ?_
  simp only [finCongr_apply, List.getElem_map, Function.comp_apply, List.getElem_zipIdx, zero_add]
  have hj : j.val + 1 < inst.sites := by rw [OneDLocalHamInst.sites_eq]; omega
  have hterm : ∀ L : TwoSiteTerm d, evalTwoSiteTerm (n := inst.sites) j.val hj L =
      ((L.flatMap (expandTwoSiteEntry j.val)).map fun t =>
        ((elemTermCoeff t : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum := by
    intro L
    rw [evalTwoSiteTerm_eq_sum]
    induction L with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
      rw [evalTwoSiteEntry_eq_sum_expand j.val hj e, ih]
  exact hterm inst.terms[j]

theorem length_flattenHamTerms_le {d : ℕ} (inst : OneDLocalHamInst d) :
    (flattenHamTerms inst).length ≤ 2 * (encOneDLocalHamInst d inst).length := by
  have hlist_len : ∀ {α : Type} (enc : α ↪ List Bool) (L : List α),
      L.length ≤ (encList enc L).length := by
    intro α enc L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, encList_cons, List.length_append, length_frame]
      omega
  have hflat : (flattenHamTerms inst).length = 2 * (inst.terms.map List.length).sum := by
    unfold flattenHamTerms
    have h2 : ∀ (p : TwoSiteTerm d × ℕ),
        (p.1.flatMap (expandTwoSiteEntry p.2)).length = 2 * p.1.length := by
      intro ⟨ts, j⟩
      induction ts with
      | nil => simp
      | cons e es ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        have he : (expandTwoSiteEntry j e).length = 2 := by
          unfold expandTwoSiteEntry; split_ifs <;> rfl
        omega
    rw [List.length_flatMap, List.map_congr_left (fun p _ => h2 p)]
    have : ∀ (ts : List (TwoSiteTerm d)) (off : ℕ),
        ((ts.zipIdx off).map fun p => 2 * p.1.length).sum = 2 * (ts.map List.length).sum := by
      intro ts
      induction ts with
      | nil => intro _; simp
      | cons t ts ih =>
        intro off
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (off + 1)]
        ring
    exact this inst.terms 0
  have hsum_enc : (inst.terms.map List.length).sum ≤
      (encList (encTwoSiteTerm d) inst.terms).length := by
    induction inst.terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
      have ht : t.length ≤ (encTwoSiteTerm d t).length := hlist_len (encTwoSiteEntry d) t
      omega
  have hpair := length_le_encPair_left (encList (encTwoSiteTerm d))
    (encPair encRat (encPair encRat (encPair encUnary encUnary)))
    (inst.terms, (inst.a, (inst.b, (inst.invGap, inst.normCap))))
  dsimp only at hpair
  change _ ≤ 2 * (encPair (encList (encTwoSiteTerm d)) _ _).length
  omega

theorem mem_flattenHamTerms_props {d : ℕ} (inst : OneDLocalHamInst d)
    {t : HamElemTerm d} (ht : t ∈ flattenHamTerms inst) :
    t.1 < inst.terms.length ∧
    (t.2.2.2.1 = 0 ∨ t.2.1 ≠ t.2.2.1) ∧
    ((∀ j : Fin inst.terms.length, termNormBound inst.terms[j] ≤ (inst.normCap : ℚ)) →
      |(t.2.2.2.2.1 : ℝ)| ≤ (inst.normCap : ℝ) ∧
      |(t.2.2.2.2.2 : ℝ)| ≤ (inst.normCap : ℝ) ∧
      |elemTermCoeff t| ≤ (inst.normCap : ℝ)) := by
  unfold flattenHamTerms at ht
  obtain ⟨⟨ts, j⟩, hp, hts⟩ := List.mem_flatMap.mp ht
  obtain ⟨e, he, hexp⟩ := List.mem_flatMap.mp hts
  have hj_lt : j < inst.terms.length ∧ inst.terms[j]? = some ts := by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
    rw [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx] at hget
    simp only [zero_add, Prod.mk.injEq] at hget
    rcases hget with ⟨rfl, rfl⟩
    exact ⟨hk, List.getElem?_eq_getElem hk⟩
  have hts_eq : inst.terms[j]'(hj_lt.1) = ts := by
    have := hj_lt.2; rw [List.getElem?_eq_getElem hj_lt.1] at this; exact Option.some.inj this
  have hnb_le : ∀ (hcap : ∀ j' : Fin inst.terms.length,
      termNormBound inst.terms[j'] ≤ (inst.normCap : ℚ)),
      2 * normBoundQSqrt2I e.2.2 ≤ (inst.normCap : ℚ) := fun hcap => by
    have h1 := hcap ⟨j, hj_lt.1⟩
    rw [Fin.getElem_fin, hts_eq] at h1
    have hmem : 2 * normBoundQSqrt2I e.2.2 ≤ termNormBound ts := by
      rw [termNormBound_eq_sum]
      have hnn : ∀ x ∈ ts.map (fun e => 2 * normBoundQSqrt2I e.2.2), (0 : ℚ) ≤ x := by
        intro x hx; obtain ⟨e', _, rfl⟩ := List.mem_map.mp hx
        have := normBoundQSqrt2I_nonneg e'.2.2; linarith
      exact List.single_le_sum hnn _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact hmem.trans h1
  have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold expandTwoSiteEntry at hexp
  by_cases hrc : e.1 = e.2.1
  · rw [ite_eq_left hrc] at hexp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hexp
    rcases hexp with rfl | rfl <;>
    · refine ⟨hj_lt.1, Or.inl rfl, fun hcap => ?_⟩
      have hnb : 2 * (normBoundQSqrt2I e.2.2 : ℝ) ≤ (inst.normCap : ℝ) := by
        exact_mod_cast hnb_le hcap
      rw [normBoundQSqrt2I_eq] at hnb; push_cast at hnb
      have ha_nn := abs_nonneg (e.2.2.1 : ℝ)
      have hb_nn := abs_nonneg (e.2.2.2.1 : ℝ)
      have hc_nn := abs_nonneg (e.2.2.2.2.1 : ℝ)
      have hd_nn := abs_nonneg (e.2.2.2.2.2 : ℝ)
      refine ⟨by linarith, by linarith, ?_⟩
      unfold elemTermCoeff
      calc |(e.2.2.1 : ℝ) + (e.2.2.2.1 : ℝ) * Real.sqrt 2|
          ≤ |(e.2.2.1 : ℝ)| + |(e.2.2.2.1 : ℝ) * Real.sqrt 2| := abs_add_le _ _
        _ = |(e.2.2.1 : ℝ)| + |(e.2.2.2.1 : ℝ)| * Real.sqrt 2 := by
            rw [abs_mul, abs_of_nonneg hsq2_nn]
        _ ≤ |(e.2.2.1 : ℝ)| + |(e.2.2.2.1 : ℝ)| * 2 := by gcongr
        _ ≤ (inst.normCap : ℝ) := by linarith
  · rw [ite_eq_right hrc] at hexp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hexp
    rcases hexp with rfl | rfl
    · refine ⟨hj_lt.1, Or.inr hrc, fun hcap => ?_⟩
      have hnb : 2 * (normBoundQSqrt2I e.2.2 : ℝ) ≤ (inst.normCap : ℝ) := by
        exact_mod_cast hnb_le hcap
      rw [normBoundQSqrt2I_eq] at hnb; push_cast at hnb
      have ha_nn := abs_nonneg (e.2.2.1 : ℝ)
      have hb_nn := abs_nonneg (e.2.2.2.1 : ℝ)
      have hc_nn := abs_nonneg (e.2.2.2.2.1 : ℝ)
      have hd_nn := abs_nonneg (e.2.2.2.2.2 : ℝ)
      refine ⟨by linarith, by linarith, ?_⟩
      unfold elemTermCoeff
      calc |(e.2.2.1 : ℝ) + (e.2.2.2.1 : ℝ) * Real.sqrt 2|
          ≤ |(e.2.2.1 : ℝ)| + |(e.2.2.2.1 : ℝ) * Real.sqrt 2| := abs_add_le _ _
        _ = |(e.2.2.1 : ℝ)| + |(e.2.2.2.1 : ℝ)| * Real.sqrt 2 := by
            rw [abs_mul, abs_of_nonneg hsq2_nn]
        _ ≤ |(e.2.2.1 : ℝ)| + |(e.2.2.2.1 : ℝ)| * 2 := by gcongr
        _ ≤ (inst.normCap : ℝ) := by linarith
    · refine ⟨hj_lt.1, Or.inr hrc, fun hcap => ?_⟩
      have hnb : 2 * (normBoundQSqrt2I e.2.2 : ℝ) ≤ (inst.normCap : ℝ) := by
        exact_mod_cast hnb_le hcap
      rw [normBoundQSqrt2I_eq] at hnb; push_cast at hnb
      have ha_nn := abs_nonneg (e.2.2.1 : ℝ)
      have hb_nn := abs_nonneg (e.2.2.2.1 : ℝ)
      have hc_nn := abs_nonneg (e.2.2.2.2.1 : ℝ)
      have hd_nn := abs_nonneg (e.2.2.2.2.2 : ℝ)
      refine ⟨by linarith, by linarith, ?_⟩
      unfold elemTermCoeff
      calc |(e.2.2.2.2.1 : ℝ) + (e.2.2.2.2.2 : ℝ) * Real.sqrt 2|
          ≤ |(e.2.2.2.2.1 : ℝ)| + |(e.2.2.2.2.2 : ℝ) * Real.sqrt 2| := abs_add_le _ _
        _ = |(e.2.2.2.2.1 : ℝ)| + |(e.2.2.2.2.2 : ℝ)| * Real.sqrt 2 := by
            rw [abs_mul, abs_of_nonneg hsq2_nn]
        _ ≤ |(e.2.2.2.2.1 : ℝ)| + |(e.2.2.2.2.2 : ℝ)| * 2 := by gcongr
        _ ≤ (inst.normCap : ℝ) := by linarith

/-! ### Classical Control-Bit Oracle for the Hadamard-Test Verifier -/

/-- Precision bits `P(L) = 2 L + 8` for dyadic approximation of `ℚ[√2]` coefficients. -/
@[expose] def hamPrec (L : ℕ) : ℕ := 2 * L + 8

/-- Random term-index bits `M_bits(L) = ⌈log₂(2 L + 2)⌉ + 1`. -/
@[expose] def hamMBits (L : ℕ) : ℕ := Nat.clog 2 (2 * L + 2) + 1

/-- Random threshold-coin bits `U_bits(L) = 2 * M_bits(L) + P(L) + 3`. -/
@[expose] def hamUBits (L : ℕ) : ℕ := 2 * hamMBits L + hamPrec L + 3

/-- Total random seed length `B(L) = M_bits(L) + U_bits(L)`. -/
@[expose] def hamSeedLen (L : ℕ) : ℕ := hamMBits L + hamUBits L

/-- Number of qubit wires per `d`-dimensional qudit `q(d) = ⌈log₂ d⌉`. -/
@[expose] def quditBits (d : ℕ) : ℕ := Nat.clog 2 d

/-- Number of classical control bits read by the quantum Hadamard-test gadget. -/
@[expose] def hamNumCtrlBits (d L : ℕ) : ℕ := 2 * L + 4 * quditBits d + 6

/-- Scale factor `β(L) = 1 / (16 * 2^(3 * M_bits(L)))` of the centered Hadamard-test operator. -/
@[expose] noncomputable def hamBeta (L : ℕ) : ℝ :=
  ((16 * 2 ^ (3 * hamMBits L) : ℕ) : ℝ)⁻¹

/-- Explicit formula for `hamPrec`. -/
theorem hamPrec_eq (L : ℕ) : hamPrec L = 2 * L + 8 := rfl
/-- Explicit formula for `hamMBits`. -/
theorem hamMBits_eq (L : ℕ) : hamMBits L = Nat.clog 2 (2 * L + 2) + 1 := rfl
/-- Explicit formula for `hamUBits`. -/
theorem hamUBits_eq (L : ℕ) : hamUBits L = 2 * hamMBits L + hamPrec L + 3 := rfl
/-- Explicit formula for `hamSeedLen`. -/
theorem hamSeedLen_eq (L : ℕ) : hamSeedLen L = hamMBits L + hamUBits L := rfl
/-- Explicit formula for `quditBits`. -/
theorem quditBits_eq (d : ℕ) : quditBits d = Nat.clog 2 d := rfl
/-- Explicit formula for `hamNumCtrlBits`. -/
theorem hamNumCtrlBits_eq (d L : ℕ) : hamNumCtrlBits d L = 2 * L + 4 * quditBits d + 6 := rfl
/-- Explicit formula for `hamBeta`. -/
theorem hamBeta_eq (L : ℕ) : hamBeta L = ((16 * 2 ^ (3 * hamMBits L) : ℕ) : ℝ)⁻¹ := rfl

theorem hamBeta_pos (L : ℕ) : 0 < hamBeta L := by
  unfold hamBeta; positivity

/-- Clamp an integer to `[lo, hi]`. -/
@[expose] def clampInt (lo hi x : ℤ) : ℤ :=
  if x < lo then lo else if hi < x then hi else x

/-- Real-valued clamped midpoint `mid' = (clamp(-L^2-1, L^2+1, a) + clamp(-L^2-1, L^2+2, b)) / 2`.
Since every eigenvalue of a valid 1-D Hamiltonian lies in `[-L^2, L^2]`, clamping preserves all
promise gaps while bounding `|mid'| ≤ L^2 + 2` unconditionally. -/
@[expose] noncomputable def hamClampedMid (L : ℕ) (a b : ℚ) : ℝ :=
  let B1 : ℝ := ((L * L + 1 : ℕ) : ℝ)
  let B2 : ℝ := ((L * L + 2 : ℕ) : ℝ)
  (max (-B1) (min B1 (a : ℝ)) + max (-B1) (min B2 (b : ℝ))) / 2

/-- Explicit formula for `hamClampedMid`. -/
theorem hamClampedMid_eq (L : ℕ) (a b : ℚ) :
    hamClampedMid L a b =
      (max (-((L * L + 1 : ℕ) : ℝ)) (min ((L * L + 1 : ℕ) : ℝ) (a : ℝ)) +
       max (-((L * L + 1 : ℕ) : ℝ)) (min ((L * L + 2 : ℕ) : ℝ) (b : ℝ))) / 2 := rfl

/-- Clamped dyadic integer approximation of `2^P * hamClampedMid L a b`. -/
@[expose] def hamMidWeight (L : ℕ) (a b : ℚ) : ℤ :=
  let S : ℕ := 2 ^ (hamPrec L - 1)
  let lo : ℤ := -(((L * L + 1 : ℕ) : ℤ) * (S : ℤ))
  let hiA : ℤ := ((L * L + 1 : ℕ) : ℤ) * (S : ℤ)
  let hiB : ℤ := ((L * L + 2 : ℕ) : ℤ) * (S : ℤ)
  clampInt lo hiA (approxRatScaled S a) + clampInt lo hiB (approxRatScaled S b)

private theorem abs_clampInt_sub_le (lo hi : ℤ) (hlo : lo ≤ hi) (x : ℤ) (y : ℝ) :
    |(clampInt lo hi x : ℝ) - max (lo : ℝ) (min (hi : ℝ) y)| ≤ |(x : ℝ) - y| := by
  have hlor : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hlo
  unfold clampInt
  split_ifs with h1 h2
  · have hx : (x : ℝ) < (lo : ℝ) := by exact_mod_cast h1
    rcases le_or_gt (lo : ℝ) y with hy | hy
    · rcases le_or_gt y (hi : ℝ) with hy2 | hy2
      · rw [min_eq_right hy2, max_eq_right hy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_left hy2.le, max_eq_right hlor, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right (hy.le.trans hlor), max_eq_left hy.le, sub_self, abs_zero]
      exact abs_nonneg _
  · have hx : (hi : ℝ) < (x : ℝ) := by exact_mod_cast h2
    rcases le_or_gt (lo : ℝ) y with hy | hy
    · rcases le_or_gt y (hi : ℝ) with hy2 | hy2
      · rw [min_eq_right hy2, max_eq_right hy, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_left hy2.le, max_eq_right hlor, sub_self, abs_zero]
        exact abs_nonneg _
    · rw [min_eq_right (hy.le.trans hlor), max_eq_left hy.le, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
  · have hx1 : (lo : ℝ) ≤ (x : ℝ) := by exact_mod_cast not_lt.mp h1
    have hx2 : (x : ℝ) ≤ (hi : ℝ) := by exact_mod_cast not_lt.mp h2
    rcases le_or_gt (lo : ℝ) y with hy | hy
    · rcases le_or_gt y (hi : ℝ) with hy2 | hy2
      · rw [min_eq_right hy2, max_eq_right hy]
      · rw [min_eq_left hy2.le, max_eq_right hlor, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right (hy.le.trans hlor), max_eq_left hy.le, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith

theorem hamMidWeight_natAbs_le (L : ℕ) (a b : ℚ) :
    (hamMidWeight L a b).natAbs ≤ (L * L + 2) * 2 ^ hamPrec L := by
  have hP : 1 ≤ hamPrec L := by unfold hamPrec; omega
  have h2p : 2 ^ hamPrec L = 2 * 2 ^ (hamPrec L - 1) := by
    conv_lhs => rw [show hamPrec L = (hamPrec L - 1) + 1 by omega, pow_succ, mul_comm]
  unfold hamMidWeight clampInt
  dsimp only
  set S : ℕ := 2 ^ (hamPrec L - 1)
  have hS : (0 : ℤ) ≤ (S : ℤ) := Int.natCast_nonneg S
  have hbound (lo hi x : ℤ) (h1 : lo ≤ hi) (hlo : -hi ≤ lo) :
      -hi ≤ (if x < lo then lo else if hi < x then hi else x) ∧
      (if x < lo then lo else if hi < x then hi else x) ≤ hi := by
    split_ifs <;> omega
  have ha := hbound (-(((L * L + 1 : ℕ) : ℤ) * (S : ℤ))) (((L * L + 1 : ℕ) : ℤ) * (S : ℤ))
    (approxRatScaled S a) (by nlinarith) (by omega)
  have hb := hbound (-(((L * L + 1 : ℕ) : ℤ) * (S : ℤ))) (((L * L + 2 : ℕ) : ℤ) * (S : ℤ))
    (approxRatScaled S b) (by nlinarith) (by push_cast; nlinarith)
  rw [h2p, ← Int.ofNat_le, Int.natCast_natAbs, abs_le]
  push_cast at ha hb ⊢
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem abs_hamMidWeight_div_sub_le (L : ℕ) (a b : ℚ) :
    |(hamMidWeight L a b : ℝ) / (2 : ℝ) ^ (hamPrec L) - hamClampedMid L a b| ≤
      2 / (2 : ℝ) ^ (hamPrec L) := by
  have hP : 1 ≤ hamPrec L := by unfold hamPrec; omega
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (hamPrec L) := by positivity
  have hS_pos : (0 : ℝ) < (2 : ℝ) ^ (hamPrec L - 1) := by positivity
  have h2p1 : (2 : ℝ) ^ (hamPrec L) = 2 * (2 : ℝ) ^ (hamPrec L - 1) := by
    conv_lhs => rw [show hamPrec L = (hamPrec L - 1) + 1 by omega, pow_succ, mul_comm]
  have h1 := abs_approxRatScaled_sub_lt (2 ^ (hamPrec L - 1)) a
  have h2 := abs_approxRatScaled_sub_lt (2 ^ (hamPrec L - 1)) b
  push_cast at h1 h2
  set S : ℕ := 2 ^ (hamPrec L - 1)
  set lo : ℤ := -(((L * L + 1 : ℕ) : ℤ) * (S : ℤ))
  set hiA : ℤ := ((L * L + 1 : ℕ) : ℤ) * (S : ℤ)
  set hiB : ℤ := ((L * L + 2 : ℕ) : ℤ) * (S : ℤ)
  have hca : |(clampInt lo hiA (approxRatScaled S a) : ℝ) -
      max (lo : ℝ) (min (hiA : ℝ) ((a : ℝ) * (S : ℝ)))| < 1 :=
    (abs_clampInt_sub_le lo hiA (by dsimp only [lo, hiA]; nlinarith) _ _).trans_lt
      (by simpa [S] using h1)
  have hcb : |(clampInt lo hiB (approxRatScaled S b) : ℝ) -
      max (lo : ℝ) (min (hiB : ℝ) ((b : ℝ) * (S : ℝ)))| < 1 :=
    (abs_clampInt_sub_le lo hiB (by dsimp only [lo, hiB]; nlinarith) _ _).trans_lt
      (by simpa [S] using h2)
  have hscaleA : max (lo : ℝ) (min (hiA : ℝ) ((a : ℝ) * (S : ℝ))) =
      max (-((L * L + 1 : ℕ) : ℝ)) (min ((L * L + 1 : ℕ) : ℝ) (a : ℝ)) * (S : ℝ) := by
    have hSn : (0 : ℝ) ≤ (S : ℝ) := by positivity
    rw [max_mul_of_nonneg _ _ hSn, min_mul_of_nonneg _ _ hSn]
    congr 1
    · simp only [lo, Int.cast_neg, Int.cast_mul, Int.cast_natCast, neg_mul]
    · congr 1; simp only [hiA, Int.cast_mul, Int.cast_natCast]
  have hscaleB : max (lo : ℝ) (min (hiB : ℝ) ((b : ℝ) * (S : ℝ))) =
      max (-((L * L + 1 : ℕ) : ℝ)) (min ((L * L + 2 : ℕ) : ℝ) (b : ℝ)) * (S : ℝ) := by
    have hSn : (0 : ℝ) ≤ (S : ℝ) := by positivity
    rw [max_mul_of_nonneg _ _ hSn, min_mul_of_nonneg _ _ hSn]
    congr 1
    · simp only [lo, Int.cast_neg, Int.cast_mul, Int.cast_natCast, neg_mul]
    · congr 1; simp only [hiB, Int.cast_mul, Int.cast_natCast]
  have hsplit : (hamMidWeight L a b : ℝ) / (2 : ℝ) ^ (hamPrec L) - hamClampedMid L a b =
      (((clampInt lo hiA (approxRatScaled S a) : ℝ) -
          max (lo : ℝ) (min (hiA : ℝ) ((a : ℝ) * (S : ℝ)))) +
       ((clampInt lo hiB (approxRatScaled S b) : ℝ) -
          max (lo : ℝ) (min (hiB : ℝ) ((b : ℝ) * (S : ℝ))))) / (2 : ℝ) ^ (hamPrec L) := by
    unfold hamMidWeight hamClampedMid
    rw [hscaleA, hscaleB, Int.cast_add, h2p1]
    have hSr : (S : ℝ) = (2 : ℝ) ^ (hamPrec L - 1) := by simp [S]
    rw [hSr]; field_simp; ring
  rw [hsplit, abs_div, abs_of_pos h2p]
  refine div_le_div_of_nonneg_right ?_ h2p.le
  calc |((clampInt lo hiA (approxRatScaled S a) : ℝ) -
          max (lo : ℝ) (min (hiA : ℝ) ((a : ℝ) * (S : ℝ)))) +
        ((clampInt lo hiB (approxRatScaled S b) : ℝ) -
          max (lo : ℝ) (min (hiB : ℝ) ((b : ℝ) * (S : ℝ))))|
      ≤ |(clampInt lo hiA (approxRatScaled S a) : ℝ) -
          max (lo : ℝ) (min (hiA : ℝ) ((a : ℝ) * (S : ℝ)))| +
        |(clampInt lo hiB (approxRatScaled S b) : ℝ) -
          max (lo : ℝ) (min (hiB : ℝ) ((b : ℝ) * (S : ℝ)))| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add hca.le hcb.le
    _ = 2 := by norm_num

/-- Decode a little-endian bit list into a natural number. -/
@[expose] def bitsToNatLE : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNatLE bs

/-- `bitsToNatLE` of the empty bit list is `0`. -/
@[simp] theorem bitsToNatLE_nil : bitsToNatLE [] = 0 := rfl

/-- Recursive step of `bitsToNatLE` on a cons bit list. -/
@[simp] theorem bitsToNatLE_cons (b : Bool) (bs : List Bool) :
    bitsToNatLE (b :: bs) = (if b then 1 else 0) + 2 * bitsToNatLE bs := rfl

/-- Selected elementary term for `((L, inst), seed, k)` (defaulting to a dummy zero-weight term
out of range). -/
@[expose] def hamSelTerm (d : ℕ) (hd : 2 ≤ d) (p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ) :
    HamElemTerm d :=
  let m := bitsToNatLE (p.2.1.take (hamMBits p.1.1))
  let dflt : HamElemTerm d := (0, (⟨0, by omega⟩, ⟨0, by omega⟩),
    (⟨0, by omega⟩, ⟨0, by omega⟩), 0, (0, 0))
  (flattenHamTerms p.1.2).getD m dflt

/-- Explicit formula for `hamSelTerm`. -/
theorem hamSelTerm_eq (d : ℕ) (hd : 2 ≤ d) (p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ) :
    hamSelTerm d hd p =
      (flattenHamTerms p.1.2).getD (bitsToNatLE (p.2.1.take (hamMBits p.1.1)))
        (0, (⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨0, by omega⟩), 0, (0, 0)) := rfl

/-- Dyadic integer weight of the selected elementary term for `((L, inst), seed, k)`. -/
@[expose] def hamTermWeight (d : ℕ) (hd : 2 ≤ d)
    (p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ) : ℤ :=
  let t := hamSelTerm d hd p
  approxQSqrt2 (hamPrec p.1.1) t.2.2.2.2.1 t.2.2.2.2.2

/-- Explicit formula for `hamTermWeight`. -/
theorem hamTermWeight_eq (d : ℕ) (hd : 2 ≤ d) (p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ) :
    hamTermWeight d hd p =
      approxQSqrt2 (hamPrec p.1.1) (hamSelTerm d hd p).2.2.2.2.1
        (hamSelTerm d hd p).2.2.2.2.2 := rfl

/-- Whether `((L, inst), seed, k)` activates the selected elementary term. -/
@[expose] def hamTermActive (d : ℕ) (hd : 2 ≤ d)
    (p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ) : Bool :=
  let m := bitsToNatLE (p.2.1.take (hamMBits p.1.1))
  let u := bitsToNatLE ((p.2.1.drop (hamMBits p.1.1)).take (hamUBits p.1.1))
  decide (m < (flattenHamTerms p.1.2).length) && decide (u < (hamTermWeight d hd p).natAbs)

/-- Explicit formula for `hamTermActive`. -/
theorem hamTermActive_eq (d : ℕ) (hd : 2 ≤ d) (p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ) :
    hamTermActive d hd p =
      (decide (bitsToNatLE (p.2.1.take (hamMBits p.1.1)) < (flattenHamTerms p.1.2).length) &&
       decide (bitsToNatLE ((p.2.1.drop (hamMBits p.1.1)).take (hamUBits p.1.1)) <
         (hamTermWeight d hd p).natAbs)) := rfl

/-- Whether `((L, inst), seed, k)` activates the constant midpoint-shift term. -/
@[expose] def hamShiftActive (d : ℕ) (p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ) : Bool :=
  let m := bitsToNatLE (p.2.1.take (hamMBits p.1.1))
  let u := bitsToNatLE ((p.2.1.drop (hamMBits p.1.1)).take (hamUBits p.1.1))
  decide (m = 2 * p.1.1) && decide (u < (hamMidWeight p.1.1 p.1.2.a p.1.2.b).natAbs)

/-- Explicit formula for `hamShiftActive`. -/
theorem hamShiftActive_eq (d : ℕ) (p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ) :
    hamShiftActive d p =
      (decide (bitsToNatLE (p.2.1.take (hamMBits p.1.1)) = 2 * p.1.1) &&
       decide (bitsToNatLE ((p.2.1.drop (hamMBits p.1.1)).take (hamUBits p.1.1)) <
         (hamMidWeight p.1.1 p.1.2.a p.1.2.b).natAbs)) := rfl

/-- The `k`-th classical control bit for the Hadamard-test verifier on `((L, inst), seed, k)`.
Layout for scale parameter `L` and `q = quditBits d`:
- `0 ≤ k < L`: `active_site[k]` (1-hot active bond index),
- `L ≤ k < 2 * L + 1`: `site_active[k - L]` (`k - L < inst.sites`),
- `2 * L + 1 ≤ k < 2 * L + (1 + q)`: bit `k - (2*L+1)` of `r₁`,
- `2 * L + (1 + q) ≤ k < 2 * L + (1 + 2 * q)`: bit `k - (2*L+(1+q))` of `r₂`,
- `2 * L + (1 + 2 * q) ≤ k < 2 * L + (1 + 3 * q)`: bit `k - (2*L+(1+2*q))` of `c₁`,
- `2 * L + (1 + 3 * q) ≤ k < 2 * L + (1 + 4 * q)`: bit `k - (2*L+(1+3*q))` of `c₂`,
- `2 * L + (1 + 4 * q)`: `is_diag`,
- `2 * L + (2 + 4 * q)`: `is_re`,
- `2 * L + (3 + 4 * q)`: `is_im`,
- `2 * L + (4 + 4 * q)`: `is_const_shift`,
- `2 * L + (5 + 4 * q)`: `sign_neg`. -/
@[expose] def hamControlBit (d : ℕ) (hd : 2 ≤ d)
    (p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ) : Bool :=
  let L := p.1.1
  let q := quditBits d
  let k := p.2.2
  let t := hamSelTerm d hd p
  let w := hamTermWeight d hd p
  let ta := hamTermActive d hd p
  let midW := hamMidWeight L p.1.2.a p.1.2.b
  if k < L then
    ta && decide (t.1 = k)
  else if k < 2 * L + 1 then
    decide (k - L < p.1.2.terms.length + 1)
  else if k < 2 * L + (1 + q) then
    t.2.1.1.val.testBit (k - (2 * L + 1))
  else if k < 2 * L + (1 + 2 * q) then
    t.2.1.2.val.testBit (k - (2 * L + (1 + q)))
  else if k < 2 * L + (1 + 3 * q) then
    t.2.2.1.1.val.testBit (k - (2 * L + (1 + 2 * q)))
  else if k < 2 * L + (1 + 4 * q) then
    t.2.2.1.2.val.testBit (k - (2 * L + (1 + 3 * q)))
  else if k = 2 * L + (1 + 4 * q) then
    ta && decide (t.2.2.2.1 = 0)
  else if k = 2 * L + (2 + 4 * q) then
    ta && decide (t.2.2.2.1 = 1)
  else if k = 2 * L + (3 + 4 * q) then
    ta && decide (t.2.2.2.1 = 2)
  else if k = 2 * L + (4 + 4 * q) then
    hamShiftActive d p
  else if k = 2 * L + (5 + 4 * q) then
    if ta then decide (0 < w) else decide (midW < 0)
  else
    false

/-- Explicit piecewise formula for `hamControlBit`. -/
theorem hamControlBit_eq (d : ℕ) (hd : 2 ≤ d) (p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ) :
    hamControlBit d hd p =
      let L := p.1.1; let q := quditBits d; let k := p.2.2
      let t := hamSelTerm d hd p; let w := hamTermWeight d hd p
      let ta := hamTermActive d hd p; let midW := hamMidWeight L p.1.2.a p.1.2.b
      if k < L then ta && decide (t.1 = k)
      else if k < 2 * L + 1 then decide (k - L < p.1.2.terms.length + 1)
      else if k < 2 * L + (1 + q) then t.2.1.1.val.testBit (k - (2 * L + 1))
      else if k < 2 * L + (1 + 2 * q) then t.2.1.2.val.testBit (k - (2 * L + (1 + q)))
      else if k < 2 * L + (1 + 3 * q) then t.2.2.1.1.val.testBit (k - (2 * L + (1 + 2 * q)))
      else if k < 2 * L + (1 + 4 * q) then t.2.2.1.2.val.testBit (k - (2 * L + (1 + 3 * q)))
      else if k = 2 * L + (1 + 4 * q) then ta && decide (t.2.2.2.1 = 0)
      else if k = 2 * L + (2 + 4 * q) then ta && decide (t.2.2.2.1 = 1)
      else if k = 2 * L + (3 + 4 * q) then ta && decide (t.2.2.2.1 = 2)
      else if k = 2 * L + (4 + 4 * q) then hamShiftActive d p
      else if k = 2 * L + (5 + 4 * q) then if ta then decide (0 < w) else decide (midW < 0)
      else false := rfl

private theorem bitsToNatLE_eq_ofBits (bs : List Bool) :
    bitsToNatLE bs = ofBits bs := by
  induction bs with
  | nil => simp [bitsToNatLE, ofBits]
  | cons b bs ih =>
    cases b
    · simp [bitsToNatLE, ih, ofBits, Nat.bit]
    · simp [bitsToNatLE, ih, ofBits, Nat.bit]; omega

theorem computableInPolyTime_bitsToNatLE :
    ComputableInPolyTime bitsToNatLE encBits encNat :=
  ComputableInPolyTime.bitsToNat.of_enc_eq fun bs => by
    congr 1; exact bitsToNatLE_eq_ofBits bs

theorem computableInPolyTime_flattenHamTerms (d : ℕ) :
    ComputableInPolyTime (flattenHamTerms (d := d))
      (encOneDLocalHamInst d) (encList (encHamElemTerm d)) := by
  have htuple : ComputableInPolyTime
      (fun inst : OneDLocalHamInst d =>
        (inst.terms, (inst.a, (inst.b, (inst.invGap, inst.normCap)))))
      (encOneDLocalHamInst d)
      (encPair (encList (encTwoSiteTerm d))
        (encPair encRat (encPair encRat (encPair encUnary encUnary)))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hterms : ComputableInPolyTime (fun inst : OneDLocalHamInst d => inst.terms)
      (encOneDLocalHamInst d) (encList (encTwoSiteTerm d)) :=
    (ComputableInPolyTime.fst (encList (encTwoSiteTerm d))
      (encPair encRat (encPair encRat (encPair encUnary encUnary)))).comp htuple
  have hzip : ComputableInPolyTime (fun inst : OneDLocalHamInst d => inst.terms.zipIdx)
      (encOneDLocalHamInst d) (encList (encPair (encTwoSiteTerm d) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encTwoSiteTerm d)).comp hterms
  have hexp : ComputableInPolyTime
      (fun p : ℕ × TwoSiteEntry d => expandTwoSiteEntry p.1 p.2)
      (encPair encUnary (encTwoSiteEntry d)) (encList (encHamElemTerm d)) := by
    have hj := ComputableInPolyTime.fst encUnary (encTwoSiteEntry d)
    have he := ComputableInPolyTime.snd encUnary (encTwoSiteEntry d)
    have hr := (ComputableInPolyTime.fst (encPair (encFin d) (encFin d))
      (encPair (encPair (encFin d) (encFin d)) encQSqrt2I)).comp he
    have hrest := (ComputableInPolyTime.snd (encPair (encFin d) (encFin d))
      (encPair (encPair (encFin d) (encFin d)) encQSqrt2I)).comp he
    have hc := (ComputableInPolyTime.fst (encPair (encFin d) (encFin d)) encQSqrt2I).comp hrest
    have hz := (ComputableInPolyTime.snd (encPair (encFin d) (encFin d)) encQSqrt2I).comp hrest
    have hr1 := (ComputableInPolyTime.fst (encFin d) (encFin d)).comp hr
    have hr2 := (ComputableInPolyTime.snd (encFin d) (encFin d)).comp hr
    have hc1 := (ComputableInPolyTime.fst (encFin d) (encFin d)).comp hc
    have hc2 := (ComputableInPolyTime.snd (encFin d) (encFin d)).comp hc
    have hr1u : ComputableInPolyTime (fun p : ℕ × TwoSiteEntry d => p.2.1.1.val)
        (encPair encUnary (encTwoSiteEntry d)) encUnary := hr1.of_enc_eq fun _ => rfl
    have hr2u : ComputableInPolyTime (fun p : ℕ × TwoSiteEntry d => p.2.1.2.val)
        (encPair encUnary (encTwoSiteEntry d)) encUnary := hr2.of_enc_eq fun _ => rfl
    have hc1u : ComputableInPolyTime (fun p : ℕ × TwoSiteEntry d => p.2.2.1.1.val)
        (encPair encUnary (encTwoSiteEntry d)) encUnary := hc1.of_enc_eq fun _ => rfl
    have hc2u : ComputableInPolyTime (fun p : ℕ × TwoSiteEntry d => p.2.2.1.2.val)
        (encPair encUnary (encTwoSiteEntry d)) encUnary := hc2.of_enc_eq fun _ => rfl
    have heq : ComputableInPolyTime (fun p : ℕ × TwoSiteEntry d => decide (p.2.1 = p.2.2.1))
        (encPair encUnary (encTwoSiteEntry d)) encBool := by
      have h1 : ComputableInPolyTime
          (fun p : ℕ × TwoSiteEntry d => decide (p.2.1.1.val = p.2.2.1.1.val) &&
            decide (p.2.1.2.val = p.2.2.1.2.val))
          (encPair encUnary (encTwoSiteEntry d)) encBool := by fun_prop
      refine h1.of_enc_eq fun p => congrArg encBool ?_
      rcases p with ⟨j, ⟨r1, r2⟩, ⟨c1, c2⟩, z⟩
      simp [Prod.ext_iff, Fin.ext_iff]
    have hza := (ComputableInPolyTime.fst encRat (encPair encRat (encPair encRat encRat))).comp hz
    have hzbcd := (ComputableInPolyTime.snd encRat (encPair encRat (encPair encRat encRat))).comp hz
    have hzb := (ComputableInPolyTime.fst encRat (encPair encRat encRat)).comp hzbcd
    have hzcd := (ComputableInPolyTime.snd encRat (encPair encRat encRat)).comp hzbcd
    have hzc := (ComputableInPolyTime.fst encRat encRat).comp hzcd
    have hzd := (ComputableInPolyTime.snd encRat encRat).comp hzcd
    have ht0 : ComputableInPolyTime
        (fun p : ℕ × TwoSiteEntry d => (p.1, p.2.1, p.2.2.1, (0 : ℕ), (p.2.2.2.1, p.2.2.2.2.1)))
        (encPair encUnary (encTwoSiteEntry d)) (encHamElemTerm d) :=
      hj.prod (hr.prod (hc.prod ((ComputableInPolyTime.const 0).prod (hza.prod hzb))))
    have ht1 : ComputableInPolyTime
        (fun p : ℕ × TwoSiteEntry d => (p.1, p.2.1, p.2.2.1, (1 : ℕ), (p.2.2.2.1, p.2.2.2.2.1)))
        (encPair encUnary (encTwoSiteEntry d)) (encHamElemTerm d) :=
      hj.prod (hr.prod (hc.prod ((ComputableInPolyTime.const 1).prod (hza.prod hzb))))
    have ht2 : ComputableInPolyTime
        (fun p : ℕ × TwoSiteEntry d =>
          (p.1, p.2.1, p.2.2.1, (2 : ℕ), (p.2.2.2.2.2.1, p.2.2.2.2.2.2)))
        (encPair encUnary (encTwoSiteEntry d)) (encHamElemTerm d) :=
      hj.prod (hr.prod (hc.prod ((ComputableInPolyTime.const 2).prod (hzc.prod hzd))))
    have hnil : ComputableInPolyTime (fun _ : ℕ × TwoSiteEntry d => ([] : List (HamElemTerm d)))
        (encPair encUnary (encTwoSiteEntry d)) (encList (encHamElemTerm d)) :=
      ComputableInPolyTime.const []
    have hL1 := ComputableInPolyTime.cons' ht0 (ComputableInPolyTime.cons' ht0 hnil)
    have hL2 := ComputableInPolyTime.cons' ht1 (ComputableInPolyTime.cons' ht2 hnil)
    exact (ComputableInPolyTime.ite' heq hL1 hL2).of_enc_eq fun p => by
      simp only [expandTwoSiteEntry, decide_eq_true_eq]
  have hinner : ComputableInPolyTime
      (fun p : TwoSiteTerm d × ℕ => p.1.flatMap (expandTwoSiteEntry p.2))
      (encPair (encTwoSiteTerm d) encUnary) (encList (encHamElemTerm d)) := by
    have hts := ComputableInPolyTime.fst (encTwoSiteTerm d) encUnary
    have hj := ComputableInPolyTime.snd (encTwoSiteTerm d) encUnary
    have hstep : ComputableInPolyTime
        (fun q : (TwoSiteTerm d × ℕ) × TwoSiteEntry d => expandTwoSiteEntry q.1.2 q.2)
        (encPair (encPair (encTwoSiteTerm d) encUnary) (encTwoSiteEntry d))
        (encList (encHamElemTerm d)) :=
      hexp.comp ((hj.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.flatMapWithInput hts hstep
  have hmap := (ComputableInPolyTime.map hinner).comp hzip
  exact ((ComputableInPolyTime.flatten (encHamElemTerm d)).comp hmap).of_enc_eq fun inst => by
    simp [flattenHamTerms, List.flatMap_def]

private theorem computableInPolyTime_hamMBits :
    ComputableInPolyTime hamMBits encUnary encUnary := by
  unfold hamMBits
  have harg : ComputableInPolyTime (fun n : ℕ => 2 * n + 2) encUnary encUnary := by fun_prop
  have hclog := (ComputableInPolyTime.unary_clog_const 2).comp harg
  exact ComputableInPolyTime.unary_succ.comp hclog

private theorem computableInPolyTime_hamUBits :
    ComputableInPolyTime hamUBits encUnary encUnary := by
  have hmb := computableInPolyTime_hamMBits
  have hP : ComputableInPolyTime hamPrec encUnary encUnary := by unfold hamPrec; fun_prop
  unfold hamUBits; fun_prop

private theorem computableInPolyTime_clampInt {α : Type} {enc : α ↪ List Bool}
    {lo hi x : α → ℤ} (hlo : ComputableInPolyTime lo enc encIntBin)
    (hhi : ComputableInPolyTime hi enc encIntBin) (hx : ComputableInPolyTime x enc encIntBin) :
    ComputableInPolyTime (fun a => clampInt (lo a) (hi a) (x a)) enc encIntBin :=
  (ComputableInPolyTime.ite' (ComputableInPolyTime.intBin_lt' hx hlo) hlo
    (ComputableInPolyTime.ite' (ComputableInPolyTime.intBin_lt' hhi hx) hhi hx)).of_enc_eq
    fun a => by simp only [clampInt, decide_eq_true_eq]

private abbrev encHamCtrlIn (d : ℕ) :=
  encPair (encPair encUnary (encOneDLocalHamInst d)) (encPair encBits encUnary)

private theorem computableInPolyTime_hamSeedParts (d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ =>
        bitsToNatLE (p.2.1.take (hamMBits p.1.1))) (encHamCtrlIn d) encNat ∧
    ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ =>
        bitsToNatLE ((p.2.1.drop (hamMBits p.1.1)).take (hamUBits p.1.1)))
      (encHamCtrlIn d) encNat := by
  have hL : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => p.1.1) (encHamCtrlIn d) encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hseed : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => p.2.1) (encHamCtrlIn d) encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hmb := computableInPolyTime_hamMBits.comp hL
  have hub := computableInPolyTime_hamUBits.comp hL
  exact ⟨computableInPolyTime_bitsToNatLE.comp (ComputableInPolyTime.bitsTakeWithInput hseed hmb),
    computableInPolyTime_bitsToNatLE.comp
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hseed hmb) hub)⟩

private theorem computableInPolyTime_hamCtrlIn_L (d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => p.1.1) (encHamCtrlIn d) encUnary :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)

private theorem computableInPolyTime_hamCtrlIn_inst (d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => p.1.2)
      (encHamCtrlIn d) (encOneDLocalHamInst d) :=
  (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)

private theorem computableInPolyTime_hamTermParts (d : ℕ) (hd : 2 ≤ d) :
    ComputableInPolyTime (hamSelTerm d hd) (encHamCtrlIn d) (encHamElemTerm d) ∧
    ComputableInPolyTime (hamTermWeight d hd) (encHamCtrlIn d) encIntBin ∧
    ComputableInPolyTime (hamTermActive d hd) (encHamCtrlIn d) encBool := by
  obtain ⟨hm_bin, hu_bin⟩ := computableInPolyTime_hamSeedParts d
  have hL := computableInPolyTime_hamCtrlIn_L d
  have hinst := computableInPolyTime_hamCtrlIn_inst d
  have hP : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => hamPrec p.1.1)
      (encHamCtrlIn d) encUnary :=
    (show ComputableInPolyTime hamPrec encUnary encUnary from by unfold hamPrec; fun_prop).comp hL
  have hflat : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => flattenHamTerms p.1.2)
      (encHamCtrlIn d) (encList (encHamElemTerm d)) :=
    (computableInPolyTime_flattenHamTerms d).comp hinst
  have hflat_len : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => (flattenHamTerms p.1.2).length)
      (encHamCtrlIn d) encUnary := (ComputableInPolyTime.length_list (encHamElemTerm d)).comp hflat
  let dflt : HamElemTerm d := (0, (⟨0, by omega⟩, ⟨0, by omega⟩),
    (⟨0, by omega⟩, ⟨0, by omega⟩), 0, (0, 0))
  have ht : ComputableInPolyTime (hamSelTerm d hd) (encHamCtrlIn d) (encHamElemTerm d) :=
    (ComputableInPolyTime.listGetD_binary dflt hflat hm_bin).of_enc_eq fun _ => rfl
  have ht_ab : ComputableInPolyTime (fun p => (hamSelTerm d hd p).2.2.2.2)
      (encHamCtrlIn d) (encPair encRat encRat) :=
    (ComputableInPolyTime.snd encUnary (encPair encRat encRat)).comp
      ((ComputableInPolyTime.snd (encPair (encFin d) (encFin d)) _).comp
        ((ComputableInPolyTime.snd (encPair (encFin d) (encFin d)) _).comp
          ((ComputableInPolyTime.snd encUnary _).comp ht)))
  have hw : ComputableInPolyTime (hamTermWeight d hd) (encHamCtrlIn d) encIntBin :=
    (computableInPolyTime_approxQSqrt2.comp (hP.prod ht_ab)).of_enc_eq fun _ => rfl
  have hta : ComputableInPolyTime (hamTermActive d hd) (encHamCtrlIn d) encBool :=
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' hm_bin (ComputableInPolyTime.unary_to_binary.comp hflat_len))
      (ComputableInPolyTime.binary_lt' hu_bin (ComputableInPolyTime.intBin_natAbs.comp hw)))
      |>.of_enc_eq fun _ => rfl
  exact ⟨ht, hw, hta⟩

private theorem computableInPolyTime_hamMidParts (d : ℕ) :
    ComputableInPolyTime (hamShiftActive d) (encHamCtrlIn d) encBool ∧
    ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ =>
        hamMidWeight p.1.1 p.1.2.a p.1.2.b) (encHamCtrlIn d) encIntBin := by
  obtain ⟨hm_bin, hu_bin⟩ := computableInPolyTime_hamSeedParts d
  have hL := computableInPolyTime_hamCtrlIn_L d
  have hinst := computableInPolyTime_hamCtrlIn_inst d
  have hinst_tuple : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ =>
        (p.1.2.terms, (p.1.2.a, (p.1.2.b, (p.1.2.invGap, p.1.2.normCap)))))
      (encHamCtrlIn d) (encPair (encList (encTwoSiteTerm d))
        (encPair encRat (encPair encRat (encPair encUnary encUnary)))) :=
    hinst.of_enc_eq fun _ => rfl
  have hinst_abgc := (ComputableInPolyTime.snd _ _).comp hinst_tuple
  have hinst_a := (ComputableInPolyTime.fst encRat _).comp hinst_abgc
  have hinst_b := (ComputableInPolyTime.fst encRat _).comp
    ((ComputableInPolyTime.snd encRat _).comp hinst_abgc)
  have hP1 : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => hamPrec p.1.1 - 1)
      (encHamCtrlIn d) encUnary :=
    (show ComputableInPolyTime (fun n : ℕ => hamPrec n - 1) encUnary encUnary from by
      unfold hamPrec; fun_prop).comp hL
  have h2P1 := ComputableInPolyTime.binary_two_pow.comp hP1
  have hSZ := ComputableInPolyTime.intBin_natCast.comp h2P1
  have hB1 := ComputableInPolyTime.intBin_natCast_unary.comp
    ((show ComputableInPolyTime (fun n : ℕ => n * n + 1) encUnary encUnary from by
      fun_prop).comp hL)
  have hB2 := ComputableInPolyTime.intBin_natCast_unary.comp
    ((show ComputableInPolyTime (fun n : ℕ => n * n + 2) encUnary encUnary from by
      fun_prop).comp hL)
  have hhiA := ComputableInPolyTime.intBin_mul' hB1 hSZ
  have hhiB := ComputableInPolyTime.intBin_mul' hB2 hSZ
  have hlo := ComputableInPolyTime.intBin_neg.comp hhiA
  have hmidW : ComputableInPolyTime (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ =>
      hamMidWeight p.1.1 p.1.2.a p.1.2.b) (encHamCtrlIn d) encIntBin :=
    (ComputableInPolyTime.intBin_add'
      (computableInPolyTime_clampInt hlo hhiA
        (computableInPolyTime_approxRatScaled.comp (h2P1.prod hinst_a)))
      (computableInPolyTime_clampInt hlo hhiB
        (computableInPolyTime_approxRatScaled.comp (h2P1.prod hinst_b)))).of_enc_eq fun _ => rfl
  have h2L_bin : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => 2 * p.1.1)
      (encHamCtrlIn d) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((show ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary from by fun_prop).comp hL)
  have hshift : ComputableInPolyTime (hamShiftActive d) (encHamCtrlIn d) encBool := by
    have heq : ComputableInPolyTime (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ =>
        decide (bitsToNatLE (p.2.1.take (hamMBits p.1.1)) = 2 * p.1.1))
        (encHamCtrlIn d) encBool :=
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_le' hm_bin h2L_bin)
        (ComputableInPolyTime.binary_le' h2L_bin hm_bin)).of_enc_eq fun p => congrArg encBool (by
          rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
            decide_eq_true_eq]
          omega)
    exact (ComputableInPolyTime.bool_and' heq
      (ComputableInPolyTime.binary_lt' hu_bin (ComputableInPolyTime.intBin_natAbs.comp hmidW)))
      |>.of_enc_eq fun _ => rfl
  exact ⟨hshift, hmidW⟩

/-- **Polynomial-time computability of `hamControlBit d`**. -/
theorem computableInPolyTime_hamControlBit (d : ℕ) (hd : 2 ≤ d) :
    ComputableInPolyTime (hamControlBit d hd)
      (encPair (encPair encUnary (encOneDLocalHamInst d)) (encPair encBits encUnary)) encBool := by
  obtain ⟨ht, hw, htermActive⟩ := computableInPolyTime_hamTermParts d hd
  obtain ⟨hshiftActive, hmidW⟩ := computableInPolyTime_hamMidParts d
  have hL := computableInPolyTime_hamCtrlIn_L d
  have hinst := computableInPolyTime_hamCtrlIn_inst d
  have hk : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => p.2.2) (encHamCtrlIn d) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hterms_len : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => p.1.2.terms.length)
      (encHamCtrlIn d) encUnary :=
    (ComputableInPolyTime.length_list (encTwoSiteTerm d)).comp
      ((ComputableInPolyTime.fst _ _).comp (hinst.of_enc_eq (encD :=
        encPair (encList (encTwoSiteTerm d))
          (encPair encRat (encPair encRat (encPair encUnary encUnary)))) fun _ => rfl))
  have ht_site := (ComputableInPolyTime.fst encUnary _).comp ht
  have ht_rest1 := (ComputableInPolyTime.snd encUnary _).comp ht
  have ht_r := (ComputableInPolyTime.fst (encPair (encFin d) (encFin d)) _).comp ht_rest1
  have ht_rest2 := (ComputableInPolyTime.snd (encPair (encFin d) (encFin d)) _).comp ht_rest1
  have ht_c := (ComputableInPolyTime.fst (encPair (encFin d) (encFin d)) _).comp ht_rest2
  have ht_kind := (ComputableInPolyTime.fst encUnary (encPair encRat encRat)).comp
    ((ComputableInPolyTime.snd (encPair (encFin d) (encFin d)) _).comp ht_rest2)
  have hlin (c : ℕ) : ComputableInPolyTime
      (fun p : (ℕ × OneDLocalHamInst d) × List Bool × ℕ => 2 * p.1.1 + c)
      (encHamCtrlIn d) encUnary :=
    (show ComputableInPolyTime (fun n : ℕ => 2 * n + c) encUnary encUnary from by fun_prop).comp hL
  have heqU {f g : (ℕ × OneDLocalHamInst d) × List Bool × ℕ → ℕ}
      (hf : ComputableInPolyTime f (encHamCtrlIn d) encUnary)
      (hg : ComputableInPolyTime g (encHamCtrlIn d) encUnary) :
      ComputableInPolyTime (fun p => decide (f p = g p)) (encHamCtrlIn d) encBool :=
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_le' hf hg) (ComputableInPolyTime.unary_le' hg hf)).of_enc_eq
      fun p => congrArg encBool (by
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq]
        omega)
  have hbit (f : (ℕ × OneDLocalHamInst d) × List Bool × ℕ → ℕ)
      (hf : ComputableInPolyTime f (encHamCtrlIn d) encUnary) (c : ℕ) :
      ComputableInPolyTime (fun p => (f p).testBit (p.2.2 - (2 * p.1.1 + c)))
        (encHamCtrlIn d) encBool :=
    ComputableInPolyTime.unary_testBit' hf
      (ComputableInPolyTime.unary_sub.comp (hk.prod (hlin c)))
  let q := quditBits d
  have hr1u : ComputableInPolyTime (fun p => (hamSelTerm d hd p).2.1.1.val)
      (encHamCtrlIn d) encUnary :=
    ((ComputableInPolyTime.fst (encFin d) (encFin d)).comp ht_r).of_enc_eq fun _ => rfl
  have hr2u : ComputableInPolyTime (fun p => (hamSelTerm d hd p).2.1.2.val)
      (encHamCtrlIn d) encUnary :=
    ((ComputableInPolyTime.snd (encFin d) (encFin d)).comp ht_r).of_enc_eq fun _ => rfl
  have hc1u : ComputableInPolyTime (fun p => (hamSelTerm d hd p).2.2.1.1.val)
      (encHamCtrlIn d) encUnary :=
    ((ComputableInPolyTime.fst (encFin d) (encFin d)).comp ht_c).of_enc_eq fun _ => rfl
  have hc2u : ComputableInPolyTime (fun p => (hamSelTerm d hd p).2.2.1.2.val)
      (encHamCtrlIn d) encUnary :=
    ((ComputableInPolyTime.snd (encFin d) (encFin d)).comp ht_c).of_enc_eq fun _ => rfl
  have hb_site := ComputableInPolyTime.bool_and' htermActive (heqU ht_site hk)
  have hb_active := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.unary_sub.comp (hk.prod hL))
    (ComputableInPolyTime.unary_succ.comp hterms_len)
  have hb_diag := ComputableInPolyTime.bool_and' htermActive
    (heqU ht_kind (ComputableInPolyTime.const 0))
  have hb_re := ComputableInPolyTime.bool_and' htermActive
    (heqU ht_kind (ComputableInPolyTime.const 1))
  have hb_im := ComputableInPolyTime.bool_and' htermActive
    (heqU ht_kind (ComputableInPolyTime.const 2))
  have hb_sign := ComputableInPolyTime.ite' htermActive
    (ComputableInPolyTime.intBin_isPos.comp hw) (ComputableInPolyTime.intBin_isNeg.comp hmidW)
  have hhi :=
    ComputableInPolyTime.ite' (heqU hk (hlin (1 + 4 * q))) hb_diag <|
    ComputableInPolyTime.ite' (heqU hk (hlin (2 + 4 * q))) hb_re <|
    ComputableInPolyTime.ite' (heqU hk (hlin (3 + 4 * q))) hb_im <|
    ComputableInPolyTime.ite' (heqU hk (hlin (4 + 4 * q))) hshiftActive <|
    ComputableInPolyTime.ite' (heqU hk (hlin (5 + 4 * q))) hb_sign
      (ComputableInPolyTime.const false)
  have hfull :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hk hL) hb_site <|
    ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hk (hlin 1)) hb_active <|
    ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hk (hlin (1 + q)))
      (hbit _ hr1u 1) <|
    ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hk (hlin (1 + 2 * q)))
      (hbit _ hr2u (1 + q)) <|
    ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hk (hlin (1 + 3 * q)))
      (hbit _ hc1u (1 + 2 * q)) <|
    ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hk (hlin (1 + 4 * q)))
      (hbit _ hc2u (1 + 3 * q)) hhi
  refine hfull.of_enc_eq fun p => congrArg encBool ?_
  dsimp only [hamControlBit, q]
  simp only [decide_eq_true_eq]
  rfl

/-- Specialize `computableInPolyTime_hamControlBit` to any instance type `α` projecting to
`OneDLocalHamInst d` using the encoded length `(enc a).length` as scale `L`. -/
theorem computableInPolyTime_hamControlBit_via {α : Type} {enc : α ↪ List Bool}
    {d : ℕ} (hd : 2 ≤ d) (proj : α → OneDLocalHamInst d)
    (hproj : ComputableInPolyTime proj enc (encOneDLocalHamInst d)) :
    ComputableInPolyTime
      (fun p : α × List Bool × ℕ => hamControlBit d hd (((enc p.1).length, proj p.1), p.2))
      (encPair enc (encPair encBits encUnary)) encBool := by
  have hfst := ComputableInPolyTime.fst enc (encPair encBits encUnary)
  have hsnd := ComputableInPolyTime.snd enc (encPair encBits encUnary)
  have hL := (ComputableInPolyTime.encoding_length enc).comp hfst
  have hp := hproj.comp hfst
  exact (computableInPolyTime_hamControlBit d hd).comp ((hL.prod hp).prod hsnd)

end Papers.arxiv_0810_4840
