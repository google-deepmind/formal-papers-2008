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

public import Papers.arxiv_0810_4840.HamiltonianGadgetHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard-Test Gadget Definitions and Monomial Evaluation

This module defines the dyadic-coefficient Hamiltonian operator `approxOneDHam`, the clamped
midpoint shift `approxMid`, and the 5-stage quantum Hadamard-test gadget `hamGadgetCodes` together
with its classical setup (`hamG1SetupCodes`), monomial phase-and-swap block (`hamG3PhaseCodes`),
and exact basis-state evaluation lemmas.

## Main definitions

- `approxOneDHam`, `approxMid`: dyadic-coefficient Hamiltonian operator and clamped midpoint shift.
- `hamGadgetCodes`: complete 5-stage quantum Hadamard-test gadget for a single elementary term.

## Main results

- `wellFormed_hamGadgetCodes`: wire-bounds and well-formedness of every gate in `hamGadgetCodes`.
- `eval_hamG3PhaseCodes_ket`: exact monomial action of the controlled phase-and-swap block.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### Approximate Hamiltonian Operator and Midpoint Shift -/

section ApproxHam

/-- Dyadic-coefficient approximation of `evalOneDHam inst` at precision `P = hamPrec L`. -/
@[expose] noncomputable def approxOneDHam {d : ℕ} (L : ℕ) (inst : OneDLocalHamInst d) :
    Qudits inst.sites d →ₗ[ℂ] Qudits inst.sites d :=
  ((flattenHamTerms inst).map fun t =>
    ((((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℤ) : ℝ) /
      (2 : ℝ) ^ (hamPrec L) : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum

/-- Explicit sum formula for `approxOneDHam`. -/
theorem approxOneDHam_eq {d : ℕ} (L : ℕ) (inst : OneDLocalHamInst d) :
    approxOneDHam L inst =
      ((flattenHamTerms inst).map fun t =>
        ((((approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 : ℤ) : ℝ) /
          (2 : ℝ) ^ (hamPrec L) : ℝ) : ℂ) • evalHamElemOp (n := inst.sites) t).sum := rfl

/-- Dyadic-coefficient approximation of `hamClampedMid L a b` at precision `P = hamPrec L`. -/
@[expose] noncomputable def approxMid (L : ℕ) (a b : ℚ) : ℝ :=
  (hamMidWeight L a b : ℝ) / (2 : ℝ) ^ (hamPrec L)

/-- Explicit formula for `approxMid`. -/
theorem approxMid_eq (L : ℕ) (a b : ℚ) :
    approxMid L a b = (hamMidWeight L a b : ℝ) / (2 : ℝ) ^ (hamPrec L) := rfl

end ApproxHam

/-! ### Single-Qubit Hadamard Range and Phase Gate Evaluation Helpers -/

section QuantumPrimitives

theorem eval_singleHadamard_ket {W : ℕ} (q : Fin W) (z : Fin W → Bool) (hz : z q = false) :
    Circuit.eval (Circuit.ofPhaseCodes W [(false, (true, q.val, []))]) (ket z) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update z q false) +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update z q true) := by
  have hof : Circuit.ofPhaseCodes W [(false, (true, q.val, []))] =
      Circuit.ofCodes W [(true, q.val, [])] := rfl
  obtain ⟨p, hp⟩ : ∃ p, GateCode.toPlacedGate? W (true, q.val, []) = some p :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨q.isLt, rfl⟩)
  rw [hof, Circuit.ofCodes, List.filterMap_cons, hp, List.filterMap_nil, Circuit.eval_cons,
    Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hp q.isLt, Fintype.sum_bool]
  simp only [Fin.eta, hz, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
  exact add_comm _ _

theorem eval_singleHadamard_ket_general {W : ℕ} (q : Fin W) (z : Fin W → Bool) :
    Circuit.eval (Circuit.ofPhaseCodes W [(false, (true, q.val, []))]) (ket z) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (Function.update z q false) +
      ((if z q = true then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update z q true) := by
  have hof : Circuit.ofPhaseCodes W [(false, (true, q.val, []))] =
      Circuit.ofCodes W [(true, q.val, [])] := rfl
  obtain ⟨p, hp⟩ : ∃ p, GateCode.toPlacedGate? W (true, q.val, []) = some p :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨q.isLt, rfl⟩)
  rw [hof, Circuit.ofCodes, List.filterMap_cons, hp, List.filterMap_nil, Circuit.eval_cons,
    Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hp q.isLt, Fintype.sum_bool]
  simp only [Fin.eta, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul]
  exact add_comm _ _

theorem eval_singlePhase_ket {W : ℕ} (inv : Bool) (t : ℕ) (ht : t < W)
    (z : Fin W → Bool) :
    Circuit.eval (Circuit.ofPhaseCodes W [(true, (inv, t, []))]) (ket z) =
      (if readBit z t = true then (bif inv then -Complex.I else Complex.I) else 1) • ket z := by
  have hp : PhaseGateCode.toPlacedGate? W (true, (inv, t, [])) =
      some (PlacedGate.ctrlPhase inv
        ⟨fun _ : Fin 1 => ⟨t, ht⟩, fun i j _ => Subsingleton.elim i j⟩) := by
    simp only [PhaseGateCode.toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq]
    congr 1; ext i; fin_cases i; rfl
  rw [Circuit.ofPhaseCodes, List.filterMap_cons, hp, List.filterMap_nil, Circuit.eval_cons,
    Circuit.eval_nil, PlacedGate.eval_ctrlPhase_ket]
  congr 1
  by_cases h : readBit z t = true
  · rw [ite_eq_left h, ite_eq_left]
    intro _; rw [readBit_of_lt _ ht] at h; exact h
  · rw [ite_eq_right h, ite_eq_right]
    intro hall; apply h; rw [readBit_of_lt _ ht]; exact hall ⟨0, Nat.zero_lt_one⟩

theorem eval_hadamardRange_ket {W base : ℕ} :
    ∀ (k : ℕ) (hk : base + k ≤ W) (z : Fin W → Bool),
      (∀ j < k, readBit z (base + j) = false) →
      Circuit.eval
        (Circuit.ofPhaseCodes W ((List.range k).map fun j => (false, (true, base + j, []))))
        (ket z) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k) •
          ∑ r : Fin k → Bool, ket (glue (blockEmb base hk) r z) := by
  intro k
  induction k with
  | zero =>
    intro hk z _
    simp only [List.range_zero, List.map_nil, Circuit.ofPhaseCodes, List.filterMap_nil,
      Circuit.eval_nil, pow_zero, one_smul]
    rw [Finset.sum_eq_single Fin.elim0]
    · exact congrArg ket (funext fun q =>
        (glue_of_not (blockEmb base hk) Fin.elim0 z fun i => i.elim0).symm)
    · intro r _ hr; exact (hr (Subsingleton.elim r Fin.elim0)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ k ih =>
    intro hk z hz
    have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
        Circuit.ofPhaseCodes W (gs₁ ++ gs₂) =
          Circuit.ofPhaseCodes W gs₁ ++ Circuit.ofPhaseCodes W gs₂ :=
      fun _ _ => List.filterMap_append
    rw [List.range_succ, List.map_append, List.map_singleton, hof_app, Circuit.eval_append,
      ih (by omega) z (fun j hj => hz j (by omega)), map_smul, map_sum]
    have hterm (r : Fin k → Bool) :
        Circuit.eval (Circuit.ofPhaseCodes W [(false, (true, base + k, []))])
          (ket (glue (blockEmb base (by omega : base + k ≤ W)) r z)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ∑ b : Bool, ket (glue (blockEmb base hk) (Fin.snoc r b) z) := by
      have hzk : glue (blockEmb base (by omega : base + k ≤ W)) r z ⟨base + k, by omega⟩ =
          false := by
        rw [glue_of_not _ r z fun i hi => by
            have := congrArg Fin.val hi; rw [blockEmb_apply_val] at this; dsimp only at this; omega]
        have := hz k (Nat.lt_succ_self k)
        rwa [readBit_of_lt _ (by omega)] at this
      rw [eval_singleHadamard_ket ⟨base + k, by omega⟩ _ hzk, Fintype.sum_bool, smul_add]
      have hupd (b : Bool) :
          Function.update (glue (blockEmb base (by omega : base + k ≤ W)) r z)
            ⟨base + k, by omega⟩ b =
          glue (blockEmb base hk) (Fin.snoc r b) z := by
        funext q
        by_cases hq1 : base ≤ q.val ∧ q.val < base + k
        · have hne : q ≠ ⟨base + k, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          let idx : Fin k := ⟨q.val - base, by omega⟩
          have hqe1 : q = blockEmb base (by omega : base + k ≤ W) idx := by
            apply Fin.ext; simp [blockEmb_apply_val, idx]; omega
          have hqe2 : q = blockEmb base hk (Fin.castSucc idx) := by
            apply Fin.ext; simp [blockEmb_apply_val, idx]; omega
          rw [Function.update_of_ne hne]
          conv_lhs => rw [hqe1]
          conv_rhs => rw [hqe2]
          rw [glue_apply_emb, glue_apply_emb, Fin.snoc_castSucc]
        · by_cases hq2 : q = ⟨base + k, by omega⟩
          · subst hq2
            have hqe2 : (⟨base + k, by omega⟩ : Fin W) = blockEmb base hk (Fin.last k) := by
              apply Fin.ext; simp [blockEmb_apply_val]; omega
            rw [Function.update_self, hqe2, glue_apply_emb, Fin.snoc_last]
          · rw [Function.update_of_ne hq2,
              glue_of_not _ r z fun i hi => by
                have := congrArg Fin.val hi; rw [blockEmb_apply_val] at this; omega,
              glue_of_not _ (Fin.snoc r b) z fun i hi => by
                have := congrArg Fin.val hi; rw [blockEmb_apply_val] at this
                have hne : q.val ≠ base + k := fun h => hq2 (Fin.ext h)
                omega]
      rw [hupd false, hupd true, add_comm]
    simp_rw [hterm, ← Finset.smul_sum, smul_smul, ← pow_succ]
    congr 1
    let eSnoc : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun v => (Fin.init v, v (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => Fin.snoc_init_self v
        right_inv := fun p => by ext <;> simp }
    symm
    rw [Fintype.sum_equiv eSnoc _ (fun p => ket (glue (blockEmb base hk) (Fin.snoc p.1 p.2) z))
      (fun r => by simp [eSnoc]), Fintype.sum_prod_type]

end QuantumPrimitives

/-! ### The `2 * q`-Qubit Hadamard-Test Gadget -/

section HadamardGadget

/-- Classical setup computing `offDiag := isRe || isIm` and `inRC := (S == r) || (S == c)`
using `eqWork` and temporary wires `t0, t1` (restored to `false`). -/
@[expose] def hamG1SetupCodes (q rBase cBase sBase ctrlRe ctrlIm offDiag inRC t0 t1 eqWork : ℕ) :
    List GateCode :=
  [(false, offDiag, [ctrlRe]),
   (false, offDiag, [ctrlIm]),
   (false, offDiag, [ctrlRe, ctrlIm])] ++
  eqVecCodes (2 * q) sBase rBase eqWork t0 ++
  eqVecCodes (2 * q) sBase cBase eqWork t1 ++
  [(false, inRC, [t0]),
   (false, inRC, [t1]),
   (false, inRC, [t0, t1])] ++
  eqVecCodes (2 * q) sBase cBase eqWork t1 ++
  eqVecCodes (2 * q) sBase rBase eqWork t0

/-- Controlled `r ↔ c` bit-flip sub-block on `S` (controlled by `hTest && offDiag && inRC`),
restoring all scratch wires `goSwap, t0, t1` to `false`. -/
@[expose] def hamG3SwapCodes (q rBase cBase sBase hTest offDiag inRC goSwap t0 t1 : ℕ) :
    List GateCode :=
  [(false, t0, [offDiag, inRC]),
   (false, goSwap, [hTest, t0])] ++
  ((List.range (2 * q)).flatMap fun b =>
    [(false, t1, [rBase + b]),
     (false, t1, [cBase + b]),
     (false, sBase + b, [goSwap, t1]),
     (false, t1, [cBase + b]),
     (false, t1, [rBase + b])]) ++
  [(false, goSwap, [hTest, t0]),
   (false, t0, [offDiag, inRC])]

/-- Monomial phase-and-swap block `G3` for the Hadamard test: applies `V_{rc}` on `S` controlled
by `hTest`, restoring all temporary wires `t0, t1, goSwap, eqFlag, eqWork..` to `false`. -/
@[expose] def hamG3PhaseCodes (q rBase cBase sBase ctrlIm hTest offDiag inRC goSwap eqFlag
    t0 t1 eqWork : ℕ) : List PhaseGateCode :=
  let pPre : List GateCode :=
    eqVecCodes (2 * q) sBase cBase eqWork t0 ++
    [(false, t1, [hTest, ctrlIm]), (false, eqFlag, [t1, t0])]
  let pMid : List GateCode :=
    [(false, eqFlag, [t1, t0])] ++
    eqVecCodes (2 * q) sBase cBase eqWork t0 ++
    [(false, eqFlag, [t1, inRC])]
  let pPost : List GateCode :=
    [(false, eqFlag, [t1, inRC]), (false, t1, [hTest, ctrlIm])]
  pPre.map (fun g => (false, g)) ++
  [(true, (false, eqFlag, [])), (true, (false, eqFlag, []))] ++
  pMid.map (fun g => (false, g)) ++
  [(true, (true, eqFlag, []))] ++
  pPost.map (fun g => (false, g)) ++
  (hamG3SwapCodes q rBase cBase sBase hTest offDiag inRC goSwap t0 t1).map fun g => (false, g)

/-- Final classical acceptance postprocessing `G5` (before wire-0 swap): computes
`eqFlag := (S == r)` and `ansWire := vRes && rawAns`. -/
@[expose] def hamG5PostCodes (q rBase sBase vRes ctrlDiag offDiag ctrlShift ctrlSign
    eqFlag inRC hTest coin t0 t1 t2 ansWire eqWork : ℕ) : List GateCode :=
  eqVecCodes (2 * q) sBase rBase eqWork eqFlag ++
  rawAnsCodes vRes ctrlDiag offDiag ctrlShift ctrlSign eqFlag inRC hTest coin t0 t1 t2 ansWire

/-- Complete quantum Hadamard-test gadget (all 5 stages plus final swap to wire `0`). -/
@[expose] def hamGadgetCodes (q rBase cBase sBase vRes ctrlDiag ctrlRe ctrlIm ctrlShift ctrlSign
    gBase : ℕ) : List PhaseGateCode :=
  let hTest := gBase
  let coin := gBase + 1
  let offDiag := gBase + 2
  let inRC := gBase + 3
  let goSwap := gBase + 4
  let eqFlag := gBase + 5
  let t0 := gBase + 6
  let t1 := gBase + 7
  let t2 := gBase + 8
  let ansWire := gBase + 9
  let eqWork := gBase + 10
  (hamG1SetupCodes q rBase cBase sBase ctrlRe ctrlIm offDiag inRC t0 t1 eqWork).map
    (fun g => (false, g)) ++
  [(false, (true, hTest, []))] ++
  hamG3PhaseCodes q rBase cBase sBase ctrlIm hTest offDiag inRC goSwap eqFlag t0 t1 eqWork ++
  [(false, (true, hTest, [])), (false, (true, coin, []))] ++
  (hamG5PostCodes q rBase sBase vRes ctrlDiag offDiag ctrlShift ctrlSign eqFlag inRC hTest coin
    t0 t1 t2 ansWire eqWork ++ GateCode.swapCodes ansWire).map fun g => (false, g)

/-- Explicit gate-list formula for `hamG1SetupCodes`. -/
theorem hamG1SetupCodes_eq (q rBase cBase sBase ctrlRe ctrlIm offDiag inRC t0 t1 eqWork : ℕ) :
    hamG1SetupCodes q rBase cBase sBase ctrlRe ctrlIm offDiag inRC t0 t1 eqWork =
      [(false, offDiag, [ctrlRe]), (false, offDiag, [ctrlIm]),
       (false, offDiag, [ctrlRe, ctrlIm])] ++
      eqVecCodes (2 * q) sBase rBase eqWork t0 ++
      eqVecCodes (2 * q) sBase cBase eqWork t1 ++
      [(false, inRC, [t0]), (false, inRC, [t1]), (false, inRC, [t0, t1])] ++
      eqVecCodes (2 * q) sBase cBase eqWork t1 ++
      eqVecCodes (2 * q) sBase rBase eqWork t0 := rfl

/-- Explicit gate-list formula for `hamG3SwapCodes`. -/
theorem hamG3SwapCodes_eq (q rBase cBase sBase hTest offDiag inRC goSwap t0 t1 : ℕ) :
    hamG3SwapCodes q rBase cBase sBase hTest offDiag inRC goSwap t0 t1 =
      [(false, t0, [offDiag, inRC]), (false, goSwap, [hTest, t0])] ++
      ((List.range (2 * q)).flatMap fun b =>
        [(false, t1, [rBase + b]), (false, t1, [cBase + b]),
         (false, sBase + b, [goSwap, t1]), (false, t1, [cBase + b]),
         (false, t1, [rBase + b])]) ++
      [(false, goSwap, [hTest, t0]), (false, t0, [offDiag, inRC])] := rfl

/-- Explicit gate-list formula for `hamG3PhaseCodes`. -/
theorem hamG3PhaseCodes_eq (q rBase cBase sBase ctrlIm hTest offDiag inRC goSwap eqFlag
    t0 t1 eqWork : ℕ) :
    hamG3PhaseCodes q rBase cBase sBase ctrlIm hTest offDiag inRC goSwap eqFlag t0 t1 eqWork =
      (eqVecCodes (2 * q) sBase cBase eqWork t0 ++
        [(false, t1, [hTest, ctrlIm]), (false, eqFlag, [t1, t0])]).map (fun g => (false, g)) ++
      [(true, (false, eqFlag, [])), (true, (false, eqFlag, []))] ++
      ([(false, eqFlag, [t1, t0])] ++ eqVecCodes (2 * q) sBase cBase eqWork t0 ++
        [(false, eqFlag, [t1, inRC])]).map (fun g => (false, g)) ++
      [(true, (true, eqFlag, []))] ++
      ([(false, eqFlag, [t1, inRC]), (false, t1, [hTest, ctrlIm])]).map (fun g => (false, g)) ++
      (hamG3SwapCodes q rBase cBase sBase hTest offDiag inRC goSwap t0 t1).map
        fun g => (false, g) := rfl

/-- Explicit gate-list formula for `hamG5PostCodes`. -/
theorem hamG5PostCodes_eq (q rBase sBase vRes ctrlDiag offDiag ctrlShift ctrlSign
    eqFlag inRC hTest coin t0 t1 t2 ansWire eqWork : ℕ) :
    hamG5PostCodes q rBase sBase vRes ctrlDiag offDiag ctrlShift ctrlSign
        eqFlag inRC hTest coin t0 t1 t2 ansWire eqWork =
      eqVecCodes (2 * q) sBase rBase eqWork eqFlag ++
      rawAnsCodes vRes ctrlDiag offDiag ctrlShift ctrlSign eqFlag inRC hTest coin
        t0 t1 t2 ansWire := rfl

/-- Explicit gate-list formula for `hamGadgetCodes`. -/
theorem hamGadgetCodes_eq (q rBase cBase sBase vRes ctrlDiag ctrlRe ctrlIm ctrlShift ctrlSign
    gBase : ℕ) :
    hamGadgetCodes q rBase cBase sBase vRes ctrlDiag ctrlRe ctrlIm ctrlShift ctrlSign gBase =
      (hamG1SetupCodes q rBase cBase sBase ctrlRe ctrlIm (gBase + 2) (gBase + 3) (gBase + 6)
        (gBase + 7) (gBase + 10)).map (fun g => (false, g)) ++
      [(false, (true, gBase, []))] ++
      hamG3PhaseCodes q rBase cBase sBase ctrlIm gBase (gBase + 2) (gBase + 3) (gBase + 4)
        (gBase + 5) (gBase + 6) (gBase + 7) (gBase + 10) ++
      [(false, (true, gBase, [])), (false, (true, gBase + 1, []))] ++
      (hamG5PostCodes q rBase sBase vRes ctrlDiag (gBase + 2) ctrlShift ctrlSign (gBase + 5)
        (gBase + 3) gBase (gBase + 1) (gBase + 6) (gBase + 7) (gBase + 8) (gBase + 9)
        (gBase + 10) ++ GateCode.swapCodes (gBase + 9)).map fun g => (false, g) := rfl

theorem isClassical_hamG1SetupCodes {W q rBase cBase sBase ctrlRe ctrlIm gBase : ℕ}
    (hr : rBase + 2 * q ≤ gBase) (hc : cBase + 2 * q ≤ gBase) (hs : sBase + 2 * q ≤ gBase)
    (hre : ctrlRe < gBase) (him : ctrlIm < gBase) (hre_ne : ctrlRe ≠ ctrlIm)
    (hW : gBase + 10 + 4 * q < W) :
    GateCode.IsClassical W
      (hamG1SetupCodes q rBase cBase sBase ctrlRe ctrlIm (gBase + 2) (gBase + 3) (gBase + 6)
        (gBase + 7) (gBase + 10)) := by
  unfold hamG1SetupCodes
  have heqR : GateCode.IsClassical W (eqVecCodes (2 * q) sBase rBase (gBase + 10) (gBase + 6)) :=
    isClassical_eqVecCodes (by omega) (by omega) (by omega) (by omega)
  have heqC : GateCode.IsClassical W (eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 7)) :=
    isClassical_eqVecCodes (by omega) (by omega) (by omega) (by omega)
  have hor1 : GateCode.IsClassical W
      [(false, gBase + 2, [ctrlRe]), (false, gBase + 2, [ctrlIm]),
       (false, gBase + 2, [ctrlRe, ctrlIm])] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  have hor2 : GateCode.IsClassical W
      [(false, gBase + 3, [gBase + 6]), (false, gBase + 3, [gBase + 7]),
       (false, gBase + 3, [gBase + 6, gBase + 7])] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  exact GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr
    ⟨GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr
      ⟨GateCode.IsClassical.append.mpr ⟨hor1, heqR⟩, heqC⟩, hor2⟩, heqC⟩, heqR⟩

theorem isClassical_hamG3SwapCodes {W q rBase cBase sBase gBase : ℕ}
    (hr : rBase + 2 * q ≤ sBase) (hc : cBase + 2 * q ≤ sBase) (hs : sBase + 2 * q ≤ gBase)
    (hW : gBase + 10 < W) :
    GateCode.IsClassical W
      (hamG3SwapCodes q rBase cBase sBase gBase (gBase + 2) (gBase + 3) (gBase + 4)
        (gBase + 6) (gBase + 7)) := by
  unfold hamG3SwapCodes
  have h1 : GateCode.IsClassical W
      [(false, gBase + 6, [gBase + 2, gBase + 3]), (false, gBase + 4, [gBase, gBase + 6])] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  have h3 : GateCode.IsClassical W
      [(false, gBase + 4, [gBase, gBase + 6]), (false, gBase + 6, [gBase + 2, gBase + 3])] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  have h2 : GateCode.IsClassical W ((List.range (2 * q)).flatMap fun b =>
      [(false, gBase + 7, [rBase + b]), (false, gBase + 7, [cBase + b]),
       (false, sBase + b, [gBase + 4, gBase + 7]), (false, gBase + 7, [cBase + b]),
       (false, gBase + 7, [rBase + b])]) := by
    intro g hg
    obtain ⟨b, hb, hg⟩ := List.mem_flatMap.mp hg
    have hb' := List.mem_range.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  exact GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨h1, h2⟩, h3⟩

theorem wellFormed_hamGadgetCodes {W q rBase cBase sBase vRes ctrlDiag ctrlRe ctrlIm
    ctrlShift ctrlSign gBase : ℕ}
    (hr : rBase + 2 * q ≤ sBase) (hc : cBase + 2 * q ≤ sBase) (hs : sBase + 2 * q ≤ gBase)
    (hv : vRes < sBase) (hd : ctrlDiag < sBase) (hre : ctrlRe < sBase) (him : ctrlIm < sBase)
    (hsh : ctrlShift < sBase) (hsg : ctrlSign < sBase)
    (hre_im : ctrlRe ≠ ctrlIm)
    (hW : gBase + 10 + 4 * q < W) :
    ∀ c ∈ hamGadgetCodes q rBase cBase sBase vRes ctrlDiag ctrlRe ctrlIm ctrlShift ctrlSign gBase,
      c.WellFormed W := by
  intro c hcm
  unfold hamGadgetCodes at hcm
  rcases List.mem_append.mp hcm with hcm | hcm
  · rcases List.mem_append.mp hcm with hcm | hcm
    · rcases List.mem_append.mp hcm with hcm | hcm
      · rcases List.mem_append.mp hcm with hcm | hcm
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
          exact (isClassical_hamG1SetupCodes (by omega) (by omega) hs (by omega) (by omega) hre_im
            hW g hg).2
        · obtain rfl := List.mem_singleton.mp hcm
          exact ⟨by omega, rfl⟩
      · unfold hamG3PhaseCodes at hcm
        have heqC : GateCode.IsClassical W
            (eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 6)) :=
          isClassical_eqVecCodes (by omega) (by omega) (by omega) (by omega)
        have hsw := isClassical_hamG3SwapCodes (W := W) hr hc hs (by omega)
        rcases List.mem_append.mp hcm with hcm | hcm
        · rcases List.mem_append.mp hcm with hcm | hcm
          · rcases List.mem_append.mp hcm with hcm | hcm
            · rcases List.mem_append.mp hcm with hcm | hcm
              · rcases List.mem_append.mp hcm with hcm | hcm
                · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
                  rcases List.mem_append.mp hg with hg | hg
                  · exact (heqC g hg).2
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl <;> refine ⟨by simp, ?_, ?_⟩ <;>
                      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                        List.nodup_nil, not_false_eq_true, and_true, forall_eq_or_imp,
                        forall_eq] <;> omega
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
                  rcases hcm with rfl | rfl <;> exact ⟨by simp, by simp, by simp; omega⟩
              · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
                rcases List.mem_append.mp hg with hg | hg
                · rcases List.mem_append.mp hg with hg | hg
                  · obtain rfl := List.mem_singleton.mp hg
                    refine ⟨by simp, ?_, ?_⟩ <;>
                      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                        List.nodup_nil, not_false_eq_true, and_true, forall_eq_or_imp,
                        forall_eq] <;> omega
                  · exact (heqC g hg).2
                · obtain rfl := List.mem_singleton.mp hg
                  refine ⟨by simp, ?_, ?_⟩ <;>
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                      List.nodup_nil, not_false_eq_true, and_true, forall_eq_or_imp,
                      forall_eq] <;> omega
            · obtain rfl := List.mem_singleton.mp hcm
              exact ⟨by simp, by simp, by simp; omega⟩
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> refine ⟨by simp, ?_, ?_⟩ <;>
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                List.nodup_nil, not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
          exact (hsw g hg).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with rfl | rfl <;> exact ⟨by omega, rfl⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
    rcases List.mem_append.mp hg with hg | hg
    · unfold hamG5PostCodes at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact (isClassical_eqVecCodes (by omega) (by omega) (by omega) (by omega) g hg).2
      · rw [rawAnsCodes_eq] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨by simp, ?_, ?_⟩ <;>
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
    · exact (GateCode.isClassical_swapCodes (by omega) (by omega) g hg).2

private theorem readBit_classicalRun_or3 {W a b t : ℕ}
    (_ha : a < W) (_hb : b < W) (ht : t < W) (_hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (X : Fin W → Bool) (p : ℕ) :
    readBit (GateCode.classicalRun [(false, t, [a]), (false, t, [b]), (false, t, [a, b])] X) p =
      if p = t then (readBit X t ^^ (readBit X a || readBit X b)) else readBit X p := by
  have hstep (Z : Fin W → Bool) (cs : List ℕ) (q : ℕ) :
      readBit (GateCode.classicalStep (false, t, cs) Z) q =
        if q = t then (readBit Z t ^^ cs.all (readBit Z)) else readBit Z q := by
    rw [GateCode.readBit_classicalStep]
    by_cases hq : q = t
    · subst hq; simp [ht]
    · simp [hq]
  set X1 := GateCode.classicalStep (false, t, [a]) X
  set X2 := GateCode.classicalStep (false, t, [b]) X1
  set X3 := GateCode.classicalStep (false, t, [a, b]) X2
  change readBit X3 p = _
  have h1 (q : ℕ) : readBit X1 q = if q = t then (readBit X t ^^ readBit X a) else readBit X q := by
    simpa [X1] using hstep X [a] q
  have h2 (q : ℕ) : readBit X2 q =
      if q = t then (readBit X1 t ^^ readBit X1 b) else readBit X1 q := by
    simpa [X2] using hstep X1 [b] q
  have h3 (q : ℕ) : readBit X3 q =
      if q = t then (readBit X2 t ^^ (readBit X2 a && readBit X2 b)) else readBit X2 q := by
    simpa [X3] using hstep X2 [a, b] q
  by_cases hp : p = t
  · subst p
    rw [h3, ite_eq_left rfl, h2 t, ite_eq_left rfl, h1 t, ite_eq_left rfl,
      h2 a, ite_eq_right hat, h1 a, ite_eq_right hat,
      h2 b, ite_eq_right hbt, h1 b, ite_eq_right hbt, ite_eq_left rfl]
    cases readBit X t <;> cases readBit X a <;> cases readBit X b <;> rfl
  · rw [h3, ite_eq_right hp, h2, ite_eq_right hp, h1, ite_eq_right hp, ite_eq_right hp]

/-- Extract the `2 * q`-bit value stored in `S` (`sBase .. sBase + 2 * q - 1`). -/
@[expose] def readS {W : ℕ} (q sBase : ℕ) (Z : Fin W → Bool) : Fin (2 * q) → Bool :=
  fun b => readBit Z (sBase + b.val)

/-- Pointwise bit formula for `readS`. -/
theorem readS_apply {W : ℕ} (q sBase : ℕ) (Z : Fin W → Bool) (b : Fin (2 * q)) :
    readS q sBase Z b = readBit Z (sBase + b.val) := rfl

/-- Exact action of `hamG1SetupCodes` on a basis state `Z` with zeroed gadget ancillas. -/
theorem readBit_classicalRun_hamG1 {W q rBase cBase sBase ctrlRe ctrlIm gBase : ℕ}
    (hr : rBase + 2 * q ≤ sBase) (hc : cBase + 2 * q ≤ sBase) (hs : sBase + 2 * q ≤ gBase)
    (hre : ctrlRe < sBase) (him : ctrlIm < sBase) (hre_im : ctrlRe ≠ ctrlIm)
    (hW : gBase + 10 + 4 * q < W) (Z : Fin W → Bool)
    (hg0 : ∀ p, gBase ≤ p → readBit Z p = false) (p : ℕ) :
    readBit (GateCode.classicalRun
      (hamG1SetupCodes q rBase cBase sBase ctrlRe ctrlIm (gBase + 2) (gBase + 3) (gBase + 6)
        (gBase + 7) (gBase + 10)) Z) p =
      if p = gBase + 2 then (readBit Z ctrlRe || readBit Z ctrlIm)
      else if p = gBase + 3 then
        (decide (readS q sBase Z = readS q rBase Z) || decide (readS q sBase Z = readS q cBase Z))
      else readBit Z p := by
  have hall_eq (aBase bBase : ℕ) (X : Fin W → Bool) :
      ((List.range (2 * q)).all fun i => readBit X (aBase + i) == readBit X (bBase + i)) =
      decide (readS q aBase X = readS q bBase X) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, funext_iff, readS]
    exact ⟨fun h b => h b.val b.isLt, fun h i hi => h ⟨i, hi⟩⟩
  unfold hamG1SetupCodes
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append, GateCode.classicalRun_append,
    GateCode.classicalRun_append, GateCode.classicalRun_append]
  set Z1 := GateCode.classicalRun
    [(false, gBase + 2, [ctrlRe]), (false, gBase + 2, [ctrlIm]),
     (false, gBase + 2, [ctrlRe, ctrlIm])] Z
  set Z2 := GateCode.classicalRun (eqVecCodes (2 * q) sBase rBase (gBase + 10) (gBase + 6)) Z1
  set Z3 := GateCode.classicalRun (eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 7)) Z2
  set Z4 := GateCode.classicalRun
    [(false, gBase + 3, [gBase + 6]), (false, gBase + 3, [gBase + 7]),
     (false, gBase + 3, [gBase + 6, gBase + 7])] Z3
  set Z5 := GateCode.classicalRun (eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 7)) Z4
  set Z6 := GateCode.classicalRun (eqVecCodes (2 * q) sBase rBase (gBase + 10) (gBase + 6)) Z5
  change readBit Z6 p = _
  have hZ1 (k : ℕ) : readBit Z1 k =
      if k = gBase + 2 then (readBit Z ctrlRe || readBit Z ctrlIm) else readBit Z k := by
    have := readBit_classicalRun_or3 (a := ctrlRe) (b := ctrlIm) (t := gBase + 2)
      (by omega) (by omega) (by omega) hre_im (by omega) (by omega) Z k
    rw [hg0 (gBase + 2) (by omega), Bool.false_xor] at this
    exact this
  have hZ1_w : ∀ k, gBase + 10 ≤ k → readBit Z1 k = false := fun k hk => by
    rw [hZ1, ite_eq_right (by omega), hg0 k (by omega)]
  have hZ2 (k : ℕ) : readBit Z2 k =
      if k = gBase + 6 then decide (readS q sBase Z = readS q rBase Z) else readBit Z1 k := by
    have := readBit_classicalRun_eqVecCodes (W := W) (m := 2 * q) (aBase := sBase) (bBase := rBase)
      (workBase := gBase + 10) (tgt := gBase + 6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) Z1 hZ1_w k
    have hZ1_6 : readBit Z1 (gBase + 6) = false := by
      rw [hZ1, ite_eq_right (by omega), hg0 (gBase + 6) (by omega)]
    have hS1 : readS q sBase Z1 = readS q sBase Z := funext fun b => by
      simp only [readS, hZ1, ite_eq_right (by omega : sBase + b.val ≠ gBase + 2)]
    have hR1 : readS q rBase Z1 = readS q rBase Z := funext fun b => by
      simp only [readS, hZ1, ite_eq_right (by omega : rBase + b.val ≠ gBase + 2)]
    rw [this, hall_eq, hZ1_6, Bool.false_xor, hS1, hR1]
  have hZ2_w : ∀ k, gBase + 10 ≤ k → readBit Z2 k = false := fun k hk => by
    rw [hZ2, ite_eq_right (by omega), hZ1_w k hk]
  have hZ3 (k : ℕ) : readBit Z3 k =
      if k = gBase + 7 then decide (readS q sBase Z = readS q cBase Z) else readBit Z2 k := by
    have := readBit_classicalRun_eqVecCodes (W := W) (m := 2 * q) (aBase := sBase) (bBase := cBase)
      (workBase := gBase + 10) (tgt := gBase + 7) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) Z2 hZ2_w k
    have hZ2_7 : readBit Z2 (gBase + 7) = false := by
      rw [hZ2, ite_eq_right (by omega), hZ1, ite_eq_right (by omega), hg0 (gBase + 7) (by omega)]
    have hS2 : readS q sBase Z2 = readS q sBase Z := funext fun b => by
      simp only [readS, hZ2, ite_eq_right (by omega : sBase + b.val ≠ gBase + 6),
        hZ1, ite_eq_right (by omega : sBase + b.val ≠ gBase + 2)]
    have hC2 : readS q cBase Z2 = readS q cBase Z := funext fun b => by
      simp only [readS, hZ2, ite_eq_right (by omega : cBase + b.val ≠ gBase + 6),
        hZ1, ite_eq_right (by omega : cBase + b.val ≠ gBase + 2)]
    rw [this, hall_eq, hZ2_7, Bool.false_xor, hS2, hC2]
  have hZ4 (k : ℕ) : readBit Z4 k =
      if k = gBase + 3 then
        (decide (readS q sBase Z = readS q rBase Z) || decide (readS q sBase Z = readS q cBase Z))
      else readBit Z3 k := by
    have := readBit_classicalRun_or3 (a := gBase + 6) (b := gBase + 7) (t := gBase + 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) Z3 k
    have hZ3_3 : readBit Z3 (gBase + 3) = false := by
      rw [hZ3, ite_eq_right (by omega), hZ2, ite_eq_right (by omega), hZ1, ite_eq_right (by omega),
        hg0 (gBase + 3) (by omega)]
    have hZ3_6 : readBit Z3 (gBase + 6) = decide (readS q sBase Z = readS q rBase Z) := by
      rw [hZ3, ite_eq_right (by omega), hZ2, ite_eq_left rfl]
    have hZ3_7 : readBit Z3 (gBase + 7) = decide (readS q sBase Z = readS q cBase Z) := by
      rw [hZ3, ite_eq_left rfl]
    rw [this, hZ3_3, Bool.false_xor, hZ3_6, hZ3_7]
  have hZ4_w : ∀ k, gBase + 10 ≤ k → readBit Z4 k = false := fun k hk => by
    rw [hZ4, ite_eq_right (by omega), hZ3, ite_eq_right (by omega), hZ2_w k hk]
  have hZ5 (k : ℕ) : readBit Z5 k =
      if k = gBase + 7 then false else readBit Z4 k := by
    have := readBit_classicalRun_eqVecCodes (W := W) (m := 2 * q) (aBase := sBase) (bBase := cBase)
      (workBase := gBase + 10) (tgt := gBase + 7) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) Z4 hZ4_w k
    have hS4 : readS q sBase Z4 = readS q sBase Z := funext fun b => by
      simp only [readS, hZ4, ite_eq_right (by omega : sBase + b.val ≠ gBase + 3),
        hZ3, ite_eq_right (by omega : sBase + b.val ≠ gBase + 7),
        hZ2, ite_eq_right (by omega : sBase + b.val ≠ gBase + 6),
        hZ1, ite_eq_right (by omega : sBase + b.val ≠ gBase + 2)]
    have hC4 : readS q cBase Z4 = readS q cBase Z := funext fun b => by
      simp only [readS, hZ4, ite_eq_right (by omega : cBase + b.val ≠ gBase + 3),
        hZ3, ite_eq_right (by omega : cBase + b.val ≠ gBase + 7),
        hZ2, ite_eq_right (by omega : cBase + b.val ≠ gBase + 6),
        hZ1, ite_eq_right (by omega : cBase + b.val ≠ gBase + 2)]
    have hZ4_7 : readBit Z4 (gBase + 7) = decide (readS q sBase Z = readS q cBase Z) := by
      rw [hZ4, ite_eq_right (by omega), hZ3, ite_eq_left rfl]
    rw [this, hall_eq, hS4, hC4, hZ4_7, Bool.xor_self]
  have hZ5_w : ∀ k, gBase + 10 ≤ k → readBit Z5 k = false := fun k hk => by
    rw [hZ5, ite_eq_right (by omega), hZ4_w k hk]
  have hZ6 (k : ℕ) : readBit Z6 k =
      if k = gBase + 6 then false else readBit Z5 k := by
    have := readBit_classicalRun_eqVecCodes (W := W) (m := 2 * q) (aBase := sBase) (bBase := rBase)
      (workBase := gBase + 10) (tgt := gBase + 6) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) Z5 hZ5_w k
    have hS5 : readS q sBase Z5 = readS q sBase Z := funext fun b => by
      simp only [readS, hZ5, hZ4, hZ3, hZ2, hZ1,
        ite_eq_right (by omega : sBase + b.val ≠ gBase + 7),
        ite_eq_right (by omega : sBase + b.val ≠ gBase + 3),
        ite_eq_right (by omega : sBase + b.val ≠ gBase + 6),
        ite_eq_right (by omega : sBase + b.val ≠ gBase + 2)]
    have hR5 : readS q rBase Z5 = readS q rBase Z := funext fun b => by
      simp only [readS, hZ5, hZ4, hZ3, hZ2, hZ1,
        ite_eq_right (by omega : rBase + b.val ≠ gBase + 7),
        ite_eq_right (by omega : rBase + b.val ≠ gBase + 3),
        ite_eq_right (by omega : rBase + b.val ≠ gBase + 6),
        ite_eq_right (by omega : rBase + b.val ≠ gBase + 2)]
    have hZ5_6 : readBit Z5 (gBase + 6) = decide (readS q sBase Z = readS q rBase Z) := by
      rw [hZ5, ite_eq_right (by omega), hZ4, ite_eq_right (by omega), hZ3, ite_eq_right (by omega),
        hZ2, ite_eq_left rfl]
    rw [this, hall_eq, hS5, hR5, hZ5_6, Bool.xor_self]
  rw [hZ6 p]
  by_cases hp6 : p = gBase + 6
  · subst hp6; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
      hg0 (gBase + 6) (by omega)]
  · rw [ite_eq_right hp6, hZ5 p]
    by_cases hp7 : p = gBase + 7
    · subst hp7; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
        hg0 (gBase + 7) (by omega)]
    · rw [ite_eq_right hp7, hZ4 p]
      by_cases hp3 : p = gBase + 3
      · subst hp3; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
      · rw [ite_eq_right hp3, ite_eq_right hp3, hZ3 p, ite_eq_right hp7, hZ2 p,
          ite_eq_right hp6, hZ1 p]

/-- Exact monomial action of `hamG3PhaseCodes` on a basis state `ket Z`:
- leaves `Z` unchanged when `hTest = false`, `!offDiag`, or `S ∉ {r, c}`;
- when `hTest = true`, `offDiag = true`, `r ≠ c`: maps `|r⟩ ↦ (-i)^{isIm} |c⟩` and
  `|c⟩ ↦ (+i)^{isIm} |r⟩` on `S`, leaving all other wires unchanged. -/
theorem eval_hamG3PhaseCodes_ket {W q rBase cBase sBase ctrlIm gBase : ℕ}
    (hr : rBase + 2 * q ≤ sBase) (hc : cBase + 2 * q ≤ sBase) (hs : sBase + 2 * q ≤ gBase)
    (him : ctrlIm < sBase) (hW : gBase + 10 + 4 * q < W) (Z : Fin W → Bool)
    (h_inRC : readBit Z (gBase + 3) =
      (decide (readS q sBase Z = readS q rBase Z) || decide (readS q sBase Z = readS q cBase Z)))
    (h_im_off : readBit Z ctrlIm = true → readBit Z (gBase + 2) = true)
    (h_ne : readBit Z (gBase + 2) = true → readS q rBase Z ≠ readS q cBase Z)
    (h_anc : ∀ p, (p = gBase + 4 ∨ p = gBase + 5 ∨ p = gBase + 6 ∨ p = gBase + 7 ∨ gBase + 10 ≤ p) →
      readBit Z p = false) :
    let phase : ℂ :=
      if readBit Z gBase = true ∧ readBit Z ctrlIm = true then
        if readS q sBase Z = readS q rBase Z then -Complex.I
        else if readS q sBase Z = readS q cBase Z then Complex.I
        else 1
      else 1
    let eS : Fin (2 * q) ↪ Fin W := blockEmb sBase (by omega)
    let S' : Fin (2 * q) → Bool :=
      if readBit Z gBase = true ∧ readBit Z (gBase + 2) = true then
        if readS q sBase Z = readS q rBase Z then readS q cBase Z
        else if readS q sBase Z = readS q cBase Z then readS q rBase Z
        else readS q sBase Z
      else readS q sBase Z
    Circuit.eval (Circuit.ofPhaseCodes W
      (hamG3PhaseCodes q rBase cBase sBase ctrlIm gBase (gBase + 2) (gBase + 3) (gBase + 4)
        (gBase + 5) (gBase + 6) (gBase + 7) (gBase + 10))) (ket Z) =
      phase • ket (glue eS S' Z) := by
  intro phase eS S'
  have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
      Circuit.ofPhaseCodes W (gs₁ ++ gs₂) =
        Circuit.ofPhaseCodes W gs₁ ++ Circuit.ofPhaseCodes W gs₂ :=
    fun _ _ => List.filterMap_append
  have hstep (X : Fin W → Bool) (t : ℕ) (cs : List ℕ) (ht : t < W) (k : ℕ) :
      readBit (GateCode.classicalStep (false, t, cs) X) k =
        if k = t then (readBit X t ^^ cs.all (readBit X)) else readBit X k := by
    rw [GateCode.readBit_classicalStep]
    by_cases hk : k = t
    · subst hk; simp [ht]
    · simp [hk]
  have hall_eq (aBase bBase : ℕ) (X : Fin W → Bool) :
      ((List.range (2 * q)).all fun i => readBit X (aBase + i) == readBit X (bBase + i)) =
      decide (readS q aBase X = readS q bBase X) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, funext_iff, readS]
    exact ⟨fun h b => h b.val b.isLt, fun h i hi => h ⟨i, hi⟩⟩
  have heqC_cl : GateCode.IsClassical W
      (eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 6)) :=
    isClassical_eqVecCodes (by omega) (by omega) (by omega) (by omega)
  have hpre_cl : GateCode.IsClassical W
      (eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 6) ++
        [(false, gBase + 7, [gBase, ctrlIm]), (false, gBase + 5, [gBase + 7, gBase + 6])]) := by
    refine GateCode.IsClassical.append.mpr ⟨heqC_cl, fun g hg => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  have hmid_cl : GateCode.IsClassical W
      ([(false, gBase + 5, [gBase + 7, gBase + 6])] ++
        eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 6) ++
        [(false, gBase + 5, [gBase + 7, gBase + 3])]) := by
    refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨?_, heqC_cl⟩, ?_⟩
    · intro g hg; obtain rfl := List.mem_singleton.mp hg
      refine ⟨rfl, by simp, ?_, ?_⟩ <;>
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
    · intro g hg; obtain rfl := List.mem_singleton.mp hg
      refine ⟨rfl, by simp, ?_, ?_⟩ <;>
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  have hpost_cl : GateCode.IsClassical W
      ([(false, gBase + 5, [gBase + 7, gBase + 3]), (false, gBase + 7, [gBase, ctrlIm])]) := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  have hsw_cl := isClassical_hamG3SwapCodes (W := W) hr hc hs (by omega)
  -- Step 1: evaluate `pPre`
  set Z1 := GateCode.classicalRun
    (eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 6) ++
      [(false, gBase + 7, [gBase, ctrlIm]), (false, gBase + 5, [gBase + 7, gBase + 6])]) Z
  have hZ1 (k : ℕ) : readBit Z1 k =
      if k = gBase + 5 then
        ((readBit Z gBase && readBit Z ctrlIm) && decide (readS q sBase Z = readS q cBase Z))
      else if k = gBase + 6 then decide (readS q sBase Z = readS q cBase Z)
      else if k = gBase + 7 then (readBit Z gBase && readBit Z ctrlIm)
      else readBit Z k := by
    unfold Z1
    rw [GateCode.classicalRun_append, GateCode.classicalRun_cons, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil]
    set A := GateCode.classicalRun (eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 6)) Z
    have hA (j : ℕ) : readBit A j =
        if j = gBase + 6 then decide (readS q sBase Z = readS q cBase Z) else readBit Z j := by
      have := readBit_classicalRun_eqVecCodes (W := W) (m := 2 * q) (aBase := sBase)
        (bBase := cBase) (workBase := gBase + 10) (tgt := gBase + 6) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) Z (fun p hp => h_anc p (Or.inr (Or.inr (Or.inr
          (Or.inr hp))))) j
      rw [this, hall_eq, h_anc (gBase + 6) (by omega), Bool.false_xor]
    set B := GateCode.classicalStep (false, gBase + 7, [gBase, ctrlIm]) A
    have hB (j : ℕ) : readBit B j =
        if j = gBase + 7 then (readBit Z gBase && readBit Z ctrlIm) else readBit A j := by
      have := hstep A (gBase + 7) [gBase, ctrlIm] (by omega) j
      simp only [List.all_cons, List.all_nil, Bool.and_true] at this
      have hA7 : readBit A (gBase + 7) = false := by
        rw [hA, ite_eq_right (by omega), h_anc (gBase + 7) (by omega)]
      have hAg : readBit A gBase = readBit Z gBase := by rw [hA, ite_eq_right (by omega)]
      have hAi : readBit A ctrlIm = readBit Z ctrlIm := by rw [hA, ite_eq_right (by omega)]
      rw [this, hA7, Bool.false_xor, hAg, hAi]
    have hC := hstep B (gBase + 5) [gBase + 7, gBase + 6] (by omega) k
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hC
    have hB5 : readBit B (gBase + 5) = false := by
      rw [hB, ite_eq_right (by omega), hA, ite_eq_right (by omega), h_anc (gBase + 5) (by omega)]
    have hB7 : readBit B (gBase + 7) = (readBit Z gBase && readBit Z ctrlIm) := by
      rw [hB, ite_eq_left rfl]
    have hB6 : readBit B (gBase + 6) = decide (readS q sBase Z = readS q cBase Z) := by
      rw [hB, ite_eq_right (by omega), hA, ite_eq_left rfl]
    rw [hC, hB5, Bool.false_xor, hB7, hB6]
    by_cases hk5 : k = gBase + 5
    · subst hk5; simp
    · rw [ite_eq_right hk5, ite_eq_right hk5, hB k]
      by_cases hk7 : k = gBase + 7
      · subst hk7; simp
      · rw [ite_eq_right hk7, ite_eq_right hk7, hA k]
  -- Step 2: evaluate `pMid` on `Z1`
  set Z2 := GateCode.classicalRun
    ([(false, gBase + 5, [gBase + 7, gBase + 6])] ++
      eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 6) ++
      [(false, gBase + 5, [gBase + 7, gBase + 3])]) Z1
  have hZ2 (k : ℕ) : readBit Z2 k =
      if k = gBase + 5 then ((readBit Z gBase && readBit Z ctrlIm) && readBit Z (gBase + 3))
      else if k = gBase + 7 then (readBit Z gBase && readBit Z ctrlIm)
      else readBit Z k := by
    unfold Z2
    rw [GateCode.classicalRun_append, GateCode.classicalRun_append, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    set A := GateCode.classicalStep (false, gBase + 5, [gBase + 7, gBase + 6]) Z1
    have hA (j : ℕ) : readBit A j =
        if j = gBase + 5 then false else readBit Z1 j := by
      have := hstep Z1 (gBase + 5) [gBase + 7, gBase + 6] (by omega) j
      simp only [List.all_cons, List.all_nil, Bool.and_true] at this
      have hZ1_5 : readBit Z1 (gBase + 5) =
          ((readBit Z gBase && readBit Z ctrlIm) && decide (readS q sBase Z = readS q cBase Z)) :=
        by rw [hZ1, ite_eq_left rfl]
      have hZ1_7 : readBit Z1 (gBase + 7) = (readBit Z gBase && readBit Z ctrlIm) := by
        rw [hZ1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      have hZ1_6 : readBit Z1 (gBase + 6) = decide (readS q sBase Z = readS q cBase Z) := by
        rw [hZ1, ite_eq_right (by omega), ite_eq_left rfl]
      rw [this, hZ1_5, hZ1_7, hZ1_6, Bool.xor_self]
    have hA_w : ∀ j, gBase + 10 ≤ j → readBit A j = false := fun j hj => by
      rw [hA, ite_eq_right (by omega), hZ1, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), h_anc j (Or.inr (Or.inr (Or.inr (Or.inr hj))))]
    set B := GateCode.classicalRun (eqVecCodes (2 * q) sBase cBase (gBase + 10) (gBase + 6)) A
    have hB (j : ℕ) : readBit B j =
        if j = gBase + 6 then false else readBit A j := by
      have := readBit_classicalRun_eqVecCodes (W := W) (m := 2 * q) (aBase := sBase)
        (bBase := cBase) (workBase := gBase + 10) (tgt := gBase + 6) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) A hA_w j
      have hSA : readS q sBase A = readS q sBase Z := funext fun b => by
        simp only [readS, hA, hZ1, ite_eq_right (by omega : sBase + b.val ≠ gBase + 5),
          ite_eq_right (by omega : sBase + b.val ≠ gBase + 6),
          ite_eq_right (by omega : sBase + b.val ≠ gBase + 7)]
      have hCA : readS q cBase A = readS q cBase Z := funext fun b => by
        simp only [readS, hA, hZ1, ite_eq_right (by omega : cBase + b.val ≠ gBase + 5),
          ite_eq_right (by omega : cBase + b.val ≠ gBase + 6),
          ite_eq_right (by omega : cBase + b.val ≠ gBase + 7)]
      have hA6 : readBit A (gBase + 6) = decide (readS q sBase Z = readS q cBase Z) := by
        rw [hA, ite_eq_right (by omega), hZ1, ite_eq_right (by omega), ite_eq_left rfl]
      rw [this, hall_eq, hSA, hCA, hA6, Bool.xor_self]
    have hC := hstep B (gBase + 5) [gBase + 7, gBase + 3] (by omega) k
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hC
    have hB5 : readBit B (gBase + 5) = false := by
      rw [hB, ite_eq_right (by omega), hA, ite_eq_left rfl]
    have hB7 : readBit B (gBase + 7) = (readBit Z gBase && readBit Z ctrlIm) := by
      rw [hB, ite_eq_right (by omega), hA, ite_eq_right (by omega), hZ1,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have hB3 : readBit B (gBase + 3) = readBit Z (gBase + 3) := by
      rw [hB, ite_eq_right (by omega), hA, ite_eq_right (by omega), hZ1,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hC, hB5, Bool.false_xor, hB7, hB3]
    by_cases hk5 : k = gBase + 5
    · subst hk5; simp
    · rw [ite_eq_right hk5, ite_eq_right hk5, hB k]
      by_cases hk6 : k = gBase + 6
      · subst hk6; rw [ite_eq_left rfl, ite_eq_right (by omega), h_anc (gBase + 6) (by omega)]
      · rw [ite_eq_right hk6, hA k, ite_eq_right hk5, hZ1 k, ite_eq_right hk5, ite_eq_right hk6]
  -- Step 3: `pPost` restores `Z2` back to `Z`!
  have hZ3_eq : GateCode.classicalRun
      [(false, gBase + 5, [gBase + 7, gBase + 3]), (false, gBase + 7, [gBase, ctrlIm])] Z2 =
      Z := by
    refine funext_readBit fun k => ?_
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    set A := GateCode.classicalStep (false, gBase + 5, [gBase + 7, gBase + 3]) Z2
    have hA (j : ℕ) : readBit A j = if j = gBase + 5 then false else readBit Z2 j := by
      have := hstep Z2 (gBase + 5) [gBase + 7, gBase + 3] (by omega) j
      simp only [List.all_cons, List.all_nil, Bool.and_true] at this
      have hZ2_5 : readBit Z2 (gBase + 5) =
          ((readBit Z gBase && readBit Z ctrlIm) && readBit Z (gBase + 3)) := by
        rw [hZ2, ite_eq_left rfl]
      have hZ2_7 : readBit Z2 (gBase + 7) = (readBit Z gBase && readBit Z ctrlIm) := by
        rw [hZ2, ite_eq_right (by omega), ite_eq_left rfl]
      have hZ2_3 : readBit Z2 (gBase + 3) = readBit Z (gBase + 3) := by
        rw [hZ2, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [this, hZ2_5, hZ2_7, hZ2_3, Bool.xor_self]
    have hB := hstep A (gBase + 7) [gBase, ctrlIm] (by omega) k
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hB
    have hA7 : readBit A (gBase + 7) = (readBit Z gBase && readBit Z ctrlIm) := by
      rw [hA, ite_eq_right (by omega), hZ2, ite_eq_right (by omega), ite_eq_left rfl]
    have hAg : readBit A gBase = readBit Z gBase := by
      rw [hA, ite_eq_right (by omega), hZ2, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hAi : readBit A ctrlIm = readBit Z ctrlIm := by
      rw [hA, ite_eq_right (by omega), hZ2, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hB, hA7, hAg, hAi, Bool.xor_self]
    by_cases hk7 : k = gBase + 7
    · subst hk7; rw [ite_eq_left rfl, h_anc (gBase + 7) (by omega)]
    · rw [ite_eq_right hk7, hA k]
      by_cases hk5 : k = gBase + 5
      · subst hk5; rw [ite_eq_left rfl, h_anc (gBase + 5) (by omega)]
      · rw [ite_eq_right hk5, hZ2 k, ite_eq_right hk5, ite_eq_right hk7]
  -- Step 4: `hamG3SwapCodes` acts on `Z` as `glue eS S' Z`
  have hSwap_eq : GateCode.classicalRun
      (hamG3SwapCodes q rBase cBase sBase gBase (gBase + 2) (gBase + 3) (gBase + 4)
        (gBase + 6) (gBase + 7)) Z = glue eS S' Z := by
    refine funext_readBit fun k => ?_
    unfold hamG3SwapCodes
    rw [GateCode.classicalRun_append, GateCode.classicalRun_append]
    set A := GateCode.classicalRun
      [(false, gBase + 6, [gBase + 2, gBase + 3]), (false, gBase + 4, [gBase, gBase + 6])] Z
    have hA (j : ℕ) : readBit A j =
        if j = gBase + 4 then
          (readBit Z gBase && (readBit Z (gBase + 2) && readBit Z (gBase + 3)))
        else if j = gBase + 6 then (readBit Z (gBase + 2) && readBit Z (gBase + 3))
        else readBit Z j := by
      unfold A
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
      set A0 := GateCode.classicalStep (false, gBase + 6, [gBase + 2, gBase + 3]) Z
      have hA0 (i : ℕ) : readBit A0 i =
          if i = gBase + 6 then (readBit Z (gBase + 2) && readBit Z (gBase + 3))
          else readBit Z i := by
        have := hstep Z (gBase + 6) [gBase + 2, gBase + 3] (by omega) i
        simp only [List.all_cons, List.all_nil, Bool.and_true] at this
        rw [this, h_anc (gBase + 6) (by omega), Bool.false_xor]
      have hA1 := hstep A0 (gBase + 4) [gBase, gBase + 6] (by omega) j
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hA1
      have hA0_4 : readBit A0 (gBase + 4) = false := by
        rw [hA0, ite_eq_right (by omega), h_anc (gBase + 4) (by omega)]
      have hA0_g : readBit A0 gBase = readBit Z gBase := by rw [hA0, ite_eq_right (by omega)]
      have hA0_6 : readBit A0 (gBase + 6) = (readBit Z (gBase + 2) && readBit Z (gBase + 3)) := by
        rw [hA0, ite_eq_left rfl]
      rw [hA1, hA0_4, Bool.false_xor, hA0_g, hA0_6]
      by_cases hj4 : j = gBase + 4
      · subst hj4; simp
      · rw [ite_eq_right hj4, ite_eq_right hj4, hA0 j]
    have hloop : ∀ m ≤ 2 * q, ∀ j,
        readBit (GateCode.classicalRun ((List.range m).flatMap fun b =>
          [(false, gBase + 7, [rBase + b]), (false, gBase + 7, [cBase + b]),
           (false, sBase + b, [gBase + 4, gBase + 7]),
           (false, gBase + 7, [cBase + b]), (false, gBase + 7, [rBase + b])]) A) j =
        if sBase ≤ j ∧ j < sBase + m then
          (readBit Z j ^^ (readBit A (gBase + 4) &&
            (readBit Z (rBase + (j - sBase)) ^^ readBit Z (cBase + (j - sBase)))))
        else readBit A j := by
      intro m hm
      induction m with
      | zero =>
        intro j
        simp only [List.range_zero, List.flatMap_nil, GateCode.classicalRun_nil, add_zero]
        rw [ite_eq_right (by omega)]
      | succ m ihm =>
        intro j
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          GateCode.classicalRun_append]
        set B := GateCode.classicalRun ((List.range m).flatMap fun b =>
          [(false, gBase + 7, [rBase + b]), (false, gBase + 7, [cBase + b]),
           (false, sBase + b, [gBase + 4, gBase + 7]),
           (false, gBase + 7, [cBase + b]), (false, gBase + 7, [rBase + b])]) A
        have hB := ihm (by omega)
        have hB7 : readBit B (gBase + 7) = false := by
          rw [hB, ite_eq_right (by omega), hA, ite_eq_right (by omega), ite_eq_right (by omega),
            h_anc (gBase + 7) (by omega)]
        have hBr : readBit B (rBase + m) = readBit Z (rBase + m) := by
          rw [hB, ite_eq_right (by omega), hA, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hBc : readBit B (cBase + m) = readBit Z (cBase + m) := by
          rw [hB, ite_eq_right (by omega), hA, ite_eq_right (by omega), ite_eq_right (by omega)]
        have hBg4 : readBit B (gBase + 4) = readBit A (gBase + 4) := by
          rw [hB, ite_eq_right (by omega)]
        have hBs : readBit B (sBase + m) = readBit Z (sBase + m) := by
          rw [hB, ite_eq_right (by omega), hA, ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [GateCode.classicalRun_cons, GateCode.classicalRun_cons, GateCode.classicalRun_cons,
          GateCode.classicalRun_cons, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
        set B1 := GateCode.classicalStep (false, gBase + 7, [rBase + m]) B
        set B2 := GateCode.classicalStep (false, gBase + 7, [cBase + m]) B1
        set B3 := GateCode.classicalStep (false, sBase + m, [gBase + 4, gBase + 7]) B2
        set B4 := GateCode.classicalStep (false, gBase + 7, [cBase + m]) B3
        set B5 := GateCode.classicalStep (false, gBase + 7, [rBase + m]) B4
        have h1 (i : ℕ) : readBit B1 i =
            if i = gBase + 7 then readBit Z (rBase + m) else readBit B i := by
          have := hstep B (gBase + 7) [rBase + m] (by omega) i
          simp only [List.all_cons, List.all_nil, Bool.and_true] at this
          rw [this, hB7, Bool.false_xor, hBr]
        have h2 (i : ℕ) : readBit B2 i =
            if i = gBase + 7 then (readBit Z (rBase + m) ^^ readBit Z (cBase + m))
            else readBit B i := by
          have := hstep B1 (gBase + 7) [cBase + m] (by omega) i
          simp only [List.all_cons, List.all_nil, Bool.and_true] at this
          have h1_7 : readBit B1 (gBase + 7) = readBit Z (rBase + m) := by rw [h1, ite_eq_left rfl]
          have h1_c : readBit B1 (cBase + m) = readBit Z (cBase + m) := by
            rw [h1, ite_eq_right (by omega), hBc]
          rw [this, h1_7, h1_c]
          by_cases hi : i = gBase + 7
          · subst hi; simp
          · rw [ite_eq_right hi, ite_eq_right hi, h1 i, ite_eq_right hi]
        have h3 (i : ℕ) : readBit B3 i =
            if i = sBase + m then
              (readBit Z (sBase + m) ^^ (readBit A (gBase + 4) &&
                (readBit Z (rBase + m) ^^ readBit Z (cBase + m))))
            else readBit B2 i := by
          have := hstep B2 (sBase + m) [gBase + 4, gBase + 7] (by omega) i
          simp only [List.all_cons, List.all_nil, Bool.and_true] at this
          have h2_s : readBit B2 (sBase + m) = readBit Z (sBase + m) := by
            rw [h2, ite_eq_right (by omega), hBs]
          have h2_4 : readBit B2 (gBase + 4) = readBit A (gBase + 4) := by
            rw [h2, ite_eq_right (by omega), hBg4]
          have h2_7 : readBit B2 (gBase + 7) = (readBit Z (rBase + m) ^^ readBit Z (cBase + m)) :=
            by rw [h2, ite_eq_left rfl]
          rw [this, h2_s, h2_4, h2_7]
        have h4 (i : ℕ) : readBit B4 i =
            if i = gBase + 7 then readBit Z (rBase + m) else readBit B3 i := by
          have := hstep B3 (gBase + 7) [cBase + m] (by omega) i
          simp only [List.all_cons, List.all_nil, Bool.and_true] at this
          have h3_7 : readBit B3 (gBase + 7) = (readBit Z (rBase + m) ^^ readBit Z (cBase + m)) :=
            by rw [h3, ite_eq_right (by omega), h2, ite_eq_left rfl]
          have h3_c : readBit B3 (cBase + m) = readBit Z (cBase + m) := by
            rw [h3, ite_eq_right (by omega), h2, ite_eq_right (by omega), hBc]
          rw [this, h3_7, h3_c, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        have h5 := hstep B4 (gBase + 7) [rBase + m] (by omega) j
        simp only [List.all_cons, List.all_nil, Bool.and_true] at h5
        have h4_7 : readBit B4 (gBase + 7) = readBit Z (rBase + m) := by rw [h4, ite_eq_left rfl]
        have h4_r : readBit B4 (rBase + m) = readBit Z (rBase + m) := by
          rw [h4, ite_eq_right (by omega), h3, ite_eq_right (by omega),
            h2, ite_eq_right (by omega), hBr]
        rw [h5, h4_7, h4_r, Bool.xor_self]
        by_cases hj7 : j = gBase + 7
        · subst hj7; rw [ite_eq_left rfl, ite_eq_right (by omega), hA, ite_eq_right (by omega),
            ite_eq_right (by omega), h_anc (gBase + 7) (by omega)]
        · rw [ite_eq_right hj7, h4 j, ite_eq_right hj7, h3 j]
          by_cases hjm : j = sBase + m
          · subst hjm
            rw [ite_eq_left rfl, ite_eq_left (by omega)]
            simp
          · rw [ite_eq_right hjm, h2 j, ite_eq_right hj7, hB j]
            by_cases hlt : sBase ≤ j ∧ j < sBase + m
            · rw [ite_eq_left hlt, ite_eq_left (show sBase ≤ j ∧ j < sBase + (m + 1) by omega)]
            · rw [ite_eq_right hlt,
                ite_eq_right (show ¬ (sBase ≤ j ∧ j < sBase + (m + 1)) by omega)]
    set M := GateCode.classicalRun ((List.range (2 * q)).flatMap fun b =>
      [(false, gBase + 7, [rBase + b]), (false, gBase + 7, [cBase + b]),
       (false, sBase + b, [gBase + 4, gBase + 7]),
       (false, gBase + 7, [cBase + b]), (false, gBase + 7, [rBase + b])]) A
    have hM := hloop (2 * q) le_rfl
    rw [GateCode.classicalRun_cons, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    set M1 := GateCode.classicalStep (false, gBase + 4, [gBase, gBase + 6]) M
    have hM1 (j : ℕ) : readBit M1 j = if j = gBase + 4 then false else readBit M j := by
      have := hstep M (gBase + 4) [gBase, gBase + 6] (by omega) j
      simp only [List.all_cons, List.all_nil, Bool.and_true] at this
      have hM4 : readBit M (gBase + 4) =
          (readBit Z gBase && (readBit Z (gBase + 2) && readBit Z (gBase + 3))) := by
        rw [hM, ite_eq_right (by omega), hA, ite_eq_left rfl]
      have hMg : readBit M gBase = readBit Z gBase := by
        rw [hM, ite_eq_right (by omega), hA, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hM6 : readBit M (gBase + 6) = (readBit Z (gBase + 2) && readBit Z (gBase + 3)) := by
        rw [hM, ite_eq_right (by omega), hA, ite_eq_right (by omega), ite_eq_left rfl]
      rw [this, hM4, hMg, hM6, Bool.xor_self]
    have hM2 := hstep M1 (gBase + 6) [gBase + 2, gBase + 3] (by omega) k
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hM2
    have hM1_6 : readBit M1 (gBase + 6) = (readBit Z (gBase + 2) && readBit Z (gBase + 3)) := by
      rw [hM1, ite_eq_right (by omega), hM, ite_eq_right (by omega), hA, ite_eq_right (by omega),
        ite_eq_left rfl]
    have hM1_2 : readBit M1 (gBase + 2) = readBit Z (gBase + 2) := by
      rw [hM1, ite_eq_right (by omega), hM, ite_eq_right (by omega), hA, ite_eq_right (by omega),
        ite_eq_right (by omega)]
    have hM1_3 : readBit M1 (gBase + 3) = readBit Z (gBase + 3) := by
      rw [hM1, ite_eq_right (by omega), hM, ite_eq_right (by omega), hA, ite_eq_right (by omega),
        ite_eq_right (by omega)]
    rw [hM2, hM1_6, hM1_2, hM1_3, Bool.xor_self]
    by_cases hkS : sBase ≤ k ∧ k < sBase + 2 * q
    · have hklt : k < W := by omega
      have hfin : (⟨k, hklt⟩ : Fin W) = eS ⟨k - sBase, by omega⟩ := by
        apply Fin.ext; simp only [eS, blockEmb_apply_val]; omega
      rw [ite_eq_right (by omega), hM1 k, ite_eq_right (by omega), hM k, ite_eq_left hkS]
      conv_rhs => rw [readBit_of_lt _ hklt, hfin, glue_apply_emb]
      rw [hA (gBase + 4), ite_eq_left rfl, h_inRC]
      dsimp only [S']
      by_cases hgo : readBit Z gBase = true ∧ readBit Z (gBase + 2) = true
      · rw [ite_eq_left hgo, hgo.1, hgo.2, Bool.true_and, Bool.true_and]
        by_cases hsr : readS q sBase Z = readS q rBase Z
        · rw [ite_eq_left hsr]
          have hbit : readBit Z k = readBit Z (rBase + (k - sBase)) := by
            have := congrFun hsr ⟨k - sBase, by omega⟩
            simpa [readS, show sBase + (k - sBase) = k by omega] using this
          simp only [hsr, decide_true, Bool.true_or, Bool.true_and, readS, hbit]
          cases readBit Z (rBase + (k - sBase)) <;> cases readBit Z (cBase + (k - sBase)) <;> rfl
        · rw [ite_eq_right hsr]
          by_cases hsc : readS q sBase Z = readS q cBase Z
          · rw [ite_eq_left hsc]
            have hbit : readBit Z k = readBit Z (cBase + (k - sBase)) := by
              have := congrFun hsc ⟨k - sBase, by omega⟩
              simpa [readS, show sBase + (k - sBase) = k by omega] using this
            simp only [hsc, decide_true, Bool.or_true, Bool.true_and, readS, hbit]
            cases readBit Z (rBase + (k - sBase)) <;> cases readBit Z (cBase + (k - sBase)) <;> rfl
          · rw [ite_eq_right hsc]
            simp [hsr, hsc, readS, show sBase + (k - sBase) = k by omega]
      · rw [ite_eq_right hgo]
        have hfalse : (readBit Z gBase && (readBit Z (gBase + 2) &&
            (decide (readS q sBase Z = readS q rBase Z) ||
              decide (readS q sBase Z = readS q cBase Z)))) = false := by
          cases h1 : readBit Z gBase <;> cases h2 : readBit Z (gBase + 2)
          · rfl
          · rfl
          · rfl
          · exact (hgo ⟨h1, h2⟩).elim
        rw [hfalse, Bool.false_and, Bool.xor_false]
        simp [readS, show sBase + (k - sBase) = k by omega]
    · have hnotS : ∀ i : Fin (2 * q), (eS i : ℕ) ≠ k := fun i => by
        rw [blockEmb_apply_val]; omega
      have hglue_k : readBit (glue eS S' Z) k = readBit Z k := by
        by_cases hkW : k < W
        · rw [readBit_of_lt _ hkW, readBit_of_lt _ hkW,
            glue_of_not eS S' Z fun i hi => hnotS i (congrArg Fin.val hi)]
        · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
      rw [hglue_k]
      by_cases hk6 : k = gBase + 6
      · subst hk6; rw [ite_eq_left rfl, h_anc (gBase + 6) (by omega)]
      · rw [ite_eq_right hk6, hM1 k]
        by_cases hk4 : k = gBase + 4
        · subst hk4; rw [ite_eq_left rfl, h_anc (gBase + 4) (by omega)]
        · rw [ite_eq_right hk4, hM k, ite_eq_right hkS, hA k, ite_eq_right hk4, ite_eq_right hk6]
  -- Combine the 6 sub-stages of `hamG3PhaseCodes`!
  unfold hamG3PhaseCodes
  simp only [hof_app, Circuit.eval_append, Circuit.ofPhaseCodes_map]
  rw [Circuit.eval_ofCodes_ket hpre_cl]
  have h2S : Circuit.eval
      (Circuit.ofPhaseCodes W [(true, (false, gBase + 5, [])), (true, (false, gBase + 5, []))])
      (ket Z1) =
      (if readBit Z1 (gBase + 5) = true then (-1 : ℂ) else 1) • ket Z1 := by
    have hsp : Circuit.ofPhaseCodes W
        [(true, (false, gBase + 5, [])), (true, (false, gBase + 5, []))] =
        Circuit.ofPhaseCodes W [(true, (false, gBase + 5, []))] ++
        Circuit.ofPhaseCodes W [(true, (false, gBase + 5, []))] :=
      List.filterMap_append (l := [_]) (l' := [_])
    rw [hsp, Circuit.eval_append, eval_singlePhase_ket false (gBase + 5) (by omega), map_smul,
      eval_singlePhase_ket false (gBase + 5) (by omega), smul_smul]
    congr 1
    by_cases h : readBit Z1 (gBase + 5) = true <;> simp [h]
  rw [h2S, map_smul, map_smul, map_smul, map_smul,
    Circuit.eval_ofCodes_ket hmid_cl, eval_singlePhase_ket true (gBase + 5) (by omega),
    map_smul, map_smul, Circuit.eval_ofCodes_ket hpost_cl, hZ3_eq,
    Circuit.eval_ofCodes_ket hsw_cl, hSwap_eq, smul_smul]
  congr 1
  rw [hZ1 (gBase + 5), ite_eq_left rfl, hZ2 (gBase + 5), ite_eq_left rfl, h_inRC]
  dsimp only [phase]
  by_cases hgo : readBit Z gBase = true ∧ readBit Z ctrlIm = true
  · rw [ite_eq_left hgo, hgo.1, hgo.2, Bool.true_and, Bool.true_and, Bool.true_and]
    have hne : readS q rBase Z ≠ readS q cBase Z := h_ne (h_im_off hgo.2)
    by_cases hsr : readS q sBase Z = readS q rBase Z
    · have hsc : readS q sBase Z ≠ readS q cBase Z := hsr ▸ hne
      rw [ite_eq_left hsr, decide_eq_true hsr, decide_eq_false hsc]
      simp
    · by_cases hsc : readS q sBase Z = readS q cBase Z
      · rw [ite_eq_right hsr, ite_eq_left hsc, decide_eq_false hsr, decide_eq_true hsc]
        simp
      · rw [ite_eq_right hsr, ite_eq_right hsc, decide_eq_false hsr, decide_eq_false hsc]
        simp
  · rw [ite_eq_right hgo]
    have hf : (readBit Z gBase && readBit Z ctrlIm) = false := by
      cases h1 : readBit Z gBase <;> cases h2 : readBit Z ctrlIm
      · rfl
      · rfl
      · rfl
      · exact (hgo ⟨h1, h2⟩).elim
    simp [hf]


end HadamardGadget

end Papers.arxiv_0810_4840
