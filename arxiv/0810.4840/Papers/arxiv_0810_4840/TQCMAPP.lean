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

public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import Papers.arxiv_0810_4840.Binomial
public import Papers.arxiv_0810_4840.Defs
public import Papers.arxiv_0810_4840.ValiantVazirani

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.Verifier
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0810_4840.QCMABase

/-!
# `TQCMAPP`, `UQCMAPP`, and Algorithm `alg:tqcmapp` (Section 5)

This module formalizes the Trivial `QCMA` Promise Problem (`TQCMAPP`), the Unique `QCMA` Promise
Problem (`UQCMAPP`), `QCMA`-hardness of `TQCMAPP`, and **Algorithm `alg:tqcmapp`**
(`unique_qma.tex:863-913`) of Aharonov, Ben-Or, Brandao, and Sattath (`arXiv:0810.4840`).

## Main definitions

- `TQCMAPPInst`, `encTQCMAPP`, `TQCMAPP`, `UQCMAPP`: instances `⟨w, l, gs, a₁, a₂, q⟩` and the
  promise problems `TQCMAPP` and `UQCMAPP` (`unique_qma.tex:864-879`).

## Main results

- `TQCMAPP_hard`: every promise problem in `PromiseQCMA` polynomial-time reduces to `TQCMAPP`
  (`unique_qma.tex:881`).
- `TQCMAPP_polyRPReducible_UQCMAPP`: **Algorithm `alg:tqcmapp`** (`unique_qma.tex:885-909`),
  polynomial-time randomized reduction `TQCMAPP ≤_R UQCMAPP`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Probability Cslib.BitString Cslib.Quantum
  Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### `TQCMAPP` and `UQCMAPP` Definitions (`unique_qma.tex:864-879`) -/

section TQCMAPPDefs

/-- An instance `⟨w, l, gs, a₁, a₂, q⟩` of `TQCMAPP` / `UQCMAPP`: quantum circuit gate codes `gs`
on `w` qubits, witness length `l`, and rational thresholds `p₁ = a₁ / q`, `p₂ = a₂ / q`. -/
abbrev TQCMAPPInst : Type := ℕ × ℕ × List GateCode × ℕ × ℕ × ℕ

/-- Standard unary + gate-code encoding of `TQCMAPPInst`. -/
@[expose] def encTQCMAPP : TQCMAPPInst ↪ List Bool :=
  encPair encUnary
    (encPair encUnary
      (encPair (encList encGateCode)
        (encPair encUnary (encPair encUnary encUnary))))

/-- Well-formedness predicate for a `TQCMAPPInst`. -/
@[expose] def TQCMAPPInst.Valid (I : TQCMAPPInst) : Prop :=
  0 < I.1 ∧ I.2.1 ≤ I.1 ∧ (∀ g ∈ I.2.2.1, GateCode.WellFormed I.1 g) ∧
  0 < I.2.2.2.2.2 ∧ I.2.2.2.1 < I.2.2.2.2.1 ∧ I.2.2.2.2.1 ≤ I.2.2.2.2.2

/-- **Trivial `QCMA` Promise Problem (`TQCMAPP`, `unique_qma.tex:864-870`)**. -/
@[expose] noncomputable def TQCMAPP : PromiseProblem TQCMAPPInst where
  yes := {I | I.Valid ∧ ∃ y : Fin I.2.1 → Bool,
    (I.2.2.2.2.1 : ℝ) / (I.2.2.2.2.2 : ℝ) ≤ Cslib.Quantum.acceptProb I.1 I.2.2.1 (List.ofFn y)}
  no := {I | I.Valid ∧ ∀ y : Fin I.2.1 → Bool,
    Cslib.Quantum.acceptProb I.1 I.2.2.1 (List.ofFn y) ≤ (I.2.2.2.1 : ℝ) / (I.2.2.2.2.2 : ℝ)}
  disjoint := Set.disjoint_left.mpr fun I ⟨hV, y, hy⟩ ⟨_, hno⟩ => by
    have hq : (0 : ℝ) < I.2.2.2.2.2 := by exact_mod_cast hV.2.2.2.1
    have hlt : (I.2.2.2.1 : ℝ) / (I.2.2.2.2.2 : ℝ) < (I.2.2.2.2.1 : ℝ) / (I.2.2.2.2.2 : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hV.2.2.2.2.1) hq
    linarith [hno y]

/-- **Unique `QCMA` Promise Problem (`UQCMAPP`, `unique_qma.tex:873-879`)**. -/
@[expose] noncomputable def UQCMAPP : PromiseProblem TQCMAPPInst where
  yes := {I | I.Valid ∧ ∃ y : Fin I.2.1 → Bool,
    (I.2.2.2.2.1 : ℝ) / (I.2.2.2.2.2 : ℝ) ≤ Cslib.Quantum.acceptProb I.1 I.2.2.1 (List.ofFn y) ∧
    ∀ y' : Fin I.2.1 → Bool, y' ≠ y →
      Cslib.Quantum.acceptProb I.1 I.2.2.1 (List.ofFn y') ≤ (I.2.2.2.1 : ℝ) / (I.2.2.2.2.2 : ℝ)}
  no := TQCMAPP.no
  disjoint := Set.disjoint_left.mpr fun I ⟨hV, y, hy, _⟩ ⟨_, hno⟩ => by
    have hq : (0 : ℝ) < I.2.2.2.2.2 := by exact_mod_cast hV.2.2.2.1
    have hlt : (I.2.2.2.1 : ℝ) / (I.2.2.2.2.2 : ℝ) < (I.2.2.2.2.1 : ℝ) / (I.2.2.2.2.2 : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hV.2.2.2.2.1) hq
    linarith [hno y]

end TQCMAPPDefs

/-! ### `QCMA`-Hardness of `TQCMAPP` (`unique_qma.tex:881`) -/

section TQCMAPPHard

private def initInputCodes (o : ℕ) (x : List Bool) : List GateCode :=
  (List.range x.length).flatMap fun i => if x.getD i false then [(false, o + i, [])] else []

private def copyWitToShiftCodes (l o n : ℕ) : List GateCode :=
  (List.range l).map fun i => (false, o + n + i, [i])

private def hardcodeInputCodes (l : ℕ) (x : List Bool) (gs : List GateCode) : List GateCode :=
  initInputCodes (l + 1) x ++ copyWitToShiftCodes l (l + 1) x.length ++
    gs.map (GateCode.shift (l + 1)) ++ GateCode.swapCodes (l + 1)

private theorem isClassical_initInputCodes {o w : ℕ} {x : List Bool} (hx : x.length ≤ w) :
    GateCode.IsClassical (o + w) (initInputCodes o x) := by
  refine GateCode.IsClassical.flatMap fun i hi => ?_
  have hi' : i < x.length := List.mem_range.mp hi
  split_ifs
  · intro g hg; obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · intro _ hg; simp at hg

private theorem isClassical_copyWitToShiftCodes {l n w : ℕ} (hnl : n + l ≤ w) :
    GateCode.IsClassical ((l + 1) + w) (copyWitToShiftCodes l (l + 1) n) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' : i < l := List.mem_range.mp hi
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega

private theorem acceptProb_hardcodeInputCodes {w l : ℕ} {x : List Bool} {gs : List GateCode}
    (hw : 0 < w) (hnl : x.length + l ≤ w) (hgs : ∀ g ∈ gs, GateCode.WellFormed w g)
    (y : Fin l → Bool) :
    Cslib.Quantum.acceptProb ((l + 1) + w) (hardcodeInputCodes l x gs) (List.ofFn y) =
      Cslib.Quantum.acceptProb w gs (x ++ List.ofFn y) := by
  set o := l + 1
  set W := o + w
  set X0 : Fin W → Bool := inputState W (List.ofFn y)
  have hcl_init : GateCode.IsClassical W (initInputCodes o x) :=
    isClassical_initInputCodes (by omega)
  have hcl_copy : GateCode.IsClassical W (copyWitToShiftCodes l o x.length) :=
    isClassical_copyWitToShiftCodes hnl
  have hcl_swap : GateCode.IsClassical W (GateCode.swapCodes o) :=
    GateCode.isClassical_swapCodes (by omega) (by omega)
  set X1 := GateCode.classicalRun (initInputCodes o x ++ copyWitToShiftCodes l o x.length) X0
  let e : Fin w ↪ Fin W := blockEmb o le_rfl
  have hX1_comp : X1 ∘ e = inputState w (x ++ List.ofFn y) := by
    funext i
    rw [Function.comp_apply, ← readBit_fin X1, ← readBit_fin (inputState w _),
      readBit_inputState (by simp only [List.length_append, List.length_ofFn]; exact hnl)]
    have he_val : (e i : ℕ) = o + i.val := by simp [e, blockEmb_apply_val]; omega
    rw [he_val]
    have hX0_hi : ∀ p, o ≤ p → readBit X0 p = false := fun p hp =>
      readBit_inputState_of_le (by simp; omega)
    have hX0_lo : ∀ (j : ℕ) (hj : j < l), readBit X0 j = y ⟨j, hj⟩ := fun j hj => by
      rw [readBit_inputState (by simp; omega), List.getD_ofFn_of_lt y hj false]
    have hinit_read : ∀ g ∈ initInputCodes o x, ∀ g' ∈ initInputCodes o x, g.2.1 ∉ g'.2.2 := by
      intro _ _ g' hg'
      obtain ⟨_, _, hg'⟩ := List.mem_flatMap.mp hg'
      split_ifs at hg'
      · obtain rfl := List.mem_singleton.mp hg'; simp
      · simp at hg'
    have hcopy_read : ∀ g ∈ copyWitToShiftCodes l o x.length,
        ∀ g' ∈ copyWitToShiftCodes l o x.length, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg'
      have := List.mem_range.mp hj'
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hXinit : ∀ p, readBit (GateCode.classicalRun (initInputCodes o x) X0) p =
        if o ≤ p ∧ p < o + x.length then x.getD (p - o) false else readBit X0 p := by
      intro p
      rw [GateCode.readBit_classicalRun_of_forall_notMem hcl_init hinit_read, initInputCodes,
        List.foldl_flatMap]
      have hinner : ∀ (b : Bool) (j : ℕ),
          (if x.getD j false then [((false, o + j, []) : GateCode)] else []).foldl
            (fun b g => b ^^ (decide (p = g.2.1) && g.2.2.all (readBit X0))) b =
          (b ^^ (decide (p = o + j) && x.getD j false)) := by
        intro b j
        cases hxj : x.getD j false
        · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil, Bool.and_false,
            Bool.xor_false]
        · simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, List.all_nil, Bool.and_true]
      have hfold_eq :
          (List.range x.length).foldl
            (fun b j => (if x.getD j false then [((false, o + j, []) : GateCode)] else []).foldl
              (fun b g => b ^^ (decide (p = g.2.1) && g.2.2.all (readBit X0))) b) (readBit X0 p) =
          (List.range x.length).foldl (fun b j => b ^^ (decide (p = o + j) && x.getD j false))
            (readBit X0 p) :=
        List.foldl_ext _ _ _ fun b j _ => hinner b j
      rw [hfold_eq]
      by_cases hp : o ≤ p ∧ p < o + x.length
      · rw [ite_eq_left hp, GateCode.foldl_xor_range x.length (p - o) _ _ fun j _ hne => by
          simp only [decide_eq_false (show p ≠ o + j by omega), Bool.false_and]]
        have hpo : o + (p - o) = p := by omega
        rw [hpo, hX0_hi p hp.1, Bool.false_xor]
        simp [show p - o < x.length by omega]
      · rw [ite_eq_right hp, GateCode.foldl_xor_range x.length x.length _ _ fun j hj _ => by
          simp only [decide_eq_false (show p ≠ o + j by omega), Bool.false_and]]
        simp
    rw [show X1 = GateCode.classicalRun (copyWitToShiftCodes l o x.length)
        (GateCode.classicalRun (initInputCodes o x) X0) from GateCode.classicalRun_append ..]
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcl_copy hcopy_read,
      copyWitToShiftCodes, List.foldl_map]
    by_cases h1 : i.val < x.length
    · rw [GateCode.foldl_xor_range l l _ _ fun j hj _ => by
        simp only [GateCode.target_mk, decide_eq_false (show o + i.val ≠ o + x.length + j by omega),
          Bool.false_and]]
      simp only [lt_irrefl, decide_false, Bool.false_and, Bool.xor_false]
      rw [hXinit (o + i.val), ite_eq_left ⟨by omega, by omega⟩,
        show o + i.val - o = i.val by omega, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
    · by_cases h2 : i.val < x.length + l
      · have hidx : i.val - x.length < l := by omega
        rw [GateCode.foldl_xor_range l (i.val - x.length) _ _ fun j _ hne => by
          simp only [GateCode.target_mk,
            decide_eq_false (show o + i.val ≠ o + x.length + j by omega), Bool.false_and]]
        simp only [hidx, decide_true, Bool.true_and, GateCode.target_mk, GateCode.controls_mk,
          show o + i.val = o + x.length + (i.val - x.length) by omega,
          List.all_cons, List.all_nil, Bool.and_true]
        rw [hXinit (o + x.length + (i.val - x.length)), ite_eq_right (by omega),
          hX0_hi _ (by omega), Bool.false_xor,
          hXinit (i.val - x.length), ite_eq_right (by omega), hX0_lo _ hidx,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_ofFn]
        simp [hidx]
      · rw [GateCode.foldl_xor_range l l _ _ fun j hj _ => by
          simp only [GateCode.target_mk,
            decide_eq_false (show o + i.val ≠ o + x.length + j by omega), Bool.false_and]]
        simp only [lt_irrefl, decide_false, Bool.false_and, Bool.xor_false]
        rw [hXinit (o + i.val), ite_eq_right (by omega), hX0_hi _ (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        rfl
  unfold Cslib.Quantum.acceptProb hardcodeInputCodes
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.run, Circuit.eval_append,
    Circuit.eval_append,
    Circuit.eval_ofCodes_ket (GateCode.IsClassical.append.mpr ⟨hcl_init, hcl_copy⟩),
    Circuit.measureProb_eval_ofCodes hcl_swap,
    Circuit.ofCodes_map_shift (o := o) (N := W) le_rfl hgs]
  have hW0 : 0 < W := by omega
  have hacc_swap (Y : Fin W → Bool) :
      GateCode.classicalRun (GateCode.swapCodes o) Y ∈ accepting W ↔ Y (e ⟨0, hw⟩) = true := by
    rw [mem_accepting hW0, ← readBit_fin (GateCode.classicalRun _ Y) ⟨0, hW0⟩]
    change readBit (GateCode.classicalRun (GateCode.swapCodes o) Y) 0 = true ↔ _
    rw [GateCode.readBit_classicalRun_swapCodes (by omega) (by omega), ← readBit_fin Y (e ⟨0, hw⟩)]
    simp [e, blockEmb_apply_val]
  have hamp (Y : Fin W → Bool) :
      (Circuit.eval ((Circuit.ofCodes w gs).mapWires e) (ket X1)).ofLp Y =
      if AgreeOff e Y X1 then
        (Circuit.run (Circuit.ofCodes w gs) (inputState w (x ++ List.ofFn y))).ofLp (Y ∘ e)
      else 0 := by
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, hX1_comp, ← Circuit.eval_ket_apply]
    rfl
  have hnorm (Y : Fin W → Bool) :
      ‖(if AgreeOff e Y X1 then
          (Circuit.run (Circuit.ofCodes w gs) (inputState w (x ++ List.ofFn y))).ofLp (Y ∘ e)
        else 0)‖ ^ 2 =
      if AgreeOff e Y X1 then
        ‖(Circuit.run (Circuit.ofCodes w gs) (inputState w (x ++ List.ofFn y))).ofLp (Y ∘ e)‖ ^ 2
      else 0 := by
    split_ifs <;> simp
  change (∑ Y : Fin W → Bool,
      if GateCode.classicalRun (GateCode.swapCodes o) Y ∈ accepting W then
        ‖(Circuit.eval ((Circuit.ofCodes w gs).mapWires e) (ket X1)).ofLp Y‖ ^ 2
      else 0) = _
  simp only [hamp, hnorm, hacc_swap]
  have hstep : (∑ Y : Fin W → Bool,
      if Y (e ⟨0, hw⟩) = true then
        if AgreeOff e Y X1 then
          ‖(Circuit.run (Circuit.ofCodes w gs) (inputState w (x ++ List.ofFn y))).ofLp (Y ∘ e)‖ ^ 2
        else 0
      else 0) =
      ∑ Y : Fin W → Bool,
        if AgreeOff e Y X1 then
          if (Y ∘ e) ⟨0, hw⟩ = true then
            ‖(Circuit.run (Circuit.ofCodes w gs)
              (inputState w (x ++ List.ofFn y))).ofLp (Y ∘ e)‖ ^ 2
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h1 : AgreeOff e Y X1 <;> by_cases h2 : Y (e ⟨0, hw⟩) = true <;> simp [h1, h2]
  rw [hstep, sum_agreeOff_comp e X1 (fun z =>
    if z ⟨0, hw⟩ = true then
      ‖(Circuit.run (Circuit.ofCodes w gs) (inputState w (x ++ List.ofFn y))).ofLp z‖ ^ 2
    else 0), ← Finset.sum_filter]
  unfold measureProb
  congr 1; ext z; simp [mem_accepting hw]

/-- **`TQCMAPP` is `PromiseQCMA`-hard** (`unique_qma.tex:881`): every promise problem in
`PromiseQCMA encA` reduces in deterministic polynomial time to `TQCMAPP`. -/
theorem TQCMAPP_hard {α : Type} {encA : α ↪ List Bool} {Q : PromiseProblem α}
    (hQ : Q ∈ PromiseQCMA encA) :
    ∃ f : α → TQCMAPPInst, ComputableInPolyTime f encA encTQCMAPP ∧
      (∀ a, a ∈ Q.yes → f a ∈ TQCMAPP.yes) ∧ (∀ a, a ∈ Q.no → f a ∈ TQCMAPP.no) := by
  obtain ⟨V, hV⟩ := hQ
  let f : α → TQCMAPPInst := fun a =>
    ((V.witnessLength (encA a).length + 1) + V.width (encA a).length,
      V.witnessLength (encA a).length,
      hardcodeInputCodes (V.witnessLength (encA a).length) (encA a) (V.gates (encA a).length),
      1, 2, 3)
  have hf_pt : ComputableInPolyTime f encA encTQCMAPP := by
    have hbits : ComputableInPolyTime (fun a => encA a) encA encBits :=
      ComputableInPolyTime.id' (encIn := encA)
    have hn : ComputableInPolyTime (fun a => (encA a).length) encA encUnary :=
      ComputableInPolyTime.encoding_length encA
    have hl : ComputableInPolyTime (fun a => V.witnessLength (encA a).length) encA encUnary :=
      V.computableInPolyTime_witnessLength.comp hn
    have hw : ComputableInPolyTime (fun a => V.width (encA a).length) encA encUnary :=
      V.computableInPolyTime_width.comp hn
    have hg : ComputableInPolyTime (fun a => V.gates (encA a).length) encA (encList encGateCode) :=
      V.computableInPolyTime_gates.comp hn
    have hinit : ComputableInPolyTime
        (fun a => initInputCodes (V.witnessLength (encA a).length + 1) (encA a))
        encA (encList encGateCode) := by
      unfold initInputCodes
      have hget : ComputableInPolyTime (fun p : α × ℕ => (encA p.1).getD p.2 false)
          (encPair encA encUnary) encBool :=
        ComputableInPolyTime.bitsGetDWithInput
          (hbits.comp (ComputableInPolyTime.fst encA encUnary))
          (ComputableInPolyTime.snd encA encUnary) false
      have hl1 := hl.comp (ComputableInPolyTime.fst encA encUnary)
      have hbody : ComputableInPolyTime (fun p : α × ℕ =>
          if (encA p.1).getD p.2 false then
            [((false, V.witnessLength (encA p.1).length + 1 + p.2, []) : GateCode)]
          else []) (encPair encA encUnary) (encList encGateCode) :=
        ComputableInPolyTime.ite' hget (by fun_prop) (ComputableInPolyTime.const [])
      exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) hbody
    have hcopy : ComputableInPolyTime
        (fun a => copyWitToShiftCodes (V.witnessLength (encA a).length)
          (V.witnessLength (encA a).length + 1) (encA a).length)
        encA (encList encGateCode) := by
      unfold copyWitToShiftCodes
      have hl1 := hl.comp (ComputableInPolyTime.fst encA encUnary)
      have hn1 := hn.comp (ComputableInPolyTime.fst encA encUnary)
      have hbody : ComputableInPolyTime (fun p : α × ℕ =>
          ((false, V.witnessLength (encA p.1).length + 1 + (encA p.1).length + p.2, [p.2]) :
            GateCode)) (encPair encA encUnary) encGateCode := by fun_prop
      exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hl) hbody
    have hshifted : ComputableInPolyTime
        (fun a => (V.gates (encA a).length).map
          (GateCode.shift (V.witnessLength (encA a).length + 1)))
        encA (encList encGateCode) := by
      have hshift_pt : ComputableInPolyTime (fun p : α × GateCode =>
          GateCode.shift (V.witnessLength (encA p.1).length + 1) p.2)
          (encPair encA encGateCode) encGateCode := by
        have hl1 := hl.comp (ComputableInPolyTime.fst encA encGateCode)
        have hg1 : ComputableInPolyTime (fun p : α × GateCode => p.2)
            (encPair encA encGateCode) encGateCode :=
          ComputableInPolyTime.snd encA encGateCode
        have h1 : ComputableInPolyTime (fun p : α × GateCode => p.2.1)
            (encPair encA encGateCode) encBool :=
          (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary))).comp hg1
        have h2 : ComputableInPolyTime (fun p : α × GateCode => p.2.2.1)
            (encPair encA encGateCode) encUnary :=
          (ComputableInPolyTime.fst encUnary (encList encUnary)).comp
            ((ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp hg1)
        have h3 : ComputableInPolyTime (fun p : α × GateCode => p.2.2.2)
            (encPair encA encGateCode) (encList encUnary) :=
          (ComputableInPolyTime.snd encUnary (encList encUnary)).comp
            ((ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp hg1)
        have hadd : ComputableInPolyTime (fun p : α × GateCode =>
            p.2.2.2.map (· + (V.witnessLength (encA p.1).length + 1)))
            (encPair encA encGateCode) (encList encUnary) := by
          have hl2 := hl1.comp (ComputableInPolyTime.fst (encPair encA encGateCode) encUnary)
          exact ComputableInPolyTime.mapWithInput h3 (by fun_prop)
        have ht : ComputableInPolyTime (fun p : α × GateCode =>
            p.2.2.1 + (V.witnessLength (encA p.1).length + 1))
            (encPair encA encGateCode) encUnary := by fun_prop
        exact h1.prod (ht.prod hadd)
      exact ComputableInPolyTime.mapWithInput hg hshift_pt
    have hswap : ComputableInPolyTime
        (fun a => GateCode.swapCodes (V.witnessLength (encA a).length + 1))
        encA (encList encGateCode) := by
      simp only [GateCode.swapCodes, GateCode.swapWireCodes]; fun_prop
    have hgs : ComputableInPolyTime
        (fun a => hardcodeInputCodes (V.witnessLength (encA a).length) (encA a)
          (V.gates (encA a).length)) encA (encList encGateCode) := by
      unfold hardcodeInputCodes
      exact ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hinit hcopy) hshifted) hswap
    have hw' : ComputableInPolyTime
        (fun a => V.witnessLength (encA a).length + 1 + V.width (encA a).length) encA encUnary := by
      fun_prop
    unfold f encTQCMAPP
    exact hw'.prod (hl.prod (hgs.prod
      ((ComputableInPolyTime.const 1).prod
        ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.const 3)))))
  have hvalid (a : α) : (f a).Valid := by
    dsimp only [f, TQCMAPPInst.Valid]
    have hw0 : 0 < V.width (encA a).length := V.width_pos (encA a).length
    refine ⟨by omega, by omega, fun g hg => ?_, by omega, by omega, by omega⟩
    unfold hardcodeInputCodes at hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact (isClassical_initInputCodes (V.le_width (encA a).length) g hg).2
        · exact (isClassical_copyWitToShiftCodes (V.add_witnessLength_le (encA a).length) g hg).2
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact (V.wellFormed (encA a).length g' hg').shift le_rfl
    · exact (GateCode.isClassical_swapCodes (by omega) (by omega) g hg).2
  have hprob (a : α) (y : Fin (V.witnessLength (encA a).length) → Bool) :
      Cslib.Quantum.acceptProb (f a).1 (f a).2.2.1 (List.ofFn y) =
        V.acceptProb (encA a) (ket y) := by
    have h1 := acceptProb_hardcodeInputCodes (V.width_pos (encA a).length)
      (V.add_witnessLength_le (encA a).length) (V.wellFormed (encA a).length) y
    rw [h1]
    unfold UniformVerifierFamily.acceptProb Cslib.Quantum.acceptProb
    rw [embedState_ket, UniformVerifierFamily.witnessQubits, glue_blockEmb_inputState _ _ rfl]
    rfl
  refine ⟨f, hf_pt, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨y, hy⟩ := (hV a).1 ha
    refine ⟨hvalid a, y, ?_⟩
    rw [hprob a y]; simpa [f] using hy
  · refine ⟨hvalid a, fun y => ?_⟩
    rw [hprob a y]; simpa [f] using (hV a).2 ha y

end TQCMAPPHard

/-! ### Algorithm `alg:tqcmapp`: `TQCMAPP ≤_R UQCMAPP` (`unique_qma.tex:885-909`) -/

section AlgTQCMAPP

private def fixedRowCodes (l k : ℕ) (seedBits : List Bool) (base : ℕ) : List GateCode :=
  (List.range k).flatMap fun i =>
    (if seedBits.getD (k * l + i) false then [(false, base + i, [])] else []) ++
    ((List.range l).flatMap fun c =>
      if seedBits.getD (i * l + c) false then [(false, base + i, [c])] else []) ++
    [(false, base + i, [])]

private def fixedHashCodes (l k : ℕ) (seedBits : List Bool) (base : ℕ) : List GateCode :=
  fixedRowCodes l k seedBits base ++ andChainCodes (base + k) (fun i => base + i) k

private theorem isClassical_fixedRowCodes {N l k base : ℕ} {seedBits : List Bool}
    (hl : l ≤ base) (hN : base + k < N) :
    GateCode.IsClassical N (fixedRowCodes l k seedBits base) := by
  refine GateCode.IsClassical.flatMap fun i hi => ?_
  have hi' := List.mem_range.mp hi
  refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
  · split_ifs
    · intro g hg; obtain rfl := List.mem_singleton.mp hg
      exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
    · intro _ hg; simp at hg
  · refine GateCode.IsClassical.flatMap fun c hc => ?_
    have hc' := List.mem_range.mp hc
    split_ifs
    · intro g hg; obtain rfl := List.mem_singleton.mp hg
      refine ⟨rfl, by simp, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
    · intro _ hg; simp at hg
  · intro g hg; obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

private theorem isClassical_fixedHashCodes {N l k base : ℕ} {seedBits : List Bool}
    (hl : l ≤ base) (hN : base + 2 * k < N) :
    GateCode.IsClassical N (fixedHashCodes l k seedBits base) :=
  GateCode.IsClassical.append.mpr
    ⟨isClassical_fixedRowCodes hl (by omega),
      isClassical_andChainCodes (fun i hi => by omega) (by omega)⟩

private theorem readBit_classicalRun_fixedHashCodes {N l k base : ℕ} {seedBits : List Bool}
    (hl : l ≤ base) (hN : base + 2 * k < N) (X : Fin N → Bool)
    (hX : ∀ p, base ≤ p → readBit X p = false) :
    (∀ p < base, readBit (GateCode.classicalRun (fixedHashCodes l k seedBits base) X) p =
      readBit X p) ∧
    readBit (GateCode.classicalRun (fixedHashCodes l k seedBits base) X) (base + 2 * k) =
      decide (LinearHash.affineHash (seedOfBits l k seedBits)
        (fun c : Fin l => readBit X c.val) = 0) := by
  have hcl_row : GateCode.IsClassical N (fixedRowCodes l k seedBits base) :=
    isClassical_fixedRowCodes hl (by omega)
  have hrow_read : ∀ g ∈ fixedRowCodes l k seedBits base,
      ∀ g' ∈ fixedRowCodes l k seedBits base, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨_, _, hg'⟩ := List.mem_flatMap.mp hg'
    have hg_ge : base ≤ g.2.1 := by
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · split_ifs at hg
          · obtain rfl := List.mem_singleton.mp hg; simp
          · simp at hg
        · obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
          split_ifs at hg
          · obtain rfl := List.mem_singleton.mp hg; simp
          · simp at hg
      · obtain rfl := List.mem_singleton.mp hg; simp
    rcases List.mem_append.mp hg' with hg' | hg'
    · rcases List.mem_append.mp hg' with hg' | hg'
      · split_ifs at hg'
        · obtain rfl := List.mem_singleton.mp hg'; simp
        · simp at hg'
      · obtain ⟨c, hc, hg'⟩ := List.mem_flatMap.mp hg'
        have hc' := List.mem_range.mp hc
        split_ifs at hg'
        · obtain rfl := List.mem_singleton.mp hg'
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        · simp at hg'
    · obtain rfl := List.mem_singleton.mp hg'; simp
  set Xr := GateCode.classicalRun (fixedRowCodes l k seedBits base) X
  have hXr_ne : ∀ p, (p < base ∨ base + k ≤ p) → readBit Xr p = readBit X p := by
    intro p hp
    refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have hi' := List.mem_range.mp hi
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · split_ifs at hg
        · obtain rfl := List.mem_singleton.mp hg; simp; omega
        · simp at hg
      · obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
        split_ifs at hg
        · obtain rfl := List.mem_singleton.mp hg; simp; omega
        · simp at hg
    · obtain rfl := List.mem_singleton.mp hg; simp; omega
  have hXr_row : ∀ i < k,
      readBit Xr (base + i) =
        !(seedBits.getD (k * l + i) false +
          ∑ c : Fin l, seedBits.getD (i * l + c.val) false * readBit X c.val) := by
    intro i hi
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcl_row hrow_read, fixedRowCodes,
      List.foldl_flatMap, hX (base + i) (by omega)]
    have hinner : ∀ (b : Bool) (i' : ℕ),
        ((if seedBits.getD (k * l + i') false then [((false, base + i', []) : GateCode)] else []) ++
          ((List.range l).flatMap fun c =>
            if seedBits.getD (i' * l + c) false then [(false, base + i', [c])] else []) ++
          [(false, base + i', [])]).foldl
          (fun b (g : GateCode) => b ^^ (decide (base + i = g.2.1) && g.2.2.all (readBit X))) b =
        (b ^^ (decide (i' = i) &&
          !(seedBits.getD (k * l + i') false +
            ∑ c : Fin l, seedBits.getD (i' * l + c.val) false * readBit X c.val))) := by
      intro b i'
      rw [List.foldl_append, List.foldl_append, List.foldl_flatMap, List.foldl_cons, List.foldl_nil]
      have hcol : ∀ (x : Bool) (c : ℕ),
          (if seedBits.getD (i' * l + c) false then
              [((false, base + i', [c]) : GateCode)] else []).foldl
            (fun b (g : GateCode) => b ^^ (decide (base + i = g.2.1) && g.2.2.all (readBit X))) x =
          (x ^^ (decide (i' = i) && (seedBits.getD (i' * l + c) false && readBit X c))) := by
        intro x c
        by_cases hEq : i' = i
        · subst hEq
          cases hsc : seedBits.getD (i' * l + c) false
          · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil, Bool.false_and,
              Bool.and_false, Bool.xor_false]
          · simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, decide_true, Bool.true_and,
              List.all_cons, List.all_nil, Bool.and_true]
        · have hne : base + i ≠ base + i' := by omega
          cases hsc : seedBits.getD (i' * l + c) false
          · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil, decide_eq_false hEq,
              Bool.false_and, Bool.xor_false]
          · simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, decide_eq_false hne,
              decide_eq_false hEq, Bool.false_and, Bool.xor_false]
      have hcol_fold : ∀ (x : Bool),
          (List.range l).foldl (fun b c =>
            (if seedBits.getD (i' * l + c) false then [((false, base + i', [c]) : GateCode)]
              else []).foldl
              (fun b (g : GateCode) =>
                b ^^ (decide (base + i = g.2.1) && g.2.2.all (readBit X))) b)
            x =
          (List.range l).foldl (fun b c =>
            b ^^ (decide (i' = i) && (seedBits.getD (i' * l + c) false && readBit X c))) x :=
        fun x => List.foldl_ext _ _ _ fun y c _ => hcol y c
      rw [hcol_fold]
      by_cases hEq : i' = i
      · subst hEq
        have h1 : (if seedBits.getD (k * l + i') false then [((false, base + i', []) : GateCode)]
            else []).foldl
            (fun b (g : GateCode) => b ^^ (decide (base + i' = g.2.1) && g.2.2.all (readBit X))) b =
            (b ^^ seedBits.getD (k * l + i') false) := by
          cases hsb : seedBits.getD (k * l + i') false
          · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil, Bool.xor_false]
          · simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, decide_true, Bool.true_and,
              List.all_nil]
        rw [h1]
        simp only [decide_true, Bool.true_and, List.all_nil]
        rw [foldl_xor_range_eq_add_sum l (b ^^ seedBits.getD (k * l + i') false),
          ← Fin.sum_univ_eq_sum_range, ← Bool.add_eq_xor, add_assoc]
        have hsum : (∑ c : Fin l, (seedBits.getD (i' * l + c.val) false && readBit X c.val)) =
            ∑ c : Fin l, seedBits.getD (i' * l + c.val) false * readBit X c.val := rfl
        rw [hsum, ← Bool.add_eq_xor, add_assoc, ← add_assoc (seedBits.getD (k * l + i') false)]
        generalize seedBits.getD (k * l + i') false +
            ∑ c : Fin l, seedBits.getD (i' * l + c.val) false * readBit X c.val = s
        cases s <;> cases b <;> rfl
      · have hne : base + i ≠ base + i' := by omega
        have h1 : (if seedBits.getD (k * l + i') false then [((false, base + i', []) : GateCode)]
            else []).foldl
            (fun b (g : GateCode) => b ^^ (decide (base + i = g.2.1) && g.2.2.all (readBit X))) b =
            b := by
          cases hsb : seedBits.getD (k * l + i') false
          · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil]
          · simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, decide_eq_false hne,
              Bool.false_and, Bool.xor_false]
        rw [h1]
        simp only [decide_eq_false hne, decide_eq_false hEq, Bool.false_and, Bool.xor_false]
        have hkeep : ∀ (L : List ℕ) (x : Bool), L.foldl (fun acc _ => acc) x = x := by
          intro L; induction L with
          | nil => intro x; rfl
          | cons _ _ ih => intro x; exact ih x
        exact hkeep (List.range l) b
    have hfold_outer :
        (List.range k).foldl (fun b i' =>
          ((if seedBits.getD (k * l + i') false then
              [((false, base + i', []) : GateCode)] else []) ++
            ((List.range l).flatMap fun c =>
              if seedBits.getD (i' * l + c) false then [(false, base + i', [c])] else []) ++
            [(false, base + i', [])]).foldl
            (fun b (g : GateCode) => b ^^ (decide (base + i = g.2.1) && g.2.2.all (readBit X))) b)
          false =
        (List.range k).foldl (fun b i' => b ^^ (decide (i' = i) &&
          !(seedBits.getD (k * l + i') false +
            ∑ c : Fin l, seedBits.getD (i' * l + c.val) false * readBit X c.val))) false :=
      List.foldl_ext _ _ _ fun b i' _ => hinner b i'
    rw [hfold_outer]
    rw [GateCode.foldl_xor_range k i _ _ fun i' _ hne => by
      simp only [decide_eq_false hne, Bool.false_and]]
    simp [hi]
  have hand := readBit_classicalRun_andChainCodes (N := N) (base := base + k)
    (src := fun i => base + i) (k := k) (fun i hi => by omega) (by omega) Xr
    (fun p hp => by rw [hXr_ne p (Or.inr hp), hX p (by omega)])
  rw [fixedHashCodes, GateCode.classicalRun_append]
  refine ⟨fun p hp => by rw [hand.1 p (by omega), hXr_ne p (Or.inl hp)], ?_⟩
  rw [show base + 2 * k = base + k + k by omega, hand.2]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    funext i
    have hi := h i.val i.isLt
    rw [hXr_row i.val i.isLt, Bool.not_eq_true'] at hi
    change (∑ c : Fin l, seedBits.getD (i.val * l + c.val) false * readBit X c.val) +
      seedBits.getD (k * l + i.val) false = false
    rw [add_comm]; exact hi
  · intro h i hi
    have h0 := congrFun h ⟨i, hi⟩
    change (∑ c : Fin l, seedBits.getD (i * l + c.val) false * readBit X c.val) +
      seedBits.getD (k * l + i) false = false at h0
    rw [add_comm] at h0
    rw [hXr_row i hi, h0]; rfl

private def restrictHashCodes (w₁ l k : ℕ) (seedBits : List Bool) (gs₁ : List GateCode) :
    List GateCode :=
  fixedHashCodes l k seedBits w₁ ++ gs₁ ++
  [(false, w₁ + 2 * k + 1, [0, w₁ + 2 * k])] ++
  GateCode.swapCodes (w₁ + 2 * k + 1)

private theorem acceptProb_restrictHashCodes {w₁ l k : ℕ} {seedBits : List Bool}
    {gs₁ : List GateCode} (hw₁ : 0 < w₁) (hl : l ≤ w₁)
    (hgs₁ : ∀ g ∈ gs₁, GateCode.WellFormed w₁ g) (y : Fin l → Bool) :
    Cslib.Quantum.acceptProb (w₁ + 2 * k + 2) (restrictHashCodes w₁ l k seedBits gs₁)
        (List.ofFn y) =
      if LinearHash.affineHash (seedOfBits l k seedBits) y = 0 then
        Cslib.Quantum.acceptProb w₁ gs₁ (List.ofFn y)
      else 0 := by
  set W := w₁ + 2 * k + 2
  set X0 : Fin W → Bool := inputState W (List.ofFn y)
  have hcl_hash : GateCode.IsClassical W (fixedHashCodes l k seedBits w₁) :=
    isClassical_fixedHashCodes hl (by omega)
  have hcl_post : GateCode.IsClassical W
      ([(false, w₁ + 2 * k + 1, [0, w₁ + 2 * k])] ++ GateCode.swapCodes (w₁ + 2 * k + 1)) := by
    refine GateCode.IsClassical.append.mpr
      ⟨?_, GateCode.isClassical_swapCodes (by omega) (by omega)⟩
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
  set X1 := GateCode.classicalRun (fixedHashCodes l k seedBits w₁) X0
  have hX0_hi : ∀ p, w₁ ≤ p → readBit X0 p = false := fun p hp =>
    readBit_inputState_of_le (by simp; omega)
  have hhash := readBit_classicalRun_fixedHashCodes (N := W) (k := k) (base := w₁)
    (seedBits := seedBits) hl (by omega) X0 hX0_hi
  have hX0_y : (fun c : Fin l => readBit X0 c.val) = y := by
    funext c; rw [readBit_inputState (by simp; omega), List.getD_ofFn_of_lt y c.isLt false]
  rw [hX0_y] at hhash
  let e : Fin w₁ ↪ Fin W := blockEmb 0 (by omega)
  have hshift : Circuit.ofCodes W gs₁ = (Circuit.ofCodes w₁ gs₁).mapWires e := by
    have h := Circuit.ofCodes_map_shift (o := 0) (m := w₁) (N := W) (by omega) hgs₁
    rw [List.map_congr_left (fun g _ => GateCode.shift_zero g), List.map_id'] at h
    exact h
  have hX1_comp : X1 ∘ e = inputState w₁ (List.ofFn y) := by
    funext i
    rw [Function.comp_apply, ← readBit_fin X1,
      show (e i : ℕ) = i.val by simp [e, blockEmb_apply_val],
      hhash.1 i.val i.isLt, readBit_inputState (by simp; omega),
      ← readBit_fin (inputState w₁ _),
      readBit_inputState (by simp only [List.length_ofFn]; exact hl)]
  have hX1_final : readBit X1 (w₁ + 2 * k + 1) = false := by
    rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) X0, hX0_hi _ (by omega)]
    unfold fixedHashCodes at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      have hi' := List.mem_range.mp hi
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · split_ifs at hg
          · obtain rfl := List.mem_singleton.mp hg; simp; omega
          · simp at hg
        · obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
          split_ifs at hg
          · obtain rfl := List.mem_singleton.mp hg; simp; omega
          · simp at hg
      · obtain rfl := List.mem_singleton.mp hg; simp; omega
    · rcases List.mem_cons.mp hg with rfl | hg
      · simp; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have := List.mem_range.mp hi; simp; omega
  unfold Cslib.Quantum.acceptProb restrictHashCodes
  rw [List.append_assoc _ [(false, w₁ + 2 * k + 1, [0, w₁ + 2 * k])],
    Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.run, Circuit.eval_append,
    Circuit.eval_append, Circuit.eval_ofCodes_ket hcl_hash,
    Circuit.measureProb_eval_ofCodes hcl_post, hshift]
  have hamp (Y : Fin W → Bool) :
      (Circuit.eval ((Circuit.ofCodes w₁ gs₁).mapWires e) (ket X1)).ofLp Y =
      if AgreeOff e Y X1 then
        (Circuit.run (Circuit.ofCodes w₁ gs₁) (inputState w₁ (List.ofFn y))).ofLp (Y ∘ e)
      else 0 := by
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, hX1_comp, ← Circuit.eval_ket_apply]
    rfl
  have hnorm (Y : Fin W → Bool) :
      ‖(if AgreeOff e Y X1 then
          (Circuit.run (Circuit.ofCodes w₁ gs₁) (inputState w₁ (List.ofFn y))).ofLp (Y ∘ e)
        else 0)‖ ^ 2 =
      if AgreeOff e Y X1 then
        ‖(Circuit.run (Circuit.ofCodes w₁ gs₁) (inputState w₁ (List.ofFn y))).ofLp (Y ∘ e)‖ ^ 2
      else 0 := by
    split_ifs <;> simp
  change (∑ Y : Fin W → Bool,
      if GateCode.classicalRun ([(false, w₁ + 2 * k + 1, [0, w₁ + 2 * k])] ++
          GateCode.swapCodes (w₁ + 2 * k + 1)) Y ∈ accepting W then
        ‖(Circuit.eval ((Circuit.ofCodes w₁ gs₁).mapWires e) (ket X1)).ofLp Y‖ ^ 2
      else 0) = _
  simp only [hamp, hnorm]
  have hpost_iff (Y : Fin W → Bool) (hY : AgreeOff e Y X1) :
      GateCode.classicalRun ([(false, w₁ + 2 * k + 1, [0, w₁ + 2 * k])] ++
        GateCode.swapCodes (w₁ + 2 * k + 1)) Y ∈ accepting W ↔
      ((Y ∘ e) ⟨0, hw₁⟩ = true ∧ LinearHash.affineHash (seedOfBits l k seedBits) y = 0) := by
    have hW0 : 0 < W := by omega
    rw [mem_accepting hW0, ← readBit_fin (GateCode.classicalRun _ Y) ⟨0, hW0⟩]
    change readBit (GateCode.classicalRun _ Y) 0 = true ↔ _
    rw [GateCode.classicalRun_append, GateCode.readBit_classicalRun_swapCodes (by omega) (by omega),
      GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
    have hY_off : ∀ p, w₁ ≤ p → p < W → readBit Y p = readBit X1 p := fun p hp1 hp2 => by
      rw [readBit_of_lt _ hp2, readBit_of_lt _ hp2]
      refine hY ⟨p, hp2⟩ fun i hi => ?_
      have := congrArg Fin.val hi
      simp only [e, blockEmb_apply_val] at this; omega
    simp only [GateCode.target_mk, GateCode.controls_mk, show w₁ + 2 * k + 1 < W by omega,
      and_true, decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    rw [hY_off (w₁ + 2 * k + 1) (by omega) (by omega), hX1_final, Bool.false_xor,
      hY_off (w₁ + 2 * k) (by omega) (by omega), hhash.2,
      show readBit Y 0 = (Y ∘ e) ⟨0, hw₁⟩ by rw [readBit_of_lt _ hW0]; rfl,
      Bool.and_eq_true, decide_eq_true_eq]
  have hsum : (∑ Y : Fin W → Bool,
      if GateCode.classicalRun ([(false, w₁ + 2 * k + 1, [0, w₁ + 2 * k])] ++
          GateCode.swapCodes (w₁ + 2 * k + 1)) Y ∈ accepting W then
        if AgreeOff e Y X1 then
          ‖(Circuit.run (Circuit.ofCodes w₁ gs₁) (inputState w₁ (List.ofFn y))).ofLp (Y ∘ e)‖ ^ 2
        else 0
      else 0) =
      ∑ Y : Fin W → Bool,
        if AgreeOff e Y X1 then
          if (Y ∘ e) ⟨0, hw₁⟩ = true ∧ LinearHash.affineHash (seedOfBits l k seedBits) y = 0 then
            ‖(Circuit.run (Circuit.ofCodes w₁ gs₁) (inputState w₁ (List.ofFn y))).ofLp (Y ∘ e)‖ ^ 2
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hY : AgreeOff e Y X1
    · simp only [hY, ↓reduceIte, hpost_iff Y hY]
    · simp [hY]
  rw [hsum, sum_agreeOff_comp e X1 (fun z =>
    if z ⟨0, hw₁⟩ = true ∧ LinearHash.affineHash (seedOfBits l k seedBits) y = 0 then
      ‖(Circuit.run (Circuit.ofCodes w₁ gs₁) (inputState w₁ (List.ofFn y))).ofLp z‖ ^ 2
    else 0)]
  by_cases hh : LinearHash.affineHash (seedOfBits l k seedBits) y = 0
  · rw [ite_eq_left hh]
    simp only [hh, and_true, ← Finset.sum_filter]
    unfold measureProb
    congr 1; ext z; simp [mem_accepting hw₁]
  · rw [ite_eq_right hh]
    simp [hh]

attribute [local irreducible] encTQCMAPP

private theorem tqcmapp_fields_le_length (I : TQCMAPPInst) :
    I.2.1 ≤ (encTQCMAPP I).length := by
  unfold encTQCMAPP
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  omega

private theorem computableInPolyTime_restrictHash {γ : Type} {enc : γ ↪ List Bool}
    {fl fk fw₁ : γ → ℕ} {fsb : γ → List Bool} {fgs₁ : γ → List GateCode}
    (hl : ComputableInPolyTime fl enc encUnary) (hk : ComputableInPolyTime fk enc encUnary)
    (hsb : ComputableInPolyTime fsb enc encBits) (hw₁ : ComputableInPolyTime fw₁ enc encUnary)
    (hgs₁ : ComputableInPolyTime fgs₁ enc (encList encGateCode)) :
    ComputableInPolyTime (fun x => restrictHashCodes (fw₁ x) (fl x) (fk x) (fsb x) (fgs₁ x))
      enc (encList encGateCode) := by
  have hrow : ComputableInPolyTime (fun x => fixedRowCodes (fl x) (fk x) (fsb x) (fw₁ x))
      enc (encList encGateCode) := by
    unfold fixedRowCodes
    have hP1 : ComputableInPolyTime (fun q : γ × ℕ => q.1) (encPair enc encUnary) enc :=
      ComputableInPolyTime.fst enc encUnary
    have hi1 : ComputableInPolyTime (fun q : γ × ℕ => q.2) (encPair enc encUnary) encUnary :=
      ComputableInPolyTime.snd enc encUnary
    have hw₁1 := hw₁.comp hP1
    have hl1 := hl.comp hP1
    have hk1 := hk.comp hP1
    have hsb1 := hsb.comp hP1
    have hb_bit : ComputableInPolyTime
        (fun q : γ × ℕ => (fsb q.1).getD (fk q.1 * fl q.1 + q.2) false)
        (encPair enc encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hsb1 (by fun_prop) false
    have hb_codes : ComputableInPolyTime (fun q : γ × ℕ =>
        if (fsb q.1).getD (fk q.1 * fl q.1 + q.2) false then
          [((false, fw₁ q.1 + q.2, []) : GateCode)]
        else []) (encPair enc encUnary) (encList encGateCode) :=
      ComputableInPolyTime.ite' hb_bit (by fun_prop) (ComputableInPolyTime.const [])
    have hcols : ComputableInPolyTime (fun q : γ × ℕ =>
        (List.range (fl q.1)).flatMap fun c =>
          if (fsb q.1).getD (q.2 * fl q.1 + c) false then
            [((false, fw₁ q.1 + q.2, [c]) : GateCode)]
          else []) (encPair enc encUnary) (encList encGateCode) := by
      have hq2 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => r.1)
          (encPair (encPair enc encUnary) encUnary) (encPair enc encUnary) :=
        ComputableInPolyTime.fst (encPair enc encUnary) encUnary
      have hc2 : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => r.2)
          (encPair (encPair enc encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd (encPair enc encUnary) encUnary
      have hw₁2 := hw₁1.comp hq2
      have hl2 := hl1.comp hq2
      have hi2 := hi1.comp hq2
      have hsb2 := hsb1.comp hq2
      have hbit : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ =>
          (fsb r.1.1).getD (r.1.2 * fl r.1.1 + r.2) false)
          (encPair (encPair enc encUnary) encUnary) encBool :=
        ComputableInPolyTime.bitsGetDWithInput hsb2 (by fun_prop) false
      have hbody : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ =>
          if (fsb r.1.1).getD (r.1.2 * fl r.1.1 + r.2) false then
            [((false, fw₁ r.1.1 + r.1.2, [r.2]) : GateCode)]
          else []) (encPair (encPair enc encUnary) encUnary) (encList encGateCode) :=
        ComputableInPolyTime.ite' hbit (by fun_prop) (ComputableInPolyTime.const [])
      exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hl1) hbody
    have hneg : ComputableInPolyTime (fun q : γ × ℕ => [((false, fw₁ q.1 + q.2, []) : GateCode)])
        (encPair enc encUnary) (encList encGateCode) := by fun_prop
    have hbody := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hb_codes hcols) hneg
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) hbody
  have hand : ComputableInPolyTime (fun x =>
      andChainCodes (fw₁ x + fk x) (fun i => fw₁ x + i) (fk x)) enc (encList encGateCode) :=
    computableInPolyTime_andChainCodes_linear (by fun_prop) (by fun_prop) (by fun_prop)
  have hfin : ComputableInPolyTime (fun x =>
      [((false, fw₁ x + 2 * fk x + 1, [0, fw₁ x + 2 * fk x]) : GateCode)])
      enc (encList encGateCode) := by fun_prop
  have hswap : ComputableInPolyTime (fun x => GateCode.swapCodes (fw₁ x + 2 * fk x + 1))
      enc (encList encGateCode) := by
    simp only [GateCode.swapCodes, GateCode.swapWireCodes]; fun_prop
  unfold restrictHashCodes fixedHashCodes
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hrow hand) hgs₁) hfin) hswap

private theorem computableInPolyTime_tqcmappStep {γ : Type} {enc : γ ↪ List Bool}
    {fw fl fa₁ fa₂ fq fj fk : γ → ℕ} {fgs : γ → List GateCode} {fsb : γ → List Bool}
    (hw : ComputableInPolyTime fw enc encUnary) (hl : ComputableInPolyTime fl enc encUnary)
    (hgs : ComputableInPolyTime fgs enc (encList encGateCode))
    (ha₁ : ComputableInPolyTime fa₁ enc encUnary) (ha₂ : ComputableInPolyTime fa₂ enc encUnary)
    (hq : ComputableInPolyTime fq enc encUnary) (hj : ComputableInPolyTime fj enc encUnary)
    (hk : ComputableInPolyTime fk enc encUnary) (hsb : ComputableInPolyTime fsb enc encBits) :
    ComputableInPolyTime (fun x =>
      let m₁ := 2 * (fl x + 3) * fq x ^ 2
      let τ₁ := (fl x + 3) * fq x * (fa₁ x + fa₂ x)
      let w₁ := Amplify.width (fw x) m₁ τ₁
      let gs₁ := Amplify.codes (fl x) (fw x) m₁ τ₁ (fgs x)
      (w₁ + 2 * fk x + 2, fl x, restrictHashCodes w₁ (fl x) (fk x) (fsb x) gs₁,
        fj x + 1, fj x + 2, fl x + 3)) enc encTQCMAPP := by
  have hm₁ : ComputableInPolyTime (fun x => 2 * (fl x + 3) * fq x ^ 2) enc encUnary := by fun_prop
  have hτ₁ : ComputableInPolyTime (fun x => (fl x + 3) * fq x * (fa₁ x + fa₂ x)) enc encUnary := by
    fun_prop
  have hw₁ : ComputableInPolyTime (fun x =>
      Amplify.width (fw x) (2 * (fl x + 3) * fq x ^ 2) ((fl x + 3) * fq x * (fa₁ x + fa₂ x)))
      enc encUnary := by
    simp only [Amplify.width, Amplify.base]; fun_prop
  have hgs₁ : ComputableInPolyTime (fun x =>
      Amplify.codes (fl x) (fw x) (2 * (fl x + 3) * fq x ^ 2)
        ((fl x + 3) * fq x * (fa₁ x + fa₂ x)) (fgs x)) enc (encList encGateCode) :=
    Amplify.computableInPolyTime_codes hl hw hm₁ hτ₁ hgs
  have hgs₂ := computableInPolyTime_restrictHash hl hk hsb hw₁ hgs₁
  have hw₂ : ComputableInPolyTime (fun x =>
      Amplify.width (fw x) (2 * (fl x + 3) * fq x ^ 2) ((fl x + 3) * fq x * (fa₁ x + fa₂ x)) +
        2 * fk x + 2) enc encUnary := by fun_prop
  have hj1 : ComputableInPolyTime (fun x => fj x + 1) enc encUnary := by fun_prop
  have hj2 : ComputableInPolyTime (fun x => fj x + 2) enc encUnary := by fun_prop
  have hl3 : ComputableInPolyTime (fun x => fl x + 3) enc encUnary := by fun_prop
  conv => arg 3; unfold encTQCMAPP
  exact hw₂.prod (hl.prod (hgs₂.prod (hj1.prod (hj2.prod hl3))))

private theorem computableInPolyTime_add_const {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary) (c : ℕ) :
    ComputableInPolyTime (fun x => f x + c) enc encUnary := by fun_prop

private theorem computableInPolyTime_mul_add {γ : Type} {enc : γ ↪ List Bool}
    {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => f x * g x + f x) enc encUnary := by fun_prop

/-- **Algorithm `alg:tqcmapp`** (`unique_qma.tex:885-909`): `TQCMAPP` reduces in randomized
polynomial time to `UQCMAPP`. -/
theorem TQCMAPP_polyRPReducible_UQCMAPP :
    PolyRPReducible encTQCMAPP encTQCMAPP TQCMAPP UQCMAPP := by
  let mkInst : TQCMAPPInst → ℕ → ℕ → List Bool → TQCMAPPInst := fun I j k seedBits =>
    let w := I.1
    let l := I.2.1
    let gs := I.2.2.1
    let a₁ := I.2.2.2.1
    let a₂ := I.2.2.2.2.1
    let q := I.2.2.2.2.2
    let m₁ := 2 * (l + 3) * q ^ 2
    let τ₁ := (l + 3) * q * (a₁ + a₂)
    let w₁ := Amplify.width w m₁ τ₁
    let gs₁ := Amplify.codes l w m₁ τ₁ gs
    let gs₂ := restrictHashCodes w₁ l k seedBits gs₁
    (w₁ + 2 * k + 2, l, gs₂, j + 1, j + 2, l + 3)
  let R : TQCMAPPInst → ProbComp TQCMAPPInst := fun I => do
    let l := I.2.1
    let j ← ProbComp.sampleBoundedIndex l
    let k ← ProbComp.sampleDyadicIndex (l + 2)
    let seedBits ← BitString.sampleList (k * l + k)
    return mkInst I j k seedBits
  set eTail4 := encPair encUnary encUnary
  set eTail3 := encPair encUnary eTail4
  set eTail2 := encPair (encList encGateCode) eTail3
  set eTail1 := encPair encUnary eTail2
  have hw_I : ComputableInPolyTime (fun I : TQCMAPPInst => I.1) encTQCMAPP encUnary := by
    unfold encTQCMAPP; exact ComputableInPolyTime.fst encUnary eTail1
  have htail1_I : ComputableInPolyTime (fun I : TQCMAPPInst => I.2) encTQCMAPP eTail1 := by
    unfold encTQCMAPP; exact ComputableInPolyTime.snd encUnary eTail1
  have hl_I : ComputableInPolyTime (fun I : TQCMAPPInst => I.2.1) encTQCMAPP encUnary :=
    (ComputableInPolyTime.fst encUnary eTail2).comp htail1_I
  have htail2_I : ComputableInPolyTime (fun I : TQCMAPPInst => I.2.2) encTQCMAPP eTail2 :=
    (ComputableInPolyTime.snd encUnary eTail2).comp htail1_I
  have hgs_I : ComputableInPolyTime (fun I : TQCMAPPInst => I.2.2.1) encTQCMAPP
      (encList encGateCode) :=
    (ComputableInPolyTime.fst (encList encGateCode) eTail3).comp htail2_I
  have htail3_I : ComputableInPolyTime (fun I : TQCMAPPInst => I.2.2.2) encTQCMAPP eTail3 :=
    (ComputableInPolyTime.snd (encList encGateCode) eTail3).comp htail2_I
  have ha₁_I : ComputableInPolyTime (fun I : TQCMAPPInst => I.2.2.2.1) encTQCMAPP encUnary :=
    (ComputableInPolyTime.fst encUnary eTail4).comp htail3_I
  have htail4_I : ComputableInPolyTime (fun I : TQCMAPPInst => I.2.2.2.2) encTQCMAPP eTail4 :=
    (ComputableInPolyTime.snd encUnary eTail4).comp htail3_I
  have ha₂_I : ComputableInPolyTime (fun I : TQCMAPPInst => I.2.2.2.2.1) encTQCMAPP encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp htail4_I
  have hq_I : ComputableInPolyTime (fun I : TQCMAPPInst => I.2.2.2.2.2) encTQCMAPP encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp htail4_I
  have hmk_pt : ComputableInPolyTime
      (fun p : ((TQCMAPPInst × ℕ) × ℕ) × List Bool => mkInst p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encTQCMAPP encUnary) encUnary) encBits) encTQCMAPP := by
    set encP := encPair (encPair (encPair encTQCMAPP encUnary) encUnary) encBits
    have hI : ComputableInPolyTime (fun p : ((TQCMAPPInst × ℕ) × ℕ) × List Bool => p.1.1.1)
        encP encTQCMAPP :=
      (ComputableInPolyTime.fst encTQCMAPP encUnary).comp
        ((ComputableInPolyTime.fst (encPair encTQCMAPP encUnary) encUnary).comp
          (ComputableInPolyTime.fst (encPair (encPair encTQCMAPP encUnary) encUnary) encBits))
    have hj : ComputableInPolyTime (fun p : ((TQCMAPPInst × ℕ) × ℕ) × List Bool => p.1.1.2)
        encP encUnary :=
      (ComputableInPolyTime.snd encTQCMAPP encUnary).comp
        ((ComputableInPolyTime.fst (encPair encTQCMAPP encUnary) encUnary).comp
          (ComputableInPolyTime.fst (encPair (encPair encTQCMAPP encUnary) encUnary) encBits))
    have hk : ComputableInPolyTime (fun p : ((TQCMAPPInst × ℕ) × ℕ) × List Bool => p.1.2)
        encP encUnary :=
      (ComputableInPolyTime.snd (encPair encTQCMAPP encUnary) encUnary).comp
        (ComputableInPolyTime.fst (encPair (encPair encTQCMAPP encUnary) encUnary) encBits)
    have hsb : ComputableInPolyTime (fun p : ((TQCMAPPInst × ℕ) × ℕ) × List Bool => p.2)
        encP encBits :=
      ComputableInPolyTime.snd (encPair (encPair encTQCMAPP encUnary) encUnary) encBits
    have hw := hw_I.comp hI
    have hl := hl_I.comp hI
    have hgs := hgs_I.comp hI
    have ha₁ := ha₁_I.comp hI
    have ha₂ := ha₂_I.comp hI
    have hq := hq_I.comp hI
    exact computableInPolyTime_tqcmappStep hw hl hgs ha₁ ha₂ hq hj hk hsb
  have hR_ppt : IsPPTOn encTQCMAPP encTQCMAPP R := by
    have hj : IsPPTOn encTQCMAPP encUnary
        (fun I : TQCMAPPInst => ProbComp.sampleBoundedIndex I.2.1) :=
      isPPTOn_sampleBoundedIndex hl_I
    have hk : IsPPTOn (encPair encTQCMAPP encUnary) encUnary
        (fun p : TQCMAPPInst × ℕ => ProbComp.sampleDyadicIndex (p.1.2.1 + 2)) :=
      isPPTOn_sampleDyadicIndex (computableInPolyTime_add_const
        (hl_I.comp (ComputableInPolyTime.fst encTQCMAPP encUnary)) 2)
    have hstep : IsPPTOn (encPair (encPair encTQCMAPP encUnary) encUnary) encTQCMAPP
        (fun p : (TQCMAPPInst × ℕ) × ℕ =>
          (fun sb => mkInst p.1.1 p.1.2 p.2 sb) <$>
            BitString.sampleList (p.2 * p.1.1.2.1 + p.2)) :=
      IsPPTOn.of_seeded
        (computableInPolyTime_mul_add
          (ComputableInPolyTime.snd (encPair encTQCMAPP encUnary) encUnary)
          (hl_I.comp ((ComputableInPolyTime.fst encTQCMAPP encUnary).comp
            (ComputableInPolyTime.fst (encPair encTQCMAPP encUnary) encUnary)))) hmk_pt
    have hinner : IsPPTOn (encPair encTQCMAPP encUnary) encTQCMAPP
        (fun p : TQCMAPPInst × ℕ => do
          let k ← ProbComp.sampleDyadicIndex (p.1.2.1 + 2)
          let seedBits ← BitString.sampleList (k * p.1.2.1 + k)
          return mkInst p.1 p.2 k seedBits) := by
      simpa only [bind_pure_comp] using hk.bind_with hstep
    simpa only [R] using hj.bind_with hinner
  have hmk_valid (I : TQCMAPPInst) (hV : I.Valid) (j k : ℕ) (hj : j ≤ I.2.1)
      (seedBits : List Bool) :
      (mkInst I j k seedBits).Valid := by
    dsimp only [mkInst, TQCMAPPInst.Valid]
    set w := I.1; set l := I.2.1; set gs := I.2.2.1; set a₁ := I.2.2.2.1
    set a₂ := I.2.2.2.2.1; set q := I.2.2.2.2.2
    set m₁ := 2 * (l + 3) * q ^ 2; set τ₁ := (l + 3) * q * (a₁ + a₂)
    set w₁ := Amplify.width w m₁ τ₁
    have hw₁_pos : 0 < w₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) Amplify.base_lt_width
    have hlw₁ : l ≤ w₁ := by
      have : w ≤ Amplify.base w m₁ := Amplify.le_base
      have : Amplify.base w m₁ < w₁ := Amplify.base_lt_width
      have := hV.2.1; omega
    refine ⟨by omega, by omega, fun g hg => ?_, by omega, by omega, by omega⟩
    unfold restrictHashCodes at hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact (isClassical_fixedHashCodes hlw₁ (by omega) g hg).2
        · have hwf1 : GateCode.WellFormed w₁ g := by
            unfold Amplify.codes at hg
            rcases List.mem_append.mp hg with hg | hg
            · exact (Amplify.isClassical_copyCodes hV.2.1 hV.1 g hg).2
            rcases List.mem_append.mp hg with hg | hg
            · obtain ⟨s, hs, hg⟩ := List.mem_flatMap.mp hg
              obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
              exact (hV.2.2.1 g' hg').shift (Amplify.block_le_width (List.mem_range.mp hs))
            · exact (Amplify.isClassical_counter_swap hV.1 g hg).2
          simpa only [GateCode.shift_zero] using hwf1.shift (o := 0) (by omega)
      · obtain rfl := List.mem_singleton.mp hg
        refine ⟨by simp, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            not_false_eq_true, and_true]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
    · exact (GateCode.isClassical_swapCodes (by omega) (by omega) g hg).2
  have hmk_prob (I : TQCMAPPInst) (hV : I.Valid) (j k : ℕ) (seedBits : List Bool)
      (y : Fin I.2.1 → Bool) :
      Cslib.Quantum.acceptProb (mkInst I j k seedBits).1 (mkInst I j k seedBits).2.2.1
          (List.ofFn y) =
        if LinearHash.affineHash (seedOfBits I.2.1 k seedBits) y = 0 then
          binomTail (2 * (I.2.1 + 3) * I.2.2.2.2.2 ^ 2)
            ((I.2.1 + 3) * I.2.2.2.2.2 * (I.2.2.2.1 + I.2.2.2.2.1))
            (Cslib.Quantum.acceptProb I.1 I.2.2.1 (List.ofFn y))
        else 0 := by
    dsimp only [mkInst]
    let w := I.1; let l := I.2.1; let gs := I.2.2.1; let a₁ := I.2.2.2.1
    let a₂ := I.2.2.2.2.1; let q := I.2.2.2.2.2
    let m₁ := 2 * (l + 3) * q ^ 2; let τ₁ := (l + 3) * q * (a₁ + a₂)
    let w₁ := Amplify.width w m₁ τ₁
    let gs₁ := Amplify.codes l w m₁ τ₁ gs
    have hw₁_pos : 0 < w₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) Amplify.base_lt_width
    have hlw₁ : l ≤ w₁ := by
      have : w ≤ Amplify.base w m₁ := Amplify.le_base
      have : Amplify.base w m₁ < w₁ := Amplify.base_lt_width
      have := hV.2.1; omega
    have hwf₁ : ∀ g ∈ gs₁, GateCode.WellFormed w₁ g := fun g hg => by
      dsimp only [gs₁] at hg
      unfold Amplify.codes at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact (Amplify.isClassical_copyCodes hV.2.1 hV.1 g hg).2
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨s, hs, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact (hV.2.2.1 g' hg').shift (Amplify.block_le_width (List.mem_range.mp hs))
      · exact (Amplify.isClassical_counter_swap hV.1 g hg).2
    change Cslib.Quantum.acceptProb (w₁ + 2 * k + 2)
      (restrictHashCodes w₁ l k seedBits gs₁) (List.ofFn y) = _
    rw [acceptProb_restrictHashCodes hw₁_pos hlw₁ hwf₁ y,
      acceptProb_threshold_codes hV.1 hV.2.1 hV.2.2.1 (List.ofFn y) (by simp)]
    rfl
  let pPoly : Polynomial ℕ := Polynomial.C 96 * (Polynomial.X + Polynomial.C 3) ^ 2
  refine polyRPReducible_iff.mpr ⟨pPoly, R, fun n => by
    simp only [pPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]; positivity, hR_ppt,
    fun I hI J hJ => ?_, fun I hI => ?_⟩
  · -- Soundness on `I ∈ TQCMAPP.no`
    obtain ⟨hV, hno⟩ := hI
    simp only [R] at hJ
    supp_cases hJ with ⟨j, hj, hJ⟩
    obtain ⟨k, _, seedBits, _, rfl⟩ := hJ
    have hj_le : j ≤ I.2.1 := by
      rw [ProbComp.eval_sampleBoundedIndex] at hj
      simp only [PMF.mem_support_map_iff] at hj
      obtain ⟨idx, _, rfl⟩ := hj
      exact Nat.min_le_left _ _
    refine ⟨hmk_valid I hV j k hj_le seedBits, fun y => ?_⟩
    rw [hmk_prob I hV j k seedBits y]
    split_ifs
    · have hbin := binomTail_le_of_le_div (K := I.2.1 + 3) (q := I.2.2.2.2.2)
        (a₁ := I.2.2.2.1) (a₂ := I.2.2.2.2.1) (by omega) hV.2.2.2.2.1 hV.2.2.2.1
        (measureProb_nonneg _ _)
        ((measureProb_le_measureProb_univ _ _).trans_eq (by
          rw [measureProb_univ, Circuit.norm_run, one_pow])) (hno y)
      have hle : (2 * ((I.2.1 + 3 : ℕ) : ℝ))⁻¹ ≤
          ((j + 1 : ℕ) : ℝ) / ((I.2.1 + 3 : ℕ) : ℝ) := by
        have h1 : (2 * ((I.2.1 + 3 : ℕ) : ℝ))⁻¹ ≤ ((I.2.1 + 3 : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        have h2 : ((I.2.1 + 3 : ℕ) : ℝ)⁻¹ ≤ ((j + 1 : ℕ) : ℝ) / ((I.2.1 + 3 : ℕ) : ℝ) := by
          rw [inv_eq_one_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos j) (by positivity)
        exact h1.trans h2
      exact hbin.trans hle
    · positivity
  · -- Completeness on `I ∈ TQCMAPP.yes`
    obtain ⟨hV, y₀, hy₀⟩ := hI
    let l := I.2.1
    let fAmp : (Fin l → Bool) → ℝ := fun y =>
      binomTail (2 * (l + 3) * I.2.2.2.2.2 ^ 2)
        ((l + 3) * I.2.2.2.2.2 * (I.2.2.2.1 + I.2.2.2.2.1))
        (Cslib.Quantum.acceptProb I.1 I.2.2.1 (List.ofFn y))
    have hy₀_amp : 1 - ((l + 3 : ℕ) : ℝ)⁻¹ ≤ fAmp y₀ := by
      have hbin := one_sub_le_binomTail_of_div_le (K := l + 3) (q := I.2.2.2.2.2)
        (a₁ := I.2.2.2.1) (a₂ := I.2.2.2.2.1) (by omega) hV.2.2.2.2.1 hV.2.2.2.1
        (measureProb_nonneg _ _)
        ((measureProb_le_measureProb_univ _ _).trans_eq (by
          rw [measureProb_univ, Circuit.norm_run, one_pow])) hy₀
      have hinv : (2 * ((l + 3 : ℕ) : ℝ))⁻¹ ≤ ((l + 3 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have hle : 1 - ((l + 3 : ℕ) : ℝ)⁻¹ ≤ 1 - (2 * ((l + 3 : ℕ) : ℝ))⁻¹ := by linarith
      exact hle.trans hbin
    obtain ⟨j₀, hj₀⟩ := exists_lightweight_gap_uniform l fAmp ⟨y₀, mem_witnessYes_iff.mpr hy₀_amp⟩
    set p₁ : ℝ := ((j₀.val + 1 : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)
    set p₂ : ℝ := ((j₀.val + 2 : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)
    have hlw : IsLightweightGap fAmp p₁ p₂ := by
      simpa only [p₁, p₂, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hj₀
    set S₁ := witnessYes fAmp p₂
    set S₂ := witnessGap fAmp p₁ p₂
    set S := S₁ ∪ S₂
    have hSne : S.Nonempty := hlw.1.mono Finset.subset_union_left
    let k₀ : ℕ := Nat.log 2 S.card + 2
    have hS_le : S.card ≤ 2 ^ l := (Finset.card_le_univ S).trans_eq (by simp)
    have hk₀_le : k₀ ≤ l + 2 := by
      have hlog : Nat.log 2 S.card ≤ l :=
        (Nat.log_mono_right hS_le).trans_eq (Nat.log_pow (by norm_num) l)
      omega
    have hk₀_lt : k₀ < dyadicSize (l + 2) := lt_of_le_of_lt hk₀_le (lt_dyadicSize (l + 2))
    have hcard_lo : 2 ^ k₀ ≤ 4 * S.card := by
      have := Nat.pow_log_le_self 2 hSne.card_pos.ne'
      have : 2 ^ k₀ = 4 * 2 ^ Nat.log 2 S.card := by simp [k₀, pow_add]; ring
      omega
    have hcard_hi : 2 * S.card ≤ 2 ^ k₀ := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) S.card
      have : 2 ^ k₀ = 2 * 2 ^ (Nat.log 2 S.card + 1) := by simp [k₀, pow_add]; ring
      omega
    have hinner_seed :
        (1 / 24 : ℝ) ≤
          ((ProbComp.eval (BitString.sampleList (k₀ * l + k₀))).toOuterMeasure
            ((fun seedBits => mkInst I j₀.val k₀ seedBits) ⁻¹' UQCMAPP.yes)).toReal := by
      let goodSeed : ((Fin k₀ → BitString l) × BitString k₀) → Prop := fun s =>
        #{y ∈ S₁ | LinearHash.affineHash s y = 0} = 1 ∧
        #{y ∈ S₂ | LinearHash.affineHash s y = 0} = 0
      have hsub : {seedBits | goodSeed (seedOfBits l k₀ seedBits)} ⊆
          (fun seedBits => mkInst I j₀.val k₀ seedBits) ⁻¹' UQCMAPP.yes := by
        intro seedBits ⟨h1, h0⟩
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
        have hy_mem : y ∈ Finset.filter (fun y =>
            LinearHash.affineHash (seedOfBits l k₀ seedBits) y = 0) S₁ := by
          rw [hy]; exact Finset.mem_singleton_self y
        rw [Finset.mem_filter] at hy_mem
        refine ⟨hmk_valid I hV j₀.val k₀ (Nat.le_of_lt_succ j₀.isLt) seedBits, y, ?_,
          fun y' hy' => ?_⟩
        · rw [hmk_prob I hV j₀.val k₀ seedBits y, ite_eq_left hy_mem.2]
          simpa [mkInst, p₂] using mem_witnessYes_iff.mp hy_mem.1
        · rw [hmk_prob I hV j₀.val k₀ seedBits y']
          split_ifs with h0'
          · by_contra hgt
            push Not at hgt
            by_cases hge : p₂ ≤ fAmp y'
            · have hm1 : y' ∈ Finset.filter (fun z =>
                  LinearHash.affineHash (seedOfBits l k₀ seedBits) z = 0) S₁ :=
                Finset.mem_filter.mpr ⟨mem_witnessYes_iff.mpr hge, h0'⟩
              rw [hy, Finset.mem_singleton] at hm1; exact hy' hm1
            · push Not at hge
              have hm2 : y' ∈ Finset.filter (fun z =>
                  LinearHash.affineHash (seedOfBits l k₀ seedBits) z = 0) S₂ :=
                Finset.mem_filter.mpr ⟨mem_witnessGap_iff.mpr
                  ⟨by simpa [mkInst, p₁] using hgt, hge⟩, h0'⟩
              have hpos : 0 < #{z ∈ S₂ | LinearHash.affineHash (seedOfBits l k₀ seedBits) z = 0} :=
                Finset.card_pos.mpr ⟨y', hm2⟩
              omega
          · positivity
      have hne_top_seed :
          (ProbComp.eval (BitString.sampleList (k₀ * l + k₀))).toOuterMeasure
            ((fun seedBits => mkInst I j₀.val k₀ seedBits) ⁻¹' UQCMAPP.yes) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [PMF.toOuterMeasure_apply]
          exact (tsum_le_tsum (Set.indicator_le_self _ _)).trans_eq (PMF.tsum_coe _))
      have hmono :
          ((ProbComp.eval (BitString.sampleList (k₀ * l + k₀))).toOuterMeasure
            {seedBits | goodSeed (seedOfBits l k₀ seedBits)}).toReal ≤
          ((ProbComp.eval (BitString.sampleList (k₀ * l + k₀))).toOuterMeasure
            ((fun seedBits => mkInst I j₀.val k₀ seedBits) ⁻¹' UQCMAPP.yes)).toReal :=
        ENNReal.toReal_mono hne_top_seed (MeasureTheory.OuterMeasure.mono _ hsub)
      refine le_trans ?_ hmono
      rw [toOuterMeasure_sampleList_seedOfBits l k₀ goodSeed]
      have hcardY : Fintype.card (BitString k₀) = 2 ^ k₀ := by simp [BitString]
      have hdisj : Disjoint S₁ S₂ := disjoint_witnessYes_witnessGap fAmp p₁ p₂
      have hScard : S.card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
      exact alternative_valiant_vazirani_lightweight_gap
        (LinearHash.isPairwiseIndependentHash_affineHash k₀ l) hdisj 0 hlw.1 hlw.2
        (hScard ▸ hcardY.symm ▸ hcard_lo) (hScard ▸ hcardY.symm ▸ hcard_hi)
    have hk₀_prob : ((dyadicSize (l + 2) : ℝ))⁻¹ ≤
        ((ProbComp.eval (ProbComp.sampleDyadicIndex (l + 2))).toOuterMeasure {k₀}).toReal := by
      rw [ProbComp.eval_sampleDyadicIndex, PMF.toOuterMeasure_map_apply]
      have hpre : Fin.val ⁻¹' ({k₀} : Set ℕ) = {⟨k₀, hk₀_lt⟩} := by ext x; simp [Fin.ext_iff]
      rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hbind_k := PMF.toOuterMeasure_bind_ge_mul
      (ProbComp.eval (ProbComp.sampleDyadicIndex (l + 2)))
      (fun k => ProbComp.eval (do
        let seedBits ← BitString.sampleList (k * l + k)
        return mkInst I j₀.val k seedBits))
      {k₀} UQCMAPP.yes (s₂ := (1 / 24 : ℝ)) (by norm_num) hk₀_prob
      (fun k _ hk => by
        have hk' := Set.mem_singleton_iff.mp hk; subst hk'
        simpa [ProbComp.eval_bind, ProbComp.eval_pure, PMF.toOuterMeasure_map_apply] using
          hinner_seed)
    rw [← ProbComp.eval_bind] at hbind_k
    have hj₀_lt : j₀.val < dyadicSize l :=
      lt_of_le_of_lt (Nat.le_of_lt_succ j₀.isLt) (lt_dyadicSize l)
    have hj₀_prob : ((dyadicSize l : ℝ))⁻¹ ≤
        ((ProbComp.eval (ProbComp.sampleBoundedIndex l)).toOuterMeasure {j₀.val}).toReal := by
      rw [ProbComp.eval_sampleBoundedIndex, PMF.toOuterMeasure_map_apply]
      have hsub : ({⟨j₀.val, hj₀_lt⟩} : Set (Fin (dyadicSize l))) ⊆
          (fun idx : Fin (dyadicSize l) => min l idx.val) ⁻¹' {j₀.val} := by
        intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        simp [Nat.min_eq_right (Nat.le_of_lt_succ j₀.isLt)]
      have hne_top_j :
          (PMF.uniformOfFintype (Fin (dyadicSize l))).toOuterMeasure
            ((fun idx : Fin (dyadicSize l) => min l idx.val) ⁻¹' {j₀.val}) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [PMF.toOuterMeasure_apply]
          exact (tsum_le_tsum (Set.indicator_le_self _ _)).trans_eq (PMF.tsum_coe _))
      have hmono :
          ((PMF.uniformOfFintype (Fin (dyadicSize l))).toOuterMeasure {⟨j₀.val, hj₀_lt⟩}).toReal ≤
          ((PMF.uniformOfFintype (Fin (dyadicSize l))).toOuterMeasure
            ((fun idx : Fin (dyadicSize l) => min l idx.val) ⁻¹' {j₀.val})).toReal :=
        ENNReal.toReal_mono hne_top_j (MeasureTheory.OuterMeasure.mono _ hsub)
      refine le_trans ?_ hmono
      rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hbind_j := PMF.toOuterMeasure_bind_ge_mul
      (ProbComp.eval (ProbComp.sampleBoundedIndex l))
      (fun j => ProbComp.eval (do
        let k ← ProbComp.sampleDyadicIndex (l + 2)
        let seedBits ← BitString.sampleList (k * l + k)
        return mkInst I j k seedBits))
      {j₀.val} UQCMAPP.yes (s₂ := ((dyadicSize (l + 2) : ℝ))⁻¹ * (1 / 24)) (by positivity) hj₀_prob
      (fun j _ hj => by simpa [Set.mem_singleton_iff.mp hj] using hbind_k)
    rw [← ProbComp.eval_bind] at hbind_j
    refine le_trans ?_ hbind_j
    have hlen_le : l ≤ (encTQCMAPP I).length := tqcmapp_fields_le_length I
    have hd1 : (dyadicSize l : ℝ) ≤ 2 * ((encTQCMAPP I).length + 3 : ℝ) := by
      have : dyadicSize l ≤ 2 * ((encTQCMAPP I).length + 3) := by have := dyadicSize_le l; omega
      exact_mod_cast this
    have hd2 : (dyadicSize (l + 2) : ℝ) ≤ 2 * ((encTQCMAPP I).length + 3 : ℝ) := by
      have : dyadicSize (l + 2) ≤ 2 * ((encTQCMAPP I).length + 3) := by
        have := dyadicSize_le (l + 2); omega
      exact_mod_cast this
    have hp_val : ((pPoly.eval (encTQCMAPP I).length : ℕ) : ℝ) =
        96 * ((encTQCMAPP I).length + 3 : ℝ) ^ 2 := by
      simp [pPoly]
    rw [hp_val]
    have hmul_le : (dyadicSize l : ℝ) * (dyadicSize (l + 2) : ℝ) * 24 ≤
        96 * ((encTQCMAPP I).length + 3 : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ dyadicSize l := by positivity
      have : (0 : ℝ) ≤ dyadicSize (l + 2) := by positivity
      nlinarith
    have hpos_d1 : (0 : ℝ) < dyadicSize l := by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_dyadicSize l)
    have hpos_d2 : (0 : ℝ) < dyadicSize (l + 2) := by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_dyadicSize (l + 2))
    rw [show ((dyadicSize l : ℝ))⁻¹ * (((dyadicSize (l + 2) : ℝ))⁻¹ * (1 / 24)) =
        ((dyadicSize l : ℝ) * (dyadicSize (l + 2) : ℝ) * 24)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hmul_le

end AlgTQCMAPP

end Papers.arxiv_0810_4840
