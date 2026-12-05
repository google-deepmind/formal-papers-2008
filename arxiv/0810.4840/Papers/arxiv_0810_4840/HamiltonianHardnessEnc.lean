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

public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_0810_4840.HamiltonianHardnessCompile
public import Papers.arxiv_0810_4840.HamiltonianHardnessSchedule

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Encodings and Polynomial-Time Computability of the 1-D Schedule Compiler

This module defines canonical unary encodings (`encGate1Op`, `encBond2Op`, `encMacroOp`) for the
compiled 1-D macro-gate alphabet and proves polynomial-time computability of the circuit compiler
(`compilePhaseCode`, `compilePhaseCodes`) and shift-schedule generators (`schedWire0`,
`schedBonds`).

## Main definitions

- `Gate1Op.toNat`, `encGate1Op`: unary encoding of single-qubit gate opcodes.
- `Bond2Op.toNat`, `encBond2Op`: unary encoding of two-qubit bond opcodes.
- `MacroOp.toNat`, `encMacroOp`: unary encoding of compiled macro-operations.

## Main results

- `computableInPolyTime_compilePhaseCode`, `computableInPolyTime_compilePhaseCodes`: polytime
  compilation of `PhaseGateCode` lists into `MacroOp` lists.
- `computableInPolyTime_schedWire0`, `computableInPolyTime_schedBonds`: polytime generation of
  the wire-0 gate and bond schedules.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Turing.MultiTapeTM

/-! ### Encodings and Polytime Computability of the Schedule Compiler -/

/-- Unary index of `Gate1Op` (`0..4`). -/
@[expose] def Gate1Op.toNat : Gate1Op → ℕ
  | .id => 0 | .had => 1 | .not => 2 | .tGate => 3 | .tInv => 4

/-- Unary encoding of `Gate1Op`. -/
@[expose] def encGate1Op : Gate1Op ↪ List Bool where
  toFun v := encUnary v.toNat
  inj' a b h := by
    have h' := encUnary.injective h
    cases a <;> cases b <;> simp [Gate1Op.toNat] at h' <;> rfl

/-- Unary index of `Bond2Op` (`0..3`). -/
@[expose] def Bond2Op.toNat : Bond2Op → ℕ
  | .id => 0 | .swap => 1 | .ct => 2 | .ctInv => 3

/-- Unary encoding of `Bond2Op`. -/
@[expose] def encBond2Op : Bond2Op ↪ List Bool where
  toFun u := encUnary u.toNat
  inj' a b h := by
    have h' := encUnary.injective h
    cases a <;> cases b <;> simp [Bond2Op.toNat] at h' <;> rfl

/-- Unary index of `MacroOp` (`0..7`). -/
@[expose] def MacroOp.toNat : MacroOp → ℕ
  | .gate1 v => v.toNat
  | .cyc => 5
  | .ctPair false => 6
  | .ctPair true => 7

/-- Unary encoding of `MacroOp`. -/
@[expose] def encMacroOp : MacroOp ↪ List Bool where
  toFun op := encUnary op.toNat
  inj' a b h := by
    have h' := encUnary.injective h
    rcases a with va | _ | inva <;> rcases b with vb | _ | invb
    · cases va <;> cases vb <;> simp [MacroOp.toNat, Gate1Op.toNat] at h' <;> rfl
    · cases va <;> simp [MacroOp.toNat, Gate1Op.toNat] at h'
    · cases va <;> cases invb <;> simp [MacroOp.toNat, Gate1Op.toNat] at h'
    · cases vb <;> simp [MacroOp.toNat, Gate1Op.toNat] at h'
    · rfl
    · cases invb <;> simp [MacroOp.toNat] at h'
    · cases inva <;> cases vb <;> simp [MacroOp.toNat, Gate1Op.toNat] at h'
    · cases inva <;> simp [MacroOp.toNat] at h'
    · cases inva <;> cases invb <;> simp [MacroOp.toNat] at h' <;> rfl

local instance instFiniteGate1Op : Finite Gate1Op :=
  Finite.of_injective (fun v : Gate1Op => (⟨v.toNat, by cases v <;> decide⟩ : Fin 5))
    fun a b h => by cases a <;> cases b <;> simp [Gate1Op.toNat] at h <;> rfl

local instance instFiniteBond2Op : Finite Bond2Op :=
  Finite.of_injective (fun u : Bond2Op => (⟨u.toNat, by cases u <;> decide⟩ : Fin 4))
    fun a b h => by cases a <;> cases b <;> simp [Bond2Op.toNat] at h <;> rfl

local instance instFiniteMacroOp : Finite MacroOp :=
  Finite.of_injective (fun op : MacroOp => (⟨op.toNat, by
      rcases op with v | _ | inv
      · cases v <;> decide
      · decide
      · cases inv <;> decide⟩ : Fin 8))
    fun a b h => by
      have h' : a.toNat = b.toNat := congrArg Fin.val h
      exact encMacroOp.injective (congrArg encUnary h')

private theorem computableInPolyTime_cycPowOps :
    ComputableInPolyTime cycPowOps encUnary (encList encMacroOp) := by
  have h : cycPowOps = fun r => List.replicate r .cyc := funext cycPowOps_eq
  rw [h]; fun_prop

private theorem computableInPolyTime_cs01Ops :
    ComputableInPolyTime (fun p : ℕ × Bool => cs01Ops p.1 p.2)
      (encPair encUnary encBool) (encList encMacroOp) := by
  simp_rw [cs01Ops_eq]
  have h1 : ComputableInPolyTime (fun p : ℕ × Bool => cycPowOps (p.1 - 1))
      (encPair encUnary encBool) (encList encMacroOp) :=
    computableInPolyTime_cycPowOps.comp (by fun_prop)
  have hhead : ComputableInPolyTime (fun p : ℕ × Bool => [MacroOp.ctPair p.2])
      (encPair encUnary encBool) (encList encMacroOp) :=
    (ComputableInPolyTime.of_finite (f := fun b : Bool => [MacroOp.ctPair b])
      (encIn := encBool) (encOut := encList encMacroOp)).comp (ComputableInPolyTime.snd _ _)
  have htail : ComputableInPolyTime
      (fun p : ℕ × Bool => [MacroOp.gate1 (if p.2 then .tInv else .tGate), MacroOp.cyc])
      (encPair encUnary encBool) (encList encMacroOp) :=
    (ComputableInPolyTime.of_finite
      (f := fun b : Bool => [MacroOp.gate1 (if b then .tInv else .tGate), MacroOp.cyc])
      (encIn := encBool) (encOut := encList encMacroOp)).comp (ComputableInPolyTime.snd _ _)
  exact (ComputableInPolyTime.listAppend encMacroOp).comp
    (((ComputableInPolyTime.listAppend encMacroOp).comp (hhead.prod h1)).prod htail)

private theorem computableInPolyTime_cnot01Ops :
    ComputableInPolyTime cnot01Ops encUnary (encList encMacroOp) := by
  have h : cnot01Ops = fun N => cycPowOps (N - 1) ++ [.gate1 .had, .cyc] ++
      cs01Ops N false ++ cs01Ops N false ++ cycPowOps (N - 1) ++ [.gate1 .had, .cyc] :=
    funext cnot01Ops_eq
  rw [h]
  have h1 := computableInPolyTime_cycPowOps
  have h2 := computableInPolyTime_cs01Ops
  fun_prop

private theorem computableInPolyTime_cnot10Ops :
    ComputableInPolyTime cnot10Ops encUnary (encList encMacroOp) := by
  have h : cnot10Ops = fun N => [.gate1 .had] ++ cs01Ops N false ++ cs01Ops N false ++
      [.gate1 .had] := funext cnot10Ops_eq
  rw [h]
  have h2 := computableInPolyTime_cs01Ops
  fun_prop

private theorem computableInPolyTime_swap01Ops :
    ComputableInPolyTime swap01Ops encUnary (encList encMacroOp) := by
  have h : swap01Ops = fun N => cnot01Ops N ++ cnot10Ops N ++ cnot01Ops N := funext swap01Ops_eq
  rw [h]
  have h1 := computableInPolyTime_cnot01Ops
  have h2 := computableInPolyTime_cnot10Ops
  fun_prop

private theorem computableInPolyTime_cv01Ops :
    ComputableInPolyTime (fun p : ℕ × Bool => cv01Ops p.1 p.2)
      (encPair encUnary encBool) (encList encMacroOp) := by
  simp_rw [cv01Ops_eq]
  have h1 := computableInPolyTime_cycPowOps
  have h2 := computableInPolyTime_cs01Ops
  fun_prop

private theorem computableInPolyTime_toffoli012Ops :
    ComputableInPolyTime toffoli012Ops encUnary (encList encMacroOp) := by
  have h : toffoli012Ops = fun N =>
      let cv12 := cycPowOps (N - 1) ++ cv01Ops N false ++ [.cyc]
      let cvDag12 := cycPowOps (N - 1) ++ cv01Ops N true ++ [.cyc]
      cv12 ++ cnot01Ops N ++ cvDag12 ++ cnot01Ops N ++ swap01Ops N ++ cv12 ++ swap01Ops N :=
    funext toffoli012Ops_eq
  rw [h]
  have h1 := computableInPolyTime_cycPowOps
  have h2 := computableInPolyTime_cv01Ops
  have h3 := computableInPolyTime_cnot01Ops
  have h4 := computableInPolyTime_swap01Ops
  fun_prop

private theorem computableInPolyTime_swapAdjOps :
    ComputableInPolyTime (fun p : ℕ × ℕ => swapAdjOps p.1 p.2)
      (encPair encUnary encUnary) (encList encMacroOp) := by
  simp_rw [swapAdjOps_eq]
  have h1 := computableInPolyTime_cycPowOps
  have h2 := computableInPolyTime_swap01Ops
  fun_prop

private theorem computableInPolyTime_moveDownOps :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => moveDownOps p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) (encList encMacroOp) := by
  simp_rw [moveDownOps_eq]
  have h1 := computableInPolyTime_swapAdjOps
  fun_prop

private theorem computableInPolyTime_unmoveDownOps :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => unmoveDownOps p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) (encList encMacroOp) := by
  simp_rw [unmoveDownOps_eq]
  have h1 := computableInPolyTime_swapAdjOps
  fun_prop

private theorem computableInPolyTime_route1Ops :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List MacroOp => route1Ops p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encMacroOp)) (encList encMacroOp) := by
  simp_rw [route1Ops_eq]
  have h1 := computableInPolyTime_cycPowOps
  fun_prop

private theorem computableInPolyTime_route2Ops :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × List MacroOp => route2Ops p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encMacroOp))
      (encList encMacroOp) := by
  simp_rw [route2Ops_eq]
  have h1 := computableInPolyTime_moveDownOps
  have h2 := computableInPolyTime_unmoveDownOps
  fun_prop

private theorem computableInPolyTime_route3Ops :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × List MacroOp =>
        route3Ops p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encList encMacroOp)) (encList encMacroOp) := by
  simp_rw [route3Ops_eq]
  have h1 := computableInPolyTime_moveDownOps
  have h2 := computableInPolyTime_unmoveDownOps
  fun_prop

private theorem computableInPolyTime_compilePhase_phase :
    ComputableInPolyTime
      (fun p : ℕ × PhaseGateCode =>
        if p.2.2.2.2.length == 0 then
          route1Ops p.1 p.2.2.2.1
            [.gate1 (if p.2.2.1 then .tInv else .tGate),
              .gate1 (if p.2.2.1 then .tInv else .tGate)]
        else if p.2.2.2.2.length == 1 then
          route2Ops p.1 (p.2.2.2.2.headD 0) p.2.2.2.1 (cs01Ops p.1 p.2.2.1)
        else [])
      (encPair encUnary encPhaseGateCode) (encList encMacroOp) := by
  have hN : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.1)
      (encPair encUnary encPhaseGateCode) encUnary := ComputableInPolyTime.fst _ _
  have hc2 : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2)
      (encPair encUnary encPhaseGateCode)
      (encPair encBool (encPair encUnary (encList encUnary))) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hfl : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.1)
      (encPair encUnary encPhaseGateCode) encBool := (ComputableInPolyTime.fst _ _).comp hc2
  have hc3 : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2)
      (encPair encUnary encPhaseGateCode) (encPair encUnary (encList encUnary)) :=
    (ComputableInPolyTime.snd _ _).comp hc2
  have ht : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.1)
      (encPair encUnary encPhaseGateCode) encUnary := (ComputableInPolyTime.fst _ _).comp hc3
  have hcsList : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2)
      (encPair encUnary encPhaseGateCode) (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp hc3
  have hlen : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2.length)
      (encPair encUnary encPhaseGateCode) encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hcsList
  have hhead : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2.headD 0)
      (encPair encUnary encPhaseGateCode) encUnary :=
    (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp hcsList
  have hphList : ComputableInPolyTime
      (fun b : Bool =>
        [MacroOp.gate1 (if b then .tInv else .tGate), MacroOp.gate1 (if b then .tInv else .tGate)])
      encBool (encList encMacroOp) := ComputableInPolyTime.of_finite _
  have hbr1 := computableInPolyTime_route1Ops.comp ((hN.prod ht).prod (hphList.comp hfl))
  have hbr2 := computableInPolyTime_route2Ops.comp
    ((hN.prod (hhead.prod ht)).prod (computableInPolyTime_cs01Ops.comp (hN.prod hfl)))
  have hnil : ComputableInPolyTime (fun _ : ℕ × PhaseGateCode => ([] : List MacroOp))
      (encPair encUnary encPhaseGateCode) (encList encMacroOp) := ComputableInPolyTime.const _
  have hc0 : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2.length == 0)
      (encPair encUnary encPhaseGateCode) encBool := by fun_prop
  have hc1 : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2.length == 1)
      (encPair encUnary encPhaseGateCode) encBool := by fun_prop
  exact ComputableInPolyTime.ite' hc0 hbr1 (ComputableInPolyTime.ite' hc1 hbr2 hnil)

private theorem computableInPolyTime_compilePhase_classical :
    ComputableInPolyTime
      (fun p : ℕ × PhaseGateCode =>
        if p.2.2.1 then
          if p.2.2.2.2.length == 0 then route1Ops p.1 p.2.2.2.1 [.gate1 .had] else []
        else if p.2.2.2.2.length == 0 then
          route1Ops p.1 p.2.2.2.1 [.gate1 .not]
        else if p.2.2.2.2.length == 1 then
          route2Ops p.1 (p.2.2.2.2.headD 0) p.2.2.2.1 (cnot01Ops p.1)
        else if p.2.2.2.2.length == 2 then
          route3Ops p.1 (p.2.2.2.2.headD 0) (p.2.2.2.2.tail.headD 0) p.2.2.2.1 (toffoli012Ops p.1)
        else [])
      (encPair encUnary encPhaseGateCode) (encList encMacroOp) := by
  have hN : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.1)
      (encPair encUnary encPhaseGateCode) encUnary := ComputableInPolyTime.fst _ _
  have hc2 : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2)
      (encPair encUnary encPhaseGateCode)
      (encPair encBool (encPair encUnary (encList encUnary))) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hfl : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.1)
      (encPair encUnary encPhaseGateCode) encBool := (ComputableInPolyTime.fst _ _).comp hc2
  have hc3 : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2)
      (encPair encUnary encPhaseGateCode) (encPair encUnary (encList encUnary)) :=
    (ComputableInPolyTime.snd _ _).comp hc2
  have ht : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.1)
      (encPair encUnary encPhaseGateCode) encUnary := (ComputableInPolyTime.fst _ _).comp hc3
  have hcsList : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2)
      (encPair encUnary encPhaseGateCode) (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp hc3
  have hlen : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2.length)
      (encPair encUnary encPhaseGateCode) encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hcsList
  have hhead : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2.headD 0)
      (encPair encUnary encPhaseGateCode) encUnary :=
    (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp hcsList
  have hhead2 : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2.tail.headD 0)
      (encPair encUnary encPhaseGateCode) encUnary :=
    (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp
      ((ComputableInPolyTime.listTail encUnary).comp hcsList)
  have hbrH := computableInPolyTime_route1Ops.comp
    ((hN.prod ht).prod (ComputableInPolyTime.const ([MacroOp.gate1 .had] : List MacroOp)))
  have hbrN := computableInPolyTime_route1Ops.comp
    ((hN.prod ht).prod (ComputableInPolyTime.const ([MacroOp.gate1 .not] : List MacroOp)))
  have hbrC := computableInPolyTime_route2Ops.comp
    ((hN.prod (hhead.prod ht)).prod (computableInPolyTime_cnot01Ops.comp hN))
  have hbrT := computableInPolyTime_route3Ops.comp
    ((hN.prod (hhead.prod (hhead2.prod ht))).prod (computableInPolyTime_toffoli012Ops.comp hN))
  have hnil : ComputableInPolyTime (fun _ : ℕ × PhaseGateCode => ([] : List MacroOp))
      (encPair encUnary encPhaseGateCode) (encList encMacroOp) := ComputableInPolyTime.const _
  have hc0 : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2.length == 0)
      (encPair encUnary encPhaseGateCode) encBool := by fun_prop
  have hc1 : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2.length == 1)
      (encPair encUnary encPhaseGateCode) encBool := by fun_prop
  have hc2' : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.2.2.2.length == 2)
      (encPair encUnary encPhaseGateCode) encBool := by fun_prop
  exact ComputableInPolyTime.ite' hfl (ComputableInPolyTime.ite' hc0 hbrH hnil)
    (ComputableInPolyTime.ite' hc0 hbrN
      (ComputableInPolyTime.ite' hc1 hbrC (ComputableInPolyTime.ite' hc2' hbrT hnil)))

theorem computableInPolyTime_compilePhaseCode :
    ComputableInPolyTime (fun p : ℕ × PhaseGateCode => compilePhaseCode p.1 p.2)
      (encPair encUnary encPhaseGateCode) (encList encMacroOp) := by
  have hisP : ComputableInPolyTime (fun p : ℕ × PhaseGateCode => p.2.1)
      (encPair encUnary encPhaseGateCode) encBool :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hmain := ComputableInPolyTime.ite' hisP
    computableInPolyTime_compilePhase_phase computableInPolyTime_compilePhase_classical
  exact hmain.of_enc_eq fun p => congrArg (encList encMacroOp) (compilePhaseCode_eq_if p.1 p.2)

theorem computableInPolyTime_compilePhaseCodes :
    ComputableInPolyTime (fun p : ℕ × List PhaseGateCode => compilePhaseCodes p.1 p.2)
      (encPair encUnary (encList encPhaseGateCode)) (encList encMacroOp) := by
  simp_rw [compilePhaseCodes_eq]
  have h1 := computableInPolyTime_cycPowOps
  have h2 := computableInPolyTime_compilePhaseCode
  fun_prop

theorem computableInPolyTime_schedWire0 :
    ComputableInPolyTime (fun p : ℕ × List MacroOp => schedWire0 p.1 p.2)
      (encPair encUnary (encList encMacroOp)) (encList encGate1Op) := by
  simp_rw [schedWire0_eq]
  have htonat : ComputableInPolyTime MacroOp.toNat encMacroOp encUnary :=
    ComputableInPolyTime.of_finite _
  have hop : ComputableInPolyTime (fun p : ℕ × MacroOp => opWire0 p.1 p.2)
      (encPair encUnary encMacroOp) (encList encGate1Op) := by
    have hrew (p : ℕ × MacroOp) :
        opWire0 p.1 p.2 =
          if p.2.toNat == 0 then [.id]
          else if p.2.toNat == 1 then [.had]
          else if p.2.toNat == 2 then [.not]
          else if p.2.toNat == 3 then [.tGate]
          else if p.2.toNat == 4 then [.tInv]
          else if p.2.toNat == 5 then List.replicate (p.1 + 1) .id
          else List.replicate (p.1 - 1) .id ++ [.not, .not] := by
      rcases p with ⟨N, op⟩
      rcases op with v | _ | inv
      · cases v <;> simp [opWire0_gate1, MacroOp.toNat, Gate1Op.toNat]
      · simp [opWire0_cyc, MacroOp.toNat]
      · cases inv <;> simp [opWire0_ctPair, MacroOp.toNat]
    have hmain : ComputableInPolyTime
        (fun p : ℕ × MacroOp =>
          if p.2.toNat == 0 then [.id]
          else if p.2.toNat == 1 then [.had]
          else if p.2.toNat == 2 then [.not]
          else if p.2.toNat == 3 then [.tGate]
          else if p.2.toNat == 4 then [.tInv]
          else if p.2.toNat == 5 then List.replicate (p.1 + 1) .id
          else List.replicate (p.1 - 1) .id ++ [.not, .not])
        (encPair encUnary encMacroOp) (encList encGate1Op) := by fun_prop
    exact hmain.of_enc_eq fun p => congrArg (encList encGate1Op) (hrew p)
  fun_prop

theorem computableInPolyTime_schedBonds :
    ComputableInPolyTime (fun p : ℕ × List MacroOp => schedBonds p.1 p.2)
      (encPair encUnary (encList encMacroOp)) (encList encBond2Op) := by
  simp_rw [schedBonds_eq]
  have htonat : ComputableInPolyTime MacroOp.toNat encMacroOp encUnary :=
    ComputableInPolyTime.of_finite _
  have hop : ComputableInPolyTime (fun p : ℕ × MacroOp => opBonds p.1 p.2)
      (encPair encUnary encMacroOp) (encList encBond2Op) := by
    have hrew (p : ℕ × MacroOp) :
        opBonds p.1 p.2 =
          if p.2.toNat == 5 then .swap :: List.replicate p.1 .id
          else if p.2.toNat == 6 then [.ct, .ctInv] ++ List.replicate (p.1 - 1) .id
          else if p.2.toNat == 7 then [.ctInv, .ct] ++ List.replicate (p.1 - 1) .id
          else [.id] := by
      rcases p with ⟨N, op⟩
      rcases op with v | _ | inv
      · cases v <;> simp [opBonds_gate1, MacroOp.toNat, Gate1Op.toNat]
      · simp [opBonds_cyc, MacroOp.toNat]
      · cases inv <;> simp [opBonds_ctPair_false, opBonds_ctPair_true, MacroOp.toNat]
    have hmain : ComputableInPolyTime
        (fun p : ℕ × MacroOp =>
          if p.2.toNat == 5 then .swap :: List.replicate p.1 .id
          else if p.2.toNat == 6 then [.ct, .ctInv] ++ List.replicate (p.1 - 1) .id
          else if p.2.toNat == 7 then [.ctInv, .ct] ++ List.replicate (p.1 - 1) .id
          else [.id])
        (encPair encUnary encMacroOp) (encList encBond2Op) := by fun_prop
    exact hmain.of_enc_eq fun p => congrArg (encList encBond2Op) (hrew p)
  fun_prop


end Papers.arxiv_0810_4840
