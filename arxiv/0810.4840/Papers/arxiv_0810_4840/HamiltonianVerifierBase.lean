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

public import Papers.arxiv_0810_4840.HamiltonianGadget

import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Hadamard-Test Verifier for 1-D Nearest-Neighbor Local Hamiltonians

This module assembles the uniform phase-gate quantum verifier `hamBaseVerifier` parameterized by
any polynomial-time projection `proj : α → OneDLocalHamInst d` (serving both `OneDULH` and
`OneDPGLH`) and proves its exact acceptance-probability and acceptance-operator identities:

`V.acceptProb (enc a) ψ = (1/2) ‖φ‖² - hamBeta L * Re⟨φ, approxOneDHam L inst φ⟩`
`  + hamBeta L * approxMid L a b * ‖φ‖²`

where `φ = (quditEmbed hd L inst.sites hL).toLinearMap.adjoint ψ` is the valid-qudit projection
of the witness `ψ`.

## Main definitions

- `hamBaseVerifier`: uniform quantum Hadamard-test verifier family for 1-D nearest-neighbor
  Hamiltonians.

## Main results

- `acceptProb_hamBaseVerifier`: exact quadratic-form acceptance probability identity.
- `acceptOp_hamBaseVerifier`: exact acceptance operator identity on the valid-qudit subspace.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### Polynomial-Time Construction of `hamGadgetCodes` -/

section PolyTimeGadget

private theorem computableInPolyTime_addConst {f : ℕ → ℕ} (c : ℕ)
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun L => f L + c) encUnary encUnary :=
  ComputableInPolyTime.unary_add.comp (hf.prod (ComputableInPolyTime.const c))

private theorem computableInPolyTime_mkGateU {γ : Type} {enc : γ ↪ List Bool}
    {ft : γ → ℕ} {fcs : γ → List ℕ}
    (ht : ComputableInPolyTime ft enc encUnary)
    (hcs : ComputableInPolyTime fcs enc (encList encUnary)) :
    ComputableInPolyTime (fun x => ((false, ft x, fcs x) : GateCode)) enc encGateCode :=
  (ComputableInPolyTime.const false).prod (ht.prod hcs)

private theorem computableInPolyTime_wrapPhase {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → List GateCode} (hf : ComputableInPolyTime f enc (encList encGateCode)) :
    ComputableInPolyTime (fun x => (f x).map fun g => ((false, g) : PhaseGateCode))
      enc (encList encPhaseGateCode) :=
  ComputableInPolyTime.mapWithInput hf
    ((ComputableInPolyTime.const false).prod (ComputableInPolyTime.snd enc encGateCode))

private theorem computableInPolyTime_singlePhase {γ : Type} {enc : γ ↪ List Bool}
    (isPhase flag : Bool) {ft : γ → ℕ} (ht : ComputableInPolyTime ft enc encUnary) :
    ComputableInPolyTime
      (fun x => [((isPhase, (flag, ft x, [])) : PhaseGateCode)])
      enc (encList encPhaseGateCode) :=
  ComputableInPolyTime.cons'
    ((ComputableInPolyTime.const isPhase).prod
      ((ComputableInPolyTime.const flag).prod (ht.prod (ComputableInPolyTime.const []))))
    (ComputableInPolyTime.const [])

private theorem computableInPolyTime_list1 {γ : Type} {enc : γ ↪ List Bool}
    {fa : γ → ℕ} (ha : ComputableInPolyTime fa enc encUnary) :
    ComputableInPolyTime (fun x => [fa x]) enc (encList encUnary) :=
  ComputableInPolyTime.cons' ha (ComputableInPolyTime.const [])

private theorem computableInPolyTime_list2 {γ : Type} {enc : γ ↪ List Bool}
    {fa fb : γ → ℕ} (ha : ComputableInPolyTime fa enc encUnary)
    (hb : ComputableInPolyTime fb enc encUnary) :
    ComputableInPolyTime (fun x => [fa x, fb x]) enc (encList encUnary) :=
  ComputableInPolyTime.cons' ha (ComputableInPolyTime.cons' hb (ComputableInPolyTime.const []))

theorem computableInPolyTime_hamGadgetCodes (q : ℕ)
    {fr fc fs fv fD fRe fIm fSh fSg fg : ℕ → ℕ}
    (hr : ComputableInPolyTime fr encUnary encUnary)
    (hc : ComputableInPolyTime fc encUnary encUnary)
    (hs : ComputableInPolyTime fs encUnary encUnary)
    (hv : ComputableInPolyTime fv encUnary encUnary)
    (hD : ComputableInPolyTime fD encUnary encUnary)
    (hRe : ComputableInPolyTime fRe encUnary encUnary)
    (hIm : ComputableInPolyTime fIm encUnary encUnary)
    (hSh : ComputableInPolyTime fSh encUnary encUnary)
    (hSg : ComputableInPolyTime fSg encUnary encUnary)
    (hg : ComputableInPolyTime fg encUnary encUnary) :
    ComputableInPolyTime
      (fun L => hamGadgetCodes q (fr L) (fc L) (fs L) (fv L) (fD L) (fRe L) (fIm L) (fSh L)
        (fSg L) (fg L))
      encUnary (encList encPhaseGateCode) := by
  have hg1 := computableInPolyTime_addConst 1 hg
  have hg2 := computableInPolyTime_addConst 2 hg
  have hg3 := computableInPolyTime_addConst 3 hg
  have hg4 := computableInPolyTime_addConst 4 hg
  have hg5 := computableInPolyTime_addConst 5 hg
  have hg6 := computableInPolyTime_addConst 6 hg
  have hg7 := computableInPolyTime_addConst 7 hg
  have hg8 := computableInPolyTime_addConst 8 hg
  have hg9 := computableInPolyTime_addConst 9 hg
  have hg10 := computableInPolyTime_addConst 10 hg
  have hnil : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ)) encUnary (encList encUnary) :=
    ComputableInPolyTime.const []
  have hnilG : ComputableInPolyTime (fun _ : ℕ => ([] : List GateCode))
      encUnary (encList encGateCode) := ComputableInPolyTime.const []
  -- Stage G1
  have hor1 : ComputableInPolyTime
      (fun L => [((false, fg L + 2, [fRe L]) : GateCode), (false, fg L + 2, [fIm L]),
        (false, fg L + 2, [fRe L, fIm L])]) encUnary (encList encGateCode) :=
    ComputableInPolyTime.cons' (computableInPolyTime_mkGateU hg2 (computableInPolyTime_list1 hRe))
      (ComputableInPolyTime.cons'
        (computableInPolyTime_mkGateU hg2 (computableInPolyTime_list1 hIm))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkGateU hg2 (computableInPolyTime_list2 hRe hIm)) hnilG))
  have hor2 : ComputableInPolyTime
      (fun L => [((false, fg L + 3, [fg L + 6]) : GateCode), (false, fg L + 3, [fg L + 7]),
        (false, fg L + 3, [fg L + 6, fg L + 7])]) encUnary (encList encGateCode) :=
    ComputableInPolyTime.cons' (computableInPolyTime_mkGateU hg3 (computableInPolyTime_list1 hg6))
      (ComputableInPolyTime.cons'
        (computableInPolyTime_mkGateU hg3 (computableInPolyTime_list1 hg7))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkGateU hg3 (computableInPolyTime_list2 hg6 hg7)) hnilG))
  have heqR6 := computableInPolyTime_eqVecCodes (2 * q) hs hr hg10 hg6
  have heqC7 := computableInPolyTime_eqVecCodes (2 * q) hs hc hg10 hg7
  have hG1 : ComputableInPolyTime
      (fun L => (hamG1SetupCodes q (fr L) (fc L) (fs L) (fRe L) (fIm L) (fg L + 2) (fg L + 3)
        (fg L + 6) (fg L + 7) (fg L + 10)).map fun g => (false, g))
      encUnary (encList encPhaseGateCode) :=
    computableInPolyTime_wrapPhase <|
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend'
              (ComputableInPolyTime.listAppend' hor1 heqR6) heqC7) hor2) heqC7) heqR6).of_enc_eq
        fun _ => rfl
  -- Stage G2: H(gBase)
  have hH0 := computableInPolyTime_singlePhase false true hg
  -- Stage G3
  have heqC6 := computableInPolyTime_eqVecCodes (2 * q) hs hc hg10 hg6
  have hpPre : ComputableInPolyTime
      (fun L => (eqVecCodes (2 * q) (fs L) (fc L) (fg L + 10) (fg L + 6) ++
        [(false, fg L + 7, [fg L, fIm L]), (false, fg L + 5, [fg L + 7, fg L + 6])]).map
          fun g => (false, g)) encUnary (encList encPhaseGateCode) :=
    computableInPolyTime_wrapPhase <| ComputableInPolyTime.listAppend' heqC6
      (ComputableInPolyTime.cons'
        (computableInPolyTime_mkGateU hg7 (computableInPolyTime_list2 hg hIm))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkGateU hg5 (computableInPolyTime_list2 hg7 hg6)) hnilG))
  have hpMid : ComputableInPolyTime
      (fun L => ([(false, fg L + 5, [fg L + 7, fg L + 6])] ++
        eqVecCodes (2 * q) (fs L) (fc L) (fg L + 10) (fg L + 6) ++
        [(false, fg L + 5, [fg L + 7, fg L + 3])]).map fun g => (false, g))
      encUnary (encList encPhaseGateCode) :=
    computableInPolyTime_wrapPhase <| ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkGateU hg5 (computableInPolyTime_list2 hg7 hg6)) hnilG) heqC6)
      (ComputableInPolyTime.cons'
        (computableInPolyTime_mkGateU hg5 (computableInPolyTime_list2 hg7 hg3)) hnilG)
  have hpPost : ComputableInPolyTime
      (fun L => ([((false, fg L + 5, [fg L + 7, fg L + 3]) : GateCode),
        (false, fg L + 7, [fg L, fIm L])]).map fun g => (false, g))
      encUnary (encList encPhaseGateCode) :=
    computableInPolyTime_wrapPhase <|
      ComputableInPolyTime.cons'
        (computableInPolyTime_mkGateU hg5 (computableInPolyTime_list2 hg7 hg3))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkGateU hg7 (computableInPolyTime_list2 hg hIm)) hnilG)
  have hS1 := computableInPolyTime_singlePhase true false hg5
  have hS2 : ComputableInPolyTime
      (fun L => [((true, (false, fg L + 5, [])) : PhaseGateCode), (true, (false, fg L + 5, []))])
      encUnary (encList encPhaseGateCode) :=
    (ComputableInPolyTime.listAppend' hS1 hS1).of_enc_eq fun _ => rfl
  have hSinv := computableInPolyTime_singlePhase true true hg5
  have hSwap : ComputableInPolyTime
      (fun L => (hamG3SwapCodes q (fr L) (fc L) (fs L) (fg L) (fg L + 2) (fg L + 3) (fg L + 4)
        (fg L + 6) (fg L + 7)).map fun g => (false, g))
      encUnary (encList encPhaseGateCode) := by
    have hsw1 : ComputableInPolyTime
        (fun L => [((false, fg L + 6, [fg L + 2, fg L + 3]) : GateCode),
          (false, fg L + 4, [fg L, fg L + 6])]) encUnary (encList encGateCode) :=
      ComputableInPolyTime.cons'
        (computableInPolyTime_mkGateU hg6 (computableInPolyTime_list2 hg2 hg3))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkGateU hg4 (computableInPolyTime_list2 hg hg6)) hnilG)
    have hsw3 : ComputableInPolyTime
        (fun L => [((false, fg L + 4, [fg L, fg L + 6]) : GateCode),
          (false, fg L + 6, [fg L + 2, fg L + 3])]) encUnary (encList encGateCode) :=
      ComputableInPolyTime.cons'
        (computableInPolyTime_mkGateU hg4 (computableInPolyTime_list2 hg hg6))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkGateU hg6 (computableInPolyTime_list2 hg2 hg3)) hnilG)
    have hsw2 : ComputableInPolyTime
        (fun L => (List.range (2 * q)).flatMap fun b =>
          [((false, fg L + 7, [fr L + b]) : GateCode), (false, fg L + 7, [fc L + b]),
           (false, fs L + b, [fg L + 4, fg L + 7]), (false, fg L + 7, [fc L + b]),
           (false, fg L + 7, [fr L + b])]) encUnary (encList encGateCode) := by
      have hp1 := ComputableInPolyTime.fst encUnary encUnary
      have hp2 := ComputableInPolyTime.snd encUnary encUnary
      have hrb := ComputableInPolyTime.unary_add.comp ((hr.comp hp1).prod hp2)
      have hcb := ComputableInPolyTime.unary_add.comp ((hc.comp hp1).prod hp2)
      have hsb := ComputableInPolyTime.unary_add.comp ((hs.comp hp1).prod hp2)
      have hg4' := hg4.comp hp1
      have hg7' := hg7.comp hp1
      have ha := computableInPolyTime_mkGateU hg7' (computableInPolyTime_list1 hrb)
      have hb := computableInPolyTime_mkGateU hg7' (computableInPolyTime_list1 hcb)
      have hm := computableInPolyTime_mkGateU hsb (computableInPolyTime_list2 hg4' hg7')
      exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.const (List.range (2 * q)))
        (ComputableInPolyTime.cons' ha (ComputableInPolyTime.cons' hb
          (ComputableInPolyTime.cons' hm (ComputableInPolyTime.cons' hb
            (ComputableInPolyTime.cons' ha (ComputableInPolyTime.const []))))))
    exact computableInPolyTime_wrapPhase <|
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hsw1 hsw2) hsw3).of_enc_eq fun _ => rfl
  have hG3 : ComputableInPolyTime
      (fun L => hamG3PhaseCodes q (fr L) (fc L) (fs L) (fIm L) (fg L) (fg L + 2) (fg L + 3)
        (fg L + 4) (fg L + 5) (fg L + 6) (fg L + 7) (fg L + 10))
      encUnary (encList encPhaseGateCode) :=
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend' hpPre hS2) hpMid) hSinv) hpPost) hSwap).of_enc_eq
      fun _ => rfl
  -- Stage G4: H(gBase), H(gBase + 1)
  have hH01 : ComputableInPolyTime
      (fun L => [((false, (true, fg L, [])) : PhaseGateCode), (false, (true, fg L + 1, []))])
      encUnary (encList encPhaseGateCode) :=
    (ComputableInPolyTime.listAppend' hH0
      (computableInPolyTime_singlePhase false true hg1)).of_enc_eq fun _ => rfl
  -- Stage G5 + swapCodes (gBase + 9)
  have heqR5 := computableInPolyTime_eqVecCodes (2 * q) hs hr hg10 hg5
  have hraw : ComputableInPolyTime
      (fun L => rawAnsCodes (fv L) (fD L) (fg L + 2) (fSh L) (fSg L) (fg L + 5) (fg L + 3)
        (fg L) (fg L + 1) (fg L + 6) (fg L + 7) (fg L + 8) (fg L + 9))
      encUnary (encList encGateCode) :=
    (ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU hg6 (computableInPolyTime_list2 hD hg5)) <|
     ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU hg6 (computableInPolyTime_list2 hg2 hg3)) <|
     ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU hg6 (computableInPolyTime_list1 hSh)) <|
     ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU hg7 (computableInPolyTime_list1 hg1)) <|
     ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU hg7 (computableInPolyTime_list1 hSg)) <|
     ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU hg7 hnil) <|
     ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU hg7 (computableInPolyTime_list2 hg2 hg)) <|
     ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU hg8 (computableInPolyTime_list1 hg1)) <|
     ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU hg8 (computableInPolyTime_list2 hg6 hg7)) <|
     ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU hg9 (computableInPolyTime_list2 hv hg8)) hnilG).of_enc_eq
      fun _ => rfl
  have hswap0 : ComputableInPolyTime (fun L => GateCode.swapCodes (fg L + 9))
      encUnary (encList encGateCode) := by
    have h0 : ComputableInPolyTime (fun _ : ℕ => (0 : ℕ)) encUnary encUnary :=
      ComputableInPolyTime.const 0
    exact (ComputableInPolyTime.cons'
      (computableInPolyTime_mkGateU h0 (computableInPolyTime_list1 hg9)) <|
      ComputableInPolyTime.cons'
        (computableInPolyTime_mkGateU hg9 (computableInPolyTime_list1 h0)) <|
      ComputableInPolyTime.cons'
        (computableInPolyTime_mkGateU h0 (computableInPolyTime_list1 hg9)) hnilG).of_enc_eq
      fun _ => rfl
  have hG5 : ComputableInPolyTime
      (fun L => (hamG5PostCodes q (fr L) (fs L) (fv L) (fD L) (fg L + 2) (fSh L) (fSg L)
        (fg L + 5) (fg L + 3) (fg L) (fg L + 1) (fg L + 6) (fg L + 7) (fg L + 8) (fg L + 9)
        (fg L + 10) ++ GateCode.swapCodes (fg L + 9)).map fun g => (false, g))
      encUnary (encList encPhaseGateCode) :=
    computableInPolyTime_wrapPhase <|
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' heqR5 hraw) hswap0).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hG1 hH0) hG3) hH01) hG5).of_enc_eq fun _ => rfl

end PolyTimeGadget

/-! ### Spectator-Wire Orthogonality for Phase-Gate Circuits -/

section SpectatorOrthogonality

/-- Any phase-gate circuit whose non-phase gates never target wires in `Spec` preserves all wires
in `Spec` on every computational basis state. -/
theorem eval_ofPhaseCodes_preserves_spectator {W : ℕ} (Spec : ℕ → Prop)
    (gs : List PhaseGateCode) (hgs : ∀ c ∈ gs, c.1 = true ∨ ¬ Spec c.2.2.1)
    (z Y : Fin W → Bool) (hdiff : ∃ i : Fin W, Spec i.val ∧ Y i ≠ z i) :
    (Circuit.eval (Circuit.ofPhaseCodes W gs) (ket z)).ofLp Y = 0 := by
  induction gs generalizing z with
  | nil =>
    obtain ⟨i, _, hne⟩ := hdiff
    have hYz : Y ≠ z := fun h => hne (congrFun h i)
    simp [Circuit.ofPhaseCodes, ket_apply, hYz]
  | cons c cs ih =>
    have hc : c.1 = true ∨ ¬ Spec c.2.2.1 := hgs c List.mem_cons_self
    have hcs : ∀ g ∈ cs, g.1 = true ∨ ¬ Spec g.2.2.1 :=
      fun g hg => hgs g (List.mem_cons_of_mem _ hg)
    rw [Circuit.ofPhaseCodes, List.filterMap_cons]
    cases hp : PhaseGateCode.toPlacedGate? W c with
    | none => exact ih hcs z hdiff
    | some g =>
      rw [Circuit.eval_cons]
      rcases c with ⟨isP, fl, t, ctrls⟩
      cases isP
      · cases fl
        · have hwf : GateCode.WellFormed W (false, t, ctrls) :=
            GateCode.isSome_toPlacedGate?_iff.mp (by rw [Option.isSome_iff_exists]; exact ⟨g, hp⟩)
          have ht : t < W := hwf.2.2 t List.mem_cons_self
          have hg_eval := GateCode.eval_toPlacedGate_ket hp ht z
          rw [hg_eval]
          refine ih hcs _ ?_
          obtain ⟨i, hiS, hne⟩ := hdiff
          refine ⟨i, hiS, ?_⟩
          have hnt : ¬ Spec t := hc.resolve_left Bool.false_ne_true
          have hine : i ≠ ⟨t, ht⟩ := fun h => hnt (by
            have hval : i.val = t := congrArg Fin.val h
            rwa [← hval])
          rwa [Function.update_of_ne hine]
        · have hwf : GateCode.WellFormed W (true, t, ctrls) :=
            GateCode.isSome_toPlacedGate?_iff.mp (by rw [Option.isSome_iff_exists]; exact ⟨g, hp⟩)
          obtain ⟨ht, rfl⟩ := hwf
          have hg_eval := GateCode.eval_toPlacedGate_hadamard_ket hp ht z
          rw [hg_eval, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          have h0 : (Circuit.eval (Circuit.ofPhaseCodes W cs)
              (ket (Function.update z ⟨t, ht⟩ b))).ofLp Y = 0 := by
            refine ih hcs _ ?_
            obtain ⟨i, hiS, hne⟩ := hdiff
            refine ⟨i, hiS, ?_⟩
            have hnt : ¬ Spec t := hc.resolve_left Bool.false_ne_true
            have hine : i ≠ ⟨t, ht⟩ := fun h => hnt (by
              have hval : i.val = t := congrArg Fin.val h
              rwa [← hval])
            rwa [Function.update_of_ne hine]
          change _ * (Circuit.eval (Circuit.ofPhaseCodes W cs) _).ofLp Y = 0
          rw [h0, mul_zero]
      · have hwf : PhaseGateCode.WellFormed W (true, fl, t, ctrls) :=
          PhaseGateCode.isSome_toPlacedGate?_iff.mp
            (by rw [Option.isSome_iff_exists]; exact ⟨g, hp⟩)
        obtain ⟨k, e, hpe, _⟩ := PhaseGateCode.exists_toPlacedGate?_eq_ctrlPhase hwf
        rw [hp] at hpe
        obtain rfl := Option.some.inj hpe
        rw [PlacedGate.eval_ctrlPhase_ket, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        change _ * (Circuit.eval (Circuit.ofPhaseCodes W cs) (ket z)).ofLp Y = 0
        rw [ih hcs z hdiff, mul_zero]

/-- Spectator-slice additivity of `measureProb` for any phase-gate circuit preserving `Spec`. -/
theorem measureProb_eval_sum_of_spectator {W : ℕ} {κ : Type*} [Fintype κ]
    (Spec : ℕ → Prop) (gs : List PhaseGateCode)
    (hgs : ∀ c ∈ gs, c.1 = true ∨ ¬ Spec c.2.2.1)
    (key : κ → Fin W → Bool)
    (hkey_inj : ∀ k₁ k₂, (∀ i : Fin W, Spec i.val → key k₁ i = key k₂ i) → k₁ = k₂)
    (Ψ : κ → Qubits W)
    (hsupp : ∀ k z, (Ψ k).ofLp z ≠ 0 → ∀ i : Fin W, Spec i.val → z i = key k i)
    (S : Finset (Fin W → Bool)) :
    measureProb (Circuit.eval (Circuit.ofPhaseCodes W gs) (∑ k, Ψ k)) S =
      ∑ k, measureProb (Circuit.eval (Circuit.ofPhaseCodes W gs) (Ψ k)) S := by
  let U := Circuit.eval (Circuit.ofPhaseCodes W gs)
  have hU_supp (k : κ) (Y : Fin W → Bool) (hdiff : ∃ i : Fin W, Spec i.val ∧ Y i ≠ key k i) :
      (U (Ψ k)).ofLp Y = 0 := by
    have hexp : Ψ k = ∑ z : Fin W → Bool, (Ψ k).ofLp z • ket z := by
      ext z'
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ket_apply]
      rw [Finset.sum_eq_single z']
      · simp
      · intro z _ hz; simp [hz.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hexp, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hz : (Ψ k).ofLp z = 0
    · rw [hz, zero_mul]
    · obtain ⟨i, hiS, hne⟩ := hdiff
      have hz_eq := hsupp k z hz i hiS
      have h0 := eval_ofPhaseCodes_preserves_spectator Spec gs hgs z Y ⟨i, hiS, hz_eq.symm ▸ hne⟩
      rw [h0, mul_zero]
  change ∑ Y ∈ S, ‖(U (∑ k, Ψ k)).ofLp Y‖ ^ 2 = ∑ k, ∑ Y ∈ S, ‖(U (Ψ k)).ofLp Y‖ ^ 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hex : ∃ k : κ, ∀ i : Fin W, Spec i.val → Y i = key k i
  · obtain ⟨k₀, hk₀⟩ := hex
    have hother : ∀ k : κ, k ≠ k₀ → (U (Ψ k)).ofLp Y = 0 := fun k hne => by
      apply hU_supp k Y
      by_contra hall
      push Not at hall
      exact hne (hkey_inj k k₀ fun i hi => (hall i hi).symm.trans (hk₀ i hi))
    rw [Finset.sum_eq_single k₀ (fun k _ hne => hother k hne)
        (fun h => (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single k₀ (fun k _ hne => by simp [hother k hne])
        (fun h => (h (Finset.mem_univ _)).elim)]
  · push Not at hex
    have hall0 : ∀ k : κ, (U (Ψ k)).ofLp Y = 0 := fun k => hU_supp k Y (hex k)
    simp [hall0]

/-- Spectator-wire invariance of `hamGadgetCodes` on every wire `p` with `0 < p < sBase`. -/
theorem hamGadgetCodes_preserves_spectator {q rBase cBase sBase vRes ctrlDiag ctrlRe ctrlIm
    ctrlShift ctrlSign gBase : ℕ}
    (hs : sBase + 2 * q ≤ gBase) :
    ∀ c ∈ hamGadgetCodes q rBase cBase sBase vRes ctrlDiag ctrlRe ctrlIm ctrlShift ctrlSign gBase,
      c.1 = true ∨ ¬ (0 < c.2.2.1 ∧ c.2.2.1 < sBase) := by
  intro c hcm
  rw [hamGadgetCodes_eq] at hcm
  have heq_t : ∀ a b w t, t ≥ gBase → w ≥ gBase →
      ∀ g ∈ eqVecCodes (2 * q) a b w t, ¬ (0 < g.2.1 ∧ g.2.1 < sBase) := by
    intro a b w t ht hw g hg
    rw [eqVecCodes_eq, uncomputeBitCodes_eq] at hg
    have hcmp : ∀ g' ∈ ((List.range (2 * q)).flatMap fun i =>
          [((false, w + i, []) : GateCode), (false, w + i, [a + i]), (false, w + i, [b + i])]) ++
        andChainCodes (w + 2 * q) (fun i => w + i) (2 * q), gBase ≤ g'.2.1 := by
      intro g' hg'
      rcases List.mem_append.mp hg' with hg' | hg'
      · obtain ⟨_, _, hg'⟩ := List.mem_flatMap.mp hg'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl <;> dsimp only <;> omega
      · have hlo := (target_mem_andChainCodes hg').1
        change w + 2 * q ≤ g'.2.1 at hlo; omega
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · have := hcmp g hg; omega
      · obtain rfl := List.mem_singleton.mp hg; dsimp only; omega
    · have := hcmp g (List.mem_reverse.mp hg); omega
  rcases List.mem_append.mp hcm with hcm | hcm
  · rcases List.mem_append.mp hcm with hcm | hcm
    · rcases List.mem_append.mp hcm with hcm | hcm
      · rcases List.mem_append.mp hcm with hcm | hcm
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
          right; rw [hamG1SetupCodes_eq] at hg
          rcases List.mem_append.mp hg with hg | hg
          · rcases List.mem_append.mp hg with hg | hg
            · rcases List.mem_append.mp hg with hg | hg
              · rcases List.mem_append.mp hg with hg | hg
                · rcases List.mem_append.mp hg with hg | hg
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl | rfl <;> dsimp only <;> omega
                  · exact heq_t _ _ _ _ (by omega) (by omega) g hg
                · exact heq_t _ _ _ _ (by omega) (by omega) g hg
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl <;> dsimp only <;> omega
            · exact heq_t _ _ _ _ (by omega) (by omega) g hg
          · exact heq_t _ _ _ _ (by omega) (by omega) g hg
        · obtain rfl := List.mem_singleton.mp hcm; right; dsimp only; omega
      · rw [hamG3PhaseCodes_eq] at hcm
        rcases List.mem_append.mp hcm with hcm | hcm
        · rcases List.mem_append.mp hcm with hcm | hcm
          · rcases List.mem_append.mp hcm with hcm | hcm
            · rcases List.mem_append.mp hcm with hcm | hcm
              · rcases List.mem_append.mp hcm with hcm | hcm
                · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
                  right
                  rcases List.mem_append.mp hg with hg | hg
                  · exact heq_t _ _ _ _ (by omega) (by omega) g hg
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl <;> dsimp only <;> omega
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
                  rcases hcm with rfl | rfl <;> left <;> rfl
              · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
                right
                rcases List.mem_append.mp hg with hg | hg
                · rcases List.mem_append.mp hg with hg | hg
                  · obtain rfl := List.mem_singleton.mp hg; dsimp only; omega
                  · exact heq_t _ _ _ _ (by omega) (by omega) g hg
                · obtain rfl := List.mem_singleton.mp hg; dsimp only; omega
            · obtain rfl := List.mem_singleton.mp hcm; left; rfl
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
            right; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> dsimp only <;> omega
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
          right; rw [hamG3SwapCodes_eq] at hg
          rcases List.mem_append.mp hg with hg | hg
          · rcases List.mem_append.mp hg with hg | hg
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> dsimp only <;> omega
            · obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> dsimp only <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcm
      rcases hcm with rfl | rfl <;> right <;> dsimp only <;> omega
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcm
    right
    rcases List.mem_append.mp hg with hg | hg
    · rw [hamG5PostCodes_eq] at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact heq_t _ _ _ _ (by omega) (by omega) g hg
      · rw [rawAnsCodes_eq] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only <;> omega
    · unfold GateCode.swapCodes GateCode.swapWireCodes at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> dsimp only <;> omega

end SpectatorOrthogonality

/-! ### Uniform Verifier Layout and Construction -/

section HamBaseVerifier

/-- Witness qubit count `(L + 1) * quditBits d`. -/
@[expose] def hamWitLen (d L : ℕ) : ℕ := (L + 1) * quditBits d

/-- Start wire of the `hamSeedLen L`-qubit random seed register. -/
@[expose] def hamSeedBase (d L : ℕ) : ℕ := L + hamWitLen d L

/-- Start wire of the `hamNumCtrlBits d L`-qubit classical control register. -/
@[expose] def hamCtrlBase (d L : ℕ) : ℕ := hamSeedBase d L + hamSeedLen L

/-- Validity-check result wire `vRes`. -/
@[expose] def hamVRes (d L : ℕ) : ℕ := hamCtrlBase d L + hamNumCtrlBits d L

/-- Start wire of the `2 * quditBits d`-qubit active-bond scratch register `S`. -/
@[expose] def hamSBase (d L : ℕ) : ℕ := hamVRes d L + 1

/-- Start wire of the Hadamard-test gadget ancillas (`10 + 4 * q + 1` wires). -/
@[expose] def hamGBase (d L : ℕ) : ℕ := hamSBase d L + 2 * quditBits d

/-- Start wire of the shared self-uncomputing reversible workspace. -/
@[expose] def hamWorkBase (d L : ℕ) : ℕ := hamGBase d L + 10 + 4 * quditBits d + 1

/-- Framed input length to the `k`-th oracle circuit `oracleCirc`. -/
@[expose] def hamOracleInLen (L k : ℕ) : ℕ := 2 * L + 2 * hamSeedLen L + 2 + k

/-- Framed input length to the validity-check circuit `validCirc`. -/
@[expose] def hamValidInLen (d L : ℕ) : ℕ := 2 * L + 1 + (L + 1) + (L + 1) * quditBits d

/-- Full phase-gate list of `hamBaseVerifier` at scale `L`, given the classical oracle circuits
`oracleCode k` (`k < hamNumCtrlBits d L`) and validity-check circuit `validCode`. -/
@[expose] def hamBaseGates (d L : ℕ)
    (oracleCode : ℕ → List (Op × List ℕ) × List ℕ)
    (validCode : List (Op × List ℕ) × List ℕ) : List PhaseGateCode :=
  let q := quditBits d
  let B := hamSeedLen L
  let K := hamNumCtrlBits d L
  let seedBase := hamSeedBase d L
  let ctrlBase := hamCtrlBase d L
  let vRes := hamVRes d L
  let sBase := hamSBase d L
  let gBase := hamGBase d L
  let workBase := hamWorkBase d L
  let rBase := ctrlBase + 2 * L + 1
  let cBase := ctrlBase + 2 * L + 1 + 2 * q
  let ctrlDiag := ctrlBase + 2 * L + 1 + 4 * q
  let ctrlRe := ctrlBase + 2 * L + 2 + 4 * q
  let ctrlIm := ctrlBase + 2 * L + 3 + 4 * q
  let ctrlShift := ctrlBase + 2 * L + 4 + 4 * q
  let ctrlSign := ctrlBase + 2 * L + 5 + 4 * q
  ((List.range B).map fun j => (false, (true, seedBase + j, []))) ++
  (((List.range K).flatMap fun k =>
    runOracleBitCodes seedBase workBase L B k (ctrlBase + k) (oracleCode k)).map
      fun g => (false, g)) ++
  ((runValidCheckCodes L (ctrlBase + L) workBase L q vRes validCode).map
    fun g => (false, g)) ++
  ((swapSiteCodes L q ctrlBase L sBase).map fun g => (false, g)) ++
  hamGadgetCodes q rBase cBase sBase vRes ctrlDiag ctrlRe ctrlIm ctrlShift ctrlSign gBase

/-- Explicit formula for `hamWitLen`. -/
theorem hamWitLen_eq (d L : ℕ) : hamWitLen d L = (L + 1) * quditBits d := rfl
/-- Explicit formula for `hamSeedBase`. -/
theorem hamSeedBase_eq (d L : ℕ) : hamSeedBase d L = L + hamWitLen d L := rfl
/-- Explicit formula for `hamCtrlBase`. -/
theorem hamCtrlBase_eq (d L : ℕ) : hamCtrlBase d L = hamSeedBase d L + hamSeedLen L := rfl
/-- Explicit formula for `hamVRes`. -/
theorem hamVRes_eq (d L : ℕ) : hamVRes d L = hamCtrlBase d L + hamNumCtrlBits d L := rfl
/-- Explicit formula for `hamSBase`. -/
theorem hamSBase_eq (d L : ℕ) : hamSBase d L = hamVRes d L + 1 := rfl
/-- Explicit formula for `hamGBase`. -/
theorem hamGBase_eq (d L : ℕ) : hamGBase d L = hamSBase d L + 2 * quditBits d := rfl
/-- Explicit formula for `hamWorkBase`. -/
theorem hamWorkBase_eq (d L : ℕ) : hamWorkBase d L = hamGBase d L + 10 + 4 * quditBits d + 1 := rfl
/-- Explicit stage decomposition of `hamBaseGates`. -/
theorem hamBaseGates_eq (d L : ℕ) (oracleCode : ℕ → List (Op × List ℕ) × List ℕ)
    (validCode : List (Op × List ℕ) × List ℕ) :
    hamBaseGates d L oracleCode validCode =
      ((List.range (hamSeedLen L)).map fun j => (false, (true, hamSeedBase d L + j, []))) ++
      (((List.range (hamNumCtrlBits d L)).flatMap fun k =>
        runOracleBitCodes (hamSeedBase d L) (hamWorkBase d L) L (hamSeedLen L) k
          (hamCtrlBase d L + k) (oracleCode k)).map fun g => (false, g)) ++
      ((runValidCheckCodes L (hamCtrlBase d L + L) (hamWorkBase d L) L (quditBits d)
        (hamVRes d L) validCode).map fun g => (false, g)) ++
      ((swapSiteCodes L (quditBits d) (hamCtrlBase d L) L (hamSBase d L)).map
        fun g => (false, g)) ++
      hamGadgetCodes (quditBits d) (hamCtrlBase d L + 2 * L + 1)
        (hamCtrlBase d L + 2 * L + 1 + 2 * quditBits d) (hamSBase d L) (hamVRes d L)
        (hamCtrlBase d L + 2 * L + 1 + 4 * quditBits d)
        (hamCtrlBase d L + 2 * L + 2 + 4 * quditBits d)
        (hamCtrlBase d L + 2 * L + 3 + 4 * quditBits d)
        (hamCtrlBase d L + 2 * L + 4 + 4 * quditBits d)
        (hamCtrlBase d L + 2 * L + 5 + 4 * quditBits d) (hamGBase d L) := rfl

private theorem computableInPolyTime_hamMBits :
    ComputableInPolyTime hamMBits encUnary encUnary := by
  have h1 : ComputableInPolyTime (fun L : ℕ => 2 * L + 2) encUnary encUnary := by fun_prop
  have h2 := (ComputableInPolyTime.unary_clog_const 2).comp h1
  exact (ComputableInPolyTime.unary_succ.comp h2).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_hamSeedLen :
    ComputableInPolyTime hamSeedLen encUnary encUnary := by
  have hm := computableInPolyTime_hamMBits
  have hp : ComputableInPolyTime hamPrec encUnary encUnary := by
    refine (show ComputableInPolyTime (fun L : ℕ => 2 * L + 8) encUnary encUnary by
      fun_prop).of_enc_eq fun _ => rfl
  have h3m := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hm)
  have h3mp := ComputableInPolyTime.unary_add.comp (h3m.prod hp)
  refine (ComputableInPolyTime.unary_add.comp
    (h3mp.prod (ComputableInPolyTime.const 3))).of_enc_eq fun L => congrArg encUnary ?_
  dsimp only [Function.comp_apply]; rw [hamSeedLen_eq, hamUBits_eq]; ring

/-- Bundle holding the uniform Boolean circuits and polynomial workspace bound backing
`hamBaseVerifier`. -/
structure HamBaseCircData {α : Type} {enc : α ↪ List Bool} {d : ℕ} (hd : 2 ≤ d)
    (proj : α → OneDLocalHamInst d) where
  /-- Uniform Boolean circuit computing each Hamiltonian control bit. -/
  oracleCirc : (n : ℕ) → Circuit signature n 1
  horacle_poly : ComputableInPolyTime (fun n => (oracleCirc n).code) encUnary encCode
  horacle_eval : ∀ a (seed : List Bool) (k : ℕ),
    let xs := encPair enc (encPair encBits encUnary) (a, seed, k)
    (oracleCirc xs.length).eval interpretation (fun i => xs[i]) 0 =
      hamControlBit d hd (((enc a).length, proj a), seed, k)
  /-- Uniform Boolean circuit checking validity of a decoded qudit string. -/
  validCirc : (n : ℕ) → Circuit signature n 1
  hvalid_poly : ComputableInPolyTime (fun n => (validCirc n).code) encUnary encCode
  hvalid_eval : ∀ (L : ℕ) (bits : List Bool),
    let xs := encPair encUnary encBits (L, bits)
    (validCirc xs.length).eval interpretation (fun i => xs[i]) 0 = hamValidCheck d (L, bits)
  /-- Polynomial multiplicative constant bounding `oracleCirc` gate counts. -/
  c_or : ℕ
  /-- Polynomial degree bounding `oracleCirc` gate counts. -/
  d_or : ℕ
  hor_bound : ∀ L k, k < hamNumCtrlBits d L →
    (oracleCirc (hamOracleInLen L k)).code.1.length ≤ c_or * (L + 1) ^ d_or

/-- Construct `HamBaseCircData` for a polytime projection `proj` into `OneDLocalHamInst d`. -/
noncomputable def mkHamBaseCircData {α : Type} {enc : α ↪ List Bool} {d : ℕ} (hd : 2 ≤ d)
    (proj : α → OneDLocalHamInst d)
    (hproj : ComputableInPolyTime proj enc (encOneDLocalHamInst d)) :
    HamBaseCircData (enc := enc) hd proj := by
  have hor := CircuitValue.exists_uniformCircuits
    (computableInPolyTime_hamControlBit_via hd proj hproj)
  have hval := CircuitValue.exists_uniformCircuits (computableInPolyTime_hamValidCheck d)
  let oracleCirc := Classical.choose hor
  have hor_spec := Classical.choose_spec hor
  let validCirc := Classical.choose hval
  have hval_spec := Classical.choose_spec hval
  have hlen_poly : ComputableInPolyTime
      (fun p : ℕ × ℕ => (oracleCirc (hamOracleInLen p.1 p.2)).code.1.length)
      (encPair encUnary encUnary) encUnary := by
    have hp1 := ComputableInPolyTime.fst encUnary encUnary
    have hp2 := ComputableInPolyTime.snd encUnary encUnary
    have h2L := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hp1)
    have h2B := ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod (computableInPolyTime_hamSeedLen.comp hp1))
    have hM : ComputableInPolyTime (fun p : ℕ × ℕ => hamOracleInLen p.1 p.2)
        (encPair encUnary encUnary) encUnary :=
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (h2L.prod h2B)).prod
            (ComputableInPolyTime.const 2))).prod hp2)).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.length_list encGate).comp
      ((ComputableInPolyTime.fst (encList encGate) (encList encNat)).comp (hor_spec.1.comp hM))
  have hcnt_pb : PolynomiallyBounded (hamNumCtrlBits d) := by
    refine ⟨2, Filter.eventually_atTop.mpr ⟨4 * quditBits d + 8, fun L hL => ?_⟩⟩
    rw [hamNumCtrlBits_eq]; nlinarith
  have hbd := ComputableInPolyTime.indexed_polynomial_bound
    (f := fun L k => (oracleCirc (hamOracleInLen L k)).code.1.length) hlen_poly hcnt_pb
  exact
    { oracleCirc := oracleCirc
      horacle_poly := hor_spec.1
      horacle_eval := fun a seed k => hor_spec.2 (a, seed, k)
      validCirc := validCirc
      hvalid_poly := hval_spec.1
      hvalid_eval := fun L bits => hval_spec.2 (L, bits)
      c_or := Classical.choose hbd
      d_or := Classical.choose (Classical.choose_spec hbd)
      hor_bound := Classical.choose_spec (Classical.choose_spec hbd) }

private theorem computableInPolyTime_hamLayout (d : ℕ) :
    ComputableInPolyTime (hamSeedBase d) encUnary encUnary ∧
    ComputableInPolyTime (hamCtrlBase d) encUnary encUnary ∧
    ComputableInPolyTime (hamNumCtrlBits d) encUnary encUnary ∧
    ComputableInPolyTime (hamVRes d) encUnary encUnary ∧
    ComputableInPolyTime (hamSBase d) encUnary encUnary ∧
    ComputableInPolyTime (hamGBase d) encUnary encUnary ∧
    ComputableInPolyTime (hamWorkBase d) encUnary encUnary := by
  let hq := quditBits d
  have hB := computableInPolyTime_hamSeedLen
  have hwit : ComputableInPolyTime (hamWitLen d) encUnary encUnary := by unfold hamWitLen; fun_prop
  have hseed : ComputableInPolyTime (hamSeedBase d) encUnary encUnary :=
    (ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod hwit)).of_enc_eq
      fun _ => rfl
  have hctrl : ComputableInPolyTime (hamCtrlBase d) encUnary encUnary :=
    (ComputableInPolyTime.unary_add.comp (hseed.prod hB)).of_enc_eq fun _ => rfl
  have hK : ComputableInPolyTime (hamNumCtrlBits d) encUnary encUnary := by
    refine (show ComputableInPolyTime (fun L => 2 * L + 4 * quditBits d + 6) encUnary encUnary by
      fun_prop).of_enc_eq fun L => congrArg encUnary (hamNumCtrlBits_eq d L).symm
  have hvRes : ComputableInPolyTime (hamVRes d) encUnary encUnary :=
    (ComputableInPolyTime.unary_add.comp (hctrl.prod hK)).of_enc_eq fun _ => rfl
  have hsBase : ComputableInPolyTime (hamSBase d) encUnary encUnary :=
    (ComputableInPolyTime.unary_succ.comp hvRes).of_enc_eq fun _ => rfl
  have hgBase : ComputableInPolyTime (hamGBase d) encUnary encUnary :=
    (computableInPolyTime_addConst (2 * hq) hsBase).of_enc_eq fun _ => rfl
  have hwork : ComputableInPolyTime (hamWorkBase d) encUnary encUnary :=
    (computableInPolyTime_addConst 1 (computableInPolyTime_addConst (4 * hq)
      (computableInPolyTime_addConst 10 hgBase))).of_enc_eq fun _ => rfl
  exact ⟨hseed, hctrl, hK, hvRes, hsBase, hgBase, hwork⟩

/-- Assemble the base uniform phase verifier family from `HamBaseCircData`. -/
@[expose] noncomputable def hamBaseVerifierOf {α : Type} {enc : α ↪ List Bool} {d : ℕ}
    (hd : 2 ≤ d) (proj : α → OneDLocalHamInst d) (D : HamBaseCircData (enc := enc) hd proj) :
    UniformPhaseVerifierFamily where
  width L :=
    hamWorkBase d L + hamOracleInLen L (hamNumCtrlBits d L) + D.c_or * (L + 1) ^ D.d_or +
      hamValidInLen d L + (D.validCirc (hamValidInLen d L)).code.1.length + 1
  gates L :=
    hamBaseGates d L
      (fun k => (D.oracleCirc (hamOracleInLen L k)).code)
      (D.validCirc (hamValidInLen d L)).code
  witnessLength L := hamWitLen d L
  computableInPolyTime_width := by
    have hB := computableInPolyTime_hamSeedLen
    obtain ⟨_, _, hK, _, _, _, hwork⟩ := computableInPolyTime_hamLayout d
    have hOrIn : ComputableInPolyTime (fun L => hamOracleInLen L (hamNumCtrlBits d L))
        encUnary encUnary := by
      have h2L : ComputableInPolyTime (fun L : ℕ => 2 * L) encUnary encUnary := by fun_prop
      have h2B := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hB)
      exact (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (h2L.prod h2B)).prod
            (ComputableInPolyTime.const 2))).prod hK)).of_enc_eq fun _ => rfl
    have hPoly : ComputableInPolyTime (fun L => D.c_or * (L + 1) ^ D.d_or) encUnary encUnary := by
      fun_prop
    have hValIn : ComputableInPolyTime (hamValidInLen d) encUnary encUnary := by
      unfold hamValidInLen; fun_prop
    have hValLen : ComputableInPolyTime
        (fun L => (D.validCirc (hamValidInLen d L)).code.1.length) encUnary encUnary :=
      (ComputableInPolyTime.length_list encGate).comp
        ((ComputableInPolyTime.fst (encList encGate) (encList encNat)).comp
          (D.hvalid_poly.comp hValIn))
    exact ComputableInPolyTime.unary_succ.comp <|
      ComputableInPolyTime.unary_add.comp <|
        (ComputableInPolyTime.unary_add.comp <|
          (ComputableInPolyTime.unary_add.comp <|
            (ComputableInPolyTime.unary_add.comp (hwork.prod hOrIn)).prod hPoly).prod hValIn).prod
          hValLen
  computableInPolyTime_gates := by
    let hq := quditBits d
    have hB := computableInPolyTime_hamSeedLen
    obtain ⟨hseed, hctrl, hK, hvRes, hsBase, hgBase, hwork⟩ := computableInPolyTime_hamLayout d
    have h2L : ComputableInPolyTime (fun L : ℕ => 2 * L) encUnary encUnary := by fun_prop
    have hctrl2L := ComputableInPolyTime.unary_add.comp (hctrl.prod h2L)
    -- Stage 1: H on seed
    have hS1 : ComputableInPolyTime
        (fun L => (List.range (hamSeedLen L)).map fun j =>
          ((false, (true, hamSeedBase d L + j, [])) : PhaseGateCode))
        encUnary (encList encPhaseGateCode) := by
      have hp1 := ComputableInPolyTime.fst encUnary encUnary
      have hp2 := ComputableInPolyTime.snd encUnary encUnary
      have ht := ComputableInPolyTime.unary_add.comp ((hseed.comp hp1).prod hp2)
      exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hB)
        ((ComputableInPolyTime.const false).prod
          ((ComputableInPolyTime.const true).prod (ht.prod (ComputableInPolyTime.const []))))
    -- Stage 2: Oracle bit loops
    have hS2 : ComputableInPolyTime
        (fun L => ((List.range (hamNumCtrlBits d L)).flatMap fun k =>
          runOracleBitCodes (hamSeedBase d L) (hamWorkBase d L) L (hamSeedLen L) k
            (hamCtrlBase d L + k) (D.oracleCirc (hamOracleInLen L k)).code).map
            fun g => ((false, g) : PhaseGateCode))
        encUnary (encList encPhaseGateCode) := by
      have hp1 := ComputableInPolyTime.fst encUnary encUnary
      have hp2 := ComputableInPolyTime.snd encUnary encUnary
      have hM : ComputableInPolyTime (fun p : ℕ × ℕ => hamOracleInLen p.1 p.2)
          (encPair encUnary encUnary) encUnary :=
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp
            ((ComputableInPolyTime.unary_add.comp
              ((h2L.comp hp1).prod
                (ComputableInPolyTime.unary_mul.comp
                  ((ComputableInPolyTime.const 2).prod (hB.comp hp1))))).prod
              (ComputableInPolyTime.const 2))).prod hp2)).of_enc_eq fun _ => rfl
      have hbody := computableInPolyTime_runOracleBitCodes
        (hS := hseed.comp hp1) (hW := hwork.comp hp1) (hL := hp1) (hB := hB.comp hp1)
        (hk := hp2) (htgt := ComputableInPolyTime.unary_add.comp ((hctrl.comp hp1).prod hp2))
        (hcode := D.horacle_poly.comp hM)
      exact computableInPolyTime_wrapPhase
        (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hK) hbody)
    -- Stage 3: Valid check
    have hS3 : ComputableInPolyTime
        (fun L => (runValidCheckCodes L (hamCtrlBase d L + L) (hamWorkBase d L) L (quditBits d)
          (hamVRes d L) (D.validCirc (hamValidInLen d L)).code).map
          fun g => ((false, g) : PhaseGateCode))
        encUnary (encList encPhaseGateCode) := by
      have hValIn : ComputableInPolyTime (hamValidInLen d) encUnary encUnary := by
        unfold hamValidInLen; fun_prop
      exact computableInPolyTime_wrapPhase <| computableInPolyTime_runValidCheckCodes (quditBits d)
        (hWit := ComputableInPolyTime.id')
        (hAct := ComputableInPolyTime.unary_add.comp (hctrl.prod ComputableInPolyTime.id'))
        (hWork := hwork) (hL := ComputableInPolyTime.id') (hv := hvRes)
        (hcode := D.hvalid_poly.comp hValIn)
    -- Stage 4: swapSiteCodes
    have hS4 : ComputableInPolyTime
        (fun L => (swapSiteCodes L (quditBits d) (hamCtrlBase d L) L (hamSBase d L)).map
          fun g => ((false, g) : PhaseGateCode))
        encUnary (encList encPhaseGateCode) :=
      computableInPolyTime_wrapPhase <| computableInPolyTime_swapSiteCodes (quditBits d)
        ComputableInPolyTime.id' hctrl ComputableInPolyTime.id' hsBase
    -- Stage 5: hamGadgetCodes
    have hS5 := computableInPolyTime_hamGadgetCodes (quditBits d)
      (computableInPolyTime_addConst 1 hctrl2L)
      (computableInPolyTime_addConst (2 * hq) (computableInPolyTime_addConst 1 hctrl2L))
      hsBase hvRes
      (computableInPolyTime_addConst (4 * hq) (computableInPolyTime_addConst 1 hctrl2L))
      (computableInPolyTime_addConst (4 * hq) (computableInPolyTime_addConst 2 hctrl2L))
      (computableInPolyTime_addConst (4 * hq) (computableInPolyTime_addConst 3 hctrl2L))
      (computableInPolyTime_addConst (4 * hq) (computableInPolyTime_addConst 4 hctrl2L))
      (computableInPolyTime_addConst (4 * hq) (computableInPolyTime_addConst 5 hctrl2L))
      hgBase
    exact (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' hS1 hS2) hS3) hS4) hS5).of_enc_eq fun _ => rfl
  computableInPolyTime_witnessLength := by unfold hamWitLen; fun_prop
  le_width L := by
    unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase hamSeedBase hamWitLen; omega
  width_pos L := by omega
  add_witnessLength_le L := by
    unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase hamSeedBase hamWitLen; omega
  wellFormed L c hc := by
    set W := hamWorkBase d L + hamOracleInLen L (hamNumCtrlBits d L) + D.c_or * (L + 1) ^ D.d_or +
      hamValidInLen d L + (D.validCirc (hamValidInLen d L)).code.1.length + 1
    unfold hamBaseGates at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · rcases List.mem_append.mp hc with hc | hc
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
            have hj' := List.mem_range.mp hj
            refine ⟨?_, rfl⟩
            unfold W hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase; omega
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
            obtain ⟨k, hk, hg⟩ := List.mem_flatMap.mp hg
            have hk' := List.mem_range.mp hk
            have hbd := D.hor_bound L k hk'
            exact (isClassical_runOracleBitCodes (W := W)
              (by unfold hamSeedBase; omega)
              (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase; omega)
              (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase; omega)
              (by dsimp only [W]
                  have hlt : 2 * L + 2 * hamSeedLen L + 2 + k ≤
                      hamOracleInLen L (hamNumCtrlBits d L) := by
                    unfold hamOracleInLen; omega
                  have hbd' : (D.oracleCirc (2 * L + 2 * hamSeedLen L + 2 + k)).code.1.length ≤
                      D.c_or * (L + 1) ^ D.d_or := hbd
                  omega) g hg).2
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
          exact (isClassical_runValidCheckCodes (W := W)
            (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase hamSeedBase hamWitLen
                omega)
            (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase
                rw [hamNumCtrlBits_eq]; omega)
            (by unfold hamWorkBase hamGBase hamSBase; omega)
            (by unfold W hamValidInLen; omega) g hg).2
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        exact (isClassical_swapSiteCodes (W := W)
          (by unfold hamCtrlBase hamSeedBase hamWitLen; omega)
          (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
          (by unfold W hamWorkBase hamGBase; omega) g hg).2
    · exact wellFormed_hamGadgetCodes (W := W)
        (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
        (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
        (by unfold hamGBase; omega)
        (by unfold hamSBase; omega)
        (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
        (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
        (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
        (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
        (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
        (by omega)
        (by unfold W hamWorkBase; omega) c hc

/-- **Uniform Hadamard-test quantum verifier** `hamBaseVerifier hd proj hproj` for any instance
type `α` projecting in polynomial time to `OneDLocalHamInst d`. -/
@[expose] noncomputable def hamBaseVerifier {α : Type} {enc : α ↪ List Bool} {d : ℕ} (hd : 2 ≤ d)
    (proj : α → OneDLocalHamInst d)
    (hproj : ComputableInPolyTime proj enc (encOneDLocalHamInst d)) :
    UniformPhaseVerifierFamily :=
  hamBaseVerifierOf hd proj (mkHamBaseCircData hd proj hproj)

theorem witnessLength_hamBaseVerifier {α : Type} {enc : α ↪ List Bool} {d : ℕ} (hd : 2 ≤ d)
    (proj : α → OneDLocalHamInst d)
    (hproj : ComputableInPolyTime proj enc (encOneDLocalHamInst d)) (L : ℕ) :
    (hamBaseVerifier hd proj hproj).witnessLength L = (L + 1) * quditBits d := rfl

end HamBaseVerifier

/-! ### Exact Acceptance Probability and Operator Identity for `hamBaseVerifier` -/

section AcceptanceProof

theorem one_le_encOneDLocalHamInst {d : ℕ} (inst : OneDLocalHamInst d) :
    1 ≤ (encOneDLocalHamInst d inst).length := by
  change 1 ≤ (encPair (encList (encTwoSiteTerm d)) _ _).length
  rw [length_encPair]; omega

theorem normCap_le_encOneDLocalHamInst {d : ℕ} (inst : OneDLocalHamInst d) :
    inst.normCap ≤ (encOneDLocalHamInst d inst).length :=
  normCap_le_length_encOneDLocalHamInst inst

theorem bitsToNatLE_finEquiv (k : ℕ) :
    ∃ e : (Fin k → Bool) ≃ Fin (2 ^ k),
      ∀ v : Fin k → Bool, (e v).val = bitsToNatLE (List.ofFn v) := by
  let toF : (Fin k → Bool) → Fin (2 ^ k) :=
    fun v => ⟨bitsToNatLE (List.ofFn v), by
      have := bitsToNatLE_lt_two_pow (List.ofFn v); simpa using this⟩
  let invF : Fin (2 ^ k) → (Fin k → Bool) := fun n i => n.val.testBit i.val
  have hleft : Function.LeftInverse invF toF := fun v => funext fun i => by
    dsimp only [invF, toF]
    rw [testBit_bitsToNatLE]
    simp [i.isLt]
  have hright : Function.RightInverse invF toF := fun n => Fin.ext (by
    dsimp only [toF, invF]
    have hlist : List.ofFn (fun i : Fin k => n.val.testBit i.val) =
        (List.range k).map n.val.testBit := by
      apply List.ext_getElem <;> simp
    rw [hlist]
    exact bitsToNatLE_testBit_range n.isLt)
  exact ⟨⟨toF, invF, hleft, hright⟩, fun _ => rfl⟩

theorem eval_hamElemOp_re_inner {n d : ℕ} (t : HamElemTerm d)
    (ht : t.1 + 1 < n) (hrc : t.2.2.2.1 = 0 ∨ t.2.1 ≠ t.2.2.1) (φ : Qudits n d) :
    RCLike.re (inner ℂ φ (evalHamElemOp (n := n) t φ)) =
      if t.2.2.2.1 = 0 then
        ∑ y : Fin n → Fin d,
          if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.1.2 then ‖φ.ofLp y‖ ^ 2 else 0
      else if t.2.2.2.1 = 1 then
        ∑ y : Fin n → Fin d,
          if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.1.2 then
            2 * (star (φ.ofLp y) * φ.ofLp (updatePair t.1 ht y t.2.2.1.1 t.2.2.1.2)).re
          else 0
      else
        ∑ y : Fin n → Fin d,
          if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.1.2 then
            2 * (Complex.I * star (φ.ofLp y) * φ.ofLp (updatePair t.1 ht y t.2.2.1.1 t.2.2.1.2)).re
          else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_sum]
  conv_lhs =>
    arg 2; ext y
    rw [Pi.star_apply, mul_comm, evalHamElemOp_apply_of_lt t ht]
  by_cases hk0 : t.2.2.2.1 = 0
  · rw [ite_eq_left hk0]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ite_eq_left hk0]
    split_ifs
    · rw [RCLike.re_to_complex, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · simp
  · have hne : t.2.1 ≠ t.2.2.1 := hrc.resolve_left hk0
    rw [ite_eq_right hk0]
    have hpair_sum (w : ℂ) :
        (∑ y : Fin n → Fin d, RCLike.re (star (φ.ofLp y) *
          ((if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.1.2 then
              w * φ.ofLp (updatePair t.1 ht y t.2.2.1.1 t.2.2.1.2) else 0) +
           (if y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.2.1.2 then
              star w * φ.ofLp (updatePair t.1 ht y t.2.1.1 t.2.1.2) else 0)))) =
        ∑ y : Fin n → Fin d,
          if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.1.2 then
            2 * (w * star (φ.ofLp y) * φ.ofLp (updatePair t.1 ht y t.2.2.1.1 t.2.2.1.2)).re
          else 0 := by
      simp_rw [mul_add, map_add, Finset.sum_add_distrib]
      let sw : (Fin n → Fin d) → (Fin n → Fin d) := fun y =>
        if y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.1.2 then
          updatePair t.1 ht y t.2.2.1.1 t.2.2.1.2
        else if y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.2.1.2 then
          updatePair t.1 ht y t.2.1.1 t.2.1.2
        else y
      have hsw_inv (y : Fin n → Fin d) : sw (sw y) = y := by
        dsimp only [sw]
        by_cases h1 : y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.1.2
        · rw [ite_eq_left h1]
          have hnot : ¬ (updatePair t.1 ht y t.2.2.1.1 t.2.2.1.2 ⟨t.1, by omega⟩ = t.2.1.1 ∧
              updatePair t.1 ht y t.2.2.1.1 t.2.2.1.2 ⟨t.1 + 1, ht⟩ = t.2.1.2) := by
            rw [updatePair_left, updatePair_right]
            exact fun h => hne (Prod.ext h.1.symm h.2.symm)
          rw [ite_eq_right hnot, ite_eq_left ⟨updatePair_left .., updatePair_right ..⟩,
            updatePair_idem, ← h1.1, ← h1.2, updatePair_self]
        · rw [ite_eq_right h1]
          by_cases h2 : y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.2.1.2
          · rw [ite_eq_left h2, ite_eq_left ⟨updatePair_left .., updatePair_right ..⟩,
              updatePair_idem, ← h2.1, ← h2.2, updatePair_self]
          · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      let τ : Equiv.Perm (Fin n → Fin d) :=
        { toFun := sw, invFun := sw, left_inv := hsw_inv, right_inv := hsw_inv }
      have hsec : (∑ y : Fin n → Fin d, RCLike.re (star (φ.ofLp y) *
            if y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.2.1.2 then
              star w * φ.ofLp (updatePair t.1 ht y t.2.1.1 t.2.1.2) else 0)) =
          ∑ y : Fin n → Fin d, RCLike.re (star (φ.ofLp (τ y)) *
            if (τ y) ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ (τ y) ⟨t.1 + 1, ht⟩ = t.2.2.1.2 then
              star w * φ.ofLp (updatePair t.1 ht (τ y) t.2.1.1 t.2.1.2) else 0) :=
        (Fintype.sum_equiv τ _ _ fun _ => rfl).symm
      rw [hsec, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h1 : y ⟨t.1, by omega⟩ = t.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.1.2
      · have hτ : τ y = updatePair t.1 ht y t.2.2.1.1 t.2.2.1.2 := by
          change sw y = _; dsimp only [sw]; rw [ite_eq_left h1]
        have hτ_cond : (τ y) ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ (τ y) ⟨t.1 + 1, ht⟩ = t.2.2.1.2 := by
          rw [hτ]; exact ⟨updatePair_left .., updatePair_right ..⟩
        have hback : updatePair t.1 ht (τ y) t.2.1.1 t.2.1.2 = y := by
          rw [hτ, updatePair_idem, ← h1.1, ← h1.2, updatePair_self]
        rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left hτ_cond, hback, hτ]
        simp only [RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, RCLike.star_def]
        ring
      · rw [ite_eq_right h1, ite_eq_right h1, mul_zero, map_zero, zero_add]
        have hτ_not : ¬ ((τ y) ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ (τ y) ⟨t.1 + 1, ht⟩ = t.2.2.1.2) := by
          change ¬ (sw y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ sw y ⟨t.1 + 1, ht⟩ = t.2.2.1.2)
          dsimp only [sw]
          rw [ite_eq_right h1]
          by_cases h2 : y ⟨t.1, by omega⟩ = t.2.2.1.1 ∧ y ⟨t.1 + 1, ht⟩ = t.2.2.1.2
          · rw [ite_eq_left h2, updatePair_left, updatePair_right]
            exact fun h => hne (Prod.ext h.1 h.2)
          · rw [ite_eq_right h2]; exact h2
        rw [ite_eq_right hτ_not, mul_zero, map_zero]
    by_cases hk1 : t.2.2.2.1 = 1
    · rw [ite_eq_left hk1]
      simpa only [hk1, Nat.one_ne_zero, ↓reduceIte, one_mul, star_one] using hpair_sum 1
    · rw [ite_eq_right hk1]
      simpa only [hk0, hk1, ↓reduceIte, RCLike.star_def, Complex.conj_I] using hpair_sum Complex.I

/-- Helper: evaluate the classical pre-gadget stages (Stages 2–4) on one fixed seed and witness
basis state `(seed, z)`. -/
theorem eval_hamBaseVerifier_classicalStages {α : Type} {enc : α ↪ List Bool} {d : ℕ}
    (hd : 2 ≤ d) (proj : α → OneDLocalHamInst d) (D : HamBaseCircData (enc := enc) hd proj)
    (a : α) (hL_enc : (encOneDLocalHamInst d (proj a)).length ≤ (enc a).length)
    (seed : Fin (hamSeedLen (enc a).length) → Bool)
    (z : Fin (((enc a).length + 1) * quditBits d) → Bool) :
    let L := (enc a).length
    let q := quditBits d
    let B := hamSeedLen L
    let K := hamNumCtrlBits d L
    let V := hamBaseVerifierOf hd proj D
    let W := V.width L
    let inst := proj a
    let gs234 : List GateCode :=
      ((List.range K).flatMap fun k =>
        runOracleBitCodes (hamSeedBase d L) (hamWorkBase d L) L B k (hamCtrlBase d L + k)
          (D.oracleCirc (hamOracleInLen L k)).code) ++
      runValidCheckCodes L (hamCtrlBase d L + L) (hamWorkBase d L) L q (hamVRes d L)
        (D.validCirc (hamValidInLen d L)).code ++
      swapSiteCodes L q (hamCtrlBase d L) L (hamSBase d L)
    let eSeed : Fin B ↪ Fin W :=
      blockEmb (hamSeedBase d L) (by
        have hW : W = hamWorkBase d L + hamOracleInLen L K + D.c_or * (L + 1) ^ D.d_or +
            hamValidInLen d L + (D.validCirc (hamValidInLen d L)).code.1.length + 1 := rfl
        unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase at hW; omega)
    let eWit : Fin ((L + 1) * q) ↪ Fin W := V.witnessQubits L
    let X0 : Fin W → Bool := glue eSeed seed (glue eWit z (inputState W (enc a)))
    let ctrl (k : ℕ) : Bool := hamControlBit d hd ((L, inst), List.ofFn seed, k)
    let valid : Bool := isValidQuditBits d L inst.sites z
    GateCode.IsClassical W gs234 ∧
    ∀ p : ℕ, readBit (GateCode.classicalRun gs234 X0) p =
      if hamCtrlBase d L ≤ p ∧ p < hamVRes d L then
        ctrl (p - hamCtrlBase d L)
      else if p = hamVRes d L then valid
      else if hact : ∃ j₀ < L, ∀ j < L, ctrl j = decide (j = j₀) then
        let j₀ := Classical.choose hact
        if L + j₀ * q ≤ p ∧ p < L + (j₀ + 2) * q then false
        else if hamSBase d L ≤ p ∧ p < hamSBase d L + 2 * q then
          readBit z (j₀ * q + (p - hamSBase d L))
        else readBit X0 p
      else readBit X0 p := by
  intro L q B K V W inst gs234 eSeed eWit X0 ctrl valid
  have hW_def : W = hamWorkBase d L + hamOracleInLen L K + D.c_or * (L + 1) ^ D.d_or +
      hamValidInLen d L + (D.validCirc (hamValidInLen d L)).code.1.length + 1 := rfl
  have hq_def : q = quditBits d := rfl
  have hB_def : B = hamSeedLen L := rfl
  have hK_def : K = hamNumCtrlBits d L := rfl
  have hL_def : L = (enc a).length := rfl
  have hinst_def : inst = proj a := rfl
  have hW_or (k : ℕ) (hk : k < K) :
      hamWorkBase d L + (2 * L + 2 * B + 2 + k) +
        (D.oracleCirc (hamOracleInLen L k)).code.1.length < W := by
    have hbd := D.hor_bound L k hk
    have hle : 2 * L + 2 * B + 2 + k ≤ hamOracleInLen L K := by
      unfold hamOracleInLen; rw [hB_def]; omega
    omega
  have hW_val : hamWorkBase d L + (2 * L + 1 + (L + 1) + (L + 1) * q) +
      (D.validCirc (hamValidInLen d L)).code.1.length < W := by
    have h1 : 2 * L + 1 + (L + 1) + (L + 1) * q = hamValidInLen d L := by
      unfold hamValidInLen; rw [hq_def]
    omega
  have hS2_cl : GateCode.IsClassical W ((List.range K).flatMap fun k =>
      runOracleBitCodes (hamSeedBase d L) (hamWorkBase d L) L B k (hamCtrlBase d L + k)
        (D.oracleCirc (hamOracleInLen L k)).code) := by
    intro g hg
    obtain ⟨k, hk, hg⟩ := List.mem_flatMap.mp hg
    have hk' := List.mem_range.mp hk
    exact isClassical_runOracleBitCodes (W := W)
      (by unfold hamSeedBase; omega)
      (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase; rw [hB_def]; omega)
      (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase; rw [hK_def] at hk'; omega)
      (hW_or k hk') g hg
  have hS3_cl : GateCode.IsClassical W
      (runValidCheckCodes L (hamCtrlBase d L + L) (hamWorkBase d L) L q (hamVRes d L)
        (D.validCirc (hamValidInLen d L)).code) :=
    isClassical_runValidCheckCodes (W := W)
      (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase hamSeedBase hamWitLen
          rw [hq_def]; omega)
      (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase
          rw [hamNumCtrlBits_eq]; omega)
      (by unfold hamWorkBase hamGBase hamSBase; omega)
      hW_val
  have hS4_cl : GateCode.IsClassical W (swapSiteCodes L q (hamCtrlBase d L) L (hamSBase d L)) :=
    isClassical_swapSiteCodes (W := W)
      (by unfold hamCtrlBase hamSeedBase hamWitLen; rw [hq_def]; omega)
      (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
      (by unfold hamWorkBase hamGBase at hW_def; rw [hq_def]; omega)
  refine ⟨GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨hS2_cl, hS3_cl⟩,
    hS4_cl⟩,
    ?_⟩
  -- Bits of X0
  have hX0_read (p : ℕ) : readBit X0 p =
      if hamSeedBase d L ≤ p ∧ p < hamSeedBase d L + B then
        readBit seed (p - hamSeedBase d L)
      else if L ≤ p ∧ p < L + (L + 1) * q then
        readBit z (p - L)
      else if p < L then (enc a).getD p false
      else false := by
    by_cases hpW : p < W
    · rw [readBit_of_lt _ hpW]
      by_cases hs : hamSeedBase d L ≤ p ∧ p < hamSeedBase d L + B
      · rw [ite_eq_left hs]
        have hfin : (⟨p, hpW⟩ : Fin W) = eSeed ⟨p - hamSeedBase d L, by omega⟩ := by
          apply Fin.ext; simp only [eSeed, blockEmb_apply_val]; omega
        dsimp only [X0]
        rw [hfin, glue_apply_emb, readBit_of_lt _ (by rw [← hL_def, ← hB_def]; omega)]
      · rw [ite_eq_right hs]
        dsimp only [X0]
        rw [glue_of_not eSeed _ _ fun i hi => by
            have := congrArg Fin.val hi; rw [blockEmb_apply_val] at this; dsimp only at this; omega]
        by_cases hw : L ≤ p ∧ p < L + (L + 1) * q
        · rw [ite_eq_left hw]
          have hfin : (⟨p, hpW⟩ : Fin W) = eWit ⟨p - L, by omega⟩ := by
            apply Fin.ext
            let idx : Fin ((L + 1) * q) := ⟨p - L, by omega⟩
            have hval : (eWit idx).val = idx.val + L :=
              blockEmb_apply_val L (V.add_witnessLength_le L) idx
            dsimp only [idx] at hval ⊢; omega
          rw [hfin, glue_apply_emb, readBit_of_lt _ (by rw [← hL_def, ← hq_def]; omega)]
        · rw [ite_eq_right hw, glue_of_not eWit _ _ fun i hi => by
              have hval : (eWit i).val = i.val + L :=
                blockEmb_apply_val L (V.add_witnessLength_le L) i
              have := congrArg Fin.val hi; dsimp only at this
              omega]
          rw [← readBit_fin (inputState W (enc a)) ⟨p, hpW⟩]; dsimp only
          by_cases hL : p < L
          · rw [ite_eq_left hL, readBit_inputState (V.le_width L)]
          · rw [ite_eq_right hL, readBit_inputState_of_le (by omega)]
    · have hWge : hamSeedBase d L + B ≤ W := by
        unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase at hW_def; rw [hB_def]; omega
      have hWge2 : L + (L + 1) * q ≤ W := by
        unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase hamSeedBase hamWitLen at hW_def
        rw [hq_def]; omega
      rw [readBit_of_le _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  -- Stage 2 induction over `m ≤ K`
  have hS2_eval : ∀ m ≤ K, ∀ p,
      readBit (GateCode.classicalRun ((List.range m).flatMap fun k =>
        runOracleBitCodes (hamSeedBase d L) (hamWorkBase d L) L B k (hamCtrlBase d L + k)
          (D.oracleCirc (hamOracleInLen L k)).code) X0) p =
      if hamCtrlBase d L ≤ p ∧ p < hamCtrlBase d L + m then
        ctrl (p - hamCtrlBase d L)
      else readBit X0 p := by
    intro m hm
    induction m with
    | zero =>
      intro p; simp only [List.range_zero, List.flatMap_nil, GateCode.classicalRun_nil, add_zero]
      rw [ite_eq_right (by omega)]
    | succ m ihm =>
      intro p
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append]
      set Y := GateCode.classicalRun ((List.range m).flatMap fun k =>
        runOracleBitCodes (hamSeedBase d L) (hamWorkBase d L) L B k (hamCtrlBase d L + k)
          (D.oracleCirc (hamOracleInLen L k)).code) X0
      have hY := ihm (by omega)
      have hY_work : ∀ r, hamWorkBase d L ≤ r → readBit Y r = false := fun r hr => by
        have hwk_gt : hamCtrlBase d L + m < hamWorkBase d L := by
          unfold hamWorkBase hamGBase hamSBase hamVRes; rw [hK_def] at hm; omega
        have hsd_lt : hamSeedBase d L + B ≤ hamWorkBase d L := by
          unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase; rw [hB_def]; omega
        have hwt_lt : L + (L + 1) * q ≤ hamWorkBase d L := by
          unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase hamSeedBase hamWitLen
          rw [hq_def]; omega
        rw [hY, ite_eq_right (by omega), hX0_read, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
      have hY_x : ∀ i < L, readBit Y i = (enc a).getD i false := fun i hi => by
        rw [hY, ite_eq_right (by unfold hamCtrlBase hamSeedBase hamWitLen; omega),
          hX0_read, ite_eq_right (by unfold hamSeedBase hamWitLen; omega),
          ite_eq_right (by omega), ite_eq_left hi]
      have hY_s : ∀ j < B, readBit Y (hamSeedBase d L + j) = (List.ofFn seed).getD j false :=
        fun j hj => by
          rw [hY, ite_eq_right (by unfold hamCtrlBase; rw [hB_def] at hj; omega),
            hX0_read, ite_eq_left (by omega)]
          have hsub : hamSeedBase d L + j - hamSeedBase d L = j := by omega
          rw [hsub, readBit_of_lt _ hj, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simpa using hj), List.getElem_ofFn]; rfl
      have hstep := readBit_classicalRun_runOracleBitCodes (W := W)
        (seedBase := hamSeedBase d L) (workBase := hamWorkBase d L) (L := L) (B := B) (k := m)
        (tgt := hamCtrlBase d L + m) (code := (D.oracleCirc (hamOracleInLen L m)).code)
        (by unfold hamSeedBase; omega)
        (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase; rw [hB_def]; omega)
        (by unfold hamCtrlBase; rw [hB_def]; omega)
        (by unfold hamWorkBase hamGBase hamSBase hamVRes; rw [hK_def] at hm; omega)
        (hW_or m (by omega))
        Y hY_work rfl (List.length_ofFn (f := seed)) hY_x hY_s p
      have heval_eq : evalOutput (frame (enc a) ++ frame (List.ofFn seed) ++ List.replicate m true)
          (D.oracleCirc (hamOracleInLen L m)).code.1
          ((D.oracleCirc (hamOracleInLen L m)).code.2.getD 0 0) = ctrl m := by
        let xs := encPair enc (encPair encBits encUnary) (a, List.ofFn seed, m)
        have hxs_eq : xs = frame (enc a) ++ frame (List.ofFn seed) ++ List.replicate m true := by
          simp [xs, encPair_apply, encBits, encUnary_apply, List.append_assoc]
        have hxs_len : xs.length = hamOracleInLen L m := by
          rw [hxs_eq]; simp [length_frame, hamOracleInLen, L]; omega
        have hev := D.horacle_eval a (List.ofFn seed) m
        have hev_out :
            (D.oracleCirc xs.length).eval interpretation (fun i => xs[i]) 0 =
            evalOutput xs (D.oracleCirc xs.length).code.1
              ((D.oracleCirc xs.length).code.2.getD 0 0) := by
          rw [Circuit.eval_eq_evalOutput]
          have hofFn : List.ofFn (fun i : Fin xs.length => xs[i]) = xs := List.ofFn_getElem
          have hout : ((D.oracleCirc xs.length).outputs 0).toNat =
              (D.oracleCirc xs.length).code.2.getD 0 0 := by
            simp [Circuit.code]
          rw [hofFn, hout]
        have hcast : ∀ (n : ℕ) (hn : n = hamOracleInLen L m),
            evalOutput xs (D.oracleCirc n).code.1 ((D.oracleCirc n).code.2.getD 0 0) =
            evalOutput xs (D.oracleCirc (hamOracleInLen L m)).code.1
              ((D.oracleCirc (hamOracleInLen L m)).code.2.getD 0 0) := by
          intro n hn; subst hn; rfl
        rw [← hxs_eq, ← hcast xs.length hxs_len, ← hev_out, hev]
      have hYm : readBit Y (hamCtrlBase d L + m) = false := by
        have h1 : hamSeedBase d L + B ≤ hamCtrlBase d L + m := by
          unfold hamCtrlBase; rw [hB_def]; omega
        have h2 : L + (L + 1) * q ≤ hamCtrlBase d L + m := by
          unfold hamCtrlBase hamSeedBase hamWitLen; rw [hq_def]; omega
        rw [hY, ite_eq_right (by omega), hX0_read, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hstep, heval_eq, hYm, Bool.false_xor]
      by_cases hpm : p = hamCtrlBase d L + m
      · subst p; rw [ite_eq_left rfl, ite_eq_left (by omega)]
        congr 1; omega
      · rw [ite_eq_right hpm, hY p]
        by_cases hp1 : hamCtrlBase d L ≤ p ∧ p < hamCtrlBase d L + m
        · rw [ite_eq_left hp1,
            ite_eq_left (show hamCtrlBase d L ≤ p ∧ p < hamCtrlBase d L + (m + 1) by omega)]
        · rw [ite_eq_right hp1,
            ite_eq_right (show ¬ (hamCtrlBase d L ≤ p ∧ p < hamCtrlBase d L + (m + 1)) by omega)]
  -- Stage 3 evaluation
  set Y2 := GateCode.classicalRun ((List.range K).flatMap fun k =>
    runOracleBitCodes (hamSeedBase d L) (hamWorkBase d L) L B k (hamCtrlBase d L + k)
      (D.oracleCirc (hamOracleInLen L k)).code) X0
  have hY2 (p : ℕ) : readBit Y2 p =
      if hamCtrlBase d L ≤ p ∧ p < hamVRes d L then ctrl (p - hamCtrlBase d L) else readBit X0 p :=
    hS2_eval K le_rfl p
  set Y3 := GateCode.classicalRun
    (runValidCheckCodes L (hamCtrlBase d L + L) (hamWorkBase d L) L q (hamVRes d L)
      (D.validCirc (hamValidInLen d L)).code) Y2
  have hY3 (p : ℕ) : readBit Y3 p =
      if p = hamVRes d L then valid else readBit Y2 p := by
    let act : List Bool := List.ofFn fun j : Fin (L + 1) => decide (j.val < inst.sites)
    let wit : List Bool := List.ofFn z
    have hY2_work : ∀ r, hamWorkBase d L ≤ r → readBit Y2 r = false := fun r hr => by
      have hv_lt : hamVRes d L < hamWorkBase d L := by unfold hamWorkBase hamGBase hamSBase; omega
      have hs_lt : hamSeedBase d L + B ≤ hamWorkBase d L := by
        unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase; rw [hB_def]; omega
      have hw_lt : L + (L + 1) * q ≤ hamWorkBase d L := by
        unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase hamSeedBase hamWitLen
        rw [hq_def]; omega
      rw [hY2, ite_eq_right (by omega), hX0_read, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    have hY2_act : ∀ j < L + 1, readBit Y2 (hamCtrlBase d L + L + j) = act.getD j false :=
      fun j hj => by
        rw [hY2, ite_eq_left (by unfold hamVRes; rw [hamNumCtrlBits_eq]; omega)]
        have hsub : hamCtrlBase d L + L + j - hamCtrlBase d L = L + j := by omega
        rw [hsub]
        have hctrl_act : ctrl (L + j) = decide (j < inst.sites) := by
          dsimp only [ctrl]; rw [hamControlBit_eq]; dsimp only
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp [OneDLocalHamInst.sites_eq]
        rw [hctrl_act, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [act, hj]), Option.getD_some]
        dsimp only [act]; rw [List.getElem_ofFn]
    have hY2_wit : ∀ i < (L + 1) * q, readBit Y2 (L + i) = wit.getD i false := fun i hi => by
      have h1 : L + i < hamCtrlBase d L := by
        unfold hamCtrlBase hamSeedBase hamWitLen; rw [← hq_def]; omega
      have h2 : L + i < hamSeedBase d L := by
        unfold hamSeedBase hamWitLen; rw [← hq_def]; omega
      rw [hY2, ite_eq_right (by omega), hX0_read, ite_eq_right (by omega), ite_eq_left (by omega)]
      have hsub : L + i - L = i := by omega
      rw [hsub, readBit_of_lt _ (by rw [← hL_def, ← hq_def]; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by
          simp only [wit, List.length_ofFn]; rw [← hL_def, ← hq_def]; exact hi),
        Option.getD_some]
      dsimp only [wit]; rw [List.getElem_ofFn]
    have hstep := readBit_classicalRun_runValidCheckCodes (W := W)
      (witBase := L) (actBase := hamCtrlBase d L + L) (workBase := hamWorkBase d L) (L := L)
      (q := q) (vRes := hamVRes d L) (code := (D.validCirc (hamValidInLen d L)).code)
      (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase hamSeedBase hamWitLen
          rw [hq_def]; omega)
      (by unfold hamWorkBase hamGBase hamSBase hamVRes hamCtrlBase
          rw [hamNumCtrlBits_eq]; omega)
      (Or.inr (by unfold hamVRes hamCtrlBase hamSeedBase hamWitLen; rw [hq_def]; omega))
      (Or.inr (by unfold hamVRes; rw [hamNumCtrlBits_eq]; omega))
      (by unfold hamWorkBase hamGBase hamSBase; omega)
      hW_val
      Y2 hY2_work (List.length_ofFn (f := _)) (List.length_ofFn (f := z)) hY2_act hY2_wit p
    have heval_eq : evalOutput (frame (List.replicate L true) ++ act ++ wit)
        (D.validCirc (hamValidInLen d L)).code.1
        ((D.validCirc (hamValidInLen d L)).code.2.getD 0 0) = valid := by
      let xs := encPair encUnary encBits (L, act ++ wit)
      have hxs_eq : xs = frame (List.replicate L true) ++ act ++ wit := by
        simp [xs, encPair_apply, encUnary_apply, encBits, List.append_assoc]
      have hxs_len : xs.length = hamValidInLen d L := by
        rw [hxs_eq]
        simp only [List.length_append, length_frame, List.length_replicate, act, wit,
          List.length_ofFn, hamValidInLen]
        rw [← hL_def]
      have hev := D.hvalid_eval L (act ++ wit)
      have hev_out :
          (D.validCirc xs.length).eval interpretation (fun i => xs[i]) 0 =
          evalOutput xs (D.validCirc xs.length).code.1
            ((D.validCirc xs.length).code.2.getD 0 0) := by
        rw [Circuit.eval_eq_evalOutput]
        have hofFn : List.ofFn (fun i : Fin xs.length => xs[i]) = xs := List.ofFn_getElem
        have hout : ((D.validCirc xs.length).outputs 0).toNat =
            (D.validCirc xs.length).code.2.getD 0 0 := by simp [Circuit.code]
        rw [hofFn, hout]
      have hcast : ∀ (n : ℕ) (hn : n = hamValidInLen d L),
          evalOutput xs (D.validCirc n).code.1 ((D.validCirc n).code.2.getD 0 0) =
          evalOutput xs (D.validCirc (hamValidInLen d L)).code.1
            ((D.validCirc (hamValidInLen d L)).code.2.getD 0 0) := by
        intro n hn; subst hn; rfl
      rw [← hxs_eq, ← hcast xs.length hxs_len, ← hev_out, hev]
      have hiff := hamValidCheck_iff_isValidQuditBits (d := d) (L := L) (n := inst.sites) z
      exact Bool.eq_iff_iff.mpr (by simpa [act, wit, valid] using hiff)
    have hY2_v : readBit Y2 (hamVRes d L) = false := by
      have h1 : hamSeedBase d L + B ≤ hamVRes d L := by
        unfold hamVRes hamCtrlBase; rw [hB_def]; omega
      have h2 : L + (L + 1) * q ≤ hamVRes d L := by
        unfold hamVRes hamCtrlBase hamSeedBase hamWitLen; rw [hq_def]; omega
      rw [hY2, ite_eq_right (by omega), hX0_read, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hstep, heval_eq, hY2_v, Bool.false_xor]
  -- Stage 4: `swapSiteCodes` on `Y3`
  intro p
  unfold gs234
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append]
  change readBit (GateCode.classicalRun (swapSiteCodes L q (hamCtrlBase d L) L (hamSBase d L)) Y3)
    p = _
  have hY3_ctrl : ∀ j < L, readBit Y3 (hamCtrlBase d L + j) = ctrl j := fun j hj => by
    rw [hY3, ite_eq_right (by unfold hamVRes; rw [hamNumCtrlBits_eq]; omega),
      hY2, ite_eq_left (by unfold hamVRes; rw [hamNumCtrlBits_eq]; omega)]
    congr 1; omega
  by_cases hact : ∃ j₀ < L, ∀ j < L, ctrl j = decide (j = j₀)
  · rw [dite_eq_left hact]
    set j₀ := Classical.choose hact
    have hj₀ : j₀ < L ∧ ∀ j < L, ctrl j = decide (j = j₀) := Classical.choose_spec hact
    rw [readBit_classicalRun_swapSiteCodes_oneHot (W := W) (j₀ := j₀) hj₀.1
      (by unfold hamCtrlBase hamSeedBase hamWitLen; rw [hq_def]; omega)
      (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
      (by unfold hamWorkBase hamGBase at hW_def; rw [hq_def]; omega)
      Y3 (fun j hj => by rw [hY3_ctrl j hj, hj₀.2 j hj]) p]
    have hj0_mul : j₀ * q + 2 * q = (j₀ + 2) * q := by ring
    have hj0_le : (j₀ + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
    rw [show L + j₀ * q + 2 * q = L + (j₀ + 2) * q by omega]
    by_cases h1 : hamCtrlBase d L ≤ p ∧ p < hamVRes d L
    · have hnot3 : ¬ (L + j₀ * q ≤ p ∧ p < L + (j₀ + 2) * q) := by
        unfold hamCtrlBase hamSeedBase hamWitLen at h1; rw [← hq_def] at h1; omega
      have hnot4 : ¬ (hamSBase d L ≤ p ∧ p < hamSBase d L + 2 * q) := by
        unfold hamSBase; omega
      rw [ite_eq_right hnot3, ite_eq_right hnot4, ite_eq_left h1,
        hY3, ite_eq_right (by omega), hY2, ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : p = hamVRes d L
      · subst p
        have hnot3 : ¬ (L + j₀ * q ≤ hamVRes d L ∧ hamVRes d L < L + (j₀ + 2) * q) := by
          unfold hamVRes hamCtrlBase hamSeedBase hamWitLen; rw [← hq_def]; omega
        have hnot4 : ¬ (hamSBase d L ≤ hamVRes d L ∧ hamVRes d L < hamSBase d L + 2 * q) := by
          unfold hamSBase; omega
        rw [ite_eq_right hnot3, ite_eq_right hnot4, ite_eq_left rfl, hY3, ite_eq_left rfl]
      · rw [ite_eq_right h2]
        by_cases h3 : L + j₀ * q ≤ p ∧ p < L + (j₀ + 2) * q
        · have hs_ge : hamSeedBase d L + B ≤ hamSBase d L + (p - (L + j₀ * q)) := by
            unfold hamSBase hamVRes hamCtrlBase; rw [← hB_def]; omega
          have hw_ge : L + (L + 1) * q ≤ hamSBase d L + (p - (L + j₀ * q)) := by
            unfold hamSBase hamVRes hamCtrlBase hamSeedBase hamWitLen; rw [← hq_def]; omega
          rw [ite_eq_left h3, ite_eq_left h3,
            hY3, ite_eq_right (by unfold hamSBase; omega),
            hY2, ite_eq_right (by unfold hamSBase; omega),
            hX0_read, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [ite_eq_right h3, ite_eq_right h3]
          by_cases h4 : hamSBase d L ≤ p ∧ p < hamSBase d L + 2 * q
          · rw [ite_eq_left h4, ite_eq_left h4]
            have hlt : j₀ * q + (p - hamSBase d L) < (L + 1) * q := by omega
            have hlt_s : L + (j₀ * q + (p - hamSBase d L)) < hamSeedBase d L := by
              unfold hamSeedBase hamWitLen; rw [← hq_def]; omega
            have hlt_c : L + (j₀ * q + (p - hamSBase d L)) < hamCtrlBase d L := by
              unfold hamCtrlBase hamSeedBase hamWitLen; rw [← hq_def]; omega
            have hlt_v : L + (j₀ * q + (p - hamSBase d L)) < hamVRes d L := by
              unfold hamVRes hamCtrlBase hamSeedBase hamWitLen; rw [← hq_def]; omega
            rw [show L + j₀ * q + (p - hamSBase d L) = L + (j₀ * q + (p - hamSBase d L)) by omega,
              hY3, ite_eq_right (by omega), hY2, ite_eq_right (by omega),
              hX0_read, ite_eq_right (by omega), ite_eq_left (by omega)]
            congr 1; omega
          · rw [ite_eq_right h4, ite_eq_right h4, hY3, ite_eq_right h2, hY2, ite_eq_right h1]
  · rw [dite_eq_right hact]
    have hzero : ∀ j < L, readBit Y3 (hamCtrlBase d L + j) = false := fun j hj => by
      rw [hY3_ctrl j hj]
      dsimp only [ctrl]; rw [hamControlBit_eq, ite_eq_left hj]
      by_cases hta : hamTermActive d hd ((L, inst), List.ofFn seed, j) = true
      · exfalso; apply hact
        let t := hamSelTerm d hd ((L, inst), List.ofFn seed, j)
        have hm_lt : bitsToNatLE ((List.ofFn seed).take (hamMBits L)) <
            (flattenHamTerms inst).length := by
          rw [hamTermActive_eq] at hta
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp hta).1
        have ht_mem : t ∈ flattenHamTerms inst := by
          dsimp only [t]; rw [hamSelTerm_eq]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]
          exact List.getElem_mem hm_lt
        have ht1 : t.1 < L := by
          have h1 := (mem_flattenHamTerms_props inst ht_mem).1
          have h2 := terms_length_le_encOneDLocalHamInst inst
          rw [hinst_def] at h1 h2; rw [hL_def]; omega
        refine ⟨t.1, ht1, fun j' hj' => ?_⟩
        have hta' : hamTermActive d hd ((L, inst), List.ofFn seed, j') = true := hta
        have ht' : hamSelTerm d hd ((L, inst), List.ofFn seed, j') = t := rfl
        dsimp only [ctrl]; rw [hamControlBit_eq, ite_eq_left hj', hta', ht', Bool.true_and]
        exact Bool.eq_iff_iff.mpr (by simp [eq_comm])
      · simp [Bool.eq_false_iff.mpr hta]
    rw [readBit_classicalRun_swapSiteCodes_inactive (W := W)
      (by unfold hamCtrlBase hamSeedBase hamWitLen; rw [hq_def]; omega)
      (by unfold hamSBase hamVRes hamCtrlBase; rw [hamNumCtrlBits_eq]; omega)
      (by unfold hamWorkBase hamGBase at hW_def; rw [hq_def]; omega)
      Y3 hzero p]
    by_cases h1 : hamCtrlBase d L ≤ p ∧ p < hamVRes d L
    · rw [ite_eq_left h1, hY3, ite_eq_right (by omega), hY2, ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : p = hamVRes d L
      · subst p; rw [ite_eq_left rfl, hY3, ite_eq_left rfl]
      · rw [ite_eq_right h2, hY3, ite_eq_right h2, hY2, ite_eq_right h1]


end AcceptanceProof

end Papers.arxiv_0810_4840
