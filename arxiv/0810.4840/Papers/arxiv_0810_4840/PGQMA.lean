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

public import Papers.arxiv_0810_4840.Defs
public import Papers.arxiv_0810_4840.UQMA

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0810_4840.MarriottWatrous
import Papers.arxiv_0810_4840.MarriottWatrousBase
import Papers.arxiv_0810_4840.QCMABase
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Inclusion `PromiseUQMA ⊆ PromisePGQMA` and Equivalence `PromisePGQMA =_R PromiseUQMA`

This module completes Lemma (`unique_qma.tex:1013-1027`) of Aharonov, Ben-Or, Brandao, and Sattath
(`arXiv:0810.4840`), constructing `addQuarterEigenvalueVerifier` to prove
`PromiseUQMA ⊆ PromisePGQMA` and combining it with `PromisePGQMA_classRPReducible_PromiseUQMA`
(from `UQMA.lean`) to establish `PromisePGQMA =_R PromiseUQMA`.

## Main definitions

- `addQuarterEigenvalueVerifier`: verifier transformation prepending a single selector witness
  qubit that adds one `1/4`-eigenvalue and `2^l - 1` zero eigenvalues.

## Main results

- `acceptProb_addQuarterEigenvalueVerifier`: exact quadratic form decomposition for
  `addQuarterEigenvalueVerifier`.
- `PromiseUQMA_subset_PromisePGQMA`: `PromiseUQMA ⊆ PromisePGQMA` (`unique_qma.tex:1018-1024`).
- `PromisePGQMA_rpEquiv_PromiseUQMA`: Lemma (`unique_qma.tex:1013-1027`),
  `PromisePGQMA =_R PromiseUQMA`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators

section UQMAToPGQMA

/-- Relabeling `V`'s `w`-qubit register around a newly inserted selector witness qubit at position
`n`: input wires `0..n-1` stay fixed, while witness and ancilla wires `n..w-1` shift up by `1`. -/
@[expose] def aqWorkWire (n i : ℕ) : ℕ :=
  if i < n then i else i + 1

/-- Base wire of the temporary copy of the `l` witness qubits. -/
@[expose] def aqTmpBase (w : ℕ) : ℕ := w + 1
/-- First coin-flip Hadamard wire in `addQuarterEigenvalueVerifier`. -/
@[expose] def aqH1Wire (w l : ℕ) : ℕ := w + l + 1
/-- Second coin-flip Hadamard wire in `addQuarterEigenvalueVerifier`. -/
@[expose] def aqH2Wire (w l : ℕ) : ℕ := w + l + 2
/-- Base wire of the `l`-qubit all-ones AND-chain. -/
@[expose] def aqChainBase (w l : ℕ) : ℕ := w + l + 3
/-- Wire holding the conjunction that all `l` copied witness bits equal `1`. -/
@[expose] def aqAllOnesWire (w l : ℕ) : ℕ := w + 2 * l + 3
/-- Output answer wire prior to swapping into qubit `0`. -/
@[expose] def aqAnsWire (w l : ℕ) : ℕ := w + 2 * l + 4
/-- Auxiliary wire indicating branch `1` (`selector = true` and `allOnes`). -/
@[expose] def aqBranch1Wire (w l : ℕ) : ℕ := w + 2 * l + 5
/-- Auxiliary wire combining branch `1` with the first coin-flip bit. -/
@[expose] def aqBranch1HWire (w l : ℕ) : ℕ := w + 2 * l + 6
/-- Total qubit width of `addQuarterEigenvalueVerifier`. -/
@[expose] def aqTotalWidth (w l : ℕ) : ℕ := w + 2 * l + 7

/-- Controlled copy of witness qubits `n + 1, …, n + l` into `tmp = w + 1, …, w + l` conditioned
on the selector qubit `n`. -/
@[expose] def aqCopyCodes (n l w : ℕ) : List GateCode :=
  (List.range l).map fun i => (false, aqTmpBase w + i, [n, n + 1 + i])

/-- Classical postprocessing for `addQuarterEigenvalueVerifier`: computes
`ans = (q₀ ∧ allOnes(tmp) ∧ h₁ ∧ h₂) ⊕ ((¬q₀) ∧ out_V)` and swaps `ans` into qubit `0`. -/
@[expose] def aqPostCodes (n l w : ℕ) : List GateCode :=
  andChainCodes (aqChainBase w l) (fun i => aqTmpBase w + i) l ++
  [(false, aqBranch1Wire w l, [n, aqAllOnesWire w l]),
   (false, aqBranch1HWire w l, [aqBranch1Wire w l, aqH1Wire w l]),
   (false, aqAnsWire w l, [aqBranch1HWire w l, aqH2Wire w l]),
   (false, n, []),
   (false, aqAnsWire w l, [n, aqWorkWire n 0]),
   (false, n, [])] ++
  GateCode.swapCodes (aqAnsWire w l)

/-- Full gate list for `addQuarterEigenvalueVerifier`. -/
@[expose] def aqCodes (n l w : ℕ) (gs : List PhaseGateCode) : List PhaseGateCode :=
  (aqCopyCodes n l w).map (fun g => (false, g)) ++
  gs.map (PhaseGateCode.relabel (aqWorkWire n)) ++
  [(false, (true, aqH1Wire w l, [])), (false, (true, aqH2Wire w l, []))] ++
  (aqPostCodes n l w).map (fun g => (false, g))

private theorem aqWorkWire_lt {n w i : ℕ} (hi : i < w) : aqWorkWire n i < w + 1 := by
  unfold aqWorkWire; split_ifs <;> omega

private theorem aqWorkWire_ne_n (n i : ℕ) : aqWorkWire n i ≠ n := by
  unfold aqWorkWire; split_ifs <;> omega

private theorem aqWorkWire_inj {n i j : ℕ} (h : aqWorkWire n i = aqWorkWire n j) : i = j := by
  unfold aqWorkWire at h; split_ifs at h <;> omega

private def aqWorkEmb {n l w : ℕ} : Fin w ↪ Fin (aqTotalWidth w l) where
  toFun i := ⟨aqWorkWire n i.val, by
    have hlt := aqWorkWire_lt (n := n) i.isLt
    unfold aqTotalWidth; omega⟩
  inj' _ _ h := Fin.ext (aqWorkWire_inj (congrArg Fin.val h))

private theorem aqWorkEmb_apply_val {n l w : ℕ} (i : Fin w) :
    ((aqWorkEmb (n := n) (l := l) i : Fin (aqTotalWidth w l)) : ℕ) = aqWorkWire n i.val := rfl

private theorem isClassical_aqCopyCodes {n l w : ℕ} (hnl : n + l ≤ w) :
    GateCode.IsClassical (aqTotalWidth w l) (aqCopyCodes n l w) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' : i < l := List.mem_range.mp hi
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, aqTmpBase]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      aqTmpBase, aqTotalWidth]; omega

private theorem isClassical_aqPostCodes {n l w : ℕ} (hw : 0 < w) (hnl : n + l ≤ w) :
    GateCode.IsClassical (aqTotalWidth w l) (aqPostCodes n l w) := by
  unfold aqPostCodes
  simp only [GateCode.IsClassical.append]
  have h0 : aqWorkWire n 0 < w + 1 := aqWorkWire_lt hw
  have h0ne : aqWorkWire n 0 ≠ n := aqWorkWire_ne_n n 0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact isClassical_andChainCodes (N := aqTotalWidth w l)
      (fun i hi => by simp only [aqTmpBase, aqChainBase]; omega)
      (by simp only [aqChainBase, aqTotalWidth]; omega)
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq,
        aqBranch1Wire, aqBranch1HWire, aqAnsWire, aqAllOnesWire, aqH1Wire, aqH2Wire,
        aqTotalWidth] <;> omega
  · exact GateCode.isClassical_swapCodes
      (by simp only [aqAnsWire]; omega) (by simp only [aqAnsWire, aqTotalWidth]; omega)

theorem wellFormed_aqCodes {n l w : ℕ} (hw : 0 < w) (hnl : n + l ≤ w)
    {gs : List PhaseGateCode} (hgs : ∀ c ∈ gs, c.WellFormed w) :
    ∀ c ∈ aqCodes n l w gs, c.WellFormed (aqTotalWidth w l) := by
  intro c hc
  unfold aqCodes at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        exact (isClassical_aqCopyCodes hnl g hg).2
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        rw [← PhaseGateCode.isSome_toPlacedGate?_iff,
          PhaseGateCode.toPlacedGate?_relabel (aqWorkEmb (n := n) (l := l)) (aqWorkWire n)
            (fun _ => rfl) (hgs c' hc')]
        simp [PhaseGateCode.isSome_toPlacedGate?_iff.mpr (hgs c' hc')]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨by simp only [aqH1Wire, aqH2Wire, aqTotalWidth]; omega, rfl⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    exact (isClassical_aqPostCodes hw hnl g hg).2

theorem computableInPolyTime_aqCodes (V : UniformPhaseVerifierFamily) :
    ComputableInPolyTime (fun n => aqCodes n (V.witnessLength n) (V.width n) (V.gates n))
      encUnary (encList encPhaseGateCode) := by
  have hw := V.computableInPolyTime_width
  have hl := V.computableInPolyTime_witnessLength
  have hgs := V.computableInPolyTime_gates
  have hcopy : ComputableInPolyTime
      (fun n => (aqCopyCodes n (V.witnessLength n) (V.width n)).map fun g => (false, g))
      encUnary (encList encPhaseGateCode) := by
    simp only [aqCopyCodes, aqTmpBase]; fun_prop
  have hrel : ComputableInPolyTime
      (fun n => (V.gates n).map (PhaseGateCode.relabel (aqWorkWire n)))
      encUnary (encList encPhaseGateCode) := by
    have hr : ComputableInPolyTime
        (fun p : ℕ × PhaseGateCode => PhaseGateCode.relabel (aqWorkWire p.1) p.2)
        (encPair encUnary encPhaseGateCode) encPhaseGateCode := by
      have hp1 := ComputableInPolyTime.fst encUnary encPhaseGateCode
      have hp2 := ComputableInPolyTime.snd encUnary encPhaseGateCode
      have hb := (ComputableInPolyTime.fst encBool encGateCode).comp hp2
      have hg := (ComputableInPolyTime.snd encBool encGateCode).comp hp2
      have hkind := (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary))).comp hg
      have hts := (ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp hg
      have htgt := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hts
      have hctrls := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hts
      have hwire : ∀ {δ : Type} {eδ : δ ↪ List Bool} {fn fi : δ → ℕ},
          ComputableInPolyTime fn eδ encUnary → ComputableInPolyTime fi eδ encUnary →
          ComputableInPolyTime (fun z => aqWorkWire (fn z) (fi z)) eδ encUnary := by
        intro δ eδ fn fi hfn hfi; unfold aqWorkWire; fun_prop
      have hctrls' : ComputableInPolyTime
          (fun p : ℕ × PhaseGateCode => p.2.2.2.2.map (aqWorkWire p.1))
          (encPair encUnary encPhaseGateCode) (encList encUnary) :=
        ComputableInPolyTime.mapWithInput hctrls (hwire
          (hp1.comp (ComputableInPolyTime.fst (encPair encUnary encPhaseGateCode) encUnary))
          (ComputableInPolyTime.snd (encPair encUnary encPhaseGateCode) encUnary))
      convert hb.prod (hkind.prod ((hwire hp1 htgt).prod hctrls')) using 1
      funext ⟨n, b, k, t, cs⟩; rfl
    exact ComputableInPolyTime.mapWithInput hgs hr
  have hhad : ComputableInPolyTime
      (fun n => ([(false, (true, aqH1Wire (V.width n) (V.witnessLength n), [])),
        (false, (true, aqH2Wire (V.width n) (V.witnessLength n), []))] : List PhaseGateCode))
      encUnary (encList encPhaseGateCode) := by
    simp only [aqH1Wire, aqH2Wire]; fun_prop
  have hpost : ComputableInPolyTime
      (fun n => (aqPostCodes n (V.witnessLength n) (V.width n)).map fun g => (false, g))
      encUnary (encList encPhaseGateCode) := by
    have hchain : ComputableInPolyTime
        (fun n => andChainCodes (aqChainBase (V.width n) (V.witnessLength n))
          (fun i => aqTmpBase (V.width n) + i) (V.witnessLength n))
        encUnary (encList encGateCode) :=
      computableInPolyTime_andChainCodes_linear
        (by simp only [aqChainBase]; fun_prop) (by simp only [aqTmpBase]; fun_prop) (by fun_prop)
    have hmid : ComputableInPolyTime
        (fun n => ([(false, aqBranch1Wire (V.width n) (V.witnessLength n),
            [n, aqAllOnesWire (V.width n) (V.witnessLength n)]),
          (false, aqBranch1HWire (V.width n) (V.witnessLength n),
            [aqBranch1Wire (V.width n) (V.witnessLength n),
             aqH1Wire (V.width n) (V.witnessLength n)]),
          (false, aqAnsWire (V.width n) (V.witnessLength n),
            [aqBranch1HWire (V.width n) (V.witnessLength n),
             aqH2Wire (V.width n) (V.witnessLength n)]),
          (false, n, []),
          (false, aqAnsWire (V.width n) (V.witnessLength n), [n, aqWorkWire n 0]),
          (false, n, [])] : List GateCode))
        encUnary (encList encGateCode) := by
      have h0 : ComputableInPolyTime (fun n => aqWorkWire n 0) encUnary encUnary := by
        unfold aqWorkWire; fun_prop
      simp only [aqBranch1Wire, aqBranch1HWire, aqAnsWire, aqAllOnesWire, aqH1Wire, aqH2Wire]
      fun_prop
    have hsw : ComputableInPolyTime
        (fun n => GateCode.swapCodes (aqAnsWire (V.width n) (V.witnessLength n)))
        encUnary (encList encGateCode) := by
      simp only [GateCode.swapCodes, GateCode.swapWireCodes, aqAnsWire]; fun_prop
    have hpost_g : ComputableInPolyTime
        (fun n => aqPostCodes n (V.witnessLength n) (V.width n))
        encUnary (encList encGateCode) := by
      unfold aqPostCodes
      exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hchain hmid) hsw
    fun_prop
  unfold aqCodes
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hcopy hrel) hhad) hpost

/-- Verifier transformation adding a single `1/4`-eigenvalue (and `2^l - 1` zero eigenvalues)
by prepending one selector witness qubit (`unique_qma.tex:1021-1024`). -/
@[expose] def addQuarterEigenvalueVerifier (V : UniformPhaseVerifierFamily) :
    UniformPhaseVerifierFamily where
  width n := aqTotalWidth (V.width n) (V.witnessLength n)
  gates n := aqCodes n (V.witnessLength n) (V.width n) (V.gates n)
  witnessLength n := V.witnessLength n + 1
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    unfold aqTotalWidth; fun_prop
  computableInPolyTime_gates := computableInPolyTime_aqCodes V
  computableInPolyTime_witnessLength := by
    have := V.computableInPolyTime_witnessLength; fun_prop
  le_width n := by
    have := V.le_width n; unfold aqTotalWidth; omega
  width_pos n := by unfold aqTotalWidth; omega
  add_witnessLength_le n := by
    have := V.add_witnessLength_le n; unfold aqTotalWidth; omega
  wellFormed n c hc := wellFormed_aqCodes (V.width_pos n) (V.add_witnessLength_le n)
    (V.wellFormed n) c hc

/-- Action of a single Hadamard gate on a fresh `|0⟩`-initialized qubit `h`. -/
private theorem eval_hadamard_zero {N h : ℕ} (hh : h < N) (ψ : Qubits N)
    (hzero : ∀ Z : Fin N → Bool, Z ⟨h, hh⟩ = true → ψ.ofLp Z = 0) (Y : Fin N → Bool) :
    (Circuit.eval (Circuit.ofCodes N [(true, h, [])]) ψ).ofLp Y =
      ((Real.sqrt 2)⁻¹ : ℝ) * ψ.ofLp (Function.update Y ⟨h, hh⟩ false) := by
  let A : Fin 1 ↪ Fin N := ⟨![⟨h, hh⟩], fun i j _ => Subsingleton.elim i j⟩
  let g : PlacedGate N := ⟨1, Gate.hadamard, A⟩
  have hof : Circuit.ofCodes N [(true, h, [])] = [g] := by
    simp [Circuit.ofCodes, GateCode.toPlacedGate?, hh, g, A]
  rw [hof, Circuit.eval_cons, Circuit.eval_nil]
  change Matrix.mulVec (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) ψ.ofLp Y = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Function.update Y ⟨h, hh⟩ false)]
  · rw [PlacedGate.matrix_apply]
    have hA0 : g.wires 0 = ⟨h, hh⟩ := rfl
    have hagree : ∀ j, (¬ ∃ i, g.wires i = j) → Y j = Function.update Y ⟨h, hh⟩ false j := by
      intro j hj
      have hne : j ≠ ⟨h, hh⟩ := fun heq => hj ⟨0, heq ▸ hA0⟩
      rw [Function.update_of_ne hne]
    rw [ite_eq_left hagree, Gate.hadamard_apply]
    have hfalse : Function.update Y ⟨h, hh⟩ false (g.wires 0) = false := by
      rw [hA0, Function.update_self]
    simp [hfalse]
  · intro Z _ hZne
    by_cases hZt : Z ⟨h, hh⟩ = true
    · rw [hzero Z hZt, mul_zero]
    · have hZf : Z ⟨h, hh⟩ = false := Bool.eq_false_iff.mpr hZt
      rw [PlacedGate.matrix_apply, ite_eq_right, zero_mul]
      intro hagree
      apply hZne
      funext j
      by_cases hj : j = ⟨h, hh⟩
      · subst hj; simp [hZf]
      · rw [Function.update_of_ne hj]
        exact (hagree j fun ⟨i, hi⟩ => hj (by rw [← hi, Subsingleton.elim i 0]; rfl)).symm
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private theorem readBit_classicalRun_aqCopyCodes {n l w : ℕ} (hnl : n + l ≤ w)
    (X : Fin (aqTotalWidth w l) → Bool)
    (hX : ∀ p, aqTmpBase w ≤ p → readBit X p = false) (p : ℕ) :
    readBit (GateCode.classicalRun (aqCopyCodes n l w) X) p =
      if aqTmpBase w ≤ p ∧ p < aqTmpBase w + l then
        readBit X n && readBit X (n + 1 + (p - aqTmpBase w))
      else readBit X p := by
  have hread : ∀ g ∈ aqCopyCodes n l w, ∀ g' ∈ aqCopyCodes n l w, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, aqTmpBase]
    omega
  rw [GateCode.readBit_classicalRun_of_forall_notMem (isClassical_aqCopyCodes hnl) hread,
    aqCopyCodes, List.foldl_map]
  by_cases hp : aqTmpBase w ≤ p ∧ p < aqTmpBase w + l
  · rw [ite_eq_left hp]
    have hidx : p - aqTmpBase w < l := by omega
    rw [GateCode.foldl_xor_range l (p - aqTmpBase w) _ _ fun i _ hne => by
      simp only [GateCode.target_mk, decide_eq_false (show p ≠ aqTmpBase w + i by omega),
        Bool.false_and]]
    simp only [hidx, decide_true, Bool.true_and, GateCode.target_mk, GateCode.controls_mk,
      decide_eq_true (show p = aqTmpBase w + (p - aqTmpBase w) by omega),
      List.all_cons, List.all_nil, Bool.and_true, hX p hp.1, Bool.false_xor]
  · rw [ite_eq_right hp]
    rw [GateCode.foldl_xor_range l l _ _ fun i hi _ => by
      simp only [GateCode.target_mk, decide_eq_false (show p ≠ aqTmpBase w + i by omega),
        Bool.false_and]]
    simp only [lt_irrefl, decide_false, Bool.false_and, Bool.xor_false]

private theorem readBit_classicalRun_aqPostCodes_zero {n l w : ℕ} (hw : 0 < w) (hnl : n + l ≤ w)
    (X : Fin (aqTotalWidth w l) → Bool)
    (hX : ∀ p, aqChainBase w l ≤ p → readBit X p = false) :
    readBit (GateCode.classicalRun (aqPostCodes n l w) X) 0 =
      ((readBit X n &&
        ((List.range l).all fun i => readBit X (aqTmpBase w + i)) &&
        readBit X (aqH1Wire w l) && readBit X (aqH2Wire w l)) ^^
       ((!readBit X n) && readBit X (aqWorkWire n 0))) := by
  have h0 : aqWorkWire n 0 < w + 1 := aqWorkWire_lt hw
  have h0ne : aqWorkWire n 0 ≠ n := aqWorkWire_ne_n n 0
  unfold aqPostCodes
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append]
  have hswap := GateCode.readBit_classicalRun_swapCodes (N := aqTotalWidth w l)
    (a := aqAnsWire w l) (by simp only [aqAnsWire]; omega)
    (by simp only [aqAnsWire, aqTotalWidth]; omega)
  rw [hswap]
  let X1 := GateCode.classicalRun (andChainCodes (aqChainBase w l) (fun i => aqTmpBase w + i) l) X
  have hchain := readBit_classicalRun_andChainCodes (N := aqTotalWidth w l)
    (base := aqChainBase w l) (src := fun i => aqTmpBase w + i) (k := l)
    (fun i hi => by simp only [aqTmpBase, aqChainBase]; omega)
    (by simp only [aqChainBase, aqTotalWidth]; omega) X hX
  have hX1_hi : ∀ p, aqAllOnesWire w l < p → readBit X1 p = false := by
    intro p hp
    have hnot : ∀ g ∈ andChainCodes (aqChainBase w l) (fun i => aqTmpBase w + i) l, g.2.1 ≠ p := by
      intro g hg
      have hle := (target_mem_andChainCodes hg).2
      change g.target ≠ p
      simp only [aqChainBase, aqAllOnesWire] at hp hle ⊢; omega
    rw [GateCode.readBit_classicalRun_of_forall_ne hnot]
    exact hX p (by simp only [aqChainBase, aqAllOnesWire] at hp ⊢; omega)
  have hX1_n : readBit X1 n = readBit X n := hchain.1 n (by simp only [aqChainBase]; omega)
  have hX1_h1 : readBit X1 (aqH1Wire w l) = readBit X (aqH1Wire w l) :=
    hchain.1 _ (by simp only [aqH1Wire, aqChainBase]; omega)
  have hX1_h2 : readBit X1 (aqH2Wire w l) = readBit X (aqH2Wire w l) :=
    hchain.1 _ (by simp only [aqH2Wire, aqChainBase]; omega)
  have hX1_out : readBit X1 (aqWorkWire n 0) = readBit X (aqWorkWire n 0) :=
    hchain.1 _ (by simp only [aqChainBase]; omega)
  have hX1_all : readBit X1 (aqAllOnesWire w l) =
      (List.range l).all fun i => readBit X (aqTmpBase w + i) := by
    have : aqAllOnesWire w l = aqChainBase w l + l := by
      simp only [aqAllOnesWire, aqChainBase]; omega
    rw [this]; exact hchain.2
  have hX1_b1 : readBit X1 (aqBranch1Wire w l) = false :=
    hX1_hi _ (by simp only [aqAllOnesWire, aqBranch1Wire]; omega)
  have hX1_b1h : readBit X1 (aqBranch1HWire w l) = false :=
    hX1_hi _ (by simp only [aqAllOnesWire, aqBranch1HWire]; omega)
  have hX1_ans : readBit X1 (aqAnsWire w l) = false :=
    hX1_hi _ (by simp only [aqAllOnesWire, aqAnsWire]; omega)
  change readBit (GateCode.classicalRun
    [(false, aqBranch1Wire w l, [n, aqAllOnesWire w l]),
     (false, aqBranch1HWire w l, [aqBranch1Wire w l, aqH1Wire w l]),
     (false, aqAnsWire w l, [aqBranch1HWire w l, aqH2Wire w l]),
     (false, n, []),
     (false, aqAnsWire w l, [n, aqWorkWire n 0]),
     (false, n, [])] X1) (aqAnsWire w l) = _
  simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil]
  simp only [GateCode.readBit_classicalStep, GateCode.target_mk, GateCode.controls_mk,
    List.all_cons, List.all_nil, Bool.and_true]
  have hlt_b1 : aqBranch1Wire w l < aqTotalWidth w l := by
    simp only [aqBranch1Wire, aqTotalWidth]; omega
  have hlt_b1h : aqBranch1HWire w l < aqTotalWidth w l := by
    simp only [aqBranch1HWire, aqTotalWidth]; omega
  have hlt_ans : aqAnsWire w l < aqTotalWidth w l := by
    simp only [aqAnsWire, aqTotalWidth]; omega
  have hlt_n : n < aqTotalWidth w l := by simp only [aqTotalWidth]; omega
  simp only [hlt_b1, hlt_b1h, hlt_ans, hlt_n, and_true, decide_true, Bool.true_and,
    show aqAnsWire w l ≠ n by simp only [aqAnsWire]; omega,
    show aqAnsWire w l ≠ aqBranch1HWire w l by simp only [aqAnsWire, aqBranch1HWire]; omega,
    show aqAnsWire w l ≠ aqBranch1Wire w l by simp only [aqAnsWire, aqBranch1Wire]; omega,
    show n ≠ aqAnsWire w l by simp only [aqAnsWire]; omega,
    show n ≠ aqBranch1HWire w l by simp only [aqBranch1HWire]; omega,
    show n ≠ aqBranch1Wire w l by simp only [aqBranch1Wire]; omega,
    show aqWorkWire n 0 ≠ n from h0ne,
    show aqWorkWire n 0 ≠ aqAnsWire w l by simp only [aqAnsWire]; omega,
    show aqWorkWire n 0 ≠ aqBranch1HWire w l by simp only [aqBranch1HWire]; omega,
    show aqWorkWire n 0 ≠ aqBranch1Wire w l by simp only [aqBranch1Wire]; omega,
    show aqH2Wire w l ≠ aqBranch1HWire w l by simp only [aqH2Wire, aqBranch1HWire]; omega,
    show aqH2Wire w l ≠ aqBranch1Wire w l by simp only [aqH2Wire, aqBranch1Wire]; omega,
    show aqBranch1HWire w l ≠ aqBranch1Wire w l by simp only [aqBranch1HWire, aqBranch1Wire]; omega,
    show aqH1Wire w l ≠ aqBranch1Wire w l by simp only [aqH1Wire, aqBranch1Wire]; omega,
    decide_false, Bool.false_and, Bool.xor_false, Bool.xor_true, Bool.false_xor,
    hX1_n, hX1_h1, hX1_h2, hX1_out, hX1_all, hX1_b1, hX1_b1h, hX1_ans]

private theorem measureProb_classical_eq_sum {W : ℕ} (gs : List GateCode)
    (hcl : GateCode.IsClassical W gs) (φ : Qubits W) :
    measureProb (Circuit.eval (Circuit.ofCodes W gs) φ) (accepting W) =
      ∑ Z : Fin W → Bool,
        if GateCode.classicalRun gs Z ∈ accepting W then ‖φ.ofLp Z‖ ^ 2 else 0 := by
  let σ : Equiv.Perm (Fin W → Bool) :=
    { toFun := GateCode.classicalRun gs
      invFun := GateCode.classicalUnrun gs
      left_inv := GateCode.classicalUnrun_classicalRun hcl
      right_inv := GateCode.classicalRun_classicalUnrun hcl }
  unfold measureProb
  have hcl_app (Y : Fin W → Bool) :
      (Circuit.eval (Circuit.ofCodes W gs) φ).ofLp Y = φ.ofLp (σ.symm Y) :=
    Circuit.eval_ofCodes_apply hcl φ Y
  simp_rw [hcl_app]
  conv_lhs => rw [← Finset.univ_inter (accepting W), ← Finset.sum_ite_mem]
  exact Fintype.sum_equiv σ.symm
    (fun Y => if Y ∈ accepting W then ‖φ.ofLp (σ.symm Y)‖ ^ 2 else 0)
    (fun Z => if σ Z ∈ accepting W then ‖φ.ofLp Z‖ ^ 2 else 0)
    (fun Y => by rw [σ.apply_symm_apply])

/-- Exact acceptance-probability formula for `addQuarterEigenvalueVerifier V`:
`acceptProb_new x Ψ = V.acceptProb x Ψ₀ + (1/4) * ‖Ψ₁(1^l)‖²`, where `Ψ₀` and `Ψ₁` are the
`q₀ = 0` and `q₀ = 1` slices of `Ψ : Qubits (l + 1)`. -/
theorem acceptProb_addQuarterEigenvalueVerifier (V : UniformPhaseVerifierFamily) (x : List Bool)
    (Ψ : Qubits (V.witnessLength x.length + 1)) :
    let l := V.witnessLength x.length
    let Ψ₀ : Qubits l := WithLp.toLp 2 fun z => Ψ.ofLp (Fin.cons false z)
    let Ψ₁ : Qubits l := WithLp.toLp 2 fun z => Ψ.ofLp (Fin.cons true z)
    (addQuarterEigenvalueVerifier V).acceptProb x Ψ =
      V.acceptProb x Ψ₀ + (1 / 4 : ℝ) * ‖Ψ₁.ofLp (fun _ => true)‖ ^ 2 := by
  intro l Ψ₀ Ψ₁
  let n := x.length
  let w := V.width n
  let W := aqTotalWidth w l
  have hw : 0 < w := V.width_pos n
  have hnl : n + l ≤ w := V.add_witnessLength_le n
  have hW0 : 0 < W := by unfold W aqTotalWidth; omega
  let eWit : Fin (l + 1) ↪ Fin W := blockEmb n (by simp only [W, aqTotalWidth]; omega)
  let eW : Fin w ↪ Fin W := aqWorkEmb (n := n) (l := l)
  let eT : Fin l ↪ Fin W :=
    blockEmb (aqTmpBase w) (by simp only [W, aqTmpBase, aqTotalWidth]; omega)
  let q₀ : Fin W := ⟨n, by simp only [W, aqTotalWidth]; omega⟩
  let h₁ : Fin W := ⟨aqH1Wire w l, by simp only [W, aqH1Wire, aqTotalWidth]; omega⟩
  let h₂ : Fin W := ⟨aqH2Wire w l, by simp only [W, aqH2Wire, aqTotalWidth]; omega⟩
  let X0 : Fin W → Bool := inputState W x
  have hcl_copy : GateCode.IsClassical W (aqCopyCodes n l w) := isClassical_aqCopyCodes hnl
  have hcl_post : GateCode.IsClassical W (aqPostCodes n l w) := isClassical_aqPostCodes hw hnl
  let U : Qubits w ≃ₗᵢ[ℂ] Qubits w := Circuit.eval (Circuit.ofPhaseCodes w (V.gates n))
  let E : Qubits l →ₗᵢ[ℂ] Qubits w := embedState (V.witnessQubits n) (inputState w x)
  have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
      Circuit.ofPhaseCodes W (gs₁ ++ gs₂) =
        Circuit.ofPhaseCodes W gs₁ ++ Circuit.ofPhaseCodes W gs₂ :=
    fun _ _ => List.filterMap_append
  -- Step 1: evaluate `copy` followed by `V` on `embedState eWit X0 Ψ`
  let φ_mid : Qubits W :=
    embedState eW X0 (U (E Ψ₀)) +
    ∑ z : Fin l → Bool,
      Ψ₁.ofLp z • embedState eW (glue eT z (Function.update X0 q₀ true)) (U (E (ket z)))
  have hcopy_eval :
      Circuit.eval (Circuit.ofCodes W (aqCopyCodes n l w)) (embedState eWit X0 Ψ) =
      embedState eW X0 (E Ψ₀) +
      ∑ z : Fin l → Bool,
        Ψ₁.ofLp z • embedState eW (glue eT z (Function.update X0 q₀ true)) (E (ket z)) := by
    have hcopy_ket (b : Bool) (z : Fin l → Bool) :
        GateCode.classicalRun (aqCopyCodes n l w) (glue eWit (Fin.cons b z) X0) =
        glue eW (glue (V.witnessQubits n) z (inputState w x))
          (if b then glue eT z (Function.update X0 q₀ true) else X0) := by
      refine funext_readBit fun p => ?_
      have hhi : ∀ q, aqTmpBase w ≤ q → readBit (glue eWit (Fin.cons b z) X0) q = false := by
        intro q hq
        rw [GateCode.readBit_glue_of_forall_ne eWit _ X0 (fun i h => by
          simp only [eWit, blockEmb_apply_val] at h
          simp only [aqTmpBase] at hq; omega)]
        exact readBit_inputState_of_le (by simp only [aqTmpBase] at hq; omega)
      rw [readBit_classicalRun_aqCopyCodes hnl _ hhi p]
      by_cases hp : p < W
      · by_cases h1 : p < n
        · rw [ite_eq_right (by simp only [aqTmpBase]; omega),
            readBit_of_lt _ hp, readBit_of_lt _ hp]
          have hpe : (⟨p, hp⟩ : Fin W) = eW ⟨p, by omega⟩ := by
            ext; rw [aqWorkEmb_apply_val]; simp [aqWorkWire, h1]
          rw [hpe, glue_apply_emb,
            glue_of_not eWit _ X0 (fun i h => by
              have hval := congrArg Fin.val h
              change (eWit i).val = (aqWorkEmb (n := n) (l := l) ⟨p, by omega⟩).val at hval
              rw [aqWorkEmb_apply_val] at hval
              simp only [eWit, blockEmb_apply_val, aqWorkWire, h1, ↓reduceIte] at hval; omega),
            glue_of_not _ _ (inputState w x) (fun i h => by
              have hval := congrArg Fin.val h
              rw [V.witnessQubits_apply_val n i] at hval
              dsimp only at hval
              omega)]
          have hval : (eW ⟨p, by omega⟩).val = p := by
            change (aqWorkEmb (n := n) (l := l) ⟨p, by omega⟩).val = p
            rw [aqWorkEmb_apply_val]; simp [aqWorkWire, h1]
          simp only [X0, inputState, hval]
        · by_cases h2 : p = n
          · subst h2
            rw [ite_eq_right (by simp only [aqTmpBase]; omega),
              readBit_of_lt _ hp, readBit_of_lt _ hp]
            have hpe : (⟨n, hp⟩ : Fin W) = eWit (0 : Fin (l + 1)) := by
              ext; simp [eWit, blockEmb_apply_val]
            rw [hpe, glue_apply_emb, Fin.cons_zero,
              glue_of_not eW _ _ (fun i h => aqWorkWire_ne_n n i.val (by
                have hval := congrArg Fin.val h
                change (aqWorkEmb (n := n) (l := l) i).val = (eWit 0).val at hval
                rw [aqWorkEmb_apply_val] at hval
                simp only [eWit, blockEmb_apply_val, Fin.val_zero] at hval; omega))]
            cases b
            · rw [ite_eq_right Bool.false_ne_true, ← readBit_fin X0,
                readBit_inputState_of_le (by simp [eWit, blockEmb_apply_val, n])]
            · rw [ite_eq_left rfl, glue_of_not eT z _ (fun i h => by
                have hval := congrArg Fin.val h
                simp only [eT, eWit, blockEmb_apply_val, aqTmpBase, Fin.val_zero] at hval; omega)]
              change true = Function.update X0 q₀ true (eWit (0 : Fin (l + 1)))
              rw [show eWit (0 : Fin (l + 1)) = q₀ from hpe.symm, Function.update_self]
          · by_cases h3 : p < n + 1 + l
            · rw [ite_eq_right (by simp only [aqTmpBase]; omega),
                readBit_of_lt _ hp, readBit_of_lt _ hp]
              let j : Fin l := ⟨p - (n + 1), by omega⟩
              have hpe1 : (⟨p, hp⟩ : Fin W) = eWit j.succ := by
                ext; simp [eWit, blockEmb_apply_val, j]; omega
              have hpe2 : (⟨p, hp⟩ : Fin W) = eW (V.witnessQubits n j) := by
                ext; change p = (aqWorkEmb (n := n) (l := l) (V.witnessQubits n j)).val
                rw [aqWorkEmb_apply_val]
                simp [UniformPhaseVerifierFamily.witnessQubits_apply_val, aqWorkWire, j]
                omega
              rw [hpe1, glue_apply_emb, Fin.cons_succ, ← hpe1, hpe2, glue_apply_emb, glue_apply_emb]
            · by_cases h4 : p < aqTmpBase w
              · rw [ite_eq_right (by omega), readBit_of_lt _ hp, readBit_of_lt _ hp]
                have hpe : (⟨p, hp⟩ : Fin W) =
                    eW ⟨p - 1, by simp only [aqTmpBase] at h4; omega⟩ := by
                  ext; change p = (aqWorkEmb (n := n) (l := l) ⟨p - 1, _⟩).val
                  rw [aqWorkEmb_apply_val]
                  simp [aqWorkWire, show ¬ (p - 1 < n) by omega]; omega
                rw [hpe, glue_apply_emb,
                  glue_of_not eWit _ X0 (fun i h => by
                    have hval := congrArg Fin.val h
                    change (eWit i).val = (aqWorkEmb (n := n) (l := l) ⟨p - 1, _⟩).val at hval
                    rw [aqWorkEmb_apply_val] at hval
                    simp only [eWit, blockEmb_apply_val, aqWorkWire,
                      show ¬ (p - 1 < n) by omega, ↓reduceIte] at hval; omega),
                  glue_of_not _ _ (inputState w x) (fun i h => by
                    have hval := congrArg Fin.val h
                    rw [V.witnessQubits_apply_val n i] at hval
                    dsimp only at hval
                    have hi : i.val < l := i.isLt
                    omega),
                  ← readBit_fin X0, ← readBit_fin (inputState w x),
                  readBit_inputState_of_le (by
                    change n ≤ (aqWorkEmb (n := n) (l := l) ⟨p - 1, _⟩).val
                    rw [aqWorkEmb_apply_val]
                    simp only [aqWorkWire, show ¬ (p - 1 < n) by omega, ↓reduceIte]; omega),
                  readBit_inputState_of_le (by simp only; omega)]
              · by_cases h5 : p < aqTmpBase w + l
                · rw [ite_eq_left ⟨by omega, h5⟩, readBit_of_lt _ hp]
                  have hn_lt : n < W := by simp only [W, aqTotalWidth]; omega
                  have hs_lt : n + 1 + (p - aqTmpBase w) < W := by
                    simp only [W, aqTmpBase, aqTotalWidth] at h5 ⊢; omega
                  rw [readBit_of_lt _ hn_lt, readBit_of_lt _ hs_lt]
                  let j : Fin l := ⟨p - aqTmpBase w, by omega⟩
                  have hpn : (⟨n, hn_lt⟩ : Fin W) = eWit (0 : Fin (l + 1)) := by
                    ext; simp [eWit, blockEmb_apply_val]
                  have hps : (⟨n + 1 + (p - aqTmpBase w), hs_lt⟩ : Fin W) = eWit j.succ := by
                    ext; simp [eWit, blockEmb_apply_val, j]; omega
                  have hpt : (⟨p, hp⟩ : Fin W) = eT j := by
                    ext; simp [eT, blockEmb_apply_val, j]; omega
                  rw [hpn, glue_apply_emb, Fin.cons_zero, hps, glue_apply_emb, Fin.cons_succ,
                    glue_of_not eW _ _ (fun i h => by
                      have hval := congrArg Fin.val h
                      change (aqWorkEmb (n := n) (l := l) i).val = p at hval
                      rw [aqWorkEmb_apply_val] at hval
                      have hlt := aqWorkWire_lt (n := n) i.isLt
                      simp only [aqTmpBase] at h4; omega)]
                  cases b
                  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    rw [← readBit_fin X0, readBit_inputState_of_le (by
                      change n ≤ p; simp only [aqTmpBase] at h4; omega)]
                  · simp only [Bool.true_and, ↓reduceIte, hpt, glue_apply_emb]
                · rw [ite_eq_right (by omega), hhi p (by omega), readBit_of_lt _ hp,
                    glue_of_not eW _ _ (fun i h => by
                      have hval := congrArg Fin.val h
                      change (aqWorkEmb (n := n) (l := l) i).val = p at hval
                      rw [aqWorkEmb_apply_val] at hval
                      have hlt := aqWorkWire_lt (n := n) i.isLt
                      simp only [aqTmpBase] at h4; omega)]
                  cases b
                  · rw [ite_eq_right Bool.false_ne_true, ← readBit_fin X0,
                      readBit_inputState_of_le (by
                        change n ≤ p; simp only [aqTmpBase] at h4; omega)]
                  · rw [ite_eq_left rfl,
                      glue_of_not eT z _ (fun i h => by
                        have hval := congrArg Fin.val h
                        simp only [eT, blockEmb_apply_val] at hval; omega),
                      Function.update_of_ne (fun h => by
                        have hval := congrArg Fin.val h
                        simp only [q₀, aqTmpBase] at hval h4; omega),
                      ← readBit_fin X0, readBit_inputState_of_le (by
                        change n ≤ p; simp only [aqTmpBase] at h4; omega)]
      · have hnot_rng : ¬ (aqTmpBase w ≤ p ∧ p < aqTmpBase w + l) := by
          simp only [W, aqTmpBase, aqTotalWidth] at hp ⊢; omega
        rw [readBit_of_le _ (not_lt.mp hp), ite_eq_right hnot_rng, readBit_of_le _ (not_lt.mp hp)]
    let consEquiv : (Fin (l + 1) → Bool) ≃ Bool × (Fin l → Bool) :=
      { toFun := fun y => (y 0, Fin.tail y)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun y => Fin.cons_self_tail y
        right_inv := fun p => by ext <;> simp }
    rw [embedState_eq_sum, map_sum]
    rw [Fintype.sum_equiv consEquiv _
      (fun p : Bool × (Fin l → Bool) =>
        Ψ.ofLp (Fin.cons p.1 p.2) •
          Circuit.eval (Circuit.ofCodes W (aqCopyCodes n l w))
            (ket (glue eWit (Fin.cons p.1 p.2) X0)))
      (fun y => by simp [consEquiv])]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1
    · rw [embedState_eq_sum (V.witnessQubits n), map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, Circuit.eval_ofCodes_ket hcl_copy, hcopy_ket false z,
        ite_eq_right Bool.false_ne_true, embedState_ket]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [Circuit.eval_ofCodes_ket hcl_copy, hcopy_ket true z, ite_eq_left rfl]
      simp [Ψ₁, E, embedState_ket]
  -- Step 2: evaluate `V` (relabelled onto `eW`) on `hcopy_eval`
  have hv_eval :
      Circuit.eval (Circuit.ofPhaseCodes W
        ((aqCopyCodes n l w).map (fun g => (false, g)) ++
          (V.gates n).map (PhaseGateCode.relabel (aqWorkWire n))))
        (embedState eWit X0 Ψ) = φ_mid := by
    have hrel : Circuit.ofPhaseCodes W ((V.gates n).map (PhaseGateCode.relabel (aqWorkWire n))) =
        (Circuit.ofPhaseCodes w (V.gates n)).mapWires eW :=
      Circuit.ofPhaseCodes_map_relabel eW (aqWorkWire n) (fun _ => rfl) (V.wellFormed n)
    rw [hof_app, Circuit.eval_append, Circuit.ofPhaseCodes_map, hcopy_eval, hrel,
      map_add, map_sum, Circuit.eval_mapWires_embedState]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, Circuit.eval_mapWires_embedState]
  -- Step 3: evaluate `H(h₁), H(h₂)` on `φ_mid`
  have hmid_zero (q : Fin W) (hq_off : ∀ i : Fin w, eW i ≠ q)
      (hq_notT : ∀ j : Fin l, eT j ≠ q) (hq_neq0 : q ≠ q₀) (hq_ge : n ≤ q.val)
      (Z : Fin W → Bool) (hZq : Z q = true) : φ_mid.ofLp Z = 0 := by
    have hX0q : X0 q = false := by
      rw [← readBit_fin X0]; exact readBit_inputState_of_le hq_ge
    simp only [φ_mid, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embedState_apply]
    have h1 : ¬ AgreeOff eW Z X0 := fun hA => by
      have := hA q hq_off; rw [hZq, hX0q] at this; exact Bool.noConfusion this
    rw [ite_eq_right h1, zero_add]
    refine Finset.sum_eq_zero fun z _ => ?_
    have h2 : ¬ AgreeOff eW Z (glue eT z (Function.update X0 q₀ true)) := fun hA => by
      have := hA q hq_off
      rw [hZq, glue_of_not eT z _ hq_notT, Function.update_of_ne hq_neq0, hX0q] at this
      exact Bool.noConfusion this
    rw [ite_eq_right h2, mul_zero]
  have hh1_ne : ∀ i : Fin w, eW i ≠ h₁ := fun i h => by
    have hval := congrArg Fin.val h; have := aqWorkWire_lt (n := n) i.isLt
    rw [aqWorkEmb_apply_val] at hval; simp only [h₁, aqH1Wire] at hval; omega
  have hh2_ne : ∀ i : Fin w, eW i ≠ h₂ := fun i h => by
    have hval := congrArg Fin.val h; have := aqWorkWire_lt (n := n) i.isLt
    rw [aqWorkEmb_apply_val] at hval; simp only [h₂, aqH2Wire] at hval; omega
  have hh1_notT : ∀ j : Fin l, eT j ≠ h₁ := fun j h => by
    have hval := congrArg Fin.val h
    simp only [eT, h₁, blockEmb_apply_val, aqTmpBase, aqH1Wire] at hval; omega
  have hh2_notT : ∀ j : Fin l, eT j ≠ h₂ := fun j h => by
    have hval := congrArg Fin.val h
    simp only [eT, h₂, blockEmb_apply_val, aqTmpBase, aqH2Wire] at hval; omega
  have hh1_neq0 : h₁ ≠ q₀ := fun h => by
    have := congrArg Fin.val h; simp only [h₁, q₀, aqH1Wire] at this; omega
  have hh2_neq0 : h₂ ≠ q₀ := fun h => by
    have := congrArg Fin.val h; simp only [h₂, q₀, aqH2Wire] at this; omega
  have hh12_ne : h₁ ≠ h₂ := fun h => by
    have := congrArg Fin.val h; simp only [h₁, h₂, aqH1Wire, aqH2Wire] at this; omega
  let φ_had : Qubits W :=
    Circuit.eval (Circuit.ofCodes W [(true, aqH1Wire w l, []), (true, aqH2Wire w l, [])]) φ_mid
  have hhad_apply (Z : Fin W → Bool) :
      φ_had.ofLp Z =
        (1 / 2 : ℂ) * φ_mid.ofLp (Function.update (Function.update Z h₂ false) h₁ false) := by
    have hsplit : Circuit.ofCodes W [(true, aqH1Wire w l, []), (true, aqH2Wire w l, [])] =
        Circuit.ofCodes W [(true, aqH1Wire w l, [])] ++
        Circuit.ofCodes W [(true, aqH2Wire w l, [])] :=
      List.filterMap_append (l := [(true, aqH1Wire w l, [])]) (l' := [(true, aqH2Wire w l, [])])
    dsimp only [φ_had]
    rw [hsplit, Circuit.eval_append]
    have h1_zero : ∀ Y : Fin W → Bool, Y h₁ = true → φ_mid.ofLp Y = 0 :=
      hmid_zero h₁ hh1_ne hh1_notT hh1_neq0 (by simp only [h₁, aqH1Wire]; omega)
    have h2_zero : ∀ Y : Fin W → Bool, Y h₂ = true →
        (Circuit.eval (Circuit.ofCodes W [(true, aqH1Wire w l, [])]) φ_mid).ofLp Y = 0 := by
      intro Y hY2
      rw [eval_hadamard_zero h₁.isLt φ_mid h1_zero Y]
      have hupd2 : Function.update Y h₁ false h₂ = true := by
        rw [Function.update_of_ne hh12_ne.symm, hY2]
      rw [hmid_zero h₂ hh2_ne hh2_notT hh2_neq0 (by simp only [h₂, aqH2Wire]; omega) _ hupd2,
        mul_zero]
    rw [eval_hadamard_zero h₂.isLt _ h2_zero Z, eval_hadamard_zero h₁.isLt φ_mid h1_zero]
    have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← mul_assoc, hhalf]
  -- Step 4: evaluate postprocessing and compute `acceptProb`
  have hfull_state :
      Circuit.eval (Circuit.ofPhaseCodes W ((addQuarterEigenvalueVerifier V).gates n))
        (embedState eWit X0 Ψ) =
      Circuit.eval (Circuit.ofCodes W (aqPostCodes n l w)) φ_had := by
    change Circuit.eval (Circuit.ofPhaseCodes W (aqCodes n l w (V.gates n))) _ = _
    unfold aqCodes
    rw [hof_app, hof_app, Circuit.eval_append, Circuit.eval_append, hv_eval]
    have hhad_eq : Circuit.ofPhaseCodes W
        [(false, (true, aqH1Wire w l, [])), (false, (true, aqH2Wire w l, []))] =
        Circuit.ofCodes W [(true, aqH1Wire w l, []), (true, aqH2Wire w l, [])] := by
      simpa using (Circuit.ofPhaseCodes_map (m := W)
        [(true, aqH1Wire w l, []), (true, aqH2Wire w l, [])])
    rw [hhad_eq, Circuit.ofPhaseCodes_map]
  change measureProb (Circuit.eval (Circuit.ofPhaseCodes W
    ((addQuarterEigenvalueVerifier V).gates n))
    (embedState eWit X0 Ψ)) (accepting W) = _
  rw [hfull_state, measureProb_classical_eq_sum (aqPostCodes n l w) hcl_post φ_had]
  let σ : (Fin W → Bool) → (Fin W → Bool) := GateCode.classicalRun (aqPostCodes n l w)
  have hσ_fwd (Z : Fin W → Bool) : σ Z = GateCode.classicalRun (aqPostCodes n l w) Z := rfl
  have hmid_apply (Z : Fin W → Bool) :
      φ_mid.ofLp Z =
        if Z q₀ = false then
          if AgreeOff eW Z X0 then (U (E Ψ₀)).ofLp (Z ∘ eW) else 0
        else
          if AgreeOff eW Z (glue eT (Z ∘ eT) (Function.update X0 q₀ true)) then
            Ψ₁.ofLp (Z ∘ eT) * (U (E (ket (Z ∘ eT)))).ofLp (Z ∘ eW)
          else 0 := by
    have hX0q0 : X0 q₀ = false := by
      rw [← readBit_fin X0]; exact readBit_inputState_of_le le_rfl
    have hq0_off : ∀ i : Fin w, eW i ≠ q₀ := fun i h =>
      aqWorkWire_ne_n n i.val (by have := congrArg Fin.val h; rwa [aqWorkEmb_apply_val] at this)
    have hq0_notT : ∀ j : Fin l, eT j ≠ q₀ := fun j h => by
      have := congrArg Fin.val h; simp only [eT, q₀, blockEmb_apply_val, aqTmpBase] at this; omega
    simp only [φ_mid, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embedState_apply]
    cases hZq0 : Z q₀
    · simp only [↓reduceIte]
      have hsum0 : ∑ z : Fin l → Bool, Ψ₁.ofLp z *
          (if AgreeOff eW Z (glue eT z (Function.update X0 q₀ true)) then
            (U (E (ket z))).ofLp (Z ∘ eW) else 0) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        have hna : ¬ AgreeOff eW Z (glue eT z (Function.update X0 q₀ true)) := fun hA => by
          have := hA q₀ hq0_off
          rw [hZq0, glue_of_not eT z _ hq0_notT, Function.update_self] at this
          exact Bool.noConfusion this
        rw [ite_eq_right hna, mul_zero]
      rw [hsum0, add_zero]
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have h0 : ¬ AgreeOff eW Z X0 := fun hA => by
        have := hA q₀ hq0_off; rw [hZq0, hX0q0] at this; exact Bool.noConfusion this
      rw [ite_eq_right h0, zero_add, Finset.sum_eq_single (Z ∘ eT)]
      · split_ifs <;> simp
      · intro z _ hz
        have hna : ¬ AgreeOff eW Z (glue eT z (Function.update X0 q₀ true)) := fun hA => by
          apply hz; funext j
          have hj_off : ∀ i : Fin w, eW i ≠ eT j := fun i h => by
            have hval := congrArg Fin.val h; have := aqWorkWire_lt (n := n) i.isLt
            rw [aqWorkEmb_apply_val] at hval
            simp only [eT, blockEmb_apply_val, aqTmpBase] at hval; omega
          have := hA (eT j) hj_off
          rw [glue_apply_emb] at this
          exact this.symm
        rw [ite_eq_right hna, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  let stripH (Z : Fin W → Bool) : Fin W → Bool :=
    Function.update (Function.update Z h₂ false) h₁ false
  have hnorm_had (Z : Fin W → Bool) :
      ‖φ_had.ofLp Z‖ ^ 2 = (1 / 4 : ℝ) * ‖φ_mid.ofLp (stripH Z)‖ ^ 2 := by
    rw [hhad_apply Z, norm_mul, mul_pow]
    have h12 : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [h12]
  have hterm_split (Z : Fin W → Bool) :
      (if σ Z ∈ accepting W then ‖φ_had.ofLp Z‖ ^ 2 else 0) =
      (if Z q₀ = false ∧ AgreeOff eW (stripH Z) X0 ∧ Z (eW ⟨0, hw⟩) = true then
        (1 / 4 : ℝ) * ‖(U (E Ψ₀)).ofLp (Z ∘ eW)‖ ^ 2 else 0) +
      (if Z q₀ = true ∧
          AgreeOff eW (stripH Z) (glue eT (fun _ => true) (Function.update X0 q₀ true))
          ∧ Z h₁ = true ∧ Z h₂ = true then
        (1 / 4 : ℝ) * (‖Ψ₁.ofLp (fun _ => true)‖ ^ 2 *
          ‖(U (E (ket (fun _ => true)))).ofLp (Z ∘ eW)‖ ^ 2) else 0) := by
    have hstrip_q0 : stripH Z q₀ = Z q₀ := by
      simp only [stripH, Function.update_of_ne hh1_neq0.symm, Function.update_of_ne hh2_neq0.symm]
    have hstrip_eW : stripH Z ∘ eW = Z ∘ eW := by
      funext i
      simp only [Function.comp_apply, stripH,
        Function.update_of_ne (hh1_ne i), Function.update_of_ne (hh2_ne i)]
    have hstrip_eT : stripH Z ∘ eT = Z ∘ eT := by
      funext j
      simp only [Function.comp_apply, stripH,
        Function.update_of_ne (hh1_notT j), Function.update_of_ne (hh2_notT j)]
    have hhi_Z : AgreeOff eW (stripH Z) X0 ∨
        AgreeOff eW (stripH Z) (glue eT (Z ∘ eT) (Function.update X0 q₀ true)) →
        ∀ p, aqChainBase w l ≤ p → readBit Z p = false := by
      intro hA p hp
      by_cases hpW : p < W
      · rw [readBit_of_lt _ hpW]
        let q : Fin W := ⟨p, hpW⟩
        have hq_off : ∀ i : Fin w, eW i ≠ q := fun i h => by
          have hval := congrArg Fin.val h; have := aqWorkWire_lt (n := n) i.isLt
          rw [aqWorkEmb_apply_val] at hval; simp only [q, aqChainBase] at hval hp; omega
        have hq_h1 : q ≠ h₁ := fun h => by
          have := congrArg Fin.val h; simp only [q, h₁, aqH1Wire, aqChainBase] at this hp; omega
        have hq_h2 : q ≠ h₂ := fun h => by
          have := congrArg Fin.val h; simp only [q, h₂, aqH2Wire, aqChainBase] at this hp; omega
        have hq_T : ∀ j : Fin l, eT j ≠ q := fun j h => by
          have := congrArg Fin.val h
          simp only [eT, q, blockEmb_apply_val, aqTmpBase, aqChainBase] at this hp; omega
        have hq_q0 : q ≠ q₀ := fun h => by
          have := congrArg Fin.val h; simp only [q, q₀, aqChainBase] at this hp; omega
        have hst : stripH Z q = Z q := by
          simp only [stripH, Function.update_of_ne hq_h1, Function.update_of_ne hq_h2]
        have hX0q : X0 q = false := by
          rw [← readBit_fin X0]; exact readBit_inputState_of_le (by
            simp only [q, aqChainBase] at hp ⊢; omega)
        rcases hA with hA | hA
        · have := hA q hq_off; rw [hst, hX0q] at this; exact this
        · have := hA q hq_off
          rw [hst, glue_of_not eT _ _ hq_T, Function.update_of_ne hq_q0, hX0q] at this
          exact this
      · exact readBit_of_le _ (not_lt.mp hpW)
    rw [hnorm_had Z, hmid_apply (stripH Z), hstrip_q0, hstrip_eW, hstrip_eT]
    cases hZq0 : Z q₀
    · simp only [↓reduceIte, Bool.false_eq_true, false_and, add_zero]
      by_cases hA : AgreeOff eW (stripH Z) X0
      · rw [ite_eq_left hA]
        have hsig : σ Z ∈ accepting W ↔ Z (eW ⟨0, hw⟩) = true := by
          rw [mem_accepting hW0, ← readBit_of_lt (σ Z) hW0, hσ_fwd Z,
            readBit_classicalRun_aqPostCodes_zero hw hnl Z (hhi_Z (Or.inl hA))]
          have hZn : readBit Z n = false := by rw [readBit_of_lt _ q₀.isLt]; exact hZq0
          have hZ0 : readBit Z (aqWorkWire n 0) = Z (eW ⟨0, hw⟩) := by
            change readBit Z (eW ⟨0, hw⟩).val = _; exact readBit_fin Z (eW ⟨0, hw⟩)
          rw [hZn, hZ0]; simp
        by_cases h0t : Z (eW ⟨0, hw⟩) = true
        · rw [ite_eq_left (hsig.mpr h0t), ite_eq_left ⟨trivial, hA, h0t⟩]
        · rw [ite_eq_right (mt hsig.mp h0t), ite_eq_right (fun h => h0t h.2.2)]
      · rw [ite_eq_right hA, norm_zero, zero_pow two_ne_zero, mul_zero, ite_self,
          ite_eq_right (fun h => hA h.2.1)]
    · simp only [Bool.true_eq_false, ↓reduceIte, false_and, zero_add]
      by_cases hA : AgreeOff eW (stripH Z) (glue eT (Z ∘ eT) (Function.update X0 q₀ true))
      · rw [ite_eq_left hA]
        have hsig : σ Z ∈ accepting W ↔
            ((Z ∘ eT) = fun _ => true) ∧ Z h₁ = true ∧ Z h₂ = true := by
          rw [mem_accepting hW0, ← readBit_of_lt (σ Z) hW0, hσ_fwd Z,
            readBit_classicalRun_aqPostCodes_zero hw hnl Z (hhi_Z (Or.inr hA))]
          have hZn : readBit Z n = true := by rw [readBit_of_lt _ q₀.isLt]; exact hZq0
          have hZh1 : readBit Z (aqH1Wire w l) = Z h₁ := readBit_of_lt _ h₁.isLt
          have hZh2 : readBit Z (aqH2Wire w l) = Z h₂ := readBit_of_lt _ h₂.isLt
          have hall : ((List.range l).all fun i => readBit Z (aqTmpBase w + i)) = true ↔
              (Z ∘ eT) = fun _ => true := by
            simp only [List.all_eq_true, List.mem_range, funext_iff, Function.comp_apply]
            constructor
            · intro h i
              have h1 := h i.val i.isLt
              have hval : aqTmpBase w + i.val = (eT i).val := by
                simp [eT, blockEmb_apply_val]; omega
              rwa [hval, readBit_fin Z (eT i)] at h1
            · intro h i hi
              have hval : aqTmpBase w + i = (eT ⟨i, hi⟩).val := by
                simp [eT, blockEmb_apply_val]; omega
              rw [hval, readBit_fin Z (eT ⟨i, hi⟩)]
              exact h ⟨i, hi⟩
          rw [hZn, hZh1, hZh2]
          simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.xor_false,
            Bool.and_eq_true, hall, and_assoc]
        have hZT_of (hA1 : AgreeOff eW (stripH Z)
            (glue eT (fun _ => true) (Function.update X0 q₀ true))) : Z ∘ eT = fun _ => true :=
          funext fun j => by
            have hj_off : ∀ i : Fin w, eW i ≠ eT j := fun i h => by
              have hval := congrArg Fin.val h; have := aqWorkWire_lt (n := n) i.isLt
              rw [aqWorkEmb_apply_val] at hval
              simp only [eT, blockEmb_apply_val, aqTmpBase] at hval
              omega
            have := hA1 (eT j) hj_off
            rw [show stripH Z (eT j) = Z (eT j) from by
              simp only [stripH, Function.update_of_ne (hh1_notT j),
                Function.update_of_ne (hh2_notT j)], glue_apply_emb] at this
            exact this
        by_cases hcond : ((Z ∘ eT) = fun _ => true) ∧ Z h₁ = true ∧ Z h₂ = true
        · rw [ite_eq_left (hsig.mpr hcond), hcond.1, ite_eq_left ⟨trivial, hcond.1 ▸ hA, hcond.2⟩,
            norm_mul, mul_pow]
        · rw [ite_eq_right (mt hsig.mp hcond), ite_eq_right]
          rintro ⟨_, hA1, hh1t, hh2t⟩; exact hcond ⟨hZT_of hA1, hh1t, hh2t⟩
      · rw [ite_eq_right hA, norm_zero, zero_pow two_ne_zero, mul_zero, ite_self, ite_eq_right]
        rintro ⟨_, hA1, _, _⟩
        have hZT : Z ∘ eT = fun _ => true := funext fun j => by
          have hj_off : ∀ i : Fin w, eW i ≠ eT j := fun i h => by
            have hval := congrArg Fin.val h; have := aqWorkWire_lt (n := n) i.isLt
            rw [aqWorkEmb_apply_val] at hval; simp only [eT, blockEmb_apply_val, aqTmpBase] at hval
            omega
          have := hA1 (eT j) hj_off
          rw [show stripH Z (eT j) = Z (eT j) from by
            simp only [stripH, Function.update_of_ne (hh1_notT j),
              Function.update_of_ne (hh2_notT j)], glue_apply_emb] at this
          exact this
        exact hA (hZT.symm ▸ hA1)
  change (∑ Z : Fin W → Bool, if σ Z ∈ accepting W then ‖φ_had.ofLp Z‖ ^ 2 else 0) = _
  simp_rw [hterm_split, Finset.sum_add_distrib]
  congr 1
  · have hreidx :
        ∑ Z : Fin W → Bool,
          (if Z q₀ = false ∧ AgreeOff eW (stripH Z) X0 ∧ Z (eW ⟨0, hw⟩) = true then
            (1 / 4 : ℝ) * ‖(U (E Ψ₀)).ofLp (Z ∘ eW)‖ ^ 2 else 0) =
        ∑ p : Bool × Bool, ∑ Z : Fin W → Bool,
          if AgreeOff eW Z (Function.update (Function.update X0 h₂ p.2) h₁ p.1) then
            if Z (eW ⟨0, hw⟩) = true then
              (1 / 4 : ℝ) * ‖(U (E Ψ₀)).ofLp (Z ∘ eW)‖ ^ 2 else 0
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Z _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      have hcond_iff (b₁ b₂ : Bool) :
          AgreeOff eW Z (Function.update (Function.update X0 h₂ b₂) h₁ b₁) ↔
            Z q₀ = false ∧ AgreeOff eW (stripH Z) X0 ∧ Z h₁ = b₁ ∧ Z h₂ = b₂ := by
        have hX0q0 : X0 q₀ = false := by
          rw [← readBit_fin X0]; exact readBit_inputState_of_le le_rfl
        have hq0_off : ∀ i : Fin w, eW i ≠ q₀ := fun i h =>
          aqWorkWire_ne_n n i.val (by have := congrArg Fin.val h; rwa [aqWorkEmb_apply_val] at this)
        constructor
        · intro hA
          have h1 := hA h₁ hh1_ne; rw [Function.update_self] at h1
          have h2 := hA h₂ hh2_ne
          rw [Function.update_of_ne hh12_ne.symm, Function.update_self] at h2
          have h0 := hA q₀ hq0_off
          rw [Function.update_of_ne hh1_neq0.symm, Function.update_of_ne hh2_neq0.symm, hX0q0] at h0
          refine ⟨h0, fun q hq => ?_, h1, h2⟩
          by_cases hq1 : q = h₁
          · subst hq1
            simp only [stripH, Function.update_self]
            rw [← readBit_fin X0, readBit_inputState_of_le (by simp only [h₁, aqH1Wire]; omega)]
          · by_cases hq2 : q = h₂
            · subst hq2
              simp only [stripH, Function.update_of_ne hh12_ne.symm, Function.update_self]
              rw [← readBit_fin X0, readBit_inputState_of_le (by simp only [h₂, aqH2Wire]; omega)]
            · have := hA q hq
              simp only [stripH, Function.update_of_ne hq1, Function.update_of_ne hq2] at this ⊢
              exact this
        · rintro ⟨_, hA, h1, h2⟩ q hq
          by_cases hq1 : q = h₁
          · subst hq1; simp [h1]
          · by_cases hq2 : q = h₂
            · subst hq2; simp [Function.update_of_ne hh12_ne.symm, h2]
            · have := hA q hq
              simp only [stripH, Function.update_of_ne hq1, Function.update_of_ne hq2] at this ⊢
              exact this
      simp_rw [hcond_iff]
      cases hZq0 : Z q₀ <;> cases hZh1 : Z h₁ <;> cases hZh2 : Z h₂ <;>
        by_cases hA : AgreeOff eW (stripH Z) X0 <;> by_cases h0t : Z (eW ⟨0, hw⟩) = true <;>
        simp [hA, h0t]
    rw [hreidx]
    have hinner (p : Bool × Bool) :
        ∑ Z : Fin W → Bool,
          (if AgreeOff eW Z (Function.update (Function.update X0 h₂ p.2) h₁ p.1) then
            if Z (eW ⟨0, hw⟩) = true then
              (1 / 4 : ℝ) * ‖(U (E Ψ₀)).ofLp (Z ∘ eW)‖ ^ 2 else 0
          else 0) = (1 / 4 : ℝ) * V.acceptProb x Ψ₀ := by
      have hcomp := sum_agreeOff_comp eW (Function.update (Function.update X0 h₂ p.2) h₁ p.1)
        (fun u : Fin w → Bool => if u ⟨0, hw⟩ = true then (1 / 4 : ℝ) * ‖(U (E Ψ₀)).ofLp u‖ ^ 2
          else 0)
      have hacc : ∑ u : Fin w → Bool,
          (if u ⟨0, hw⟩ = true then (1 / 4 : ℝ) * ‖(U (E Ψ₀)).ofLp u‖ ^ 2 else 0) =
          (1 / 4 : ℝ) * ∑ u ∈ accepting w, ‖(U (E Ψ₀)).ofLp u‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.univ_inter (accepting w), ← Finset.sum_ite_mem]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [mem_accepting hw]
      exact hcomp.trans hacc
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    ring
  · let base1 : Fin W → Bool :=
      Function.update (Function.update
        (glue eT (fun _ => true) (Function.update X0 q₀ true)) h₂ true) h₁ true
    have hcond1 (Z : Fin W → Bool) :
        AgreeOff eW Z base1 ↔
          Z q₀ = true ∧
          AgreeOff eW (stripH Z) (glue eT (fun _ => true) (Function.update X0 q₀ true)) ∧
          Z h₁ = true ∧ Z h₂ = true := by
      have hq0_off : ∀ i : Fin w, eW i ≠ q₀ := fun i h =>
        aqWorkWire_ne_n n i.val (by have := congrArg Fin.val h; rwa [aqWorkEmb_apply_val] at this)
      have hq0_notT : ∀ j : Fin l, eT j ≠ q₀ := fun j h => by
        have := congrArg Fin.val h; simp only [eT, q₀, blockEmb_apply_val, aqTmpBase] at this; omega
      constructor
      · intro hA
        have h1 := hA h₁ hh1_ne; simp only [base1, Function.update_self] at h1
        have h2 := hA h₂ hh2_ne
        simp only [base1, Function.update_of_ne hh12_ne.symm, Function.update_self] at h2
        have h0 := hA q₀ hq0_off
        simp only [base1, Function.update_of_ne hh1_neq0.symm, Function.update_of_ne hh2_neq0.symm,
          glue_of_not eT _ _ hq0_notT, Function.update_self] at h0
        refine ⟨h0, fun q hq => ?_, h1, h2⟩
        by_cases hq1 : q = h₁
        · subst hq1
          simp only [stripH, Function.update_self, glue_of_not eT _ _ hh1_notT,
            Function.update_of_ne hh1_neq0]
          rw [← readBit_fin X0, readBit_inputState_of_le (by simp only [h₁, aqH1Wire]; omega)]
        · by_cases hq2 : q = h₂
          · subst hq2
            simp only [stripH, Function.update_of_ne hh12_ne.symm, Function.update_self,
              glue_of_not eT _ _ hh2_notT, Function.update_of_ne hh2_neq0]
            rw [← readBit_fin X0, readBit_inputState_of_le (by simp only [h₂, aqH2Wire]; omega)]
          · have := hA q hq
            simp only [base1, stripH, Function.update_of_ne hq1,
              Function.update_of_ne hq2] at this ⊢
            exact this
      · rintro ⟨_, hA, h1, h2⟩ q hq
        by_cases hq1 : q = h₁
        · subst hq1; simp [base1, h1]
        · by_cases hq2 : q = h₂
          · subst hq2; simp [base1, Function.update_of_ne hh12_ne.symm, h2]
          · have := hA q hq
            simp only [base1, stripH, Function.update_of_ne hq1,
              Function.update_of_ne hq2] at this ⊢
            exact this
    refine (Finset.sum_congr rfl fun Z _ => if_congr (hcond1 Z).symm rfl rfl).trans ?_
    rw [sum_agreeOff_comp eW base1 (fun u : Fin w → Bool =>
      (1 / 4 : ℝ) * (‖Ψ₁.ofLp (fun _ => true)‖ ^ 2 * ‖(U (E (ket (fun _ => true)))).ofLp u‖ ^ 2))]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq,
      LinearIsometryEquiv.norm_map, LinearIsometry.norm_map,
      show ‖ket (fun _ : Fin l => true)‖ = 1 from norm_ket _, one_pow, mul_one]

/-- Helper embedding `|0⟩ ⊗ φ : Qubits l →ₗᵢ[ℂ] Qubits (l + 1)`. -/
private noncomputable def embedZeroSlice (l : ℕ) : Qubits l →ₗᵢ[ℂ] Qubits (l + 1) where
  toFun φ := WithLp.toLp 2 fun y => if y 0 = false then φ.ofLp (Fin.tail y) else 0
  map_add' u v := by ext y; cases hy : y 0 <;> simp [hy]
  map_smul' c u := by ext y; cases hy : y 0 <;> simp [hy]
  norm_map' φ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    let e : (Fin (l + 1) → Bool) ≃ Bool × (Fin l → Bool) :=
      { toFun := fun y => (y 0, Fin.tail y)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun y => Fin.cons_self_tail y
        right_inv := fun p => by ext <;> simp }
    rw [Fintype.sum_equiv e _
      (fun p : Bool × (Fin l → Bool) => if p.1 = false then ‖φ.ofLp p.2‖ ^ 2 else 0)
      (fun y => by cases hy : y 0 <;> simp [e, hy]),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp

/-- Exact action of `(addQuarterEigenvalueVerifier V).acceptOp x` on `|0⟩ ⊗ φ` and `|1⟩ ⊗ |z⟩`. -/
private theorem acceptOp_addQuarterEigenvalueVerifier (V : UniformPhaseVerifierFamily)
    (x : List Bool) :
    let l := V.witnessLength x.length
    let A : Qubits (l + 1) →ₗ[ℂ] Qubits (l + 1) := (addQuarterEigenvalueVerifier V).acceptOp x
    (∀ φ : Qubits l, A (embedZeroSlice l φ) = embedZeroSlice l (V.acceptOp x φ)) ∧
    (∀ z : Fin l → Bool,
      A (ket (Fin.cons true z)) =
        ((if z = fun _ => true then (1 / 4 : ℝ) else 0 : ℝ) : ℂ) • ket (Fin.cons true z)) := by
  intro l A
  let ι₀ : Qubits l →ₗᵢ[ℂ] Qubits (l + 1) := embedZeroSlice l
  let onesKet : Qubits (l + 1) := ket (Fin.cons true (fun _ : Fin l => true))
  let P_ones : Qubits (l + 1) →ₗ[ℂ] Qubits (l + 1) :=
    ((1 / 4 : ℂ)) • (LinearMap.toSpanSingleton ℂ (Qubits (l + 1)) onesKet).comp
      (innerSL ℂ onesKet).toLinearMap
  let B : Qubits (l + 1) →ₗ[ℂ] Qubits (l + 1) :=
    ι₀.toLinearMap ∘ₗ V.acceptOp x ∘ₗ ι₀.toLinearMap.adjoint + P_ones
  have hι₀_adj (Ψ : Qubits (l + 1)) :
      ι₀.toLinearMap.adjoint Ψ = WithLp.toLp 2 fun z => Ψ.ofLp (Fin.cons false z) := by
    apply ext_inner_left ℂ
    intro φ
    rw [LinearMap.adjoint_inner_right]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    let e : (Fin (l + 1) → Bool) ≃ Bool × (Fin l → Bool) :=
      { toFun := fun y => (y 0, Fin.tail y)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun y => Fin.cons_self_tail y
        right_inv := fun p => by ext <;> simp }
    rw [Fintype.sum_equiv e _
      (fun p : Bool × (Fin l → Bool) =>
        Ψ.ofLp (Fin.cons p.1 p.2) * star (if p.1 = false then φ.ofLp p.2 else 0))
      (fun y => by
        have h : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
        simp only [e, Equiv.coe_fn_mk, h]
        change Ψ.ofLp y * star ((embedZeroSlice l φ).ofLp y) = _
        cases hy : y 0 <;> simp [embedZeroSlice, hy]),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp
  have hB_symm : B.IsSymmetric := by
    intro u v
    have h1 : (ι₀.toLinearMap ∘ₗ V.acceptOp x ∘ₗ ι₀.toLinearMap.adjoint).IsSymmetric := by
      intro a b
      change inner ℂ (ι₀.toLinearMap (V.acceptOp x (ι₀.toLinearMap.adjoint a))) b =
        inner ℂ a (ι₀.toLinearMap (V.acceptOp x (ι₀.toLinearMap.adjoint b)))
      rw [← LinearMap.adjoint_inner_right ι₀.toLinearMap,
        ← LinearMap.adjoint_inner_left ι₀.toLinearMap]
      exact V.isSymmetric_acceptOp x _ _
    have h2 : P_ones.IsSymmetric := by
      intro a b
      simp only [P_ones, LinearMap.smul_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply,
        inner_smul_left, inner_smul_right]
      have hconj : (starRingEnd ℂ) (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
        rw [map_div₀, map_one, map_ofNat]
      rw [hconj, ← inner_conj_symm a onesKet]
      ring
    exact (h1.add h2) u v
  have heq_of_re_inner {T S : Qubits (l + 1) →ₗ[ℂ] Qubits (l + 1)}
      (hT : T.IsSymmetric) (hS : S.IsSymmetric)
      (h : ∀ u, RCLike.re (inner ℂ u (T u)) = RCLike.re (inner ℂ u (S u))) : T = S := by
    have hsub : ∀ u, inner ℂ u ((T - S) u) = 0 := fun u => by
      have him : ∀ {M : Qubits (l + 1) →ₗ[ℂ] Qubits (l + 1)}, M.IsSymmetric →
          (inner ℂ u (M u)).im = 0 := fun {M} hM => by
        have hc : (starRingEnd ℂ) (inner ℂ u (M u)) = inner ℂ u (M u) := by
          rw [inner_conj_symm, hM u u]
        have := congrArg Complex.im hc; simp only [Complex.conj_im] at this; linarith
      have he : inner ℂ u (T u) = inner ℂ u (S u) :=
        Complex.ext (h u) (by rw [him hT, him hS])
      simp [LinearMap.sub_apply, inner_sub_right, he]
    have hpol : ∀ u v, inner ℂ u ((T - S) v) = 0 := fun u v => by
      let D := T - S
      have h1 := hsub (u + v); have h2 := hsub (u - v)
      have h3 := hsub (u + Complex.I • v); have h4 := hsub (u - Complex.I • v)
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I] at h1 h2 h3 h4
      have h4eq : (4 : ℂ) * inner ℂ u (D v) = 0 := by
        linear_combination h1 - h2 - Complex.I * h3 + Complex.I * h4 +
          (2 * inner ℂ u (D v) - 2 * inner ℂ v (D u)) * Complex.I_sq
      exact (mul_eq_zero.mp h4eq).resolve_left (by norm_num)
    apply LinearMap.ext; intro v
    have hv := hpol ((T - S) v) v
    rw [inner_self_eq_zero] at hv; exact sub_eq_zero.mp hv
  have hAB : A = B := by
    refine heq_of_re_inner ((addQuarterEigenvalueVerifier V).isSymmetric_acceptOp x) hB_symm ?_
    intro Ψ
    have hre : RCLike.re (inner ℂ Ψ (A Ψ)) = (addQuarterEigenvalueVerifier V).acceptProb x Ψ :=
      (addQuarterEigenvalueVerifier V).re_inner_acceptOp x Ψ
    rw [hre, acceptProb_addQuarterEigenvalueVerifier]
    simp only [B, LinearMap.add_apply, inner_add_right, map_add]
    congr 1
    · change V.acceptProb x _ =
        RCLike.re (inner ℂ Ψ (ι₀.toLinearMap (V.acceptOp x (ι₀.toLinearMap.adjoint Ψ))))
      rw [← LinearMap.adjoint_inner_left ι₀.toLinearMap, hι₀_adj Ψ, V.re_inner_acceptOp]
    · simp only [P_ones, LinearMap.smul_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply,
        inner_smul_right]
      have hinner_ones : inner ℂ onesKet Ψ = Ψ.ofLp (Fin.cons true (fun _ : Fin l => true)) := by
        simp only [onesKet, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rw [Finset.sum_eq_single (Fin.cons true (fun _ : Fin l => true))]
        · simp [ket_apply]
        · intro y _ hne; simp [ket_apply, hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [show inner ℂ Ψ onesKet = (starRingEnd ℂ) (inner ℂ onesKet Ψ) from
          (inner_conj_symm Ψ onesKet).symm,
        hinner_ones,
        show Ψ.ofLp (Fin.cons true (fun _ : Fin l => true)) *
            (starRingEnd ℂ) (Ψ.ofLp (Fin.cons true (fun _ : Fin l => true))) =
          ((‖Ψ.ofLp (Fin.cons true (fun _ : Fin l => true))‖ ^ 2 : ℝ) : ℂ) by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
        RCLike.re_to_complex, Complex.ofReal_re]
  rw [hAB]
  refine ⟨fun φ => ?_, fun z => ?_⟩
  · simp only [B, LinearMap.add_apply, LinearMap.comp_apply]
    have hadj : ι₀.toLinearMap.adjoint (ι₀ φ) = φ := by
      rw [hι₀_adj]; ext z; simp [ι₀, embedZeroSlice]
    have hP0 : P_ones (ι₀ φ) = 0 := by
      simp only [P_ones, LinearMap.smul_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply]
      have hzero : inner ℂ onesKet (ι₀ φ) = 0 := by
        simp only [onesKet, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rw [Finset.sum_eq_single (Fin.cons true (fun _ : Fin l => true))]
        · simp [ι₀, embedZeroSlice]
        · intro y _ hne; simp [ket_apply, hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hzero, zero_smul, smul_zero]
    rw [hadj, hP0, add_zero]; rfl
  · simp only [B, LinearMap.add_apply, LinearMap.comp_apply]
    have hadj0 : ι₀.toLinearMap.adjoint (ket (Fin.cons true z)) = 0 := by
      rw [hι₀_adj]; ext y
      have hne : (Fin.cons false y : Fin (l + 1) → Bool) ≠ Fin.cons true z := fun h => by
        have := congrFun h 0; simp at this
      simp [ket_apply, hne]
    rw [hadj0, map_zero, map_zero, zero_add]
    simp only [P_ones, LinearMap.smul_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply]
    by_cases hz : z = fun _ => true
    · subst hz
      have h1 : inner ℂ onesKet (ket (Fin.cons true (fun _ : Fin l => true))) = 1 := by
        change inner ℂ onesKet onesKet = 1
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), show ‖onesKet‖ = 1 from norm_ket _]
        simp
      rw [h1, one_smul, ite_eq_left rfl]
      change ((1 / 4 : ℂ)) • onesKet = ((1 / 4 : ℝ) : ℂ) • onesKet
      norm_num
    · have hne : (Fin.cons true (fun _ : Fin l => true) : Fin (l + 1) → Bool) ≠
          Fin.cons true z := fun h =>
        hz (funext fun i => (congrFun h i.succ).symm)
      have h0 : inner ℂ onesKet (ket (Fin.cons true z)) = 0 := by
        simp only [onesKet, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        rw [Finset.sum_eq_single (Fin.cons true (fun _ : Fin l => true))]
        · simp [ket_apply, hne]
        · intro y _ hy; simp [ket_apply, hy]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [h0, zero_smul, smul_zero, ite_eq_right hz, Complex.ofReal_zero, zero_smul]

/-- **Lemma (`unique_qma.tex:1018-1024`)**: `PromiseUQMA ⊆ PromisePGQMA`. -/
theorem PromiseUQMA_subset_PromisePGQMA {α : Type} {enc : α ↪ List Bool} :
    PromiseUQMA enc ⊆ PromisePGQMA enc := by
  rw [PromiseUQMA_eq_PromiseUQMASpectral]
  rintro Q ⟨V₀, hV₀⟩
  obtain ⟨hm, hτ, hamp⟩ := marriottWatrous_amplify_bounds V₀
    (fun _ => 1) (fun _ => 2) (fun _ => 3) (fun _ => 4)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const 3) (ComputableInPolyTime.const 4)
    (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
  let V := marriottWatrousVerifier V₀ _ _ hm hτ
  let V' := addQuarterEigenvalueVerifier V
  refine ⟨Polynomial.C 8, V', fun _ => by simp, fun a => ?_⟩
  let x := enc a
  let l := V.witnessLength x.length
  let hQ := V.isSymmetric_acceptOp x
  let hQ' := V'.isSymmetric_acceptOp x
  let b := hQ.eigenvectorBasis (finrank_qubits l)
  let μ := hQ.eigenvalues (finrank_qubits l)
  have hμ_nn (j : Fin (2 ^ l)) : 0 ≤ μ j := (eigenvalues_acceptOp_bounds V x j).1
  let ι₀ : Qubits l →ₗᵢ[ℂ] Qubits (l + 1) := embedZeroSlice l
  obtain ⟨hA0, hA1⟩ := acceptOp_addQuarterEigenvalueVerifier V x
  let zNonOnes := {z : Fin l → Bool // z ≠ fun _ => true}
  have hcard_nonOnes : Fintype.card zNonOnes = 2 ^ l - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h1 : Fintype.card {z : Fin l → Bool // z = fun _ => true} = 1 :=
      Fintype.card_unique
    omega
  let eNonOnes : Fin (2 ^ l - 1) ≃ zNonOnes :=
    (Fintype.equivFinOfCardEq hcard_nonOnes).symm
  have hι₀_orth_ket (φ : Qubits l) (z : Fin l → Bool) :
      inner ℂ (ι₀ φ) (ket (Fin.cons true z)) = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (Fin.cons true z)]
    · simp [ι₀, embedZeroSlice]
    · intro y _ hne; simp [ket_apply, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hket_orth (z₁ z₂ : Fin l → Bool) (hne : z₁ ≠ z₂) :
      inner ℂ (ket (Fin.cons true z₁ : Fin (l + 1) → Bool))
        (ket (Fin.cons true z₂ : Fin (l + 1) → Bool)) = 0 := by
    have hcne : (Fin.cons true z₁ : Fin (l + 1) → Bool) ≠ Fin.cons true z₂ := fun h =>
      hne (funext fun i => congrFun h i.succ)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single (Fin.cons true z₂)]
    · simp [ket_apply, hcne.symm]
    · intro y _ hy; simp [ket_apply, hy]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hb_self (j : Fin (2 ^ l)) : inner ℂ (b j) (b j) = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), b.orthonormal.1 j]; simp
  have hpow2 : 2 ^ (l + 1) = 1 + 2 ^ l + (2 ^ l - 1) := by
    have : 1 ≤ 2 ^ l := Nat.one_le_two_pow; rw [pow_succ]; omega
  have h1lt : 1 < 2 ^ (l + 1) := by
    have : 1 ≤ 2 ^ l := Nat.one_le_two_pow; rw [pow_succ]; omega
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · -- YES instance: `μ 0 ≥ 7/8`, and for `j ≥ 1`, `μ j ≤ 1/8`
    obtain ⟨h1_0, h2_0⟩ := (hV₀ a).1 ha
    obtain ⟨hhi, _, hlo⟩ := hamp x
    have hμ0_ge : (7 / 8 : ℝ) ≤ μ ⟨0, Nat.two_pow_pos l⟩ := by
      have := hhi (by norm_num; exact h1_0)
      have h78 : (7 / 8 : ℝ) = 1 - (2 * ((4 : ℕ) : ℝ))⁻¹ := by norm_num
      rwa [← h78] at this
    have hμ_tail (j : Fin (2 ^ l)) (hj : 0 < j.val) : μ j ≤ (1 / 8 : ℝ) := by
      have hl1 : 1 < 2 ^ l := lt_of_le_of_lt hj j.isLt
      have hsec : μ ⟨1, hl1⟩ ≤ (1 / 8 : ℝ) := by
        have h := hlo (by norm_num; exact h2_0)
        have h18 : (2 * ((4 : ℕ) : ℝ))⁻¹ = (1 / 8 : ℝ) := by norm_num
        rw [h18, secondEigenvalue_eq_of_one_lt _ hl1] at h
        exact h
      exact (hQ.eigenvalues_antitone (finrank_qubits l) (show (⟨1, hl1⟩ : Fin (2 ^ l)) ≤ j by
        rw [Fin.le_def]; exact hj)).trans hsec
    let vec : Fin (2 ^ (l + 1)) → Qubits (l + 1) := fun k =>
      if h0 : k.val = 0 then ι₀ (b ⟨0, Nat.two_pow_pos l⟩)
      else if h1 : k.val = 1 then ket (Fin.cons true (fun _ : Fin l => true))
      else if h2 : k.val ≤ 2 ^ l then ι₀ (b ⟨k.val - 1, by omega⟩)
      else ket (Fin.cons true (eNonOnes ⟨k.val - (2 ^ l + 1), by omega⟩).val)
    let val : Fin (2 ^ (l + 1)) → ℝ := fun k =>
      if h0 : k.val = 0 then μ ⟨0, Nat.two_pow_pos l⟩
      else if h1 : k.val = 1 then (1 / 4 : ℝ)
      else if h2 : k.val ≤ 2 ^ l then μ ⟨k.val - 1, by omega⟩
      else 0
    have horth : Orthonormal ℂ vec := by
      rw [orthonormal_iff_ite]; intro i j
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl]; dsimp only [vec]
        split_ifs
        · rw [ι₀.inner_map_map, hb_self]
        · rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), show ‖ket _‖ = 1 from norm_ket _]; simp
        · rw [ι₀.inner_map_map, hb_self]
        · rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), show ‖ket _‖ = 1 from norm_ket _]; simp
      · rw [ite_eq_right hij]
        have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        dsimp only [vec]
        split_ifs with hi0 hj0 hj1 hj2 hi1 hj1' hj2' hi2 hj2''
        · omega
        · exact hι₀_orth_ket _ _
        · rw [ι₀.inner_map_map]; exact b.orthonormal.2 (by simp [Fin.ext_iff]; omega)
        · exact hι₀_orth_ket _ _
        · rw [← inner_conj_symm, hι₀_orth_ket, map_zero]
        · omega
        · rw [← inner_conj_symm, hι₀_orth_ket, map_zero]
        · exact hket_orth _ _ (eNonOnes _).2.symm
        · rw [ι₀.inner_map_map]; exact b.orthonormal.2 (by simp [Fin.ext_iff]; omega)
        · exact hι₀_orth_ket _ _
        · rw [ι₀.inner_map_map]; exact b.orthonormal.2 (by simp [Fin.ext_iff]; omega)
        · exact hι₀_orth_ket _ _
        · rw [← inner_conj_symm, hι₀_orth_ket, map_zero]
        · exact hket_orth _ _ (eNonOnes _).2
        · rw [← inner_conj_symm, hι₀_orth_ket, map_zero]
        · exact hket_orth _ _ fun h => hval_ne (by
            have h1 := congrArg Fin.val (eNonOnes.injective (Subtype.ext h))
            dsimp only at h1; omega)
    let wBasis : OrthonormalBasis (Fin (2 ^ (l + 1))) ℂ (Qubits (l + 1)) :=
      OrthonormalBasis.mkOfOrthogonalEqBot horth (by
        rw [Submodule.orthogonal_eq_bot_iff]
        exact Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, finrank_qubits]))
    have hwBasis_apply (k : Fin (2 ^ (l + 1))) : wBasis k = vec k := by simp [wBasis]
    have hanti : Antitone val := by
      intro i j hij
      have hle : i.val ≤ j.val := hij
      dsimp only [val]
      by_cases hi0 : i.val = 0
      · rw [dite_eq_left hi0]
        by_cases hj0 : j.val = 0
        · rw [dite_eq_left hj0]
        · rw [dite_eq_right hj0]
          by_cases hj1 : j.val = 1
          · rw [dite_eq_left hj1]; linarith
          · rw [dite_eq_right hj1]
            by_cases hj2 : j.val ≤ 2 ^ l
            · rw [dite_eq_left hj2]
              exact hQ.eigenvalues_antitone (finrank_qubits l) (Fin.zero_le _)
            · rw [dite_eq_right hj2]; exact hμ_nn _
      · have hj0 : j.val ≠ 0 := by omega
        rw [dite_eq_right hi0, dite_eq_right hj0]
        by_cases hi1 : i.val = 1
        · rw [dite_eq_left hi1]
          by_cases hj1 : j.val = 1
          · rw [dite_eq_left hj1]
          · rw [dite_eq_right hj1]
            by_cases hj2 : j.val ≤ 2 ^ l
            · rw [dite_eq_left hj2]
              linarith [hμ_tail ⟨j.val - 1, by omega⟩ (show 0 < j.val - 1 by omega)]
            · rw [dite_eq_right hj2]; norm_num
        · rw [dite_eq_right hi1, dite_eq_right (show j.val ≠ 1 by omega)]
          by_cases hi2 : i.val ≤ 2 ^ l
          · rw [dite_eq_left hi2]
            by_cases hj2 : j.val ≤ 2 ^ l
            · rw [dite_eq_left hj2]
              exact hQ.eigenvalues_antitone (finrank_qubits l)
                (by rw [Fin.le_def]; dsimp only; omega)
            · rw [dite_eq_right hj2]; exact hμ_nn _
          · rw [dite_eq_right hi2, dite_eq_right (show ¬ j.val ≤ 2 ^ l by omega)]
    have heig (k : Fin (2 ^ (l + 1))) :
        V'.acceptOp x (wBasis k) = ((val k : ℝ) : ℂ) • wBasis k := by
      rw [hwBasis_apply]; dsimp only [vec, val]
      split_ifs with h0 h1 h2
      · exact (hA0 _).trans (by rw [hQ.apply_eigenvectorBasis (finrank_qubits l), map_smul]; rfl)
      · exact (hA1 _).trans (by rw [ite_eq_left rfl])
      · exact (hA0 _).trans (by rw [hQ.apply_eigenvectorBasis (finrank_qubits l), map_smul]; rfl)
      · exact (hA1 _).trans (by rw [ite_eq_right (eNonOnes ⟨k.val - (2 ^ l + 1), by omega⟩).2])
    have hevals := hQ'.eigenvalues_eq_of_eigenbasis (finrank_qubits (l + 1)) wBasis hanti heig
    have htop_eq : topEigenvalue hQ' = μ ⟨0, Nat.two_pow_pos l⟩ := by
      change hQ'.eigenvalues (finrank_qubits (l + 1)) ⟨0, Nat.two_pow_pos (l + 1)⟩ = _
      rw [hevals]; simp [val]
    have hsec_eq : secondEigenvalue hQ' = (1 / 4 : ℝ) := by
      rw [secondEigenvalue_eq_of_one_lt hQ' (show 1 < 2 ^ V'.witnessLength x.length from h1lt)]
      change hQ'.eigenvalues (finrank_qubits (l + 1)) ⟨1, h1lt⟩ = _
      rw [hevals]; simp [val]
    rw [htop_eq, hsec_eq]
    simp only [Polynomial.eval_C]
    constructor <;> linarith
  · -- NO instance: `μ 0 ≤ 1/8`
    obtain ⟨_, hlo, _⟩ := hamp x
    have hμ0_le : μ ⟨0, Nat.two_pow_pos l⟩ ≤ (1 / 8 : ℝ) := by
      have h := hlo (by norm_num; exact (hV₀ a).2 ha)
      have h18 : (2 * ((4 : ℕ) : ℝ))⁻¹ = (1 / 8 : ℝ) := by norm_num
      rwa [h18] at h
    let vec : Fin (2 ^ (l + 1)) → Qubits (l + 1) := fun k =>
      if h0 : k.val = 0 then ket (Fin.cons true (fun _ : Fin l => true))
      else if h2 : k.val ≤ 2 ^ l then ι₀ (b ⟨k.val - 1, by omega⟩)
      else ket (Fin.cons true (eNonOnes ⟨k.val - (2 ^ l + 1), by omega⟩).val)
    let val : Fin (2 ^ (l + 1)) → ℝ := fun k =>
      if h0 : k.val = 0 then (1 / 4 : ℝ)
      else if h2 : k.val ≤ 2 ^ l then μ ⟨k.val - 1, by omega⟩
      else 0
    have horth : Orthonormal ℂ vec := by
      rw [orthonormal_iff_ite]; intro i j
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl]; dsimp only [vec]
        split_ifs
        · rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), show ‖ket _‖ = 1 from norm_ket _]; simp
        · rw [ι₀.inner_map_map, hb_self]
        · rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), show ‖ket _‖ = 1 from norm_ket _]; simp
      · rw [ite_eq_right hij]
        have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        dsimp only [vec]
        split_ifs with hi0 hj0 hj2 hi2 hj2'
        · omega
        · rw [← inner_conj_symm, hι₀_orth_ket, map_zero]
        · exact hket_orth _ _ (eNonOnes _).2.symm
        · exact hι₀_orth_ket _ _
        · rw [ι₀.inner_map_map]; exact b.orthonormal.2 (by simp [Fin.ext_iff]; omega)
        · exact hι₀_orth_ket _ _
        · exact hket_orth _ _ (eNonOnes _).2
        · rw [← inner_conj_symm, hι₀_orth_ket, map_zero]
        · exact hket_orth _ _ fun h => hval_ne (by
            have h1 := congrArg Fin.val (eNonOnes.injective (Subtype.ext h))
            dsimp only at h1; omega)
    let wBasis : OrthonormalBasis (Fin (2 ^ (l + 1))) ℂ (Qubits (l + 1)) :=
      OrthonormalBasis.mkOfOrthogonalEqBot horth (by
        rw [Submodule.orthogonal_eq_bot_iff]
        exact Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin, finrank_qubits]))
    have hwBasis_apply (k : Fin (2 ^ (l + 1))) : wBasis k = vec k := by simp [wBasis]
    have hanti : Antitone val := by
      intro i j hij
      have hle : i.val ≤ j.val := hij
      dsimp only [val]
      by_cases hi0 : i.val = 0
      · rw [dite_eq_left hi0]
        by_cases hj0 : j.val = 0
        · rw [dite_eq_left hj0]
        · rw [dite_eq_right hj0]; by_cases hj2 : j.val ≤ 2 ^ l
          · rw [dite_eq_left hj2]
            have hle0 : μ ⟨j.val - 1, by omega⟩ ≤ μ ⟨0, Nat.two_pow_pos l⟩ :=
              hQ.eigenvalues_antitone (finrank_qubits l) (by rw [Fin.le_def]; exact Nat.zero_le _)
            linarith
          · rw [dite_eq_right hj2]; norm_num
      · rw [dite_eq_right hi0, dite_eq_right (show j.val ≠ 0 by omega)]
        by_cases hi2 : i.val ≤ 2 ^ l
        · rw [dite_eq_left hi2]; by_cases hj2 : j.val ≤ 2 ^ l
          · rw [dite_eq_left hj2]
            exact hQ.eigenvalues_antitone (finrank_qubits l) (by rw [Fin.le_def]; dsimp only; omega)
          · rw [dite_eq_right hj2]; exact hμ_nn _
        · rw [dite_eq_right hi2, dite_eq_right (show ¬ j.val ≤ 2 ^ l by omega)]
    have heig (k : Fin (2 ^ (l + 1))) :
        V'.acceptOp x (wBasis k) = ((val k : ℝ) : ℂ) • wBasis k := by
      rw [hwBasis_apply]; dsimp only [vec, val]
      split_ifs with h0 h2
      · exact (hA1 _).trans (by rw [ite_eq_left rfl])
      · exact (hA0 _).trans (by rw [hQ.apply_eigenvectorBasis (finrank_qubits l), map_smul]; rfl)
      · exact (hA1 _).trans (by rw [ite_eq_right (eNonOnes ⟨k.val - (2 ^ l + 1), by omega⟩).2])
    have hevals := hQ'.eigenvalues_eq_of_eigenbasis (finrank_qubits (l + 1)) wBasis hanti heig
    have htop_eq : topEigenvalue hQ' = (1 / 4 : ℝ) := by
      change hQ'.eigenvalues (finrank_qubits (l + 1)) ⟨0, Nat.two_pow_pos (l + 1)⟩ = _
      rw [hevals]; simp [val]
    have hsec_eq : secondEigenvalue hQ' = μ ⟨0, Nat.two_pow_pos l⟩ := by
      have h1le : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      rw [secondEigenvalue_eq_of_one_lt hQ' (show 1 < 2 ^ V'.witnessLength x.length from h1lt)]
      change hQ'.eigenvalues (finrank_qubits (l + 1)) ⟨1, h1lt⟩ = _
      rw [hevals]; simp [val, h1le]
    rw [htop_eq, hsec_eq]; simp only [Polynomial.eval_C]; constructor <;> linarith

/-- **Lemma (`unique_qma.tex:1013-1027`)**: `PromisePGQMA =_R PromiseUQMA`. -/
theorem PromisePGQMA_rpEquiv_PromiseUQMA :
    PromiseClassRPEquiv PromisePGQMA PromiseUQMA :=
  ⟨PromisePGQMA_classRPReducible_PromiseUQMA,
    PromiseClassRPReducible.of_subset (C₁ := PromiseUQMA) (C₂ := PromisePGQMA)
      (fun {_} _ => PromiseUQMA_subset_PromisePGQMA)⟩

end UQMAToPGQMA

end Papers.arxiv_0810_4840
