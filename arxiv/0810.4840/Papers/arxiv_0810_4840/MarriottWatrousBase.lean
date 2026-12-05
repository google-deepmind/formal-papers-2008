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

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Counter
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
public import Papers.arxiv_0810_4840.JordanAmplify
public import Papers.arxiv_0810_4840.QCMABase

import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Circuit Construction and Classical Verification for Marriott–Watrous Amplification

Constructs the polynomial-time uniform `marriottWatrousVerifier` family over `PhaseGateCode`
together with well-formedness and classical reversible subroutine correctness (input copy,
`Π₀` validity check, agreement-bit computation, and threshold counter postprocessing).

## Main definitions

- `mwWorkWire`, `mwCodes`, `marriottWatrousVerifier`.

## Main results

- `witnessLength_marriottWatrousVerifier`.
- `readBit_classicalRun_mwCopyInCodes`, `readBit_classicalRun_mwCheckValidCodes`,
  `readBit_classicalRun_mwPostCodes`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### Marriott–Watrous Alternating-Projection Circuit Family -/

section MarriottWatrousCircuit

/-- Wire relabeling embedding `V`'s `w`-qubit register onto `[n, n + w)`:
input wires `0..n-1` map to `[n+l, 2n+l)`, witness wires `[n, n+l)` stay in place, and ancillas
`[n+l, w)` map to `[2n+l, n+w)`. -/
@[expose] def mwWorkWire (n l i : ℕ) : ℕ :=
  if i < n then n + l + i else if i < n + l then i else n + i

/-- Base wire index of the `M`-qubit measurement-record register. -/
@[expose] def mwRecBase (n w : ℕ) : ℕ := n + w
/-- Base wire index of the scratch ancilla register used for `Π₀` checks. -/
@[expose] def mwScrBase (n w M : ℕ) : ℕ := mwRecBase n w + M
/-- Base wire index of the `M` consecutive-agreement bits. -/
@[expose] def mwAgrBase (n l w M : ℕ) : ℕ := mwScrBase n w M + 2 * (w - l) + 1
/-- Base wire index of the threshold-counter register. -/
@[expose] def mwCntBase (n l w M : ℕ) : ℕ := mwAgrBase n l w M + M
/-- Output answer wire holding the threshold-counter acceptance bit. -/
@[expose] def mwAnsWire (n l w M T : ℕ) : ℕ :=
  Counter.level (mwCntBase n l w M) (T + 1) M T
/-- Total qubit width of the Marriott–Watrous amplification circuit. -/
@[expose] def mwTotalWidth (n l w M T : ℕ) : ℕ :=
  mwCntBase n l w M + 1 + (M + 1) * (T + 1)

/-- Explicit formula for `mwWorkWire`. -/
theorem mwWorkWire_eq (n l i : ℕ) :
    mwWorkWire n l i = if i < n then n + l + i else if i < n + l then i else n + i := rfl

/-- Explicit formula for `mwRecBase`. -/
theorem mwRecBase_eq (n w : ℕ) : mwRecBase n w = n + w := rfl

/-- Explicit formula for `mwScrBase`. -/
theorem mwScrBase_eq (n w M : ℕ) : mwScrBase n w M = mwRecBase n w + M := rfl

/-- Explicit formula for `mwAgrBase`. -/
theorem mwAgrBase_eq (n l w M : ℕ) :
    mwAgrBase n l w M = mwScrBase n w M + 2 * (w - l) + 1 := rfl

/-- Explicit formula for `mwCntBase`. -/
theorem mwCntBase_eq (n l w M : ℕ) : mwCntBase n l w M = mwAgrBase n l w M + M := rfl

/-- Explicit formula for `mwAnsWire`. -/
theorem mwAnsWire_eq (n l w M T : ℕ) :
    mwAnsWire n l w M T = Counter.level (mwCntBase n l w M) (T + 1) M T := rfl

/-- Explicit formula for `mwTotalWidth`. -/
theorem mwTotalWidth_eq (n l w M T : ℕ) :
    mwTotalWidth n l w M T = mwCntBase n l w M + 1 + (M + 1) * (T + 1) := rfl

/-- Copy the `n` input qubits `0..n-1` into the working input copy `n+l..2n+l-1`. -/
@[expose] def mwCopyInCodes (n l : ℕ) : List GateCode :=
  (List.range n).map fun i => (false, n + l + i, [i])

/-- Classical check that the working input copy equals `x` and all `w - n - l` working ancillas
are `0`, placing the conjunction in `scrBase + 2 * (w - l)`. -/
@[expose] def mwCheckValidCodes (n l w scrBase : ℕ) : List GateCode :=
  ((List.range n).flatMap fun i =>
    [(false, scrBase + i, [i]), (false, scrBase + i, [n + l + i]), (false, scrBase + i, [])]) ++
  ((List.range (w - n - l)).flatMap fun j =>
    [(false, scrBase + n + j, [2 * n + l + j]), (false, scrBase + n + j, [])]) ++
  andChainCodes (scrBase + (w - l)) (fun i => scrBase + i) (w - l)

/-- Step `t` of the Marriott–Watrous alternating projection: even `t` measures `P₁ = U† Π₁ U`
into `recBase + t`; odd `t` measures `Π₀` into `recBase + t` (uncomputing scratch ancillas). -/
@[expose] def mwStepCodes (n l w M : ℕ) (gs : List PhaseGateCode) (t : ℕ) : List PhaseGateCode :=
  if t % 2 = 0 then
    gs.map (PhaseGateCode.relabel (mwWorkWire n l)) ++
    [(false, (false, mwRecBase n w + t, [mwWorkWire n l 0]))] ++
    (invertPhaseCodes gs).map (PhaseGateCode.relabel (mwWorkWire n l))
  else
    let chk := mwCheckValidCodes n l w (mwScrBase n w M)
    (chk ++ [(false, mwRecBase n w + t, [mwScrBase n w M + 2 * (w - l)])] ++ chk.reverse).map
      fun g => (false, g)

/-- Agreement bits `d_0 = r_0`, `d_t = (r_t == r_{t-1})` computed into `agrBase + t`. -/
@[expose] def mwAgreeCodes (n l w M : ℕ) : List GateCode :=
  (List.range M).flatMap fun t =>
    if t = 0 then
      [(false, mwAgrBase n l w M, [mwRecBase n w])]
    else
      [(false, mwAgrBase n l w M + t, [mwRecBase n w + t]),
       (false, mwAgrBase n l w M + t, [mwRecBase n w + (t - 1)]),
       (false, mwAgrBase n l w M + t, [])]

/-- Classical postprocessing: compute agreement bits, threshold-count `τ < count d`, and swap the
answer into qubit `0`. -/
@[expose] def mwPostCodes (n l w M T : ℕ) : List GateCode :=
  mwAgreeCodes n l w M ++
  Counter.codes (mwCntBase n l w M) (T + 1) (fun t => mwAgrBase n l w M + t) M ++
  GateCode.swapCodes (mwAnsWire n l w M T)

/-- Full gate list of `marriottWatrousVerifier`. -/
@[expose] def mwCodes (n l w M T : ℕ) (gs : List PhaseGateCode) : List PhaseGateCode :=
  (mwCopyInCodes n l).map (fun g => (false, g)) ++
  (List.range M).flatMap (mwStepCodes n l w M gs) ++
  (mwPostCodes n l w M T).map (fun g => (false, g))

theorem mwWorkWire_lt {n l w i : ℕ} (hnl : n + l ≤ w) (hi : i < w) :
    mwWorkWire n l i < n + w := by
  unfold mwWorkWire
  split_ifs <;> omega

theorem mwWorkWire_inj {n l w i j : ℕ} (_hnl : n + l ≤ w) (_hi : i < w) (_hj : j < w)
    (h : mwWorkWire n l i = mwWorkWire n l j) : i = j := by
  unfold mwWorkWire at h
  split_ifs at h <;> omega

/-- Wire embedding of the `w`-qubit working verifier register inside `mwTotalWidth`. -/
@[expose] def mwWorkEmb {n l w M T : ℕ} (hnl : n + l ≤ w) :
    Fin w ↪ Fin (mwTotalWidth n l w M T) where
  toFun i := ⟨mwWorkWire n l i.val, by
    have hlt := mwWorkWire_lt hnl i.isLt
    simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega⟩
  inj' i j h := Fin.ext (mwWorkWire_inj hnl i.isLt j.isLt (congrArg Fin.val h))

@[simp]
theorem mwWorkEmb_apply_val {n l w M T : ℕ} (hnl : n + l ≤ w) (i : Fin w) :
    ((mwWorkEmb (M := M) (T := T) hnl i : Fin (mwTotalWidth n l w M T)) : ℕ) =
      mwWorkWire n l i.val := rfl

/-- Wire embedding of the `M`-qubit measurement-record register inside `mwTotalWidth`. -/
@[expose] def mwRecEmb {n l w M T : ℕ} : Fin M ↪ Fin (mwTotalWidth n l w M T) :=
  blockEmb (mwRecBase n w) (by
    simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega)

/-- Wire index of the `i`-th measurement-record qubit is `mwRecBase n w + i`. -/
@[simp]
theorem mwRecEmb_apply_val {n l w M T : ℕ} (i : Fin M) :
    ((mwRecEmb (n := n) (l := l) (w := w) (M := M) (T := T) i :
      Fin (mwTotalWidth n l w M T)) : ℕ) = mwRecBase n w + i.val := by
  unfold mwRecEmb
  exact (blockEmb_apply_val _ _ _).trans (Nat.add_comm _ _)

/-- Explicit formula for `mwStepCodes` on even step indices. -/
theorem mwStepCodes_of_even {n l w M t : ℕ} (ht : t % 2 = 0) (gs : List PhaseGateCode) :
    mwStepCodes n l w M gs t =
      gs.map (PhaseGateCode.relabel (mwWorkWire n l)) ++
      [(false, (false, mwRecBase n w + t, [mwWorkWire n l 0]))] ++
      (invertPhaseCodes gs).map (PhaseGateCode.relabel (mwWorkWire n l)) := by
  unfold mwStepCodes; rw [ite_eq_left ht]

/-- Explicit formula for `mwStepCodes` on odd step indices. -/
theorem mwStepCodes_of_odd {n l w M t : ℕ} (ht : t % 2 ≠ 0) (gs : List PhaseGateCode) :
    mwStepCodes n l w M gs t =
      let chk := mwCheckValidCodes n l w (mwScrBase n w M)
      (chk ++ [(false, mwRecBase n w + t, [mwScrBase n w M + 2 * (w - l)])] ++ chk.reverse).map
        fun g => (false, g) := by
  unfold mwStepCodes; rw [ite_eq_right ht]

/-- Target wire range of every gate in `mwCheckValidCodes`. -/
theorem target_mem_mwCheckValidCodes {n l w scrBase : ℕ} (hnl : n + l ≤ w) {g : GateCode}
    (hg : g ∈ mwCheckValidCodes n l w scrBase) :
    scrBase ≤ g.target ∧ g.target ≤ scrBase + 2 * (w - l) := by
  unfold mwCheckValidCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      have := List.mem_range.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp only [GateCode.target_mk] <;> omega
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      have := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp only [GateCode.target_mk] <;> omega
  · have ⟨hlo, hhi⟩ := target_mem_andChainCodes hg
    omega

/-- Every control wire of a gate in `mwCheckValidCodes` lies either below `n + w` or at/above
`scrBase`. -/
theorem controls_mem_mwCheckValidCodes {n l w scrBase : ℕ} (hnl : n + l ≤ w) {g : GateCode} {c : ℕ}
    (hg : g ∈ mwCheckValidCodes n l w scrBase) (hc : c ∈ g.controls) :
    c < n + w ∨ scrBase ≤ c := by
  unfold mwCheckValidCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      have := List.mem_range.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;>
        simp only [GateCode.controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hc <;> omega
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      have := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;>
        simp only [GateCode.controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hc
      omega
  · obtain ⟨i, _, hci | hci⟩ := controls_mem_andChainCodes hg hc <;> omega

/-- Every gate in `mwPostCodes` targets either qubit `0` or a wire at/above `mwAgrBase`. -/
theorem target_mem_mwPostCodes {n l w M T : ℕ} {g : GateCode}
    (hg : g ∈ mwPostCodes n l w M T) : g.target = 0 ∨ mwAgrBase n l w M ≤ g.target := by
  unfold mwPostCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨t, _, hg⟩ := List.mem_flatMap.mp hg
      split_ifs at hg
      · obtain rfl := List.mem_singleton.mp hg
        right; simp only [GateCode.target_mk]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> (right; simp only [GateCode.target_mk]; omega)
    · unfold Counter.codes at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · right; simp only [GateCode.target_mk, mwCntBase]; omega
      · obtain ⟨s, _, hg⟩ := List.mem_flatMap.mp hg
        unfold Counter.stage at hg
        obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;>
          (right; simp only [GateCode.target_mk, Counter.level, mwCntBase]; omega)
  · simp only [GateCode.swapCodes, GateCode.swapWireCodes, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl
    · left; rfl
    · right; simp only [GateCode.target_mk, mwAnsWire, Counter.level, mwCntBase]; omega
    · left; rfl

/-- Decomposition of `mwPostCodes` into agreement, threshold-counter, and swap subcircuits. -/
theorem mwPostCodes_eq_append (n l w M T : ℕ) :
    mwPostCodes n l w M T =
      mwAgreeCodes n l w M ++
      Counter.codes (mwCntBase n l w M) (T + 1) (fun t => mwAgrBase n l w M + t) M ++
      GateCode.swapCodes (mwAnsWire n l w M T) := rfl

/-- Decomposition of `mwCodes` into input-copy, alternating steps, and postprocessing. -/
theorem mwCodes_eq_append (n l w M T : ℕ) (gs : List PhaseGateCode) :
    mwCodes n l w M T gs =
      (mwCopyInCodes n l).map (fun g => (false, g)) ++
      (List.range M).flatMap (mwStepCodes n l w M gs) ++
      (mwPostCodes n l w M T).map (fun g => (false, g)) := rfl

theorem isClassical_mwCopyInCodes {n l w M T : ℕ} (hnl : n + l ≤ w) :
    GateCode.IsClassical (mwTotalWidth n l w M T) (mwCopyInCodes n l) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' : i < n := List.mem_range.mp hi
  have hW : n + w ≤ mwTotalWidth n l w M T := by
    simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega

theorem isClassical_mwCheckValidCodes {n l w M T : ℕ} (hnl : n + l ≤ w) :
    GateCode.IsClassical (mwTotalWidth n l w M T) (mwCheckValidCodes n l w (mwScrBase n w M)) := by
  have hord : n + w ≤ mwScrBase n w M ∧
      mwScrBase n w M + 2 * (w - l) < mwTotalWidth n l w M T := by
    simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega
  unfold mwCheckValidCodes
  simp only [GateCode.IsClassical.append]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine GateCode.IsClassical.flatMap fun i hi => ?_
    have hi' : i < n := List.mem_range.mp hi
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  · refine GateCode.IsClassical.flatMap fun j hj => ?_
    have hj' : j < w - n - l := List.mem_range.mp hj
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  · exact isClassical_andChainCodes (N := mwTotalWidth n l w M T)
      (fun i hi => by omega) (by omega)

theorem isClassical_mwAgreeCodes {n l w M T : ℕ} :
    GateCode.IsClassical (mwTotalWidth n l w M T) (mwAgreeCodes n l w M) := by
  have hord : mwRecBase n w + M ≤ mwAgrBase n l w M ∧
      mwAgrBase n l w M + M ≤ mwTotalWidth n l w M T := by
    simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega
  refine GateCode.IsClassical.flatMap fun t ht => ?_
  have ht' : t < M := List.mem_range.mp ht
  intro g hg
  split_ifs at hg with h0
  · obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega

theorem isClassical_mwPostCodes {n l w M T : ℕ} (hw : 0 < w) :
    GateCode.IsClassical (mwTotalWidth n l w M T) (mwPostCodes n l w M T) := by
  unfold mwPostCodes
  simp only [GateCode.IsClassical.append]
  refine ⟨⟨isClassical_mwAgreeCodes, ?_⟩, ?_⟩
  · refine Counter.isClassical_codes (fun t ht => by unfold mwCntBase; omega) (by
      unfold mwTotalWidth; omega)
  · refine GateCode.isClassical_swapCodes (by
      simp only [mwAnsWire, Counter.level, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega) ?_
    simp only [mwAnsWire, Counter.level, mwTotalWidth]
    have hlt : M * (T + 1) + T < (M + 1) * (T + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

private theorem wellFormed_relabel_phaseCode {m N : ℕ} (e : Fin m ↪ Fin N) (ρ : ℕ → ℕ)
    (hρ : ∀ i : Fin m, ρ i = (e i : ℕ)) {c : PhaseGateCode} (hc : c.WellFormed m) :
    (c.relabel ρ).WellFormed N := by
  rw [← PhaseGateCode.isSome_toPlacedGate?_iff, PhaseGateCode.toPlacedGate?_relabel e ρ hρ hc]
  simp [PhaseGateCode.isSome_toPlacedGate?_iff.mpr hc]

theorem wellFormed_mwCodes {n l w M T : ℕ} (hw : 0 < w) (hnl : n + l ≤ w)
    {gs : List PhaseGateCode} (hgs : ∀ c ∈ gs, c.WellFormed w) :
    ∀ c ∈ mwCodes n l w M T gs, c.WellFormed (mwTotalWidth n l w M T) := by
  intro c hc
  unfold mwCodes at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      exact (isClassical_mwCopyInCodes (M := M) (T := T) hnl g hg).2
    · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
      have ht' : t < M := List.mem_range.mp ht
      unfold mwStepCodes at hc
      split_ifs at hc
      · rcases List.mem_append.mp hc with hc | hc
        · rcases List.mem_append.mp hc with hc | hc
          · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
            exact wellFormed_relabel_phaseCode (mwWorkEmb (M := M) (T := T) hnl)
              (mwWorkWire n l) (fun _ => rfl) (hgs c' hc')
          · obtain rfl := List.mem_singleton.mp hc
            have h0 : mwWorkWire n l 0 < n + w := mwWorkWire_lt hnl hw
            have hW : mwRecBase n w + M ≤ mwTotalWidth n l w M T := by
              simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega
            have hW' : n + w + M ≤ mwTotalWidth n l w M T := hW
            refine ⟨by simp, ?_, ?_⟩
            · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                List.nodup_nil, not_false_eq_true, and_true, mwRecBase]; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
                forall_eq]; omega
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact wellFormed_relabel_phaseCode (mwWorkEmb (M := M) (T := T) hnl)
            (mwWorkWire n l) (fun _ => rfl) (wellFormed_invertPhaseCodes hgs c' hc')
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        have hchk := isClassical_mwCheckValidCodes (M := M) (T := T) hnl
        rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact (hchk g hg).2
          · obtain rfl := List.mem_singleton.mp hg
            have hord : mwRecBase n w + t < mwScrBase n w M ∧
                mwScrBase n w M + 2 * (w - l) < mwTotalWidth n l w M T := by
              simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega
            refine ⟨by simp, ?_, ?_⟩
            · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                List.nodup_nil, not_false_eq_true, and_true]; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
                forall_eq]; omega
        · exact (isClassical_reverse hchk g hg).2
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    exact (isClassical_mwPostCodes (n := n) (l := l) (M := M) (T := T) hw g hg).2

theorem computableInPolyTime_mwCodes {γ : Type} {enc : γ ↪ List Bool}
    {fn fl fw fM fT : γ → ℕ} {fgs : γ → List PhaseGateCode}
    (hn : ComputableInPolyTime fn enc encUnary) (hl : ComputableInPolyTime fl enc encUnary)
    (hw : ComputableInPolyTime fw enc encUnary) (hM : ComputableInPolyTime fM enc encUnary)
    (hT : ComputableInPolyTime fT enc encUnary)
    (hgs : ComputableInPolyTime fgs enc (encList encPhaseGateCode)) :
    ComputableInPolyTime (fun x => mwCodes (fn x) (fl x) (fw x) (fM x) (fT x) (fgs x))
      enc (encList encPhaseGateCode) := by
  have hcopy : ComputableInPolyTime
      (fun x => (mwCopyInCodes (fn x) (fl x)).map fun g => (false, g))
      enc (encList encPhaseGateCode) := by
    unfold mwCopyInCodes; fun_prop
  have hinv : ComputableInPolyTime (fun x => invertPhaseCodes (fgs x))
      enc (encList encPhaseGateCode) := by
    have hmap : ComputableInPolyTime (fun x => (fgs x).map phaseCodeInv)
        enc (encList encPhaseGateCode) := by
      have hp : ComputableInPolyTime phaseCodeInv encPhaseGateCode encPhaseGateCode := by
        have h1 : ComputableInPolyTime (fun c : PhaseGateCode => c.1) encPhaseGateCode encBool :=
          ComputableInPolyTime.fst encBool encGateCode
        have h2 : ComputableInPolyTime (fun c : PhaseGateCode => c.2)
            encPhaseGateCode encGateCode :=
          ComputableInPolyTime.snd encBool encGateCode
        have h21 : ComputableInPolyTime (fun c : PhaseGateCode => c.2.1)
            encPhaseGateCode encBool :=
          (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary))).comp h2
        have h22 : ComputableInPolyTime (fun c : PhaseGateCode => c.2.2)
            encPhaseGateCode (encPair encUnary (encList encUnary)) :=
          (ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp h2
        have htrue : ComputableInPolyTime (fun c : PhaseGateCode => ((true, (!c.2.1, c.2.2)) :
            PhaseGateCode)) encPhaseGateCode encPhaseGateCode := by
          have hnot : ComputableInPolyTime (fun c : PhaseGateCode => !c.2.1)
              encPhaseGateCode encBool := by fun_prop
          exact (ComputableInPolyTime.const true).prod (hnot.prod h22)
        have hite := ComputableInPolyTime.ite' h1 htrue
          (ComputableInPolyTime.id' (encIn := encPhaseGateCode))
        convert hite using 1
        funext c
        rcases c with ⟨b, inv, t, cs⟩
        cases b <;> rfl
      exact (ComputableInPolyTime.map hp).comp hgs
    exact (ComputableInPolyTime.listReverse encPhaseGateCode).comp hmap
  have hrel : ∀ {fgs' : γ → List PhaseGateCode},
      ComputableInPolyTime fgs' enc (encList encPhaseGateCode) →
      ComputableInPolyTime
        (fun x => (fgs' x).map (PhaseGateCode.relabel (mwWorkWire (fn x) (fl x))))
        enc (encList encPhaseGateCode) := by
    intro fgs' hgs'
    have hr : ComputableInPolyTime (fun p : γ × PhaseGateCode =>
        PhaseGateCode.relabel (mwWorkWire (fn p.1) (fl p.1)) p.2)
        (encPair enc encPhaseGateCode) encPhaseGateCode := by
      have hp1 : ComputableInPolyTime (fun p : γ × PhaseGateCode => p.1)
          (encPair enc encPhaseGateCode) enc := ComputableInPolyTime.fst enc encPhaseGateCode
      have hp2 : ComputableInPolyTime (fun p : γ × PhaseGateCode => p.2)
          (encPair enc encPhaseGateCode) encPhaseGateCode :=
        ComputableInPolyTime.snd enc encPhaseGateCode
      have hn1 := hn.comp hp1
      have hl1 := hl.comp hp1
      have hb : ComputableInPolyTime (fun p : γ × PhaseGateCode => p.2.1)
          (encPair enc encPhaseGateCode) encBool :=
        (ComputableInPolyTime.fst encBool encGateCode).comp hp2
      have hg : ComputableInPolyTime (fun p : γ × PhaseGateCode => p.2.2)
          (encPair enc encPhaseGateCode) encGateCode :=
        (ComputableInPolyTime.snd encBool encGateCode).comp hp2
      have hkind : ComputableInPolyTime (fun p : γ × PhaseGateCode => p.2.2.1)
          (encPair enc encPhaseGateCode) encBool :=
        (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary))).comp hg
      have htgt : ComputableInPolyTime (fun p : γ × PhaseGateCode => p.2.2.2.1)
          (encPair enc encPhaseGateCode) encUnary :=
        (ComputableInPolyTime.fst encUnary (encList encUnary)).comp
          ((ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp hg)
      have hctrls : ComputableInPolyTime (fun p : γ × PhaseGateCode => p.2.2.2.2)
          (encPair enc encPhaseGateCode) (encList encUnary) :=
        (ComputableInPolyTime.snd encUnary (encList encUnary)).comp
          ((ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp hg)
      have hwire : ∀ {δ : Type} {eδ : δ ↪ List Bool} {fa fb fi : δ → ℕ},
          ComputableInPolyTime fa eδ encUnary → ComputableInPolyTime fb eδ encUnary →
          ComputableInPolyTime fi eδ encUnary →
          ComputableInPolyTime (fun z => mwWorkWire (fa z) (fb z) (fi z)) eδ encUnary := by
        intro δ eδ fa fb fi ha hb' hi
        unfold mwWorkWire; fun_prop
      have htgt' := hwire hn1 hl1 htgt
      have hctrls' : ComputableInPolyTime (fun p : γ × PhaseGateCode =>
          p.2.2.2.2.map (mwWorkWire (fn p.1) (fl p.1)))
          (encPair enc encPhaseGateCode) (encList encUnary) := by
        have hq1 := ComputableInPolyTime.fst (encPair enc encPhaseGateCode) encUnary
        have hq2 := ComputableInPolyTime.snd (encPair enc encPhaseGateCode) encUnary
        exact ComputableInPolyTime.mapWithInput hctrls (hwire (hn1.comp hq1) (hl1.comp hq1) hq2)
      have hprod := hb.prod (hkind.prod (htgt'.prod hctrls'))
      convert hprod using 1
      funext p
      rcases p with ⟨x, b, k, t, cs⟩; rfl
    exact ComputableInPolyTime.mapWithInput hgs' hr
  have hrel_fwd := hrel hgs
  have hrel_inv := hrel hinv
  have hchk : ComputableInPolyTime (fun x =>
      mwCheckValidCodes (fn x) (fl x) (fw x) (mwScrBase (fn x) (fw x) (fM x)))
      enc (encList encGateCode) := by
    have hchain := computableInPolyTime_andChainCodes_linear
      (fBase := fun x => mwScrBase (fn x) (fw x) (fM x) + (fw x - fl x))
      (fSrc := fun x => mwScrBase (fn x) (fw x) (fM x))
      (fLen := fun x => fw x - fl x)
      (by simp only [mwScrBase, mwRecBase]; fun_prop)
      (by simp only [mwScrBase, mwRecBase]; fun_prop)
      (by fun_prop)
    have hpre : ComputableInPolyTime (fun x =>
        ((List.range (fn x)).flatMap fun i =>
          [(false, mwScrBase (fn x) (fw x) (fM x) + i, [i]),
           (false, mwScrBase (fn x) (fw x) (fM x) + i, [fn x + fl x + i]),
           (false, mwScrBase (fn x) (fw x) (fM x) + i, [])]) ++
        ((List.range (fw x - fn x - fl x)).flatMap fun j =>
          [(false, mwScrBase (fn x) (fw x) (fM x) + fn x + j, [2 * fn x + fl x + j]),
           (false, mwScrBase (fn x) (fw x) (fM x) + fn x + j, [])]))
        enc (encList encGateCode) := by
      simp only [mwScrBase, mwRecBase]; fun_prop
    exact ComputableInPolyTime.listAppend' hpre hchain
  have hchk_rev : ComputableInPolyTime (fun x =>
      (mwCheckValidCodes (fn x) (fl x) (fw x) (mwScrBase (fn x) (fw x) (fM x))).reverse)
      enc (encList encGateCode) :=
    (ComputableInPolyTime.listReverse encGateCode).comp hchk
  have hsteps : ComputableInPolyTime
      (fun x => (List.range (fM x)).flatMap (mwStepCodes (fn x) (fl x) (fw x) (fM x) (fgs x)))
      enc (encList encPhaseGateCode) := by
    have hp1 : ComputableInPolyTime (fun p : γ × ℕ => p.1) (encPair enc encUnary) enc :=
      ComputableInPolyTime.fst enc encUnary
    have hp2 : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair enc encUnary) encUnary :=
      ComputableInPolyTime.snd enc encUnary
    have hn1 := hn.comp hp1
    have hl1 := hl.comp hp1
    have hw1 := hw.comp hp1
    have hM1 := hM.comp hp1
    have hfwd1 := hrel_fwd.comp hp1
    have hinv1 := hrel_inv.comp hp1
    have hchk1 := hchk.comp hp1
    have hchkr1 := hchk_rev.comp hp1
    have hmid_even : ComputableInPolyTime (fun p : γ × ℕ =>
        [((false, (false, mwRecBase (fn p.1) (fw p.1) + p.2, [mwWorkWire (fn p.1) (fl p.1) 0])) :
          PhaseGateCode)]) (encPair enc encUnary) (encList encPhaseGateCode) := by
      simp only [mwRecBase, mwWorkWire]; fun_prop
    have heven := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hfwd1 hmid_even) hinv1
    have hmid_odd : ComputableInPolyTime (fun p : γ × ℕ =>
        [((false, mwRecBase (fn p.1) (fw p.1) + p.2,
          [mwScrBase (fn p.1) (fw p.1) (fM p.1) + 2 * (fw p.1 - fl p.1)]) : GateCode)])
        (encPair enc encUnary) (encList encGateCode) := by
      simp only [mwScrBase, mwRecBase]; fun_prop
    have hodd_g := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hchk1 hmid_odd) hchkr1
    have hodd : ComputableInPolyTime (fun p : γ × ℕ =>
        ((mwCheckValidCodes (fn p.1) (fl p.1) (fw p.1) (mwScrBase (fn p.1) (fw p.1) (fM p.1)) ++
          [(false, mwRecBase (fn p.1) (fw p.1) + p.2,
            [mwScrBase (fn p.1) (fw p.1) (fM p.1) + 2 * (fw p.1 - fl p.1)])] ++
          (mwCheckValidCodes (fn p.1) (fl p.1) (fw p.1)
            (mwScrBase (fn p.1) (fw p.1) (fM p.1))).reverse).map fun g => (false, g)))
        (encPair enc encUnary) (encList encPhaseGateCode) := by fun_prop
    have heven_nat : ComputableInPolyTime (fun n : ℕ => decide (n % 2 = 0)) encUnary encBool := by
      have hstep_b : ComputableInPolyTime (fun p : (Bool × Bool) × Bool => !p.1.2)
          (encPair (encPair encBool encBool) encBool) encBool := by
        have h1 : ComputableInPolyTime (fun p : (Bool × Bool) × Bool => p.1.2)
            (encPair (encPair encBool encBool) encBool) encBool :=
          (ComputableInPolyTime.snd encBool encBool).comp
            (ComputableInPolyTime.fst (encPair encBool encBool) encBool)
        fun_prop
      have hfold : ComputableInPolyTime
          (fun n : ℕ => (List.replicate n true).foldl (fun b _ => !b) true) encUnary encBool :=
        ComputableInPolyTime.foldlWith_of_bounded_growth (encP := encBool) (encA := encBool)
          (encL := encBits) (encB := encBool) (par := fun _ : ℕ => true)
          (list := fun n => List.replicate n true) (step := fun _ b _ => !b)
          (ComputableInPolyTime.const true)
          (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl)
          (ComputableInPolyTime.const true) hstep_b (growth := fun _ => 0)
          (ComputableInPolyTime.const 0).polyBounded (by intro _ _ _ _; exact le_rfl)
      convert hfold using 1
      funext n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.foldl_cons]
        have hflip : ∀ (L : List Bool) (b : Bool),
            L.foldl (fun acc _ => !acc) (!b) = !(L.foldl (fun acc _ => !acc) b) := by
          intro L; induction L with
          | nil => intro b; rfl
          | cons _ _ ihL => intro b; exact ihL (!b)
        rw [hflip, ← ih]
        cases hn : decide (n % 2 = 0)
        · have : n % 2 ≠ 0 := by simpa using hn
          have : (n + 1) % 2 = 0 := by omega
          simp [this]
        · have : n % 2 = 0 := by simpa using hn
          have : (n + 1) % 2 ≠ 0 := by omega
          simp [this]
    have hcond : ComputableInPolyTime (fun p : γ × ℕ => decide (p.2 % 2 = 0))
        (encPair enc encUnary) encBool := heven_nat.comp hp2
    have hbody : ComputableInPolyTime
        (fun p : γ × ℕ => mwStepCodes (fn p.1) (fl p.1) (fw p.1) (fM p.1) (fgs p.1) p.2)
        (encPair enc encUnary) (encList encPhaseGateCode) := by
      convert ComputableInPolyTime.ite' hcond heven hodd using 1
      funext p
      simp [mwStepCodes]
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hM) hbody
  have hpost : ComputableInPolyTime
      (fun x => (mwPostCodes (fn x) (fl x) (fw x) (fM x) (fT x)).map fun g => (false, g))
      enc (encList encPhaseGateCode) := by
    have hagr : ComputableInPolyTime (fun x => mwAgreeCodes (fn x) (fl x) (fw x) (fM x))
        enc (encList encGateCode) := by
      simp only [mwAgreeCodes, mwAgrBase, mwScrBase, mwRecBase]; fun_prop
    have hcnt : ComputableInPolyTime (fun x =>
        Counter.codes (mwCntBase (fn x) (fl x) (fw x) (fM x)) (fT x + 1)
          (fun t => mwAgrBase (fn x) (fl x) (fw x) (fM x) + t) (fM x))
        enc (encList encGateCode) := by
      have hstage := Amplify.computableInPolyTime_stage (enc := encPair enc encUnary)
        (base := fun p => mwCntBase (fn p.1) (fl p.1) (fw p.1) (fM p.1))
        (T := fun p => fT p.1 + 1)
        (b := fun p => mwAgrBase (fn p.1) (fl p.1) (fw p.1) (fM p.1) + p.2)
        (s := fun p => p.2)
        (by simp only [mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; fun_prop)
        (by fun_prop)
        (by simp only [mwAgrBase, mwScrBase, mwRecBase]; fun_prop)
        (by fun_prop)
      have hbase : ComputableInPolyTime (fun x => mwCntBase (fn x) (fl x) (fw x) (fM x))
          enc encUnary := by
        simp only [mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; fun_prop
      unfold Counter.codes; fun_prop
    have hsw : ComputableInPolyTime (fun x =>
        GateCode.swapCodes (mwAnsWire (fn x) (fl x) (fw x) (fM x) (fT x)))
        enc (encList encGateCode) := by
      simp only [GateCode.swapCodes, GateCode.swapWireCodes, mwAnsWire, Counter.level,
        mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; fun_prop
    have hpost_g : ComputableInPolyTime (fun x => mwPostCodes (fn x) (fl x) (fw x) (fM x) (fT x))
        enc (encList encGateCode) := by
      unfold mwPostCodes
      exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hagr hcnt) hsw
    fun_prop
  unfold mwCodes
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hcopy hsteps) hpost

/-- **Witness-preserving Marriott–Watrous amplified verifier family**: runs `m n` alternating
projections on `V` without increasing the witness length and accepts iff more than `τ n`
consecutive pairs agree. -/
@[expose] def marriottWatrousVerifier (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) : UniformPhaseVerifierFamily where
  width n := mwTotalWidth n (V.witnessLength n) (V.width n) (m n) (τ n)
  gates n := mwCodes n (V.witnessLength n) (V.width n) (m n) (τ n) (V.gates n)
  witnessLength := V.witnessLength
  computableInPolyTime_width := by
    have hw := V.computableInPolyTime_width
    have hl := V.computableInPolyTime_witnessLength
    simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; fun_prop
  computableInPolyTime_gates :=
    computableInPolyTime_mwCodes (ComputableInPolyTime.id' (encIn := encUnary))
      V.computableInPolyTime_witnessLength V.computableInPolyTime_width hm hτ
      V.computableInPolyTime_gates
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  le_width n := by
    simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega
  width_pos n := by
    simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega
  add_witnessLength_le n := by
    have := V.add_witnessLength_le n
    simp only [mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega
  wellFormed n := wellFormed_mwCodes (V.width_pos n) (V.add_witnessLength_le n) (V.wellFormed n)

/-- `marriottWatrousVerifier` preserves witness length identically. -/
@[simp]
theorem witnessLength_marriottWatrousVerifier (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) (n : ℕ) :
    (marriottWatrousVerifier V m τ hm hτ).witnessLength n = V.witnessLength n := by
  simp only [marriottWatrousVerifier]

theorem width_marriottWatrousVerifier (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) (n : ℕ) :
    (marriottWatrousVerifier V m τ hm hτ).width n =
      mwTotalWidth n (V.witnessLength n) (V.width n) (m n) (τ n) := by
  simp only [marriottWatrousVerifier]

theorem gates_marriottWatrousVerifier (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) (n : ℕ) :
    (marriottWatrousVerifier V m τ hm hτ).gates n =
      mwCodes n (V.witnessLength n) (V.width n) (m n) (τ n) (V.gates n) := by
  simp only [marriottWatrousVerifier]

/-! ### Exact Action of `marriottWatrousVerifier` -/

theorem readBit_classicalRun_mwCopyInCodes {n l w M T : ℕ} (hnl : n + l ≤ w)
    (X : Fin (mwTotalWidth n l w M T) → Bool)
    (hX : ∀ p, n + l ≤ p → readBit X p = false) (p : ℕ) :
    readBit (GateCode.classicalRun (mwCopyInCodes n l) X) p =
      if n + l ≤ p ∧ p < 2 * n + l then readBit X (p - (n + l)) else readBit X p := by
  have hcl := isClassical_mwCopyInCodes (M := M) (T := T) hnl
  have hread : ∀ g ∈ mwCopyInCodes n l, ∀ g' ∈ mwCopyInCodes n l, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hg'
    have := List.mem_range.mp hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rw [GateCode.readBit_classicalRun_of_forall_notMem hcl hread, mwCopyInCodes, List.foldl_map]
  by_cases hp : n + l ≤ p ∧ p < 2 * n + l
  · rw [ite_eq_left hp, GateCode.foldl_xor_range n (p - (n + l)) _ _ fun i _ hne => by
      simp only [decide_eq_false (show p ≠ n + l + i by omega), Bool.false_and]]
    simp only [show p - (n + l) < n by omega, decide_true, Bool.true_and,
      show n + l + (p - (n + l)) = p by omega, hX p hp.1, Bool.false_xor,
      GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
  · rw [ite_eq_right hp, GateCode.foldl_xor_range n n _ _ fun i hi _ => by
      simp only [decide_eq_false (show p ≠ n + l + i by omega), Bool.false_and]]
    simp

theorem readBit_classicalRun_mwCheckValidCodes {n l w M T : ℕ} (hnl : n + l ≤ w)
    (X : Fin (mwTotalWidth n l w M T) → Bool) (x : List Bool) (hx : x.length = n)
    (hXin : ∀ i < n, readBit X i = x.getD i false)
    (hXscr : ∀ p, mwScrBase n w M ≤ p → p ≤ mwScrBase n w M + 2 * (w - l) →
      readBit X p = false) :
    readBit (GateCode.classicalRun (mwCheckValidCodes n l w (mwScrBase n w M)) X)
      (mwScrBase n w M + 2 * (w - l)) =
    decide (AgreeOff (blockEmb n hnl) (X ∘ mwWorkEmb (M := M) (T := T) hnl) (inputState w x)) := by
  let W := mwTotalWidth n l w M T
  let scr := mwScrBase n w M
  have hord : n + w ≤ scr ∧ scr + 2 * (w - l) < W := by
    simp only [W, scr, mwTotalWidth, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega
  let gs1 := (List.range n).flatMap fun i =>
    ([(false, scr + i, [i]), (false, scr + i, [n + l + i]), (false, scr + i, [])] : List GateCode)
  let gs2 := (List.range (w - n - l)).flatMap fun j =>
    ([(false, scr + n + j, [2 * n + l + j]), (false, scr + n + j, [])] : List GateCode)
  let gs3 := andChainCodes (scr + (w - l)) (fun i => scr + i) (w - l)
  have hcl_all := isClassical_mwCheckValidCodes (M := M) (T := T) hnl
  unfold mwCheckValidCodes at hcl_all
  simp only [GateCode.IsClassical.append] at hcl_all
  let X1 := GateCode.classicalRun gs1 X
  let X2 := GateCode.classicalRun gs2 X1
  have h1_read : ∀ g ∈ gs1, ∀ g' ∈ gs1, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨i', hi', hg'⟩ := List.mem_flatMap.mp hg'
    have := List.mem_range.mp hi'
    have hg_ge : scr ≤ g.2.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true] <;> omega
  have hX1_ne : ∀ p, (p < scr ∨ scr + n ≤ p) → readBit X1 p = readBit X p := fun p hp => by
    refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp <;> omega
  have hX1_eq : ∀ i < n,
      readBit X1 (scr + i) = decide (readBit X (n + l + i) = x.getD i false) := by
    intro i hi
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcl_all.1.1 h1_read]
    rw [List.foldl_flatMap, hXscr (scr + i) (by omega) (by omega)]
    have hinner : ∀ (b : Bool) (i' : ℕ),
        ([(false, scr + i', [i']), (false, scr + i', [n + l + i']),
          (false, scr + i', [])] : List GateCode).foldl
          (fun b g => b ^^ (decide (scr + i = g.2.1) && g.2.2.all (readBit X))) b =
        (b ^^ (decide (i' = i) && !(readBit X i' ^^ readBit X (n + l + i')))) := by
      intro b i'
      simp only [List.foldl_cons, List.foldl_nil, List.all_cons, List.all_nil, Bool.and_true]
      by_cases hEq : i' = i
      · subst hEq
        simp only [decide_true, Bool.true_and]
        cases readBit X i' <;> cases readBit X (n + l + i') <;> cases b <;> rfl
      · have hne : scr + i ≠ scr + i' := by omega
        simp only [decide_eq_false hne, decide_eq_false hEq, Bool.false_and, Bool.xor_false]
    have hfe : (List.range n).foldl (fun b i' =>
        ([(false, scr + i', [i']), (false, scr + i', [n + l + i']),
          (false, scr + i', [])] : List GateCode).foldl
          (fun b g => b ^^ (decide (scr + i = g.2.1) && g.2.2.all (readBit X))) b) false =
        (List.range n).foldl
          (fun b i' =>
            b ^^ (decide (i' = i) && !(readBit X i' ^^ readBit X (n + l + i')))) false :=
      List.foldl_ext _ _ _ fun b i' _ => hinner b i'
    rw [hfe, GateCode.foldl_xor_range n i _ _ fun i' _ hne => by simp [hne]]
    simp only [hi, decide_true, Bool.true_and, Bool.false_xor, hXin i hi]
    cases readBit X (n + l + i) <;> cases x.getD i false <;> rfl
  have h2_read : ∀ g ∈ gs2, ∀ g' ∈ gs2, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨j', hj', hg'⟩ := List.mem_flatMap.mp hg'
    have := List.mem_range.mp hj'
    have hg_ge : scr ≤ g.2.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp <;> omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
    rcases hg' with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true]; omega
  have hX2_ne : ∀ p, (p < scr + n ∨ scr + (w - l) ≤ p) →
      readBit X2 p = readBit X1 p := fun p hp => by
    refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) X1
    obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
    have := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp <;> omega
  have hX2_eq : ∀ j < w - n - l,
      readBit X2 (scr + n + j) = decide (readBit X (2 * n + l + j) = false) := by
    intro j hj
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcl_all.1.2 h2_read]
    rw [List.foldl_flatMap, hX1_ne (scr + n + j) (Or.inr (by omega)),
      hXscr (scr + n + j) (by omega) (by omega)]
    have hinner : ∀ (b : Bool) (j' : ℕ),
        ([(false, scr + n + j', [2 * n + l + j']),
          (false, scr + n + j', [])] : List GateCode).foldl
          (fun b g => b ^^ (decide (scr + n + j = g.2.1) && g.2.2.all (readBit X1))) b =
        (b ^^ (decide (j' = j) && !(readBit X1 (2 * n + l + j')))) := by
      intro b j'
      simp only [List.foldl_cons, List.foldl_nil, List.all_cons, List.all_nil, Bool.and_true]
      by_cases hEq : j' = j
      · subst hEq
        simp only [decide_true, Bool.true_and]
        cases readBit X1 (2 * n + l + j') <;> cases b <;> rfl
      · have hne : scr + n + j ≠ scr + n + j' := by omega
        simp only [decide_eq_false hne, decide_eq_false hEq, Bool.false_and, Bool.xor_false]
    have hfe : (List.range (w - n - l)).foldl (fun b j' =>
        ([(false, scr + n + j', [2 * n + l + j']),
          (false, scr + n + j', [])] : List GateCode).foldl
          (fun b g => b ^^ (decide (scr + n + j = g.2.1) && g.2.2.all (readBit X1))) b) false =
        (List.range (w - n - l)).foldl
          (fun b j' => b ^^ (decide (j' = j) && !(readBit X1 (2 * n + l + j')))) false :=
      List.foldl_ext _ _ _ fun b j' _ => hinner b j'
    rw [hfe, GateCode.foldl_xor_range (w - n - l) j _ _ fun j' _ hne => by simp [hne]]
    simp only [hj, decide_true, Bool.true_and, Bool.false_xor,
      hX1_ne (2 * n + l + j) (Or.inl (by omega))]
    cases readBit X (2 * n + l + j) <;> rfl
  have hX2_hi : ∀ p, scr + (w - l) ≤ p → p ≤ scr + 2 * (w - l) → readBit X2 p = false := by
    intro p hp1 hp2
    rw [hX2_ne p (Or.inr hp1), hX1_ne p (Or.inr (by omega)), hXscr p (by omega) hp2]
  -- `andChainCodes` only needs `X2` zero on `[scr + (w - l), scr + 2 * (w - l)]`!
  -- Wait: `readBit_classicalRun_andChainCodes` asks `∀ p, base ≤ p → readBit = false`, so let's
  -- verify `andChainCodes` directly on `[scr + (w - l), scr + 2 * (w - l)]`!
  have hand_range : ∀ s ≤ w - l,
      (∀ p < scr + (w - l),
        readBit (GateCode.classicalRun (andChainCodes (scr + (w - l)) (fun i => scr + i) s) X2) p =
          readBit X2 p) ∧
      (∀ p, scr + (w - l) + s < p → p ≤ scr + 2 * (w - l) →
        readBit (GateCode.classicalRun (andChainCodes (scr + (w - l)) (fun i => scr + i) s) X2) p =
          false) ∧
      readBit (GateCode.classicalRun (andChainCodes (scr + (w - l)) (fun i => scr + i) s) X2)
        (scr + (w - l) + s) = (List.range s).all fun i => readBit X2 (scr + i) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨fun p hp => by
          rw [andChainCodes_zero]
          simp [GateCode.readBit_classicalStep, show p ≠ scr + (w - l) by omega],
        fun p hp1 hp2 => by
          rw [andChainCodes_zero]
          simp [GateCode.readBit_classicalStep, show p ≠ scr + (w - l) by omega,
            hX2_hi p (by omega) hp2],
        by rw [andChainCodes_zero]
           simp [GateCode.readBit_classicalStep,
             show scr + (w - l) < mwTotalWidth n l w M T by omega,
             hX2_hi (scr + (w - l)) le_rfl (by omega)]⟩
    | succ s ih =>
      obtain ⟨ha, hb, hc⟩ := ih (by omega)
      have hsplit : andChainCodes (scr + (w - l)) (fun i => scr + i) (s + 1) =
          andChainCodes (scr + (w - l)) (fun i => scr + i) s ++
            [(false, scr + (w - l) + s + 1, [scr + (w - l) + s, scr + s])] :=
        andChainCodes_succ (scr + (w - l)) (fun i => scr + i) s
      rw [hsplit, GateCode.classicalRun_append, GateCode.classicalRun_cons,
        GateCode.classicalRun_nil]
      refine ⟨fun p hp => by
          rw [GateCode.readBit_classicalStep]
          simp [show p ≠ scr + (w - l) + s + 1 by omega, ha p hp],
        fun p hp1 hp2 => by
          rw [GateCode.readBit_classicalStep]
          simp [show p ≠ scr + (w - l) + s + 1 by omega, hb p (by omega) hp2], ?_⟩
      rw [show scr + (w - l) + (s + 1) = scr + (w - l) + s + 1 by omega,
        GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk,
        show scr + (w - l) + s + 1 < mwTotalWidth n l w M T by omega, and_true, decide_true,
        Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, List.range_succ, List.all_append]
      rw [hb _ (by omega) (by omega), Bool.false_xor, hc, ha (scr + s) (by omega)]
  have hand := (hand_range (w - l) le_rfl).2.2
  rw [show mwCheckValidCodes n l w scr = gs1 ++ gs2 ++ gs3 from rfl,
    GateCode.classicalRun_append, GateCode.classicalRun_append,
    show scr + 2 * (w - l) = scr + (w - l) + (w - l) by omega, hand]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, AgreeOff]
  constructor
  · intro h j hj
    have hj_not : j.val < n ∨ n + l ≤ j.val := by
      by_contra hcon
      push Not at hcon
      exact hj ⟨j.val - n, by omega⟩ (Fin.ext (by simp [blockEmb_apply_val]; omega))
    rcases hj_not with h1 | h2
    · have hi := h j.val (by omega)
      rw [hX2_ne (scr + j.val) (Or.inl (by omega)), hX1_eq j.val h1, decide_eq_true_eq] at hi
      rw [Function.comp_apply, ← readBit_fin X, mwWorkEmb_apply_val]
      simp only [mwWorkWire, h1, ↓reduceIte]
      rw [hi, ← readBit_fin (inputState w x), readBit_inputState (by omega)]
    · have hi := h (n + (j.val - (n + l))) (by omega)
      rw [show scr + (n + (j.val - (n + l))) = scr + n + (j.val - (n + l)) by omega,
        hX2_eq (j.val - (n + l)) (by omega), decide_eq_true_eq] at hi
      rw [Function.comp_apply, ← readBit_fin X, mwWorkEmb_apply_val]
      simp only [mwWorkWire, show ¬ (j.val < n) by omega, show ¬ (j.val < n + l) by omega,
        ↓reduceIte]
      rw [show n + j.val = 2 * n + l + (j.val - (n + l)) by omega, hi,
        ← readBit_fin (inputState w x), readBit_inputState_of_le (by omega)]
  · intro h i hi
    by_cases h1 : i < n
    · rw [hX2_ne (scr + i) (Or.inl (by omega)), hX1_eq i h1, decide_eq_true_eq]
      have hj := h ⟨i, by omega⟩ fun k hk => by
        have := congrArg Fin.val hk; simp only [blockEmb_apply_val] at this; omega
      rw [Function.comp_apply, ← readBit_fin X, mwWorkEmb_apply_val] at hj
      simp only [mwWorkWire, h1, ↓reduceIte] at hj
      rw [hj, ← readBit_fin (inputState w x), readBit_inputState (by omega)]
    · have h2 : i - n < w - n - l := by omega
      rw [show scr + i = scr + n + (i - n) by omega, hX2_eq (i - n) h2, decide_eq_true_eq]
      have hj := h ⟨n + l + (i - n), by omega⟩ fun k hk => by
        have := congrArg Fin.val hk; simp only [blockEmb_apply_val] at this; omega
      rw [Function.comp_apply, ← readBit_fin X, mwWorkEmb_apply_val] at hj
      simp only [mwWorkWire, show ¬ (n + l + (i - n) < n) by omega,
        show ¬ (n + l + (i - n) < n + l) by omega, ↓reduceIte] at hj
      rw [show 2 * n + l + (i - n) = n + (n + l + (i - n)) by omega, hj,
        ← readBit_fin (inputState w x), readBit_inputState_of_le (by dsimp only; omega)]

theorem readBit_classicalRun_mwPostCodes {n l w M T : ℕ} (hw : 0 < w)
    (Y : Fin (mwTotalWidth n l w M T) → Bool)
    (hYhi : ∀ p, mwAgrBase n l w M ≤ p → readBit Y p = false) :
    readBit (GateCode.classicalRun (mwPostCodes n l w M T) Y) 0 =
      decide (T < trueCount (agreeBits (Y ∘ mwRecEmb (l := l) (T := T)))) := by
  let W := mwTotalWidth n l w M T
  have hagr_cl : GateCode.IsClassical W (mwAgreeCodes n l w M) := isClassical_mwAgreeCodes
  have hagr_read : ∀ g ∈ mwAgreeCodes n l w M, ∀ g' ∈ mwAgreeCodes n l w M, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨t, ht, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨t', ht', hg'⟩ := List.mem_flatMap.mp hg'
    have ht'' := List.mem_range.mp ht
    have ht''' := List.mem_range.mp ht'
    have hord : mwRecBase n w + M ≤ mwAgrBase n l w M := by
      simp only [mwAgrBase, mwScrBase]; omega
    have hg_ge : mwAgrBase n l w M ≤ g.2.1 := by
      split_ifs at hg
      · obtain rfl := List.mem_singleton.mp hg; simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> simp
    split_ifs at hg'
    · obtain rfl := List.mem_singleton.mp hg'
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true] <;> omega
  let Y1 := GateCode.classicalRun (mwAgreeCodes n l w M) Y
  have hY1_agr : ∀ t : Fin M,
      readBit Y1 (mwAgrBase n l w M + t.val) =
        agreeBits (Y ∘ mwRecEmb (l := l) (T := T)) t := by
    intro t
    rw [GateCode.readBit_classicalRun_of_forall_notMem hagr_cl hagr_read, mwAgreeCodes,
      List.foldl_flatMap, hYhi (mwAgrBase n l w M + t.val) (by omega)]
    have hinner : ∀ (b : Bool) (t' : ℕ),
        (if t' = 0 then [((false, mwAgrBase n l w M, [mwRecBase n w]) : GateCode)]
         else [(false, mwAgrBase n l w M + t', [mwRecBase n w + t']),
               (false, mwAgrBase n l w M + t', [mwRecBase n w + (t' - 1)]),
               (false, mwAgrBase n l w M + t', [])]).foldl
          (fun b (g : GateCode) => b ^^ (decide (mwAgrBase n l w M + t.val = g.2.1) &&
            g.2.2.all (readBit Y))) b =
        (b ^^ (decide (t' = t.val) &&
          if t' = 0 then readBit Y (mwRecBase n w)
          else !(readBit Y (mwRecBase n w + t') ^^ readBit Y (mwRecBase n w + (t' - 1))))) := by
      intro b t'
      by_cases h0 : t' = 0
      · subst h0
        simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, List.all_cons, List.all_nil,
          Bool.and_true]
        by_cases ht0 : t.val = 0
        · simp [ht0]
        · simp [ht0, Ne.symm ht0]
      · simp only [h0, ↓reduceIte, List.foldl_cons, List.foldl_nil, List.all_cons, List.all_nil,
          Bool.and_true]
        by_cases hEq : t' = t.val
        · subst hEq
          simp only [decide_true, Bool.true_and]
          cases readBit Y (mwRecBase n w + t.val) <;>
            cases readBit Y (mwRecBase n w + (t.val - 1)) <;> cases b <;> rfl
        · have hne : mwAgrBase n l w M + t.val ≠ mwAgrBase n l w M + t' := by omega
          simp only [decide_eq_false hne, decide_eq_false hEq, Bool.false_and, Bool.xor_false]
    have hfe : (List.range M).foldl (fun b t' =>
        (if t' = 0 then [((false, mwAgrBase n l w M, [mwRecBase n w]) : GateCode)]
         else [(false, mwAgrBase n l w M + t', [mwRecBase n w + t']),
               (false, mwAgrBase n l w M + t', [mwRecBase n w + (t' - 1)]),
               (false, mwAgrBase n l w M + t', [])]).foldl
          (fun b (g : GateCode) => b ^^ (decide (mwAgrBase n l w M + t.val = g.2.1) &&
            g.2.2.all (readBit Y))) b) false =
        (List.range M).foldl (fun b t' => b ^^ (decide (t' = t.val) &&
          if t' = 0 then readBit Y (mwRecBase n w)
          else !(readBit Y (mwRecBase n w + t') ^^ readBit Y (mwRecBase n w + (t' - 1))))) false :=
      List.foldl_ext _ _ _ fun b t' _ => hinner b t'
    rw [hfe, GateCode.foldl_xor_range M t.val _ _ fun t' _ hne => by simp [hne]]
    simp only [t.isLt, decide_true, Bool.true_and, Bool.false_xor]
    rw [agreeBits_apply]
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte, ↓reduceDIte, Function.comp_apply, ← readBit_fin Y,
        mwRecEmb, blockEmb_apply_val, Nat.zero_add]
    · simp only [ht0, ↓reduceIte, ↓reduceDIte, Function.comp_apply, ← readBit_fin Y,
        mwRecEmb, blockEmb_apply_val]
      rw [Nat.add_comm t.val _, Nat.add_comm (t.val - 1) _]
      cases readBit Y (mwRecBase n w + t.val) <;>
        cases readBit Y (mwRecBase n w + (t.val - 1)) <;> rfl
  have hY1_hi : ∀ p, mwCntBase n l w M ≤ p → readBit Y1 p = false := fun p hp => by
    rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y,
      hYhi p (by unfold mwCntBase at hp; omega)]
    obtain ⟨t, ht, hg⟩ := List.mem_flatMap.mp hg
    have := List.mem_range.mp ht
    unfold mwCntBase at hp
    split_ifs at hg
    · obtain rfl := List.mem_singleton.mp hg; simp; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp <;> omega
  have hcnt := Counter.readBit_classicalRun_codes (N := W) (base := mwCntBase n l w M)
    (T := T + 1) (k := M) (src := fun t => mwAgrBase n l w M + t)
    (fun t ht => by unfold mwCntBase; omega) (by unfold W mwTotalWidth; omega) Y1 hY1_hi
  unfold mwPostCodes
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append,
    GateCode.readBit_classicalRun_swapCodes
      (by simp only [mwAnsWire, Counter.level, mwCntBase, mwAgrBase, mwScrBase, mwRecBase]; omega)
      (by simp only [mwAnsWire, Counter.level, mwTotalWidth]
          have : M * (T + 1) + T < (M + 1) * (T + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
          omega)]
  rw [show mwAnsWire n l w M T = Counter.level (mwCntBase n l w M) (T + 1) M T from rfl,
    hcnt.2 T (Nat.lt_succ_self T)]
  have hcard : Counter.count Y1 (fun t => mwAgrBase n l w M + t) M =
      trueCount (agreeBits (Y ∘ mwRecEmb (l := l) (T := T))) := by
    rw [trueCount_eq_card]
    unfold Counter.count
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨ht, hbit⟩
      exact ⟨⟨t, ht⟩, by rwa [← hY1_agr ⟨t, ht⟩], rfl⟩
    · rintro ⟨t', hbit, rfl⟩
      exact ⟨t'.isLt, by rwa [hY1_agr t']⟩
  rw [hcard]

end MarriottWatrousCircuit

end Papers.arxiv_0810_4840
