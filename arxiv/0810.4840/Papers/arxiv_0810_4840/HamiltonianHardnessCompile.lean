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
public import Papers.arxiv_0810_4840.HamiltonianHardnessSchedule

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.Code
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Compilation of `PhaseGateCode` Circuits into Shift-by-1 `MacroOp` Sequences

This module builds on `HamiltonianHardnessSchedule.lean` to compile every well-formed
`PhaseGateCode` circuit (`H`, `NOT`, `CNOT`, `Toffoli`, `S`/`S†`, `CS`/`CS†`) on `w` qubits into a
`List MacroOp` over `N = max 2 w` qubits, prepended by `N` cyclic shifts (`cyc^N = I`) so every
input and ancilla qubit visits wire `0` at a deterministic round `1 + r * (N + 1)`.

## Main definitions

- `cycPowOps`, `cs01Ops`, `cnot01Ops`, `cnot10Ops`, `swap01Ops`, `cv01Ops`, `toffoli012Ops`:
  compiled constant-wire gadgets.
- `swapAdjOps`, `moveDownOps`, `unmoveDownOps`, `route1Ops`, `route2Ops`, `route3Ops`: wire
  routing macros.
- `compilePhaseCode`, `compilePhaseCodes`: full compiler from `List PhaseGateCode` to
  `List MacroOp`.

## Main results

- `evalMacroOps_cycPowOps_ket`, `evalMacroOps_cycPowOps_N`: exact cyclic-shift action and
  periodicity `cyc^N = I`.
- `evalMacroOps_compilePhaseCode`, `evalMacroOps_compilePhaseCodes`: exact unitary preservation
  for every well-formed `PhaseGateCode` circuit padded onto `N = max 2 w` qubits.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Finset
open scoped BigOperators

section PhaseCodeCompiler

/-- Cyclic shift `r` times (`List.replicate r .cyc`). -/
@[expose] def cycPowOps (r : ℕ) : List MacroOp := List.replicate r .cyc

/-- Explicit `List.replicate` formula for `cycPowOps`. -/
theorem cycPowOps_eq (r : ℕ) : cycPowOps r = List.replicate r .cyc := rfl

theorem evalMacroOps_cycPowOps_ket {N : ℕ} (hN : 2 ≤ N) (r : ℕ) (x : Fin N → Bool) :
    evalMacroOps N hN (cycPowOps r) (ket x) =
      ket (fun i : Fin N => x ⟨(i.val + N - r % N) % N, Nat.mod_lt _ (by omega)⟩) := by
  induction r generalizing x with
  | zero =>
    simp only [cycPowOps, List.replicate_zero, evalMacroOps_nil, LinearIsometryEquiv.coe_refl,
      id_eq, Nat.zero_mod, Nat.sub_zero]
    congr 1; funext i; congr 1; apply Fin.ext
    dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  | succ r ih =>
    rw [cycPowOps, List.replicate_succ, evalMacroOps_cons, LinearIsometryEquiv.trans_apply]
    change evalMacroOps N hN (cycPowOps r) (cycEquiv N hN (ket x)) = _
    rw [cycEquiv_ket, ih (cycPerm N hN x)]
    congr 1; funext i; rw [cycPerm_apply]
    congr 1; apply Fin.ext; dsimp only
    have hi := i.isLt
    have hrm : r % N < N := Nat.mod_lt r (by omega)
    have hmod : ((i.val + N - r % N) % N + N - 1) % N =
        (i.val + 2 * N - (r % N + 1)) % N := by
      by_cases h0 : (i.val + N - r % N) % N = 0
      · rw [h0, zero_add]
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
        have hq1 : 1 ≤ q := by
          by_contra h
          have hq0 : q = 0 := by omega
          subst hq0; omega
        have heq : i.val + 2 * N - (r % N + 1) = (N - 1) + q * N := by
          rw [mul_comm q N, ← hq]; omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · have hlt : 1 ≤ (i.val + N - r % N) % N := by omega
        have heq : (i.val + N - r % N) % N + N - 1 = (i.val + N - r % N) % N - 1 + N := by omega
        rw [heq, Nat.add_mod_right]
        have hq := Nat.div_add_mod (i.val + N - r % N) N
        have heq2 : i.val + 2 * N - (r % N + 1) =
            ((i.val + N - r % N) % N - 1) + (N * ((i.val + N - r % N) / N) + N) := by omega
        rw [heq2,
          show N * ((i.val + N - r % N) / N) + N = ((i.val + N - r % N) / N + 1) * N by ring,
          Nat.add_mul_mod_self_right]
    rw [hmod]
    by_cases hlast : r % N + 1 = N
    · have hsucc : (r + 1) % N = 0 := by
        rw [Nat.add_mod, show 1 % N = 1 from Nat.mod_eq_of_lt (by omega), hlast, Nat.mod_self]
      rw [hsucc, Nat.sub_zero, hlast, show i.val + 2 * N - N = i.val + N by omega]
    · have hsucc : (r + 1) % N = r % N + 1 := by
        rw [Nat.add_mod, show 1 % N = 1 from Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [hsucc, show i.val + 2 * N - (r % N + 1) = (i.val + N - (r % N + 1)) + N by omega,
        Nat.add_mod_right]

theorem evalMacroOps_cycPowOps_N {N : ℕ} (hN : 2 ≤ N) :
    evalMacroOps N hN (cycPowOps N) = LinearIsometryEquiv.refl ℂ _ := by
  refine qubits_equiv_eq_of_ket fun x => ?_
  rw [evalMacroOps_cycPowOps_ket hN N x, LinearIsometryEquiv.coe_refl, id_eq]
  congr 1; funext i; simp [Nat.mod_eq_of_lt i.isLt]

/-- Macro sequence for `CS_{0, 1}` (`inv = false`) or `CS⁻¹_{0, 1}` (`inv = true`). -/
@[expose] def cs01Ops (N : ℕ) (inv : Bool) : List MacroOp :=
  [.ctPair inv] ++ cycPowOps (N - 1) ++ [.gate1 (if inv then .tInv else .tGate), .cyc]

/-- Macro sequence for `CNOT(0 → 1) = H₁ · CS₀₁² · H₁`. -/
@[expose] def cnot01Ops (N : ℕ) : List MacroOp :=
  cycPowOps (N - 1) ++ [.gate1 .had, .cyc] ++
  cs01Ops N false ++ cs01Ops N false ++
  cycPowOps (N - 1) ++ [.gate1 .had, .cyc]

/-- Macro sequence for `CNOT(1 → 0) = H₀ · CS₀₁² · H₀`. -/
@[expose] def cnot10Ops (N : ℕ) : List MacroOp :=
  [.gate1 .had] ++ cs01Ops N false ++ cs01Ops N false ++ [.gate1 .had]

/-- Macro sequence for `SWAP(0, 1) = CNOT(0→1) CNOT(1→0) CNOT(0→1)`. -/
@[expose] def swap01Ops (N : ℕ) : List MacroOp :=
  cnot01Ops N ++ cnot10Ops N ++ cnot01Ops N

/-- Macro sequence for `CV(0 → 1) = H₁ · CS₀₁ · H₁` (or `CV†` for `inv = true`). -/
@[expose] def cv01Ops (N : ℕ) (inv : Bool) : List MacroOp :=
  cycPowOps (N - 1) ++ [.gate1 .had, .cyc] ++ cs01Ops N inv ++
  cycPowOps (N - 1) ++ [.gate1 .had, .cyc]

/-- Macro sequence for `Toffoli(0, 1 → 2)` via Barenco's 7-gate decomposition. -/
@[expose] def toffoli012Ops (N : ℕ) : List MacroOp :=
  let cv12 := cycPowOps (N - 1) ++ cv01Ops N false ++ [.cyc]
  let cvDag12 := cycPowOps (N - 1) ++ cv01Ops N true ++ [.cyc]
  let c01 := cnot01Ops N
  let sw01 := swap01Ops N
  cv12 ++ c01 ++ cvDag12 ++ c01 ++ sw01 ++ cv12 ++ sw01

/-- Macro sequence for `SWAP(p, p + 1)` on `N` qubits (`p + 1 < N`). -/
@[expose] def swapAdjOps (N p : ℕ) : List MacroOp :=
  cycPowOps (N - p) ++ swap01Ops N ++ cycPowOps p

/-- Move qubit `src` down to `tgt` (`tgt ≤ src < N`) via adjacent swaps
`(src - 1, src), …, (tgt, tgt + 1)`. -/
@[expose] def moveDownOps (N tgt src : ℕ) : List MacroOp :=
  ((List.range (src - tgt)).reverse).flatMap fun k => swapAdjOps N (tgt + k)

/-- Inverse of `moveDownOps N tgt src`: adjacent swaps `(tgt, tgt + 1), …, (src - 1, src)`. -/
@[expose] def unmoveDownOps (N tgt src : ℕ) : List MacroOp :=
  (List.range (src - tgt)).flatMap fun k => swapAdjOps N (tgt + k)

/-- Route wire `a` to wire `0`, apply `op0`, and route back. -/
@[expose] def route1Ops (N a : ℕ) (op0 : List MacroOp) : List MacroOp :=
  cycPowOps (N - a) ++ op0 ++ cycPowOps a

/-- Route distinct wires `(a, b)` to `(0, 1)`, apply `op01`, and route back. -/
@[expose] def route2Ops (N a b : ℕ) (op01 : List MacroOp) : List MacroOp :=
  let b1 := if b < a then b + 1 else b
  moveDownOps N 0 a ++ moveDownOps N 1 b1 ++ op01 ++
  unmoveDownOps N 1 b1 ++ unmoveDownOps N 0 a

/-- Route distinct wires `(a, b, c)` to `(0, 1, 2)`, apply `op012`, and route back. -/
@[expose] def route3Ops (N a b c : ℕ) (op012 : List MacroOp) : List MacroOp :=
  let b1 := if b < a then b + 1 else b
  let c1 := if c < a then c + 1 else c
  let c2 := if c1 < b1 then c1 + 1 else c1
  moveDownOps N 0 a ++ moveDownOps N 1 b1 ++ moveDownOps N 2 c2 ++ op012 ++
  unmoveDownOps N 2 c2 ++ unmoveDownOps N 1 b1 ++ unmoveDownOps N 0 a

/-- Compile a single `PhaseGateCode` on `N` qubits (`N ≥ 2`) to `List MacroOp`. -/
@[expose] def compilePhaseCode (N : ℕ) : PhaseGateCode → List MacroOp
  | (false, (true, t, [])) => route1Ops N t [.gate1 .had]
  | (false, (false, t, [])) => route1Ops N t [.gate1 .not]
  | (false, (false, t, [c])) => route2Ops N c t (cnot01Ops N)
  | (false, (false, t, [c₁, c₂])) => route3Ops N c₁ c₂ t (toffoli012Ops N)
  | (true, (inv, t, [])) =>
      route1Ops N t
        [.gate1 (if inv then .tInv else .tGate), .gate1 (if inv then .tInv else .tGate)]
  | (true, (inv, t, [c])) => route2Ops N c t (cs01Ops N inv)
  | _ => []

/-- Compile a full `PhaseGateCode` list on `N` qubits, prepending `N` initial `cyc` ops (so
`cyc^N = I` while every wire passes through wire `0` at round `1 + r * (N + 1)`). -/
@[expose] def compilePhaseCodes (N : ℕ) (gs : List PhaseGateCode) : List MacroOp :=
  cycPowOps N ++ gs.flatMap (compilePhaseCode N)

/-- Explicit formula for `cs01Ops`. -/
theorem cs01Ops_eq (N : ℕ) (inv : Bool) :
    cs01Ops N inv =
      [.ctPair inv] ++ cycPowOps (N - 1) ++ [.gate1 (if inv then .tInv else .tGate), .cyc] := rfl
/-- Explicit formula for `cnot01Ops`. -/
theorem cnot01Ops_eq (N : ℕ) :
    cnot01Ops N = cycPowOps (N - 1) ++ [.gate1 .had, .cyc] ++
      cs01Ops N false ++ cs01Ops N false ++ cycPowOps (N - 1) ++ [.gate1 .had, .cyc] := rfl
/-- Explicit formula for `cnot10Ops`. -/
theorem cnot10Ops_eq (N : ℕ) :
    cnot10Ops N = [.gate1 .had] ++ cs01Ops N false ++ cs01Ops N false ++ [.gate1 .had] := rfl
/-- Explicit formula for `swap01Ops`. -/
theorem swap01Ops_eq (N : ℕ) : swap01Ops N = cnot01Ops N ++ cnot10Ops N ++ cnot01Ops N := rfl
/-- Explicit formula for `cv01Ops`. -/
theorem cv01Ops_eq (N : ℕ) (inv : Bool) :
    cv01Ops N inv = cycPowOps (N - 1) ++ [.gate1 .had, .cyc] ++ cs01Ops N inv ++
      cycPowOps (N - 1) ++ [.gate1 .had, .cyc] := rfl
/-- Explicit formula for `toffoli012Ops`. -/
theorem toffoli012Ops_eq (N : ℕ) :
    toffoli012Ops N =
      let cv12 := cycPowOps (N - 1) ++ cv01Ops N false ++ [.cyc]
      let cvDag12 := cycPowOps (N - 1) ++ cv01Ops N true ++ [.cyc]
      cv12 ++ cnot01Ops N ++ cvDag12 ++ cnot01Ops N ++ swap01Ops N ++ cv12 ++ swap01Ops N := rfl
/-- Explicit formula for `swapAdjOps`. -/
theorem swapAdjOps_eq (N p : ℕ) :
    swapAdjOps N p = cycPowOps (N - p) ++ swap01Ops N ++ cycPowOps p := rfl
/-- Explicit formula for `moveDownOps`. -/
theorem moveDownOps_eq (N tgt src : ℕ) :
    moveDownOps N tgt src =
      ((List.range (src - tgt)).reverse).flatMap fun k => swapAdjOps N (tgt + k) := rfl
/-- Explicit formula for `unmoveDownOps`. -/
theorem unmoveDownOps_eq (N tgt src : ℕ) :
    unmoveDownOps N tgt src = (List.range (src - tgt)).flatMap fun k => swapAdjOps N (tgt + k) :=
  rfl
/-- Explicit formula for `route1Ops`. -/
theorem route1Ops_eq (N a : ℕ) (op0 : List MacroOp) :
    route1Ops N a op0 = cycPowOps (N - a) ++ op0 ++ cycPowOps a := rfl
/-- Explicit formula for `route2Ops`. -/
theorem route2Ops_eq (N a b : ℕ) (op01 : List MacroOp) :
    route2Ops N a b op01 =
      let b1 := if b < a then b + 1 else b
      moveDownOps N 0 a ++ moveDownOps N 1 b1 ++ op01 ++
      unmoveDownOps N 1 b1 ++ unmoveDownOps N 0 a := rfl
/-- Explicit formula for `route3Ops`. -/
theorem route3Ops_eq (N a b c : ℕ) (op012 : List MacroOp) :
    route3Ops N a b c op012 =
      let b1 := if b < a then b + 1 else b
      let c1 := if c < a then c + 1 else c
      let c2 := if c1 < b1 then c1 + 1 else c1
      moveDownOps N 0 a ++ moveDownOps N 1 b1 ++ moveDownOps N 2 c2 ++ op012 ++
      unmoveDownOps N 2 c2 ++ unmoveDownOps N 1 b1 ++ unmoveDownOps N 0 a := rfl
/-- Explicit formula for `compilePhaseCodes`. -/
theorem compilePhaseCodes_eq (N : ℕ) (gs : List PhaseGateCode) :
    compilePhaseCodes N gs = cycPowOps N ++ gs.flatMap (compilePhaseCode N) := rfl
/-- Explicit branching formula for `compilePhaseCode`. -/
theorem compilePhaseCode_eq_if (N : ℕ) (c : PhaseGateCode) :
    compilePhaseCode N c =
      if c.1 then
        if c.2.2.2.length == 0 then
          route1Ops N c.2.2.1
            [.gate1 (if c.2.1 then .tInv else .tGate),
              .gate1 (if c.2.1 then .tInv else .tGate)]
        else if c.2.2.2.length == 1 then
          route2Ops N (c.2.2.2.headD 0) c.2.2.1 (cs01Ops N c.2.1)
        else []
      else if c.2.1 then
        if c.2.2.2.length == 0 then route1Ops N c.2.2.1 [.gate1 .had] else []
      else if c.2.2.2.length == 0 then
        route1Ops N c.2.2.1 [.gate1 .not]
      else if c.2.2.2.length == 1 then
        route2Ops N (c.2.2.2.headD 0) c.2.2.1 (cnot01Ops N)
      else if c.2.2.2.length == 2 then
        route3Ops N (c.2.2.2.headD 0) (c.2.2.2.tail.headD 0) c.2.2.1 (toffoli012Ops N)
      else [] := by
  rcases c with ⟨isPhase, flag, t, cs⟩
  cases isPhase <;> cases flag <;> rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, cs⟩⟩⟩ <;>
    simp [compilePhaseCode]

/-! #### Exact Unitary Correctness of Compiled Gadgets -/

private theorem applyWire_had_ket {N : ℕ} (k : ℕ) (hk : k < N) (z : Fin N → Bool) :
    applyWire N k hk .had (ket z) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update z ⟨k, hk⟩ false) +
          (if z ⟨k, hk⟩ then (-1 : ℂ) else 1) •
            ket (Function.update z ⟨k, hk⟩ true)) := by
  ext y
  rw [applyWire_ket_apply]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply,
    smul_eq_mul]
  by_cases hc : ∀ j : Fin N, j.val ≠ k → y j = z j
  · rw [ite_eq_left hc]
    have hy_eq (b : Bool) : (y = Function.update z ⟨k, hk⟩ b) ↔ y ⟨k, hk⟩ = b := by
      constructor
      · rintro rfl; simp
      · intro hb; funext j
        by_cases hj : j.val = k
        · have hj' : j = ⟨k, hk⟩ := Fin.ext hj; rw [hj', Function.update_self]; exact hb
        · rw [Function.update_of_ne (fun h => hj (congrArg Fin.val h))]; exact hc j hj
    rw [if_congr (hy_eq false) rfl rfl, if_congr (hy_eq true) rfl rfl]
    cases y ⟨k, hk⟩ <;> cases z ⟨k, hk⟩ <;>
      simp [Gate1Op.toMatrix_apply, Gate1Op.toQSqrt2I_had,
        evalQSqrt2I_qzInvSqrt2, evalQSqrt2I_qzNegInvSqrt2]
  · rw [ite_eq_right hc]
    have hne (b : Bool) : y ≠ Function.update z ⟨k, hk⟩ b := by
      rintro rfl; apply hc; intro j hj
      exact Function.update_of_ne (fun h => hj (congrArg Fin.val h)) _ _
    simp [hne false, hne true]

private theorem cycPowOps_wire1_conj {N : ℕ} (hN : 2 ≤ N) (v : Gate1Op) :
    evalMacroOps N hN (cycPowOps (N - 1) ++ [.gate1 v, .cyc]) = applyWire N 1 (by omega) v := by
  refine qubits_equiv_eq_of_ket fun x => ?_
  rw [evalMacroOps_append, evalMacroOps_cons, evalMacroOps_cons, evalMacroOps_nil,
    LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, evalMacroOps_cycPowOps_ket hN (N - 1) x]
  change cycEquiv N hN (applyWire0 N hN v (ket _)) = _
  have hcyc_shift (z : Fin N → Bool) :
      (fun i : Fin N => z ⟨(i.val + N - (N - 1) % N) % N, Nat.mod_lt _ (by omega)⟩) =
        cycPermInv N hN z := by
    funext i; rw [cycPermInv_apply]; congr 1; apply Fin.ext; dsimp only
    rw [Nat.mod_eq_of_lt (by omega : N - 1 < N), show i.val + N - (N - 1) = i.val + 1 by omega]
  rw [hcyc_shift]
  ext y
  rw [cycEquiv_apply, applyWire0_ket_apply, applyWire_ket_apply]
  have h0inv (z : Fin N → Bool) : cycPermInv N hN z ⟨0, by omega⟩ = z ⟨1, by omega⟩ := by
    rw [cycPermInv_apply]; congr 1; apply Fin.ext; dsimp only
    rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  have hiff : (∀ j : Fin N, j.val ≠ 0 → cycPermInv N hN y j = cycPermInv N hN x j) ↔
      ∀ j : Fin N, j.val ≠ 1 → y j = x j := by
    constructor <;> intro h j hj1
    · let k : Fin N := ⟨(j.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
      have hk0 : k.val ≠ 0 := by
        dsimp only [k]
        by_cases h0 : j.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show j.val + N - 1 = (j.val - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
      have hstep := h k hk0
      have hkj (z : Fin N → Bool) : cycPermInv N hN z k = z j :=
        congrFun ((cycPerm_inv N hN).2 z) j
      rwa [hkj, hkj] at hstep
    · refine h ⟨(j.val + 1) % N, Nat.mod_lt _ (by omega)⟩ fun h1 => ?_
      dsimp only at h1
      have hjlt := j.isLt
      by_cases hlast : j.val + 1 < N
      · rw [Nat.mod_eq_of_lt hlast] at h1; omega
      · rw [show j.val + 1 = N by omega, Nat.mod_self] at h1; omega
  by_cases hc : ∀ j : Fin N, j.val ≠ 0 → cycPermInv N hN y j = cycPermInv N hN x j
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), h0inv, h0inv]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]

theorem evalMacroOps_cs01Ops_ket {N : ℕ} (hN : 2 ≤ N) (inv : Bool) (x : Fin N → Bool) :
    evalMacroOps N hN (cs01Ops N inv) (ket x) =
      (if x ⟨0, by omega⟩ && x ⟨1, by omega⟩ then (if inv then -Complex.I else Complex.I) else 1) •
        ket x := by
  unfold cs01Ops
  rw [List.append_assoc, evalMacroOps_append, LinearIsometryEquiv.trans_apply,
    evalMacroOps_cons, evalMacroOps_nil, LinearIsometryEquiv.trans_refl, cycPowOps_wire1_conj hN]
  change applyWire N 1 (by omega) (if inv then .tInv else .tGate) (ctPairEquiv N hN inv (ket x)) = _
  rw [ctPairEquiv_ket, map_smul]
  have h1 : applyWire N 1 (by omega) (if inv then .tInv else .tGate) (ket x) =
      (if x ⟨1, by omega⟩ then
        (if inv then evalQSqrt2I qzOmegaConj else evalQSqrt2I qzOmega) else 1) • ket x := by
    ext y
    rw [applyWire_ket_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
    by_cases hy : y = x
    · subst y; rw [ite_eq_left rfl, ite_eq_left (fun _ _ => rfl), mul_one]
      cases inv <;> cases x ⟨1, by omega⟩ <;>
        simp [Gate1Op.toMatrix_apply, Gate1Op.toQSqrt2I_tGate, Gate1Op.toQSqrt2I_tInv,
          evalQSqrt2I_qzOne]
    · rw [ite_eq_right hy, mul_zero]
      by_cases hc : ∀ j : Fin N, j.val ≠ 1 → y j = x j
      · rw [ite_eq_left hc]
        have hne : y ⟨1, by omega⟩ ≠ x ⟨1, by omega⟩ := by
          intro heq; apply hy; funext j
          by_cases hj : j.val = 1
          · have hj1 : j = ⟨1, by omega⟩ := Fin.ext hj; rw [hj1]; exact heq
          · exact hc j hj
        cases inv <;> cases h1 : y ⟨1, by omega⟩ <;> cases h2 : x ⟨1, by omega⟩ <;>
          simp_all [Gate1Op.toMatrix_apply, Gate1Op.toQSqrt2I_tGate, Gate1Op.toQSqrt2I_tInv,
            evalQSqrt2I_qzZero]
      · rw [ite_eq_right hc]
  rw [h1, smul_smul]; congr 1
  rw [ctPairPhase_eq]
  cases inv <;> cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;>
    simp [evalQSqrt2I_qzOmega_sq, evalQSqrt2I_qzOmegaConj_sq, evalQSqrt2I_qzOmega_mul_conj,
      mul_comm]

theorem evalMacroOps_cnot01Ops_ket {N : ℕ} (hN : 2 ≤ N) (x : Fin N → Bool) :
    evalMacroOps N hN (cnot01Ops N) (ket x) =
      ket (Function.update x ⟨1, by omega⟩ (x ⟨1, by omega⟩ ^^ x ⟨0, by omega⟩)) := by
  have hcz_ket (z : Fin N → Bool) :
      evalMacroOps N hN (cs01Ops N false ++ cs01Ops N false) (ket z) =
        (if z ⟨0, by omega⟩ && z ⟨1, by omega⟩ then (-1 : ℂ) else 1) • ket z := by
    rw [evalMacroOps_append, LinearIsometryEquiv.trans_apply, evalMacroOps_cs01Ops_ket, map_smul,
      evalMacroOps_cs01Ops_ket, smul_smul]
    congr 1; cases z ⟨0, by omega⟩ <;> cases z ⟨1, by omega⟩ <;> simp
  have hdecomp : cnot01Ops N =
      (cycPowOps (N - 1) ++ [.gate1 .had, .cyc]) ++
      (cs01Ops N false ++ cs01Ops N false) ++
      (cycPowOps (N - 1) ++ [.gate1 .had, .cyc]) := by
    unfold cnot01Ops; simp [List.append_assoc]
  rw [hdecomp, evalMacroOps_append, evalMacroOps_append, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, cycPowOps_wire1_conj hN .had, applyWire_had_ket,
    map_smul, map_add, map_smul, hcz_ket, map_smul, hcz_ket, map_add, map_smul, map_smul,
    map_smul, applyWire_had_ket, applyWire_had_ket]
  have h0ne1 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hupd_f (b : Bool) : Function.update (Function.update x ⟨1, by omega⟩ b) ⟨1, by omega⟩ false =
      Function.update x ⟨1, by omega⟩ false := by simp
  have hupd_t (b : Bool) : Function.update (Function.update x ⟨1, by omega⟩ b) ⟨1, by omega⟩ true =
      Function.update x ⟨1, by omega⟩ true := by simp
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [Function.update_self, Function.update_of_ne h0ne1, hupd_f, hupd_t, Bool.and_false,
    Bool.and_true, ↓reduceIte, Bool.false_eq_true]
  cases hx0 : x ⟨0, by omega⟩ <;> cases hx1 : x ⟨1, by omega⟩ <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, one_smul, neg_smul, smul_add, smul_smul]
  all_goals
    ext y
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]
    ring_nf
    rw [h2]
    ring

theorem evalMacroOps_cnot10Ops_ket {N : ℕ} (hN : 2 ≤ N) (x : Fin N → Bool) :
    evalMacroOps N hN (cnot10Ops N) (ket x) =
      ket (Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ ^^ x ⟨1, by omega⟩)) := by
  have hcz_ket (z : Fin N → Bool) :
      evalMacroOps N hN (cs01Ops N false ++ cs01Ops N false) (ket z) =
        (if z ⟨0, by omega⟩ && z ⟨1, by omega⟩ then (-1 : ℂ) else 1) • ket z := by
    rw [evalMacroOps_append, LinearIsometryEquiv.trans_apply, evalMacroOps_cs01Ops_ket, map_smul,
      evalMacroOps_cs01Ops_ket, smul_smul]
    congr 1; cases z ⟨0, by omega⟩ <;> cases z ⟨1, by omega⟩ <;> simp
  have hdecomp : cnot10Ops N =
      [.gate1 .had] ++ (cs01Ops N false ++ cs01Ops N false) ++ [.gate1 .had] := by
    unfold cnot10Ops; simp [List.append_assoc]
  rw [hdecomp, evalMacroOps_append, evalMacroOps_append, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, evalMacroOps_cons, evalMacroOps_nil,
    LinearIsometryEquiv.trans_refl]
  change applyWire N 0 (by omega) .had (evalMacroOps N hN (cs01Ops N false ++ cs01Ops N false)
    (applyWire N 0 (by omega) .had (ket x))) = _
  rw [applyWire_had_ket, map_smul, map_add, map_smul, hcz_ket, map_smul, hcz_ket, map_add,
    map_smul, map_smul, map_smul, applyWire_had_ket, applyWire_had_ket]
  have h1ne0 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have hupd_f (b : Bool) : Function.update (Function.update x ⟨0, by omega⟩ b) ⟨0, by omega⟩ false =
      Function.update x ⟨0, by omega⟩ false := by simp
  have hupd_t (b : Bool) : Function.update (Function.update x ⟨0, by omega⟩ b) ⟨0, by omega⟩ true =
      Function.update x ⟨0, by omega⟩ true := by simp
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [Function.update_self, Function.update_of_ne h1ne0, hupd_f, hupd_t, Bool.false_and,
    Bool.true_and, ↓reduceIte, Bool.false_eq_true]
  cases hx0 : x ⟨0, by omega⟩ <;> cases hx1 : x ⟨1, by omega⟩ <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, one_smul, neg_smul, smul_add, smul_smul]
  all_goals
    ext y
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]
    ring_nf
    rw [h2]
    ring

theorem evalMacroOps_swap01Ops_ket {N : ℕ} (hN : 2 ≤ N) (x : Fin N → Bool) :
    evalMacroOps N hN (swap01Ops N) (ket x) = ket (swapAdjBits 0 (by omega) x) := by
  unfold swap01Ops
  rw [evalMacroOps_append, evalMacroOps_append, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, evalMacroOps_cnot01Ops_ket, evalMacroOps_cnot10Ops_ket,
    evalMacroOps_cnot01Ops_ket]
  congr 1; funext j
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  by_cases h0 : j = ⟨0, by omega⟩
  · subst h0
    simp only [Function.update_self, Function.update_of_ne h01, Function.update_of_ne h01.symm,
      swapAdjBits_eq]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> rfl
  · by_cases h1 : j = ⟨1, by omega⟩
    · subst h1
      simp only [Function.update_self, Function.update_of_ne h01, Function.update_of_ne h01.symm,
        swapAdjBits_eq]
      cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> rfl
    · simp [swapAdjBits_eq, Function.update_of_ne h0, Function.update_of_ne h1]

theorem evalMacroOps_cv01Ops_ket {N : ℕ} (hN : 2 ≤ N) (inv : Bool) (x : Fin N → Bool) :
    evalMacroOps N hN (cv01Ops N inv) (ket x) =
      if x ⟨0, by omega⟩ then
        ((1 + (if inv then -Complex.I else Complex.I)) / 2 : ℂ) • ket x +
        ((1 - (if inv then -Complex.I else Complex.I)) / 2 : ℂ) •
          ket (Function.update x ⟨1, by omega⟩ (!x ⟨1, by omega⟩))
      else ket x := by
  have hdecomp : cv01Ops N inv =
      (cycPowOps (N - 1) ++ [.gate1 .had, .cyc]) ++ cs01Ops N inv ++
      (cycPowOps (N - 1) ++ [.gate1 .had, .cyc]) := by
    unfold cv01Ops; simp [List.append_assoc]
  rw [hdecomp, evalMacroOps_append, evalMacroOps_append, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, cycPowOps_wire1_conj hN .had, applyWire_had_ket,
    map_smul, map_add, map_smul, evalMacroOps_cs01Ops_ket, map_smul, evalMacroOps_cs01Ops_ket,
    map_add, map_smul, map_smul, map_smul, applyWire_had_ket, applyWire_had_ket]
  have h0ne1 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hupd_f (b : Bool) : Function.update (Function.update x ⟨1, by omega⟩ b) ⟨1, by omega⟩ false =
      Function.update x ⟨1, by omega⟩ false := by simp
  have hupd_t (b : Bool) : Function.update (Function.update x ⟨1, by omega⟩ b) ⟨1, by omega⟩ true =
      Function.update x ⟨1, by omega⟩ true := by simp
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [Function.update_self, Function.update_of_ne h0ne1, hupd_f, hupd_t, Bool.and_false,
    Bool.and_true, ↓reduceIte, Bool.false_eq_true]
  cases hx0 : x ⟨0, by omega⟩ <;> cases hx1 : x ⟨1, by omega⟩
  all_goals
    have hx_self : Function.update x ⟨1, by omega⟩ (x ⟨1, by omega⟩) = x := by
      funext j; by_cases hj : j = ⟨1, by omega⟩ <;> simp [hj]
    rw [hx1] at hx_self
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, one_smul, neg_smul,
      smul_add, smul_smul, hx_self]
    ext y
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul]
    ring_nf
    rw [h2]
    ring

theorem evalMacroOps_toffoli012Ops_ket {N : ℕ} (hN : 3 ≤ N) (x : Fin N → Bool) :
    evalMacroOps N (by omega) (toffoli012Ops N) (ket x) =
      ket (Function.update x ⟨2, by omega⟩
        (x ⟨2, by omega⟩ ^^ (x ⟨0, by omega⟩ && x ⟨1, by omega⟩))) := by
  have hN2 : 2 ≤ N := by omega
  have hcv12_ket (inv : Bool) (z : Fin N → Bool) :
      evalMacroOps N hN2 [.cyc] (evalMacroOps N hN2 (cv01Ops N inv)
        (evalMacroOps N hN2 (cycPowOps (N - 1)) (ket z))) =
        if z ⟨1, by omega⟩ then
          ((1 + (if inv then -Complex.I else Complex.I)) / 2 : ℂ) • ket z +
          ((1 - (if inv then -Complex.I else Complex.I)) / 2 : ℂ) •
            ket (Function.update z ⟨2, by omega⟩ (!z ⟨2, by omega⟩))
        else ket z := by
    rw [evalMacroOps_cycPowOps_ket hN2 (N - 1) z]
    have hshift : (fun i : Fin N => z ⟨(i.val + N - (N - 1) % N) % N, Nat.mod_lt _ (by omega)⟩) =
        cycPermInv N hN2 z := by
      funext i; rw [cycPermInv_apply]; congr 1; apply Fin.ext; dsimp only
      rw [Nat.mod_eq_of_lt (by omega : N - 1 < N), show i.val + N - (N - 1) = i.val + 1 by omega]
    rw [hshift, evalMacroOps_cv01Ops_ket]
    have hz0 : cycPermInv N hN2 z ⟨0, by omega⟩ = z ⟨1, by omega⟩ := by
      rw [cycPermInv_apply]; congr 1; apply Fin.ext; dsimp only
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    have hz1 : cycPermInv N hN2 z ⟨1, by omega⟩ = z ⟨2, by omega⟩ := by
      rw [cycPermInv_apply]; congr 1; apply Fin.ext; dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]
    have hcyc1 (w : Fin N → Bool) :
        evalMacroOps N hN2 [.cyc] (ket w) = ket (cycPerm N hN2 w) := by
      rw [evalMacroOps_cons, evalMacroOps_nil, LinearIsometryEquiv.trans_refl]
      exact cycEquiv_ket N hN2 w
    have hcyc_upd : cycPerm N hN2 (Function.update (cycPermInv N hN2 z) ⟨1, by omega⟩
        (!z ⟨2, by omega⟩)) = Function.update z ⟨2, by omega⟩ (!z ⟨2, by omega⟩) := by
      funext j
      by_cases hj : j = ⟨2, by omega⟩
      · subst hj; rw [cycPerm_apply]
        have hidx : (⟨(2 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨1, by omega⟩ := by
          apply Fin.ext; dsimp only
          rw [show 2 + N - 1 = 1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hidx, Function.update_self, Function.update_self]
      · rw [cycPerm_apply]
        have hne : (⟨(j.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
          intro h; apply hj; apply Fin.ext; dsimp only
          have hv := congrArg Fin.val h; dsimp only at hv
          have hjlt := j.isLt
          by_cases h0 : j.val = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [show j.val + N - 1 = (j.val - 1) + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hv; omega
        rw [Function.update_of_ne hne, Function.update_of_ne hj]
        exact congrFun ((cycPerm_inv N hN2).2 z) j
    rw [hz0, hz1]
    by_cases hz : z ⟨1, by omega⟩ = true
    · rw [ite_eq_left hz, ite_eq_left hz, map_add, map_smul, map_smul, hcyc1, hcyc1,
        (cycPerm_inv N hN2).2 z, hcyc_upd]
    · rw [ite_eq_right hz, ite_eq_right hz, hcyc1, (cycPerm_inv N hN2).2 z]
  unfold toffoli012Ops
  dsimp only
  simp only [evalMacroOps_append, LinearIsometryEquiv.trans_apply]
  have h12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  let xf := Function.update x ⟨2, by omega⟩ (!x ⟨2, by omega⟩)
  have hxf_flip : Function.update xf ⟨2, by omega⟩ (!xf ⟨2, by omega⟩) = x := by
    funext j; by_cases hj : j = ⟨2, by omega⟩ <;> simp [xf, hj]
  cases hx0 : x ⟨0, by omega⟩ <;> cases hx1 : x ⟨1, by omega⟩
  · rw [hcv12_ket false x, hx1, ite_eq_right Bool.false_ne_true,
      evalMacroOps_cnot01Ops_ket, hx0, hx1, Bool.false_xor]
    have hu1 : Function.update x ⟨1, by omega⟩ false = x := by
      funext j; by_cases hj : j = ⟨1, by omega⟩ <;> simp [hj, hx1]
    rw [hu1, hcv12_ket true x, hx1, ite_eq_right Bool.false_ne_true,
      evalMacroOps_cnot01Ops_ket, hx0, hx1, Bool.false_xor, hu1,
      evalMacroOps_swap01Ops_ket]
    have hsw : swapAdjBits 0 (by omega) x = x := by
      funext j; by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp [swapAdjBits_eq, h01, hx0, hx1]
      · by_cases h1 : j = ⟨1, by omega⟩
        · subst h1; simp [swapAdjBits_eq, hx0, hx1]
        · simp [swapAdjBits_eq, Function.update_of_ne h0, Function.update_of_ne h1]
    rw [hsw, hcv12_ket false x, hx1, ite_eq_right Bool.false_ne_true,
      evalMacroOps_swap01Ops_ket, hsw]
    simp
  · rw [hcv12_ket false x, hx1, ite_eq_left rfl]
    simp only [map_add, map_smul]
    rw [evalMacroOps_cnot01Ops_ket, evalMacroOps_cnot01Ops_ket]
    have hux : Function.update x ⟨1, by omega⟩ (x ⟨1, by omega⟩ ^^ x ⟨0, by omega⟩) = x := by
      funext j; by_cases hj : j = ⟨1, by omega⟩ <;> simp [hj, hx0, hx1]
    have huf : Function.update xf ⟨1, by omega⟩ (xf ⟨1, by omega⟩ ^^ xf ⟨0, by omega⟩) = xf := by
      funext j; by_cases hj : j = ⟨1, by omega⟩
      · subst hj; simp [xf, h02, h12, hx0, hx1]
      · simp [hj]
    rw [hux, huf, hcv12_ket true x, hcv12_ket true xf]
    have hxf1 : xf ⟨1, by omega⟩ = true := by simp [xf, h12, hx1]
    rw [hx1, hxf1, ite_eq_left rfl, ite_eq_left rfl, hxf_flip]
    have hcancel :
        ((1 + Complex.I) / 2 : ℂ) •
            (((1 + -Complex.I) / 2 : ℂ) • ket x + ((1 - -Complex.I) / 2 : ℂ) • ket xf) +
        ((1 - Complex.I) / 2 : ℂ) •
            (((1 + -Complex.I) / 2 : ℂ) • ket xf + ((1 - -Complex.I) / 2 : ℂ) • ket x) =
        ket x := by
      ext y
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(ket x).ofLp y / 2 + (ket xf).ofLp y / 2) * Complex.I_sq
    simp only [↓reduceIte, Bool.false_eq_true, ← map_smul, ← map_add] at hcancel ⊢
    rw [hcancel, evalMacroOps_cnot01Ops_ket, hux, evalMacroOps_swap01Ops_ket]
    have hsw1 : (swapAdjBits 0 (by omega) x) ⟨1, by omega⟩ = false := by
      simp [swapAdjBits_eq, hx0]
    rw [hcv12_ket false _, hsw1, ite_eq_right Bool.false_ne_true, evalMacroOps_swap01Ops_ket]
    have hsw2 : swapAdjBits 0 (by omega) (swapAdjBits 0 (by omega) x) = x := by
      funext j
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp [swapAdjBits_eq, h01]
      · by_cases h1 : j = ⟨1, by omega⟩
        · subst h1; simp [swapAdjBits_eq, h01]
        · simp [swapAdjBits_eq, Function.update_of_ne h0, Function.update_of_ne h1]
    rw [hsw2]; simp
  · rw [hcv12_ket false x, hx1, ite_eq_right Bool.false_ne_true,
      evalMacroOps_cnot01Ops_ket, hx0, hx1, Bool.false_xor]
    let x1 := Function.update x ⟨1, by omega⟩ true
    have hx1_1 : x1 ⟨1, by omega⟩ = true := by simp [x1]
    let x1f := Function.update x1 ⟨2, by omega⟩ (!x1 ⟨2, by omega⟩)
    have hcn_x1 : Function.update x1 ⟨1, by omega⟩ (x1 ⟨1, by omega⟩ ^^ x1 ⟨0, by omega⟩) = x := by
      funext j; by_cases hj : j = ⟨1, by omega⟩ <;> simp [x1, hj, hx0, hx1]
    have hcn_x1f :
        Function.update x1f ⟨1, by omega⟩ (x1f ⟨1, by omega⟩ ^^ x1f ⟨0, by omega⟩) = xf := by
      funext j; by_cases hj : j = ⟨1, by omega⟩
      · subst hj; simp [x1f, x1, xf, h02, h12, hx0, hx1]
      · by_cases hj2 : j = ⟨2, by omega⟩
        · subst hj2; simp [x1f, x1, xf, h12.symm]
        · simp [x1f, x1, xf, hj, hj2]
    rw [hcv12_ket true x1, hx1_1, ite_eq_left rfl]
    simp only [map_add, map_smul]
    rw [evalMacroOps_cnot01Ops_ket, evalMacroOps_cnot01Ops_ket, hcn_x1, hcn_x1f,
      evalMacroOps_swap01Ops_ket, evalMacroOps_swap01Ops_ket]
    let xs := swapAdjBits 0 (by omega) x
    let xsf := swapAdjBits 0 (by omega) xf
    have hxs1 : xs ⟨1, by omega⟩ = true := by simp [xs, swapAdjBits_eq, hx0]
    have hxsf1 : xsf ⟨1, by omega⟩ = true := by simp [xsf, xf, swapAdjBits_eq, h02, hx0]
    have hxs_upd : Function.update xs ⟨2, by omega⟩ (!xs ⟨2, by omega⟩) = xsf := by
      funext j
      by_cases h2 : j = ⟨2, by omega⟩
      · subst h2; simp [xs, xsf, xf, swapAdjBits_eq, h02.symm, h12.symm]
      · by_cases h0 : j = ⟨0, by omega⟩
        · subst h0; simp [xs, xsf, xf, swapAdjBits_eq, h01, h02, h12]
        · by_cases h1 : j = ⟨1, by omega⟩
          · subst h1; simp [xs, xsf, xf, swapAdjBits_eq, h02, h12]
          · simp [xs, xsf, xf, swapAdjBits_eq, h0, h1, h2]
    have hxsf_upd : Function.update xsf ⟨2, by omega⟩ (!xsf ⟨2, by omega⟩) = xs := by
      funext j
      by_cases h2 : j = ⟨2, by omega⟩
      · subst h2; simp [xs, xsf, xf, swapAdjBits_eq, h02.symm, h12.symm]
      · by_cases h0 : j = ⟨0, by omega⟩
        · subst h0; simp [xs, xsf, xf, swapAdjBits_eq, h01, h02, h12]
        · by_cases h1 : j = ⟨1, by omega⟩
          · subst h1; simp [xs, xsf, xf, swapAdjBits_eq, h02, h12]
          · simp [xs, xsf, xf, swapAdjBits_eq, h0, h1, h2]
    rw [show swapAdjBits 0 (by omega) x = xs from rfl,
      show swapAdjBits 0 (by omega) xf = xsf from rfl,
      hcv12_ket false xs, hcv12_ket false xsf,
      hxs1, hxsf1, ite_eq_left rfl, ite_eq_left rfl, hxs_upd, hxsf_upd]
    have hcancel :
        ((1 + -Complex.I) / 2 : ℂ) •
            (((1 + Complex.I) / 2 : ℂ) • ket xs + ((1 - Complex.I) / 2 : ℂ) • ket xsf) +
        ((1 - -Complex.I) / 2 : ℂ) •
            (((1 + Complex.I) / 2 : ℂ) • ket xsf + ((1 - Complex.I) / 2 : ℂ) • ket xs) =
        ket xs := by
      ext y
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(ket xs).ofLp y / 2 + (ket xsf).ofLp y / 2) * Complex.I_sq
    simp only [↓reduceIte, Bool.false_eq_true, ← map_smul, ← map_add] at hcancel ⊢
    rw [hcancel, evalMacroOps_swap01Ops_ket]
    have hsw2 : swapAdjBits 0 (by omega) xs = x := by
      funext j
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp [xs, swapAdjBits_eq, h01]
      · by_cases h1 : j = ⟨1, by omega⟩
        · subst h1; simp [xs, swapAdjBits_eq, h01]
        · simp [xs, swapAdjBits_eq, Function.update_of_ne h0, Function.update_of_ne h1]
    rw [hsw2]; simp
  · rw [hcv12_ket false x, hx1, ite_eq_left rfl]
    simp only [map_add, map_smul]
    rw [evalMacroOps_cnot01Ops_ket, evalMacroOps_cnot01Ops_ket]
    let x0 := Function.update x ⟨1, by omega⟩ false
    let x0f := Function.update xf ⟨1, by omega⟩ false
    have hcn1 : Function.update x ⟨1, by omega⟩ (x ⟨1, by omega⟩ ^^ x ⟨0, by omega⟩) = x0 := by
      simp [x0, hx0, hx1]
    have hcn1f : Function.update xf ⟨1, by omega⟩ (xf ⟨1, by omega⟩ ^^ xf ⟨0, by omega⟩) = x0f := by
      simp [x0f, xf, h02, h12, hx0, hx1]
    have hx0_1 : x0 ⟨1, by omega⟩ = false := by simp [x0]
    have hx0f_1 : x0f ⟨1, by omega⟩ = false := by simp [x0f]
    have hcn2 : Function.update x0 ⟨1, by omega⟩ (x0 ⟨1, by omega⟩ ^^ x0 ⟨0, by omega⟩) = x := by
      funext j; by_cases hj : j = ⟨1, by omega⟩ <;> simp [x0, hj, h01, hx0, hx1]
    have hcn2f :
        Function.update x0f ⟨1, by omega⟩ (x0f ⟨1, by omega⟩ ^^ x0f ⟨0, by omega⟩) = xf := by
      funext j; by_cases hj : j = ⟨1, by omega⟩
      · subst hj; simp [x0f, xf, h01, h02, h12, hx0, hx1]
      · simp [x0f, hj]
    have hswx : swapAdjBits 0 (by omega) x = x := by
      funext j; by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp [swapAdjBits_eq, h01, hx0, hx1]
      · by_cases h1 : j = ⟨1, by omega⟩
        · subst h1; simp [swapAdjBits_eq, hx0, hx1]
        · simp [swapAdjBits_eq, Function.update_of_ne h0, Function.update_of_ne h1]
    have hswxf : swapAdjBits 0 (by omega) xf = xf := by
      funext j; by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp [swapAdjBits_eq, xf, h01, h02, h12, hx0, hx1]
      · by_cases h1 : j = ⟨1, by omega⟩
        · subst h1; simp [swapAdjBits_eq, xf, h02, h12, hx0, hx1]
        · simp [swapAdjBits_eq, Function.update_of_ne h0, Function.update_of_ne h1]
    have hxf1 : xf ⟨1, by omega⟩ = true := by simp [xf, h12, hx1]
    rw [hcn1, hcn1f, hcv12_ket true x0, hcv12_ket true x0f, hx0_1, hx0f_1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalMacroOps_cnot01Ops_ket, evalMacroOps_cnot01Ops_ket,
      hcn2, hcn2f, evalMacroOps_swap01Ops_ket, evalMacroOps_swap01Ops_ket,
      hswx, hswxf, hcv12_ket false x, hcv12_ket false xf,
      hx1, hxf1, ite_eq_left rfl, ite_eq_left rfl, hxf_flip]
    have hsq :
        ((1 + Complex.I) / 2 : ℂ) •
            (((1 + Complex.I) / 2 : ℂ) • ket x + ((1 - Complex.I) / 2 : ℂ) • ket xf) +
        ((1 - Complex.I) / 2 : ℂ) •
            (((1 + Complex.I) / 2 : ℂ) • ket xf + ((1 - Complex.I) / 2 : ℂ) • ket x) =
        ket xf := by
      ext y
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ((ket x).ofLp y / 2 - (ket xf).ofLp y / 2) * Complex.I_sq
    simp only [Bool.false_eq_true, ↓reduceIte, ← map_smul, ← map_add]
    rw [hsq, evalMacroOps_swap01Ops_ket, hswxf]
    simp [xf]

/-- Action of `swapAdjOps N p` on computational basis states. -/
theorem evalMacroOps_swapAdjOps_ket {N : ℕ} (hN : 2 ≤ N) (p : ℕ) (hp : p + 1 < N)
    (x : Fin N → Bool) :
    evalMacroOps N hN (swapAdjOps N p) (ket x) = ket (swapAdjBits p hp x) := by
  unfold swapAdjOps
  rw [evalMacroOps_append, evalMacroOps_append, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, evalMacroOps_cycPowOps_ket, evalMacroOps_swap01Ops_ket,
    evalMacroOps_cycPowOps_ket]
  congr 1; funext j
  have hmod1 (k : ℕ) (hk : k < N) :
      ((k + N - p % N) % N + N - (N - p) % N) % N = k := by
    rw [Nat.mod_eq_of_lt (by omega : p < N)]
    by_cases hp0 : p = 0
    · subst hp0; simp [Nat.mod_eq_of_lt hk]
    · rw [Nat.mod_eq_of_lt (by omega : N - p < N)]
      by_cases hkp : p ≤ k
      · rw [show k + N - p = (k - p) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k - p < N), show k - p + N - (N - p) = k by omega,
          Nat.mod_eq_of_lt hk]
      · rw [Nat.mod_eq_of_lt (by omega : k + N - p < N),
          show k + N - p + N - (N - p) = k + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hidx_eq (m : ℕ) (hm : m < N) :
      (⟨(j.val + N - p % N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨m, hm⟩ ↔
        j.val = (m + p) % N := by
    rw [Fin.mk.injEq, Nat.mod_eq_of_lt (by omega : p < N)]
    have hj := j.isLt
    constructor
    · intro h
      have h1 := congrArg (fun t => (t + p) % N) h
      rw [← h1, Nat.mod_add_mod]
      have : j.val + N - p + p = j.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · intro h; rw [h]
      by_cases hmp : m + p < N
      · rw [Nat.mod_eq_of_lt hmp, show m + p + N - p = m + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hm]
      · rw [show m + p = (m + p - N) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : m + p - N < N), show m + p - N + N - p = m by omega,
          Nat.mod_eq_of_lt hm]
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hp_ne : (⟨p, by omega⟩ : Fin N) ≠ ⟨p + 1, hp⟩ := by simp [Fin.ext_iff]
  by_cases hjp : j.val = p
  · have h1 : (⟨(j.val + N - p % N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨0, by omega⟩ :=
      (hidx_eq 0 (by omega)).mpr (by rw [zero_add, Nat.mod_eq_of_lt (by omega)]; exact hjp)
    rw [h1]
    simp only [swapAdjBits_eq, Function.update_of_ne h01, Function.update_self]
    have hjj : j = ⟨p, by omega⟩ := Fin.ext hjp
    rw [hjj, Function.update_of_ne hp_ne, Function.update_self]
    congr 1; apply Fin.ext; dsimp only
    by_cases hp0 : p = 0
    · subst hp0; simp [Nat.mod_eq_of_lt hp]
    · rw [Nat.mod_eq_of_lt (by omega : N - p < N), show 1 + N - (N - p) = p + 1 by omega,
        Nat.mod_eq_of_lt hp]
  · by_cases hjp1 : j.val = p + 1
    · have h1 : (⟨(j.val + N - p % N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨1, by omega⟩ :=
        (hidx_eq 1 (by omega)).mpr (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [h1]
      simp only [swapAdjBits_eq, Function.update_self]
      have hjj : j = ⟨p + 1, hp⟩ := Fin.ext hjp1
      rw [hjj, Function.update_self]
      congr 1; apply Fin.ext; dsimp only
      by_cases hp0 : p = 0
      · subst hp0; simp
      · rw [Nat.mod_eq_of_lt (by omega : N - p < N), show 0 + N - (N - p) = p by omega,
          Nat.mod_eq_of_lt (by omega)]
    · have hne0 : (⟨(j.val + N - p % N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ≠
          ⟨0, by omega⟩ := by
        intro h
        exact hjp ((hidx_eq 0 (by omega)).mp h |>.trans
          (by rw [zero_add, Nat.mod_eq_of_lt (by omega)]))
      have hne1 : (⟨(j.val + N - p % N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ≠
          ⟨1, by omega⟩ := by
        intro h; apply hjp1; have := (hidx_eq 1 (by omega)).mp h
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      simp only [swapAdjBits_eq, Function.update_of_ne hne1, Function.update_of_ne hne0,
        Function.update_of_ne (show j ≠ ⟨p + 1, hp⟩ from fun h => hjp1 (congrArg Fin.val h)),
        Function.update_of_ne (show j ≠ ⟨p, by omega⟩ from fun h => hjp (congrArg Fin.val h))]
      congr 1; apply Fin.ext; exact hmod1 j.val j.isLt

/-- Permutation of wire indices induced by `moveDownOps N tgt src` (`tgt ≤ src < N`). -/
@[expose] def moveDownIdx (tgt src i : ℕ) : ℕ :=
  if i = tgt then src
  else if tgt < i ∧ i ≤ src then i - 1
  else i

private theorem moveDownIdx_lt {N tgt src i : ℕ} (hsrc : src < N) (hi : i < N) :
    moveDownIdx tgt src i < N := by
  unfold moveDownIdx; split_ifs <;> omega

/-- Inverse permutation of `moveDownIdx`. -/
@[expose] def moveDownFwd (tgt src j : ℕ) : ℕ :=
  if j = src then tgt
  else if tgt ≤ j ∧ j < src then j + 1
  else j

private theorem moveDownFwd_lt {N tgt src j : ℕ} (hts : tgt ≤ src) (hsrc : src < N) (hj : j < N) :
    moveDownFwd tgt src j < N := by
  unfold moveDownFwd; split_ifs <;> omega

private theorem moveDownIdx_moveDownFwd {tgt src j : ℕ} (hts : tgt ≤ src) :
    moveDownIdx tgt src (moveDownFwd tgt src j) = j := by
  unfold moveDownIdx moveDownFwd; split_ifs <;> omega

private theorem evalMacroOps_moveDownOps_ket {N : ℕ} (hN : 2 ≤ N) (tgt src : ℕ)
    (hts : tgt ≤ src) (hsrc : src < N) (x : Fin N → Bool) :
    evalMacroOps N hN (moveDownOps N tgt src) (ket x) =
      ket (fun i : Fin N => x ⟨moveDownIdx tgt src i.val, moveDownIdx_lt hsrc i.isLt⟩) := by
  have hgen : ∀ d : ℕ, (hd : tgt + d < N) → ∀ z : Fin N → Bool,
      evalMacroOps N hN (moveDownOps N tgt (tgt + d)) (ket z) =
        ket (fun i : Fin N =>
          z ⟨moveDownIdx tgt (tgt + d) i.val, moveDownIdx_lt hd i.isLt⟩) := by
    intro d
    induction d with
    | zero =>
      intro _ z
      simp only [moveDownOps, Nat.add_sub_cancel_left, List.range_zero, List.reverse_nil,
        List.flatMap_nil, evalMacroOps_nil, LinearIsometryEquiv.coe_refl, id_eq]
      congr 1; funext i; congr 1; apply Fin.ext; dsimp only; unfold moveDownIdx; split_ifs <;> omega
    | succ d ih =>
      intro hd z
      have hmd : moveDownOps N tgt (tgt + (d + 1)) =
          swapAdjOps N (tgt + d) ++ moveDownOps N tgt (tgt + d) := by
        unfold moveDownOps
        rw [show tgt + (d + 1) - tgt = d + 1 by omega, show tgt + d - tgt = d by omega,
          List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append, List.flatMap_cons]
      rw [hmd, evalMacroOps_append, LinearIsometryEquiv.trans_apply,
        evalMacroOps_swapAdjOps_ket hN (tgt + d) (by omega), ih (by omega)]
      congr 1; funext i
      have hne : (⟨tgt + d, by omega⟩ : Fin N) ≠ ⟨tgt + d + 1, by omega⟩ := by simp [Fin.ext_iff]
      by_cases h1 : i.val = tgt
      · have hm : (⟨moveDownIdx tgt (tgt + d) i.val, moveDownIdx_lt (by omega) i.isLt⟩ : Fin N) =
            ⟨tgt + d, by omega⟩ := Fin.ext (by simp [moveDownIdx, h1])
        rw [hm]; simp only [swapAdjBits_eq, Function.update_of_ne hne, Function.update_self]
        congr 1; apply Fin.ext; dsimp only; simp only [moveDownIdx, h1, ↓reduceIte]; omega
      · by_cases h2 : tgt < i.val ∧ i.val ≤ tgt + d
        · have hm1 : (⟨moveDownIdx tgt (tgt + d) i.val,
              moveDownIdx_lt (by omega) i.isLt⟩ : Fin N) ≠ ⟨tgt + d + 1, by omega⟩ := by
            simp only [ne_eq, Fin.mk.injEq, moveDownIdx, h1, h2, and_self, ↓reduceIte]; omega
          have hm2 : (⟨moveDownIdx tgt (tgt + d) i.val,
              moveDownIdx_lt (by omega) i.isLt⟩ : Fin N) ≠ ⟨tgt + d, by omega⟩ := by
            simp only [ne_eq, Fin.mk.injEq, moveDownIdx, h1, h2, and_self, ↓reduceIte]; omega
          simp only [swapAdjBits_eq, Function.update_of_ne hm1, Function.update_of_ne hm2]
          congr 1; apply Fin.ext; dsimp only; unfold moveDownIdx; split_ifs <;> omega
        · by_cases h3 : i.val = tgt + d + 1
          · have hm : (⟨moveDownIdx tgt (tgt + d) i.val,
                moveDownIdx_lt (by omega) i.isLt⟩ : Fin N) = ⟨tgt + d + 1, by omega⟩ :=
              Fin.ext (by simp only [moveDownIdx, h1, h2, ↓reduceIte]; exact h3)
            rw [hm]; simp only [swapAdjBits_eq, Function.update_self]
            congr 1; apply Fin.ext; dsimp only; unfold moveDownIdx; split_ifs <;> omega
          · have hm1 : (⟨moveDownIdx tgt (tgt + d) i.val,
                moveDownIdx_lt (by omega) i.isLt⟩ : Fin N) ≠ ⟨tgt + d + 1, by omega⟩ := by
              simp only [ne_eq, Fin.mk.injEq, moveDownIdx, h1, h2, ↓reduceIte]; exact h3
            have hm2 : (⟨moveDownIdx tgt (tgt + d) i.val,
                moveDownIdx_lt (by omega) i.isLt⟩ : Fin N) ≠ ⟨tgt + d, by omega⟩ := by
              simp only [ne_eq, Fin.mk.injEq, moveDownIdx, h1, h2, ↓reduceIte]; omega
            simp only [swapAdjBits_eq, Function.update_of_ne hm1, Function.update_of_ne hm2]
            congr 1; apply Fin.ext; dsimp only; unfold moveDownIdx; split_ifs <;> omega
  simpa [show tgt + (src - tgt) = src by omega] using hgen (src - tgt) (by omega) x

private theorem evalMacroOps_unmoveDownOps_ket {N : ℕ} (hN : 2 ≤ N) (tgt src : ℕ)
    (hts : tgt ≤ src) (hsrc : src < N) (x : Fin N → Bool) :
    evalMacroOps N hN (unmoveDownOps N tgt src) (ket x) =
      ket (fun i : Fin N => x ⟨moveDownFwd tgt src i.val, moveDownFwd_lt hts hsrc i.isLt⟩) := by
  have hgen : ∀ d : ℕ, (hd : tgt + d < N) →
      evalMacroOps N hN (unmoveDownOps N tgt (tgt + d)) (ket x) =
        ket (fun i : Fin N =>
          x ⟨moveDownFwd tgt (tgt + d) i.val,
            moveDownFwd_lt (Nat.le_add_right _ _) hd i.isLt⟩) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [unmoveDownOps, Nat.add_sub_cancel_left, List.range_zero, List.flatMap_nil,
        evalMacroOps_nil, LinearIsometryEquiv.coe_refl, id_eq]
      congr 1; funext i; congr 1; apply Fin.ext; dsimp only; unfold moveDownFwd; split_ifs <;> omega
    | succ d ih =>
      intro hd
      have hum : unmoveDownOps N tgt (tgt + (d + 1)) =
          unmoveDownOps N tgt (tgt + d) ++ swapAdjOps N (tgt + d) := by
        unfold unmoveDownOps
        rw [show tgt + (d + 1) - tgt = d + 1 by omega, show tgt + d - tgt = d by omega,
          List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hum, evalMacroOps_append, LinearIsometryEquiv.trans_apply, ih (by omega),
        evalMacroOps_swapAdjOps_ket hN (tgt + d) (by omega)]
      congr 1; funext i
      rw [swapAdjBits_eq]; unfold moveDownFwd
      have hne : (⟨tgt + d, by omega⟩ : Fin N) ≠ ⟨tgt + d + 1, by omega⟩ := by simp [Fin.ext_iff]
      by_cases h1 : i.val = tgt + d + 1
      · have hi : i = ⟨tgt + d + 1, by omega⟩ := Fin.ext h1
        rw [hi]; simp only [Function.update_self, ↓reduceIte,
          show tgt + d + 1 = tgt + (d + 1) by omega]
      · by_cases h2 : i.val = tgt + d
        · have hi : i = ⟨tgt + d, by omega⟩ := Fin.ext h2
          rw [hi]
          simp only [Function.update_of_ne hne, Function.update_self,
            show ¬(tgt + d + 1 = tgt + d) by omega,
            show ¬(tgt ≤ tgt + d + 1 ∧ tgt + d + 1 < tgt + d) by omega,
            show ¬(tgt + d = tgt + (d + 1)) by omega,
            show tgt ≤ tgt + d ∧ tgt + d < tgt + (d + 1) by omega, and_self, ↓reduceIte]
        · simp only [Function.update_of_ne (show i ≠ ⟨tgt + d + 1, by omega⟩ from fun h =>
              h1 (congrArg Fin.val h)),
            Function.update_of_ne (show i ≠ ⟨tgt + d, by omega⟩ from fun h =>
              h2 (congrArg Fin.val h)),
            show i.val ≠ tgt + d by omega, show i.val ≠ tgt + (d + 1) by omega, ↓reduceIte]
          congr 1; apply Fin.ext; dsimp only
          by_cases h3 : tgt ≤ i.val ∧ i.val < tgt + d
          · rw [ite_eq_left h3, ite_eq_left (by omega)]
          · rw [ite_eq_right h3, ite_eq_right (by omega)]
  simpa [show tgt + (src - tgt) = src by omega] using hgen (src - tgt) (by omega)

/-- General conjugation identity for any basis-permuting wire routing `σ`. -/
private theorem eval_perm_conj {N : ℕ} (U_pre U_mid U_post : Qubits N ≃ₗᵢ[ℂ] Qubits N)
    (σ : Equiv.Perm (Fin N))
    (hpre : ∀ x, U_pre (ket x) = ket (x ∘ σ))
    (hpost : ∀ x, U_post (ket x) = ket (x ∘ σ.symm))
    (x y : Fin N → Bool) :
    (U_post (U_mid (U_pre (ket x)))).ofLp y = (U_mid (ket (x ∘ σ))).ofLp (y ∘ σ) := by
  rw [hpre x]
  have hU : U_post = unitaryEquiv (Gate.ofPerm (Equiv.arrowCongr σ (Equiv.refl Bool))) := by
    refine qubits_equiv_eq_of_ket fun z => ?_
    rw [hpost z]
    ext w
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Gate.ofPerm_apply, ket_apply]
    rw [Finset.sum_eq_single z]
    · simp only [ite_true, mul_one]; rfl
    · intro v _ hv; simp [hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hU]
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Gate.ofPerm_apply]
  rw [Finset.sum_eq_single (y ∘ σ)]
  · have heq : y = (Equiv.arrowCongr σ (Equiv.refl Bool)) (y ∘ σ) := by
      funext i; simp [Equiv.arrowCongr]
    rw [← heq, ite_eq_left rfl, one_mul]
  · intro z _ hz
    have hne : y ≠ (Equiv.arrowCongr σ (Equiv.refl Bool)) z := by
      intro h; apply hz; funext i; rw [h]; simp [Equiv.arrowCongr]
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem compilePhaseCode_had {N : ℕ} (hN : 2 ≤ N) {t : ℕ} (ht : t < N) (x : Fin N → Bool) :
    evalMacroOps N hN (compilePhaseCode N (false, (true, t, []))) (ket x) =
      (PlacedGate.mk 1 Gate.hadamard
        ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩).eval (ket x) := by
  unfold compilePhaseCode route1Ops
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fun i => ⟨(i.val + t) % N, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + N - t) % N, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => Fin.ext (by
        dsimp only; have hi := i.isLt
        by_cases h1 : i.val + t < N
        · rw [Nat.mod_eq_of_lt h1, show i.val + t + N - t = i.val + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show i.val + t = (i.val + t - N) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val + t - N < N),
            show i.val + t - N + N - t = i.val by omega, Nat.mod_eq_of_lt hi])
      right_inv := fun i => Fin.ext (by
        dsimp only; have hi := i.isLt
        by_cases h1 : t ≤ i.val
        · rw [show i.val + N - t = (i.val - t) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val - t < N), show i.val - t + t = i.val by omega,
            Nat.mod_eq_of_lt hi]
        · rw [Nat.mod_eq_of_lt (by omega : i.val + N - t < N),
            show i.val + N - t + t = i.val + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hi]) }
  ext y
  rw [evalMacroOps_append, evalMacroOps_append, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  rw [eval_perm_conj _ _ _ σ
    (fun z => by
      rw [evalMacroOps_cycPowOps_ket]
      congr 1; funext i; congr 1; apply Fin.ext; dsimp only [σ, Equiv.coe_fn_mk]
      by_cases ht0 : t = 0
      · subst ht0; simp [Nat.mod_eq_of_lt i.isLt]
      · rw [Nat.mod_eq_of_lt (by omega : N - t < N),
          show i.val + N - (N - t) = i.val + t by omega])
    (fun z => by
      rw [evalMacroOps_cycPowOps_ket]
      congr 1; funext i; congr 1; apply Fin.ext; dsimp only [σ, Equiv.coe_fn_symm_mk]
      rw [Nat.mod_eq_of_lt ht])]
  rw [evalMacroOps_cons, evalMacroOps_nil, LinearIsometryEquiv.trans_refl]
  change (applyWire0 N hN .had (ket (x ∘ σ))).ofLp (y ∘ σ) = _
  rw [applyWire0_ket_apply, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  have hσ0 : σ ⟨0, by omega⟩ = ⟨t, ht⟩ := Fin.ext (by simp [σ, Nat.mod_eq_of_lt ht])
  have hiff : (∀ j : Fin N, j.val ≠ 0 → (y ∘ σ) j = (x ∘ σ) j) ↔
      ∀ j : Fin N, (¬∃ i : Fin 1,
        (⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) i = j) →
          y j = x j := by
    constructor <;> intro h j hj
    · have hne : (σ.symm j).val ≠ 0 := by
        intro h0; apply hj; refine ⟨0, ?_⟩
        have : σ.symm j = ⟨0, by omega⟩ := Fin.ext h0
        rw [← hσ0, ← this, Equiv.apply_symm_apply]; rfl
      simpa [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm j) hne
    · exact h (σ j) fun ⟨i, hi⟩ => by
        fin_cases i
        have h0 : σ j = σ ⟨0, by omega⟩ := by rw [hσ0]; exact hi.symm
        exact hj (congrArg Fin.val (σ.injective h0))
  by_cases hc' : ∀ j : Fin N, j.val ≠ 0 → (y ∘ σ) j = (x ∘ σ) j
  · rw [ite_eq_left hc', ite_eq_left (hiff.mp hc')]
    simp only [Function.comp_apply, hσ0]
    change Gate1Op.toMatrix .had (y ⟨t, ht⟩) (x ⟨t, ht⟩) =
      Gate.hadamardMatrix (y ⟨t, ht⟩) (x ⟨t, ht⟩)
    cases y ⟨t, ht⟩ <;> cases x ⟨t, ht⟩ <;>
      simp [Gate1Op.toMatrix_apply, Gate1Op.toQSqrt2I_had, Gate.hadamardMatrix,
        evalQSqrt2I_qzInvSqrt2, evalQSqrt2I_qzNegInvSqrt2]
  · rw [ite_eq_right hc', ite_eq_right (fun h => hc' (hiff.mpr h))]

private theorem compilePhaseCode_not {N : ℕ} (hN : 2 ≤ N) {t : ℕ} (ht : t < N)
    {g : PlacedGate N} (hg : GateCode.toPlacedGate? N (false, t, []) = some g) (x : Fin N → Bool) :
    evalMacroOps N hN (compilePhaseCode N (false, (false, t, []))) (ket x) = g.eval (ket x) := by
  unfold compilePhaseCode route1Ops
  rw [evalMacroOps_append, evalMacroOps_append, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, evalMacroOps_cycPowOps_ket,
    evalMacroOps_cons, evalMacroOps_nil, LinearIsometryEquiv.trans_refl]
  change evalMacroOps N hN (cycPowOps t) (applyWire0 N hN .not (ket _)) = _
  rw [applyWire0_not_ket, evalMacroOps_cycPowOps_ket, GateCode.eval_toPlacedGate_ket hg ht x]
  simp only [List.all_nil, Bool.xor_true]
  congr 1; funext j
  have hidx0 : (⟨(j.val + N - t % N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
      ⟨0, by omega⟩ ↔ j = ⟨t, ht⟩ := by
    rw [Fin.mk.injEq, Fin.ext_iff, Nat.mod_eq_of_lt ht]
    dsimp only
    have hj := j.isLt
    constructor
    · intro h
      by_cases hjt : t ≤ j.val
      · rw [show j.val + N - t = (j.val - t) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : j.val - t < N)] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega : j.val + N - t < N)] at h; omega
    · intro h; rw [h, show t + N - t = N by omega, Nat.mod_self]
  by_cases hj : j = ⟨t, ht⟩
  · subst hj
    rw [hidx0.mpr rfl, Function.update_self, Function.update_self]
    congr 1; congr 1; apply Fin.ext; dsimp only
    by_cases ht0 : t = 0
    · subst ht0; simp
    · rw [Nat.mod_eq_of_lt (by omega : N - t < N), show 0 + N - (N - t) = t by omega,
        Nat.mod_eq_of_lt ht]
  · rw [Function.update_of_ne (fun h => hj (hidx0.mp h)), Function.update_of_ne hj]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.mod_eq_of_lt ht]
    have hjlt := j.isLt
    by_cases ht0 : t = 0
    · subst ht0; simp [Nat.mod_eq_of_lt hjlt]
    · rw [Nat.mod_eq_of_lt (by omega : N - t < N)]
      by_cases hjt : t ≤ j.val
      · rw [show j.val + N - t = (j.val - t) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : j.val - t < N),
          show j.val - t + N - (N - t) = j.val by omega, Nat.mod_eq_of_lt hjlt]
      · rw [Nat.mod_eq_of_lt (by omega : j.val + N - t < N),
          show j.val + N - t + N - (N - t) = j.val + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hjlt]

private theorem compilePhaseCode_cnot {N : ℕ} (hN : 2 ≤ N) {t c : ℕ}
    (hcN : c < N) (htN : t < N) (hne : c ≠ t)
    {g : PlacedGate N} (hg : GateCode.toPlacedGate? N (false, t, [c]) = some g) (x : Fin N → Bool) :
    evalMacroOps N hN (compilePhaseCode N (false, (false, t, [c]))) (ket x) = g.eval (ket x) := by
  unfold compilePhaseCode route2Ops
  dsimp only
  let b1 := if t < c then t + 1 else t
  have hb1_ge : 1 ≤ b1 := by dsimp [b1]; split_ifs <;> omega
  have hb1_lt : b1 < N := by dsimp [b1]; split_ifs <;> omega
  simp only [evalMacroOps_append, LinearIsometryEquiv.trans_apply]
  rw [evalMacroOps_moveDownOps_ket hN 0 c (Nat.zero_le c) hcN,
    evalMacroOps_moveDownOps_ket hN 1 b1 hb1_ge hb1_lt,
    evalMacroOps_cnot01Ops_ket,
    evalMacroOps_unmoveDownOps_ket hN 1 b1 hb1_ge hb1_lt,
    evalMacroOps_unmoveDownOps_ket hN 0 c (Nat.zero_le c) hcN,
    GateCode.eval_toPlacedGate_ket hg htN x]
  simp only [List.all_cons, List.all_nil, Bool.and_true, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hcN, ↓reduceDIte, Option.getD_some]
  congr 1; funext j
  have hb1_eq : moveDownFwd 0 c t = b1 := by
    by_cases h : t < c <;> simp [b1, h, moveDownFwd, hne.symm]
  have hpos_t : moveDownFwd 1 b1 (moveDownFwd 0 c t) = 1 := by
    rw [hb1_eq]; simp [moveDownFwd]
  have hpos_c : moveDownIdx 0 c (moveDownIdx 1 b1 0) = c := by
    have h0 : moveDownIdx 1 b1 0 = 0 := by simp [moveDownIdx]
    rw [h0]; simp [moveDownIdx]
  have hpos_t' : moveDownIdx 0 c (moveDownIdx 1 b1 1) = t := by
    have h1 : moveDownIdx 1 b1 1 = b1 := by simp [moveDownIdx]
    rw [h1, ← hb1_eq, moveDownIdx_moveDownFwd (Nat.zero_le c)]
  have hback (k : ℕ) :
      moveDownIdx 0 c (moveDownIdx 1 b1 (moveDownFwd 1 b1 (moveDownFwd 0 c k))) = k := by
    rw [moveDownIdx_moveDownFwd hb1_ge, moveDownIdx_moveDownFwd (Nat.zero_le c)]
  have heq1 : (⟨moveDownFwd 1 b1 (moveDownFwd 0 c j.val),
      moveDownFwd_lt hb1_ge hb1_lt (moveDownFwd_lt (Nat.zero_le c) hcN j.isLt)⟩ : Fin N) =
        ⟨1, by omega⟩ ↔ j = ⟨t, htN⟩ := by
    rw [Fin.mk.injEq, Fin.ext_iff]
    constructor
    · intro h
      have := congrArg (fun k => moveDownIdx 0 c (moveDownIdx 1 b1 k)) h
      simpa [hback, hpos_t'] using this
    · intro h; rw [h]; exact hpos_t
  by_cases hj : j = ⟨t, htN⟩
  · subst hj
    rw [heq1.mpr rfl, Function.update_self, Function.update_self]
    exact congrArg₂ xor (congrArg x (Fin.ext hpos_t')) (congrArg x (Fin.ext hpos_c))
  · rw [Function.update_of_ne (fun h => hj (heq1.mp h)), Function.update_of_ne hj]
    exact congrArg x (Fin.ext (hback j.val))

private theorem compilePhaseCode_toffoli {N : ℕ} (hN : 2 ≤ N) {t c₁ c₂ : ℕ}
    (hc₁N : c₁ < N) (hc₂N : c₂ < N) (htN : t < N) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    {g : PlacedGate N} (hg : GateCode.toPlacedGate? N (false, t, [c₁, c₂]) = some g)
    (x : Fin N → Bool) :
    evalMacroOps N hN (compilePhaseCode N (false, (false, t, [c₁, c₂]))) (ket x) =
      g.eval (ket x) := by
  have hN3 : 3 ≤ N := by omega
  unfold compilePhaseCode route3Ops
  dsimp only
  let b1 := if c₂ < c₁ then c₂ + 1 else c₂
  let c1 := if t < c₁ then t + 1 else t
  let c2 := if c1 < b1 then c1 + 1 else c1
  have hb1_ge : 1 ≤ b1 := by dsimp [b1]; split_ifs <;> omega
  have hb1_lt : b1 < N := by dsimp [b1]; split_ifs <;> omega
  have hc2_ge : 2 ≤ c2 := by dsimp [c2, c1, b1]; split_ifs <;> omega
  have hc2_lt : c2 < N := by dsimp [c2, c1, b1]; split_ifs <;> omega
  simp only [evalMacroOps_append, LinearIsometryEquiv.trans_apply]
  rw [evalMacroOps_moveDownOps_ket hN 0 c₁ (Nat.zero_le c₁) hc₁N,
    evalMacroOps_moveDownOps_ket hN 1 b1 hb1_ge hb1_lt,
    evalMacroOps_moveDownOps_ket hN 2 c2 hc2_ge hc2_lt,
    evalMacroOps_toffoli012Ops_ket hN3,
    evalMacroOps_unmoveDownOps_ket hN 2 c2 hc2_ge hc2_lt,
    evalMacroOps_unmoveDownOps_ket hN 1 b1 hb1_ge hb1_lt,
    evalMacroOps_unmoveDownOps_ket hN 0 c₁ (Nat.zero_le c₁) hc₁N,
    GateCode.eval_toPlacedGate_ket hg htN x]
  simp only [List.all_cons, List.all_nil, Bool.and_true, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hc₁N, hc₂N, ↓reduceDIte, Option.getD_some]
  congr 1; funext j
  have hb1_eq : moveDownFwd 0 c₁ c₂ = b1 := by
    by_cases h : c₂ < c₁ <;> simp [b1, h, moveDownFwd, h12.symm]
  have hc1_eq : moveDownFwd 0 c₁ t = c1 := by
    by_cases h : t < c₁ <;> simp [c1, h, moveDownFwd, h1t.symm]
  have hc1_ne_b1 : c1 ≠ b1 := by dsimp only [c1, b1]; split_ifs <;> omega
  have hc1_ge : 1 ≤ c1 := by dsimp only [c1]; split_ifs <;> omega
  have hc2_eq : moveDownFwd 1 b1 c1 = c2 := by
    by_cases h : c1 < b1 <;> simp [c2, h, moveDownFwd, hc1_ne_b1, hc1_ge]
  have hpos_0 : moveDownIdx 0 c₁ (moveDownIdx 1 b1 (moveDownIdx 2 c2 0)) = c₁ := by
    have h1 : moveDownIdx 2 c2 0 = 0 := by simp [moveDownIdx]
    have h2 : moveDownIdx 1 b1 0 = 0 := by simp [moveDownIdx]
    rw [h1, h2]; simp [moveDownIdx]
  have hpos_1 : moveDownIdx 0 c₁ (moveDownIdx 1 b1 (moveDownIdx 2 c2 1)) = c₂ := by
    have h1 : moveDownIdx 2 c2 1 = 1 := by simp [moveDownIdx]
    have h2 : moveDownIdx 1 b1 1 = b1 := by simp [moveDownIdx]
    rw [h1, h2, ← hb1_eq, moveDownIdx_moveDownFwd (Nat.zero_le c₁)]
  have hpos_2 : moveDownIdx 0 c₁ (moveDownIdx 1 b1 (moveDownIdx 2 c2 2)) = t := by
    have h1 : moveDownIdx 2 c2 2 = c2 := by simp [moveDownIdx]
    rw [h1, ← hc2_eq, moveDownIdx_moveDownFwd hb1_ge, ← hc1_eq,
      moveDownIdx_moveDownFwd (Nat.zero_le c₁)]
  have hpos_t : moveDownFwd 2 c2 (moveDownFwd 1 b1 (moveDownFwd 0 c₁ t)) = 2 := by
    rw [hc1_eq, hc2_eq]; simp [moveDownFwd]
  have hback (k : ℕ) :
      moveDownIdx 0 c₁ (moveDownIdx 1 b1 (moveDownIdx 2 c2
        (moveDownFwd 2 c2 (moveDownFwd 1 b1 (moveDownFwd 0 c₁ k))))) = k := by
    rw [moveDownIdx_moveDownFwd hc2_ge, moveDownIdx_moveDownFwd hb1_ge,
      moveDownIdx_moveDownFwd (Nat.zero_le c₁)]
  have heq2 : (⟨moveDownFwd 2 c2 (moveDownFwd 1 b1 (moveDownFwd 0 c₁ j.val)),
      moveDownFwd_lt hc2_ge hc2_lt
        (moveDownFwd_lt hb1_ge hb1_lt (moveDownFwd_lt (Nat.zero_le c₁) hc₁N j.isLt))⟩ : Fin N) =
        ⟨2, by omega⟩ ↔ j = ⟨t, htN⟩ := by
    rw [Fin.mk.injEq, Fin.ext_iff]
    constructor
    · intro h
      have := congrArg (fun k => moveDownIdx 0 c₁ (moveDownIdx 1 b1 (moveDownIdx 2 c2 k))) h
      simpa [hback, hpos_2] using this
    · intro h; rw [h]; exact hpos_t
  by_cases hj : j = ⟨t, htN⟩
  · subst hj
    rw [heq2.mpr rfl, Function.update_self, Function.update_self]
    exact congrArg₂ xor (congrArg x (Fin.ext hpos_2))
      (congrArg₂ and (congrArg x (Fin.ext hpos_0)) (congrArg x (Fin.ext hpos_1)))
  · rw [Function.update_of_ne (fun h => hj (heq2.mp h)), Function.update_of_ne hj]
    exact congrArg x (Fin.ext (hback j.val))

private theorem compilePhaseCode_phase {N : ℕ} (hN : 2 ≤ N) (inv : Bool) {t : ℕ} (ht : t < N)
    (x : Fin N → Bool) :
    evalMacroOps N hN (compilePhaseCode N (true, (inv, t, []))) (ket x) =
      (PlacedGate.ctrlPhase inv
        ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩).eval (ket x) := by
  unfold compilePhaseCode route1Ops
  rw [evalMacroOps_append, evalMacroOps_append, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, evalMacroOps_cycPowOps_ket,
    evalMacroOps_cons, evalMacroOps_cons, evalMacroOps_nil, LinearIsometryEquiv.trans_refl,
    LinearIsometryEquiv.trans_apply]
  change evalMacroOps N hN (cycPowOps t)
    (applyWire0 N hN (if inv then .tInv else .tGate)
      (applyWire0 N hN (if inv then .tInv else .tGate) (ket _))) = _
  have hsq : ∀ z : Fin N → Bool,
      applyWire0 N hN (if inv then .tInv else .tGate)
        (applyWire0 N hN (if inv then .tInv else .tGate) (ket z)) =
        (if z ⟨0, by omega⟩ then (bif inv then -Complex.I else Complex.I) else 1) • ket z := by
    intro z
    cases inv
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, applyWire0_tGate_ket, map_smul,
        smul_smul]
      congr 1; cases z ⟨0, by omega⟩ <;> simp [evalQSqrt2I_qzOmega_sq]
    · simp only [↓reduceIte, Bool.cond_true, applyWire0_tInv_ket, map_smul, smul_smul]
      congr 1; cases z ⟨0, by omega⟩ <;> simp [evalQSqrt2I_qzOmegaConj_sq]
  rw [hsq, map_smul, evalMacroOps_cycPowOps_ket, PlacedGate.eval_ctrlPhase_ket]
  have hidx0 : (⟨(0 + N - (N - t) % N) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨t, ht⟩ := by
    apply Fin.ext; dsimp only
    by_cases ht0 : t = 0
    · subst ht0; simp
    · rw [Nat.mod_eq_of_lt (by omega : N - t < N), show 0 + N - (N - t) = t by omega,
        Nat.mod_eq_of_lt ht]
  have hback : (fun i : Fin N =>
      x ⟨((i.val + N - t % N) % N + N - (N - t) % N) % N, Nat.mod_lt _ (by omega)⟩) = x := by
    funext i; congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt ht]
    have hi := i.isLt
    by_cases ht0 : t = 0
    · subst ht0; simp [Nat.mod_eq_of_lt hi]
    · rw [Nat.mod_eq_of_lt (by omega : N - t < N)]
      by_cases hit : t ≤ i.val
      · rw [show i.val + N - t = (i.val - t) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.val - t < N),
          show i.val - t + N - (N - t) = i.val by omega, Nat.mod_eq_of_lt hi]
      · rw [Nat.mod_eq_of_lt (by omega : i.val + N - t < N),
          show i.val + N - t + N - (N - t) = i.val + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hi]
  have hw0 : (⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = ⟨t, ht⟩ := rfl
  rw [hidx0, hback]
  simp [Fin.forall_fin_one, hw0]

private theorem compilePhaseCode_ctrlPhase {N : ℕ} (hN : 2 ≤ N) (inv : Bool) {t c : ℕ}
    (hcN : c < N) (htN : t < N) (hne : c ≠ t)
    (A : Fin 2 ↪ Fin N) (hA0 : A 0 = ⟨c, hcN⟩) (hA1 : A 1 = ⟨t, htN⟩) (x : Fin N → Bool) :
    evalMacroOps N hN (compilePhaseCode N (true, (inv, t, [c]))) (ket x) =
      (PlacedGate.ctrlPhase inv A).eval (ket x) := by
  unfold compilePhaseCode route2Ops
  dsimp only
  let b1 := if t < c then t + 1 else t
  have hb1_ge : 1 ≤ b1 := by dsimp [b1]; split_ifs <;> omega
  have hb1_lt : b1 < N := by dsimp [b1]; split_ifs <;> omega
  simp only [evalMacroOps_append, LinearIsometryEquiv.trans_apply]
  rw [evalMacroOps_moveDownOps_ket hN 0 c (Nat.zero_le c) hcN,
    evalMacroOps_moveDownOps_ket hN 1 b1 hb1_ge hb1_lt,
    evalMacroOps_cs01Ops_ket, map_smul, map_smul,
    evalMacroOps_unmoveDownOps_ket hN 1 b1 hb1_ge hb1_lt,
    evalMacroOps_unmoveDownOps_ket hN 0 c (Nat.zero_le c) hcN,
    PlacedGate.eval_ctrlPhase_ket]
  have hb1_eq : moveDownFwd 0 c t = b1 := by
    by_cases h : t < c <;> simp [b1, h, moveDownFwd, hne.symm]
  have hpos_c : moveDownIdx 0 c (moveDownIdx 1 b1 0) = c := by
    have h0 : moveDownIdx 1 b1 0 = 0 := by simp [moveDownIdx]
    rw [h0]; simp [moveDownIdx]
  have hpos_t' : moveDownIdx 0 c (moveDownIdx 1 b1 1) = t := by
    have h1 : moveDownIdx 1 b1 1 = b1 := by simp [moveDownIdx]
    rw [h1, ← hb1_eq, moveDownIdx_moveDownFwd (Nat.zero_le c)]
  have hback (k : ℕ) :
      moveDownIdx 0 c (moveDownIdx 1 b1 (moveDownFwd 1 b1 (moveDownFwd 0 c k))) = k := by
    rw [moveDownIdx_moveDownFwd hb1_ge, moveDownIdx_moveDownFwd (Nat.zero_le c)]
  have hket_eq : (fun i : Fin N =>
      x ⟨moveDownIdx 0 c (moveDownIdx 1 b1 (moveDownFwd 1 b1 (moveDownFwd 0 c i.val))),
        by rw [hback]; exact i.isLt⟩) = x := by
    funext i; congr 1; apply Fin.ext; exact hback i.val
  rw [hket_eq]
  congr 1
  have h0eq : (⟨moveDownIdx 0 c (moveDownIdx 1 b1 0), by rw [hpos_c]; exact hcN⟩ : Fin N) =
      ⟨c, hcN⟩ := Fin.ext hpos_c
  have h1eq : (⟨moveDownIdx 0 c (moveDownIdx 1 b1 1), by rw [hpos_t']; exact htN⟩ : Fin N) =
      ⟨t, htN⟩ := Fin.ext hpos_t'
  rw [h0eq, h1eq]
  simp only [Fin.forall_fin_two, hA0, hA1]
  cases inv <;> cases x ⟨c, hcN⟩ <;> cases x ⟨t, htN⟩ <;> simp

/-- Exact compilation theorem for a single well-formed `PhaseGateCode` on `N` qubits (`N ≥ 2`). -/
theorem evalMacroOps_compilePhaseCode {N : ℕ} (hN : 2 ≤ N) {c : PhaseGateCode}
    (hc : c.WellFormed N) :
    evalMacroOps N hN (compilePhaseCode N c) =
      (Circuit.ofPhaseCodes N [c]).eval := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (PhaseGateCode.isSome_toPlacedGate?_iff.mpr hc)
  have hcirc : (Circuit.ofPhaseCodes N [c]).eval = g.eval := by
    ext ψ y
    simp [Circuit.ofPhaseCodes, hg]
  rw [hcirc]
  refine qubits_equiv_eq_of_ket fun x => ?_
  match c, hc, hg with
  | (false, (true, t, [])), hc, hg =>
    have ht : t < N := hc.1
    simp only [PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?, ht, ↓reduceDIte,
      Option.some.injEq] at hg
    subst hg
    exact compilePhaseCode_had hN ht x
  | (false, (false, t, [])), hc, hg =>
    exact compilePhaseCode_not hN (hc.2.2 t List.mem_cons_self) hg x
  | (false, (false, t, [c])), hc, hg =>
    obtain ⟨_, hnd, hlt⟩ := hc
    exact compilePhaseCode_cnot hN (hlt c (by simp)) (hlt t (by simp))
      (fun h => by simp [h] at hnd) hg x
  | (false, (false, t, [c₁, c₂])), hc, hg =>
    obtain ⟨_, hnd, hlt⟩ := hc
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact compilePhaseCode_toffoli hN (hlt c₁ (by simp)) (hlt c₂ (by simp)) (hlt t (by simp))
      hnd.2.1 (Ne.symm hnd.1.1) (Ne.symm hnd.1.2) hg x
  | (true, (inv, t, [])), hc, hg =>
    have ht : t < N := hc.2.2 t List.mem_cons_self
    simp only [PhaseGateCode.toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at hg
    subst hg
    exact compilePhaseCode_phase hN inv ht x
  | (true, (inv, t, [c])), hc, hg =>
    obtain ⟨_, hnd, hlt⟩ := hc
    have hcN : c < N := hlt c (by simp)
    have htN : t < N := hlt t (by simp)
    have hne : c ≠ t := fun h => by simp [h] at hnd
    rw [PhaseGateCode.toPlacedGate?, dite_eq_left ⟨hcN, htN, hne⟩, Option.some.injEq] at hg
    subst hg
    exact compilePhaseCode_ctrlPhase hN inv hcN htN hne _ rfl rfl x
  | (false, (true, _, _ :: _)), hc, _ => exact absurd hc.2 (List.cons_ne_nil _ _)
  | (false, (false, _, _ :: _ :: _ :: _)), hc, _ => exact absurd hc.1 (by simp)
  | (true, (_, _, _ :: _ :: _)), hc, _ => exact absurd hc.1 (by simp)

/-- **Full circuit compilation theorem**: for any well-formed `PhaseGateCode` list `gs` on `w`
qubits, `compilePhaseCodes (max 2 w) gs` evaluates identically to
`Circuit.ofPhaseCodes (max 2 w) gs`. -/
theorem evalMacroOps_compilePhaseCodes {w : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ c ∈ gs, c.WellFormed w) :
    evalMacroOps (max 2 w) (Nat.le_max_left 2 w) (compilePhaseCodes (max 2 w) gs) =
      (Circuit.ofPhaseCodes (max 2 w) gs).eval := by
  let N := max 2 w
  have hN : 2 ≤ N := Nat.le_max_left 2 w
  have hwN : w ≤ N := Nat.le_max_right 2 w
  have hgsN : ∀ c ∈ gs, c.WellFormed N := fun c hc => by
    have h1 := hgs c hc
    match c, h1 with
    | (false, (true, t, cs)), ⟨ht, hcs⟩ => exact ⟨Nat.lt_of_lt_of_le ht hwN, hcs⟩
    | (false, (false, t, cs)), ⟨hlen, hnd, hlt⟩ =>
        exact ⟨hlen, hnd, fun i hi => Nat.lt_of_lt_of_le (hlt i hi) hwN⟩
    | (true, (_, t, cs)), ⟨hlen, hnd, hlt⟩ =>
        exact ⟨hlen, hnd, fun i hi => Nat.lt_of_lt_of_le (hlt i hi) hwN⟩
  unfold compilePhaseCodes
  rw [evalMacroOps_append, evalMacroOps_cycPowOps_N hN, LinearIsometryEquiv.refl_trans]
  induction gs with
  | nil =>
    ext ψ y
    simp [Circuit.ofPhaseCodes, evalMacroOps_nil]
  | cons c cs ih =>
    have hc := hgsN c List.mem_cons_self
    have hcs := fun c' hc' => hgsN c' (List.mem_cons_of_mem _ hc')
    rw [List.flatMap_cons, evalMacroOps_append, evalMacroOps_compilePhaseCode hN hc,
      ih (fun c' hc' => hgs c' (List.mem_cons_of_mem _ hc')) hcs]
    have hcirc : Circuit.ofPhaseCodes N (c :: cs) =
        Circuit.ofPhaseCodes N [c] ++ Circuit.ofPhaseCodes N cs := by
      unfold Circuit.ofPhaseCodes
      rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_nil]
      cases PhaseGateCode.toPlacedGate? N c <;> simp
    change ((Circuit.ofPhaseCodes N [c]).eval.trans (Circuit.ofPhaseCodes N cs).eval) =
      (Circuit.ofPhaseCodes N (c :: cs)).eval
    rw [hcirc]
    ext ψ y
    simp [Circuit.eval_append]

end PhaseCodeCompiler

end Papers.arxiv_0810_4840
