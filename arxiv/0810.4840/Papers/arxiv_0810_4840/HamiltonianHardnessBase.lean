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
public import Papers.arxiv_0810_4840.Defs
public import Papers.arxiv_0810_4840.HamiltonianDefs
public import Papers.arxiv_0810_4840.HamiltonianHardnessCompile
public import Papers.arxiv_0810_4840.HamiltonianHardnessSchedule
public import Papers.arxiv_0810_4840.HamiltonianHardnessEnc

import CslibFrontier.Computability.Circuit.Quantum.Uniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 12-State 1-D Clock Hamiltonian Construction, Norm Bounds, and Polytime Computability

This module constructs the explicit 12-state (`d = 12`) 1-D nearest-neighbor 2-local Hamiltonian
instances `agikHamInst` (for `UQMA`-hardness of `OneDULH 12`) and `agikPGLHInst` (for
`PGQMA`-hardness of `OneDPGLH 12`) from any `UniformPhaseVerifierFamily`, proves their validity
(`IsValid`), exact 5-component operator decomposition (`H_out + J_in H_in + J_2 (H_prop + H_width)
+ J_1 H_clk`), operator norm bounds (`K_1, K_2`), and polynomial-time computability.

## Main definitions

- `stO`, `stX`, `stL`, `stE`, `stW`, `stDum`, `stQ`, `stD`, `stA`: the 12 local clock/data states.
- `ClkShape`, `shapeOf`, `bitOf`, `shapeAllowed`, `clkBondAllowed`: local clock shape legality.
- `clkTerm`, `widthTerm`, `propTerm`, `inTerm`, `outTerm`: the 5 nearest-neighbor 2-site terms.
- `evalHClk`, `evalHWidth`, `evalHProp`, `evalHIn`, `evalHOut`: corresponding Hermitian operators.
- `agikHamInst`, `agikPGLHInst`: full polynomial-time reduction maps into `OneDLocalHamInst 12`
  and `OneDPGLHInst 12`.

## Main results

- `evalOneDHam_agikHamInst`: exact 5-component operator decomposition.
- `isValid_agikHamInst`, `isValid_agikPGLHInst`: instance validity and norm/gap bounds.
- `norm_evalHRem2_le`, `norm_evalHRem1_le`: explicit operator norm bounds `K_2` and `K_1`.
- `computableInPolyTime_agikHamInst`, `computableInPolyTime_agikPGLHInst`: deterministic
  polynomial-time computability of the reductions.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators InnerProductSpace

private local instance instFiniteGate1OpBase : Finite Gate1Op :=
  Finite.of_injective (fun v : Gate1Op => (⟨v.toNat, by cases v <;> decide⟩ : Fin 5))
    fun a b h => by cases a <;> cases b <;> simp [Gate1Op.toNat] at h <;> rfl

private local instance instFiniteBond2OpBase : Finite Bond2Op :=
  Finite.of_injective (fun u : Bond2Op => (⟨u.toNat, by cases u <;> decide⟩ : Fin 4))
    fun a b h => by cases a <;> cases b <;> simp [Bond2Op.toNat] at h <;> rfl


/-! ### 12-State Local Clock Space and Elementary 2-Site Operators -/

section TwelveStateSpace

/-- Unborn site `○`. -/
@[expose] def stO : Fin 12 := 0
/-- Dead site `⊗`. -/
@[expose] def stX : Fin 12 := 1
/-- Left-shift head `L`. -/
@[expose] def stL : Fin 12 := 2
/-- East-bounce head `E`. -/
@[expose] def stE : Fin 12 := 3
/-- West-turn head `W`. -/
@[expose] def stW : Fin 12 := 4
/-- Unused dummy state (penalized on every site by `H_clk`, matching `d = 12`). -/
@[expose] def stDum : Fin 12 := 5
/-- Ready qubit `Q(b)` (`6` for `false`, `7` for `true`). -/
@[expose] def stQ (b : Bool) : Fin 12 := if b then 7 else 6
/-- Done qubit `D(b)` (`8` for `false`, `9` for `true`). -/
@[expose] def stD (b : Bool) : Fin 12 := if b then 9 else 8
/-- Right-sweep active head carrying a qubit `A(b)` (`10` for `false`, `11` for `true`). -/
@[expose] def stA (b : Bool) : Fin 12 := if b then 11 else 10

/-- The 9 clock shapes underlying the 12 local states. -/
inductive ClkShape : Type
  | O | X | L | E | W | Dum | Q | D | A
  deriving DecidableEq, Repr

/-- Extract the clock shape of a local state `s : Fin 12`. -/
@[expose] def shapeOf (s : Fin 12) : ClkShape :=
  match s.val with
  | 0 => .O
  | 1 => .X
  | 2 => .L
  | 3 => .E
  | 4 => .W
  | 5 => .Dum
  | 6 => .Q
  | 7 => .Q
  | 8 => .D
  | 9 => .D
  | 10 => .A
  | _ => .A

/-- Clock shape of `stO` is `.O`. -/
theorem shapeOf_stO : shapeOf stO = .O := rfl
/-- Clock shape of `stX` is `.X`. -/
theorem shapeOf_stX : shapeOf stX = .X := rfl

/-- Extract the qubit value carried by `Q(b)`, `D(b)`, or `A(b)`. -/
@[expose] def bitOf (s : Fin 12) : Bool :=
  s.val == 7 || s.val == 9 || s.val == 11

/-- Whether adjacent clock shapes `(a, b)` are permitted by `H_clk`. -/
@[expose] def shapeAllowed : ClkShape → ClkShape → Bool
  | .X, .X | .X, .D | .X, .A | .X, .L | .X, .W | .X, .E => true
  | .D, .D | .D, .A | .D, .L | .D, .E => true
  | .A, .Q | .A, .O => true
  | .E, .O => true
  | .L, .Q | .L, .O => true
  | .W, .Q | .W, .O => true
  | .Q, .Q | .Q, .O => true
  | .O, .O => true
  | _, _ => false

/-- Whether local states `(a, b)` are permitted at bond `j` of an `M`-site chain by `H_clk`. -/
@[expose] def clkBondAllowed (M j : ℕ) (a b : Fin 12) : Bool :=
  (a != stDum) && (b != stDum) &&
  (if j == 0 then a == stX else true) &&
  (if j == M - 2 then b == stO else true) &&
  shapeAllowed (shapeOf a) (shapeOf b)

/-- Explicit Boolean characterization of `clkBondAllowed`. -/
theorem clkBondAllowed_eq (M j : ℕ) (a b : Fin 12) :
    clkBondAllowed M j a b =
      ((a != stDum) && (b != stDum) &&
       (if j == 0 then a == stX else true) &&
       (if j == M - 2 then b == stO else true) &&
       shapeAllowed (shapeOf a) (shapeOf b)) := rfl

/-- Diagonal 2-site projector `w |a, b⟩⟨a, b|` encoded as a single `TwoSiteEntry 12`. -/
@[expose] def diagProj (w : ℚ) (a b : Fin 12) : TwoSiteEntry 12 :=
  ((a, b), (a, b), (w / 2, (0, (0, 0))))

/-- Scale every entry in a `TwoSiteTerm 12` by a natural number `w`. -/
@[expose] def scaleTwoSiteTerm (w : ℕ) (t : TwoSiteTerm 12) : TwoSiteTerm 12 :=
  t.map fun e => (e.1, (e.2.1, qzScale (w : ℚ) e.2.2))

/-- All 144 ordered pairs `(a, b) : Fin 12 × Fin 12`. -/
@[expose] def allFin12Pairs : List (Fin 12 × Fin 12) :=
  (List.finRange 12).flatMap fun a => (List.finRange 12).map fun b => (a, b)

/-- Explicit `flatMap` formula for `allFin12Pairs`. -/
theorem allFin12Pairs_eq :
    allFin12Pairs = (List.finRange 12).flatMap fun a => (List.finRange 12).map fun b => (a, b) :=
  rfl

theorem length_allFin12Pairs : allFin12Pairs.length = 144 := by
  unfold allFin12Pairs
  simp [List.length_flatMap]

theorem evalTwoSiteTerm_append {n d : ℕ} (j : ℕ) (hj : j + 1 < n)
    (t₁ t₂ : TwoSiteTerm d) :
    evalTwoSiteTerm j hj (t₁ ++ t₂) =
      evalTwoSiteTerm j hj t₁ + evalTwoSiteTerm j hj t₂ := by
  simp [evalTwoSiteTerm_eq_sum]

theorem evalTwoSiteTerm_scale {n : ℕ} (j : ℕ) (hj : j + 1 < n) (w : ℕ) (t : TwoSiteTerm 12) :
    evalTwoSiteTerm j hj (scaleTwoSiteTerm w t) =
      ((w : ℝ) : ℂ) • evalTwoSiteTerm j hj t := by
  unfold scaleTwoSiteTerm
  induction t with
  | nil => simp [evalTwoSiteTerm_eq_sum]
  | cons e es ih =>
    simp only [List.map_cons, evalTwoSiteTerm_eq_sum, List.sum_cons, smul_add] at ih ⊢
    rw [ih]
    congr 1
    ext ψ y
    simp only [evalTwoSiteEntry_apply, LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, evalQSqrt2I_qzScale, star_mul', Rat.cast_natCast, Complex.star_def,
      Complex.conj_ofReal]
    split_ifs <;> ring

theorem termNormBound_append {d : ℕ} (t₁ t₂ : TwoSiteTerm d) :
    termNormBound (t₁ ++ t₂) = termNormBound t₁ + termNormBound t₂ := by
  simp [termNormBound_eq_sum]

theorem termNormBound_scale (w : ℕ) (t : TwoSiteTerm 12) :
    termNormBound (scaleTwoSiteTerm w t) = (w : ℚ) * termNormBound t := by
  unfold scaleTwoSiteTerm
  simp only [termNormBound_eq_sum]
  induction t with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, normBoundQSqrt2I_qzScale,
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) w)] at ih ⊢
    rw [ih]; ring

theorem evalTwoSiteEntry_diagProj_apply {n : ℕ} (j : ℕ) (hj : j + 1 < n) (w : ℚ)
    (a b : Fin 12) (ψ : Qudits n 12) (y : Fin n → Fin 12) :
    (evalTwoSiteEntry j hj (diagProj w a b) ψ).ofLp y =
      if y ⟨j, by omega⟩ = a ∧ y ⟨j + 1, hj⟩ = b then ((w : ℝ) : ℂ) * ψ.ofLp y else 0 := by
  rw [evalTwoSiteEntry_apply]
  have hval : evalQSqrt2I (w / 2, (0, (0, 0))) = ((w : ℝ) : ℂ) / 2 := by
    apply Complex.ext <;> simp [evalQSqrt2I_eq]
  simp only [diagProj, hval, star_div₀, star_ofNat, Complex.star_def, Complex.conj_ofReal]
  by_cases h : y ⟨j, by omega⟩ = a ∧ y ⟨j + 1, hj⟩ = b
  · rw [ite_eq_left h, ite_eq_left h]
    have hself : updatePair j hj y a b = y := by
      rw [← h.1, ← h.2, updatePair_self]
    rw [hself]; ring
  · rw [ite_eq_right h, ite_eq_right h, add_zero]

theorem re_inner_evalTwoSiteEntry_diagProj {n : ℕ} (j : ℕ) (hj : j + 1 < n) (w : ℚ)
    (a b : Fin 12) (ψ : Qudits n 12) :
    RCLike.re ⟪ψ, evalTwoSiteEntry j hj (diagProj w a b) ψ⟫_ℂ =
      (w : ℝ) * ∑ y : Fin n → Fin 12,
        if y ⟨j, by omega⟩ = a ∧ y ⟨j + 1, hj⟩ = b then ‖ψ.ofLp y‖ ^ 2 else 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    evalTwoSiteEntry_diagProj_apply, RCLike.re_to_complex, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · have h1 : ((w : ℝ) : ℂ) * ψ.ofLp y * star (ψ.ofLp y) =
        (((w : ℝ) * ‖ψ.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_mul]
    rw [h1, Complex.ofReal_re]
  · simp

theorem norm_evalTwoSiteEntry_diagProj_le {n : ℕ} (j : ℕ) (hj : j + 1 < n) (w : ℚ)
    (hw : 0 ≤ w) (a b : Fin 12) (ψ : Qudits n 12) :
    ‖evalTwoSiteEntry j hj (diagProj w a b) ψ‖ ≤ (w : ℝ) * ‖ψ‖ := by
  have hw_r : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hw_r (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [evalTwoSiteEntry_diagProj_apply]
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_r, mul_pow]
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

end TwelveStateSpace

/-! ### The Five 2-Site Hamiltonian Terms (`H_clk`, `H_width`, `H_prop`, `H_in`, `H_out`) -/

section FiveTerms

/-- `H_clk` term at bond `j` of an `M`-site chain: penalizes every forbidden pair `(a, b)`. -/
@[expose] def clkTerm (M j : ℕ) : TwoSiteTerm 12 :=
  (allFin12Pairs.filter fun p => !clkBondAllowed M j p.1 p.2).map fun p => diagProj 1 p.1 p.2

/-- Whether adjacent states `(a, b)` at bond `j` are penalized by `H_width` (zero on the valid
clock path, nonzero on every invalid connected component of `ker H_clk`). -/
@[expose] def widthBondForbidden (N S j : ℕ) (a b : Fin 12) : Bool :=
  let sa := shapeOf a
  let sb := shapeOf b
  (sa == .X && sb == .A && decide (S ≤ j)) ||
  (sa == .A && sb == .O && decide (j < N ∨ S + N ≤ j)) ||
  (sa == .X && sb == .W && decide (S ≤ j)) ||
  (sa == .X && sb == .E) ||
  (sa == .W && sb == .O) ||
  (sa == .L && sb == .O && decide (j < N + 1 ∨ S + N + 1 ≤ j))

/-- `H_width` term at bond `j`. -/
@[expose] def widthTerm (N S j : ℕ) : TwoSiteTerm 12 :=
  (allFin12Pairs.filter fun p => widthBondForbidden N S j p.1 p.2).map fun p => diagProj 1 p.1 p.2

/-- The four ordered Boolean pairs. -/
@[expose] def boolPairs : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

/-- **T1**: `(A(c₁), Q(c₂)) ↔ (D(r₁), A(r₂))` applying `u : Bond2Op`. -/
@[expose] def propT1Term (u : Bond2Op) : TwoSiteTerm 12 :=
  (boolPairs.map fun c => diagProj (1 / 2) (stA c.1) (stQ c.2)) ++
  (boolPairs.map fun r => diagProj (1 / 2) (stD r.1) (stA r.2)) ++
  (boolPairs.flatMap fun r => boolPairs.map fun c =>
    ((stD r.1, stA r.2), (stA c.1, stQ c.2), qzScale (-(1 / 2)) (u.toQSqrt2I r c)))

/-- **T2**: `(A(b), ○) ↔ (D(b), E)` preserving qubit `b`. -/
@[expose] def propT2Term : TwoSiteTerm 12 :=
  [false, true].flatMap fun b =>
    [diagProj (1 / 2) (stA b) stO, diagProj (1 / 2) (stD b) stE,
      ((stD b, stE), (stA b, stO), qzScale (-(1 / 2)) qzOne)]

/-- **T3**: `(E, ○) ↔ (L, ○)`. -/
@[expose] def propT3Term : TwoSiteTerm 12 :=
  [diagProj (1 / 2) stE stO, diagProj (1 / 2) stL stO,
    ((stL, stO), (stE, stO), qzScale (-(1 / 2)) qzOne)]

/-- **T4**: `(D(b), L) ↔ (L, Q(b))` preserving qubit `b`. -/
@[expose] def propT4Term : TwoSiteTerm 12 :=
  [false, true].flatMap fun b =>
    [diagProj (1 / 2) (stD b) stL, diagProj (1 / 2) stL (stQ b),
      ((stL, stQ b), (stD b, stL), qzScale (-(1 / 2)) qzOne)]

/-- **T5**: `(⊗, L) ↔ (⊗, W)`. -/
@[expose] def propT5Term : TwoSiteTerm 12 :=
  [diagProj (1 / 2) stX stL, diagProj (1 / 2) stX stW,
    ((stX, stW), (stX, stL), qzScale (-(1 / 2)) qzOne)]

/-- **T6**: `(W, Q(c)) ↔ (⊗, A(r))` applying `v : Gate1Op`. -/
@[expose] def propT6Term (v : Gate1Op) : TwoSiteTerm 12 :=
  ([false, true].map fun c => diagProj (1 / 2) stW (stQ c)) ++
  ([false, true].map fun r => diagProj (1 / 2) stX (stA r)) ++
  ([false, true].flatMap fun r => [false, true].map fun c =>
    ((stX, stA r), (stW, stQ c), qzScale (-(1 / 2)) (v.toQSqrt2I r c)))

/-- `H_prop` term at bond `j` (`0 ≤ j < M - 1`). -/
@[expose] def propTerm (S M j : ℕ) (v : Gate1Op) (u : Bond2Op) : TwoSiteTerm 12 :=
  propT1Term u ++
  (if j < M - 2 then propT2Term else []) ++
  propT3Term ++ propT4Term ++ propT5Term ++
  (if 1 ≤ j ∧ j < S then propT6Term v else [])

/-- `H_in` term at bond `j`: at round `s_r = 1 + r * (N + 1)` (`r < N`), wire `0` holds initial
qubit `(N - r) % N`; penalize `≠ x[wire]` on input wires and `≠ false` on ancilla wires. -/
@[expose] def inTerm (N l : ℕ) (x : List Bool) (j : ℕ) : TwoSiteTerm 12 :=
  (List.range N).flatMap fun r =>
    if j == 1 + r * (N + 1) then
      let wire := if r == 0 then 0 else N - r
      if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
      else if wire < x.length + l then []
      else [diagProj 1 stX (stA true)]
    else []

/-- `H_out` term at bond `j`: at the final clock state (`j = S`, site `S` is `W`, site `S + 1`
holds final output qubit `0`), penalize rejecting output `Q(false)`. -/
@[expose] def outTerm (S j : ℕ) : TwoSiteTerm 12 :=
  if j == S then [diagProj 1 stW (stQ false)] else []

/-- Explicit formula for `clkTerm`. -/
theorem clkTerm_eq (M j : ℕ) :
    clkTerm M j = (allFin12Pairs.filter fun p => !clkBondAllowed M j p.1 p.2).map fun p =>
      diagProj 1 p.1 p.2 := rfl
/-- Explicit Boolean formula for `widthBondForbidden`. -/
theorem widthBondForbidden_eq (N S j : ℕ) (a b : Fin 12) :
    widthBondForbidden N S j a b =
      let sa := shapeOf a; let sb := shapeOf b
      ((sa == .X && sb == .A && decide (S ≤ j)) ||
       (sa == .A && sb == .O && decide (j < N ∨ S + N ≤ j)) ||
       (sa == .X && sb == .W && decide (S ≤ j)) ||
       (sa == .X && sb == .E) || (sa == .W && sb == .O) ||
       (sa == .L && sb == .O && decide (j < N + 1 ∨ S + N + 1 ≤ j))) := rfl
/-- Explicit formula for `widthTerm`. -/
theorem widthTerm_eq (N S j : ℕ) :
    widthTerm N S j = (allFin12Pairs.filter fun p => widthBondForbidden N S j p.1 p.2).map fun p =>
      diagProj 1 p.1 p.2 := rfl
/-- Explicit list of all four ordered Boolean pairs. -/
theorem boolPairs_eq :
    boolPairs = [(false, false), (false, true), (true, false), (true, true)] := rfl
/-- Explicit formula for `propT1Term`. -/
theorem propT1Term_eq (u : Bond2Op) :
    propT1Term u =
      (boolPairs.map fun c => diagProj (1 / 2) (stA c.1) (stQ c.2)) ++
      (boolPairs.map fun r => diagProj (1 / 2) (stD r.1) (stA r.2)) ++
      (boolPairs.flatMap fun r => boolPairs.map fun c =>
        ((stD r.1, stA r.2), (stA c.1, stQ c.2), qzScale (-(1 / 2)) (u.toQSqrt2I r c))) := rfl
/-- Explicit formula for `propT2Term`. -/
theorem propT2Term_eq :
    propT2Term = [false, true].flatMap fun b =>
      [diagProj (1 / 2) (stA b) stO, diagProj (1 / 2) (stD b) stE,
        ((stD b, stE), (stA b, stO), qzScale (-(1 / 2)) qzOne)] := rfl
/-- Explicit formula for `propT3Term`. -/
theorem propT3Term_eq :
    propT3Term = [diagProj (1 / 2) stE stO, diagProj (1 / 2) stL stO,
      ((stL, stO), (stE, stO), qzScale (-(1 / 2)) qzOne)] := rfl
/-- Explicit formula for `propT4Term`. -/
theorem propT4Term_eq :
    propT4Term = [false, true].flatMap fun b =>
      [diagProj (1 / 2) (stD b) stL, diagProj (1 / 2) stL (stQ b),
        ((stL, stQ b), (stD b, stL), qzScale (-(1 / 2)) qzOne)] := rfl
/-- Explicit formula for `propT5Term`. -/
theorem propT5Term_eq :
    propT5Term = [diagProj (1 / 2) stX stL, diagProj (1 / 2) stX stW,
      ((stX, stW), (stX, stL), qzScale (-(1 / 2)) qzOne)] := rfl
/-- Explicit formula for `propT6Term`. -/
theorem propT6Term_eq (v : Gate1Op) :
    propT6Term v =
      ([false, true].map fun c => diagProj (1 / 2) stW (stQ c)) ++
      ([false, true].map fun r => diagProj (1 / 2) stX (stA r)) ++
      ([false, true].flatMap fun r => [false, true].map fun c =>
        ((stX, stA r), (stW, stQ c), qzScale (-(1 / 2)) (v.toQSqrt2I r c))) := rfl
/-- Explicit formula for `propTerm`. -/
theorem propTerm_eq (S M j : ℕ) (v : Gate1Op) (u : Bond2Op) :
    propTerm S M j v u =
      propT1Term u ++ (if j < M - 2 then propT2Term else []) ++
      propT3Term ++ propT4Term ++ propT5Term ++ (if 1 ≤ j ∧ j < S then propT6Term v else []) := rfl
/-- Explicit formula for `inTerm`. -/
theorem inTerm_eq (N l : ℕ) (x : List Bool) (j : ℕ) :
    inTerm N l x j = (List.range N).flatMap fun r =>
      if j == 1 + r * (N + 1) then
        let wire := if r == 0 then 0 else N - r
        if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
        else if wire < x.length + l then []
        else [diagProj 1 stX (stA true)]
      else [] := rfl

private theorem termNormBound_map_diagProj_one (ps : List (Fin 12 × Fin 12)) :
    termNormBound (ps.map fun p => diagProj 1 p.1 p.2) = (ps.length : ℚ) := by
  induction ps with
  | nil => simp [termNormBound_eq_sum]
  | cons p ps ih =>
    simp only [List.map_cons, termNormBound_eq_sum, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    rw [ih]
    norm_num [diagProj, normBoundQSqrt2I_eq]
    ring

theorem termNormBound_clkTerm_le (M j : ℕ) : termNormBound (clkTerm M j) ≤ 144 := by
  unfold clkTerm
  rw [termNormBound_map_diagProj_one]
  exact_mod_cast (List.length_filter_le _ _).trans_eq length_allFin12Pairs

theorem termNormBound_widthTerm_le (N S j : ℕ) : termNormBound (widthTerm N S j) ≤ 144 := by
  unfold widthTerm
  rw [termNormBound_map_diagProj_one]
  exact_mod_cast (List.length_filter_le _ _).trans_eq length_allFin12Pairs

theorem termNormBound_propT1Term_le (u : Bond2Op) : termNormBound (propT1Term u) ≤ 12 := by
  cases u <;>
    norm_num [propT1Term, boolPairs, termNormBound_eq_sum, diagProj, Bond2Op.toQSqrt2I_id,
      Bond2Op.toQSqrt2I_swap, Bond2Op.toQSqrt2I_ct, Bond2Op.toQSqrt2I_ctInv, qzScale_eq,
      normBoundQSqrt2I_eq, qzZero_eq, qzOne_eq, qzOmega_eq, qzOmegaConj_eq]

theorem termNormBound_propT6Term_le (v : Gate1Op) : termNormBound (propT6Term v) ≤ 10 := by
  cases v <;>
    norm_num [propT6Term, termNormBound_eq_sum, diagProj, Gate1Op.toQSqrt2I_id,
      Gate1Op.toQSqrt2I_had, Gate1Op.toQSqrt2I_not, Gate1Op.toQSqrt2I_tGate,
      Gate1Op.toQSqrt2I_tInv, qzScale_eq, normBoundQSqrt2I_eq, qzZero_eq, qzOne_eq,
      qzInvSqrt2_eq, qzNegInvSqrt2_eq, qzOmega_eq, qzOmegaConj_eq]

theorem termNormBound_propTerm_le (S M j : ℕ) (v : Gate1Op) (u : Bond2Op) :
    termNormBound (propTerm S M j v u) ≤ 34 := by
  unfold propTerm
  simp only [termNormBound_append]
  have h1 := termNormBound_propT1Term_le u
  have h2 : termNormBound (if j < M - 2 then propT2Term else []) ≤ 4 := by
    split_ifs
    · norm_num [propT2Term, termNormBound_eq_sum, diagProj, qzScale_eq, normBoundQSqrt2I_eq,
        qzOne_eq]
    · simp [termNormBound_eq_sum]
  have h3 : termNormBound propT3Term = 2 := by
    norm_num [propT3Term, termNormBound_eq_sum, diagProj, qzScale_eq, normBoundQSqrt2I_eq, qzOne_eq]
  have h4 : termNormBound propT4Term = 4 := by
    norm_num [propT4Term, termNormBound_eq_sum, diagProj, qzScale_eq, normBoundQSqrt2I_eq, qzOne_eq]
  have h5 : termNormBound propT5Term = 2 := by
    norm_num [propT5Term, termNormBound_eq_sum, diagProj, qzScale_eq, normBoundQSqrt2I_eq, qzOne_eq]
  have h6 : termNormBound (if 1 ≤ j ∧ j < S then propT6Term v else []) ≤ 10 := by
    split_ifs
    · exact termNormBound_propT6Term_le v
    · simp [termNormBound_eq_sum]
  linarith

theorem termNormBound_inTerm_le (N l : ℕ) (x : List Bool) (j : ℕ) :
    termNormBound (inTerm N l x j) ≤ 1 := by
  have hgen : ∀ k : ℕ,
      termNormBound ((List.range k).flatMap fun r =>
        if j == 1 + r * (N + 1) then
          let wire := if r == 0 then 0 else N - r
          if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
          else if wire < x.length + l then []
          else [diagProj 1 stX (stA true)]
        else []) ≤ if ∃ r < k, j = 1 + r * (N + 1) then 1 else 0 := by
    intro k
    induction k with
    | zero => simp [termNormBound_eq_sum]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, termNormBound_append]
      by_cases hk : j = 1 + k * (N + 1)
      · have hnone : ¬∃ r < k, j = 1 + r * (N + 1) := by
          rintro ⟨r, hr, hjeq⟩
          have : r * (N + 1) < k * (N + 1) := Nat.mul_lt_mul_of_pos_right hr (by omega)
          omega
        rw [ite_eq_right hnone] at ih
        have hrhs : (if ∃ r < k + 1, j = 1 + r * (N + 1) then (1 : ℚ) else 0) = 1 :=
          ite_eq_left ⟨k, Nat.lt_succ_self k, hk⟩
        rw [show (j == 1 + k * (N + 1)) = true by simp [hk], ite_eq_left rfl, hrhs]
        have hstep : termNormBound (
            let wire := if k == 0 then 0 else N - k
            if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
            else if wire < x.length + l then []
            else [diagProj 1 stX (stA true)]) ≤ 1 := by
          dsimp only; split_ifs <;> norm_num [termNormBound_eq_sum, diagProj, normBoundQSqrt2I_eq]
        linarith
      · have hnot : (j == 1 + k * (N + 1)) = false := by simp [hk]
        rw [hnot, ite_eq_right Bool.false_ne_true]
        have hnil : termNormBound ([] : TwoSiteTerm 12) = 0 := rfl
        rw [hnil, add_zero]
        refine ih.trans ?_
        split_ifs with h1 h2
        · exact le_rfl
        · obtain ⟨r, hr, hjeq⟩ := h1; exact (h2 ⟨r, Nat.lt_succ_of_lt hr, hjeq⟩).elim
        · norm_num
        · exact le_rfl
  refine (hgen N).trans ?_; split_ifs <;> norm_num

theorem termNormBound_outTerm_le (S j : ℕ) : termNormBound (outTerm S j) ≤ 1 := by
  unfold outTerm; split_ifs <;> norm_num [termNormBound_eq_sum, diagProj, normBoundQSqrt2I_eq]

/-- Full `H_clk` operator on `Qudits (S + N + 2) 12`. -/
noncomputable def evalHClk (N S : ℕ) :
    Qudits (S + N + 2) 12 →ₗ[ℂ] Qudits (S + N + 2) 12 :=
  ∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val (by omega) (clkTerm (S + N + 2) j.val)

/-- Full `H_width` operator on `Qudits (S + N + 2) 12`. -/
noncomputable def evalHWidth (N S : ℕ) :
    Qudits (S + N + 2) 12 →ₗ[ℂ] Qudits (S + N + 2) 12 :=
  ∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val (by omega) (widthTerm N S j.val)

/-- Full `H_prop` operator on `Qudits (S + N + 2) 12`. -/
noncomputable def evalHProp (N S : ℕ) (w0 : List Gate1Op) (bd : List Bond2Op) :
    Qudits (S + N + 2) 12 →ₗ[ℂ] Qudits (S + N + 2) 12 :=
  ∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val (by omega)
    (propTerm S (S + N + 2) j.val (w0.getD j.val .id) (bd.getD j.val .id))

/-- Full `H_in` operator on `Qudits (S + N + 2) 12`. -/
noncomputable def evalHIn (N S l : ℕ) (x : List Bool) :
    Qudits (S + N + 2) 12 →ₗ[ℂ] Qudits (S + N + 2) 12 :=
  ∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val (by omega) (inTerm N l x j.val)

/-- Full `H_out` operator on `Qudits (S + N + 2) 12`. -/
noncomputable def evalHOut (N S : ℕ) :
    Qudits (S + N + 2) 12 →ₗ[ℂ] Qudits (S + N + 2) 12 :=
  ∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val (by omega) (outTerm S j.val)

theorem evalHClk_eq_sum (N S : ℕ) :
    evalHClk N S =
      ∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val (by omega) (clkTerm (S + N + 2) j.val) := by
  rfl

theorem evalHWidth_eq_sum (N S : ℕ) :
    evalHWidth N S =
      ∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val (by omega) (widthTerm N S j.val) := by
  rfl

theorem evalHProp_eq_sum (N S : ℕ) (w0 : List Gate1Op) (bd : List Bond2Op) :
    evalHProp N S w0 bd =
      ∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val (by omega)
        (propTerm S (S + N + 2) j.val (w0.getD j.val .id) (bd.getD j.val .id)) := by
  rfl

theorem evalHIn_eq_sum (N S l : ℕ) (x : List Bool) :
    evalHIn N S l x =
      ∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val (by omega) (inTerm N l x j.val) := by
  rfl

theorem isSymmetric_evalHClk (N S : ℕ) : (evalHClk N S).IsSymmetric :=
  Finset.sum_induction _ (fun T : _ →ₗ[ℂ] _ => T.IsSymmetric)
    (fun _ _ h₁ h₂ => h₁.add h₂) (fun _ _ => by simp) fun _ _ => isSymmetric_evalTwoSiteTerm _ _ _

theorem isSymmetric_evalHWidth (N S : ℕ) : (evalHWidth N S).IsSymmetric :=
  Finset.sum_induction _ (fun T : _ →ₗ[ℂ] _ => T.IsSymmetric)
    (fun _ _ h₁ h₂ => h₁.add h₂) (fun _ _ => by simp) fun _ _ => isSymmetric_evalTwoSiteTerm _ _ _

theorem isSymmetric_evalHProp (N S : ℕ) (w0 : List Gate1Op) (bd : List Bond2Op) :
    (evalHProp N S w0 bd).IsSymmetric :=
  Finset.sum_induction _ (fun T : _ →ₗ[ℂ] _ => T.IsSymmetric)
    (fun _ _ h₁ h₂ => h₁.add h₂) (fun _ _ => by simp) fun _ _ => isSymmetric_evalTwoSiteTerm _ _ _

theorem isSymmetric_evalHIn (N S l : ℕ) (x : List Bool) : (evalHIn N S l x).IsSymmetric :=
  Finset.sum_induction _ (fun T : _ →ₗ[ℂ] _ => T.IsSymmetric)
    (fun _ _ h₁ h₂ => h₁.add h₂) (fun _ _ => by simp) fun _ _ => isSymmetric_evalTwoSiteTerm _ _ _

theorem isSymmetric_evalHOut (N S : ℕ) : (evalHOut N S).IsSymmetric :=
  Finset.sum_induction _ (fun T : _ →ₗ[ℂ] _ => T.IsSymmetric)
    (fun _ _ h₁ h₂ => h₁.add h₂) (fun _ _ => by simp) fun _ _ => isSymmetric_evalTwoSiteTerm _ _ _

theorem evalHOut_eq_single (N S : ℕ) :
    evalHOut N S = evalTwoSiteEntry S (by omega) (diagProj 1 stW (stQ false)) := by
  unfold evalHOut
  rw [Finset.sum_eq_single (⟨S, by omega⟩ : Fin (S + N + 1))]
  · simp [outTerm, evalTwoSiteTerm_eq_sum]
  · intro j _ hj
    have hne : j.val ≠ S := fun h => hj (Fin.ext h)
    simp [outTerm, hne, evalTwoSiteTerm_eq_sum]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem norm_evalHOut_le (N S : ℕ) (ψ : Qudits (S + N + 2) 12) :
    ‖evalHOut N S ψ‖ ≤ ‖ψ‖ := by
  rw [evalHOut_eq_single]
  simpa using norm_evalTwoSiteEntry_diagProj_le S (by omega) 1 zero_le_one stW (stQ false) ψ

theorem norm_evalHIn_le {N S l : ℕ} (hS : 1 + N * (N + 1) ≤ S) (x : List Bool)
    (ψ : Qudits (S + N + 2) 12) :
    ‖evalHIn N S l x ψ‖ ≤ (N : ℝ) * ‖ψ‖ := by
  have hsum : evalHIn N S l x =
      ∑ r : Fin N, evalTwoSiteTerm (1 + r.val * (N + 1))
        (by have := r.isLt; nlinarith)
        (let wire := if r.val == 0 then 0 else N - r.val
         if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
         else if wire < x.length + l then []
         else [diagProj 1 stX (stA true)]) := by
    unfold evalHIn
    let active : Finset (Fin (S + N + 1)) :=
      Finset.univ.image fun r : Fin N => ⟨1 + r.val * (N + 1), by have := r.isLt; nlinarith⟩
    have hzero : ∀ j : Fin (S + N + 1), j ∉ active →
        evalTwoSiteTerm (n := S + N + 2) j.val (by omega) (inTerm N l x j.val) = 0 := by
      intro j hj
      have hnone : ∀ r ∈ List.range N, (j.val == 1 + r * (N + 1)) = false := by
        intro r hr
        rw [beq_eq_false_iff_ne]
        intro heq
        apply hj
        rw [Finset.mem_image]
        exact ⟨⟨r, List.mem_range.mp hr⟩, Finset.mem_univ _, Fin.ext heq.symm⟩
      have hemp : inTerm N l x j.val = [] := by
        unfold inTerm
        rw [List.flatMap_eq_nil_iff]
        intro r hr; rw [hnone r hr]; rfl
      simp [hemp, evalTwoSiteTerm_eq_sum]
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun j _ hj => hzero j hj)]
    rw [Finset.sum_image (by
      intro a _ b _ hab
      have hval := congrArg Fin.val hab; dsimp only at hval
      apply Fin.ext; nlinarith)]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    unfold inTerm
    have hflat : ∀ k : ℕ, (r.val < k →
        ((List.range k).flatMap fun r' =>
          if 1 + r.val * (N + 1) == 1 + r' * (N + 1) then
            let wire := if r' == 0 then 0 else N - r'
            if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
            else if wire < x.length + l then []
            else [diagProj 1 stX (stA true)]
          else []) =
        (let wire := if r.val == 0 then 0 else N - r.val
         if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
         else if wire < x.length + l then []
         else [diagProj 1 stX (stA true)])) ∧
      (k ≤ r.val →
        ((List.range k).flatMap fun r' =>
          if 1 + r.val * (N + 1) == 1 + r' * (N + 1) then
            let wire := if r' == 0 then 0 else N - r'
            if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
            else if wire < x.length + l then []
            else [diagProj 1 stX (stA true)]
          else []) = []) := by
      intro k
      induction k with
      | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
      | succ k ih =>
        constructor
        · intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          by_cases heq : r.val = k
          · subst heq; rw [ih.2 le_rfl, List.nil_append]; simp
          · rw [ih.1 (by omega)]
            simp [heq]
        · intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih.2 (by omega)]
          have hne : r.val ≠ k := by omega
          simp [hne]
    exact (hflat N).1 r.isLt
  rw [hsum, LinearMap.sum_apply]
  calc ‖∑ r : Fin N, evalTwoSiteTerm _ _ _ ψ‖
      ≤ ∑ r : Fin N, ‖evalTwoSiteTerm _ _ _ ψ‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Fin N, ‖ψ‖ := by
        refine Finset.sum_le_sum fun r _ => ?_
        let t : TwoSiteTerm 12 :=
          let wire := if r.val == 0 then 0 else N - r.val
          if wire < x.length then [diagProj 1 stX (stA (!(x.getD wire false)))]
          else if wire < x.length + l then []
          else [diagProj 1 stX (stA true)]
        refine (norm_evalTwoSiteTerm_le _ _ t ψ).trans ?_
        have hb : termNormBound t ≤ 1 := by
          dsimp only [t]; split_ifs <;> norm_num [termNormBound_eq_sum, diagProj,
            normBoundQSqrt2I_eq]
        have hbr : (termNormBound t : ℝ) ≤ 1 := by exact_mod_cast hb
        nlinarith [norm_nonneg ψ]
    _ = (N : ℝ) * ‖ψ‖ := by simp [Finset.sum_const, nsmul_eq_mul]

end FiveTerms

/-! ### Full Reduction Instances, Operator Decomposition, Norm Bounds, and Polytime -/

section ReductionInstances

/-- Coupling weight `J_in = 2 + 24 * P`. -/
@[expose] def agikJin (P : ℕ) : ℕ := 2 + 24 * P

/-- Operator norm bound `K_2 = 1 + J_in * N` for `H_out + J_in H_in`. -/
@[expose] def agikK2 (N P : ℕ) : ℕ := 1 + agikJin P * N

/-- Coupling weight `J_2 = 16 * M^4 * (2 * K_2 + 24 * P * L_tot * K_2^2)` for `H_prop + H_width`. -/
@[expose] def agikJ2 (N S P : ℕ) : ℕ :=
  let M := S + N + 2
  let L := S * (2 * N + 3)
  let K2 := agikK2 N P
  16 * M ^ 4 * (2 * K2 + 24 * P * L * K2 ^ 2)

/-- Operator norm bound `K_1 = K_2 + 178 * M * J_2` for `H_rem1`. -/
@[expose] def agikK1 (N S P : ℕ) : ℕ :=
  agikK2 N P + 178 * (S + N + 2) * agikJ2 N S P

/-- Coupling weight `J_1 = 2 * K_1 + 24 * P * L_tot * K_1^2` for `H_clk`. -/
@[expose] def agikJ1 (N S P : ℕ) : ℕ :=
  let L := S * (2 * N + 3)
  let K1 := agikK1 N S P
  2 * K1 + 24 * P * L * K1 ^ 2

/-- Explicit formula for `agikJin`. -/
theorem agikJin_eq (P : ℕ) : agikJin P = 2 + 24 * P := rfl
/-- Explicit formula for `agikK2`. -/
theorem agikK2_eq (N P : ℕ) : agikK2 N P = 1 + agikJin P * N := rfl
/-- Explicit formula for `agikJ2`. -/
theorem agikJ2_eq (N S P : ℕ) :
    agikJ2 N S P =
      16 * (S + N + 2) ^ 4 * (2 * agikK2 N P + 24 * P * (S * (2 * N + 3)) * agikK2 N P ^ 2) := rfl
/-- Explicit formula for `agikK1`. -/
theorem agikK1_eq (N S P : ℕ) : agikK1 N S P = agikK2 N P + 178 * (S + N + 2) * agikJ2 N S P := rfl
/-- Explicit formula for `agikJ1`. -/
theorem agikJ1_eq (N S P : ℕ) :
    agikJ1 N S P = 2 * agikK1 N S P + 24 * P * (S * (2 * N + 3)) * agikK1 N S P ^ 2 := rfl

/-- Unary `normCap` bounding `termNormBound` of every bond term. -/
@[expose] def agikNormCap (N S P : ℕ) : ℕ :=
  1 + agikJin P + 178 * agikJ2 N S P + 144 * agikJ1 N S P

/-- Combined 2-site term at bond `j` of the reduction Hamiltonian. -/
@[expose] def agikBondTerm (N S l P : ℕ) (x : List Bool) (w0 : List Gate1Op) (bd : List Bond2Op)
    (j : ℕ) : TwoSiteTerm 12 :=
  outTerm S j ++
  scaleTwoSiteTerm (agikJin P) (inTerm N l x j) ++
  scaleTwoSiteTerm (agikJ2 N S P)
    (propTerm S (S + N + 2) j (w0.getD j .id) (bd.getD j .id) ++ widthTerm N S j) ++
  scaleTwoSiteTerm (agikJ1 N S P) (clkTerm (S + N + 2) j)

/-- 1-D nearest-neighbor 2-local Hamiltonian instance (`d = 12`) associated to a verifier `V`,
scale parameter `P ≥ 1`, and input `x`. -/
@[expose] def agikHamInst (V : UniformPhaseVerifierFamily) (P : ℕ) (x : List Bool) :
    OneDLocalHamInst 12 :=
  let n := x.length
  let N := max 2 (V.width n)
  let l := V.witnessLength n
  let ops := compilePhaseCodes N (V.gates n)
  let w0 := schedWire0 N ops
  let bd := schedBonds N ops
  let S := w0.length
  let L := S * (2 * N + 3)
  { terms := (List.range (S + N + 1)).map (agikBondTerm N S l P x w0 bd)
    a := (1 : ℚ) / ((3 * L : ℕ) : ℚ)
    b := (11 : ℚ) / ((24 * L : ℕ) : ℚ)
    invGap := 24 * P * L
    normCap := agikNormCap N S P }

/-- 1-D Poly-Gapped Local Hamiltonian instance (`d = 12`) associated to `(V, P, x)`. -/
@[expose] def agikPGLHInst (V : UniformPhaseVerifierFamily) (P : ℕ) (x : List Bool) :
    OneDPGLHInst 12 :=
  let n := x.length
  let N := max 2 (V.width n)
  let ops := compilePhaseCodes N (V.gates n)
  let S := (schedWire0 N ops).length
  let L := S * (2 * N + 3)
  { ham := agikHamInst V P x
    delta := (1 : ℚ) / ((2 * P * L : ℕ) : ℚ) }

theorem agikHamInst_S_ge (V : UniformPhaseVerifierFamily) (x : List Bool) :
    let N := max 2 (V.width x.length)
    1 + N * (N + 1) ≤ (schedWire0 N (compilePhaseCodes N (V.gates x.length))).length := by
  intro N
  have hN : 2 ≤ N := Nat.le_max_left 2 _
  rw [length_schedWire0 hN, compilePhaseCodes_eq, schedRounds_eq, cycPowOps_eq]
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, smul_eq_mul,
    opRounds_cyc]
  omega

theorem agikHamInst_sites (V : UniformPhaseVerifierFamily) (P : ℕ) (x : List Bool) :
    (agikHamInst V P x).sites =
      (schedWire0 (max 2 (V.width x.length))
        (compilePhaseCodes (max 2 (V.width x.length)) (V.gates x.length))).length +
        max 2 (V.width x.length) + 2 := by
  simp [agikHamInst, OneDLocalHamInst.sites_eq]

theorem isValid_agikHamInst (V : UniformPhaseVerifierFamily) {P : ℕ} (hP : 1 ≤ P)
    (x : List Bool) : (agikHamInst V P x).IsValid := by
  let N := max 2 (V.width x.length)
  let ops := compilePhaseCodes N (V.gates x.length)
  let w0 := schedWire0 N ops
  let bd := schedBonds N ops
  let S := w0.length
  let L := S * (2 * N + 3)
  have hS : 1 + N * (N + 1) ≤ S := agikHamInst_S_ge V x
  have hN : 2 ≤ N := Nat.le_max_left 2 _
  have hL : 1 ≤ L := by dsimp [L]; nlinarith
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hP_r : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [agikHamInst]
  · change 0 < 24 * P * L; nlinarith
  · change (1 : ℝ) / ((24 * P * L : ℕ) : ℝ) ≤
      (((11 : ℚ) / ((24 * L : ℕ) : ℚ) : ℚ) : ℝ) - (((1 : ℚ) / ((3 * L : ℕ) : ℚ) : ℚ) : ℝ)
    push_cast
    have hdiff : (11 : ℝ) / (24 * (L : ℝ)) - 1 / (3 * (L : ℝ)) = 1 / (8 * (L : ℝ)) := by
      field_simp; ring
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · intro j
    have hget : (agikHamInst V P x).terms[j] =
        agikBondTerm N S (V.witnessLength x.length) P x w0 bd j.val := by
      rw [Fin.getElem_fin]
      simp [agikHamInst, N, ops, w0, bd, S]
    rw [hget]
    change termNormBound (agikBondTerm N S (V.witnessLength x.length) P x w0 bd j.val) ≤
      (agikNormCap N S P : ℚ)
    unfold agikBondTerm agikNormCap
    simp only [termNormBound_append, termNormBound_scale, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    have h1 := termNormBound_outTerm_le S j.val
    have h2 := termNormBound_inTerm_le N (V.witnessLength x.length) x j.val
    have h3 := termNormBound_propTerm_le S (S + N + 2) j.val (w0.getD j.val .id) (bd.getD j.val .id)
    have h4 := termNormBound_widthTerm_le N S j.val
    have h5 := termNormBound_clkTerm_le (S + N + 2) j.val
    have hJin : (0 : ℚ) ≤ (agikJin P : ℚ) := Nat.cast_nonneg _
    have hJ2 : (0 : ℚ) ≤ (agikJ2 N S P : ℚ) := Nat.cast_nonneg _
    have hJ1 : (0 : ℚ) ≤ (agikJ1 N S P : ℚ) := Nat.cast_nonneg _
    nlinarith

theorem isValid_agikPGLHInst (V : UniformPhaseVerifierFamily) {P : ℕ} (hP : 1 ≤ P)
    (x : List Bool) : (agikPGLHInst V P x).IsValid := by
  refine ⟨isValid_agikHamInst V hP x, ?_⟩
  let N := max 2 (V.width x.length)
  let S := (schedWire0 N (compilePhaseCodes N (V.gates x.length))).length
  let L := S * (2 * N + 3)
  have hS : 1 + N * (N + 1) ≤ S := agikHamInst_S_ge V x
  have hN : 2 ≤ N := Nat.le_max_left 2 _
  have hL : 1 ≤ L := by dsimp [L]; nlinarith
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hP_r : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  change (1 : ℝ) / ((24 * P * L : ℕ) : ℝ) ≤ (((1 : ℚ) / ((2 * P * L : ℕ) : ℚ) : ℚ) : ℝ)
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Exact 5-component decomposition of `evalOneDHam (agikHamInst V P x)`. -/
theorem evalOneDHam_agikHamInst (V : UniformPhaseVerifierFamily) (P : ℕ) (x : List Bool) :
    let N := max 2 (V.width x.length)
    let l := V.witnessLength x.length
    let ops := compilePhaseCodes N (V.gates x.length)
    let w0 := schedWire0 N ops
    let bd := schedBonds N ops
    let S := w0.length
    ∀ ψ : Qudits (S + N + 2) 12,
      evalOneDHam (agikHamInst V P x) (cast (by rw [agikHamInst_sites]) ψ) =
        cast (by rw [agikHamInst_sites])
          ((evalHOut N S +
            ((agikJin P : ℝ) : ℂ) • evalHIn N S l x +
            ((agikJ2 N S P : ℝ) : ℂ) • (evalHProp N S w0 bd + evalHWidth N S) +
            ((agikJ1 N S P : ℝ) : ℂ) • evalHClk N S) ψ) := by
  intro N l ops w0 bd S ψ
  have hlen : (agikHamInst V P x).terms.length = S + N + 1 := by simp [agikHamInst, S, w0, ops, N]
  have hs : (agikHamInst V P x).sites = S + N + 2 := agikHamInst_sites V P x
  -- Rewrite using `hs` by generalizing the equality of sites.
  have hcast : ∀ (m : ℕ) (hm : m = S + N + 2) (L : List (TwoSiteTerm 12))
      (hL : L.length = S + N + 1)
      (hget : ∀ j : Fin (S + N + 1), L[j.val]'(by omega) = agikBondTerm N S l P x w0 bd j.val)
      (φ : Qudits (S + N + 2) 12),
      (∑ j : Fin L.length, evalTwoSiteTerm (n := m) j.val (by omega) L[j])
        (cast (by rw [hm]) φ) =
      cast (by rw [hm])
        ((evalHOut N S +
          ((agikJin P : ℝ) : ℂ) • evalHIn N S l x +
          ((agikJ2 N S P : ℝ) : ℂ) • (evalHProp N S w0 bd + evalHWidth N S) +
          ((agikJ1 N S P : ℝ) : ℂ) • evalHClk N S) φ) := by
    rintro _ rfl L hL hget φ
    simp only [cast_eq]
    have heq : (∑ j : Fin L.length, evalTwoSiteTerm (n := S + N + 2) j.val (by omega) L[j]) =
        ∑ j : Fin (S + N + 1),
          evalTwoSiteTerm (n := S + N + 2) j.val (by omega)
            (agikBondTerm N S l P x w0 bd j.val) := by
      refine Fintype.sum_equiv (finCongr hL) _ _ fun j => ?_
      have hj := hget (finCongr hL j)
      simpa [finCongr] using congrArg (evalTwoSiteTerm (n := S + N + 2) j.val (by omega)) hj
    rw [heq]
    have hsplit :
        (∑ j : Fin (S + N + 1),
          evalTwoSiteTerm (n := S + N + 2) j.val (by omega)
            (agikBondTerm N S l P x w0 bd j.val)) =
        evalHOut N S +
        ((agikJin P : ℝ) : ℂ) • evalHIn N S l x +
        ((agikJ2 N S P : ℝ) : ℂ) • (evalHProp N S w0 bd + evalHWidth N S) +
        ((agikJ1 N S P : ℝ) : ℂ) • evalHClk N S := by
      unfold agikBondTerm evalHOut evalHIn evalHProp evalHWidth evalHClk
      simp only [evalTwoSiteTerm_append, evalTwoSiteTerm_scale, Finset.sum_add_distrib,
        ← Finset.smul_sum, smul_add]
    rw [hsplit]
  rw [evalOneDHam_eq_sum]
  exact hcast (agikHamInst V P x).sites hs (agikHamInst V P x).terms hlen
    (fun j => by simp [agikHamInst, N, l, ops, w0, bd, S]) ψ

/-- Operator norm bound `K_2` for `H_out + J_in H_in`. -/
theorem norm_evalHRem2_le {N S l : ℕ} (hS : 1 + N * (N + 1) ≤ S) (P : ℕ) (x : List Bool)
    (ψ : Qudits (S + N + 2) 12) :
    ‖(evalHOut N S + ((agikJin P : ℝ) : ℂ) • evalHIn N S l x) ψ‖ ≤
      (agikK2 N P : ℝ) * ‖ψ‖ := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  calc ‖evalHOut N S ψ + ((agikJin P : ℝ) : ℂ) • evalHIn N S l x ψ‖
      ≤ ‖evalHOut N S ψ‖ + ‖((agikJin P : ℝ) : ℂ) • evalHIn N S l x ψ‖ := norm_add_le _ _
    _ ≤ ‖ψ‖ + (agikJin P : ℝ) * ((N : ℝ) * ‖ψ‖) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact add_le_add (norm_evalHOut_le N S ψ)
          (mul_le_mul_of_nonneg_left (norm_evalHIn_le hS x ψ) (Nat.cast_nonneg _))
    _ = (agikK2 N P : ℝ) * ‖ψ‖ := by unfold agikK2; push_cast; ring

/-- Operator norm bound `K_1` for `H_out + J_in H_in + J_2 (H_prop + H_width)`. -/
theorem norm_evalHRem1_le {N S l : ℕ} (hS : 1 + N * (N + 1) ≤ S) (P : ℕ) (x : List Bool)
    (w0 : List Gate1Op) (bd : List Bond2Op) (ψ : Qudits (S + N + 2) 12) :
    ‖(evalHOut N S + ((agikJin P : ℝ) : ℂ) • evalHIn N S l x +
        ((agikJ2 N S P : ℝ) : ℂ) • (evalHProp N S w0 bd + evalHWidth N S)) ψ‖ ≤
      (agikK1 N S P : ℝ) * ‖ψ‖ := by
  have hpw : ‖(evalHProp N S w0 bd + evalHWidth N S) ψ‖ ≤
      (178 : ℝ) * ((S + N + 2 : ℕ) : ℝ) * ‖ψ‖ := by
    have hp : ‖evalHProp N S w0 bd ψ‖ ≤ (34 : ℝ) * ((S + N + 1 : ℕ) : ℝ) * ‖ψ‖ := by
      unfold evalHProp; rw [LinearMap.sum_apply]
      calc ‖∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val _ _ ψ‖
          ≤ ∑ j : Fin (S + N + 1), ‖evalTwoSiteTerm j.val _ _ ψ‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (S + N + 1), (34 : ℝ) * ‖ψ‖ :=
            Finset.sum_le_sum fun j _ =>
              (norm_evalTwoSiteTerm_le _ _ _ ψ).trans
                (mul_le_mul_of_nonneg_right
                  (by exact_mod_cast termNormBound_propTerm_le S (S + N + 2) j.val _ _)
                  (norm_nonneg _))
        _ = (34 : ℝ) * ((S + N + 1 : ℕ) : ℝ) * ‖ψ‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hw : ‖evalHWidth N S ψ‖ ≤ (144 : ℝ) * ((S + N + 1 : ℕ) : ℝ) * ‖ψ‖ := by
      unfold evalHWidth; rw [LinearMap.sum_apply]
      calc ‖∑ j : Fin (S + N + 1), evalTwoSiteTerm j.val _ _ ψ‖
          ≤ ∑ j : Fin (S + N + 1), ‖evalTwoSiteTerm j.val _ _ ψ‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (S + N + 1), (144 : ℝ) * ‖ψ‖ :=
            Finset.sum_le_sum fun j _ =>
              (norm_evalTwoSiteTerm_le _ _ _ ψ).trans
                (mul_le_mul_of_nonneg_right
                  (by exact_mod_cast termNormBound_widthTerm_le N S j.val)
                  (norm_nonneg _))
        _ = (144 : ℝ) * ((S + N + 1 : ℕ) : ℝ) * ‖ψ‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    simp only [LinearMap.add_apply]
    calc ‖evalHProp N S w0 bd ψ + evalHWidth N S ψ‖
        ≤ ‖evalHProp N S w0 bd ψ‖ + ‖evalHWidth N S ψ‖ := norm_add_le _ _
      _ ≤ (34 : ℝ) * ((S + N + 1 : ℕ) : ℝ) * ‖ψ‖ + (144 : ℝ) * ((S + N + 1 : ℕ) : ℝ) * ‖ψ‖ :=
          add_le_add hp hw
      _ ≤ (178 : ℝ) * ((S + N + 2 : ℕ) : ℝ) * ‖ψ‖ := by
          have hnn := norm_nonneg ψ; push_cast; nlinarith
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  calc ‖(evalHOut N S ψ + ((agikJin P : ℝ) : ℂ) • evalHIn N S l x ψ) +
          ((agikJ2 N S P : ℝ) : ℂ) • (evalHProp N S w0 bd ψ + evalHWidth N S ψ)‖
      ≤ ‖(evalHOut N S + ((agikJin P : ℝ) : ℂ) • evalHIn N S l x) ψ‖ +
          ‖((agikJ2 N S P : ℝ) : ℂ) • (evalHProp N S w0 bd + evalHWidth N S) ψ‖ :=
        norm_add_le _ _
    _ ≤ (agikK2 N P : ℝ) * ‖ψ‖ +
          (agikJ2 N S P : ℝ) * ((178 : ℝ) * ((S + N + 2 : ℕ) : ℝ) * ‖ψ‖) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact add_le_add (norm_evalHRem2_le hS P x ψ)
          (mul_le_mul_of_nonneg_left hpw (Nat.cast_nonneg _))
    _ = (agikK1 N S P : ℝ) * ‖ψ‖ := by unfold agikK1; push_cast; ring

/-! #### Polynomial-Time Computability of `agikHamInst` and `agikPGLHInst` -/

private theorem computableInPolyTime_qzScale :
    ComputableInPolyTime (fun p : ℚ × QSqrt2I => qzScale p.1 p.2)
      (encPair encRat encQSqrt2I) encQSqrt2I := by
  simp_rw [qzScale_eq]; rw [encQSqrt2I_eq]; fun_prop

private theorem computableInPolyTime_scaleTwoSiteTerm :
    ComputableInPolyTime (fun p : ℕ × TwoSiteTerm 12 => scaleTwoSiteTerm p.1 p.2)
      (encPair encUnary (encTwoSiteTerm 12)) (encTwoSiteTerm 12) := by
  unfold scaleTwoSiteTerm; rw [encTwoSiteTerm_eq, encTwoSiteEntry_eq]
  have h1 := computableInPolyTime_qzScale
  have hcast : ComputableInPolyTime (fun n : ℕ => (n : ℚ)) encUnary encRat :=
    ComputableInPolyTime.rat_natCast.comp ComputableInPolyTime.unary_to_binary
  fun_prop

private theorem computableInPolyTime_clkTerm :
    ComputableInPolyTime (fun p : ℕ × ℕ => clkTerm p.1 p.2)
      (encPair encUnary encUnary) (encTwoSiteTerm 12) := by
  unfold clkTerm; rw [encTwoSiteTerm_eq]
  have htab : ComputableInPolyTime
      (fun q : (Bool × Bool) × (Fin 12 × Fin 12) =>
        !((q.2.1 != stDum) && (q.2.2 != stDum) &&
          (if q.1.1 then q.2.1 == stX else true) &&
          (if q.1.2 then q.2.2 == stO else true) &&
          shapeAllowed (shapeOf q.2.1) (shapeOf q.2.2)))
      (encPair (encPair encBool encBool) (encPair (encFin 12) (encFin 12))) encBool :=
    ComputableInPolyTime.of_finite _
  have harg : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (Fin 12 × Fin 12) =>
        ((p.1.2 == 0, p.1.2 == p.1.1 - 2), p.2))
      (encPair (encPair encUnary encUnary) (encPair (encFin 12) (encFin 12)))
      (encPair (encPair encBool encBool) (encPair (encFin 12) (encFin 12))) := by
    fun_prop
  have hfin : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (Fin 12 × Fin 12) => !clkBondAllowed p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair (encFin 12) (encFin 12))) encBool :=
    (htab.comp harg).of_enc_eq fun p => by rfl
  have hdiag : ComputableInPolyTime (fun p : Fin 12 × Fin 12 => diagProj 1 p.1 p.2)
      (encPair (encFin 12) (encFin 12)) (encTwoSiteEntry 12) := ComputableInPolyTime.of_finite _
  fun_prop

private theorem computableInPolyTime_widthTerm :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => widthTerm p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encTwoSiteTerm 12) := by
  unfold widthTerm; rw [encTwoSiteTerm_eq]
  have htab : ComputableInPolyTime
      (fun q : ((Bool × Bool) × Bool) × (Fin 12 × Fin 12) =>
        let sa := shapeOf q.2.1
        let sb := shapeOf q.2.2
        (sa == .X && sb == .A && q.1.1.1) ||
        (sa == .A && sb == .O && q.1.1.2) ||
        (sa == .X && sb == .W && q.1.1.1) ||
        (sa == .X && sb == .E) ||
        (sa == .W && sb == .O) ||
        (sa == .L && sb == .O && q.1.2))
      (encPair (encPair (encPair encBool encBool) encBool) (encPair (encFin 12) (encFin 12)))
      encBool := ComputableInPolyTime.of_finite _
  have harg : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (Fin 12 × Fin 12) =>
        (((decide (p.1.1.2 ≤ p.1.2),
            decide (p.1.2 < p.1.1.1) || decide (p.1.1.2 + p.1.1.1 ≤ p.1.2)),
          decide (p.1.2 < p.1.1.1 + 1) || decide (p.1.1.2 + p.1.1.1 + 1 ≤ p.1.2)), p.2))
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair (encFin 12) (encFin 12)))
      (encPair (encPair (encPair encBool encBool) encBool) (encPair (encFin 12) (encFin 12))) := by
    fun_prop
  have hfin : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (Fin 12 × Fin 12) =>
        widthBondForbidden p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair (encFin 12) (encFin 12)))
      encBool :=
    (htab.comp harg).of_enc_eq fun p => by
      congr 1
  have hdiag : ComputableInPolyTime (fun p : Fin 12 × Fin 12 => diagProj 1 p.1 p.2)
      (encPair (encFin 12) (encFin 12)) (encTwoSiteEntry 12) := ComputableInPolyTime.of_finite _
  fun_prop

private theorem computableInPolyTime_propTerm :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (Gate1Op × Bond2Op) =>
        propTerm p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encGate1Op encBond2Op))
      (encTwoSiteTerm 12) := by
  unfold propTerm; rw [encTwoSiteTerm_eq]
  have ht1 : ComputableInPolyTime propT1Term encBond2Op (encList (encTwoSiteEntry 12)) :=
    ComputableInPolyTime.of_finite _
  have ht6 : ComputableInPolyTime propT6Term encGate1Op (encList (encTwoSiteEntry 12)) :=
    ComputableInPolyTime.of_finite _
  fun_prop

private theorem computableInPolyTime_inTerm :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ => inTerm p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) (encTwoSiteTerm 12) := by
  unfold inTerm; rw [encTwoSiteTerm_eq]
  let encQ := encPair (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encUnary
  have hstA : ComputableInPolyTime (fun b : Bool => [diagProj 1 stX (stA b)])
      encBool (encList (encTwoSiteEntry 12)) := ComputableInPolyTime.of_finite _
  have hwire : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ => if q.2 == 0 then 0 else q.1.1.1.1 - q.2)
      encQ encUnary := by fun_prop
  have hbit : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ =>
        q.1.1.2.getD (if q.2 == 0 then 0 else q.1.1.1.1 - q.2) false)
      encQ encBool :=
    ComputableInPolyTime.bitsGetDWithInput (by fun_prop) hwire false
  have hbr1 : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ =>
        [diagProj 1 stX (stA (!(q.1.1.2.getD (if q.2 == 0 then 0 else q.1.1.1.1 - q.2) false)))])
      encQ (encList (encTwoSiteEntry 12)) :=
    hstA.comp (by fun_prop)
  have hbr2 : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ =>
        if (if q.2 == 0 then 0 else q.1.1.1.1 - q.2) < q.1.1.2.length + q.1.1.1.2 then []
        else [diagProj 1 stX (stA true)])
      encQ (encList (encTwoSiteEntry 12)) := by
    have hc : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ =>
          decide ((if q.2 == 0 then 0 else q.1.1.1.1 - q.2) < q.1.1.2.length + q.1.1.1.2))
        encQ encBool := by fun_prop
    have hcNil : ComputableInPolyTime
        (fun _ : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ => ([] : List (TwoSiteEntry 12)))
        encQ (encList (encTwoSiteEntry 12)) := ComputableInPolyTime.const _
    have hcOne : ComputableInPolyTime
        (fun _ : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ => [diagProj 1 stX (stA true)])
        encQ (encList (encTwoSiteEntry 12)) := ComputableInPolyTime.const _
    exact (ComputableInPolyTime.ite' hc hcNil hcOne).of_enc_eq fun q => by simp
  have hbr : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ =>
        if (if q.2 == 0 then 0 else q.1.1.1.1 - q.2) < q.1.1.2.length then
          [diagProj 1 stX (stA (!(q.1.1.2.getD (if q.2 == 0 then 0 else q.1.1.1.1 - q.2) false)))]
        else if (if q.2 == 0 then 0 else q.1.1.1.1 - q.2) < q.1.1.2.length + q.1.1.1.2 then []
        else [diagProj 1 stX (stA true)])
      encQ (encList (encTwoSiteEntry 12)) := by
    have hc : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ =>
          decide ((if q.2 == 0 then 0 else q.1.1.1.1 - q.2) < q.1.1.2.length))
        encQ encBool := by fun_prop
    exact (ComputableInPolyTime.ite' hc hbr1 hbr2).of_enc_eq fun q => by simp
  have hbody : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ =>
        if q.1.2 == 1 + q.2 * (q.1.1.1.1 + 1) then
          if (if q.2 == 0 then 0 else q.1.1.1.1 - q.2) < q.1.1.2.length then
            [diagProj 1 stX (stA (!(q.1.1.2.getD (if q.2 == 0 then 0 else q.1.1.1.1 - q.2) false)))]
          else if (if q.2 == 0 then 0 else q.1.1.1.1 - q.2) < q.1.1.2.length + q.1.1.1.2 then []
          else [diagProj 1 stX (stA true)]
        else [])
      encQ (encList (encTwoSiteEntry 12)) := by
    have hc : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ => q.1.2 == 1 + q.2 * (q.1.1.1.1 + 1))
        encQ encBool := by fun_prop
    have hcNil : ComputableInPolyTime
        (fun _ : (((ℕ × ℕ) × List Bool) × ℕ) × ℕ => ([] : List (TwoSiteEntry 12)))
        encQ (encList (encTwoSiteEntry 12)) := ComputableInPolyTime.const _
    exact ComputableInPolyTime.ite' hc hbr hcNil
  have hr : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ => List.range p.1.1.1)
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) (encList encUnary) := by
    fun_prop
  exact (ComputableInPolyTime.flatMapWithInput hr hbody).of_enc_eq fun p => rfl

private theorem computableInPolyTime_outTerm :
    ComputableInPolyTime (fun p : ℕ × ℕ => outTerm p.1 p.2)
      (encPair encUnary encUnary) (encTwoSiteTerm 12) := by
  unfold outTerm; rw [encTwoSiteTerm_eq]; fun_prop

private theorem computableInPolyTime_agikJin :
    ComputableInPolyTime agikJin encUnary encUnary := by
  unfold agikJin; fun_prop

private theorem computableInPolyTime_agikK2 :
    ComputableInPolyTime (fun p : ℕ × ℕ => agikK2 p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have := computableInPolyTime_agikJin; dsimp only [agikK2]; fun_prop

private theorem computableInPolyTime_agikJ2 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agikJ2 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have := computableInPolyTime_agikK2; dsimp only [agikJ2]; fun_prop

private theorem computableInPolyTime_agikK1 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agikK1 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have := computableInPolyTime_agikK2
  have := computableInPolyTime_agikJ2
  dsimp only [agikK1]; fun_prop

private theorem computableInPolyTime_agikJ1 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agikJ1 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have := computableInPolyTime_agikK1; dsimp only [agikJ1]; fun_prop

private theorem computableInPolyTime_agikNormCap :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agikNormCap p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have h1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => agikJin p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    computableInPolyTime_agikJin.comp (ComputableInPolyTime.snd _ _)
  have hcomb : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => 1 + q.1.1 + 178 * q.1.2 + 144 * q.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
  exact hcomb.comp ((h1.prod computableInPolyTime_agikJ2).prod computableInPolyTime_agikJ1)

private abbrev AgikParams :=
  (((ℕ × ℕ) × ℕ) × ℕ) × List Bool × List Gate1Op × List Bond2Op

private def encAgikParams : AgikParams ↪ List Bool :=
  encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
    (encPair encBits (encPair (encList encGate1Op) (encList encBond2Op)))

private theorem computableInPolyTime_agikBondTerm :
    ComputableInPolyTime
      (fun p : AgikParams × ℕ =>
        agikBondTerm p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair encAgikParams encUnary) (encTwoSiteTerm 12) := by
  have hp1 : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1)
      (encPair encAgikParams encUnary) encAgikParams := ComputableInPolyTime.fst _ _
  have hj : ComputableInPolyTime (fun p : AgikParams × ℕ => p.2)
      (encPair encAgikParams encUnary) encUnary := ComputableInPolyTime.snd _ _
  have h11 : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.1)
      (encPair encAgikParams encUnary)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) :=
    (ComputableInPolyTime.fst _ _).comp hp1
  have hP : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.1.2)
      (encPair encAgikParams encUnary) encUnary := (ComputableInPolyTime.snd _ _).comp h11
  have h111 : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.1.1)
      (encPair encAgikParams encUnary) (encPair (encPair encUnary encUnary) encUnary) :=
    (ComputableInPolyTime.fst _ _).comp h11
  have hl : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.1.1.2)
      (encPair encAgikParams encUnary) encUnary := (ComputableInPolyTime.snd _ _).comp h111
  have hNS : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.1.1.1)
      (encPair encAgikParams encUnary) (encPair encUnary encUnary) :=
    (ComputableInPolyTime.fst _ _).comp h111
  have hN : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.1.1.1.1)
      (encPair encAgikParams encUnary) encUnary := (ComputableInPolyTime.fst _ _).comp hNS
  have hS : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.1.1.1.2)
      (encPair encAgikParams encUnary) encUnary := (ComputableInPolyTime.snd _ _).comp hNS
  have h12 : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.2)
      (encPair encAgikParams encUnary)
      (encPair encBits (encPair (encList encGate1Op) (encList encBond2Op))) :=
    (ComputableInPolyTime.snd _ _).comp hp1
  have hx : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.2.1)
      (encPair encAgikParams encUnary) encBits := (ComputableInPolyTime.fst _ _).comp h12
  have h122 : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.2.2)
      (encPair encAgikParams encUnary) (encPair (encList encGate1Op) (encList encBond2Op)) :=
    (ComputableInPolyTime.snd _ _).comp h12
  have hw0 : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.2.2.1)
      (encPair encAgikParams encUnary) (encList encGate1Op) :=
    (ComputableInPolyTime.fst _ _).comp h122
  have hbd : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.2.2.2)
      (encPair encAgikParams encUnary) (encList encBond2Op) :=
    (ComputableInPolyTime.snd _ _).comp h122
  have hsites : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.1.1.1.2 + p.1.1.1.1.1 + 2)
      (encPair encAgikParams encUnary) encUnary := by fun_prop
  have hg1 : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.2.2.1.getD p.2 .id)
      (encPair encAgikParams encUnary) encGate1Op :=
    ComputableInPolyTime.listGetDWithInput hw0 hj .id
  have hg2 : ComputableInPolyTime (fun p : AgikParams × ℕ => p.1.2.2.2.getD p.2 .id)
      (encPair encAgikParams encUnary) encBond2Op :=
    ComputableInPolyTime.listGetDWithInput hbd hj .id
  have happ := ComputableInPolyTime.listAppend (encTwoSiteEntry 12)
  have hsc := computableInPolyTime_scaleTwoSiteTerm
  have ht1 := computableInPolyTime_outTerm.comp (hS.prod hj)
  have ht2 := hsc.comp ((computableInPolyTime_agikJin.comp hP).prod
    (computableInPolyTime_inTerm.comp (((hN.prod hl).prod hx).prod hj)))
  have hprop := computableInPolyTime_propTerm.comp
    (((hS.prod hsites).prod hj).prod (hg1.prod hg2))
  have hwid := computableInPolyTime_widthTerm.comp (hNS.prod hj)
  have ht3 := hsc.comp ((computableInPolyTime_agikJ2.comp (hNS.prod hP)).prod
    (happ.comp (hprop.prod hwid)))
  have ht4 := hsc.comp ((computableInPolyTime_agikJ1.comp (hNS.prod hP)).prod
    (computableInPolyTime_clkTerm.comp (hsites.prod hj)))
  exact (happ.comp ((happ.comp ((happ.comp (ht1.prod ht2)).prod ht3)).prod ht4)).of_enc_eq
    fun p => congrArg (encList (encTwoSiteEntry 12)) (by unfold agikBondTerm; rfl)

private theorem computableInPolyTime_mkOneDLocalHamInst {α : Type} {enc : α ↪ List Bool}
    {f : α → OneDLocalHamInst 12}
    (h1 : ComputableInPolyTime (fun a => (f a).terms) enc (encList (encTwoSiteTerm 12)))
    (h2 : ComputableInPolyTime (fun a => (f a).a) enc encRat)
    (h3 : ComputableInPolyTime (fun a => (f a).b) enc encRat)
    (h4 : ComputableInPolyTime (fun a => (f a).invGap) enc encUnary)
    (h5 : ComputableInPolyTime (fun a => (f a).normCap) enc encUnary) :
    ComputableInPolyTime f enc (encOneDLocalHamInst 12) :=
  (h1.prod (h2.prod (h3.prod (h4.prod h5)))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mkOneDPGLHInst {α : Type} {enc : α ↪ List Bool}
    {f : α → OneDPGLHInst 12}
    (h1 : ComputableInPolyTime (fun a => (f a).ham) enc (encOneDLocalHamInst 12))
    (h2 : ComputableInPolyTime (fun a => (f a).delta) enc encRat) :
    ComputableInPolyTime f enc (encOneDPGLHInst 12) :=
  (h1.prod h2).of_enc_eq fun _ => rfl

private def mkAgikHamInst (p : AgikParams) : OneDLocalHamInst 12 :=
  { terms := (List.range (p.1.1.1.2 + p.1.1.1.1 + 1)).map
      (agikBondTerm p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
    a := (1 : ℚ) / (((3 * (p.1.1.1.2 * (2 * p.1.1.1.1 + 3)) : ℕ) : ℚ))
    b := (11 : ℚ) / (((24 * (p.1.1.1.2 * (2 * p.1.1.1.1 + 3)) : ℕ) : ℚ))
    invGap := 24 * p.1.2 * (p.1.1.1.2 * (2 * p.1.1.1.1 + 3))
    normCap := agikNormCap p.1.1.1.1 p.1.1.1.2 p.1.2 }

private theorem computableInPolyTime_agikRangeAux :
    ComputableInPolyTime (fun q : ℕ × ℕ => List.range (q.2 + q.1 + 1))
      (encPair encUnary encUnary) (encList encUnary) := by fun_prop

private theorem computableInPolyTime_agikLAux :
    ComputableInPolyTime (fun q : ℕ × ℕ => q.2 * (2 * q.1 + 3))
      (encPair encUnary encUnary) encUnary := by fun_prop

private theorem computableInPolyTime_agik3LAux :
    ComputableInPolyTime (fun L : ℕ => 3 * L) encUnary encUnary := by fun_prop

private theorem computableInPolyTime_agik24LAux :
    ComputableInPolyTime (fun L : ℕ => 24 * L) encUnary encUnary := by fun_prop

private theorem computableInPolyTime_agikInvAux :
    ComputableInPolyTime (fun q : ℕ × ℕ => 24 * q.1 * q.2)
      (encPair encUnary encUnary) encUnary := by fun_prop

private theorem computableInPolyTime_agik2PLAux :
    ComputableInPolyTime (fun q : ℕ × ℕ => 2 * q.1 * q.2)
      (encPair encUnary encUnary) encUnary := by fun_prop

private theorem computableInPolyTime_agikParams_NS :
    ComputableInPolyTime (fun p : AgikParams => p.1.1.1) encAgikParams
      (encPair encUnary encUnary) :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))

private theorem computableInPolyTime_agikParams_P :
    ComputableInPolyTime (fun p : AgikParams => p.1.2) encAgikParams encUnary :=
  (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)

private theorem computableInPolyTime_mkAgikHamInst_terms :
    ComputableInPolyTime (fun p : AgikParams => (mkAgikHamInst p).terms)
      encAgikParams (encList (encTwoSiteTerm 12)) := by
  have hrange := computableInPolyTime_agikRangeAux.comp computableInPolyTime_agikParams_NS
  exact (ComputableInPolyTime.mapWith computableInPolyTime_agikBondTerm
    ComputableInPolyTime.id' hrange).of_enc_eq fun p =>
      congrArg (encList (encTwoSiteTerm 12))
        (by dsimp only [Function.comp_apply, id_eq, mkAgikHamInst])

private theorem computableInPolyTime_mkAgikHamInst_a :
    ComputableInPolyTime (fun p : AgikParams => (mkAgikHamInst p).a) encAgikParams encRat := by
  have hL := computableInPolyTime_agikLAux.comp computableInPolyTime_agikParams_NS
  have ha_aux : ComputableInPolyTime (fun L : ℕ => (1 : ℚ) / (((3 * L : ℕ) : ℚ)))
      encUnary encRat :=
    (ComputableInPolyTime.rat_divInt' (ComputableInPolyTime.const (1 : ℤ))
      (ComputableInPolyTime.intBin_natCast_unary.comp
        computableInPolyTime_agik3LAux)).of_enc_eq fun L =>
          congrArg encRat (by simp [Rat.divInt_eq_div])
  exact (ha_aux.comp hL).of_enc_eq fun _ =>
    congrArg encRat (congrArg (fun n : ℕ => (1 : ℚ) / (n : ℚ)) rfl)

private theorem computableInPolyTime_mkAgikHamInst_b :
    ComputableInPolyTime (fun p : AgikParams => (mkAgikHamInst p).b) encAgikParams encRat := by
  have hL := computableInPolyTime_agikLAux.comp computableInPolyTime_agikParams_NS
  have hb_aux : ComputableInPolyTime (fun L : ℕ => (11 : ℚ) / (((24 * L : ℕ) : ℚ)))
      encUnary encRat :=
    (ComputableInPolyTime.rat_divInt' (ComputableInPolyTime.const (11 : ℤ))
      (ComputableInPolyTime.intBin_natCast_unary.comp
        computableInPolyTime_agik24LAux)).of_enc_eq fun L =>
          congrArg encRat (by simp [Rat.divInt_eq_div])
  exact (hb_aux.comp hL).of_enc_eq fun _ =>
    congrArg encRat (congrArg (fun n : ℕ => (11 : ℚ) / (n : ℚ)) rfl)

private theorem computableInPolyTime_mkAgikHamInst_invGap :
    ComputableInPolyTime (fun p : AgikParams => (mkAgikHamInst p).invGap)
      encAgikParams encUnary := by
  have hL := computableInPolyTime_agikLAux.comp computableInPolyTime_agikParams_NS
  exact (computableInPolyTime_agikInvAux.comp
    (computableInPolyTime_agikParams_P.prod hL)).of_enc_eq fun p =>
      congrArg encUnary (by dsimp only [Function.comp_apply, mkAgikHamInst])

private theorem computableInPolyTime_mkAgikHamInst_normCap :
    ComputableInPolyTime (fun p : AgikParams => (mkAgikHamInst p).normCap)
      encAgikParams encUnary :=
  (computableInPolyTime_agikNormCap.comp
    (computableInPolyTime_agikParams_NS.prod computableInPolyTime_agikParams_P)).of_enc_eq
      fun p => congrArg encUnary (by dsimp only [Function.comp_apply, mkAgikHamInst])

private theorem computableInPolyTime_mkAgikHamInst :
    ComputableInPolyTime mkAgikHamInst encAgikParams (encOneDLocalHamInst 12) :=
  computableInPolyTime_mkOneDLocalHamInst
    computableInPolyTime_mkAgikHamInst_terms
    computableInPolyTime_mkAgikHamInst_a
    computableInPolyTime_mkAgikHamInst_b
    computableInPolyTime_mkAgikHamInst_invGap
    computableInPolyTime_mkAgikHamInst_normCap

private theorem computableInPolyTime_agikParams {α : Type} {enc : α ↪ List Bool}
    (V : UniformPhaseVerifierFamily) (P : α → ℕ)
    (hP : ComputableInPolyTime P enc encUnary) :
    ComputableInPolyTime
      (fun a =>
        let N := max 2 (V.width (enc a).length)
        let ops := compilePhaseCodes N (V.gates (enc a).length)
        let w0 := schedWire0 N ops
        let bd := schedBonds N ops
        ((((N, w0.length), V.witnessLength (enc a).length), P a), (enc a, (w0, bd))))
      enc encAgikParams := by
  have hlen : ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary :=
    ComputableInPolyTime.encoding_length enc
  have hx : ComputableInPolyTime enc enc encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hw : ComputableInPolyTime (fun a : α => V.width (enc a).length) enc encUnary :=
    V.computableInPolyTime_width.comp hlen
  have hl : ComputableInPolyTime (fun a : α => V.witnessLength (enc a).length) enc encUnary :=
    V.computableInPolyTime_witnessLength.comp hlen
  have hgs : ComputableInPolyTime (fun a : α => V.gates (enc a).length)
      enc (encList encPhaseGateCode) :=
    V.computableInPolyTime_gates.comp hlen
  have hN : ComputableInPolyTime (fun a : α => max 2 (V.width (enc a).length)) enc encUnary := by
    fun_prop
  have hops := computableInPolyTime_compilePhaseCodes.comp (hN.prod hgs)
  have hw0 := computableInPolyTime_schedWire0.comp (hN.prod hops)
  have hbd := computableInPolyTime_schedBonds.comp (hN.prod hops)
  have hS := (ComputableInPolyTime.length_list encGate1Op).comp hw0
  exact ((((hN.prod hS).prod hl).prod hP).prod (hx.prod (hw0.prod hbd)))

/-- **Polynomial-time computability of `agikHamInst V (P x) x`** for any unary polytime scale
function `P : α → ℕ`. -/
theorem computableInPolyTime_agikHamInst {α : Type} {enc : α ↪ List Bool}
    (V : UniformPhaseVerifierFamily) (P : α → ℕ)
    (hP : ComputableInPolyTime P enc encUnary) :
    ComputableInPolyTime (fun a => agikHamInst V (P a) (enc a)) enc (encOneDLocalHamInst 12) :=
  (computableInPolyTime_mkAgikHamInst.comp (computableInPolyTime_agikParams V P hP)).of_enc_eq
    fun a => congrArg (encOneDLocalHamInst 12) (by unfold agikHamInst mkAgikHamInst; rfl)

/-- **Polynomial-time computability of `agikPGLHInst V (P x) x`** for any unary polytime scale
function `P : α → ℕ`. -/
theorem computableInPolyTime_agikPGLHInst {α : Type} {enc : α ↪ List Bool}
    (V : UniformPhaseVerifierFamily) (P : α → ℕ)
    (hP : ComputableInPolyTime P enc encUnary) :
    ComputableInPolyTime (fun a => agikPGLHInst V (P a) (enc a)) enc (encOneDPGLHInst 12) := by
  have hpar := computableInPolyTime_agikParams V P hP
  have hcastZ : ComputableInPolyTime (fun n : ℕ => (n : ℤ)) encUnary encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary
  have hdelta_p : ComputableInPolyTime
      (fun p : AgikParams =>
        (1 : ℚ) / (((2 * p.1.2 * (p.1.1.1.2 * (2 * p.1.1.1.1 + 3)) : ℕ) : ℚ)))
      encAgikParams encRat := by
    have h1 : ComputableInPolyTime (fun p : AgikParams => p.1) encAgikParams
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) :=
      ComputableInPolyTime.fst _ _
    have hP : ComputableInPolyTime (fun p : AgikParams => p.1.2) encAgikParams encUnary :=
      (ComputableInPolyTime.snd _ _).comp h1
    have hNS : ComputableInPolyTime (fun p : AgikParams => p.1.1.1) encAgikParams
        (encPair encUnary encUnary) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp h1)
    have hdelta_aux : ComputableInPolyTime
        (fun q : ℕ × ℕ => (1 : ℚ) / (((2 * q.1 * q.2 : ℕ) : ℚ)))
        (encPair encUnary encUnary) encRat :=
      (ComputableInPolyTime.rat_divInt' (ComputableInPolyTime.const (1 : ℤ))
        (hcastZ.comp computableInPolyTime_agik2PLAux)).of_enc_eq fun q =>
          congrArg encRat (by simp [Rat.divInt_eq_div])
    exact (hdelta_aux.comp (hP.prod (computableInPolyTime_agikLAux.comp hNS))).of_enc_eq fun _ =>
      congrArg encRat (congrArg (fun n : ℕ => (1 : ℚ) / (n : ℚ)) rfl)
  have hdelta : ComputableInPolyTime (fun a => (agikPGLHInst V (P a) (enc a)).delta) enc encRat :=
    (hdelta_p.comp hpar).of_enc_eq fun a =>
      congrArg encRat (by unfold agikPGLHInst; rfl)
  exact computableInPolyTime_mkOneDPGLHInst (computableInPolyTime_agikHamInst V P hP) hdelta

end ReductionInstances

end Papers.arxiv_0810_4840
