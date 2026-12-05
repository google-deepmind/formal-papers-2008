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

public import Papers.arxiv_0810_4840.MarriottWatrous

import CslibFrontier.Computability.Circuit.Quantum.Counter
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_0810_4840.QCMABase
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Quarter-Base / Three-Quarter Marriott–Watrous Spectral Mixture

Constructs `mwMixVerifier V m τ`, which augments `marriottWatrousVerifier V m τ` with two Hadamard
coins mixing the first alternating-projection outcome `r 0` (probability `1/4`) with the amplified
Marriott–Watrous threshold decision (probability `3/4`). This simultaneously amplifies completeness
and soundness while preserving a linear lower bound `(1/4) (λ₁ - λ₂)` on the spectral gap across
all inputs (both YES and NO), as needed for `OneDPGLH ∈ PromisePGQMA`.

## Main definitions

- `mwMixVerifier`: the quarter-base / three-quarter Marriott–Watrous mixture verifier.

## Main results

- `acceptOp_mwMixVerifier`: exact operator identity
  `(mwMixVerifier V m τ).acceptOp x = (1/4) • V.acceptOp x + (3/4) • MW(V).acceptOp x`.
- `eigenvalues_mwMixVerifier`: exact monotone spectral transformation
  `p ↦ (1/4) * p + (3/4) * binomTail (m |x|) (τ |x|) p`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators

section MarriottWatrousMix

/-- Classical postprocessing for `mwMixVerifier`: mixes the first alternating-projection outcome
`r 0` (on wire `mwRecBase n w`, probability `1/4`) with the Marriott–Watrous threshold output
(on wire `0`, probability `3/4`) using two Hadamard coins on wires `W` and `W + 1`. -/
@[expose] def mwMixTailCodes (n w W : ℕ) : List GateCode :=
  [(false, W, []),
   (false, W + 1, []),
   (false, W + 2, [W, W + 1]),
   (false, W, []),
   (false, W + 1, []),
   (false, W + 3, [W + 2, mwRecBase n w]),
   (false, W + 2, []),
   (false, W + 3, [W + 2, 0]),
   (false, W + 2, [])] ++
  GateCode.swapCodes (W + 3)

/-- Gate list of `mwMixVerifier`. -/
@[expose] def mwMixCodes (n l w M T : ℕ) (gs : List PhaseGateCode) : List PhaseGateCode :=
  let W := mwTotalWidth n l w M T
  mwCodes n l w M T gs ++
  [(false, (true, W, [])), (false, (true, W + 1, []))] ++
  (mwMixTailCodes n w W).map fun g => (false, g)

private theorem isClassical_mwMixTailCodes {n l w M T : ℕ} (hw : 0 < w) :
    GateCode.IsClassical (mwTotalWidth n l w M T + 4)
      (mwMixTailCodes n w (mwTotalWidth n l w M T)) := by
  set W := mwTotalWidth n l w M T
  have hrec : 0 < mwRecBase n w ∧ mwRecBase n w < W := by
    simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq, mwRecBase_eq]; omega
  unfold mwMixTailCodes
  refine GateCode.IsClassical.append.mpr ⟨?_, GateCode.isClassical_swapCodes (by omega) (by omega)⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨rfl, by simp, ?_, ?_⟩ <;>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega

private theorem readBit_classicalRun_mwPostCodes_rec0 {n l w M T : ℕ} (hw : 0 < w)
    (Z : Fin (mwTotalWidth n l w M T) → Bool) :
    readBit (GateCode.classicalRun (mwPostCodes n l w M T) Z) (mwRecBase n w) =
      readBit Z (mwRecBase n w) := by
  refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) Z
  have hord : 0 < mwRecBase n w ∧ mwRecBase n w < mwAgrBase n l w M := by
    simp only [mwAgrBase_eq, mwScrBase_eq, mwRecBase_eq]; omega
  rcases target_mem_mwPostCodes hg with h0 | hge <;> (change g.target ≠ mwRecBase n w; omega)

private theorem readBit_classicalRun_mwMixTailCodes {n w W : ℕ} (hw : 0 < w)
    (hrecW : mwRecBase n w < W) (Z : Fin (W + 4) → Bool)
    (h2 : readBit Z (W + 2) = false) (h3 : readBit Z (W + 3) = false) :
    readBit (GateCode.classicalRun (mwMixTailCodes n w W) Z) 0 =
      if !readBit Z W && !readBit Z (W + 1) then readBit Z (mwRecBase n w)
      else readBit Z 0 := by
  have hrec0 : 0 < mwRecBase n w := by rw [mwRecBase_eq]; omega
  have hstep (X : Fin (W + 4) → Bool) (t : ℕ) (cs : List ℕ) (ht : t < W + 4) (q : ℕ) :
      readBit (GateCode.classicalStep (false, t, cs) X) q =
        if q = t then readBit X t ^^ cs.all (readBit X) else readBit X q := by
    rw [GateCode.readBit_classicalStep]
    by_cases hq : q = t
    · subst hq; simp [ht]
    · simp [hq]
  unfold mwMixTailCodes
  rw [GateCode.classicalRun_append, GateCode.readBit_classicalRun_swapCodes (by omega) (by omega)]
  set Z1 := GateCode.classicalStep (false, W, []) Z
  set Z2 := GateCode.classicalStep (false, W + 1, []) Z1
  set Z3 := GateCode.classicalStep (false, W + 2, [W, W + 1]) Z2
  set Z4 := GateCode.classicalStep (false, W, []) Z3
  set Z5 := GateCode.classicalStep (false, W + 1, []) Z4
  set Z6 := GateCode.classicalStep (false, W + 3, [W + 2, mwRecBase n w]) Z5
  set Z7 := GateCode.classicalStep (false, W + 2, []) Z6
  set Z8 := GateCode.classicalStep (false, W + 3, [W + 2, 0]) Z7
  set Z9 := GateCode.classicalStep (false, W + 2, []) Z8
  change readBit Z9 (W + 3) = _
  have hZ1 (q : ℕ) : readBit Z1 q = if q = W then !readBit Z W else readBit Z q := by
    simpa [Z1] using hstep Z W [] (by omega) q
  have hZ2 (q : ℕ) : readBit Z2 q = if q = W + 1 then !readBit Z1 (W + 1) else readBit Z1 q := by
    simpa [Z2] using hstep Z1 (W + 1) [] (by omega) q
  have hZ3 (q : ℕ) : readBit Z3 q =
      if q = W + 2 then readBit Z2 (W + 2) ^^ (readBit Z2 W && readBit Z2 (W + 1))
      else readBit Z2 q := by
    simpa [Z3] using hstep Z2 (W + 2) [W, W + 1] (by omega) q
  have hZ4 (q : ℕ) : readBit Z4 q = if q = W then !readBit Z3 W else readBit Z3 q := by
    simpa [Z4] using hstep Z3 W [] (by omega) q
  have hZ5 (q : ℕ) : readBit Z5 q = if q = W + 1 then !readBit Z4 (W + 1) else readBit Z4 q := by
    simpa [Z5] using hstep Z4 (W + 1) [] (by omega) q
  have hZ6 (q : ℕ) : readBit Z6 q =
      if q = W + 3 then readBit Z5 (W + 3) ^^ (readBit Z5 (W + 2) && readBit Z5 (mwRecBase n w))
      else readBit Z5 q := by
    simpa [Z6] using hstep Z5 (W + 3) [W + 2, mwRecBase n w] (by omega) q
  have hZ7 (q : ℕ) : readBit Z7 q = if q = W + 2 then !readBit Z6 (W + 2) else readBit Z6 q := by
    simpa [Z7] using hstep Z6 (W + 2) [] (by omega) q
  have hZ8 (q : ℕ) : readBit Z8 q =
      if q = W + 3 then readBit Z7 (W + 3) ^^ (readBit Z7 (W + 2) && readBit Z7 0)
      else readBit Z7 q := by
    simpa [Z8] using hstep Z7 (W + 3) [W + 2, 0] (by omega) q
  have hZ9 (q : ℕ) : readBit Z9 q = if q = W + 2 then !readBit Z8 (W + 2) else readBit Z8 q := by
    simpa [Z9] using hstep Z8 (W + 2) [] (by omega) q
  have hZ2_W : readBit Z2 W = !readBit Z W := by
    rw [hZ2, ite_eq_right (by omega), hZ1, ite_eq_left rfl]
  have hZ2_W1 : readBit Z2 (W + 1) = !readBit Z (W + 1) := by
    rw [hZ2, ite_eq_left rfl, hZ1, ite_eq_right (by omega)]
  have hZ5_W2 : readBit Z5 (W + 2) = (!readBit Z W && !readBit Z (W + 1)) := by
    rw [hZ5, ite_eq_right (by omega), hZ4, ite_eq_right (by omega), hZ3, ite_eq_left rfl,
      hZ2, ite_eq_right (by omega), hZ1, ite_eq_right (by omega), h2, hZ2_W, hZ2_W1,
      Bool.false_xor]
  have hZ5_W3 : readBit Z5 (W + 3) = false := by
    rw [hZ5, ite_eq_right (by omega), hZ4, ite_eq_right (by omega), hZ3, ite_eq_right (by omega),
      hZ2, ite_eq_right (by omega), hZ1, ite_eq_right (by omega), h3]
  have hZ5_rec : readBit Z5 (mwRecBase n w) = readBit Z (mwRecBase n w) := by
    rw [hZ5, ite_eq_right (by omega), hZ4, ite_eq_right (by omega), hZ3, ite_eq_right (by omega),
      hZ2, ite_eq_right (by omega), hZ1, ite_eq_right (by omega)]
  have hZ7_0 : readBit Z7 0 = readBit Z 0 := by
    rw [hZ7, ite_eq_right (by omega), hZ6, ite_eq_right (by omega), hZ5, ite_eq_right (by omega),
      hZ4, ite_eq_right (by omega), hZ3, ite_eq_right (by omega), hZ2, ite_eq_right (by omega),
      hZ1, ite_eq_right (by omega)]
  rw [hZ9, ite_eq_right (by omega), hZ8, ite_eq_left rfl, hZ7, ite_eq_right (by omega),
    hZ7, ite_eq_left rfl, hZ6, ite_eq_left rfl, hZ6, ite_eq_right (by omega),
    hZ5_W2, hZ5_W3, hZ5_rec, hZ7_0]
  cases readBit Z W <;> cases readBit Z (W + 1) <;> cases readBit Z (mwRecBase n w) <;>
    cases readBit Z 0 <;> rfl

/-- Quarter-base / three-quarter Marriott–Watrous mixture verifier `mwMixVerifier V m τ`: preserves
witness length and eigenbasis of `V.acceptOp x`, transforming each eigenvalue `p` to
`(1/4) * p + (3/4) * binomTail (m |x|) (τ |x|) p` (for `1 ≤ m |x|`). -/
@[expose] def mwMixVerifier (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) : UniformPhaseVerifierFamily where
  width n := mwTotalWidth n (V.witnessLength n) (V.width n) (m n) (τ n) + 4
  gates n := mwMixCodes n (V.witnessLength n) (V.width n) (m n) (τ n) (V.gates n)
  witnessLength := V.witnessLength
  computableInPolyTime_width := by
    have hW : ComputableInPolyTime
        (fun n => mwTotalWidth n (V.witnessLength n) (V.width n) (m n) (τ n))
        encUnary encUnary :=
      (marriottWatrousVerifier V m τ hm hτ).computableInPolyTime_width
    exact ComputableInPolyTime.unary_add.comp (hW.prod (ComputableInPolyTime.const 4))
  computableInPolyTime_gates := by
    have hmw : ComputableInPolyTime
        (fun n => mwCodes n (V.witnessLength n) (V.width n) (m n) (τ n) (V.gates n))
        encUnary (encList encPhaseGateCode) :=
      (marriottWatrousVerifier V m τ hm hτ).computableInPolyTime_gates
    have hW : ComputableInPolyTime
        (fun n => mwTotalWidth n (V.witnessLength n) (V.width n) (m n) (τ n))
        encUnary encUnary :=
      (marriottWatrousVerifier V m τ hm hτ).computableInPolyTime_width
    have hw := V.computableInPolyTime_width
    have hH1 : ComputableInPolyTime
        (fun n => ((false, (true, mwTotalWidth n (V.witnessLength n) (V.width n) (m n) (τ n),
          [])) : PhaseGateCode)) encUnary encPhaseGateCode :=
      (ComputableInPolyTime.const false).prod
        ((ComputableInPolyTime.const true).prod (hW.prod (ComputableInPolyTime.const [])))
    have hH2 : ComputableInPolyTime
        (fun n => ((false, (true, mwTotalWidth n (V.witnessLength n) (V.width n) (m n) (τ n) + 1,
          [])) : PhaseGateCode)) encUnary encPhaseGateCode :=
      (ComputableInPolyTime.const false).prod
        ((ComputableInPolyTime.const true).prod
          ((ComputableInPolyTime.unary_succ.comp hW).prod (ComputableInPolyTime.const [])))
    have hH := ComputableInPolyTime.cons' hH1
      (ComputableInPolyTime.cons' hH2 (ComputableInPolyTime.const []))
    have htail_fn : ComputableInPolyTime
        (fun p : ℕ × ℕ × ℕ => (mwMixTailCodes p.1 p.2.1 p.2.2).map fun g => (false, g))
        (encPair encUnary (encPair encUnary encUnary)) (encList encPhaseGateCode) := by
      simp only [mwMixTailCodes, mwRecBase_eq, GateCode.swapCodes, GateCode.swapWireCodes]
      fun_prop
    have htail := htail_fn.comp (ComputableInPolyTime.id'.prod (hw.prod hW))
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hmw hH) htail
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  le_width n := by
    have := (marriottWatrousVerifier V m τ hm hτ).le_width n
    rw [width_marriottWatrousVerifier] at this; omega
  width_pos n := by omega
  add_witnessLength_le n := by
    have := (marriottWatrousVerifier V m τ hm hτ).add_witnessLength_le n
    rw [width_marriottWatrousVerifier, witnessLength_marriottWatrousVerifier] at this; omega
  wellFormed n c hc := by
    unfold mwMixCodes at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · have hwf := wellFormed_mwCodes (V.width_pos n) (V.add_witnessLength_le n)
          (V.wellFormed n) c hc
        let e : Fin (mwTotalWidth n (V.witnessLength n) (V.width n) (m n) (τ n)) ↪
            Fin (mwTotalWidth n (V.witnessLength n) (V.width n) (m n) (τ n) + 4) :=
          Fin.castLEEmb (by omega)
        have hrel : c.relabel id = c := by rcases c with ⟨b, k, t, cs⟩; simp [PhaseGateCode.relabel]
        rw [← hrel, ← PhaseGateCode.isSome_toPlacedGate?_iff,
          PhaseGateCode.toPlacedGate?_relabel e id (fun _ => rfl) hwf]
        simp [PhaseGateCode.isSome_toPlacedGate?_iff.mpr hwf]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact ⟨by omega, rfl⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      exact (isClassical_mwMixTailCodes (V.width_pos n) g hg).2

theorem witnessLength_mwMixVerifier (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) (n : ℕ) :
    (mwMixVerifier V m τ hm hτ).witnessLength n = V.witnessLength n := by
  unfold mwMixVerifier; rfl

private theorem sum_norm_sq_altProjOp_first_true {l w : ℕ} (E : Qubits l →ₗᵢ[ℂ] Qubits w)
    (P₁ : Qubits w →ₗ[ℂ] Qubits w) (hP₁_symm : P₁.IsSymmetric) (hP₁_idem : P₁ ∘ₗ P₁ = P₁)
    (v : Qubits w) :
    ∀ (k : ℕ) (hk : 0 < k),
      ∑ r : Fin k → Bool with r ⟨0, hk⟩ = true, ‖altProjOp E P₁ k r v‖ ^ 2 = ‖P₁ v‖ ^ 2 := by
  have hproj_pyth : ∀ (P : Qubits w →ₗ[ℂ] Qubits w), P.IsSymmetric → P ∘ₗ P = P →
      ∀ u : Qubits w, ‖P u‖ ^ 2 + ‖(1 - P) u‖ ^ 2 = ‖u‖ ^ 2 := fun P hPs hPi u => by
    have hperp : inner ℂ (P u) ((1 - P) u) = 0 := by
      rw [hPs, LinearMap.sub_apply, one_apply_eq_self, map_sub,
        show P (P u) = P u from LinearMap.congr_fun hPi u, sub_self, inner_zero_right]
    have hsum : P u + (1 - P) u = u := by simp
    have hnorm := norm_add_sq (𝕜 := ℂ) (P u) ((1 - P) u)
    rw [hsum, hperp, RCLike.zero_re] at hnorm
    linarith
  have hP0_symm : (E.toLinearMap ∘ₗ E.toLinearMap.adjoint).IsSymmetric := by
    intro a b
    change inner ℂ (E.toLinearMap (E.toLinearMap.adjoint a)) b =
      inner ℂ a (E.toLinearMap (E.toLinearMap.adjoint b))
    rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
  have hP0_idem : (E.toLinearMap ∘ₗ E.toLinearMap.adjoint) ∘ₗ
      (E.toLinearMap ∘ₗ E.toLinearMap.adjoint) = E.toLinearMap ∘ₗ E.toLinearMap.adjoint := by
    apply LinearMap.ext; intro u
    change E (E.toLinearMap.adjoint (E (E.toLinearMap.adjoint u))) = E (E.toLinearMap.adjoint u)
    have hEE : E.toLinearMap.adjoint ∘ₗ E.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro a; apply ext_inner_left ℂ; intro b
      change inner ℂ b (E.toLinearMap.adjoint (E a)) = inner ℂ b a
      rw [LinearMap.adjoint_inner_right]; exact E.inner_map_map b a
    rw [show E.toLinearMap.adjoint (E (E.toLinearMap.adjoint u)) = E.toLinearMap.adjoint u from
      LinearMap.congr_fun hEE (E.toLinearMap.adjoint u)]
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [Finset.sum_eq_single (fun _ : Fin 1 => true)]
      · simp [altProjOp_succ, altProjOp_zero, altStepOp_of_even]
      · intro r hr hne
        have hr0 : r ⟨0, by omega⟩ = true := (Finset.mem_filter.mp hr).2
        exact (hne (funext fun i => by rw [Fin.eq_zero i]; exact hr0)).elim
      · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      let eSnoc : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
        { toFun := fun r => (Fin.init r, r (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun r => Fin.snoc_init_self r
          right_inv := fun p => by ext <;> simp }
      rw [Finset.sum_filter, Fintype.sum_equiv eSnoc _
        (fun p : (Fin k → Bool) × Bool =>
          if p.1 ⟨0, hkpos⟩ = true then
            ‖altStepOp E P₁ k p.2 (altProjOp E P₁ k p.1 v)‖ ^ 2 else 0)
        (fun r => by
          have hr : Fin.snoc (Fin.init r) (r (Fin.last k)) = r := Fin.snoc_init_self r
          have h0 : r ⟨0, hk⟩ = Fin.init r ⟨0, hkpos⟩ := rfl
          simp only [eSnoc, Equiv.coe_fn_mk, h0]
          split_ifs with h
          · change ‖altProjOp E P₁ (k + 1) r v‖ ^ 2 = _
            conv_lhs => rw [← hr, altProjOp_succ, LinearMap.comp_apply]
            simp
          · rfl)]
      rw [Fintype.sum_prod_type]
      dsimp only
      have hpair (r' : Fin k → Bool) :
          ∑ b : Bool, ‖altStepOp E P₁ k b (altProjOp E P₁ k r' v)‖ ^ 2 =
            ‖altProjOp E P₁ k r' v‖ ^ 2 := by
        rw [Fintype.sum_bool]
        by_cases hp : k % 2 = 0
        · rw [altStepOp_of_even E P₁ hp, altStepOp_of_even E P₁ hp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hproj_pyth P₁ hP₁_symm hP₁_idem _
        · rw [altStepOp_of_odd E P₁ hp, altStepOp_of_odd E P₁ hp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hproj_pyth _ hP0_symm hP0_idem _
      have hstep : (∑ x : Fin k → Bool, ∑ b : Bool,
            if x ⟨0, hkpos⟩ = true then ‖altStepOp E P₁ k b (altProjOp E P₁ k x v)‖ ^ 2 else 0) =
          ∑ x : Fin k → Bool,
            if x ⟨0, hkpos⟩ = true then ‖altProjOp E P₁ k x v‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun r' _ => ?_
        by_cases h0 : r' ⟨0, hkpos⟩ = true
        · simp only [h0, ↓reduceIte]; exact hpair r'
        · simp [h0]
      rw [hstep, ← Finset.sum_filter]
      exact ih hkpos

/-- **Exact acceptance probability of `mwMixVerifier`**: when `0 < m x.length`,
`(mwMixVerifier V m τ).acceptProb x χ =
  (1/4) * V.acceptProb x χ + (3/4) * (marriottWatrousVerifier V m τ).acceptProb x χ`. -/
theorem acceptProb_mwMixVerifier (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) (x : List Bool) (hm_pos : 0 < m x.length)
    (χ : Qubits (V.witnessLength x.length)) :
    (mwMixVerifier V m τ hm hτ).acceptProb x χ =
      (1 / 4 : ℝ) * V.acceptProb x χ +
      (3 / 4 : ℝ) * (marriottWatrousVerifier V m τ hm hτ).acceptProb x χ := by
  let n := x.length
  let l := V.witnessLength n
  let w := V.width n
  let M := m n
  let T := τ n
  let W := mwTotalWidth n l w M T
  let hnl := V.add_witnessLength_le n
  let mw := marriottWatrousVerifier V m τ hm hτ
  let mix := mwMixVerifier V m τ hm hτ
  let E : Qubits l →ₗᵢ[ℂ] Qubits w := embedState (V.witnessQubits n) (inputState w x)
  let U : Qubits w ≃ₗᵢ[ℂ] Qubits w := Circuit.eval (Circuit.ofPhaseCodes w (V.gates n))
  let Proj₁ : Qubits w →ₗ[ℂ] Qubits w :=
    (restrictOutcomes (accepting w)).adjoint ∘ₗ restrictOutcomes (accepting w)
  let P₁ : Qubits w →ₗ[ℂ] Qubits w := U.symm.toLinearMap ∘ₗ Proj₁ ∘ₗ U.toLinearMap
  have hP₁_symm : P₁.IsSymmetric := by
    intro u v
    have hProj₁_symm : Proj₁.IsSymmetric := (LinearMap.isPositive_adjoint_comp_self _).isSymmetric
    have h1 : inner ℂ (P₁ u) v = inner ℂ (Proj₁ (U u)) (U v) := by
      change inner ℂ (U.symm (Proj₁ (U u))) v = _; rw [← U.inner_map_map]; simp
    have h2 : inner ℂ u (P₁ v) = inner ℂ (U u) (Proj₁ (U v)) := by
      change inner ℂ u (U.symm (Proj₁ (U v))) = _; rw [← U.inner_map_map]; simp
    rw [h1, h2, hProj₁_symm]
  have hP₁_idem : P₁ ∘ₗ P₁ = P₁ := by
    have hProj₁_idem : Proj₁ ∘ₗ Proj₁ = Proj₁ := by
      have h1 : ∀ (u : Qubits w) (z : Fin w → Bool),
          (Proj₁ u).ofLp z = if z ∈ accepting w then u.ofLp z else 0 := fun u z => by
        have hket_in (v : Qubits w) : inner ℂ (ket z) v = v.ofLp z := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single z]
          · simp [ket_apply]
          · intro y _ hy; simp [ket_apply, hy]
          · intro h; exact (h (Finset.mem_univ z)).elim
        rw [← hket_in (Proj₁ u)]
        change inner ℂ (ket z) ((restrictOutcomes (accepting w)).adjoint
          (restrictOutcomes (accepting w) u)) = _
        rw [LinearMap.adjoint_inner_right, inner_restrictOutcomes]
        by_cases hz : z ∈ accepting w
        · rw [Finset.sum_eq_single z]
          · simp [ket_apply, hz]
          · intro y _ hy; simp [ket_apply, hy]
          · intro h; exact (h hz).elim
        · rw [Finset.sum_eq_zero fun y hy => by
            have hyz : y ≠ z := fun h => hz (h ▸ hy); simp [ket_apply, hyz]]
          simp [hz]
      apply LinearMap.ext; intro u; ext z
      rw [LinearMap.comp_apply, h1, h1]; split_ifs <;> rfl
    apply LinearMap.ext; intro u
    change U.symm (Proj₁ (U (U.symm (Proj₁ (U u))))) = U.symm (Proj₁ (U u))
    simp only [LinearIsometryEquiv.apply_symm_apply]
    congr 1; exact LinearMap.congr_fun hProj₁_idem (U u)
  let eW4 : Fin W ↪ Fin (W + 4) := Fin.castLEEmb (by omega)
  let Φ : Qubits W :=
    Circuit.eval (Circuit.ofPhaseCodes W (mw.gates n))
      (embedState (mw.witnessQubits n) (inputState W x) χ)
  have hW_nl : n + l ≤ W := by
    have := mw.add_witnessLength_le n
    rw [width_marriottWatrousVerifier, witnessLength_marriottWatrousVerifier] at this
    exact this
  have hmw_embed : Circuit.eval (Circuit.ofPhaseCodes (W + 4) (mw.gates n))
      (embedState (blockEmb n (by omega : n + l ≤ W + 4))
        (inputState (W + 4) x) χ) =
      embedState eW4 (fun _ => false) Φ := by
    have hrel : (mw.gates n).map (PhaseGateCode.relabel id) = mw.gates n :=
      List.map_id'' (fun c => by rcases c with ⟨b, k, t, cs⟩; simp [PhaseGateCode.relabel])
        (mw.gates n)
    have hof : Circuit.ofPhaseCodes (W + 4) (mw.gates n) =
        (Circuit.ofPhaseCodes W (mw.gates n)).mapWires eW4 := by
      conv_lhs => rw [← hrel]
      exact Circuit.ofPhaseCodes_map_relabel eW4 id (fun _ => rfl) (mw.wellFormed n)
    have hinit : embedState (blockEmb n (by omega : n + l ≤ W + 4))
          (inputState (W + 4) x) χ =
        embedState eW4 (fun _ => false)
          (embedState (blockEmb n hW_nl)
            (inputState W x) χ) := by
      conv_lhs => rw [embedState_eq_sum]
      conv_rhs => rw [embedState_eq_sum (e := blockEmb n hW_nl), map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, embedState_ket]
      congr 2
      funext q
      by_cases hqW : q.val < W
      · have hqe : q = eW4 ⟨q.val, hqW⟩ := Fin.ext rfl
        rw [hqe, glue_apply_emb]
        by_cases hqz : n ≤ q.val ∧ q.val < n + l
        · let j : Fin l := ⟨q.val - n, by omega⟩
          have h1 : eW4 ⟨q.val, hqW⟩ = blockEmb n (by omega : n + l ≤ W + 4) j := by
            apply Fin.ext
            simp only [blockEmb_apply_val, eW4, Fin.castLEEmb_apply, Fin.val_castLE, j]; omega
          have h2 : (⟨q.val, hqW⟩ : Fin W) = blockEmb n hW_nl j := by
            apply Fin.ext; simp only [blockEmb_apply_val, j]; omega
          rw [h1, h2, glue_apply_emb, glue_apply_emb]
        · rw [glue_of_not _ z _ (fun j hj => by
                have := congrArg Fin.val hj
                simp only [blockEmb_apply_val, eW4, Fin.castLEEmb_apply, Fin.val_castLE] at this
                omega),
              glue_of_not _ z _ (fun j hj => by
                have := congrArg Fin.val hj; simp only [blockEmb_apply_val] at this; omega),
              ← readBit_fin (inputState (W + 4) x), ← readBit_fin (inputState W x),
              readBit_inputState (by omega),
              readBit_inputState (by omega)]
          rfl
      · rw [glue_of_not eW4 _ _ (fun i hi => by
              have := congrArg Fin.val hi
              simp only [eW4, Fin.castLEEmb_apply, Fin.val_castLE] at this; omega),
            glue_of_not _ z _ (fun j hj => by
              have := congrArg Fin.val hj
              simp only [blockEmb_apply_val] at this; omega),
            ← readBit_fin (inputState (W + 4) x),
            readBit_inputState_of_le (by omega)]
    rw [hof, hinit, Circuit.eval_mapWires_embedState]
    rfl
  let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs2 : ‖s * s‖ ^ 2 = (1 / 4 : ℝ) := by
    have hmul : s * s = ((1 / 2 : ℝ) : ℂ) := by
      simp only [s, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hmul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hH_eval (q : Fin (W + 4)) (z : Fin (W + 4) → Bool) (hz : z q = false) :
      Circuit.eval (Circuit.ofPhaseCodes (W + 4) [(false, (true, q.val, []))]) (ket z) =
        s • ket (Function.update z q false) + s • ket (Function.update z q true) := by
    have hof : Circuit.ofPhaseCodes (W + 4) [(false, (true, q.val, []))] =
        Circuit.ofCodes (W + 4) [(true, q.val, [])] := rfl
    obtain ⟨p, hp⟩ : ∃ p, GateCode.toPlacedGate? (W + 4) (true, q.val, []) = some p :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨q.isLt, rfl⟩)
    rw [hof, Circuit.ofCodes, List.filterMap_cons, hp, List.filterMap_nil, Circuit.eval_cons,
      Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hp q.isLt, Fintype.sum_bool]
    simp only [Fin.eta, hz, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact add_comm _ _
  let pad (b₁ b₂ : Bool) : Fin (W + 4) → Bool :=
    Function.update (Function.update (fun _ => false) ⟨W, by omega⟩ b₁) ⟨W + 1, by omega⟩ b₂
  have hafterH :
      Circuit.eval (Circuit.ofPhaseCodes (W + 4)
        [(false, (true, W, [])), (false, (true, W + 1, []))])
        (embedState eW4 (fun _ => false) Φ) =
      ∑ b₁ : Bool, ∑ b₂ : Bool, (s * s) • embedState eW4 (pad b₁ b₂) Φ := by
    have hsplit : Circuit.ofPhaseCodes (W + 4)
        [(false, (true, W, [])), (false, (true, W + 1, []))] =
      Circuit.ofPhaseCodes (W + 4) [(false, (true, W, []))] ++
      Circuit.ofPhaseCodes (W + 4) [(false, (true, W + 1, []))] :=
      List.filterMap_append (l := [_]) (l' := [_])
    rw [hsplit, Circuit.eval_append, embedState_eq_sum, map_sum, map_sum]
    have hterm (z : Fin W → Bool) :
        Circuit.eval (Circuit.ofPhaseCodes (W + 4) [(false, (true, W + 1, []))])
          (Circuit.eval (Circuit.ofPhaseCodes (W + 4) [(false, (true, W, []))])
            (Φ.ofLp z • ket (glue eW4 z (fun _ => false)))) =
        ∑ b₁ : Bool, ∑ b₂ : Bool,
          (s * s) • (Φ.ofLp z • ket (glue eW4 z (pad b₁ b₂))) := by
      have hzW : glue eW4 z (fun _ => false) ⟨W, by omega⟩ = false :=
        glue_of_not eW4 z _ (fun i hi => by
          have := congrArg Fin.val hi; simp only [eW4, Fin.castLEEmb_apply,
            Fin.val_castLE] at this; omega)
      have hzW1 (b₁ : Bool) :
          Function.update (glue eW4 z (fun _ => false)) ⟨W, by omega⟩ b₁ ⟨W + 1, by omega⟩ =
            false := by
        rw [Function.update_of_ne (by simp [Fin.ext_iff])]
        exact glue_of_not eW4 z _ (fun i hi => by
          have := congrArg Fin.val hi; simp only [eW4, Fin.castLEEmb_apply,
            Fin.val_castLE] at this; omega)
      have hglue_upd (b₁ b₂ : Bool) :
          Function.update (Function.update (glue eW4 z (fun _ => false)) ⟨W, by omega⟩ b₁)
            ⟨W + 1, by omega⟩ b₂ = glue eW4 z (pad b₁ b₂) := by
        funext q
        by_cases hqW : q.val < W
        · have hqe : q = eW4 ⟨q.val, hqW⟩ := Fin.ext rfl
          rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega),
            Function.update_of_ne (by simp [Fin.ext_iff]; omega), hqe, glue_apply_emb,
            glue_apply_emb]
        · rw [glue_of_not eW4 z _ (fun i hi => by
                have := congrArg Fin.val hi; simp only [eW4, Fin.castLEEmb_apply,
                  Fin.val_castLE] at this; omega)]
          dsimp only [pad]
          by_cases hq1 : q = ⟨W + 1, by omega⟩
          · rw [hq1]; simp
          · rw [Function.update_of_ne hq1, Function.update_of_ne hq1]
            by_cases hq0 : q = ⟨W, by omega⟩
            · rw [hq0]; simp
            · rw [Function.update_of_ne hq0, Function.update_of_ne hq0,
                glue_of_not eW4 z _ (fun i hi => by
                  have := congrArg Fin.val hi; simp only [eW4, Fin.castLEEmb_apply,
                    Fin.val_castLE] at this; omega)]
      rw [map_smul, hH_eval ⟨W, by omega⟩ _ hzW, smul_add, map_add, map_smul, map_smul,
        map_smul, map_smul, hH_eval ⟨W + 1, by omega⟩ _ (hzW1 false),
        hH_eval ⟨W + 1, by omega⟩ _ (hzW1 true)]
      simp only [hglue_upd, Fintype.sum_bool, smul_add, smul_smul, mul_comm (Φ.ofLp z), mul_assoc]
      abel
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [embedState_eq_sum, Finset.smul_sum]
  have hcl_tail : GateCode.IsClassical (W + 4) (mwMixTailCodes n w W) :=
    isClassical_mwMixTailCodes (V.width_pos n)
  let σ : Equiv.Perm (Fin (W + 4) → Bool) :=
    { toFun := GateCode.classicalRun (mwMixTailCodes n w W)
      invFun := GateCode.classicalUnrun (mwMixTailCodes n w W)
      left_inv := GateCode.classicalUnrun_classicalRun hcl_tail
      right_inv := GateCode.classicalRun_classicalUnrun hcl_tail }
  have hmix_prob : mix.acceptProb x χ =
      (1 / 4 : ℝ) * (∑ Z : Fin W → Bool,
        if readBit Z (mwRecBase n w) = true then ‖Φ.ofLp Z‖ ^ 2 else 0) +
      (3 / 4 : ℝ) * (∑ Z : Fin W → Bool,
        if readBit Z 0 = true then ‖Φ.ofLp Z‖ ^ 2 else 0) := by
    have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
        Circuit.ofPhaseCodes (W + 4) (gs₁ ++ gs₂) =
          Circuit.ofPhaseCodes (W + 4) gs₁ ++ Circuit.ofPhaseCodes (W + 4) gs₂ :=
      fun gs₁ gs₂ => List.filterMap_append
    change measureProb (Circuit.eval
      (Circuit.ofPhaseCodes (W + 4) (mwMixCodes n l w M T (V.gates n)))
      (embedState (blockEmb n (by omega : n + l ≤ W + 4))
        (inputState (W + 4) x) χ)) (accepting (W + 4)) = _
    unfold mwMixCodes
    rw [hof_app, hof_app, Circuit.eval_append, Circuit.eval_append,
      show mwCodes n l w M T (V.gates n) = mw.gates n from rfl, hmw_embed, hafterH,
      Circuit.ofPhaseCodes_map]
    let Ψ : Qubits (W + 4) :=
      ∑ b₁ : Bool, ∑ b₂ : Bool, (s * s) • embedState eW4 (pad b₁ b₂) Φ
    have hΨ_apply (Y : Fin (W + 4) → Bool) :
        (Circuit.eval (Circuit.ofCodes (W + 4) (mwMixTailCodes n w W)) Ψ).ofLp Y =
          Ψ.ofLp (σ.symm Y) :=
      Circuit.eval_ofCodes_apply hcl_tail Ψ Y
    change ∑ Y ∈ accepting (W + 4),
      ‖(Circuit.eval (Circuit.ofCodes (W + 4) (mwMixTailCodes n w W)) Ψ).ofLp Y‖ ^ 2 = _
    simp_rw [hΨ_apply]
    have hacc_sum : ∑ Y ∈ accepting (W + 4), ‖Ψ.ofLp (σ.symm Y)‖ ^ 2 =
        ∑ Y : Fin (W + 4) → Bool,
          if Y ∈ accepting (W + 4) then ‖Ψ.ofLp (σ.symm Y)‖ ^ 2 else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hacc_sum, Fintype.sum_equiv σ.symm
      (fun Y => if Y ∈ accepting (W + 4) then ‖Ψ.ofLp (σ.symm Y)‖ ^ 2 else 0)
      (fun Z => if σ Z ∈ accepting (W + 4) then ‖Ψ.ofLp Z‖ ^ 2 else 0)
      (fun Y => by simp)]
    have hΨ_val (Z : Fin (W + 4) → Bool) :
        ‖Ψ.ofLp Z‖ ^ 2 =
          if Z ⟨W + 2, by omega⟩ = false ∧ Z ⟨W + 3, by omega⟩ = false then
            (1 / 4 : ℝ) * ‖Φ.ofLp (Z ∘ eW4)‖ ^ 2
          else 0 := by
      simp only [Ψ, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, embedState_apply]
      rw [Finset.sum_eq_single (Z ⟨W, by omega⟩)]
      · rw [Finset.sum_eq_single (Z ⟨W + 1, by omega⟩)]
        · have hAg : AgreeOff eW4 Z (pad (Z ⟨W, by omega⟩) (Z ⟨W + 1, by omega⟩)) ↔
              Z ⟨W + 2, by omega⟩ = false ∧ Z ⟨W + 3, by omega⟩ = false := by
            constructor
            · intro hA
              refine ⟨?_, ?_⟩
              · have := hA ⟨W + 2, by omega⟩ (fun i hi => by
                  have := congrArg Fin.val hi; simp only [eW4, Fin.castLEEmb_apply,
                    Fin.val_castLE] at this; omega)
                simpa [pad] using this
              · have := hA ⟨W + 3, by omega⟩ (fun i hi => by
                  have := congrArg Fin.val hi; simp only [eW4, Fin.castLEEmb_apply,
                    Fin.val_castLE] at this; omega)
                simpa [pad] using this
            · rintro ⟨h2, h3⟩ q hq
              have hqW : W ≤ q.val := by
                by_contra hlt; push Not at hlt
                exact hq ⟨q.val, hlt⟩ (Fin.ext rfl)
              have := q.isLt
              rcases (by omega : q.val = W ∨ q.val = W + 1 ∨ q.val = W + 2 ∨ q.val = W + 3)
                with h | h | h | h
              · rw [show q = ⟨W, by omega⟩ from Fin.ext h]; simp [pad]
              · rw [show q = ⟨W + 1, by omega⟩ from Fin.ext h]; simp [pad]
              · rw [show q = ⟨W + 2, by omega⟩ from Fin.ext h]; simp [pad, h2]
              · rw [show q = ⟨W + 3, by omega⟩ from Fin.ext h]; simp [pad, h3]
          by_cases h23 : Z ⟨W + 2, by omega⟩ = false ∧ Z ⟨W + 3, by omega⟩ = false
          · rw [ite_eq_left (hAg.mpr h23), ite_eq_left h23, norm_mul, mul_pow, hs2]
          · rw [ite_eq_right (mt hAg.mp h23), ite_eq_right h23]; simp
        · intro b₂ _ hb₂
          refine mul_eq_zero_of_right _ (ite_eq_right fun hA => hb₂ ?_)
          have := hA ⟨W + 1, by omega⟩ (fun i hi => by
            have := congrArg Fin.val hi; simp only [eW4, Fin.castLEEmb_apply,
              Fin.val_castLE] at this; omega)
          simpa [pad] using this.symm
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b₁ _ hb₁
        refine Finset.sum_eq_zero fun b₂ _ => mul_eq_zero_of_right _ (ite_eq_right fun hA => hb₁ ?_)
        have := hA ⟨W, by omega⟩ (fun i hi => by
          have := congrArg Fin.val hi; simp only [eW4, Fin.castLEEmb_apply,
            Fin.val_castLE] at this; omega)
        simpa [pad] using this.symm
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hΨ_val]
    have hsplit_Z (Z : Fin (W + 4) → Bool) :
        (if σ Z ∈ accepting (W + 4) then
          if Z ⟨W + 2, by omega⟩ = false ∧ Z ⟨W + 3, by omega⟩ = false then
            (1 / 4 : ℝ) * ‖Φ.ofLp (Z ∘ eW4)‖ ^ 2 else 0
        else 0) =
        ∑ b₁ : Bool, ∑ b₂ : Bool,
          if AgreeOff eW4 Z (pad b₁ b₂) then
            (1 / 4 : ℝ) * (if (if !b₁ && !b₂ then readBit (Z ∘ eW4) (mwRecBase n w)
              else readBit (Z ∘ eW4) 0) = true then ‖Φ.ofLp (Z ∘ eW4)‖ ^ 2 else 0)
          else 0 := by
      have hZ_pad (b₁ b₂ : Bool) : AgreeOff eW4 Z (pad b₁ b₂) ↔
          Z ⟨W, by omega⟩ = b₁ ∧ Z ⟨W + 1, by omega⟩ = b₂ ∧
          Z ⟨W + 2, by omega⟩ = false ∧ Z ⟨W + 3, by omega⟩ = false := by
        constructor
        · intro hA
          have hnot : ∀ (k : ℕ) (hk : W ≤ k) (hlt : k < W + 4),
              Z ⟨k, hlt⟩ = pad b₁ b₂ ⟨k, hlt⟩ := fun k hk hlt =>
            hA ⟨k, hlt⟩ fun i hi => by
              have := congrArg Fin.val hi
              simp only [eW4, Fin.castLEEmb_apply, Fin.val_castLE] at this; omega
          exact ⟨by simpa [pad] using hnot W (by omega) (by omega),
            by simpa [pad] using hnot (W + 1) (by omega) (by omega),
            by simpa [pad] using hnot (W + 2) (by omega) (by omega),
            by simpa [pad] using hnot (W + 3) (by omega) (by omega)⟩
        · rintro ⟨h0, h1, h2, h3⟩ q hq
          have hqW : W ≤ q.val := by
            by_contra hlt; push Not at hlt; exact hq ⟨q.val, hlt⟩ (Fin.ext rfl)
          have := q.isLt
          rcases (by omega : q.val = W ∨ q.val = W + 1 ∨ q.val = W + 2 ∨ q.val = W + 3)
            with h | h | h | h
          · rw [show q = ⟨W, by omega⟩ from Fin.ext h]; simp [pad, h0]
          · rw [show q = ⟨W + 1, by omega⟩ from Fin.ext h]; simp [pad, h1]
          · rw [show q = ⟨W + 2, by omega⟩ from Fin.ext h]; simp [pad, h2]
          · rw [show q = ⟨W + 3, by omega⟩ from Fin.ext h]; simp [pad, h3]
      by_cases h23 : Z ⟨W + 2, by omega⟩ = false ∧ Z ⟨W + 3, by omega⟩ = false
      · rw [Finset.sum_eq_single (Z ⟨W, by omega⟩)]
        · rw [Finset.sum_eq_single (Z ⟨W + 1, by omega⟩)]
          · rw [ite_eq_left h23, ite_eq_left ((hZ_pad _ _).mpr ⟨rfl, rfl, h23.1, h23.2⟩)]
            have hσ_iff : σ Z ∈ accepting (W + 4) ↔
                (if !Z ⟨W, by omega⟩ && !Z ⟨W + 1, by omega⟩ then
                  readBit (Z ∘ eW4) (mwRecBase n w) else readBit (Z ∘ eW4) 0) = true := by
              rw [mem_accepting (by omega), ← readBit_fin (σ Z) ⟨0, by omega⟩]
              change readBit (GateCode.classicalRun (mwMixTailCodes n w W) Z) 0 = true ↔ _
              have hrecW : mwRecBase n w < W := by
                simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
                  mwRecBase_eq]; omega
              rw [readBit_classicalRun_mwMixTailCodes (w := w) (V.width_pos n) hrecW Z
                (by rw [readBit_of_lt _ (by omega)]; exact h23.1)
                (by rw [readBit_of_lt _ (by omega)]; exact h23.2)]
              have h0W : 0 < W := mw.width_pos n
              rw [readBit_of_lt Z (by omega), readBit_of_lt Z (by omega),
                readBit_of_lt Z (by omega), readBit_of_lt Z (by omega),
                readBit_of_lt (Z ∘ eW4) hrecW, readBit_of_lt (Z ∘ eW4) h0W]
              rfl
            rw [if_congr hσ_iff rfl rfl]; split_ifs <;> ring
          · intro b₂ _ hb₂; exact ite_eq_right fun hA => hb₂ ((hZ_pad _ _).mp hA).2.1.symm
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b₁ _ hb₁
          exact Finset.sum_eq_zero fun b₂ _ => ite_eq_right fun hA =>
            hb₁ ((hZ_pad _ _).mp hA).1.symm
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right h23, ite_self]
        symm
        refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ =>
          ite_eq_right fun hA => h23 ⟨((hZ_pad _ _).mp hA).2.2.1, ((hZ_pad _ _).mp hA).2.2.2⟩
    simp_rw [hsplit_Z]
    rw [Finset.sum_comm]
    have hswap : (∑ b₁ : Bool, ∑ Z : Fin (W + 4) → Bool, ∑ b₂ : Bool,
        if AgreeOff eW4 Z (pad b₁ b₂) then
          (1 / 4 : ℝ) * (if (if !b₁ && !b₂ then readBit (Z ∘ eW4) (mwRecBase n w)
            else readBit (Z ∘ eW4) 0) = true then ‖Φ.ofLp (Z ∘ eW4)‖ ^ 2 else 0)
        else 0) =
      ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ z : Fin W → Bool,
        (1 / 4 : ℝ) * (if (if !b₁ && !b₂ then readBit z (mwRecBase n w)
          else readBit z 0) = true then ‖Φ.ofLp z‖ ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      exact sum_agreeOff_comp eW4 (pad b₁ b₂) fun z =>
        (1 / 4 : ℝ) * (if (if !b₁ && !b₂ then readBit z (mwRecBase n w)
          else readBit z 0) = true then ‖Φ.ofLp z‖ ^ 2 else 0)
    rw [hswap]
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum]
    ring
  rw [hmix_prob]
  have hterm2 : (∑ Z : Fin W → Bool, if readBit Z 0 = true then ‖Φ.ofLp Z‖ ^ 2 else 0) =
      mw.acceptProb x χ := by
    have h0W : 0 < W := mw.width_pos n
    change _ = ∑ Z ∈ accepting W, ‖Φ.ofLp Z‖ ^ 2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_accepting h0W,
      readBit_of_lt _ h0W]
  have hterm1 : (∑ Z : Fin W → Bool,
      if readBit Z (mwRecBase n w) = true then ‖Φ.ofLp Z‖ ^ 2 else 0) =
      V.acceptProb x χ := by
    let hcl_post : GateCode.IsClassical W (mwPostCodes n l w M T) :=
      isClassical_mwPostCodes (V.width_pos n)
    let S : Qubits W :=
      ∑ r : Fin M → Bool, mwEmbedWorkRec hnl x le_rfl r (altProjOp E P₁ M r (E χ))
    have hΦ_eq : Φ = Circuit.eval (Circuit.ofCodes W (mwPostCodes n l w M T)) S := by
      have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
          Circuit.ofPhaseCodes W (gs₁ ++ gs₂) =
            Circuit.ofPhaseCodes W gs₁ ++ Circuit.ofPhaseCodes W gs₂ :=
        fun gs₁ gs₂ => List.filterMap_append
      change Circuit.eval (Circuit.ofPhaseCodes W (mwCodes n l w M T (V.gates n)))
        (embedState (blockEmb n _) (inputState W x) χ) = _
      rw [mwCodes_eq_append, hof_app, hof_app, Circuit.eval_append, Circuit.eval_append,
        mwEmbedWorkRec_zero hnl x rfl χ]
      change Circuit.eval (Circuit.ofPhaseCodes W ((mwPostCodes n l w M T).map fun g => (false, g)))
        (Circuit.eval (Circuit.ofPhaseCodes W
          ((List.range M).flatMap (mwStepCodes n l w M (V.gates n))))
          (mwEmbedWorkRec hnl x (Nat.zero_le M) Fin.elim0 (E χ))) = _
      rw [eval_mwSteps_embedWorkRec V x M T le_rfl χ, Circuit.ofPhaseCodes_map]
    let σp : Equiv.Perm (Fin W → Bool) :=
      { toFun := GateCode.classicalRun (mwPostCodes n l w M T)
        invFun := GateCode.classicalUnrun (mwPostCodes n l w M T)
        left_inv := GateCode.classicalUnrun_classicalRun hcl_post
        right_inv := GateCode.classicalRun_classicalUnrun hcl_post }
    have hΦ_apply (Y : Fin W → Bool) : Φ.ofLp Y = S.ofLp (σp.symm Y) := by
      rw [hΦ_eq]; exact Circuit.eval_ofCodes_apply hcl_post S Y
    simp_rw [hΦ_apply]
    rw [Fintype.sum_equiv σp.symm
      (fun Y => if readBit Y (mwRecBase n w) = true then ‖S.ofLp (σp.symm Y)‖ ^ 2 else 0)
      (fun Z => if readBit (σp Z) (mwRecBase n w) = true then ‖S.ofLp Z‖ ^ 2 else 0)
      (fun Y => by simp)]
    simp_rw [show ∀ Z, readBit (σp Z) (mwRecBase n w) = readBit Z (mwRecBase n w) from
      fun Z => readBit_classicalRun_mwPostCodes_rec0 (V.width_pos n) Z]
    let eW : Fin w ↪ Fin W := mwWorkEmb hnl
    let eR : Fin M ↪ Fin W := mwRecEmb
    have heW_ne_eR (t : Fin M) (i : Fin w) : eW i ≠ eR t := fun h => by
      have hval := congrArg Fin.val h
      have hlt : mwWorkWire n l i.val < n + w := mwWorkWire_lt (l := l) hnl i.isLt
      dsimp only [eW, eR] at hval
      rw [mwWorkEmb_apply_val, mwRecEmb_apply_val, mwRecBase_eq] at hval; omega
    have hS_apply (Z : Fin W → Bool) :
        S.ofLp Z =
          if AgreeOff eW Z (glue eR (Z ∘ eR) (inputState W x)) then
            (altProjOp E P₁ M (Z ∘ eR) (E χ)).ofLp (Z ∘ eW)
          else 0 := by
      simp only [S, WithLp.ofLp_sum, Finset.sum_apply, mwEmbedWorkRec_eq, embedState_apply]
      rw [Finset.sum_eq_single (Z ∘ eR)]
      · rfl
      · intro r _ hr
        refine ite_eq_right fun hA => hr (funext fun t => ?_)
        have := hA (eR t) (heW_ne_eR t)
        rw [show glue (blockEmb (mwRecBase n w) _) r (inputState W x) =
          glue eR r (inputState W x) from rfl, glue_apply_emb] at this
        exact this.symm
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrec0 (Z : Fin W → Bool) : readBit Z (mwRecBase n w) = (Z ∘ eR) ⟨0, hm_pos⟩ := by
      have hlt : mwRecBase n w < W := by
        simp only [W, mwTotalWidth_eq, mwCntBase_eq, mwAgrBase_eq, mwScrBase_eq,
          mwRecBase_eq]; omega
      rw [readBit_of_lt _ hlt]
      congr 1; apply Fin.ext; dsimp only [eR]; rw [mwRecEmb_apply_val]; dsimp only; omega
    have hterm_Z (Z : Fin W → Bool) :
        (if readBit Z (mwRecBase n w) = true then ‖S.ofLp Z‖ ^ 2 else 0) =
        ∑ r : Fin M → Bool with r ⟨0, hm_pos⟩ = true,
          if AgreeOff eW Z (glue eR r (inputState W x)) then
            ‖(altProjOp E P₁ M r (E χ)).ofLp (Z ∘ eW)‖ ^ 2
          else 0 := by
      rw [hrec0 Z, hS_apply Z]
      by_cases hA : AgreeOff eW Z (glue eR (Z ∘ eR) (inputState W x))
      · rw [ite_eq_left hA]
        by_cases hr0 : (Z ∘ eR) ⟨0, hm_pos⟩ = true
        · rw [ite_eq_left hr0, Finset.sum_eq_single (Z ∘ eR)]
          · rw [ite_eq_left hA]
          · intro r _ hr
            refine ite_eq_right fun hAr => hr (funext fun t => ?_)
            have := hAr (eR t) (heW_ne_eR t)
            rw [glue_apply_emb] at this; exact this.symm
          · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩)).elim
        · rw [ite_eq_right hr0]
          symm
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_t : r ⟨0, hm_pos⟩ = true := (Finset.mem_filter.mp hr).2
          have hne : r ≠ Z ∘ eR := fun h => hr0 (h ▸ hr_t)
          refine ite_eq_right fun hAr => hne (funext fun t => ?_)
          have := hAr (eR t) (heW_ne_eR t)
          rw [glue_apply_emb] at this; exact this.symm
      · rw [ite_eq_right hA, norm_zero, zero_pow (by norm_num), ite_self]
        symm
        refine Finset.sum_eq_zero fun r _ => ite_eq_right fun hAr => hA ?_
        have hr_eq : Z ∘ eR = r := funext fun t => by
          have := hAr (eR t) (heW_ne_eR t)
          rwa [glue_apply_emb] at this
        rwa [hr_eq]
    simp_rw [hterm_Z]
    rw [Finset.sum_comm]
    have hsum_eq : (∑ r : Fin M → Bool with r ⟨0, hm_pos⟩ = true,
        ∑ Z : Fin W → Bool, if AgreeOff eW Z (glue eR r (inputState W x)) then
          ‖(altProjOp E P₁ M r (E χ)).ofLp (Z ∘ eW)‖ ^ 2 else 0) =
        ∑ r : Fin M → Bool with r ⟨0, hm_pos⟩ = true, ‖altProjOp E P₁ M r (E χ)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sum_agreeOff_comp eW (glue eR r (inputState W x))
        (fun u => ‖(altProjOp E P₁ M r (E χ)).ofLp u‖ ^ 2), EuclideanSpace.norm_sq_eq]
    rw [hsum_eq, sum_norm_sq_altProjOp_first_true E P₁ hP₁_symm hP₁_idem (E χ) M hm_pos]
    have h1 : ‖P₁ (E χ)‖ ^ 2 = RCLike.re (inner ℂ (P₁ (E χ)) (P₁ (E χ))) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [h1, hP₁_symm, show P₁ (P₁ (E χ)) = P₁ (E χ) from LinearMap.congr_fun hP₁_idem (E χ)]
    change RCLike.re (inner ℂ (E χ) (U.symm (Proj₁ (U (E χ))))) = _
    rw [← U.inner_map_map (E χ), LinearIsometryEquiv.apply_symm_apply]
    change RCLike.re (inner ℂ (U (E χ))
      ((restrictOutcomes (accepting w)).adjoint (restrictOutcomes (accepting w) (U (E χ))))) = _
    rw [LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow,
      RCLike.ofReal_re, norm_restrictOutcomes_sq]
    rfl
  rw [hterm1, hterm2]

/-- **Exact acceptance operator of `mwMixVerifier`**: when `0 < m x.length`,
`(mwMixVerifier V m τ).acceptOp x =
  (1/4) • V.acceptOp x + (3/4) • (marriottWatrousVerifier V m τ).acceptOp x`. -/
theorem acceptOp_mwMixVerifier (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) (x : List Bool) (hm_pos : 0 < m x.length)
    (v : Qubits (V.witnessLength x.length)) :
    (mwMixVerifier V m τ hm hτ).acceptOp x v =
      ((1 / 4 : ℝ) : ℂ) • V.acceptOp x v +
      ((3 / 4 : ℝ) : ℂ) •
        (LinearMap.id (R := ℂ) (M := Qubits (V.witnessLength x.length))
          ((marriottWatrousVerifier V m τ hm hτ).acceptOp x v)) := by
  let l := V.witnessLength x.length
  let A : Qubits l →ₗ[ℂ] Qubits l := (mwMixVerifier V m τ hm hτ).acceptOp x
  let MW : Qubits l →ₗ[ℂ] Qubits l := (marriottWatrousVerifier V m τ hm hτ).acceptOp x
  let B : Qubits l →ₗ[ℂ] Qubits l :=
    ((1 / 4 : ℝ) : ℂ) • V.acceptOp x + ((3 / 4 : ℝ) : ℂ) • MW
  have hA : A.IsSymmetric := (mwMixVerifier V m τ hm hτ).isSymmetric_acceptOp x
  have hMW : MW.IsSymmetric := (marriottWatrousVerifier V m τ hm hτ).isSymmetric_acceptOp x
  have hB : B.IsSymmetric := by
    intro u w
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [V.isSymmetric_acceptOp x u w, hMW u w]
  have hre : ∀ u : Qubits l, RCLike.re (inner ℂ u (A u)) = RCLike.re (inner ℂ u (B u)) := by
    intro u
    rw [show RCLike.re (inner ℂ u (A u)) = (mwMixVerifier V m τ hm hτ).acceptProb x u from
        (mwMixVerifier V m τ hm hτ).re_inner_acceptOp x u,
      acceptProb_mwMixVerifier V m τ hm hτ x hm_pos u]
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
      map_add, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [show (inner ℂ u (V.acceptOp x u)).re = V.acceptProb x u from V.re_inner_acceptOp x u,
      show (inner ℂ u (MW u)).re =
        (marriottWatrousVerifier V m τ hm hτ).acceptProb x u from
        (marriottWatrousVerifier V m τ hm hτ).re_inner_acceptOp x u]
  have hsub : ∀ u : Qubits l, inner ℂ u ((A - B) u) = 0 := fun u => by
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
  have hpol : ∀ u w : Qubits l, inner ℂ u ((A - B) w) = 0 := fun u w => by
    let D := A - B
    have h1 := hsub (u + w); have h2 := hsub (u - w)
    have h3 := hsub (u + Complex.I • w); have h4 := hsub (u - Complex.I • w)
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I] at h1 h2 h3 h4
    have h4eq : (4 : ℂ) * inner ℂ u (D w) = 0 := by
      linear_combination h1 - h2 - Complex.I * h3 + Complex.I * h4 +
        (2 * inner ℂ u (D w) - 2 * inner ℂ w (D u)) * Complex.I_sq
    exact (mul_eq_zero.mp h4eq).resolve_left (by norm_num)
  have hv := hpol ((A - B) v) v
  rw [inner_self_eq_zero] at hv
  exact sub_eq_zero.mp hv

/-- **Exact eigenvalue transformation for `mwMixVerifier`**: for `0 < m x.length`, every eigenvalue
`λ_i(V.acceptOp x)` maps to `(1/4) * λ_i + (3/4) * binomTail (m |x|) (τ |x|) λ_i`. -/
theorem eigenvalues_mwMixVerifier (V : UniformPhaseVerifierFamily) (m τ : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hτ : ComputableInPolyTime τ encUnary encUnary) (x : List Bool) (hm_pos : 0 < m x.length)
    (i : Fin (2 ^ V.witnessLength x.length)) :
    ((mwMixVerifier V m τ hm hτ).isSymmetric_acceptOp x).eigenvalues
        (finrank_qubits (V.witnessLength x.length)) i =
      (1 / 4 : ℝ) * ((V.isSymmetric_acceptOp x).eigenvalues
          (finrank_qubits (V.witnessLength x.length)) i) +
      (3 / 4 : ℝ) * binomTail (m x.length) (τ x.length)
        ((V.isSymmetric_acceptOp x).eigenvalues
          (finrank_qubits (V.witnessLength x.length)) i) := by
  let l := V.witnessLength x.length
  let hQ := V.isSymmetric_acceptOp x
  let hQ' := (mwMixVerifier V m τ hm hτ).isSymmetric_acceptOp x
  let b := hQ.eigenvectorBasis (finrank_qubits l)
  let μ := hQ.eigenvalues (finrank_qubits l)
  have hμ_bounds (j : Fin (2 ^ l)) : 0 ≤ μ j ∧ μ j ≤ 1 := by
    have hnorm : ‖b j‖ = 1 := b.orthonormal.1 j
    have heq : μ j = V.acceptProb x (b j) := by
      rw [← V.re_inner_acceptOp x (b j), hQ.apply_eigenvectorBasis (finrank_qubits l) j,
        inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm, RCLike.ofReal_one, one_pow,
        mul_one, RCLike.ofReal_re]
    rw [heq]
    exact ⟨V.acceptProb_nonneg x (b j), by simpa [hnorm] using V.acceptProb_le x (b j)⟩
  have hanti : Antitone (fun j =>
      (1 / 4 : ℝ) * μ j + (3 / 4 : ℝ) * binomTail (m x.length) (τ x.length) (μ j)) := by
    intro j₁ j₂ hj
    have hle := hQ.eigenvalues_antitone (finrank_qubits l) hj
    have hbt := binomTail_mono (m := m x.length) (τ := τ x.length)
      (hμ_bounds j₂).1 hle (hμ_bounds j₁).2
    linarith
  have heig_all (j : Fin (2 ^ l)) :
      (mwMixVerifier V m τ hm hτ).acceptOp x (b j) =
        (((1 / 4 : ℝ) * μ j +
          (3 / 4 : ℝ) * binomTail (m x.length) (τ x.length) (μ j) : ℝ) : ℂ) • b j := by
    have h1 : V.acceptOp x (b j) = (μ j : ℂ) • b j :=
      hQ.apply_eigenvectorBasis (finrank_qubits l) j
    have h2 : LinearMap.id (R := ℂ) (M := Qubits l)
        ((marriottWatrousVerifier V m τ hm hτ).acceptOp x (b j)) =
        ((binomTail (m x.length) (τ x.length) (μ j) : ℝ) : ℂ) • b j :=
      acceptOp_marriottWatrous_apply_eigenvector V m τ hm hτ x h1
    rw [acceptOp_mwMixVerifier V m τ hm hτ x hm_pos (b j), h1, h2, smul_smul, smul_smul,
      ← add_smul]
    congr 1; push_cast; ring
  exact congrFun (hQ'.eigenvalues_eq_of_eigenbasis (finrank_qubits l) b hanti heig_all) i

end MarriottWatrousMix

end Papers.arxiv_0810_4840
