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
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Circuit.Quantum.Verifier
public import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Probability.BitString.AffineHash
public import Papers.arxiv_0810_4840.Binomial
public import Papers.arxiv_0810_4840.Defs
public import Papers.arxiv_0810_4840.ValiantVazirani

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0810_4840.MA

/-!
# `UQCMA ⊆ UQMA`, Witness-Preserving `QCMA` Amplification, and Query Infrastructure

This module provides the foundational Section 5 (`unique_qma.tex:330, 853-914`) building blocks for
`QCMA`: computational-basis witness decoherence (`PromiseUQCMA ⊆ PromiseUQMA`), witness-preserving
Chebyshev gap amplification for classical witnesses (`amplifyQCMA`), reusable reversible classical
circuit building blocks (`andChainCodes`), and the fixed-length padded query encoding
(`QCMAQuery`, `encQCMAQuery`, `extractPaddedSeed`) used by the `PromiseQCMA ≤_R PromiseUQCMA`
reduction.

## Main definitions

- `decohereVerifier`: quantum verifier that copies witness qubits into untouched ancillas before
  running a `QCMA` verifier, decohering quantum witnesses in the computational basis.
- `amplifyQCMA`: witness-preserving Chebyshev gap amplification on classical basis witnesses.
- `andChainCodes`: reversible conjunction chain over `NOT`/`Toffoli` gates.
- `QCMAQuery`, `encQCMAQuery`, `extractPaddedSeed`: fixed-length query encoding and padded
  affine-hash seed extraction.

## Main results

- `PromiseUQCMAWith_subset_PromiseUQMAWith`, `PromiseUQCMA_subset_PromiseUQMA`:
  `PromiseUQCMA ⊆ PromiseUQMA` (`unique_qma.tex:330`).
- `acceptProb_amplifyQCMA_ket`, `amplifyQCMA_yes`, `amplifyQCMA_no`: exact binomial amplification
  on classical witnesses without increasing witness length.
- `toOuterMeasure_sampleList_extractPaddedSeed`: uniform sampling of padded seeds induces the
  uniform distribution on `LinearHash.affineHash` seeds.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Probability Cslib.BitString Cslib.Quantum
  Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### `PromiseUQCMA ⊆ PromiseUQMA` via Computational-Basis Witness Decoherence -/

section UQCMAToUQMA

/-- CNOT gates copying the `l` witness qubits `n, …, n + l - 1` into fresh ancillas
`w, …, w + l - 1`. -/
@[expose] def decohereCodes (n l w : ℕ) : List GateCode :=
  (List.range l).map fun i => (false, w + i, [n + i])

private theorem isClassical_decohereCodes {n l w : ℕ} (hnl : n + l ≤ w) :
    GateCode.IsClassical (w + l) (decohereCodes n l w) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' : i < l := List.mem_range.mp hi
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

private theorem readBit_classicalRun_decohereCodes {n l w : ℕ} (hnl : n + l ≤ w)
    (X : Fin (w + l) → Bool) (hX : ∀ p, w ≤ p → readBit X p = false) (p : ℕ) :
    readBit (GateCode.classicalRun (decohereCodes n l w) X) p =
      if w ≤ p ∧ p < w + l then readBit X (n + (p - w)) else readBit X p := by
  have hread : ∀ g ∈ decohereCodes n l w, ∀ g' ∈ decohereCodes n l w,
      g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [GateCode.readBit_classicalRun_of_forall_notMem (isClassical_decohereCodes hnl) hread,
    decohereCodes, List.foldl_map]
  by_cases hp : w ≤ p ∧ p < w + l
  · rw [ite_eq_left hp]
    have hidx : p - w < l := by omega
    rw [GateCode.foldl_xor_range l (p - w) _ _ fun i _ hne => by
      simp only [GateCode.target_mk, decide_eq_false (show p ≠ w + i by omega), Bool.false_and]]
    simp only [hidx, decide_true, Bool.true_and, GateCode.target_mk, GateCode.controls_mk,
      decide_eq_true (show p = w + (p - w) by omega), List.all_cons, List.all_nil, Bool.and_true,
      hX p hp.1, Bool.false_xor]
  · rw [ite_eq_right hp]
    rw [GateCode.foldl_xor_range l l _ _ fun i hi _ => by
      simp only [GateCode.target_mk, decide_eq_false (show p ≠ w + i by omega), Bool.false_and]]
    simp only [lt_irrefl, decide_false, Bool.false_and, Bool.xor_false]

/-- A `UniformPhaseVerifierFamily` obtained from `V : UniformVerifierFamily` by copying the `l`
witness qubits into `l` fresh untouched ancillas `V.width n, …, V.width n + l - 1` before running
`V`, decohering any quantum witness state in the computational basis. -/
@[expose] def decohereVerifier (V : UniformVerifierFamily) : UniformPhaseVerifierFamily where
  width n := V.width n + V.witnessLength n
  gates n := (decohereCodes n (V.witnessLength n) (V.width n) ++ V.gates n).map fun g => (false, g)
  witnessLength := V.witnessLength
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    fun_prop
  computableInPolyTime_gates := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    have := V.computableInPolyTime_gates
    unfold decohereCodes
    fun_prop
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  le_width n := Nat.le_trans (V.le_width n) (Nat.le_add_right _ _)
  width_pos n := Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right _ _)
  add_witnessLength_le n := Nat.le_trans (V.add_witnessLength_le n) (Nat.le_add_right _ _)
  wellFormed n c hc := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hg with hg | hg
    · exact (isClassical_decohereCodes (V.add_witnessLength_le n) g hg).2
    · simpa [PhaseGateCode.WellFormed, GateCode.shift_zero] using
        (V.wellFormed n g hg).shift (o := 0) (N := V.width n + V.witnessLength n) (by omega)

/-- **Exact computational-basis decoherence identity**: `decohereVerifier V` accepts any quantum
witness `ψ` with probability `∑ z, ‖ψ_z‖² · V.acceptProb x |z⟩`. -/
theorem acceptProb_decohereVerifier (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    (decohereVerifier V).acceptProb x ψ =
      ∑ z : Fin (V.witnessLength x.length) → Bool,
        ‖ψ.ofLp z‖ ^ 2 * V.acceptProb x (ket z) := by
  let n := x.length
  let w := V.width n
  let l := V.witnessLength n
  have hnl : n + l ≤ w := V.add_witnessLength_le n
  have hw0 : 0 < w := V.width_pos n
  have hN0 : 0 < w + l := by omega
  let eW : Fin w ↪ Fin (w + l) := blockEmb 0 (by omega)
  let eL : Fin l ↪ Fin (w + l) := blockEmb w le_rfl
  let X0 : Fin (w + l) → Bool := inputState (w + l) x
  let dgs := decohereCodes n l w
  have hdcl : GateCode.IsClassical (w + l) dgs := isClassical_decohereCodes hnl
  have hdec_run (z : Fin l → Bool) :
      GateCode.classicalRun dgs (glue (blockEmb n (Nat.le_trans hnl (Nat.le_add_right w l))) z X0) =
        glue eL z (glue (blockEmb n (Nat.le_trans hnl (Nat.le_add_right w l))) z X0) := by
    refine funext_readBit fun p => ?_
    have hG_hi : ∀ q, w ≤ q →
        readBit (glue (blockEmb n (Nat.le_trans hnl (Nat.le_add_right w l))) z X0) q = false := by
      intro q hq
      rw [GateCode.readBit_glue_of_forall_ne _ z X0 (fun i h => by
        simp only [blockEmb_apply_val] at h; omega)]
      exact readBit_inputState_of_le (by omega)
    rw [readBit_classicalRun_decohereCodes hnl _ hG_hi p]
    by_cases hp : w ≤ p ∧ p < w + l
    · rw [ite_eq_left hp, readBit_of_lt _ hp.2]
      have hp_eq : (⟨p, hp.2⟩ : Fin (w + l)) = eL ⟨p - w, by omega⟩ := by
        ext; simp [eL, blockEmb_apply_val]; omega
      rw [hp_eq, glue_apply_emb]
      have hsrc : n + (p - w) < w + l := by omega
      rw [readBit_of_lt _ hsrc]
      have hsrc_eq : (⟨n + (p - w), hsrc⟩ : Fin (w + l)) =
          blockEmb n (Nat.le_trans hnl (Nat.le_add_right w l)) ⟨p - w, by omega⟩ := by
        ext; simp [blockEmb_apply_val]; omega
      rw [hsrc_eq, glue_apply_emb]
    · rw [ite_eq_right hp]
      rw [GateCode.readBit_glue_of_forall_ne eL z _ (fun i h => by
        simp only [eL, blockEmb_apply_val] at h; omega)]
  have hshift_eq : Circuit.ofCodes (w + l) (V.gates n) =
      (Circuit.ofCodes w (V.gates n)).mapWires eW := by
    have h := Circuit.ofCodes_map_shift (o := 0) (m := w) (N := w + l) (by omega) (V.wellFormed n)
    have hmap : (V.gates n).map (GateCode.shift 0) = V.gates n := by
      rw [List.map_congr_left (fun g _ => GateCode.shift_zero g), List.map_id']
    rw [hmap] at h
    exact h
  have hamp (Y : Fin (w + l) → Bool) :
      (Circuit.eval (Circuit.ofPhaseCodes (w + l) ((decohereVerifier V).gates n))
        (embedState ((decohereVerifier V).witnessQubits n) X0 ψ)).ofLp Y =
      ψ.ofLp (Y ∘ eL) *
        (Circuit.run (Circuit.ofCodes w (V.gates n))
          (glue (V.witnessQubits n) (Y ∘ eL) (inputState w x))).ofLp (Y ∘ eW) := by
    change (Circuit.eval (Circuit.ofPhaseCodes (w + l)
        ((dgs ++ V.gates n).map fun g => (false, g)))
        (embedState (blockEmb n (Nat.le_trans hnl (Nat.le_add_right w l))) X0 ψ)).ofLp Y = _
    rw [Circuit.ofPhaseCodes_map, Circuit.ofCodes_append, Circuit.eval_append,
      embedState_eq_sum, map_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Circuit.eval_ofCodes_ket hdcl, hdec_run, hshift_eq, Circuit.eval_ket_apply,
      Circuit.matrix_mapWires]
    have hagree (z : Fin l → Bool) :
        AgreeOff eW Y
          (glue eL z (glue (blockEmb n (Nat.le_trans hnl (Nat.le_add_right w l))) z X0)) ↔
          z = Y ∘ eL := by
      constructor
      · intro h
        funext i
        have hi := h (eL i) (fun j hj => by
          have := congrArg Fin.val hj
          simp only [eW, eL, blockEmb_apply_val] at this
          omega)
        rw [glue_apply_emb] at hi
        exact hi.symm
      · rintro rfl j hj
        have hjw : w ≤ (j : ℕ) := by
          by_contra hlt
          exact hj ⟨j, by omega⟩ (Fin.ext (by simp [eW, blockEmb_apply_val]))
        have hje : j = eL ⟨(j : ℕ) - w, by omega⟩ := by
          ext; simp [eL, blockEmb_apply_val]; omega
        rw [hje, glue_apply_emb]; rfl
    have hcomp (z : Fin l → Bool) :
        glue eL z (glue (blockEmb n (Nat.le_trans hnl (Nat.le_add_right w l))) z X0) ∘ eW =
          glue (V.witnessQubits n) z (inputState w x) := by
      funext i
      rw [Function.comp_apply, glue_of_not eL z _ (fun j hj => by
        have := congrArg Fin.val hj
        simp only [eW, eL, blockEmb_apply_val] at this
        omega)]
      by_cases hi : n ≤ (i : ℕ) ∧ (i : ℕ) < n + l
      · let idx : Fin l := ⟨(i : ℕ) - n, by omega⟩
        have hie : eW i = blockEmb n (Nat.le_trans hnl (Nat.le_add_right w l)) idx := by
          ext; simp [eW, idx, blockEmb_apply_val]; omega
        have hiv : i = V.witnessQubits n idx := by
          ext; simp [UniformVerifierFamily.witnessQubits, idx, blockEmb_apply_val]; omega
        rw [hie, glue_apply_emb]
        conv_rhs => rw [hiv]
        rw [glue_apply_emb]
      · rw [glue_of_not _ z X0 (fun j hj => by
          have := congrArg Fin.val hj
          simp only [eW, blockEmb_apply_val] at this
          omega)]
        rw [glue_of_not _ z (inputState w x) (fun j hj => by
          have := congrArg Fin.val hj
          simp only [UniformVerifierFamily.witnessQubits, blockEmb_apply_val] at this
          omega)]
        simp [X0, inputState, eW, blockEmb_apply_val]
    rw [Finset.sum_eq_single (Y ∘ eL)]
    · rw [ite_eq_left ((hagree _).mpr rfl), hcomp, ← Circuit.eval_ket_apply]; rfl
    · intro z _ hne
      rw [ite_eq_right (mt (hagree z).mp hne), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  change ∑ Y ∈ accepting (w + l),
      ‖(Circuit.eval (Circuit.ofPhaseCodes (w + l) ((decohereVerifier V).gates n))
        (embedState ((decohereVerifier V).witnessQubits n) X0 ψ)).ofLp Y‖ ^ 2 = _
  simp_rw [hamp, norm_mul, mul_pow]
  let splitEquiv : (Fin (w + l) → Bool) ≃ (Fin w → Bool) × (Fin l → Bool) :=
    { toFun := fun Y => (Y ∘ eW, Y ∘ eL)
      invFun := fun p i => if h : (i : ℕ) < w then p.1 ⟨i, h⟩ else p.2 ⟨(i : ℕ) - w, by omega⟩
      left_inv := fun Y => by
        funext i
        dsimp only
        by_cases h : (i : ℕ) < w
        · rw [dite_eq_left h]; rfl
        · rw [dite_eq_right h]
          exact congrArg Y (Fin.ext (by simp [eL, blockEmb_apply_val]; omega))
      right_inv := fun p => by
        ext i
        · simp [eW, blockEmb_apply_val, i.isLt]
        · simp [eL, blockEmb_apply_val] }
  have hacc_iff (Y : Fin (w + l) → Bool) :
      Y ∈ accepting (w + l) ↔ (Y ∘ eW) ∈ accepting w := by
    rw [mem_accepting hN0, mem_accepting hw0]; rfl
  calc ∑ Y ∈ accepting (w + l),
          ‖ψ.ofLp (Y ∘ eL)‖ ^ 2 *
            ‖(Circuit.run (Circuit.ofCodes w (V.gates n))
              (glue (V.witnessQubits n) (Y ∘ eL) (inputState w x))).ofLp (Y ∘ eW)‖ ^ 2
      = ∑ Y : Fin (w + l) → Bool,
          if Y ∈ accepting (w + l) then
            ‖ψ.ofLp (Y ∘ eL)‖ ^ 2 *
              ‖(Circuit.run (Circuit.ofCodes w (V.gates n))
                (glue (V.witnessQubits n) (Y ∘ eL) (inputState w x))).ofLp (Y ∘ eW)‖ ^ 2
          else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ p : (Fin w → Bool) × (Fin l → Bool),
          if p.1 ∈ accepting w then
            ‖ψ.ofLp p.2‖ ^ 2 *
              ‖(Circuit.run (Circuit.ofCodes w (V.gates n))
                (glue (V.witnessQubits n) p.2 (inputState w x))).ofLp p.1‖ ^ 2
          else 0 :=
        Fintype.sum_equiv splitEquiv _ _ fun Y => by
          simp only [splitEquiv, Equiv.coe_fn_mk, hacc_iff]
    _ = ∑ z : Fin l → Bool, ‖ψ.ofLp z‖ ^ 2 *
          ∑ u : Fin w → Bool,
            if u ∈ accepting w then
              ‖(Circuit.run (Circuit.ofCodes w (V.gates n))
                (glue (V.witnessQubits n) z (inputState w x))).ofLp u‖ ^ 2
            else 0 := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
    _ = ∑ z : Fin l → Bool, ‖ψ.ofLp z‖ ^ 2 * V.acceptProb x (ket z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        congr 1
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        unfold UniformVerifierFamily.acceptProb measureProb
        rw [embedState_ket]; rfl

/-- **`PromiseUQCMA(c, s) ⊆ PromiseUQMA(c, s)`** for arbitrary thresholds `(c, s)`. -/
theorem PromiseUQCMAWith_subset_PromiseUQMAWith {α : Type} {enc : α ↪ List Bool}
    {c s : ℕ → ℝ} :
    PromiseUQCMAWith c s enc ⊆ PromiseUQMAWith c s enc := by
  rintro Q ⟨V, hV⟩
  refine ⟨decohereVerifier V, fun a => ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩⟩
  · obtain ⟨y, hy_acc, hy_uniq⟩ := (hV a).1 ha
    refine ⟨ket y, norm_ket y, ?_, fun φ hφ hperp => ?_⟩
    · change c (enc a).length ≤
        (decohereVerifier V).acceptProb (enc a) (ket y : Qubits (V.witnessLength _))
      rw [acceptProb_decohereVerifier, Finset.sum_eq_single y]
      · simpa [ket_apply] using hy_acc
      · intro z _ hne; simp [ket_apply, hne]
      · intro h; exact (h (Finset.mem_univ y)).elim
    · let φ' : Qubits (V.witnessLength (enc a).length) := φ
      have hφy : φ'.ofLp y = 0 := by
        have h : inner ℂ (ket y) φ' = 0 := hperp
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single y] at h
        · simpa [ket_apply] using h
        · intro z _ hne; simp [ket_apply, hne]
        · intro hm; exact (hm (Finset.mem_univ y)).elim
      change (decohereVerifier V).acceptProb (enc a) φ' ≤ s (enc a).length
      rw [acceptProb_decohereVerifier]
      calc ∑ z : Fin (V.witnessLength (enc a).length) → Bool,
              ‖φ'.ofLp z‖ ^ 2 * V.acceptProb (enc a) (ket z)
          ≤ ∑ z : Fin (V.witnessLength (enc a).length) → Bool,
              ‖φ'.ofLp z‖ ^ 2 * s (enc a).length := by
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases hzy : z = y
            · subst hzy; simp [hφy]
            · exact mul_le_mul_of_nonneg_left (hy_uniq z hzy) (sq_nonneg _)
        _ = (∑ z, ‖φ'.ofLp z‖ ^ 2) * s (enc a).length := (Finset.sum_mul _ _ _).symm
        _ = s (enc a).length := by
            rw [← EuclideanSpace.norm_sq_eq, show ‖φ'‖ = 1 from hφ, one_pow, one_mul]
  · let ψ' : Qubits (V.witnessLength (enc a).length) := ψ
    change (decohereVerifier V).acceptProb (enc a) ψ' ≤ s (enc a).length
    rw [acceptProb_decohereVerifier]
    calc ∑ z : Fin (V.witnessLength (enc a).length) → Bool,
            ‖ψ'.ofLp z‖ ^ 2 * V.acceptProb (enc a) (ket z)
        ≤ ∑ z : Fin (V.witnessLength (enc a).length) → Bool,
            ‖ψ'.ofLp z‖ ^ 2 * s (enc a).length :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left ((hV a).2 ha z) (sq_nonneg _)
      _ = (∑ z, ‖ψ'.ofLp z‖ ^ 2) * s (enc a).length := (Finset.sum_mul _ _ _).symm
      _ = s (enc a).length := by
          rw [← EuclideanSpace.norm_sq_eq, show ‖ψ'‖ = 1 from hψ, one_pow, one_mul]

/-- **`PromiseUQCMA ⊆ PromiseUQMA`** (`unique_qma.tex:330`). -/
theorem PromiseUQCMA_subset_PromiseUQMA {α : Type} {enc : α ↪ List Bool} :
    PromiseUQCMA enc ⊆ PromiseUQMA enc :=
  PromiseUQCMAWith_subset_PromiseUQMAWith

end UQCMAToUQMA

/-! ### Witness-Preserving `QCMA` Chebyshev Amplification -/

section QCMAAmplification

/-- Witness-preserving threshold amplification of a `UniformVerifierFamily` for classical witnesses:
runs `18 * (l + 3)` independent copies of `V` on `(x, y)` (cloning the classical basis witness `y`
via CNOTs as part of `Amplify.codes`) and accepts iff strictly more than `9 * (l + 3)` copies
accept. -/
@[expose] def amplifyQCMA (V : UniformVerifierFamily) : UniformVerifierFamily where
  width n := Amplify.width (V.width n) (18 * (V.witnessLength n + 3)) (9 * (V.witnessLength n + 3))
  gates n := Amplify.codes (n + V.witnessLength n) (V.width n)
    (18 * (V.witnessLength n + 3)) (9 * (V.witnessLength n + 3)) (V.gates n)
  witnessLength := V.witnessLength
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    simp only [Amplify.width, Amplify.base]
    fun_prop
  computableInPolyTime_gates := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    exact Amplify.computableInPolyTime_codes (by fun_prop) V.computableInPolyTime_width
      (by fun_prop) (by fun_prop) V.computableInPolyTime_gates
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  le_width n := by
    have h1 := V.le_width n
    have h2 : V.width n ≤ Amplify.base (V.width n) (18 * (V.witnessLength n + 3)) :=
      Amplify.le_base
    have h3 : Amplify.base (V.width n) (18 * (V.witnessLength n + 3)) <
        Amplify.width (V.width n) (18 * (V.witnessLength n + 3)) (9 * (V.witnessLength n + 3)) :=
      Amplify.base_lt_width
    omega
  width_pos n := Nat.lt_of_le_of_lt (Nat.zero_le _) Amplify.base_lt_width
  add_witnessLength_le n := by
    have h1 := V.add_witnessLength_le n
    have h2 : V.width n ≤ Amplify.base (V.width n) (18 * (V.witnessLength n + 3)) :=
      Amplify.le_base
    have h3 : Amplify.base (V.width n) (18 * (V.witnessLength n + 3)) <
        Amplify.width (V.width n) (18 * (V.witnessLength n + 3)) (9 * (V.witnessLength n + 3)) :=
      Amplify.base_lt_width
    omega
  wellFormed n g hg := by
    have hw := V.width_pos n
    rcases List.mem_append.mp hg with hg | hg
    · exact (Amplify.isClassical_copyCodes (V.add_witnessLength_le n) hw g hg).2
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hg
      exact (V.wellFormed n g hg').shift (Amplify.block_le_width (List.mem_range.mp hj))
    · exact (Amplify.isClassical_counter_swap hw g hg).2

/-- On any classical basis witness `|y⟩`, `(amplifyQCMA V).acceptProb x |y⟩` is exact
`binomTail (18 * (l + 3)) (9 * (l + 3)) (V.acceptProb x |y⟩)`. -/
theorem acceptProb_amplifyQCMA_ket (V : UniformVerifierFamily) (x : List Bool)
    (y : Fin (V.witnessLength x.length) → Bool) :
    (amplifyQCMA V).acceptProb x (ket y) =
      binomTail (18 * (V.witnessLength x.length + 3)) (9 * (V.witnessLength x.length + 3))
        (V.acceptProb x (ket y)) := by
  have hket : ∀ (W : UniformVerifierFamily) (z : Fin (W.witnessLength x.length) → Bool),
      W.acceptProb x (ket z) =
        Cslib.Quantum.acceptProb (W.width x.length) (W.gates x.length) (x ++ List.ofFn z) := by
    intro W z
    unfold UniformVerifierFamily.acceptProb Cslib.Quantum.acceptProb
    rw [embedState_ket, UniformVerifierFamily.witnessQubits, glue_blockEmb_inputState _ _ rfl]
    rfl
  rw [hket (amplifyQCMA V) y, hket V y]
  exact acceptProb_threshold_codes (V.width_pos x.length) (V.add_witnessLength_le x.length)
    (V.wellFormed x.length) (x ++ List.ofFn y) (by simp)

/-- Amplified completeness for classical witnesses: `2/3 ≤ p → 1 - 1/(l + 3) ≤ amplified p`. -/
theorem amplifyQCMA_yes (V : UniformVerifierFamily) (x : List Bool)
    (y : Fin (V.witnessLength x.length) → Bool) (hy : (2 / 3 : ℝ) ≤ V.acceptProb x (ket y)) :
    1 - ((V.witnessLength x.length + 3 : ℕ) : ℝ)⁻¹ ≤ (amplifyQCMA V).acceptProb x (ket y) := by
  let l := V.witnessLength x.length
  rw [acceptProb_amplifyQCMA_ket]
  have h := one_sub_le_binomTail_of_div_le (K := l + 3) (q := 3) (a₁ := 1) (a₂ := 2)
    (by omega) (by omega) (by omega) (V.acceptProb_nonneg x (ket y))
    (by simpa [norm_ket] using V.acceptProb_le x (ket y)) (by simpa using hy)
  have hm : 2 * (l + 3) * 3 ^ 2 = 18 * (l + 3) := by ring
  have hτ : (l + 3) * 3 * (1 + 2) = 9 * (l + 3) := by ring
  rw [hm, hτ] at h
  have hinv : (2 * ((l + 3 : ℕ) : ℝ))⁻¹ ≤ ((l + 3 : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  linarith

/-- `amplifyQCMA` preserves the witness length identically. -/
@[simp]
theorem witnessLength_amplifyQCMA (V : UniformVerifierFamily) (n : ℕ) :
    (amplifyQCMA V).witnessLength n = V.witnessLength n := rfl

/-- Amplified soundness for classical witnesses: `p ≤ 1/3 → amplified p ≤ 1/(l + 3)`. -/
theorem amplifyQCMA_no (V : UniformVerifierFamily) (x : List Bool)
    (y : Fin (V.witnessLength x.length) → Bool) (hy : V.acceptProb x (ket y) ≤ (1 / 3 : ℝ)) :
    (amplifyQCMA V).acceptProb x (ket y) ≤ ((V.witnessLength x.length + 3 : ℕ) : ℝ)⁻¹ := by
  let l := V.witnessLength x.length
  rw [acceptProb_amplifyQCMA_ket]
  have h := binomTail_le_of_le_div (K := l + 3) (q := 3) (a₁ := 1) (a₂ := 2)
    (by omega) (by omega) (by omega) (V.acceptProb_nonneg x (ket y))
    (by simpa [norm_ket] using V.acceptProb_le x (ket y)) (by simpa using hy)
  have hm : 2 * (l + 3) * 3 ^ 2 = 18 * (l + 3) := by ring
  have hτ : (l + 3) * 3 * (1 + 2) = 9 * (l + 3) := by ring
  rw [hm, hτ] at h
  have hinv : (2 * ((l + 3 : ℕ) : ℝ))⁻¹ ≤ ((l + 3 : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  linarith

end QCMAAmplification

/-! ### Reusable Classical Reversible Building Blocks & Query Encoding -/

section SharedHelpers

/-- Folding XOR over `List.range n` agrees with addition in `Bool` over `Finset.range n`. -/
theorem foldl_xor_range_eq_add_sum (n : ℕ) (init : Bool) (f : ℕ → Bool) :
    (List.range n).foldl (fun b i => b ^^ f i) init =
      init + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [Bool.zero_eq_false]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, ← add_assoc, ← Bool.add_eq_xor]

/-- Conjunction chain computing `⋀_{i < k} readBit X (src i)` into qubit `base + k`, using ancillas
`base, …, base + k` (initialized to `false`). -/
@[expose] def andChainCodes (base : ℕ) (src : ℕ → ℕ) (k : ℕ) : List GateCode :=
  (false, base, []) :: (List.range k).map fun i => (false, base + i + 1, [base + i, src i])

/-- Base case of `andChainCodes` for length `0`. -/
theorem andChainCodes_zero (base : ℕ) (src : ℕ → ℕ) :
    andChainCodes base src 0 = [(false, base, [])] := rfl

/-- Step equation of `andChainCodes` appending the `s`-th conjunction gate. -/
theorem andChainCodes_succ (base : ℕ) (src : ℕ → ℕ) (s : ℕ) :
    andChainCodes base src (s + 1) =
      andChainCodes base src s ++ [(false, base + s + 1, [base + s, src s])] := by
  simp [andChainCodes, List.range_succ]

/-- Every gate in `andChainCodes base src k` targets a wire in `[base, base + k]`. -/
theorem target_mem_andChainCodes {base k : ℕ} {src : ℕ → ℕ} {g : GateCode}
    (hg : g ∈ andChainCodes base src k) : base ≤ g.target ∧ g.target ≤ base + k := by
  unfold andChainCodes at hg
  rcases List.mem_cons.mp hg with rfl | hg
  · simp [GateCode.target_mk]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    simp only [GateCode.target_mk]; omega

/-- Every control wire of a gate in `andChainCodes base src k` is either `base + i` or `src i`
for some `i < k`. -/
theorem controls_mem_andChainCodes {base k : ℕ} {src : ℕ → ℕ} {g : GateCode} {c : ℕ}
    (hg : g ∈ andChainCodes base src k) (hc : c ∈ g.controls) :
    ∃ i < k, c = base + i ∨ c = src i := by
  unfold andChainCodes at hg
  rcases List.mem_cons.mp hg with rfl | hg
  · simp [GateCode.controls_mk] at hc
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    simp only [GateCode.controls_mk, List.mem_cons, List.not_mem_nil, or_false] at hc
    exact ⟨i, hi', hc⟩

/-- Polynomial-time computability of `andChainCodes` for affine wire index families
`i ↦ fSrc x + i`. -/
theorem computableInPolyTime_andChainCodes_linear {α : Type} {encIn : α ↪ List Bool}
    {fBase fSrc fLen : α → ℕ}
    (hBase : ComputableInPolyTime fBase encIn encUnary)
    (hSrc : ComputableInPolyTime fSrc encIn encUnary)
    (hLen : ComputableInPolyTime fLen encIn encUnary) :
    ComputableInPolyTime
      (fun x => andChainCodes (fBase x) (fun i => fSrc x + i) (fLen x))
      encIn (encList encGateCode) := by
  unfold andChainCodes; fun_prop

theorem isClassical_andChainCodes {N base k : ℕ} {src : ℕ → ℕ}
    (hsrc : ∀ i < k, src i < base) (hN : base + k < N) :
    GateCode.IsClassical N (andChainCodes base src k) := by
  refine GateCode.IsClassical.cons.mpr ⟨⟨rfl, by simp [GateCode.WellFormed]; omega⟩, ?_⟩
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' : i < k := List.mem_range.mp hi
  have hs := hsrc i hi'
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega

theorem readBit_classicalRun_andChainCodes {N base k : ℕ} {src : ℕ → ℕ}
    (hsrc : ∀ i < k, src i < base) (hN : base + k < N) (X : Fin N → Bool)
    (hX : ∀ p, base ≤ p → readBit X p = false) :
    (∀ p < base, readBit (GateCode.classicalRun (andChainCodes base src k) X) p = readBit X p) ∧
    readBit (GateCode.classicalRun (andChainCodes base src k) X) (base + k) =
      (List.range k).all fun i => readBit X (src i) := by
  suffices h : ∀ s ≤ k,
      (∀ p < base, readBit (GateCode.classicalRun (andChainCodes base src s) X) p =
        readBit X p) ∧
      (∀ p, base + s < p →
        readBit (GateCode.classicalRun (andChainCodes base src s) X) p = false) ∧
      readBit (GateCode.classicalRun (andChainCodes base src s) X) (base + s) =
        (List.range s).all fun i => readBit X (src i) by
    obtain ⟨h1, _, h3⟩ := h k le_rfl
    exact ⟨h1, h3⟩
  intro s hs
  induction s with
  | zero =>
    refine ⟨fun p hp => by
        simp [andChainCodes, GateCode.readBit_classicalStep, show p ≠ base by omega],
      fun p hp => by
        simp [andChainCodes, GateCode.readBit_classicalStep, show p ≠ base by omega,
          hX p (by omega)],
      by simp [andChainCodes, GateCode.readBit_classicalStep, show base < N by omega,
        hX base le_rfl]⟩
  | succ s ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hsplit : andChainCodes base src (s + 1) =
        andChainCodes base src s ++ [(false, base + s + 1, [base + s, src s])] := by
      simp [andChainCodes, List.range_succ]
    rw [hsplit, GateCode.classicalRun_append, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    set Y := GateCode.classicalRun (andChainCodes base src s) X
    have hlt : base + s + 1 < N := by omega
    refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
    · rw [GateCode.readBit_classicalStep]
      simp [show p ≠ base + s + 1 by omega, h1 p hp]
    · rw [GateCode.readBit_classicalStep]
      simp [show p ≠ base + s + 1 by omega, h2 p (by omega)]
    · rw [show base + (s + 1) = base + s + 1 by omega, GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, hlt, and_true, decide_true,
        Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, List.range_succ, List.all_append]
      rw [h2 (base + s + 1) (by omega), Bool.false_xor, h3, h1 (src s) (hsrc s (by omega))]

/-- Grouping a product sum by a coordinate projection (`Fin k → α` to `Fin k → Bool`). -/
theorem sum_mul_prod_fiberwise_bool {α : Type*} [Fintype α] {k : ℕ}
    (φ : α → Bool) (f : α → ℝ) (G : (Fin k → Bool) → ℝ) :
    ∑ y : Fin k → α, G (fun j => φ (y j)) * ∏ j, f (y j) =
      ∑ b : Fin k → Bool, G b * ∏ j, ∑ z ∈ Finset.univ.filter (fun z => φ z = b j), f z := by
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun y : Fin k → α => fun j => φ (y j))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hset : Fintype.piFinset (fun j => Finset.univ.filter fun z => φ z = b j) =
      Finset.univ.filter fun y : Fin k → α => (fun j => φ (y j)) = b := by
    ext y; simp [Fintype.mem_piFinset, funext_iff]
  rw [hset]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.mp hy).2]

/-- Extract a polynomial upper bound `c * (n + 1) ^ d` from any unary polynomial-time function. -/
theorem exists_poly_upper_bound {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ∃ c d : ℕ, ∀ n, f n ≤ c * (n + 1) ^ d := by
  obtain ⟨t, _, ht, _, hcomp⟩ := hf
  obtain ⟨c, d, hc⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨c, d, fun n => ?_⟩
  have hlen := hcomp.length_le n
  simp only [encUnary_apply, List.length_replicate] at hlen
  exact hlen.trans (hc n)

/-- Polynomial-time construction of `List.replicate n false` from `n` in unary. -/
theorem computableInPolyTime_replicate_false :
    ComputableInPolyTime (fun n => List.replicate n false) encUnary encBits := by
  have hmap := ComputableInPolyTime.bitsMapWithInput
    (list := fun n : ℕ => encUnary n) (f := fun _ _ => false)
    (ComputableInPolyTime.id' (encIn := encUnary))
    (ComputableInPolyTime.const false)
  refine hmap.of_enc_eq fun n => ?_
  simp [encUnary_apply]

/-- Monotone polynomial upper-bound helper `c * (n + 1) ^ d`. -/
@[expose] def polyBound (c d n : ℕ) : ℕ := c * (n + 1) ^ d

/-- Explicit formula for `polyBound c d n`. -/
theorem polyBound_eq_mul_pow (c d n : ℕ) : polyBound c d n = c * (n + 1) ^ d := rfl

theorem polyBound_mono (c d : ℕ) : Monotone (polyBound c d) := fun _ _ h =>
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) d)

/-- Fixed length of an encoded `QCMA` reduction query on base input length `n` with witness bound
`m = polyBound c d n`. -/
@[expose] def qcmaQueryLen (c d n : ℕ) : ℕ :=
  n + (polyBound c d n + 1) + (polyBound c d n + 2) +
    (polyBound c d n + 2) * (polyBound c d n + 1)

theorem qcmaQueryLen_strictMono (c d : ℕ) : StrictMono (qcmaQueryLen c d) := by
  intro n₁ n₂ h
  have hm : polyBound c d n₁ ≤ polyBound c d n₂ := polyBound_mono c d h.le
  unfold qcmaQueryLen
  have hprod : (polyBound c d n₁ + 2) * (polyBound c d n₁ + 1) ≤
      (polyBound c d n₂ + 2) * (polyBound c d n₂ + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Recover the unique base input length `n` from `N = qcmaQueryLen c d n` via unary counting. -/
@[expose] def recoverBaseLen (c d N : ℕ) : ℕ :=
  (List.range N).countP fun n => decide (qcmaQueryLen c d n < N)

theorem recoverBaseLen_qcmaQueryLen (c d n₀ : ℕ) :
    recoverBaseLen c d (qcmaQueryLen c d n₀) = n₀ := by
  unfold recoverBaseLen
  have hlt : n₀ < qcmaQueryLen c d n₀ := by unfold qcmaQueryLen; omega
  have hiff : ∀ n ∈ List.range (qcmaQueryLen c d n₀),
      decide (qcmaQueryLen c d n < qcmaQueryLen c d n₀) = true ↔ decide (n < n₀) = true := by
    intro n _
    simp only [decide_eq_true_eq]
    exact (qcmaQueryLen_strictMono c d).lt_iff_lt
  rw [List.countP_congr hiff]
  have hcard : (List.range (qcmaQueryLen c d n₀)).countP (fun n => decide (n < n₀)) =
      ((Finset.range (qcmaQueryLen c d n₀)).filter (· < n₀)).card := by
    rw [List.countP_eq_length_filter]
    have hnd : (List.range (qcmaQueryLen c d n₀)).Nodup := List.nodup_range
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext x; simp
  rw [hcard]
  have hsub : (Finset.range (qcmaQueryLen c d n₀)).filter (· < n₀) = Finset.range n₀ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hsub, Finset.card_range]

theorem computableInPolyTime_polyBound (c d : ℕ) :
    ComputableInPolyTime (polyBound c d) encUnary encUnary := by
  unfold polyBound; fun_prop

theorem computableInPolyTime_qcmaQueryLen (c d : ℕ) :
    ComputableInPolyTime (qcmaQueryLen c d) encUnary encUnary := by
  unfold qcmaQueryLen polyBound; fun_prop

theorem computableInPolyTime_recoverBaseLen (c d : ℕ) :
    ComputableInPolyTime (recoverBaseLen c d) encUnary encUnary := by
  unfold recoverBaseLen
  have hlt : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (qcmaQueryLen c d p.2 < p.1))
      (encPair encUnary encUnary) encBool :=
    computableInPolyTime_unary_lt'
      ((computableInPolyTime_qcmaQueryLen c d).comp (ComputableInPolyTime.snd encUnary encUnary))
      (ComputableInPolyTime.fst encUnary encUnary)
  exact ComputableInPolyTime.countPWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.id' (encIn := encUnary))) hlt

/-- Structured query for the `PromiseQCMA ≤_R PromiseUQCMA` reduction. -/
@[ext]
structure QCMAQuery {α : Type} (encA : α ↪ List Bool) (c d : ℕ) where
  /-- Base instance. -/
  inst : α
  /-- Subinterval index `bin ≤ polyBound c d |encA inst|`. -/
  bin : ℕ
  /-- Hash row count `hashRows ≤ polyBound c d |encA inst| + 2`. -/
  hashRows : ℕ
  /-- Flat padded affine-hash seed bitstring. -/
  seed : List Bool
  /-- Upper bound on `bin`. -/
  bin_le : bin ≤ polyBound c d (encA inst).length
  /-- Upper bound on `hashRows`. -/
  hashRows_le : hashRows ≤ polyBound c d (encA inst).length + 2
  /-- Exact length of the padded seed. -/
  seed_length : seed.length =
    (polyBound c d (encA inst).length + 2) * (polyBound c d (encA inst).length + 1)

/-- One-hot bitstring of length `len` with a single `true` at position `idx` (`idx < len`). -/
@[expose] def oneHotBits (len idx : ℕ) : List Bool :=
  List.replicate idx false ++ (true :: List.replicate (len - idx - 1) false)

theorem length_oneHotBits {len idx : ℕ} (h : idx < len) :
    (oneHotBits len idx).length = len := by
  simp [oneHotBits]; omega

theorem getD_oneHotBits {len idx i : ℕ} (h : idx < len) (hi : i < len) :
    (oneHotBits len idx).getD i false = decide (i = idx) := by
  rw [oneHotBits, List.getD_eq_getElem?_getD]
  by_cases h1 : i < idx
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [h1, show i ≠ idx by omega]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    by_cases h2 : i = idx
    · subst h2; simp
    · have hsub : i - idx = (i - idx - 1) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ, List.getElem?_replicate]
      simp [show i - idx - 1 < len - idx - 1 by omega, h2]

/-- Polynomial-time construction of `oneHotBits` from unary length and index. -/
theorem computableInPolyTime_oneHotBits {α : Type} {encIn : α ↪ List Bool}
    {fLen fIdx : α → ℕ}
    (hLen : ComputableInPolyTime fLen encIn encUnary)
    (hIdx : ComputableInPolyTime fIdx encIn encUnary) :
    ComputableInPolyTime (fun x => oneHotBits (fLen x) (fIdx x)) encIn encBits := by
  unfold oneHotBits
  have h1 := computableInPolyTime_replicate_false.comp hIdx
  have hsub : ComputableInPolyTime (fun x => fLen x - fIdx x - 1) encIn encUnary := by fun_prop
  have h2 := computableInPolyTime_replicate_false.comp hsub
  have h3 : ComputableInPolyTime
      (fun x => [true] ++ List.replicate (fLen x - fIdx x - 1) false) encIn encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) h2
  exact (ComputableInPolyTime.bitsAppend h1 h3).of_enc_eq fun _ => rfl

/-- Padded unary bitstring of length `len`: `k` `true` bits followed by `len - k` `false` bits. -/
@[expose] def unaryPadBits (len k : ℕ) : List Bool :=
  List.replicate k true ++ List.replicate (len - k) false

/-- Polynomial-time construction of `unaryPadBits` from unary length and prefix count. -/
theorem computableInPolyTime_unaryPadBits {α : Type} {encIn : α ↪ List Bool}
    {fLen fk : α → ℕ}
    (hLen : ComputableInPolyTime fLen encIn encUnary)
    (hk : ComputableInPolyTime fk encIn encUnary) :
    ComputableInPolyTime (fun x => unaryPadBits (fLen x) (fk x)) encIn encBits := by
  unfold unaryPadBits
  have h1 : ComputableInPolyTime (fun x => List.replicate (fk x) true) encIn encBits :=
    (ComputableInPolyTime.id' (encIn := encUnary)).comp hk
  have hsub : ComputableInPolyTime (fun x => fLen x - fk x) encIn encUnary := by fun_prop
  exact ComputableInPolyTime.bitsAppend h1 (computableInPolyTime_replicate_false.comp hsub)

theorem length_unaryPadBits {len k : ℕ} (h : k ≤ len) :
    (unaryPadBits len k).length = len := by
  simp [unaryPadBits]; omega

theorem getD_unaryPadBits {len k i : ℕ} (h : k ≤ len) (hi : i < len) :
    (unaryPadBits len k).getD i false = decide (i < k) := by
  rw [unaryPadBits, List.getD_eq_getElem?_getD]
  by_cases h1 : i < k
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [h1]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate, List.getElem?_replicate]
    simp [show i - k < len - k by omega, h1]

/-- Fixed-length injective encoding of `QCMAQuery encA c d`. -/
@[expose] def encQCMAQuery {α : Type} (encA : α ↪ List Bool) (c d : ℕ) :
    QCMAQuery encA c d ↪ List Bool where
  toFun q :=
    encA q.inst ++ oneHotBits (polyBound c d (encA q.inst).length + 1) q.bin ++
      unaryPadBits (polyBound c d (encA q.inst).length + 2) q.hashRows ++ q.seed
  inj' q₁ q₂ h := by
    cases q₁ with | mk inst₁ bin₁ rows₁ seed₁ hb₁ hr₁ hs₁ =>
    cases q₂ with | mk inst₂ bin₂ rows₂ seed₂ hb₂ hr₂ hs₂ =>
    dsimp only at h
    have hlen₁ :
        (encA inst₁ ++ oneHotBits (polyBound c d (encA inst₁).length + 1) bin₁ ++
          unaryPadBits (polyBound c d (encA inst₁).length + 2) rows₁ ++ seed₁).length =
        qcmaQueryLen c d (encA inst₁).length := by
      simp only [List.length_append, length_oneHotBits (Nat.lt_succ_of_le hb₁),
        length_unaryPadBits hr₁, hs₁, qcmaQueryLen]
    have hlen₂ :
        (encA inst₂ ++ oneHotBits (polyBound c d (encA inst₂).length + 1) bin₂ ++
          unaryPadBits (polyBound c d (encA inst₂).length + 2) rows₂ ++ seed₂).length =
        qcmaQueryLen c d (encA inst₂).length := by
      simp only [List.length_append, length_oneHotBits (Nat.lt_succ_of_le hb₂),
        length_unaryPadBits hr₂, hs₂, qcmaQueryLen]
    have hn : (encA inst₁).length = (encA inst₂).length :=
      (qcmaQueryLen_strictMono c d).injective (by rw [← hlen₁, ← hlen₂, h])
    have hencA : encA inst₁ = encA inst₂ := by
      have ht := congrArg (List.take (encA inst₁).length) h
      simp only [List.append_assoc] at ht
      rw [List.take_left' rfl, List.take_left' hn.symm] at ht
      exact ht
    have hinst : inst₁ = inst₂ := encA.injective hencA
    subst hinst
    simp only [List.append_assoc] at h
    have htail1 := List.append_cancel_left h
    have hoh : oneHotBits (polyBound c d (encA inst₁).length + 1) bin₁ =
        oneHotBits (polyBound c d (encA inst₁).length + 1) bin₂ := by
      have ht := congrArg (List.take (polyBound c d (encA inst₁).length + 1)) htail1
      rw [List.take_left' (length_oneHotBits (Nat.lt_succ_of_le hb₁)),
        List.take_left' (length_oneHotBits (Nat.lt_succ_of_le hb₂))] at ht
      exact ht
    have hbin : bin₁ = bin₂ := by
      have hg := congrArg (fun L => L.getD bin₁ false) hoh
      rw [getD_oneHotBits (Nat.lt_succ_of_le hb₁) (Nat.lt_succ_of_le hb₁),
        getD_oneHotBits (Nat.lt_succ_of_le hb₂) (Nat.lt_succ_of_le hb₁)] at hg
      simpa using hg
    subst hbin
    have htail2 := List.append_cancel_left htail1
    have hup : unaryPadBits (polyBound c d (encA inst₁).length + 2) rows₁ =
        unaryPadBits (polyBound c d (encA inst₁).length + 2) rows₂ := by
      have ht := congrArg (List.take (polyBound c d (encA inst₁).length + 2)) htail2
      rw [List.take_left' (length_unaryPadBits hr₁),
        List.take_left' (length_unaryPadBits hr₂)] at ht
      exact ht
    have hrows : rows₁ = rows₂ := by
      have hc := congrArg (List.count true) hup
      simpa [unaryPadBits, List.count_replicate] using hc
    subst hrows
    have hseed := List.append_cancel_left htail2
    subst hseed
    rfl

/-- Explicit bitstring concatenation produced by `encQCMAQuery`. -/
theorem encQCMAQuery_apply {α : Type} (encA : α ↪ List Bool) (c d : ℕ)
    (q : QCMAQuery encA c d) :
    encQCMAQuery encA c d q =
      encA q.inst ++ oneHotBits (polyBound c d (encA q.inst).length + 1) q.bin ++
        unaryPadBits (polyBound c d (encA q.inst).length + 2) q.hashRows ++ q.seed := rfl

theorem length_encQCMAQuery {α : Type} {encA : α ↪ List Bool} {c d : ℕ}
    (q : QCMAQuery encA c d) :
    (encQCMAQuery encA c d q).length = qcmaQueryLen c d (encA q.inst).length := by
  change (encA q.inst ++ oneHotBits (polyBound c d (encA q.inst).length + 1) q.bin ++
    unaryPadBits (polyBound c d (encA q.inst).length + 2) q.hashRows ++ q.seed).length = _
  simp only [List.length_append, length_oneHotBits (Nat.lt_succ_of_le q.bin_le),
    length_unaryPadBits q.hashRows_le, q.seed_length, qcmaQueryLen]

/-- Extract a `LinearHash.affineHash` seed `(A, b)` of dimensions `k × l` from a flat padded seed
of length `(m + 2) * (m + 1)` (`l ≤ m`, `k ≤ m + 2`). -/
@[expose] def extractPaddedSeed (m l k : ℕ) (seed : List Bool) :
    (Fin k → BitString l) × BitString k :=
  (fun i j => seed.getD (i.val * m + j.val) false,
   fun i => seed.getD ((m + 2) * m + i.val) false)

/-- Pushing uniform sampling of `(m + 2) * (m + 1)` bits through `extractPaddedSeed m l k` yields
the uniform density `Finset.dens` on `(Fin k → BitString l) × BitString k`. -/
theorem toOuterMeasure_sampleList_extractPaddedSeed {m l k : ℕ} (hl : l ≤ m)
    (hk : k ≤ m + 2) (P : ((Fin k → BitString l) × BitString k) → Prop) [DecidablePred P] :
    ((ProbComp.eval (BitString.sampleList ((m + 2) * (m + 1)))).toOuterMeasure
        {seed | P (extractPaddedSeed m l k seed)}).toReal =
      (Finset.dens (Finset.univ.filter P) : ℝ) := by
  set N := (m + 2) * (m + 1)
  have hN_eq : (m + 2) * m + (m + 2) = N := by ring
  let emb : (Fin k × Fin l ⊕ Fin k) ↪ Fin N :=
    { toFun := fun
        | Sum.inl (i, j) => ⟨i.val * m + j.val, by
            have hi : i.val + 1 ≤ m + 2 := by omega
            have h1 : (i.val + 1) * m ≤ (m + 2) * m := Nat.mul_le_mul_right m hi
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
        | Sum.inr i => ⟨(m + 2) * m + i.val, by omega⟩
      inj' := fun x y h => by
        cases x with
        | inl p₁ =>
          cases y with
          | inl p₂ =>
            have hv : p₁.1.val * m + p₁.2.val = p₂.1.val * m + p₂.2.val := congrArg Fin.val h
            have heq := Nat.eq_of_add_mul_eq (W := m) (a := p₁.2.val) (a' := p₂.2.val)
              (b := p₁.1.val) (b' := p₂.1.val) (show p₁.2.val < m by omega)
              (show p₂.2.val < m by omega) (by linarith)
            exact congrArg Sum.inl (Prod.ext (Fin.ext heq.2) (Fin.ext heq.1))
          | inr i₂ =>
            have hv : p₁.1.val * m + p₁.2.val = (m + 2) * m + i₂.val := congrArg Fin.val h
            have hi : p₁.1.val + 1 ≤ m + 2 := by omega
            have h1 : (p₁.1.val + 1) * m ≤ (m + 2) * m := Nat.mul_le_mul_right m hi
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
        | inr i₁ =>
          cases y with
          | inl p₂ =>
            have hv : (m + 2) * m + i₁.val = p₂.1.val * m + p₂.2.val := congrArg Fin.val h
            have hi : p₂.1.val + 1 ≤ m + 2 := by omega
            have h1 : (p₂.1.val + 1) * m ≤ (m + 2) * m := Nat.mul_le_mul_right m hi
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          | inr i₂ =>
            have hv : (m + 2) * m + i₁.val = (m + 2) * m + i₂.val := congrArg Fin.val h
            exact congrArg Sum.inr (Fin.ext (by omega)) }
  let projEquiv : ((Fin k × Fin l ⊕ Fin k) → Bool) ≃ ((Fin k → BitString l) × BitString k) :=
    { toFun := fun f => (fun i j => f (Sum.inl (i, j)), fun i => f (Sum.inr i))
      invFun := fun s => fun
        | Sum.inl (i, j) => s.1 i j
        | Sum.inr i => s.2 i
      left_inv := fun f => by funext x; cases x <;> rfl
      right_inv := fun s => by ext i j <;> rfl }
  let g : (Fin N → Bool) → ((Fin k → BitString l) × BitString k) :=
    fun v => projEquiv (v ∘ emb)
  have hg_eq : ∀ v : Fin N → Bool, extractPaddedSeed m l k (List.ofFn v) = g v := by
    intro v
    ext i j
    · dsimp only [extractPaddedSeed, g, projEquiv, Equiv.coe_fn_mk, Function.comp_apply, emb,
        Function.Embedding.coeFn_mk]
      have hlt : i.val * m + j.val < N := by
        have hi : i.val + 1 ≤ m + 2 := by omega
        have h1 : (i.val + 1) * m ≤ (m + 2) * m := Nat.mul_le_mul_right m hi
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      exact List.getD_ofFn_of_lt v hlt false
    · dsimp only [extractPaddedSeed, g, projEquiv, Equiv.coe_fn_mk, Function.comp_apply, emb,
        Function.Embedding.coeFn_mk]
      exact List.getD_ofFn_of_lt v (show (m + 2) * m + i.val < N by have := i.isLt; omega) false
  let rest := (Finset.univ : Finset (Fin N)) \ Finset.univ.map emb
  let splitF : (Fin N → Bool) ≃ ((Fin k × Fin l ⊕ Fin k) → Bool) × (rest → Bool) :=
    { toFun := fun v => (v ∘ emb, fun r => v r.1)
      invFun := fun p idx =>
        if h : idx ∈ Finset.univ.map emb then
          p.1 (Finset.mem_map.mp h).choose
        else
          p.2 ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun v => by
        funext idx
        dsimp only
        by_cases h : idx ∈ Finset.univ.map emb
        · rw [dite_eq_left h]
          exact congrArg v (Finset.mem_map.mp h).choose_spec.2
        · rw [dite_eq_right h]
      right_inv := fun p => by
        ext x
        · dsimp only [Function.comp_apply]
          have hex : emb x ∈ Finset.univ.map emb :=
            Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩
          rw [dite_eq_left hex]
          exact congrArg p.1 (emb.injective (Finset.mem_map.mp hex).choose_spec.2)
        · dsimp only
          have hnot : x.1 ∉ Finset.univ.map emb := (Finset.mem_sdiff.mp x.2).2
          rw [dite_eq_right hnot] }
  let eTotal := splitF.trans (Equiv.prodCongr projEquiv (Equiv.refl _))
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.toOuterMeasure_map_apply]
  have hpre : List.ofFn ⁻¹' {seed | P (extractPaddedSeed m l k seed)} =
      {v : Fin N → Bool | P (g v)} := by
    ext v
    exact iff_of_eq (congrArg P (hg_eq v))
  rw [hpre, PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : (∑ v : Fin N → Bool,
      Set.indicator {v | P (g v)} (PMF.uniformOfFintype (Fin N → Bool)) v) =
      ((Finset.univ.filter fun v : Fin N → Bool => P (g v)).card : ENNReal) /
        (Fintype.card (Fin N → Bool) : ENNReal) := by
    simp only [Set.indicator, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
  have hcard_tot : Fintype.card (Fin N → Bool) =
      Fintype.card ((Fin k → BitString l) × BitString k) * Fintype.card (rest → Bool) := by
    rw [Fintype.card_congr eTotal, Fintype.card_prod]
  have hcard_filt : (Finset.univ.filter fun v : Fin N → Bool => P (g v)).card =
      (Finset.univ.filter P).card * Fintype.card (rest → Bool) := by
    have hbij : (Finset.univ.filter fun v : Fin N → Bool => P (g v)).card =
        (Finset.univ.filter fun p : ((Fin k → BitString l) × BitString k) × (rest → Bool) =>
          P p.1).card :=
      Finset.card_nbij eTotal (fun v hv => by
        rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
        exact ⟨Finset.mem_univ _, hv.2⟩)
        (fun _ _ _ _ h => eTotal.injective h)
        (fun p hp => ⟨eTotal.symm p, by
          rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          change P (eTotal (eTotal.symm p)).1
          rw [eTotal.apply_symm_apply]
          exact hp.2, eTotal.apply_symm_apply p⟩)
    rw [hbij]
    have hprod : (Finset.univ.filter fun p :
        ((Fin k → BitString l) × BitString k) × (rest → Bool) => P p.1) =
        (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (rest → Bool)) := by
      ext p; simp
    rw [hprod, Finset.card_product, Finset.card_univ]
  rw [hcard_filt, hcard_tot, Nat.cast_mul, Nat.cast_mul]
  have hpos : (Fintype.card (rest → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_mul_right _ _ hpos

end SharedHelpers

end Papers.arxiv_0810_4840
