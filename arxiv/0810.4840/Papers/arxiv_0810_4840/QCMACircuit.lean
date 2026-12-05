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
public import CslibFrontier.Computability.Circuit.Quantum.Verifier
public import Papers.arxiv_0810_4840.Binomial
public import Papers.arxiv_0810_4840.QCMABase

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Counter
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.Ring

/-!
# Uniform Quantum Verifier Circuit for `PromiseQCMA ≤_R PromiseUQCMA`

This module constructs the polynomial-time uniform quantum verifier `qcmaUniqueVerifier` for the
`PromiseQCMA ≤_R PromiseUQCMA` reduction of Section 5 (`unique_qma.tex:853-914`): given a `QCMA`
verifier `V` with witness bound `polyBound c d`, on each fixed-length query `q : QCMAQuery`
encoding `(a, j, k, seed)` it runs `6 * (l + 3) ^ 2` parallel copies of `amplifyQCMA V` on `(a, y)`
together with a reversible threshold counter, one-hot threshold selector for bin `j`, and affine
hash filter `A y + b = 0` read directly from the input qubits.

## Main definitions

- `qcmaUniqueVerifier`: the uniform quantum verifier family on `encQCMAQuery`.

## Main results

- `acceptProb_qcmaUniqueVerifier_ket`: exact acceptance probability formula
  `if affineHash seed y = 0 then binomTail (6*(l+3)^2) (3*(l+3)*(2*j+3)) p else 0`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Probability Cslib.BitString Cslib.Quantum
  Turing.MultiTapeTM Finset
open scoped BigOperators

section QCMAUniqueCircuit

private def qcmaCopyBase (N l : ℕ) : ℕ := N + l + 1
private def qcmaNumCopies (l : ℕ) : ℕ := 6 * (l + 3) ^ 2
private def qcmaCntBase (N l w₁ : ℕ) : ℕ := qcmaCopyBase N l + qcmaNumCopies l * w₁
private def qcmaSelWire (N l w₁ : ℕ) : ℕ :=
  qcmaCntBase N l w₁ + 1 + (qcmaNumCopies l + 1) * (qcmaNumCopies l + 1)
private def qcmaHashBase (N l w₁ : ℕ) : ℕ := qcmaSelWire N l w₁ + 1
private def qcmaHashOut (N l m w₁ : ℕ) : ℕ := qcmaHashBase N l w₁ + 3 * (m + 2)
private def qcmaFinalWire (N l m w₁ : ℕ) : ℕ := qcmaHashOut N l m w₁ + 1
private def qcmaTotalWidth (N l m w₁ : ℕ) : ℕ := qcmaFinalWire N l m w₁ + 1

private def copyInWitCodes (N W₀ w₁ n l M₂ : ℕ) : List GateCode :=
  (List.range M₂).flatMap fun s =>
    ((List.range n).map fun i => (false, W₀ + s * w₁ + i, [i])) ++
    ((List.range l).map fun i => (false, W₀ + s * w₁ + n + i, [N + i]))

private def shiftedCopiesCodes (W₀ w₁ M₂ : ℕ) (gs : List GateCode) : List GateCode :=
  (List.range M₂).flatMap fun s => gs.map (GateCode.shift (W₀ + s * w₁))

private def selectThreshCodes (n l cntBase M₂ selWire : ℕ) : List GateCode :=
  (List.range (l + 1)).map fun j =>
    (false, selWire, [n + j, Counter.level cntBase (M₂ + 1) M₂ (3 * (l + 3) * (2 * j + 3))])

private def inputRowXorCodes (N n l m hashBase : ℕ) : List GateCode :=
  (List.range (m + 2)).flatMap fun i =>
    (false, hashBase + i, [n + (m + 1) + (m + 2) + (m + 2) * m + i]) ::
      (List.range l).map fun c =>
        (false, hashBase + i, [n + (m + 1) + (m + 2) + i * m + c, N + c])

private def inputRowMaskCodes (n m hashBase : ℕ) : List GateCode :=
  (List.range (m + 2)).flatMap fun i =>
    [(false, hashBase + (m + 2) + i, [n + (m + 1) + i, hashBase + i]),
     (false, hashBase + (m + 2) + i, [])]

private def qcmaPostCodes (N n l m w₁ : ℕ) : List GateCode :=
  Counter.codes (qcmaCntBase N l w₁) (qcmaNumCopies l + 1)
    (fun s => qcmaCopyBase N l + s * w₁) (qcmaNumCopies l) ++
  selectThreshCodes n l (qcmaCntBase N l w₁) (qcmaNumCopies l) (qcmaSelWire N l w₁) ++
  inputRowXorCodes N n l m (qcmaHashBase N l w₁) ++
  inputRowMaskCodes n m (qcmaHashBase N l w₁) ++
  andChainCodes (qcmaHashBase N l w₁ + 2 * (m + 2))
    (fun i => qcmaHashBase N l w₁ + (m + 2) + i) (m + 2) ++
  [(false, qcmaFinalWire N l m w₁, [qcmaSelWire N l w₁, qcmaHashOut N l m w₁])] ++
  GateCode.swapCodes (qcmaFinalWire N l m w₁)

private def qcmaUniqueCodes (N n l m w₁ : ℕ) (gs₁ : List GateCode) : List GateCode :=
  copyInWitCodes N (qcmaCopyBase N l) w₁ n l (qcmaNumCopies l) ++
  shiftedCopiesCodes (qcmaCopyBase N l) w₁ (qcmaNumCopies l) gs₁ ++
  qcmaPostCodes N n l m w₁

private theorem isClassical_copyInWitCodes {N n l m w₁ : ℕ}
    (hnl : n + l ≤ w₁) (hnN : n ≤ N) :
    GateCode.IsClassical (qcmaTotalWidth N l m w₁)
      (copyInWitCodes N (qcmaCopyBase N l) w₁ n l (qcmaNumCopies l)) := by
  have hcnt : qcmaCopyBase N l + qcmaNumCopies l * w₁ < qcmaTotalWidth N l m w₁ := by
    unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut qcmaHashBase qcmaSelWire qcmaCntBase; omega
  refine GateCode.IsClassical.flatMap fun s hs => ?_
  have hs' : s < qcmaNumCopies l := List.mem_range.mp hs
  have hs_le : (s + 1) * w₁ ≤ qcmaNumCopies l * w₁ := Nat.mul_le_mul_right w₁ hs'
  rw [Nat.add_mul, Nat.one_mul] at hs_le
  refine GateCode.IsClassical.append.mpr ⟨?_, ?_⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' : i < n := List.mem_range.mp hi
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]; unfold qcmaCopyBase; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      unfold qcmaCopyBase at *; omega
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' : i < l := List.mem_range.mp hi
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]; unfold qcmaCopyBase; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      unfold qcmaCopyBase at *; omega

private theorem isClassical_inputRowXorCodes {N n l m w₁ : ℕ} (hlm : l ≤ m)
    (hN : N = n + (m + 1) + (m + 2) + (m + 2) * (m + 1)) :
    GateCode.IsClassical (qcmaTotalWidth N l m w₁)
      (inputRowXorCodes N n l m (qcmaHashBase N l w₁)) := by
  have hW₀_lt : qcmaCopyBase N l < qcmaHashBase N l w₁ := by
    unfold qcmaHashBase qcmaSelWire qcmaCntBase; omega
  have hhash_lt : qcmaHashBase N l w₁ + (m + 2) < qcmaTotalWidth N l m w₁ := by
    unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut; omega
  have hprod : (m + 2) * m + (m + 2) = (m + 2) * (m + 1) := by ring
  have hN_lt : N + l < qcmaCopyBase N l := by unfold qcmaCopyBase; omega
  refine GateCode.IsClassical.flatMap fun i hi => ?_
  have hi' : i < m + 2 := List.mem_range.mp hi
  have hb_lt : n + (m + 1) + (m + 2) + (m + 2) * m + i < N := by omega
  refine GateCode.IsClassical.cons.mpr ⟨⟨rfl, by
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega⟩,
    ?_⟩
  intro g hg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  have hc' : c < l := List.mem_range.mp hc
  have ha_lt : n + (m + 1) + (m + 2) + i * m + c < N := by
    have h1 : (i + 1) * m ≤ (m + 2) * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega

private theorem isClassical_inputRowMaskCodes {N n l m w₁ : ℕ}
    (hN : N = n + (m + 1) + (m + 2) + (m + 2) * (m + 1)) :
    GateCode.IsClassical (qcmaTotalWidth N l m w₁)
      (inputRowMaskCodes n m (qcmaHashBase N l w₁)) := by
  have hW₀_lt : qcmaCopyBase N l < qcmaHashBase N l w₁ := by
    unfold qcmaHashBase qcmaSelWire qcmaCntBase; omega
  have hN_lt : N + l < qcmaCopyBase N l := by unfold qcmaCopyBase; omega
  have hhash_lt : qcmaHashBase N l w₁ + 2 * (m + 2) < qcmaTotalWidth N l m w₁ := by
    unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut; omega
  refine GateCode.IsClassical.flatMap fun i hi => ?_
  have hi' : i < m + 2 := List.mem_range.mp hi
  have hk_lt : n + (m + 1) + i < N := by omega
  refine GateCode.IsClassical.cons.mpr ⟨⟨rfl, by
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega⟩,
    GateCode.IsClassical.cons.mpr ⟨⟨rfl, by simp [GateCode.WellFormed]; omega⟩,
      fun _ hg => by simp at hg⟩⟩

private theorem isClassical_qcmaPostCodes {N n l m w₁ : ℕ}
    (hw₁ : 0 < w₁) (hlm : l ≤ m)
    (hN : N = n + (m + 1) + (m + 2) + (m + 2) * (m + 1)) :
    GateCode.IsClassical (qcmaTotalWidth N l m w₁) (qcmaPostCodes N n l m w₁) := by
  have hW₀_pos : 0 < qcmaCopyBase N l := by unfold qcmaCopyBase; omega
  have hord : qcmaCopyBase N l ≤ qcmaCntBase N l w₁ ∧
      qcmaCntBase N l w₁ < qcmaSelWire N l w₁ ∧
      qcmaSelWire N l w₁ < qcmaHashBase N l w₁ ∧
      qcmaHashBase N l w₁ < qcmaHashOut N l m w₁ ∧
      qcmaHashOut N l m w₁ < qcmaFinalWire N l m w₁ ∧
      qcmaFinalWire N l m w₁ < qcmaTotalWidth N l m w₁ := by
    simp only [qcmaTotalWidth, qcmaFinalWire, qcmaHashOut, qcmaHashBase, qcmaSelWire,
      qcmaCntBase, qcmaCopyBase]
    omega
  unfold qcmaPostCodes
  simp only [GateCode.IsClassical.append]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine Counter.isClassical_codes (fun s hs => ?_) (by
      unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut qcmaHashBase qcmaSelWire; omega)
    have hmul : s * w₁ < qcmaNumCopies l * w₁ := Nat.mul_lt_mul_of_pos_right hs hw₁
    unfold qcmaCntBase; omega
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' : j < l + 1 := List.mem_range.mp hj
    have hτ : 3 * (l + 3) * (2 * j + 3) < qcmaNumCopies l + 1 := by
      have h1 : 2 * j + 3 ≤ 2 * (l + 3) := by omega
      have h2 := Nat.mul_le_mul_left (3 * (l + 3)) h1
      have h3 : 3 * (l + 3) * (2 * (l + 3)) = qcmaNumCopies l := by unfold qcmaNumCopies; ring
      omega
    have hlev_lt : Counter.level (qcmaCntBase N l w₁) (qcmaNumCopies l + 1) (qcmaNumCopies l)
        (3 * (l + 3) * (2 * j + 3)) < qcmaSelWire N l w₁ := by
      unfold Counter.level qcmaSelWire
      have : qcmaNumCopies l * (qcmaNumCopies l + 1) + 3 * (l + 3) * (2 * j + 3) <
          (qcmaNumCopies l + 1) * (qcmaNumCopies l + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hnj_lt : n + j < qcmaCntBase N l w₁ := by
      have : n + j < qcmaCopyBase N l := by unfold qcmaCopyBase; omega
      omega
    have hcnt_lt_lev : qcmaCntBase N l w₁ < Counter.level (qcmaCntBase N l w₁)
        (qcmaNumCopies l + 1) (qcmaNumCopies l) (3 * (l + 3) * (2 * j + 3)) := by
      unfold Counter.level; omega
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
  · exact isClassical_inputRowXorCodes hlm hN
  · exact isClassical_inputRowMaskCodes hN
  · exact isClassical_andChainCodes (fun i hi => by omega) (by
      unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut; omega)
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega
  · exact GateCode.isClassical_swapCodes (by omega) hord.2.2.2.2.2

private def qcmaBlock {N l m w₁ : ℕ} (s : Fin (qcmaNumCopies l)) :
    Fin w₁ ↪ Fin (qcmaTotalWidth N l m w₁) :=
  blockEmb (qcmaCopyBase N l + s.val * w₁) (by
    have hs : (s.val + 1) * w₁ ≤ qcmaNumCopies l * w₁ := Nat.mul_le_mul_right w₁ s.isLt
    rw [Nat.add_mul, Nat.one_mul] at hs
    unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut qcmaHashBase qcmaSelWire qcmaCntBase
    omega)

private def qcmaBlocks (N l m w₁ : ℕ) :
    Fin (qcmaNumCopies l) × Fin w₁ ↪ Fin (qcmaTotalWidth N l m w₁) where
  toFun p := qcmaBlock p.1 p.2
  inj' p q h := by
    have hv : p.2.val + (qcmaCopyBase N l + p.1.val * w₁) =
        q.2.val + (qcmaCopyBase N l + q.1.val * w₁) := congrArg Fin.val h
    have heq := Nat.eq_of_add_mul_eq (W := w₁) (a := p.2.val) (a' := q.2.val)
      (b := p.1.val) (b' := q.1.val) p.2.isLt q.2.isLt (by omega)
    exact Prod.ext (Fin.ext heq.2) (Fin.ext heq.1)

private theorem pairwise_qcmaBlock (N l m w₁ : ℕ) :
    ((List.finRange (qcmaNumCopies l)).map
        (qcmaBlock (N := N) (l := l) (m := m) (w₁ := w₁))).Pairwise
      fun e e' => ∀ i i', e i ≠ e' i' := by
  rw [List.pairwise_map]
  refine (List.nodup_finRange _).imp fun {j j'} hjj' i i' h => hjj' ?_
  exact congrArg Prod.fst ((qcmaBlocks N l m w₁).injective (a₁ := (j, i)) (a₂ := (j', i')) h)

private theorem readBit_classicalRun_copyInWitCodes {N n l m w₁ : ℕ}
    (hnl : n + l ≤ w₁) (hnN : n ≤ N) (X : Fin (qcmaTotalWidth N l m w₁) → Bool)
    (hX : ∀ p, qcmaCopyBase N l ≤ p → readBit X p = false) :
    (∀ p < qcmaCopyBase N l,
      readBit (GateCode.classicalRun (copyInWitCodes N (qcmaCopyBase N l) w₁ n l
        (qcmaNumCopies l)) X) p = readBit X p) ∧
    (∀ p, qcmaCntBase N l w₁ ≤ p →
      readBit (GateCode.classicalRun (copyInWitCodes N (qcmaCopyBase N l) w₁ n l
        (qcmaNumCopies l)) X) p = false) ∧
    (∀ s : Fin (qcmaNumCopies l), ∀ i : Fin w₁,
      readBit (GateCode.classicalRun (copyInWitCodes N (qcmaCopyBase N l) w₁ n l
        (qcmaNumCopies l)) X) (qcmaBlock (N := N) (l := l) (m := m) (w₁ := w₁) s i : ℕ) =
      if i.val < n then readBit X i.val
      else if i.val < n + l then readBit X (N + (i.val - n)) else false) := by
  set W₀ := qcmaCopyBase N l
  set M₂ := qcmaNumCopies l
  set gs := copyInWitCodes N W₀ w₁ n l M₂
  have hcl : GateCode.IsClassical (qcmaTotalWidth N l m w₁) gs :=
    isClassical_copyInWitCodes hnl hnN
  have hmem : ∀ g ∈ gs,
      (∃ s < M₂, ∃ i < n, g = (false, W₀ + s * w₁ + i, [i])) ∨
      (∃ s < M₂, ∃ i < l, g = (false, W₀ + s * w₁ + n + i, [N + i])) := by
    intro g hg
    obtain ⟨s, hs, hg⟩ := List.mem_flatMap.mp hg
    have hs' : s < M₂ := List.mem_range.mp hs
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact Or.inl ⟨s, hs', i, List.mem_range.mp hi, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact Or.inr ⟨s, hs', i, List.mem_range.mp hi, rfl⟩
  have hread : ∀ g ∈ gs, ∀ g' ∈ gs, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    have hW₀_def : W₀ = N + l + 1 := rfl
    have hg_ge : W₀ ≤ g.2.1 := by
      rcases hmem g hg with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp <;> omega
    rcases hmem g' hg' with ⟨_, _, i', hi', rfl⟩ | ⟨_, _, i', hi', rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hnd : (gs.map GateCode.target).Nodup := by
    dsimp only [gs]
    unfold copyInWitCodes
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun s _ => ?_, ?_⟩
    · rw [List.map_append, List.map_map, List.map_map]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.nodup_range.map fun i₁ i₂ h => by simp at h; omega
      · exact List.nodup_range.map fun i₁ i₂ h => by simp at h; omega
      · intro a ha b hb hab
        obtain ⟨i₁, hi₁, rfl⟩ := List.mem_map.mp ha
        obtain ⟨i₂, hi₂, rfl⟩ := List.mem_map.mp hb
        have := List.mem_range.mp hi₁
        have := List.mem_range.mp hi₂
        simp only [Function.comp_apply, GateCode.target_mk] at hab
        omega
    · refine List.nodup_range.pairwise_of_forall_ne fun s₁ _ s₂ _ hne => ?_
      dsimp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      intro a ha b hb hab
      rw [List.map_append, List.mem_append] at ha hb
      have hpos : ∀ {x s}, x ∈ List.map (GateCode.target ∘ fun i => (false, W₀ + s * w₁ + i, [i]))
          (List.range n) ∨
          x ∈ List.map (GateCode.target ∘ fun i => (false, W₀ + s * w₁ + n + i, [N + i]))
            (List.range l) → ∃ r < w₁, x = W₀ + s * w₁ + r := by
        rintro x s (hx | hx)
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          exact ⟨i, by have := List.mem_range.mp hi; omega, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          exact ⟨n + i, by have := List.mem_range.mp hi; omega, by simp; omega⟩
      obtain ⟨r₁, hr₁, rfl⟩ := hpos (by simpa [List.map_map] using ha)
      obtain ⟨r₂, hr₂, rfl⟩ := hpos (by simpa [List.map_map] using hb)
      have := Nat.eq_of_add_mul_eq (W := w₁) (a := r₁) (a' := r₂) (b := s₁) (b' := s₂)
        hr₁ hr₂ (by omega)
      exact hne this.2
  have hlt_all : ∀ g ∈ gs, GateCode.target g < qcmaTotalWidth N l m w₁ := fun g hg => by
    have hwf := (hcl g hg).2
    have hf := (hcl g hg).1
    rcases g with ⟨b, t, cs⟩
    dsimp only at hf
    subst hf
    exact hwf.2.2 t (List.mem_cons_self ..)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun s i => ?_⟩
  · refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
    rcases hmem g hg with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp <;> omega
  · have hcnt_def : qcmaCntBase N l w₁ = W₀ + M₂ * w₁ := rfl
    rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) X, hX p (by omega)]
    rcases hmem g hg with ⟨s, hs, i, hi, rfl⟩ | ⟨s, hs, i, hi, rfl⟩
    · have hmul : (s + 1) * w₁ ≤ M₂ * w₁ := Nat.mul_le_mul_right w₁ hs
      rw [Nat.add_mul, Nat.one_mul] at hmul
      simp only [GateCode.target_mk]; omega
    · have hmul : (s + 1) * w₁ ≤ M₂ * w₁ := Nat.mul_le_mul_right w₁ hs
      rw [Nat.add_mul, Nat.one_mul] at hmul
      simp only [GateCode.target_mk]; omega
  · have hblk_val : (qcmaBlock (N := N) (l := l) (m := m) (w₁ := w₁) s i : ℕ) =
        W₀ + s.val * w₁ + i.val := by
      simp [qcmaBlock, blockEmb_apply_val, W₀]; omega
    rw [hblk_val]
    by_cases h1 : i.val < n
    · rw [ite_eq_left h1]
      have hg : ((false, W₀ + s.val * w₁ + i.val, [i.val]) : GateCode) ∈ gs := by
        dsimp only [gs]; unfold copyInWitCodes
        refine List.mem_flatMap.mpr ⟨s.val, List.mem_range.mpr s.isLt, List.mem_append_left _ ?_⟩
        exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr h1, rfl⟩
      have hrb := GateCode.readBit_classicalRun_of_mem hlt_all hnd hread X hg
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true] at hrb
      rw [hrb, hX _ (by omega), Bool.false_xor]
    · rw [ite_eq_right h1]
      by_cases h2 : i.val < n + l
      · rw [ite_eq_left h2]
        have hg : ((false, W₀ + s.val * w₁ + n + (i.val - n), [N + (i.val - n)]) : GateCode) ∈
            gs := by
          dsimp only [gs]; unfold copyInWitCodes
          refine List.mem_flatMap.mpr ⟨s.val, List.mem_range.mpr s.isLt, List.mem_append_right _ ?_⟩
          exact List.mem_map.mpr ⟨i.val - n, List.mem_range.mpr (by omega), rfl⟩
        have hrb := GateCode.readBit_classicalRun_of_mem hlt_all hnd hread X hg
        simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
          Bool.and_true] at hrb
        have haddr : W₀ + s.val * w₁ + n + (i.val - n) = W₀ + s.val * w₁ + i.val := by omega
        rw [haddr] at hrb
        rw [hrb, hX _ (by omega), Bool.false_xor]
      · rw [ite_eq_right h2]
        rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) X, hX _ (by omega)]
        rcases hmem g hg with ⟨s', _, i', hi', rfl⟩ | ⟨s', _, i', hi', rfl⟩
        · simp only [GateCode.target_mk]
          intro heq
          have := Nat.eq_of_add_mul_eq (W := w₁) (a := i') (a' := i.val) (b := s') (b' := s.val)
            (show i' < w₁ by omega) i.isLt (by omega)
          omega
        · simp only [GateCode.target_mk]
          intro heq
          have := Nat.eq_of_add_mul_eq (W := w₁) (a := n + i') (a' := i.val) (b := s')
            (b' := s.val) (show n + i' < w₁ by omega) i.isLt (by omega)
          omega

private theorem readBit_classicalRun_qcmaPostCodes {α : Type} {encA : α ↪ List Bool} {c d : ℕ}
    (q : QCMAQuery encA c d) {l w₁ : ℕ} (hw₁ : 0 < w₁)
    (hlm : l ≤ polyBound c d (encA q.inst).length) (hql : q.bin ≤ l)
    (Y : Fin (qcmaTotalWidth (encQCMAQuery encA c d q).length l
      (polyBound c d (encA q.inst).length) w₁) → Bool)
    (y : Fin l → Bool)
    (hYpre : ∀ p < (encQCMAQuery encA c d q).length,
      readBit Y p = (encQCMAQuery encA c d q).getD p false)
    (hYwit : ∀ i : Fin l, readBit Y ((encQCMAQuery encA c d q).length + i.val) = y i)
    (hYhi : ∀ p, qcmaCntBase (encQCMAQuery encA c d q).length l w₁ ≤ p → readBit Y p = false) :
    readBit (GateCode.classicalRun (qcmaPostCodes (encQCMAQuery encA c d q).length
      (encA q.inst).length l (polyBound c d (encA q.inst).length) w₁) Y) 0 =
      (decide (3 * (l + 3) * (2 * q.bin + 3) <
        Counter.count Y (fun s => qcmaCopyBase (encQCMAQuery encA c d q).length l + s * w₁)
          (qcmaNumCopies l)) &&
       decide (LinearHash.affineHash
         (extractPaddedSeed (polyBound c d (encA q.inst).length) l q.hashRows q.seed) y = 0)) := by
  let n := (encA q.inst).length
  let m := polyBound c d n
  let N := (encQCMAQuery encA c d q).length
  have hN : N = n + (m + 1) + (m + 2) + (m + 2) * (m + 1) := length_encQCMAQuery q
  have hcl_post := isClassical_qcmaPostCodes (N := N) (n := n) (l := l) (m := m) (w₁ := w₁)
    hw₁ hlm hN
  let gsCnt := Counter.codes (qcmaCntBase N l w₁) (qcmaNumCopies l + 1)
    (fun s => qcmaCopyBase N l + s * w₁) (qcmaNumCopies l)
  let gsSel := selectThreshCodes n l (qcmaCntBase N l w₁) (qcmaNumCopies l) (qcmaSelWire N l w₁)
  let gsXor := inputRowXorCodes N n l m (qcmaHashBase N l w₁)
  let gsMask := inputRowMaskCodes n m (qcmaHashBase N l w₁)
  let gsAnd := andChainCodes (qcmaHashBase N l w₁ + 2 * (m + 2))
    (fun i => qcmaHashBase N l w₁ + (m + 2) + i) (m + 2)
  let gsFinal : List GateCode :=
    [(false, qcmaFinalWire N l m w₁, [qcmaSelWire N l w₁, qcmaHashOut N l m w₁])]
  let Y₁ := GateCode.classicalRun gsCnt Y
  let Y₂ := GateCode.classicalRun gsSel Y₁
  let Y₃ := GateCode.classicalRun gsXor Y₂
  let Y₄ := GateCode.classicalRun gsMask Y₃
  let Y₅ := GateCode.classicalRun gsAnd Y₄
  let Y₆ := GateCode.classicalRun gsFinal Y₅
  have hrun_eq : GateCode.classicalRun (qcmaPostCodes N n l m w₁) Y =
      GateCode.classicalRun (GateCode.swapCodes (qcmaFinalWire N l m w₁)) Y₆ := by
    simp only [qcmaPostCodes, GateCode.classicalRun_append, Y₆, Y₅, Y₄, Y₃, Y₂, Y₁, gsCnt, gsSel,
      gsXor, gsMask, gsAnd, gsFinal]
  have hbit_bin : ∀ j < m + 1, readBit Y (n + j) = decide (j = q.bin) := by
    intro j hj
    rw [hYpre (n + j) (by omega)]
    simp only [encQCMAQuery_apply, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n + j - n = j by omega,
      List.getElem?_append_left (by rw [length_oneHotBits (Nat.lt_succ_of_le q.bin_le)]; exact hj),
      ← List.getD_eq_getElem?_getD]
    exact getD_oneHotBits (Nat.lt_succ_of_le q.bin_le) hj
  have hbit_k : ∀ i < m + 2, readBit Y (n + (m + 1) + i) = decide (i < q.hashRows) := by
    intro i hi
    rw [hYpre (n + (m + 1) + i) (by omega)]
    simp only [encQCMAQuery_apply, List.append_assoc, List.getD_eq_getElem?_getD]
    have hoh_len : (oneHotBits (m + 1) q.bin).length = m + 1 :=
      length_oneHotBits (Nat.lt_succ_of_le q.bin_le)
    rw [List.getElem?_append_right (by omega),
      show n + (m + 1) + i - n = (m + 1) + i by omega,
      List.getElem?_append_right (by rw [hoh_len]; omega),
      show (m + 1) + i - (oneHotBits (m + 1) q.bin).length = i by rw [hoh_len]; omega,
      List.getElem?_append_left (by rw [length_unaryPadBits q.hashRows_le]; exact hi),
      ← List.getD_eq_getElem?_getD]
    exact getD_unaryPadBits q.hashRows_le hi
  have hbit_seed : ∀ idx < (m + 2) * (m + 1),
      readBit Y (n + (m + 1) + (m + 2) + idx) = q.seed.getD idx false := by
    intro idx hidx
    rw [hYpre (n + (m + 1) + (m + 2) + idx) (by omega)]
    simp only [encQCMAQuery_apply, List.append_assoc, List.getD_eq_getElem?_getD]
    have hoh_len : (oneHotBits (m + 1) q.bin).length = m + 1 :=
      length_oneHotBits (Nat.lt_succ_of_le q.bin_le)
    have hup_len : (unaryPadBits (m + 2) q.hashRows).length = m + 2 :=
      length_unaryPadBits q.hashRows_le
    rw [List.getElem?_append_right (by omega),
      show n + (m + 1) + (m + 2) + idx - n = (m + 1) + (m + 2) + idx by omega,
      List.getElem?_append_right (by rw [hoh_len]; omega),
      show (m + 1) + (m + 2) + idx - (oneHotBits (m + 1) q.bin).length = (m + 2) + idx by
        rw [hoh_len]; omega,
      List.getElem?_append_right (by rw [hup_len]; omega),
      show (m + 2) + idx - (unaryPadBits (m + 2) q.hashRows).length = idx by
        rw [hup_len]; omega]
  -- Step 1: Counter `Y₁`
  have hcnt_src : ∀ s < qcmaNumCopies l, qcmaCopyBase N l + s * w₁ < qcmaCntBase N l w₁ := by
    intro s hs; have := Nat.mul_lt_mul_of_pos_right hs hw₁; unfold qcmaCntBase; omega
  have hcnt_res := Counter.readBit_classicalRun_codes (N := qcmaTotalWidth N l m w₁)
    (T := qcmaNumCopies l + 1) hcnt_src (by
      simp only [qcmaTotalWidth, qcmaFinalWire, qcmaHashOut, qcmaHashBase, qcmaSelWire]; omega)
    Y hYhi
  have hY₁_hi : ∀ p, qcmaSelWire N l w₁ ≤ p → readBit Y₁ p = false := fun p hp => by
    have hsel_ge : qcmaCntBase N l w₁ ≤ qcmaSelWire N l w₁ := by unfold qcmaSelWire; omega
    rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y, hYhi p (hsel_ge.trans hp)]
    dsimp only [gsCnt] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [GateCode.target_mk]; unfold qcmaSelWire at hp; omega
    · obtain ⟨s, hs, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      have hs' := List.mem_range.mp hs
      have hi' := List.mem_range.mp hi
      have hmul : (s + 1) * (qcmaNumCopies l + 1) + i <
          (qcmaNumCopies l + 1) * (qcmaNumCopies l + 1) := by
        have h1 : (s + 1 + 1) * (qcmaNumCopies l + 1) ≤
            (qcmaNumCopies l + 1) * (qcmaNumCopies l + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rcases List.mem_cons.mp hg with rfl | hg
      · simp only [GateCode.target_mk, Counter.level]; unfold qcmaSelWire at hp; omega
      · rcases List.mem_cons.mp hg with rfl | hg
        · simp only [GateCode.target_mk, Counter.level]; unfold qcmaSelWire at hp; omega
        · obtain rfl := List.mem_singleton.mp hg
          simp only [GateCode.target_mk, Counter.level]; unfold qcmaSelWire at hp; omega
  -- Step 2: Threshold selector `Y₂`
  have hcl_sel : GateCode.IsClassical (qcmaTotalWidth N l m w₁) gsSel := by
    unfold qcmaPostCodes at hcl_post
    simp only [GateCode.IsClassical.append] at hcl_post
    exact hcl_post.1.1.1.1.1.2
  have hsel_read : ∀ g ∈ gsSel, ∀ g' ∈ gsSel, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg'
    have hj'' : j' < l + 1 := List.mem_range.mp hj'
    have hτ : 3 * (l + 3) * (2 * j' + 3) < qcmaNumCopies l + 1 := by
      have h1 : 2 * j' + 3 ≤ 2 * (l + 3) := by omega
      have h2 := Nat.mul_le_mul_left (3 * (l + 3)) h1
      have h3 : 3 * (l + 3) * (2 * (l + 3)) = qcmaNumCopies l := by unfold qcmaNumCopies; ring
      omega
    have hlev : Counter.level (qcmaCntBase N l w₁) (qcmaNumCopies l + 1) (qcmaNumCopies l)
        (3 * (l + 3) * (2 * j' + 3)) < qcmaSelWire N l w₁ := by
      unfold Counter.level qcmaSelWire
      have : qcmaNumCopies l * (qcmaNumCopies l + 1) + 3 * (l + 3) * (2 * j' + 3) <
          (qcmaNumCopies l + 1) * (qcmaNumCopies l + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hnj : n + j' < qcmaSelWire N l w₁ := by
      unfold qcmaSelWire qcmaCntBase qcmaCopyBase; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hY₂_sel : readBit Y₂ (qcmaSelWire N l w₁) =
      decide (3 * (l + 3) * (2 * q.bin + 3) <
        Counter.count Y (fun s => qcmaCopyBase N l + s * w₁) (qcmaNumCopies l)) := by
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcl_sel hsel_read]
    dsimp only [gsSel]
    rw [selectThreshCodes, List.foldl_map, hY₁_hi _ le_rfl]
    rw [GateCode.foldl_xor_range (l + 1) q.bin _ _ fun j hj hne => by
      have hnj_lt : n + j < qcmaCntBase N l w₁ := by unfold qcmaCntBase qcmaCopyBase; omega
      simp only [GateCode.target_mk, GateCode.controls_mk, decide_true, Bool.true_and,
        List.all_cons, List.all_nil, Bool.and_true]
      dsimp only [Y₁, gsCnt]
      rw [hcnt_res.1 (n + j) hnj_lt, hbit_bin j (lt_of_lt_of_le hj (Nat.succ_le_succ hlm)),
        decide_eq_false hne, Bool.false_and]]
    have hτ_lt : 3 * (l + 3) * (2 * q.bin + 3) < qcmaNumCopies l + 1 := by
      have h1 : 2 * q.bin + 3 ≤ 2 * (l + 3) := by omega
      have h2 := Nat.mul_le_mul_left (3 * (l + 3)) h1
      have h3 : 3 * (l + 3) * (2 * (l + 3)) = qcmaNumCopies l := by unfold qcmaNumCopies; ring
      omega
    have hnq_lt : n + q.bin < qcmaCntBase N l w₁ := by unfold qcmaCntBase qcmaCopyBase; omega
    simp only [Nat.lt_succ_of_le hql, GateCode.target_mk, GateCode.controls_mk, decide_true,
      Bool.true_and, Bool.false_xor, List.all_cons, List.all_nil, Bool.and_true]
    dsimp only [Y₁, gsCnt]
    rw [hcnt_res.1 (n + q.bin) hnq_lt, hbit_bin q.bin (Nat.lt_succ_of_le (hql.trans hlm)),
      decide_eq_true_eq.mpr rfl, Bool.true_and, hcnt_res.2 _ hτ_lt]
  have hY₂_ne : ∀ p, p ≠ qcmaSelWire N l w₁ → readBit Y₂ p = readBit Y₁ p := fun p hp =>
    GateCode.readBit_classicalRun_of_forall_ne (fun g hg => by
      dsimp only [gsSel] at hg; unfold selectThreshCodes at hg
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact hp.symm) Y₁
  have hY₂_lt_W₀ : ∀ p < qcmaCopyBase N l, readBit Y₂ p = readBit Y p := fun p hp => by
    have h1 : p ≠ qcmaSelWire N l w₁ := by unfold qcmaSelWire qcmaCntBase; omega
    have h2 : p < qcmaCntBase N l w₁ := by unfold qcmaCntBase; omega
    rw [hY₂_ne p h1, hcnt_res.1 p h2]
  -- Step 3: Row XORs `Y₃`
  have hcl_xor : GateCode.IsClassical (qcmaTotalWidth N l m w₁) gsXor :=
    isClassical_inputRowXorCodes hlm hN
  have hxor_read : ∀ g ∈ gsXor, ∀ g' ∈ gsXor, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨i', hi', hg'⟩ := List.mem_flatMap.mp hg'
    have hg_ge : qcmaHashBase N l w₁ ≤ g.2.1 := by
      rcases List.mem_cons.mp hg with rfl | hg
      · simp
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp
    have hprod : (m + 2) * m + (m + 2) = (m + 2) * (m + 1) := by ring
    have hi'' := List.mem_range.mp hi'
    have hW₀_lt : qcmaCopyBase N l < qcmaHashBase N l w₁ := by
      unfold qcmaHashBase qcmaSelWire qcmaCntBase; omega
    rcases List.mem_cons.mp hg' with rfl | hg'
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; unfold qcmaCopyBase at hW₀_lt; omega
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg'
      have hc' := List.mem_range.mp hc
      have h1 : (i' + 1) * m ≤ (m + 2) * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false]; unfold qcmaCopyBase at hW₀_lt; omega
  have hY₃_row : ∀ i < m + 2,
      readBit Y₃ (qcmaHashBase N l w₁ + i) =
        q.seed.getD ((m + 2) * m + i) false +
          ∑ c : Fin l, q.seed.getD (i * m + c.val) false * y c := by
    intro i hi
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcl_xor hxor_read]
    dsimp only [gsXor]
    rw [inputRowXorCodes, List.foldl_flatMap]
    have hinit0 : readBit Y₂ (qcmaHashBase N l w₁ + i) = false := by
      have hne : qcmaHashBase N l w₁ + i ≠ qcmaSelWire N l w₁ := by unfold qcmaHashBase; omega
      rw [hY₂_ne _ hne, hY₁_hi _ (by unfold qcmaHashBase; omega)]
    rw [hinit0]
    have hinner : ∀ (b : Bool) (i' : ℕ), i' < m + 2 →
        ((false, qcmaHashBase N l w₁ + i', [n + (m + 1) + (m + 2) + (m + 2) * m + i']) ::
          (List.range l).map fun c =>
            (false, qcmaHashBase N l w₁ + i', [n + (m + 1) + (m + 2) + i' * m + c, N + c])).foldl
          (fun b g => b ^^ (decide (qcmaHashBase N l w₁ + i = g.2.1) && g.2.2.all (readBit Y₂))) b =
        (b ^^ (decide (i' = i) &&
          (q.seed.getD ((m + 2) * m + i') false +
            ∑ c : Fin l, q.seed.getD (i' * m + c.val) false * y c))) := by
      intro b i' hi'
      rw [List.foldl_cons, List.foldl_map]
      by_cases hEq : i' = i
      · subst hEq
        simp only [decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
        have hprod : (m + 2) * m + (m + 2) = (m + 2) * (m + 1) := by ring
        have hb_lt : n + (m + 1) + (m + 2) + (m + 2) * m + i' < qcmaCopyBase N l := by
          unfold qcmaCopyBase; omega
        rw [hY₂_lt_W₀ _ hb_lt, Nat.add_assoc (n + (m + 1) + (m + 2)),
          hbit_seed ((m + 2) * m + i') (by omega)]
        rw [foldl_xor_range_eq_add_sum l (b ^^ q.seed.getD ((m + 2) * m + i') false)]
        rw [← Bool.add_eq_xor, add_assoc]
        congr 1
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun c _ => ?_
        have h1 : (i' + 1) * m ≤ (m + 2) * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hc_lt : c.val < m := lt_of_lt_of_le c.isLt hlm
        have ha_lt : n + (m + 1) + (m + 2) + i' * m + c.val < qcmaCopyBase N l := by
          unfold qcmaCopyBase; omega
        have hNc_lt : N + c.val < qcmaCopyBase N l := by unfold qcmaCopyBase; omega
        rw [hY₂_lt_W₀ _ ha_lt, hY₂_lt_W₀ _ hNc_lt, Nat.add_assoc (n + (m + 1) + (m + 2)),
          hbit_seed (i' * m + c.val) (by omega), hYwit c]
        rfl
      · have hne : qcmaHashBase N l w₁ + i ≠ qcmaHashBase N l w₁ + i' := by omega
        simp only [decide_eq_false hne, decide_eq_false hEq, Bool.false_and, Bool.xor_false]
        have hkeep : ∀ (L : List ℕ) (x : Bool), L.foldl (fun acc _ => acc) x = x := by
          intro L; induction L with
          | nil => intro x; rfl
          | cons _ _ ih => intro x; exact ih x
        exact hkeep (List.range l) b
    have hfold_congr :
        (List.range (m + 2)).foldl (fun b i' =>
          (((false, qcmaHashBase N l w₁ + i', [n + (m + 1) + (m + 2) + (m + 2) * m + i']) ::
            (List.range l).map fun c =>
              (false, qcmaHashBase N l w₁ + i', [n + (m + 1) + (m + 2) + i' * m + c, N + c])) :
            List GateCode).foldl
            (fun b g => b ^^ (decide (qcmaHashBase N l w₁ + i = g.2.1) &&
              g.2.2.all (readBit Y₂))) b)
          false =
        (List.range (m + 2)).foldl (fun b i' => b ^^ (decide (i' = i) &&
          (q.seed.getD ((m + 2) * m + i') false +
            ∑ c : Fin l, q.seed.getD (i' * m + c.val) false * y c))) false :=
      List.foldl_ext _ _ _ fun b i' hi' => hinner b i' (List.mem_range.mp hi')
    rw [hfold_congr]
    rw [GateCode.foldl_xor_range (m + 2) i _ _ fun i' _ hne => by simp [hne]]
    simp [hi]
  have hY₃_ne : ∀ p, (p < qcmaHashBase N l w₁ ∨ qcmaHashBase N l w₁ + (m + 2) ≤ p) →
      readBit Y₃ p = readBit Y₂ p := by
    intro p hp
    refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y₂
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have hi' := List.mem_range.mp hi
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [GateCode.target_mk]; omega
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp only [GateCode.target_mk]; omega
  -- Step 4: Row mask & negate `Y₄`
  have hcl_mask : GateCode.IsClassical (qcmaTotalWidth N l m w₁) gsMask :=
    isClassical_inputRowMaskCodes hN
  have hmask_read : ∀ g ∈ gsMask, ∀ g' ∈ gsMask, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨i', hi', hg'⟩ := List.mem_flatMap.mp hg'
    have hi'' := List.mem_range.mp hi'
    have hW₀_lt : qcmaCopyBase N l < qcmaHashBase N l w₁ := by
      unfold qcmaHashBase qcmaSelWire qcmaCntBase; omega
    have hk_lt : n + (m + 1) + i' < qcmaHashBase N l w₁ := by unfold qcmaCopyBase at hW₀_lt; omega
    have hg_ge : qcmaHashBase N l w₁ + (m + 2) ≤ g.2.1 := by
      rcases List.mem_cons.mp hg with rfl | hg
      · simp
      · obtain rfl := List.mem_singleton.mp hg; simp
    rcases List.mem_cons.mp hg' with rfl | hg'
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · obtain rfl := List.mem_singleton.mp hg'; simp
  have hY₄_good : ∀ i < m + 2,
      readBit Y₄ (qcmaHashBase N l w₁ + (m + 2) + i) =
        !(decide (i < q.hashRows) &&
          (q.seed.getD ((m + 2) * m + i) false +
            ∑ c : Fin l, q.seed.getD (i * m + c.val) false * y c)) := by
    intro i hi
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcl_mask hmask_read]
    dsimp only [gsMask]
    rw [inputRowMaskCodes, List.foldl_flatMap]
    have hinit0 : readBit Y₃ (qcmaHashBase N l w₁ + (m + 2) + i) = false := by
      rw [hY₃_ne _ (Or.inr (by omega)), hY₂_ne _ (by unfold qcmaHashBase; omega),
        hY₁_hi _ (by unfold qcmaHashBase; omega)]
    rw [hinit0]
    have hinner : ∀ (b : Bool) (i' : ℕ), i' < m + 2 →
        ([(false, qcmaHashBase N l w₁ + (m + 2) + i',
            [n + (m + 1) + i', qcmaHashBase N l w₁ + i']),
          (false, qcmaHashBase N l w₁ + (m + 2) + i', [])] : List GateCode).foldl
          (fun b g => b ^^ (decide (qcmaHashBase N l w₁ + (m + 2) + i = g.2.1) &&
            g.2.2.all (readBit Y₃))) b =
        (b ^^ (decide (i' = i) &&
          !(decide (i' < q.hashRows) &&
            (q.seed.getD ((m + 2) * m + i') false +
              ∑ c : Fin l, q.seed.getD (i' * m + c.val) false * y c)))) := by
      intro b i' hi'
      simp only [List.foldl_cons, List.foldl_nil, List.all_cons, List.all_nil, Bool.and_true]
      by_cases hEq : i' = i
      · subst hEq
        have hk_lt : n + (m + 1) + i' < qcmaCopyBase N l := by unfold qcmaCopyBase; omega
        have hk_lt_hb : n + (m + 1) + i' < qcmaHashBase N l w₁ := by
          unfold qcmaHashBase qcmaSelWire qcmaCntBase; omega
        simp only [decide_true, Bool.true_and]
        rw [hY₃_ne _ (Or.inl hk_lt_hb), hY₂_lt_W₀ _ hk_lt, hbit_k i' hi', hY₃_row i' hi']
        cases (decide (i' < q.hashRows) &&
            (q.seed.getD ((m + 2) * m + i') false +
              ∑ c : Fin l, q.seed.getD (i' * m + c.val) false * y c)) <;>
          cases b <;> rfl
      · have hne : qcmaHashBase N l w₁ + (m + 2) + i ≠ qcmaHashBase N l w₁ + (m + 2) + i' := by
          omega
        simp only [decide_eq_false hne, decide_eq_false hEq, Bool.false_and, Bool.xor_false]
    have hfold_congr :
        (List.range (m + 2)).foldl (fun b i' =>
          ([(false, qcmaHashBase N l w₁ + (m + 2) + i',
              [n + (m + 1) + i', qcmaHashBase N l w₁ + i']),
            (false, qcmaHashBase N l w₁ + (m + 2) + i', [])] : List GateCode).foldl
            (fun b g => b ^^ (decide (qcmaHashBase N l w₁ + (m + 2) + i = g.2.1) &&
              g.2.2.all (readBit Y₃))) b) false =
        (List.range (m + 2)).foldl (fun b i' => b ^^ (decide (i' = i) &&
          !(decide (i' < q.hashRows) &&
            (q.seed.getD ((m + 2) * m + i') false +
              ∑ c : Fin l, q.seed.getD (i' * m + c.val) false * y c)))) false :=
      List.foldl_ext _ _ _ fun b i' hi' => hinner b i' (List.mem_range.mp hi')
    rw [hfold_congr]
    rw [GateCode.foldl_xor_range (m + 2) i _ _ fun i' _ hne => by simp [hne]]
    simp [hi]
  have hY₄_ne : ∀ p, (p < qcmaHashBase N l w₁ + (m + 2) ∨ qcmaHashBase N l w₁ + 2 * (m + 2) ≤ p) →
      readBit Y₄ p = readBit Y₃ p := by
    intro p hp
    refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y₃
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have hi' := List.mem_range.mp hi
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [GateCode.target_mk]; omega
    · obtain rfl := List.mem_singleton.mp hg; simp only [GateCode.target_mk]; omega
  -- Step 5: Conjunction chain `Y₅`
  have hY₄_hi : ∀ p, qcmaHashBase N l w₁ + 2 * (m + 2) ≤ p → readBit Y₄ p = false := fun p hp => by
    rw [hY₄_ne p (Or.inr hp), hY₃_ne p (Or.inr (by omega)),
      hY₂_ne p (by unfold qcmaHashBase at hp; omega),
      hY₁_hi p (by unfold qcmaHashBase at hp; omega)]
  have hand_res := readBit_classicalRun_andChainCodes (N := qcmaTotalWidth N l m w₁)
    (base := qcmaHashBase N l w₁ + 2 * (m + 2))
    (src := fun i => qcmaHashBase N l w₁ + (m + 2) + i) (k := m + 2)
    (fun i hi => by omega) (by unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut; omega) Y₄ hY₄_hi
  have hhashOut_eq : qcmaHashBase N l w₁ + 2 * (m + 2) + (m + 2) = qcmaHashOut N l m w₁ := by
    unfold qcmaHashOut; omega
  have hY₅_hash : readBit Y₅ (qcmaHashOut N l m w₁) =
      decide (LinearHash.affineHash (extractPaddedSeed m l q.hashRows q.seed) y = 0) := by
    rw [← hhashOut_eq, hand_res.2]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h
      funext i
      have hi := h i.val (lt_of_lt_of_le i.isLt q.hashRows_le)
      rw [hY₄_good i.val (lt_of_lt_of_le i.isLt q.hashRows_le)] at hi
      simp only [i.isLt, decide_true, Bool.true_and, Bool.not_eq_true'] at hi
      change (∑ c : Fin l, q.seed.getD (i.val * m + c.val) false * y c) +
        q.seed.getD ((m + 2) * m + i.val) false = false
      rw [add_comm]; exact hi
    · intro h i hi
      rw [hY₄_good i hi]
      by_cases hik : i < q.hashRows
      · have h0 := congrFun h ⟨i, hik⟩
        change (∑ c : Fin l, q.seed.getD (i * m + c.val) false * y c) +
          q.seed.getD ((m + 2) * m + i) false = false at h0
        rw [add_comm] at h0
        simp only [hik, decide_true, Bool.true_and]
        rw [h0]; rfl
      · simp [hik]
  have hY₅_sel : readBit Y₅ (qcmaSelWire N l w₁) =
      decide (3 * (l + 3) * (2 * q.bin + 3) <
        Counter.count Y (fun s => qcmaCopyBase N l + s * w₁) (qcmaNumCopies l)) := by
    rw [hand_res.1 (qcmaSelWire N l w₁) (by unfold qcmaHashBase; omega),
      hY₄_ne _ (Or.inl (by unfold qcmaHashBase; omega)),
      hY₃_ne _ (Or.inl (by unfold qcmaHashBase; omega)), hY₂_sel]
  have hY₅_final : readBit Y₅ (qcmaFinalWire N l m w₁) = false := by
    rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg => ?_) Y₄,
      hY₄_hi _ (by unfold qcmaFinalWire qcmaHashOut; omega)]
    have hle := (target_mem_andChainCodes hg).2
    unfold qcmaFinalWire qcmaHashOut; omega
  -- Step 6: Final AND + swap into qubit `0`
  rw [hrun_eq, GateCode.readBit_classicalRun_swapCodes (N := qcmaTotalWidth N l m w₁) (by
    unfold qcmaFinalWire qcmaHashOut qcmaHashBase; omega)
    (by unfold qcmaTotalWidth; omega)]
  dsimp only [Y₆, gsFinal]
  rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
  simp only [GateCode.target_mk, GateCode.controls_mk,
    show qcmaFinalWire N l m w₁ < qcmaTotalWidth N l m w₁ by unfold qcmaTotalWidth; omega,
    and_true, decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
    hY₅_final, Bool.false_xor, hY₅_sel, hY₅_hash]
  rfl

/-- The uniform quantum verifier for the `PromiseQCMA ≤_R PromiseUQCMA` reduction: given base
verifier `V` with witness bound `polyBound c d`, on valid query lengths `N = qcmaQueryLen c d n`
it runs `qcmaUniqueCodes` on `amplifyQCMA V`, and on non-query lengths it runs the empty circuit. -/
def qcmaUniqueVerifier (V : UniformVerifierFamily) (c d : ℕ)
    (hbound : ∀ n, V.witnessLength n ≤ polyBound c d n) : UniformVerifierFamily where
  width N :=
    qcmaTotalWidth N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
      (polyBound c d (recoverBaseLen c d N)) ((amplifyQCMA V).width (recoverBaseLen c d N))
  gates N :=
    if qcmaQueryLen c d (recoverBaseLen c d N) == N then
      qcmaUniqueCodes N (recoverBaseLen c d N)
        ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
        (polyBound c d (recoverBaseLen c d N))
        ((amplifyQCMA V).width (recoverBaseLen c d N))
        ((amplifyQCMA V).gates (recoverBaseLen c d N))
    else []
  witnessLength N := (amplifyQCMA V).witnessLength (recoverBaseLen c d N)
  computableInPolyTime_width := by
    have hrec := computableInPolyTime_recoverBaseLen c d
    have hpb := computableInPolyTime_polyBound c d
    have hw := (amplifyQCMA V).computableInPolyTime_width
    have hl := (amplifyQCMA V).computableInPolyTime_witnessLength
    simp only [qcmaTotalWidth, qcmaFinalWire, qcmaHashOut, qcmaHashBase, qcmaSelWire,
      qcmaCntBase, qcmaCopyBase, qcmaNumCopies]
    fun_prop
  computableInPolyTime_gates := by
    have hrec := computableInPolyTime_recoverBaseLen c d
    have hql := computableInPolyTime_qcmaQueryLen c d
    have hpb := computableInPolyTime_polyBound c d
    have hw := (amplifyQCMA V).computableInPolyTime_width
    have hl := (amplifyQCMA V).computableInPolyTime_witnessLength
    have hg := (amplifyQCMA V).computableInPolyTime_gates
    have hshift (o : ℕ) : GateCode.shift o = fun g => (g.1, g.2.1 + o, g.2.2.map (· + o)) := rfl
    have hcond : ComputableInPolyTime (fun N => qcmaQueryLen c d (recoverBaseLen c d N) == N)
        encUnary encBool := by fun_prop
    have hcopy : ComputableInPolyTime (fun N =>
        copyInWitCodes N (qcmaCopyBase N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N)))
          ((amplifyQCMA V).width (recoverBaseLen c d N)) (recoverBaseLen c d N)
          ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
          (qcmaNumCopies ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))))
        encUnary (encList encGateCode) := by
      simp only [copyInWitCodes, qcmaCopyBase, qcmaNumCopies]; fun_prop
    have hcopies : ComputableInPolyTime (fun N =>
        shiftedCopiesCodes (qcmaCopyBase N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N)))
          ((amplifyQCMA V).width (recoverBaseLen c d N))
          (qcmaNumCopies ((amplifyQCMA V).witnessLength (recoverBaseLen c d N)))
          ((amplifyQCMA V).gates (recoverBaseLen c d N))) encUnary (encList encGateCode) := by
      simp only [shiftedCopiesCodes, hshift, qcmaCopyBase, qcmaNumCopies]; fun_prop
    have hcnt : ComputableInPolyTime (fun N =>
        Counter.codes
          (qcmaCntBase N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
            ((amplifyQCMA V).width (recoverBaseLen c d N)))
          (qcmaNumCopies ((amplifyQCMA V).witnessLength (recoverBaseLen c d N)) + 1)
          (fun s => qcmaCopyBase N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N)) +
            s * (amplifyQCMA V).width (recoverBaseLen c d N))
          (qcmaNumCopies ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))))
        encUnary (encList encGateCode) := by
      have hstage := Amplify.computableInPolyTime_stage (enc := encPair encUnary encUnary)
        (base := fun p => qcmaCntBase p.1
          ((amplifyQCMA V).witnessLength (recoverBaseLen c d p.1))
          ((amplifyQCMA V).width (recoverBaseLen c d p.1)))
        (T := fun p => qcmaNumCopies
          ((amplifyQCMA V).witnessLength (recoverBaseLen c d p.1)) + 1)
        (b := fun p => qcmaCopyBase p.1 ((amplifyQCMA V).witnessLength (recoverBaseLen c d p.1)) +
          p.2 * (amplifyQCMA V).width (recoverBaseLen c d p.1))
        (s := fun p => p.2)
        (by simp only [qcmaCntBase, qcmaCopyBase, qcmaNumCopies]; fun_prop)
        (by simp only [qcmaNumCopies]; fun_prop)
        (by simp only [qcmaCopyBase]; fun_prop)
        (by fun_prop)
      have hbase : ComputableInPolyTime (fun N =>
          qcmaCntBase N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
            ((amplifyQCMA V).width (recoverBaseLen c d N))) encUnary encUnary := by
        simp only [qcmaCntBase, qcmaCopyBase, qcmaNumCopies]; fun_prop
      have hM₂ : ComputableInPolyTime (fun N =>
          qcmaNumCopies ((amplifyQCMA V).witnessLength (recoverBaseLen c d N)))
          encUnary encUnary := by
        simp only [qcmaNumCopies]; fun_prop
      unfold Counter.codes; fun_prop
    have hsel : ComputableInPolyTime (fun N =>
        selectThreshCodes (recoverBaseLen c d N)
          ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
          (qcmaCntBase N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
            ((amplifyQCMA V).width (recoverBaseLen c d N)))
          (qcmaNumCopies ((amplifyQCMA V).witnessLength (recoverBaseLen c d N)))
          (qcmaSelWire N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
            ((amplifyQCMA V).width (recoverBaseLen c d N))))
        encUnary (encList encGateCode) := by
      simp only [selectThreshCodes, Counter.level, qcmaSelWire, qcmaCntBase, qcmaCopyBase,
        qcmaNumCopies]; fun_prop
    have hxor : ComputableInPolyTime (fun N =>
        inputRowXorCodes N (recoverBaseLen c d N)
          ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
          (polyBound c d (recoverBaseLen c d N))
          (qcmaHashBase N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
            ((amplifyQCMA V).width (recoverBaseLen c d N))))
        encUnary (encList encGateCode) := by
      simp only [inputRowXorCodes, qcmaHashBase, qcmaSelWire, qcmaCntBase, qcmaCopyBase,
        qcmaNumCopies]; fun_prop
    have hmask : ComputableInPolyTime (fun N =>
        inputRowMaskCodes (recoverBaseLen c d N) (polyBound c d (recoverBaseLen c d N))
          (qcmaHashBase N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
            ((amplifyQCMA V).width (recoverBaseLen c d N))))
        encUnary (encList encGateCode) := by
      simp only [inputRowMaskCodes, qcmaHashBase, qcmaSelWire, qcmaCntBase, qcmaCopyBase,
        qcmaNumCopies]; fun_prop
    have hand : ComputableInPolyTime (fun N =>
        andChainCodes
          (qcmaHashBase N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
            ((amplifyQCMA V).width (recoverBaseLen c d N)) +
            2 * (polyBound c d (recoverBaseLen c d N) + 2))
          (fun i => qcmaHashBase N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
            ((amplifyQCMA V).width (recoverBaseLen c d N)) +
            (polyBound c d (recoverBaseLen c d N) + 2) + i)
          (polyBound c d (recoverBaseLen c d N) + 2))
        encUnary (encList encGateCode) :=
      computableInPolyTime_andChainCodes_linear
        (by
          simp only [qcmaHashBase, qcmaSelWire, qcmaCntBase, qcmaCopyBase, qcmaNumCopies]
          fun_prop)
        (by
          simp only [qcmaHashBase, qcmaSelWire, qcmaCntBase, qcmaCopyBase, qcmaNumCopies]
          fun_prop)
        (by fun_prop)
    have hfin : ComputableInPolyTime (fun N =>
        [((false, qcmaFinalWire N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
          (polyBound c d (recoverBaseLen c d N)) ((amplifyQCMA V).width (recoverBaseLen c d N)),
          [qcmaSelWire N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
            ((amplifyQCMA V).width (recoverBaseLen c d N)),
           qcmaHashOut N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
            (polyBound c d (recoverBaseLen c d N))
            ((amplifyQCMA V).width (recoverBaseLen c d N))]) : GateCode)])
        encUnary (encList encGateCode) := by
      simp only [qcmaFinalWire, qcmaHashOut, qcmaHashBase, qcmaSelWire, qcmaCntBase, qcmaCopyBase,
        qcmaNumCopies]; fun_prop
    have hswap : ComputableInPolyTime (fun N =>
        GateCode.swapCodes (qcmaFinalWire N ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
          (polyBound c d (recoverBaseLen c d N)) ((amplifyQCMA V).width (recoverBaseLen c d N))))
        encUnary (encList encGateCode) := by
      simp only [GateCode.swapCodes, GateCode.swapWireCodes, qcmaFinalWire, qcmaHashOut,
        qcmaHashBase, qcmaSelWire, qcmaCntBase, qcmaCopyBase, qcmaNumCopies]; fun_prop
    have hpost : ComputableInPolyTime (fun N =>
        qcmaPostCodes N (recoverBaseLen c d N)
          ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
          (polyBound c d (recoverBaseLen c d N)) ((amplifyQCMA V).width (recoverBaseLen c d N)))
        encUnary (encList encGateCode) := by
      unfold qcmaPostCodes
      exact ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend'
            (ComputableInPolyTime.listAppend'
              (ComputableInPolyTime.listAppend'
                (ComputableInPolyTime.listAppend' hcnt hsel) hxor) hmask) hand) hfin) hswap
    have hbranch : ComputableInPolyTime (fun N =>
        qcmaUniqueCodes N (recoverBaseLen c d N)
          ((amplifyQCMA V).witnessLength (recoverBaseLen c d N))
          (polyBound c d (recoverBaseLen c d N)) ((amplifyQCMA V).width (recoverBaseLen c d N))
          ((amplifyQCMA V).gates (recoverBaseLen c d N))) encUnary (encList encGateCode) := by
      unfold qcmaUniqueCodes
      exact ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hcopy hcopies) hpost
    exact ComputableInPolyTime.ite' hcond hbranch (ComputableInPolyTime.const [])
  computableInPolyTime_witnessLength :=
    (amplifyQCMA V).computableInPolyTime_witnessLength.comp
      (computableInPolyTime_recoverBaseLen c d)
  le_width N := by
    unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut qcmaHashBase qcmaSelWire qcmaCntBase
      qcmaCopyBase; omega
  width_pos N := by
    unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut qcmaHashBase qcmaSelWire qcmaCntBase
      qcmaCopyBase; omega
  add_witnessLength_le N := by
    unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut qcmaHashBase qcmaSelWire qcmaCntBase
      qcmaCopyBase; omega
  wellFormed N g hg := by
    split_ifs at hg with hN
    · have hNeq : qcmaQueryLen c d (recoverBaseLen c d N) = N := beq_iff_eq.mp hN
      set n := recoverBaseLen c d N
      set V₁ := amplifyQCMA V
      have hN_exp : N = n + (polyBound c d n + 1) + (polyBound c d n + 2) +
          (polyBound c d n + 2) * (polyBound c d n + 1) := hNeq.symm
      unfold qcmaUniqueCodes at hg
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact (isClassical_copyInWitCodes (V₁.add_witnessLength_le n) (by omega) g hg).2
        · obtain ⟨s, hs, hg⟩ := List.mem_flatMap.mp hg
          obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
          have hs' : s < qcmaNumCopies (V₁.witnessLength n) := List.mem_range.mp hs
          have hmul : (s + 1) * V₁.width n ≤ qcmaNumCopies (V₁.witnessLength n) * V₁.width n :=
            Nat.mul_le_mul_right _ hs'
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have hle : qcmaCopyBase N (V₁.witnessLength n) + s * V₁.width n + V₁.width n ≤
              qcmaTotalWidth N (V₁.witnessLength n) (polyBound c d n) (V₁.width n) := by
            unfold qcmaTotalWidth qcmaFinalWire qcmaHashOut qcmaHashBase qcmaSelWire qcmaCntBase
            omega
          exact (V₁.wellFormed n g' hg').shift hle
      · exact (isClassical_qcmaPostCodes (V₁.width_pos n)
          ((witnessLength_amplifyQCMA V n).symm ▸ hbound n) hN_exp g hg).2
    · simp at hg

/-- Witness length of `qcmaUniqueVerifier` on input length `N`. -/
theorem witnessLength_qcmaUniqueVerifier (V : UniformVerifierFamily) (c d : ℕ)
    (hbound : ∀ n, V.witnessLength n ≤ polyBound c d n) (N : ℕ) :
    (qcmaUniqueVerifier V c d hbound).witnessLength N = V.witnessLength (recoverBaseLen c d N) :=
  witnessLength_amplifyQCMA V (recoverBaseLen c d N)

/-- Exact acceptance probability of `qcmaUniqueVerifier` on a valid `QCMAQuery` and classical
witness `|y⟩`. -/
theorem acceptProb_qcmaUniqueVerifier_ket {α : Type} {encA : α ↪ List Bool}
    (V : UniformVerifierFamily) (c d : ℕ) (hbound : ∀ n, V.witnessLength n ≤ polyBound c d n)
    (q : QCMAQuery encA c d) (hql : q.bin ≤ V.witnessLength (encA q.inst).length)
    (y : Fin ((qcmaUniqueVerifier V c d hbound).witnessLength
      (encQCMAQuery encA c d q).length) → Bool) :
    (qcmaUniqueVerifier V c d hbound).acceptProb (encQCMAQuery encA c d q) (ket y) =
      if LinearHash.affineHash
          (extractPaddedSeed (polyBound c d (encA q.inst).length)
            (V.witnessLength (encA q.inst).length) q.hashRows q.seed)
          (y ∘ Fin.cast (by
            rw [witnessLength_qcmaUniqueVerifier, length_encQCMAQuery,
              recoverBaseLen_qcmaQueryLen])) = 0 then
        binomTail (6 * (V.witnessLength (encA q.inst).length + 3) ^ 2)
          (3 * (V.witnessLength (encA q.inst).length + 3) * (2 * q.bin + 3))
          ((amplifyQCMA V).acceptProb (encA q.inst)
            (ket (y ∘ Fin.cast (by
              rw [witnessLength_qcmaUniqueVerifier, length_encQCMAQuery,
                recoverBaseLen_qcmaQueryLen, witnessLength_amplifyQCMA]))))
      else 0 := by
  let n := (encA q.inst).length
  let m := polyBound c d n
  let N := (encQCMAQuery encA c d q).length
  have hN_len : N = qcmaQueryLen c d n := length_encQCMAQuery q
  have hrec : recoverBaseLen c d N = n := hN_len ▸ recoverBaseLen_qcmaQueryLen c d n
  let V₁ := amplifyQCMA V
  let l := V.witnessLength n
  let w₁ := V₁.width n
  have hl_amp : V₁.witnessLength n = l := witnessLength_amplifyQCMA V n
  have hlw : (qcmaUniqueVerifier V c d hbound).witnessLength N = l := by
    rw [witnessLength_qcmaUniqueVerifier, hrec]
  let y' : Fin l → Bool := y ∘ Fin.cast hlw.symm
  have hcast_eq : (y ∘ Fin.cast (by
      rw [witnessLength_qcmaUniqueVerifier, length_encQCMAQuery,
        recoverBaseLen_qcmaQueryLen])) = y' := rfl
  have hcast_amp : (y ∘ Fin.cast (by
      rw [witnessLength_qcmaUniqueVerifier, length_encQCMAQuery,
        recoverBaseLen_qcmaQueryLen, witnessLength_amplifyQCMA])) =
      y' ∘ Fin.cast hl_amp := rfl
  rw [hcast_eq]
  suffices hmain :
      (qcmaUniqueVerifier V c d hbound).acceptProb (encQCMAQuery encA c d q) (ket y) =
        if LinearHash.affineHash (extractPaddedSeed m l q.hashRows q.seed) y' = 0 then
          binomTail (qcmaNumCopies l) (3 * (l + 3) * (2 * q.bin + 3))
            (V₁.acceptProb (encA q.inst) (ket (y' ∘ Fin.cast hl_amp)))
        else 0 by
    rw [hmain, hcast_amp]
    rfl
  have hql' : q.bin ≤ l := hql
  have hlm : l ≤ m := hbound n
  let W₀ := qcmaCopyBase N l
  let M₂ := qcmaNumCopies l
  let tot := qcmaTotalWidth N l m w₁
  have htot_eq : (qcmaUniqueVerifier V c d hbound).width N = tot := by
    change qcmaTotalWidth N (V₁.witnessLength (recoverBaseLen c d N))
      (polyBound c d (recoverBaseLen c d N)) (V₁.width (recoverBaseLen c d N)) = tot
    rw [hrec, hl_amp]
  have hgates_eq : (qcmaUniqueVerifier V c d hbound).gates N =
      qcmaUniqueCodes N n l m w₁ (V₁.gates n) := by
    change (if qcmaQueryLen c d (recoverBaseLen c d N) == N then
      qcmaUniqueCodes N (recoverBaseLen c d N) (V₁.witnessLength (recoverBaseLen c d N))
        (polyBound c d (recoverBaseLen c d N)) (V₁.width (recoverBaseLen c d N))
        (V₁.gates (recoverBaseLen c d N)) else []) = _
    have hcond : (qcmaQueryLen c d (recoverBaseLen c d N) == N) = true := by
      rw [hrec, hN_len, beq_self_eq_true]
    rw [hcond]
    simp only [↓reduceIte, hrec, hl_amp]
    rfl
  have hw₁_pos : 0 < w₁ := V₁.width_pos n
  have hnl : n + l ≤ w₁ := hl_amp ▸ V₁.add_witnessLength_le n
  have hN_exp : N = n + (m + 1) + (m + 2) + (m + 2) * (m + 1) := hN_len
  have hacc_eq : (qcmaUniqueVerifier V c d hbound).acceptProb (encQCMAQuery encA c d q) (ket y) =
      Cslib.Quantum.acceptProb tot (qcmaUniqueCodes N n l m w₁ (V₁.gates n))
        (encQCMAQuery encA c d q ++ List.ofFn y') := by
    unfold UniformVerifierFamily.acceptProb Cslib.Quantum.acceptProb
    rw [embedState_ket, UniformVerifierFamily.witnessQubits, glue_blockEmb_inputState _ _ rfl]
    have hy_list : List.ofFn y = List.ofFn y' := by
      apply List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hlw])
      intro i _ _; simp [y']
    rw [hy_list]
    generalize hW : (qcmaUniqueVerifier V c d hbound).width N = W
    have : W = tot := hW ▸ htot_eq
    subst this
    rw [hgates_eq]; rfl
  rw [hacc_eq]
  let X0 : Fin tot → Bool := inputState tot (encQCMAQuery encA c d q ++ List.ofFn y')
  let gsCopy := copyInWitCodes N W₀ w₁ n l M₂
  let gsCopies := shiftedCopiesCodes W₀ w₁ M₂ (V₁.gates n)
  let gsPost := qcmaPostCodes N n l m w₁
  let X1 : Fin tot → Bool := GateCode.classicalRun gsCopy X0
  have hcl_copy : GateCode.IsClassical tot gsCopy := isClassical_copyInWitCodes hnl (by omega)
  have hcl_post : GateCode.IsClassical tot gsPost := isClassical_qcmaPostCodes hw₁_pos hlm hN_exp
  have hX0_hi : ∀ p, W₀ ≤ p → readBit X0 p = false := fun p hp =>
    readBit_inputState_of_le (by simp [W₀, qcmaCopyBase] at hp ⊢; omega)
  have hcopy_res := readBit_classicalRun_copyInWitCodes hnl (by omega) X0 hX0_hi
  have htot_ge : N + l ≤ tot := by
    simp only [tot, qcmaTotalWidth, qcmaFinalWire, qcmaHashOut, qcmaHashBase, qcmaSelWire,
      qcmaCntBase, qcmaCopyBase]; omega
  have hX0_pre : ∀ p < N, readBit X0 p = (encQCMAQuery encA c d q).getD p false := by
    intro p hp
    rw [readBit_inputState (by simp only [List.length_append, List.length_ofFn]; exact htot_ge),
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hp]
  have hX0_wit : ∀ i : Fin l, readBit X0 (N + i.val) = y' i := by
    intro i
    rw [readBit_inputState (by simp only [List.length_append, List.length_ofFn]; exact htot_ge),
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show N + i.val - N = i.val by omega, List.getElem?_ofFn]
    simp [i.isLt]
  have hX1_block (s : Fin M₂) : X1 ∘ qcmaBlock s = inputState w₁ (encA q.inst ++ List.ofFn y') := by
    funext i
    rw [Function.comp_apply, ← readBit_fin X1, hcopy_res.2.2 s i,
      ← readBit_fin (inputState w₁ _)]
    conv_rhs =>
      rw [readBit_inputState (by simp only [List.length_append, List.length_ofFn]; exact hnl)]
    by_cases h1 : i.val < n
    · rw [ite_eq_left h1, hX0_pre i.val (by omega)]
      simp only [encQCMAQuery_apply, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : i.val < n + l
      · rw [ite_eq_left h2, hX0_wit ⟨i.val - n, by omega⟩, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), List.getElem?_ofFn]
        simp only [show i.val - (encA q.inst).length < l by omega, ↓reduceDIte, Option.getD_some]
        rfl
      · rw [ite_eq_right h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        rfl
  let a : (Fin w₁ → Bool) → ℂ := fun z =>
    (Circuit.run (Circuit.ofCodes w₁ (V₁.gates n))
      (inputState w₁ (encA q.inst ++ List.ofFn y'))).ofLp z
  have hofCodes_copies : Circuit.ofCodes tot gsCopies =
      ((List.finRange M₂).map (qcmaBlock (N := N) (l := l) (m := m) (w₁ := w₁))).flatMap
        (Circuit.mapWires · (Circuit.ofCodes w₁ (V₁.gates n))) := by
    rw [show gsCopies = (List.range M₂).flatMap fun s =>
        (V₁.gates n).map (GateCode.shift (W₀ + s * w₁)) from rfl,
      Circuit.ofCodes_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map, List.flatMap_map]
    congr 1 with s : 1
    exact Circuit.ofCodes_map_shift _ (V₁.wellFormed n)
  have hamp (Y : Fin tot → Bool) :
      (Circuit.eval (Circuit.ofCodes tot gsCopies) (ket X1)).ofLp Y =
      if AgreeOff (qcmaBlocks N l m w₁) Y X1 then ∏ s : Fin M₂, a (Y ∘ qcmaBlock s) else 0 := by
    rw [Circuit.eval_ket_apply, hofCodes_copies,
      Circuit.matrix_flatMap_mapWires _ _ (pairwise_qcmaBlock N l m w₁)]
    have hcond : (∀ p, (∀ e ∈ (List.finRange M₂).map (qcmaBlock (N := N) (l := l) (m := m)
        (w₁ := w₁)), ∀ i, e i ≠ p) → Y p = X1 p) ↔ AgreeOff (qcmaBlocks N l m w₁) Y X1 := by
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, AgreeOff, Prod.forall, qcmaBlocks]
      rfl
    rw [if_congr hcond rfl rfl, List.map_map, ← Fin.prod_univ_def]
    refine if_congr Iff.rfl (Finset.prod_congr rfl fun s _ => ?_) rfl
    simp only [Function.comp_apply, hX1_block s, a, Circuit.run, Circuit.eval_ket_apply]
  unfold Cslib.Quantum.acceptProb
  change measureProb (Circuit.eval (Circuit.ofCodes tot (gsCopy ++ gsCopies ++ gsPost)) (ket X0))
    (accepting tot) = _
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_ofCodes_ket hcl_copy, Circuit.measureProb_eval_ofCodes hcl_post]
  have hnorm (Y : Fin tot → Bool) :
      ‖(if AgreeOff (qcmaBlocks N l m w₁) Y X1 then ∏ s : Fin M₂, a (Y ∘ qcmaBlock s) else 0)‖ ^ 2 =
      if AgreeOff (qcmaBlocks N l m w₁) Y X1 then
        ∏ s : Fin M₂, ‖a (Y ∘ qcmaBlock s)‖ ^ 2
      else 0 := by
    split_ifs <;> simp [norm_prod, ← Finset.prod_pow]
  change (∑ Y : Fin tot → Bool,
      if GateCode.classicalRun gsPost Y ∈ accepting tot then
        ‖(Circuit.eval (Circuit.ofCodes tot gsCopies) (ket X1)).ofLp Y‖ ^ 2
      else 0) = _
  simp only [hamp, hnorm]
  have htot_pos : 0 < tot := by omega
  have hpost_iff (Y : Fin tot → Bool) (hY : AgreeOff (qcmaBlocks N l m w₁) Y X1) :
      (GateCode.classicalRun gsPost Y ∈ accepting tot) ↔
      (3 * (l + 3) * (2 * q.bin + 3) <
        (Finset.univ.filter fun s : Fin M₂ => (Y ∘ qcmaBlock s) ⟨0, hw₁_pos⟩ = true).card ∧
       LinearHash.affineHash (extractPaddedSeed m l q.hashRows q.seed) y' = 0) := by
    have hY_off : ∀ p, (p < W₀ ∨ qcmaCntBase N l w₁ ≤ p) → readBit Y p = readBit X1 p := by
      intro p hp
      by_cases hp_lt : p < tot
      · rw [readBit_of_lt _ hp_lt, readBit_of_lt _ hp_lt]
        refine hY ⟨p, hp_lt⟩ fun b hb => ?_
        have hv : b.2.val + (W₀ + b.1.val * w₁) = p := congrArg Fin.val hb
        have hmul : (b.1.val + 1) * w₁ ≤ M₂ * w₁ := Nat.mul_le_mul_right w₁ b.1.isLt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        dsimp only [M₂] at hmul
        unfold qcmaCntBase at hp; omega
      · rw [readBit_of_le _ (not_lt.mp hp_lt), readBit_of_le _ (not_lt.mp hp_lt)]
    have hYpre : ∀ p < N, readBit Y p = (encQCMAQuery encA c d q).getD p false := fun p hp => by
      rw [hY_off p (Or.inl (by dsimp only [W₀]; unfold qcmaCopyBase; omega)),
        hcopy_res.1 p (by unfold qcmaCopyBase; omega), hX0_pre p hp]
    have hYwit : ∀ i : Fin l, readBit Y (N + i.val) = y' i := fun i => by
      rw [hY_off (N + i.val) (Or.inl (by dsimp only [W₀]; unfold qcmaCopyBase; omega)),
        hcopy_res.1 (N + i.val) (by unfold qcmaCopyBase; omega), hX0_wit i]
    have hYhi : ∀ p, qcmaCntBase N l w₁ ≤ p → readBit Y p = false := fun p hp => by
      rw [hY_off p (Or.inr hp), hcopy_res.2.1 p hp]
    have hcnt_eq : Counter.count Y (fun s => W₀ + s * w₁) M₂ =
        (Finset.univ.filter fun s : Fin M₂ => (Y ∘ qcmaBlock s) ⟨0, hw₁_pos⟩ = true).card := by
      unfold Counter.count
      rw [← Finset.card_map Fin.valEmbedding]
      congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Function.comp_apply]
      constructor
      · rintro ⟨hs, hbit⟩
        refine ⟨⟨s, hs⟩, ?_, rfl⟩
        rw [← readBit_fin Y]; simpa [qcmaBlock, blockEmb_apply_val, W₀] using hbit
      · rintro ⟨s', hbit, rfl⟩
        refine ⟨s'.isLt, ?_⟩
        rw [← readBit_fin Y] at hbit; simpa [qcmaBlock, blockEmb_apply_val, W₀] using hbit
    rw [mem_accepting htot_pos, ← readBit_fin (GateCode.classicalRun _ Y) ⟨0, htot_pos⟩]
    change readBit (GateCode.classicalRun gsPost Y) 0 = true ↔ _
    rw [readBit_classicalRun_qcmaPostCodes q hw₁_pos hlm hql' Y y' hYpre hYwit hYhi, hcnt_eq,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  have hsum_eq :
      (∑ Y : Fin tot → Bool,
        if GateCode.classicalRun gsPost Y ∈ accepting tot then
          if AgreeOff (qcmaBlocks N l m w₁) Y X1 then
            ∏ s : Fin M₂, ‖a (Y ∘ qcmaBlock s)‖ ^ 2
          else 0
        else 0) =
      ∑ u : Fin M₂ → Fin w₁ → Bool,
        (if 3 * (l + 3) * (2 * q.bin + 3) <
            (Finset.univ.filter fun s : Fin M₂ => u s ⟨0, hw₁_pos⟩ = true).card ∧
            LinearHash.affineHash (extractPaddedSeed m l q.hashRows q.seed) y' = 0
          then (1 : ℝ) else 0) *
        ∏ s : Fin M₂, ‖a (u s)‖ ^ 2 := by
    refine Eq.trans (Finset.sum_congr rfl fun Y _ => ?_)
      ((sum_agreeOff_comp (qcmaBlocks N l m w₁) X1 _).trans
        (Fintype.sum_equiv (Equiv.curry (Fin M₂) (Fin w₁) Bool) _ _ fun _ => rfl))
    by_cases hY : AgreeOff (qcmaBlocks N l m w₁) Y X1
    · simp only [hY, ↓reduceIte, hpost_iff Y hY, boole_mul]; rfl
    · simp [hY]
  rw [hsum_eq]
  by_cases hhash : LinearHash.affineHash (extractPaddedSeed m l q.hashRows q.seed) y' = 0
  · rw [ite_eq_left hhash]
    simp only [hhash, and_true]
    have hfib := sum_mul_prod_fiberwise_bool (k := M₂) (fun z : Fin w₁ → Bool => z ⟨0, hw₁_pos⟩)
      (fun z => ‖a z‖ ^ 2)
      (fun b => if 3 * (l + 3) * (2 * q.bin + 3) < trueCount b then (1 : ℝ) else 0)
    have hone : ∑ z : Fin w₁ → Bool, ‖a z‖ ^ 2 = 1 := by
      rw [← measureProb, measureProb_univ, Circuit.norm_run, one_pow]
    have htrue : ∑ z ∈ Finset.univ.filter (fun z : Fin w₁ → Bool => z ⟨0, hw₁_pos⟩ = true),
        ‖a z‖ ^ 2 = V₁.acceptProb (encA q.inst) (ket (y' ∘ Fin.cast hl_amp)) := by
      unfold UniformVerifierFamily.acceptProb measureProb
      rw [embedState_ket, UniformVerifierFamily.witnessQubits, glue_blockEmb_inputState _ _ rfl]
      have hy_amp : List.ofFn (y' ∘ Fin.cast hl_amp) = List.ofFn y' := by
        apply List.ext_getElem (by simp [hl_amp])
        intro i _ _; simp
      rw [hy_amp]
      refine Finset.sum_congr (by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (mem_accepting hw₁_pos).symm) fun _ _ => rfl
    have hfalse : ∑ z ∈ Finset.univ.filter (fun z : Fin w₁ → Bool => z ⟨0, hw₁_pos⟩ = false),
        ‖a z‖ ^ 2 = 1 - V₁.acceptProb (encA q.inst) (ket (y' ∘ Fin.cast hl_amp)) := by
      rw [← hone, ← htrue, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z : Fin w₁ → Bool => z ⟨0, hw₁_pos⟩ = true)]
      simp
    refine (Finset.sum_congr rfl fun u _ => by
        simp only [trueCount_eq_card]; congr 1).trans (hfib.trans ?_)
    rw [binomTail_eq_sum]
    simp_rw [binomWeight_eq_prod]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [boole_mul]
    split_ifs
    · refine Finset.prod_congr rfl fun s _ => ?_
      cases b s
      exacts [hfalse, htrue]
    · rfl
  · rw [ite_eq_right hhash]
    simp [hhash]

end QCMAUniqueCircuit

end Papers.arxiv_0810_4840
