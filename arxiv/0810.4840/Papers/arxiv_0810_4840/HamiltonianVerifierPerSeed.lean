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

public import Papers.arxiv_0810_4840.HamiltonianVerifierBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-Seed Acceptance Probability for `hamBaseVerifier`

This module proves `acceptProb_hamBaseVerifier_perSeed`, computing the exact acceptance
probability of the Hadamard-test gadget stage of `hamBaseVerifier` on each fixed random seed
branch `(m, u)`.

## Main results

- `sum_valid_norm_sq_eq`: valid-qudit subspace norm identity.
- `acceptProb_hamBaseVerifier_perSeed`: exact per-seed acceptance probability.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Turing.MultiTapeTM Finset
open scoped BigOperators

section AcceptanceMain

theorem sum_valid_norm_sq_eq {d : ℕ} (hd : 2 ≤ d) (L n : ℕ) (hn : n ≤ L + 1)
    (ψ : Qubits ((L + 1) * quditBits d)) :
    (∑ z : Fin ((L + 1) * quditBits d) → Bool,
      if isValidQuditBits d L n z then ‖ψ.ofLp z‖ ^ 2 else 0) =
    ‖(quditEmbed hd L n hn).toLinearMap.adjoint ψ‖ ^ 2 := by
  let e : (Fin n → Fin d) ↪ (Fin ((L + 1) * quditBits d) → Bool) :=
    ⟨encodeQudits d L, fun s₁ s₂ h => funext fun j => Fin.ext (by
      have h1 := decodeSiteBits_encodeQudits hd s₁ (by omega : j.val < L + 1)
      have h2 := decodeSiteBits_encodeQudits hd s₂ (by omega : j.val < L + 1)
      rw [h] at h1
      rw [dite_eq_left j.isLt] at h1 h2
      exact h1.symm.trans h2)⟩
  have hsub :
      (∑ z : Fin ((L + 1) * quditBits d) → Bool,
        if isValidQuditBits d L n z then ‖ψ.ofLp z‖ ^ 2 else 0) =
      ∑ z ∈ Finset.univ.map e,
        if isValidQuditBits d L n z then ‖ψ.ofLp z‖ ^ 2 else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    by_cases hv : isValidQuditBits d L n z
    · exfalso
      exact hz (Finset.mem_map.mpr ⟨fun j =>
        ⟨decodeSiteBits z j.val, by
          have := hv j.val (by omega); rwa [ite_eq_left j.isLt] at this⟩,
        Finset.mem_univ _, encodeQudits_decode hd hn hv⟩)
    · rw [ite_eq_right hv]
  rw [hsub, Finset.sum_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hv : isValidQuditBits d L n (e s) := isValidQuditBits_encodeQudits hd s
  rw [ite_eq_left hv, quditEmbed_adjoint_apply]; rfl

private def bondMask (L q j₀ : ℕ) (z : Fin ((L + 1) * q) → Bool) :
    Fin ((L + 1) * q) → Bool := fun i =>
  if j₀ * q ≤ i.val ∧ i.val < (j₀ + 2) * q then false else z i

private def bondPut (L q j₀ : ℕ) (zMask : Fin ((L + 1) * q) → Bool)
    (u_bits : Fin (2 * q) → Bool) : Fin ((L + 1) * q) → Bool := fun i =>
  if h : j₀ * q ≤ i.val ∧ i.val < (j₀ + 2) * q then
    u_bits ⟨i.val - j₀ * q, by
      have : j₀ * q + 2 * q = (j₀ + 2) * q := by ring
      omega⟩
  else zMask i

private def pairToBits {d : ℕ} (p : Fin d × Fin d) : Fin (2 * quditBits d) → Bool := fun b =>
  if b.val < quditBits d then p.1.val.testBit b.val
  else p.2.val.testBit (b.val - quditBits d)

private noncomputable def bondSliceVec {d : ℕ} (L n j₀ : ℕ)
    (ψ : Qubits ((L + 1) * quditBits d))
    (k : Bool × (Fin ((L + 1) * quditBits d) → Bool)) : Qubits (2 * quditBits d) :=
  WithLp.toLp 2 fun u_bits =>
    if decide (isValidQuditBits d L n (bondPut L (quditBits d) j₀ k.2 u_bits)) = k.1 ∧
        bondMask L (quditBits d) j₀ (bondPut L (quditBits d) j₀ k.2 u_bits) = k.2 then
      ψ.ofLp (bondPut L (quditBits d) j₀ k.2 u_bits)
    else 0

private theorem bondPut_mask_iff {L q j₀ : ℕ} (hj₀ : j₀ < L)
    (zMask : Fin ((L + 1) * q) → Bool) (u_bits : Fin (2 * q) → Bool)
    (z : Fin ((L + 1) * q) → Bool) :
    z = bondPut L q j₀ zMask u_bits ∧ bondMask L q j₀ z = zMask ↔
    (∀ b : Fin (2 * q), readBit z (j₀ * q + b.val) = u_bits b) ∧
      bondMask L q j₀ z = zMask := by
  constructor
  · rintro ⟨rfl, hmk⟩
    refine ⟨fun b => ?_, hmk⟩
    have hlt : j₀ * q + b.val < (L + 1) * q := by
      have : (j₀ + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
      have : j₀ * q + 2 * q = (j₀ + 2) * q := by ring
      omega
    rw [readBit_of_lt _ hlt]; dsimp only [bondPut]
    rw [dite_eq_left (by
      have : j₀ * q + 2 * q = (j₀ + 2) * q := by ring
      omega)]
    congr 1; apply Fin.ext; dsimp only; omega
  · rintro ⟨hu', hmk⟩
    refine ⟨funext fun i => ?_, hmk⟩
    dsimp only [bondPut]
    by_cases hi : j₀ * q ≤ i.val ∧ i.val < (j₀ + 2) * q
    · rw [dite_eq_left hi]
      have hmul : j₀ * q + 2 * q = (j₀ + 2) * q := by ring
      have hb := hu' ⟨i.val - j₀ * q, by omega⟩
      dsimp only at hb
      have hlt : j₀ * q + (i.val - j₀ * q) < (L + 1) * q := by omega
      rw [readBit_of_lt _ hlt] at hb
      convert hb using 2; apply Fin.ext; dsimp only; omega
    · rw [dite_eq_right hi, ← hmk]; dsimp only [bondMask]; rw [ite_eq_right hi]

private theorem bondSlice_norm_sum {d : ℕ} (hd : 2 ≤ d) (L n j₀ : ℕ)
    (hn : n ≤ L + 1) (hj₀ : j₀ < L) (ψ : Qubits ((L + 1) * quditBits d)) :
    (∑ zMask : Fin ((L + 1) * quditBits d) → Bool,
      ‖bondSliceVec L n j₀ ψ (true, zMask)‖ ^ 2) =
    ‖(quditEmbed hd L n hn).toLinearMap.adjoint ψ‖ ^ 2 := by
  let q := quditBits d
  rw [← sum_valid_norm_sq_eq hd L n hn ψ]
  conv_rhs => rw [← Finset.sum_fiberwise Finset.univ (bondMask L q j₀)]
  simp_rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun zMask _ => ?_
  symm
  rw [Finset.sum_filter]
  have hmap_sum :
      (∑ z : Fin ((L + 1) * q) → Bool,
        if bondMask L q j₀ z = zMask then
          if isValidQuditBits d L n z then ‖ψ.ofLp z‖ ^ 2 else 0
        else 0) =
      ∑ u_bits : Fin (2 * q) → Bool,
        if isValidQuditBits d L n (bondPut L q j₀ zMask u_bits) ∧
            bondMask L q j₀ (bondPut L q j₀ zMask u_bits) = zMask then
          ‖ψ.ofLp (bondPut L q j₀ zMask u_bits)‖ ^ 2
        else 0 := by
    by_cases hfix : bondMask L q j₀ zMask = zMask
    · let eBond : (Fin (2 * q) → Bool) ↪ (Fin ((L + 1) * q) → Bool) :=
        ⟨bondPut L q j₀ zMask, fun u₁ u₂ h => funext fun b => by
          have hlt : j₀ * q + b.val < (L + 1) * q := by
            have : (j₀ + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
            have : j₀ * q + 2 * q = (j₀ + 2) * q := by ring
            omega
          have hb := congrFun h ⟨j₀ * q + b.val, hlt⟩
          dsimp only [bondPut] at hb
          have hmul : j₀ * q + 2 * q = (j₀ + 2) * q := by ring
          rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hb
          convert hb using 2 <;> (apply Fin.ext; dsimp only; omega)⟩
      have hsub :
          (∑ z : Fin ((L + 1) * q) → Bool,
            if bondMask L q j₀ z = zMask then
              if isValidQuditBits d L n z then ‖ψ.ofLp z‖ ^ 2 else 0
            else 0) =
          ∑ z ∈ Finset.univ.map eBond,
            if bondMask L q j₀ z = zMask then
              if isValidQuditBits d L n z then ‖ψ.ofLp z‖ ^ 2 else 0
            else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        refine ite_eq_right fun hmk => hz (Finset.mem_map.mpr ⟨fun b =>
          readBit z (j₀ * q + b.val), Finset.mem_univ _, ?_⟩)
        exact (((bondPut_mask_iff hj₀ zMask _ z).mpr ⟨fun _ => rfl, hmk⟩).1).symm
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun u_bits _ => ?_
      have hmk : bondMask L q j₀ (bondPut L q j₀ zMask u_bits) = zMask := by
        funext i; dsimp only [bondMask, bondPut]
        by_cases hi : j₀ * q ≤ i.val ∧ i.val < (j₀ + 2) * q
        · rw [ite_eq_left hi, ← hfix]; dsimp only [bondMask]; rw [ite_eq_left hi]
        · rw [ite_eq_right hi, dite_eq_right hi]
      dsimp only [eBond, Function.Embedding.coeFn_mk]
      change (if bondMask L q j₀ (bondPut L q j₀ zMask u_bits) = zMask then
        if isValidQuditBits d L n (bondPut L q j₀ zMask u_bits) then
          ‖ψ.ofLp (bondPut L q j₀ zMask u_bits)‖ ^ 2
        else 0 else 0) = _
      simp [hmk]
    · have hlhs : ∀ z : Fin ((L + 1) * q) → Bool, bondMask L q j₀ z ≠ zMask := fun z h => hfix (by
        rw [← h]; funext i; dsimp only [bondMask]; split_ifs <;> rfl)
      simp [hlhs]
  rw [hmap_sum]
  refine Finset.sum_congr rfl fun u_bits _ => ?_
  dsimp only [bondSliceVec, WithLp.ofLp_toLp]
  simp only [decide_eq_true_eq]
  split_ifs <;> simp [q]

private theorem bondPut_encodeQudits {d : ℕ} (hd : 2 ≤ d) (L n j₀ : ℕ)
    (hj₀ : j₀ + 1 < n) (y : Fin n → Fin d) (p : Fin d × Fin d) :
    bondPut L (quditBits d) j₀ (bondMask L (quditBits d) j₀ (encodeQudits d L y)) (pairToBits p) =
      encodeQudits d L (updatePair j₀ hj₀ y p.1 p.2) := by
  set q := quditBits d with hq_eq
  have hq_pos : 0 < q := quditBits_pos hd
  funext i
  dsimp only [bondPut, bondMask]
  rw [encodeQudits_apply, encodeQudits_apply]
  simp_rw [← hq_eq]
  by_cases hi : j₀ * q ≤ i.val ∧ i.val < (j₀ + 2) * q
  · rw [dite_eq_left hi]
    have hlt_q : i.val / q = j₀ ∨ i.val / q = j₀ + 1 := by
      have hdiv1 : j₀ ≤ i.val / q := (Nat.le_div_iff_mul_le hq_pos).mpr hi.1
      have hdiv2 : i.val / q < j₀ + 2 := (Nat.div_lt_iff_lt_mul hq_pos).mpr hi.2
      omega
    rcases hlt_q with hd0 | hd1
    · have hmod : i.val - j₀ * q < q := by
        have := Nat.div_add_mod i.val q; rw [hd0, mul_comm q j₀] at this
        have := Nat.mod_lt i.val hq_pos; omega
      have hrem : i.val % q = i.val - j₀ * q := by
        have := Nat.div_add_mod i.val q; rw [hd0, mul_comm q j₀] at this; omega
      dsimp only [pairToBits]
      rw [ite_eq_left hmod, dite_eq_left (by omega : i.val / q < n)]
      have hfin : (⟨i.val / q, by omega⟩ : Fin n) = ⟨j₀, by omega⟩ := Fin.ext hd0
      rw [hfin, updatePair_left, hrem]
    · have hmod : ¬ (i.val - j₀ * q < q) := by
        have := Nat.div_add_mod i.val q; rw [hd1] at this
        have : q * (j₀ + 1) = j₀ * q + q := by ring
        omega
      have hrem : i.val % q = i.val - j₀ * q - q := by
        have := Nat.div_add_mod i.val q; rw [hd1] at this
        have : q * (j₀ + 1) = j₀ * q + q := by ring
        omega
      dsimp only [pairToBits]
      rw [ite_eq_right hmod, dite_eq_left (by omega : i.val / q < n)]
      have hfin : (⟨i.val / q, by omega⟩ : Fin n) = ⟨j₀ + 1, hj₀⟩ := Fin.ext hd1
      rw [hfin, updatePair_right, hrem]
  · rw [dite_eq_right hi, ite_eq_right hi]
    have hne0 : i.val / q ≠ j₀ := fun h => hi (by
      have hdm := Nat.div_add_mod i.val q; rw [h] at hdm
      have := Nat.mod_lt i.val hq_pos
      have : (j₀ + 2) * q = q * j₀ + 2 * q := by ring
      have : j₀ * q = q * j₀ := mul_comm _ _
      omega)
    have hne1 : i.val / q ≠ j₀ + 1 := fun h => hi (by
      have hdm := Nat.div_add_mod i.val q; rw [h] at hdm
      have := Nat.mod_lt i.val hq_pos
      have : (j₀ + 2) * q = q * (j₀ + 1) + q := by ring
      have : j₀ * q + q = q * (j₀ + 1) := by ring
      omega)
    by_cases hsite : i.val / q < n
    · rw [dite_eq_left hsite, dite_eq_left hsite, updatePair_other]
      · exact hne0
      · exact hne1
    · rw [dite_eq_right hsite, dite_eq_right hsite]

private theorem bondSlice_pair_sum {d : ℕ} (hd : 2 ≤ d) (L n j₀ : ℕ)
    (hn : n ≤ L + 1) (hj₀ : j₀ + 1 < n) (ψ : Qubits ((L + 1) * quditBits d))
    (r c : Fin d × Fin d) (f : ℂ → ℂ → ℝ) (hf0 : ∀ b, f 0 b = 0) :
    (∑ zMask : Fin ((L + 1) * quditBits d) → Bool,
      f ((bondSliceVec L n j₀ ψ (true, zMask)).ofLp (pairToBits r))
        ((bondSliceVec L n j₀ ψ (true, zMask)).ofLp (pairToBits c))) =
    ∑ y : Fin n → Fin d,
      if y ⟨j₀, by omega⟩ = r.1 ∧ y ⟨j₀ + 1, hj₀⟩ = r.2 then
        f (((quditEmbed hd L n hn).toLinearMap.adjoint ψ).ofLp y)
          (((quditEmbed hd L n hn).toLinearMap.adjoint ψ).ofLp (updatePair j₀ hj₀ y c.1 c.2))
      else 0 := by
  let q := quditBits d
  let φ : Qudits n d := (quditEmbed hd L n hn).toLinearMap.adjoint ψ
  let Ysub := { y : Fin n → Fin d // y ⟨j₀, by omega⟩ = r.1 ∧ y ⟨j₀ + 1, hj₀⟩ = r.2 }
  have hupd_self (y : Ysub) : updatePair j₀ hj₀ y.1 r.1 r.2 = y.1 := by
    obtain ⟨v, hv1, hv2⟩ := y
    dsimp only
    rw [← hv1, ← hv2, updatePair_self]
  have hemb_inj : Function.Injective (fun y : Ysub => bondMask L q j₀ (encodeQudits d L y.1)) := by
    intro y₁ y₂ h
    dsimp only at h
    have hput : encodeQudits d L y₁.1 = encodeQudits d L y₂.1 := by
      have h1 := bondPut_encodeQudits hd L n j₀ hj₀ y₁.1 r
      have h2 := bondPut_encodeQudits hd L n j₀ hj₀ y₂.1 r
      rw [hupd_self y₁] at h1
      rw [hupd_self y₂] at h2
      rw [← h1, h, h2]
    exact Subtype.ext (funext fun j => Fin.ext (by
      have d1 := decodeSiteBits_encodeQudits hd y₁.1 (by omega : j.val < L + 1)
      have d2 := decodeSiteBits_encodeQudits hd y₂.1 (by omega : j.val < L + 1)
      rw [hput] at d1; rw [dite_eq_left j.isLt] at d1 d2; exact d1.symm.trans d2))
  let eY : Ysub ↪ (Fin ((L + 1) * q) → Bool) :=
    ⟨fun y => bondMask L q j₀ (encodeQudits d L y.1), hemb_inj⟩
  have hsub :
      (∑ zMask : Fin ((L + 1) * q) → Bool,
        f ((bondSliceVec L n j₀ ψ (true, zMask)).ofLp (pairToBits r))
          ((bondSliceVec L n j₀ ψ (true, zMask)).ofLp (pairToBits c))) =
      ∑ zMask ∈ Finset.univ.map eY,
        f ((bondSliceVec L n j₀ ψ (true, zMask)).ofLp (pairToBits r))
          ((bondSliceVec L n j₀ ψ (true, zMask)).ofLp (pairToBits c)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun zMask _ hzM => ?_
    have hzero : (bondSliceVec L n j₀ ψ (true, zMask)).ofLp (pairToBits r) = 0 := by
      dsimp only [bondSliceVec, WithLp.ofLp_toLp]
      refine ite_eq_right fun h => hzM ?_
      rcases h with ⟨hv, hmk⟩
      have hv' : isValidQuditBits d L n (bondPut L q j₀ zMask (pairToBits r)) :=
        of_decide_eq_true hv
      set z₁ := bondPut L q j₀ zMask (pairToBits r)
      let y : Fin n → Fin d := fun j =>
        ⟨decodeSiteBits z₁ j.val, by
          have := hv' j.val (by omega); rwa [ite_eq_left j.isLt] at this⟩
      have hz₁_eq : encodeQudits d L y = z₁ := encodeQudits_decode hd hn hv'
      have hy0 : y ⟨j₀, by omega⟩ = r.1 := Fin.ext (by
        change decodeSiteBits z₁ j₀ = r.1.val
        rw [decodeSiteBits_eq]
        have hlist : ((List.range q).map fun b => readBit z₁ (j₀ * q + b)) =
            (List.range q).map r.1.val.testBit := by
          refine List.map_congr_left fun b hb => ?_
          have hb' := List.mem_range.mp hb
          have hmul : j₀ * q + 2 * q = (j₀ + 2) * q := by ring
          have hlt : j₀ * q + b < (L + 1) * q := by
            have : (j₀ + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
            omega
          rw [readBit_of_lt _ hlt]; dsimp only [z₁, bondPut]
          rw [dite_eq_left (by omega)]
          dsimp only [pairToBits]
          have hsub : j₀ * q + b - j₀ * q = b := by omega
          rw [ite_eq_left (by omega), hsub]
        rw [hlist]
        exact bitsToNatLE_testBit_range (lt_of_lt_of_le r.1.isLt (le_two_pow_quditBits d)))
      have hy1 : y ⟨j₀ + 1, hj₀⟩ = r.2 := Fin.ext (by
        change decodeSiteBits z₁ (j₀ + 1) = r.2.val
        rw [decodeSiteBits_eq]
        have hlist : ((List.range q).map fun b => readBit z₁ ((j₀ + 1) * q + b)) =
            (List.range q).map r.2.val.testBit := by
          refine List.map_congr_left fun b hb => ?_
          have hb' := List.mem_range.mp hb
          have hmul1 : j₀ * q + q = (j₀ + 1) * q := by ring
          have hmul2 : (j₀ + 1) * q + q = (j₀ + 2) * q := by ring
          have hlt : (j₀ + 1) * q + b < (L + 1) * q := by
            have : (j₀ + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
            omega
          rw [readBit_of_lt _ hlt]; dsimp only [z₁, bondPut]
          rw [dite_eq_left (by omega)]
          dsimp only [pairToBits]
          have hge : ¬ ((j₀ + 1) * q + b - j₀ * q < q) := by omega
          have hsub : (j₀ + 1) * q + b - j₀ * q - q = b := by omega
          rw [ite_eq_right hge, hsub]
        rw [hlist]
        exact bitsToNatLE_testBit_range (lt_of_lt_of_le r.2.isLt (le_two_pow_quditBits d)))
      exact Finset.mem_map.mpr ⟨⟨y, hy0, hy1⟩, Finset.mem_univ _, by
        change bondMask L q j₀ (encodeQudits d L y) = zMask; rw [hz₁_eq, hmk]⟩
    rw [hzero, hf0]
  let P : (Fin n → Fin d) → Prop := fun y => y ⟨j₀, by omega⟩ = r.1 ∧ y ⟨j₀ + 1, hj₀⟩ = r.2
  have hsub_eq : (∑ y : Fin n → Fin d,
      if P y then f (φ.ofLp y) (φ.ofLp (updatePair j₀ hj₀ y c.1 c.2)) else 0) =
      ∑ y : Ysub, f (φ.ofLp y.1) (φ.ofLp (updatePair j₀ hj₀ y.1 c.1 c.2)) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp [P])
      (fun y => f (φ.ofLp y) (φ.ofLp (updatePair j₀ hj₀ y c.1 c.2)))
  rw [hsub, Finset.sum_map, show (∑ y : Fin n → Fin d,
      if y ⟨j₀, by omega⟩ = r.1 ∧ y ⟨j₀ + 1, hj₀⟩ = r.2 then
        f (((quditEmbed hd L n hn).toLinearMap.adjoint ψ).ofLp y)
          (((quditEmbed hd L n hn).toLinearMap.adjoint ψ).ofLp (updatePair j₀ hj₀ y c.1 c.2))
      else 0) =
      ∑ y : Ysub, f (φ.ofLp y.1) (φ.ofLp (updatePair j₀ hj₀ y.1 c.1 c.2)) from hsub_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hpr : bondPut L q j₀ (eY y) (pairToBits r) = encodeQudits d L y.1 := by
    have h := bondPut_encodeQudits hd L n j₀ hj₀ y.1 r
    rw [hupd_self y] at h; exact h
  have hpc : bondPut L q j₀ (eY y) (pairToBits c) =
      encodeQudits d L (updatePair j₀ hj₀ y.1 c.1 c.2) :=
    bondPut_encodeQudits hd L n j₀ hj₀ y.1 c
  have hmk_r : bondMask L q j₀ (bondPut L q j₀ (eY y) (pairToBits r)) = eY y := by
    rw [hpr]; rfl
  have hmk_c : bondMask L q j₀ (bondPut L q j₀ (eY y) (pairToBits c)) = eY y := by
    rw [hpc]; funext i; dsimp only [eY, Function.Embedding.coeFn_mk, bondMask]
    by_cases hi : j₀ * q ≤ i.val ∧ i.val < (j₀ + 2) * q
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
      have h := congrFun (bondPut_encodeQudits hd L n j₀ hj₀ y.1 c) i
      dsimp only [bondPut, bondMask] at h
      rw [dite_eq_right hi, ite_eq_right hi] at h
      exact h.symm
  have hv_r :
      decide (isValidQuditBits d L n (bondPut L q j₀ (eY y) (pairToBits r))) = true := by
    rw [hpr, decide_eq_true_eq]; exact isValidQuditBits_encodeQudits hd y.1
  have hv_c :
      decide (isValidQuditBits d L n (bondPut L q j₀ (eY y) (pairToBits c))) = true := by
    rw [hpc, decide_eq_true_eq]; exact isValidQuditBits_encodeQudits hd _
  dsimp only [bondSliceVec, WithLp.ofLp_toLp]
  rw [ite_eq_left ⟨hv_r, hmk_r⟩, ite_eq_left ⟨hv_c, hmk_c⟩, hpr, hpc,
    ← quditEmbed_adjoint_apply hd L n hn ψ,
    ← quditEmbed_adjoint_apply hd L n hn ψ]

/-- Exact per-seed acceptance probability of the post-Stage-4 state under `hamGadgetCodes`. -/
theorem acceptProb_hamBaseVerifier_perSeed {α : Type} {enc : α ↪ List Bool} {d : ℕ}
    (hd : 2 ≤ d) (proj : α → OneDLocalHamInst d) (D : HamBaseCircData (enc := enc) hd proj)
    (a : α) (hL_enc : (encOneDLocalHamInst d (proj a)).length ≤ (enc a).length)
    (ψ : Qubits (((enc a).length + 1) * quditBits d))
    (seed : Fin (hamSeedLen (enc a).length) → Bool) :
    let L := (enc a).length
    let q := quditBits d
    let B := hamSeedLen L
    let K := hamNumCtrlBits d L
    let V := hamBaseVerifierOf hd proj D
    let W := V.width L
    let inst := proj a
    let hL_sites : inst.sites ≤ L + 1 := by
      have := terms_length_le_encOneDLocalHamInst (proj a)
      dsimp only [inst, L]
      rw [OneDLocalHamInst.sites_eq]; omega
    let φ : Qudits inst.sites d := (quditEmbed hd L inst.sites hL_sites).toLinearMap.adjoint ψ
    let gs234 : List GateCode :=
      ((List.range K).flatMap fun k =>
        runOracleBitCodes (hamSeedBase d L) (hamWorkBase d L) L B k (hamCtrlBase d L + k)
          (D.oracleCirc (hamOracleInLen L k)).code) ++
      runValidCheckCodes L (hamCtrlBase d L + L) (hamWorkBase d L) L q (hamVRes d L)
        (D.validCirc (hamValidInLen d L)).code ++
      swapSiteCodes L q (hamCtrlBase d L) L (hamSBase d L)
    let gs5 : List PhaseGateCode :=
      hamGadgetCodes q (hamCtrlBase d L + 2 * L + 1) (hamCtrlBase d L + 2 * L + 1 + 2 * q)
        (hamSBase d L) (hamVRes d L) (hamCtrlBase d L + 2 * L + 1 + 4 * q)
        (hamCtrlBase d L + 2 * L + 2 + 4 * q) (hamCtrlBase d L + 2 * L + 3 + 4 * q)
        (hamCtrlBase d L + 2 * L + 4 + 4 * q) (hamCtrlBase d L + 2 * L + 5 + 4 * q) (hamGBase d L)
    let eSeed : Fin B ↪ Fin W :=
      blockEmb (hamSeedBase d L) (by
        have hW : W = hamWorkBase d L + hamOracleInLen L K + D.c_or * (L + 1) ^ D.d_or +
            hamValidInLen d L + (D.validCirc (hamValidInLen d L)).code.1.length + 1 := rfl
        rw [hamWorkBase_eq, hamGBase_eq, hamSBase_eq, hamVRes_eq, hamCtrlBase_eq] at hW; omega)
    let eWit : Fin ((L + 1) * q) ↪ Fin W := V.witnessQubits L
    let postState (z : Fin ((L + 1) * q) → Bool) : Fin W → Bool :=
      GateCode.classicalRun gs234 (glue eSeed seed (glue eWit z (inputState W (enc a))))
    let seedL := List.ofFn seed
    let m := bitsToNatLE (seedL.take (hamMBits L))
    let u := bitsToNatLE ((seedL.drop (hamMBits L)).take (hamUBits L))
    measureProb (Circuit.eval (Circuit.ofPhaseCodes W gs5)
      (∑ z : Fin ((L + 1) * q) → Bool, ψ.ofLp z • ket (postState z))) (accepting W) =
      (1 / 2 : ℝ) * ‖φ‖ ^ 2 +
      if hm : m < (flattenHamTerms inst).length then
        if u < (approxQSqrt2 (hamPrec L)
            ((flattenHamTerms inst)[m]'hm).2.2.2.2.1
            ((flattenHamTerms inst)[m]'hm).2.2.2.2.2).natAbs then
          (if 0 < approxQSqrt2 (hamPrec L)
              ((flattenHamTerms inst)[m]'hm).2.2.2.2.1
              ((flattenHamTerms inst)[m]'hm).2.2.2.2.2 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
            RCLike.re (inner ℂ φ (evalHamElemOp (n := inst.sites)
              ((flattenHamTerms inst)[m]'hm) φ))
        else 0
      else if m = 2 * L ∧ u < (hamMidWeight L inst.a inst.b).natAbs then
        (if hamMidWeight L inst.a inst.b < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) * ‖φ‖ ^ 2
      else 0 := by
  intro L q B K V W inst hL_sites φ gs234 gs5 eSeed eWit postState seedL m u
  have hW_def : W = hamWorkBase d L + hamOracleInLen L K + D.c_or * (L + 1) ^ D.d_or +
      hamValidInLen d L + (D.validCirc (hamValidInLen d L)).code.1.length + 1 := rfl
  have hq_def : q = quditBits d := rfl
  have hB_def : B = hamSeedLen L := rfl
  have hK_def : K = hamNumCtrlBits d L := rfl
  have hL_def : L = (enc a).length := rfl
  have hinst_def : inst = proj a := rfl
  have heWit_val (i : Fin ((L + 1) * q)) : (eWit i).val = i.val + L :=
    blockEmb_apply_val L (V.add_witnessLength_le L) i
  have hSeed_def : hamSeedBase d L = L + (L + 1) * q := by
    rw [hamSeedBase_eq, hamWitLen_eq, hq_def]
  have hCtrl_def : hamCtrlBase d L = hamSeedBase d L + B := by rw [hamCtrlBase_eq, hB_def]
  have hVRes_def : hamVRes d L = hamCtrlBase d L + K := by rw [hamVRes_eq, hK_def]
  have hSBase_def : hamSBase d L = hamVRes d L + 1 := rfl
  have hGBase_def : hamGBase d L = hamSBase d L + 2 * q := by rw [hamGBase_eq, hq_def]
  have hWork_def : hamWorkBase d L = hamGBase d L + 10 + 4 * q + 1 := by
    rw [hamWorkBase_eq, hq_def]
  have hK_val : K = 2 * L + 4 * q + 6 := by rw [hK_def, hamNumCtrlBits_eq, hq_def]
  have hL_pos : 1 ≤ L := (one_le_encOneDLocalHamInst inst).trans hL_enc
  have hflat_le : (flattenHamTerms inst).length ≤ 2 * L :=
    (length_flattenHamTerms_le inst).trans (Nat.mul_le_mul_left 2 hL_enc)
  let ctrl (k : ℕ) : Bool := hamControlBit d hd ((L, inst), seedL, k)
  have hread_post (z : Fin ((L + 1) * q) → Bool) (p : ℕ) :
      readBit (postState z) p =
        if hamCtrlBase d L ≤ p ∧ p < hamVRes d L then
          ctrl (p - hamCtrlBase d L)
        else if p = hamVRes d L then decide (isValidQuditBits d L inst.sites z)
        else if hact : ∃ j₀ < L, ∀ j < L, ctrl j = decide (j = j₀) then
          let j₀ := Classical.choose hact
          if L + j₀ * q ≤ p ∧ p < L + (j₀ + 2) * q then false
          else if hamSBase d L ≤ p ∧ p < hamSBase d L + 2 * q then
            readBit z (j₀ * q + (p - hamSBase d L))
          else readBit (glue eSeed seed (glue eWit z (inputState W (enc a)))) p
        else readBit (glue eSeed seed (glue eWit z (inputState W (enc a)))) p :=
    (eval_hamBaseVerifier_classicalStages hd proj D a hL_enc seed z).2 p
  have hctrl_diag : ctrl (2 * L + (1 + 4 * q)) =
      (hamTermActive d hd ((L, inst), seedL, 2 * L + (1 + 4 * q)) &&
        decide ((hamSelTerm d hd ((L, inst), seedL, 2 * L + (1 + 4 * q))).2.2.2.1 = 0)) := by
    dsimp only [ctrl]; rw [hamControlBit_eq]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hctrl_re : ctrl (2 * L + (2 + 4 * q)) =
      (hamTermActive d hd ((L, inst), seedL, 2 * L + (2 + 4 * q)) &&
        decide ((hamSelTerm d hd ((L, inst), seedL, 2 * L + (2 + 4 * q))).2.2.2.1 = 1)) := by
    dsimp only [ctrl]; rw [hamControlBit_eq]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
  have hctrl_im : ctrl (2 * L + (3 + 4 * q)) =
      (hamTermActive d hd ((L, inst), seedL, 2 * L + (3 + 4 * q)) &&
        decide ((hamSelTerm d hd ((L, inst), seedL, 2 * L + (3 + 4 * q))).2.2.2.1 = 2)) := by
    dsimp only [ctrl]; rw [hamControlBit_eq]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hctrl_sh : ctrl (2 * L + (4 + 4 * q)) = hamShiftActive d ((L, inst), seedL, 0) := by
    dsimp only [ctrl]; rw [hamControlBit_eq]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    rfl
  have hctrl_sg : ctrl (2 * L + (5 + 4 * q)) =
      (if hamTermActive d hd ((L, inst), seedL, 0) then
        decide (0 < hamTermWeight d hd ((L, inst), seedL, 0))
      else decide (hamMidWeight L inst.a inst.b < 0)) := by
    dsimp only [ctrl]; rw [hamControlBit_eq]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl]
    rfl
  let ta : Bool := hamTermActive d hd ((L, inst), seedL, 0)
  let sh : Bool := hamShiftActive d ((L, inst), seedL, 0)
  let t := hamSelTerm d hd ((L, inst), seedL, 0)
  have hta_sh_disj : ¬ (ta = true ∧ sh = true) := by
    rintro ⟨h1, h2⟩
    dsimp only [ta] at h1; rw [hamTermActive_eq] at h1
    dsimp only [sh] at h2; rw [hamShiftActive_eq] at h2
    have hm1 : m < (flattenHamTerms inst).length :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1
    have hm2 : m = 2 * L := of_decide_eq_true (Bool.and_eq_true_iff.mp h2).1
    omega
  have hta_eq : ta = true ↔ ∃ hm : m < (flattenHamTerms inst).length,
      u < (approxQSqrt2 (hamPrec L) ((flattenHamTerms inst)[m]'hm).2.2.2.2.1
        ((flattenHamTerms inst)[m]'hm).2.2.2.2.2).natAbs := by
    dsimp only [ta]; rw [hamTermActive_eq, hamTermWeight_eq, hamSelTerm_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hm, hu⟩; refine ⟨hm, ?_⟩; rwa [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hm, Option.getD_some] at hu
    · rintro ⟨hm, hu⟩; refine ⟨hm, ?_⟩; rwa [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hm, Option.getD_some]
  have hsh_eq : sh = true ↔ m = 2 * L ∧ u < (hamMidWeight L inst.a inst.b).natAbs := by
    dsimp only [sh]; rw [hamShiftActive_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
  have hspec_wit : ∀ c ∈ gs5, c.1 = true ∨ ¬ (0 < c.2.2.1 ∧ c.2.2.1 < hamSBase d L) :=
    hamGadgetCodes_preserves_spectator (q := q) (by omega)
  let eS : Fin (2 * q) ↪ Fin W :=
    blockEmb (hamSBase d L) (by omega)
  by_cases hta : ta = true
  · obtain ⟨hm, hu⟩ := hta_eq.mp hta
    rw [dite_eq_left hm, ite_eq_left hu]
    have ht_eq : t = (flattenHamTerms inst)[m]'hm := by
      dsimp only [t]; rw [hamSelTerm_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
        Option.getD_some]
    have ht_props := mem_flattenHamTerms_props inst (ht_eq ▸ List.getElem_mem hm)
    have hj0_lt_terms : t.1 < inst.terms.length := ht_props.1
    have hj0_lt_sites : t.1 + 1 < inst.sites := by rw [OneDLocalHamInst.sites_eq]; omega
    have hj0_lt_L : t.1 < L := by
      have := terms_length_le_encOneDLocalHamInst inst
      rw [hinst_def] at hj0_lt_terms this; rw [hL_def]; omega
    have hact_ex : ∃ j₀ < L, ∀ j < L, ctrl j = decide (j = j₀) := by
      refine ⟨t.1, hj0_lt_L, fun j hj => ?_⟩
      dsimp only [ctrl]; rw [hamControlBit_eq]; dsimp only
      rw [ite_eq_left hj]
      change (ta && decide (t.1 = j)) = decide (j = t.1)
      rw [hta, Bool.true_and, Bool.eq_iff_iff]; simp [eq_comm]
    have hj0_choose : Classical.choose hact_ex = t.1 := by
      have h := (Classical.choose_spec hact_ex).2 t.1 hj0_lt_L
      have h' : ctrl t.1 = true := by
        dsimp only [ctrl]; rw [hamControlBit_eq]; dsimp only; rw [ite_eq_left hj0_lt_L]
        change (ta && decide (t.1 = t.1)) = _; simp [hta]
      rw [h'] at h; exact (of_decide_eq_true h.symm).symm
    let j₀ := t.1
    let maskBond := bondMask L q j₀
    let putBond := bondPut L q j₀
    let sliceKey (z : Fin ((L + 1) * q) → Bool) : Bool × (Fin ((L + 1) * q) → Bool) :=
      (decide (isValidQuditBits d L inst.sites z), maskBond z)
    let sliceVec := bondSliceVec L inst.sites j₀ ψ
    let baseOf (k : Bool × (Fin ((L + 1) * q) → Bool)) : Fin W → Bool := fun i =>
      if hamCtrlBase d L ≤ i.val ∧ i.val < hamVRes d L then ctrl (i.val - hamCtrlBase d L)
      else if i.val = hamVRes d L then k.1
      else if hamSeedBase d L ≤ i.val ∧ i.val < hamSeedBase d L + B then
        readBit seed (i.val - hamSeedBase d L)
      else if L ≤ i.val ∧ i.val < L + (L + 1) * q then
        readBit k.2 (i.val - L)
      else if i.val < L then (enc a).getD i.val false
      else false
    have hpost_eq (z : Fin ((L + 1) * q) → Bool) :
        postState z =
          glue eS (fun b : Fin (2 * q) => readBit z (j₀ * q + b.val)) (baseOf (sliceKey z)) := by
      refine funext_readBit fun p => ?_
      rw [hread_post z p, dite_eq_left hact_ex, hj0_choose]
      by_cases hpW : p < W
      · by_cases hS : hamSBase d L ≤ p ∧ p < hamSBase d L + 2 * q
        · have hfin : (⟨p, hpW⟩ : Fin W) = eS ⟨p - hamSBase d L, by omega⟩ := by
            apply Fin.ext; simp only [eS, blockEmb_apply_val]; omega
          have hj0_le : (t.1 + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left hS]
          conv_rhs => rw [readBit_of_lt _ hpW, hfin, glue_apply_emb]
        · conv_rhs =>
            rw [readBit_of_lt _ hpW, glue_of_not eS _ _ fun i hi => by
              have := congrArg Fin.val hi; rw [blockEmb_apply_val] at this; dsimp only at this
              omega]
          dsimp only [baseOf, sliceKey]
          by_cases hc : hamCtrlBase d L ≤ p ∧ p < hamVRes d L
          · rw [ite_eq_left hc, ite_eq_left hc]
          · rw [ite_eq_right hc, ite_eq_right hc]
            by_cases hv : p = hamVRes d L
            · rw [ite_eq_left hv, ite_eq_left hv]
            · rw [ite_eq_right hv, ite_eq_right hv]
              by_cases hbond : L + j₀ * q ≤ p ∧ p < L + (j₀ + 2) * q
              · have hblt : (j₀ + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
                rw [ite_eq_left hbond, ite_eq_right (by omega), ite_eq_left (by omega),
                  readBit_of_lt _ (by omega)]
                dsimp only [maskBond, bondMask]; rw [ite_eq_left (by omega)]
              · rw [ite_eq_right hbond, ite_eq_right hS]
                by_cases hsd : hamSeedBase d L ≤ p ∧ p < hamSeedBase d L + B
                · rw [ite_eq_left hsd, readBit_of_lt _ hpW]
                  have hfin : (⟨p, hpW⟩ : Fin W) = eSeed ⟨p - hamSeedBase d L, by omega⟩ := by
                    apply Fin.ext; simp only [eSeed, blockEmb_apply_val]; omega
                  rw [hfin, glue_apply_emb, readBit_of_lt _ (by rw [← hL_def, ← hB_def]; omega)]
                · rw [ite_eq_right hsd, readBit_of_lt _ hpW, glue_of_not eSeed _ _ fun i hi => by
                      have := congrArg Fin.val hi; rw [blockEmb_apply_val] at this
                      dsimp only at this; omega]
                  by_cases hw : L ≤ p ∧ p < L + (L + 1) * q
                  · rw [ite_eq_left hw]
                    have hfin : (⟨p, hpW⟩ : Fin W) = eWit ⟨p - L, by omega⟩ := by
                      apply Fin.ext; rw [heWit_val]; dsimp only; omega
                    rw [hfin, glue_apply_emb, readBit_of_lt _ (by omega)]
                    dsimp only [maskBond, bondMask]; rw [ite_eq_right (by omega)]
                  · rw [ite_eq_right hw, glue_of_not eWit _ _ fun i hi => by
                        have := congrArg Fin.val hi; rw [heWit_val] at this; dsimp only at this
                        omega]
                    rw [← readBit_fin (inputState W (enc a)) ⟨p, hpW⟩]; dsimp only
                    by_cases hL' : p < L
                    · rw [ite_eq_left hL', readBit_inputState (V.le_width L)]
                    · rw [ite_eq_right hL', readBit_inputState_of_le (by omega)]
      · have hW2 : L + (t.1 + 2) * q ≤ W := by
          have : (t.1 + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
          omega
        rw [readBit_of_le _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), readBit_of_le _ (by omega)]
    have hput_mask (zMask : Fin ((L + 1) * q) → Bool) (u_bits : Fin (2 * q) → Bool)
        (z : Fin ((L + 1) * q) → Bool) :
        z = putBond zMask u_bits ∧ maskBond z = zMask ↔
        (∀ b : Fin (2 * q), readBit z (j₀ * q + b.val) = u_bits b) ∧ maskBond z = zMask :=
      bondPut_mask_iff hj0_lt_L zMask u_bits z
    have hsum_decomp :
        (∑ z : Fin ((L + 1) * q) → Bool, ψ.ofLp z • ket (postState z)) =
        ∑ k : Bool × (Fin ((L + 1) * q) → Bool), embedState eS (baseOf k) (sliceVec k) := by
      rw [← Finset.sum_fiberwise Finset.univ sliceKey]
      refine Finset.sum_congr rfl fun k _ => ?_
      ext Z
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ket_apply, embedState_apply]
      by_cases hAg : AgreeOff eS Z (baseOf k)
      · rw [ite_eq_left hAg]
        let u_bits : Fin (2 * q) → Bool := Z ∘ eS
        let z' := putBond k.2 u_bits
        have hZ_eq_glue : Z = glue eS u_bits (baseOf k) := by
          funext p
          by_cases hp : ∃ b : Fin (2 * q), eS b = p
          · obtain ⟨b, rfl⟩ := hp; rw [glue_apply_emb]; rfl
          · push Not at hp
            rw [glue_of_not eS _ _ hp, hAg p hp]
        have hmem_iff (z : Fin ((L + 1) * q) → Bool) (hsk : sliceKey z = k) :
            Z = postState z ↔ z = z' := by
          rw [hpost_eq z, hsk, hZ_eq_glue]
          constructor
          · intro heq
            have hub : ∀ b : Fin (2 * q), readBit z (j₀ * q + b.val) = u_bits b := fun b => by
              have := congrFun heq (eS b)
              rw [glue_apply_emb, glue_apply_emb] at this
              exact this.symm
            exact ((hput_mask k.2 u_bits z).mpr ⟨hub, congrArg Prod.snd hsk⟩).1
          · intro hzz; subst hzz
            have hub : ∀ b : Fin (2 * q), readBit z' (j₀ * q + b.val) = u_bits b :=
              ((hput_mask k.2 u_bits z').mp ⟨rfl, congrArg Prod.snd hsk⟩).1
            congr 1; funext b; exact (hub b).symm
        by_cases hk' : decide (isValidQuditBits d L inst.sites z') = k.1 ∧ maskBond z' = k.2
        · have hsk' : sliceKey z' = k := Prod.ext hk'.1 hk'.2
          rw [Finset.sum_eq_single z']
          · rw [ite_eq_left ((hmem_iff z' hsk').mpr rfl), mul_one]
            dsimp only [sliceVec, bondSliceVec, WithLp.ofLp_toLp]; rw [ite_eq_left hk']
          · intro z hz hne
            have hsk : sliceKey z = k := (Finset.mem_filter.mp hz).2
            rw [ite_eq_right (fun h => hne ((hmem_iff z hsk).mp h)), mul_zero]
          · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk'⟩)).elim
        · dsimp only [sliceVec, bondSliceVec, WithLp.ofLp_toLp]
          rw [ite_eq_right hk']
          refine Finset.sum_eq_zero fun z hz => ?_
          have hsk : sliceKey z = k := (Finset.mem_filter.mp hz).2
          rw [ite_eq_right fun h => hk' (by
            have := (hmem_iff z hsk).mp h
            subst this; exact ⟨congrArg Prod.fst hsk, congrArg Prod.snd hsk⟩), mul_zero]
      · rw [ite_eq_right hAg]
        refine Finset.sum_eq_zero fun z hz => ?_
        have hsk : sliceKey z = k := (Finset.mem_filter.mp hz).2
        rw [ite_eq_right fun h => hAg fun p hp => by
          rw [h, hpost_eq z, hsk, glue_of_not eS _ _ hp], mul_zero]
    rw [hsum_decomp, measureProb_eval_sum_of_spectator (fun p => 0 < p ∧ p < hamSBase d L) gs5
      hspec_wit baseOf
      (fun k₁ k₂ heq => by
        have hv : k₁.1 = k₂.1 := by
          have hlt : hamVRes d L < W := by omega
          have h := heq ⟨hamVRes d L, hlt⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
          dsimp only [baseOf] at h
          rw [ite_eq_right (by omega), ite_eq_left rfl,
            ite_eq_right (by omega), ite_eq_left rfl] at h
          exact h
        have hm' : k₁.2 = k₂.2 := funext fun i => by
          have hlt : L + i.val < W := by omega
          have h := heq ⟨L + i.val, hlt⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
          dsimp only [baseOf] at h
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)] at h
          have hsub : L + i.val - L = i.val := by omega
          rw [hsub, readBit_of_lt _ i.isLt, readBit_of_lt _ i.isLt] at h
          exact h
        exact Prod.ext hv hm')
      (fun k => embedState eS (baseOf k) (sliceVec k))
      (fun k Z hZ i hi => by
        rw [embedState_apply] at hZ
        have hAg : AgreeOff eS Z (baseOf k) := by
          by_contra h; exact hZ (ite_eq_right h)
        exact hAg i fun b hb => by
          have := congrArg Fin.val hb; simp only [eS, blockEmb_apply_val] at this; omega)
      (accepting W)]
    let encPairBits (p : Fin d × Fin d) : Fin (2 * q) → Bool := fun b =>
      if b.val < q then p.1.val.testBit b.val else p.2.val.testBit (b.val - q)
    have hencPair_inj : Function.Injective encPairBits := by
      intro p₁ p₂ h
      have hlt1 : p₁.1.val < 2 ^ q := lt_of_lt_of_le p₁.1.isLt (le_two_pow_quditBits d)
      have hlt2 : p₁.2.val < 2 ^ q := lt_of_lt_of_le p₁.2.isLt (le_two_pow_quditBits d)
      have hlt3 : p₂.1.val < 2 ^ q := lt_of_lt_of_le p₂.1.isLt (le_two_pow_quditBits d)
      have hlt4 : p₂.2.val < 2 ^ q := lt_of_lt_of_le p₂.2.isLt (le_two_pow_quditBits d)
      have h1 : p₁.1 = p₂.1 := Fin.ext <| Nat.eq_of_testBit_eq fun i => by
        by_cases hi : i < q
        · have := congrFun h ⟨i, by omega⟩; simpa [encPairBits, hi] using this
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega)
              (not_lt.mp hi))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt3 (Nat.pow_le_pow_right (by omega)
              (not_lt.mp hi)))]
      have h2 : p₁.2 = p₂.2 := Fin.ext <| Nat.eq_of_testBit_eq fun i => by
        by_cases hi : i < q
        · have := congrFun h ⟨q + i, by omega⟩
          have hnot : ¬ (q + i < q) := by omega
          have hsub : q + i - q = i := by omega
          simpa [encPairBits, hnot, hsub] using this
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega)
              (not_lt.mp hi))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt4 (Nat.pow_le_pow_right (by omega)
              (not_lt.mp hi)))]
      exact Prod.ext h1 h2
    have hbase_ctrl (k : Bool × (Fin ((L + 1) * q) → Bool)) (idx : ℕ) (hidx : idx < K) :
        readBit (baseOf k) (hamCtrlBase d L + idx) = ctrl idx := by
      have hlt : hamCtrlBase d L + idx < W := by omega
      rw [readBit_of_lt _ hlt]; dsimp only [baseOf]
      rw [ite_eq_left (by omega)]; congr 1; omega
    have hbase_R (k : Bool × (Fin ((L + 1) * q) → Bool)) :
        readS q (hamCtrlBase d L + 2 * L + 1) (baseOf k) = encPairBits t.2.1 := by
      funext b
      rw [readS_apply,
        show hamCtrlBase d L + 2 * L + 1 + b.val = hamCtrlBase d L + (2 * L + 1 + b.val) by omega,
        hbase_ctrl k (2 * L + 1 + b.val) (by omega)]
      dsimp only [ctrl, encPairBits]; rw [hamControlBit_eq]; dsimp only
      by_cases hb : b.val < q
      · rw [ite_eq_left hb, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
        have hsub : 2 * L + 1 + b.val - (2 * L + 1) = b.val := by omega
        rw [hsub]; rfl
      · rw [ite_eq_right hb, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
        have hsub : 2 * L + 1 + b.val - (2 * L + (1 + q)) = b.val - q := by omega
        rw [hsub]; rfl
    have hbase_C (k : Bool × (Fin ((L + 1) * q) → Bool)) :
        readS q (hamCtrlBase d L + 2 * L + 1 + 2 * q) (baseOf k) = encPairBits t.2.2.1 := by
      funext b
      rw [readS_apply,
        show hamCtrlBase d L + 2 * L + 1 + 2 * q + b.val =
          hamCtrlBase d L + (2 * L + 1 + 2 * q + b.val) by omega,
        hbase_ctrl k (2 * L + 1 + 2 * q + b.val) (by omega)]
      dsimp only [ctrl, encPairBits]; rw [hamControlBit_eq]; dsimp only
      by_cases hb : b.val < q
      · rw [ite_eq_left hb, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have hsub : 2 * L + 1 + 2 * q + b.val - (2 * L + (1 + 2 * q)) = b.val := by omega
        rw [hsub]; rfl
      · rw [ite_eq_right hb, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
        have hsub : 2 * L + 1 + 2 * q + b.val - (2 * L + (1 + 3 * q)) = b.val - q := by omega
        rw [hsub]; rfl
    have hsh_false : sh = false := Bool.eq_false_iff.mpr fun h => hta_sh_disj ⟨hta, h⟩
    have hkind_cases : t.2.2.2.1 = 0 ∨ t.2.2.2.1 = 1 ∨ t.2.2.2.1 = 2 := by
      have hlt := kind_lt_three_of_mem_flattenHamTerms inst (ht_eq ▸ List.getElem_mem hm)
      omega
    have hper_k (k : Bool × (Fin ((L + 1) * q) → Bool)) :
        measureProb (Circuit.eval (Circuit.ofPhaseCodes W gs5)
          (embedState eS (baseOf k) (sliceVec k))) (accepting W) =
        if k.1 = false then 0
        else
          (1 / 2 : ℝ) * ‖sliceVec k‖ ^ 2 +
          (if 0 < approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2 then -(1 / 2 : ℝ)
            else (1 / 2 : ℝ)) *
            if t.2.2.2.1 = 0 then ‖(sliceVec k).ofLp (encPairBits t.2.1)‖ ^ 2
            else if t.2.2.2.1 = 1 then
              2 * (star ((sliceVec k).ofLp (encPairBits t.2.1)) *
                (sliceVec k).ofLp (encPairBits t.2.2.1)).re
            else
              2 * (Complex.I * star ((sliceVec k).ofLp (encPairBits t.2.1)) *
                (sliceVec k).ofLp (encPairBits t.2.2.1)).re := by
      have hv_eq : readBit (baseOf k) (hamVRes d L) = k.1 := by
        have hlt : hamVRes d L < W := by omega
        rw [readBit_of_lt _ hlt]; dsimp only [baseOf]
        rw [ite_eq_right (by omega), ite_eq_left rfl]
      have hD_eq : readBit (baseOf k) (hamCtrlBase d L + 2 * L + 1 + 4 * q) =
          decide (t.2.2.2.1 = 0) := by
        rw [show hamCtrlBase d L + 2 * L + 1 + 4 * q = hamCtrlBase d L + (2 * L + (1 + 4 * q))
            by omega,
          hbase_ctrl k _ (by omega), hctrl_diag]
        change (ta && decide (t.2.2.2.1 = 0)) = _; rw [hta, Bool.true_and]
      have hRe_eq : readBit (baseOf k) (hamCtrlBase d L + 2 * L + 2 + 4 * q) =
          decide (t.2.2.2.1 = 1) := by
        rw [show hamCtrlBase d L + 2 * L + 2 + 4 * q = hamCtrlBase d L + (2 * L + (2 + 4 * q))
            by omega,
          hbase_ctrl k _ (by omega), hctrl_re]
        change (ta && decide (t.2.2.2.1 = 1)) = _; rw [hta, Bool.true_and]
      have hIm_eq : readBit (baseOf k) (hamCtrlBase d L + 2 * L + 3 + 4 * q) =
          decide (t.2.2.2.1 = 2) := by
        rw [show hamCtrlBase d L + 2 * L + 3 + 4 * q = hamCtrlBase d L + (2 * L + (3 + 4 * q))
            by omega,
          hbase_ctrl k _ (by omega), hctrl_im]
        change (ta && decide (t.2.2.2.1 = 2)) = _; rw [hta, Bool.true_and]
      have hSh_eq : readBit (baseOf k) (hamCtrlBase d L + 2 * L + 4 + 4 * q) = false := by
        rw [show hamCtrlBase d L + 2 * L + 4 + 4 * q = hamCtrlBase d L + (2 * L + (4 + 4 * q))
            by omega,
          hbase_ctrl k _ (by omega), hctrl_sh]
        exact hsh_false
      have hSg_eq : readBit (baseOf k) (hamCtrlBase d L + 2 * L + 5 + 4 * q) =
          decide (0 < approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2) := by
        rw [show hamCtrlBase d L + 2 * L + 5 + 4 * q = hamCtrlBase d L + (2 * L + (5 + 4 * q))
            by omega,
          hbase_ctrl k _ (by omega), hctrl_sg]
        change (if ta = true then decide (0 < approxQSqrt2 (hamPrec L) t.2.2.2.2.1 t.2.2.2.2.2)
          else _) = _
        rw [ite_eq_left hta]
      have hgad := acceptProb_hamGadgetCodes (W := W) (q := q)
        (rBase := hamCtrlBase d L + 2 * L + 1) (cBase := hamCtrlBase d L + 2 * L + 1 + 2 * q)
        (sBase := hamSBase d L) (vRes := hamVRes d L)
        (ctrlDiag := hamCtrlBase d L + 2 * L + 1 + 4 * q)
        (ctrlRe := hamCtrlBase d L + 2 * L + 2 + 4 * q)
        (ctrlIm := hamCtrlBase d L + 2 * L + 3 + 4 * q)
        (ctrlShift := hamCtrlBase d L + 2 * L + 4 + 4 * q)
        (ctrlSign := hamCtrlBase d L + 2 * L + 5 + 4 * q)
        (gBase := hamGBase d L)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
        (baseOf k)
        (fun p hp => by
          by_cases hpW : p < W
          · rw [readBit_of_lt _ hpW]; dsimp only [baseOf]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
          · exact readBit_of_le _ (by omega))
        (by rw [hD_eq, hRe_eq, hIm_eq, hSh_eq]
            refine ⟨?_, by simp, by simp⟩
            simp only [decide_eq_true_eq, Bool.or_eq_true]; omega)
        (by rw [hRe_eq, hIm_eq]; simp only [decide_eq_true_eq]; omega)
        (fun h => by
          rw [hRe_eq, hIm_eq] at h
          have hne0 : t.2.2.2.1 ≠ 0 := by
            simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
          rw [hbase_R, hbase_C]
          exact fun heq => ht_props.2.1.resolve_left hne0 (hencPair_inj heq))
        (sliceVec k)
      dsimp only at hgad
      rw [hgad, hv_eq, hD_eq, hRe_eq, hIm_eq, hSg_eq, hbase_R, hbase_C]
      by_cases hv : k.1 = false
      · simp [hv]
      · rw [ite_eq_right hv, ite_eq_right hv]
        rcases hkind_cases with hk0 | hk1 | hk2
        · simp [hk0]
        · simp [hk1]
        · simp [hk2]
    simp_rw [hper_k]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.true_eq_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    -- 1. Norm sum `∑ zMask, ‖sliceVec (true, zMask)‖² = ‖φ‖²`
    have hnorm_sum : (∑ zMask : Fin ((L + 1) * q) → Bool, ‖sliceVec (true, zMask)‖ ^ 2) =
        ‖φ‖ ^ 2 :=
      bondSlice_norm_sum hd L inst.sites j₀ hL_sites hj0_lt_L ψ
    -- 2. Bond-pair sum matching `eval_hamElemOp_re_inner`!
    have hbond_sum (f : ℂ → ℂ → ℝ) (hf0 : ∀ b, f 0 b = 0) :
        (∑ zMask : Fin ((L + 1) * q) → Bool,
          f ((sliceVec (true, zMask)).ofLp (encPairBits t.2.1))
            ((sliceVec (true, zMask)).ofLp (encPairBits t.2.2.1))) =
        ∑ y : Fin inst.sites → Fin d,
          if y ⟨j₀, by omega⟩ = t.2.1.1 ∧ y ⟨j₀ + 1, hj0_lt_sites⟩ = t.2.1.2 then
            f (φ.ofLp y) (φ.ofLp (updatePair j₀ hj0_lt_sites y t.2.2.1.1 t.2.2.1.2))
          else 0 :=
      bondSlice_pair_sum hd L inst.sites j₀ hL_sites hj0_lt_sites ψ t.2.1 t.2.2.1 f hf0
    rw [hnorm_sum, ht_eq.symm, eval_hamElemOp_re_inner t hj0_lt_sites ht_props.2.1 φ]
    congr 2
    by_cases hk0 : t.2.2.2.1 = 0
    · simp only [hk0, ↓reduceIte]
      exact hbond_sum (fun x _ => ‖x‖ ^ 2) (fun _ => by simp)
    · by_cases hk1 : t.2.2.2.1 = 1
      · simp only [hk1, ↓reduceIte]
        exact hbond_sum (fun x y => 2 * (star x * y).re) (fun _ => by simp)
      · simp only [hk0, hk1, ↓reduceIte]
        exact hbond_sum (fun x y => 2 * (Complex.I * star x * y).re) (fun _ => by simp)
  · -- `ta = false`: no site active!
    have hta_f : ta = false := Bool.eq_false_iff.mpr hta
    have hno_act : ¬ ∃ j₀ < L, ∀ j < L, ctrl j = decide (j = j₀) := by
      rintro ⟨j₀, hj₀, h⟩
      have h0 := h j₀ hj₀
      have hc0 : ctrl j₀ = false := by
        dsimp only [ctrl]; rw [hamControlBit_eq]; dsimp only; rw [ite_eq_left hj₀]
        change (ta && _) = _; simp [hta_f]
      rw [hc0] at h0; simp at h0
    have hpost_z (z : Fin ((L + 1) * q) → Bool) (p : ℕ) :
        readBit (postState z) p =
          if hamCtrlBase d L ≤ p ∧ p < hamVRes d L then ctrl (p - hamCtrlBase d L)
          else if p = hamVRes d L then decide (isValidQuditBits d L inst.sites z)
          else readBit (glue eSeed seed (glue eWit z (inputState W (enc a)))) p := by
      rw [hread_post z p, dite_eq_right hno_act]
    rw [measureProb_eval_sum_of_spectator (fun p => 0 < p ∧ p < hamSBase d L) gs5 hspec_wit
      postState
      (fun z₁ z₂ heq => funext fun i => by
        have hlt : L + i.val < W := by omega
        have h := heq ⟨L + i.val, hlt⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
        rw [← readBit_fin (postState z₁) ⟨L + i.val, hlt⟩,
          ← readBit_fin (postState z₂) ⟨L + i.val, hlt⟩] at h
        dsimp only at h
        rw [hpost_z z₁, hpost_z z₂, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega),
          readBit_of_lt _ hlt, readBit_of_lt _ hlt,
          glue_of_not eSeed _ _ fun j hj => by
            have := congrArg Fin.val hj; rw [blockEmb_apply_val] at this; dsimp only at this; omega,
          glue_of_not eSeed _ _ fun j hj => by
            have := congrArg Fin.val hj; rw [blockEmb_apply_val] at this; dsimp only at this
            omega] at h
        have hfin : (⟨L + i.val, hlt⟩ : Fin W) = eWit i := by
          apply Fin.ext; rw [heWit_val]; dsimp only; omega
        rwa [hfin, glue_apply_emb, glue_apply_emb] at h)
      (fun z => ψ.ofLp z • ket (postState z))
      (fun z Z hZ i _ => by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply] at hZ
        by_cases heq : Z = postState z
        · rw [heq]
        · exact absurd (by simp [heq]) hZ)
      (accepting W)]
    have hper_z (z : Fin ((L + 1) * q) → Bool) :
        measureProb (Circuit.eval (Circuit.ofPhaseCodes W gs5) (ψ.ofLp z • ket (postState z)))
          (accepting W) =
        if isValidQuditBits d L inst.sites z then
          ((1 / 2 : ℝ) +
            if sh = true then
              if hamMidWeight L inst.a inst.b < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
            else 0) * ‖ψ.ofLp z‖ ^ 2
        else 0 := by
      have hemb : ψ.ofLp z • ket (postState z) =
          embedState eS (postState z) (ψ.ofLp z • ket (fun _ => false)) := by
        rw [map_smul, embedState_ket]
        congr 2; refine funext_readBit fun p => ?_
        by_cases hpS : hamSBase d L ≤ p ∧ p < hamSBase d L + 2 * q
        · have hlt : p < W := by omega
          have hfin : (⟨p, hlt⟩ : Fin W) = eS ⟨p - hamSBase d L, by omega⟩ := by
            apply Fin.ext; simp only [eS, blockEmb_apply_val]; omega
          conv_rhs => rw [readBit_of_lt _ hlt, hfin, glue_apply_emb]
          rw [hpost_z z p, ite_eq_right (by omega), ite_eq_right (by omega), readBit_of_lt _ hlt,
            glue_of_not eSeed _ _ fun j hj => by
              have := congrArg Fin.val hj; rw [blockEmb_apply_val] at this; dsimp only at this
              omega,
            glue_of_not eWit _ _ fun j hj => by
              have := congrArg Fin.val hj; rw [heWit_val] at this; dsimp only at this; omega,
            ← readBit_fin (inputState W (enc a)) ⟨p, hlt⟩]
          dsimp only
          rw [readBit_inputState_of_le (by omega)]
        · by_cases hpW : p < W
          · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW, glue_of_not eS _ _ fun b hb => by
                have := congrArg Fin.val hb; rw [blockEmb_apply_val] at this; dsimp only at this
                omega]
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
      have hpost_ctrl (idx : ℕ) (hidx : idx < K) :
          readBit (postState z) (hamCtrlBase d L + idx) = ctrl idx := by
        rw [hpost_z z, ite_eq_left (by omega)]; congr 1; omega
      have hD_f : readBit (postState z) (hamCtrlBase d L + 2 * L + 1 + 4 * q) = false := by
        rw [show hamCtrlBase d L + 2 * L + 1 + 4 * q = hamCtrlBase d L + (2 * L + (1 + 4 * q))
            by omega,
          hpost_ctrl _ (by omega), hctrl_diag]
        change (ta && _) = false; simp [hta_f]
      have hRe_f : readBit (postState z) (hamCtrlBase d L + 2 * L + 2 + 4 * q) = false := by
        rw [show hamCtrlBase d L + 2 * L + 2 + 4 * q = hamCtrlBase d L + (2 * L + (2 + 4 * q))
            by omega,
          hpost_ctrl _ (by omega), hctrl_re]
        change (ta && _) = false; simp [hta_f]
      have hIm_f : readBit (postState z) (hamCtrlBase d L + 2 * L + 3 + 4 * q) = false := by
        rw [show hamCtrlBase d L + 2 * L + 3 + 4 * q = hamCtrlBase d L + (2 * L + (3 + 4 * q))
            by omega,
          hpost_ctrl _ (by omega), hctrl_im]
        change (ta && _) = false; simp [hta_f]
      have hSh_v : readBit (postState z) (hamCtrlBase d L + 2 * L + 4 + 4 * q) = sh := by
        rw [show hamCtrlBase d L + 2 * L + 4 + 4 * q = hamCtrlBase d L + (2 * L + (4 + 4 * q))
            by omega,
          hpost_ctrl _ (by omega), hctrl_sh]
      have hSg_v : readBit (postState z) (hamCtrlBase d L + 2 * L + 5 + 4 * q) =
          decide (hamMidWeight L inst.a inst.b < 0) := by
        rw [show hamCtrlBase d L + 2 * L + 5 + 4 * q = hamCtrlBase d L + (2 * L + (5 + 4 * q))
            by omega,
          hpost_ctrl _ (by omega), hctrl_sg]
        change (if ta = true then _ else decide (hamMidWeight L inst.a inst.b < 0)) = _
        simp [hta_f]
      have hv_v : readBit (postState z) (hamVRes d L) =
          decide (isValidQuditBits d L inst.sites z) := by
        rw [hpost_z z, ite_eq_right (by omega), ite_eq_left rfl]
      rw [hemb]
      have hgad := acceptProb_hamGadgetCodes (W := W) (q := q)
        (rBase := hamCtrlBase d L + 2 * L + 1) (cBase := hamCtrlBase d L + 2 * L + 1 + 2 * q)
        (sBase := hamSBase d L) (vRes := hamVRes d L)
        (ctrlDiag := hamCtrlBase d L + 2 * L + 1 + 4 * q)
        (ctrlRe := hamCtrlBase d L + 2 * L + 2 + 4 * q)
        (ctrlIm := hamCtrlBase d L + 2 * L + 3 + 4 * q)
        (ctrlShift := hamCtrlBase d L + 2 * L + 4 + 4 * q)
        (ctrlSign := hamCtrlBase d L + 2 * L + 5 + 4 * q)
        (gBase := hamGBase d L)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (postState z)
        (fun p hp => by
          rw [hpost_z z p, ite_eq_right (by omega), ite_eq_right (by omega)]
          by_cases hpW : p < W
          · rw [readBit_of_lt _ hpW,
              glue_of_not eSeed _ _ fun j hj => by
                have := congrArg Fin.val hj; rw [blockEmb_apply_val] at this; dsimp only at this
                omega,
              glue_of_not eWit _ _ fun j hj => by
                have := congrArg Fin.val hj; rw [heWit_val] at this; dsimp only at this; omega,
              ← readBit_fin (inputState W (enc a)) ⟨p, hpW⟩]
            dsimp only
            rw [readBit_inputState_of_le (by omega)]
          · exact readBit_of_le _ (by omega))
        (by rw [hD_f, hRe_f, hIm_f]; simp)
        (by rw [hRe_f]; simp)
        (by rw [hRe_f, hIm_f]; simp)
        (ψ.ofLp z • ket (fun _ => false))
      dsimp only at hgad
      rw [hgad, hv_v, hD_f, hRe_f, hIm_f, hSh_v, hSg_v]
      have hnorm_smul : ‖ψ.ofLp z • ket (fun _ : Fin (2 * q) => false)‖ ^ 2 = ‖ψ.ofLp z‖ ^ 2 := by
        rw [norm_smul, norm_ket, mul_one]
      rw [hnorm_smul]
      by_cases hvz : isValidQuditBits d L inst.sites z
      · simp only [hvz, decide_true, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hsh1 : sh = true
        · rw [ite_eq_left hsh1, ite_eq_left hsh1]
          simp only [decide_eq_true_eq]
          split_ifs <;> ring
        · rw [ite_eq_right hsh1, ite_eq_right hsh1, add_zero]
      · simp [hvz]
    simp_rw [hper_z]
    have hsum_z :
        (∑ z : Fin ((L + 1) * q) → Bool,
          if isValidQuditBits d L inst.sites z then
            ((1 / 2 : ℝ) +
              if sh = true then
                if hamMidWeight L inst.a inst.b < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
              else 0) * ‖ψ.ofLp z‖ ^ 2
          else 0) =
        ((1 / 2 : ℝ) +
          if sh = true then
            if hamMidWeight L inst.a inst.b < 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
          else 0) * ‖φ‖ ^ 2 := by
      rw [← sum_valid_norm_sq_eq hd L inst.sites hL_sites ψ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    rw [hsum_z, add_mul]
    congr 1
    by_cases hm : m < (flattenHamTerms inst).length
    · rw [dite_eq_left hm]
      have hnu : ¬ u < (approxQSqrt2 (hamPrec L)
          ((flattenHamTerms inst)[m]'hm).2.2.2.2.1
          ((flattenHamTerms inst)[m]'hm).2.2.2.2.2).natAbs :=
        fun hu => hta (hta_eq.mpr ⟨hm, hu⟩)
      have hsh_f : ¬ sh = true := fun h => by
        have := (hsh_eq.mp h).1; omega
      rw [ite_eq_right hnu, ite_eq_right hsh_f, zero_mul]
    · rw [dite_eq_right hm]
      by_cases hsh1 : sh = true
      · rw [ite_eq_left hsh1, ite_eq_left (hsh_eq.mp hsh1)]
      · rw [ite_eq_right hsh1, ite_eq_right (fun h => hsh1 (hsh_eq.mpr h)), zero_mul]


end AcceptanceMain

end Papers.arxiv_0810_4840
