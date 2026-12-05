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
public import Papers.arxiv_0810_4840.QCMABase

import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Computability.Circuit.Quantum.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0810_4840.Binomial
import Papers.arxiv_0810_4840.QCMACircuit
import Papers.arxiv_0810_4840.ValiantVazirani

/-!
# Valiant–Vazirani Extended to `QCMA`: `PromiseQCMA =_R PromiseUQCMA` and Theorem 2

This module completes the main Section 5 (`unique_qma.tex:853-914`) theorems of Aharonov, Ben-Or,
Brandao, and Sattath (`arXiv:0810.4840`), proving `PromiseQCMA =_R PromiseUQCMA` and **Theorem 2**
(`thm:qcma_subset_rp`).

## Main results

- `PromiseQCMA_rpReducible_PromiseUQCMA`, `PromiseQCMA_classRPReducible_PromiseUQCMA`:
  `PromiseQCMA ≤_R PromiseUQCMA`.
- `PromiseQCMA_rpEquiv_PromiseUQCMA`: `PromiseQCMA =_R PromiseUQCMA` (`unique_qma.tex:246`).
- `PromiseQCMA_subset_PromiseRP_of_PromiseUQCMA_subset_PromiseRP`: **Theorem 2**
  (`thm:qcma_subset_rp`, `unique_qma.tex:859-861`), `PromiseUQCMA ⊆ PromiseRP → PromiseQCMA ⊆
  PromiseRP`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Complexity Cslib.Probability Cslib.BitString Cslib.Quantum
  Turing.MultiTapeTM Finset
open scoped BigOperators

/-- **`PromiseQCMA ≤_R PromiseUQCMA`** (`unique_qma.tex:856-914`): every problem in `PromiseQCMA`
admits a polynomial-time randomized reduction to a problem in `PromiseUQCMA`. -/
theorem PromiseQCMA_rpReducible_PromiseUQCMA {α : Type} {encA : α ↪ List Bool}
    {Q : PromiseProblem α} (hQ : Q ∈ PromiseQCMA encA) :
    ∃ (β : Type) (encB : β ↪ List Bool) (Q' : PromiseProblem β),
      Q' ∈ PromiseUQCMA encB ∧ PolyRPReducible encA encB Q Q' := by
  obtain ⟨V, hV⟩ := hQ
  obtain ⟨c, d, hbound0⟩ := exists_poly_upper_bound V.computableInPolyTime_witnessLength
  have hbound : ∀ n, V.witnessLength n ≤ polyBound c d n := hbound0
  set V₁ := amplifyQCMA V
  let V' : UniformVerifierFamily := qcmaUniqueVerifier V c d hbound
  let encQ := encQCMAQuery encA c d
  let Q' : PromiseProblem (QCMAQuery encA c d) :=
    { yes := {q | ∃ y : Fin (V'.witnessLength (encQ q).length) → Bool,
        (2 / 3 : ℝ) ≤ V'.acceptProb (encQ q) (ket y) ∧
        ∀ y' : Fin (V'.witnessLength (encQ q).length) → Bool, y' ≠ y →
          V'.acceptProb (encQ q) (ket y') ≤ (1 / 3 : ℝ)}
      no := {q | ∀ y : Fin (V'.witnessLength (encQ q).length) → Bool,
        V'.acceptProb (encQ q) (ket y) ≤ (1 / 3 : ℝ)}
      disjoint := Set.disjoint_left.mpr fun q ⟨y, hy, _⟩ hno => by linarith [hno y] }
  have hQ'_mem : Q' ∈ PromiseUQCMA encQ := ⟨V', fun q => ⟨id, id⟩⟩
  let mkQuery : α → ℕ → ℕ → List Bool → QCMAQuery encA c d := fun a j k seed =>
    let n := (encA a).length
    let m := polyBound c d n
    let len := (m + 2) * (m + 1)
    let j' := min j m
    let k' := min k (m + 2)
    let seed' := (seed ++ List.replicate len false).take len
    ⟨a, j', k', seed', Nat.min_le_right _ _, Nat.min_le_right _ _, by
      simp [seed', List.length_take]; rfl⟩
  let R : α → ProbComp (QCMAQuery encA c d) := fun a => do
    let l := V.witnessLength (encA a).length
    let m := polyBound c d (encA a).length
    let j ← ProbComp.sampleBoundedIndex l
    let k ← ProbComp.sampleDyadicIndex (l + 2)
    let seed ← BitString.sampleList ((m + 2) * (m + 1))
    return mkQuery a j k seed
  have hmk_pt : ComputableInPolyTime
      (fun p : ((α × ℕ) × ℕ) × List Bool => mkQuery p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encA encUnary) encUnary) encBits) encQ := by
    set encP := encPair (encPair (encPair encA encUnary) encUnary) encBits
    have hA : ComputableInPolyTime (fun p : ((α × ℕ) × ℕ) × List Bool => p.1.1.1) encP encA :=
      (ComputableInPolyTime.fst encA encUnary).comp
        ((ComputableInPolyTime.fst (encPair encA encUnary) encUnary).comp
          (ComputableInPolyTime.fst (encPair (encPair encA encUnary) encUnary) encBits))
    have hencA_bits : ComputableInPolyTime (fun p : ((α × ℕ) × ℕ) × List Bool => encA p.1.1.1)
        encP encBits :=
      (ComputableInPolyTime.id' (encIn := encA)).comp hA
    have hn_pt : ComputableInPolyTime (fun p : ((α × ℕ) × ℕ) × List Bool => (encA p.1.1.1).length)
        encP encUnary :=
      ComputableInPolyTime.length_bits_comp hencA_bits
    have hm_pt : ComputableInPolyTime
        (fun p : ((α × ℕ) × ℕ) × List Bool => polyBound c d (encA p.1.1.1).length)
        encP encUnary :=
      (computableInPolyTime_polyBound c d).comp hn_pt
    have hj_pt : ComputableInPolyTime (fun p : ((α × ℕ) × ℕ) × List Bool => p.1.1.2)
        encP encUnary :=
      (ComputableInPolyTime.snd encA encUnary).comp
        ((ComputableInPolyTime.fst (encPair encA encUnary) encUnary).comp
          (ComputableInPolyTime.fst (encPair (encPair encA encUnary) encUnary) encBits))
    have hk_pt : ComputableInPolyTime (fun p : ((α × ℕ) × ℕ) × List Bool => p.1.2)
        encP encUnary :=
      (ComputableInPolyTime.snd (encPair encA encUnary) encUnary).comp
        (ComputableInPolyTime.fst (encPair (encPair encA encUnary) encUnary) encBits)
    have hseed_pt : ComputableInPolyTime (fun p : ((α × ℕ) × ℕ) × List Bool => p.2)
        encP encBits :=
      ComputableInPolyTime.snd (encPair (encPair encA encUnary) encUnary) encBits
    have hmin_pt : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
        (encPair encUnary encUnary) encUnary := by
      have hcond : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
          (encPair encUnary encUnary) encBool := by fun_prop
      exact (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.fst encUnary encUnary)
        (ComputableInPolyTime.snd encUnary encUnary)).of_enc_eq fun p => by
        by_cases h : p.1 ≤ p.2 <;> simp [h, Nat.le_of_not_ge]
    have hj'_pt : ComputableInPolyTime
        (fun p : ((α × ℕ) × ℕ) × List Bool => min p.1.1.2 (polyBound c d (encA p.1.1.1).length))
        encP encUnary :=
      hmin_pt.comp (hj_pt.prod hm_pt)
    have hk'_pt : ComputableInPolyTime
        (fun p : ((α × ℕ) × ℕ) × List Bool => min p.1.2 (polyBound c d (encA p.1.1.1).length + 2))
        encP encUnary :=
      hmin_pt.comp (hk_pt.prod (by fun_prop))
    have hlen_pt : ComputableInPolyTime
        (fun p : ((α × ℕ) × ℕ) × List Bool =>
          (polyBound c d (encA p.1.1.1).length + 2) * (polyBound c d (encA p.1.1.1).length + 1))
        encP encUnary := by fun_prop
    have hoh_pt : ComputableInPolyTime
        (fun p : ((α × ℕ) × ℕ) × List Bool =>
          oneHotBits (polyBound c d (encA p.1.1.1).length + 1)
            (min p.1.1.2 (polyBound c d (encA p.1.1.1).length)))
        encP encBits :=
      computableInPolyTime_oneHotBits (by fun_prop) hj'_pt
    have hup_pt : ComputableInPolyTime
        (fun p : ((α × ℕ) × ℕ) × List Bool =>
          unaryPadBits (polyBound c d (encA p.1.1.1).length + 2)
            (min p.1.2 (polyBound c d (encA p.1.1.1).length + 2)))
        encP encBits :=
      computableInPolyTime_unaryPadBits (by fun_prop) hk'_pt
    have hseed'_pt : ComputableInPolyTime
        (fun p : ((α × ℕ) × ℕ) × List Bool =>
          (p.2 ++ List.replicate ((polyBound c d (encA p.1.1.1).length + 2) *
            (polyBound c d (encA p.1.1.1).length + 1)) false).take
            ((polyBound c d (encA p.1.1.1).length + 2) *
              (polyBound c d (encA p.1.1.1).length + 1)))
        encP encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsAppend hseed_pt
          (computableInPolyTime_replicate_false.comp hlen_pt)) hlen_pt
    have hfull := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hencA_bits hoh_pt) hup_pt)
      hseed'_pt
    exact hfull.of_enc_eq fun _ => rfl
  have hR_ppt : IsPPTOn encA encQ R := by
    have hl_pt : ComputableInPolyTime (fun a => V.witnessLength (encA a).length) encA encUnary :=
      V.computableInPolyTime_witnessLength.comp (ComputableInPolyTime.encoding_length encA)
    have hm_pt : ComputableInPolyTime (fun a => polyBound c d (encA a).length) encA encUnary :=
      (computableInPolyTime_polyBound c d).comp (ComputableInPolyTime.encoding_length encA)
    have hj : IsPPTOn encA encUnary
        (fun a : α => ProbComp.sampleBoundedIndex (V.witnessLength (encA a).length)) :=
      isPPTOn_sampleBoundedIndex hl_pt
    have hk : IsPPTOn (encPair encA encUnary) encUnary
        (fun p : α × ℕ => ProbComp.sampleDyadicIndex (V.witnessLength (encA p.1).length + 2)) :=
      isPPTOn_sampleDyadicIndex (by
        have := hl_pt.comp (ComputableInPolyTime.fst encA encUnary); fun_prop)
    have hstep : IsPPTOn (encPair (encPair encA encUnary) encUnary) encQ
        (fun p : (α × ℕ) × ℕ =>
          (fun w => mkQuery p.1.1 p.1.2 p.2 w) <$>
            BitString.sampleList
              ((polyBound c d (encA p.1.1).length + 2) *
                (polyBound c d (encA p.1.1).length + 1))) :=
      IsPPTOn.of_seeded (by
        have := hm_pt.comp ((ComputableInPolyTime.fst encA encUnary).comp
          (ComputableInPolyTime.fst (encPair encA encUnary) encUnary))
        fun_prop) hmk_pt
    have hinner : IsPPTOn (encPair encA encUnary) encQ
        (fun p : α × ℕ => do
          let k ← ProbComp.sampleDyadicIndex (V.witnessLength (encA p.1).length + 2)
          let seed ← BitString.sampleList
            ((polyBound c d (encA p.1).length + 2) * (polyBound c d (encA p.1).length + 1))
          return mkQuery p.1 p.2 k seed) := by
      simpa only [bind_pure_comp] using hk.bind_with hstep
    simpa only [R] using hj.bind_with hinner
  let pPoly : Polynomial ℕ :=
    Polynomial.C 96 * (Polynomial.C c * (Polynomial.X + 1) ^ d + Polynomial.C 5) ^ 2
  refine ⟨QCMAQuery encA c d, encQ, Q', hQ'_mem, polyRPReducible_iff.mpr
    ⟨pPoly, R, fun n => by
      simp only [pPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; positivity,
      hR_ppt, fun a ha q hq => ?_, fun a ha => ?_⟩⟩
  · -- Soundness on `a ∈ Q.no`
    simp only [R] at hq
    supp_cases hq with ⟨j, hj, hq⟩
    obtain ⟨k, _, seed, _, rfl⟩ := hq
    intro y
    set n := (encA a).length
    set l := V.witnessLength n
    set m := polyBound c d n
    have hlm : l ≤ m := hbound n
    have hj_le_l : j ≤ l := by
      rw [ProbComp.eval_sampleBoundedIndex] at hj
      simp only [PMF.mem_support_map_iff] at hj
      obtain ⟨idx, _, rfl⟩ := hj
      exact Nat.min_le_left _ _
    have hq_bin : (mkQuery a j k seed).bin = j := Nat.min_eq_left (hj_le_l.trans hlm)
    have hacc := acceptProb_qcmaUniqueVerifier_ket V c d hbound (mkQuery a j k seed)
      (hq_bin.trans_le hj_le_l) y
    change (qcmaUniqueVerifier V c d hbound).acceptProb _ _ ≤ (1 / 3 : ℝ)
    rw [hacc]
    split_ifs
    · have hlw_no : V'.witnessLength (encQ (mkQuery a j k seed)).length = l := by
        dsimp only [V', encQ]
        rw [witnessLength_qcmaUniqueVerifier, length_encQCMAQuery, recoverBaseLen_qcmaQueryLen]
      let y'' : Fin l → Bool := y ∘ Fin.cast hlw_no.symm
      have hamp_le : V₁.acceptProb (encA a) (ket y'') ≤ ((l + 3 : ℕ) : ℝ)⁻¹ :=
        amplifyQCMA_no V (encA a) y'' ((hV a).2 ha y'')
      have hle_p₁ : V₁.acceptProb (encA a) (ket y'') ≤
          (((mkQuery a j k seed).bin + 1 : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ) := by
        refine hamp_le.trans ?_
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos _) (by positivity)
      have hle1 : V₁.acceptProb (encA a) (ket y'') ≤ 1 :=
        (V₁.acceptProb_le (encA a) (ket y'')).trans_eq (by
          change ‖ket y''‖ ^ 2 = 1; rw [norm_ket, one_pow])
      have hbin := binomTail_le_of_le_div (K := 3) (q := l + 3)
        (a₁ := (mkQuery a j k seed).bin + 1) (a₂ := (mkQuery a j k seed).bin + 2)
        (by omega) (by omega) (by omega)
        (V₁.acceptProb_nonneg (encA a) (ket y'')) hle1 hle_p₁
      have hm2 : 2 * 3 * (l + 3) ^ 2 = 6 * (l + 3) ^ 2 := by ring
      have hτ2 : 3 * (l + 3) * (((mkQuery a j k seed).bin + 1) + ((mkQuery a j k seed).bin + 2)) =
          3 * (l + 3) * (2 * (mkQuery a j k seed).bin + 3) := by ring
      rw [hm2, hτ2] at hbin
      have h13 : (2 * (3 : ℝ))⁻¹ ≤ 1 / 3 := by norm_num
      exact hbin.trans h13
    · positivity
  · -- Completeness on `a ∈ Q.yes`
    set n := (encA a).length
    set l := V.witnessLength n
    set m := polyBound c d n
    have hlm : l ≤ m := hbound n
    obtain ⟨y₀, hy₀⟩ := (hV a).1 ha
    let fAmp : (Fin l → Bool) → ℝ := fun y => V₁.acceptProb (encA a) (ket y)
    have hne : (witnessYes fAmp (1 - ((l + 3 : ℕ) : ℝ)⁻¹)).Nonempty :=
      ⟨y₀, mem_witnessYes_iff.mpr (amplifyQCMA_yes V (encA a) y₀ hy₀)⟩
    obtain ⟨j₀, hj₀⟩ := exists_lightweight_gap_uniform l fAmp hne
    set p₁ : ℝ := ((j₀.val + 1 : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)
    set p₂ : ℝ := ((j₀.val + 2 : ℕ) : ℝ) / ((l + 3 : ℕ) : ℝ)
    have hlw : IsLightweightGap fAmp p₁ p₂ := by
      simpa only [p₁, p₂, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hj₀
    set S₁ := witnessYes fAmp p₂
    set S₂ := witnessGap fAmp p₁ p₂
    set S := S₁ ∪ S₂
    have hSne : S.Nonempty := hlw.1.mono Finset.subset_union_left
    let k₀ : ℕ := Nat.log 2 S.card + 2
    have hS_le : S.card ≤ 2 ^ l := (Finset.card_le_univ S).trans_eq (by simp)
    have hk₀_le : k₀ ≤ l + 2 := by
      have hlog : Nat.log 2 S.card ≤ l :=
        (Nat.log_mono_right hS_le).trans_eq (Nat.log_pow (by norm_num) l)
      omega
    have hk₀_le_m : k₀ ≤ m + 2 := by omega
    have hk₀_lt : k₀ < dyadicSize (l + 2) := lt_of_le_of_lt hk₀_le (lt_dyadicSize (l + 2))
    have hcard_lo : 2 ^ k₀ ≤ 4 * S.card := by
      have := Nat.pow_log_le_self 2 hSne.card_pos.ne'
      have : 2 ^ k₀ = 4 * 2 ^ Nat.log 2 S.card := by simp [k₀, pow_add]; ring
      omega
    have hcard_hi : 2 * S.card ≤ 2 ^ k₀ := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) S.card
      have : 2 ^ k₀ = 2 * 2 ^ (Nat.log 2 S.card + 1) := by simp [k₀, pow_add]; ring
      omega
    have hj₀_le_l : j₀.val ≤ l := Nat.le_of_lt_succ j₀.isLt
    have hj₀_le_m : j₀.val ≤ m := hj₀_le_l.trans hlm
    have hinner_seed :
        (1 / 24 : ℝ) ≤
          ((ProbComp.eval (BitString.sampleList ((m + 2) * (m + 1)))).toOuterMeasure
            ((fun seed => mkQuery a j₀.val k₀ seed) ⁻¹' Q'.yes)).toReal := by
      let goodSeed : ((Fin k₀ → BitString l) × BitString k₀) → Prop := fun s =>
        #{y ∈ S₁ | LinearHash.affineHash s y = 0} = 1 ∧
        #{y ∈ S₂ | LinearHash.affineHash s y = 0} = 0
      have hsub : {seed : List Bool |
          seed.length = (m + 2) * (m + 1) ∧ goodSeed (extractPaddedSeed m l k₀ seed)} ⊆
          (fun seed => mkQuery a j₀.val k₀ seed) ⁻¹' Q'.yes := by
        intro seed ⟨hseed_len, h1, h0⟩
        set q := mkQuery a j₀.val k₀ seed
        have hq_bin : q.bin = j₀.val := Nat.min_eq_left hj₀_le_m
        have hq_rows : q.hashRows = k₀ := Nat.min_eq_left hk₀_le_m
        have hq_seed : q.seed = seed := by
          dsimp only [q, mkQuery]; rw [List.take_left' hseed_len]
        have hlw_eq : V'.witnessLength (encQ q).length = l := by
          change (qcmaUniqueVerifier V c d hbound).witnessLength
            ((encQCMAQuery encA c d) q).length = V.witnessLength (encA q.inst).length
          rw [witnessLength_qcmaUniqueVerifier, length_encQCMAQuery, recoverBaseLen_qcmaQueryLen]
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
        have hy_mem : y ∈ Finset.filter (fun y =>
            LinearHash.affineHash (extractPaddedSeed m l k₀ seed) y = 0) S₁ := by
          rw [hy]; exact Finset.mem_singleton_self y
        rw [Finset.mem_filter] at hy_mem
        have hyS₁ : p₂ ≤ fAmp y := mem_witnessYes_iff.mp hy_mem.1
        refine ⟨y ∘ Fin.cast hlw_eq, ?_, fun y' hy' => ?_⟩
        · have hacc := acceptProb_qcmaUniqueVerifier_ket V c d hbound q
            (hq_bin.trans_le hj₀_le_l) (y ∘ Fin.cast hlw_eq)
          have hcast_id : (y ∘ Fin.cast hlw_eq) ∘ Fin.cast hlw_eq.symm = y := by
            funext i; rfl
          rw [hcast_id, hq_bin, hq_rows, hq_seed, ite_eq_left hy_mem.2] at hacc
          change (2 / 3 : ℝ) ≤ (qcmaUniqueVerifier V c d hbound).acceptProb _ _
          rw [hacc]
          have hle1 : V₁.acceptProb (encA a) (ket y) ≤ 1 :=
            (V₁.acceptProb_le (encA a) (ket y)).trans_eq (by
              change ‖ket y‖ ^ 2 = 1; rw [norm_ket, one_pow])
          have hbin := one_sub_le_binomTail_of_div_le (K := 3) (q := l + 3)
            (a₁ := j₀.val + 1) (a₂ := j₀.val + 2) (by omega) (by omega) (by omega)
            (V₁.acceptProb_nonneg (encA a) (ket y)) hle1 hyS₁
          have hm2 : 2 * 3 * (l + 3) ^ 2 = 6 * (l + 3) ^ 2 := by ring
          have hτ2 : 3 * (l + 3) * ((j₀.val + 1) + (j₀.val + 2)) =
              3 * (l + 3) * (2 * j₀.val + 3) := by ring
          rw [hm2, hτ2] at hbin
          have h23 : (2 / 3 : ℝ) ≤ 1 - (2 * (3 : ℝ))⁻¹ := by norm_num
          exact h23.trans hbin
        · have hacc := acceptProb_qcmaUniqueVerifier_ket V c d hbound q
            (hq_bin.trans_le hj₀_le_l) y'
          let y'' : Fin l → Bool := y' ∘ Fin.cast hlw_eq.symm
          rw [hq_bin, hq_rows, hq_seed] at hacc
          change (qcmaUniqueVerifier V c d hbound).acceptProb _ _ ≤ (1 / 3 : ℝ)
          rw [hacc]
          split_ifs with h0'
          · have hy''_ne : y'' ≠ y := by
              intro hEq; apply hy'; funext i
              exact congrFun hEq (Fin.cast hlw_eq i)
            have hle_p₁ : fAmp y'' ≤ p₁ := by
              by_contra hgt
              push Not at hgt
              by_cases hge : p₂ ≤ fAmp y''
              · have hm1 : y'' ∈ Finset.filter (fun z =>
                    LinearHash.affineHash (extractPaddedSeed m l k₀ seed) z = 0) S₁ :=
                  Finset.mem_filter.mpr ⟨mem_witnessYes_iff.mpr hge, h0'⟩
                rw [hy, Finset.mem_singleton] at hm1; exact hy''_ne hm1
              · push Not at hge
                have hm2 : y'' ∈ Finset.filter (fun z =>
                    LinearHash.affineHash (extractPaddedSeed m l k₀ seed) z = 0) S₂ :=
                  Finset.mem_filter.mpr ⟨mem_witnessGap_iff.mpr ⟨hgt, hge⟩, h0'⟩
                have hpos : 0 < #{z ∈ S₂ |
                    LinearHash.affineHash (extractPaddedSeed m l k₀ seed) z = 0} :=
                  Finset.card_pos.mpr ⟨y'', hm2⟩
                omega
            have hle1 : V₁.acceptProb (encA a) (ket y'') ≤ 1 :=
              (V₁.acceptProb_le (encA a) (ket y'')).trans_eq (by
                change ‖ket y''‖ ^ 2 = 1; rw [norm_ket, one_pow])
            have hbin := binomTail_le_of_le_div (K := 3) (q := l + 3)
              (a₁ := j₀.val + 1) (a₂ := j₀.val + 2) (by omega) (by omega) (by omega)
              (V₁.acceptProb_nonneg (encA a) (ket y'')) hle1 hle_p₁
            have hm2 : 2 * 3 * (l + 3) ^ 2 = 6 * (l + 3) ^ 2 := by ring
            have hτ2 : 3 * (l + 3) * ((j₀.val + 1) + (j₀.val + 2)) =
                3 * (l + 3) * (2 * j₀.val + 3) := by ring
            rw [hm2, hτ2] at hbin
            have h13 : (2 * (3 : ℝ))⁻¹ ≤ 1 / 3 := by norm_num
            exact hbin.trans h13
          · positivity
      have hne_top_seed :
          (ProbComp.eval (BitString.sampleList ((m + 2) * (m + 1)))).toOuterMeasure
            ((fun seed => mkQuery a j₀.val k₀ seed) ⁻¹' Q'.yes) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [PMF.toOuterMeasure_apply]
          exact (tsum_le_tsum (Set.indicator_le_self _ _)).trans_eq (PMF.tsum_coe _))
      have hmeas_eq :
          (ProbComp.eval (BitString.sampleList ((m + 2) * (m + 1)))).toOuterMeasure
            {seed | seed.length = (m + 2) * (m + 1) ∧ goodSeed (extractPaddedSeed m l k₀ seed)} =
          (ProbComp.eval (BitString.sampleList ((m + 2) * (m + 1)))).toOuterMeasure
            {seed | goodSeed (extractPaddedSeed m l k₀ seed)} := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun seed => ?_
        by_cases hlen : seed.length = (m + 2) * (m + 1)
        · simp [Set.indicator, hlen]
        · have hzero : BitString.uniformList ((m + 2) * (m + 1)) seed = 0 := by
            rw [BitString.uniformList, PMF.map_apply, tsum_eq_zero_iff]
            intro v
            exact ite_eq_right fun h => hlen (by rw [h, List.length_ofFn])
          simp only [BitString.eval_sampleList, Set.indicator, Set.mem_ofPred_eq, hzero, ite_self]
      have hmono :
          ((ProbComp.eval (BitString.sampleList ((m + 2) * (m + 1)))).toOuterMeasure
            {seed | goodSeed (extractPaddedSeed m l k₀ seed)}).toReal ≤
          ((ProbComp.eval (BitString.sampleList ((m + 2) * (m + 1)))).toOuterMeasure
            ((fun seed => mkQuery a j₀.val k₀ seed) ⁻¹' Q'.yes)).toReal := by
        rw [← hmeas_eq]
        exact ENNReal.toReal_mono hne_top_seed (MeasureTheory.OuterMeasure.mono _ hsub)
      refine le_trans ?_ hmono
      rw [toOuterMeasure_sampleList_extractPaddedSeed hlm hk₀_le_m goodSeed]
      have hcardY : Fintype.card (BitString k₀) = 2 ^ k₀ := by simp [BitString]
      have hdisj : Disjoint S₁ S₂ := disjoint_witnessYes_witnessGap fAmp p₁ p₂
      have hScard : S.card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
      exact alternative_valiant_vazirani_lightweight_gap
        (LinearHash.isPairwiseIndependentHash_affineHash k₀ l) hdisj 0 hlw.1 hlw.2
        (hScard ▸ hcardY.symm ▸ hcard_lo) (hScard ▸ hcardY.symm ▸ hcard_hi)
    have hk₀_prob : ((dyadicSize (l + 2) : ℝ))⁻¹ ≤
        ((ProbComp.eval (ProbComp.sampleDyadicIndex (l + 2))).toOuterMeasure {k₀}).toReal := by
      rw [ProbComp.eval_sampleDyadicIndex, PMF.toOuterMeasure_map_apply]
      have hpre : Fin.val ⁻¹' ({k₀} : Set ℕ) = {⟨k₀, hk₀_lt⟩} := by ext x; simp [Fin.ext_iff]
      rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hbind_k := PMF.toOuterMeasure_bind_ge_mul
      (ProbComp.eval (ProbComp.sampleDyadicIndex (l + 2)))
      (fun k => ProbComp.eval (do
        let seed ← BitString.sampleList ((m + 2) * (m + 1))
        return mkQuery a j₀.val k seed))
      {k₀} Q'.yes (s₂ := (1 / 24 : ℝ)) (by norm_num) hk₀_prob
      (fun k _ hk => by
        have hk' := Set.mem_singleton_iff.mp hk; subst hk'
        simpa [ProbComp.eval_bind, ProbComp.eval_pure, PMF.toOuterMeasure_map_apply] using
          hinner_seed)
    rw [← ProbComp.eval_bind] at hbind_k
    have hj₀_lt : j₀.val < dyadicSize l := lt_of_le_of_lt hj₀_le_l (lt_dyadicSize l)
    have hj₀_prob : ((dyadicSize l : ℝ))⁻¹ ≤
        ((ProbComp.eval (ProbComp.sampleBoundedIndex l)).toOuterMeasure {j₀.val}).toReal := by
      rw [ProbComp.eval_sampleBoundedIndex, PMF.toOuterMeasure_map_apply]
      have hsub : ({⟨j₀.val, hj₀_lt⟩} : Set (Fin (dyadicSize l))) ⊆
          (fun idx : Fin (dyadicSize l) => min l idx.val) ⁻¹' {j₀.val} := by
        intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
        simp [Nat.min_eq_right hj₀_le_l]
      have hne_top_j :
          (PMF.uniformOfFintype (Fin (dyadicSize l))).toOuterMeasure
            ((fun idx : Fin (dyadicSize l) => min l idx.val) ⁻¹' {j₀.val}) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [PMF.toOuterMeasure_apply]
          exact (tsum_le_tsum (Set.indicator_le_self _ _)).trans_eq (PMF.tsum_coe _))
      have hmono :
          ((PMF.uniformOfFintype (Fin (dyadicSize l))).toOuterMeasure {⟨j₀.val, hj₀_lt⟩}).toReal ≤
          ((PMF.uniformOfFintype (Fin (dyadicSize l))).toOuterMeasure
            ((fun idx : Fin (dyadicSize l) => min l idx.val) ⁻¹' {j₀.val})).toReal :=
        ENNReal.toReal_mono hne_top_j (MeasureTheory.OuterMeasure.mono _ hsub)
      refine le_trans ?_ hmono
      rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hbind_j := PMF.toOuterMeasure_bind_ge_mul
      (ProbComp.eval (ProbComp.sampleBoundedIndex l))
      (fun j => ProbComp.eval (do
        let k ← ProbComp.sampleDyadicIndex (l + 2)
        let seed ← BitString.sampleList ((m + 2) * (m + 1))
        return mkQuery a j k seed))
      {j₀.val} Q'.yes (s₂ := ((dyadicSize (l + 2) : ℝ))⁻¹ * (1 / 24)) (by positivity) hj₀_prob
      (fun j _ hj => by simpa [Set.mem_singleton_iff.mp hj] using hbind_k)
    rw [← ProbComp.eval_bind] at hbind_j
    refine le_trans ?_ hbind_j
    have hd1 : (dyadicSize l : ℝ) ≤ 2 * ((m + 5 : ℕ) : ℝ) := by
      have : dyadicSize l ≤ 2 * (m + 5) := by have := dyadicSize_le l; omega
      exact_mod_cast this
    have hd2 : (dyadicSize (l + 2) : ℝ) ≤ 2 * ((m + 5 : ℕ) : ℝ) := by
      have : dyadicSize (l + 2) ≤ 2 * (m + 5) := by have := dyadicSize_le (l + 2); omega
      exact_mod_cast this
    have hp_val : ((pPoly.eval n : ℕ) : ℝ) = 96 * ((m + 5 : ℕ) : ℝ) ^ 2 := by
      have hnat : pPoly.eval n = 96 * (m + 5) ^ 2 := by
        simp only [pPoly, m, polyBound_eq_mul_pow, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact_mod_cast hnat
    rw [hp_val]
    have hmul_le : (dyadicSize l : ℝ) * (dyadicSize (l + 2) : ℝ) * 24 ≤
        96 * ((m + 5 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ dyadicSize l := by positivity
      have : (0 : ℝ) ≤ dyadicSize (l + 2) := by positivity
      nlinarith
    have hpos_d1 : (0 : ℝ) < dyadicSize l := by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_dyadicSize l)
    have hpos_d2 : (0 : ℝ) < dyadicSize (l + 2) := by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_dyadicSize (l + 2))
    rw [show ((dyadicSize l : ℝ))⁻¹ * (((dyadicSize (l + 2) : ℝ))⁻¹ * (1 / 24)) =
        ((dyadicSize l : ℝ) * (dyadicSize (l + 2) : ℝ) * 24)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) hmul_le

/-- **`PromiseQCMA ≤_R PromiseUQCMA`** in class-reducibility form. -/
theorem PromiseQCMA_classRPReducible_PromiseUQCMA :
    PromiseClassRPReducible PromiseQCMA PromiseUQCMA :=
  fun {_} _ _ hQ => PromiseQCMA_rpReducible_PromiseUQCMA hQ

/-- **`PromiseQCMA =_R PromiseUQCMA`** (`unique_qma.tex:246, 856-914`). -/
theorem PromiseQCMA_rpEquiv_PromiseUQCMA :
    PromiseClassRPEquiv PromiseQCMA PromiseUQCMA :=
  ⟨PromiseQCMA_classRPReducible_PromiseUQCMA,
    PromiseClassRPReducible.of_subset (C₁ := PromiseUQCMA) (C₂ := PromiseQCMA)
      (fun {_} _ => PromiseUQCMA_subset_PromiseQCMA)⟩

/-- **Theorem 2 (`thm:qcma_subset_rp`, `unique_qma.tex:859-861`)**: if `PromiseUQCMA ⊆ PromiseRP`
then `PromiseQCMA ⊆ PromiseRP`. -/
theorem PromiseQCMA_subset_PromiseRP_of_PromiseUQCMA_subset_PromiseRP
    (h : ∀ {β : Type} {encB : β ↪ List Bool}, PromiseUQCMA encB ⊆ PromiseRP encB)
    {α : Type} {encA : α ↪ List Bool} :
    PromiseQCMA encA ⊆ PromiseRP encA :=
  PromiseClassRPReducible.subset_PromiseRP PromiseQCMA_classRPReducible_PromiseUQCMA
    (fun {_} _ => h) encA

end Papers.arxiv_0810_4840
