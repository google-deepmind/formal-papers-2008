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

public import Papers.arxiv_0810_4840.HamiltonianReversible

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Reversible Building Blocks for the Hamiltonian Hadamard-Test Gadget

This module supplies the local classical reversible subroutines invoked inside the 1-D Hamiltonian
Hadamard-test gadget (`HamiltonianGadget.lean`):

- `cswapBitCodes`, `swapSiteCodes`: controlled 2-site swap moving the unique active bond
  `(j, j + 1)` into a fixed `2 * q`-qubit scratchpad register.
- `eqVecCodes`: self-uncomputing `m`-bit vector equality check.
- `rawAnsCodes`: 10-gate final classical acceptance decision covering all five modes
  (`diag`, `re`, `im`, `shift`, idle).
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Turing.MultiTapeTM Finset
open scoped BigOperators

section GadgetClassicalHelpers

/-- Controlled SWAP of wires `a` and `b` controlled by `ctrl`. -/
@[expose] def cswapBitCodes (ctrl a b : ℕ) : List GateCode :=
  [(false, b, [a]), (false, a, [ctrl, b]), (false, b, [a])]

theorem isClassical_cswapBitCodes {W ctrl a b : ℕ}
    (hc : ctrl < W) (ha : a < W) (hb : b < W) (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b) :
    GateCode.IsClassical W (cswapBitCodes ctrl a b) := by
  intro g hg
  simp only [cswapBitCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega

theorem readBit_classicalRun_cswapBitCodes {W ctrl a b : ℕ}
    (_hc : ctrl < W) (ha : a < W) (hb : b < W) (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b)
    (X : Fin W → Bool) (p : ℕ) :
    readBit (GateCode.classicalRun (cswapBitCodes ctrl a b) X) p =
      if readBit X ctrl = true then
        if p = a then readBit X b else if p = b then readBit X a else readBit X p
      else readBit X p := by
  have hstep (Z : Fin W → Bool) (t : ℕ) (cs : List ℕ) (ht : t < W) (q : ℕ) :
      readBit (GateCode.classicalStep (false, t, cs) Z) q =
        if q = t then (readBit Z t ^^ cs.all (readBit Z)) else readBit Z q := by
    rw [GateCode.readBit_classicalStep]
    by_cases hq : q = t
    · subst hq; simp [ht]
    · simp [hq]
  unfold cswapBitCodes
  set X1 := GateCode.classicalStep (false, b, [a]) X
  set X2 := GateCode.classicalStep (false, a, [ctrl, b]) X1
  set X3 := GateCode.classicalStep (false, b, [a]) X2
  change readBit X3 p = _
  have h1 (q : ℕ) : readBit X1 q =
      if q = b then (readBit X b ^^ readBit X a) else readBit X q := by
    simpa [X1] using hstep X b [a] hb q
  have h2 (q : ℕ) : readBit X2 q =
      if q = a then (readBit X1 a ^^ (readBit X1 ctrl && readBit X1 b)) else readBit X1 q := by
    simpa [X2] using hstep X1 a [ctrl, b] ha q
  have h3 (q : ℕ) : readBit X3 q =
      if q = b then (readBit X2 b ^^ readBit X2 a) else readBit X2 q := by
    simpa [X3] using hstep X2 b [a] hb q
  have h1a : readBit X1 a = readBit X a := by rw [h1, ite_eq_right hab]
  have h1c : readBit X1 ctrl = readBit X ctrl := by rw [h1, ite_eq_right hcb]
  have h1b : readBit X1 b = (readBit X b ^^ readBit X a) := by rw [h1, ite_eq_left rfl]
  by_cases hpa : p = a
  · subst hpa
    rw [h3, ite_eq_right hab, h2, ite_eq_left rfl, h1a, h1c, h1b, ite_eq_left rfl]
    cases readBit X ctrl <;> cases readBit X p <;> cases readBit X b <;> rfl
  · by_cases hpb : p = b
    · subst hpb
      rw [h3, ite_eq_left rfl, h2, ite_eq_right hab.symm, h2, ite_eq_left rfl, h1a, h1c, h1b,
        ite_eq_right hab.symm, ite_eq_left rfl]
      cases readBit X ctrl <;> cases readBit X a <;> cases readBit X p <;> rfl
    · rw [h3, ite_eq_right hpb, h2, ite_eq_right hpa, h1, ite_eq_right hpb]
      split_ifs <;> rfl

/-- Controlled SWAP of adjacent 2-site witness block `(j, j + 1)` with the `2 * q`-qubit scratchpad
`sBase` controlled by 1-hot wire `ctrlBase + j`, for all `j < L`. -/
@[expose] def swapSiteCodes (L q ctrlBase witBase sBase : ℕ) : List GateCode :=
  (List.range L).flatMap fun j =>
    (List.range q).flatMap (fun b =>
      cswapBitCodes (ctrlBase + j) (witBase + j * q + b) (sBase + b)) ++
    (List.range q).flatMap (fun b =>
      cswapBitCodes (ctrlBase + j) (witBase + (j + 1) * q + b) (sBase + q + b))

theorem isClassical_swapSiteCodes {W L q ctrlBase witBase sBase : ℕ}
    (hw : witBase + (L + 1) * q ≤ ctrlBase) (hc : ctrlBase + L ≤ sBase)
    (hs : sBase + 2 * q ≤ W) :
    GateCode.IsClassical W (swapSiteCodes L q ctrlBase witBase sBase) := by
  intro g hg
  unfold swapSiteCodes at hg
  obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
  have hj' : j < L := List.mem_range.mp hj
  have hmul : (j + 1) * q ≤ L * q := Nat.mul_le_mul_right q (by omega)
  have hmul2 : (j + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
  have hmulL : L * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨b, hb, hg⟩ := List.mem_flatMap.mp hg
    have hb' : b < q := List.mem_range.mp hb
    have hjq : j * q + b < (L + 1) * q := by
      have : j * q + q = (j + 1) * q := by ring
      omega
    exact isClassical_cswapBitCodes (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) g hg
  · obtain ⟨b, hb, hg⟩ := List.mem_flatMap.mp hg
    have hb' : b < q := List.mem_range.mp hb
    have hjq : (j + 1) * q + b < (L + 1) * q := by
      have : (j + 1) * q + q = (j + 2) * q := by ring
      omega
    exact isClassical_cswapBitCodes (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) g hg

private theorem computableInPolyTime_cswapBitCodes {γ : Type} {enc : γ ↪ List Bool}
    {fc fa fb : γ → ℕ}
    (hc : ComputableInPolyTime fc enc encUnary) (ha : ComputableInPolyTime fa enc encUnary)
    (hb : ComputableInPolyTime fb enc encUnary) :
    ComputableInPolyTime (fun x => cswapBitCodes (fc x) (fa x) (fb x))
      enc (encList encGateCode) := by
  have hg1 : ComputableInPolyTime (fun x => ((false, fb x, [fa x]) : GateCode)) enc encGateCode :=
    (ComputableInPolyTime.const false).prod
      (hb.prod (ComputableInPolyTime.cons' ha (ComputableInPolyTime.const [])))
  have hg2 : ComputableInPolyTime (fun x => ((false, fa x, [fc x, fb x]) : GateCode))
      enc encGateCode :=
    (ComputableInPolyTime.const false).prod
      (ha.prod (ComputableInPolyTime.cons' hc
        (ComputableInPolyTime.cons' hb (ComputableInPolyTime.const []))))
  exact (ComputableInPolyTime.cons' hg1
    (ComputableInPolyTime.cons' hg2
      (ComputableInPolyTime.cons' hg1 (ComputableInPolyTime.const [])))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_swapSiteCodes {γ : Type} {enc : γ ↪ List Bool}
    {fL fC fW fS : γ → ℕ} (q : ℕ)
    (hL : ComputableInPolyTime fL enc encUnary) (hC : ComputableInPolyTime fC enc encUnary)
    (hW : ComputableInPolyTime fW enc encUnary) (hS : ComputableInPolyTime fS enc encUnary) :
    ComputableInPolyTime (fun a => swapSiteCodes (fL a) q (fC a) (fW a) (fS a))
      enc (encList encGateCode) := by
  have hbody : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (List.range q).flatMap (fun b =>
          cswapBitCodes (fC p.1 + p.2) (fW p.1 + p.2 * q + b) (fS p.1 + b)) ++
        (List.range q).flatMap (fun b =>
          cswapBitCodes (fC p.1 + p.2) (fW p.1 + (p.2 + 1) * q + b) (fS p.1 + q + b)))
      (encPair enc encUnary) (encList encGateCode) := by
    have hp1 := ComputableInPolyTime.fst enc encUnary
    have hp2 := ComputableInPolyTime.snd enc encUnary
    have hq1 := ComputableInPolyTime.fst (encPair enc encUnary) encUnary
    have hq2 := ComputableInPolyTime.snd (encPair enc encUnary) encUnary
    have hC' := (hC.comp hp1).comp hq1
    have hW' := (hW.comp hp1).comp hq1
    have hS' := (hS.comp hp1).comp hq1
    have hj' := hp2.comp hq1
    have hb1 := computableInPolyTime_cswapBitCodes
      (by fun_prop : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => fC r.1.1 + r.1.2) _ _)
      (by fun_prop : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => fW r.1.1 + r.1.2 * q + r.2) _ _)
      (by fun_prop : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => fS r.1.1 + r.2) _ _)
    have hb2 := computableInPolyTime_cswapBitCodes
      (by fun_prop : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => fC r.1.1 + r.1.2) _ _)
      (by fun_prop : ComputableInPolyTime
        (fun r : (γ × ℕ) × ℕ => fW r.1.1 + (r.1.2 + 1) * q + r.2) _ _)
      (by fun_prop : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ => fS r.1.1 + q + r.2) _ _)
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.const (List.range q)) hb1)
      (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.const (List.range q)) hb2)
  exact (ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp hL) hbody).of_enc_eq fun _ => rfl

theorem readBit_classicalRun_swapSiteCodes_inactive {W L q ctrlBase witBase sBase : ℕ}
    (hw : witBase + (L + 1) * q ≤ ctrlBase) (hc : ctrlBase + L ≤ sBase)
    (hs : sBase + 2 * q ≤ W) (X : Fin W → Bool)
    (hzero : ∀ j < L, readBit X (ctrlBase + j) = false) (p : ℕ) :
    readBit (GateCode.classicalRun (swapSiteCodes L q ctrlBase witBase sBase) X) p =
      readBit X p := by
  suffices h : ∀ k ≤ L,
      GateCode.classicalRun
        ((List.range k).flatMap fun j =>
          (List.range q).flatMap (fun b =>
            cswapBitCodes (ctrlBase + j) (witBase + j * q + b) (sBase + b)) ++
          (List.range q).flatMap (fun b =>
            cswapBitCodes (ctrlBase + j) (witBase + (j + 1) * q + b) (sBase + q + b))) X = X by
    rw [swapSiteCodes, h L le_rfl]
  intro k hk
  induction k with
  | zero => simp [GateCode.classicalRun]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, GateCode.classicalRun_append,
      ih (by omega), GateCode.classicalRun_append]
    have hnoop : ∀ (f g : ℕ → ℕ) (m : ℕ),
        (∀ b < m, f b < W ∧ g b < W ∧ ctrlBase + k ≠ f b ∧ ctrlBase + k ≠ g b ∧ f b ≠ g b) →
        GateCode.classicalRun
          ((List.range m).flatMap fun b => cswapBitCodes (ctrlBase + k) (f b) (g b)) X = X := by
      intro f g m hfg
      induction m with
      | zero => simp [GateCode.classicalRun]
      | succ m ihm =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          GateCode.classicalRun_append, ihm (fun b hb => hfg b (by omega))]
        obtain ⟨hf, hg, h1, h2, h3⟩ := hfg m (Nat.lt_succ_self m)
        refine funext_readBit fun r => ?_
        rw [readBit_classicalRun_cswapBitCodes (by omega) hf hg h1 h2 h3 X r,
          hzero k (by omega)]
        rfl
    have h1 := hnoop (fun b => witBase + k * q + b) (fun b => sBase + b) q fun b hb => by
      have : (k + 1) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
      have : k * q + q = (k + 1) * q := by ring
      omega
    have h2 := hnoop (fun b => witBase + (k + 1) * q + b) (fun b => sBase + q + b) q fun b hb => by
      have : (k + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
      have : (k + 1) * q + q = (k + 2) * q := by ring
      omega
    rw [h1, h2]

theorem readBit_classicalRun_swapSiteCodes_oneHot {W L q ctrlBase witBase sBase j₀ : ℕ}
    (hj₀ : j₀ < L) (hw : witBase + (L + 1) * q ≤ ctrlBase) (hc : ctrlBase + L ≤ sBase)
    (hs : sBase + 2 * q ≤ W) (X : Fin W → Bool)
    (hone : ∀ j < L, readBit X (ctrlBase + j) = decide (j = j₀)) (p : ℕ) :
    readBit (GateCode.classicalRun (swapSiteCodes L q ctrlBase witBase sBase) X) p =
      if witBase + j₀ * q ≤ p ∧ p < witBase + j₀ * q + 2 * q then
        readBit X (sBase + (p - (witBase + j₀ * q)))
      else if sBase ≤ p ∧ p < sBase + 2 * q then
        readBit X (witBase + j₀ * q + (p - sBase))
      else readBit X p := by
  have hnoop_range : ∀ (S : List ℕ) (Z : Fin W → Bool),
      (∀ j ∈ S, j < L ∧ readBit Z (ctrlBase + j) = false) →
      GateCode.classicalRun
        (S.flatMap fun j =>
          (List.range q).flatMap (fun b =>
            cswapBitCodes (ctrlBase + j) (witBase + j * q + b) (sBase + b)) ++
          (List.range q).flatMap (fun b =>
            cswapBitCodes (ctrlBase + j) (witBase + (j + 1) * q + b) (sBase + q + b))) Z = Z := by
    intro S Z hS
    induction S with
    | nil => simp [GateCode.classicalRun]
    | cons j rest ih =>
      rw [List.flatMap_cons, GateCode.classicalRun_append]
      obtain ⟨hjL, hj0⟩ := hS j List.mem_cons_self
      have hone_j : GateCode.classicalRun
          ((List.range q).flatMap (fun b =>
            cswapBitCodes (ctrlBase + j) (witBase + j * q + b) (sBase + b)) ++
          (List.range q).flatMap (fun b =>
            cswapBitCodes (ctrlBase + j) (witBase + (j + 1) * q + b) (sBase + q + b))) Z = Z := by
        rw [GateCode.classicalRun_append]
        have hloop : ∀ (f g : ℕ → ℕ) (m : ℕ),
            (∀ b < m, f b < W ∧ g b < W ∧ ctrlBase + j ≠ f b ∧ ctrlBase + j ≠ g b ∧ f b ≠ g b) →
            GateCode.classicalRun
              ((List.range m).flatMap fun b => cswapBitCodes (ctrlBase + j) (f b) (g b)) Z =
              Z := by
          intro f g m hfg
          induction m with
          | zero => simp [GateCode.classicalRun]
          | succ m ihm =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
              GateCode.classicalRun_append, ihm (fun b hb => hfg b (by omega))]
            obtain ⟨hf, hg, h1, h2, h3⟩ := hfg m (Nat.lt_succ_self m)
            refine funext_readBit fun r => ?_
            rw [readBit_classicalRun_cswapBitCodes (by omega) hf hg h1 h2 h3 Z r, hj0]; rfl
        have ha := hloop (fun b => witBase + j * q + b) (fun b => sBase + b) q fun b hb => by
          have : (j + 1) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
          have : j * q + q = (j + 1) * q := by ring
          omega
        have hb := hloop (fun b => witBase + (j + 1) * q + b) (fun b => sBase + q + b) q
          fun b hb => by
            have : (j + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
            have : (j + 1) * q + q = (j + 2) * q := by ring
            omega
        rw [ha, hb]
      rw [hone_j]
      exact ih fun j' hj' => hS j' (List.mem_cons_of_mem _ hj')
  have hsplit_range : List.range L = List.range j₀ ++ [j₀] ++
      (List.range (L - (j₀ + 1))).map (fun t => j₀ + 1 + t) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_range]
      by_cases h1 : i < j₀
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [h1]),
          List.getElem_range]
      · by_cases h2 : i = j₀
        · subst h2
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
          simp; omega
  have hswap_block : ∀ (a0 b0 m : ℕ) (Z : Fin W → Bool),
      readBit Z (ctrlBase + j₀) = true →
      a0 + m ≤ ctrlBase → ctrlBase + L ≤ b0 → b0 + m ≤ W →
      ∀ r, readBit (GateCode.classicalRun
        ((List.range m).flatMap fun b => cswapBitCodes (ctrlBase + j₀) (a0 + b) (b0 + b)) Z) r =
        if a0 ≤ r ∧ r < a0 + m then readBit Z (b0 + (r - a0))
        else if b0 ≤ r ∧ r < b0 + m then readBit Z (a0 + (r - b0))
        else readBit Z r := by
    intro a0 b0 m Z htrue ha0 hb0 hbm
    induction m with
    | zero =>
      intro r
      simp only [List.range_zero, List.flatMap_nil, GateCode.classicalRun_nil]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    | succ m ihm =>
      intro r
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        GateCode.classicalRun_append,
        readBit_classicalRun_cswapBitCodes (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)]
      have hcm := ihm (by omega) (by omega) (ctrlBase + j₀)
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hcm
      rw [hcm, htrue, ite_eq_left rfl]
      by_cases hr1 : r = a0 + m
      · subst hr1
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        have := ihm (by omega) (by omega) (b0 + m)
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
        rw [this]; congr 1; omega
      · by_cases hr2 : r = b0 + m
        · subst hr2
          rw [ite_eq_right hr1, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega)]
          have := ihm (by omega) (by omega) (a0 + m)
          rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
          rw [this]; congr 1; omega
        · rw [ite_eq_right hr1, ite_eq_right hr2, ihm (by omega) (by omega) r]
          by_cases ha : a0 ≤ r ∧ r < a0 + m
          · rw [ite_eq_left ha, ite_eq_left (show a0 ≤ r ∧ r < a0 + (m + 1) by omega)]
          · rw [ite_eq_right ha, ite_eq_right (show ¬ (a0 ≤ r ∧ r < a0 + (m + 1)) by omega)]
            by_cases hb : b0 ≤ r ∧ r < b0 + m
            · rw [ite_eq_left hb, ite_eq_left (show b0 ≤ r ∧ r < b0 + (m + 1) by omega)]
            · rw [ite_eq_right hb,
                ite_eq_right (show ¬ (b0 ≤ r ∧ r < b0 + (m + 1)) by omega)]
  unfold swapSiteCodes
  rw [hsplit_range, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    GateCode.classicalRun_append, GateCode.classicalRun_append]
  rw [hnoop_range (List.range j₀) X fun j hj => by
      have hj' := List.mem_range.mp hj
      exact ⟨by omega, by rw [hone j (by omega)]; simp [show j ≠ j₀ by omega]⟩]
  have hact_j₀ : readBit X (ctrlBase + j₀) = true := by rw [hone j₀ hj₀]; simp
  set Y1 := GateCode.classicalRun
    ((List.range q).flatMap (fun b =>
      cswapBitCodes (ctrlBase + j₀) (witBase + j₀ * q + b) (sBase + b))) X
  set Y2 := GateCode.classicalRun
    ((List.range q).flatMap (fun b =>
      cswapBitCodes (ctrlBase + j₀) (witBase + (j₀ + 1) * q + b) (sBase + q + b))) Y1
  have hmul1 : (j₀ + 1) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
  have hmul2 : (j₀ + 2) * q ≤ (L + 1) * q := Nat.mul_le_mul_right q (by omega)
  have he1 : (j₀ + 1) * q = j₀ * q + q := by ring
  have he3 : (j₀ + 1) * q + q = (j₀ + 2) * q := by ring
  have hY1 (r : ℕ) : readBit Y1 r =
      if witBase + j₀ * q ≤ r ∧ r < witBase + j₀ * q + q then
        readBit X (sBase + (r - (witBase + j₀ * q)))
      else if sBase ≤ r ∧ r < sBase + q then
        readBit X (witBase + j₀ * q + (r - sBase))
      else readBit X r :=
    hswap_block (witBase + j₀ * q) sBase q X hact_j₀ (by omega) hc (by omega) r
  have hY2 (r : ℕ) : readBit Y2 r =
      if witBase + (j₀ + 1) * q ≤ r ∧ r < witBase + (j₀ + 1) * q + q then
        readBit Y1 (sBase + q + (r - (witBase + (j₀ + 1) * q)))
      else if sBase + q ≤ r ∧ r < sBase + q + q then
        readBit Y1 (witBase + (j₀ + 1) * q + (r - (sBase + q)))
      else readBit Y1 r := by
    have hact1 : readBit Y1 (ctrlBase + j₀) = true := by
      rw [hY1, ite_eq_right (by omega), ite_eq_right (by omega), hact_j₀]
    exact hswap_block (witBase + (j₀ + 1) * q) (sBase + q) q Y1 hact1
      (by omega) (by omega) (by omega) r
  have hY2_ctrl : ∀ j < L, readBit Y2 (ctrlBase + j) = decide (j = j₀) := fun j hj => by
    rw [hY2, ite_eq_right (by omega), ite_eq_right (by omega),
      hY1, ite_eq_right (by omega), ite_eq_right (by omega), hone j hj]
  rw [GateCode.classicalRun_append]
  change readBit (GateCode.classicalRun _ Y2) p = _
  rw [hnoop_range _ Y2 fun j hj => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
      have ht' := List.mem_range.mp ht
      exact ⟨by omega,
        by rw [hY2_ctrl (j₀ + 1 + t) (by omega)]; simp [show j₀ + 1 + t ≠ j₀ by omega]⟩]
  rw [hY2 p]
  by_cases h1 : witBase + j₀ * q ≤ p ∧ p < witBase + j₀ * q + q
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), hY1 p, ite_eq_left h1,
      ite_eq_left (by omega)]
  · by_cases h2 : witBase + (j₀ + 1) * q ≤ p ∧ p < witBase + (j₀ + 1) * q + q
    · rw [ite_eq_left h2, ite_eq_left (by omega), hY1, ite_eq_right (by omega),
        ite_eq_right (by omega)]
      congr 1; omega
    · by_cases h3 : sBase ≤ p ∧ p < sBase + q
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), hY1 p, ite_eq_right h1,
          ite_eq_left h3, ite_eq_right (by omega), ite_eq_left (by omega)]
      · by_cases h4 : sBase + q ≤ p ∧ p < sBase + q + q
        · rw [ite_eq_right h2, ite_eq_left h4, hY1, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          congr 1; omega
        · rw [ite_eq_right h2, ite_eq_right h4, hY1 p, ite_eq_right h1, ite_eq_right h3,
            ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Self-uncomputing `m`-bit vector equality test: XORs `decide (∀ i < m, X[a+i] = X[b+i])` into
`tgt` using `2 * m + 1` zeroed work wires starting at `workBase` and restoring all work wires to
`false`. -/
@[expose] def eqVecCodes (m aBase bBase workBase tgt : ℕ) : List GateCode :=
  let cmp : List GateCode :=
    (List.range m).flatMap (fun i =>
      [(false, workBase + i, []),
       (false, workBase + i, [aBase + i]),
       (false, workBase + i, [bBase + i])]) ++
    andChainCodes (workBase + m) (fun i => workBase + i) m
  uncomputeBitCodes cmp (workBase + 2 * m) tgt

/-- Explicit formula for `eqVecCodes`. -/
theorem eqVecCodes_eq (m aBase bBase workBase tgt : ℕ) :
    eqVecCodes m aBase bBase workBase tgt =
      uncomputeBitCodes
        (((List.range m).flatMap fun i =>
            [(false, workBase + i, []),
             (false, workBase + i, [aBase + i]),
             (false, workBase + i, [bBase + i])]) ++
          andChainCodes (workBase + m) (fun i => workBase + i) m)
        (workBase + 2 * m) tgt := rfl

theorem isClassical_eqVecCodes {W m aBase bBase workBase tgt : ℕ}
    (ha : aBase + m ≤ workBase) (hb : bBase + m ≤ workBase)
    (htgt : tgt < workBase) (hW : workBase + 2 * m < W) :
    GateCode.IsClassical W (eqVecCodes m aBase bBase workBase tgt) := by
  have h1 : GateCode.IsClassical W ((List.range m).flatMap fun i =>
      [(false, workBase + i, []),
       (false, workBase + i, [aBase + i]),
       (false, workBase + i, [bBase + i])]) := by
    intro g hg
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  have h2 : GateCode.IsClassical W (andChainCodes (workBase + m) (fun i => workBase + i) m) :=
    isClassical_andChainCodes (fun i hi => by omega) (by omega)
  exact isClassical_uncomputeBitCodes (GateCode.IsClassical.append.mpr ⟨h1, h2⟩)
    (by omega) (by omega) (by omega)

theorem readBit_classicalRun_eqVecCodes {W m aBase bBase workBase tgt : ℕ}
    (ha : aBase + m ≤ workBase) (hb : bBase + m ≤ workBase)
    (ht_a : tgt < aBase ∨ aBase + m ≤ tgt) (ht_b : tgt < bBase ∨ bBase + m ≤ tgt)
    (htgt : tgt < workBase) (hW : workBase + 2 * m < W)
    (X : Fin W → Bool) (hwork : ∀ p, workBase ≤ p → readBit X p = false) (p : ℕ) :
    readBit (GateCode.classicalRun (eqVecCodes m aBase bBase workBase tgt) X) p =
      if p = tgt then
        (readBit X tgt ^^ (List.range m).all fun i =>
          readBit X (aBase + i) == readBit X (bBase + i))
      else readBit X p := by
  let cmp1 : List GateCode := (List.range m).flatMap fun i =>
    [(false, workBase + i, []), (false, workBase + i, [aBase + i]),
     (false, workBase + i, [bBase + i])]
  let cmp2 : List GateCode := andChainCodes (workBase + m) (fun i => workBase + i) m
  have h1 : GateCode.IsClassical W cmp1 := by
    intro g hg
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have hi' := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  have h2 : GateCode.IsClassical W cmp2 :=
    isClassical_andChainCodes (fun i hi => by omega) (by omega)
  have ht_no : ∀ g ∈ cmp1 ++ cmp2, g.target ≠ tgt := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> (simp; omega)
    · have ⟨hlo, _⟩ := target_mem_andChainCodes hg; omega
  have hc_no : ∀ g ∈ cmp1 ++ cmp2, tgt ∉ g.controls := by
    intro g hg hmem
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      have hi' := List.mem_range.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> simp at hmem <;> omega
    · obtain ⟨i, _, hti | hti⟩ := controls_mem_andChainCodes hg hmem <;> omega
  unfold eqVecCodes
  rw [readBit_classicalRun_uncomputeBitCodes (GateCode.IsClassical.append.mpr ⟨h1, h2⟩)
    (by omega) ht_no hc_no X p]
  by_cases hp : p = tgt
  · rw [ite_eq_left hp, ite_eq_left hp]
    congr 1
    rw [GateCode.classicalRun_append]
    set Y := GateCode.classicalRun cmp1 X
    have hread1 : ∀ g ∈ cmp1, ∀ g' ∈ cmp1, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg' hmem
      obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg'
      have hi' := List.mem_range.mp hi
      have hj' := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg hg'
      rcases hg with rfl | rfl | rfl <;> rcases hg' with rfl | rfl | rfl <;>
        simp at hmem <;> omega
    have hY (q : ℕ) : readBit Y q =
        if workBase ≤ q ∧ q < workBase + m then
          (readBit X (aBase + (q - workBase)) == readBit X (bBase + (q - workBase)))
        else readBit X q := by
      rw [GateCode.readBit_classicalRun_of_forall_notMem h1 hread1]
      unfold cmp1
      rw [List.foldl_flatMap]
      have hstep (b : Bool) (i : ℕ) :
          ([(false, workBase + i, []), (false, workBase + i, [aBase + i]),
            (false, workBase + i, [bBase + i])] : List GateCode).foldl
            (fun acc g => acc ^^ (decide (q = g.target) && g.controls.all (readBit X))) b =
          (b ^^ (decide (q = workBase + i) &&
            (readBit X (aBase + i) == readBit X (bBase + i)))) := by
        simp only [List.foldl_cons, List.foldl_nil, GateCode.target_mk, GateCode.controls_mk,
          List.all_cons, List.all_nil, Bool.and_true]
        by_cases hq : q = workBase + i
        · subst hq
          simp only [decide_true, Bool.true_and]
          cases b <;> cases readBit X (aBase + i) <;> cases readBit X (bBase + i) <;> rfl
        · simp [hq]
      rw [List.foldl_ext _ _ _ fun b i _ => hstep b i]
      by_cases hq : workBase ≤ q ∧ q < workBase + m
      · rw [ite_eq_left hq, hwork q hq.1,
          GateCode.foldl_xor_range m (q - workBase) _ _ fun i _ hne => by
            simp [show q ≠ workBase + i by omega]]
        simp only [show q - workBase < m by omega, decide_true, Bool.true_and,
          decide_eq_true (show q = workBase + (q - workBase) by omega), Bool.false_xor]
      · rw [ite_eq_right hq,
          GateCode.foldl_xor_range m m _ _ fun i hi _ => by
            simp [show q ≠ workBase + i by omega]]
        simp
    have hY_hi : ∀ q, workBase + m ≤ q → readBit Y q = false := fun q hq => by
      rw [hY q, ite_eq_right (by omega), hwork q (by omega)]
    have hchain := (readBit_classicalRun_andChainCodes (N := W) (base := workBase + m)
      (src := fun i => workBase + i) (k := m) (fun i hi => by omega) (by omega) Y hY_hi).2
    rw [show workBase + 2 * m = workBase + m + m by omega, hchain]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    constructor <;> intro h i hi
    · have := h i hi; rw [hY (workBase + i), ite_eq_left (by omega)] at this
      simpa using this
    · rw [hY (workBase + i), ite_eq_left (by omega)]; simpa using h i hi
  · rw [ite_eq_right hp, ite_eq_right hp]

theorem computableInPolyTime_eqVecCodes {γ : Type} {enc : γ ↪ List Bool}
    (m : ℕ) {fa fb fW ftgt : γ → ℕ}
    (ha : ComputableInPolyTime fa enc encUnary) (hb : ComputableInPolyTime fb enc encUnary)
    (hW : ComputableInPolyTime fW enc encUnary) (htgt : ComputableInPolyTime ftgt enc encUnary) :
    ComputableInPolyTime (fun x => eqVecCodes m (fa x) (fb x) (fW x) (ftgt x))
      enc (encList encGateCode) := by
  have hp1 := ComputableInPolyTime.fst enc encUnary
  have hp2 := ComputableInPolyTime.snd enc encUnary
  have hcmp1 : ComputableInPolyTime
      (fun x => (List.range m).flatMap fun i =>
        [((false, fW x + i, []) : GateCode), (false, fW x + i, [fa x + i]),
         (false, fW x + i, [fb x + i])]) enc (encList encGateCode) := by
    have hbody : ComputableInPolyTime
        (fun p : γ × ℕ =>
          [((false, fW p.1 + p.2, []) : GateCode), (false, fW p.1 + p.2, [fa p.1 + p.2]),
           (false, fW p.1 + p.2, [fb p.1 + p.2])])
        (encPair enc encUnary) (encList encGateCode) := by
      have hw1 := hW.comp hp1; have ha1 := ha.comp hp1; have hb1 := hb.comp hp1
      have hg1 : ComputableInPolyTime (fun p : γ × ℕ => ((false, fW p.1 + p.2, []) : GateCode))
          (encPair enc encUnary) encGateCode := by fun_prop
      have hg2 : ComputableInPolyTime
          (fun p : γ × ℕ => ((false, fW p.1 + p.2, [fa p.1 + p.2]) : GateCode))
          (encPair enc encUnary) encGateCode := by fun_prop
      have hg3 : ComputableInPolyTime
          (fun p : γ × ℕ => ((false, fW p.1 + p.2, [fb p.1 + p.2]) : GateCode))
          (encPair enc encUnary) encGateCode := by fun_prop
      exact ComputableInPolyTime.cons' hg1
        (ComputableInPolyTime.cons' hg2
          (ComputableInPolyTime.cons' hg3 (ComputableInPolyTime.const [])))
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.const (List.range m)) hbody
  have hcmp2 : ComputableInPolyTime
      (fun x => andChainCodes (fW x + m) (fun i => fW x + i) m) enc (encList encGateCode) := by
    have hhead : ComputableInPolyTime (fun x => ((false, fW x + m, []) : GateCode))
        enc encGateCode := by fun_prop
    have htail : ComputableInPolyTime
        (fun x => (List.range m).map fun i =>
          ((false, fW x + m + i + 1, [fW x + m + i, fW x + i]) : GateCode))
        enc (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.const (List.range m))
        (by have hw1 := hW.comp hp1; fun_prop)
    exact (ComputableInPolyTime.cons' hhead htail).of_enc_eq fun _ => rfl
  have hcmp := ComputableInPolyTime.listAppend' hcmp1 hcmp2
  have hmid : ComputableInPolyTime
      (fun x => [((false, ftgt x, [fW x + 2 * m]) : GateCode)]) enc (encList encGateCode) :=
    ComputableInPolyTime.cons'
      ((ComputableInPolyTime.const false).prod
        (htgt.prod (ComputableInPolyTime.cons' (by fun_prop) (ComputableInPolyTime.const []))))
      (ComputableInPolyTime.const [])
  have hrev := (ComputableInPolyTime.listReverse encGateCode).comp hcmp
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hcmp hmid) hrev).of_enc_eq fun _ => rfl

/-- 10-gate final classical acceptance decision computing `vRes && rawAns` onto `ansWire` using
three zeroed temporary wires `t0, t1, t2`. -/
@[expose] def rawAnsCodes (vRes isDiag offDiag isShift signNeg eqR inRC hTest coin
    t0 t1 t2 ansWire : ℕ) : List GateCode :=
  [(false, t0, [isDiag, eqR]),
   (false, t0, [offDiag, inRC]),
   (false, t0, [isShift]),
   (false, t1, [coin]),
   (false, t1, [signNeg]),
   (false, t1, []),
   (false, t1, [offDiag, hTest]),
   (false, t2, [coin]),
   (false, t2, [t0, t1]),
   (false, ansWire, [vRes, t2])]

/-- Explicit 10-gate list formula for `rawAnsCodes`. -/
theorem rawAnsCodes_eq (vRes isDiag offDiag isShift signNeg eqR inRC hTest coin
    t0 t1 t2 ansWire : ℕ) :
    rawAnsCodes vRes isDiag offDiag isShift signNeg eqR inRC hTest coin t0 t1 t2 ansWire =
      [(false, t0, [isDiag, eqR]), (false, t0, [offDiag, inRC]), (false, t0, [isShift]),
       (false, t1, [coin]), (false, t1, [signNeg]), (false, t1, []), (false, t1, [offDiag, hTest]),
       (false, t2, [coin]), (false, t2, [t0, t1]), (false, ansWire, [vRes, t2])] := rfl

theorem readBit_classicalRun_rawAnsCodes {W vRes isDiag offDiag isShift signNeg eqR inRC hTest coin
    t0 t1 t2 ansWire : ℕ}
    (hbound : ∀ q ∈ [vRes, isDiag, offDiag, isShift, signNeg, eqR, inRC, hTest, coin,
      t0, t1, t2, ansWire], q < W)
    (ht0_ne : ∀ q ∈ [vRes, isDiag, offDiag, isShift, signNeg, eqR, inRC, hTest, coin, t1, t2,
      ansWire], t0 ≠ q)
    (ht1_ne : ∀ q ∈ [vRes, isDiag, offDiag, isShift, signNeg, eqR, inRC, hTest, coin, t0, t2,
      ansWire], t1 ≠ q)
    (ht2_ne : ∀ q ∈ [vRes, isDiag, offDiag, isShift, signNeg, eqR, inRC, hTest, coin, t0, t1,
      ansWire], t2 ≠ q)
    (ha_ne : ∀ q ∈ [vRes, isDiag, offDiag, isShift, signNeg, eqR, inRC, hTest, coin, t0, t1,
      t2], ansWire ≠ q)
    (X : Fin W → Bool)
    (h0 : readBit X t0 = false) (h1 : readBit X t1 = false)
    (h2 : readBit X t2 = false) (hans : readBit X ansWire = false)
    (hdisj : ¬(readBit X isDiag = true ∧ readBit X offDiag = true) ∧
      ¬(readBit X isDiag = true ∧ readBit X isShift = true) ∧
      ¬(readBit X offDiag = true ∧ readBit X isShift = true)) :
    readBit (GateCode.classicalRun
      (rawAnsCodes vRes isDiag offDiag isShift signNeg eqR inRC hTest coin t0 t1 t2 ansWire) X)
      ansWire =
      (readBit X vRes &&
        if readBit X isDiag then
          if readBit X eqR then !readBit X signNeg else readBit X coin
        else if readBit X offDiag then
          if readBit X inRC then (readBit X hTest == readBit X signNeg) else readBit X coin
        else if readBit X isShift then
          !readBit X signNeg
        else readBit X coin) := by
  have hstep (Z : Fin W → Bool) (t : ℕ) (cs : List ℕ) (ht : t < W) (q : ℕ) :
      readBit (GateCode.classicalStep (false, t, cs) Z) q =
        if q = t then (readBit Z t ^^ cs.all (readBit Z)) else readBit Z q := by
    rw [GateCode.readBit_classicalStep]
    by_cases hq : q = t
    · subst hq; simp [ht]
    · simp [hq]
  unfold rawAnsCodes
  set X1 := GateCode.classicalStep (false, t0, [isDiag, eqR]) X
  set X2 := GateCode.classicalStep (false, t0, [offDiag, inRC]) X1
  set X3 := GateCode.classicalStep (false, t0, [isShift]) X2
  set X4 := GateCode.classicalStep (false, t1, [coin]) X3
  set X5 := GateCode.classicalStep (false, t1, [signNeg]) X4
  set X6 := GateCode.classicalStep (false, t1, []) X5
  set X7 := GateCode.classicalStep (false, t1, [offDiag, hTest]) X6
  set X8 := GateCode.classicalStep (false, t2, [coin]) X7
  set X9 := GateCode.classicalStep (false, t2, [t0, t1]) X8
  set X10 := GateCode.classicalStep (false, ansWire, [vRes, t2]) X9
  change readBit X10 ansWire = _
  have hX1 (q : ℕ) : readBit X1 q =
      if q = t0 then (readBit X t0 ^^ (readBit X isDiag && readBit X eqR)) else readBit X q := by
    simpa [X1] using hstep X t0 [isDiag, eqR] (hbound t0 (by simp)) q
  have hX2 (q : ℕ) : readBit X2 q =
      if q = t0 then (readBit X1 t0 ^^ (readBit X1 offDiag && readBit X1 inRC))
      else readBit X1 q := by
    simpa [X2] using hstep X1 t0 [offDiag, inRC] (hbound t0 (by simp)) q
  have hX3 (q : ℕ) : readBit X3 q =
      if q = t0 then (readBit X2 t0 ^^ readBit X2 isShift) else readBit X2 q := by
    simpa [X3] using hstep X2 t0 [isShift] (hbound t0 (by simp)) q
  have hX4 (q : ℕ) : readBit X4 q =
      if q = t1 then (readBit X3 t1 ^^ readBit X3 coin) else readBit X3 q := by
    simpa [X4] using hstep X3 t1 [coin] (hbound t1 (by simp)) q
  have hX5 (q : ℕ) : readBit X5 q =
      if q = t1 then (readBit X4 t1 ^^ readBit X4 signNeg) else readBit X4 q := by
    simpa [X5] using hstep X4 t1 [signNeg] (hbound t1 (by simp)) q
  have hX6 (q : ℕ) : readBit X6 q = if q = t1 then !readBit X5 t1 else readBit X5 q := by
    simpa [X6] using hstep X5 t1 [] (hbound t1 (by simp)) q
  have hX7 (q : ℕ) : readBit X7 q =
      if q = t1 then (readBit X6 t1 ^^ (readBit X6 offDiag && readBit X6 hTest))
      else readBit X6 q := by
    simpa [X7] using hstep X6 t1 [offDiag, hTest] (hbound t1 (by simp)) q
  have hX8 (q : ℕ) : readBit X8 q =
      if q = t2 then (readBit X7 t2 ^^ readBit X7 coin) else readBit X7 q := by
    simpa [X8] using hstep X7 t2 [coin] (hbound t2 (by simp)) q
  have hX9 (q : ℕ) : readBit X9 q =
      if q = t2 then (readBit X8 t2 ^^ (readBit X8 t0 && readBit X8 t1)) else readBit X8 q := by
    simpa [X9] using hstep X8 t2 [t0, t1] (hbound t2 (by simp)) q
  have hX10 (q : ℕ) : readBit X10 q =
      if q = ansWire then (readBit X9 ansWire ^^ (readBit X9 vRes && readBit X9 t2))
      else readBit X9 q := by
    simpa [X10] using hstep X9 ansWire [vRes, t2] (hbound ansWire (by simp)) q
  have hkeep3 (q : ℕ) (hq : q ≠ t0) : readBit X3 q = readBit X q := by
    rw [hX3, ite_eq_right hq, hX2, ite_eq_right hq, hX1, ite_eq_right hq]
  have hkeep7 (q : ℕ) (hq0 : q ≠ t0) (hq1 : q ≠ t1) : readBit X7 q = readBit X q := by
    rw [hX7, ite_eq_right hq1, hX6, ite_eq_right hq1, hX5, ite_eq_right hq1,
      hX4, ite_eq_right hq1, hkeep3 q hq0]
  have ht0_val : readBit X8 t0 =
      (((readBit X isDiag && readBit X eqR) ^^ (readBit X offDiag && readBit X inRC)) ^^
      readBit X isShift) := by
    rw [hX8, ite_eq_right (ht2_ne t0 (by simp)).symm,
      hX7, ite_eq_right (ht1_ne t0 (by simp)).symm,
      hX6, ite_eq_right (ht1_ne t0 (by simp)).symm,
      hX5, ite_eq_right (ht1_ne t0 (by simp)).symm,
      hX4, ite_eq_right (ht1_ne t0 (by simp)).symm,
      hX3, ite_eq_left rfl, hX2 t0, ite_eq_left rfl, hX1 t0, ite_eq_left rfl, h0, Bool.false_xor,
      hX2 isShift, ite_eq_right (ht0_ne isShift (by simp)).symm,
      hX1 isShift, ite_eq_right (ht0_ne isShift (by simp)).symm,
      hX1 offDiag, ite_eq_right (ht0_ne offDiag (by simp)).symm,
      hX1 inRC, ite_eq_right (ht0_ne inRC (by simp)).symm]
  have ht1_val : readBit X8 t1 =
      (!(readBit X coin ^^ readBit X signNeg) ^^ (readBit X offDiag && readBit X hTest)) := by
    rw [hX8, ite_eq_right (ht2_ne t1 (by simp)).symm,
      hX7, ite_eq_left rfl, hX6, ite_eq_left rfl, hX5, ite_eq_left rfl, hX4, ite_eq_left rfl,
      hkeep3 t1 (ht0_ne t1 (by simp)).symm, h1, Bool.false_xor,
      hkeep3 coin (ht0_ne coin (by simp)).symm,
      hX4, ite_eq_right (ht1_ne signNeg (by simp)).symm,
      hkeep3 signNeg (ht0_ne signNeg (by simp)).symm,
      hX6, ite_eq_right (ht1_ne offDiag (by simp)).symm,
      hX5, ite_eq_right (ht1_ne offDiag (by simp)).symm,
      hX4, ite_eq_right (ht1_ne offDiag (by simp)).symm,
      hkeep3 offDiag (ht0_ne offDiag (by simp)).symm,
      hX6, ite_eq_right (ht1_ne hTest (by simp)).symm,
      hX5, ite_eq_right (ht1_ne hTest (by simp)).symm,
      hX4, ite_eq_right (ht1_ne hTest (by simp)).symm,
      hkeep3 hTest (ht0_ne hTest (by simp)).symm]
  have ht2_val : readBit X9 t2 =
      (readBit X coin ^^ (readBit X8 t0 && readBit X8 t1)) := by
    rw [hX9, ite_eq_left rfl, hX8, ite_eq_left rfl,
      hkeep7 t2 (ht0_ne t2 (by simp)).symm (ht1_ne t2 (by simp)).symm, h2, Bool.false_xor,
      hkeep7 coin (ht0_ne coin (by simp)).symm (ht1_ne coin (by simp)).symm]
  have hv_val : readBit X9 vRes = readBit X vRes := by
    rw [hX9, ite_eq_right (ht2_ne vRes (by simp)).symm,
      hX8, ite_eq_right (ht2_ne vRes (by simp)).symm,
      hkeep7 vRes (ht0_ne vRes (by simp)).symm (ht1_ne vRes (by simp)).symm]
  have hans_val : readBit X9 ansWire = false := by
    rw [hX9, ite_eq_right (ha_ne t2 (by simp)), hX8, ite_eq_right (ha_ne t2 (by simp)),
      hkeep7 ansWire (ha_ne t0 (by simp)) (ha_ne t1 (by simp)), hans]
  rw [hX10, ite_eq_left rfl, hans_val, Bool.false_xor, hv_val, ht2_val, ht0_val, ht1_val]
  cases hd1 : readBit X isDiag <;> cases ho1 : readBit X offDiag <;>
    cases hs1 : readBit X isShift
  · cases readBit X vRes <;> cases readBit X coin <;> rfl
  · cases readBit X vRes <;> cases readBit X signNeg <;> cases readBit X coin <;> rfl
  · cases readBit X vRes <;> cases readBit X inRC <;> cases readBit X hTest <;>
      cases readBit X signNeg <;> cases readBit X coin <;> rfl
  · exact (hdisj.2.2 ⟨ho1, hs1⟩).elim
  · cases readBit X vRes <;> cases readBit X eqR <;> cases readBit X signNeg <;>
      cases readBit X coin <;> rfl
  · exact (hdisj.2.1 ⟨hd1, hs1⟩).elim
  · exact (hdisj.1 ⟨hd1, ho1⟩).elim
  · exact (hdisj.1 ⟨hd1, ho1⟩).elim

end GadgetClassicalHelpers

end Papers.arxiv_0810_4840
