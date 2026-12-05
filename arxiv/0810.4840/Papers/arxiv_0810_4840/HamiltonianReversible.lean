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

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import Papers.arxiv_0810_4840.HamiltonianContainmentBase
public import Papers.arxiv_0810_4840.QCMABase

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Self-Uncomputing Oracle Circuits and Qudit-to-Qubit Embedding

This module provides the self-uncomputing classical oracle infrastructure and isometric
qudit-to-qubit encoding used by the 1-D Hamiltonian Hadamard-test verifier:

- `uncomputeBitCodes`: generic compute–copy–uncompute wrapper restoring every scratchpad wire.
- `prepFramedOracleCodes`, `runOracleBitCodes`: reversible framed-input preparation and
  self-uncomputing oracle evaluation for `hamControlBit`.
- `hamValidCheck`, `prepValidCheckCodes`, `runValidCheckCodes`: reversible validity checker
  verifying that active witness sites encode values `< d` and inactive sites encode `0`.
- `quditEmbed`: exact linear isometry `Qudits n d →ₗᵢ[ℂ] Qubits ((L + 1) * quditBits d)`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM Finset
open scoped BigOperators

/-! ### Generic Self-Uncomputing Reversible Wrapper -/

section UncomputeWrapper

/-- Compute–copy–uncompute classical gadget: runs `gs`, CNOTs `src` into `tgt`, and reverses `gs`
to restore every scratchpad wire. -/
@[expose] def uncomputeBitCodes (gs : List GateCode) (src tgt : ℕ) : List GateCode :=
  gs ++ [(false, tgt, [src])] ++ gs.reverse

/-- Explicit append decomposition of `uncomputeBitCodes`. -/
theorem uncomputeBitCodes_eq (gs : List GateCode) (src tgt : ℕ) :
    uncomputeBitCodes gs src tgt = gs ++ [(false, tgt, [src])] ++ gs.reverse := rfl

theorem isClassical_uncomputeBitCodes {W src tgt : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical W gs) (hsrc : src < W) (htgt : tgt < W) (hne : src ≠ tgt) :
    GateCode.IsClassical W (uncomputeBitCodes gs src tgt) := by
  unfold uncomputeBitCodes
  refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨hgs, ?_⟩,
    fun g hg => hgs g (List.mem_reverse.mp hg)⟩
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨rfl, by simp, by simp [hne.symm], by simp [htgt, hsrc]⟩

private theorem classicalRun_reverse_self {W : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical W gs) :
    ∀ X : Fin W → Bool, GateCode.classicalRun gs.reverse (GateCode.classicalRun gs X) = X := by
  induction gs with
  | nil => intro X; rfl
  | cons g rest ih =>
    intro X
    have hcl_g := hgs g List.mem_cons_self
    have hcl_r : GateCode.IsClassical W rest := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    rw [List.reverse_cons, GateCode.classicalRun_cons, GateCode.classicalRun_append,
      ih hcl_r, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    exact GateCode.classicalStep_classicalStep
      (GateCode.target_notMem_of_wellFormed hcl_g.1 hcl_g.2) X

private theorem classicalStep_comm_flip {W tgt : ℕ} (ht : tgt < W) (g : GateCode)
    (htg : g.target ≠ tgt) (hcg : tgt ∉ g.controls) (X : Fin W → Bool) :
    GateCode.classicalStep g (Function.update X ⟨tgt, ht⟩ (!X ⟨tgt, ht⟩)) =
      Function.update (GateCode.classicalStep g X) ⟨tgt, ht⟩
        (!(GateCode.classicalStep g X ⟨tgt, ht⟩)) := by
  let flip (Z : Fin W → Bool) : Fin W → Bool := Function.update Z ⟨tgt, ht⟩ (!Z ⟨tgt, ht⟩)
  have hread_flip (Z : Fin W → Bool) (p : ℕ) :
      readBit (flip Z) p = if p = tgt then !readBit Z tgt else readBit Z p := by
    by_cases hp : p < W
    · rw [readBit_of_lt _ hp, readBit_of_lt _ hp]
      by_cases hpt : p = tgt
      · subst hpt; simp [flip, readBit_of_lt _ ht]
      · rw [ite_eq_right hpt]
        have hne : (⟨p, hp⟩ : Fin W) ≠ ⟨tgt, ht⟩ := fun h => hpt (congrArg Fin.val h)
        simp [flip, Function.update_of_ne hne]
    · have hpt : p ≠ tgt := by omega
      rw [ite_eq_right hpt, readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  have hall : g.controls.all (readBit (flip X)) = g.controls.all (readBit X) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro h c hc
    · have hne : c ≠ tgt := fun heq => hcg (heq ▸ hc)
      simpa [hread_flip, hne] using h c hc
    · have hne : c ≠ tgt := fun heq => hcg (heq ▸ hc)
      simpa [hread_flip, hne] using h c hc
  refine funext_readBit fun p => ?_
  rw [hread_flip, GateCode.readBit_classicalStep, GateCode.readBit_classicalStep, hall]
  by_cases hpt : p = tgt
  · subst hpt
    rw [ite_eq_left rfl, hread_flip, ite_eq_left rfl]
    simp [htg.symm]
  · rw [ite_eq_right hpt, hread_flip, ite_eq_right hpt, GateCode.readBit_classicalStep]

theorem readBit_classicalRun_uncomputeBitCodes {W src tgt : ℕ} {gs : List GateCode}
    (hgs : GateCode.IsClassical W gs) (htgt : tgt < W)
    (ht_no : ∀ g ∈ gs, g.target ≠ tgt) (hc_no : ∀ g ∈ gs, tgt ∉ g.controls)
    (X : Fin W → Bool) (p : ℕ) :
    readBit (GateCode.classicalRun (uncomputeBitCodes gs src tgt) X) p =
      if p = tgt then readBit X tgt ^^ readBit (GateCode.classicalRun gs X) src
      else readBit X p := by
  have hcomm_list : ∀ (L : List GateCode),
      (∀ g ∈ L, g.target ≠ tgt) → (∀ g ∈ L, tgt ∉ g.controls) →
      ∀ Z : Fin W → Bool,
        GateCode.classicalRun L (Function.update Z ⟨tgt, htgt⟩ (!Z ⟨tgt, htgt⟩)) =
          Function.update (GateCode.classicalRun L Z) ⟨tgt, htgt⟩
            (!(GateCode.classicalRun L Z ⟨tgt, htgt⟩)) := by
    intro L htl hcl
    induction L with
    | nil => intro Z; simp [GateCode.classicalRun]
    | cons g rest ih =>
      intro Z
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_cons,
        classicalStep_comm_flip htgt g (htl g List.mem_cons_self) (hcl g List.mem_cons_self) Z]
      exact ih (fun g' hg' => htl g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => hcl g' (List.mem_cons_of_mem _ hg')) _
  let Y := GateCode.classicalRun gs X
  unfold uncomputeBitCodes
  rw [GateCode.classicalRun_append, GateCode.classicalRun_append, GateCode.classicalRun_cons,
    GateCode.classicalRun_nil]
  have hmid : GateCode.classicalStep (false, tgt, [src]) Y =
      if readBit Y src = true then Function.update Y ⟨tgt, htgt⟩ (!Y ⟨tgt, htgt⟩) else Y := by
    refine funext_readBit fun q => ?_
    rw [GateCode.readBit_classicalStep]
    by_cases hq : q = tgt
    · subst hq
      simp only [GateCode.target_mk, GateCode.controls_mk, htgt, and_true, decide_true,
        Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
      cases hs : readBit Y src <;> simp [readBit_of_lt _ htgt]
    · simp only [GateCode.target_mk, GateCode.controls_mk, hq, false_and, decide_false,
        Bool.false_and, Bool.xor_false]
      cases hs : readBit Y src
      · rfl
      · by_cases hqW : q < W
        · simp only [↓reduceIte]
          rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW,
            Function.update_of_ne (fun h => hq (congrArg Fin.val h))]
        · simp only [↓reduceIte]
          rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  rw [hmid]
  by_cases hs : readBit Y src = true
  · rw [ite_eq_left hs,
      hcomm_list gs.reverse (fun g hg => ht_no g (List.mem_reverse.mp hg))
        (fun g hg => hc_no g (List.mem_reverse.mp hg)) Y,
      classicalRun_reverse_self hgs X]
    by_cases hp : p = tgt
    · subst hp
      rw [ite_eq_left rfl, readBit_of_lt _ htgt, readBit_of_lt _ htgt, Function.update_self, hs,
        Bool.xor_true]
    · rw [ite_eq_right hp]
      by_cases hpW : p < W
      · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW,
          Function.update_of_ne (fun h => hp (congrArg Fin.val h))]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  · have hsf : readBit Y src = false := Bool.eq_false_iff.mpr hs
    rw [ite_eq_right hs, classicalRun_reverse_self hgs X, hsf]
    split_ifs with h <;> simp [h]

private theorem list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem ket_inj {W : ℕ} {x y : Fin W → Bool} (h : ket x = ket y) : x = y := by
  have h1 := congrArg (fun v : Qubits W => v.ofLp x) h
  simp only [ket_apply, ↓reduceIte] at h1
  by_contra hne
  rw [ite_eq_right hne] at h1
  exact one_ne_zero h1

private theorem computableInPolyTime_gateCodeShift {γ : Type} {enc : γ ↪ List Bool}
    {fW : γ → ℕ} (hW : ComputableInPolyTime fW enc encUnary) :
    ComputableInPolyTime (fun p : γ × GateCode => GateCode.shift (fW p.1) p.2)
      (encPair enc encGateCode) encGateCode := by
  have hp1 := ComputableInPolyTime.fst enc encGateCode
  have hp2 := ComputableInPolyTime.snd enc encGateCode
  have hW1 := hW.comp hp1
  have hb := (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary))).comp hp2
  have hrest := (ComputableInPolyTime.snd encBool (encPair encUnary (encList encUnary))).comp hp2
  have ht := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hrest
  have hcs := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hrest
  have ht' := ComputableInPolyTime.unary_add.comp (ht.prod hW1)
  have hadd : ComputableInPolyTime (fun q : (γ × GateCode) × ℕ => q.2 + fW q.1.1)
      (encPair (encPair enc encGateCode) encUnary) encUnary :=
    (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.snd _ _).prod
        (hW1.comp (ComputableInPolyTime.fst _ _)))).of_enc_eq fun _ => rfl
  have hcs' := ComputableInPolyTime.mapWithInput (f := fun p n => n + fW p.1) hcs hadd
  exact (hb.prod (ht'.prod hcs')).of_enc_eq fun _ => rfl

end UncomputeWrapper

/-! ### Framed-Input Oracle Preparation and Evaluation -/

section FramedOracle

theorem getD_frame (w : List Bool) (i : ℕ) :
    (frame w).getD i false =
      if i < 2 * w.length then if i % 2 = 0 then true else w.getD (i / 2) false
      else false := by
  induction w generalizing i with
  | nil => cases i <;> simp [frame]
  | cons b ws ih =>
    rcases i with _ | _ | i'
    · simp [frame]
    · cases b <;> simp [frame]; omega
    · have h1 : (frame (b :: ws)).getD (i' + 2) false = (frame ws).getD i' false := rfl
      rw [h1, ih i']
      have hlen : (b :: ws).length = ws.length + 1 := rfl
      have hdiv : (i' + 2) / 2 = i' / 2 + 1 := by omega
      have hmod : (i' + 2) % 2 = i' % 2 := by omega
      have hget : (b :: ws).getD (i' / 2 + 1) false = ws.getD (i' / 2) false := rfl
      rw [hlen, hdiv, hmod, hget]
      by_cases hlt : i' < 2 * ws.length
      · have hlt2 : i' + 2 < 2 * (ws.length + 1) := by omega
        rw [ite_eq_left hlt, ite_eq_left hlt2]
      · have hlt2 : ¬ (i' + 2 < 2 * (ws.length + 1)) := by omega
        rw [ite_eq_right hlt, ite_eq_right hlt2]

/-- Classical gate codes writing `frame (x[0..L-1]) ++ frame (seed[0..B-1]) ++ replicate k true`
onto zeroed wires starting at `workBase`, reading `x` from `0..L-1` and `seed` from
`seedBase..seedBase+B-1`. -/
@[expose] def prepFramedOracleCodes (seedBase workBase L B k : ℕ) : List GateCode :=
  (List.range L).flatMap (fun i =>
    [(false, workBase + 2 * i, []), (false, workBase + 2 * i + 1, [i])]) ++
  (List.range B).flatMap (fun j =>
    [(false, workBase + 2 * L + 1 + 2 * j, []),
     (false, workBase + 2 * L + 1 + 2 * j + 1, [seedBase + j])]) ++
  (List.range k).map fun r => (false, workBase + 2 * L + 2 * B + 2 + r, [])

theorem isClassical_prepFramedOracleCodes {W seedBase workBase L B k : ℕ}
    (hL : L ≤ seedBase) (hS : seedBase + B ≤ workBase)
    (hW : workBase + (2 * L + 2 * B + 2 + k) ≤ W) :
    GateCode.IsClassical W (prepFramedOracleCodes seedBase workBase L B k) := by
  unfold prepFramedOracleCodes
  refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
    have hi' : i < L := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  · intro g hg
    obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
    have hj' : j < B := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    have hr' : r < k := List.mem_range.mp hr
    exact ⟨rfl, by simp, by simp, by simp; omega⟩

theorem mem_prepFramedOracleCodes_bounds {seedBase workBase L B k : ℕ}
    {g : GateCode} (hg : g ∈ prepFramedOracleCodes seedBase workBase L B k) :
    (workBase ≤ g.target ∧ g.target < workBase + (2 * L + 2 * B + 2 + k)) ∧
    (∀ c ∈ g.controls, c < L ∨ (seedBase ≤ c ∧ c < seedBase + B)) := by
  unfold prepFramedOracleCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      have hi' : i < L := List.mem_range.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp <;> omega
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      have hj' : j < B := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp <;> omega
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    have hr' : r < k := List.mem_range.mp hr
    simp; omega

theorem readBit_classicalRun_prepFramedOracleCodes {W seedBase workBase L B k : ℕ}
    (hL : L ≤ seedBase) (hS : seedBase + B ≤ workBase)
    (hW : workBase + (2 * L + 2 * B + 2 + k) ≤ W)
    (X : Fin W → Bool) (hwork : ∀ p, workBase ≤ p → readBit X p = false)
    {x seed : List Bool} (hx : x.length = L) (hseed : seed.length = B)
    (hXx : ∀ i < L, readBit X i = x.getD i false)
    (hXs : ∀ j < B, readBit X (seedBase + j) = seed.getD j false) (p : ℕ) :
    readBit (GateCode.classicalRun (prepFramedOracleCodes seedBase workBase L B k) X) p =
      if workBase ≤ p ∧ p < workBase + (2 * L + 2 * B + 2 + k) then
        (frame x ++ frame seed ++ List.replicate k true).getD (p - workBase) false
      else readBit X p := by
  have hcl := isClassical_prepFramedOracleCodes (W := W) hL hS hW
  have hread : ∀ g ∈ prepFramedOracleCodes seedBase workBase L B k,
      ∀ g' ∈ prepFramedOracleCodes seedBase workBase L B k, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg' hmem
    have h1 := (mem_prepFramedOracleCodes_bounds hg).1
    have h2 := (mem_prepFramedOracleCodes_bounds hg').2 g.2.1 hmem
    change workBase ≤ g.2.1 ∧ _ at h1; omega
  rw [GateCode.readBit_classicalRun_of_forall_notMem hcl hread]
  unfold prepFramedOracleCodes
  rw [List.foldl_append, List.foldl_append, List.foldl_flatMap, List.foldl_flatMap, List.foldl_map]
  have hstep_x (b : Bool) (i : ℕ) :
      ([(false, workBase + 2 * i, []), (false, workBase + 2 * i + 1, [i])] : List GateCode).foldl
        (fun acc g => acc ^^ (decide (p = g.target) && g.controls.all (readBit X))) b =
      (b ^^ (decide (p = workBase + 2 * i) ^^
        (decide (p = workBase + 2 * i + 1) && readBit X i))) := by
    simp only [List.foldl_cons, List.foldl_nil, GateCode.target_mk, GateCode.controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, Bool.xor_assoc]
  have hstep_s (b : Bool) (j : ℕ) :
      ([(false, workBase + 2 * L + 1 + 2 * j, []),
        (false, workBase + 2 * L + 1 + 2 * j + 1, [seedBase + j])] : List GateCode).foldl
        (fun acc g => acc ^^ (decide (p = g.target) && g.controls.all (readBit X))) b =
      (b ^^ (decide (p = workBase + 2 * L + 1 + 2 * j) ^^
        (decide (p = workBase + 2 * L + 1 + 2 * j + 1) && readBit X (seedBase + j)))) := by
    simp only [List.foldl_cons, List.foldl_nil, GateCode.target_mk, GateCode.controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, Bool.xor_assoc]
  rw [List.foldl_ext _ _ _ fun b i _ => hstep_x b i,
    List.foldl_ext _ _ _ fun b j _ => hstep_s b j]
  have hfx_zero (h : ¬ (workBase ≤ p ∧ p < workBase + 2 * L)) (init : Bool) :
      (List.range L).foldl (fun b i => b ^^ (decide (p = workBase + 2 * i) ^^
        (decide (p = workBase + 2 * i + 1) && readBit X i))) init = init := by
    rw [GateCode.foldl_xor_range L L _ _ fun i hi _ => by
      simp [show p ≠ workBase + 2 * i by omega, show p ≠ workBase + 2 * i + 1 by omega]]
    simp
  have hfs_zero (h : ¬ (workBase + 2 * L + 1 ≤ p ∧ p < workBase + 2 * L + 1 + 2 * B))
      (init : Bool) :
      (List.range B).foldl (fun b j => b ^^ (decide (p = workBase + 2 * L + 1 + 2 * j) ^^
        (decide (p = workBase + 2 * L + 1 + 2 * j + 1) && readBit X (seedBase + j)))) init =
      init := by
    rw [GateCode.foldl_xor_range B B _ _ fun j hj _ => by
      simp [show p ≠ workBase + 2 * L + 1 + 2 * j by omega,
        show p ≠ workBase + 2 * L + 1 + 2 * j + 1 by omega]]
    simp
  have hfk_zero (h : ¬ (workBase + 2 * L + 2 * B + 2 ≤ p ∧
      p < workBase + 2 * L + 2 * B + 2 + k)) (init : Bool) :
      (List.range k).foldl (fun b r => b ^^
        (decide (p = GateCode.target (false, workBase + 2 * L + 2 * B + 2 + r, [])) &&
          (GateCode.controls (false, workBase + 2 * L + 2 * B + 2 + r, [])).all (readBit X)))
        init = init := by
    rw [GateCode.foldl_xor_range k k _ _ fun r hr _ => by
      simp [show p ≠ workBase + 2 * L + 2 * B + 2 + r by omega]]
    simp
  by_cases hp : workBase ≤ p ∧ p < workBase + (2 * L + 2 * B + 2 + k)
  · rw [ite_eq_left hp, hwork p hp.1]
    set q := p - workBase
    have hflx : (frame x).length = 2 * L + 1 := by rw [length_frame, hx]
    have hfls : (frame seed).length = 2 * B + 1 := by rw [length_frame, hseed]
    by_cases h1 : q < 2 * L
    · rw [GateCode.foldl_xor_range L (q / 2) _ _ fun i _ hne => by
          simp [show p ≠ workBase + 2 * i by omega, show p ≠ workBase + 2 * i + 1 by omega],
        hfs_zero (by omega), hfk_zero (by omega)]
      rw [list_getD_append_left _ _ _ (by simp [hflx, hfls]; omega),
        list_getD_append_left _ _ _ (by rw [hflx]; omega), getD_frame, hx, ite_eq_left h1]
      have hdiv : q / 2 < L := by omega
      simp only [hdiv, decide_true, Bool.true_and, Bool.false_xor]
      by_cases hm : q % 2 = 0
      · rw [ite_eq_left hm, decide_eq_true (by omega : p = workBase + 2 * (q / 2)),
          decide_eq_false (by omega : p ≠ workBase + 2 * (q / 2) + 1)]
        simp
      · rw [ite_eq_right hm, decide_eq_false (by omega : p ≠ workBase + 2 * (q / 2)),
          decide_eq_true (by omega : p = workBase + 2 * (q / 2) + 1), hXx (q / 2) hdiv]
        simp
    · by_cases h2 : q = 2 * L
      · rw [hfx_zero (by omega), hfs_zero (by omega), hfk_zero (by omega)]
        rw [list_getD_append_left _ _ _ (by simp [hflx, hfls]; omega),
          list_getD_append_left _ _ _ (by rw [hflx]; omega), getD_frame, hx,
          ite_eq_right (by omega)]
      · by_cases h3 : q < 2 * L + 1 + 2 * B
        · rw [hfx_zero (by omega),
            GateCode.foldl_xor_range B ((q - (2 * L + 1)) / 2) _ _ fun j _ hne => by
              simp [show p ≠ workBase + 2 * L + 1 + 2 * j by omega,
                show p ≠ workBase + 2 * L + 1 + 2 * j + 1 by omega],
            hfk_zero (by omega)]
          rw [list_getD_append_left _ _ _ (by simp [hflx, hfls]; omega),
            list_getD_append_right _ _ _ (by rw [hflx]; omega), hflx, getD_frame, hseed,
            ite_eq_left (by omega)]
          set q' := q - (2 * L + 1)
          have hdiv : q' / 2 < B := by omega
          simp only [hdiv, decide_true, Bool.true_and, Bool.false_xor]
          by_cases hm : q' % 2 = 0
          · rw [ite_eq_left hm,
              decide_eq_true (by omega : p = workBase + 2 * L + 1 + 2 * (q' / 2)),
              decide_eq_false (by omega : p ≠ workBase + 2 * L + 1 + 2 * (q' / 2) + 1)]
            simp
          · rw [ite_eq_right hm,
              decide_eq_false (by omega : p ≠ workBase + 2 * L + 1 + 2 * (q' / 2)),
              decide_eq_true (by omega : p = workBase + 2 * L + 1 + 2 * (q' / 2) + 1),
              hXs (q' / 2) hdiv]
            simp
        · by_cases h4 : q = 2 * L + 1 + 2 * B
          · rw [hfx_zero (by omega), hfs_zero (by omega), hfk_zero (by omega)]
            rw [list_getD_append_left _ _ _ (by simp [hflx, hfls]; omega),
              list_getD_append_right _ _ _ (by rw [hflx]; omega), hflx, getD_frame, hseed,
              ite_eq_right (by omega)]
          · rw [hfx_zero (by omega), hfs_zero (by omega),
              GateCode.foldl_xor_range k (q - (2 * L + 2 * B + 2)) _ _ fun r _ hne => by
                simp [show p ≠ workBase + 2 * L + 2 * B + 2 + r by omega]]
            rw [list_getD_append_right _ _ _ (by simp [hflx, hfls]; omega)]
            have hlt : q - (2 * L + 2 * B + 2) < k := by omega
            have hidx : q - (frame x ++ frame seed).length = q - (2 * L + 2 * B + 2) := by
              simp [hflx, hfls]; omega
            rw [hidx, list_getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
            simp [hlt,
              show p = workBase + 2 * L + 2 * B + 2 + (q - (2 * L + 2 * B + 2)) by omega]
  · rw [ite_eq_right hp, hfx_zero (by omega), hfs_zero (by omega), hfk_zero (by omega)]

/-- Self-uncomputing reversible evaluation of one Boolean circuit `code` on framed `(x, seed, k)`,
XORing its output wire into `tgt` while restoring all workspace wires `workBase..` to `false`. -/
@[expose] def runOracleBitCodes (seedBase workBase L B k tgt : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let M := 2 * L + 2 * B + 2 + k
  let z := M + code.1.length
  let comp := prepFramedOracleCodes seedBase workBase L B k ++
    (Reversible.codes M z code.1).map (GateCode.shift workBase)
  uncomputeBitCodes comp (workBase + Reversible.outQubit z (code.2.getD 0 0)) tgt

private theorem isClassical_reversible_shift {W workBase M : ℕ}
    (gates : List (Op × List ℕ)) (hW : workBase + M + gates.length < W) :
    GateCode.IsClassical W
      ((Reversible.codes M (M + gates.length) gates).map (GateCode.shift workBase)) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  have h' := Reversible.isClassical_codes (W := M + gates.length + 1) (n := M)
    (z := M + gates.length) (gates := gates) le_rfl (by omega) g' hg'
  exact ⟨h'.1, h'.2.shift (by omega)⟩

theorem isClassical_runOracleBitCodes {W seedBase workBase L B k tgt : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hL : L ≤ seedBase) (hS : seedBase + B ≤ workBase)
    (htgt : tgt < workBase) (hW : workBase + (2 * L + 2 * B + 2 + k) + code.1.length < W) :
    GateCode.IsClassical W (runOracleBitCodes seedBase workBase L B k tgt code) := by
  let M := 2 * L + 2 * B + 2 + k
  let z := M + code.1.length
  have hprep : GateCode.IsClassical W (prepFramedOracleCodes seedBase workBase L B k) :=
    isClassical_prepFramedOracleCodes hL hS (by omega)
  have hrev := isClassical_reversible_shift (W := W) (workBase := workBase) (M := M) code.1
    (by omega)
  refine isClassical_uncomputeBitCodes (GateCode.IsClassical.append.mpr ⟨hprep, hrev⟩) ?_ (by omega)
    ?_
  · unfold Reversible.outQubit; omega
  · unfold Reversible.outQubit; omega

theorem readBit_classicalRun_runOracleBitCodes {W seedBase workBase L B k tgt : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hL : L ≤ seedBase) (hS : seedBase + B ≤ workBase)
    (htgt_ge : seedBase + B ≤ tgt) (htgt_lt : tgt < workBase)
    (hW : workBase + (2 * L + 2 * B + 2 + k) + code.1.length < W)
    (X : Fin W → Bool) (hwork : ∀ p, workBase ≤ p → readBit X p = false)
    {x seed : List Bool} (hx : x.length = L) (hseed : seed.length = B)
    (hXx : ∀ i < L, readBit X i = x.getD i false)
    (hXs : ∀ j < B, readBit X (seedBase + j) = seed.getD j false) (p : ℕ) :
    readBit (GateCode.classicalRun (runOracleBitCodes seedBase workBase L B k tgt code) X) p =
      if p = tgt then
        (readBit X tgt ^^ evalOutput (frame x ++ frame seed ++ List.replicate k true)
          code.1 (code.2.getD 0 0))
      else readBit X p := by
  let M := 2 * L + 2 * B + 2 + k
  let z := M + code.1.length
  let comp := prepFramedOracleCodes seedBase workBase L B k ++
    (Reversible.codes M z code.1).map (GateCode.shift workBase)
  have hprep : GateCode.IsClassical W (prepFramedOracleCodes seedBase workBase L B k) :=
    isClassical_prepFramedOracleCodes hL hS (by omega)
  have hrev := isClassical_reversible_shift (W := W) (workBase := workBase) (M := M) code.1
    (by omega)
  have ht_no : ∀ g ∈ comp, g.target ≠ tgt := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · have := (mem_prepFramedOracleCodes_bounds hg).1; omega
    · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      simp only [GateCode.shift, GateCode.target_mk]; omega
  have hc_no : ∀ g ∈ comp, tgt ∉ g.controls := by
    intro g hg hmem
    rcases List.mem_append.mp hg with hg | hg
    · have := (mem_prepFramedOracleCodes_bounds hg).2 tgt hmem; omega
    · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      simp only [GateCode.shift, GateCode.controls_mk] at hmem
      obtain ⟨c, _, hc⟩ := List.mem_map.mp hmem; omega
  unfold runOracleBitCodes
  rw [readBit_classicalRun_uncomputeBitCodes (GateCode.IsClassical.append.mpr ⟨hprep, hrev⟩)
    (by omega) ht_no hc_no X p]
  by_cases hp : p = tgt
  · rw [ite_eq_left hp, ite_eq_left hp]
    congr 1
    rw [GateCode.classicalRun_append]
    set Y := GateCode.classicalRun (prepFramedOracleCodes seedBase workBase L B k) X
    let eSlot : Fin (z + 1) ↪ Fin W := blockEmb workBase (by omega)
    let xs : List Bool := frame x ++ frame seed ++ List.replicate k true
    have hxs_len : xs.length = M := by simp [xs, length_frame, hx, hseed, M]; omega
    have hY_slot : ∀ q : ℕ, readBit (Y ∘ eSlot) q = xs.getD q false := by
      intro q
      by_cases hqz : q < z + 1
      · have heq : (eSlot ⟨q, hqz⟩ : ℕ) = workBase + q := by
          rw [blockEmb_apply_val]; dsimp only; omega
        rw [readBit_of_lt _ hqz, Function.comp_apply, ← readBit_fin Y, heq,
          readBit_classicalRun_prepFramedOracleCodes hL hS (by omega) X hwork hx hseed hXx hXs]
        by_cases hqM : q < M
        · rw [ite_eq_left (by omega)]
          have hsub : workBase + q - workBase = q := by omega
          rw [hsub]
        · rw [ite_eq_right (by omega), hwork (workBase + q) (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
      · rw [readBit_of_le _ (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]
        rfl
    have hshift : GateCode.classicalRun
        ((Reversible.codes M z code.1).map (GateCode.shift workBase)) Y =
        glue eSlot (GateCode.classicalRun (Reversible.codes M z code.1) (Y ∘ eSlot)) Y := by
      have hcl_sub := Reversible.isClassical_codes (W := z + 1) (n := M) (z := z) (gates := code.1)
        le_rfl (by omega)
      have hket := Circuit.eval_ofCodes_ket hrev (x := Y)
      have hof : Circuit.ofCodes W ((Reversible.codes M z code.1).map (GateCode.shift workBase)) =
          (Circuit.ofCodes (z + 1) (Reversible.codes M z code.1)).mapWires eSlot :=
        Circuit.ofCodes_map_shift (by omega) (fun g hg => (hcl_sub g hg).2)
      have hY_eq : Y = glue eSlot (Y ∘ eSlot) Y := by
        funext i
        by_cases hi : ∃ j : Fin (z + 1), eSlot j = i
        · obtain ⟨j, rfl⟩ := hi; rw [glue_apply_emb]; rfl
        · rw [glue_of_not _ _ _ fun j hj => hi ⟨j, hj⟩]
      have hmap := Circuit.eval_mapWires_embedState (C := Circuit.ofCodes (z + 1)
          (Reversible.codes M z code.1)) eSlot Y (ket (Y ∘ eSlot))
      rw [embedState_ket, ← hY_eq, Circuit.eval_ofCodes_ket hcl_sub, embedState_ket, ← hof,
        hket] at hmap
      exact ket_inj hmap
    rw [hshift]
    set o := code.2.getD 0 0
    have hout_lt : Reversible.outQubit z o < z + 1 := by unfold Reversible.outQubit; omega
    have hout_ltW : workBase + Reversible.outQubit z o < W := by omega
    have hfin : (⟨workBase + Reversible.outQubit z o, hout_ltW⟩ : Fin W) =
        eSlot ⟨Reversible.outQubit z o, hout_lt⟩ := by
      apply Fin.ext; simp only [eSlot, blockEmb_apply_val]; omega
    rw [readBit_of_lt _ hout_ltW, hfin, glue_apply_emb,
      ← readBit_fin (GateCode.classicalRun (Reversible.codes M z code.1) (Y ∘ eSlot)),
      Reversible.readBit_classicalRun_codes le_rfl (by omega) hxs_len hY_slot]
    dsimp only
    have hlen : (evalCode interpretation false xs code.1).length = z := by simp [hxs_len, z]
    have hlen2 : (evalCode interpretation false (frame x ++ frame seed ++ List.replicate k true)
        code.1).length = z := hlen
    unfold evalOutput Reversible.outQubit
    rcases le_or_gt z o with ho | ho
    · rw [min_eq_left ho, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [min_eq_right ho.le]
  · rw [ite_eq_right hp, ite_eq_right hp]

private theorem computableInPolyTime_mkGate {γ : Type} {enc : γ ↪ List Bool}
    {ft : γ → ℕ} {fcs : γ → List ℕ}
    (ht : ComputableInPolyTime ft enc encUnary)
    (hcs : ComputableInPolyTime fcs enc (encList encUnary)) :
    ComputableInPolyTime (fun x => ((false, ft x, fcs x) : GateCode)) enc encGateCode :=
  ((ComputableInPolyTime.const false).prod (ht.prod hcs)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_add2mul {γ : Type} {enc : γ ↪ List Bool}
    {fa fb : γ → ℕ} (ha : ComputableInPolyTime fa enc encUnary)
    (hb : ComputableInPolyTime fb enc encUnary) :
    ComputableInPolyTime (fun x => fa x + 2 * fb x) enc encUnary :=
  (ComputableInPolyTime.unary_add.comp
    (ha.prod (ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod hb)))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_prepFramedOracleCodes {γ : Type} {enc : γ ↪ List Bool}
    {fS fW fL fB fk : γ → ℕ}
    (hS : ComputableInPolyTime fS enc encUnary) (hW : ComputableInPolyTime fW enc encUnary)
    (hL : ComputableInPolyTime fL enc encUnary) (hB : ComputableInPolyTime fB enc encUnary)
    (hk : ComputableInPolyTime fk enc encUnary) :
    ComputableInPolyTime
      (fun a => prepFramedOracleCodes (fS a) (fW a) (fL a) (fB a) (fk a))
      enc (encList encGateCode) := by
  have hp1 := ComputableInPolyTime.fst enc encUnary
  have hp2 := ComputableInPolyTime.snd enc encUnary
  have hw1 : ComputableInPolyTime (fun p : γ × ℕ => fW p.1) (encPair enc encUnary) encUnary :=
    hW.comp hp1
  have hl1 : ComputableInPolyTime (fun p : γ × ℕ => fL p.1) (encPair enc encUnary) encUnary :=
    hL.comp hp1
  have hb1 : ComputableInPolyTime (fun p : γ × ℕ => fB p.1) (encPair enc encUnary) encUnary :=
    hB.comp hp1
  have hs1 : ComputableInPolyTime (fun p : γ × ℕ => fS p.1) (encPair enc encUnary) encUnary :=
    hS.comp hp1
  have hnil : ComputableInPolyTime (fun _ : γ × ℕ => ([] : List ℕ))
      (encPair enc encUnary) (encList encUnary) := ComputableInPolyTime.const []
  have hnilG : ComputableInPolyTime (fun _ : γ × ℕ => ([] : List GateCode))
      (encPair enc encUnary) (encList encGateCode) := ComputableInPolyTime.const []
  have h1 : ComputableInPolyTime
      (fun a => (List.range (fL a)).flatMap fun i =>
        [((false, fW a + 2 * i, []) : GateCode), (false, fW a + 2 * i + 1, [i])])
      enc (encList encGateCode) := by
    have ht1 := computableInPolyTime_add2mul hw1 hp2
    have hg1 := computableInPolyTime_mkGate ht1 hnil
    have hg2 := computableInPolyTime_mkGate (ComputableInPolyTime.unary_succ.comp ht1)
      (ComputableInPolyTime.cons' hp2 hnil)
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL)
      (ComputableInPolyTime.cons' hg1 (ComputableInPolyTime.cons' hg2 hnilG))
  have h2 : ComputableInPolyTime
      (fun a => (List.range (fB a)).flatMap fun j =>
        [((false, fW a + 2 * fL a + 1 + 2 * j, []) : GateCode),
         (false, fW a + 2 * fL a + 1 + 2 * j + 1, [fS a + j])])
      enc (encList encGateCode) := by
    have hbase := ComputableInPolyTime.unary_succ.comp (computableInPolyTime_add2mul hw1 hl1)
    have ht1 := computableInPolyTime_add2mul hbase hp2
    have hcs2 := ComputableInPolyTime.cons'
      (ComputableInPolyTime.unary_add.comp (hs1.prod hp2)) hnil
    have hg1 := computableInPolyTime_mkGate ht1 hnil
    have hg2 := computableInPolyTime_mkGate (ComputableInPolyTime.unary_succ.comp ht1) hcs2
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hB)
      (ComputableInPolyTime.cons' hg1 (ComputableInPolyTime.cons' hg2 hnilG))
  have h3 : ComputableInPolyTime
      (fun a => (List.range (fk a)).map fun r =>
        ((false, fW a + 2 * fL a + 2 * fB a + 2 + r, []) : GateCode))
      enc (encList encGateCode) := by
    have hbase := (ComputableInPolyTime.unary_add.comp
      ((computableInPolyTime_add2mul (computableInPolyTime_add2mul hw1 hl1) hb1).prod
        (ComputableInPolyTime.const 2))).of_enc_eq fun _ => rfl
    have ht := (ComputableInPolyTime.unary_add.comp (hbase.prod hp2)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk)
      (computableInPolyTime_mkGate ht hnil)
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' h1 h2) h3).of_enc_eq fun _ => rfl

theorem computableInPolyTime_runOracleBitCodes {γ : Type} {enc : γ ↪ List Bool}
    {fS fW fL fB fk ftgt : γ → ℕ} {fcode : γ → List (Op × List ℕ) × List ℕ}
    (hS : ComputableInPolyTime fS enc encUnary) (hW : ComputableInPolyTime fW enc encUnary)
    (hL : ComputableInPolyTime fL enc encUnary) (hB : ComputableInPolyTime fB enc encUnary)
    (hk : ComputableInPolyTime fk enc encUnary) (htgt : ComputableInPolyTime ftgt enc encUnary)
    (hcode : ComputableInPolyTime fcode enc encCode) :
    ComputableInPolyTime
      (fun a => runOracleBitCodes (fS a) (fW a) (fL a) (fB a) (fk a) (ftgt a) (fcode a))
      enc (encList encGateCode) := by
  have h2L : ComputableInPolyTime (fun a => 2 * fL a) enc encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hL)
  have h2B : ComputableInPolyTime (fun a => 2 * fB a) enc encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hB)
  have hM : ComputableInPolyTime (fun a => 2 * fL a + 2 * fB a + 2 + fk a) enc encUnary :=
    (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp (h2L.prod h2B)).prod
          (ComputableInPolyTime.const 2))).prod hk)).of_enc_eq fun _ => rfl
  have hgates : ComputableInPolyTime (fun a => (fcode a).1) enc (encList encGate) :=
    (ComputableInPolyTime.fst (encList encGate) (encList encNat)).comp hcode
  have houts : ComputableInPolyTime (fun a => (fcode a).2) enc (encList encNat) :=
    (ComputableInPolyTime.snd (encList encGate) (encList encNat)).comp hcode
  have hz : ComputableInPolyTime
      (fun a => 2 * fL a + 2 * fB a + 2 + fk a + (fcode a).1.length) enc encUnary :=
    (ComputableInPolyTime.unary_add.comp
      (hM.prod ((ComputableInPolyTime.length_list encGate).comp hgates))).of_enc_eq fun _ => rfl
  have hprep := computableInPolyTime_prepFramedOracleCodes hS hW hL hB hk
  have hrev := ComputableInPolyTime.mapWithInput (f := fun a g => GateCode.shift (fW a) g)
    (Reversible.computableInPolyTime_codes hM hz hgates)
    (computableInPolyTime_gateCodeShift hW)
  have hcomp := ComputableInPolyTime.listAppend' hprep hrev
  have ho0 : ComputableInPolyTime (fun a => (fcode a).2.getD 0 0) enc encNat :=
    ComputableInPolyTime.listGetDWithInput houts (ComputableInPolyTime.const 0) 0
  have hout : ComputableInPolyTime
      (fun a => fW a + Reversible.outQubit
        (2 * fL a + 2 * fB a + 2 + fk a + (fcode a).1.length) ((fcode a).2.getD 0 0))
      enc encUnary := by
    have hmin := ComputableInPolyTime.binary_min_unary.comp (hz.prod ho0)
    exact (ComputableInPolyTime.unary_add.comp (hW.prod hmin)).of_enc_eq fun _ => rfl
  have hmid : ComputableInPolyTime
      (fun a => [((false, ftgt a, [fW a + Reversible.outQubit
        (2 * fL a + 2 * fB a + 2 + fk a + (fcode a).1.length) ((fcode a).2.getD 0 0)]) :
        GateCode)]) enc (encList encGateCode) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_mkGate htgt
        (ComputableInPolyTime.cons' hout (ComputableInPolyTime.const [])))
      (ComputableInPolyTime.const [])
  have hrev_comp := (ComputableInPolyTime.listReverse encGateCode).comp hcomp
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hcomp hmid) hrev_comp).of_enc_eq fun _ => rfl

end FramedOracle

/-! ### Reversible Qudit Validity Checker and Isometric Qudit-to-Qubit Embedding -/

section ValidQuditEncoding

/-- Classical polynomial-time predicate checking that a bit list encodes `L + 1` active flags
followed by `L + 1` blocks of `quditBits d` bits where every active site has value `< d` and
every inactive site has value `0`. -/
@[expose] def hamValidCheck (d : ℕ) (p : ℕ × List Bool) : Bool :=
  let L := p.1
  let bits := p.2
  let q := quditBits d
  (List.range (L + 1)).all fun j =>
    let v := bitsToNatLE ((bits.drop (L + 1 + j * q)).take q)
    if bits.getD j false then decide (v < d) else decide (v = 0)

theorem computableInPolyTime_hamValidCheck (d : ℕ) :
    ComputableInPolyTime (hamValidCheck d) (encPair encUnary encBits) encBool := by
  let q := quditBits d
  have hL : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
      (encPair encUnary encBits) encUnary := ComputableInPolyTime.fst encUnary encBits
  have hbits : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
      (encPair encUnary encBits) encBits := ComputableInPolyTime.snd encUnary encBits
  have hstep : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × Bool) × ℕ =>
        let v := bitsToNatLE ((r.1.1.2.drop (r.1.1.1 + 1 + r.2 * q)).take q)
        r.1.2 && (if r.1.1.2.getD r.2 false then decide (v < d) else decide (v = 0)))
      (encPair (encPair (encPair encUnary encBits) encBool) encUnary) encBool := by
    have hfst := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBool) encUnary
    have hj := ComputableInPolyTime.snd (encPair (encPair encUnary encBits) encBool) encUnary
    have hp := (ComputableInPolyTime.fst (encPair encUnary encBits) encBool).comp hfst
    have hacc := (ComputableInPolyTime.snd (encPair encUnary encBits) encBool).comp hfst
    have hL1 := hL.comp hp
    have hbits1 := hbits.comp hp
    have hoff : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × Bool) × ℕ => r.1.1.1 + 1 + r.2 * q)
        (encPair (encPair (encPair encUnary encBits) encBool) encUnary) encUnary := by fun_prop
    have hslice := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hbits1 hoff) (ComputableInPolyTime.const q)
    have hv := computableInPolyTime_bitsToNatLE.comp hslice
    have hact : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × Bool) × ℕ => r.1.1.2.getD r.2 false)
        (encPair (encPair (encPair encUnary encBits) encBool) encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hbits1 hj false
    have hlt := ComputableInPolyTime.binary_lt' hv (ComputableInPolyTime.const d)
    have hzero := ComputableInPolyTime.binary_le' hv (ComputableInPolyTime.const 0)
    have hite := ComputableInPolyTime.ite' hact hlt hzero
    refine (ComputableInPolyTime.bool_and' hacc hite).of_enc_eq fun r => congrArg encBool ?_
    dsimp only [Function.comp_apply]
    simp only [Nat.le_zero]
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encPair encUnary encBits) (encA := encUnary) (encL := encList encUnary)
    (encB := encBool)
    (par := id) (list := fun p : ℕ × List Bool => List.range (p.1 + 1))
    (step := fun p acc j =>
      let v := bitsToNatLE ((p.2.drop (p.1 + 1 + j * q)).take q)
      acc && (if p.2.getD j false then decide (v < d) else decide (v = 0)))
    (ComputableInPolyTime.id' (encIn := encPair encUnary encBits))
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_succ.comp hL))
    (ComputableInPolyTime.const true) hstep (growth := fun _ => 0)
    (ComputableInPolyTime.const 0).polyBounded (fun _ _ _ _ => le_rfl)
  refine hfold.of_enc_eq fun p => congrArg encBool ?_
  have hfold_all : ∀ (L : List ℕ) (f : ℕ → Bool),
      L.foldl (fun acc j => acc && f j) true = L.all f := by
    intro L f
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, Bool.true_and, List.all_cons]
      cases f x
      · have hfalse : ∀ l : List ℕ, l.foldl (fun acc j => acc && f j) false = false := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ihl => simpa using ihl
        simp [hfalse]
      · exact ih
  exact (hfold_all (List.range (p.1 + 1)) fun j =>
    let v := bitsToNatLE ((p.2.drop (p.1 + 1 + j * q)).take q)
    if p.2.getD j false then decide (v < d) else decide (v = 0)).symm

/-- Classical gate codes preparing `frame (replicate L true) ++ active[0..L] ++ wit[0..(L+1)*q-1]`
onto zeroed wires starting at `workBase`. -/
@[expose] def prepValidCheckCodes (witBase actBase workBase L q : ℕ) : List GateCode :=
  (List.range (2 * L)).map (fun i => (false, workBase + i, [])) ++
  (List.range (L + 1)).map (fun j => (false, workBase + 2 * L + 1 + j, [actBase + j])) ++
  (List.range ((L + 1) * q)).map fun i =>
    (false, workBase + 2 * L + 1 + (L + 1) + i, [witBase + i])

/-- Self-uncomputing reversible evaluation of the validity circuit `code` onto wire `vRes`. -/
@[expose] def runValidCheckCodes (witBase actBase workBase L q vRes : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let M := 2 * L + 1 + (L + 1) + (L + 1) * q
  let z := M + code.1.length
  let comp := prepValidCheckCodes witBase actBase workBase L q ++
    (Reversible.codes M z code.1).map (GateCode.shift workBase)
  uncomputeBitCodes comp (workBase + Reversible.outQubit z (code.2.getD 0 0)) vRes

theorem isClassical_prepValidCheckCodes {W witBase actBase workBase L q : ℕ}
    (hwit : witBase + (L + 1) * q ≤ workBase) (hact : actBase + (L + 1) ≤ workBase)
    (hW : workBase + (2 * L + 1 + (L + 1) + (L + 1) * q) ≤ W) :
    GateCode.IsClassical W (prepValidCheckCodes witBase actBase workBase L q) := by
  unfold prepValidCheckCodes
  refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    exact ⟨rfl, by simp, by simp, by simp; omega⟩
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega

theorem mem_prepValidCheckCodes_bounds {witBase actBase workBase L q : ℕ}
    {g : GateCode} (hg : g ∈ prepValidCheckCodes witBase actBase workBase L q) :
    (workBase ≤ g.target ∧ g.target < workBase + (2 * L + 1 + (L + 1) + (L + 1) * q)) ∧
    (∀ c ∈ g.controls, (actBase ≤ c ∧ c < actBase + (L + 1)) ∨
      (witBase ≤ c ∧ c < witBase + (L + 1) * q)) := by
  unfold prepValidCheckCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hi; simp; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj; simp; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi; simp; omega

theorem readBit_classicalRun_prepValidCheckCodes {W witBase actBase workBase L q : ℕ}
    (hwit : witBase + (L + 1) * q ≤ workBase) (hact : actBase + (L + 1) ≤ workBase)
    (hW : workBase + (2 * L + 1 + (L + 1) + (L + 1) * q) ≤ W)
    (X : Fin W → Bool) (hwork : ∀ p, workBase ≤ p → readBit X p = false)
    {act wit : List Bool} (hact_len : act.length = L + 1) (hwit_len : wit.length = (L + 1) * q)
    (hXa : ∀ j < L + 1, readBit X (actBase + j) = act.getD j false)
    (hXw : ∀ i < (L + 1) * q, readBit X (witBase + i) = wit.getD i false) (p : ℕ) :
    readBit (GateCode.classicalRun (prepValidCheckCodes witBase actBase workBase L q) X) p =
      if workBase ≤ p ∧ p < workBase + (2 * L + 1 + (L + 1) + (L + 1) * q) then
        (frame (List.replicate L true) ++ act ++ wit).getD (p - workBase) false
      else readBit X p := by
  have hcl := isClassical_prepValidCheckCodes (W := W) hwit hact hW
  have hread : ∀ g ∈ prepValidCheckCodes witBase actBase workBase L q,
      ∀ g' ∈ prepValidCheckCodes witBase actBase workBase L q, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg' hmem
    have h1 := (mem_prepValidCheckCodes_bounds hg).1
    have h2 := (mem_prepValidCheckCodes_bounds hg').2 g.2.1 hmem
    change workBase ≤ g.2.1 ∧ _ at h1; omega
  rw [GateCode.readBit_classicalRun_of_forall_notMem hcl hread]
  unfold prepValidCheckCodes
  rw [List.foldl_append, List.foldl_append, List.foldl_map, List.foldl_map, List.foldl_map]
  have hf1_z (h : ¬ (workBase ≤ p ∧ p < workBase + 2 * L)) (init : Bool) :
      (List.range (2 * L)).foldl (fun b i => b ^^
        (decide (p = GateCode.target (false, workBase + i, [])) &&
          (GateCode.controls (false, workBase + i, [])).all (readBit X))) init = init := by
    rw [GateCode.foldl_xor_range (2 * L) (2 * L) _ _ fun i hi _ => by
      simp [show p ≠ workBase + i by omega]]
    simp
  have hf2_z (h : ¬ (workBase + 2 * L + 1 ≤ p ∧ p < workBase + 2 * L + 1 + (L + 1)))
      (init : Bool) :
      (List.range (L + 1)).foldl (fun b j => b ^^
        (decide (p = GateCode.target (false, workBase + 2 * L + 1 + j, [actBase + j])) &&
          (GateCode.controls (false, workBase + 2 * L + 1 + j, [actBase + j])).all (readBit X)))
        init = init := by
    rw [GateCode.foldl_xor_range (L + 1) (L + 1) _ _ fun j hj _ => by
      simp [show p ≠ workBase + 2 * L + 1 + j by omega]]
    simp
  have hf3_z (h : ¬ (workBase + 2 * L + 1 + (L + 1) ≤ p ∧
      p < workBase + 2 * L + 1 + (L + 1) + (L + 1) * q)) (init : Bool) :
      (List.range ((L + 1) * q)).foldl (fun b i => b ^^
        (decide (p = GateCode.target (false, workBase + 2 * L + 1 + (L + 1) + i, [witBase + i])) &&
          (GateCode.controls (false, workBase + 2 * L + 1 + (L + 1) + i, [witBase + i])).all
            (readBit X))) init = init := by
    rw [GateCode.foldl_xor_range ((L + 1) * q) ((L + 1) * q) _ _ fun i hi _ => by
      simp [show p ≠ workBase + 2 * L + 1 + (L + 1) + i by omega]]
    simp
  by_cases hp : workBase ≤ p ∧ p < workBase + (2 * L + 1 + (L + 1) + (L + 1) * q)
  · rw [ite_eq_left hp, hwork p hp.1]
    set idx := p - workBase
    have hfl : (frame (List.replicate L true)).length = 2 * L + 1 := by simp [length_frame]
    by_cases h1 : idx < 2 * L
    · rw [GateCode.foldl_xor_range (2 * L) idx _ _ fun i _ hne => by
          simp [show p ≠ workBase + i by omega],
        hf2_z (by omega), hf3_z (by omega)]
      rw [list_getD_append_left _ _ _ (by simp [hfl, hact_len]; omega),
        list_getD_append_left _ _ _ (by rw [hfl]; omega), frame_replicate_true,
        list_getD_append_left _ _ _ (by simp [h1]), list_getD_eq_getElem _ _ (by simp [h1]),
        List.getElem_replicate]
      simp [h1, show p = workBase + idx by omega]
    · by_cases h2 : idx = 2 * L
      · rw [hf1_z (by omega), hf2_z (by omega), hf3_z (by omega)]
        rw [list_getD_append_left _ _ _ (by simp [hfl, hact_len]; omega),
          list_getD_append_left _ _ _ (by rw [hfl]; omega), frame_replicate_true,
          list_getD_append_right _ _ _ (by simp; omega)]
        rw [List.length_replicate, h2, Nat.sub_self]; rfl
      · by_cases h3 : idx < 2 * L + 1 + (L + 1)
        · rw [hf1_z (by omega),
            GateCode.foldl_xor_range (L + 1) (idx - (2 * L + 1)) _ _ fun j _ hne => by
              simp [show p ≠ workBase + 2 * L + 1 + j by omega],
            hf3_z (by omega)]
          rw [list_getD_append_left _ _ _ (by simp [hfl, hact_len]; omega),
            list_getD_append_right _ _ _ (by rw [hfl]; omega), hfl]
          have hlt : idx - (2 * L + 1) < L + 1 := by omega
          simp [hlt, show p = workBase + 2 * L + 1 + (idx - (2 * L + 1)) by omega,
            hXa (idx - (2 * L + 1)) hlt]
        · rw [hf1_z (by omega), hf2_z (by omega),
            GateCode.foldl_xor_range ((L + 1) * q) (idx - (2 * L + 1 + (L + 1))) _ _ fun i _ hne =>
              by simp [show p ≠ workBase + 2 * L + 1 + (L + 1) + i by omega]]
          rw [list_getD_append_right _ _ _ (by simp [hfl, hact_len]; omega)]
          have hlt : idx - (2 * L + 1 + (L + 1)) < (L + 1) * q := by omega
          have hsub : idx - (frame (List.replicate L true) ++ act).length =
              idx - (2 * L + 1 + (L + 1)) := by simp [hfl, hact_len]
          rw [hsub]
          simp [hlt, show p = workBase + 2 * L + 1 + (L + 1) + (idx - (2 * L + 1 + (L + 1))) by
              omega,
            hXw (idx - (2 * L + 1 + (L + 1))) hlt]
  · rw [ite_eq_right hp, hf1_z (by omega), hf2_z (by omega), hf3_z (by omega)]

theorem isClassical_runValidCheckCodes {W witBase actBase workBase L q vRes : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hwit : witBase + (L + 1) * q ≤ workBase) (hact : actBase + (L + 1) ≤ workBase)
    (hv : vRes < workBase)
    (hW : workBase + (2 * L + 1 + (L + 1) + (L + 1) * q) + code.1.length < W) :
    GateCode.IsClassical W (runValidCheckCodes witBase actBase workBase L q vRes code) := by
  let M := 2 * L + 1 + (L + 1) + (L + 1) * q
  let z := M + code.1.length
  have hprep : GateCode.IsClassical W (prepValidCheckCodes witBase actBase workBase L q) :=
    isClassical_prepValidCheckCodes hwit hact (by omega)
  have hrev := isClassical_reversible_shift (W := W) (workBase := workBase) (M := M) code.1
    (by omega)
  refine isClassical_uncomputeBitCodes (GateCode.IsClassical.append.mpr ⟨hprep, hrev⟩) ?_ (by omega)
    ?_
  · unfold Reversible.outQubit; omega
  · unfold Reversible.outQubit; omega

theorem readBit_classicalRun_runValidCheckCodes {W witBase actBase workBase L q vRes : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hwit : witBase + (L + 1) * q ≤ workBase) (hact : actBase + (L + 1) ≤ workBase)
    (hv_not_wit : vRes < witBase ∨ witBase + (L + 1) * q ≤ vRes)
    (hv_not_act : vRes < actBase ∨ actBase + (L + 1) ≤ vRes)
    (hv_lt : vRes < workBase)
    (hW : workBase + (2 * L + 1 + (L + 1) + (L + 1) * q) + code.1.length < W)
    (X : Fin W → Bool) (hwork : ∀ p, workBase ≤ p → readBit X p = false)
    {act wit : List Bool} (hact_len : act.length = L + 1) (hwit_len : wit.length = (L + 1) * q)
    (hXa : ∀ j < L + 1, readBit X (actBase + j) = act.getD j false)
    (hXw : ∀ i < (L + 1) * q, readBit X (witBase + i) = wit.getD i false) (p : ℕ) :
    readBit (GateCode.classicalRun (runValidCheckCodes witBase actBase workBase L q vRes code) X)
        p =
      if p = vRes then
        (readBit X vRes ^^ evalOutput (frame (List.replicate L true) ++ act ++ wit)
          code.1 (code.2.getD 0 0))
      else readBit X p := by
  let M := 2 * L + 1 + (L + 1) + (L + 1) * q
  let z := M + code.1.length
  let comp := prepValidCheckCodes witBase actBase workBase L q ++
    (Reversible.codes M z code.1).map (GateCode.shift workBase)
  have hprep : GateCode.IsClassical W (prepValidCheckCodes witBase actBase workBase L q) :=
    isClassical_prepValidCheckCodes hwit hact (by omega)
  have hrev := isClassical_reversible_shift (W := W) (workBase := workBase) (M := M) code.1
    (by omega)
  have ht_no : ∀ g ∈ comp, g.target ≠ vRes := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · have := (mem_prepValidCheckCodes_bounds hg).1; omega
    · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      simp only [GateCode.shift, GateCode.target_mk]; omega
  have hc_no : ∀ g ∈ comp, vRes ∉ g.controls := by
    intro g hg hmem
    rcases List.mem_append.mp hg with hg | hg
    · have := (mem_prepValidCheckCodes_bounds hg).2 vRes hmem; omega
    · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
      simp only [GateCode.shift, GateCode.controls_mk] at hmem
      obtain ⟨c, _, hc⟩ := List.mem_map.mp hmem; omega
  unfold runValidCheckCodes
  rw [readBit_classicalRun_uncomputeBitCodes (GateCode.IsClassical.append.mpr ⟨hprep, hrev⟩)
    (by omega) ht_no hc_no X p]
  by_cases hp : p = vRes
  · rw [ite_eq_left hp, ite_eq_left hp]
    congr 1
    rw [GateCode.classicalRun_append]
    set Y := GateCode.classicalRun (prepValidCheckCodes witBase actBase workBase L q) X
    let eSlot : Fin (z + 1) ↪ Fin W := blockEmb workBase (by omega)
    let xs : List Bool := frame (List.replicate L true) ++ act ++ wit
    have hxs_len : xs.length = M := by simp [xs, length_frame, hact_len, hwit_len, M]; omega
    have hY_slot : ∀ r : ℕ, readBit (Y ∘ eSlot) r = xs.getD r false := by
      intro r
      by_cases hrz : r < z + 1
      · have heq : (eSlot ⟨r, hrz⟩ : ℕ) = workBase + r := by
          rw [blockEmb_apply_val]; dsimp only; omega
        rw [readBit_of_lt _ hrz, Function.comp_apply, ← readBit_fin Y, heq,
          readBit_classicalRun_prepValidCheckCodes hwit hact (by omega) X hwork hact_len hwit_len
            hXa hXw]
        by_cases hrM : r < M
        · rw [ite_eq_left (by omega)]
          have hsub : workBase + r - workBase = r := by omega
          rw [hsub]
        · rw [ite_eq_right (by omega), hwork (workBase + r) (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
      · rw [readBit_of_le _ (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]
        rfl
    have hshift : GateCode.classicalRun
        ((Reversible.codes M z code.1).map (GateCode.shift workBase)) Y =
        glue eSlot (GateCode.classicalRun (Reversible.codes M z code.1) (Y ∘ eSlot)) Y := by
      have hcl_sub := Reversible.isClassical_codes (W := z + 1) (n := M) (z := z) (gates := code.1)
        le_rfl (by omega)
      have hket := Circuit.eval_ofCodes_ket hrev (x := Y)
      have hof : Circuit.ofCodes W ((Reversible.codes M z code.1).map (GateCode.shift workBase)) =
          (Circuit.ofCodes (z + 1) (Reversible.codes M z code.1)).mapWires eSlot :=
        Circuit.ofCodes_map_shift (by omega) (fun g hg => (hcl_sub g hg).2)
      have hY_eq : Y = glue eSlot (Y ∘ eSlot) Y := by
        funext i
        by_cases hi : ∃ j : Fin (z + 1), eSlot j = i
        · obtain ⟨j, rfl⟩ := hi; rw [glue_apply_emb]; rfl
        · rw [glue_of_not _ _ _ fun j hj => hi ⟨j, hj⟩]
      have hmap := Circuit.eval_mapWires_embedState (C := Circuit.ofCodes (z + 1)
          (Reversible.codes M z code.1)) eSlot Y (ket (Y ∘ eSlot))
      rw [embedState_ket, ← hY_eq, Circuit.eval_ofCodes_ket hcl_sub, embedState_ket, ← hof,
        hket] at hmap
      exact ket_inj hmap
    rw [hshift]
    set o := code.2.getD 0 0
    have hout_lt : Reversible.outQubit z o < z + 1 := by unfold Reversible.outQubit; omega
    have hout_ltW : workBase + Reversible.outQubit z o < W := by omega
    have hfin : (⟨workBase + Reversible.outQubit z o, hout_ltW⟩ : Fin W) =
        eSlot ⟨Reversible.outQubit z o, hout_lt⟩ := by
      apply Fin.ext; simp only [eSlot, blockEmb_apply_val]; omega
    rw [readBit_of_lt _ hout_ltW, hfin, glue_apply_emb,
      ← readBit_fin (GateCode.classicalRun (Reversible.codes M z code.1) (Y ∘ eSlot)),
      Reversible.readBit_classicalRun_codes le_rfl (by omega) hxs_len hY_slot]
    dsimp only
    have hlen : (evalCode interpretation false xs code.1).length = z := by simp [hxs_len, z]
    have hlen2 : (evalCode interpretation false (frame (List.replicate L true) ++ act ++ wit)
        code.1).length = z := hlen
    unfold evalOutput Reversible.outQubit
    rcases le_or_gt z o with ho | ho
    · rw [min_eq_left ho, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [min_eq_right ho.le]
  · rw [ite_eq_right hp, ite_eq_right hp]

theorem computableInPolyTime_runValidCheckCodes {γ : Type} {enc : γ ↪ List Bool}
    {fWit fAct fWork fL fv : γ → ℕ} (q : ℕ) {fcode : γ → List (Op × List ℕ) × List ℕ}
    (hWit : ComputableInPolyTime fWit enc encUnary) (hAct : ComputableInPolyTime fAct enc encUnary)
    (hWork : ComputableInPolyTime fWork enc encUnary) (hL : ComputableInPolyTime fL enc encUnary)
    (hv : ComputableInPolyTime fv enc encUnary)
    (hcode : ComputableInPolyTime fcode enc encCode) :
    ComputableInPolyTime
      (fun a => runValidCheckCodes (fWit a) (fAct a) (fWork a) (fL a) q (fv a) (fcode a))
      enc (encList encGateCode) := by
  have hp1 := ComputableInPolyTime.fst enc encUnary
  have hp2 := ComputableInPolyTime.snd enc encUnary
  have hw1 := hWork.comp hp1
  have hl1 := hL.comp hp1
  have ha1 := hAct.comp hp1
  have hwi1 := hWit.comp hp1
  have hnil : ComputableInPolyTime (fun _ : γ × ℕ => ([] : List ℕ))
      (encPair enc encUnary) (encList encUnary) := ComputableInPolyTime.const []
  have h2L : ComputableInPolyTime (fun a => 2 * fL a) enc encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hL)
  have hL1 : ComputableInPolyTime (fun a => fL a + 1) enc encUnary :=
    ComputableInPolyTime.unary_succ.comp hL
  have hLq : ComputableInPolyTime (fun a => (fL a + 1) * q) enc encUnary :=
    ComputableInPolyTime.unary_mul.comp (hL1.prod (ComputableInPolyTime.const q))
  have hM : ComputableInPolyTime (fun a => 2 * fL a + 1 + (fL a + 1) + (fL a + 1) * q)
      enc encUnary :=
    (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_succ.comp h2L).prod hL1)).prod hLq)).of_enc_eq fun _ => rfl
  have hgates : ComputableInPolyTime (fun a => (fcode a).1) enc (encList encGate) :=
    (ComputableInPolyTime.fst (encList encGate) (encList encNat)).comp hcode
  have houts : ComputableInPolyTime (fun a => (fcode a).2) enc (encList encNat) :=
    (ComputableInPolyTime.snd (encList encGate) (encList encNat)).comp hcode
  have hz : ComputableInPolyTime
      (fun a => 2 * fL a + 1 + (fL a + 1) + (fL a + 1) * q + (fcode a).1.length) enc encUnary :=
    (ComputableInPolyTime.unary_add.comp
      (hM.prod ((ComputableInPolyTime.length_list encGate).comp hgates))).of_enc_eq fun _ => rfl
  have hprep1 : ComputableInPolyTime
      (fun a => (List.range (2 * fL a)).map fun i => ((false, fWork a + i, []) : GateCode))
      enc (encList encGateCode) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp h2L)
      (computableInPolyTime_mkGate (ComputableInPolyTime.unary_add.comp (hw1.prod hp2)) hnil)
  have hprep2 : ComputableInPolyTime
      (fun a => (List.range (fL a + 1)).map fun j =>
        ((false, fWork a + 2 * fL a + 1 + j, [fAct a + j]) : GateCode))
      enc (encList encGateCode) := by
    have hbase := ComputableInPolyTime.unary_succ.comp (computableInPolyTime_add2mul hw1 hl1)
    have ht := (ComputableInPolyTime.unary_add.comp (hbase.prod hp2)).of_enc_eq fun _ => rfl
    have hcs := ComputableInPolyTime.cons'
      (ComputableInPolyTime.unary_add.comp (ha1.prod hp2)) hnil
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hL1)
      (computableInPolyTime_mkGate ht hcs)
  have hprep3 : ComputableInPolyTime
      (fun a => (List.range ((fL a + 1) * q)).map fun i =>
        ((false, fWork a + 2 * fL a + 1 + (fL a + 1) + i, [fWit a + i]) : GateCode))
      enc (encList encGateCode) := by
    have hbase := (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_succ.comp (computableInPolyTime_add2mul hw1 hl1)).prod
        (ComputableInPolyTime.unary_succ.comp hl1))).of_enc_eq fun _ => rfl
    have ht := (ComputableInPolyTime.unary_add.comp (hbase.prod hp2)).of_enc_eq fun _ => rfl
    have hcs := ComputableInPolyTime.cons'
      (ComputableInPolyTime.unary_add.comp (hwi1.prod hp2)) hnil
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hLq)
      (computableInPolyTime_mkGate ht hcs)
  have hprep : ComputableInPolyTime
      (fun a => prepValidCheckCodes (fWit a) (fAct a) (fWork a) (fL a) q)
      enc (encList encGateCode) :=
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hprep1 hprep2) hprep3).of_enc_eq fun _ => rfl
  have hrev := ComputableInPolyTime.mapWithInput (f := fun a g => GateCode.shift (fWork a) g)
    (Reversible.computableInPolyTime_codes hM hz hgates)
    (computableInPolyTime_gateCodeShift hWork)
  have hcomp := ComputableInPolyTime.listAppend' hprep hrev
  have ho0 : ComputableInPolyTime (fun a => (fcode a).2.getD 0 0) enc encNat :=
    ComputableInPolyTime.listGetDWithInput houts (ComputableInPolyTime.const 0) 0
  have hout : ComputableInPolyTime
      (fun a => fWork a + Reversible.outQubit
        (2 * fL a + 1 + (fL a + 1) + (fL a + 1) * q + (fcode a).1.length)
        ((fcode a).2.getD 0 0)) enc encUnary := by
    have hmin := ComputableInPolyTime.binary_min_unary.comp (hz.prod ho0)
    exact (ComputableInPolyTime.unary_add.comp (hWork.prod hmin)).of_enc_eq fun _ => rfl
  have hmid : ComputableInPolyTime
      (fun a => [((false, fv a, [fWork a + Reversible.outQubit
        (2 * fL a + 1 + (fL a + 1) + (fL a + 1) * q + (fcode a).1.length)
        ((fcode a).2.getD 0 0)]) : GateCode)]) enc (encList encGateCode) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_mkGate hv
        (ComputableInPolyTime.cons' hout (ComputableInPolyTime.const [])))
      (ComputableInPolyTime.const [])
  have hrev_comp := (ComputableInPolyTime.listReverse encGateCode).comp hcomp
  exact (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hcomp hmid) hrev_comp).of_enc_eq fun _ => rfl

/-- Decode the `j`-th `q`-bit site value from a witness bitstring `z`. -/
@[expose] def decodeSiteBits {L q : ℕ} (z : Fin ((L + 1) * q) → Bool) (j : ℕ) : ℕ :=
  bitsToNatLE ((List.range q).map fun b => readBit z (j * q + b))

/-- Explicit little-endian decoding formula for `decodeSiteBits`. -/
theorem decodeSiteBits_eq {L q : ℕ} (z : Fin ((L + 1) * q) → Bool) (j : ℕ) :
    decodeSiteBits z j = bitsToNatLE ((List.range q).map fun b => readBit z (j * q + b)) := rfl

/-- Encode an `n`-site `d`-dimensional qudit basis configuration into `(L + 1) * quditBits d`
qubit basis bits (padding sites `j ≥ n` with `0`). -/
@[expose] def encodeQudits (d L : ℕ) {n : ℕ} (s : Fin n → Fin d) :
    Fin ((L + 1) * quditBits d) → Bool := fun idx =>
  let q := quditBits d
  let j := idx.val / q
  let b := idx.val % q
  if h : j < n then (s ⟨j, h⟩).val.testBit b else false

/-- Pointwise bit formula for `encodeQudits`. -/
theorem encodeQudits_apply (d L : ℕ) {n : ℕ} (s : Fin n → Fin d)
    (idx : Fin ((L + 1) * quditBits d)) :
    encodeQudits d L s idx =
      if h : idx.val / quditBits d < n then
        (s ⟨idx.val / quditBits d, h⟩).val.testBit (idx.val % quditBits d)
      else false := rfl

/-- Predicate characterizing valid qubit basis states lying in the image of `encodeQudits`. -/
@[expose] def isValidQuditBits (d L n : ℕ) (z : Fin ((L + 1) * quditBits d) → Bool) : Prop :=
  ∀ j < L + 1, if j < n then decodeSiteBits z j < d else decodeSiteBits z j = 0

instance (d L n : ℕ) (z : Fin ((L + 1) * quditBits d) → Bool) :
    Decidable (isValidQuditBits d L n z) := by
  unfold isValidQuditBits; infer_instance

theorem quditBits_pos {d : ℕ} (hd : 2 ≤ d) : 1 ≤ quditBits d := by
  rw [quditBits_eq]
  by_contra h
  have h0 : Nat.clog 2 d = 0 := by omega
  have hle := Nat.le_pow_clog (by omega : 1 < 2) d
  rw [h0] at hle; omega

theorem le_two_pow_quditBits (d : ℕ) : d ≤ 2 ^ quditBits d := by
  rw [quditBits_eq]
  exact Nat.le_pow_clog (by omega) d

theorem bitsToNatLE_lt_two_pow (bs : List Bool) : bitsToNatLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNatLE_nil]
  | cons b bs ih =>
    simp only [bitsToNatLE_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem testBit_bitsToNatLE (bs : List Bool) (k : ℕ) :
    (bitsToNatLE bs).testBit k = bs.getD k false := by
  induction bs generalizing k with
  | nil => simp [bitsToNatLE_nil]
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [bitsToNatLE_cons, List.getD_cons_zero]
      cases b <;> simp [Nat.testBit_zero]
    | succ k' =>
      simp only [bitsToNatLE_cons, List.getD_cons_succ, ← ih k']
      cases b
      · simp [Nat.testBit_succ]
      · have h1 : (if true then 1 else 0) + 2 * bitsToNatLE bs = 2 * bitsToNatLE bs + 1 := by
          simp; omega
        rw [h1, Nat.testBit_succ]
        have hdiv : (2 * bitsToNatLE bs + 1) / 2 = bitsToNatLE bs := by omega
        rw [hdiv]

theorem bitsToNatLE_testBit_range {q v : ℕ} (hv : v < 2 ^ q) :
    bitsToNatLE ((List.range q).map fun b => v.testBit b) = v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsToNatLE]
  by_cases hk : k < q
  · rw [list_getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega)
      (by omega)))).symm

theorem decodeSiteBits_encodeQudits {d L n : ℕ} (hd : 2 ≤ d)
    (s : Fin n → Fin d) {j : ℕ} (hj : j < L + 1) :
    decodeSiteBits (encodeQudits d L s) j = if h : j < n then (s ⟨j, h⟩).val else 0 := by
  have hq : 1 ≤ quditBits d := quditBits_pos hd
  have hdq : d ≤ 2 ^ quditBits d := le_two_pow_quditBits d
  unfold decodeSiteBits
  have hmap : ((List.range (quditBits d)).map fun b =>
      readBit (encodeQudits d L s) (j * quditBits d + b)) =
      (List.range (quditBits d)).map fun b =>
        (if h : j < n then (s ⟨j, h⟩).val else 0).testBit b := by
    refine List.map_congr_left fun b hb => ?_
    have hb' : b < quditBits d := List.mem_range.mp hb
    have hidx : j * quditBits d + b < (L + 1) * quditBits d := by
      have : (j + 1) * quditBits d ≤ (L + 1) * quditBits d := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [readBit_of_lt _ hidx]
    unfold encodeQudits
    have hdiv : (j * quditBits d + b) / quditBits d = j := by
      rw [Nat.mul_comm j, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb', add_zero]
    have hmod : (j * quditBits d + b) % quditBits d = b := by
      rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
    simp only [hdiv, hmod]
    split_ifs <;> simp
  rw [hmap, bitsToNatLE_testBit_range]
  split_ifs with h
  · exact lt_of_lt_of_le (s ⟨j, h⟩).isLt hdq
  · positivity

theorem encodeQudits_decode {d L n : ℕ} (hd : 2 ≤ d) (hn : n ≤ L + 1)
    {z : Fin ((L + 1) * quditBits d) → Bool} (hz : isValidQuditBits d L n z) :
    encodeQudits d L (fun j : Fin n =>
      ⟨decodeSiteBits z j.val, by
        have h := hz j.val (by omega)
        rwa [ite_eq_left j.isLt] at h⟩) = z := by
  have hq : 1 ≤ quditBits d := quditBits_pos hd
  funext idx
  unfold encodeQudits
  dsimp only
  have hidx_lt : idx.val < quditBits d * (L + 1) :=
    Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _)
  have hj : idx.val / quditBits d < L + 1 := Nat.div_lt_of_lt_mul hidx_lt
  have hb : idx.val % quditBits d < quditBits d := Nat.mod_lt _ (by omega)
  have hidx_eq : idx.val / quditBits d * quditBits d + idx.val % quditBits d = idx.val := by
    have := Nat.div_add_mod idx.val (quditBits d); rw [Nat.mul_comm] at this; exact this
  have hbit : (decodeSiteBits z (idx.val / quditBits d)).testBit (idx.val % quditBits d) =
      z idx := by
    rw [decodeSiteBits, testBit_bitsToNatLE, list_getD_eq_getElem _ _ (by simp [hb]),
      List.getElem_map, List.getElem_range, hidx_eq, readBit_of_lt _ idx.isLt]
  by_cases hjn : idx.val / quditBits d < n
  · rw [dite_eq_left hjn]
    exact hbit
  · rw [dite_eq_right hjn]
    have hz0 : decodeSiteBits z (idx.val / quditBits d) = 0 := by
      have h := hz (idx.val / quditBits d) hj; rwa [ite_eq_right hjn] at h
    have ht := congrArg (fun v => v.testBit (idx.val % quditBits d)) hz0
    rw [hbit, Nat.zero_testBit] at ht
    exact ht.symm

theorem isValidQuditBits_encodeQudits {d L n : ℕ} (hd : 2 ≤ d)
    (s : Fin n → Fin d) : isValidQuditBits d L n (encodeQudits d L s) := by
  intro j hj
  rw [decodeSiteBits_encodeQudits hd s hj]
  split_ifs with h
  · exact (s ⟨j, h⟩).isLt
  · rfl

theorem hamValidCheck_iff_isValidQuditBits {d L n : ℕ}
    (z : Fin ((L + 1) * quditBits d) → Bool) :
    hamValidCheck d (L, List.ofFn (fun j : Fin (L + 1) => decide (j.val < n)) ++ List.ofFn z) =
      true ↔ isValidQuditBits d L n z := by
  have hhelper : ∀ j < L + 1,
      (List.ofFn (fun k : Fin (L + 1) => decide (k.val < n)) ++ List.ofFn z).getD j false =
        decide (j < n) ∧
      ((List.ofFn (fun k : Fin (L + 1) => decide (k.val < n)) ++ List.ofFn z).drop
        (L + 1 + j * quditBits d)).take (quditBits d) =
        (List.range (quditBits d)).map fun b => readBit z (j * quditBits d + b) := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [list_getD_append_left _ _ _ (by simp [hj]),
        list_getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]
    · apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_append, List.length_ofFn,
          List.length_map, List.length_range]
        have : (j + 1) * quditBits d ≤ (L + 1) * quditBits d := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · intro b hb1 hb2
        have hb' : b < quditBits d := by simpa using hb2
        have hlt : j * quditBits d + b < (L + 1) * quditBits d := by
          have : (j + 1) * quditBits d ≤ (L + 1) * quditBits d := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [List.getElem_take, List.getElem_drop,
          List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range,
          readBit_of_lt _ hlt]
        simp only [List.length_ofFn, List.getElem_ofFn]
        congr 1; apply Fin.ext; dsimp only; omega
  unfold hamValidCheck isValidQuditBits
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have hj' := h j (List.mem_range.mpr hj)
    obtain ⟨hact, hslice⟩ := hhelper j hj
    dsimp only at hj'
    rw [hact, hslice] at hj'
    by_cases hjn : j < n
    · rw [ite_eq_left hjn]
      simpa [hjn, decodeSiteBits] using hj'
    · rw [ite_eq_right hjn]
      simpa [hjn, decodeSiteBits] using hj'
  · intro h j hj
    have hj' := List.mem_range.mp hj
    have hv := h j hj'
    obtain ⟨hact, hslice⟩ := hhelper j hj'
    dsimp only
    rw [hact, hslice]
    by_cases hjn : j < n
    · rw [ite_eq_left hjn] at hv
      simpa [hjn, decodeSiteBits] using hv
    · rw [ite_eq_right hjn] at hv
      simpa [hjn, decodeSiteBits] using hv

/-- Exact linear isometry embedding the `n`-site `d`-dimensional qudit space into the
`(L + 1) * quditBits d`-qubit witness space (for `n ≤ L + 1`). -/
noncomputable def quditEmbed {d : ℕ} (hd : 2 ≤ d) (L n : ℕ) (hn : n ≤ L + 1) :
    Qudits n d →ₗᵢ[ℂ] Qubits ((L + 1) * quditBits d) where
  toFun φ := WithLp.toLp 2 fun z =>
    if h : isValidQuditBits d L n z then
      φ.ofLp fun j : Fin n =>
        ⟨decodeSiteBits z j.val, by have := h j.val (by omega); rwa [ite_eq_left j.isLt] at this⟩
    else 0
  map_add' φ ψ := by
    ext z; dsimp only [WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' c φ := by
    ext z; dsimp only [WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; split_ifs <;> simp
  norm_map' φ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    dsimp only [WithLp.ofLp_toLp]
    let e : (Fin n → Fin d) ↪ (Fin ((L + 1) * quditBits d) → Bool) :=
      ⟨encodeQudits d L, fun s₁ s₂ h => funext fun j => Fin.ext (by
        have h1 := decodeSiteBits_encodeQudits hd s₁ (by omega : j.val < L + 1)
        have h2 := decodeSiteBits_encodeQudits hd s₂ (by omega : j.val < L + 1)
        rw [h] at h1
        rw [dite_eq_left j.isLt] at h1 h2
        exact h1.symm.trans h2)⟩
    change (∑ z : Fin ((L + 1) * quditBits d) → Bool,
        ‖if h : isValidQuditBits d L n z then
          φ.ofLp fun j : Fin n =>
            ⟨decodeSiteBits z j.val, by
              have := h j.val (by omega); rwa [ite_eq_left j.isLt] at this⟩
        else 0‖ ^ 2) = _
    have hsum : (∑ z : Fin ((L + 1) * quditBits d) → Bool,
        ‖if h : isValidQuditBits d L n z then
          φ.ofLp fun j : Fin n =>
            ⟨decodeSiteBits z j.val, by
              have := h j.val (by omega); rwa [ite_eq_left j.isLt] at this⟩
        else 0‖ ^ 2) =
      ∑ z ∈ Finset.univ.map e,
        ‖if h : isValidQuditBits d L n z then
          φ.ofLp fun j : Fin n =>
            ⟨decodeSiteBits z j.val, by
              have := h j.val (by omega); rwa [ite_eq_left j.isLt] at this⟩
        else 0‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      by_cases hv : isValidQuditBits d L n z
      · exfalso
        exact hz (Finset.mem_map.mpr ⟨fun j =>
          ⟨decodeSiteBits z j.val, by
            have := hv j.val (by omega); rwa [ite_eq_left j.isLt] at this⟩,
          Finset.mem_univ _, encodeQudits_decode hd hn hv⟩)
      · simp [hv]
    rw [hsum, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hv : isValidQuditBits d L n (e s) := isValidQuditBits_encodeQudits hd s
    rw [dite_eq_left hv]
    have hfun : (fun j : Fin n => (⟨decodeSiteBits (e s) j.val, by
        have := hv j.val (by omega); rwa [ite_eq_left j.isLt] at this⟩ : Fin d)) = s := by
      funext j; apply Fin.ext
      have := decodeSiteBits_encodeQudits hd s (by omega : j.val < L + 1)
      rwa [dite_eq_left j.isLt] at this
    rw [hfun]

theorem quditEmbed_apply {d : ℕ} (hd : 2 ≤ d) (L n : ℕ) (hn : n ≤ L + 1)
    (φ : Qudits n d) (z : Fin ((L + 1) * quditBits d) → Bool) :
    (quditEmbed hd L n hn φ).ofLp z =
      if h : isValidQuditBits d L n z then
        φ.ofLp fun j : Fin n =>
          ⟨decodeSiteBits z j.val, by have := h j.val (by omega); rwa [ite_eq_left j.isLt] at this⟩
      else 0 := by
  unfold quditEmbed; rfl

theorem quditEmbed_adjoint_apply {d : ℕ} (hd : 2 ≤ d) (L n : ℕ) (hn : n ≤ L + 1)
    (ψ : Qubits ((L + 1) * quditBits d)) (s : Fin n → Fin d) :
    ((quditEmbed hd L n hn).toLinearMap.adjoint ψ).ofLp s = ψ.ofLp (encodeQudits d L s) := by
  have hket : inner ℂ (quditKet s) ((quditEmbed hd L n hn).toLinearMap.adjoint ψ) =
      ((quditEmbed hd L n hn).toLinearMap.adjoint ψ).ofLp s := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single s]
    · simp [quditKet_apply]
    · intro y _ hy; simp [quditKet_apply, hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [← hket, LinearMap.adjoint_inner_right]
  have hEmb : quditEmbed hd L n hn (quditKet s) = ket (encodeQudits d L s) := by
    ext z
    rw [quditEmbed_apply, ket_apply]
    by_cases hv : isValidQuditBits d L n z
    · rw [dite_eq_left hv, quditKet_apply]
      by_cases hzs : z = encodeQudits d L s
      · subst hzs
        rw [ite_eq_left rfl, ite_eq_left]
        funext j; apply Fin.ext
        have := decodeSiteBits_encodeQudits hd s (by omega : j.val < L + 1)
        rwa [dite_eq_left j.isLt] at this
      · rw [ite_eq_right hzs, ite_eq_right]
        intro hfun
        apply hzs
        rw [← encodeQudits_decode hd hn hv, hfun]
    · rw [dite_eq_right hv, ite_eq_right]
      intro hzs; exact hv (hzs ▸ isValidQuditBits_encodeQudits hd s)
  change inner ℂ (quditEmbed hd L n hn (quditKet s)) ψ = _
  rw [hEmb, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Finset.sum_eq_single (encodeQudits d L s)]
  · simp [ket_apply]
  · intro y _ hy; simp [ket_apply, hy]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem terms_length_le_encOneDLocalHamInst {d : ℕ} (inst : OneDLocalHamInst d) :
    inst.terms.length ≤ (encOneDLocalHamInst d inst).length := by
  have hlist : ∀ L : List (TwoSiteTerm d), L.length ≤ (encList (encTwoSiteTerm d) L).length := by
    intro L; induction L with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega
  have hpair := length_le_encPair_left (encList (encTwoSiteTerm d))
    (encPair encRat (encPair encRat (encPair encUnary encUnary)))
    (inst.terms, (inst.a, (inst.b, (inst.invGap, inst.normCap))))
  exact (hlist inst.terms).trans hpair

end ValidQuditEncoding

end Papers.arxiv_0810_4840
