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

public import Papers.arxiv_0810_4840.HamiltonianGadgetBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Acceptance Probability of the Local-Hamiltonian Hadamard-Test Gadget

This module proves `acceptProb_hamGadgetCodes`, giving the exact acceptance probability of
`hamGadgetCodes` on any fixed spectator slice, along with polynomial-time computability of the
gadget code list.

## Main results

- `acceptProb_hamGadgetCodes`: exact Hadamard-test acceptance probability across all five modes.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Turing.MultiTapeTM Finset
open scoped BigOperators

section HadamardGadget

/-- **Exact acceptance probability of `hamGadgetCodes` on a fixed spectator slice**:
given fixed classical control bits `(r, c, vRes, isDiag, isRe, isIm, isShift, signNeg)` on a base
string `base` (with `gBase..` zeroed) and any `2 * q`-qubit vector `φ` embedded on `S`, the
probability that wire `0` reads `true` matches the exact Hadamard-test expectation formula. -/
theorem acceptProb_hamGadgetCodes {W q rBase cBase sBase vRes ctrlDiag ctrlRe ctrlIm ctrlShift
    ctrlSign gBase : ℕ}
    (hr : rBase + 2 * q ≤ sBase) (hc : cBase + 2 * q ≤ sBase) (hs : sBase + 2 * q ≤ gBase)
    (hv : vRes < sBase) (hd : ctrlDiag < sBase) (hre : ctrlRe < sBase) (him : ctrlIm < sBase)
    (hsh : ctrlShift < sBase) (hsg : ctrlSign < sBase)
    (hre_im : ctrlRe ≠ ctrlIm) (hW : gBase + 10 + 4 * q < W)
    (base : Fin W → Bool) (hbase0 : ∀ p, gBase ≤ p → readBit base p = false)
    (hdisj : ¬(readBit base ctrlDiag = true ∧ (readBit base ctrlRe || readBit base ctrlIm) = true) ∧
      ¬(readBit base ctrlDiag = true ∧ readBit base ctrlShift = true) ∧
      ¬((readBit base ctrlRe || readBit base ctrlIm) = true ∧ readBit base ctrlShift = true))
    (hdisj_re_im : ¬(readBit base ctrlRe = true ∧ readBit base ctrlIm = true))
    (hne_rc : (readBit base ctrlRe || readBit base ctrlIm) = true →
      readS q rBase base ≠ readS q cBase base)
    (φ : Qubits (2 * q)) :
    let eS : Fin (2 * q) ↪ Fin W := blockEmb sBase (by omega)
    let r := readS q rBase base
    let c := readS q cBase base
    measureProb (Circuit.eval (Circuit.ofPhaseCodes W
      (hamGadgetCodes q rBase cBase sBase vRes ctrlDiag ctrlRe ctrlIm ctrlShift ctrlSign gBase))
      (embedState eS base φ)) (accepting W) =
      if readBit base vRes = false then 0
      else if readBit base ctrlDiag = true then
        (1 / 2 : ℝ) * ‖φ‖ ^ 2 +
          (if readBit base ctrlSign = true then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) * ‖φ.ofLp r‖ ^ 2
      else if readBit base ctrlRe = true then
        (1 / 2 : ℝ) * ‖φ‖ ^ 2 +
          (if readBit base ctrlSign = true then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
            (2 * (star (φ.ofLp r) * φ.ofLp c).re)
      else if readBit base ctrlIm = true then
        (1 / 2 : ℝ) * ‖φ‖ ^ 2 +
          (if readBit base ctrlSign = true then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
            (2 * (Complex.I * star (φ.ofLp r) * φ.ofLp c).re)
      else if readBit base ctrlShift = true then
        (if readBit base ctrlSign = true then (0 : ℝ) else 1) * ‖φ‖ ^ 2
      else (1 / 2 : ℝ) * ‖φ‖ ^ 2 := by
  intro eS r c
  have hof_app : ∀ gs₁ gs₂ : List PhaseGateCode,
      Circuit.ofPhaseCodes W (gs₁ ++ gs₂) =
        Circuit.ofPhaseCodes W gs₁ ++ Circuit.ofPhaseCodes W gs₂ :=
    fun _ _ => List.filterMap_append
  have hG1_cl := isClassical_hamG1SetupCodes (W := W) (rBase := rBase) (cBase := cBase)
    (sBase := sBase) (by omega) (by omega) hs (by omega) (by omega) hre_im hW
  have hG5_cl : GateCode.IsClassical W
      (hamG5PostCodes q rBase sBase vRes ctrlDiag (gBase + 2) ctrlShift ctrlSign (gBase + 5)
        (gBase + 3) gBase (gBase + 1) (gBase + 6) (gBase + 7) (gBase + 8) (gBase + 9)
        (gBase + 10) ++ GateCode.swapCodes (gBase + 9)) := by
    refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr
      ⟨isClassical_eqVecCodes (by omega) (by omega) (by omega) (by omega), ?_⟩,
      GateCode.isClassical_swapCodes (by omega) (by omega)⟩
    intro g hg
    rw [rawAnsCodes_eq] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, by simp, ?_, ?_⟩ <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, forall_eq_or_imp, forall_eq] <;> omega
  -- Helper: bits of `glue eS u base` outside `S` agree with `base`, and `readS q sBase = u`.
  have hglue_off (u : Fin (2 * q) → Bool) (p : ℕ) (hp : p < sBase ∨ sBase + 2 * q ≤ p) :
      readBit (glue eS u base) p = readBit base p := by
    by_cases hpW : p < W
    · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW, glue_of_not eS u base fun i hi => by
        have := congrArg Fin.val hi; rw [blockEmb_apply_val] at this; dsimp only at this; omega]
    · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  have hglue_S (u : Fin (2 * q) → Bool) : readS q sBase (glue eS u base) = u := by
    funext b
    have hlt : sBase + b.val < W := by omega
    have hfin : (⟨sBase + b.val, hlt⟩ : Fin W) = eS b := by
      apply Fin.ext; simp only [eS, blockEmb_apply_val]; omega
    rw [readS_apply, readBit_of_lt _ hlt, hfin, glue_apply_emb]
  have hglue_R (u : Fin (2 * q) → Bool) : readS q rBase (glue eS u base) = r := by
    funext b; exact hglue_off u (rBase + b.val) (Or.inl (by omega))
  have hglue_C (u : Fin (2 * q) → Bool) : readS q cBase (glue eS u base) = c := by
    funext b; exact hglue_off u (cBase + b.val) (Or.inl (by omega))
  -- Define the `G1`-decorated state `cfg u bh bc` with `S = u`, `hTest = bh`, `coin = bc`,
  -- `offDiag = isRe || isIm`, `inRC = (u == r) || (u == c)`.
  let offBit : Bool := readBit base ctrlRe || readBit base ctrlIm
  let inRCBit (u : Fin (2 * q) → Bool) : Bool := decide (u = r) || decide (u = c)
  let cfg (u : Fin (2 * q) → Bool) (bh bc : Bool) : Fin W → Bool :=
    Function.update
      (Function.update
        (Function.update
          (Function.update (glue eS u base) ⟨gBase + 2, by omega⟩ offBit)
          ⟨gBase + 3, by omega⟩ (inRCBit u))
        ⟨gBase, by omega⟩ bh)
      ⟨gBase + 1, by omega⟩ bc
  have hcfg_read (u : Fin (2 * q) → Bool) (bh bc : Bool) (p : ℕ) :
      readBit (cfg u bh bc) p =
        if p = gBase + 1 then bc
        else if p = gBase then bh
        else if p = gBase + 3 then inRCBit u
        else if p = gBase + 2 then offBit
        else readBit (glue eS u base) p := by
    by_cases hpW : p < W
    · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW]
      dsimp only [cfg]
      by_cases h1 : p = gBase + 1
      · subst h1; simp
      · rw [ite_eq_right h1,
          Function.update_of_ne (fun h => h1 (congrArg Fin.val h))]
        by_cases h0 : p = gBase
        · subst h0; simp
        · rw [ite_eq_right h0, Function.update_of_ne (fun h => h0 (congrArg Fin.val h))]
          by_cases h3 : p = gBase + 3
          · subst h3; simp
          · rw [ite_eq_right h3, Function.update_of_ne (fun h => h3 (congrArg Fin.val h))]
            by_cases h2 : p = gBase + 2
            · subst h2; simp
            · rw [ite_eq_right h2, Function.update_of_ne (fun h => h2 (congrArg Fin.val h))]
    · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  have hcfg_S (u : Fin (2 * q) → Bool) (bh bc : Bool) : readS q sBase (cfg u bh bc) = u := by
    funext b
    rw [readS_apply, hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact congrFun (hglue_S u) b
  have hcfg_R (u : Fin (2 * q) → Bool) (bh bc : Bool) : readS q rBase (cfg u bh bc) = r := by
    funext b
    rw [readS_apply, hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact congrFun (hglue_R u) b
  have hcfg_C (u : Fin (2 * q) → Bool) (bh bc : Bool) : readS q cBase (cfg u bh bc) = c := by
    funext b
    rw [readS_apply, hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    exact congrFun (hglue_C u) b
  -- Define `V(u)` (the monomial action of `G3` when `hTest = true`)
  let phaseOf (u : Fin (2 * q) → Bool) : ℂ :=
    if readBit base ctrlIm = true then
      if u = r then -Complex.I else if u = c then Complex.I else 1
    else 1
  let permOf (u : Fin (2 * q) → Bool) : Fin (2 * q) → Bool :=
    if offBit = true then
      if u = r then c else if u = c then r else u
    else u
  have hperm_inv (u : Fin (2 * q) → Bool) : permOf (permOf u) = u := by
    dsimp only [permOf]
    by_cases ho : offBit = true
    · rw [ite_eq_left ho, ite_eq_left ho]
      have hne : r ≠ c := hne_rc ho
      by_cases hur : u = r
      · subst hur; rw [ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
      · rw [ite_eq_right hur]
        by_cases huc : u = c
        · subst huc; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right huc, ite_eq_right hur, ite_eq_right huc]
    · rw [ite_eq_right ho, ite_eq_right ho]
  have hperm_inRC (u : Fin (2 * q) → Bool) : inRCBit (permOf u) = inRCBit u := by
    dsimp only [permOf, inRCBit]
    by_cases ho : offBit = true
    · rw [ite_eq_left ho]
      by_cases hur : u = r
      · subst hur; simp
      · by_cases huc : u = c
        · subst huc; simp [hur]
        · simp [hur, huc]
    · rw [ite_eq_right ho]
  -- Evaluate stages G1 → H(hTest) → G3 → H(hTest) H(coin) on `embedState eS base φ`!
  let sv : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let Ψ : Qubits W :=
    ∑ u : Fin (2 * q) → Bool, ∑ bh : Bool, ∑ bc : Bool,
      (((1 / 2 : ℝ) : ℂ) * sv *
        (φ.ofLp u + (if bh = true then (-1 : ℂ) else 1) *
          (phaseOf (permOf u) * φ.ofLp (permOf u)))) • ket (cfg u bh bc)
  have hpreG5 :
      Circuit.eval (Circuit.ofPhaseCodes W
        ((hamG1SetupCodes q rBase cBase sBase ctrlRe ctrlIm (gBase + 2) (gBase + 3) (gBase + 6)
            (gBase + 7) (gBase + 10)).map (fun g => (false, g)) ++
          [(false, (true, gBase, []))] ++
          hamG3PhaseCodes q rBase cBase sBase ctrlIm gBase (gBase + 2) (gBase + 3) (gBase + 4)
            (gBase + 5) (gBase + 6) (gBase + 7) (gBase + 10) ++
          [(false, (true, gBase, [])), (false, (true, gBase + 1, []))]))
        (embedState eS base φ) = Ψ := by
    simp only [hof_app, Circuit.eval_append, Circuit.ofPhaseCodes_map]
    rw [embedState_eq_sum, map_sum, map_sum, map_sum, map_sum]
    have hsv2 : sv * sv = ((1 / 2 : ℝ) : ℂ) := by
      simp only [sv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hsplitH : Circuit.ofPhaseCodes W
        [(false, (true, gBase, [])), (false, (true, gBase + 1, []))] =
        Circuit.ofPhaseCodes W [(false, (true, gBase, []))] ++
        Circuit.ofPhaseCodes W [(false, (true, gBase + 1, []))] :=
      List.filterMap_append (l := [_]) (l' := [_])
    have hterm (u : Fin (2 * q) → Bool) :
        Circuit.eval (Circuit.ofPhaseCodes W
          [(false, (true, gBase, [])), (false, (true, gBase + 1, []))])
          (Circuit.eval (Circuit.ofPhaseCodes W
            (hamG3PhaseCodes q rBase cBase sBase ctrlIm gBase (gBase + 2) (gBase + 3) (gBase + 4)
              (gBase + 5) (gBase + 6) (gBase + 7) (gBase + 10)))
            (Circuit.eval (Circuit.ofPhaseCodes W [(false, (true, gBase, []))])
              (Circuit.eval (Circuit.ofCodes W
                (hamG1SetupCodes q rBase cBase sBase ctrlRe ctrlIm (gBase + 2) (gBase + 3)
                  (gBase + 6) (gBase + 7) (gBase + 10)))
                (φ.ofLp u • ket (glue eS u base))))) =
        ∑ bh : Bool, ∑ bc : Bool,
          (((1 / 2 : ℝ) : ℂ) * sv * φ.ofLp u) • ket (cfg u bh bc) +
        ∑ bh : Bool, ∑ bc : Bool,
          (((1 / 2 : ℝ) : ℂ) * sv *
            ((if bh = true then (-1 : ℂ) else 1) * (phaseOf u * φ.ofLp u))) •
            ket (cfg (permOf u) bh bc) := by
      have hG1_u : GateCode.classicalRun
          (hamG1SetupCodes q rBase cBase sBase ctrlRe ctrlIm (gBase + 2) (gBase + 3) (gBase + 6)
            (gBase + 7) (gBase + 10)) (glue eS u base) = cfg u false false := by
        refine funext_readBit fun p => ?_
        rw [readBit_classicalRun_hamG1 hr hc hs hre him hre_im hW _
            (fun k hk => by rw [hglue_off u k (Or.inr (by omega)), hbase0 k hk]) p,
          hcfg_read, hglue_S, hglue_R, hglue_C,
          hglue_off u ctrlRe (Or.inl hre), hglue_off u ctrlIm (Or.inl him)]
        by_cases hp1 : p = gBase + 1
        · subst p
          rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
            hglue_off u (gBase + 1) (Or.inr (by omega)), hbase0 (gBase + 1) (by omega)]
        · rw [ite_eq_right hp1]
          by_cases hp0 : p = gBase
          · subst p
            rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega),
              hglue_off u gBase (Or.inr (by omega)), hbase0 gBase (by omega)]
          · rw [ite_eq_right hp0]
            by_cases hp2 : p = gBase + 2
            · subst p; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
            · rw [ite_eq_right hp2, ite_eq_right hp2]
      have hupd_bh (u' : Fin (2 * q) → Bool) (bh0 bh : Bool) :
          Function.update (cfg u' bh0 false) ⟨gBase, by omega⟩ bh = cfg u' bh false := by
        refine funext_readBit fun p => ?_
        by_cases hp : p = gBase
        · subst p; rw [readBit_of_lt _ (by omega), Function.update_self, hcfg_read,
            ite_eq_right (by omega), ite_eq_left rfl]
        · by_cases hpW : p < W
          · rw [readBit_of_lt _ hpW, Function.update_of_ne (fun h => hp (congrArg Fin.val h)),
              ← readBit_fin (cfg u' bh0 false) ⟨p, hpW⟩, hcfg_read, hcfg_read,
              ite_eq_right hp, ite_eq_right hp]
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
      have hupd_bc (u' : Fin (2 * q) → Bool) (bh bc : Bool) :
          Function.update (cfg u' bh false) ⟨gBase + 1, by omega⟩ bc = cfg u' bh bc := by
        refine funext_readBit fun p => ?_
        by_cases hp : p = gBase + 1
        · subst p; rw [readBit_of_lt _ (by omega), Function.update_self, hcfg_read,
            ite_eq_left rfl]
        · by_cases hpW : p < W
          · rw [readBit_of_lt _ hpW, Function.update_of_ne (fun h => hp (congrArg Fin.val h)),
              ← readBit_fin (cfg u' bh false) ⟨p, hpW⟩, hcfg_read, hcfg_read,
              ite_eq_right hp, ite_eq_right hp]
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
      have hcfg_g0 : cfg u false false ⟨gBase, by omega⟩ = false := by
        rw [← readBit_fin (cfg u false false) ⟨gBase, by omega⟩]; dsimp only
        rw [hcfg_read, ite_eq_right (by omega), ite_eq_left rfl]
      have hcfg_g1 (u' : Fin (2 * q) → Bool) (bh : Bool) :
          cfg u' bh false ⟨gBase + 1, by omega⟩ = false := by
        rw [← readBit_fin (cfg u' bh false) ⟨gBase + 1, by omega⟩]; dsimp only
        rw [hcfg_read, ite_eq_left rfl]
      have hG3_0 : Circuit.eval (Circuit.ofPhaseCodes W
          (hamG3PhaseCodes q rBase cBase sBase ctrlIm gBase (gBase + 2) (gBase + 3) (gBase + 4)
            (gBase + 5) (gBase + 6) (gBase + 7) (gBase + 10))) (ket (cfg u false false)) =
          ket (cfg u false false) := by
        have h := eval_hamG3PhaseCodes_ket hr hc hs him hW (cfg u false false)
          (by rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
                hcfg_S, hcfg_R, hcfg_C])
          (fun himt => by
            rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), hglue_off u ctrlIm (Or.inl him)]
              at himt
            rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left rfl]
            simp [offBit, himt])
          (fun hofft => by
            rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left rfl] at hofft
            rw [hcfg_R, hcfg_C]; exact hne_rc hofft)
          (fun p hp => by
            rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega),
              hglue_off u p (Or.inr (by omega)), hbase0 p (by omega)])
        have hg0 : readBit (cfg u false false) gBase = false := by
          rw [hcfg_read, ite_eq_right (by omega), ite_eq_left rfl]
        rw [h]
        simp only [hg0, Bool.false_eq_true, false_and, ↓reduceIte, one_smul]
        congr 1; refine funext_readBit fun p => ?_
        by_cases hpS : sBase ≤ p ∧ p < sBase + 2 * q
        · have hlt : p < W := by omega
          have hfin : (⟨p, hlt⟩ : Fin W) = eS ⟨p - sBase, by omega⟩ := by
            apply Fin.ext; simp only [eS, blockEmb_apply_val]; omega
          rw [readBit_of_lt _ hlt, hfin, glue_apply_emb, readS_apply,
            show sBase + (p - sBase) = p by omega]
        · by_cases hpW : p < W
          · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW, glue_of_not eS _ _ fun i hi => by
              have := congrArg Fin.val hi; rw [blockEmb_apply_val] at this; dsimp only at this
              omega]
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
      have hG3_1 : Circuit.eval (Circuit.ofPhaseCodes W
          (hamG3PhaseCodes q rBase cBase sBase ctrlIm gBase (gBase + 2) (gBase + 3) (gBase + 4)
            (gBase + 5) (gBase + 6) (gBase + 7) (gBase + 10))) (ket (cfg u true false)) =
          phaseOf u • ket (cfg (permOf u) true false) := by
        have h := eval_hamG3PhaseCodes_ket hr hc hs him hW (cfg u true false)
          (by rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
                hcfg_S, hcfg_R, hcfg_C])
          (fun himt => by
            rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), hglue_off u ctrlIm (Or.inl him)]
              at himt
            rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left rfl]
            simp [offBit, himt])
          (fun hofft => by
            rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left rfl] at hofft
            rw [hcfg_R, hcfg_C]; exact hne_rc hofft)
          (fun p hp => by
            rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega),
              hglue_off u p (Or.inr (by omega)), hbase0 p (by omega)])
        have hg1 : readBit (cfg u true false) gBase = true := by
          rw [hcfg_read, ite_eq_right (by omega), ite_eq_left rfl]
        have hg2 : readBit (cfg u true false) (gBase + 2) = offBit := by
          rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left rfl]
        have hgim : readBit (cfg u true false) ctrlIm = readBit base ctrlIm := by
          rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), hglue_off u ctrlIm (Or.inl him)]
        rw [h]
        simp only [hg1, hg2, hgim, hcfg_S, hcfg_R, hcfg_C, true_and]
        congr 2
        refine funext_readBit fun p => ?_
        by_cases hpS : sBase ≤ p ∧ p < sBase + 2 * q
        · have hlt : p < W := by omega
          have hfin : (⟨p, hlt⟩ : Fin W) = eS ⟨p - sBase, by omega⟩ := by
            apply Fin.ext; simp only [eS, blockEmb_apply_val]; omega
          conv_lhs => rw [readBit_of_lt _ hlt, hfin, glue_apply_emb]
          conv_rhs =>
            rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), readBit_of_lt _ hlt, hfin,
              glue_apply_emb]
        · by_cases hpW : p < W
          · conv_lhs =>
              rw [readBit_of_lt _ hpW, glue_of_not eS _ _ fun i hi => by
                have := congrArg Fin.val hi; rw [blockEmb_apply_val] at this; dsimp only at this
                omega, ← readBit_fin (cfg u true false) ⟨p, hpW⟩]
            rw [hcfg_read, hcfg_read, hperm_inRC]
            by_cases hp1 : p = gBase + 1
            · simp [hp1]
            · rw [ite_eq_right hp1, ite_eq_right hp1]
              by_cases hp0 : p = gBase
              · simp [hp0]
              · rw [ite_eq_right hp0, ite_eq_right hp0]
                by_cases hp3 : p = gBase + 3
                · simp [hp3]
                · rw [ite_eq_right hp3, ite_eq_right hp3]
                  by_cases hp2 : p = gBase + 2
                  · simp [hp2]
                  · rw [ite_eq_right hp2, ite_eq_right hp2,
                      hglue_off u p (by omega), hglue_off (permOf u) p (by omega)]
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
      have hH2 (u' : Fin (2 * q) → Bool) (bh0 : Bool) :
          Circuit.eval (Circuit.ofPhaseCodes W
            [(false, (true, gBase, [])), (false, (true, gBase + 1, []))])
            (ket (cfg u' bh0 false)) =
          ∑ bh : Bool, ∑ bc : Bool,
            ((if bh0 = true ∧ bh = true then (-1 : ℂ) else 1) * (sv * sv)) •
              ket (cfg u' bh bc) := by
        rw [hsplitH, Circuit.eval_append, eval_singleHadamard_ket_general ⟨gBase, by omega⟩,
          hupd_bh, hupd_bh, map_add, map_smul, map_smul,
          eval_singleHadamard_ket ⟨gBase + 1, by omega⟩ _ (hcfg_g1 u' false),
          eval_singleHadamard_ket ⟨gBase + 1, by omega⟩ _ (hcfg_g1 u' true),
          hupd_bc, hupd_bc, hupd_bc, hupd_bc]
        have hbh0 : cfg u' bh0 false ⟨gBase, by omega⟩ = bh0 := by
          rw [← readBit_fin (cfg u' bh0 false) ⟨gBase, by omega⟩]; dsimp only
          rw [hcfg_read, ite_eq_right (by omega), ite_eq_left rfl]
        rw [hbh0, Fintype.sum_bool]
        simp only [Fintype.sum_bool, smul_add, smul_smul]
        cases bh0 <;> simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte, one_mul,
          neg_mul, mul_comm sv] <;> abel
      rw [map_smul, map_smul, map_smul, map_smul, Circuit.eval_ofCodes_ket hG1_cl, hG1_u,
        eval_singleHadamard_ket ⟨gBase, by omega⟩ _ hcfg_g0, hupd_bh, hupd_bh,
        map_add, map_smul, map_smul, hG3_0, hG3_1, map_add, map_smul, map_smul, map_smul,
        hH2 u false, hH2 (permOf u) true, smul_add, Finset.smul_sum, Finset.smul_sum,
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun bh _ => ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun bc _ => ?_
        rw [smul_smul, smul_smul, hsv2]
        congr 1; simp only [Bool.false_eq_true, false_and, ↓reduceIte, one_mul]; ring
      · refine Finset.sum_congr rfl fun bh _ => ?_
        rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun bc _ => ?_
        rw [smul_smul, smul_smul, smul_smul, hsv2]
        congr 1; simp only [true_and]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    let τ : Equiv.Perm (Fin (2 * q) → Bool) :=
      { toFun := permOf, invFun := permOf, left_inv := hperm_inv, right_inv := hperm_inv }
    rw [← Fintype.sum_equiv τ
      (fun u => ∑ bh : Bool, ∑ bc : Bool,
        (((1 / 2 : ℝ) : ℂ) * sv *
          ((if bh = true then (-1 : ℂ) else 1) * (phaseOf (permOf u) * φ.ofLp (permOf u)))) •
          ket (cfg u bh bc))
      (fun u => ∑ bh : Bool, ∑ bc : Bool,
        (((1 / 2 : ℝ) : ℂ) * sv *
          ((if bh = true then (-1 : ℂ) else 1) * (phaseOf u * φ.ofLp u))) •
          ket (cfg (permOf u) bh bc))
      (fun u => by simp [τ, hperm_inv])]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bh _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun bc _ => ?_
    rw [← add_smul]; congr 1; ring
  -- Evaluate stage G5 + wire-0 swap on `Ψ`!
  rw [hamGadgetCodes_eq]
  simp only [hof_app, Circuit.eval_append, Circuit.ofPhaseCodes_map]
  rw [show Circuit.eval (Circuit.ofPhaseCodes W
        [(false, (true, gBase, [])), (false, (true, gBase + 1, []))])
        (Circuit.eval (Circuit.ofPhaseCodes W
          (hamG3PhaseCodes q rBase cBase sBase ctrlIm gBase (gBase + 2) (gBase + 3) (gBase + 4)
            (gBase + 5) (gBase + 6) (gBase + 7) (gBase + 10)))
          (Circuit.eval (Circuit.ofPhaseCodes W [(false, (true, gBase, []))])
            (Circuit.eval (Circuit.ofCodes W
              (hamG1SetupCodes q rBase cBase sBase ctrlRe ctrlIm (gBase + 2) (gBase + 3)
                (gBase + 6) (gBase + 7) (gBase + 10)))
              (embedState eS base φ)))) = Ψ by
      simpa only [hof_app, Circuit.eval_append, Circuit.ofPhaseCodes_map] using hpreG5]
  let postGs := hamG5PostCodes q rBase sBase vRes ctrlDiag (gBase + 2) ctrlShift ctrlSign
    (gBase + 5) (gBase + 3) gBase (gBase + 1) (gBase + 6) (gBase + 7) (gBase + 8) (gBase + 9)
    (gBase + 10) ++ GateCode.swapCodes (gBase + 9)
  let σ : Equiv.Perm (Fin W → Bool) :=
    { toFun := GateCode.classicalRun postGs
      invFun := GateCode.classicalUnrun postGs
      left_inv := GateCode.classicalUnrun_classicalRun hG5_cl
      right_inv := GateCode.classicalRun_classicalUnrun hG5_cl }
  have hacc_cfg (u : Fin (2 * q) → Bool) (bh bc : Bool) :
      σ (cfg u bh bc) ∈ accepting W ↔
        (readBit base vRes &&
          if readBit base ctrlDiag then
            if decide (u = r) then !readBit base ctrlSign else bc
          else if offBit then
            if inRCBit u then (bh == readBit base ctrlSign) else bc
          else if readBit base ctrlShift then
            !readBit base ctrlSign
          else bc) = true := by
    rw [mem_accepting (by omega), ← readBit_fin (σ (cfg u bh bc)) ⟨0, by omega⟩]
    change readBit (GateCode.classicalRun postGs (cfg u bh bc)) 0 = true ↔ _
    dsimp only [postGs]
    rw [hamG5PostCodes_eq, GateCode.classicalRun_append,
      GateCode.readBit_classicalRun_swapCodes (by omega) (by omega), GateCode.classicalRun_append]
    set X1 := GateCode.classicalRun
      (eqVecCodes (2 * q) sBase rBase (gBase + 10) (gBase + 5)) (cfg u bh bc)
    have hX1 (k : ℕ) : readBit X1 k =
        if k = gBase + 5 then decide (u = r) else readBit (cfg u bh bc) k := by
      have hall : ((List.range (2 * q)).all fun i =>
          readBit (cfg u bh bc) (sBase + i) == readBit (cfg u bh bc) (rBase + i)) =
          decide (u = r) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, funext_iff]
        constructor
        · intro h b
          have := h b.val b.isLt
          have h1 := congrFun (hcfg_S u bh bc) b
          have h2 := congrFun (hcfg_R u bh bc) b
          rw [readS_apply] at h1 h2
          rw [← h1, ← h2]
          exact this
        · intro h i hi
          have h1 := congrFun (hcfg_S u bh bc) ⟨i, hi⟩
          have h2 := congrFun (hcfg_R u bh bc) ⟨i, hi⟩
          rw [readS_apply] at h1 h2; rw [h1, h2, h]
      have := readBit_classicalRun_eqVecCodes (W := W) (m := 2 * q) (aBase := sBase)
        (bBase := rBase) (workBase := gBase + 10) (tgt := gBase + 5) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (cfg u bh bc)
        (fun p hp => by
          rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega),
            hglue_off u p (Or.inr (by omega)), hbase0 p (by omega)]) k
      have hcfg5 : readBit (cfg u bh bc) (gBase + 5) = false := by
        rw [hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), hglue_off u (gBase + 5) (Or.inr (by omega)),
          hbase0 (gBase + 5) (by omega)]
      rw [this, hall, hcfg5, Bool.false_xor]
    have hX1_base (p : ℕ) (hp : p < sBase) : readBit X1 p = readBit base p := by
      rw [hX1, ite_eq_right (by omega), hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), hglue_off u p (Or.inl hp)]
    have hX1_raw := readBit_classicalRun_rawAnsCodes (W := W)
      (vRes := vRes) (isDiag := ctrlDiag) (offDiag := gBase + 2) (isShift := ctrlShift)
      (signNeg := ctrlSign) (eqR := gBase + 5) (inRC := gBase + 3) (hTest := gBase)
      (coin := gBase + 1) (t0 := gBase + 6) (t1 := gBase + 7) (t2 := gBase + 8)
      (ansWire := gBase + 9)
      (fun p hp => by clear * - hs hv hd hsh hsg hW hp
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl | rfl <;> omega)
      (fun p hp => by clear * - hs hv hd hsh hsg hW hp
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl <;> omega)
      (fun p hp => by clear * - hs hv hd hsh hsg hW hp
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl <;> omega)
      (fun p hp => by clear * - hs hv hd hsh hsg hW hp
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl <;> omega)
      (fun p hp => by clear * - hs hv hd hsh hsg hW hp
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl <;> omega)
      X1
      (by rw [hX1, ite_eq_right (by omega), hcfg_read, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            hglue_off u _ (Or.inr (by omega)), hbase0 _ (by omega)])
      (by rw [hX1, ite_eq_right (by omega), hcfg_read, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            hglue_off u _ (Or.inr (by omega)), hbase0 _ (by omega)])
      (by rw [hX1, ite_eq_right (by omega), hcfg_read, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            hglue_off u _ (Or.inr (by omega)), hbase0 _ (by omega)])
      (by rw [hX1, ite_eq_right (by omega), hcfg_read, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            hglue_off u _ (Or.inr (by omega)), hbase0 _ (by omega)])
      (by rw [hX1_base ctrlDiag hd, hX1_base ctrlShift hsh, hX1 (gBase + 2),
            ite_eq_right (by omega), hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left rfl]; exact hdisj)
    have hX1_5 : readBit X1 (gBase + 5) = decide (u = r) := by rw [hX1, ite_eq_left rfl]
    have hX1_2 : readBit X1 (gBase + 2) = offBit := by
      rw [hX1, ite_eq_right (by omega), hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]
    have hX1_3 : readBit X1 (gBase + 3) = inRCBit u := by
      rw [hX1, ite_eq_right (by omega), hcfg_read, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl]
    have hX1_g : readBit X1 gBase = bh := by
      rw [hX1, ite_eq_right (by omega), hcfg_read, ite_eq_right (by omega), ite_eq_left rfl]
    have hX1_g1 : readBit X1 (gBase + 1) = bc := by
      rw [hX1, ite_eq_right (by omega), hcfg_read, ite_eq_left rfl]
    rw [hX1_raw, hX1_base vRes hv, hX1_base ctrlDiag hd, hX1_base ctrlShift hsh,
      hX1_base ctrlSign hsg, hX1_5, hX1_2, hX1_3, hX1_g, hX1_g1]
  -- `cfg` is injective in `(u, bh, bc)`!
  have hcfg_inj : Function.Injective (fun t : (Fin (2 * q) → Bool) × Bool × Bool =>
      cfg t.1 t.2.1 t.2.2) := by
    rintro ⟨u₁, bh₁, bc₁⟩ ⟨u₂, bh₂, bc₂⟩ h
    dsimp only at h
    have hu : u₁ = u₂ := by rw [← hcfg_S u₁ bh₁ bc₁, h, hcfg_S u₂ bh₂ bc₂]
    have hbh : bh₁ = bh₂ := by
      have := congrArg (fun Z => readBit Z gBase) h
      simpa [hcfg_read] using this
    have hbc : bc₁ = bc₂ := by
      have := congrArg (fun Z => readBit Z (gBase + 1)) h
      simpa [hcfg_read] using this
    rw [hu, hbh, hbc]
  -- Compute `measureProb` as sum over `(u, bh, bc)` of `‖amp‖²`!
  let amp (u : Fin (2 * q) → Bool) (bh : Bool) : ℂ :=
    ((1 / 2 : ℝ) : ℂ) * sv *
      (φ.ofLp u + (if bh = true then (-1 : ℂ) else 1) *
        (phaseOf (permOf u) * φ.ofLp (permOf u)))
  have hΨ_eval : measureProb (Circuit.eval (Circuit.ofCodes W postGs) Ψ) (accepting W) =
      ∑ u : Fin (2 * q) → Bool, ∑ bh : Bool, ∑ bc : Bool,
        if σ (cfg u bh bc) ∈ accepting W then ‖amp u bh‖ ^ 2 else 0 := by
    have hG5_cl' : GateCode.IsClassical W postGs := hG5_cl
    have hev : Circuit.eval (Circuit.ofCodes W postGs) Ψ =
        ∑ u : Fin (2 * q) → Bool, ∑ bh : Bool, ∑ bc : Bool,
          amp u bh • ket (σ (cfg u bh bc)) := by
      dsimp only [Ψ]
      simp_rw [map_sum, map_smul, Circuit.eval_ofCodes_ket hG5_cl']
      rfl
    let eOut : ((Fin (2 * q) → Bool) × Bool × Bool) ↪ (Fin W → Bool) :=
      ⟨fun t => σ (cfg t.1 t.2.1 t.2.2), σ.injective.comp hcfg_inj⟩
    have hev_ofLp (Y : Fin W → Bool) :
        (Circuit.eval (Circuit.ofCodes W postGs) Ψ).ofLp Y =
          ∑ t : (Fin (2 * q) → Bool) × Bool × Bool,
            if Y = eOut t then amp t.1 t.2.1 else 0 := by
      rw [hev]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun bh _ =>
        Finset.sum_congr rfl fun bc _ => ?_
      dsimp only [eOut, Function.Embedding.coeFn_mk]
      split_ifs <;> simp
    change ∑ Y ∈ accepting W, ‖(Circuit.eval (Circuit.ofCodes W postGs) Ψ).ofLp Y‖ ^ 2 = _
    have hacc_sum :
        (∑ Y ∈ accepting W, ‖(Circuit.eval (Circuit.ofCodes W postGs) Ψ).ofLp Y‖ ^ 2) =
        ∑ Y : Fin W → Bool,
          if Y ∈ accepting W then ‖(Circuit.eval (Circuit.ofCodes W postGs) Ψ).ofLp Y‖ ^ 2
          else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hacc_sum]
    have hsub :
        (∑ Y : Fin W → Bool,
          if Y ∈ accepting W then ‖(Circuit.eval (Circuit.ofCodes W postGs) Ψ).ofLp Y‖ ^ 2
          else 0) =
        ∑ Y ∈ Finset.univ.map eOut,
          if Y ∈ accepting W then ‖(Circuit.eval (Circuit.ofCodes W postGs) Ψ).ofLp Y‖ ^ 2
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun Y _ hY => ?_
      have h0 : (Circuit.eval (Circuit.ofCodes W postGs) Ψ).ofLp Y = 0 := by
        rw [hev_ofLp]
        refine Finset.sum_eq_zero fun t _ => ite_eq_right fun heq => hY ?_
        exact Finset.mem_map.mpr ⟨t, Finset.mem_univ _, heq.symm⟩
      simp [h0]
    rw [hsub, Finset.sum_map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun bh _ => Finset.sum_congr rfl fun bc _ => ?_
    have hval : (Circuit.eval (Circuit.ofCodes W postGs) Ψ).ofLp (eOut (u, bh, bc)) = amp u bh := by
      rw [hev_ofLp, Finset.sum_eq_single (u, bh, bc)]
      · simp
      · intro t _ ht; exact ite_eq_right fun h => ht (eOut.injective h).symm
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hval]
    rfl
  rw [hΨ_eval]
  simp_rw [hacc_cfg]
  have h18 : ‖((1 / 2 : ℝ) : ℂ) * sv‖ ^ 2 = (1 / 8 : ℝ) := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hsv_sq : ‖sv‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsv_sq]; norm_num
  have hamp_sq (u : Fin (2 * q) → Bool) (bh : Bool) :
      ‖amp u bh‖ ^ 2 = (1 / 8 : ℝ) *
        ‖φ.ofLp u + (if bh = true then (-1 : ℂ) else 1) *
          (phaseOf (permOf u) * φ.ofLp (permOf u))‖ ^ 2 := by
    dsimp only [amp]; rw [norm_mul, mul_pow, h18]
  have hsum_bh (u : Fin (2 * q) → Bool) :
      ∑ bh : Bool, ‖amp u bh‖ ^ 2 =
        (1 / 4 : ℝ) * (‖φ.ofLp u‖ ^ 2 + ‖φ.ofLp (permOf u)‖ ^ 2) := by
    rw [Fintype.sum_bool, hamp_sq, hamp_sq]
    have hph : ‖phaseOf (permOf u)‖ = 1 := by
      dsimp only [phaseOf]; split_ifs <;> simp
    have hpar (x y : ℂ) : ‖x + y‖ ^ 2 + ‖x + (-1 : ℂ) * y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      rw [neg_one_mul, ← sub_eq_add_neg, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
      ring
    simp only [↓reduceIte, Bool.false_eq_true, one_mul]
    have := hpar (φ.ofLp u) (phaseOf (permOf u) * φ.ofLp (permOf u))
    rw [norm_mul, hph, one_mul] at this
    linarith
  have hsum_all : (∑ u : Fin (2 * q) → Bool, ∑ bh : Bool, ‖amp u bh‖ ^ 2) =
      (1 / 2 : ℝ) * ‖φ‖ ^ 2 := by
    simp_rw [hsum_bh, ← Finset.mul_sum, Finset.sum_add_distrib]
    let τ : Equiv.Perm (Fin (2 * q) → Bool) :=
      { toFun := permOf, invFun := permOf, left_inv := hperm_inv, right_inv := hperm_inv }
    rw [Fintype.sum_equiv τ (fun u => ‖φ.ofLp (permOf u)‖ ^ 2) (fun u => ‖φ.ofLp u‖ ^ 2)
        (fun _ => rfl),
      ← EuclideanSpace.norm_sq_eq]
    ring
  have hamp_id (u : Fin (2 * q) → Bool) (hfix : permOf u = u) (hph1 : phaseOf u = 1) :
      ‖amp u false‖ ^ 2 = (1 / 2 : ℝ) * ‖φ.ofLp u‖ ^ 2 ∧ ‖amp u true‖ ^ 2 = 0 := by
    rw [hamp_sq, hamp_sq, hfix, hph1]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
    constructor
    · rw [show φ.ofLp u + φ.ofLp u = (2 : ℂ) * φ.ofLp u by ring, norm_mul, mul_pow]
      norm_num; ring
    · simp
  -- Case split on `vRes`, `ctrlDiag`, `ctrlRe`, `ctrlIm`, `ctrlShift`!
  by_cases hv0 : readBit base vRes = false
  · simp [hv0]
  · have hv1 : readBit base vRes = true := Bool.eq_true_of_not_eq_false hv0
    rw [ite_eq_right hv0]; simp only [hv1, Bool.true_and]
    by_cases hD : readBit base ctrlDiag = true
    · rw [ite_eq_left hD]
      have hoff0 : offBit = false := Bool.eq_false_iff.mpr fun h => hdisj.1 ⟨hD, h⟩
      have him0 : readBit base ctrlIm = false := by
        cases him : readBit base ctrlIm
        · rfl
        · exact absurd (by simp [offBit, him] : offBit = true) (by rw [hoff0]; decide)
      have hfix (u : Fin (2 * q) → Bool) : permOf u = u := by simp [permOf, hoff0]
      have hph1 (u : Fin (2 * q) → Bool) : phaseOf u = 1 := by simp [phaseOf, him0]
      simp only [hD, ↓reduceIte]
      have hterm_u (u : Fin (2 * q) → Bool) :
          (∑ bh : Bool, ∑ bc : Bool,
            if (if decide (u = r) = true then !readBit base ctrlSign else bc) = true then
              ‖amp u bh‖ ^ 2 else 0) =
          (1 / 2 : ℝ) * ‖φ.ofLp u‖ ^ 2 +
            if u = r then
              (if readBit base ctrlSign = true then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) * ‖φ.ofLp u‖ ^ 2
            else 0 := by
        obtain ⟨hf, ht⟩ := hamp_id u (hfix u) (hph1 u)
        by_cases hur : u = r
        · subst hur
          rw [ite_eq_left rfl]
          cases readBit base ctrlSign
          · simp [hf, ht]; ring
          · simp
        · rw [ite_eq_right hur]
          simp [hur, hf, ht]
      simp_rw [hterm_u, Finset.sum_add_distrib, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_ite_eq' Finset.univ r]; simp
    · have hDf : readBit base ctrlDiag = false := Bool.eq_false_iff.mpr hD
      rw [ite_eq_right hD]; simp only [hDf, Bool.false_eq_true, ↓reduceIte]
      by_cases hO : offBit = true
      · simp only [hO, ↓reduceIte]
        have hne : r ≠ c := hne_rc hO
        have hterm_out (u : Fin (2 * q) → Bool) (hout : u ≠ r ∧ u ≠ c) :
            (∑ bh : Bool, ∑ bc : Bool,
              if (if inRCBit u = true then bh == readBit base ctrlSign else bc) = true then
                ‖amp u bh‖ ^ 2 else 0) =
            (1 / 2 : ℝ) * ‖φ.ofLp u‖ ^ 2 := by
          have hin0 : inRCBit u = false := by simp [inRCBit, hout.1, hout.2]
          have hfix : permOf u = u := by simp [permOf, hout.1, hout.2]
          have hph : phaseOf u = 1 := by simp [phaseOf, hout.1, hout.2]
          obtain ⟨hf, ht⟩ := hamp_id u hfix hph
          simp [hin0, hf, ht]
        have hsum_rc : ∀ (w : ℂ) (hw : ‖w‖ = 1) (hph_c : phaseOf c = w)
            (hph_r : phaseOf r = star w),
            (∑ u : Fin (2 * q) → Bool, ∑ bh : Bool, ∑ bc : Bool,
              if (if inRCBit u = true then bh == readBit base ctrlSign else bc) = true then
                ‖amp u bh‖ ^ 2 else 0) =
            (1 / 2 : ℝ) * ‖φ‖ ^ 2 +
              (if readBit base ctrlSign = true then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) *
                (2 * (w * star (φ.ofLp r) * φ.ofLp c).re) := by
          intro w hw hph_c hph_r
          have hterm_all (u : Fin (2 * q) → Bool) :
              (∑ bh : Bool, ∑ bc : Bool,
                if (if inRCBit u = true then bh == readBit base ctrlSign else bc) = true then
                  ‖amp u bh‖ ^ 2 else 0) =
              (1 / 2 : ℝ) * ‖φ.ofLp u‖ ^ 2 +
                if u = r then
                  (2 * ‖amp r (readBit base ctrlSign)‖ ^ 2 - (1 / 2 : ℝ) * ‖φ.ofLp r‖ ^ 2)
                else if u = c then
                  (2 * ‖amp c (readBit base ctrlSign)‖ ^ 2 - (1 / 2 : ℝ) * ‖φ.ofLp c‖ ^ 2)
                else 0 := by
            by_cases hur : u = r
            · subst hur
              have hin1 : inRCBit r = true := by simp [inRCBit]
              rw [ite_eq_left rfl]
              cases readBit base ctrlSign <;> simp [hin1]
            · by_cases huc : u = c
              · subst huc
                have hin1 : inRCBit c = true := by simp [inRCBit]
                rw [ite_eq_right hur, ite_eq_left rfl]
                cases readBit base ctrlSign <;> simp [hin1]
              · rw [ite_eq_right hur, ite_eq_right huc, add_zero]
                exact hterm_out u ⟨hur, huc⟩
          simp_rw [hterm_all, Finset.sum_add_distrib, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
          congr 1
          have h2pts : (∑ u : Fin (2 * q) → Bool,
              if u = r then (2 * ‖amp r (readBit base ctrlSign)‖ ^ 2 - (1 / 2 : ℝ) * ‖φ.ofLp r‖ ^ 2)
              else if u = c then
                (2 * ‖amp c (readBit base ctrlSign)‖ ^ 2 - (1 / 2 : ℝ) * ‖φ.ofLp c‖ ^ 2)
              else 0) =
            2 * ‖amp r (readBit base ctrlSign)‖ ^ 2 + 2 * ‖amp c (readBit base ctrlSign)‖ ^ 2 -
              (1 / 2 : ℝ) * (‖φ.ofLp r‖ ^ 2 + ‖φ.ofLp c‖ ^ 2) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c⟩),
              Finset.sum_eq_zero fun u hu => by
                have h1 := Finset.mem_erase.mp hu
                have h2 := Finset.mem_erase.mp h1.2
                simp [h1.1, h2.1]]
            simp [hne.symm]; ring
          rw [h2pts, hamp_sq, hamp_sq]
          have hpr : permOf r = c := by simp [permOf, hO]
          have hpc : permOf c = r := by simp [permOf, hO, hne.symm]
          rw [hpr, hpc, hph_c, hph_r]
          have hre_id (x y : ℂ) :
              (inner ℂ x (w * y)).re + (inner ℂ y (star w * x)).re = 2 * (w * star x * y).re := by
            simp only [RCLike.inner_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
              Complex.conj_im, RCLike.star_def]
            ring
          cases readBit base ctrlSign
          · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
            rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), norm_mul, norm_mul, hw, norm_star,
              hw, one_mul, one_mul]
            have := hre_id (φ.ofLp r) (φ.ofLp c)
            simp only [RCLike.re_to_complex] at *
            linarith
          · simp only [↓reduceIte, neg_one_mul, ← sub_eq_add_neg]
            rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_mul, norm_mul, hw, norm_star,
              hw, one_mul, one_mul]
            have := hre_id (φ.ofLp r) (φ.ofLp c)
            simp only [RCLike.re_to_complex] at *
            linarith
        by_cases hRe : readBit base ctrlRe = true
        · rw [ite_eq_left hRe]
          by_cases hIm : readBit base ctrlIm = true
          · exact (hdisj_re_im ⟨hRe, hIm⟩).elim
          · have hImf : readBit base ctrlIm = false := Bool.eq_false_iff.mpr hIm
            simpa only [one_mul] using hsum_rc 1 (by simp) (by simp [phaseOf, hImf])
              (by simp [phaseOf, hImf])
        · rw [ite_eq_right hRe]
          have hIm : readBit base ctrlIm = true := by
            cases h : readBit base ctrlIm
            · exfalso; have hRef := Bool.eq_false_iff.mpr hRe
              simp [offBit, hRef, h] at hO
            · rfl
          rw [ite_eq_left hIm]
          exact hsum_rc Complex.I (by simp)
            (by simp [phaseOf, hIm, hne.symm]) (by simp [phaseOf, hIm])
      · have hoff0 : offBit = false := Bool.eq_false_iff.mpr hO
        have hRe0 : readBit base ctrlRe = false := by
          cases h : readBit base ctrlRe <;> simp [offBit, h] at hoff0 ⊢
        have hIm0 : readBit base ctrlIm = false := by
          cases h : readBit base ctrlIm <;> simp [offBit, h] at hoff0 ⊢
        rw [ite_eq_right (by rw [hRe0]; decide), ite_eq_right (by rw [hIm0]; decide)]
        simp only [hoff0, Bool.false_eq_true, ↓reduceIte]
        have hfix (u : Fin (2 * q) → Bool) : permOf u = u := by simp [permOf, hoff0]
        have hph1 (u : Fin (2 * q) → Bool) : phaseOf u = 1 := by simp [phaseOf, hIm0]
        by_cases hSh : readBit base ctrlShift = true
        · rw [ite_eq_left hSh]; simp only [hSh, ↓reduceIte]
          have hterm_u (u : Fin (2 * q) → Bool) :
              (∑ bh : Bool, ∑ bc : Bool,
                if (!readBit base ctrlSign) = true then ‖amp u bh‖ ^ 2 else 0) =
              (if readBit base ctrlSign = true then (0 : ℝ) else 1) * ‖φ.ofLp u‖ ^ 2 := by
            obtain ⟨hf, ht⟩ := hamp_id u (hfix u) (hph1 u)
            cases readBit base ctrlSign
            · simp [hf, ht]
            · simp
          simp_rw [hterm_u, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
        · have hShf : readBit base ctrlShift = false := Bool.eq_false_iff.mpr hSh
          rw [ite_eq_right hSh]; simp only [hShf, Bool.false_eq_true, ↓reduceIte]
          have hterm_u (u : Fin (2 * q) → Bool) :
              (∑ bh : Bool, ∑ bc : Bool, if bc = true then ‖amp u bh‖ ^ 2 else 0) =
              (1 / 2 : ℝ) * ‖φ.ofLp u‖ ^ 2 := by
            obtain ⟨hf, ht⟩ := hamp_id u (hfix u) (hph1 u)
            simp [hf, ht]
          simp_rw [hterm_u, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]

end HadamardGadget

end Papers.arxiv_0810_4840
