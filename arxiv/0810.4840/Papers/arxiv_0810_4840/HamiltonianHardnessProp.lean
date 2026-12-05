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

public import Papers.arxiv_0810_4840.HamiltonianHardnessPropA

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Propagation Term Sector Sums for T4–T6 and Full `H_prop` Quadratic Form

Rewrites the bond sums of `propT4Term`, `propT5Term`, and `propT6Term` on `clkKernelSubspace N S`
and combines all six transition families into the exact quadratic form
`re_inner_evalHProp_of_mem_clk`.

## Main results

- `re_inner_evalHProp_of_mem_clk`: exact sum-of-squares formula for `H_prop` on `clkKernelSubspace`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Finset
open scoped BigOperators InnerProductSpace

private theorem q_eq_of_W {M : ℕ} {c : ClkConfig M} (hh : c.h = .W) : c.q = c.k + c.m := by
  simp [ClkConfig.q_eq, hh]

private theorem encodeClkConfig_head_L {M : ℕ} (c : ClkConfig M) (x : Fin c.q → Bool)
    (hh : c.h = .L) :
    encodeClkConfig c x ⟨c.a + c.k, by have := c.hbound; omega⟩ = stL :=
  (encodeClkConfig_head c x ⟨c.a + c.k, by have := c.hbound; omega⟩ rfl).2.2.1 hh

private theorem re_inner_propT4_sum_clk {N S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    {ψ : Qudits (S + N + 2) 12} (hψ : ψ ∈ clkKernelSubspace N S) :
    (∑ j : Fin (S + N + 1),
      RCLike.re ⟪ψ, evalTwoSiteTerm j.val (by omega) propT4Term ψ⟫_ℂ) =
      (1 / 2 : ℝ) * ∑ c ∈ Finset.univ.filter
          (fun c : ClkConfig (S + N + 2) => c.h = .L ∧ 1 ≤ c.k),
        match h : clkNext S c with
        | none => 0
        | some c' =>
            ‖qubitsCast (clkNext_q h).symm (clkStepEquiv S w0 bd c (clkSlice ψ c)) -
              clkSlice ψ c'‖ ^ 2 := by
  let M := S + N + 2
  simp_rw [re_inner_propT4Term]
  rw [← Finset.mul_sum]; congr 1
  have hleg (j : Fin (S + N + 1)) :
      (∑ s ∈ baseConfigs M j.val (Nat.succ_lt_succ j.isLt), ∑ b : Bool,
        ‖ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stD b) stL) -
          ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stL (stQ b))‖ ^ 2) =
      ∑ s ∈ (baseConfigs M j.val (Nat.succ_lt_succ j.isLt)).filter
        (fun s => IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stD false) stL)),
        ∑ b : Bool, ‖ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stD b) stL) -
          ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stL (stQ b))‖ ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hl : IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stD false) stL)
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hDL : ¬IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stD b) stL) :=
        fun h => hl
          ((isClkLegal_trans_iff j.val (Nat.succ_lt_succ j.isLt) s (stD false) stL (stD b) stL
            (by decide) (by cases b <;> decide) (by cases b <;> decide)
            (fun x => by fin_cases x <;> cases b <;> decide) (fun _ => rfl)
            (fun _ => by cases b <;> decide) (fun _ => rfl)).mpr h)
      have hLQ : ¬IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stL (stQ b)) :=
        fun h => hl
          ((isClkLegal_trans_iff j.val (Nat.succ_lt_succ j.isLt) s (stD false) stL stL (stQ b)
            (by decide) (by cases b <;> decide) (by cases b <;> decide)
            (fun x => by fin_cases x <;> decide) (fun x => by fin_cases x <;> cases b <;> decide)
            (fun _ => by decide) (fun _ => by cases b <;> decide)).mpr h)
      simp [hψ _ hDL, hψ _ hLQ]
  rw [Finset.sum_congr rfl fun j _ => hleg j]; rw [Finset.sum_sigma']
  trans (∑ c ∈ Finset.univ.filter (fun c : ClkConfig M => c.h = .L ∧ 1 ≤ c.k),
      ∑ y ∈ Finset.univ.filter (fun y : Fin c.q → Bool =>
          (if h0 : c.k - 1 < c.q then y ⟨c.k - 1, h0⟩ else true) = false),
        ∑ b : Bool,
          ‖ψ.ofLp (updatePair (c.a + c.k - 1) (by have := c.hbound; omega)
              (encodeClkConfig c y) (stD b) stL) -
            ψ.ofLp (updatePair (c.a + c.k - 1) (by have := c.hbound; omega)
              (encodeClkConfig c y) stL (stQ b))‖ ^ 2)
  swap
  · refine Finset.sum_congr rfl fun c hc_mem => ?_
    have hc := (Finset.mem_filter.mp hc_mem).2
    symm
    let c' : ClkConfig M := ⟨c.a, c.k - 1, .L, c.m + 1, c.ha, (fun h => by cases h),
      (fun h => by cases h), by have := c.hbound; omega⟩
    have hnext : clkNext S c = some c' := clkNext_eq_of_L_pos c hc.1 hc.2
    split
    · rename_i hnone; rw [hnext] at hnone; cases hnone
    · rename_i c'' hsome
      have hc'' : c'' = c' := Option.some.inj (hsome.symm.trans hnext); subst hc''
      have hstep : clkStepEquiv S w0 bd c = LinearIsometryEquiv.refl ℂ _ :=
        clkStepEquiv_eq_of_L w0 bd c hc.1
      rw [hstep, LinearIsometryEquiv.coe_refl, id_eq, EuclideanSpace.norm_sq_eq]
      have hq : c.q = c'.q := (clkNext_q hsome).symm
      let eQ : (Fin c'.q → Bool) ≃ (Fin c.q → Bool) :=
        Equiv.arrowCongr (finCongr hq.symm) (Equiv.refl Bool)
      rw [Fintype.sum_equiv eQ _ (fun x : Fin c.q → Bool =>
        ‖ψ.ofLp (encodeClkConfig c x) -
          ψ.ofLp (encodeClkConfig c' (fun i => x ⟨i.val, by have := i.isLt; omega⟩))‖ ^ 2)
        (fun z => by
          simp only [WithLp.ofLp_sub, Pi.sub_apply, qubitsCast_apply, clkSlice_apply,
            eQ, Equiv.arrowCongr_apply]
          congr 3)]
      let k0 : Fin c.q := ⟨c.k - 1, by rw [ClkConfig.q_eq]; omega⟩
      have hflt : (Finset.univ.filter fun y : Fin c.q → Bool =>
            (if h0 : c.k - 1 < c.q then y ⟨c.k - 1, h0⟩ else true) = false) =
          Finset.univ.filter fun y : Fin c.q → Bool => y k0 = false := by
        refine Finset.filter_congr fun y _ => ?_
        rw [dite_eq_left (show c.k - 1 < c.q by rw [ClkConfig.q_eq]; omega)]
      rw [hflt, Finset.sum_sigma']; symm
      refine Finset.sum_bij (fun p _ => Function.update p.1 k0 p.2)
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨y₁, b₁⟩ h₁ ⟨y₂, b₂⟩ h₂ heq => by
          have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).1).2
          dsimp only at h1 h2
          have hb : b₁ = b₂ := by have := congrFun heq k0; simpa using this
          have hy : y₁ = y₂ := funext fun i => by
            by_cases hi : i = k0
            · rw [hi, h1, h2]
            · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
          exact Sigma.ext hy (heq_of_eq hb))
        (fun x _ => ⟨⟨Function.update x k0 false, x k0⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
            Finset.mem_univ _⟩,
          funext fun i => by by_cases hi : i = k0 <;> simp [hi]⟩)
        (fun ⟨y, b⟩ _ => by
          dsimp only
          have hid := (id_trans_encode c c' hnext (by rw [hc.1]; simp) (by rw [hc.1]; decide)
            (Function.update y k0 b)).2.2.1 hc.1 hc.2
          have hDL : updatePair (c.a + c.k - 1) (by have := c.hbound; omega)
              (encodeClkConfig c y) (stD b) stL =
              encodeClkConfig c (Function.update y k0 b) := by
            funext i
            by_cases hi1 : i.val = c.a + c.k - 1
            · have hi : i = ⟨c.a + c.k - 1, by have := c.hbound; omega⟩ := Fin.ext hi1
              rw [hi, updatePair_left, encodeClkConfig_apply]
              rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              congr 1
              have hidx : (⟨c.a + c.k - 1 - c.a, by rw [ClkConfig.q_eq]; omega⟩ : Fin c.q) = k0 :=
                Fin.ext (by dsimp only [k0]; omega)
              rw [hidx, Function.update_self]
            · by_cases hi2 : i.val = c.a + c.k - 1 + 1
              · have hi : i = ⟨c.a + c.k, by have := c.hbound; omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hi, show (⟨c.a + c.k, by have := c.hbound; omega⟩ : Fin M) =
                    ⟨c.a + c.k - 1 + 1, by have := c.hbound; omega⟩ from
                      Fin.ext (by dsimp only; omega),
                  updatePair_right, show (⟨c.a + c.k - 1 + 1, by have := c.hbound; omega⟩ : Fin M) =
                    ⟨c.a + c.k, by have := c.hbound; omega⟩ from Fin.ext (by dsimp only; omega),
                  encodeClkConfig_head_L c _ hc.1]
              · rw [updatePair_other _ _ _ _ _ hi1 hi2, encodeClkConfig_apply,
                  encodeClkConfig_apply]
                split_ifs with h1 h2 h3 h4 h5
                · rfl
                · congr 1
                  have hne : (⟨i.val - c.a, by rw [ClkConfig.q_eq]; omega⟩ : Fin c.q) ≠ k0 := by
                    simp [k0, Fin.ext_iff]; omega
                  rw [Function.update_of_ne hne]
                · omega
                · rw [hc.1] at h5; cases h5
                · congr 1
                  have hne : (⟨i.val - c.a - 1, by rw [ClkConfig.q_eq]; omega⟩ : Fin c.q) ≠ k0 := by
                    simp [k0, Fin.ext_iff]; omega
                  rw [Function.update_of_ne hne]
                · rfl
          have hLQ : updatePair (c.a + c.k - 1) (by have := c.hbound; omega)
              (encodeClkConfig c y) stL (stQ b) =
              encodeClkConfig c' (fun i =>
                Function.update y k0 b ⟨i.val, by have := i.isLt; omega⟩) := by
            rw [← hid.2.2, ← hDL, updatePair_idem]; simp [k0]
          rw [hDL, hLQ])
  rw [Finset.sum_sigma' (s := Finset.univ.filter _)]
  refine sum_sigma_legalBase_eq (N := N) (S := S) Finset.univ (stD false) stL _ _ _ ?_ ?_ ?_ ?_
  · intro j s c y _ heq
    have hjD : shapeOf (encodeClkConfig c y ⟨j.val, by omega⟩) = .D := by
      rw [heq, updatePair_left]; rfl
    have hjL : shapeOf (encodeClkConfig c y ⟨j.val + 1, by omega⟩) = .L := by
      rw [heq, updatePair_right]; rfl
    rw [shapeOf_encodeClkConfig] at hjD hjL
    have hjp : j.val + 1 = c.a + c.k := by
      split_ifs at hjL with h1 h2 h3 h4
      dsimp only at h3; exact h3
    have hhL : c.h = .L := by
      simp only [hjp, show ¬(c.a + c.k < c.a) by omega, show ¬(c.a + c.k < c.a + c.k) by omega,
        ↓reduceIte] at hjL
      cases h' : c.h <;>
        simp_all [HeadKind.toShape_A, HeadKind.toShape_E, HeadKind.toShape_L, HeadKind.toShape_W]
    have hk1 : 1 ≤ c.k := by
      split_ifs at hjD with h1 h2 h3
      · dsimp only at h1 h2; omega
      · dsimp only at h3; omega
    have hkq : c.k - 1 < c.q := by rw [ClkConfig.q_eq]; omega
    have hy0 : y ⟨c.k - 1, hkq⟩ = false := by
      have h1 : encodeClkConfig c y ⟨c.a + c.k - 1, by have := c.hbound; omega⟩ = stD false := by
        have : (⟨c.a + c.k - 1, by have := c.hbound; omega⟩ : Fin M) = ⟨j.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [this, heq, updatePair_left]
      rw [encodeClkConfig_apply] at h1
      rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega)] at h1
      have hb := congrArg bitOf h1; rw [bitOf_stD, bitOf_stD] at hb
      have hidx : (⟨c.a + c.k - 1 - c.a, by rw [ClkConfig.q_eq]; omega⟩ : Fin c.q) =
          ⟨c.k - 1, by rw [ClkConfig.q_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [hidx] at hb
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhL, hk1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [dite_eq_left (show c.k - 1 < c.q by rw [ClkConfig.q_eq]; omega)]; exact hy0⟩⟩
  · intro j₁ j₂ s₁ s₂ c y _ _ heq₁ heq₂
    apply Fin.ext; by_contra hne
    have h1 : shapeOf (encodeClkConfig c y ⟨j₁.val + 1, by omega⟩) = .L := by
      rw [heq₁, updatePair_right]; rfl
    have h2 : shapeOf (encodeClkConfig c y ⟨j₂.val + 1, by omega⟩) = .L := by
      rw [heq₂, updatePair_right]; rfl
    rw [shapeOf_encodeClkConfig] at h1 h2
    split_ifs at h1 with a1 a2 a3
    split_ifs at h2 with b1 b2 b3
    dsimp only at a3 b3; omega
  · intro c y hcy
    obtain ⟨hhL, hk1⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcy).1).2
    have hy0' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcy).2).2
    dsimp only at hhL hk1 hy0'
    have hy0 : y ⟨c.k - 1, by rw [ClkConfig.q_eq]; omega⟩ = false := by
      rwa [dite_eq_left (show c.k - 1 < c.q by rw [ClkConfig.q_eq]; omega)] at hy0'
    refine ⟨⟨c.a + c.k - 1, by have := c.hbound; omega⟩, Finset.mem_univ _, ?_, ?_⟩
    · rw [encodeClkConfig_apply]; dsimp only
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 1
      have hidx : (⟨c.a + c.k - 1 - c.a, by rw [ClkConfig.q_eq]; omega⟩ : Fin c.q) =
          ⟨c.k - 1, by rw [ClkConfig.q_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, hy0]
    · have hj' : (⟨c.a + c.k - 1 + 1, by have := c.hbound; omega⟩ : Fin M) =
          ⟨c.a + c.k, by have := c.hbound; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hj', encodeClkConfig_head_L c y hhL]
  · intro j s c y _ heq
    have hjL : shapeOf (encodeClkConfig c y ⟨j.val + 1, by omega⟩) = .L := by
      rw [heq, updatePair_right]; rfl
    rw [shapeOf_encodeClkConfig] at hjL
    have hjp : j.val + 1 = c.a + c.k := by
      split_ifs at hjL with h1 h2 h3 h4
      dsimp only at h3; exact h3
    have hj' : j.val = c.a + c.k - 1 := by omega
    have hup (a b : Fin 12) :
        updatePair j.val (by omega) s a b =
        updatePair (c.a + c.k - 1) (by have := c.hbound; omega) (encodeClkConfig c y) a b := by
      rw [heq, ← updatePair_congr_idx (by omega) (by have := c.hbound; omega) hj', updatePair_idem]
    simp_rw [hup]

private theorem re_inner_propT5_sum_clk {N S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    {ψ : Qudits (S + N + 2) 12} (hψ : ψ ∈ clkKernelSubspace N S) :
    (∑ j : Fin (S + N + 1),
      RCLike.re ⟪ψ, evalTwoSiteTerm j.val (by omega) propT5Term ψ⟫_ℂ) =
      (1 / 2 : ℝ) * ∑ c ∈ Finset.univ.filter
          (fun c : ClkConfig (S + N + 2) => c.h = .L ∧ c.k = 0),
        match h : clkNext S c with
        | none => 0
        | some c' =>
            ‖qubitsCast (clkNext_q h).symm (clkStepEquiv S w0 bd c (clkSlice ψ c)) -
              clkSlice ψ c'‖ ^ 2 := by
  let M := S + N + 2
  simp_rw [re_inner_propT5Term]
  rw [← Finset.mul_sum]; congr 1
  have hleg (j : Fin (S + N + 1)) :
      (∑ s ∈ baseConfigs M j.val (Nat.succ_lt_succ j.isLt),
        ‖ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stX stL) -
          ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stX stW)‖ ^ 2) =
      ∑ s ∈ (baseConfigs M j.val (Nat.succ_lt_succ j.isLt)).filter
        (fun s => IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stX stL)),
        ‖ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stX stL) -
          ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stX stW)‖ ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hl : IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stX stL)
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl]
      have hXW : ¬IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stX stW) :=
        fun h => hl
          ((isClkLegal_trans_iff j.val (Nat.succ_lt_succ j.isLt) s stX stL stX stW (by decide)
            (by decide) (by decide) (fun _ => rfl) (fun x => by fin_cases x <;> decide)
            (fun _ => rfl) (fun _ => rfl)).mpr h)
      simp [hψ _ hl, hψ _ hXW]
  rw [Finset.sum_congr rfl fun j _ => hleg j]; rw [Finset.sum_sigma']
  trans (∑ c ∈ Finset.univ.filter (fun c : ClkConfig M => c.h = .L ∧ c.k = 0),
      ∑ y : Fin c.q → Bool,
        ‖ψ.ofLp (updatePair (c.a - 1) (by have := c.ha; have := c.hbound; omega)
            (encodeClkConfig c y) stX stL) -
          ψ.ofLp (updatePair (c.a - 1) (by have := c.ha; have := c.hbound; omega)
            (encodeClkConfig c y) stX stW)‖ ^ 2)
  swap
  · refine Finset.sum_congr rfl fun c hc_mem => ?_
    have hc := (Finset.mem_filter.mp hc_mem).2
    symm
    let c' : ClkConfig M := ⟨c.a, 0, .W, c.m, c.ha, (fun _ => rfl), (fun h => by cases h),
      by have := c.hbound; omega⟩
    have hnext : clkNext S c = some c' := clkNext_eq_of_L_zero c hc.1 hc.2
    split
    · rename_i hnone; rw [hnext] at hnone; cases hnone
    · rename_i c'' hsome
      have hc'' : c'' = c' := Option.some.inj (hsome.symm.trans hnext); subst hc''
      have hstep : clkStepEquiv S w0 bd c = LinearIsometryEquiv.refl ℂ _ :=
        clkStepEquiv_eq_of_L w0 bd c hc.1
      rw [hstep, LinearIsometryEquiv.coe_refl, id_eq, EuclideanSpace.norm_sq_eq]
      have hq : c.q = c'.q := (clkNext_q hsome).symm
      let eQ : (Fin c'.q → Bool) ≃ (Fin c.q → Bool) :=
        Equiv.arrowCongr (finCongr hq.symm) (Equiv.refl Bool)
      refine Fintype.sum_equiv eQ _ _ fun z => ?_
      have hid := (id_trans_encode c c' hnext (by rw [hc.1]; simp) (by rw [hc.1]; decide)
        (eQ z)).2.2.2 hc.1 hc.2
      have hXL : updatePair (c.a - 1) (by have := c.ha; have := c.hbound; omega)
          (encodeClkConfig c (eQ z)) stX stL = encodeClkConfig c (eQ z) := by
        rw [← hid.1, ← hid.2.1, updatePair_self]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, qubitsCast_apply, clkSlice_apply,
        hXL, hid.2.2, eQ, Equiv.arrowCongr_apply]
      congr 3
  rw [Finset.sum_sigma']
  refine sum_sigma_legalBase_eq (N := N) (S := S) Finset.univ stX stL _ _ _ ?_ ?_ ?_ ?_
  · intro j s c y _ heq
    have hjX : shapeOf (encodeClkConfig c y ⟨j.val, by omega⟩) = .X := by
      rw [heq, updatePair_left]; rfl
    have hjL : shapeOf (encodeClkConfig c y ⟨j.val + 1, by omega⟩) = .L := by
      rw [heq, updatePair_right]; rfl
    rw [shapeOf_encodeClkConfig] at hjX hjL
    have hjp : j.val + 1 = c.a + c.k := by
      split_ifs at hjL with h1 h2 h3 h4
      dsimp only at h3; exact h3
    have hhL : c.h = .L := by
      simp only [hjp, show ¬(c.a + c.k < c.a) by omega, show ¬(c.a + c.k < c.a + c.k) by omega,
        ↓reduceIte] at hjL
      cases h' : c.h <;>
        simp_all [HeadKind.toShape_A, HeadKind.toShape_E, HeadKind.toShape_L, HeadKind.toShape_W]
    have hk0 : c.k = 0 := by
      split_ifs at hjX with h1 h2 h3 h4
      · dsimp only at h1; omega
      · simp_all [HeadKind.toShape_L]
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhL, hk0⟩,
      Finset.mem_univ _⟩
  · intro j₁ j₂ s₁ s₂ c y _ _ heq₁ heq₂
    apply Fin.ext; by_contra hne
    have h1 : shapeOf (encodeClkConfig c y ⟨j₁.val + 1, by omega⟩) = .L := by
      rw [heq₁, updatePair_right]; rfl
    have h2 : shapeOf (encodeClkConfig c y ⟨j₂.val + 1, by omega⟩) = .L := by
      rw [heq₂, updatePair_right]; rfl
    rw [shapeOf_encodeClkConfig] at h1 h2
    split_ifs at h1 with a1 a2 a3
    split_ifs at h2 with b1 b2 b3
    dsimp only at a3 b3; omega
  · intro c y hcy
    obtain ⟨hhL, hk0⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcy).1).2
    dsimp only at hhL hk0
    have ha := c.ha
    refine ⟨⟨c.a - 1, by have := c.hbound; omega⟩, Finset.mem_univ _, ?_, ?_⟩
    · rw [encodeClkConfig_apply]; dsimp only; rw [dite_eq_left (by omega)]
    · have hj' : (⟨c.a - 1 + 1, by have := c.hbound; omega⟩ : Fin M) =
          ⟨c.a + c.k, by have := c.hbound; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hj', encodeClkConfig_head_L c y hhL]
  · intro j s c y _ heq
    have hjX : shapeOf (encodeClkConfig c y ⟨j.val, by omega⟩) = .X := by
      rw [heq, updatePair_left]; rfl
    have hjL : shapeOf (encodeClkConfig c y ⟨j.val + 1, by omega⟩) = .L := by
      rw [heq, updatePair_right]; rfl
    rw [shapeOf_encodeClkConfig] at hjX hjL
    have hjp : j.val + 1 = c.a + c.k := by
      split_ifs at hjL with h1 h2 h3 h4
      dsimp only at h3; exact h3
    have hk0 : c.k = 0 := by
      split_ifs at hjX with h1 h2 h3 h4
      · dsimp only at h1; omega
      · cases h' : c.h <;>
          simp_all [HeadKind.toShape_A, HeadKind.toShape_E, HeadKind.toShape_L, HeadKind.toShape_W]
    have hj' : j.val = c.a - 1 := by omega
    have hup (a b : Fin 12) :
        updatePair j.val (by omega) s a b =
        updatePair (c.a - 1) (by have := c.ha; have := c.hbound; omega)
          (encodeClkConfig c y) a b := by
      rw [heq, ← updatePair_congr_idx (by omega) (by have := c.ha; have := c.hbound; omega) hj',
        updatePair_idem]
    simp_rw [hup]

private theorem re_inner_propT6_sum_clk {N S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    {ψ : Qudits (S + N + 2) 12} (hψ : ψ ∈ clkKernelSubspace N S) :
    (∑ j : Fin (S + N + 1),
      RCLike.re ⟪ψ, evalTwoSiteTerm j.val (by omega)
        (if 1 ≤ j.val ∧ j.val < S then propT6Term (w0.getD j.val .id) else []) ψ⟫_ℂ) =
      (1 / 2 : ℝ) * ∑ c ∈ Finset.univ.filter
          (fun c : ClkConfig (S + N + 2) => c.h = .W ∧ 1 ≤ c.m ∧ c.a < S),
        match h : clkNext S c with
        | none => 0
        | some c' =>
            ‖qubitsCast (clkNext_q h).symm (clkStepEquiv S w0 bd c (clkSlice ψ c)) -
              clkSlice ψ c'‖ ^ 2 := by
  let M := S + N + 2
  have hsplit (j : Fin (S + N + 1)) :
      RCLike.re ⟪ψ, evalTwoSiteTerm j.val (Nat.succ_lt_succ j.isLt)
        (if 1 ≤ j.val ∧ j.val < S then propT6Term (w0.getD j.val .id) else []) ψ⟫_ℂ =
      if 1 ≤ j.val ∧ j.val < S then
        (1 / 2 : ℝ) * ∑ s ∈ (baseConfigs M j.val (Nat.succ_lt_succ j.isLt)).filter
          (fun s => IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stW (stQ false))),
          ∑ r : Bool,
            ‖(∑ d : Bool, (w0.getD j.val .id).toMatrix r d *
              ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stW (stQ d))) -
              ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stX (stA r))‖ ^ 2
      else 0 := by
    split_ifs with hlt
    · rw [re_inner_propT6Term]; congr 1; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hl : IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stW (stQ false))
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hWQ (d : Bool) :
            ¬IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stW (stQ d)) :=
          fun h => hl ((isClkLegal_trans_iff j.val (Nat.succ_lt_succ j.isLt) s stW (stQ false)
            stW (stQ d) (by decide) (by cases d <;> decide) (by cases d <;> decide)
            (fun _ => rfl) (fun x => by fin_cases x <;> cases d <;> decide)
            (fun _ => rfl) (fun _ => by cases d <;> decide)).mpr h)
        have hXA : ¬IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stX (stA r)) :=
          fun h => hl ((isClkLegal_trans_iff j.val (Nat.succ_lt_succ j.isLt) s stW (stQ false)
            stX (stA r) (by decide) (by cases r <;> decide) (by cases r <;> decide)
            (fun x => by fin_cases x <;> decide) (fun x => by fin_cases x <;> cases r <;> decide)
            (fun hz => by omega) (fun _ => by cases r <;> decide)).mpr h)
        simp [hψ _ (hWQ _), hψ _ hXA]
    · simp [evalTwoSiteTerm_eq_sum]
  rw [Finset.sum_congr rfl fun j _ => hsplit j]
  rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_sigma']
  trans (∑ c ∈ Finset.univ.filter (fun c : ClkConfig M => c.h = .W ∧ 1 ≤ c.m ∧ c.a < S),
      ∑ y ∈ Finset.univ.filter (fun y : Fin c.q → Bool =>
          (if h0 : 0 < c.q then y ⟨0, h0⟩ else true) = false),
        ∑ r : Bool,
          ‖(∑ d : Bool, (w0.getD c.a .id).toMatrix r d *
            ψ.ofLp (updatePair c.a (by have := c.hbound; omega)
              (encodeClkConfig c y) stW (stQ d))) -
            ψ.ofLp (updatePair c.a (by have := c.hbound; omega)
              (encodeClkConfig c y) stX (stA r))‖ ^ 2)
  swap
  · refine Finset.sum_congr rfl fun c hc_mem => ?_
    have hc := (Finset.mem_filter.mp hc_mem).2
    symm
    let c' : ClkConfig M := ⟨c.a + 1, 0, .A, c.m - 1, by omega, (fun h => by cases h),
      (fun h => by cases h), by have := c.hbound; have := c.hW hc.1; omega⟩
    have hnext : clkNext S c = some c' := clkNext_eq_of_W_pos c hc.1 hc.2.1 hc.2.2
    split
    · rename_i hnone; rw [hnext] at hnone; cases hnone
    · rename_i c'' hsome
      have hc'' : c'' = c' := Option.some.inj (hsome.symm.trans hnext); subst hc''
      rw [EuclideanSpace.norm_sq_eq]
      have hq : c.q = c'.q := (clkNext_q hsome).symm
      let eQ : (Fin c'.q → Bool) ≃ (Fin c.q → Bool) :=
        Equiv.arrowCongr (finCongr hq.symm) (Equiv.refl Bool)
      rw [Fintype.sum_equiv eQ _ (fun x : Fin c.q → Bool =>
        ‖(applyWire c.q 0 (by rw [q_eq_of_W hc.1]; omega)
            (w0.getD c.a .id) (clkSlice ψ c)).ofLp x -
          (clkSlice ψ c').ofLp (fun i => x ⟨i.val, by have := i.isLt; omega⟩)‖ ^ 2) (fun z => by
          simp only [WithLp.ofLp_sub, Pi.sub_apply, qubitsCast_apply, eQ, Equiv.arrowCongr_apply]
          rw [clkStepEquiv_eq_of_W_pos w0 bd c hc.1 hc.2.1 hc.2.2]; congr 2)]
      let k0 : Fin c.q := ⟨0, by rw [q_eq_of_W hc.1]; omega⟩
      have hflt : (Finset.univ.filter fun y : Fin c.q → Bool =>
            (if h0 : 0 < c.q then y ⟨0, h0⟩ else true) = false) =
          Finset.univ.filter fun y : Fin c.q → Bool => y k0 = false := by
        refine Finset.filter_congr fun y _ => ?_
        rw [dite_eq_left (show 0 < c.q by rw [q_eq_of_W hc.1]; omega)]
      rw [hflt, Finset.sum_sigma']; symm
      refine Finset.sum_bij (fun p _ => Function.update p.1 k0 p.2)
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ heq => by
          have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).1).2
          dsimp only at h1 h2
          have hr : r₁ = r₂ := by have := congrFun heq k0; simpa using this
          have hy : y₁ = y₂ := funext fun i => by
            by_cases hi : i = k0
            · rw [hi, h1, h2]
            · have := congrFun heq i; simpa [Function.update_of_ne hi] using this
          exact Sigma.ext hy (heq_of_eq hr))
        (fun x _ => ⟨⟨Function.update x k0 false, x k0⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
            Finset.mem_univ _⟩,
          funext fun i => by by_cases hi : i = k0 <;> simp [hi]⟩)
        (fun ⟨y, r⟩ _ => by
          dsimp only
          refine congrArg (· ^ 2) (congrArg norm (congrArg₂ (· - ·) ?_ ?_))
          · have hdecomp : clkSlice ψ c =
                ∑ z : Fin c.q → Bool, (clkSlice ψ c).ofLp z • ket z := by
              ext w; simp [WithLp.ofLp_sum, Finset.sum_apply, ket_apply, Finset.sum_ite_eq]
            rw [hdecomp, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
            simp_rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, applyWire_ket_apply,
              mul_ite, mul_zero]
            have hmatch (z : Fin c.q → Bool) :
                (∀ j : Fin c.q, j.val ≠ 0 → Function.update y k0 r j = z j) ↔
                z = Function.update y k0 (z k0) := by
              constructor
              · intro h; funext j
                by_cases hj0 : j = k0
                · simp [hj0]
                · rw [Function.update_of_ne hj0]
                  have := h j (fun hv => hj0 (Fin.ext hv))
                  simpa [Function.update_of_ne hj0] using this.symm
              · intro hz j hj0
                have hne : j ≠ k0 := fun h => hj0 (congrArg Fin.val h)
                rw [hz]; simp [Function.update_of_ne hne]
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun d _ => Function.update y k0 d)
              (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmatch _).mpr (by
                funext i; by_cases hi : i = k0 <;> simp [hi])⟩)
              (fun d₁ _ d₂ _ heq => by have := congrFun heq k0; simpa using this)
              (fun z hz => ⟨z k0, Finset.mem_univ _,
                ((hmatch z).mp (Finset.mem_filter.mp hz).2).symm⟩)
              (fun d _ => by
                have hbr := (t6_updatePair_encode c hc.1 hc.2.1 y).2.1 d
                simp only [clkSlice_apply, k0, Function.update_self, hbr]
                rw [mul_comm])
          · have hbr := (t6_updatePair_encode c hc.1 hc.2.1 y).2.2 r
            simp only [clkSlice_apply, hbr]; rfl)
  rw [Finset.sum_sigma' (s := Finset.univ.filter _)]
  refine sum_sigma_legalBase_eq (N := N) (S := S)
    (Finset.univ.filter fun j : Fin (S + N + 1) => 1 ≤ j.val ∧ j.val < S) stW (stQ false) _ _ _
    ?_ ?_ ?_ ?_
  · intro j s c y hj heq
    have hjS := (Finset.mem_filter.mp hj).2
    have hjW : shapeOf (encodeClkConfig c y ⟨j.val, by omega⟩) = .W := by
      rw [heq, updatePair_left]; rfl
    have hjQ : shapeOf (encodeClkConfig c y ⟨j.val + 1, by omega⟩) = .Q := by
      rw [heq, updatePair_right]; rfl
    rw [shapeOf_encodeClkConfig] at hjW hjQ
    have hjp : j.val = c.a + c.k := by
      split_ifs at hjW with h1 h2 h3 h4
      dsimp only at h3; exact h3
    have hhW : c.h = .W := by
      simp only [hjp, show ¬(c.a + c.k < c.a) by omega, show ¬(c.a + c.k < c.a + c.k) by omega,
        ↓reduceIte] at hjW
      cases h' : c.h <;>
        simp_all [HeadKind.toShape_A, HeadKind.toShape_E, HeadKind.toShape_L, HeadKind.toShape_W]
    have hk0 := c.hW hhW
    have hja : j.val = c.a := by omega
    have hm1 : 1 ≤ c.m := by
      simp only [hjp, show ¬(c.a + c.k + 1 < c.a) by omega,
        show ¬(c.a + c.k + 1 < c.a + c.k) by omega,
        show c.a + c.k + 1 ≠ c.a + c.k by omega, ↓reduceIte] at hjQ
      split_ifs at hjQ with h4
      omega
    have hbr := (t6_updatePair_encode c hhW hm1 y).1
    have hy0 : y ⟨0, by rw [q_eq_of_W hhW]; omega⟩ = false := by
      have hidx : (⟨c.a + 1, by have := c.hbound; omega⟩ : Fin M) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h1 : stQ (y ⟨0, by rw [q_eq_of_W hhW]; omega⟩) = stQ false := by
        rw [← hbr.2, hidx, heq, updatePair_right]
      simpa [bitOf_stQ] using congrArg bitOf h1
    have haS : c.a < S := by omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhW, hm1, haS⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [dite_eq_left (show 0 < c.q by rw [q_eq_of_W hhW]; omega)]; exact hy0⟩⟩
  · intro j₁ j₂ s₁ s₂ c y _ _ heq₁ heq₂
    apply Fin.ext; by_contra hne
    have h1 : shapeOf (encodeClkConfig c y ⟨j₁.val, by omega⟩) = .W := by
      rw [heq₁, updatePair_left]; rfl
    have h2 : shapeOf (encodeClkConfig c y ⟨j₂.val, by omega⟩) = .W := by
      rw [heq₂, updatePair_left]; rfl
    rw [shapeOf_encodeClkConfig] at h1 h2
    split_ifs at h1 with a1 a2 a3
    split_ifs at h2 with b1 b2 b3
    dsimp only at a3 b3; omega
  · intro c y hcy
    obtain ⟨hhW, hm1, haS⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcy).1).2
    have hy0' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcy).2).2
    dsimp only at hhW hm1 haS hy0'
    have hy0 : y ⟨0, by rw [q_eq_of_W hhW]; omega⟩ = false := by
      rwa [dite_eq_left (show 0 < c.q by rw [q_eq_of_W hhW]; omega)] at hy0'
    have ha := c.ha; have hk0 := c.hW hhW
    have hbr := (t6_updatePair_encode c hhW hm1 y).1
    refine ⟨⟨c.a, by have := c.hbound; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, haS⟩,
      hbr.1, by rw [hbr.2, hy0]⟩
  · intro j s c y _ heq
    have hjW : shapeOf (encodeClkConfig c y ⟨j.val, by omega⟩) = .W := by
      rw [heq, updatePair_left]; rfl
    rw [shapeOf_encodeClkConfig] at hjW
    have hjp : j.val = c.a + c.k := by
      split_ifs at hjW with h1 h2 h3 h4
      dsimp only at h3; exact h3
    have hhW : c.h = .W := by
      simp only [hjp, show ¬(c.a + c.k < c.a) by omega, show ¬(c.a + c.k < c.a + c.k) by omega,
        ↓reduceIte] at hjW
      cases h' : c.h <;>
        simp_all [HeadKind.toShape_A, HeadKind.toShape_E, HeadKind.toShape_L, HeadKind.toShape_W]
    have hk0 := c.hW hhW
    have hja : j.val = c.a := by omega
    have hup (a b : Fin 12) :
        updatePair j.val (by omega) s a b =
        updatePair c.a (by have := c.hbound; omega) (encodeClkConfig c y) a b := by
      rw [heq, ← updatePair_congr_idx (by omega) (by have := c.hbound; omega) hja, updatePair_idem]
    refine Finset.sum_congr rfl fun r _ =>
      congrArg (· ^ 2) (congrArg norm (congrArg₂ (· - ·) ?_ (congrArg ψ.ofLp (hup ..))))
    refine Finset.sum_congr rfl fun d _ =>
      congrArg₂ (· * ·) (congrArg (fun k => (w0.getD k .id).toMatrix r d) hja)
        (congrArg ψ.ofLp (hup ..))

/-- **Exact quadratic form of `H_prop` on `clkKernelSubspace N S`**:
`Re ⟪evalHProp N S w0 bd ψ, ψ⟫` equals `(1 / 2) ∑_{c : ClkConfig (S+N+2)} ‖U_c ψ_c - ψ_{c'}‖²`
over all legal transitions `c → c'`. -/
theorem re_inner_evalHProp_of_mem_clk {N S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    {ψ : Qudits (S + N + 2) 12} (hψ : ψ ∈ clkKernelSubspace N S) :
    RCLike.re ⟪evalHProp N S w0 bd ψ, ψ⟫_ℂ =
      (1 / 2 : ℝ) * ∑ c : ClkConfig (S + N + 2),
        match h : clkNext S c with
        | none => 0
        | some c' =>
            ‖qubitsCast (clkNext_q h).symm (clkStepEquiv S w0 bd c (clkSlice ψ c)) -
              clkSlice ψ c'‖ ^ 2 := by
  rw [isSymmetric_evalHProp N S w0 bd ψ ψ]
  rw [evalHProp_eq_sum]
  simp only [LinearMap.sum_apply, inner_sum, map_sum, propTerm_eq, evalTwoSiteTerm_append,
    LinearMap.add_apply, inner_add_right, map_add, Finset.sum_add_distrib]
  have hT1 := re_inner_propT1_sum_clk w0 bd hψ
  have hT2 := re_inner_propT2_sum_clk w0 bd hψ
  have hT3 := re_inner_propT3_sum_clk w0 bd hψ
  have hT4 := re_inner_propT4_sum_clk w0 bd hψ
  have hT5 := re_inner_propT5_sum_clk w0 bd hψ
  have hT6 := re_inner_propT6_sum_clk w0 bd hψ
  rw [hT1, hT2, hT3, hT4, hT5, hT6]
  simp only [← mul_add]; congr 1
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases hh : c.h
  · by_cases hm : 1 ≤ c.m
    · simp only [hm, show ¬(c.m = 0) by omega, reduceCtorEq, true_and, false_and, and_false,
        ↓reduceIte, add_zero]
      split <;> rename_i h1
      · split <;> rename_i h2
        · rfl
        · rw [h1] at h2; cases h2
      · split <;> rename_i h2
        · rw [h1] at h2; cases h2
        · cases Option.some.inj (h1.symm.trans h2); rfl
    · by_cases hlt : c.a + c.k + 1 < S + N + 2 - 1
      · rw [ite_eq_right (show ¬(HeadKind.A = .A ∧ 1 ≤ c.m) by simp [hm])]
        simp only [show c.m = 0 by omega, hlt, reduceCtorEq, true_and, false_and, ↓reduceIte,
          zero_add, add_zero]
        split <;> rename_i h1
        · split <;> rename_i h2
          · rfl
          · rw [h1] at h2; cases h2
        · split <;> rename_i h2
          · rw [h1] at h2; cases h2
          · cases Option.some.inj (h1.symm.trans h2); rfl
      · simp only [hm, hlt, reduceCtorEq, false_and, and_false, ↓reduceIte, add_zero]
        have hnone := clkNext_eq_none_of_A (S := S) c hh hm hlt
        split <;> rename_i h1
        · rfl
        · rw [hnone] at h1; cases h1
  · simp only [reduceCtorEq, false_and, ↓reduceIte, add_zero, zero_add]
    split <;> rename_i h1
    · split <;> rename_i h2
      · rfl
      · rw [h1] at h2; cases h2
    · split <;> rename_i h2
      · rw [h1] at h2; cases h2
      · cases Option.some.inj (h1.symm.trans h2); rfl
  · by_cases hk : 1 ≤ c.k
    · simp only [hk, show ¬(c.k = 0) by omega, reduceCtorEq, true_and, false_and, and_false,
        ↓reduceIte, add_zero, zero_add]
      split <;> rename_i h1
      · split <;> rename_i h2
        · rfl
        · rw [h1] at h2; cases h2
      · split <;> rename_i h2
        · rw [h1] at h2; cases h2
        · cases Option.some.inj (h1.symm.trans h2); rfl
    · rw [ite_eq_right (show ¬(HeadKind.L = .L ∧ 1 ≤ c.k) by simp [hk])]
      simp only [show c.k = 0 by omega, reduceCtorEq, true_and, false_and, ↓reduceIte,
        add_zero, zero_add]
      split <;> rename_i h1
      · split <;> rename_i h2
        · rfl
        · rw [h1] at h2; cases h2
      · split <;> rename_i h2
        · rw [h1] at h2; cases h2
        · cases Option.some.inj (h1.symm.trans h2); rfl
  · by_cases hm : 1 ≤ c.m ∧ c.a < S
    · simp only [hm.1, hm.2, reduceCtorEq, true_and, false_and, ↓reduceIte, add_zero, zero_add]
      split <;> rename_i h1
      · split <;> rename_i h2
        · rfl
        · rw [h1] at h2; cases h2
      · split <;> rename_i h2
        · rw [h1] at h2; cases h2
        · cases Option.some.inj (h1.symm.trans h2); rfl
    · simp only [hm, reduceCtorEq, true_and, false_and, ↓reduceIte, add_zero]
      have hnone := clkNext_eq_none_of_W c hh hm
      split <;> rename_i h1
      · rfl
      · rw [hnone] at h1; cases h1


end Papers.arxiv_0810_4840
