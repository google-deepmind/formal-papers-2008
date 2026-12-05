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

public import Papers.arxiv_0810_4840.HamiltonianHardnessPropBase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Propagation Term Sector Sums for Transitions T1, T2, and T3

Rewrites the bond sums of `propT1Term`, `propT2Term`, and `propT3Term` on `clkKernelSubspace N S`
as exact sums over matching `ClkConfig (S + N + 2)` transitions.

## Main results

- `re_inner_propT1_sum_clk`, `re_inner_propT2_sum_clk`, `re_inner_propT3_sum_clk`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Finset
open scoped BigOperators InnerProductSpace

theorem updatePair_congr_idx {M i j : ℕ} (hi : i + 1 < M) (hj : j + 1 < M) (h : i = j)
    (s : Fin M → Fin 12) (a b : Fin 12) :
    updatePair i hi s a b = updatePair j hj s a b := by
  subst h; rfl

private theorem q_eq_of_A {M : ℕ} {c : ClkConfig M} (hh : c.h = .A) : c.q = c.k + c.m + 1 := by
  simp [ClkConfig.q_eq, hh]

private theorem encodeClkConfig_head_A {M : ℕ} (c : ClkConfig M) (x : Fin c.q → Bool)
    (hh : c.h = .A) :
    encodeClkConfig c x ⟨c.a + c.k, by have := c.hbound; omega⟩ =
      stA (x ⟨c.k, by rw [ClkConfig.q_eq]; simp [hh]⟩) :=
  (encodeClkConfig_head c x ⟨c.a + c.k, by have := c.hbound; omega⟩ rfl).1 hh

private theorem encodeClkConfig_head_E {M : ℕ} (c : ClkConfig M) (x : Fin c.q → Bool)
    (hh : c.h = .E) :
    encodeClkConfig c x ⟨c.a + c.k, by have := c.hbound; omega⟩ = stE :=
  (encodeClkConfig_head c x ⟨c.a + c.k, by have := c.hbound; omega⟩ rfl).2.1 hh

private theorem eq_of_updatePair_left_head {M : ℕ} {j₁ j₂ : Fin (M - 1)} {s₁ s₂ : Fin M → Fin 12}
    {a₀ b₀ : Fin 12} {c : ClkConfig M} {y : Fin c.q → Bool}
    (hsh : shapeOf a₀ = .A ∨ shapeOf a₀ = .E)
    (heq₁ : encodeClkConfig c y = updatePair j₁.val (by omega) s₁ a₀ b₀)
    (heq₂ : encodeClkConfig c y = updatePair j₂.val (by omega) s₂ a₀ b₀) : j₁ = j₂ := by
  apply Fin.ext; by_contra hne
  have h1 : shapeOf (encodeClkConfig c y ⟨j₁.val, by omega⟩) = shapeOf a₀ := by
    rw [heq₁, updatePair_left]
  have h2 : shapeOf (encodeClkConfig c y ⟨j₂.val, by omega⟩) = shapeOf a₀ := by
    rw [heq₂, updatePair_left]
  rw [shapeOf_encodeClkConfig] at h1 h2
  rcases hsh with hs | hs <;> rw [hs] at h1 h2
  · split_ifs at h1 with a1 a2 a3; split_ifs at h2 with b1 b2 b3; dsimp only at a3 b3; omega
  · split_ifs at h1 with a1 a2 a3; split_ifs at h2 with b1 b2 b3; dsimp only at a3 b3; omega

private theorem updatePair_eq_head_of_left_head {M : ℕ} {j : Fin (M - 1)} {s : Fin M → Fin 12}
    {a₀ b₀ : Fin 12} {c : ClkConfig M} {y : Fin c.q → Bool}
    (hsh : shapeOf a₀ = .A ∨ shapeOf a₀ = .E)
    (heq : encodeClkConfig c y = updatePair j.val (by omega) s a₀ b₀) :
    j.val = c.a + c.k ∧
      ∀ a b : Fin 12, updatePair j.val (by omega) s a b =
        updatePair (c.a + c.k) (by have := c.hbound; omega) (encodeClkConfig c y) a b := by
  have h1 : shapeOf (encodeClkConfig c y ⟨j.val, by omega⟩) = shapeOf a₀ := by
    rw [heq, updatePair_left]
  rw [shapeOf_encodeClkConfig] at h1
  have hjp : j.val = c.a + c.k := by
    rcases hsh with hs | hs <;> rw [hs] at h1
    · split_ifs at h1 with h1' h2' h3' h4'; dsimp only at h3'; exact h3'
    · split_ifs at h1 with h1' h2' h3' h4'; dsimp only at h3'; exact h3'
  refine ⟨hjp, fun a b => ?_⟩
  rw [heq, ← updatePair_congr_idx (by omega) (by have := c.hbound; omega) hjp, updatePair_idem]

theorem re_inner_propT1_sum_clk {N S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    {ψ : Qudits (S + N + 2) 12} (hψ : ψ ∈ clkKernelSubspace N S) :
    (∑ j : Fin (S + N + 1),
      RCLike.re ⟪ψ, evalTwoSiteTerm j.val (by omega) (propT1Term (bd.getD j.val .id)) ψ⟫_ℂ) =
      (1 / 2 : ℝ) * ∑ c ∈ Finset.univ.filter
          (fun c : ClkConfig (S + N + 2) => c.h = .A ∧ 1 ≤ c.m),
        match h : clkNext S c with
        | none => 0
        | some c' =>
            ‖qubitsCast (clkNext_q h).symm (clkStepEquiv S w0 bd c (clkSlice ψ c)) -
              clkSlice ψ c'‖ ^ 2 := by
  let M := S + N + 2
  simp_rw [re_inner_propT1Term]
  rw [← Finset.mul_sum]; congr 1
  -- For each `j`, filter `baseConfigs` to legal slices (`updatePair s (stA false) (stQ false)`).
  have hleg (j : Fin (S + N + 1)) :
      (∑ s ∈ baseConfigs M j.val (Nat.succ_lt_succ j.isLt), ∑ r : Bool × Bool,
        ‖(∑ c : Bool × Bool, (bd.getD j.val .id).toMatrix r c *
          ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stA c.1) (stQ c.2))) -
          ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stD r.1) (stA r.2))‖ ^ 2) =
      ∑ s ∈ (baseConfigs M j.val (Nat.succ_lt_succ j.isLt)).filter
          (fun s => IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s
            (stA false) (stQ false))),
        ∑ r : Bool × Bool,
        ‖(∑ c : Bool × Bool, (bd.getD j.val .id).toMatrix r c *
          ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stA c.1) (stQ c.2))) -
          ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stD r.1) (stA r.2))‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hl : IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s
      (stA false) (stQ false))
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hAQ (c : Bool × Bool) :
          ¬IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stA c.1) (stQ c.2)) := by
        intro h; apply hl
        refine (isClkLegal_trans_iff j.val (Nat.succ_lt_succ j.isLt) s (stA false) (stQ false)
          (stA c.1) (stQ c.2) (by decide) (by cases c.1 <;> cases c.2 <;> decide)
          (by cases c.1 <;> cases c.2 <;> decide)
          (fun x => by fin_cases x <;> cases c.1 <;> decide)
          (fun x => by fin_cases x <;> cases c.2 <;> decide)
          (fun _ => by cases c.1 <;> decide)
          (fun _ => by cases c.2 <;> decide)).mpr h
      have hDA : ¬IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s
          (stD r.1) (stA r.2)) := by
        intro h; apply hl
        refine (isClkLegal_trans_iff j.val (Nat.succ_lt_succ j.isLt) s (stA false) (stQ false)
          (stD r.1) (stA r.2) (by decide) (by cases r.1 <;> cases r.2 <;> decide)
          (by cases r.1 <;> cases r.2 <;> decide)
          (fun x => by fin_cases x <;> cases r.1 <;> decide)
          (fun x => by fin_cases x <;> cases r.2 <;> decide)
          (fun _ => by cases r.1 <;> decide)
          (fun _ => by cases r.2 <;> decide)).mpr h
      simp [hψ _ (hAQ _), hψ _ hDA]
  rw [Finset.sum_congr rfl fun j _ => hleg j]
  trans (∑ c ∈ Finset.univ.filter (fun c : ClkConfig M => c.h = .A ∧ 1 ≤ c.m),
      ∑ y : Fin c.q → Bool,
        if (if h0 : c.k < c.q then y ⟨c.k, h0⟩ else true) = false ∧
           (if h1 : c.k + 1 < c.q then y ⟨c.k + 1, h1⟩ else true) = false then
          ∑ r : Bool × Bool,
            ‖(∑ d : Bool × Bool, (bd.getD (c.a + c.k) .id).toMatrix r d *
              ψ.ofLp (updatePair (c.a + c.k) (by have := c.hbound; omega)
                (encodeClkConfig c y) (stA d.1) (stQ d.2))) -
              ψ.ofLp (updatePair (c.a + c.k) (by have := c.hbound; omega)
                (encodeClkConfig c y) (stD r.1) (stA r.2))‖ ^ 2
        else 0)
  swap
  · refine Finset.sum_congr rfl fun c hc_mem => ?_
    have hc := (Finset.mem_filter.mp hc_mem).2
    symm
    let c' : ClkConfig M := ⟨c.a, c.k + 1, .A, c.m - 1, c.ha, (fun h => by cases h),
      (fun h => by cases h), by have := c.hbound; omega⟩
    have hnext : clkNext S c = some c' := clkNext_eq_of_A_pos c hc.1 hc.2
    split
    · rename_i hnone; rw [hnext] at hnone; cases hnone
    · rename_i c'' hsome
      have hc'' : c'' = c' := Option.some.inj (hsome.symm.trans hnext)
      subst hc''
      rw [EuclideanSpace.norm_sq_eq]
      have hq : c.q = c'.q := (clkNext_q hsome).symm
      let eQ : (Fin c'.q → Bool) ≃ (Fin c.q → Bool) :=
        Equiv.arrowCongr (finCongr hq.symm) (Equiv.refl Bool)
      rw [Fintype.sum_equiv eQ _ (fun x : Fin c.q → Bool =>
        ‖(applyBond2 c.q c.k (by rw [q_eq_of_A hc.1]; omega)
            (bd.getD (c.a + c.k) .id) (clkSlice ψ c)).ofLp x -
          (clkSlice ψ c').ofLp (fun i => x ⟨i.val, by have := i.isLt; omega⟩)‖ ^ 2) (fun z => by
          simp only [WithLp.ofLp_sub, Pi.sub_apply, qubitsCast_apply, eQ, Equiv.arrowCongr_apply]
          rw [clkStepEquiv_eq_of_A_pos w0 bd c hc.1 hc.2]; congr 2)]
      let k0 : Fin c.q := ⟨c.k, by rw [q_eq_of_A hc.1]; omega⟩
      let k1 : Fin c.q := ⟨c.k + 1, by rw [q_eq_of_A hc.1]; omega⟩
      have hne01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
      let zeroBits : (Fin c.q → Bool) → (Fin c.q → Bool) := fun x =>
        Function.update (Function.update x k0 false) k1 false
      have hpart : ∀ g : (Fin c.q → Bool) → ℝ,
          (∑ x : Fin c.q → Bool, g x) =
          ∑ y : Fin c.q → Bool, if y k0 = false ∧ y k1 = false then
            ∑ r : Bool × Bool, g (Function.update (Function.update y k0 r.1) k1 r.2) else 0 := by
        intro g
        rw [← Finset.sum_filter, Finset.sum_sigma']
        symm
        refine Finset.sum_bij
          (fun p _ => Function.update (Function.update p.1 k0 p.2.1) k1 p.2.2)
          (fun _ _ => Finset.mem_univ _)
          (fun ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ heq => by
            have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).1).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).1).2
            dsimp only at h1 h2
            have hr1 : r₁.1 = r₂.1 := by
              have := congrFun heq k0; simpa [Function.update_of_ne hne01] using this
            have hr2 : r₁.2 = r₂.2 := by
              have := congrFun heq k1; simpa using this
            have hr : r₁ = r₂ := Prod.ext hr1 hr2
            have hy : y₁ = y₂ := by
              funext i
              by_cases hi0 : i = k0
              · rw [hi0, h1.1, h2.1]
              · by_cases hi1 : i = k1
                · rw [hi1, h1.2, h2.2]
                · have := congrFun heq i
                  simpa [Function.update_of_ne hi0, Function.update_of_ne hi1] using this
            exact Sigma.ext hy (heq_of_eq hr))
          (fun x _ => by
            refine ⟨⟨zeroBits x, (x k0, x k1)⟩,
              Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simp [zeroBits, Function.update_of_ne hne01], by simp [zeroBits]⟩,
                Finset.mem_univ _⟩, ?_⟩
            funext i
            by_cases hi0 : i = k0
            · rw [hi0, Function.update_of_ne hne01, Function.update_self]
            · by_cases hi1 : i = k1
              · rw [hi1, Function.update_self]
              · simp [zeroBits, Function.update_of_ne hi0, Function.update_of_ne hi1])
          (fun _ _ => rfl)
      rw [hpart]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [dite_eq_left (show c.k < c.q by rw [q_eq_of_A hc.1]; omega),
        dite_eq_left (show c.k + 1 < c.q by rw [q_eq_of_A hc.1]; omega)]
      by_cases hy : y k0 = false ∧ y k1 = false
      · rw [ite_eq_left hy, ite_eq_left hy]
        refine Finset.sum_congr rfl fun r _ => ?_
        refine congrArg (· ^ 2) (congrArg norm (congrArg₂ (· - ·) ?_ ?_))
        · have hdecomp : clkSlice ψ c = ∑ z : Fin c.q → Bool, (clkSlice ψ c).ofLp z • ket z := by
            ext w; simp [WithLp.ofLp_sum, Finset.sum_apply, ket_apply, Finset.sum_ite_eq]
          rw [hdecomp, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
          simp_rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, applyBond2_ket_apply,
            mul_ite, mul_zero]
          let y_r := Function.update (Function.update y k0 r.1) k1 r.2
          have hmatch (z : Fin c.q → Bool) :
              (∀ j : Fin c.q, j.val ≠ c.k → j.val ≠ c.k + 1 → y_r j = z j) ↔
              z = Function.update (Function.update y k0 (z k0)) k1 (z k1) := by
            constructor
            · intro h; funext j
              by_cases hj0 : j = k0
              · rw [hj0, Function.update_of_ne hne01, Function.update_self]
              · by_cases hj1 : j = k1
                · rw [hj1, Function.update_self]
                · rw [Function.update_of_ne hj1, Function.update_of_ne hj0]
                  have := h j (fun hv => hj0 (Fin.ext hv)) (fun hv => hj1 (Fin.ext hv))
                  simpa [y_r, Function.update_of_ne hj0, Function.update_of_ne hj1] using this.symm
            · intro hz j hj0 hj1
              have hne0 : j ≠ k0 := fun h => hj0 (congrArg Fin.val h)
              have hne1 : j ≠ k1 := fun h => hj1 (congrArg Fin.val h)
              rw [hz]; simp [y_r, Function.update_of_ne hne0, Function.update_of_ne hne1]
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun d _ => Function.update (Function.update y k0 d.1) k1 d.2)
            (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmatch _).mpr (by
              funext i; by_cases hi0 : i = k0
              · simp [hi0, Function.update_of_ne hne01]
              · by_cases hi1 : i = k1
                · simp [hi1]
                · simp [Function.update_of_ne hi0, Function.update_of_ne hi1])⟩)
            (fun d₁ _ d₂ _ heq => Prod.ext
              (by have := congrFun heq k0; simpa [Function.update_of_ne hne01] using this)
              (by have := congrFun heq k1; simpa using this))
            (fun z hz => ⟨(z k0, z k1), Finset.mem_univ _,
              ((hmatch z).mp (Finset.mem_filter.mp hz).2).symm⟩)
            (fun d _ => by
              have hbr := (t1_updatePair_encode c hc.1 hc.2 y).2.1 d.1 d.2
              have hne : (⟨c.k, by rw [q_eq_of_A hc.1]; omega⟩ : Fin c.q) ≠
                  ⟨c.k + 1, by rw [q_eq_of_A hc.1]; omega⟩ := by simp [Fin.ext_iff]
              simp only [clkSlice_apply, hbr, k0, k1, Function.update_self,
                Function.update_of_ne hne, Prod.mk.eta]
              rw [mul_comm])
        · have hbr := (t1_updatePair_encode c hc.1 hc.2 y).2.2 r.1 r.2
          simp only [clkSlice_apply, hbr]; rfl
      · rw [ite_eq_right hy, ite_eq_right hy]
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_sigma' (s := Finset.univ), Finset.sum_sigma' (s := Finset.univ.filter _)]
  refine sum_sigma_legalBase_eq (N := N) (S := S) Finset.univ (stA false) (stQ false) _ _ _
    ?_ ?_ ?_ ?_
  · intro j s c y _ heq
    have hjA : shapeOf (encodeClkConfig c y ⟨j.val, by omega⟩) = .A := by
      rw [heq, updatePair_left]; rfl
    have hjQ : shapeOf (encodeClkConfig c y ⟨j.val + 1, by omega⟩) = .Q := by
      rw [heq, updatePair_right]; rfl
    rw [shapeOf_encodeClkConfig] at hjA hjQ
    have hjp : j.val = c.a + c.k := by
      split_ifs at hjA with h1 h2 h3 h4
      dsimp only at h3; exact h3
    have hhA : c.h = .A := by
      simp only [hjp, show ¬(c.a + c.k < c.a) by omega, show ¬(c.a + c.k < c.a + c.k) by omega,
        ↓reduceIte] at hjA
      cases h' : c.h <;>
        simp_all [HeadKind.toShape_A, HeadKind.toShape_E, HeadKind.toShape_L, HeadKind.toShape_W]
    have hm1 : 1 ≤ c.m := by
      simp only [hjp, show ¬(c.a + c.k + 1 < c.a) by omega,
        show ¬(c.a + c.k + 1 < c.a + c.k) by omega,
        show c.a + c.k + 1 ≠ c.a + c.k by omega, ↓reduceIte] at hjQ
      split_ifs at hjQ with h4
      omega
    have hbr := (t1_updatePair_encode c hhA hm1 y).1
    have hy0 : y ⟨c.k, by rw [q_eq_of_A hhA]; omega⟩ = false := by
      have hidx : (⟨c.a + c.k, by have := c.hbound; omega⟩ : Fin M) = ⟨j.val, by omega⟩ :=
        Fin.ext hjp.symm
      have h1 : stA (y ⟨c.k, by rw [q_eq_of_A hhA]; omega⟩) = stA false := by
        rw [← hbr.1, hidx, heq, updatePair_left]
      simpa [bitOf_stA] using congrArg bitOf h1
    have hy1 : y ⟨c.k + 1, by rw [q_eq_of_A hhA]; omega⟩ = false := by
      have hidx : (⟨c.a + c.k + 1, by have := c.hbound; omega⟩ : Fin M) =
          ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h1 : stQ (y ⟨c.k + 1, by rw [q_eq_of_A hhA]; omega⟩) = stQ false := by
        rw [← hbr.2, hidx, heq, updatePair_right]
      simpa [bitOf_stQ] using congrArg bitOf h1
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhA, hm1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [dite_eq_left (show c.k < c.q by rw [q_eq_of_A hhA]; omega)]; exact hy0,
        by rw [dite_eq_left (show c.k + 1 < c.q by rw [q_eq_of_A hhA]; omega)]; exact hy1⟩⟩
  · intro j₁ j₂ s₁ s₂ c y _ _ heq₁ heq₂
    exact eq_of_updatePair_left_head (Or.inl rfl) heq₁ heq₂
  · intro c y hcy
    obtain ⟨hhA, hm1⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcy).1).2
    obtain ⟨hy0', hy1'⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcy).2).2
    dsimp only at hhA hm1 hy0' hy1'
    have hy0 : y ⟨c.k, by rw [q_eq_of_A hhA]; omega⟩ = false := by
      rwa [dite_eq_left (show c.k < c.q by rw [q_eq_of_A hhA]; omega)] at hy0'
    have hy1 : y ⟨c.k + 1, by rw [q_eq_of_A hhA]; omega⟩ = false := by
      rwa [dite_eq_left (show c.k + 1 < c.q by rw [q_eq_of_A hhA]; omega)] at hy1'
    have hbr := (t1_updatePair_encode c hhA hm1 y).1
    refine ⟨⟨c.a + c.k, by have := c.hbound; omega⟩, Finset.mem_univ _, ?_, ?_⟩
    · change encodeClkConfig c y ⟨c.a + c.k, _⟩ = stA false; rw [hbr.1, hy0]
    · change encodeClkConfig c y ⟨c.a + c.k + 1, _⟩ = stQ false; rw [hbr.2, hy1]
  · intro j s c y _ heq
    obtain ⟨hjp, hup⟩ := updatePair_eq_head_of_left_head (Or.inl rfl) heq
    refine Finset.sum_congr rfl fun r _ =>
      congrArg (· ^ 2) (congrArg norm (congrArg₂ (· - ·) ?_ (congrArg ψ.ofLp (hup ..))))
    refine Finset.sum_congr rfl fun d _ =>
      congrArg₂ (· * ·) (congrArg (fun k => (bd.getD k .id).toMatrix r d) hjp)
        (congrArg ψ.ofLp (hup ..))

theorem re_inner_propT2_sum_clk {N S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    {ψ : Qudits (S + N + 2) 12} (hψ : ψ ∈ clkKernelSubspace N S) :
    (∑ j : Fin (S + N + 1),
      RCLike.re ⟪ψ, evalTwoSiteTerm j.val (by omega)
        (if j.val < S + N + 2 - 2 then propT2Term else []) ψ⟫_ℂ) =
      (1 / 2 : ℝ) * ∑ c ∈ Finset.univ.filter
          (fun c : ClkConfig (S + N + 2) => c.h = .A ∧ c.m = 0 ∧ c.a + c.k + 1 < S + N + 2 - 1),
        match h : clkNext S c with
        | none => 0
        | some c' =>
            ‖qubitsCast (clkNext_q h).symm (clkStepEquiv S w0 bd c (clkSlice ψ c)) -
              clkSlice ψ c'‖ ^ 2 := by
  let M := S + N + 2
  have hsplit (j : Fin (S + N + 1)) :
      RCLike.re ⟪ψ, evalTwoSiteTerm j.val (Nat.succ_lt_succ j.isLt)
        (if j.val < M - 2 then propT2Term else []) ψ⟫_ℂ =
      if j.val < M - 2 then
        (1 / 2 : ℝ) * ∑ s ∈ (baseConfigs M j.val (Nat.succ_lt_succ j.isLt)).filter
          (fun s => IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stA false) stO)),
          ∑ b : Bool, ‖ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stA b) stO) -
            ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stD b) stE)‖ ^ 2
      else 0 := by
    split_ifs with hlt
    · rw [re_inner_propT2Term]; congr 1; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hl : IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stA false) stO)
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hAO : ¬IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stA b) stO) :=
          fun h => hl
            ((isClkLegal_trans_iff j.val (Nat.succ_lt_succ j.isLt) s (stA false) stO (stA b) stO
              (by decide) (by cases b <;> decide) (by cases b <;> decide)
              (fun x => by fin_cases x <;> cases b <;> decide) (fun _ => rfl)
              (fun _ => by cases b <;> decide) (fun _ => rfl)).mpr h)
        have hDE : ¬IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s (stD b) stE) :=
          fun h => hl
            ((isClkLegal_trans_iff j.val (Nat.succ_lt_succ j.isLt) s (stA false) stO (stD b) stE
              (by decide) (by cases b <;> decide) (by cases b <;> decide)
              (fun x => by fin_cases x <;> cases b <;> decide)
              (fun x => by fin_cases x <;> decide)
              (fun _ => by cases b <;> decide) (fun heq => by omega)).mpr h)
        simp [hψ _ hAO, hψ _ hDE]
    · simp [evalTwoSiteTerm_eq_sum]
  rw [Finset.sum_congr rfl fun j _ => hsplit j]
  rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_sigma']
  trans (∑ c ∈ Finset.univ.filter
      (fun c : ClkConfig M => c.h = .A ∧ c.m = 0 ∧ c.a + c.k + 1 < M - 1),
      ∑ y ∈ Finset.univ.filter (fun y : Fin c.q → Bool =>
          (if h0 : c.k < c.q then y ⟨c.k, h0⟩ else true) = false),
        ∑ b : Bool,
          ‖ψ.ofLp (updatePair (c.a + c.k) (by have := c.hbound; omega)
              (encodeClkConfig c y) (stA b) stO) -
            ψ.ofLp (updatePair (c.a + c.k) (by have := c.hbound; omega)
              (encodeClkConfig c y) (stD b) stE)‖ ^ 2)
  swap
  · refine Finset.sum_congr rfl fun c hc_mem => ?_
    have hc := (Finset.mem_filter.mp hc_mem).2
    symm
    let c' : ClkConfig M := ⟨c.a, c.k + 1, .E, 0, c.ha, (fun h => by cases h), (fun _ => rfl),
      by omega⟩
    have hnext : clkNext S c = some c' := clkNext_eq_of_A_zero c hc.1 hc.2.1 hc.2.2
    split
    · rename_i hnone; rw [hnext] at hnone; cases hnone
    · rename_i c'' hsome
      have hc'' : c'' = c' := Option.some.inj (hsome.symm.trans hnext); subst hc''
      have hstep : clkStepEquiv S w0 bd c = LinearIsometryEquiv.refl ℂ _ :=
        clkStepEquiv_eq_of_A_zero w0 bd c hc.1 hc.2.1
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
      let k0 : Fin c.q := ⟨c.k, by rw [q_eq_of_A hc.1]; omega⟩
      have hflt : (Finset.univ.filter fun y : Fin c.q → Bool =>
            (if h0 : c.k < c.q then y ⟨c.k, h0⟩ else true) = false) =
          Finset.univ.filter fun y : Fin c.q → Bool => y k0 = false := by
        refine Finset.filter_congr fun y _ => ?_
        rw [dite_eq_left (show c.k < c.q by rw [q_eq_of_A hc.1]; omega)]
      rw [hflt, Finset.sum_sigma']
      symm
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
          have hid := (id_trans_encode c c' hnext (by omega) (by rw [hc.1]; decide)
            (Function.update y k0 b)).1 hc.1 hc.2.1
          have hAO : updatePair (c.a + c.k) (by have := c.hbound; omega) (encodeClkConfig c y)
              (stA b) stO = encodeClkConfig c (Function.update y k0 b) := by
            funext i
            by_cases hi1 : i.val = c.a + c.k
            · have hi : i = ⟨c.a + c.k, by have := c.hbound; omega⟩ := Fin.ext hi1
              rw [hi, updatePair_left, encodeClkConfig_head_A c _ hc.1]
              congr 1; exact (Function.update_self k0 b y).symm
            · by_cases hi2 : i.val = c.a + c.k + 1
              · have hi : i = ⟨c.a + c.k + 1, by have := c.hbound; omega⟩ := Fin.ext hi2
                rw [hi, updatePair_right, encodeClkConfig_apply]
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                  dite_eq_right (by omega)]
              · rw [updatePair_other _ _ _ _ _ hi1 hi2, encodeClkConfig_apply,
                  encodeClkConfig_apply]
                split_ifs with h1 h2 h3 h4
                · rfl
                · congr 1
                  have hne : (⟨i.val - c.a, by rw [ClkConfig.q_eq]; omega⟩ : Fin c.q) ≠ k0 := by
                    simp [k0, Fin.ext_iff]; omega
                  rw [Function.update_of_ne hne]
                · omega
                · omega
                · rfl
          have hDE : updatePair (c.a + c.k) (by have := c.hbound; omega) (encodeClkConfig c y)
              (stD b) stE =
              encodeClkConfig c' (fun i =>
                Function.update y k0 b ⟨i.val, by have := i.isLt; omega⟩) := by
            rw [← hid.2.2, ← hAO, updatePair_idem]; simp [k0]
          rw [hAO, hDE])
  rw [Finset.sum_sigma' (s := Finset.univ.filter _)]
  refine sum_sigma_legalBase_eq (N := N) (S := S)
    (Finset.univ.filter fun j : Fin (S + N + 1) => j.val < M - 2) (stA false) stO _ _ _
    ?_ ?_ ?_ ?_
  · intro j s c y hj heq
    have hjlt := (Finset.mem_filter.mp hj).2
    have hjA : shapeOf (encodeClkConfig c y ⟨j.val, by omega⟩) = .A := by
      rw [heq, updatePair_left]; rfl
    have hjO : shapeOf (encodeClkConfig c y ⟨j.val + 1, by omega⟩) = .O := by
      rw [heq, updatePair_right]; rfl
    rw [shapeOf_encodeClkConfig] at hjA hjO
    have hjp : j.val = c.a + c.k := by
      split_ifs at hjA with h1 h2 h3 h4
      dsimp only at h3; exact h3
    have hhA : c.h = .A := by
      simp only [hjp, show ¬(c.a + c.k < c.a) by omega, show ¬(c.a + c.k < c.a + c.k) by omega,
        ↓reduceIte] at hjA
      cases h' : c.h <;>
        simp_all [HeadKind.toShape_A, HeadKind.toShape_E, HeadKind.toShape_L, HeadKind.toShape_W]
    have hm0 : c.m = 0 := by
      simp only [hjp, show ¬(c.a + c.k + 1 < c.a) by omega,
        show ¬(c.a + c.k + 1 < c.a + c.k) by omega,
        show c.a + c.k + 1 ≠ c.a + c.k by omega, ↓reduceIte] at hjO
      split_ifs at hjO with h4
      omega
    have hy0 : y ⟨c.k, by rw [q_eq_of_A hhA]; omega⟩ = false := by
      have hidx : (⟨c.a + c.k, by have := c.hbound; omega⟩ : Fin M) = ⟨j.val, by omega⟩ :=
        Fin.ext hjp.symm
      have h1 : encodeClkConfig c y ⟨c.a + c.k, by have := c.hbound; omega⟩ = stA false := by
        rw [hidx, heq, updatePair_left]
      rw [encodeClkConfig_head_A c y hhA] at h1
      simpa [bitOf_stA] using congrArg bitOf h1
    have hlt' : c.a + c.k + 1 < M - 1 := by dsimp only [M] at hjlt ⊢; omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhA, hm0, hlt'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [dite_eq_left (show c.k < c.q by rw [q_eq_of_A hhA]; omega)]; exact hy0⟩⟩
  · intro j₁ j₂ s₁ s₂ c y _ _ heq₁ heq₂
    exact eq_of_updatePair_left_head (Or.inl rfl) heq₁ heq₂
  · intro c y hcy
    obtain ⟨hhA, hm0, hlt⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcy).1).2
    have hy0' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcy).2).2
    dsimp only at hhA hm0 hlt hy0'
    have hy0 : y ⟨c.k, by rw [q_eq_of_A hhA]; omega⟩ = false := by
      rwa [dite_eq_left (show c.k < c.q by rw [q_eq_of_A hhA]; omega)] at hy0'
    refine ⟨⟨c.a + c.k, by have := c.hbound; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [M] at hlt ⊢; omega⟩, ?_, ?_⟩
    · change encodeClkConfig c y ⟨c.a + c.k, _⟩ = stA false
      rw [encodeClkConfig_head_A c y hhA, hy0]
    · rw [encodeClkConfig_apply]; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]
  · intro j s c y _ heq
    obtain ⟨_, hup⟩ := updatePair_eq_head_of_left_head (Or.inl rfl) heq
    simp_rw [hup]
-- Helper for T3 (`c.h = .E`), T4 (`c.h = .L ∧ 1 ≤ c.k`), T5 (`c.h = .L ∧ c.k = 0`),
-- and T6 (`c.h = .W ∧ 1 ≤ c.m ∧ c.a < S`).

theorem re_inner_propT3_sum_clk {N S : ℕ} (w0 : List Gate1Op) (bd : List Bond2Op)
    {ψ : Qudits (S + N + 2) 12} (hψ : ψ ∈ clkKernelSubspace N S) :
    (∑ j : Fin (S + N + 1),
      RCLike.re ⟪ψ, evalTwoSiteTerm j.val (by omega) propT3Term ψ⟫_ℂ) =
      (1 / 2 : ℝ) * ∑ c ∈ Finset.univ.filter (fun c : ClkConfig (S + N + 2) => c.h = .E),
        match h : clkNext S c with
        | none => 0
        | some c' =>
            ‖qubitsCast (clkNext_q h).symm (clkStepEquiv S w0 bd c (clkSlice ψ c)) -
              clkSlice ψ c'‖ ^ 2 := by
  let M := S + N + 2
  simp_rw [re_inner_propT3Term]
  rw [← Finset.mul_sum]; congr 1
  have hleg (j : Fin (S + N + 1)) :
      (∑ s ∈ baseConfigs M j.val (Nat.succ_lt_succ j.isLt),
        ‖ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stE stO) -
          ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stL stO)‖ ^ 2) =
      ∑ s ∈ (baseConfigs M j.val (Nat.succ_lt_succ j.isLt)).filter
        (fun s => IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stE stO)),
        ‖ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stE stO) -
          ψ.ofLp (updatePair j.val (Nat.succ_lt_succ j.isLt) s stL stO)‖ ^ 2 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hl : IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stE stO)
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl]
      have hLO : ¬IsClkLegal M (updatePair j.val (Nat.succ_lt_succ j.isLt) s stL stO) :=
        fun h => hl
          ((isClkLegal_trans_iff j.val (Nat.succ_lt_succ j.isLt) s stE stO stL stO (by decide)
            (by decide) (by decide) (fun x => by fin_cases x <;> decide) (fun _ => rfl)
            (fun _ => rfl) (fun _ => rfl)).mpr h)
      simp [hψ _ hl, hψ _ hLO]
  rw [Finset.sum_congr rfl fun j _ => hleg j]; rw [Finset.sum_sigma']
  trans (∑ c ∈ Finset.univ.filter (fun c : ClkConfig M => c.h = .E),
      ∑ y : Fin c.q → Bool,
        ‖ψ.ofLp (updatePair (c.a + c.k) (by have := c.hbound; omega)
            (encodeClkConfig c y) stE stO) -
          ψ.ofLp (updatePair (c.a + c.k) (by have := c.hbound; omega)
            (encodeClkConfig c y) stL stO)‖ ^ 2)
  swap
  · refine Finset.sum_congr rfl fun c hc_mem => ?_
    have hc := (Finset.mem_filter.mp hc_mem).2
    symm
    let c' : ClkConfig M := ⟨c.a, c.k, .L, 0, c.ha, (fun h => by cases h), (fun h => by cases h),
      by have := c.hbound; omega⟩
    have hnext : clkNext S c = some c' := clkNext_eq_of_E c hc
    split
    · rename_i hnone; rw [hnext] at hnone; cases hnone
    · rename_i c'' hsome
      have hc'' : c'' = c' := Option.some.inj (hsome.symm.trans hnext); subst hc''
      have hstep : clkStepEquiv S w0 bd c = LinearIsometryEquiv.refl ℂ _ :=
        clkStepEquiv_eq_of_E w0 bd c hc
      rw [hstep, LinearIsometryEquiv.coe_refl, id_eq, EuclideanSpace.norm_sq_eq]
      have hq : c.q = c'.q := (clkNext_q hsome).symm
      let eQ : (Fin c'.q → Bool) ≃ (Fin c.q → Bool) :=
        Equiv.arrowCongr (finCongr hq.symm) (Equiv.refl Bool)
      refine Fintype.sum_equiv eQ _ _ fun z => ?_
      have hid := (id_trans_encode c c' hnext (by rw [hc]; simp) (by rw [hc]; decide) (eQ z)).2.1
        hc
      have hEO : updatePair (c.a + c.k) (by have := c.hbound; omega)
          (encodeClkConfig c (eQ z)) stE stO = encodeClkConfig c (eQ z) := by
        rw [← hid.1, ← hid.2.1, updatePair_self]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, qubitsCast_apply, clkSlice_apply,
        hEO, hid.2.2, eQ, Equiv.arrowCongr_apply]
      congr 3
  rw [Finset.sum_sigma']
  refine sum_sigma_legalBase_eq (N := N) (S := S) Finset.univ stE stO _ _ _ ?_ ?_ ?_ ?_
  · intro j s c y _ heq
    have hjE : shapeOf (encodeClkConfig c y ⟨j.val, by omega⟩) = .E := by
      rw [heq, updatePair_left]; rfl
    rw [shapeOf_encodeClkConfig] at hjE
    have hhE : c.h = .E := by
      split_ifs at hjE
      cases h' : c.h <;>
        simp_all [HeadKind.toShape_A, HeadKind.toShape_E, HeadKind.toShape_L, HeadKind.toShape_W]
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhE⟩,
      Finset.mem_univ _⟩
  · intro j₁ j₂ s₁ s₂ c y _ _ heq₁ heq₂
    exact eq_of_updatePair_left_head (Or.inr rfl) heq₁ heq₂
  · intro c y hcy
    have hhE := (Finset.mem_filter.mp (Finset.mem_sigma.mp hcy).1).2
    dsimp only at hhE
    have hm0 := c.hE hhE
    refine ⟨⟨c.a + c.k, by have := c.hbound; omega⟩, Finset.mem_univ _,
      encodeClkConfig_head_E c y hhE, ?_⟩
    rw [encodeClkConfig_apply]; dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega)]
  · intro j s c y _ heq
    obtain ⟨_, hup⟩ := updatePair_eq_head_of_left_head (Or.inr rfl) heq
    simp_rw [hup]

end Papers.arxiv_0810_4840
