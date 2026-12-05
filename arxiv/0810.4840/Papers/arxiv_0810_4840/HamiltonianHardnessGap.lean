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

public import Papers.arxiv_0810_4840.HamiltonianHardnessProp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path Decomposition, History Subspace, and `1 / (16 M^4)` Spectral Gap

Decomposes `ClkConfig (S + N + 2)` into disjoint simple paths under `clkNext`, constructs the
`2^N`-dimensional history subspace `histSubspace ⊆ clkKernelSubspace N S` via `histEmb`, shows
`evalHPWClk` vanishes on `histSubspace`, and proves its `1 / (16 M^4)` spectral gap on
`(histSubspace)ᗮ`.

## Main definitions

- `CompId`, `compPath`, `compUnitary`, `validUnitary`, `histEmb`, `histSubspace`, `evalHPWClk`.

## Main results

- `compPath_bijective`, `clkWidthPenalty_valid`, `exists_pinned_of_ne_valid`.
- `evalHPWClk_eq_zero_of_mem_hist`, `re_inner_evalHPWClk_ge`.
-/

public section

namespace Papers.arxiv_0810_4840

open Cslib Cslib.Quantum Finset
open scoped BigOperators InnerProductSpace


section PathDecomposition

/-- Single round configuration at round index `a`, qubit count `q ≥ 1`, step `r < 2 q + 3`
(for a full round with `a + q + 1 < M`) or `r < q` (for a boundary round with `a + q < M`). -/
@[expose] def roundConfig {M : ℕ} (a q r : ℕ) (ha : 1 ≤ a) (hq : 1 ≤ q)
    (hfull : if r < q then a + q < M else a + q + 1 < M ∧ r < 2 * q + 3) : ClkConfig M :=
  if h1 : r < q then
    ⟨a, r, .A, q - 1 - r, ha, (fun h => by cases h), (fun h => by cases h),
      by simp only [h1, ↓reduceIte] at hfull; omega⟩
  else if h2 : r = q then
    ⟨a, q, .E, 0, ha, (fun h => by cases h), (fun _ => rfl),
      by simp only [h1, ↓reduceIte] at hfull; omega⟩
  else if h3 : r < 2 * q + 2 then
    ⟨a, 2 * q + 1 - r, .L, r - (q + 1), ha, (fun h => by cases h), (fun h => by cases h),
      by simp only [h1, ↓reduceIte] at hfull; omega⟩
  else
    ⟨a, 0, .W, q, ha, (fun _ => rfl), (fun h => by cases h),
      by simp only [h1, ↓reduceIte] at hfull; omega⟩

/-- Explicit piecewise formula for `roundConfig`. -/
theorem roundConfig_eq {M : ℕ} (a q r : ℕ) (ha : 1 ≤ a) (hq : 1 ≤ q)
    (hfull : if r < q then a + q < M else a + q + 1 < M ∧ r < 2 * q + 3) :
    roundConfig (M := M) a q r ha hq hfull =
      if h1 : r < q then
        ⟨a, r, .A, q - 1 - r, ha, (fun h => by cases h), (fun h => by cases h),
          by simp only [h1, ↓reduceIte] at hfull; omega⟩
      else if h2 : r = q then
        ⟨a, q, .E, 0, ha, (fun h => by cases h), (fun _ => rfl),
          by simp only [h1, ↓reduceIte] at hfull; omega⟩
      else if h3 : r < 2 * q + 2 then
        ⟨a, 2 * q + 1 - r, .L, r - (q + 1), ha, (fun h => by cases h), (fun h => by cases h),
          by simp only [h1, ↓reduceIte] at hfull; omega⟩
      else
        ⟨a, 0, .W, q, ha, (fun _ => rfl), (fun h => by cases h),
          by simp only [h1, ↓reduceIte] at hfull; omega⟩ := rfl

theorem roundConfig_q {M : ℕ} (a q r : ℕ) (ha : 1 ≤ a) (hq : 1 ≤ q) (hfull) :
    (roundConfig (M := M) a q r ha hq hfull).q = q := by
  unfold roundConfig; rw [ClkConfig.q_eq]
  by_cases h1 : r < q
  · rw [dite_eq_left h1]; dsimp only; simp only [↓reduceIte]; omega
  · rw [dite_eq_right h1]
    by_cases h2 : r = q
    · rw [dite_eq_left h2]; dsimp only; simp only [reduceCtorEq, ↓reduceIte]; omega
    · rw [dite_eq_right h2]
      by_cases h3 : r < 2 * q + 2
      · rw [dite_eq_left h3]; dsimp only; simp only [reduceCtorEq, ↓reduceIte]; omega
      · rw [dite_eq_right h3]; dsimp only; simp only [reduceCtorEq, ↓reduceIte]; omega

theorem roundConfig_a {M : ℕ} (a q r : ℕ) (ha : 1 ≤ a) (hq : 1 ≤ q) (hfull) :
    (roundConfig (M := M) a q r ha hq hfull).a = a := by
  unfold roundConfig; split_ifs <;> rfl

/-- Step `r` within round `a` of a configuration `c : ClkConfig M` with `c.q ≥ 1`. -/
@[expose] def roundStep {M : ℕ} (c : ClkConfig M) : ℕ :=
  match c.h with
  | .A => c.k
  | .E => c.q
  | .L => c.q + 1 + c.m
  | .W => 2 * c.q + 2

/-- `roundStep` for an `.A`-head configuration. -/
theorem roundStep_of_A {M : ℕ} {c : ClkConfig M} (h : c.h = .A) : roundStep c = c.k := by
  unfold roundStep; rw [h]

/-- `roundStep` for a `.W`-head configuration. -/
theorem roundStep_of_W {M : ℕ} {c : ClkConfig M} (h : c.h = .W) : roundStep c = 2 * c.q + 2 := by
  unfold roundStep; rw [h]

theorem roundStep_bound {M : ℕ} (c : ClkConfig M) (hq : 1 ≤ c.q) :
    if roundStep c < c.q then c.a + c.q < M else c.a + c.q + 1 < M ∧ roundStep c < 2 * c.q + 3 := by
  have hqeq : c.q = c.k + c.m + (if c.h = .A then 1 else 0) := ClkConfig.q_eq c
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  unfold roundStep
  cases h
  · dsimp only at hqeq ⊢; simp only [↓reduceIte] at hqeq; rw [ite_eq_left (by omega)]; omega
  · have hm0 := hE rfl; subst hm0
    dsimp only at hqeq ⊢; simp only [reduceCtorEq, ↓reduceIte] at hqeq
    rw [ite_eq_right (by omega)]; omega
  · dsimp only at hqeq ⊢; simp only [reduceCtorEq, ↓reduceIte] at hqeq
    rw [ite_eq_right (by omega)]; omega
  · have hk0 := hW rfl; subst hk0
    dsimp only at hqeq ⊢; simp only [reduceCtorEq, ↓reduceIte] at hqeq
    rw [ite_eq_right (by omega)]; omega

private theorem roundConfig_congr {M a₁ a₂ q₁ q₂ r₁ r₂ : ℕ}
    (ha : a₁ = a₂) (hq : q₁ = q₂) (hr : r₁ = r₂)
    (ha₁ hq₁ hfull₁ ha₂ hq₂ hfull₂) :
    roundConfig (M := M) a₁ q₁ r₁ ha₁ hq₁ hfull₁ =
      roundConfig (M := M) a₂ q₂ r₂ ha₂ hq₂ hfull₂ := by
  subst ha hq hr; rfl

theorem roundConfig_roundStep {M : ℕ} (c : ClkConfig M) (hq : 1 ≤ c.q) :
    roundConfig c.a c.q (roundStep c) c.ha hq (roundStep_bound c hq) = c := by
  have hqeq : c.q = c.k + c.m + (if c.h = .A then 1 else 0) := ClkConfig.q_eq c
  rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
  dsimp only at hqeq
  cases h
  · simp only [↓reduceIte] at hqeq
    have hs' : roundStep (⟨a, k, .A, m, ha, hW, hE, hb⟩ : ClkConfig M) = k := rfl
    rw [roundConfig_congr (M := M) rfl hqeq hs' ha hq (roundStep_bound _ hq) ha
      (by omega) (by rw [ite_eq_left (by omega)]; omega)]
    unfold roundConfig; rw [dite_eq_left (by omega)]
    exact ClkConfig.ext rfl rfl rfl (by dsimp only; omega)
  · have hm0 := hE rfl; subst hm0
    simp only [reduceCtorEq, ↓reduceIte, add_zero] at hqeq
    have hs' : roundStep (⟨a, k, .E, 0, ha, hW, hE, hb⟩ : ClkConfig M) = k := by
      unfold roundStep; exact hqeq
    rw [roundConfig_congr (M := M) rfl hqeq hs' ha hq (roundStep_bound _ hq) ha
      (by omega) (by rw [ite_eq_right (by omega)]; omega)]
    unfold roundConfig; rw [dite_eq_right (by omega), dite_eq_left rfl]
  · simp only [reduceCtorEq, ↓reduceIte, add_zero] at hqeq
    have hs' : roundStep (⟨a, k, .L, m, ha, hW, hE, hb⟩ : ClkConfig M) = k + m + 1 + m := by
      unfold roundStep; dsimp only; omega
    rw [roundConfig_congr (M := M) rfl hqeq hs' ha hq (roundStep_bound _ hq) ha
      (by omega) (by rw [ite_eq_right (by omega)]; omega)]
    unfold roundConfig
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    ext <;> dsimp only <;> omega
  · have hk0 := hW rfl; subst hk0
    simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero] at hqeq
    have hs' : roundStep (⟨a, 0, .W, m, ha, hW, hE, hb⟩ : ClkConfig M) = 2 * m + 2 := by
      unfold roundStep; dsimp only; omega
    rw [roundConfig_congr (M := M) rfl hqeq hs' ha hq (roundStep_bound _ hq) ha
      (by omega) (by rw [ite_eq_right (by omega)]; omega)]
    unfold roundConfig
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

theorem roundStep_roundConfig {M : ℕ} (a q r : ℕ) (ha : 1 ≤ a) (hq : 1 ≤ q) (hfull) :
    roundStep (roundConfig (M := M) a q r ha hq hfull) = r := by
  unfold roundStep roundConfig; simp only [ClkConfig.q_eq]
  by_cases h1 : r < q
  · rw [dite_eq_left h1]
  · rw [dite_eq_right h1]
    by_cases h2 : r = q
    · rw [dite_eq_left h2]; dsimp only; simp only [reduceCtorEq, ↓reduceIte]; omega
    · rw [dite_eq_right h2]
      by_cases h3 : r < 2 * q + 2
      · rw [dite_eq_left h3]; dsimp only; simp only [reduceCtorEq, ↓reduceIte]; omega
      · rw [dite_eq_right h3]; dsimp only; simp only [reduceCtorEq, ↓reduceIte]
        simp only [h1, ↓reduceIte] at hfull; omega

theorem clkNext_roundConfig_step {M : ℕ} (S a q r : ℕ) (ha : 1 ≤ a) (hq : 1 ≤ q)
    (h1 : if r < q then a + q < M else a + q + 1 < M ∧ r < 2 * q + 3)
    (h2 : if r + 1 < q then a + q < M else a + q + 1 < M ∧ r + 1 < 2 * q + 3) :
    clkNext S (roundConfig (M := M) a q r ha hq h1) =
      some (roundConfig (M := M) a q (r + 1) ha hq h2) := by
  unfold roundConfig
  by_cases hr1 : r + 1 < q
  · have hr : r < q := by omega
    simp only [hr, hr1, ↓reduceDIte]
    rw [clkNext_eq_of_A_pos _ rfl (by dsimp only; omega)]
    congr 1
  · by_cases hr : r < q
    · have hreq : r + 1 = q := by omega
      simp only [hr, hreq, show ¬(q < q) by omega, ↓reduceDIte]
      simp only [hr1, ↓reduceIte] at h2
      rw [clkNext_eq_of_A_zero _ rfl (by dsimp only; omega) (by dsimp only; omega)]
      congr 1; exact ClkConfig.ext rfl (by dsimp only; omega) rfl rfl
    · by_cases hreq : r = q
      · subst hreq
        simp only [show ¬(r < r) by omega, show ¬(r + 1 < r) by omega,
          show ¬(r + 1 = r) by omega, show r + 1 < 2 * r + 2 by omega, ↓reduceDIte]
        rw [clkNext_eq_of_E _ rfl]
        congr 1; exact ClkConfig.ext rfl (by dsimp only; omega) rfl (by dsimp only; omega)
      · by_cases hr3 : r + 1 < 2 * q + 2
        · have hr3' : r < 2 * q + 2 := by omega
          simp only [hr, hr1, hreq, hr3, hr3', ↓reduceDIte, show ¬(r + 1 = q) by omega]
          rw [clkNext_eq_of_L_pos _ rfl (by dsimp only; omega)]
          congr 1; exact ClkConfig.ext rfl (by dsimp only; omega) rfl (by dsimp only; omega)
        · have hr3' : r < 2 * q + 2 := by simp only [hr1, ↓reduceIte] at h2; omega
          simp only [hr, hr1, hreq, hr3, hr3', ↓reduceDIte, show ¬(r + 1 = q) by omega]
          rw [clkNext_eq_of_L_zero _ rfl (by dsimp only; omega)]
          congr 1; exact ClkConfig.ext rfl rfl rfl (by dsimp only; omega)

theorem clkNext_roundConfig_wrap {M : ℕ} (S a q : ℕ) (ha : 1 ≤ a) (hq : 1 ≤ q)
    (haS : a < S) (hfull : a + q + 1 < M) :
    clkNext S (roundConfig (M := M) a q (2 * q + 2) ha hq
        (by rw [ite_eq_right (by omega)]; omega)) =
      some (roundConfig (M := M) (a + 1) q 0 (by omega) hq
        (by rw [ite_eq_left (by omega)]; omega)) := by
  unfold roundConfig
  simp only [show ¬(2 * q + 2 < q) by omega, show ¬(2 * q + 2 = q) by omega,
    show ¬(2 * q + 2 < 2 * q + 2) by omega, show (0 : ℕ) < q by omega, ↓reduceDIte]
  rw [clkNext_eq_of_W_pos _ rfl hq haS]
  congr 1

/-- Index of all connected path components of `ClkConfig (S + N + 2)`. -/
inductive CompId (N S : ℕ) : Type
  | valid
  | zeroQ (aOff : Fin (S + N))
  | smallLow (qOff : Fin (N - 1))
  | upperRound (qOff : Fin N) (aOff : Fin (N - qOff.val))
  | largeQ (qOff : Fin S)
  deriving DecidableEq

/-- Explicit equivalence exhibiting `CompId N S` as a finite sum of `Fin` types. -/
def compIdEquiv (N S : ℕ) :
    CompId N S ≃ Unit ⊕ Fin (S + N) ⊕ Fin (N - 1) ⊕ (Σ q : Fin N, Fin (N - q.val)) ⊕ Fin S where
  toFun
    | .valid => Sum.inl ()
    | .zeroQ a => Sum.inr (Sum.inl a)
    | .smallLow q => Sum.inr (Sum.inr (Sum.inl q))
    | .upperRound q a => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨q, a⟩)))
    | .largeQ q => Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))
  invFun
    | Sum.inl () => .valid
    | Sum.inr (Sum.inl a) => .zeroQ a
    | Sum.inr (Sum.inr (Sum.inl q)) => .smallLow q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨q, a⟩))) => .upperRound q a
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) => .largeQ q
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | a | q | ⟨q, a⟩ | q <;> rfl

instance instFintypeCompId (N S : ℕ) : Fintype (CompId N S) :=
  Fintype.ofEquiv _ (compIdEquiv N S).symm

/-- Number of data qubits `q` shared by every configuration in component `k`. -/
@[expose] def compQ {N S : ℕ} : CompId N S → ℕ
  | .valid => N
  | .zeroQ _ => 0
  | .smallLow qOff => qOff.val + 1
  | .upperRound qOff _ => qOff.val + 1
  | .largeQ qOff => N + 1 + qOff.val

/-- Data qubit count of the `.valid` component is `N`. -/
theorem compQ_valid {N S : ℕ} : compQ (N := N) (S := S) .valid = N := rfl

/-- Path length (number of vertices) of component `k`. -/
@[expose] def compLen (N S : ℕ) : CompId N S → ℕ
  | .valid => S * (2 * N + 3)
  | .zeroQ _ => 3
  | .smallLow qOff => S * (2 * (qOff.val + 1) + 3)
  | .upperRound qOff aOff =>
      if aOff.val + 1 < N - qOff.val then 2 * (qOff.val + 1) + 3 else qOff.val + 1
  | .largeQ qOff => (S - 1 - qOff.val) * (2 * (N + 1 + qOff.val) + 3) + (N + 1 + qOff.val)

/-- Path length of the `.valid` component is `S * (2 * N + 3)`. -/
theorem compLen_valid (N S : ℕ) : compLen N S .valid = S * (2 * N + 3) := rfl

theorem compLen_pos {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S) (k : CompId N S) :
    1 ≤ compLen N S k := by
  cases k with
  | valid => dsimp only [compLen]; nlinarith
  | zeroQ _ => dsimp only [compLen]; omega
  | smallLow _ => dsimp only [compLen]; nlinarith
  | upperRound _ _ => dsimp only [compLen]; split_ifs <;> omega
  | largeQ _ => dsimp only [compLen]; omega

theorem compLen_le_two_mul_sq {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S) (k : CompId N S) :
    compLen N S k ≤ 2 * (S + N + 2) ^ 2 := by
  cases k with
  | valid => dsimp only [compLen]; nlinarith
  | zeroQ _ => dsimp only [compLen]; nlinarith
  | smallLow qOff =>
      dsimp only [compLen]
      have hq : qOff.val + 1 ≤ N := by have := qOff.isLt; omega
      nlinarith
  | upperRound qOff _ => dsimp only [compLen]; have := qOff.isLt; split_ifs <;> nlinarith
  | largeQ qOff =>
      dsimp only [compLen]; have hlt := qOff.isLt
      have h1 : S - 1 - qOff.val ≤ S := by omega
      have h2 : N + 1 + qOff.val ≤ S + N := by omega
      nlinarith

/-- Explicit `t`-th configuration along component `k` (`t < compLen N S k`). -/
@[expose] def compPath {N S : ℕ} (hN : 2 ≤ N) (k : CompId N S) (t : Fin (compLen N S k)) :
    ClkConfig (S + N + 2) :=
  match k, t with
  | .valid, t =>
      roundConfig (1 + t.val / (2 * N + 3)) N (t.val % (2 * N + 3))
        (Nat.le_add_right 1 _) (by omega) (by
        have hlt : t.val < S * (2 * N + 3) := t.isLt
        have hq : t.val / (2 * N + 3) < S := Nat.div_lt_of_lt_mul (by nlinarith)
        have hr : t.val % (2 * N + 3) < 2 * N + 3 := Nat.mod_lt _ (by omega)
        split_ifs <;> omega)
  | .zeroQ aOff, ⟨0, _⟩ =>
      ⟨aOff.val + 1, 0, .E, 0, by omega, (fun h => by cases h), (fun _ => rfl),
        by have := aOff.isLt; omega⟩
  | .zeroQ aOff, ⟨1, _⟩ =>
      ⟨aOff.val + 1, 0, .L, 0, by omega, (fun h => by cases h), (fun h => by cases h),
        by have := aOff.isLt; omega⟩
  | .zeroQ aOff, ⟨_, _⟩ =>
      ⟨aOff.val + 1, 0, .W, 0, by omega, (fun _ => rfl), (fun h => by cases h),
        by have := aOff.isLt; omega⟩
  | .smallLow qOff, t =>
      roundConfig (1 + t.val / (2 * (qOff.val + 1) + 3)) (qOff.val + 1)
        (t.val % (2 * (qOff.val + 1) + 3)) (Nat.le_add_right 1 _) (by omega) (by
        have hlt : t.val < S * (2 * (qOff.val + 1) + 3) := t.isLt
        have hqlt := qOff.isLt
        have hdiv : t.val / (2 * (qOff.val + 1) + 3) < S := Nat.div_lt_of_lt_mul (by nlinarith)
        have hr : t.val % (2 * (qOff.val + 1) + 3) < 2 * (qOff.val + 1) + 3 :=
          Nat.mod_lt _ (by omega)
        split_ifs <;> omega)
  | .upperRound qOff aOff, t =>
      roundConfig (S + 1 + aOff.val) (qOff.val + 1) t.val (by omega) (by omega) (by
        have hlt := t.isLt; dsimp only [compLen] at hlt
        have hqlt := qOff.isLt; have halt := aOff.isLt
        split_ifs at hlt ⊢ <;> omega)
  | .largeQ qOff, t =>
      roundConfig (1 + t.val / (2 * (N + 1 + qOff.val) + 3)) (N + 1 + qOff.val)
        (t.val % (2 * (N + 1 + qOff.val) + 3)) (Nat.le_add_right 1 _) (by omega) (by
        have hlt : t.val < (S - 1 - qOff.val) * (2 * (N + 1 + qOff.val) + 3) +
            (N + 1 + qOff.val) := t.isLt
        have hqlt := qOff.isLt
        have hr : t.val % (2 * (N + 1 + qOff.val) + 3) < 2 * (N + 1 + qOff.val) + 3 :=
          Nat.mod_lt _ (by omega)
        have hdiv_le : t.val / (2 * (N + 1 + qOff.val) + 3) ≤ S - 1 - qOff.val := by
          have h1 : t.val < (2 * (N + 1 + qOff.val) + 3) * (S - 1 - qOff.val + 1) := by nlinarith
          have h2 := Nat.div_lt_of_lt_mul h1
          omega
        by_cases hlast : t.val / (2 * (N + 1 + qOff.val) + 3) = S - 1 - qOff.val
        · have hrmod : t.val % (2 * (N + 1 + qOff.val) + 3) < N + 1 + qOff.val := by
            have hd := Nat.div_add_mod t.val (2 * (N + 1 + qOff.val) + 3)
            rw [hlast] at hd; nlinarith
          rw [ite_eq_left hrmod]; omega
        · split_ifs <;> omega)

/-- Explicit formula for `compPath` on the `.valid` component. -/
theorem compPath_valid {N S : ℕ} (hN : 2 ≤ N) (t : Fin (compLen N S .valid)) :
    compPath hN .valid t =
      roundConfig (1 + t.val / (2 * N + 3)) N (t.val % (2 * N + 3))
        (Nat.le_add_right 1 _) (by omega) (by
        have hlt : t.val < S * (2 * N + 3) := t.isLt
        have hq : t.val / (2 * N + 3) < S := Nat.div_lt_of_lt_mul (by nlinarith)
        have hr : t.val % (2 * N + 3) < 2 * N + 3 := Nat.mod_lt _ (by omega)
        split_ifs <;> omega) := rfl

theorem compPath_q {N S : ℕ} (hN : 2 ≤ N) (k : CompId N S) (t : Fin (compLen N S k)) :
    (compPath hN k t).q = compQ k := by
  cases k with
  | valid => dsimp only [compPath]; exact roundConfig_q ..
  | zeroQ aOff =>
      rcases t with ⟨v, hv⟩; dsimp only [compLen] at hv
      match v with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | v + 3 => omega
  | smallLow qOff => dsimp only [compPath]; exact roundConfig_q ..
  | upperRound qOff aOff => dsimp only [compPath]; exact roundConfig_q ..
  | largeQ qOff => dsimp only [compPath]; exact roundConfig_q ..

theorem clkNext_compPath {N S : ℕ} (hN : 2 ≤ N) (k : CompId N S)
    (t : ℕ) (ht : t + 1 < compLen N S k) :
    clkNext S (compPath hN k ⟨t, by omega⟩) = some (compPath hN k ⟨t + 1, ht⟩) := by
  cases k with
  | valid =>
      dsimp only [compPath]
      let per := 2 * N + 3
      by_cases hwrap : t % per + 1 < per
      · have h1 := Nat.div_add_mod t per
        have h2 : t + 1 = (t % per + 1) + per * (t / per) := by omega
        have hdiv : (t + 1) / per = t / per := by
          rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hwrap, zero_add]
        have hmod : (t + 1) % per = t % per + 1 := by
          rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
        have hstep := clkNext_roundConfig_step (M := S + N + 2) S (1 + t / per) N (t % per)
          (Nat.le_add_right 1 _) (by omega)
          (by dsimp only [compLen] at ht
              have : t / per < S := Nat.div_lt_of_lt_mul (by dsimp only [per]; nlinarith)
              split_ifs <;> omega)
          (by dsimp only [compLen] at ht
              have : t / per < S := Nat.div_lt_of_lt_mul (by dsimp only [per]; nlinarith)
              split_ifs <;> omega)
        simpa only [per, hdiv, hmod] using hstep
      · have hrmax : t % per = 2 * N + 2 := by have := Nat.mod_lt t (by omega : 0 < per); omega
        have h1 := Nat.div_add_mod t per
        have h2 : t + 1 = per * (t / per + 1) := by dsimp only [per] at h1 hrmax ⊢; nlinarith
        have hdiv : (t + 1) / per = t / per + 1 := by rw [h2, Nat.mul_div_right _ (by omega)]
        have hmod : (t + 1) % per = 0 := by rw [h2, Nat.mul_mod_right]
        have hdiv_lt : 1 + t / per < S := by
          dsimp only [compLen] at ht; dsimp only [per] at h1 hrmax ⊢; nlinarith
        have hwrap_step := clkNext_roundConfig_wrap (M := S + N + 2) S (1 + t / per) N
          (Nat.le_add_right 1 _) (by omega) hdiv_lt (by omega)
        have hadd : 1 + t / per + 1 = 1 + (t / per + 1) := by omega
        simpa only [per, hrmax, hdiv, hmod, hadd] using hwrap_step
  | zeroQ aOff =>
      dsimp only [compLen] at ht
      match t with
      | 0 => dsimp only [compPath]; exact clkNext_eq_of_E _ rfl
      | 1 => dsimp only [compPath]; exact clkNext_eq_of_L_zero _ rfl rfl
      | t + 2 => omega
  | smallLow qOff =>
      dsimp only [compPath]
      let q := qOff.val + 1
      let per := 2 * q + 3
      have hqlt := qOff.isLt
      by_cases hwrap : t % per + 1 < per
      · have hdiv : (t + 1) / per = t / per := by
          have h1 := Nat.div_add_mod t per
          have h2 : t + 1 = (t % per + 1) + per * (t / per) := by omega
          rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hwrap, zero_add]
        have hmod : (t + 1) % per = t % per + 1 := by
          have h1 := Nat.div_add_mod t per
          have h2 : t + 1 = (t % per + 1) + per * (t / per) := by omega
          rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
        have hstep := clkNext_roundConfig_step (M := S + N + 2) S (1 + t / per) q (t % per)
          (Nat.le_add_right 1 _) (by omega)
          (by dsimp only [compLen] at ht
              have : t / per < S := Nat.div_lt_of_lt_mul (by dsimp only [per, q]; nlinarith)
              split_ifs <;> omega)
          (by dsimp only [compLen] at ht
              have : t / per < S := Nat.div_lt_of_lt_mul (by dsimp only [per, q]; nlinarith)
              split_ifs <;> omega)
        simpa only [per, q, hdiv, hmod] using hstep
      · have hrmax : t % per = 2 * q + 2 := by have := Nat.mod_lt t (by omega : 0 < per); omega
        have hdiv : (t + 1) / per = t / per + 1 := by
          have h1 := Nat.div_add_mod t per
          have h2 : t + 1 = per * (t / per + 1) := by dsimp only [per, q] at h1 hrmax ⊢; nlinarith
          rw [h2, Nat.mul_div_right _ (by omega)]
        have hmod : (t + 1) % per = 0 := by
          have h1 := Nat.div_add_mod t per
          have h2 : t + 1 = per * (t / per + 1) := by dsimp only [per, q] at h1 hrmax ⊢; nlinarith
          rw [h2, Nat.mul_mod_right]
        have hdiv_lt : 1 + t / per < S := by
          dsimp only [compLen] at ht; have h1 := Nat.div_add_mod t per
          dsimp only [per, q] at h1 hrmax ⊢; nlinarith
        have hwrap_step := clkNext_roundConfig_wrap (M := S + N + 2) S (1 + t / per) q
          (Nat.le_add_right 1 _) (by omega) hdiv_lt (by omega)
        have hadd : 1 + t / per + 1 = 1 + (t / per + 1) := by omega
        simpa only [per, q, hrmax, hdiv, hmod, hadd] using hwrap_step
  | upperRound qOff aOff =>
      dsimp only [compPath]
      exact clkNext_roundConfig_step (M := S + N + 2) S (S + 1 + aOff.val) (qOff.val + 1) t
        (by omega) (by omega)
        (by dsimp only [compLen] at ht; have := qOff.isLt; have := aOff.isLt
            split_ifs at ht ⊢ <;> omega)
        (by dsimp only [compLen] at ht; have := qOff.isLt; have := aOff.isLt
            split_ifs at ht ⊢ <;> omega)
  | largeQ qOff =>
      dsimp only [compPath]
      let q := N + 1 + qOff.val
      let per := 2 * q + 3
      have hqlt := qOff.isLt
      by_cases hwrap : t % per + 1 < per
      · have hdiv : (t + 1) / per = t / per := by
          have h1 := Nat.div_add_mod t per
          have h2 : t + 1 = (t % per + 1) + per * (t / per) := by omega
          rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hwrap, zero_add]
        have hmod : (t + 1) % per = t % per + 1 := by
          have h1 := Nat.div_add_mod t per
          have h2 : t + 1 = (t % per + 1) + per * (t / per) := by omega
          rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
        have hdiv_le : t / per ≤ S - 1 - qOff.val := by
          dsimp only [compLen] at ht
          have h1 : t < per * (S - 1 - qOff.val + 1) := by dsimp only [per, q]; nlinarith
          have h2 := Nat.div_lt_of_lt_mul h1; omega
        have hstep := clkNext_roundConfig_step (M := S + N + 2) S (1 + t / per) q (t % per)
          (Nat.le_add_right 1 _) (by omega)
          (by by_cases hlast : t / per = S - 1 - qOff.val
              · have hd := Nat.div_add_mod t per; dsimp only [compLen] at ht
                rw [hlast] at hd
                have : t % per < q := by dsimp only [per, q] at hd ⊢; nlinarith
                rw [ite_eq_left this]; omega
              · split_ifs <;> omega)
          (by by_cases hlast : t / per = S - 1 - qOff.val
              · have hd := Nat.div_add_mod t per; dsimp only [compLen] at ht
                rw [hlast] at hd
                have : t % per + 1 < q := by dsimp only [per, q] at hd ⊢; nlinarith
                rw [ite_eq_left this]; omega
              · split_ifs <;> omega)
        simpa only [per, q, hdiv, hmod] using hstep
      · have hrmax : t % per = 2 * q + 2 := by have := Nat.mod_lt t (by omega : 0 < per); omega
        have hdiv : (t + 1) / per = t / per + 1 := by
          have h1 := Nat.div_add_mod t per
          have h2 : t + 1 = per * (t / per + 1) := by dsimp only [per, q] at h1 hrmax ⊢; nlinarith
          rw [h2, Nat.mul_div_right _ (by omega)]
        have hmod : (t + 1) % per = 0 := by
          have h1 := Nat.div_add_mod t per
          have h2 : t + 1 = per * (t / per + 1) := by dsimp only [per, q] at h1 hrmax ⊢; nlinarith
          rw [h2, Nat.mul_mod_right]
        have hdiv_lt : t / per < S - 1 - qOff.val := by
          dsimp only [compLen] at ht; have h1 := Nat.div_add_mod t per
          dsimp only [per, q] at h1 hrmax ⊢; nlinarith
        have hwrap_step := clkNext_roundConfig_wrap (M := S + N + 2) S (1 + t / per) q
          (Nat.le_add_right 1 _) (by omega) (by omega) (by omega)
        have hadd : 1 + t / per + 1 = 1 + (t / per + 1) := by omega
        simpa only [per, q, hrmax, hdiv, hmod, hadd] using hwrap_step

private theorem clkConfig_a_add_q_lt {M : ℕ} (c : ClkConfig M) : c.a + c.q < M := by
  have := c.hbound; rw [ClkConfig.q_eq]; split_ifs <;> omega

/-- Component ID containing a given `c : ClkConfig (S + N + 2)`. -/
@[expose] def compOf {N S : ℕ} (hN : 2 ≤ N) (c : ClkConfig (S + N + 2)) : CompId N S :=
  if hq0 : c.q = 0 then
    .zeroQ ⟨c.a - 1, by have := c.ha; have := c.hbound; omega⟩
  else if hqN : c.q < N then
    if haS : c.a ≤ S then .smallLow ⟨c.q - 1, by omega⟩
    else .upperRound ⟨c.q - 1, by omega⟩ ⟨c.a - (S + 1), by
      dsimp only; have := clkConfig_a_add_q_lt c; omega⟩
  else if hqeq : c.q = N then
    if haS : c.a ≤ S then .valid
    else .upperRound ⟨N - 1, by omega⟩ ⟨c.a - (S + 1), by
      dsimp only; have := clkConfig_a_add_q_lt c; omega⟩
  else
    .largeQ ⟨c.q - (N + 1), by have := c.ha; have := clkConfig_a_add_q_lt c; omega⟩

/-- Exact bijection between `(Σ k : CompId N S, Fin (compLen N S k))` and `ClkConfig (S + N + 2)`.
-/
theorem compPath_bijective {N S : ℕ} (hN : 2 ≤ N) :
    Function.Bijective (fun p : Σ k : CompId N S, Fin (compLen N S k) => compPath hN p.1 p.2) := by
  constructor
  · rintro ⟨k₁, t₁⟩ ⟨k₂, t₂⟩ heq
    dsimp only at heq
    have hqeq : compQ k₁ = compQ k₂ := by
      rw [← compPath_q hN k₁ t₁, ← compPath_q hN k₂ t₂, heq]
    have haeq : (compPath hN k₁ t₁).a = (compPath hN k₂ t₂).a := congrArg ClkConfig.a heq
    have hk : k₁ = k₂ := by
      cases k₁ <;> cases k₂ <;> simp only [compQ] at hqeq
      · rfl
      · omega
      · omega
      · rename_i q₂ a₂
        have h1 : (compPath hN .valid t₁).a ≤ S := by
          dsimp only [compPath]; rw [roundConfig_a]
          have hlt : t₁.val < S * (2 * N + 3) := t₁.isLt
          have := Nat.div_lt_of_lt_mul (by nlinarith : t₁.val < (2 * N + 3) * S); omega
        have h2 : S + 1 ≤ (compPath hN (.upperRound q₂ a₂) t₂).a := by
          dsimp only [compPath]; rw [roundConfig_a]; omega
        omega
      · omega
      · omega
      · rename_i a₁ a₂
        congr 1; apply Fin.ext
        have h1 : (compPath hN (.zeroQ a₁) t₁).a = a₁.val + 1 := by
          rcases t₁ with ⟨v, hv⟩; dsimp only [compLen] at hv
          match v with | 0 => rfl | 1 => rfl | 2 => rfl | v + 3 => omega
        have h2 : (compPath hN (.zeroQ a₂) t₂).a = a₂.val + 1 := by
          rcases t₂ with ⟨v, hv⟩; dsimp only [compLen] at hv
          match v with | 0 => rfl | 1 => rfl | 2 => rfl | v + 3 => omega
        omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · congr 1; exact Fin.ext (by omega)
      · rename_i q₁ q₂ a₂
        have h1 : (compPath hN (.smallLow q₁) t₁).a ≤ S := by
          dsimp only [compPath]; rw [roundConfig_a]
          have hlt : t₁.val < S * (2 * (q₁.val + 1) + 3) := t₁.isLt
          have := Nat.div_lt_of_lt_mul (by nlinarith : t₁.val < (2 * (q₁.val + 1) + 3) * S); omega
        have h2 : S + 1 ≤ (compPath hN (.upperRound q₂ a₂) t₂).a := by
          dsimp only [compPath]; rw [roundConfig_a]; omega
        omega
      · omega
      · rename_i q₁ a₁
        have h1 : S + 1 ≤ (compPath hN (.upperRound q₁ a₁) t₁).a := by
          dsimp only [compPath]; rw [roundConfig_a]; omega
        have h2 : (compPath hN .valid t₂).a ≤ S := by
          dsimp only [compPath]; rw [roundConfig_a]
          have hlt : t₂.val < S * (2 * N + 3) := t₂.isLt
          have := Nat.div_lt_of_lt_mul (by nlinarith : t₂.val < (2 * N + 3) * S); omega
        omega
      · omega
      · rename_i q₁ a₁ q₂
        have h1 : S + 1 ≤ (compPath hN (.upperRound q₁ a₁) t₁).a := by
          dsimp only [compPath]; rw [roundConfig_a]; omega
        have h2 : (compPath hN (.smallLow q₂) t₂).a ≤ S := by
          dsimp only [compPath]; rw [roundConfig_a]
          have hlt : t₂.val < S * (2 * (q₂.val + 1) + 3) := t₂.isLt
          have := Nat.div_lt_of_lt_mul (by nlinarith : t₂.val < (2 * (q₂.val + 1) + 3) * S); omega
        omega
      · rename_i q₁ a₁ q₂ a₂
        have hq : q₁ = q₂ := Fin.ext (by omega)
        subst hq
        dsimp only [compPath] at haeq; rw [roundConfig_a, roundConfig_a] at haeq
        congr 1; exact Fin.ext (by omega)
      · omega
      · omega
      · omega
      · omega
      · omega
      · congr 1; exact Fin.ext (by omega)
    subst hk
    congr 1; apply Fin.ext
    cases k₁ with
    | valid =>
        have hr := congrArg roundStep heq
        dsimp only [compPath] at haeq hr; rw [roundConfig_a, roundConfig_a] at haeq
        rw [roundStep_roundConfig, roundStep_roundConfig] at hr
        have h1 := Nat.div_add_mod t₁.val (2 * N + 3)
        have h2 := Nat.div_add_mod t₂.val (2 * N + 3)
        have hdiv : t₁.val / (2 * N + 3) = t₂.val / (2 * N + 3) := by omega
        rw [← h1, ← h2, hdiv, hr]
    | zeroQ aOff =>
        rcases t₁ with ⟨v₁, hv₁⟩; rcases t₂ with ⟨v₂, hv₂⟩; dsimp only [compLen] at hv₁ hv₂
        match v₁, v₂ with
        | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl
        | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
            have hh := congrArg ClkConfig.h heq; dsimp only [compPath] at hh; cases hh
        | v₁ + 3, _ | _, v₂ + 3 => omega
    | smallLow qOff =>
        have hr := congrArg roundStep heq
        dsimp only [compPath] at haeq hr; rw [roundConfig_a, roundConfig_a] at haeq
        rw [roundStep_roundConfig, roundStep_roundConfig] at hr
        have h1 := Nat.div_add_mod t₁.val (2 * (qOff.val + 1) + 3)
        have h2 := Nat.div_add_mod t₂.val (2 * (qOff.val + 1) + 3)
        have hdiv : t₁.val / (2 * (qOff.val + 1) + 3) = t₂.val / (2 * (qOff.val + 1) + 3) := by
          omega
        rw [← h1, ← h2, hdiv, hr]
    | upperRound qOff aOff =>
        have hr := congrArg roundStep heq
        dsimp only [compPath] at hr; rw [roundStep_roundConfig, roundStep_roundConfig] at hr
        exact hr
    | largeQ qOff =>
        have hr := congrArg roundStep heq
        dsimp only [compPath] at haeq hr; rw [roundConfig_a, roundConfig_a] at haeq
        rw [roundStep_roundConfig, roundStep_roundConfig] at hr
        have h1 := Nat.div_add_mod t₁.val (2 * (N + 1 + qOff.val) + 3)
        have h2 := Nat.div_add_mod t₂.val (2 * (N + 1 + qOff.val) + 3)
        have hdiv : t₁.val / (2 * (N + 1 + qOff.val) + 3) =
            t₂.val / (2 * (N + 1 + qOff.val) + 3) := by omega
        rw [← h1, ← h2, hdiv, hr]
  · intro c
    have hround_lt (c : ClkConfig (S + N + 2)) (hq : 1 ≤ c.q) :
        roundStep c < 2 * c.q + 3 ∧ (c.a + c.q + 1 = S + N + 2 → roundStep c < c.q) := by
      rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
      unfold roundStep; simp only [ClkConfig.q_eq] at hq ⊢
      cases h
      · simp only [↓reduceIte] at hq ⊢; exact ⟨by omega, fun _ => by omega⟩
      · have hm0 := hE rfl; subst hm0
        simp only [reduceCtorEq, ↓reduceIte] at hq ⊢; exact ⟨by omega, fun _ => by omega⟩
      · simp only [reduceCtorEq, ↓reduceIte] at hq ⊢; exact ⟨by omega, fun _ => by omega⟩
      · have hk0 := hW rfl; subst hk0
        simp only [reduceCtorEq, ↓reduceIte] at hq ⊢; exact ⟨by omega, fun _ => by omega⟩
    by_cases hq0 : c.q = 0
    · rcases c with ⟨a, k, h, m, ha, hW, hE, hb⟩
      have hk0 : k = 0 := by rw [ClkConfig.q_eq] at hq0; dsimp only at hq0; omega
      have hm0 : m = 0 := by rw [ClkConfig.q_eq] at hq0; dsimp only at hq0; omega
      have hnotA : h ≠ .A := by
        intro hA; subst hA; rw [ClkConfig.q_eq] at hq0; dsimp only at hq0; simp at hq0
      have ha_lt : a - 1 < S + N := by omega
      let aOff : Fin (S + N) := ⟨a - 1, ha_lt⟩
      subst hk0; subst hm0
      cases h
      · exact (hnotA rfl).elim
      · refine ⟨⟨.zeroQ aOff, ⟨0, by dsimp only [compLen]; omega⟩⟩, ?_⟩
        change (⟨aOff.val + 1, 0, .E, 0, _, _, _, _⟩ : ClkConfig (S + N + 2)) = _
        exact ClkConfig.ext (by dsimp only [aOff]; omega) rfl rfl rfl
      · refine ⟨⟨.zeroQ aOff, ⟨1, by dsimp only [compLen]; omega⟩⟩, ?_⟩
        change (⟨aOff.val + 1, 0, .L, 0, _, _, _, _⟩ : ClkConfig (S + N + 2)) = _
        exact ClkConfig.ext (by dsimp only [aOff]; omega) rfl rfl rfl
      · refine ⟨⟨.zeroQ aOff, ⟨2, by dsimp only [compLen]; omega⟩⟩, ?_⟩
        change (⟨aOff.val + 1, 0, .W, 0, _, _, _, _⟩ : ClkConfig (S + N + 2)) = _
        exact ClkConfig.ext (by dsimp only [aOff]; omega) rfl rfl rfl
    · have hq1 : 1 ≤ c.q := by omega
      have hstep := hround_lt c hq1
      have hba : c.a + c.q < S + N + 2 := clkConfig_a_add_q_lt c
      by_cases hqN : c.q < N
      · by_cases haS : c.a ≤ S
        · let qOff : Fin (N - 1) := ⟨c.q - 1, by omega⟩
          let per := 2 * (qOff.val + 1) + 3
          have hper : per = 2 * c.q + 3 := by dsimp only [per, qOff]; omega
          let t : ℕ := (c.a - 1) * per + roundStep c
          have ht : t < compLen N S (.smallLow qOff) := by
            dsimp only [compLen]; have h1 : c.a - 1 + 1 ≤ S := by have := c.ha; omega
            dsimp only [t, per, qOff] at hper ⊢; nlinarith
          refine ⟨⟨.smallLow qOff, ⟨t, ht⟩⟩, ?_⟩
          dsimp only [compPath]
          have hdiv : t / per = c.a - 1 := by
            dsimp only [t]; rw [mul_comm, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (by omega), add_zero]
          have hmod : t % per = roundStep c := by
            dsimp only [t]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have ha_eq : 1 + t / per = c.a := by rw [hdiv]; have := c.ha; omega
          have hq_eq : qOff.val + 1 = c.q := by dsimp only [qOff]; omega
          exact (roundConfig_congr ha_eq hq_eq hmod _ _ _ _ _ _).trans (roundConfig_roundStep c hq1)
        · let qOff : Fin N := ⟨c.q - 1, by omega⟩
          let aOff : Fin (N - qOff.val) := ⟨c.a - (S + 1), by dsimp only [qOff]; omega⟩
          have ht : roundStep c < compLen N S (.upperRound qOff aOff) := by
            dsimp only [compLen, qOff, aOff]
            split_ifs with hlt
            · omega
            · have := hstep.2 (by omega); omega
          refine ⟨⟨.upperRound qOff aOff, ⟨roundStep c, ht⟩⟩, ?_⟩
          dsimp only [compPath]
          have ha_eq : S + 1 + aOff.val = c.a := by dsimp only [aOff]; omega
          have hq_eq : qOff.val + 1 = c.q := by dsimp only [qOff]; omega
          exact (roundConfig_congr ha_eq hq_eq rfl _ _ _ _ _ _).trans (roundConfig_roundStep c hq1)
      · by_cases hqeq : c.q = N
        · by_cases haS : c.a ≤ S
          · let per := 2 * N + 3
            let t : ℕ := (c.a - 1) * per + roundStep c
            have ht : t < compLen N S .valid := by
              dsimp only [compLen]; have h1 : c.a - 1 + 1 ≤ S := by have := c.ha; omega
              dsimp only [t, per]; nlinarith
            refine ⟨⟨.valid, ⟨t, ht⟩⟩, ?_⟩
            dsimp only [compPath]
            have hdiv : t / per = c.a - 1 := by
              dsimp only [t]; rw [mul_comm, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega), add_zero]
            have hmod : t % per = roundStep c := by
              dsimp only [t]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have ha_eq : 1 + t / per = c.a := by rw [hdiv]; have := c.ha; omega
            exact (roundConfig_congr ha_eq hqeq.symm hmod _ _ _ _ _ _).trans
              (roundConfig_roundStep c hq1)
          · let qOff : Fin N := ⟨N - 1, by omega⟩
            let aOff : Fin (N - qOff.val) := ⟨c.a - (S + 1), by dsimp only [qOff]; omega⟩
            have ht : roundStep c < compLen N S (.upperRound qOff aOff) := by
              dsimp only [compLen, qOff, aOff]
              split_ifs with hlt
              · omega
              · have := hstep.2 (by omega); omega
            refine ⟨⟨.upperRound qOff aOff, ⟨roundStep c, ht⟩⟩, ?_⟩
            dsimp only [compPath]
            have ha_eq : S + 1 + aOff.val = c.a := by dsimp only [aOff]; omega
            have hq_eq : qOff.val + 1 = c.q := by dsimp only [qOff]; omega
            exact (roundConfig_congr ha_eq hq_eq rfl _ _ _ _ _ _).trans
              (roundConfig_roundStep c hq1)
        · let qOff : Fin S := ⟨c.q - (N + 1), by have := c.ha; omega⟩
          let per := 2 * (N + 1 + qOff.val) + 3
          have hq_eq : N + 1 + qOff.val = c.q := by dsimp only [qOff]; omega
          let t : ℕ := (c.a - 1) * per + roundStep c
          have ha_le : c.a - 1 ≤ S - 1 - qOff.val := by dsimp only [qOff]; omega
          have ht : t < compLen N S (.largeQ qOff) := by
            dsimp only [compLen, t, per]
            by_cases hlast : c.a - 1 = S - 1 - qOff.val
            · rw [hlast]; have hr := hstep.2 (by dsimp only [qOff] at hlast; have := c.ha; omega)
              omega
            · have hlt : c.a - 1 + 1 ≤ S - 1 - qOff.val := by omega
              nlinarith
          refine ⟨⟨.largeQ qOff, ⟨t, ht⟩⟩, ?_⟩
          dsimp only [compPath]
          have hdiv : t / per = c.a - 1 := by
            dsimp only [t]; rw [mul_comm, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (by omega), add_zero]
          have hmod : t % per = roundStep c := by
            dsimp only [t]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have ha_eq : 1 + t / per = c.a := by rw [hdiv]; have := c.ha; omega
          exact (roundConfig_congr ha_eq hq_eq hmod _ _ _ _ _ _).trans (roundConfig_roundStep c hq1)

/-- Every valid-component configuration has zero width penalty. -/
theorem clkWidthPenalty_valid {N S : ℕ} (hN : 2 ≤ N) (t : Fin (compLen N S .valid)) :
    clkWidthPenalty N S (compPath hN .valid t) = 0 := by
  rw [clkWidthPenalty_eq, widthPenaltyCount_eq]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  set c := compPath hN .valid t
  have hq : c.q = N := compPath_q hN .valid t
  have ha1 : 1 ≤ c.a := c.ha
  have haS : c.a ≤ S := by
    dsimp only [c, compPath]; rw [roundConfig_a]
    have hlt : t.val < S * (2 * N + 3) := t.isLt
    have := Nat.div_lt_of_lt_mul (by nlinarith : t.val < (2 * N + 3) * S); omega
  simp only [widthBondForbidden_eq, shapeOf_encodeClkConfig, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, not_or]
  have hnotX (h : HeadKind) : h.toShape ≠ .X := by cases h <;> decide
  have hnotO (h : HeadKind) : h.toShape ≠ .O := by cases h <;> decide
  have eq_of_A {h : HeadKind} : h.toShape = .A → h = .A := by cases h <;> decide
  have eq_of_E {h : HeadKind} : h.toShape = .E → h = .E := by cases h <;> decide
  have eq_of_L {h : HeadKind} : h.toShape = .L → h = .L := by cases h <;> decide
  have eq_of_W {h : HeadKind} : h.toShape = .W → h = .W := by cases h <;> decide
  have h1 (h : (if j.val < c.a then ClkShape.X
      else if j.val < c.a + c.k then .D
      else if j.val = c.a + c.k then c.h.toShape
      else if j.val < c.a + c.k + 1 + c.m then .Q else .O) = .X) : j.val < c.a := by
    split_ifs at h with ha hd he hq'
    · exact ha
    · exact (hnotX c.h h).elim
  have hhead (sh : ClkShape) (hsh : sh = .A ∨ sh = .E ∨ sh = .L ∨ sh = .W)
      {i : ℕ} (hi : (if i < c.a then ClkShape.X
        else if i < c.a + c.k then .D
        else if i = c.a + c.k then c.h.toShape
        else if i < c.a + c.k + 1 + c.m then .Q else .O) = sh) :
      i = c.a + c.k ∧ c.h.toShape = sh := by
    split_ifs at hi with ha hd he hq'
    · rcases hsh with rfl | rfl | rfl | rfl <;> cases hi
    · rcases hsh with rfl | rfl | rfl | rfl <;> cases hi
    · exact ⟨he, hi⟩
    · rcases hsh with rfl | rfl | rfl | rfl <;> cases hi
    · rcases hsh with rfl | rfl | rfl | rfl <;> cases hi
  have hO {i : ℕ} (hi : (if i < c.a then ClkShape.X
        else if i < c.a + c.k then .D
        else if i = c.a + c.k then c.h.toShape
        else if i < c.a + c.k + 1 + c.m then .Q else .O) = .O) :
      c.a + c.k + 1 + c.m ≤ i := by
    split_ifs at hi with ha hd he hq'
    · exact (hnotO c.h hi).elim
    · omega
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨⟨hx, hA⟩, hjS⟩
    have hlt := h1 hx; have ⟨hp, _⟩ := hhead .A (Or.inl rfl) hA; omega
  · rintro ⟨⟨hA, hO'⟩, hbd⟩
    have ⟨hp, hsh⟩ := hhead .A (Or.inl rfl) hA
    have hA' : c.h = .A := eq_of_A hsh
    have hge := hO hO'
    rw [ClkConfig.q_eq] at hq; simp [hA'] at hq; omega
  · rintro ⟨⟨hx, hW⟩, hjS⟩
    have hlt := h1 hx; have ⟨hp, _⟩ := hhead .W (Or.inr (Or.inr (Or.inr rfl))) hW; omega
  · rintro ⟨hx, hE⟩
    have hlt := h1 hx; have ⟨hp, hsh⟩ := hhead .E (Or.inr (Or.inl rfl)) hE
    have hE' : c.h = .E := eq_of_E hsh
    have hm0 := c.hE hE'; rw [ClkConfig.q_eq] at hq; simp [hE', hm0] at hq; omega
  · rintro ⟨hW, hO'⟩
    have ⟨hp, hsh⟩ := hhead .W (Or.inr (Or.inr (Or.inr rfl))) hW
    have hW' : c.h = .W := eq_of_W hsh
    have hk0 := c.hW hW'; have hge := hO hO'
    rw [ClkConfig.q_eq] at hq; simp [hW', hk0] at hq; omega
  · rintro ⟨⟨hL, hO'⟩, hbd⟩
    have ⟨hp, hsh⟩ := hhead .L (Or.inr (Or.inr (Or.inl rfl))) hL
    have hL' : c.h = .L := eq_of_L hsh
    have hge := hO hO'
    rw [ClkConfig.q_eq] at hq; simp [hL'] at hq; omega

/-- Every non-valid component contains an explicit vertex with `clkWidthPenalty ≥ 1`. -/
theorem exists_pinned_of_ne_valid {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S)
    (k : CompId N S) (hk : k ≠ .valid) :
    ∃ v₀ : Fin (compLen N S k), 1 ≤ clkWidthPenalty N S (compPath hN k v₀) := by
  have hmem_pos (c : ClkConfig (S + N + 2)) (j : Fin (S + N + 1))
      (h : widthBondForbidden N S j.val
        (encodeClkConfig c (fun _ => false) ⟨j.val, by omega⟩)
        (encodeClkConfig c (fun _ => false) ⟨j.val + 1, by omega⟩) = true) :
      1 ≤ clkWidthPenalty N S c :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  cases k with
  | valid => exact (hk rfl).elim
  | zeroQ aOff =>
      refine ⟨⟨0, by dsimp only [compLen]; omega⟩, ?_⟩
      refine hmem_pos _ ⟨aOff.val, by have := aOff.isLt; omega⟩ ?_
      dsimp only [compPath]
      simp [widthBondForbidden_eq, shapeOf_encodeClkConfig, HeadKind.toShape_E]
  | smallLow qOff =>
      have hqlt := qOff.isLt
      have hv : qOff.val < compLen N S (.smallLow qOff) := by dsimp only [compLen]; nlinarith
      refine ⟨⟨qOff.val, hv⟩, ?_⟩
      refine hmem_pos _ ⟨qOff.val + 1, by omega⟩ ?_
      have hdiv : qOff.val / (2 * (qOff.val + 1) + 3) = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : qOff.val % (2 * (qOff.val + 1) + 3) = qOff.val := Nat.mod_eq_of_lt (by omega)
      have hc : compPath hN (.smallLow qOff) ⟨qOff.val, hv⟩ =
          ⟨1, qOff.val, .A, 0, by omega, (fun h => by cases h), (fun h => by cases h),
            by omega⟩ := by
        dsimp only [compPath]
        rw [roundConfig_congr (by rw [hdiv]) rfl hmod (Nat.le_add_right 1 _) (by omega) _
          (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega)]
        unfold roundConfig; rw [dite_eq_left (by omega)]
        exact ClkConfig.ext rfl rfl rfl (by dsimp only; omega)
      rw [hc]
      simp [widthBondForbidden_eq, shapeOf_encodeClkConfig, HeadKind.toShape_A,
        show qOff.val + 1 = 1 + qOff.val by omega, show 1 + qOff.val < N by omega]
  | upperRound qOff aOff =>
      have hqlt := qOff.isLt; have halt := aOff.isLt
      refine ⟨⟨0, by dsimp only [compLen]; split_ifs <;> omega⟩, ?_⟩
      refine hmem_pos _ ⟨S + aOff.val, by omega⟩ ?_
      dsimp only [compPath]
      simp [widthBondForbidden_eq, shapeOf_encodeClkConfig, roundConfig, HeadKind.toShape_A,
        show S + aOff.val + 1 = S + 1 + aOff.val by omega]
  | largeQ qOff =>
      have hqlt := qOff.isLt
      let q := N + 1 + qOff.val
      let per := 2 * q + 3
      let v : ℕ := (S - 1 - qOff.val) * per + (q - 1)
      have hv : v < compLen N S (.largeQ qOff) := by
        dsimp only [compLen, v, q, per]; omega
      refine ⟨⟨v, hv⟩, ?_⟩
      refine hmem_pos _ ⟨S + N, by omega⟩ ?_
      have hdiv : v / per = S - 1 - qOff.val := by
        dsimp only [v]; rw [mul_comm, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by dsimp only [per, q]; omega), add_zero]
      have hmod : v % per = q - 1 := by
        dsimp only [v]; rw [mul_comm, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by dsimp only [per, q]; omega)]
      dsimp only [per, q] at hdiv hmod
      have hc : compPath hN (.largeQ qOff) ⟨v, hv⟩ =
          ⟨1 + (S - 1 - qOff.val), N + qOff.val, .A, 0, by omega, (fun h => by cases h),
            (fun h => by cases h), by omega⟩ := by
        dsimp only [compPath]
        rw [roundConfig_congr (by rw [hdiv]) rfl hmod (Nat.le_add_right 1 _) (by omega) _
          (by omega) (by omega) (by rw [ite_eq_left (by omega)]; omega)]
        unfold roundConfig; rw [dite_eq_left (by omega)]
        ext <;> dsimp only <;> omega
      rw [hc]
      simp [widthBondForbidden_eq, shapeOf_encodeClkConfig, HeadKind.toShape_A,
        show S + N = 1 + (S - 1 - qOff.val) + (N + qOff.val) by omega]
      omega

/-- Cumulative gauge unitary along component `k` at step `t` (`W_0 = I`, `W_{t+1} = W_t.trans U_t`).
-/
@[expose] noncomputable def compUnitary {N S : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op)
    (bd : List Bond2Op) (k : CompId N S) :
    ∀ t : ℕ, t < compLen N S k → (Qubits (compQ k) ≃ₗᵢ[ℂ] Qubits (compQ k))
  | 0, _ => LinearIsometryEquiv.refl ℂ _
  | t + 1, ht =>
      (compUnitary hN w0 bd k t (by omega)).trans
        ((qubitsCast (compPath_q hN k ⟨t, by omega⟩).symm).trans
          ((clkStepEquiv S w0 bd (compPath hN k ⟨t, by omega⟩)).trans
            (qubitsCast (compPath_q hN k ⟨t, by omega⟩))))

/-- Cumulative unitary on the valid component at step `t : Fin (S * (2 * N + 3))`. -/
@[expose] noncomputable def validUnitary {N S : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op)
    (bd : List Bond2Op) (t : Fin (S * (2 * N + 3))) : Qubits N ≃ₗᵢ[ℂ] Qubits N :=
  compUnitary hN w0 bd .valid t.val t.isLt

/-- Exact step-evolution relation for `compUnitary`: advancing `t` to `t + 1` runs `clkStepEquiv`.
-/
theorem compUnitary_succ_step {N S : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op) (bd : List Bond2Op)
    (k : CompId N S) (t : ℕ) (ht : t + 1 < compLen N S k) (φ : Qubits (compQ k)) :
    qubitsCast (clkNext_q (clkNext_compPath hN k t ht)).symm
      (clkStepEquiv S w0 bd (compPath hN k ⟨t, by omega⟩)
        (qubitsCast (compPath_q hN k ⟨t, by omega⟩).symm
          (compUnitary hN w0 bd k t (by omega) φ))) =
    qubitsCast (compPath_q hN k ⟨t + 1, ht⟩).symm (compUnitary hN w0 bd k (t + 1) ht φ) := by
  conv_rhs => unfold compUnitary
  simp only [LinearIsometryEquiv.trans_apply]
  ext x
  simp only [qubitsCast_apply]

private noncomputable def histEmbRaw {N S : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op)
    (bd : List Bond2Op) : Qubits N →ₗ[ℂ] Qudits (S + N + 2) 12 where
  toFun φ :=
    (((Real.sqrt ((S * (2 * N + 3) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
      ∑ t : Fin (compLen N S .valid), ∑ x : Fin N → Bool,
        (validUnitary hN w0 bd ⟨t.val, t.isLt⟩ φ).ofLp x •
          quditKet (encodeClkConfig (compPath hN .valid t)
            (fun i => x ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩))
  map_add' φ₁ φ₂ := by
    simp_rw [map_add, WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c φ := by
    simp_rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, RingHom.id_apply, smul_comm c]

private theorem clkSlice_histEmbRaw {N S : ℕ} (hN : 2 ≤ N) (w0 : List Gate1Op)
    (bd : List Bond2Op) (φ : Qubits N) (k : CompId N S) (t : Fin (compLen N S k)) :
    clkSlice (histEmbRaw hN w0 bd φ) (compPath hN k t) =
      if hk : k = .valid then
        (((Real.sqrt ((S * (2 * N + 3) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          qubitsCast (show (compPath hN k t).q = N by rw [compPath_q hN k t, hk]; rfl).symm
            (validUnitary (S := S) hN w0 bd ⟨t.val, by subst hk; exact t.isLt⟩ φ)
      else 0 := by
  ext z
  simp only [clkSlice_apply, histEmbRaw, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, quditKet_apply,
    smul_eq_mul]
  split_ifs with hk
  · subst hk
    rw [Finset.sum_eq_single t]
    · let x₀ : Fin N → Bool :=
        fun i => z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t).symm⟩
      rw [Finset.sum_eq_single x₀]
      · have heq : (fun i : Fin (compPath hN .valid t).q =>
            x₀ ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩) = z :=
          funext fun _ => rfl
        rw [heq, ite_eq_left rfl, mul_one, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          qubitsCast_apply]
      · intro x _ hne; rw [ite_eq_right, mul_zero]; intro heq; apply hne
        have hx : (fun i : Fin (compPath hN .valid t).q =>
            x ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t)⟩) = z :=
          eq_of_heq
            (Sigma.ext_iff.mp (encodeClkConfig_injective (a₁ := ⟨_, _⟩) (a₂ := ⟨_, _⟩) heq)).2.symm
        funext i
        exact congrFun hx ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (compPath_q hN .valid t).symm⟩
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_right, mul_zero]; intro heq
      have hc := (Sigma.ext_iff.mp (encodeClkConfig_injective (a₁ := ⟨_, _⟩) (a₂ := ⟨_, _⟩) heq)).1
      have hp := (compPath_bijective hN).1 (a₁ := ⟨.valid, t⟩) (a₂ := ⟨.valid, t'⟩) hc
      exact ht' (eq_of_heq (Sigma.ext_iff.mp hp).2).symm
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right, mul_zero]; intro heq
    have hc := (Sigma.ext_iff.mp (encodeClkConfig_injective (a₁ := ⟨_, _⟩) (a₂ := ⟨_, _⟩) heq)).1
    have hp := (compPath_bijective hN).1 (a₁ := ⟨k, t⟩) (a₂ := ⟨.valid, t'⟩) hc
    exact hk (Sigma.ext_iff.mp hp).1

/-- History-state embedding `histEmb : Qubits N →ₗᵢ[ℂ] clkKernelSubspace N S` sending a state
`φ : Qubits N` to `(1 / √L) ∑_{t < L} |validConfig t, validUnitary t φ⟩`. -/
noncomputable def histEmb {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S) (w0 : List Gate1Op)
    (bd : List Bond2Op) : Qubits N →ₗᵢ[ℂ] clkKernelSubspace N S :=
  let L := S * (2 * N + 3)
  have hL : 0 < L := by dsimp only [L]; nlinarith
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hmem (φ : Qubits N) : histEmbRaw hN w0 bd φ ∈ clkKernelSubspace N S :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
      Submodule.smul_mem _ _ (quditKet_mem_clkKernelSubspace (isClkLegal_encodeClkConfig _ _)))
  { toLinearMap := (histEmbRaw hN w0 bd).codRestrict (clkKernelSubspace N S) hmem
    norm_map' := fun φ => by
      have hsq : ‖(⟨histEmbRaw hN w0 bd φ, hmem φ⟩ : clkKernelSubspace N S)‖ ^ 2 = ‖φ‖ ^ 2 := by
        change ‖histEmbRaw hN w0 bd φ‖ ^ 2 = ‖φ‖ ^ 2
        rw [norm_sq_eq_sum_clkSlice (hmem φ)]
        rw [← Fintype.sum_equiv (Equiv.ofBijective _ (compPath_bijective hN))
          (fun p : Σ k : CompId N S, Fin (compLen N S k) =>
            ‖clkSlice (histEmbRaw hN w0 bd φ) (compPath hN p.1 p.2)‖ ^ 2)
          _ (fun _ => rfl)]
        rw [Fintype.sum_sigma, Finset.sum_eq_single CompId.valid]
        · have hterm (t : Fin (compLen N S .valid)) :
              ‖clkSlice (histEmbRaw hN w0 bd φ) (compPath hN .valid t)‖ ^ 2 =
                (L : ℝ)⁻¹ * ‖φ‖ ^ 2 := by
            rw [clkSlice_histEmbRaw hN w0 bd φ .valid t, dite_eq_left rfl, norm_smul,
              Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
              Real.sq_sqrt hL_r.le, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          change (L : ℝ) * ((L : ℝ)⁻¹ * ‖φ‖ ^ 2) = ‖φ‖ ^ 2
          rw [← mul_assoc, mul_inv_cancel₀ hL_r.ne', one_mul]
        · intro k _ hk
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [clkSlice_histEmbRaw hN w0 bd φ k t, dite_eq_right hk]; simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      change ‖(⟨histEmbRaw hN w0 bd φ, hmem φ⟩ : clkKernelSubspace N S)‖ = ‖φ‖
      nlinarith [norm_nonneg (⟨histEmbRaw hN w0 bd φ, hmem φ⟩ : clkKernelSubspace N S),
        norm_nonneg φ] }

/-- Explicit slice evaluation of `histEmb`. -/
theorem clkSlice_histEmb {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S) (w0 : List Gate1Op)
    (bd : List Bond2Op) (φ : Qubits N) (k : CompId N S) (t : Fin (compLen N S k)) :
    clkSlice (histEmb hN hS w0 bd φ).1 (compPath hN k t) =
      if hk : k = .valid then
        (((Real.sqrt ((S * (2 * N + 3) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
          qubitsCast (show (compPath hN k t).q = N by rw [compPath_q hN k t, hk]; rfl).symm
            (validUnitary (S := S) hN w0 bd ⟨t.val, by subst hk; exact t.isLt⟩ φ)
      else 0 :=
  clkSlice_histEmbRaw hN w0 bd φ k t

/-- The `2^N`-dimensional history subspace inside `clkKernelSubspace N S`. -/
noncomputable def histSubspace {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S) (w0 : List Gate1Op)
    (bd : List Bond2Op) : Submodule ℂ (clkKernelSubspace N S) :=
  LinearMap.range (histEmb hN hS w0 bd).toLinearMap

theorem mem_histSubspace_iff {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S) (w0 : List Gate1Op)
    (bd : List Bond2Op) (u : clkKernelSubspace N S) :
    u ∈ histSubspace hN hS w0 bd ↔ ∃ φ : Qubits N, histEmb hN hS w0 bd φ = u := Iff.rfl

theorem finrank_histSubspace {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S) (w0 : List Gate1Op)
    (bd : List Bond2Op) :
    Module.finrank ℂ (histSubspace hN hS w0 bd) = 2 ^ N := by
  unfold histSubspace
  rw [LinearMap.finrank_range_of_inj (histEmb hN hS w0 bd).injective, finrank_qubits]

/-- Restriction of `evalHProp + evalHWidth` to `clkKernelSubspace N S`. -/
noncomputable def evalHPWClk (N S : ℕ) (w0 : List Gate1Op) (bd : List Bond2Op) :
    clkKernelSubspace N S →ₗ[ℂ] clkKernelSubspace N S :=
  let ι := (clkKernelSubspace N S).subtypeₗᵢ.toLinearMap
  ι.adjoint ∘ₗ (evalHProp N S w0 bd + evalHWidth N S) ∘ₗ ι

theorem evalHPWClk_eq (N S : ℕ) (w0 : List Gate1Op) (bd : List Bond2Op) :
    evalHPWClk N S w0 bd =
      (clkKernelSubspace N S).subtypeₗᵢ.toLinearMap.adjoint ∘ₗ
        (evalHProp N S w0 bd + evalHWidth N S) ∘ₗ
        (clkKernelSubspace N S).subtypeₗᵢ.toLinearMap := by
  unfold evalHPWClk; rfl

theorem isPositive_evalHPWClk (N S : ℕ) (w0 : List Gate1Op) (bd : List Bond2Op) :
    (evalHPWClk N S w0 bd).IsPositive := by
  have hpos := isPositive_evalHProp_add_evalHWidth N S w0 bd
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · change ⟪(clkKernelSubspace N S).subtypeₗᵢ.toLinearMap.adjoint
        ((evalHProp N S w0 bd + evalHWidth N S) u.1), v⟫_ℂ =
      ⟪u, (clkKernelSubspace N S).subtypeₗᵢ.toLinearMap.adjoint
        ((evalHProp N S w0 bd + evalHWidth N S) v.1)⟫_ℂ
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    exact hpos.isSymmetric u.1 v.1
  · change 0 ≤ RCLike.re ⟪(clkKernelSubspace N S).subtypeₗᵢ.toLinearMap.adjoint
        ((evalHProp N S w0 bd + evalHWidth N S) u.1), u⟫_ℂ
    rw [LinearMap.adjoint_inner_left]
    exact hpos.2 u.1

/-- `evalHPWClk` vanishes on `histSubspace`. -/
theorem evalHPWClk_eq_zero_of_mem_hist {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S) (w0 : List Gate1Op)
    (bd : List Bond2Op) {u : clkKernelSubspace N S} (hu : u ∈ histSubspace hN hS w0 bd) :
    evalHPWClk N S w0 bd u = 0 := by
  obtain ⟨φ, rfl⟩ := hu
  refine eq_zero_of_isPositive_re_inner_eq_zero (isPositive_evalHPWClk N S w0 bd) ?_
  change RCLike.re ⟪(clkKernelSubspace N S).subtypeₗᵢ.toLinearMap.adjoint
      ((evalHProp N S w0 bd + evalHWidth N S) (histEmb hN hS w0 bd φ).1),
    histEmb hN hS w0 bd φ⟫_ℂ = 0
  rw [LinearMap.adjoint_inner_left]
  change RCLike.re ⟪(evalHProp N S w0 bd + evalHWidth N S) (histEmb hN hS w0 bd φ).1,
    (histEmb hN hS w0 bd φ).1⟫_ℂ = 0
  simp only [LinearMap.add_apply, inner_add_left, map_add]
  rw [re_inner_evalHProp_of_mem_clk w0 bd (histEmb hN hS w0 bd φ).2,
    re_inner_evalHWidth_of_mem_clk (histEmb hN hS w0 bd φ).2]
  have hw0 : ∑ c : ClkConfig (S + N + 2),
      (clkWidthPenalty N S c : ℝ) * ‖clkSlice (histEmb hN hS w0 bd φ).1 c‖ ^ 2 = 0 := by
    rw [← Fintype.sum_equiv (Equiv.ofBijective _ (compPath_bijective hN))
      (fun p : Σ k : CompId N S, Fin (compLen N S k) =>
        (clkWidthPenalty N S (compPath hN p.1 p.2) : ℝ) *
          ‖clkSlice (histEmb hN hS w0 bd φ).1 (compPath hN p.1 p.2)‖ ^ 2) _ (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases hk : k = .valid
    · subst hk; rw [clkWidthPenalty_valid hN t]; simp
    · rw [clkSlice_histEmb hN hS w0 bd φ k t, dite_eq_right hk]; simp
  have hp0 : ∑ c : ClkConfig (S + N + 2),
      (match h : clkNext S c with
      | none => (0 : ℝ)
      | some c' =>
          ‖qubitsCast (clkNext_q h).symm
              (clkStepEquiv S w0 bd c (clkSlice (histEmb hN hS w0 bd φ).1 c)) -
            clkSlice (histEmb hN hS w0 bd φ).1 c'‖ ^ 2) = 0 := by
    rw [← Fintype.sum_equiv (Equiv.ofBijective _ (compPath_bijective hN))
      (fun p : Σ k : CompId N S, Fin (compLen N S k) =>
        match h : clkNext S (compPath hN p.1 p.2) with
        | none => (0 : ℝ)
        | some c' =>
            ‖qubitsCast (clkNext_q h).symm
                (clkStepEquiv S w0 bd (compPath hN p.1 p.2)
                  (clkSlice (histEmb hN hS w0 bd φ).1 (compPath hN p.1 p.2))) -
              clkSlice (histEmb hN hS w0 bd φ).1 c'‖ ^ 2) _ (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun ⟨tv, htv⟩ _ => ?_
    by_cases ht : tv + 1 < compLen N S k
    · have hnext := clkNext_compPath hN k tv ht
      split
      · rfl
      · rename_i c' hc'
        have hcc' : c' = compPath hN k ⟨tv + 1, ht⟩ := Option.some.inj (hc'.symm.trans hnext)
        subst hcc'
        by_cases hk : k = .valid
        · subst hk
          rw [clkSlice_histEmb hN hS w0 bd φ .valid ⟨tv, htv⟩,
            clkSlice_histEmb hN hS w0 bd φ .valid ⟨tv + 1, ht⟩,
            dite_eq_left rfl, dite_eq_left rfl, map_smul, map_smul]
          have hstep := compUnitary_succ_step hN w0 bd .valid tv ht φ
          change ‖(((Real.sqrt ((S * (2 * N + 3) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
                qubitsCast (clkNext_q (clkNext_compPath hN .valid tv ht)).symm
                  (clkStepEquiv S w0 bd (compPath hN .valid ⟨tv, by omega⟩)
                    (qubitsCast (compPath_q hN .valid ⟨tv, by omega⟩).symm
                      (compUnitary hN w0 bd .valid tv (by omega) φ))) -
              (((Real.sqrt ((S * (2 * N + 3) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) •
                qubitsCast (compPath_q hN .valid ⟨tv + 1, ht⟩).symm
                  (compUnitary hN w0 bd .valid (tv + 1) ht φ)‖ ^ 2 = 0
          rw [hstep, sub_self, norm_zero, zero_pow two_ne_zero]
        · rw [clkSlice_histEmb hN hS w0 bd φ k ⟨tv, htv⟩,
            clkSlice_histEmb hN hS w0 bd φ k ⟨tv + 1, ht⟩,
            dite_eq_right hk, dite_eq_right hk, map_zero, map_zero, sub_self, norm_zero,
            zero_pow two_ne_zero]
    · -- End of component `k`: `clkNext S (compPath hN k ⟨tv, htv⟩) = none`!
      have hnone : clkNext S (compPath hN k ⟨tv, htv⟩) = none := by
        cases k with
        | valid =>
            have hteq : tv = S * (2 * N + 3) - 1 := by dsimp only [compLen] at htv ht; omega
            have h1 : S * (2 * N + 3) - 1 = (2 * N + 2) + (2 * N + 3) * (S - 1) := by
              cases S with
              | zero => omega
              | succ s => rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_comm s]; omega
            have hdiv : tv / (2 * N + 3) = S - 1 := by
              rw [hteq, h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
                zero_add]
            have hmod : tv % (2 * N + 3) = 2 * N + 2 := by
              rw [hteq, h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            dsimp only [compPath]; unfold roundConfig
            simp only [hdiv, hmod, show ¬(2 * N + 2 < N) by omega, show ¬(2 * N + 2 = N) by omega,
              show ¬(2 * N + 2 < 2 * N + 2) by omega, ↓reduceDIte]
            exact clkNext_eq_none_of_W _ rfl (by dsimp only; omega)
        | zeroQ aOff =>
            have hteq : tv = 2 := by dsimp only [compLen] at htv ht; omega
            subst hteq
            change clkNext S ⟨aOff.val + 1, 0, .W, 0, _, _, _, _⟩ = none
            exact clkNext_eq_none_of_W _ rfl (by dsimp only; omega)
        | smallLow qOff =>
            let q := qOff.val + 1; let per := 2 * q + 3
            have hteq : tv = S * per - 1 := by dsimp only [compLen, per, q] at htv ht ⊢; omega
            have h1 : S * per - 1 = (2 * q + 2) + per * (S - 1) := by
              cases S with
              | zero => omega
              | succ s =>
                  rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_comm s]; dsimp only [per]; omega
            have hdiv : tv / per = S - 1 := by
              rw [hteq, h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
                zero_add]
            have hmod : tv % per = 2 * q + 2 := by
              rw [hteq, h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            dsimp only [compPath]; simp only [per, q] at hdiv hmod; unfold roundConfig
            simp only [hdiv, hmod,
              show ¬(2 * (qOff.val + 1) + 2 < qOff.val + 1) by omega,
              show ¬(2 * (qOff.val + 1) + 2 = qOff.val + 1) by omega,
              show ¬(2 * (qOff.val + 1) + 2 < 2 * (qOff.val + 1) + 2) by omega, ↓reduceDIte]
            exact clkNext_eq_none_of_W _ rfl (by dsimp only; omega)
        | upperRound qOff aOff =>
            dsimp only [compLen] at ht htv; dsimp only [compPath]; unfold roundConfig
            split_ifs at ht htv with h1
            · have hteq : tv = 2 * (qOff.val + 1) + 2 := by omega
              simp only [hteq, show ¬(2 * (qOff.val + 1) + 2 < qOff.val + 1) by omega,
                show ¬(2 * (qOff.val + 1) + 2 = qOff.val + 1) by omega,
                show ¬(2 * (qOff.val + 1) + 2 < 2 * (qOff.val + 1) + 2) by omega, ↓reduceDIte]
              exact clkNext_eq_none_of_W _ rfl (by dsimp only; omega)
            · have hteq : tv = qOff.val := by omega
              simp only [hteq, show qOff.val < qOff.val + 1 by omega, ↓reduceDIte]
              have halt := aOff.isLt; have hqlt := qOff.isLt
              exact clkNext_eq_none_of_A _ rfl (by dsimp only; omega) (by dsimp only; omega)
        | largeQ qOff =>
            let q := N + 1 + qOff.val; let per := 2 * q + 3
            have hteq : tv = (S - 1 - qOff.val) * per + (q - 1) := by
              dsimp only [compLen, per, q] at htv ht ⊢; omega
            have hdiv : tv / per = S - 1 - qOff.val := by
              rw [hteq, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
            have hmod : tv % per = q - 1 := by
              rw [hteq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            dsimp only [compPath]; simp only [per, q] at hdiv hmod; unfold roundConfig
            simp only [hdiv, hmod,
              show N + 1 + qOff.val - 1 < N + 1 + qOff.val by omega, ↓reduceDIte]
            have hqlt := qOff.isLt
            exact clkNext_eq_none_of_A _ rfl (by dsimp only; omega) (by dsimp only; omega)
      split
      · rfl
      · rename_i c' hc'; rw [hnone] at hc'; cases hc'
  rw [hw0, add_zero, mul_eq_zero]
  right
  exact hp0

/-- **Uniform `1 / (16 M^4)` spectral gap of `evalHPWClk` on `(histSubspace)ᗮ`** inside
`clkKernelSubspace N S`. -/
theorem re_inner_evalHPWClk_ge {N S : ℕ} (hN : 2 ≤ N) (hS : 1 ≤ S) (w0 : List Gate1Op)
    (bd : List Bond2Op) {u : clkKernelSubspace N S} (hu : u ∈ (histSubspace hN hS w0 bd)ᗮ) :
    (1 : ℝ) / (16 * ((S + N + 2 : ℕ) : ℝ) ^ 4) * ‖u‖ ^ 2 ≤
      RCLike.re ⟪evalHPWClk N S w0 bd u, u⟫_ℂ := by
  let M : ℕ := S + N + 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  change _ ≤ RCLike.re ⟪(clkKernelSubspace N S).subtypeₗᵢ.toLinearMap.adjoint
      ((evalHProp N S w0 bd + evalHWidth N S) u.1), u⟫_ℂ
  rw [LinearMap.adjoint_inner_left]
  change _ ≤ RCLike.re ⟪(evalHProp N S w0 bd + evalHWidth N S) u.1, u.1⟫_ℂ
  simp only [LinearMap.add_apply, inner_add_left, map_add]
  rw [re_inner_evalHProp_of_mem_clk w0 bd u.2, re_inner_evalHWidth_of_mem_clk u.2]
  have hnorm : ‖u‖ ^ 2 = ∑ k : CompId N S, ∑ t : Fin (compLen N S k),
      ‖clkSlice u.1 (compPath hN k t)‖ ^ 2 := by
    change ‖u.1‖ ^ 2 = _
    rw [norm_sq_eq_sum_clkSlice u.2,
      ← Fintype.sum_equiv (Equiv.ofBijective _ (compPath_bijective hN))
        (fun p : Σ k : CompId N S, Fin (compLen N S k) => ‖clkSlice u.1 (compPath hN p.1 p.2)‖ ^ 2)
        _ (fun _ => rfl), Fintype.sum_sigma]
  rw [hnorm, Finset.mul_sum]
  -- Rewrite both `H_prop` and `H_width` sums over `(k, t)` and bound component by component!
  rw [← Fintype.sum_equiv (Equiv.ofBijective _ (compPath_bijective hN))
    (fun p : Σ k : CompId N S, Fin (compLen N S k) =>
      match h : clkNext S (compPath hN p.1 p.2) with
      | none => (0 : ℝ)
      | some c' =>
          ‖qubitsCast (clkNext_q h).symm
              (clkStepEquiv S w0 bd (compPath hN p.1 p.2) (clkSlice u.1 (compPath hN p.1 p.2))) -
            clkSlice u.1 c'‖ ^ 2) _ (fun _ => rfl), Fintype.sum_sigma, Finset.mul_sum]
  rw [← Fintype.sum_equiv (Equiv.ofBijective _ (compPath_bijective hN))
    (fun p : Σ k : CompId N S, Fin (compLen N S k) =>
      (clkWidthPenalty N S (compPath hN p.1 p.2) : ℝ) *
        ‖clkSlice u.1 (compPath hN p.1 p.2)‖ ^ 2) _ (fun _ => rfl), Fintype.sum_sigma]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  -- Gauge-transform component `k`: `v t := (compUnitary t).symm (qubitsCast (clkSlice u.1 _))`.
  let n := compLen N S k
  have hn1 : 1 ≤ n := compLen_pos hN hS k
  have hlt0 (t : Fin (n - 1)) : t.val < n := Nat.lt_of_lt_of_le t.isLt (Nat.sub_le n 1)
  have hlt1 (t : Fin (n - 1)) : t.val + 1 < n :=
    Nat.lt_of_lt_of_eq (Nat.add_lt_add_right t.isLt 1) (Nat.sub_add_cancel hn1)
  have hn_le : (n : ℝ) ≤ 2 * (M : ℝ) ^ 2 := by exact_mod_cast compLen_le_two_mul_sq hN hS k
  let v : Fin n → Qubits (compQ k) := fun t =>
    (compUnitary hN w0 bd k t.val t.isLt).symm
      (qubitsCast (compPath_q hN k t) (clkSlice u.1 (compPath hN k t)))
  have hv_norm (t : Fin n) : ‖v t‖ ^ 2 = ‖clkSlice u.1 (compPath hN k t)‖ ^ 2 := by
    simp only [v, LinearIsometryEquiv.norm_map]
  have hstep_norm (t : Fin (n - 1)) :
      (match h : clkNext S (compPath hN k ⟨t.val, hlt0 t⟩) with
      | none => (0 : ℝ)
      | some c' =>
          ‖qubitsCast (clkNext_q h).symm
              (clkStepEquiv S w0 bd (compPath hN k ⟨t.val, hlt0 t⟩)
                (clkSlice u.1 (compPath hN k ⟨t.val, hlt0 t⟩))) -
            clkSlice u.1 c'‖ ^ 2) =
      ‖v ⟨t.val + 1, hlt1 t⟩ - v ⟨t.val, hlt0 t⟩‖ ^ 2 := by
    have hnext := clkNext_compPath hN k t.val (hlt1 t)
    split
    · rename_i hnone; rw [hnext] at hnone; cases hnone
    · rename_i c' hc'
      have hcc' : c' = compPath hN k ⟨t.val + 1, hlt1 t⟩ :=
        Option.some.inj (hc'.symm.trans hnext)
      subst hcc'
      have h1 := compUnitary_succ_step hN w0 bd k t.val (hlt1 t) (v ⟨t.val, hlt0 t⟩)
      have hsimp : qubitsCast (compPath_q hN k ⟨t.val, hlt0 t⟩).symm
          (compUnitary hN w0 bd k t.val (hlt0 t) (v ⟨t.val, hlt0 t⟩)) =
          clkSlice u.1 (compPath hN k ⟨t.val, hlt0 t⟩) := by
        dsimp only [v]
        rw [LinearIsometryEquiv.apply_symm_apply]
        ext x; simp [qubitsCast_apply]
      rw [hsimp] at h1
      have hsimp2 : clkSlice u.1 (compPath hN k ⟨t.val + 1, hlt1 t⟩) =
          qubitsCast (compPath_q hN k ⟨t.val + 1, hlt1 t⟩).symm
            (compUnitary hN w0 bd k (t.val + 1) (hlt1 t) (v ⟨t.val + 1, hlt1 t⟩)) := by
        dsimp only [v]; rw [LinearIsometryEquiv.apply_symm_apply]
        ext x; simp [qubitsCast_apply]
      rw [h1, hsimp2, ← map_sub, ← map_sub, LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map, norm_sub_rev]
  have hprop_ge : (1 / 2 : ℝ) * ∑ t : Fin (n - 1),
        ‖v ⟨t.val + 1, hlt1 t⟩ - v ⟨t.val, hlt0 t⟩‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ t : Fin n,
        (match h : clkNext S (compPath hN k t) with
        | none => (0 : ℝ)
        | some c' =>
            ‖qubitsCast (clkNext_q h).symm
                (clkStepEquiv S w0 bd (compPath hN k t) (clkSlice u.1 (compPath hN k t))) -
              clkSlice u.1 c'‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let f : Fin n → ℝ := fun t =>
      match h : clkNext S (compPath hN k t) with
      | none => (0 : ℝ)
      | some c' =>
          ‖qubitsCast (clkNext_q h).symm
              (clkStepEquiv S w0 bd (compPath hN k t) (clkSlice u.1 (compPath hN k t))) -
            clkSlice u.1 c'‖ ^ 2
    let emb : Fin (n - 1) ↪ Fin n :=
      ⟨fun t => ⟨t.val, hlt0 t⟩, fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
    calc ∑ t : Fin (n - 1), ‖v ⟨t.val + 1, hlt1 t⟩ - v ⟨t.val, hlt0 t⟩‖ ^ 2
        = ∑ t : Fin (n - 1), f (emb t) := Finset.sum_congr rfl fun t _ => (hstep_norm t).symm
      _ = ∑ t ∈ Finset.univ.map emb, f t := (Finset.sum_map Finset.univ emb f).symm
      _ ≤ ∑ t : Fin n, f t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => by
            dsimp only [f]; split <;> positivity
  have h4n : (1 : ℝ) / (16 * (M : ℝ) ^ 4) ≤ (1 : ℝ) / (4 * (n : ℝ) ^ 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  by_cases hk : k = .valid
  · subst hk
    -- On `.valid`, orthogonality to `histSubspace` means `∑ t, (v t).ofLp x = 0` for all `x`!
    have hsum_zero (x : Fin N → Bool) : ∑ t : Fin n, (v t).ofLp x = 0 := by
      have h0 : ⟪histEmb hN hS w0 bd (ket x), u⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hu _ ⟨ket x, rfl⟩
      have hinner : ⟪histEmb hN hS w0 bd (ket x), u⟫_ℂ =
          (((Real.sqrt ((S * (2 * N + 3) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            ∑ t : Fin n, (v t).ofLp x := by
        change ⟪(histEmb hN hS w0 bd (ket x)).1, u.1⟫_ℂ = _
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
        have hfilt : (∑ y : Fin (S + N + 2) → Fin 12,
              u.1.ofLp y * star ((histEmb hN hS w0 bd (ket x)).1.ofLp y)) =
            ∑ y ∈ Finset.univ.filter (fun y => IsClkLegal (S + N + 2) y),
              u.1.ofLp y * star ((histEmb hN hS w0 bd (ket x)).1.ofLp y) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hl : IsClkLegal (S + N + 2) y
          · rw [ite_eq_left hl]
          · rw [ite_eq_right hl, u.2 y hl, zero_mul]
        rw [hfilt]
        have hbij : (∑ y ∈ Finset.univ.filter (fun y => IsClkLegal (S + N + 2) y),
              u.1.ofLp y * star ((histEmb hN hS w0 bd (ket x)).1.ofLp y)) =
            ∑ c : ClkConfig (S + N + 2), ⟪clkSlice (histEmb hN hS w0 bd (ket x)).1 c,
              clkSlice u.1 c⟫_ℂ := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
            clkSlice_apply]
          rw [← Fintype.sum_sigma']
          symm
          refine Finset.sum_bij (fun p _ => encodeClkConfig p.1 p.2)
            (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, isClkLegal_encodeClkConfig _ _⟩)
            (fun _ _ _ _ h => encodeClkConfig_injective h)
            (fun y hy => by
              obtain ⟨c, z, rfl⟩ := exists_encodeClkConfig_of_isClkLegal (by omega)
                (Finset.mem_filter.mp hy).2
              exact ⟨⟨c, z⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij, ← Fintype.sum_equiv (Equiv.ofBijective _ (compPath_bijective hN))
          (fun p : Σ k : CompId N S, Fin (compLen N S k) =>
            ⟪clkSlice (histEmb hN hS w0 bd (ket x)).1 (compPath hN p.1 p.2),
              clkSlice u.1 (compPath hN p.1 p.2)⟫_ℂ) _ (fun _ => rfl), Fintype.sum_sigma]
        rw [Finset.sum_eq_single CompId.valid]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only
          rw [clkSlice_histEmb hN hS w0 bd (ket x) .valid t, dite_eq_left rfl, inner_smul_left,
            Complex.conj_ofReal]
          congr 1
          have hq : (compPath hN .valid t).q = N := compPath_q hN .valid t
          have ht' : t.val < S * (2 * N + 3) := t.isLt
          let w : Qubits N := v t
          have hU : ⟪qubitsCast hq.symm (validUnitary hN w0 bd ⟨t.val, ht'⟩ (ket x)),
              clkSlice u.1 (compPath hN .valid t)⟫_ℂ =
              ⟪ket x, w⟫_ℂ := by
            have h1 := (qubitsCast hq).inner_map_map
              (qubitsCast hq.symm (validUnitary hN w0 bd ⟨t.val, ht'⟩ (ket x)))
              (clkSlice u.1 (compPath hN .valid t))
            have h2 : qubitsCast hq
                (qubitsCast hq.symm (validUnitary hN w0 bd ⟨t.val, ht'⟩ (ket x))) =
                validUnitary hN w0 bd ⟨t.val, ht'⟩ (ket x) := by
              ext z; simp only [qubitsCast_apply]
            have h3 := (compUnitary hN w0 bd .valid t.val t.isLt).symm.inner_map_map
              (compUnitary hN w0 bd .valid t.val t.isLt (ket x))
              (qubitsCast hq (clkSlice u.1 (compPath hN .valid t)))
            calc ⟪qubitsCast hq.symm (validUnitary hN w0 bd ⟨t.val, ht'⟩ (ket x)),
                    clkSlice u.1 (compPath hN .valid t)⟫_ℂ
                = ⟪qubitsCast hq (qubitsCast hq.symm (validUnitary hN w0 bd ⟨t.val, ht'⟩ (ket x))),
                    qubitsCast hq (clkSlice u.1 (compPath hN .valid t))⟫_ℂ := h1.symm
              _ = ⟪compUnitary hN w0 bd .valid t.val t.isLt (ket x),
                    qubitsCast hq (clkSlice u.1 (compPath hN .valid t))⟫_ℂ := by rw [h2]; rfl
              _ = ⟪(compUnitary hN w0 bd .valid t.val t.isLt).symm
                      (compUnitary hN w0 bd .valid t.val t.isLt (ket x)), w⟫_ℂ := h3.symm
              _ = ⟪ket x, w⟫_ℂ := by rw [LinearIsometryEquiv.symm_apply_apply]; rfl
          rw [hU]
          change ⟪ket x, w⟫_ℂ = w.ofLp x
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, Finset.sum_ite_eq']
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [clkSlice_histEmb hN hS w0 bd (ket x) k' t, dite_eq_right hk', inner_zero_left]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hinner] at h0
      have hne : (((Real.sqrt ((S * (2 * N + 3) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := by
        have hpos : (0 : ℝ) < (S * (2 * N + 3) : ℕ) := by
          exact_mod_cast (by nlinarith : 0 < S * (2 * N + 3))
        exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne')
      exact (mul_eq_zero.mp h0).resolve_left hne
    have hgap_coord (x : Fin N → Bool) :
        (1 : ℝ) / (n : ℝ) ^ 2 * ∑ t : Fin n, ‖(v t).ofLp x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ∑ t : Fin (n - 1),
          ‖(v ⟨t.val + 1, hlt1 t⟩).ofLp x - (v ⟨t.val, hlt0 t⟩).ofLp x‖ ^ 2 :=
      pathLaplacian_spectralGap hn1 (fun t => (v t).ofLp x) (hsum_zero x)
    have hgap_vec : (1 : ℝ) / (n : ℝ) ^ 2 * ∑ t : Fin n, ‖v t‖ ^ 2 ≤
        (1 / 2 : ℝ) * ∑ t : Fin (n - 1),
          ‖v ⟨t.val + 1, hlt1 t⟩ - v ⟨t.val, hlt0 t⟩‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (s := Finset.univ), Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => hgap_coord x
    have h1n : (1 : ℝ) / (16 * (M : ℝ) ^ 4) ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hwnn : 0 ≤ ∑ t : Fin n, (clkWidthPenalty N S (compPath hN .valid t) : ℝ) *
        ‖clkSlice u.1 (compPath hN .valid t)‖ ^ 2 := by positivity
    rw [Finset.sum_congr rfl fun t _ => (hv_norm t).symm]
    have hsum_nn : 0 ≤ ∑ t : Fin n, ‖v t‖ ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_right h1n hsum_nn]
  · -- Non-valid component: use `exists_pinned_of_ne_valid` + `pinnedPath_lowerBound`!
    obtain ⟨v₀, hv₀⟩ := exists_pinned_of_ne_valid hN hS k hk
    have hpin_coord (x : Fin (compQ k) → Bool) :
        (1 : ℝ) / (4 * (n : ℝ) ^ 2) * ∑ t : Fin n, ‖(v t).ofLp x‖ ^ 2 ≤
        ‖(v v₀).ofLp x‖ ^ 2 + (1 / 2 : ℝ) * ∑ t : Fin (n - 1),
          ‖(v ⟨t.val + 1, hlt1 t⟩).ofLp x - (v ⟨t.val, hlt0 t⟩).ofLp x‖ ^ 2 :=
      pinnedPath_lowerBound hn1 v₀ (fun t => (v t).ofLp x)
    have hpin_vec : (1 : ℝ) / (4 * (n : ℝ) ^ 2) * ∑ t : Fin n, ‖v t‖ ^ 2 ≤
        ‖v v₀‖ ^ 2 + (1 / 2 : ℝ) * ∑ t : Fin (n - 1),
          ‖v ⟨t.val + 1, hlt1 t⟩ - v ⟨t.val, hlt0 t⟩‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_sub, Pi.sub_apply]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (s := Finset.univ), Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => hpin_coord x
    have hw_ge : ‖v v₀‖ ^ 2 ≤ ∑ t : Fin n, (clkWidthPenalty N S (compPath hN k t) : ℝ) *
        ‖clkSlice u.1 (compPath hN k t)‖ ^ 2 := by
      have hsingle : (clkWidthPenalty N S (compPath hN k v₀) : ℝ) *
          ‖clkSlice u.1 (compPath hN k v₀)‖ ^ 2 ≤
          ∑ t : Fin n, (clkWidthPenalty N S (compPath hN k t) : ℝ) *
            ‖clkSlice u.1 (compPath hN k t)‖ ^ 2 :=
        Finset.single_le_sum (f := fun t => (clkWidthPenalty N S (compPath hN k t) : ℝ) *
          ‖clkSlice u.1 (compPath hN k t)‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ v₀)
      have hv1 : (1 : ℝ) ≤ (clkWidthPenalty N S (compPath hN k v₀) : ℝ) := by exact_mod_cast hv₀
      rw [hv_norm v₀]
      nlinarith [sq_nonneg ‖clkSlice u.1 (compPath hN k v₀)‖]
    rw [Finset.sum_congr rfl fun t _ => (hv_norm t).symm]
    have hsum_nn : 0 ≤ ∑ t : Fin n, ‖v t‖ ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_right h4n hsum_nn]

end PathDecomposition

end Papers.arxiv_0810_4840
