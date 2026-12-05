module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Craig Calcaterra and Axel Boldt,
"Approximating with Gaussians", arXiv:0805.3795 (v1), https://arxiv.org/abs/0805.3795.
Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_0805_3795.MainTheorem

import Papers.arxiv_0805_3795.LeastSquares
import Papers.arxiv_0805_3795.SignalApplications

/-!
# Bang-Bang Controllability of the Gaussian-Driven Transport PDE in `L²(ℝ)`

This module formalizes the bang-bang control-theoretic interpretation from Section 5
(Equation (7), lines 1441–1451) of Craig Calcaterra and Axel Boldt,
*Approximating with Gaussians* (`arXiv:0805.3795v1`), for the first-order transport-source PDE
on `ℝ`:
$$u_t(t, x) = c_1(t)\, u_x(t, x) + c_2(t)\, e^{-x^2}, \qquad u(0, x) = 0,$$
with piecewise-constant bang-bang controls `c₁, c₂ : ℝ → {-1, 0, 1}`:

1. **Continuity of Gaussian translation in `L²(ℝ)`**:
   `MeasureTheory.continuous_gaussianTranslateLp` proves continuity of `s ↦ gaussianTranslateLp s`
   in `Lp ℝ 2 (volume : Measure ℝ)` from the exact Gaussian overlap inner product.
2. **Exact bang-bang synthesis of finite Gaussian sums**:
   `MeasureTheory.exists_bangBang_exact_gaussianSum` synthesizes any finite linear combination
   `∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * h)` (`h > 0`) from initial data
   `u(0, x) = 0` in finite horizon `T = h * N + ∑ n, |a n|`, producing a jointly continuous
   trajectory `(t, x) ↦ u t x` that is `L²(ℝ)`-continuous in `t` and satisfies the exact PDE
   `HasDerivAt (fun s ↦ u s x) ut t`, `HasDerivAt (fun y ↦ u t y) ux x`,
   `ut = c₁ t * ux + c₂ t * Real.exp (-x ^ 2)` on every open switching interval `(τ k, τ (k + 1))`.
3. **Approximate bang-bang controllability in `L²(ℝ)`**:
   `MeasureTheory.exists_bangBang_gaussianControl_approx` drives `u(0, x) = 0` within arbitrary
   `ε > 0` of any target `f ∈ L²(ℝ)`, and
   `MeasureTheory.exists_bangBang_gaussianControl_approx_of_integrable` records the explicit
   Theorem 3 coefficient schedule when `f(x) e^{x^2 / 2}` is integrable.
4. **Optimality remark benchmark (`e^{-(x + 10)^2}`)**:
   `MeasureTheory.exists_bangBang_exact_gaussianTranslate_neg_ten` synthesizes `e^{-(x + 10)^2}`
   directly in two phases (`T = 11`) using left transport `c₁ = +1`.

## Main declarations

* `MeasureTheory.continuous_gaussianTranslateLp`: continuity of `s ↦ gaussianTranslateLp s`.
* `MeasureTheory.exists_bangBang_exact_gaussianSum`: exact piecewise-`C¹` bang-bang PDE synthesis
  of `∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * h)`.
* `MeasureTheory.exists_bangBang_gaussianControl_approx`: approximate `L²(ℝ)` bang-bang
  controllability of `u_t = c₁(t) u_x + c₂(t) e^{-x^2}` from `u(0, ·) = 0`.
* `MeasureTheory.exists_bangBang_gaussianControl_approx_of_integrable`: explicit Theorem 3
  coefficient schedule under `Integrable (fun x ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) volume`.
* `MeasureTheory.exists_bangBang_exact_gaussianTranslate_neg_ten`: exact 2-phase bang-bang
  synthesis of `gaussianTranslateLp (-10)` in horizon `T = 11`.

## Source correspondence

* `AppGaussCalcaterraBoldt.tex`, Section 5 (Equation (7), lines 1441–1451):
  - Bang-bang controllability of `u_t = c₁(t) u_x + c₂(t) e^{-x^2}` from `f ≡ 0` to any state in
    `L²(ℝ)`: `MeasureTheory.exists_bangBang_exact_gaussianSum`,
    `MeasureTheory.exists_bangBang_gaussianControl_approx`,
    `MeasureTheory.exists_bangBang_gaussianControl_approx_of_integrable`.
  - Non-optimality contrast on `e^{-(x + 10)^2}`:
    `MeasureTheory.exists_bangBang_exact_gaussianTranslate_neg_ten`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_0805_3795

namespace MeasureTheory

/-- Continuity of the translated Gaussian map `s ↦ gaussianTranslateLp s` in `L²(ℝ)`. -/
theorem continuous_gaussianTranslateLp :
    Continuous (gaussianTranslateLp : ℝ → Lp ℝ 2 (volume : Measure ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let φ : ℝ → ℝ := fun s ↦
    2 * Real.sqrt (Real.pi / 2) * (1 - Real.exp (-((s - s₀) ^ 2 / 2)))
  have hcont : Continuous φ := by dsimp [φ]; fun_prop
  have h0 : φ s₀ = 0 := by simp [φ]
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun {s} hs ↦ ?_⟩
  have hnorm_sq : ‖gaussianTranslateLp s - gaussianTranslateLp s₀‖ ^ 2 = φ s := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_gaussianTranslateLp_eq s s, inner_gaussianTranslateLp_eq s s₀,
      inner_gaussianTranslateLp_eq s₀ s, inner_gaussianTranslateLp_eq s₀ s₀]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      neg_zero, Real.exp_zero, mul_one]
    dsimp [φ]
    rw [show (s₀ - s) ^ 2 = (s - s₀) ^ 2 by ring]
    ring
  have hlt := hδ_lt hs
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (by rw [← hnorm_sq]; positivity), ← hnorm_sq] at hlt
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at hsqrt
  rwa [dist_eq_norm]

end MeasureTheory

namespace BangBangPrivate

open Papers.arxiv_0805_3795.MeasureTheory

private noncomputable def bangSign (r : ℝ) : ℝ :=
  if r = 0 then 0 else if 0 < r then 1 else -1

private lemma bangSign_mem (r : ℝ) : bangSign r ∈ ({-1, 0, 1} : Set ℝ) := by
  dsimp [bangSign]
  split_ifs <;> simp

private lemma bangSign_mul_abs (r : ℝ) : bangSign r * |r| = r := by
  dsimp [bangSign]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h1 : r ≠ 0 := hr.ne
    have h2 : ¬ 0 < r := not_lt.mpr hr.le
    simp only [h1, h2, ↓reduceIte, abs_of_neg hr]
    ring
  · simp
  · have h1 : r ≠ 0 := hr.ne'
    simp only [h1, hr, ↓reduceIte, abs_of_pos hr]
    ring

private def stepValid (s : ℝ × ℝ × ℝ) : Prop :=
  (s.1 = 0 ∨ s.2.1 = 0) ∧ 0 ≤ s.2.2 ∧
    s.1 ∈ ({-1, 0, 1} : Set ℝ) ∧ s.2.1 ∈ ({-1, 0, 1} : Set ℝ)

private noncomputable def stepEnd (s : ℝ × ℝ × ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  if s.1 = 0 then v x + s.2.1 * s.2.2 * Real.exp (-x ^ 2) else v (x + s.1 * s.2.2)

private noncomputable def stepEval (s : ℝ × ℝ × ℝ) (v : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if s.1 = 0 then v x + s.2.1 * t * Real.exp (-x ^ 2) else v (x + s.1 * t)

private lemma stepEval_zero (s : ℝ × ℝ × ℝ) (v : ℝ → ℝ) (x : ℝ) :
    stepEval s v 0 x = v x := by
  dsimp [stepEval]; split_ifs <;> simp

private lemma stepEval_end (s : ℝ × ℝ × ℝ) (v : ℝ → ℝ) (x : ℝ) :
    stepEval s v s.2.2 x = stepEnd s v x := by
  rfl

private noncomputable def evalOps : List (ℝ × ℝ × ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ
  | [], v, _, x => v x
  | s :: rest, v, t, x =>
    if t ≤ s.2.2 then stepEval s v t x else evalOps rest (stepEnd s v) (t - s.2.2) x

private noncomputable def evalEnd : List (ℝ × ℝ × ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | [], v => v
  | s :: rest, v => evalEnd rest (stepEnd s v)

private lemma evalEnd_append (ops₁ ops₂ : List (ℝ × ℝ × ℝ)) (v : ℝ → ℝ) :
    evalEnd (ops₁ ++ ops₂) v = evalEnd ops₂ (evalEnd ops₁ v) := by
  induction ops₁ generalizing v with
  | nil => rfl
  | cons s rest ih => exact ih (stepEnd s v)

private noncomputable def totalTime : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | s :: rest => s.2.2 + totalTime rest

private lemma totalTime_nonneg (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s) :
    0 ≤ totalTime ops := by
  induction ops with
  | nil => exact le_rfl
  | cons s rest ih =>
    have hs := (hops s (by simp)).2.1
    have hrest := ih fun r hr ↦ hops r (by simp [hr])
    dsimp [totalTime]
    linarith

private lemma evalOps_zero (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s)
    (v : ℝ → ℝ) (x : ℝ) :
    evalOps ops v 0 x = v x := by
  cases ops with
  | nil => rfl
  | cons s rest =>
    have hs : 0 ≤ s.2.2 := (hops s (by simp)).2.1
    simp only [evalOps, hs, ↓reduceIte, stepEval_zero]

private lemma evalOps_totalTime (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s)
    (v : ℝ → ℝ) (x : ℝ) :
    evalOps ops v (totalTime ops) x = evalEnd ops v x := by
  induction ops generalizing v with
  | nil => rfl
  | cons s rest ih =>
    have hrest : ∀ r ∈ rest, stepValid r := fun r hr ↦ hops r (by simp [hr])
    have ht_rest : 0 ≤ totalTime rest := totalTime_nonneg rest hrest
    dsimp [totalTime, evalOps, evalEnd]
    rcases eq_or_lt_of_le ht_rest with h0 | hpos
    · rw [← h0, add_zero]
      simp only [le_refl, ↓reduceIte, stepEval_end]
      have hsub : evalOps rest (stepEnd s v) (totalTime rest) x = evalEnd rest (stepEnd s v) x :=
        ih hrest (stepEnd s v)
      rw [← h0, evalOps_zero rest hrest] at hsub
      exact hsub
    · have hnot : ¬ s.2.2 + totalTime rest ≤ s.2.2 := by linarith
      simp only [hnot, ↓reduceIte, add_sub_cancel_left]
      exact ih hrest (stepEnd s v)

private noncomputable def evalCtrl₁ : List (ℝ × ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | s :: rest, t => if t ≤ s.2.2 then s.1 else evalCtrl₁ rest (t - s.2.2)

private noncomputable def evalCtrl₂ : List (ℝ × ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | s :: rest, t => if t ≤ s.2.2 then s.2.1 else evalCtrl₂ rest (t - s.2.2)

private lemma evalCtrl_mem (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s) (t : ℝ) :
    evalCtrl₁ ops t ∈ ({-1, 0, 1} : Set ℝ) ∧ evalCtrl₂ ops t ∈ ({-1, 0, 1} : Set ℝ) := by
  induction ops generalizing t with
  | nil => simp [evalCtrl₁, evalCtrl₂]
  | cons s rest ih =>
    have hs := hops s (by simp)
    have hrest := ih fun r hr ↦ hops r (by simp [hr])
    dsimp [evalCtrl₁, evalCtrl₂]
    split_ifs
    · exact ⟨hs.2.2.1, hs.2.2.2⟩
    · exact hrest (t - s.2.2)

private noncomputable def opsTime : List (ℝ × ℝ × ℝ) → ℕ → ℝ
  | [], _ => 0
  | _ :: _, 0 => 0
  | s :: rest, k + 1 => s.2.2 + opsTime rest k

private lemma opsTime_zero (ops : List (ℝ × ℝ × ℝ)) : opsTime ops 0 = 0 := by
  cases ops <;> rfl

private lemma opsTime_length (ops : List (ℝ × ℝ × ℝ)) :
    opsTime ops ops.length = totalTime ops := by
  induction ops with
  | nil => rfl
  | cons s rest ih =>
    dsimp [List.length, opsTime, totalTime]
    rw [ih]

private lemma opsTime_nonneg (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s) (k : ℕ) :
    0 ≤ opsTime ops k := by
  induction ops generalizing k with
  | nil => exact le_rfl
  | cons s rest ih =>
    cases k with
    | zero => exact le_rfl
    | succ k' =>
      have hs := (hops s (by simp)).2.1
      have hk' := ih (fun r hr ↦ hops r (by simp [hr])) k'
      dsimp [opsTime]; linarith

private lemma monotone_opsTime (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s) :
    Monotone (opsTime ops) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction ops generalizing k with
  | nil => exact le_rfl
  | cons s rest ih =>
    cases k with
    | zero =>
      dsimp [opsTime]
      simpa [opsTime_zero] using (hops s (by simp)).2.1
    | succ k' =>
      dsimp [opsTime]
      exact add_le_add_right (ih (fun r hr ↦ hops r (by simp [hr])) k') s.2.2

private lemma continuous_stepEnd {s : ℝ × ℝ × ℝ} {v : ℝ → ℝ} (hv : Continuous v) :
    Continuous (stepEnd s v) := by
  rw [show stepEnd s v = fun x ↦
      if s.1 = 0 then v x + s.2.1 * s.2.2 * Real.exp (-x ^ 2) else v (x + s.1 * s.2.2) from rfl]
  split_ifs
  · exact hv.add (continuous_const.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg))
  · exact hv.comp (continuous_id.add continuous_const)

private lemma differentiable_stepEnd {s : ℝ × ℝ × ℝ} {v : ℝ → ℝ} (hv : Differentiable ℝ v) :
    Differentiable ℝ (stepEnd s v) := by
  rw [show stepEnd s v = fun x ↦
      if s.1 = 0 then v x + s.2.1 * s.2.2 * Real.exp (-x ^ 2) else v (x + s.1 * s.2.2) from rfl]
  split_ifs
  · exact hv.add (Differentiable.const_mul
      (Real.differentiable_exp.comp (differentiable_id.pow 2).neg) _)
  · exact hv.comp (differentiable_id.add_const _)

private lemma memLp_stepEnd {s : ℝ × ℝ × ℝ} {v : ℝ → ℝ} (hv : MemLp v 2 volume) :
    MemLp (stepEnd s v) 2 volume := by
  rw [show stepEnd s v = fun x ↦
      if s.1 = 0 then v x + s.2.1 * s.2.2 * Real.exp (-x ^ 2) else v (x + s.1 * s.2.2) from rfl]
  split_ifs
  · exact hv.add (((Real.memLp_gaussianTranslate 0 2).ae_eq
      (Filter.Eventually.of_forall fun x ↦ by simp)).const_mul (s.2.1 * s.2.2))
  · exact hv.comp_measurePreserving (measurePreserving_add_right volume (s.1 * s.2.2))

private lemma continuous_evalOps (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s)
    {v : ℝ → ℝ} (hv : Continuous v) :
    Continuous (fun p : ℝ × ℝ ↦ evalOps ops v p.1 p.2) := by
  induction ops generalizing v with
  | nil => exact hv.comp continuous_snd
  | cons s rest ih =>
    have hrest : ∀ r ∈ rest, stepValid r := fun r hr ↦ hops r (by simp [hr])
    have h1 : Continuous (fun p : ℝ × ℝ ↦ stepEval s v p.1 p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ stepEval s v p.1 p.2) = fun p : ℝ × ℝ ↦
          if s.1 = 0 then v p.2 + s.2.1 * p.1 * Real.exp (-p.2 ^ 2)
          else v (p.2 + s.1 * p.1) from rfl]
      split_ifs
      · exact (hv.comp continuous_snd).add ((continuous_const.mul continuous_fst).mul
          (Real.continuous_exp.comp (continuous_snd.pow 2).neg))
      · exact hv.comp (continuous_snd.add (continuous_const.mul continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ ↦ evalOps rest (stepEnd s v) (p.1 - s.2.2) p.2) :=
      (ih hrest (continuous_stepEnd hv)).comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    refine Continuous.if_le h1 h2 continuous_fst continuous_const fun p hp ↦ ?_
    rw [hp, sub_self, evalOps_zero rest hrest, stepEval_end]

private lemma memLp_evalOps (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s)
    {v : ℝ → ℝ} (hv : MemLp v 2 volume) (t : ℝ) :
    MemLp (evalOps ops v t) 2 volume := by
  induction ops generalizing v t with
  | nil => exact hv
  | cons s rest ih =>
    have hrest : ∀ r ∈ rest, stepValid r := fun r hr ↦ hops r (by simp [hr])
    dsimp [evalOps]
    split_ifs
    · rw [show stepEval s v t = fun x ↦
          if s.1 = 0 then v x + s.2.1 * t * Real.exp (-x ^ 2) else v (x + s.1 * t) from rfl]
      split_ifs
      · exact hv.add (((Real.memLp_gaussianTranslate 0 2).ae_eq
          (Filter.Eventually.of_forall fun x ↦ by simp)).const_mul (s.2.1 * t))
      · exact hv.comp_measurePreserving (measurePreserving_add_right volume (s.1 * t))
    · exact ih hrest (memLp_stepEnd hv) (t - s.2.2)

private lemma hasDerivAt_evalOps_of_mem_Ioo (ops : List (ℝ × ℝ × ℝ))
    (hops : ∀ s ∈ ops, stepValid s) {v : ℝ → ℝ} (hv : Differentiable ℝ v)
    {k : ℕ} (hk : k < ops.length) {t : ℝ}
    (ht : t ∈ Set.Ioo (opsTime ops k) (opsTime ops (k + 1))) (x : ℝ) :
    ∃ ut ux : ℝ,
      HasDerivAt (fun r ↦ evalOps ops v r x) ut t ∧
      HasDerivAt (fun y ↦ evalOps ops v t y) ux x ∧
      ut = evalCtrl₁ ops t * ux + evalCtrl₂ ops t * Real.exp (-x ^ 2) := by
  induction ops generalizing v k t with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons s rest ih =>
    have hs := hops s (by simp)
    have hrest : ∀ r ∈ rest, stepValid r := fun r hr ↦ hops r (by simp [hr])
    cases k with
    | zero =>
      dsimp [opsTime] at ht
      rw [opsTime_zero, add_zero] at ht
      have hnbhd : Set.Ioo (0 : ℝ) s.2.2 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      have hev : (fun r ↦ evalOps (s :: rest) v r x) =ᶠ[𝓝 t] fun r ↦ stepEval s v r x := by
        filter_upwards [hnbhd] with r hr
        simp only [evalOps, hr.2.le, ↓reduceIte]
      have heval_t : evalOps (s :: rest) v t = stepEval s v t := by
        funext y; simp only [evalOps, ht.2.le, ↓reduceIte]
      have hc1 : evalCtrl₁ (s :: rest) t = s.1 := by
        simp only [evalCtrl₁, ht.2.le, ↓reduceIte]
      have hc2 : evalCtrl₂ (s :: rest) t = s.2.1 := by
        simp only [evalCtrl₂, ht.2.le, ↓reduceIte]
      rw [hc1, hc2, heval_t]
      rcases hs.1 with hc1_zero | hc2_zero
      · refine ⟨s.2.1 * Real.exp (-x ^ 2),
            deriv v x + s.2.1 * t * (Real.exp (-x ^ 2) * (-2 * x)), ?_, ?_, ?_⟩
        · refine HasDerivAt.congr_of_eventuallyEq ?_ hev
          have hlin : HasDerivAt (fun r : ℝ ↦ v x + s.2.1 * r * Real.exp (-x ^ 2))
              (s.2.1 * Real.exp (-x ^ 2)) t := by
            simpa [mul_assoc] using (((hasDerivAt_id t).const_mul s.2.1).mul_const
              (Real.exp (-x ^ 2))).const_add (v x)
          simpa [stepEval, hc1_zero] using hlin
        · have hvx : HasDerivAt v (deriv v x) x := (hv x).hasDerivAt
          have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2))
              (Real.exp (-x ^ 2) * (-2 * x)) x := by
            simpa [pow_one] using ((hasDerivAt_id x).pow 2).neg.exp
          have hsum := hvx.fun_add (hexp.const_mul (s.2.1 * t))
          simpa [stepEval, hc1_zero, mul_assoc] using hsum
        · rw [hc1_zero, zero_mul, zero_add]
      · by_cases hs1 : s.1 = 0
        · refine ⟨0, deriv v x, ?_, ?_, ?_⟩
          · refine HasDerivAt.congr_of_eventuallyEq ?_ hev
            simpa [stepEval, hs1, hc2_zero] using hasDerivAt_const t (v x)
          · simpa [stepEval, hs1, hc2_zero] using (hv x).hasDerivAt
          · simp [hs1, hc2_zero]
        · let ux := deriv v (x + s.1 * t)
          have hvu : HasDerivAt v ux (x + s.1 * t) := (hv (x + s.1 * t)).hasDerivAt
          refine ⟨ux * s.1, ux, ?_, ?_, ?_⟩
          · refine HasDerivAt.congr_of_eventuallyEq ?_ hev
            have harg : HasDerivAt (fun r : ℝ ↦ x + s.1 * r) s.1 t := by
              simpa using ((hasDerivAt_id t).const_mul s.1).const_add x
            have hcomp : HasDerivAt (fun r : ℝ ↦ v (x + s.1 * r)) (ux * s.1) t :=
              hvu.comp t harg
            simpa [stepEval, hs1] using hcomp
          · have harg : HasDerivAt (fun y : ℝ ↦ y + s.1 * t) 1 x :=
              (hasDerivAt_id x).add_const _
            have hcomp : HasDerivAt (fun y : ℝ ↦ v (y + s.1 * t)) (ux * 1) x :=
              hvu.comp x harg
            simpa [stepEval, hs1] using hcomp
          · rw [hc2_zero, zero_mul, add_zero, mul_comm]
    | succ k' =>
      dsimp [opsTime] at ht
      have hk'_lt : k' < rest.length := Nat.succ_lt_succ_iff.mp hk
      have hs_lt_t : s.2.2 < t := by linarith [ht.1, opsTime_nonneg rest hrest k']
      have hnot_le : ¬ t ≤ s.2.2 := not_le.mpr hs_lt_t
      have ht_sub : t - s.2.2 ∈ Set.Ioo (opsTime rest k') (opsTime rest (k' + 1)) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨ut, ux, hut, hux, hpde⟩ :=
        ih hrest (differentiable_stepEnd hv) hk'_lt ht_sub
      have hnbhd : Set.Ioi s.2.2 ∈ 𝓝 t := isOpen_Ioi.mem_nhds hs_lt_t
      have hev : (fun r ↦ evalOps (s :: rest) v r x) =ᶠ[𝓝 t]
          fun r ↦ evalOps rest (stepEnd s v) (r - s.2.2) x := by
        filter_upwards [hnbhd] with r hr
        simp only [evalOps, not_le.mpr hr, ↓reduceIte]
      have heval_t : evalOps (s :: rest) v t = evalOps rest (stepEnd s v) (t - s.2.2) := by
        funext y; simp only [evalOps, hnot_le, ↓reduceIte]
      have hc1 : evalCtrl₁ (s :: rest) t = evalCtrl₁ rest (t - s.2.2) := by
        simp only [evalCtrl₁, hnot_le, ↓reduceIte]
      have hc2 : evalCtrl₂ (s :: rest) t = evalCtrl₂ rest (t - s.2.2) := by
        simp only [evalCtrl₂, hnot_le, ↓reduceIte]
      refine ⟨ut, ux, ?_, ?_, ?_⟩
      · refine HasDerivAt.congr_of_eventuallyEq ?_ hev
        have hcomp := hut.comp t ((hasDerivAt_id t).sub_const s.2.2)
        simpa [Function.comp_def] using hcomp
      · rwa [heval_t]
      · rwa [hc1, hc2]

private noncomputable def stepEndLp (s : ℝ × ℝ × ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  if s.1 = 0 then v + (s.2.1 * s.2.2) • gaussianTranslateLp 0
  else funTranslationFlow (s.1 * s.2.2) v

private noncomputable def stepEvalLp (s : ℝ × ℝ × ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  if s.1 = 0 then v + (s.2.1 * t) • gaussianTranslateLp 0
  else funTranslationFlow (s.1 * t) v

private noncomputable def evalOpsLp :
    List (ℝ × ℝ × ℝ) → Lp ℝ 2 (volume : Measure ℝ) → ℝ → Lp ℝ 2 (volume : Measure ℝ)
  | [], v, _ => v
  | s :: rest, v, t =>
    if t ≤ s.2.2 then stepEvalLp s v t else evalOpsLp rest (stepEndLp s v) (t - s.2.2)

private lemma stepEndLp_eq_toLp (s : ℝ × ℝ × ℝ) {v : ℝ → ℝ} (hv : MemLp v 2 volume) :
    stepEndLp s (hv.toLp v) = (memLp_stepEnd hv).toLp (stepEnd s v) := by
  apply Lp.ext
  dsimp [stepEndLp]
  split_ifs with hs1
  · filter_upwards [Lp.coeFn_add (hv.toLp v) ((s.2.1 * s.2.2) • gaussianTranslateLp 0),
      hv.coeFn_toLp, Lp.coeFn_smul (s.2.1 * s.2.2) (gaussianTranslateLp 0),
      coeFn_gaussianTranslateLp 0, (memLp_stepEnd hv).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul, h5]
    simp [stepEnd, hs1, mul_assoc]
  · have hshift : (fun x : ℝ ↦ (hv.toLp v : ℝ → ℝ) (x + s.1 * s.2.2)) =ᵐ[volume]
        fun x : ℝ ↦ v (x + s.1 * s.2.2) :=
      (measurePreserving_add_right volume (s.1 * s.2.2)).quasiMeasurePreserving.ae_eq_comp
        hv.coeFn_toLp
    filter_upwards [coeFn_funTranslationFlow (s.1 * s.2.2) (hv.toLp v), hshift,
      (memLp_stepEnd hv).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
    simp [stepEnd, hs1]

private lemma evalOpsLp_eq_toLp (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s)
    {v : ℝ → ℝ} (hv : MemLp v 2 volume) (t : ℝ) :
    evalOpsLp ops (hv.toLp v) t = (memLp_evalOps ops hops hv t).toLp (evalOps ops v t) := by
  induction ops generalizing v t with
  | nil => rfl
  | cons s rest ih =>
    have hrest : ∀ r ∈ rest, stepValid r := fun r hr ↦ hops r (by simp [hr])
    dsimp [evalOpsLp]
    split_ifs with ht
    · apply Lp.ext
      dsimp [stepEvalLp]
      split_ifs with hs1
      · filter_upwards [Lp.coeFn_add (hv.toLp v) ((s.2.1 * t) • gaussianTranslateLp 0),
          hv.coeFn_toLp, Lp.coeFn_smul (s.2.1 * t) (gaussianTranslateLp 0),
          coeFn_gaussianTranslateLp 0,
          (memLp_evalOps (s :: rest) hops hv t).coeFn_toLp] with x h1 h2 h3 h4 h5
        rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul, h5]
        simp [evalOps, ht, stepEval, hs1, mul_assoc]
      · have hshift : (fun x : ℝ ↦ (hv.toLp v : ℝ → ℝ) (x + s.1 * t)) =ᵐ[volume]
            fun x : ℝ ↦ v (x + s.1 * t) :=
          (measurePreserving_add_right volume (s.1 * t)).quasiMeasurePreserving.ae_eq_comp
            hv.coeFn_toLp
        filter_upwards [coeFn_funTranslationFlow (s.1 * t) (hv.toLp v), hshift,
          (memLp_evalOps (s :: rest) hops hv t).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, h3]
        simp [evalOps, ht, stepEval, hs1]
    · have ih_step := ih hrest (memLp_stepEnd (s := s) hv) (t - s.2.2)
      rw [stepEndLp_eq_toLp s hv]
      refine ih_step.trans (Lp.ext ?_)
      filter_upwards [(memLp_evalOps rest hrest (memLp_stepEnd hv) (t - s.2.2)).coeFn_toLp,
        (memLp_evalOps (s :: rest) hops hv t).coeFn_toLp] with x h1 h2
      rw [h1, h2]
      simp [evalOps, ht]

private noncomputable def spanGaussianLp : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  Submodule.span ℝ (Set.range gaussianTranslateLp)

private lemma funTranslationFlow_mem_spanGaussianLp (r : ℝ)
    {v : Lp ℝ 2 (volume : Measure ℝ)} (hv : v ∈ spanGaussianLp) :
    funTranslationFlow r v ∈ spanGaussianLp := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, rfl⟩
    rw [funTranslationFlow_gaussianTranslateLp]
    exact Submodule.subset_span ⟨u - r, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [map_add] using Submodule.add_mem spanGaussianLp hx hy
  | smul c x _ hx => simpa [map_smul] using Submodule.smul_mem spanGaussianLp c hx

private lemma continuous_funTranslationFlow_of_mem {v : Lp ℝ 2 (volume : Measure ℝ)}
    (hv : v ∈ spanGaussianLp) :
    Continuous (fun r : ℝ ↦ funTranslationFlow r v) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u, rfl⟩
    have hcomp : Continuous (fun r : ℝ ↦ gaussianTranslateLp (u - r)) :=
      continuous_gaussianTranslateLp.comp (continuous_const.sub continuous_id)
    simpa only [funTranslationFlow_gaussianTranslateLp] using hcomp
  | zero =>
    simpa [map_zero] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : Lp ℝ 2 volume)))
  | add x y _ _ hx hy =>
    simpa only [map_add, Pi.add_def] using hx.add hy
  | smul c x _ hx =>
    simpa only [map_smul, Pi.smul_def] using hx.const_smul c

private lemma stepEndLp_mem_spanGaussianLp (s : ℝ × ℝ × ℝ) {v : Lp ℝ 2 (volume : Measure ℝ)}
    (hv : v ∈ spanGaussianLp) :
    stepEndLp s v ∈ spanGaussianLp := by
  dsimp [stepEndLp]
  split_ifs
  · exact Submodule.add_mem _ hv
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  · exact funTranslationFlow_mem_spanGaussianLp _ hv

private lemma evalOpsLp_zero (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    evalOpsLp ops v 0 = v := by
  cases ops with
  | nil => rfl
  | cons s rest =>
    have hs : 0 ≤ s.2.2 := (hops s (by simp)).2.1
    simp only [evalOpsLp, hs, ↓reduceIte, stepEvalLp]
    split_ifs <;> simp

private lemma continuous_evalOpsLp (ops : List (ℝ × ℝ × ℝ)) (hops : ∀ s ∈ ops, stepValid s)
    {v : Lp ℝ 2 (volume : Measure ℝ)} (hv : v ∈ spanGaussianLp) :
    Continuous (fun t : ℝ ↦ evalOpsLp ops v t) := by
  induction ops generalizing v with
  | nil => exact continuous_const
  | cons s rest ih =>
    have hrest : ∀ r ∈ rest, stepValid r := fun r hr ↦ hops r (by simp [hr])
    have h1 : Continuous (fun t : ℝ ↦ stepEvalLp s v t) := by
      rw [show (fun t : ℝ ↦ stepEvalLp s v t) = fun t : ℝ ↦
          if s.1 = 0 then v + (s.2.1 * t) • gaussianTranslateLp 0
          else funTranslationFlow (s.1 * t) v from rfl]
      split_ifs
      · exact continuous_const.add
          ((continuous_const.mul continuous_id).smul continuous_const)
      · exact (continuous_funTranslationFlow_of_mem hv).comp
          (continuous_const.mul continuous_id)
    have h2 : Continuous (fun t : ℝ ↦ evalOpsLp rest (stepEndLp s v) (t - s.2.2)) :=
      (ih hrest (stepEndLp_mem_spanGaussianLp s hv)).comp (continuous_id.sub continuous_const)
    refine Continuous.if_le h1 h2 continuous_id continuous_const fun t ht ↦ ?_
    rw [ht, sub_self, evalOpsLp_zero rest hrest]
    rfl

private noncomputable def gaussianSynthOps (h : ℝ) :
    (N : ℕ) → (Fin (N + 1) → ℝ) → List (ℝ × ℝ × ℝ)
  | 0, a => [(0, bangSign (a 0), |a 0|)]
  | N + 1, a =>
    gaussianSynthOps h N (fun n ↦ a n.succ) ++ [(-1, 0, h), (0, bangSign (a 0), |a 0|)]

private lemma gaussianSynthOps_valid {h : ℝ} (hh : 0 < h) :
    ∀ (N : ℕ) (a : Fin (N + 1) → ℝ) (s : ℝ × ℝ × ℝ),
      s ∈ gaussianSynthOps h N a → stepValid s
  | 0, a, s, hs => by
    simp only [gaussianSynthOps, List.mem_singleton] at hs
    subst hs
    exact ⟨Or.inl rfl, abs_nonneg _, Or.inr (Or.inl rfl), bangSign_mem _⟩
  | N + 1, a, s, hs => by
    simp only [gaussianSynthOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hhead | rfl | rfl
    · exact gaussianSynthOps_valid hh N (fun n ↦ a n.succ) s hhead
    · exact ⟨Or.inr rfl, hh.le, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inl rfl, abs_nonneg _, Or.inr (Or.inl rfl), bangSign_mem _⟩

private lemma evalEnd_gaussianSynthOps (h : ℝ) :
    ∀ (N : ℕ) (a : Fin (N + 1) → ℝ) (x : ℝ),
      evalEnd (gaussianSynthOps h N a) 0 x =
        ∑ n : Fin (N + 1), a n * Real.exp (-(x - (n : ℝ) * h) ^ 2)
  | 0, a, x => by
    simp [gaussianSynthOps, evalEnd, stepEnd, bangSign_mul_abs]
  | N + 1, a, x => by
    rw [gaussianSynthOps, evalEnd_append]
    have ih := evalEnd_gaussianSynthOps h N (fun n ↦ a n.succ)
    change stepEnd (0, bangSign (a 0), |a 0|)
      (stepEnd (-1, 0, h) (evalEnd (gaussianSynthOps h N (fun n ↦ a n.succ)) 0)) x = _
    dsimp [stepEnd]
    simp only [↓reduceIte, show (-1 : ℝ) ≠ 0 by norm_num, ih (x + -1 * h), bangSign_mul_abs]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [add_comm (a 0 * Real.exp (-(x - (((0 : Fin (N + 2)) : ℕ) : ℝ) * h) ^ 2))]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 2
      rw [Fin.val_succ]
      push_cast
      ring
    · simp

private lemma totalTime_gaussianSynthOps (h : ℝ) :
    ∀ (N : ℕ) (a : Fin (N + 1) → ℝ),
      totalTime (gaussianSynthOps h N a) = h * (N : ℝ) + ∑ n : Fin (N + 1), |a n|
  | 0, a => by
    simp [gaussianSynthOps, totalTime]
  | N + 1, a => by
    have ih := totalTime_gaussianSynthOps h N (fun n ↦ a n.succ)
    have hadd : ∀ l₁ l₂ : List (ℝ × ℝ × ℝ), totalTime (l₁ ++ l₂) = totalTime l₁ + totalTime l₂ := by
      intro l₁ l₂; induction l₁ with
      | nil => simp [totalTime]
      | cons s r ihr => simp [totalTime, ihr, add_assoc]
    rw [gaussianSynthOps, hadd, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [totalTime, add_zero, Nat.cast_add, Nat.cast_one]
    ring

private lemma coeFn_sum_fin {N : ℕ} (v : Fin (N + 1) → Lp ℝ 2 (volume : Measure ℝ))
    (g : Fin (N + 1) → ℝ → ℝ) (hv : ∀ n : Fin (N + 1), (v n : ℝ → ℝ) =ᵐ[volume] g n) :
    (⇑(∑ n : Fin (N + 1), v n) : ℝ → ℝ) =ᵐ[volume] fun x ↦ ∑ n : Fin (N + 1), g n x := by
  have hmem : ∀ s : Finset (Fin (N + 1)),
      (⇑(∑ n ∈ s, v n) : ℝ → ℝ) =ᵐ[volume] fun x ↦ ∑ n ∈ s, g n x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)).trans (Filter.Eventually.of_forall fun _ ↦ rfl)
    | insert a s ha ih =>
      conv_lhs => rw [Finset.sum_insert ha]
      refine (Lp.coeFn_add (v a) (∑ n ∈ s, v n)).trans ?_
      filter_upwards [hv a, ih] with x ha_x hs_x
      simp only [Pi.add_apply, Finset.sum_insert ha]
      rw [ha_x, hs_x]
  exact hmem Finset.univ

end BangBangPrivate

namespace MeasureTheory

open BangBangPrivate

/-- **Exact bang-bang PDE synthesis of finite Gaussian sums**:
For every `N : ℕ`, `h > 0`, and `a : Fin (N + 1) → ℝ`, there exist horizon `T = h * N + ∑ n, |a n|`,
piecewise-constant bang-bang controls `c₁, c₂ : ℝ → {-1, 0, 1}`, a switching grid
`0 = τ 0 ≤ ... ≤ τ K = T`, and a jointly continuous trajectory `u : ℝ → ℝ → ℝ` with `u 0 = 0`,
`L²(ℝ)` continuity `Continuous (fun t ↦ (hu t).toLp (u t))`, and exact pointwise PDE derivatives
`u_t = c₁(t) u_x + c₂(t) e^{-x^2}` on every open interval `(τ k, τ (k + 1))` such that
`u(T, x) = ∑ n : Fin (N + 1), a n * exp (-(x - n * h)^2)`. -/
theorem exists_bangBang_exact_gaussianSum
    (N : ℕ) {h : ℝ} (hh : 0 < h) (a : Fin (N + 1) → ℝ) :
    ∃ (T : ℝ) (_ : 0 ≤ T) (c₁ c₂ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
      (K : ℕ) (τ : ℕ → ℝ) (hu : ∀ t : ℝ, MemLp (u t) 2 volume),
      T = h * (N : ℝ) + ∑ n : Fin (N + 1), |a n| ∧
      τ 0 = 0 ∧ τ K = T ∧ Monotone τ ∧
      (∀ t : ℝ, c₁ t ∈ ({-1, 0, 1} : Set ℝ) ∧ c₂ t ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (∀ x : ℝ, u 0 x = 0) ∧
      (Continuous fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      Continuous (fun t : ℝ ↦ (hu t).toLp (u t)) ∧
      (∀ k : ℕ, k < K → ∀ t ∈ Set.Ioo (τ k) (τ (k + 1)), ∀ x : ℝ,
        ∃ ut ux : ℝ,
          HasDerivAt (fun s ↦ u s x) ut t ∧
          HasDerivAt (fun y ↦ u t y) ux x ∧
          ut = c₁ t * ux + c₂ t * Real.exp (-x ^ 2)) ∧
      (∀ x : ℝ, u T x = ∑ n : Fin (N + 1), a n * Real.exp (-(x - (n : ℝ) * h) ^ 2)) ∧
      (hu T).toLp (u T) = ∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * h) := by
  let ops := gaussianSynthOps h N a
  have hops : ∀ s ∈ ops, stepValid s := gaussianSynthOps_valid hh N a
  let T := totalTime ops
  let c₁ := evalCtrl₁ ops
  let c₂ := evalCtrl₂ ops
  let u : ℝ → ℝ → ℝ := evalOps ops 0
  let K := ops.length
  let τ := opsTime ops
  have hmem0 : MemLp (0 : ℝ → ℝ) 2 volume := MemLp.zero
  have hu : ∀ t : ℝ, MemLp (u t) 2 volume :=
    fun t ↦ memLp_evalOps ops hops hmem0 t
  have hT_nonneg : 0 ≤ T := totalTime_nonneg ops hops
  have hT_eq : T = h * (N : ℝ) + ∑ n : Fin (N + 1), |a n| :=
    totalTime_gaussianSynthOps h N a
  refine ⟨T, hT_nonneg, c₁, c₂, u, K, τ, hu, hT_eq, opsTime_zero ops, opsTime_length ops,
    monotone_opsTime ops hops, evalCtrl_mem ops hops,
    fun x ↦ evalOps_zero ops hops 0 x,
    continuous_evalOps ops hops continuous_const, ?_,
    fun k hk t ht x ↦
      hasDerivAt_evalOps_of_mem_Ioo ops hops (differentiable_const (0 : ℝ)) hk ht x,
    fun x ↦ ?_, ?_⟩
  · have h_lp_eq : (fun t : ℝ ↦ (hu t).toLp (u t)) =
        fun t : ℝ ↦ evalOpsLp ops (hmem0.toLp 0) t := by
      funext t
      exact (evalOpsLp_eq_toLp ops hops hmem0 t).symm
    rw [h_lp_eq]
    have h0_mem : hmem0.toLp 0 ∈ spanGaussianLp := by
      rw [MemLp.toLp_zero]
      exact Submodule.zero_mem _
    exact continuous_evalOpsLp ops hops h0_mem
  · exact (evalOps_totalTime ops hops 0 x).trans (evalEnd_gaussianSynthOps h N a x)
  · apply Lp.ext
    have hsum_ae :
        (⇑(∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * h)) : ℝ → ℝ) =ᵐ[volume]
          fun x ↦ ∑ n : Fin (N + 1), a n * Real.exp (-(x - (n : ℝ) * h) ^ 2) := by
      refine coeFn_sum_fin (fun n ↦ a n • gaussianTranslateLp ((n : ℝ) * h))
        (fun n x ↦ a n * Real.exp (-(x - (n : ℝ) * h) ^ 2)) fun n ↦ ?_
      filter_upwards [Lp.coeFn_smul (a n) (gaussianTranslateLp ((n : ℝ) * h)),
        coeFn_gaussianTranslateLp ((n : ℝ) * h)] with x hsmul hg
      rw [hsmul, Pi.smul_apply, hg, smul_eq_mul]
    filter_upwards [(hu T).coeFn_toLp, hsum_ae] with x h1 h2
    rw [h1, h2]
    exact (evalOps_totalTime ops hops 0 x).trans (evalEnd_gaussianSynthOps h N a x)

/-- **Bang-bang controllability of `u_t = c₁(t) u_x + c₂(t) e^{-x^2}` in `L²(ℝ)`**:
For every target `f ∈ L²(ℝ)` and `ε > 0`, there exist `T ≥ 0`, bang-bang controls
`c₁, c₂ : ℝ → {-1, 0, 1}`, and a piecewise-smooth `L²(ℝ)`-continuous solution `u` of
`u_t = c₁(t) u_x + c₂(t) e^{-x^2}` starting from `u(0, x) = 0` such that `‖f - u(T, ·)‖₂ < ε`. -/
theorem exists_bangBang_gaussianControl_approx
    (f : Lp ℝ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : ℝ) (_ : 0 ≤ T) (c₁ c₂ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
      (K : ℕ) (τ : ℕ → ℝ) (hu : ∀ t : ℝ, MemLp (u t) 2 volume),
      τ 0 = 0 ∧ τ K = T ∧ Monotone τ ∧
      (∀ t : ℝ, c₁ t ∈ ({-1, 0, 1} : Set ℝ) ∧ c₂ t ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (∀ x : ℝ, u 0 x = 0) ∧
      (Continuous fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      Continuous (fun t : ℝ ↦ (hu t).toLp (u t)) ∧
      (∀ k : ℕ, k < K → ∀ t ∈ Set.Ioo (τ k) (τ (k + 1)), ∀ x : ℝ,
        ∃ ut ux : ℝ,
          HasDerivAt (fun s ↦ u s x) ut t ∧
          HasDerivAt (fun y ↦ u t y) ux x ∧
          ut = c₁ t * ux + c₂ t * Real.exp (-x ^ 2)) ∧
      ‖f - (hu T).toLp (u T)‖ < ε := by
  obtain ⟨h, hh_pos, N, a, ha⟩ := exists_gaussianTranslateLp_sum_lt f hε
  obtain ⟨T, hT_nonneg, c₁, c₂, u, K, τ, hu, _, hτ0, hτK, hτ_mono, hctrl, hu0, hu_cont,
    hu_lp_cont, hpde, _, huT_sum⟩ :=
    exists_bangBang_exact_gaussianSum N hh_pos (fun n : Fin (N + 1) ↦ a n)
  refine ⟨T, hT_nonneg, c₁, c₂, u, K, τ, hu, hτ0, hτK, hτ_mono, hctrl, hu0, hu_cont,
    hu_lp_cont, hpde, ?_⟩
  rw [huT_sum, Fin.sum_univ_eq_sum_range
    (fun n : ℕ ↦ a n • gaussianTranslateLp ((n : ℝ) * h)) (N + 1)]
  exact ha

/-- **Explicit Theorem 3 bang-bang control schedule**:
When `x ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)` is integrable, the control durations and signs
in `exists_bangBang_gaussianControl_approx` are given explicitly by
`a n = Real.gaussianBumpCoeff (f : ℝ → ℝ) N h n`. -/
theorem exists_bangBang_gaussianControl_approx_of_integrable
    (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf_int : Integrable (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (h : ℝ) (_ : 0 < h) (T : ℝ) (_ : 0 ≤ T) (c₁ c₂ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
      (K : ℕ) (τ : ℕ → ℝ) (hu : ∀ t : ℝ, MemLp (u t) 2 volume),
      T = h * (N : ℝ) + ∑ n : Fin (N + 1), |Real.gaussianBumpCoeff (f : ℝ → ℝ) N h n| ∧
      τ 0 = 0 ∧ τ K = T ∧ Monotone τ ∧
      (∀ t : ℝ, c₁ t ∈ ({-1, 0, 1} : Set ℝ) ∧ c₂ t ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (∀ x : ℝ, u 0 x = 0) ∧
      (Continuous fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      Continuous (fun t : ℝ ↦ (hu t).toLp (u t)) ∧
      (∀ k : ℕ, k < K → ∀ t ∈ Set.Ioo (τ k) (τ (k + 1)), ∀ x : ℝ,
        ∃ ut ux : ℝ,
          HasDerivAt (fun s ↦ u s x) ut t ∧
          HasDerivAt (fun y ↦ u t y) ux x ∧
          ut = c₁ t * ux + c₂ t * Real.exp (-x ^ 2)) ∧
      ‖f - (hu T).toLp (u T)‖ < ε := by
  obtain ⟨N, t₀, ht₀_pos, happrox⟩ := exists_gaussianBumpCoeff_sum_lt_of_integrable f hf_int hε
  let h : ℝ := t₀ / 2
  have hh_pos : 0 < h := half_pos ht₀_pos
  have hh_lt : |h| < t₀ := by rw [abs_of_pos hh_pos]; exact half_lt_self ht₀_pos
  let a : Fin (N + 1) → ℝ := fun n ↦ Real.gaussianBumpCoeff (f : ℝ → ℝ) N h n
  obtain ⟨T, hT_nonneg, c₁, c₂, u, K, τ, hu, hT_eq, hτ0, hτK, hτ_mono, hctrl, hu0, hu_cont,
    hu_lp_cont, hpde, _, huT_sum⟩ := exists_bangBang_exact_gaussianSum N hh_pos a
  refine ⟨N, h, hh_pos, T, hT_nonneg, c₁, c₂, u, K, τ, hu, hT_eq, hτ0, hτK, hτ_mono, hctrl, hu0,
    hu_cont, hu_lp_cont, hpde, ?_⟩
  rw [huT_sum, Fin.sum_univ_eq_sum_range
    (fun n : ℕ ↦ Real.gaussianBumpCoeff (f : ℝ → ℝ) N h n • gaussianTranslateLp ((n : ℝ) * h))
    (N + 1)]
  exact happrox h hh_pos.ne' hh_lt

/-- **Optimality benchmark (`e^{-(x + 10)^2}`)**:
Directly using left transport `c₁ = +1`, the target `gaussianTranslateLp (-10)` is reached
exactly from `u(0, x) = 0` in two bang-bang phases of total duration `T = 11`. -/
theorem exists_bangBang_exact_gaussianTranslate_neg_ten :
    ∃ (c₁ c₂ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (τ : ℕ → ℝ) (hu : ∀ t : ℝ, MemLp (u t) 2 volume),
      τ 0 = 0 ∧ τ 2 = 11 ∧ Monotone τ ∧
      (∀ t : ℝ, c₁ t ∈ ({-1, 0, 1} : Set ℝ) ∧ c₂ t ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (∀ x : ℝ, u 0 x = 0) ∧
      (Continuous fun p : ℝ × ℝ ↦ u p.1 p.2) ∧
      Continuous (fun t : ℝ ↦ (hu t).toLp (u t)) ∧
      (∀ k : ℕ, k < 2 → ∀ t ∈ Set.Ioo (τ k) (τ (k + 1)), ∀ x : ℝ,
        ∃ ut ux : ℝ,
          HasDerivAt (fun s ↦ u s x) ut t ∧
          HasDerivAt (fun y ↦ u t y) ux x ∧
          ut = c₁ t * ux + c₂ t * Real.exp (-x ^ 2)) ∧
      (∀ x : ℝ, u 11 x = Real.exp (-(x + 10) ^ 2)) ∧
      (hu 11).toLp (u 11) = gaussianTranslateLp (-10) := by
  let ops : List (ℝ × ℝ × ℝ) := [(0, 1, 1), (1, 0, 10)]
  have hops : ∀ s ∈ ops, stepValid s := by
    intro s hs
    simp only [ops, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨Or.inl rfl, by norm_num, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr rfl, by norm_num, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  let u : ℝ → ℝ → ℝ := evalOps ops 0
  have hmem0 : MemLp (0 : ℝ → ℝ) 2 volume := MemLp.zero
  have hu : ∀ t : ℝ, MemLp (u t) 2 volume := fun t ↦ memLp_evalOps ops hops hmem0 t
  have hT : totalTime ops = 11 := by simp [ops, totalTime]; norm_num
  have hlen : ops.length = 2 := rfl
  refine ⟨evalCtrl₁ ops, evalCtrl₂ ops, u, opsTime ops, hu, opsTime_zero ops, ?_,
    monotone_opsTime ops hops, evalCtrl_mem ops hops,
    fun x ↦ evalOps_zero ops hops 0 x,
    continuous_evalOps ops hops continuous_const, ?_,
    fun k hk t ht x ↦
      hasDerivAt_evalOps_of_mem_Ioo ops hops (differentiable_const (0 : ℝ)) hk ht x,
    fun x ↦ ?_, ?_⟩
  · rw [← hlen, opsTime_length ops, hT]
  · have h_lp_eq : (fun t : ℝ ↦ (hu t).toLp (u t)) =
        fun t : ℝ ↦ evalOpsLp ops (hmem0.toLp 0) t := by
      funext t
      exact (evalOpsLp_eq_toLp ops hops hmem0 t).symm
    rw [h_lp_eq]
    have h0_mem : hmem0.toLp 0 ∈ spanGaussianLp := by
      rw [MemLp.toLp_zero]
      exact Submodule.zero_mem _
    exact continuous_evalOpsLp ops hops h0_mem
  · dsimp [u]
    rw [← hT, evalOps_totalTime ops hops 0 x]
    simp [ops, evalEnd, stepEnd]
  · apply Lp.ext
    filter_upwards [(hu 11).coeFn_toLp, coeFn_gaussianTranslateLp (-10)] with x h1 h2
    rw [h1, h2]
    dsimp [u]
    rw [← hT, evalOps_totalTime ops hops 0 x]
    simp [ops, evalEnd, stepEnd]

end MeasureTheory

end Papers.arxiv_0805_3795
