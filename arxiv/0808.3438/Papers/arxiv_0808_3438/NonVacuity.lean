/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_0808_3438.Defs

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_0808_3438.AuxiliaryHyperbolic

/-!
# Joint Non-Vacuity of Standing Hypotheses

This module exhibits a concrete, non-degenerate physical parameter tuple together with a
non-constant density of states `N(\xi) = 1 + \sqrt{\max(\xi, 0)}` satisfying all standing
assumptions of Shuji Watanabe's paper *A mathematical proof that the transition to a
superconducting state is a second-order phase transition* (`arXiv:0808.3438v1`,
`main.tex`).

## Main declarations

* `Papers.«arxiv-0808.3438».standing_hypotheses_nonvacuous`: joint inhabitation witness showing
  the simultaneous satisfiability of positivity of all physical constants,
  `\hbar \omega_D \leq \mu`, `IsTransitionTemperature`, `IsSmallCutoff`, and `IsAdmissibleDOS`.

## Source correspondence

* `main.tex` §1–§2 (Definition 1.1, Eq. (2.2), Remark 1.3).
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Real

namespace Papers.arxiv_0808_3438

private noncomputable def witnessIntegral : ℝ :=
  ∫ η in (1 / 10 : ℝ)..(1 / 2 : ℝ), Real.tanh η / η

private noncomputable def witnessU₀ : ℝ :=
  1 / witnessIntegral

private noncomputable def witnessDOS (ξ : ℝ) : ℝ :=
  1 + Real.sqrt (max ξ 0)

private lemma hbar_two_pi : hbar (2 * Real.pi) = 1 := by
  rw [hbar_def, div_self (mul_pos zero_lt_two Real.pi_pos).ne']

private lemma witnessIntegral_pos : 0 < witnessIntegral := by
  have hle : (1 / 10 : ℝ) < 1 / 2 := by norm_num
  have hcont : ContinuousOn (fun η : ℝ ↦ Real.tanh η / η) (Icc (1 / 10) (1 / 2)) :=
    contDiff_tanhDiv.continuous.continuousOn.congr fun η hη ↦
      (tanhDiv_of_ne_zero (by linarith [hη.1])).symm
  have hnonneg : ∀ η ∈ Ioc (1 / 10 : ℝ) (1 / 2), 0 ≤ Real.tanh η / η := by
    intro η hη
    have hη_ne : η ≠ 0 := by linarith [hη.1]
    rw [← tanhDiv_of_ne_zero hη_ne]
    exact (tanhDiv_pos η).le
  have hex : ∃ c ∈ Icc (1 / 10 : ℝ) (1 / 2), 0 < Real.tanh c / c := by
    refine ⟨1 / 10, left_mem_Icc.mpr hle.le, ?_⟩
    rw [← tanhDiv_of_ne_zero (by norm_num : (1 / 10 : ℝ) ≠ 0)]
    exact tanhDiv_pos (1 / 10)
  exact intervalIntegral.integral_pos hle hcont hnonneg hex

private lemma witnessIntegral_le : witnessIntegral ≤ 2 / 5 := by
  have hle : (1 / 10 : ℝ) ≤ 1 / 2 := by norm_num
  have hcont : ContinuousOn (fun η : ℝ ↦ Real.tanh η / η) (uIcc (1 / 10) (1 / 2)) := by
    rw [uIcc_of_le hle]
    exact contDiff_tanhDiv.continuous.continuousOn.congr fun η hη ↦
      (tanhDiv_of_ne_zero (by linarith [hη.1])).symm
  have hmono : witnessIntegral ≤ ∫ _ in (1 / 10 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hle hcont.intervalIntegrable
      intervalIntegrable_const fun η hη ↦ ?_
    have hη_ne : η ≠ 0 := by linarith [hη.1]
    rw [← tanhDiv_of_ne_zero hη_ne]
    exact tanhDiv_le_one η
  have hconst : ∫ _ in (1 / 10 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) = 2 / 5 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith

private lemma witnessU₀_pos : 0 < witnessU₀ :=
  div_pos one_pos witnessIntegral_pos

private lemma inv_witnessU₀_mul_one : 1 / (witnessU₀ * 1) = witnessIntegral := by
  rw [mul_one, witnessU₀, one_div_one_div]

private lemma witness_isTransitionTemperature :
    IsTransitionTemperature (1 / 10) 1 1 (2 * Real.pi) 1 witnessU₀ 1 := by
  rw [isTransitionTemperature_def]
  refine ⟨by norm_num, ?_⟩
  rw [inv_witnessU₀_mul_one, hbar_two_pi]
  have hupper : (1 : ℝ) * 1 / (2 * 1 * 1) = 1 / 2 := by norm_num
  rw [hupper]
  rfl

private lemma witness_isSmallCutoff :
    IsSmallCutoff (1 / 10) 1 1 (2 * Real.pi) 1 witnessU₀ 1 := by
  rw [isSmallCutoff_def, inv_witnessU₀_mul_one, hbar_two_pi, mul_one]
  have hexp_inv : (3 / 5 : ℝ) ≤ Real.exp (-(2 / 5 : ℝ)) := by
    have h := Real.add_one_le_exp (-(2 / 5 : ℝ))
    linarith
  have hexp_le : Real.exp (2 / 5 : ℝ) ≤ 5 / 3 := by
    rw [Real.exp_neg] at hexp_inv
    have hpos : 0 < Real.exp (2 / 5 : ℝ) := Real.exp_pos _
    have hmul : (3 / 5 : ℝ) * Real.exp (2 / 5 : ℝ) ≤ 1 := by
      calc (3 / 5 : ℝ) * Real.exp (2 / 5 : ℝ)
          ≤ (Real.exp (2 / 5 : ℝ))⁻¹ * Real.exp (2 / 5 : ℝ) := by gcongr
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have hexp_I : Real.exp witnessIntegral ≤ 5 / 3 :=
    (Real.exp_le_exp.mpr witnessIntegral_le).trans hexp_le
  linarith

private lemma continuous_witnessDOS : Continuous witnessDOS :=
  continuous_const.add ((continuous_id.max continuous_const).sqrt)

private lemma witnessDOS_zero : witnessDOS 0 = 1 := by
  simp [witnessDOS]

private lemma witnessDOS_isBigO_sqrt : witnessDOS =O[atTop] Real.sqrt := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
  have hξ0 : 0 ≤ ξ := zero_le_one.trans hξ
  have hsqrt_ge : 1 ≤ Real.sqrt ξ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hξ
  have hsqrt_nonneg : 0 ≤ Real.sqrt ξ := Real.sqrt_nonneg ξ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, witnessDOS, max_eq_left hξ0,
    abs_of_nonneg (by linarith), abs_of_nonneg hsqrt_nonneg]
  linarith

private lemma witness_isAdmissibleDOS :
    IsAdmissibleDOS 1 (2 * Real.pi) 2 witnessDOS := by
  rw [isAdmissibleDOS_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ξ _
    dsimp [witnessDOS]
    linarith [Real.sqrt_nonneg (max ξ 0)]
  · rw [witnessDOS_zero]
    norm_num
  · exact continuous_witnessDOS.intervalIntegrable _ _
  · exact continuous_witnessDOS.locallyIntegrable.locallyIntegrableOn _
  · exact witnessDOS_isBigO_sqrt

/-- Joint non-vacuity of all standing physical and regularity hypotheses of `arXiv:0808.3438v1`:
there exist positive physical constants `\varepsilon, k_B, \omega_D, h, \mu, N_0, U_0, T_c` and
a non-constant density of states `N(\xi) = 1 + \sqrt{\max(\xi, 0)}` satisfying `N_0 = N(0)`,
`\hbar \omega_D \leq \mu`, `IsTransitionTemperature`, `IsSmallCutoff`, and `IsAdmissibleDOS`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (ε kB ωD hPlanck μ N₀ U₀ Tc : ℝ) (N : ℝ → ℝ),
      0 < ε ∧ 0 < kB ∧ 0 < ωD ∧ 0 < hPlanck ∧ 0 < μ ∧
      N₀ = N 0 ∧ 0 < N₀ ∧ 0 < U₀ ∧ 0 < Tc ∧
      hbar hPlanck * ωD ≤ μ ∧
      IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc ∧
      IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc ∧
      IsAdmissibleDOS ωD hPlanck μ N := by
  refine ⟨1 / 10, 1, 1, 2 * Real.pi, 2, 1, witnessU₀, 1, witnessDOS, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, mul_pos zero_lt_two Real.pi_pos, by norm_num,
    witnessDOS_zero.symm, by norm_num, witnessU₀_pos, by norm_num, ?_,
    witness_isTransitionTemperature, witness_isSmallCutoff, witness_isAdmissibleDOS⟩
  rw [hbar_two_pi]
  norm_num

end Papers.arxiv_0808_3438
