/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_0808_3438.Defs
public import Papers.arxiv_0808_3438.GapExistence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_0808_3438.AuxiliaryHyperbolic
import Papers.arxiv_0808_3438.FirstPartials
import Papers.arxiv_0808_3438.GapContinuity
import Papers.arxiv_0808_3438.SecondPartials
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Second-Order Regularity of the BCS Squared Gap Function and Proposition 2.2

This module formalizes Lemma 5.5 and Proposition 2.2 of Shuji Watanabe's
paper *A mathematical proof that the transition to a superconducting state is a second-order
phase transition* (`arXiv:0808.3438v1`, `main.tex`).

## Main declarations

* `Papers.«arxiv-0808.3438».gapIntegral`, `Papers.«arxiv-0808.3438».gapIntegral_def`:
  the integral functional `I[\varphi]` defined in Eq. (5.3).
* `Papers.«arxiv-0808.3438».hasDerivAt_deriv_gapRoot_Ioo`,
  `Papers.«arxiv-0808.3438».gapRoot_secondDeriv_Ioo`: explicit interior formula
  Eq. (5.4) for `f''(T)` on `(0, T_c)`.
* `Papers.«arxiv-0808.3438».tendsto_gapRoot_secondDeriv_zero`,
  `Papers.«arxiv-0808.3438».hasDerivWithinAt_derivWithin_gapRoot_zero`: Step 1 of Lemma 5.5
  (`f''(T) \to 0` as `T \downarrow 0` and `(f')'_+(0) = 0`).
* `Papers.«arxiv-0808.3438».tendsto_gapRoot_secondDeriv_Tc`,
  `Papers.«arxiv-0808.3438».hasDerivWithinAt_derivWithin_gapRoot_Tc`: Step 2 of Lemma 5.5
  (convergence of `f''(T)` as `T \uparrow T_c` to the explicit formula for `f''(T_c)` and left
  differentiability of `f'` at `T_c`).
* `Papers.«arxiv-0808.3438».contDiffOn_two_gapRoot`,
  `Papers.«arxiv-0808.3438».iteratedDerivWithin_two_gapRoot_zero`,
  `Papers.«arxiv-0808.3438».iteratedDerivWithin_two_gapRoot_Tc`: Lemma 5.5
  (`f \in C^2([0, T_c])` with exact endpoint second derivatives `f''(0)` and `f''(T_c)`).
* `Papers.«arxiv-0808.3438».proposition_gapfunction`: Proposition 2.2.

## Source correspondence

* `main.tex` §2 (Proposition 2.2) and §5 (Eq. (5.3),
  Lemma 5.5, Eq. (5.4)).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_0808_3438

/-! ### 1. Integral functional `gapIntegral` and interior formula Eq. (5.4) -/

/-- Integral functional
`I[\varphi] = \int_{2 k_B T_c \varepsilon}^{\hbar \omega_D} \varphi(\xi)\,d\xi`. -/
@[expose] noncomputable def gapIntegral (ε kB ωD hPlanck Tc : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), φ ξ

/-- Definitional unfolding of `gapIntegral`. -/
theorem gapIntegral_def (ε kB ωD hPlanck Tc : ℝ) (φ : ℝ → ℝ) :
    gapIntegral ε kB ωD hPlanck Tc φ =
      ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD), φ ξ :=
  rfl

private lemma isOpen_domainW₁ {ωD hPlanck N₀ U₀ Tc : ℝ} :
    IsOpen (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
  have heq : domainW₁ ωD hPlanck N₀ U₀ Tc =
      { p : ℝ × ℝ | (0 < p.1 ∧ p.1 < Tc) ∧
        (0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) } := by
    ext p; rw [mem_domainW₁]; simp [and_assoc]
  rw [heq]
  exact ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))

private lemma derivWithin_gapRoot_eq_deriv_Ioo {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) T =
      deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T := by
  have hd := hasDerivAt_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall hT
  rw [hd.deriv]
  exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hTc_def.1) T ⟨hT.1.le, hT.2.le⟩)

/-- Interior second derivative (`HasDerivAt` of `deriv f`) on `(0, T_c)` (Eq. (5.4)). -/
theorem hasDerivAt_deriv_gapRoot_Ioo {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    HasDerivAt (deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc))
      ((-partialFst (partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2))
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
          partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) ^ 2 +
        2 *
          partialSnd (partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2))
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
          partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
          partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) -
        partialSnd (partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2))
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
          partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) ^ 2) /
        partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
          (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) ^ 3) T := by
  have hTc : 0 < Tc := hTc_def.1
  let F : ℝ × ℝ → ℝ := fun p ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2
  let f : ℝ → ℝ := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  let W₁ : Set (ℝ × ℝ) := domainW₁ ωD hPlanck N₀ U₀ Tc
  have hW₁_open : IsOpen W₁ := isOpen_domainW₁
  have hp_mem : (T, f T) ∈ W₁ := pair_gapRoot_mem_domainW₁ hε hk hω hh hN hU hTc_def hsmall hT
  have hf_hd : HasDerivAt f (-partialFst F (T, f T) / partialSnd F (T, f T)) T :=
    hasDerivAt_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall hT
  have hF2 : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) F W₁ := by
    rw [show (1 : ℕ∞ω) + 1 = 2 by norm_num]
    exact contDiffOn_two_gapF_W₁ hε hk hN hU hTc hsmall
  have hFst_C1 : ContDiffOn ℝ 1 (partialFst F) W₁ := contDiffOn_partialFst hF2 hW₁_open
  have hSnd_C1 : ContDiffOn ℝ 1 (partialSnd F) W₁ := contDiffOn_partialSnd hF2 hW₁_open
  have hnum : HasDerivAt (fun t ↦ -partialFst F (t, f t))
      (-(partialFst (partialFst F) (T, f T) +
        partialSnd (partialFst F) (T, f T) * (-partialFst F (T, f T) / partialSnd F (T, f T))))
      T :=
    (hasDerivAt_comp_graph_real hW₁_open hFst_C1 hp_mem hf_hd).neg
  have hden : HasDerivAt (fun t ↦ partialSnd F (t, f t))
      (partialFst (partialSnd F) (T, f T) +
        partialSnd (partialSnd F) (T, f T) * (-partialFst F (T, f T) / partialSnd F (T, f T)))
      T :=
    hasDerivAt_comp_graph_real hW₁_open hSnd_C1 hp_mem hf_hd
  have hf_pos : 0 < f T := gapRoot_pos hε hk hω hh hN hU hTc_def hsmall hT
  have hFY_ne : partialSnd F (T, f T) ≠ 0 :=
    (partialSnd_gapF_neg hε hk hN hU hTc hsmall hT.1 hf_pos.le).ne
  have hYT : partialFst (partialSnd F) (T, f T) = partialSnd (partialFst F) (T, f T) :=
    (partialSnd_partialFst_eq_partialFst_partialSnd_gapF
      hε hk hN hU hTc hsmall hT.1 hf_pos).symm
  have hquot := hnum.div hden hFY_ne
  have hcongr : deriv f =ᶠ[𝓝 T] fun t ↦ -partialFst F (t, f t) / partialSnd F (t, f t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hT] with t ht
    exact gapRoot_deriv_formula hε hk hω hh hN hU hTc_def hsmall ht
  refine (hquot.congr_of_eventuallyEq hcongr).congr_deriv ?_
  dsimp only [F, f] at hFY_ne hYT ⊢
  rw [hYT]
  field_simp [hFY_ne]
  ring

/-- Explicit formula for `iteratedDeriv 2 (gapRoot ...) T` on `(0, T_c)` (Eq. (5.4)). -/
theorem gapRoot_secondDeriv_Ioo {ε kB ωD hPlanck N₀ U₀ Tc T : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) (hT : T ∈ Ioo 0 Tc) :
    iteratedDeriv 2 (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T =
      (-partialFst (partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2))
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
          partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) ^ 2 +
        2 *
          partialSnd (partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2))
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
          partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
          partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) -
        partialSnd (partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2))
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) *
          partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
            (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) ^ 2) /
        partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
          (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall hT).deriv

private lemma continuousOn_iteratedDeriv_two_gapRoot_Ioo {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (iteratedDeriv 2 (gapRoot ε kB ωD hPlanck N₀ U₀ Tc)) (Ioo 0 Tc) := by
  have hTc : 0 < Tc := hTc_def.1
  let F : ℝ × ℝ → ℝ := fun p ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2
  let f : ℝ → ℝ := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  let W₁ : Set (ℝ × ℝ) := domainW₁ ωD hPlanck N₀ U₀ Tc
  have hpair : ContinuousOn (fun T ↦ (T, f T)) (Ioo 0 Tc) :=
    continuousOn_id.prodMk ((continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall).mono
      Ioo_subset_Icc_self)
  have hmem_W₁ : ∀ T ∈ Ioo 0 Tc, (T, f T) ∈ W₁ := fun T hT ↦
    pair_gapRoot_mem_domainW₁ hε hk hω hh hN hU hTc_def hsmall hT
  have hmem_pos : ∀ T ∈ Ioo 0 Tc, (T, f T) ∈ { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := fun T hT ↦
    ⟨hT.1, (gapRoot_pos hε hk hω hh hN hU hTc_def hsmall hT).le⟩
  have hFT : ContinuousOn (fun T ↦ partialFst F (T, f T)) (Ioo 0 Tc) :=
    (continuousOn_partialFst_gapF_pos hε hk hN hU hTc hsmall).comp hpair hmem_pos
  have hFY : ContinuousOn (fun T ↦ partialSnd F (T, f T)) (Ioo 0 Tc) :=
    (continuousOn_partialSnd_gapF_pos hε hk hN hU hTc hsmall).comp hpair hmem_pos
  have hFTT : ContinuousOn (fun T ↦ partialFst (partialFst F) (T, f T)) (Ioo 0 Tc) :=
    (continuousOn_partialFst_partialFst_gapF_W₁ hε hk hN hU hTc hsmall).comp hpair hmem_W₁
  have hFTY : ContinuousOn (fun T ↦ partialSnd (partialFst F) (T, f T)) (Ioo 0 Tc) :=
    (continuousOn_partialSnd_partialFst_gapF_W₁ hε hk hN hU hTc hsmall).comp hpair hmem_W₁
  have hFYY : ContinuousOn (fun T ↦ partialSnd (partialSnd F) (T, f T)) (Ioo 0 Tc) :=
    (continuousOn_partialSnd_partialSnd_gapF_W₁ hε hk hN hU hTc hsmall).comp hpair hmem_W₁
  have hnum : ContinuousOn (fun T ↦
      -partialFst (partialFst F) (T, f T) * partialSnd F (T, f T) ^ 2 +
        2 * partialSnd (partialFst F) (T, f T) * partialFst F (T, f T) * partialSnd F (T, f T) -
        partialSnd (partialSnd F) (T, f T) * partialFst F (T, f T) ^ 2) (Ioo 0 Tc) :=
    (((hFTT.neg.mul (hFY.pow 2)).add (((continuousOn_const.mul hFTY).mul hFT).mul hFY)).sub
      (hFYY.mul (hFT.pow 2)))
  refine (hnum.div (hFY.pow 3) fun T hT ↦ pow_ne_zero 3 ?_).congr fun T hT ↦ ?_
  · exact (partialSnd_gapF_neg hε hk hN hU hTc hsmall hT.1
      (gapRoot_pos hε hk hω hh hN hU hTc_def hsmall hT).le).ne
  · exact gapRoot_secondDeriv_Ioo hε hk hω hh hN hU hTc_def hsmall hT

/-! ### 2. Step 1 of Lemma 5.5: behavior at `T = 0` -/

private lemma inv_cosh_sq_le_four_exp_neg_two (u : ℝ) :
    1 / Real.cosh u ^ 2 ≤ 4 * Real.exp (-(2 * u)) := by
  have hexp_ge : Real.exp u / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-u)]
  have hsq_ge : (Real.exp u / 2) ^ 2 ≤ Real.cosh u ^ 2 := by gcongr
  calc 1 / Real.cosh u ^ 2
      ≤ 1 / (Real.exp u / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq_ge
    _ = 4 * Real.exp (-(2 * u)) := by
        rw [div_pow, one_div_div, Real.exp_neg, ← Real.exp_nat_mul]
        congr 1; ring

private lemma abs_mul_tanh_div_cosh_sq_le_four_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    |u * Real.tanh u / Real.cosh u ^ 2| ≤ 4 * Real.exp (-u) := by
  have ht0 : 0 ≤ Real.tanh u := Real.tanh_nonneg hu
  have ht1 : Real.tanh u ≤ 1 := (Real.tanh_lt_one u).le
  have hue : u * Real.exp (-u) ≤ 1 := by
    have h1 : u ≤ Real.exp u := le_trans (by linarith) (Real.add_one_le_exp u)
    calc u * Real.exp (-u)
        ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [abs_of_nonneg (by positivity)]
  calc u * Real.tanh u / Real.cosh u ^ 2
      = (u * Real.tanh u) * (1 / Real.cosh u ^ 2) := by ring
    _ ≤ (u * 1) * (4 * Real.exp (-(2 * u))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht1 hu) (inv_cosh_sq_le_four_exp_neg_two u)
          (by positivity) (by positivity)
    _ = 4 * (u * Real.exp (-u)) * Real.exp (-u) := by
        rw [show -(2 * u) = -u + -u by ring, Real.exp_add]; ring
    _ ≤ 4 * 1 * Real.exp (-u) := by
        gcongr
    _ = 4 * Real.exp (-u) := by ring

private lemma abs_tanh_div_mul_cosh_sq_le_four_exp_neg_two {u : ℝ} (hu : 0 < u) :
    |Real.tanh u / (u * Real.cosh u ^ 2)| ≤ 4 * Real.exp (-(2 * u)) := by
  have htd0 : 0 < tanhDiv u := tanhDiv_pos u
  have htd1 : tanhDiv u ≤ 1 := tanhDiv_le_one u
  have heq : Real.tanh u / (u * Real.cosh u ^ 2) = tanhDiv u * (1 / Real.cosh u ^ 2) := by
    rw [tanhDiv_of_ne_zero hu.ne']
    ring
  rw [heq, abs_of_nonneg (by positivity)]
  calc tanhDiv u * (1 / Real.cosh u ^ 2)
      ≤ 1 * (4 * Real.exp (-(2 * u))) :=
        mul_le_mul htd1 (inv_cosh_sq_le_four_exp_neg_two u) (by positivity) zero_le_one
    _ = 4 * Real.exp (-(2 * u)) := one_mul _

private lemma tendsto_exp_neg_div_pow_nhdsGT_zero {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(α / t)) / t ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hexp : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-(α * u))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ (α * u) ^ k * Real.exp (-(α * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Tendsto.const_mul_atTop hα tendsto_id)
    have h2 : Tendsto (fun u : ℝ ↦ (α ^ k)⁻¹ * ((α * u) ^ k * Real.exp (-(α * u))))
        atTop (𝓝 ((α ^ k)⁻¹ * 0)) := h1.const_mul (α ^ k)⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun u ↦ ?_
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hα.ne'), one_mul]
  refine (hexp.comp hu).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  dsimp [Function.comp_def]
  rw [inv_pow, div_eq_mul_inv, mul_comm (t ^ k)⁻¹, show α * t⁻¹ = α / t by ring]

private lemma tendsto_gapRoot_nhdsGT_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    Tendsto (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (𝓝[>] 0)
      (𝓝 (deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2)) := by
  have hTc : 0 < Tc := hTc_def.1
  have hcont := continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall 0 (left_mem_Icc.mpr hTc.le)
  rw [ContinuousWithinAt, gapRoot_zero hε hk hω hh hN hU hTc_def hsmall] at hcont
  refine hcont.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
  exact mem_of_superset (Ioo_mem_nhdsGT hTc) Ioo_subset_Icc_self

private lemma tendsto_partialSnd_gapRoot_nhdsGT_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    Tendsto
      (fun T ↦ partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
        (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T))
      (𝓝[>] 0)
      (𝓝 (partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
        (0, deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2))) := by
  have hTc : 0 < Tc := hTc_def.1
  let W : Set (ℝ × ℝ) := domainW ωD hPlanck N₀ U₀ Tc
  have h0_mem : (0, gapRoot ε kB ωD hPlanck N₀ U₀ Tc 0) ∈ W :=
    pair_gapRoot_mem_domainW hε hk hω hh hN hU hTc_def hsmall (left_mem_Icc.mpr hTc.le)
  rw [gapRoot_zero hε hk hω hh hN hU hTc_def hsmall] at h0_mem
  have hW_cont := continuousOn_partialSnd_gapF_W hε hk hω hh hN hU hTc hsmall _ h0_mem
  have hpair : Tendsto (fun T ↦ (T, gapRoot ε kB ωD hPlanck N₀ U₀ Tc T))
      (𝓝[>] 0) (𝓝[W] (0, deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2)) := by
    rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
    refine ⟨(tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk
      (tendsto_gapRoot_nhdsGT_zero hε hk hω hh hN hU hTc_def hsmall), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hTc] with T hT
    exact pair_gapRoot_mem_domainW hε hk hω hh hN hU hTc_def hsmall ⟨hT.1.le, hT.2.le⟩
  exact hW_cont.tendsto.comp hpair

/-- Step 1 of Lemma 5.5: `iteratedDeriv 2 (gapRoot ...) T \to 0` as `T \downarrow 0`. -/
theorem tendsto_gapRoot_secondDeriv_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    Tendsto (fun T ↦ iteratedDeriv 2 (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T)
      (𝓝[>] 0) (𝓝 0) := by
  have hTc : 0 < Tc := hTc_def.1
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  let F : ℝ × ℝ → ℝ := fun p ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2
  let f : ℝ → ℝ := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  set Δ : ℝ := deltaGap ε kB ωD hPlanck N₀ U₀ Tc
  have hΔ : 0 < Δ := deltaGap_pos hε hk hN hU hTc hsmall
  -- Since f(0) = \Delta^2 > 0, we have f(T) > \Delta^2 / 2 near T = 0 (fixing main.tex:642).
  set c : ℝ := Real.sqrt (Δ ^ 2 / 2) / (2 * kB)
  have hc : 0 < c := by positivity
  have hf_half : ∀ᶠ T in 𝓝[>] 0, Δ ^ 2 / 2 < f T :=
    (tendsto_gapRoot_nhdsGT_zero hε hk hω hh hN hU hTc_def hsmall).eventually
      (Ioi_mem_nhds (half_lt_self (sq_pos_of_pos hΔ)))
  have hgood : ∀ᶠ T in 𝓝[>] 0, T ∈ Ioo 0 Tc ∧ Δ ^ 2 / 2 < f T :=
    Filter.inter_mem (Ioo_mem_nhdsGT hTc) hf_half
  have harg_ge : ∀ {T ξ : ℝ}, 0 < T → Δ ^ 2 / 2 < f T →
      c / T ≤ Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T) := by
    intro T ξ hT hft
    have hsq : Real.sqrt (Δ ^ 2 / 2) ≤ Real.sqrt (ξ ^ 2 + f T) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ])
    calc c / T = Real.sqrt (Δ ^ 2 / 2) / (2 * kB * T) := by dsimp [c]; ring
      _ ≤ Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T) := by gcongr
  have hFT_bound : ∀ᶠ T in 𝓝[>] 0,
      ‖partialFst F (T, f T)‖ ≤ (2 * (b - a) / kB) * (Real.exp (-(2 * c / T)) / T ^ 2) := by
    filter_upwards [hgood] with T ⟨hT, hft⟩
    have hT0 : 0 < T := hT.1
    have hf_nn : 0 ≤ f T := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ⟨hT0.le, hT.2.le⟩
    rw [partialFst_gapF_of_mem hε hk hN hU hTc hsmall hT0 hf_nn, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * kB * T ^ 2))]
    have hint_le : |∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2| ≤
        (4 * Real.exp (-(2 * c / T))) * (b - a) := by
      have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun ξ ↦ 1 / Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2)
        (C := 4 * Real.exp (-(2 * c / T))) fun ξ _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          refine (inv_cosh_sq_le_four_exp_neg_two _).trans ?_
          have h2 : 2 * c / T ≤ 2 * (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (harg_ge (ξ := ξ) hT0 hft) zero_le_two
          gcongr
      rwa [Real.norm_eq_abs, abs_of_nonneg hba_nn] at h0
    calc (1 / (2 * kB * T ^ 2)) *
          |∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2|
        ≤ (1 / (2 * kB * T ^ 2)) * ((4 * Real.exp (-(2 * c / T))) * (b - a)) := by gcongr
      _ = (2 * (b - a) / kB) * (Real.exp (-(2 * c / T)) / T ^ 2) := by ring
  have hFT_lim : Tendsto (fun T ↦ partialFst F (T, f T)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun T : ℝ ↦ (2 * (b - a) / kB) * (Real.exp (-(2 * c / T)) / T ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_pow_nhdsGT_zero (by positivity : 0 < 2 * c) 2).const_mul _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hFT_bound
  have hFTT_lim : Tendsto (fun T ↦ partialFst (partialFst F) (T, f T)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun T : ℝ ↦ (8 * (b - a) / kB) * (Real.exp (-(c / T)) / T ^ 3))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_pow_nhdsGT_zero hc 3).const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hgood] with T ⟨hT, hft⟩
    have hT0 : 0 < T := hT.1
    have hf_nn : 0 ≤ f T := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ⟨hT0.le, hT.2.le⟩
    rw [partialFst_partialFst_gapF hε hk hN hU hTc hsmall hT0 hf_nn, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : 0 < 1 / (kB * T ^ 3))]
    have hint1 : |∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2| ≤
        (4 * Real.exp (-(c / T))) * (b - a) := by
      have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun ξ ↦ 1 / Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2)
        (C := 4 * Real.exp (-(c / T))) fun ξ _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          refine (inv_cosh_sq_le_four_exp_neg_two _).trans ?_
          have h1 := harg_ge (ξ := ξ) hT0 hft
          have h2 : c / T ≤ 2 * (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) := by
            linarith [div_pos hc hT0]
          gcongr
      rwa [Real.norm_eq_abs, abs_of_nonneg hba_nn] at h0
    have hint2 : |∫ ξ in a..b, (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) *
          Real.tanh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) /
            Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2| ≤
        (4 * Real.exp (-(c / T))) * (b - a) := by
      have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun ξ ↦ (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) *
          Real.tanh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) /
            Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2)
        (C := 4 * Real.exp (-(c / T))) fun ξ _ ↦ by
          rw [Real.norm_eq_abs]
          have harg_nn : 0 ≤ Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T) := by positivity
          refine (abs_mul_tanh_div_cosh_sq_le_four_exp_neg harg_nn).trans ?_
          have h1 := harg_ge (ξ := ξ) hT0 hft
          gcongr
      rwa [Real.norm_eq_abs, abs_of_nonneg hba_nn] at h0
    have hsub : |(∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2) -
          (∫ ξ in a..b, (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) *
            Real.tanh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) /
              Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2)| ≤
        2 * ((4 * Real.exp (-(c / T))) * (b - a)) :=
      (abs_sub _ _).trans (by linarith)
    calc (1 / (kB * T ^ 3)) *
          |(∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2) -
            (∫ ξ in a..b, (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) *
              Real.tanh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) /
                Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2)|
        ≤ (1 / (kB * T ^ 3)) * (2 * ((4 * Real.exp (-(c / T))) * (b - a))) := by gcongr
      _ = (8 * (b - a) / kB) * (Real.exp (-(c / T)) / T ^ 3) := by ring
  have hFTY_lim : Tendsto (fun T ↦ partialSnd (partialFst F) (T, f T)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun T : ℝ ↦
        (4 * (b - a) / (2 * kB) ^ 3) * (Real.exp (-(2 * c / T)) / T ^ 4)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_pow_nhdsGT_zero (by positivity : 0 < 2 * c) 4).const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hgood] with T ⟨hT, hft⟩
    have hT0 : 0 < T := hT.1
    have hf_pos : 0 < f T := gapRoot_pos hε hk hω hh hN hU hTc_def hsmall hT
    rw [partialSnd_partialFst_gapF hε hk hN hU hTc hsmall hT0 hf_pos, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : 0 < 1 / ((2 * kB * T) ^ 3 * T))]
    have hint : |∫ ξ in a..b, Real.tanh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) /
          ((Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) *
            Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2)| ≤
        (4 * Real.exp (-(2 * c / T))) * (b - a) := by
      have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun ξ ↦ Real.tanh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) /
          ((Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) *
            Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2))
        (C := 4 * Real.exp (-(2 * c / T))) fun ξ _ ↦ by
          rw [Real.norm_eq_abs]
          have hpos : 0 < Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T) :=
            div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
          refine (abs_tanh_div_mul_cosh_sq_le_four_exp_neg_two hpos).trans ?_
          have h2 : 2 * c / T ≤ 2 * (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (harg_ge (ξ := ξ) hT0 hft) zero_le_two
          gcongr
      rwa [Real.norm_eq_abs, abs_of_nonneg hba_nn] at h0
    calc (1 / ((2 * kB * T) ^ 3 * T)) *
          |∫ ξ in a..b, Real.tanh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) /
            ((Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) *
              Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2)|
        ≤ (1 / ((2 * kB * T) ^ 3 * T)) * ((4 * Real.exp (-(2 * c / T))) * (b - a)) := by gcongr
      _ = (4 * (b - a) / (2 * kB) ^ 3) * (Real.exp (-(2 * c / T)) / T ^ 4) := by ring
  have hFYY_FT_lim : Tendsto
      (fun T ↦ partialSnd (partialSnd F) (T, f T) * partialFst F (T, f T) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C_G, hC_G_nn, hC_G⟩ := exists_bound_auxBigG
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    let K : ℝ := ((b - a) * C_G / (4 * (2 * kB) ^ 5)) * (2 * (b - a) / kB) ^ 2
    have hlim : Tendsto (fun T : ℝ ↦ K * (Real.exp (-(4 * c / T)) / T ^ 9)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_exp_neg_div_pow_nhdsGT_zero (by positivity : 0 < 4 * c) 9).const_mul K
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hgood, hFT_bound] with T ⟨hT, _⟩ hFT_b
    have hT0 : 0 < T := hT.1
    have hf_pos : 0 < f T := gapRoot_pos hε hk hω hh hN hU hTc_def hsmall hT
    have hFYY_b : ‖partialSnd (partialSnd F) (T, f T)‖ ≤
        ((b - a) * C_G / (4 * (2 * kB) ^ 5)) / T ^ 5 := by
      rw [partialSnd_partialSnd_gapF hε hk hN hU hTc hsmall hT0 hf_pos, Real.norm_eq_abs,
        abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (4 * (2 * kB * T) ^ 5))]
      have hint : |∫ ξ in a..b, auxBigG (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T))| ≤
          C_G * (b - a) := by
        have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
          (f := fun ξ ↦ auxBigG (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)))
          (C := C_G) fun ξ _ ↦ by
            rw [Real.norm_eq_abs]
            exact hC_G _ (div_nonneg (Real.sqrt_nonneg _) (by positivity))
        rwa [Real.norm_eq_abs, abs_of_nonneg hba_nn] at h0
      calc (1 / (4 * (2 * kB * T) ^ 5)) *
            |∫ ξ in a..b, auxBigG (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T))|
          ≤ (1 / (4 * (2 * kB * T) ^ 5)) * (C_G * (b - a)) := by gcongr
        _ = ((b - a) * C_G / (4 * (2 * kB) ^ 5)) / T ^ 5 := by ring
    have hFT_sq : ‖partialFst F (T, f T)‖ ^ 2 ≤
        (2 * (b - a) / kB) ^ 2 * (Real.exp (-(4 * c / T)) / T ^ 4) := by
      have hsq : ‖partialFst F (T, f T)‖ ^ 2 ≤
          ((2 * (b - a) / kB) * (Real.exp (-(2 * c / T)) / T ^ 2)) ^ 2 := by
        gcongr
      refine hsq.trans_eq ?_
      have hexp2 : Real.exp (-(2 * c / T)) ^ 2 = Real.exp (-(4 * c / T)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, div_pow, div_pow, hexp2]; ring
    rw [norm_mul, norm_pow]
    calc ‖partialSnd (partialSnd F) (T, f T)‖ * ‖partialFst F (T, f T)‖ ^ 2
        ≤ (((b - a) * C_G / (4 * (2 * kB) ^ 5)) / T ^ 5) *
            ((2 * (b - a) / kB) ^ 2 * (Real.exp (-(4 * c / T)) / T ^ 4)) := by
          gcongr
      _ = K * (Real.exp (-(4 * c / T)) / T ^ 9) := by dsimp [K]; ring
  have hFY_lim : Tendsto (fun T ↦ partialSnd F (T, f T)) (𝓝[>] 0)
      (𝓝 (partialSnd F (0, Δ ^ 2))) :=
    tendsto_partialSnd_gapRoot_nhdsGT_zero hε hk hω hh hN hU hTc_def hsmall
  have hFY0_ne : partialSnd F (0, Δ ^ 2) ≠ 0 :=
    (partialSnd_gapF_zero_neg hε hk hN hU hTc hsmall (sq_pos_of_pos hΔ)).ne
  have hcomb : Tendsto (fun T ↦
      (-partialFst (partialFst F) (T, f T) * partialSnd F (T, f T) ^ 2 +
        2 * partialSnd (partialFst F) (T, f T) * partialFst F (T, f T) * partialSnd F (T, f T) -
        partialSnd (partialSnd F) (T, f T) * partialFst F (T, f T) ^ 2) /
      partialSnd F (T, f T) ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hnum_lim : Tendsto (fun T ↦
        -partialFst (partialFst F) (T, f T) * partialSnd F (T, f T) ^ 2 +
          2 * partialSnd (partialFst F) (T, f T) * partialFst F (T, f T) * partialSnd F (T, f T) -
          partialSnd (partialSnd F) (T, f T) * partialFst F (T, f T) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have ht1 : Tendsto (fun T ↦ -partialFst (partialFst F) (T, f T) * partialSnd F (T, f T) ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using hFTT_lim.neg.mul (hFY_lim.pow 2)
      have ht2 : Tendsto (fun T ↦ 2 * partialSnd (partialFst F) (T, f T) *
          partialFst F (T, f T) * partialSnd F (T, f T)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((hFTY_lim.const_mul 2).mul hFT_lim).mul hFY_lim)
      simpa using (ht1.add ht2).sub hFYY_FT_lim
    have hdiv := hnum_lim.div (hFY_lim.pow 3) (pow_ne_zero 3 hFY0_ne)
    rw [zero_div] at hdiv
    exact hdiv
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hTc] with T hT
  exact (gapRoot_secondDeriv_Ioo hε hk hω hh hN hU hTc_def hsmall hT).symm

/-- Step 1 of Lemma 5.5: right differentiability of `derivWithin f (Icc 0 Tc)` at `0`
with derivative `0`. -/
theorem hasDerivWithinAt_derivWithin_gapRoot_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    HasDerivWithinAt (derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc)) 0 (Ici 0) 0 := by
  have hTc : 0 < Tc := hTc_def.1
  let f : ℝ → ℝ := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  let g : ℝ → ℝ := derivWithin f (Icc 0 Tc)
  have hg_cont : ContinuousOn g (Icc 0 Tc) :=
    (contDiffOn_one_gapRoot hε hk hω hh hN hU hTc_def hsmall).continuousOn_derivWithin
      (uniqueDiffOn_Icc hTc) le_rfl
  have hdiff : DifferentiableOn ℝ g (Ioo 0 Tc) := by
    intro T hT
    have hcongr : g =ᶠ[𝓝 T] deriv f := by
      filter_upwards [isOpen_Ioo.mem_nhds hT] with t ht
      exact derivWithin_gapRoot_eq_deriv_Ioo hε hk hω hh hN hU hTc_def hsmall ht
    have hd :=
      (hasDerivAt_deriv_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall hT).congr_of_eventuallyEq
        hcongr
    exact hd.differentiableAt.differentiableWithinAt
  have hcont_at : ContinuousWithinAt g (Ioo 0 Tc) 0 :=
    (hg_cont 0 (left_mem_Icc.mpr hTc.le)).mono Ioo_subset_Icc_self
  have hlim : Tendsto (fun T ↦ deriv g T) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_gapRoot_secondDeriv_zero hε hk hω hh hN hU hTc_def hsmall).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hTc] with T hT
    have hcongr : g =ᶠ[𝓝 T] deriv f := by
      filter_upwards [isOpen_Ioo.mem_nhds hT] with t ht
      exact derivWithin_gapRoot_eq_deriv_Ioo hε hk hω hh hN hU hTc_def hsmall ht
    dsimp only [f] at hcongr
    rw [hcongr.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont_at (Ioo_mem_nhdsGT hTc) hlim

/-! ### 3. Step 2 of Lemma 5.5: behavior at `T = T_c` -/

private lemma abs_mul_tanh_div_cosh_sq_le_one {u : ℝ} (hu : 0 ≤ u) :
    |u * Real.tanh u / Real.cosh u ^ 2| ≤ 1 := by
  have ht0 : 0 ≤ Real.tanh u := Real.tanh_nonneg hu
  have ht1 : Real.tanh u ≤ 1 := (Real.tanh_lt_one u).le
  have huc : u ≤ Real.cosh u := (Real.self_le_sinh_iff.mpr hu).trans (Real.sinh_lt_cosh u).le
  have hc1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
  have huc2 : u ≤ Real.cosh u ^ 2 := by
    calc u ≤ Real.cosh u := huc
      _ = Real.cosh u * 1 := (mul_one _).symm
      _ ≤ Real.cosh u * Real.cosh u := mul_le_mul_of_nonneg_left hc1 (Real.cosh_pos u).le
      _ = Real.cosh u ^ 2 := (sq _).symm
  rw [abs_of_nonneg (by positivity), div_le_one (sq_pos_of_pos (Real.cosh_pos u))]
  calc u * Real.tanh u ≤ u * 1 := mul_le_mul_of_nonneg_left ht1 hu
    _ = u := mul_one u
    _ ≤ Real.cosh u ^ 2 := huc2

private lemma abs_tanhDiv_div_cosh_sq_le_one (u : ℝ) :
    |tanhDiv u / Real.cosh u ^ 2| ≤ 1 := by
  have hpos : 0 < tanhDiv u := tanhDiv_pos u
  rw [abs_of_nonneg (by positivity)]
  have hcosh : 1 ≤ Real.cosh u ^ 2 := by
    simpa using sq_le_sq' (by linarith [Real.one_le_cosh u]) (Real.one_le_cosh u)
  calc tanhDiv u / Real.cosh u ^ 2
      ≤ tanhDiv u / 1 := div_le_div_of_nonneg_left hpos.le zero_lt_one hcosh
    _ = tanhDiv u := div_one _
    _ ≤ 1 := tanhDiv_le_one u

private lemma tendsto_gapRoot_nhdsLT_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    Tendsto (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (𝓝[<] Tc) (𝓝 0) := by
  have hTc : 0 < Tc := hTc_def.1
  have hcont := continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall Tc (right_mem_Icc.mpr hTc.le)
  rw [ContinuousWithinAt, gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall] at hcont
  refine hcont.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
  exact mem_of_superset (Ioo_mem_nhdsLT hTc) Ioo_subset_Icc_self

private lemma tendsto_gapIntegral_comp_eta_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) {C : ℝ} (hψ_bound : ∀ η ≥ 0, |ψ η| ≤ C) :
    Tendsto
      (fun T ↦ ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
        ψ (Real.sqrt (ξ ^ 2 + gapRoot ε kB ωD hPlanck N₀ U₀ Tc T) / (2 * kB * T)))
      (𝓝[<] Tc)
      (𝓝 (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ ψ (ξ / (2 * kB * Tc))))) := by
  have hTc : 0 < Tc := hTc_def.1
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have ha_pos : 0 < a := by positivity
  let f : ℝ → ℝ := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  have hf_lim : Tendsto f (𝓝[<] Tc) (𝓝 0) :=
    tendsto_gapRoot_nhdsLT_Tc hε hk hω hh hN hU hTc_def hsmall
  rw [gapIntegral_def]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (bound := fun _ ↦ C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhdsLT hTc] with T _
    refine (hψ_cont.comp ?_).aestronglyMeasurable
    exact (((continuous_pow 2).add continuous_const).sqrt).div_const (2 * kB * T)
  · filter_upwards [Ioo_mem_nhdsLT hTc] with T hT
    filter_upwards with ξ _
    rw [Real.norm_eq_abs]
    exact hψ_bound _ (div_nonneg (Real.sqrt_nonneg _) (by have := hT.1; positivity))
  · filter_upwards with ξ hξ
    have hξ_pos : 0 ≤ ξ := by
      have hξu : ξ ∈ uIcc a b := uIoc_subset_uIcc hξ
      rw [uIcc_of_le hab] at hξu
      exact ha_pos.le.trans hξu.1
    have h_eta : Tendsto (fun T ↦ Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T))
        (𝓝[<] Tc) (𝓝 (ξ / (2 * kB * Tc))) := by
      have harg : Tendsto (fun T ↦ Real.sqrt (ξ ^ 2 + f T)) (𝓝[<] Tc)
          (𝓝 (Real.sqrt (ξ ^ 2 + 0))) :=
        (tendsto_const_nhds.add hf_lim).sqrt
      rw [add_zero, Real.sqrt_sq hξ_pos] at harg
      exact harg.div ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul (2 * kB))
        (by positivity)
    exact (hψ_cont.continuousAt.tendsto).comp h_eta

private lemma gapIntegral_eta_auxG_neg {ε kB ωD hPlanck Tc : ℝ}
    (hab : 2 * kB * Tc * ε < hbar hPlanck * ωD) :
    gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) < 0 := by
  rw [gapIntegral_def, ← neg_pos, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos hab ?_ (fun ξ _ ↦ neg_nonneg.mpr (auxG_neg _).le)
    ⟨2 * kB * Tc * ε, left_mem_Icc.mpr hab.le, neg_pos.mpr (auxG_neg _)⟩
  exact (contDiff_auxG.continuous.neg.comp (continuous_id.div_const (2 * kB * Tc))).continuousOn

/-- Step 2 of Lemma 5.5: convergence of `iteratedDeriv 2 (gapRoot ...) T` as `T \uparrow T_c`
to the explicit formula for `f''(T_c)`. -/
theorem tendsto_gapRoot_secondDeriv_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    Tendsto (fun T ↦ iteratedDeriv 2 (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T) (𝓝[<] Tc)
      (𝓝 (16 * kB ^ 2 *
          gapIntegral ε kB ωD hPlanck Tc
            (fun ξ ↦ ((ξ / (2 * kB * Tc)) * Real.tanh (ξ / (2 * kB * Tc)) - 1) /
              Real.cosh (ξ / (2 * kB * Tc)) ^ 2) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) -
        32 * kB ^ 2 *
          (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) *
            gapIntegral ε kB ωD hPlanck Tc
              (fun ξ ↦ Real.tanh (ξ / (2 * kB * Tc)) /
                ((ξ / (2 * kB * Tc)) * Real.cosh (ξ / (2 * kB * Tc)) ^ 2))) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 2 +
        8 * kB ^ 2 *
          (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) ^ 2 *
            gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxBigG (ξ / (2 * kB * Tc)))) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 3)) := by
  have hTc : 0 < Tc := hTc_def.1
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a < b := aux_interval_bounds hε hk hN hU hTc hsmall
  have ha_pos : 0 < a := by positivity
  let F : ℝ × ℝ → ℝ := fun p ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2
  let f : ℝ → ℝ := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  let η₀ : ℝ → ℝ := fun ξ ↦ ξ / (2 * kB * Tc)
  let I₁ : ℝ := gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (η₀ ξ) ^ 2)
  let I₂ : ℝ := gapIntegral ε kB ωD hPlanck Tc
    (fun ξ ↦ η₀ ξ * Real.tanh (η₀ ξ) / Real.cosh (η₀ ξ) ^ 2)
  let I₃ : ℝ := gapIntegral ε kB ωD hPlanck Tc
    (fun ξ ↦ Real.tanh (η₀ ξ) / (η₀ ξ * Real.cosh (η₀ ξ) ^ 2))
  let Ig : ℝ := gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (η₀ ξ))
  let IG : ℝ := gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxBigG (η₀ ξ))
  have hIg_neg : Ig < 0 := gapIntegral_eta_auxG_neg hab
  have hI1_lim : Tendsto (fun T ↦ ∫ ξ in a..b,
      1 / Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2) (𝓝[<] Tc) (𝓝 I₁) :=
    tendsto_gapIntegral_comp_eta_Tc hε hk hω hh hN hU hTc_def hsmall
      (ψ := fun u ↦ 1 / Real.cosh u ^ 2)
      (continuous_const.div (Real.continuous_cosh.pow 2)
        fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')
      (C := 1) fun u _ ↦ by
        rw [abs_of_pos (by positivity), div_le_one (by positivity)]
        simpa using sq_le_sq' (by linarith [Real.one_le_cosh u]) (Real.one_le_cosh u)
  have hI2_lim : Tendsto (fun T ↦ ∫ ξ in a..b, (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) *
      Real.tanh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) /
        Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2) (𝓝[<] Tc) (𝓝 I₂) :=
    tendsto_gapIntegral_comp_eta_Tc hε hk hω hh hN hU hTc_def hsmall
      (ψ := fun u ↦ u * Real.tanh u / Real.cosh u ^ 2)
      ((continuous_id.mul Real.continuous_tanh).div (Real.continuous_cosh.pow 2)
        fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')
      (C := 1) fun _ hu ↦ abs_mul_tanh_div_cosh_sq_le_one hu
  have hI3_lim : Tendsto (fun T ↦ ∫ ξ in a..b, Real.tanh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) /
      ((Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) *
        Real.cosh (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T)) ^ 2)) (𝓝[<] Tc) (𝓝 I₃) := by
    have htd := tendsto_gapIntegral_comp_eta_Tc hε hk hω hh hN hU hTc_def hsmall
      (ψ := fun u ↦ tanhDiv u / Real.cosh u ^ 2)
      (contDiff_tanhDiv.continuous.div (Real.continuous_cosh.pow 2)
        fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')
      (C := 1) fun u _ ↦ abs_tanhDiv_div_cosh_sq_le_one u
    have heq_lim : gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ tanhDiv (η₀ ξ) / Real.cosh (η₀ ξ) ^ 2) =
        I₃ := by
      simp only [gapIntegral_def, I₃]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hab.le] at hξ
      have hη₀ : η₀ ξ ≠ 0 := by
        have : 0 < ξ := ha_pos.trans_le hξ.1
        dsimp [η₀]; positivity
      rw [tanhDiv_of_ne_zero hη₀, div_div]
    rw [heq_lim] at htd
    refine htd.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hTc] with T hT
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    have hf_nn : 0 ≤ f T := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ⟨hT.1.le, hT.2.le⟩
    have hr_pos : 0 < Real.sqrt (ξ ^ 2 + f T) :=
      Real.sqrt_pos.mpr (integrand_arg_pos hε hk hTc hξ hf_nn hab.le)
    have hη_ne : Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T) ≠ 0 := by
      have := hT.1; positivity
    rw [tanhDiv_of_ne_zero hη_ne, div_div]
  obtain ⟨C_G, _, hC_G⟩ := exists_bound_auxBigG
  have hIG_lim : Tendsto (fun T ↦ ∫ ξ in a..b,
      auxBigG (Real.sqrt (ξ ^ 2 + f T) / (2 * kB * T))) (𝓝[<] Tc) (𝓝 IG) :=
    tendsto_gapIntegral_comp_eta_Tc hε hk hω hh hN hU hTc_def hsmall
      contDiff_auxBigG.continuous hC_G
  have hFY_lim : Tendsto (fun T ↦ partialSnd F (T, f T)) (𝓝[<] Tc)
      (𝓝 ((1 / (2 * (2 * kB * Tc) ^ 3)) * Ig)) := by
    let W : Set (ℝ × ℝ) := domainW ωD hPlanck N₀ U₀ Tc
    have hTc_mem : (Tc, (0 : ℝ)) ∈ W := by
      have h := pair_gapRoot_mem_domainW hε hk hω hh hN hU hTc_def hsmall (right_mem_Icc.mpr hTc.le)
      rwa [gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall] at h
    have hW_cont := continuousOn_partialSnd_gapF_W hε hk hω hh hN hU hTc hsmall _ hTc_mem
    have hpair : Tendsto (fun T ↦ (T, f T)) (𝓝[<] Tc) (𝓝[W] (Tc, 0)) := by
      rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
      refine ⟨(tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk
        (tendsto_gapRoot_nhdsLT_Tc hε hk hω hh hN hU hTc_def hsmall), ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hTc] with T hT
      exact pair_gapRoot_mem_domainW hε hk hω hh hN hU hTc_def hsmall ⟨hT.1.le, hT.2.le⟩
    have hlim := hW_cont.tendsto.comp hpair
    have heq_val : partialSnd F (Tc, 0) = (1 / (2 * (2 * kB * Tc) ^ 3)) * Ig := by
      dsimp only [F, Ig]
      rw [partialSnd_gapF_of_mem hε hk hN hU hTc hsmall hTc le_rfl]
      congr 1
      rw [gapIntegral_def]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hab.le] at hξ
      have hξ_nn : 0 ≤ ξ := ha_pos.le.trans hξ.1
      rw [add_zero, Real.sqrt_sq hξ_nn]
    dsimp only [F, f]
    rwa [heq_val] at hlim
  have hid_lim : Tendsto (fun T : ℝ ↦ T) (𝓝[<] Tc) (𝓝 Tc) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hFT_lim : Tendsto (fun T ↦ partialFst F (T, f T)) (𝓝[<] Tc)
      (𝓝 (-(1 / (2 * kB * Tc ^ 2)) * I₁)) := by
    have hc_lim : Tendsto (fun T : ℝ ↦ -(1 / (2 * kB * T ^ 2))) (𝓝[<] Tc)
        (𝓝 (-(1 / (2 * kB * Tc ^ 2)))) :=
      ((tendsto_const_nhds.div ((hid_lim.pow 2).const_mul (2 * kB)) (by positivity)).neg)
    refine (hc_lim.mul hI1_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hTc] with T hT
    have hf_nn : 0 ≤ f T := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ⟨hT.1.le, hT.2.le⟩
    exact (partialFst_gapF_of_mem hε hk hN hU hTc hsmall hT.1 hf_nn).symm
  have hFTT_lim : Tendsto (fun T ↦ partialFst (partialFst F) (T, f T)) (𝓝[<] Tc)
      (𝓝 ((1 / (kB * Tc ^ 3)) * (I₁ - I₂))) := by
    have hc_lim : Tendsto (fun T : ℝ ↦ 1 / (kB * T ^ 3)) (𝓝[<] Tc) (𝓝 (1 / (kB * Tc ^ 3))) :=
      tendsto_const_nhds.div ((hid_lim.pow 3).const_mul kB) (by positivity)
    refine (hc_lim.mul (hI1_lim.sub hI2_lim)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hTc] with T hT
    have hf_nn : 0 ≤ f T := gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall ⟨hT.1.le, hT.2.le⟩
    exact (partialFst_partialFst_gapF hε hk hN hU hTc hsmall hT.1 hf_nn).symm
  have hFTY_lim : Tendsto (fun T ↦ partialSnd (partialFst F) (T, f T)) (𝓝[<] Tc)
      (𝓝 ((1 / ((2 * kB * Tc) ^ 3 * Tc)) * I₃)) := by
    have hc_lim : Tendsto (fun T : ℝ ↦ 1 / ((2 * kB * T) ^ 3 * T)) (𝓝[<] Tc)
        (𝓝 (1 / ((2 * kB * Tc) ^ 3 * Tc))) :=
      tendsto_const_nhds.div (((hid_lim.const_mul (2 * kB)).pow 3).mul hid_lim) (by positivity)
    refine (hc_lim.mul hI3_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hTc] with T hT
    have hf_pos : 0 < f T := gapRoot_pos hε hk hω hh hN hU hTc_def hsmall hT
    exact (partialSnd_partialFst_gapF hε hk hN hU hTc hsmall hT.1 hf_pos).symm
  have hFYY_lim : Tendsto (fun T ↦ partialSnd (partialSnd F) (T, f T)) (𝓝[<] Tc)
      (𝓝 (-(1 / (4 * (2 * kB * Tc) ^ 5)) * IG)) := by
    have hc_lim : Tendsto (fun T : ℝ ↦ -(1 / (4 * (2 * kB * T) ^ 5))) (𝓝[<] Tc)
        (𝓝 (-(1 / (4 * (2 * kB * Tc) ^ 5)))) :=
      (tendsto_const_nhds.div (((hid_lim.const_mul (2 * kB)).pow 5).const_mul 4)
        (by positivity)).neg
    refine (hc_lim.mul hIG_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hTc] with T hT
    have hf_pos : 0 < f T := gapRoot_pos hε hk hω hh hN hU hTc_def hsmall hT
    exact (partialSnd_partialSnd_gapF hε hk hN hU hTc hsmall hT.1 hf_pos).symm
  have hFY_lim_ne : (1 / (2 * (2 * kB * Tc) ^ 3)) * Ig ≠ 0 :=
    mul_ne_zero (by positivity) hIg_neg.ne
  have hcomb := (((hFTT_lim.neg.mul (hFY_lim.pow 2)).add
    (((hFTY_lim.const_mul 2).mul hFT_lim).mul hFY_lim)).sub
    (hFYY_lim.mul (hFT_lim.pow 2))).div (hFY_lim.pow 3) (pow_ne_zero 3 hFY_lim_ne)
  have hcongr_f2 : Tendsto (fun T ↦ iteratedDeriv 2 (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T)
      (𝓝[<] Tc)
      (𝓝 ((-(1 / (kB * Tc ^ 3) * (I₁ - I₂)) * (1 / (2 * (2 * kB * Tc) ^ 3) * Ig) ^ 2 +
          2 * (1 / ((2 * kB * Tc) ^ 3 * Tc) * I₃) * (-(1 / (2 * kB * Tc ^ 2)) * I₁) *
            (1 / (2 * (2 * kB * Tc) ^ 3) * Ig) -
          -(1 / (4 * (2 * kB * Tc) ^ 5)) * IG * (-(1 / (2 * kB * Tc ^ 2)) * I₁) ^ 2) /
        (1 / (2 * (2 * kB * Tc) ^ 3) * Ig) ^ 3)) := by
    refine hcomb.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hTc] with T hT
    exact (gapRoot_secondDeriv_Ioo hε hk hω hh hN hU hTc_def hsmall hT).symm
  have hI_diff : I₂ - I₁ = gapIntegral ε kB ωD hPlanck Tc
      (fun ξ ↦ (η₀ ξ * Real.tanh (η₀ ξ) - 1) / Real.cosh (η₀ ξ) ^ 2) := by
    simp only [gapIntegral_def, I₁, I₂]
    have hc1 : Continuous (fun ξ ↦ η₀ ξ * Real.tanh (η₀ ξ) / Real.cosh (η₀ ξ) ^ 2) :=
      ((continuous_id.div_const (2 * kB * Tc)).mul
        (Real.continuous_tanh.comp (continuous_id.div_const (2 * kB * Tc)))).div
        ((Real.continuous_cosh.comp (continuous_id.div_const (2 * kB * Tc))).pow 2)
        fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'
    have hc2 : Continuous (fun ξ ↦ 1 / Real.cosh (η₀ ξ) ^ 2) :=
      continuous_const.div ((Real.continuous_cosh.comp
        (continuous_id.div_const (2 * kB * Tc))).pow 2)
        fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    ring
  have h_alg :
      (-(1 / (kB * Tc ^ 3) * (I₁ - I₂)) * (1 / (2 * (2 * kB * Tc) ^ 3) * Ig) ^ 2 +
        2 * (1 / ((2 * kB * Tc) ^ 3 * Tc) * I₃) * (-(1 / (2 * kB * Tc ^ 2)) * I₁) *
          (1 / (2 * (2 * kB * Tc) ^ 3) * Ig) -
        -(1 / (4 * (2 * kB * Tc) ^ 5)) * IG * (-(1 / (2 * kB * Tc ^ 2)) * I₁) ^ 2) /
      (1 / (2 * (2 * kB * Tc) ^ 3) * Ig) ^ 3 =
      16 * kB ^ 2 * (I₂ - I₁) / Ig - 32 * kB ^ 2 * (I₁ * I₃) / Ig ^ 2 +
        8 * kB ^ 2 * (I₁ ^ 2 * IG) / Ig ^ 3 := by
    field_simp [hk.ne', hTc.ne', hIg_neg.ne]
    ring
  rw [← hI_diff, ← h_alg]
  exact hcongr_f2

/-- Step 2 of Lemma 5.5: left differentiability of `derivWithin f (Icc 0 Tc)` at `T_c`
with derivative `f''(T_c)`. -/
theorem hasDerivWithinAt_derivWithin_gapRoot_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    HasDerivWithinAt (derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc))
      (16 * kB ^ 2 *
          gapIntegral ε kB ωD hPlanck Tc
            (fun ξ ↦ ((ξ / (2 * kB * Tc)) * Real.tanh (ξ / (2 * kB * Tc)) - 1) /
              Real.cosh (ξ / (2 * kB * Tc)) ^ 2) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) -
        32 * kB ^ 2 *
          (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) *
            gapIntegral ε kB ωD hPlanck Tc
              (fun ξ ↦ Real.tanh (ξ / (2 * kB * Tc)) /
                ((ξ / (2 * kB * Tc)) * Real.cosh (ξ / (2 * kB * Tc)) ^ 2))) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 2 +
        8 * kB ^ 2 *
          (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) ^ 2 *
            gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxBigG (ξ / (2 * kB * Tc)))) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 3)
      (Iic Tc) Tc := by
  have hTc : 0 < Tc := hTc_def.1
  let f : ℝ → ℝ := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  let g : ℝ → ℝ := derivWithin f (Icc 0 Tc)
  have hg_cont : ContinuousOn g (Icc 0 Tc) :=
    (contDiffOn_one_gapRoot hε hk hω hh hN hU hTc_def hsmall).continuousOn_derivWithin
      (uniqueDiffOn_Icc hTc) le_rfl
  have hdiff : DifferentiableOn ℝ g (Ioo 0 Tc) := by
    intro T hT
    have hcongr : g =ᶠ[𝓝 T] deriv f := by
      filter_upwards [isOpen_Ioo.mem_nhds hT] with t ht
      exact derivWithin_gapRoot_eq_deriv_Ioo hε hk hω hh hN hU hTc_def hsmall ht
    have hd :=
      (hasDerivAt_deriv_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall hT).congr_of_eventuallyEq
        hcongr
    exact hd.differentiableAt.differentiableWithinAt
  have hcont_at : ContinuousWithinAt g (Ioo 0 Tc) Tc :=
    (hg_cont Tc (right_mem_Icc.mpr hTc.le)).mono Ioo_subset_Icc_self
  have hlim : Tendsto (fun T ↦ deriv g T) (𝓝[<] Tc)
      (𝓝 (16 * kB ^ 2 *
          gapIntegral ε kB ωD hPlanck Tc
            (fun ξ ↦ ((ξ / (2 * kB * Tc)) * Real.tanh (ξ / (2 * kB * Tc)) - 1) /
              Real.cosh (ξ / (2 * kB * Tc)) ^ 2) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) -
        32 * kB ^ 2 *
          (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) *
            gapIntegral ε kB ωD hPlanck Tc
              (fun ξ ↦ Real.tanh (ξ / (2 * kB * Tc)) /
                ((ξ / (2 * kB * Tc)) * Real.cosh (ξ / (2 * kB * Tc)) ^ 2))) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 2 +
        8 * kB ^ 2 *
          (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) ^ 2 *
            gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxBigG (ξ / (2 * kB * Tc)))) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 3)) := by
    refine (tendsto_gapRoot_secondDeriv_Tc hε hk hω hh hN hU hTc_def hsmall).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hTc] with T hT
    have hcongr : g =ᶠ[𝓝 T] deriv f := by
      filter_upwards [isOpen_Ioo.mem_nhds hT] with t ht
      exact derivWithin_gapRoot_eq_deriv_Ioo hε hk hω hh hN hU hTc_def hsmall ht
    dsimp only [f] at hcongr
    rw [hcongr.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
  exact hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont_at (Ioo_mem_nhdsLT hTc) hlim

/-! ### 4. `C^2` regularity (Lemma 5.5) and Proposition 2.2 -/

private noncomputable def gapRootSecondDerivExt (ε kB ωD hPlanck N₀ U₀ Tc T : ℝ) : ℝ :=
  if T = 0 then 0
  else if T = Tc then
    16 * kB ^ 2 *
        gapIntegral ε kB ωD hPlanck Tc
          (fun ξ ↦ ((ξ / (2 * kB * Tc)) * Real.tanh (ξ / (2 * kB * Tc)) - 1) /
            Real.cosh (ξ / (2 * kB * Tc)) ^ 2) /
        gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) -
      32 * kB ^ 2 *
        (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) *
          gapIntegral ε kB ωD hPlanck Tc
            (fun ξ ↦ Real.tanh (ξ / (2 * kB * Tc)) /
              ((ξ / (2 * kB * Tc)) * Real.cosh (ξ / (2 * kB * Tc)) ^ 2))) /
        gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 2 +
      8 * kB ^ 2 *
        (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) ^ 2 *
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxBigG (ξ / (2 * kB * Tc)))) /
        gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 3
  else iteratedDeriv 2 (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) T

private lemma continuousOn_gapRootSecondDerivExt {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (gapRootSecondDerivExt ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) := by
  have hTc : 0 < Tc := hTc_def.1
  let f : ℝ → ℝ := gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  let f2 : ℝ → ℝ := gapRootSecondDerivExt ε kB ωD hPlanck N₀ U₀ Tc
  have hIoo_eq : EqOn f2 (iteratedDeriv 2 f) (Ioo 0 Tc) := by
    intro T hT
    dsimp [f2, gapRootSecondDerivExt]
    split_ifs with h0 hTc_eq
    · exact absurd h0 hT.1.ne'
    · exact absurd hTc_eq hT.2.ne
    · rfl
  have hcont_Ioo : ContinuousOn f2 (Ioo 0 Tc) :=
    (continuousOn_iteratedDeriv_two_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall).congr hIoo_eq
  intro T hT
  rcases eq_or_lt_of_le hT.1 with rfl | hT0
  · have hval0 : f2 0 = 0 := by simp [f2, gapRootSecondDerivExt]
    change Tendsto f2 (𝓝[Icc 0 Tc] 0) (𝓝 (f2 0))
    rw [hval0, Metric.tendsto_nhds]
    intro η hη
    have hlim0 := tendsto_gapRoot_secondDeriv_zero hε hk hω hh hN hU hTc_def hsmall
    obtain ⟨U, hU_open, h0U, hU_lt⟩ := mem_nhdsWithin.mp (Metric.tendsto_nhds.mp hlim0 η hη)
    have hmem1 : U ∈ 𝓝[Icc 0 Tc] (0 : ℝ) := nhdsWithin_le_nhds (hU_open.mem_nhds h0U)
    have hmem2 : Iio Tc ∈ 𝓝[Icc 0 Tc] (0 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hTc)
    filter_upwards [hmem1, hmem2, self_mem_nhdsWithin] with t htU htTc ht_icc
    rcases eq_or_lt_of_le ht_icc.1 with rfl | ht0
    · simpa [hval0] using hη
    · have ht_ioo : t ∈ Ioo 0 Tc := ⟨ht0, htTc⟩
      rw [hIoo_eq ht_ioo]
      simpa using hU_lt ⟨htU, ht0⟩
  · rcases eq_or_lt_of_le hT.2 with hT_eq | hTTc
    · rw [hT_eq]
      have hvalTc : f2 Tc =
          16 * kB ^ 2 *
              gapIntegral ε kB ωD hPlanck Tc
                (fun ξ ↦ ((ξ / (2 * kB * Tc)) * Real.tanh (ξ / (2 * kB * Tc)) - 1) /
                  Real.cosh (ξ / (2 * kB * Tc)) ^ 2) /
              gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) -
            32 * kB ^ 2 *
              (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) *
                gapIntegral ε kB ωD hPlanck Tc
                  (fun ξ ↦ Real.tanh (ξ / (2 * kB * Tc)) /
                    ((ξ / (2 * kB * Tc)) * Real.cosh (ξ / (2 * kB * Tc)) ^ 2))) /
              gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 2 +
            8 * kB ^ 2 *
              (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) ^ 2 *
                gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxBigG (ξ / (2 * kB * Tc)))) /
              gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 3 := by
        dsimp [f2, gapRootSecondDerivExt]
        split_ifs with h0 h1
        · exact absurd h0 hTc.ne'
        · rfl
        · exact absurd rfl h1
      change Tendsto f2 (𝓝[Icc 0 Tc] Tc) (𝓝 (f2 Tc))
      rw [hvalTc, Metric.tendsto_nhds]
      intro η hη
      have hlimTc := tendsto_gapRoot_secondDeriv_Tc hε hk hω hh hN hU hTc_def hsmall
      obtain ⟨U, hU_open, hTcU, hU_lt⟩ := mem_nhdsWithin.mp (Metric.tendsto_nhds.mp hlimTc η hη)
      have hmem1 : U ∈ 𝓝[Icc 0 Tc] Tc := nhdsWithin_le_nhds (hU_open.mem_nhds hTcU)
      have hmem2 : Ioi (0 : ℝ) ∈ 𝓝[Icc 0 Tc] Tc :=
        nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hTc)
      filter_upwards [hmem1, hmem2, self_mem_nhdsWithin] with t htU ht0 ht_icc
      rcases eq_or_lt_of_le ht_icc.2 with ht_eq | htTc
      · rw [ht_eq]
        simpa [hvalTc] using hη
      · have ht_ioo : t ∈ Ioo 0 Tc := ⟨ht0, htTc⟩
        rw [hIoo_eq ht_ioo]
        simpa [hvalTc] using hU_lt ⟨htU, htTc⟩
    · exact (hcont_Ioo T ⟨hT0, hTTc⟩).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hT0, hTTc⟩))

private noncomputable def gapRootJet (ε kB ωD hPlanck N₀ U₀ Tc : ℝ) : ℕ → ℝ → ℝ
  | 0 => gapRoot ε kB ωD hPlanck N₀ U₀ Tc
  | 1 => derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc)
  | _ => gapRootSecondDerivExt ε kB ωD hPlanck N₀ U₀ Tc

private lemma continuousOn_gapRootJet {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ∀ j ≤ 2, ContinuousOn (gapRootJet ε kB ωD hPlanck N₀ U₀ Tc j) (Icc 0 Tc) := by
  intro j hj
  rcases Nat.le_succ_iff.mp hj with hj1 | rfl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj1 with rfl | rfl
    · exact continuousOn_gapRoot hε hk hω hh hN hU hTc_def hsmall
    · exact (contDiffOn_one_gapRoot hε hk hω hh hN hU hTc_def hsmall).continuousOn_derivWithin
        (uniqueDiffOn_Icc hTc_def.1) le_rfl
  · exact continuousOn_gapRootSecondDerivExt hε hk hω hh hN hU hTc_def hsmall

private lemma hasDerivAt_gapRootJet {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ∀ j < 2, ∀ t ∈ Ioo 0 Tc,
      HasDerivAt (gapRootJet ε kB ωD hPlanck N₀ U₀ Tc j)
        (gapRootJet ε kB ωD hPlanck N₀ U₀ Tc (j + 1) t) t := by
  intro j hj t ht
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [gapRootJet]
    rw [derivWithin_gapRoot_eq_deriv_Ioo hε hk hω hh hN hU hTc_def hsmall ht]
    have hd := hasDerivAt_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall ht
    rwa [hd.deriv]
  · simp only [gapRootJet, gapRootSecondDerivExt]
    split_ifs with h0 hTc_eq
    · exact absurd h0 ht.1.ne'
    · exact absurd hTc_eq ht.2.ne
    · have hcongr : derivWithin (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) =ᶠ[𝓝 t]
          deriv (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact derivWithin_gapRoot_eq_deriv_Ioo hε hk hω hh hN hU hTc_def hsmall hs
      have hd := (hasDerivAt_deriv_gapRoot_Ioo hε hk hω hh hN hU hTc_def hsmall
        ht).congr_of_eventuallyEq hcongr
      rwa [← gapRoot_secondDeriv_Ioo hε hk hω hh hN hU hTc_def hsmall ht] at hd

/-- Lemma 5.5: `gapRoot` is of class `C^2` on the closed interval `[0, T_c]`. -/
theorem contDiffOn_two_gapRoot {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContDiffOn ℝ 2 (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) :=
  TauCeti.contDiffOn_Icc_of_continuous_jet
    (J := gapRootJet ε kB ωD hPlanck N₀ U₀ Tc)
    (eqOn_refl _ _)
    (continuousOn_gapRootJet hε hk hω hh hN hU hTc_def hsmall)
    (hasDerivAt_gapRootJet hε hk hω hh hN hU hTc_def hsmall)

/-- Second-order closed-interval endpoint derivative `f''(0) = 0` (Lemma 5.5). -/
theorem iteratedDerivWithin_two_gapRoot_zero {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    iteratedDerivWithin 2 (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) 0 = 0 := by
  have hTc : 0 < Tc := hTc_def.1
  have heq := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hTc
    (J := gapRootJet ε kB ωD hPlanck N₀ U₀ Tc)
    (eqOn_refl _ _)
    (continuousOn_gapRootJet hε hk hω hh hN hU hTc_def hsmall)
    (hasDerivAt_gapRootJet hε hk hω hh hN hU hTc_def hsmall)
    (le_refl 2) (left_mem_Icc.mpr hTc.le)
  change iteratedDerivWithin 2 (gapRootJet ε kB ωD hPlanck N₀ U₀ Tc 0) (Icc 0 Tc) 0 = 0
  rw [heq]
  simp [gapRootJet, gapRootSecondDerivExt]

/-- Second-order closed-interval endpoint derivative formula for `f''(T_c)`
(Lemma 5.5). -/
theorem iteratedDerivWithin_two_gapRoot_Tc {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    iteratedDerivWithin 2 (gapRoot ε kB ωD hPlanck N₀ U₀ Tc) (Icc 0 Tc) Tc =
      16 * kB ^ 2 *
          gapIntegral ε kB ωD hPlanck Tc
            (fun ξ ↦ ((ξ / (2 * kB * Tc)) * Real.tanh (ξ / (2 * kB * Tc)) - 1) /
              Real.cosh (ξ / (2 * kB * Tc)) ^ 2) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) -
        32 * kB ^ 2 *
          (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) *
            gapIntegral ε kB ωD hPlanck Tc
              (fun ξ ↦ Real.tanh (ξ / (2 * kB * Tc)) /
                ((ξ / (2 * kB * Tc)) * Real.cosh (ξ / (2 * kB * Tc)) ^ 2))) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 2 +
        8 * kB ^ 2 *
          (gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ 1 / Real.cosh (ξ / (2 * kB * Tc)) ^ 2) ^ 2 *
            gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxBigG (ξ / (2 * kB * Tc)))) /
          gapIntegral ε kB ωD hPlanck Tc (fun ξ ↦ auxG (ξ / (2 * kB * Tc))) ^ 3 := by
  have hTc : 0 < Tc := hTc_def.1
  have heq := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hTc
    (J := gapRootJet ε kB ωD hPlanck N₀ U₀ Tc)
    (eqOn_refl _ _)
    (continuousOn_gapRootJet hε hk hω hh hN hU hTc_def hsmall)
    (hasDerivAt_gapRootJet hε hk hω hh hN hU hTc_def hsmall)
    (le_refl 2) (right_mem_Icc.mpr hTc.le)
  change iteratedDerivWithin 2 (gapRootJet ε kB ωD hPlanck N₀ U₀ Tc 0) (Icc 0 Tc) Tc = _
  rw [heq]
  simp only [gapRootJet, gapRootSecondDerivExt]
  split_ifs with h0
  · exact absurd h0 hTc.ne'
  · rfl

/-- Proposition 2.2: there is a unique nonnegative solution `f` of class `C^2` on
`[0, T_c]` to `F(T, f(T)) = 0`; it satisfies `f(0) = \Delta^2`, `f(T_c) = 0`, strict
anti-monotonicity on `[0, T_c]`, and the explicit negative critical derivative `f'(T_c) < 0`. -/
theorem proposition_gapfunction {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc_def : IsTransitionTemperature ε kB ωD hPlanck N₀ U₀ Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ∃ f : ℝ → ℝ,
      ContDiffOn ℝ 2 f (Icc 0 Tc) ∧
      (∀ T ∈ Icc 0 Tc, 0 ≤ f T ∧ gapF ε kB ωD hPlanck N₀ U₀ Tc T (f T) = 0) ∧
      f 0 = deltaGap ε kB ωD hPlanck N₀ U₀ Tc ^ 2 ∧
      f Tc = 0 ∧
      StrictAntiOn f (Icc 0 Tc) ∧
      derivWithin f (Icc 0 Tc) Tc =
        8 * kB ^ 2 * Tc *
          (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), 1 / Real.cosh η ^ 2) /
          (∫ η in ε..(hbar hPlanck * ωD / (2 * kB * Tc)), auxG η) ∧
      derivWithin f (Icc 0 Tc) Tc < 0 ∧
      ∀ g : ℝ → ℝ, (∀ T ∈ Icc 0 Tc, 0 ≤ g T ∧ gapF ε kB ωD hPlanck N₀ U₀ Tc T (g T) = 0) →
        EqOn g f (Icc 0 Tc) := by
  refine ⟨gapRoot ε kB ωD hPlanck N₀ U₀ Tc,
    contDiffOn_two_gapRoot hε hk hω hh hN hU hTc_def hsmall,
    fun _ hT ↦ ⟨gapRoot_nonneg hε hk hω hh hN hU hTc_def hsmall hT,
      gapF_gapRoot hε hk hω hh hN hU hTc_def hsmall hT⟩,
    gapRoot_zero hε hk hω hh hN hU hTc_def hsmall,
    gapRoot_Tc hε hk hω hh hN hU hTc_def hsmall,
    strictAntiOn_gapRoot hε hk hω hh hN hU hTc_def hsmall,
    gapRoot_derivWithin_Icc_Tc hε hk hω hh hN hU hTc_def hsmall,
    ?_,
    fun _ hg T hT ↦ gapRoot_eq_of_solve hε hk hω hh hN hU hTc_def hsmall hT (hg T hT).1
      (hg T hT).2⟩
  rw [gapRoot_derivWithin_Icc_Tc hε hk hω hh hN hU hTc_def hsmall]
  exact gapRoot_deriv_Tc_neg hε hk hω hh hN hU hTc_def hsmall

end Papers.arxiv_0808_3438
