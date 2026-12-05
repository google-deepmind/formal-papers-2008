/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_0808_3438.Defs
public import Papers.arxiv_0808_3438.AuxiliaryHyperbolic
public import Papers.arxiv_0808_3438.FirstPartials

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Continuity and `C^1` Regularity of the BCS Gap Function `F`

This module formalizes Section 3 of Watanabe (`arXiv:0808.3438v1`): continuity of `\partial_T F`
and `\partial_Y F` on `W₁` and `W`, `C^1` regularity of `F` on `W₁`, and continuity of `F` on `W`.

## Main declarations

* `Papers.«arxiv-0808.3438».continuousOn_partialFst_gapF_pos`,
  `Papers.«arxiv-0808.3438».continuousOn_partialSnd_gapF_pos`,
  `Papers.«arxiv-0808.3438».contDiffOn_one_gapF_W₁`: Lemma 3.4.
* `Papers.«arxiv-0808.3438».continuousOn_gapF_W`: Lemma 3.5 (`F` is continuous on `W`).
* `Papers.«arxiv-0808.3438».continuousOn_partialFst_gapF_W`,
  `Papers.«arxiv-0808.3438».continuousOn_partialSnd_gapF_W`: Lemma 3.6 (`\partial_T F`
  and `\partial_Y F` are continuous on `W`).

## Source correspondence

* `main.tex` §3 (Lemma 3.4, Lemma 3.5, Lemma 3.6).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_0808_3438

private lemma cosh_lower_bound {x : ℝ} : 1 ≤ Real.cosh x ^ 2 := by
  simpa using sq_le_sq' (by linarith [Real.one_le_cosh x]) (Real.one_le_cosh x)

private lemma continuousOn_gapF_pos {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
  intro p hp
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have ha_pos : 0 < a := by positivity
  have hT_pos : 0 < p.1 := hp.1
  have h_tendsto : Tendsto (fun q : ℝ × ℝ ↦ ∫ ξ in a..b, bcsIntegrand kB q.1 q.2 ξ)
      (𝓝[{ q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 }] p)
      (𝓝 (∫ ξ in a..b, bcsIntegrand kB p.1 p.2 ξ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (bound := fun _ ↦ 1 / a) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hcont : ContinuousOn (fun ξ ↦
          (1 / Real.sqrt (ξ ^ 2 + q.2)) * Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)))
          (uIcc a b) := by
        refine ContinuousOn.mul ?_ ?_
        · refine continuousOn_const.div (((continuousOn_pow 2).add continuousOn_const).sqrt)
            fun ξ hξ ↦ (Real.sqrt_pos.mpr (integrand_arg_pos hε hk hTc hξ hq.2 hab)).ne'
        · exact Real.continuous_tanh.comp_continuousOn
            ((((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * q.1))
      refine ((hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).congr ?_
      filter_upwards with ξ
      exact (bcsIntegrand_of_ne_zero kB hq.1.ne' q.2 ξ).symm
    · filter_upwards [self_mem_nhdsWithin] with q hq
      filter_upwards with ξ hξ
      have hξu : ξ ∈ uIcc a b := uIoc_subset_uIcc hξ
      rw [uIcc_of_le hab] at hξu
      have hrad_ge : a ^ 2 ≤ ξ ^ 2 + q.2 := by nlinarith [hξu.1, hq.2]
      have hsq_ge : a ≤ Real.sqrt (ξ ^ 2 + q.2) := by
        simpa [Real.sqrt_sq ha_pos.le] using Real.sqrt_le_sqrt hrad_ge
      rw [bcsIntegrand_of_ne_zero kB hq.1.ne' q.2 ξ, Real.norm_eq_abs, abs_mul]
      have hq1_pos : 0 < q.1 := hq.1
      have htanh_le : |Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))| ≤ 1 := by
        have hpos : 0 ≤ Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1) := by positivity
        rw [abs_of_nonneg (Real.tanh_nonneg hpos)]
        exact (Real.tanh_lt_one _).le
      have hinv_le : |1 / Real.sqrt (ξ ^ 2 + q.2)| ≤ 1 / a := by
        rw [abs_of_nonneg (by positivity)]
        exact one_div_le_one_div_of_le ha_pos hsq_ge
      calc |1 / Real.sqrt (ξ ^ 2 + q.2)| *
            |Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))|
          ≤ (1 / a) * 1 := mul_le_mul hinv_le htanh_le (abs_nonneg _) (by positivity)
        _ = 1 / a := mul_one _
    · filter_upwards with ξ hξ
      have hrad : 0 < ξ ^ 2 + p.2 := integrand_arg_pos hε hk hTc (uIoc_subset_uIcc hξ) hp.2 hab
      have hcont_at : ContinuousAt (fun q : ℝ × ℝ ↦
          (1 / Real.sqrt (ξ ^ 2 + q.2)) * Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)))
          p := by
        refine ContinuousAt.mul ?_ ?_
        · exact continuousAt_const.div
            (continuousAt_const.add continuous_snd.continuousAt).sqrt
            (Real.sqrt_pos.mpr hrad).ne'
        · refine Real.continuous_tanh.continuousAt.comp ?_
          exact (continuousAt_const.add continuous_snd.continuousAt).sqrt.div
            (continuousAt_const.mul continuous_fst.continuousAt) (by positivity)
      have hlim : Tendsto (fun q : ℝ × ℝ ↦
          (1 / Real.sqrt (ξ ^ 2 + q.2)) * Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)))
          (𝓝[{ q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 }] p)
          (𝓝 ((1 / Real.sqrt (ξ ^ 2 + p.2)) *
            Real.tanh (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)))) :=
        tendsto_nhdsWithin_of_tendsto_nhds hcont_at.tendsto
      rw [← bcsIntegrand_of_ne_zero kB hT_pos.ne' p.2 ξ] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (bcsIntegrand_of_ne_zero kB hq.1.ne' q.2 ξ).symm
  change ContinuousWithinAt (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
    { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } p
  rw [ContinuousWithinAt]
  simpa [gapF_def] using h_tendsto.sub_const (1 / (U₀ * N₀))

/-- Lemma 3.4 (part 1): `\partial_T F` is continuous on `{ (T, Y) | 0 < T ∧ 0 ≤ Y }`
(in particular on `W₁`). -/
theorem continuousOn_partialFst_gapF_pos {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn
      (partialFst (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2))
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  have hI_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)) ^ 2)
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (bound := fun _ ↦ 1) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards with q
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      refine continuousOn_const.div ?_ (fun ξ _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')
      exact (Real.continuous_cosh.comp_continuousOn
        ((((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * q.1))).pow 2
    · filter_upwards with q
      filter_upwards with ξ _
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr cosh_lower_bound
    · filter_upwards with ξ _
      have hcont_at : ContinuousAt (fun q : ℝ × ℝ ↦
          1 / Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ^ 2) p := by
        refine continuousAt_const.div ?_ (pow_ne_zero 2 (Real.cosh_pos _).ne')
        refine (Real.continuous_cosh.continuousAt.comp ?_).pow 2
        exact (continuousAt_const.add continuous_snd.continuousAt).sqrt.div
          (continuousAt_const.mul continuous_fst.continuousAt) (by positivity)
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont_at.tendsto
  have hcoef_cont : ContinuousOn (fun p : ℝ × ℝ ↦ -(1 / (2 * kB * p.1 ^ 2)))
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
    refine ContinuousOn.neg (continuousOn_const.div ?_ fun p hp ↦ by have := hp.1; positivity)
    exact continuousOn_const.mul (continuous_fst.pow 2).continuousOn
  refine (hcoef_cont.mul hI_cont).congr fun p hp ↦ ?_
  exact partialFst_gapF_of_mem hε hk hN hU hTc hsmall hp.1 hp.2

private lemma exists_bound_auxG : ∃ M : ℝ, 0 ≤ M ∧ ∀ η ≥ 0, |auxG η| ≤ M := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_nhds.mp tendsto_auxG_atTop)
    (Ioo (-1) 1) isOpen_Ioo (by simp))
  let M₀ : ℝ := max 1 (max R 0)
  have hM₀ : 0 ≤ M₀ := le_trans (le_max_right R 0) (le_max_right 1 _)
  obtain ⟨η₀, _, hη₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, le_refl 0, hM₀⟩ : (Icc 0 M₀).Nonempty) (contDiff_auxG.continuous.abs.continuousOn)
  refine ⟨max 1 |auxG η₀|, by positivity, fun η hη ↦ ?_⟩
  by_cases hle : η ≤ M₀
  · exact (hη₀ ⟨hη, hle⟩).trans (le_max_right 1 _)
  · push Not at hle
    have hRη : R ≤ η := (le_trans (le_max_left R 0) (le_max_right 1 _)).trans hle.le
    have hmem := hR η hRη
    exact (abs_lt.mpr ⟨hmem.1, hmem.2⟩).le.trans (le_max_left 1 _)

/-- Lemma 3.4 (part 2): `\partial_Y F` is continuous on `{ (T, Y) | 0 < T ∧ 0 ≤ Y }`
(in particular on `W₁`). -/
theorem continuousOn_partialSnd_gapF_pos {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn
      (partialSnd (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2))
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hI_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ ξ in a..b, auxG (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * p.1)))
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    rcases exists_bound_auxG with ⟨M, _, hM⟩
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (bound := fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards with q
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      refine contDiff_auxG.continuous.comp_continuousOn ?_
      exact (((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * q.1)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      filter_upwards with ξ _
      rw [Real.norm_eq_abs]
      exact hM _ (div_nonneg (Real.sqrt_nonneg _) (by have := hq.1; positivity))
    · filter_upwards with ξ _
      have hcont_at : ContinuousAt (fun q : ℝ × ℝ ↦
          auxG (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))) p := by
        refine contDiff_auxG.continuous.continuousAt.comp ?_
        exact (continuousAt_const.add continuous_snd.continuousAt).sqrt.div
          (continuousAt_const.mul continuous_fst.continuousAt) (by positivity)
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont_at.tendsto
  have hcoef_cont : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / (2 * (2 * kB * p.1) ^ 3))
      { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
    refine continuousOn_const.div ?_ fun p hp ↦ by have := hp.1; positivity
    exact continuousOn_const.mul ((continuousOn_const.mul continuous_fst.continuousOn).pow 3)
  refine (hcoef_cont.mul hI_cont).congr fun p hp ↦ ?_
  exact partialSnd_gapF_of_mem hε hk hN hU hTc hsmall hp.1 hp.2

/-- Lemma 3.4 (part 3): `F` is of class `C^1` on `W₁`. -/
theorem contDiffOn_one_gapF_W₁ {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
      (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
  have hW₁_open : IsOpen (domainW₁ ωD hPlanck N₀ U₀ Tc) := by
    have heq : domainW₁ ωD hPlanck N₀ U₀ Tc =
        { p : ℝ × ℝ | (0 < p.1 ∧ p.1 < Tc) ∧
          (0 < p.2 ∧ p.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) } := by
      ext p
      rw [mem_domainW₁]
      simp [and_assoc]
    rw [heq]
    exact ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hsub : domainW₁ ωD hPlanck N₀ U₀ Tc ⊆ { p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2 } := by
    intro p hp
    rw [mem_domainW₁] at hp
    exact ⟨hp.1, hp.2.2.1.le⟩
  refine contDiffOn_one_of_continuous_partials hW₁_open
    ((continuousOn_partialFst_gapF_pos hε hk hN hU hTc hsmall).mono hsub)
    ((continuousOn_partialSnd_gapF_pos hε hk hN hU hTc hsmall).mono hsub)
    (fun p hp ↦ by
      rw [mem_domainW₁] at hp
      rw [partialFst_gapF_of_mem hε hk hN hU hTc hsmall hp.1 hp.2.2.1.le]
      exact hasDerivAt_gapF_fst_of_pos hε hk hN hU hTc hsmall hp.1 hp.2.2.1.le)
    (fun p hp ↦ by
      rw [mem_domainW₁] at hp
      rw [partialSnd_gapF_of_mem hε hk hN hU hTc hsmall hp.1 hp.2.2.1.le]
      exact hasDerivAt_gapF_snd_of_pos hε hk hN hU hTc hsmall hp.1 hp.2.2.1.le)

private lemma continuousOn_gapF_snd_pos {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
      { p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 } := by
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  intro p hp
  rcases eq_or_lt_of_le hp.1 with hT0 | hTpos
  · have hp2 : 0 < p.2 := hp.2
    have h_tendsto : Tendsto (fun q : ℝ × ℝ ↦ ∫ ξ in a..b, bcsIntegrand kB q.1 q.2 ξ)
        (𝓝[{ q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2 }] p)
        (𝓝 (∫ ξ in a..b, bcsIntegrand kB p.1 p.2 ξ)) := by
      have hs : { q : ℝ × ℝ | 0 ≤ q.1 ∧ p.2 / 2 < q.2 } ∈
          𝓝[{ q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2 }] p := by
        rw [mem_nhdsWithin]
        refine ⟨{ q : ℝ × ℝ | p.2 / 2 < q.2 }, isOpen_lt continuous_const continuous_snd,
          half_lt_self hp2, ?_⟩
        rintro q ⟨hq2, hq0, _⟩
        exact ⟨hq0, hq2⟩
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
        (bound := fun _ ↦ 1 / Real.sqrt (p.2 / 2)) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hs] with q hq
        by_cases hq1 : q.1 = 0
        · have hcont : ContinuousOn (fun ξ ↦ 1 / Real.sqrt (ξ ^ 2 + q.2)) (uIcc a b) :=
            continuousOn_const.div ((continuousOn_pow 2).add continuousOn_const).sqrt
              fun ξ _ ↦ (Real.sqrt_pos.mpr (by linarith [sq_nonneg ξ, half_pos hp2, hq.2])).ne'
          refine ((hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).congr ?_
          filter_upwards with ξ
          rw [hq1, bcsIntegrand_zero]
        · have hcont : ContinuousOn (fun ξ ↦ (1 / Real.sqrt (ξ ^ 2 + q.2)) *
              Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))) (uIcc a b) := by
            refine ContinuousOn.mul ?_ ?_
            · exact continuousOn_const.div ((continuousOn_pow 2).add continuousOn_const).sqrt
                fun ξ _ ↦ (Real.sqrt_pos.mpr (by linarith [sq_nonneg ξ, half_pos hp2, hq.2])).ne'
            · exact Real.continuous_tanh.comp_continuousOn
                ((((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * q.1))
          refine ((hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).congr ?_
          filter_upwards with ξ
          exact (bcsIntegrand_of_ne_zero kB hq1 q.2 ξ).symm
      · filter_upwards [hs] with q hq
        filter_upwards with ξ _
        have hrad_ge : p.2 / 2 ≤ ξ ^ 2 + q.2 := by linarith [sq_nonneg ξ, hq.2]
        have hinv_le : 1 / Real.sqrt (ξ ^ 2 + q.2) ≤ 1 / Real.sqrt (p.2 / 2) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (half_pos hp2)) (Real.sqrt_le_sqrt hrad_ge)
        rw [Real.norm_eq_abs]
        by_cases hq1 : q.1 = 0
        · rw [hq1, bcsIntegrand_zero, abs_of_nonneg (by positivity)]
          exact hinv_le
        · rw [bcsIntegrand_of_ne_zero kB hq1 q.2 ξ, abs_mul]
          have hq1_pos : 0 < q.1 := lt_of_le_of_ne hq.1 (Ne.symm hq1)
          have htanh_le : |Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))| ≤ 1 := by
            have hpos : 0 ≤ Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1) := by positivity
            rw [abs_of_nonneg (Real.tanh_nonneg hpos)]
            exact (Real.tanh_lt_one _).le
          rw [abs_of_nonneg (by positivity)]
          calc (1 / Real.sqrt (ξ ^ 2 + q.2)) *
                |Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))|
              ≤ (1 / Real.sqrt (p.2 / 2)) * 1 :=
                mul_le_mul hinv_le htanh_le (abs_nonneg _) (by positivity)
            _ = 1 / Real.sqrt (p.2 / 2) := mul_one _
      · filter_upwards with ξ _
        have hrad_p : 0 < ξ ^ 2 + p.2 := by positivity
        have h_lim_inv : Tendsto (fun q : ℝ × ℝ ↦ 1 / Real.sqrt (ξ ^ 2 + q.2))
            (𝓝[{ q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2 }] p)
            (𝓝 (1 / Real.sqrt (ξ ^ 2 + p.2))) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds ?_
          exact (continuousAt_const.div
            (continuousAt_const.add continuous_snd.continuousAt).sqrt
            (Real.sqrt_pos.mpr hrad_p).ne').tendsto
        have h_inv_sub : Tendsto (fun q : ℝ × ℝ ↦
            |1 / Real.sqrt (ξ ^ 2 + q.2) - 1 / Real.sqrt (ξ ^ 2 + p.2)|)
            (𝓝[{ q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2 }] p) (𝓝 0) := by
          have hsub := (h_lim_inv.sub_const (1 / Real.sqrt (ξ ^ 2 + p.2))).abs
          simpa [sub_self, abs_zero] using hsub
        rw [Metric.tendsto_nhds]
        intro η hη
        have hpos_c : 0 < Real.sqrt (p.2 / 2) / kB := by positivity
        obtain ⟨U₁, hU₁_open, hpU₁, hU₁_sub⟩ := mem_nhdsWithin.mp
          (Metric.tendsto_nhds.mp h_inv_sub (η / 2) (half_pos hη))
        obtain ⟨R, hR⟩ := eventually_atTop.mp (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < η / 4 * Real.sqrt (p.2 / 2))))
        let δ₂ : ℝ := (Real.sqrt (p.2 / 2) / kB) / max R 1
        have hδ₂ : 0 < δ₂ := by positivity
        have h_u1 : U₁ ∈ 𝓝 p := hU₁_open.mem_nhds hpU₁
        have h_q1 : { q : ℝ × ℝ | q.1 < δ₂ } ∈ 𝓝 p :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds
            (show p.1 < δ₂ by rw [← hT0]; exact hδ₂)
        have h_q2 : { q : ℝ × ℝ | p.2 / 2 < q.2 } ∈ 𝓝 p :=
          (isOpen_lt continuous_const continuous_snd).mem_nhds (half_lt_self hp2)
        have h_mem_u1 : U₁ ∈ 𝓝[{ q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2 }] p := nhdsWithin_le_nhds h_u1
        have h_mem_q1 :
            { q : ℝ × ℝ | q.1 < δ₂ } ∈ 𝓝[{ q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2 }] p :=
          nhdsWithin_le_nhds h_q1
        have h_mem_q2 :
            { q : ℝ × ℝ | p.2 / 2 < q.2 } ∈ 𝓝[{ q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2 }] p :=
          nhdsWithin_le_nhds h_q2
        filter_upwards [h_mem_u1, h_mem_q1, h_mem_q2, self_mem_nhdsWithin] with
          q hqU₁ hq1_lt _ hq_set
        have h_d1 : |1 / Real.sqrt (ξ ^ 2 + q.2) - 1 / Real.sqrt (ξ ^ 2 + p.2)| < η / 2 := by
          have := hU₁_sub ⟨hqU₁, hq_set⟩
          simpa [Real.dist_eq] using this
        rw [Real.dist_eq, ← hT0, bcsIntegrand_zero]
        by_cases hq10 : q.1 = 0
        · rw [hq10, bcsIntegrand_zero]
          linarith
        · have hq1_pos : 0 < q.1 := lt_of_le_of_ne hq_set.1 (Ne.symm hq10)
          rw [bcsIntegrand_of_ne_zero kB hq10 q.2 ξ]
          have htri :
              |(1 / Real.sqrt (ξ ^ 2 + q.2)) *
                    Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) -
                  1 / Real.sqrt (ξ ^ 2 + p.2)| ≤
                (1 / Real.sqrt (ξ ^ 2 + q.2)) *
                    (1 - Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))) +
                  |1 / Real.sqrt (ξ ^ 2 + q.2) - 1 / Real.sqrt (ξ ^ 2 + p.2)| := by
            have hident :
                (1 / Real.sqrt (ξ ^ 2 + q.2)) *
                      Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) -
                    1 / Real.sqrt (ξ ^ 2 + p.2) =
                  -(1 / Real.sqrt (ξ ^ 2 + q.2)) *
                      (1 - Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))) +
                    (1 / Real.sqrt (ξ ^ 2 + q.2) - 1 / Real.sqrt (ξ ^ 2 + p.2)) := by ring
            rw [hident]
            have habs1 : |-(1 / Real.sqrt (ξ ^ 2 + q.2)) *
                (1 - Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)))| =
                (1 / Real.sqrt (ξ ^ 2 + q.2)) *
                  (1 - Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))) := by
              rw [abs_mul, abs_neg, abs_of_nonneg (by positivity),
                abs_of_nonneg (sub_nonneg.mpr (Real.tanh_lt_one _).le)]
            calc |-(1 / Real.sqrt (ξ ^ 2 + q.2)) *
                    (1 - Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))) +
                    (1 / Real.sqrt (ξ ^ 2 + q.2) - 1 / Real.sqrt (ξ ^ 2 + p.2))|
                ≤ |-(1 / Real.sqrt (ξ ^ 2 + q.2)) *
                      (1 - Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)))| +
                    |1 / Real.sqrt (ξ ^ 2 + q.2) - 1 / Real.sqrt (ξ ^ 2 + p.2)| :=
                  abs_add_le _ _
              _ = (1 / Real.sqrt (ξ ^ 2 + q.2)) *
                    (1 - Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))) +
                  |1 / Real.sqrt (ξ ^ 2 + q.2) - 1 / Real.sqrt (ξ ^ 2 + p.2)| := by rw [habs1]
          have h1_tanh : 1 - Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ≤
              2 * Real.exp (-(Real.sqrt (p.2 / 2) / (kB * q.1))) := by
            have h1 := Real.one_sub_tanh_le (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))
            have harg_le : Real.sqrt (p.2 / 2) / (kB * q.1) ≤
                2 * (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) := by
              have hsq_le : Real.sqrt (p.2 / 2) ≤ Real.sqrt (ξ ^ 2 + q.2) :=
                Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ])
              calc Real.sqrt (p.2 / 2) / (kB * q.1)
                  = 2 * (Real.sqrt (p.2 / 2) / (2 * kB * q.1)) := by ring
                _ ≤ 2 * (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) := by gcongr
            exact h1.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith)) zero_le_two)
          have hR_le : R ≤ Real.sqrt (p.2 / 2) / (kB * q.1) := by
            have hm : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
            have h1 : max R 1 < (Real.sqrt (p.2 / 2) / kB) / q.1 := by
              rw [lt_div_iff₀ hq1_pos]
              have h2 := (lt_div_iff₀ hm).mp hq1_lt
              linarith
            have h3 : R ≤ max R 1 := le_max_left R 1
            have h4 : (Real.sqrt (p.2 / 2) / kB) / q.1 = Real.sqrt (p.2 / 2) / (kB * q.1) := by ring
            linarith
          have hexp_lt := hR (Real.sqrt (p.2 / 2) / (kB * q.1)) hR_le
          have hinv_q : 1 / Real.sqrt (ξ ^ 2 + q.2) ≤ 1 / Real.sqrt (p.2 / 2) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr (half_pos hp2))
              (Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ]))
          have hterm1 : (1 / Real.sqrt (ξ ^ 2 + q.2)) *
              (1 - Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))) < η / 2 := by
            calc (1 / Real.sqrt (ξ ^ 2 + q.2)) *
                  (1 - Real.tanh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)))
                ≤ (1 / Real.sqrt (p.2 / 2)) *
                    (2 * Real.exp (-(Real.sqrt (p.2 / 2) / (kB * q.1)))) :=
                  mul_le_mul hinv_q h1_tanh (sub_nonneg.mpr (Real.tanh_lt_one _).le) (by positivity)
              _ < (1 / Real.sqrt (p.2 / 2)) * (2 * (η / 4 * Real.sqrt (p.2 / 2))) := by
                  gcongr
              _ = η / 2 := by
                  have hsqp : Real.sqrt (p.2 / 2) ≠ 0 := (Real.sqrt_pos.mpr (half_pos hp2)).ne'
                  field_simp [hsqp]; ring
          linarith
    change ContinuousWithinAt (fun q : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q.1 q.2)
      { q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2 } p
    rw [ContinuousWithinAt]
    simpa [gapF_def] using h_tendsto.sub_const (1 / (U₀ * N₀))
  · have hcont := continuousOn_gapF_pos hε hk hN hU hTc hsmall p ⟨hTpos, hp.2.le⟩
    rw [ContinuousWithinAt] at hcont ⊢
    refine hcont.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    rw [mem_nhdsWithin]
    refine ⟨{ q : ℝ × ℝ | 0 < q.1 }, isOpen_lt continuous_const continuous_fst, hTpos, ?_⟩
    rintro q ⟨hq1, _, hq2⟩
    exact ⟨hq1, hq2.le⟩

private lemma continuousWithinAt_domainW_of_fst_pos {ωD hPlanck N₀ U₀ Tc : ℝ}
    (hTc : 0 < Tc) (hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀) {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp1 : 0 < p.1)
    (hcont : ContinuousWithinAt φ { q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2 } p) :
    ContinuousWithinAt φ (domainW ωD hPlanck N₀ U₀ Tc) p := by
  rw [ContinuousWithinAt] at hcont ⊢
  refine hcont.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
  rw [mem_nhdsWithin]
  refine ⟨{ q : ℝ × ℝ | 0 < q.1 }, isOpen_lt continuous_const continuous_fst, hp1, ?_⟩
  rintro q ⟨hq1, hqW⟩
  rw [mem_domainW_iff hTc hΔ₀] at hqW
  rcases hqW with ⟨_, _, hq3, _⟩ | ⟨hq0, _, _⟩
  · exact ⟨hq1, hq3⟩
  · exact absurd hq0 (ne_of_gt hq1)

/-- Lemma 3.5: `F` is continuous on `W`. -/
theorem continuousOn_gapF_W {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
      (domainW ωD hPlanck N₀ U₀ Tc) := by
  have hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀ := deltaZero_pos hω hh hN hU
  intro p hp
  rw [mem_domainW_iff hTc hΔ₀] at hp
  rcases hp with ⟨hp1, _, hp3, _⟩ | ⟨hp1, hp2, _⟩
  · exact continuousWithinAt_domainW_of_fst_pos hTc hΔ₀ hp1
      (continuousOn_gapF_pos hε hk hN hU hTc hsmall p ⟨hp1, hp3⟩)
  · have hcont := continuousOn_gapF_snd_pos hε hk hN hU hTc hsmall p ⟨hp1.symm.le, hp2⟩
    rw [ContinuousWithinAt] at hcont ⊢
    refine hcont.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    rw [mem_nhdsWithin]
    refine ⟨{ q : ℝ × ℝ | 0 < q.2 }, isOpen_lt continuous_const continuous_snd, hp2, ?_⟩
    rintro q ⟨hq2, hqW⟩
    rw [mem_domainW_iff hTc hΔ₀] at hqW
    rcases hqW with ⟨hq1, _, _, _⟩ | ⟨hq0, _, _⟩
    · exact ⟨hq1.le, hq2⟩
    · exact ⟨hq0.symm.le, hq2⟩

/-- Lemma 3.6 (part 1): `\partial_T F` (zero on `W₂`, formula from Lemma 3.2 on
`W \ W₂`) is continuous on `W`. -/
theorem continuousOn_partialFst_gapF_W {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (fun p : ℝ × ℝ ↦
        if p.1 = 0 then 0 else
          partialFst (fun q : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q.1 q.2) p)
      (domainW ωD hPlanck N₀ U₀ Tc) := by
  have hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀ := deltaZero_pos hω hh hN hU
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  have hab : a ≤ b := (aux_interval_bounds hε hk hN hU hTc hsmall).le
  intro p hp
  rw [mem_domainW_iff hTc hΔ₀] at hp
  rcases hp with ⟨hp1, _, hp3, _⟩ | ⟨hp1, hp2, _⟩
  · have hcont' := continuousWithinAt_domainW_of_fst_pos hTc hΔ₀ hp1
      (continuousOn_partialFst_gapF_pos hε hk hN hU hTc hsmall p ⟨hp1, hp3⟩)
    have heq : (fun q : ℝ × ℝ ↦
        if q.1 = 0 then 0 else
          partialFst (fun r : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc r.1 r.2) q)
        =ᶠ[𝓝[domainW ωD hPlanck N₀ U₀ Tc] p]
        partialFst (fun q : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q.1 q.2) := by
      have hopen : { q : ℝ × ℝ | 0 < q.1 } ∈ 𝓝 p :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hp1
      filter_upwards [nhdsWithin_le_nhds hopen] with q hq
      simp [hq.ne']
    refine hcont'.congr_of_eventuallyEq heq ?_
    simp [hp1.ne']
  · have hval : (if p.1 = 0 then (0 : ℝ) else
        partialFst (fun q : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q.1 q.2) p) = 0 := by
      simp [hp1]
    change Tendsto _ (𝓝[domainW ωD hPlanck N₀ U₀ Tc] p)
      (𝓝 (if p.1 = 0 then (0 : ℝ) else
        partialFst (fun q : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q.1 q.2) p))
    rw [hval, Metric.tendsto_nhds]
    intro η hη
    set c : ℝ := Real.sqrt (p.2 / 2) / (2 * kB)
    have hc : 0 < c := by positivity
    have h_exp_lim : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-(2 * c * u))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ (2 * c * u) ^ 2 * Real.exp (-(2 * c * u))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (Tendsto.const_mul_atTop (by positivity) tendsto_id)
      have h2 : Tendsto (fun u : ℝ ↦ ((2 * c) ^ 2)⁻¹ * ((2 * c * u) ^ 2 * Real.exp (-(2 * c * u))))
          atTop (𝓝 (((2 * c) ^ 2)⁻¹ * 0)) := h1.const_mul ((2 * c) ^ 2)⁻¹
      rw [mul_zero] at h2
      refine h2.congr fun u ↦ ?_
      field_simp [hc.ne']
    obtain ⟨R, hR⟩ := eventually_atTop.mp (h_exp_lim.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < η / (4 * (b - a) / (2 * kB) + 1))))
    let δ : ℝ := 1 / max R 1
    have hδ : 0 < δ := by positivity
    have hq1_mem : { q : ℝ × ℝ | q.1 < δ } ∈ 𝓝 p :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (show p.1 < δ by rw [hp1]; exact hδ)
    have hq2_mem : { q : ℝ × ℝ | p.2 / 2 < q.2 } ∈ 𝓝 p :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds (half_lt_self hp2)
    filter_upwards [nhdsWithin_le_nhds hq1_mem, nhdsWithin_le_nhds hq2_mem,
      self_mem_nhdsWithin] with q hq1_lt _ hqW
    rw [Real.dist_eq, sub_zero]
    by_cases hq10 : q.1 = 0
    · simpa [hq10] using hη
    · rw [mem_domainW_iff hTc hΔ₀] at hqW
      have hq1_pos : 0 < q.1 := by
        rcases hqW with ⟨hq1p, _, _, _⟩ | ⟨hq0, _, _⟩
        · exact hq1p
        · exact absurd hq0 hq10
      have hq2_nonneg : 0 ≤ q.2 := by linarith [half_pos hp2]
      have hite : (if q.1 = 0 then (0 : ℝ) else
          partialFst (fun q_1 : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q_1.1 q_1.2) q) =
          partialFst (fun q_1 : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q_1.1 q_1.2) q :=
        ite_eq_right_of_eq_false _ _ (eq_false hq10)
      rw [hite, partialFst_gapF_of_mem hε hk hN hU hTc hsmall hq1_pos hq2_nonneg]
      have hint_nonneg : 0 ≤ ∫ ξ in a..b,
          1 / Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun ξ _ ↦ by positivity
      have hint_le : ∫ ξ in a..b,
            1 / Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ^ 2 ≤
          (b - a) * (4 * Real.exp (-(2 * c / q.1))) := by
        calc ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ^ 2
            ≤ ∫ ξ in a..b, 4 * Real.exp (-(2 * c / q.1)) := by
              refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const
                fun ξ _ ↦ ?_
              · refine ContinuousOn.intervalIntegrable ?_
                exact continuousOn_const.div ((Real.continuous_cosh.comp_continuousOn
                  ((((continuousOn_pow 2).add continuousOn_const).sqrt).div_const
                    (2 * kB * q.1))).pow 2) fun ξ _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'
              · have harg_ge : c / q.1 ≤ Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1) := by
                  have hsq : Real.sqrt (p.2 / 2) ≤ Real.sqrt (ξ ^ 2 + q.2) :=
                    Real.sqrt_le_sqrt (by linarith [sq_nonneg ξ])
                  calc c / q.1 = Real.sqrt (p.2 / 2) / (2 * kB * q.1) := by dsimp [c]; ring
                    _ ≤ Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1) := by gcongr
                have hexp_ge : Real.exp (c / q.1) / 2 ≤
                    Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) := by
                  have h1 : Real.exp (c / q.1) / 2 ≤ Real.cosh (c / q.1) := by
                    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(c / q.1))]
                  have h2 : Real.cosh (c / q.1) ≤
                      Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) := by
                    refine Real.cosh_le_cosh.mpr ?_
                    rw [abs_of_nonneg (div_pos hc hq1_pos).le,
                      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity))]
                    exact harg_ge
                  exact h1.trans h2
                have hsq_ge : (Real.exp (c / q.1) / 2) ^ 2 ≤
                    Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ^ 2 := by
                  gcongr
                calc 1 / Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ^ 2
                    ≤ 1 / (Real.exp (c / q.1) / 2) ^ 2 :=
                      one_div_le_one_div_of_le (by positivity) hsq_ge
                  _ = 4 * Real.exp (-(2 * c / q.1)) := by
                      rw [div_pow, one_div_div, Real.exp_neg, ← Real.exp_nat_mul]
                      have hexp : Real.exp (↑(2 : ℕ) * (c / q.1)) = Real.exp (2 * c / q.1) := by
                        congr 1; push_cast; ring
                      rw [hexp]; ring
          _ = (b - a) * (4 * Real.exp (-(2 * c / q.1))) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
      have hR_le : R ≤ (q.1)⁻¹ := by
        have hm : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
        have h1 : max R 1 < (q.1)⁻¹ := by
          rw [lt_inv_comm₀ hm hq1_pos]
          simpa [δ, one_div] using hq1_lt
        exact (le_max_left R 1).trans h1.le
      have h_exp_lt := hR (q.1)⁻¹ hR_le
      have h_eq_inv : (q.1)⁻¹ ^ 2 * Real.exp (-(2 * c * (q.1)⁻¹)) =
          Real.exp (-(2 * c / q.1)) / q.1 ^ 2 := by
        have : 2 * c * (q.1)⁻¹ = 2 * c / q.1 := by ring
        rw [this]; ring
      rw [h_eq_inv] at h_exp_lt
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * kB * q.1 ^ 2)),
        abs_of_nonneg hint_nonneg]
      calc (1 / (2 * kB * q.1 ^ 2)) *
            ∫ ξ in a..b, 1 / Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)) ^ 2
          ≤ (1 / (2 * kB * q.1 ^ 2)) * ((b - a) * (4 * Real.exp (-(2 * c / q.1)))) := by gcongr
        _ = (4 * (b - a) / (2 * kB)) * (Real.exp (-(2 * c / q.1)) / q.1 ^ 2) := by ring
        _ ≤ (4 * (b - a) / (2 * kB) + 1) * (Real.exp (-(2 * c / q.1)) / q.1 ^ 2) := by
            have : 0 ≤ Real.exp (-(2 * c / q.1)) / q.1 ^ 2 := by positivity
            linarith
        _ < (4 * (b - a) / (2 * kB) + 1) * (η / (4 * (b - a) / (2 * kB) + 1)) := by gcongr
        _ = η := by
            have hne : 4 * (b - a) / (2 * kB) + 1 ≠ 0 := by positivity
            field_simp [hne]

/-- Lemma 3.6 (part 2): `\partial_Y F` is continuous on `W`. -/
theorem continuousOn_partialSnd_gapF_W {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContinuousOn (partialSnd (fun q : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q.1 q.2))
      (domainW ωD hPlanck N₀ U₀ Tc) := by
  have hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀ := deltaZero_pos hω hh hN hU
  set a : ℝ := 2 * kB * Tc * ε
  set b : ℝ := hbar hPlanck * ωD
  intro p hp
  rw [mem_domainW_iff hTc hΔ₀] at hp
  rcases hp with ⟨hp1, _, hp3, _⟩ | ⟨hp1, hp2, _⟩
  · exact continuousWithinAt_domainW_of_fst_pos hTc hΔ₀ hp1
      (continuousOn_partialSnd_gapF_pos hε hk hN hU hTc hsmall p ⟨hp1, hp3⟩)
  · rcases p with ⟨p1, p2⟩
    dsimp only at hp1 hp2
    subst hp1
    rw [ContinuousWithinAt]
    have hval' : partialSnd (fun q : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q.1 q.2) (0, p2) =
        ∫ ξ in a..b, -(1 / 2) / Real.sqrt (ξ ^ 2 + p2) ^ 3 := by
      rw [partialSnd_gapF_zero hp2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      ring
    change Tendsto (fun q : ℝ × ℝ ↦
        partialSnd (fun r : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc r.1 r.2) q)
      (𝓝[domainW ωD hPlanck N₀ U₀ Tc] (0, p2))
      (𝓝 (partialSnd (fun r : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc r.1 r.2) (0, p2)))
    rw [hval']
    let ψ : ℝ × ℝ → ℝ → ℝ := fun q ξ ↦
      if q.1 = 0 then -(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3
      else (1 / (2 * (2 * kB * q.1) ^ 3)) * auxG (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))
    have hcongr_ev : (fun q : ℝ × ℝ ↦
        partialSnd (fun r : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc r.1 r.2) q) =ᶠ[
          𝓝[domainW ωD hPlanck N₀ U₀ Tc] (0, p2)]
        fun q ↦ ∫ ξ in a..b, ψ q ξ := by
      have hq2_mem : { q : ℝ × ℝ | p2 / 2 < q.2 } ∈ 𝓝 ((0, p2) : ℝ × ℝ) :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds (half_lt_self hp2)
      filter_upwards [nhdsWithin_le_nhds hq2_mem, self_mem_nhdsWithin] with q hq2 hqW
      have hq2_pos : 0 < q.2 := lt_trans (half_pos hp2) hq2
      by_cases hq10 : q.1 = 0
      · have hq' : (q.1, q.2) = (0, q.2) := by rw [hq10]
        change partialSnd (fun r : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc r.1 r.2) (q.1, q.2) = _
        rw [hq', partialSnd_gapF_zero hq2_pos, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
        dsimp [ψ]; rw [ite_eq_left_of_eq_true _ _ (eq_true hq10)]; ring
      · have hq1_pos : 0 < q.1 := by
          rw [mem_domainW_iff hTc hΔ₀] at hqW
          rcases hqW with ⟨hq1p, _, _, _⟩ | ⟨hq0, _, _⟩
          · exact hq1p
          · exact absurd hq0 hq10
        rw [partialSnd_gapF_of_mem hε hk hN hU hTc hsmall hq1_pos hq2_pos.le,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
        dsimp [ψ]; rw [ite_eq_right_of_eq_false _ _ (eq_false hq10)]
    refine Tendsto.congr' hcongr_ev.symm ?_
    have hψ_bound : ∀ {q : ℝ × ℝ} {ξ : ℝ}, 0 ≤ q.1 → p2 / 2 < q.2 →
        |ψ q ξ| ≤ 1 / (Real.sqrt (p2 / 2) ^ 3) := by
      intro q ξ hq1 hq2
      have hrad : p2 / 2 < ξ ^ 2 + q.2 := by linarith [sq_nonneg ξ]
      have hsq_ge : Real.sqrt (p2 / 2) ≤ Real.sqrt (ξ ^ 2 + q.2) := Real.sqrt_le_sqrt hrad.le
      have hsq_pos : 0 < Real.sqrt (ξ ^ 2 + q.2) :=
        Real.sqrt_pos.mpr (lt_trans (half_pos hp2) hrad)
      by_cases hq10 : q.1 = 0
      · dsimp [ψ]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq10), abs_div, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (ξ ^ 2 + q.2) ^ 3)]
        have h1 : (1 / 2 : ℝ) / Real.sqrt (ξ ^ 2 + q.2) ^ 3 ≤
            1 / Real.sqrt (p2 / 2) ^ 3 := by gcongr; norm_num
        exact h1
      · have hq1_pos : 0 < q.1 := lt_of_le_of_ne hq1 (Ne.symm hq10)
        set u : ℝ := Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)
        have hu : 0 < u := by positivity
        dsimp [ψ]; rw [ite_eq_right_of_eq_false _ _ (eq_false hq10), auxG_of_ne_zero hu.ne']
        have hid :
            (1 / (2 * (2 * kB * q.1) ^ 3)) * ((1 / Real.cosh u ^ 2 - Real.tanh u / u) / u ^ 2) =
              (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2 - Real.tanh u) := by
          dsimp [u]
          field_simp [hsq_pos.ne', hk.ne', hq1_pos.ne', (Real.cosh_pos _).ne']
        rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3))]
        have hu_cosh : u / Real.cosh u ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos (Real.cosh_pos u) 2)]
          have hu_le_sinh : u ≤ Real.sinh u := Real.self_le_sinh_iff.mpr hu.le
          have hsinh_lt : Real.sinh u < Real.cosh u := Real.sinh_lt_cosh u
          have hu_le_cosh : u ≤ Real.cosh u := hu_le_sinh.trans hsinh_lt.le
          have hc1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
          calc u ≤ Real.cosh u := hu_le_cosh
            _ = Real.cosh u * 1 := (mul_one _).symm
            _ ≤ Real.cosh u * Real.cosh u := mul_le_mul_of_nonneg_left hc1 (Real.cosh_pos u).le
            _ = Real.cosh u ^ 2 := (sq _).symm
        have htri : |u / Real.cosh u ^ 2 - Real.tanh u| ≤ 2 := by
          calc |u / Real.cosh u ^ 2 - Real.tanh u|
              ≤ |u / Real.cosh u ^ 2| + |Real.tanh u| := abs_sub _ _
            _ = u / Real.cosh u ^ 2 + Real.tanh u := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.tanh_nonneg hu.le)]
            _ ≤ 1 + 1 := add_le_add hu_cosh (Real.tanh_lt_one _).le
            _ = 2 := by norm_num
        calc (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * |u / Real.cosh u ^ 2 - Real.tanh u|
            ≤ (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * 2 :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ = 1 / Real.sqrt (ξ ^ 2 + q.2) ^ 3 := by ring
          _ ≤ 1 / Real.sqrt (p2 / 2) ^ 3 := by gcongr
    have hq2_mem : { q : ℝ × ℝ | 0 ≤ q.1 ∧ p2 / 2 < q.2 } ∈
        𝓝[domainW ωD hPlanck N₀ U₀ Tc] (0, p2) := by
      have hmem1 : { q : ℝ × ℝ | p2 / 2 < q.2 } ∈ 𝓝 ((0, p2) : ℝ × ℝ) :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds (half_lt_self hp2)
      filter_upwards [nhdsWithin_le_nhds hmem1, self_mem_nhdsWithin] with q hq2 hqW
      refine ⟨?_, hq2⟩
      rw [mem_domainW_iff hTc hΔ₀] at hqW
      rcases hqW with ⟨hq1, _, _, _⟩ | ⟨hq0, _, _⟩
      · exact hq1.le
      · exact hq0.symm.le
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (bound := fun _ ↦ 1 / Real.sqrt (p2 / 2) ^ 3) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hq2_mem] with q hq
      by_cases hq10 : q.1 = 0
      · have hcont : ContinuousOn (fun ξ ↦ -(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3) (uIcc a b) :=
          continuousOn_const.div (((continuousOn_pow 2).add continuousOn_const).sqrt.pow 3)
            fun ξ _ ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by linarith [sq_nonneg ξ, hq.2])).ne'
        refine ((hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).congr ?_
        filter_upwards with ξ; dsimp [ψ]; rw [ite_eq_left_of_eq_true _ _ (eq_true hq10)]
      · have hcont : ContinuousOn (fun ξ ↦ (1 / (2 * (2 * kB * q.1) ^ 3)) *
            auxG (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1))) (uIcc a b) := by
          refine continuousOn_const.mul (contDiff_auxG.continuous.comp_continuousOn ?_)
          exact (((continuousOn_pow 2).add continuousOn_const).sqrt).div_const (2 * kB * q.1)
        refine ((hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).congr ?_
        filter_upwards with ξ; dsimp [ψ]; rw [ite_eq_right_of_eq_false _ _ (eq_false hq10)]
    · filter_upwards [hq2_mem] with q hq
      filter_upwards with ξ _
      rw [Real.norm_eq_abs]
      exact hψ_bound hq.1 hq.2
    · filter_upwards with ξ _
      have hrad_p : 0 < ξ ^ 2 + p2 := by positivity
      have hsq_p : 0 < Real.sqrt (ξ ^ 2 + p2) := Real.sqrt_pos.mpr hrad_p
      rw [Metric.tendsto_nhds]
      intro η hη
      have h_lim_base : Tendsto (fun q : ℝ × ℝ ↦ -(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3)
          (𝓝 ((0, p2) : ℝ × ℝ)) (𝓝 (-(1 / 2) / Real.sqrt (ξ ^ 2 + p2) ^ 3)) := by
        refine (ContinuousAt.div
          (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ ↦ -(1 / 2 : ℝ)) (0, p2))
          ((continuousAt_const.add continuous_snd.continuousAt).sqrt.pow 3)
          (pow_ne_zero 3 hsq_p.ne')).tendsto
      have h_u1_ev : ∀ᶠ q in 𝓝 ((0, p2) : ℝ × ℝ),
          |-(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3 -
            -(1 / 2) / Real.sqrt (ξ ^ 2 + p2) ^ 3| < η / 3 := by
        have := Metric.tendsto_nhds.mp h_lim_base (η / 3) (by positivity)
        filter_upwards [this] with q hq
        simpa [Real.dist_eq] using hq
      have hc_pos : 0 < Real.sqrt (p2 / 2) / (2 * kB) := by positivity
      have h_u_cosh : Tendsto (fun u : ℝ ↦ u / Real.cosh u ^ 2) atTop (𝓝 0) := by
        have h_u_exp : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
          simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using h_u_exp.const_mul 4) ?_ ?_
        · filter_upwards [eventually_ge_atTop 0] with u hu
          exact div_nonneg hu (sq_nonneg _)
        · filter_upwards [eventually_ge_atTop 0] with u hu
          have hexp_ge : Real.exp u / 2 ≤ Real.cosh u := by
            rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
          have hsq_ge : (Real.exp u / 2) ^ 2 ≤ Real.cosh u ^ 2 := by gcongr
          calc u / Real.cosh u ^ 2
              ≤ u / (Real.exp u / 2) ^ 2 :=
                div_le_div_of_nonneg_left hu (by positivity) hsq_ge
            _ = 4 * (u * Real.exp (-2 * u)) := by
                have hexp2 : Real.exp u ^ 2 = (Real.exp (-2 * u))⁻¹ := by
                  rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
                rw [div_pow, hexp2, div_div_eq_mul_div, div_inv_eq_mul]
                ring
            _ ≤ 4 * (u * Real.exp (-u)) := by gcongr; linarith
      have h_tanh_lim : Tendsto (fun u : ℝ ↦ 1 - Real.tanh u) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_tanh_atTop
      obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (h_u_cosh.eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < η / 3 * (2 * Real.sqrt (p2 / 2) ^ 3))))
      obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (h_tanh_lim.eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < η / 3 * (2 * Real.sqrt (p2 / 2) ^ 3))))
      let R : ℝ := max (max R₁ R₂) 1
      let δ : ℝ := (Real.sqrt (p2 / 2) / (2 * kB)) / R
      have hδ : 0 < δ := by positivity
      have hq1_mem : { q : ℝ × ℝ | q.1 < δ } ∈ 𝓝 ((0, p2) : ℝ × ℝ) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hδ
      have hq2_gt_mem : { q : ℝ × ℝ | p2 / 2 < q.2 } ∈ 𝓝 ((0, p2) : ℝ × ℝ) :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds (half_lt_self hp2)
      filter_upwards [nhdsWithin_le_nhds h_u1_ev, nhdsWithin_le_nhds hq1_mem,
        nhdsWithin_le_nhds hq2_gt_mem, self_mem_nhdsWithin] with q h_base hq1_lt _ hqW
      rw [Real.dist_eq]
      by_cases hq10 : q.1 = 0
      · dsimp [ψ]; rw [ite_eq_left_of_eq_true _ _ (eq_true hq10)]
        linarith
      · have hq1_pos : 0 < q.1 := by
          rw [mem_domainW_iff hTc hΔ₀] at hqW
          rcases hqW with ⟨hq1p, _, _, _⟩ | ⟨hq0, _, _⟩
          · exact hq1p
          · exact absurd hq0 hq10
        have hrad_q : p2 / 2 < ξ ^ 2 + q.2 := by linarith [sq_nonneg ξ]
        have hsq_q_ge : Real.sqrt (p2 / 2) ≤ Real.sqrt (ξ ^ 2 + q.2) :=
          Real.sqrt_le_sqrt hrad_q.le
        have hsq_q_pos : 0 < Real.sqrt (ξ ^ 2 + q.2) :=
          Real.sqrt_pos.mpr (lt_trans (half_pos hp2) hrad_q)
        set u : ℝ := Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1)
        have hu : 0 < u := by positivity
        have hR_le : R ≤ u := by
          have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          have h1 : R < (Real.sqrt (p2 / 2) / (2 * kB)) / q.1 := by
            rw [lt_div_iff₀ hq1_pos]
            have h2 := (lt_div_iff₀ hRpos).mp hq1_lt
            linarith
          have h2 : (Real.sqrt (p2 / 2) / (2 * kB)) / q.1 ≤ u := by
            dsimp [u]
            calc (Real.sqrt (p2 / 2) / (2 * kB)) / q.1
                = Real.sqrt (p2 / 2) / (2 * kB * q.1) := by ring
              _ ≤ Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * q.1) := by gcongr
          linarith
        have hR1_le : R₁ ≤ u := ((le_max_left R₁ R₂).trans (le_max_left _ 1)).trans hR_le
        have hR2_le : R₂ ≤ u := ((le_max_right R₁ R₂).trans (le_max_left _ 1)).trans hR_le
        have hu1 : u / Real.cosh u ^ 2 < η / 3 * (2 * Real.sqrt (p2 / 2) ^ 3) := hR₁ u hR1_le
        have hu2 : 1 - Real.tanh u < η / 3 * (2 * Real.sqrt (p2 / 2) ^ 3) := hR₂ u hR2_le
        dsimp [ψ]; rw [ite_eq_right_of_eq_false _ _ (eq_false hq10), auxG_of_ne_zero hu.ne']
        have hid :
            (1 / (2 * (2 * kB * q.1) ^ 3)) * ((1 / Real.cosh u ^ 2 - Real.tanh u / u) / u ^ 2) =
              (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2 + (1 - Real.tanh u)) +
                -(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3 := by
          dsimp [u]
          field_simp [hsq_q_pos.ne', hk.ne', hq1_pos.ne', (Real.cosh_pos _).ne']
          ring
        rw [hid]
        have htri :
            |((1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2 + (1 - Real.tanh u)) +
                -(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3) -
                -(1 / 2) / Real.sqrt (ξ ^ 2 + p2) ^ 3| ≤
              (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2) +
                (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (1 - Real.tanh u) +
                |-(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3 -
                  -(1 / 2) / Real.sqrt (ξ ^ 2 + p2) ^ 3| := by
          have hident :
              ((1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) *
                    (u / Real.cosh u ^ 2 + (1 - Real.tanh u)) +
                  -(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3) -
                  -(1 / 2) / Real.sqrt (ξ ^ 2 + p2) ^ 3 =
                ((1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2) +
                  (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (1 - Real.tanh u)) +
                  (-(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3 -
                    -(1 / 2) / Real.sqrt (ξ ^ 2 + p2) ^ 3) := by ring
          rw [hident]
          have hnonneg_t : 0 ≤ (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2) +
              (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (1 - Real.tanh u) := by
            have : 0 ≤ 1 - Real.tanh u := sub_nonneg.mpr (Real.tanh_lt_one _).le
            positivity
          calc |((1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2) +
                  (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (1 - Real.tanh u)) +
                  (-(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3 -
                    -(1 / 2) / Real.sqrt (ξ ^ 2 + p2) ^ 3)|
              ≤ |(1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2) +
                    (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (1 - Real.tanh u)| +
                  |-(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3 -
                    -(1 / 2) / Real.sqrt (ξ ^ 2 + p2) ^ 3| := abs_add_le _ _
            _ = (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2) +
                  (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (1 - Real.tanh u) +
                  |-(1 / 2) / Real.sqrt (ξ ^ 2 + q.2) ^ 3 -
                    -(1 / 2) / Real.sqrt (ξ ^ 2 + p2) ^ 3| := by rw [abs_of_nonneg hnonneg_t]
        have hpref_le :
            1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3) ≤ 1 / (2 * Real.sqrt (p2 / 2) ^ 3) := by
          gcongr
        have hsq_p2_pos : 0 < 2 * Real.sqrt (p2 / 2) ^ 3 := by positivity
        have hterm1 : (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2) < η / 3 := by
          calc (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (u / Real.cosh u ^ 2)
              ≤ (1 / (2 * Real.sqrt (p2 / 2) ^ 3)) * (u / Real.cosh u ^ 2) :=
                mul_le_mul_of_nonneg_right hpref_le (by positivity)
            _ < (1 / (2 * Real.sqrt (p2 / 2) ^ 3)) * (η / 3 * (2 * Real.sqrt (p2 / 2) ^ 3)) := by
                gcongr
            _ = η / 3 := by field_simp [hsq_p2_pos.ne']
        have hterm2 : (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (1 - Real.tanh u) < η / 3 := by
          calc (1 / (2 * Real.sqrt (ξ ^ 2 + q.2) ^ 3)) * (1 - Real.tanh u)
              ≤ (1 / (2 * Real.sqrt (p2 / 2) ^ 3)) * (1 - Real.tanh u) :=
                mul_le_mul_of_nonneg_right hpref_le (sub_nonneg.mpr (Real.tanh_lt_one _).le)
            _ < (1 / (2 * Real.sqrt (p2 / 2) ^ 3)) * (η / 3 * (2 * Real.sqrt (p2 / 2) ^ 3)) := by
                gcongr
            _ = η / 3 := by field_simp [hsq_p2_pos.ne']
        linarith

private lemma uniqueDiffOn_domainW {ωD hPlanck N₀ U₀ Tc : ℝ} (hTc : 0 < Tc)
    (hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀) :
    UniqueDiffOn ℝ (domainW ωD hPlanck N₀ U₀ Tc) := by
  intro p hp
  rw [mem_domainW_iff hTc hΔ₀] at hp
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩ | ⟨hp1, hp2, hp3⟩
  · let R : Set (ℝ × ℝ) :=
      Icc (p.1 / 2) Tc ×ˢ Icc 0 ((p.2 + 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) / 2)
    have hR_sub : R ⊆ domainW ωD hPlanck N₀ U₀ Tc := fun q hq ↦ by
      rw [mem_domainW_iff hTc hΔ₀]
      exact Or.inl ⟨lt_of_lt_of_le (half_pos hp1) hq.1.1, hq.1.2, hq.2.1,
        lt_of_le_of_lt hq.2.2 (by linarith)⟩
    have hpR : p ∈ R := ⟨⟨(half_lt_self hp1).le, hp2⟩, ⟨hp3, by linarith⟩⟩
    have hR_ud : UniqueDiffOn ℝ R :=
      (uniqueDiffOn_Icc (lt_of_lt_of_le (half_lt_self hp1) hp2)).prod
        (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < (p.2 + 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) / 2))
    exact (hR_ud p hpR).mono hR_sub
  · let R : Set (ℝ × ℝ) :=
      Icc 0 Tc ×ˢ Icc (p.2 / 2) ((p.2 + 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2) / 2)
    have hR_sub : R ⊆ domainW ωD hPlanck N₀ U₀ Tc := fun q hq ↦ by
      rw [mem_domainW_iff hTc hΔ₀]
      rcases eq_or_lt_of_le hq.1.1 with hq0 | hqpos
      · exact Or.inr ⟨hq0.symm, lt_of_lt_of_le (half_pos hp2) hq.2.1,
          lt_of_le_of_lt hq.2.2 (by linarith)⟩
      · exact Or.inl ⟨hqpos, hq.1.2, le_trans (half_pos hp2).le hq.2.1,
          lt_of_le_of_lt hq.2.2 (by linarith)⟩
    have hpR : p ∈ R := ⟨⟨hp1.symm.le, hp1.le.trans hTc.le⟩, ⟨(half_lt_self hp2).le, by linarith⟩⟩
    have hR_ud : UniqueDiffOn ℝ R :=
      (uniqueDiffOn_Icc hTc).prod (uniqueDiffOn_Icc (by linarith))
    exact (hR_ud p hpR).mono hR_sub

private lemma hasFDerivWithinAt_gapF_W {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    let F : ℝ × ℝ → ℝ := fun q ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q.1 q.2
    let F₁ : ℝ × ℝ → ℝ := fun q ↦ if q.1 = 0 then 0 else partialFst F q
    let F₂ : ℝ × ℝ → ℝ := partialSnd F
    ∀ p ∈ domainW ωD hPlanck N₀ U₀ Tc,
      HasFDerivWithinAt F
        (F₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + F₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (domainW ωD hPlanck N₀ U₀ Tc) p := by
  intro F F₁ F₂ p hp
  have hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀ := deltaZero_pos hω hh hN hU
  have hc1 := continuousOn_partialFst_gapF_W hε hk hω hh hN hU hTc hsmall p hp
  have hc2 := continuousOn_partialSnd_gapF_W hε hk hω hh hN hU hTc hsmall p hp
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  have h1 : ∀ᶠ q in 𝓝[domainW ωD hPlanck N₀ U₀ Tc] p, |F₁ q - F₁ p| < η / 2 := by
    have h := (Metric.tendsto_nhds.mp hc1) (η / 2) (half_pos hη)
    filter_upwards [h] with q hq; rwa [Real.dist_eq] at hq
  have h2 : ∀ᶠ q in 𝓝[domainW ωD hPlanck N₀ U₀ Tc] p, |F₂ q - F₂ p| < η / 2 := by
    have h := (Metric.tendsto_nhds.mp hc2) (η / 2) (half_pos hη)
    filter_upwards [h] with q hq; rwa [Real.dist_eq] at hq
  have hboth : ∀ᶠ q in 𝓝[domainW ωD hPlanck N₀ U₀ Tc] p,
      |F₁ q - F₁ p| < η / 2 ∧ |F₂ q - F₂ p| < η / 2 := h1.and h2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
  obtain ⟨r₀, hr₀, hr₀_prop⟩ := hboth
  have hpW := (mem_domainW_iff hTc hΔ₀).mp hp
  rcases hpW with ⟨hp1, hp2, hp3, hp4⟩ | ⟨hp1, hp2, hp3⟩
  · set r : ℝ := min r₀ (p.1 / 2)
    have hr : 0 < r := lt_min hr₀ (half_pos hp1)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun q hq_dist hqW ↦ ?_⟩
    have hq_norm : ‖q - p‖ < r := by rwa [← dist_eq_norm]
    have hq1_dist : |q.1 - p.1| < r :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le (q - p)) hq_norm
    have hq1_pos : 0 < q.1 := by
      have h := (abs_lt.mp hq1_dist).1
      have : r ≤ p.1 / 2 := min_le_right _ _
      linarith
    have hqW' := (mem_domainW_iff hTc hΔ₀).mp hqW
    have hq_le_Tc : q.1 ≤ Tc := by
      rcases hqW' with ⟨_, h, _, _⟩ | ⟨h0, _, _⟩
      · exact h
      · linarith
    have hq2_nn : 0 ≤ q.2 := by
      rcases hqW' with ⟨_, _, h, _⟩ | ⟨_, h, _⟩
      · exact h
      · exact h.le
    have hq2_lt : q.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 := by
      rcases hqW' with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    have hseg1 : |F (q.1, p.2) - F (p.1, p.2) - F₁ p * (q.1 - p.1)| ≤ (η / 2) * |q.1 - p.1| := by
      let g₁ : ℝ → ℝ := fun t ↦ F (t, p.2) - F₁ p * t
      have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g₁) (f' := fun t ↦ F₁ (t, p.2) - F₁ p) (s := uIcc p.1 q.1)
        (x := p.1) (y := q.1) (C := η / 2)
        (fun t ht ↦ by
          have ht_pos : 0 < t := by
            rcases mem_uIcc.mp ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          have hd := hasDerivAt_gapF_fst_of_pos hε hk hN hU hTc hsmall ht_pos hp3
          have hF₁_eq : F₁ (t, p.2) =
              -(1 / (2 * kB * t ^ 2)) * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
                1 / Real.cosh (Real.sqrt (ξ ^ 2 + p.2) / (2 * kB * t)) ^ 2 := by
            simp only [F₁, ht_pos.ne', ↓reduceIte]
            exact partialFst_gapF_of_mem hε hk hN hU hTc hsmall ht_pos hp3
          rw [← hF₁_eq] at hd
          exact (hd.sub ((hasDerivAt_id t).const_mul (F₁ p) |>.congr_deriv
            (mul_one _))).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht_pos : 0 < t := by rcases mem_uIcc.mp ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          have ht_le : t ≤ Tc := by rcases mem_uIcc.mp ht with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
          have htW : (t, p.2) ∈ domainW ωD hPlanck N₀ U₀ Tc :=
            (mem_domainW_iff hTc hΔ₀).mpr (Or.inl ⟨ht_pos, ht_le, hp3, hp4⟩)
          have hdist : dist (t, p.2) p < r₀ := by
            rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
            have h1 : |t - p.1| ≤ |q.1 - p.1| := by
              rcases mem_uIcc.mp ht with ⟨hl, hr'⟩ | ⟨hl, hr'⟩
              · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            exact ⟨by simp only [Prod.fst_sub, Real.norm_eq_abs]
                      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hq1_dist (min_le_left _ _)),
                   by simp [hr₀]⟩
          rw [Real.norm_eq_abs]; exact (hr₀_prop hdist htW).1.le)
        (convex_uIcc p.1 q.1) left_mem_uIcc right_mem_uIcc
      simpa only [g₁, Real.norm_eq_abs,
        show F (q.1, p.2) - F₁ p * q.1 - (F (p.1, p.2) - F₁ p * p.1) =
          F (q.1, p.2) - F (p.1, p.2) - F₁ p * (q.1 - p.1) by ring] using hbd
    have hseg2 : |F (q.1, q.2) - F (q.1, p.2) - F₂ p * (q.2 - p.2)| ≤ (η / 2) * |q.2 - p.2| := by
      let g₂ : ℝ → ℝ := fun y ↦ F (q.1, y) - F₂ p * y
      have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g₂) (f' := fun y ↦ F₂ (q.1, y) - F₂ p) (s := uIcc p.2 q.2)
        (x := p.2) (y := q.2) (C := η / 2)
        (fun y hy ↦ by
          have hy_nn : 0 ≤ y := by rcases mem_uIcc.mp hy with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          have hd := hasDerivAt_gapF_snd_of_pos hε hk hN hU hTc hsmall hq1_pos hy_nn
          have hF₂_eq := partialSnd_gapF_of_mem hε hk hN hU hTc hsmall hq1_pos hy_nn
          rw [← hF₂_eq] at hd
          exact (hd.sub ((hasDerivAt_id y).const_mul (F₂ p) |>.congr_deriv
            (mul_one _))).hasDerivWithinAt)
        (fun y hy ↦ by
          have hy_nn : 0 ≤ y := by rcases mem_uIcc.mp hy with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          have hy_lt : y < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 := by
            rcases mem_uIcc.mp hy with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
          have hyW : (q.1, y) ∈ domainW ωD hPlanck N₀ U₀ Tc :=
            (mem_domainW_iff hTc hΔ₀).mpr (Or.inl ⟨hq1_pos, hq_le_Tc, hy_nn, hy_lt⟩)
          have hdist : dist (q.1, y) p < r₀ := by
            rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
            have h2 : |y - p.2| ≤ |q.2 - p.2| := by
              rcases mem_uIcc.mp hy with ⟨hl, hr'⟩ | ⟨hl, hr'⟩
              · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            have hq2_dist : |q.2 - p.2| < r :=
              lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le (q - p)) hq_norm
            exact ⟨by simp only [Prod.fst_sub, Real.norm_eq_abs]
                      exact lt_of_lt_of_le hq1_dist (min_le_left _ _),
                   by simp only [Prod.snd_sub, Real.norm_eq_abs]
                      exact lt_of_le_of_lt h2 (lt_of_lt_of_le hq2_dist (min_le_left _ _))⟩
          rw [Real.norm_eq_abs]; exact (hr₀_prop hdist hyW).2.le)
        (convex_uIcc p.2 q.2) left_mem_uIcc right_mem_uIcc
      simpa only [g₂, Real.norm_eq_abs,
        show F (q.1, q.2) - F₂ p * q.2 - (F (q.1, p.2) - F₂ p * p.2) =
          F (q.1, q.2) - F (q.1, p.2) - F₂ p * (q.2 - p.2) by ring] using hbd
    have hsplit : F q - F p - (F₁ p * (q.1 - p.1) + F₂ p * (q.2 - p.2)) =
        (F (q.1, p.2) - F (p.1, p.2) - F₁ p * (q.1 - p.1)) +
          (F (q.1, q.2) - F (q.1, p.2) - F₂ p * (q.2 - p.2)) := by ring
    have h1_le : |q.1 - p.1| ≤ ‖q - p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (q - p)
    have h2_le : |q.2 - p.2| ≤ ‖q - p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (q - p)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Real.norm_eq_abs]
    rw [hsplit]
    calc |F (q.1, p.2) - F (p.1, p.2) - F₁ p * (q.1 - p.1) +
            (F (q.1, q.2) - F (q.1, p.2) - F₂ p * (q.2 - p.2))|
        ≤ |F (q.1, p.2) - F (p.1, p.2) - F₁ p * (q.1 - p.1)| +
            |F (q.1, q.2) - F (q.1, p.2) - F₂ p * (q.2 - p.2)| := abs_add_le _ _
      _ ≤ (η / 2) * |q.1 - p.1| + (η / 2) * |q.2 - p.2| := add_le_add hseg1 hseg2
      _ ≤ (η / 2) * ‖q - p‖ + (η / 2) * ‖q - p‖ := by gcongr
      _ = η * ‖q - p‖ := by ring
  · set r : ℝ := min r₀ (p.2 / 2)
    have hr : 0 < r := lt_min hr₀ (half_pos hp2)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun q hq_dist hqW ↦ ?_⟩
    have hq_norm : ‖q - p‖ < r := by rwa [← dist_eq_norm]
    have hq2_dist : |q.2 - p.2| < r :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le (q - p)) hq_norm
    have hq2_pos : 0 < q.2 := by
      have h := (abs_lt.mp hq2_dist).1
      have : r ≤ p.2 / 2 := min_le_right _ _
      linarith
    have hqW' := (mem_domainW_iff hTc hΔ₀).mp hqW
    have hq1_nn : 0 ≤ q.1 := by
      rcases hqW' with ⟨h, _, _, _⟩ | ⟨h, _, _⟩
      · exact h.le
      · exact h.symm.le
    have hq1_le : q.1 ≤ Tc := by
      rcases hqW' with ⟨_, h, _, _⟩ | ⟨h, _, _⟩
      · exact h
      · linarith
    have hq2_lt : q.2 < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 := by
      rcases hqW' with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    have hF₁p : F₁ p = 0 := by simp [F₁, hp1]
    have hseg1 : |F (q.1, q.2) - F (0, q.2) - F₁ p * (q.1 - 0)| ≤ (η / 2) * |q.1 - 0| := by
      rw [hF₁p, zero_mul, sub_zero]
      let g₁ : ℝ → ℝ := fun t ↦ F (t, q.2)
      have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g₁) (f' := fun t ↦ F₁ (t, q.2)) (s := Icc 0 q.1)
        (x := 0) (y := q.1) (C := η / 2)
        (fun t ht ↦ by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · have hd := hasDerivWithinAt_gapF_fst_zero hε hk hN hU hTc hsmall hq2_pos
            have hF₁0 : F₁ (0, q.2) = 0 := by simp [F₁]
            rw [hF₁0]
            exact hd.mono fun x hx ↦ hx.1
          · have hd := hasDerivAt_gapF_fst_of_pos hε hk hN hU hTc hsmall ht_pos hq2_pos.le
            have hF₁_eq : F₁ (t, q.2) =
                -(1 / (2 * kB * t ^ 2)) * ∫ ξ in (2 * kB * Tc * ε)..(hbar hPlanck * ωD),
                  1 / Real.cosh (Real.sqrt (ξ ^ 2 + q.2) / (2 * kB * t)) ^ 2 := by
              simp only [F₁, ht_pos.ne', ↓reduceIte]
              exact partialFst_gapF_of_mem hε hk hN hU hTc hsmall ht_pos hq2_pos.le
            rw [← hF₁_eq] at hd
            exact hd.hasDerivWithinAt)
        (fun t ht ↦ by
          have htW : (t, q.2) ∈ domainW ωD hPlanck N₀ U₀ Tc := by
            rw [mem_domainW_iff hTc hΔ₀]
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · exact Or.inr ⟨rfl, hq2_pos, hq2_lt⟩
            · exact Or.inl ⟨ht_pos, ht.2.trans hq1_le, hq2_pos.le, hq2_lt⟩
          have hdist : dist (t, q.2) p < r₀ := by
            rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
            have hq1_dist : |q.1 - p.1| < r :=
              lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le (q - p)) hq_norm
            exact ⟨by simp only [Prod.fst_sub, Real.norm_eq_abs, hp1, sub_zero]
                      rw [abs_of_nonneg ht.1]
                      have hq1_abs : q.1 < r := by
                        simpa [hp1, abs_of_nonneg hq1_nn] using hq1_dist
                      exact lt_of_le_of_lt ht.2 (lt_of_lt_of_le hq1_abs (min_le_left _ _)),
                   by simp only [Prod.snd_sub, Real.norm_eq_abs]
                      exact lt_of_lt_of_le hq2_dist (min_le_left _ _)⟩
          have h := (hr₀_prop hdist htW).1
          rw [hF₁p, sub_zero] at h
          rw [Real.norm_eq_abs]; exact h.le)
        (convex_Icc 0 q.1) (left_mem_Icc.mpr hq1_nn) (right_mem_Icc.mpr hq1_nn)
      simpa only [g₁, Real.norm_eq_abs] using hbd
    have hseg2 : |F (0, q.2) - F (0, p.2) - F₂ p * (q.2 - p.2)| ≤ (η / 2) * |q.2 - p.2| := by
      let g₂ : ℝ → ℝ := fun y ↦ F (0, y) - F₂ p * y
      have hbd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g₂) (f' := fun y ↦ F₂ (0, y) - F₂ p) (s := uIcc p.2 q.2)
        (x := p.2) (y := q.2) (C := η / 2)
        (fun y hy ↦ by
          have hy_pos : 0 < y := by rcases mem_uIcc.mp hy with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          have hd := @hasDerivAt_gapF_snd_zero ε kB ωD hPlanck N₀ U₀ Tc y hy_pos
          rw [← partialSnd_gapF_zero hy_pos] at hd
          exact (hd.sub ((hasDerivAt_id y).const_mul (F₂ p) |>.congr_deriv
            (mul_one _))).hasDerivWithinAt)
        (fun y hy ↦ by
          have hy_pos : 0 < y := by rcases mem_uIcc.mp hy with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
          have hy_lt : y < 2 * deltaZero ωD hPlanck N₀ U₀ ^ 2 := by
            rcases mem_uIcc.mp hy with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
          have hyW : (0, y) ∈ domainW ωD hPlanck N₀ U₀ Tc :=
            (mem_domainW_iff hTc hΔ₀).mpr (Or.inr ⟨rfl, hy_pos, hy_lt⟩)
          have hdist : dist (0, y) p < r₀ := by
            rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
            have h2 : |y - p.2| ≤ |q.2 - p.2| := by
              rcases mem_uIcc.mp hy with ⟨hl, hr'⟩ | ⟨hl, hr'⟩
              · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            exact ⟨by simp [hp1, hr₀],
                   by simp only [Prod.snd_sub, Real.norm_eq_abs]
                      exact lt_of_le_of_lt h2 (lt_of_lt_of_le hq2_dist (min_le_left _ _))⟩
          rw [Real.norm_eq_abs]; exact (hr₀_prop hdist hyW).2.le)
        (convex_uIcc p.2 q.2) left_mem_uIcc right_mem_uIcc
      simpa only [g₂, Real.norm_eq_abs, show F (0, q.2) - F₂ p * q.2 - (F (0, p.2) - F₂ p * p.2) =
        F (0, q.2) - F (0, p.2) - F₂ p * (q.2 - p.2) by ring] using hbd
    have hsplit : F q - F p - (F₁ p * (q.1 - p.1) + F₂ p * (q.2 - p.2)) =
        (F (q.1, q.2) - F (0, q.2) - F₁ p * (q.1 - 0)) +
          (F (0, q.2) - F (0, p.2) - F₂ p * (q.2 - p.2)) := by
      have hFp : F p = F (0, p.2) := congrArg F (Prod.ext hp1 rfl)
      rw [hFp, hp1]; ring
    have h1_le : |q.1 - 0| ≤ ‖q - p‖ := by
      simpa [hp1, Real.norm_eq_abs] using norm_fst_le (q - p)
    have h2_le : |q.2 - p.2| ≤ ‖q - p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (q - p)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Real.norm_eq_abs]
    rw [hsplit]
    calc |F (q.1, q.2) - F (0, q.2) - F₁ p * (q.1 - 0) +
            (F (0, q.2) - F (0, p.2) - F₂ p * (q.2 - p.2))|
        ≤ |F (q.1, q.2) - F (0, q.2) - F₁ p * (q.1 - 0)| +
            |F (0, q.2) - F (0, p.2) - F₂ p * (q.2 - p.2)| := abs_add_le _ _
      _ ≤ (η / 2) * |q.1 - 0| + (η / 2) * |q.2 - p.2| := add_le_add hseg1 hseg2
      _ ≤ (η / 2) * ‖q - p‖ + (η / 2) * ‖q - p‖ := by gcongr
      _ = η * ‖q - p‖ := by ring

/-- Lemma 3.6 (part 3): `F` is of class `C^1` on `W`. -/
theorem contDiffOn_one_gapF_W {ε kB ωD hPlanck N₀ U₀ Tc : ℝ}
    (hε : 0 < ε) (hk : 0 < kB) (hω : 0 < ωD) (hh : 0 < hPlanck)
    (hN : 0 < N₀) (hU : 0 < U₀) (hTc : 0 < Tc)
    (hsmall : IsSmallCutoff ε kB ωD hPlanck N₀ U₀ Tc) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc p.1 p.2)
      (domainW ωD hPlanck N₀ U₀ Tc) := by
  have hΔ₀ : 0 < deltaZero ωD hPlanck N₀ U₀ := deltaZero_pos hω hh hN hU
  have hW_ud : UniqueDiffOn ℝ (domainW ωD hPlanck N₀ U₀ Tc) := uniqueDiffOn_domainW hTc hΔ₀
  have hfd := hasFDerivWithinAt_gapF_W hε hk hω hh hN hU hTc hsmall
  let F : ℝ × ℝ → ℝ := fun q ↦ gapF ε kB ωD hPlanck N₀ U₀ Tc q.1 q.2
  let F₁ : ℝ × ℝ → ℝ := fun q ↦ if q.1 = 0 then 0 else partialFst F q
  let F₂ : ℝ × ℝ → ℝ := partialSnd F
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q ↦
    F₁ q • ContinuousLinearMap.fst ℝ ℝ ℝ + F₂ q • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [show (1 : WithTop (ℕ∞)) = (0 : WithTop (ℕ∞)) + 1 by rfl]
  rw [contDiffOn_succ_iff_fderivWithin hW_ud]
  refine ⟨fun p hp ↦ (hfd p hp).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  have hL_cont : ContinuousOn L (domainW ωD hPlanck N₀ U₀ Tc) :=
    ((continuousOn_partialFst_gapF_W hε hk hω hh hN hU hTc hsmall).smul continuousOn_const).add
      ((continuousOn_partialSnd_gapF_W hε hk hω hh hN hU hTc hsmall).smul continuousOn_const)
  exact hL_cont.congr fun p hp ↦ (hfd p hp).fderivWithin (hW_ud p hp)

end Papers.arxiv_0808_3438
