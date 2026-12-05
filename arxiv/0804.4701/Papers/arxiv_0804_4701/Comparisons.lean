module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Yijia Fan, Ioannis Krikidis,
   John S. Thompson, H. Vincent Poor, "Superposition-Coded Concurrent Decode-and-Forward
   Relaying", arXiv:0804.4701 (v1), https://arxiv.org/abs/0804.4701v1. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# DMT Protocol Comparisons, Crossovers, and Section IV Verification

This module formalizes, under standard Lean axioms, the diversity-multiplexing tradeoff (DMT)
curves, maximal multiplexing and diversity gains, protocol crossover thresholds, large-frame and
large-source asymptotics, and Section IV parameter and bit-per-channel-use (BPCU) calculations
comparing TDMA direct transmission, space-time-coded standard decode-and-forward (DF) relaying,
repetition-coded concurrent DF relaying, and superposition-coded concurrent DF relaying.

## Main declarations

- `tdmaDirectDmt`, `standardDfDmt`, `repConcurrentDfDmt`, `supConcurrentDfDmt`: closed-form DMT
  curves for TDMA direct transmission, two-source space-time-coded standard DF relaying,
  `M`-source repetition-coded concurrent DF relaying, and `M`-source superposition-coded concurrent
  DF relaying.
- `tdmaMaxMultiplexingGain`, `standardDfMaxMultiplexingGain`, `repMaxMultiplexingGain`,
  `supMaxMultiplexingGain`: maximal multiplexing gains together with zero-rate diversity
  intercepts, zero-diversity multiplexing intercepts, and positivity characterizations.
- `repStdCrossover`, `repSupCrossover`: exact multiplexing-gain crossover thresholds comparing
  repetition-coded concurrent DF against space-time-coded standard DF and superposition-coded
  concurrent DF, plus the TDMA/repetition-coded crossover at `supMaxMultiplexingGain 2 L`.
- Two-source dominance and benchmark identities: equality of superposition-coded concurrent DF
  and standard DF at `L = 1`, strict dominance of superposition-coded concurrent DF over standard
  DF for `2 ≤ L`, exact Fig. 3 numerical intercepts and crossovers at `N = 2, L = 15`.
- `M`-source generalizations and asymptotics: maximal diversity improvement (`2 * N` to `3 * N`),
  multiplexing-gain gaps and TDMA losses, and `L → ∞` / `M → ∞` limit theorems.
- Section IV verification: worst-case frame lengths (`L = 1` and `L = 2`), frame-length
  monotonicity, `N = 2, r = 1 / 6` outage-slope ordering, and `uncodedBpcu` 2-BPCU matching
  across 4-QAM, 8-QAM, and 16-QAM modulations.

## Source correspondence

- `ISIT08_Final_Submission.tex` (`arXiv:0804.4701v1`):
  - Section II-A, Eq. (1), and Fig. 1(a)–(c): TDMA direct, space-time-coded
    standard DF, and repetition-coded concurrent DF DMT curves, multiplexing loss, and crossovers.
  - Section II-B, Eq. (4), Fig. 1(d), and Fig. 3: superposition-coded concurrent DF
    DMT curve, `L = 1` equivalence and `L ≥ 2` dominance over standard DF, multiplexing gap, and
    `N = 2, L = 15` comparison.
  - Section III, Eq. (9), and Fig. 1(e): `M`-source generalization, `M = 1`
    successive relaying specialization, diversity gain improvement, and large-`ML` asymptotics.
  - Section IV, Fig. 4, and Fig. 5: worst-case `L = 1, 2` choices, frame-length monotonicity,
    `N = 2, r = 1 / 6` outage-slope comparison, and uncoded 2-BPCU QAM rate matching.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_0804_4701

/-! ### 1. DMT Curves, Maximal Gains, and Intercept Identities -/

/-- Diversity-multiplexing tradeoff (DMT) curve `N * (1 - M * r)` for `M`-source TDMA direct
transmission to an `N`-antenna destination. -/
noncomputable def tdmaDirectDmt (M N : ℕ) (r : ℝ) : ℝ :=
  (N : ℝ) * (1 - (M : ℝ) * r)

/-- Definitional expansion of `tdmaDirectDmt`. -/
theorem tdmaDirectDmt_def (M N : ℕ) (r : ℝ) :
    tdmaDirectDmt M N r = (N : ℝ) * (1 - (M : ℝ) * r) :=
  rfl

/-- DMT curve `3 * N * (1 - 4 * r)` for two-source space-time-coded standard DF relaying to an
`N`-antenna destination. -/
noncomputable def standardDfDmt (N : ℕ) (r : ℝ) : ℝ :=
  3 * (N : ℝ) * (1 - 4 * r)

/-- Definitional expansion of `standardDfDmt`. -/
theorem standardDfDmt_def (N : ℕ) (r : ℝ) :
    standardDfDmt N r = 3 * (N : ℝ) * (1 - 4 * r) :=
  rfl

/-- DMT curve `2 * N * (1 - ((M * L + 1) / L) * r)` for `M`-source repetition-coded concurrent DF
relaying with frame length `L` and an `N`-antenna destination. -/
noncomputable def repConcurrentDfDmt (M L N : ℕ) (r : ℝ) : ℝ :=
  2 * (N : ℝ) * (1 - ((M * L + 1 : ℝ) / L) * r)

/-- Definitional expansion of `repConcurrentDfDmt`. -/
theorem repConcurrentDfDmt_def (M L N : ℕ) (r : ℝ) :
    repConcurrentDfDmt M L N r = 2 * (N : ℝ) * (1 - ((M * L + 1 : ℝ) / L) * r) :=
  rfl

/-- DMT curve `3 * N * (1 - ((M * L + 2) / L) * r)` for `M`-source superposition-coded concurrent
DF relaying with frame length `L` and an `N`-antenna destination. -/
noncomputable def supConcurrentDfDmt (M L N : ℕ) (r : ℝ) : ℝ :=
  3 * (N : ℝ) * (1 - ((M * L + 2 : ℝ) / L) * r)

/-- Definitional expansion of `supConcurrentDfDmt`. -/
theorem supConcurrentDfDmt_def (M L N : ℕ) (r : ℝ) :
    supConcurrentDfDmt M L N r = 3 * (N : ℝ) * (1 - ((M * L + 2 : ℝ) / L) * r) :=
  rfl

/-- Maximal multiplexing gain `1 / M` per source for `M`-source TDMA direct transmission. -/
noncomputable def tdmaMaxMultiplexingGain (M : ℕ) : ℝ :=
  1 / (M : ℝ)

/-- Definitional expansion of `tdmaMaxMultiplexingGain`. -/
theorem tdmaMaxMultiplexingGain_def (M : ℕ) :
    tdmaMaxMultiplexingGain M = 1 / (M : ℝ) :=
  rfl

/-- Maximal multiplexing gain `1 / 4` per source for two-source space-time-coded standard DF
relaying. -/
noncomputable def standardDfMaxMultiplexingGain : ℝ :=
  1 / 4

/-- Definitional expansion of `standardDfMaxMultiplexingGain`. -/
theorem standardDfMaxMultiplexingGain_def :
    standardDfMaxMultiplexingGain = 1 / 4 :=
  rfl

/-- Maximal multiplexing gain `L / (M * L + 1)` per source for `M`-source repetition-coded
concurrent DF relaying with frame length `L`. -/
noncomputable def repMaxMultiplexingGain (M L : ℕ) : ℝ :=
  (L : ℝ) / (M * L + 1)

/-- Definitional expansion of `repMaxMultiplexingGain`. -/
theorem repMaxMultiplexingGain_def (M L : ℕ) :
    repMaxMultiplexingGain M L = (L : ℝ) / (M * L + 1) :=
  rfl

/-- Maximal multiplexing gain `L / (M * L + 2)` per source for `M`-source superposition-coded
concurrent DF relaying with frame length `L`. -/
noncomputable def supMaxMultiplexingGain (M L : ℕ) : ℝ :=
  (L : ℝ) / (M * L + 2)

/-- Definitional expansion of `supMaxMultiplexingGain`. -/
theorem supMaxMultiplexingGain_def (M L : ℕ) :
    supMaxMultiplexingGain M L = (L : ℝ) / (M * L + 2) :=
  rfl

/-- Maximal diversity gain of `M`-source TDMA direct transmission at `r = 0` is `N`. -/
@[simp]
theorem tdmaDirectDmt_zero (M N : ℕ) :
    tdmaDirectDmt M N 0 = (N : ℝ) := by
  rw [tdmaDirectDmt_def]
  ring

/-- Maximal diversity gain of space-time-coded standard DF relaying at `r = 0` is `3 * N`. -/
@[simp]
theorem standardDfDmt_zero (N : ℕ) :
    standardDfDmt N 0 = 3 * (N : ℝ) := by
  rw [standardDfDmt_def]
  ring

/-- Maximal diversity gain of `M`-source repetition-coded concurrent DF relaying at `r = 0` is
`2 * N`. -/
@[simp]
theorem repConcurrentDfDmt_zero (M L N : ℕ) :
    repConcurrentDfDmt M L N 0 = 2 * (N : ℝ) := by
  rw [repConcurrentDfDmt_def]
  ring

/-- Maximal diversity gain of `M`-source superposition-coded concurrent DF relaying at `r = 0` is
`3 * N`. -/
@[simp]
theorem supConcurrentDfDmt_zero (M L N : ℕ) :
    supConcurrentDfDmt M L N 0 = 3 * (N : ℝ) := by
  rw [supConcurrentDfDmt_def]
  ring

/-- For `0 < M`, `tdmaMaxMultiplexingGain M` is strictly positive. -/
theorem tdmaMaxMultiplexingGain_pos {M : ℕ} (hM : 0 < M) :
    0 < tdmaMaxMultiplexingGain M := by
  rw [tdmaMaxMultiplexingGain_def]
  positivity

/-- Maximal multiplexing gain of two-source TDMA direct transmission is `1 / 2`. -/
@[simp]
theorem tdmaMaxMultiplexingGain_two :
    tdmaMaxMultiplexingGain 2 = 1 / 2 := by
  rw [tdmaMaxMultiplexingGain_def]
  norm_num

/-- `standardDfMaxMultiplexingGain` is strictly positive. -/
theorem standardDfMaxMultiplexingGain_pos :
    0 < standardDfMaxMultiplexingGain := by
  rw [standardDfMaxMultiplexingGain_def]
  norm_num

/-- For `0 < L`, `repMaxMultiplexingGain M L` is strictly positive. -/
theorem repMaxMultiplexingGain_pos {M L : ℕ} (hL : 0 < L) :
    0 < repMaxMultiplexingGain M L := by
  rw [repMaxMultiplexingGain_def]
  positivity

/-- For `0 < L`, `supMaxMultiplexingGain M L` is strictly positive. -/
theorem supMaxMultiplexingGain_pos {M L : ℕ} (hL : 0 < L) :
    0 < supMaxMultiplexingGain M L := by
  rw [supMaxMultiplexingGain_def]
  positivity

/-- For `0 < M`, the TDMA direct DMT vanishes at `tdmaMaxMultiplexingGain M`. -/
@[simp]
theorem tdmaDirectDmt_maxMultiplexingGain {M : ℕ} (hM : 0 < M) (N : ℕ) :
    tdmaDirectDmt M N (tdmaMaxMultiplexingGain M) = 0 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [tdmaDirectDmt_def, tdmaMaxMultiplexingGain_def]
  field_simp [hM0]
  ring

/-- For `0 < M`, `tdmaDirectDmt M N (1 / M) = 0`. -/
theorem tdmaDirectDmt_inv {M : ℕ} (hM : 0 < M) (N : ℕ) :
    tdmaDirectDmt M N (1 / (M : ℝ)) = 0 :=
  tdmaDirectDmt_maxMultiplexingGain hM N

/-- The space-time-coded standard DF DMT vanishes at `standardDfMaxMultiplexingGain = 1 / 4`. -/
@[simp]
theorem standardDfDmt_maxMultiplexingGain (N : ℕ) :
    standardDfDmt N standardDfMaxMultiplexingGain = 0 := by
  rw [standardDfDmt_def, standardDfMaxMultiplexingGain_def]
  ring

/-- `standardDfDmt N (1 / 4) = 0`. -/
theorem standardDfDmt_quarter (N : ℕ) :
    standardDfDmt N (1 / 4) = 0 :=
  standardDfDmt_maxMultiplexingGain N

/-- For `0 < L`, the repetition-coded concurrent DF DMT vanishes at
`repMaxMultiplexingGain M L`. -/
@[simp]
theorem repConcurrentDfDmt_maxMultiplexingGain {M L : ℕ} (hL : 0 < L) (N : ℕ) :
    repConcurrentDfDmt M L N (repMaxMultiplexingGain M L) = 0 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hden : (M : ℝ) * (L : ℝ) + 1 ≠ 0 := by positivity
  rw [repConcurrentDfDmt_def, repMaxMultiplexingGain_def]
  field_simp [hL0, hden]
  ring

/-- For `0 < L`, the superposition-coded concurrent DF DMT vanishes at
`supMaxMultiplexingGain M L`. -/
@[simp]
theorem supConcurrentDfDmt_maxMultiplexingGain {M L : ℕ} (hL : 0 < L) (N : ℕ) :
    supConcurrentDfDmt M L N (supMaxMultiplexingGain M L) = 0 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hden : (M : ℝ) * (L : ℝ) + 2 ≠ 0 := by positivity
  rw [supConcurrentDfDmt_def, supMaxMultiplexingGain_def]
  field_simp [hL0, hden]
  ring

/-- Positivity characterization for `tdmaDirectDmt` when `0 < M` and `0 < N`. -/
theorem tdmaDirectDmt_pos_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {r : ℝ} :
    0 < tdmaDirectDmt M N r ↔ r < tdmaMaxMultiplexingGain M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [tdmaDirectDmt_def, tdmaMaxMultiplexingGain_def, mul_pos_iff_of_pos_left hNpos, sub_pos,
    mul_comm (M : ℝ) r, ← lt_div_iff₀ hMpos]

/-- Positivity characterization for `standardDfDmt` when `0 < N`. -/
theorem standardDfDmt_pos_iff {N : ℕ} (hN : 0 < N) {r : ℝ} :
    0 < standardDfDmt N r ↔ r < standardDfMaxMultiplexingGain := by
  have hNpos : (0 : ℝ) < 3 * (N : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hN)
  rw [standardDfDmt_def, standardDfMaxMultiplexingGain_def, mul_pos_iff_of_pos_left hNpos, sub_pos]
  constructor <;> intro h <;> linarith

/-- Positivity characterization for `repConcurrentDfDmt` when `0 < L` and `0 < N`. -/
theorem repConcurrentDfDmt_pos_iff {M L N : ℕ} (hL : 0 < L) (hN : 0 < N) {r : ℝ} :
    0 < repConcurrentDfDmt M L N r ↔ r < repMaxMultiplexingGain M L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) := mul_pos two_pos (Nat.cast_pos.mpr hN)
  have hden : (0 : ℝ) < (M : ℝ) * (L : ℝ) + 1 := by positivity
  have hslope : 0 < ((M * L + 1 : ℝ) / L) := div_pos hden hLpos
  rw [repConcurrentDfDmt_def, repMaxMultiplexingGain_def, mul_pos_iff_of_pos_left hNpos, sub_pos,
    mul_comm _ r, ← lt_div_iff₀ hslope, one_div, inv_div]

/-- Positivity characterization for `supConcurrentDfDmt` when `0 < L` and `0 < N`. -/
theorem supConcurrentDfDmt_pos_iff {M L N : ℕ} (hL : 0 < L) (hN : 0 < N) {r : ℝ} :
    0 < supConcurrentDfDmt M L N r ↔ r < supMaxMultiplexingGain M L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hNpos : (0 : ℝ) < 3 * (N : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hN)
  have hden : (0 : ℝ) < (M : ℝ) * (L : ℝ) + 2 := by positivity
  have hslope : 0 < ((M * L + 2 : ℝ) / L) := div_pos hden hLpos
  rw [supConcurrentDfDmt_def, supMaxMultiplexingGain_def, mul_pos_iff_of_pos_left hNpos, sub_pos,
    mul_comm _ r, ← lt_div_iff₀ hslope, one_div, inv_div]

/-! ### 2. Two-Source Comparisons for Repetition-Coded Concurrent DF -/

/-- Exact multiplexing loss `1 / (4 * L + 2)` of two-source repetition-coded concurrent DF
relaying relative to TDMA direct transmission. -/
theorem tdmaMaxMultiplexingGain_two_sub_repMaxMultiplexingGain (L : ℕ) :
    tdmaMaxMultiplexingGain 2 - repMaxMultiplexingGain 2 L = 1 / (4 * (L : ℝ) + 2) := by
  have h1 : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (4 * (L : ℝ) + 2) ≠ 0 := by positivity
  rw [tdmaMaxMultiplexingGain_def, repMaxMultiplexingGain_def]
  norm_num
  field_simp [h1, h2]
  ring

/-- The multiplexing loss of two-source repetition-coded concurrent DF relative to TDMA direct
transmission is strictly positive for all `L`. -/
theorem tdmaMaxMultiplexingGain_two_sub_repMaxMultiplexingGain_pos (L : ℕ) :
    0 < tdmaMaxMultiplexingGain 2 - repMaxMultiplexingGain 2 L := by
  rw [tdmaMaxMultiplexingGain_two_sub_repMaxMultiplexingGain]
  positivity

/-- The multiplexing loss `1 / (4 * L + 2)` strictly decreases as the frame length `L` increases. -/
theorem strictAnti_tdmaMaxMultiplexingGain_two_sub_repMaxMultiplexingGain :
    StrictAnti (fun L : ℕ ↦ tdmaMaxMultiplexingGain 2 - repMaxMultiplexingGain 2 L) := by
  intro L₁ L₂ hL
  dsimp only
  rw [tdmaMaxMultiplexingGain_two_sub_repMaxMultiplexingGain,
    tdmaMaxMultiplexingGain_two_sub_repMaxMultiplexingGain]
  have hpos : (0 : ℝ) < 4 * (L₁ : ℝ) + 2 := by positivity
  have hlt : 4 * (L₁ : ℝ) + 2 < 4 * (L₂ : ℝ) + 2 := by
    have : (L₁ : ℝ) < (L₂ : ℝ) := Nat.cast_lt.mpr hL
    linarith
  exact one_div_lt_one_div_of_lt hpos hlt

private lemma tendsto_const_div_linear {a b c : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ c / (a * (n : ℝ) + b)) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ ↦ a * (n : ℝ) + b) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hden

/-- The multiplexing loss of two-source repetition-coded concurrent DF relative to TDMA direct
transmission converges to `0` as `L → ∞`. -/
theorem tendsto_tdmaMaxMultiplexingGain_two_sub_repMaxMultiplexingGain :
    Tendsto (fun L : ℕ ↦ tdmaMaxMultiplexingGain 2 - repMaxMultiplexingGain 2 L)
      atTop (𝓝 0) := by
  simp_rw [tdmaMaxMultiplexingGain_two_sub_repMaxMultiplexingGain]
  exact tendsto_const_div_linear (by norm_num : (0 : ℝ) < 4)

/-- The maximal multiplexing gain of two-source repetition-coded concurrent DF converges to
`1 / 2` as `L → ∞`. -/
theorem tendsto_repMaxMultiplexingGain_two :
    Tendsto (fun L : ℕ ↦ repMaxMultiplexingGain 2 L) atTop (𝓝 (1 / 2)) := by
  have hrew : (fun L : ℕ ↦ repMaxMultiplexingGain 2 L) =
      fun L : ℕ ↦ tdmaMaxMultiplexingGain 2 -
        (tdmaMaxMultiplexingGain 2 - repMaxMultiplexingGain 2 L) := by
    funext L
    ring
  have h2 : tdmaMaxMultiplexingGain 2 = 1 / 2 := by
    rw [tdmaMaxMultiplexingGain_def]
    norm_num
  have hsub : Tendsto
      (fun L : ℕ ↦ tdmaMaxMultiplexingGain 2 -
        (tdmaMaxMultiplexingGain 2 - repMaxMultiplexingGain 2 L))
      atTop (𝓝 (tdmaMaxMultiplexingGain 2 - 0)) :=
    tendsto_const_nhds.sub tendsto_tdmaMaxMultiplexingGain_two_sub_repMaxMultiplexingGain
  rw [sub_zero, h2] at hsub
  exact hrew ▸ hsub

private lemma rep_sub_tdma_two_eq {L : ℕ} (hL : 1 ≤ L) (N : ℕ) (r : ℝ) :
    repConcurrentDfDmt 2 L N r - tdmaDirectDmt 2 N r =
      (N : ℝ) * (1 - ((2 * (L : ℝ) + 2) / L) * r) := by
  have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  rw [repConcurrentDfDmt_def, tdmaDirectDmt_def]
  push_cast
  field_simp [hL0]
  ring

/-- For `1 ≤ L` and `1 ≤ N`, repetition-coded concurrent DF strictly beats TDMA direct
transmission in DMT precisely when `r < supMaxMultiplexingGain 2 L`. -/
theorem tdmaDirectDmt_two_lt_repConcurrentDfDmt_iff {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (r : ℝ) :
    tdmaDirectDmt 2 N r < repConcurrentDfDmt 2 L N r ↔ r < supMaxMultiplexingGain 2 L := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hslope : (0 : ℝ) < (2 * (L : ℝ) + 2) / L := by positivity
  rw [← sub_pos, rep_sub_tdma_two_eq hL, supMaxMultiplexingGain_def,
    mul_pos_iff_of_pos_left hNpos, sub_pos, mul_comm _ r, ← lt_div_iff₀ hslope,
    one_div, inv_div]
  norm_num

/-- Non-strict comparison between two-source TDMA direct and repetition-coded concurrent DF
DMT curves for `1 ≤ L` and `1 ≤ N`. -/
theorem tdmaDirectDmt_two_le_repConcurrentDfDmt_iff {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (r : ℝ) :
    tdmaDirectDmt 2 N r ≤ repConcurrentDfDmt 2 L N r ↔ r ≤ supMaxMultiplexingGain 2 L := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hslope : (0 : ℝ) < (2 * (L : ℝ) + 2) / L := by positivity
  rw [← sub_nonneg, rep_sub_tdma_two_eq hL, supMaxMultiplexingGain_def,
    mul_nonneg_iff_of_pos_left hNpos, sub_nonneg, mul_comm _ r, ← le_div_iff₀ hslope,
    one_div, inv_div]
  norm_num

/-- For `1 ≤ L`, TDMA direct transmission and repetition-coded concurrent DF intersect at
`r = supMaxMultiplexingGain 2 L`. -/
theorem tdmaDirectDmt_two_eq_repConcurrentDfDmt_at_supMax {L : ℕ} (hL : 1 ≤ L) (N : ℕ) :
    tdmaDirectDmt 2 N (supMaxMultiplexingGain 2 L) =
      repConcurrentDfDmt 2 L N (supMaxMultiplexingGain 2 L) := by
  have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  have hden : (2 * (L : ℝ) + 2) ≠ 0 := by positivity
  symm
  rw [← sub_eq_zero, rep_sub_tdma_two_eq hL, supMaxMultiplexingGain_def]
  push_cast
  rw [← inv_div (2 * (L : ℝ) + 2) (L : ℝ), mul_inv_cancel₀ (div_ne_zero hden hL0),
    sub_self, mul_zero]

/-- Multiplexing-gain crossover threshold `L / (8 * L - 2)` where two-source repetition-coded
concurrent DF equals space-time-coded standard DF relaying. -/
noncomputable def repStdCrossover (L : ℕ) : ℝ :=
  (L : ℝ) / (8 * (L : ℝ) - 2)

/-- Definitional expansion of `repStdCrossover`. -/
theorem repStdCrossover_def (L : ℕ) :
    repStdCrossover L = (L : ℝ) / (8 * (L : ℝ) - 2) :=
  rfl

/-- Evaluation of `repStdCrossover` at `L = 1`. -/
@[simp]
theorem repStdCrossover_one :
    repStdCrossover 1 = 1 / 6 := by
  rw [repStdCrossover_def]
  norm_num

private lemma standard_sub_rep_two_eq {L : ℕ} (hL : 1 ≤ L) (N : ℕ) (r : ℝ) :
    standardDfDmt N r - repConcurrentDfDmt 2 L N r =
      (N : ℝ) * (1 - ((8 * (L : ℝ) - 2) / L) * r) := by
  have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  rw [standardDfDmt_def, repConcurrentDfDmt_def]
  push_cast
  field_simp [hL0]
  ring

/-- For `1 ≤ L` and `1 ≤ N`, repetition-coded concurrent DF has at most the diversity gain of
space-time-coded standard DF precisely when `r ≤ repStdCrossover L`. -/
theorem repConcurrentDfDmt_two_le_standardDfDmt_iff {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (r : ℝ) :
    repConcurrentDfDmt 2 L N r ≤ standardDfDmt N r ↔ r ≤ repStdCrossover L := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have hLpos : (0 : ℝ) < L := by linarith
  have h8 : (0 : ℝ) < 8 * (L : ℝ) - 2 := by linarith
  have hslope : (0 : ℝ) < (8 * (L : ℝ) - 2) / L := div_pos h8 hLpos
  rw [← sub_nonneg, standard_sub_rep_two_eq hL, repStdCrossover_def,
    mul_nonneg_iff_of_pos_left hNpos, sub_nonneg, mul_comm _ r, ← le_div_iff₀ hslope,
    one_div, inv_div]

/-- For `1 ≤ L` and `1 ≤ N`, repetition-coded concurrent DF has strictly smaller diversity gain
than space-time-coded standard DF precisely when `r < repStdCrossover L`. -/
theorem repConcurrentDfDmt_two_lt_standardDfDmt_iff {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (r : ℝ) :
    repConcurrentDfDmt 2 L N r < standardDfDmt N r ↔ r < repStdCrossover L := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have hLpos : (0 : ℝ) < L := by linarith
  have h8 : (0 : ℝ) < 8 * (L : ℝ) - 2 := by linarith
  have hslope : (0 : ℝ) < (8 * (L : ℝ) - 2) / L := div_pos h8 hLpos
  rw [← sub_pos, standard_sub_rep_two_eq hL, repStdCrossover_def,
    mul_pos_iff_of_pos_left hNpos, sub_pos, mul_comm _ r, ← lt_div_iff₀ hslope,
    one_div, inv_div]

/-- For `1 ≤ L`, two-source repetition-coded concurrent DF and space-time-coded standard DF
intersect at `r = repStdCrossover L`. -/
theorem repConcurrentDfDmt_two_eq_standardDfDmt_at_repStdCrossover {L : ℕ} (hL : 1 ≤ L)
    (N : ℕ) :
    repConcurrentDfDmt 2 L N (repStdCrossover L) = standardDfDmt N (repStdCrossover L) := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have hL0 : (L : ℝ) ≠ 0 := by linarith
  have h8 : 8 * (L : ℝ) - 2 ≠ 0 := by linarith
  symm
  rw [← sub_eq_zero, standard_sub_rep_two_eq hL, repStdCrossover_def,
    ← inv_div (8 * (L : ℝ) - 2) (L : ℝ), mul_inv_cancel₀ (div_ne_zero h8 hL0),
    sub_self, mul_zero]

/-- For `1 ≤ L` and `1 ≤ N`, repetition-coded concurrent DF strictly exceeds standard DF above
`repStdCrossover L`. -/
theorem standardDfDmt_lt_repConcurrentDfDmt_two_iff {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (r : ℝ) :
    standardDfDmt N r < repConcurrentDfDmt 2 L N r ↔ repStdCrossover L < r := by
  rw [← not_le, repConcurrentDfDmt_two_le_standardDfDmt_iff hL hN, not_le]

/-- For `1 ≤ L`, the crossover `repStdCrossover L` lies strictly between `0` and
`standardDfMaxMultiplexingGain`, and `standardDfMaxMultiplexingGain` lies strictly below
`repMaxMultiplexingGain 2 L`. -/
theorem repStdCrossover_lt_chain {L : ℕ} (hL : 1 ≤ L) :
    0 < repStdCrossover L ∧
      repStdCrossover L < standardDfMaxMultiplexingGain ∧
      standardDfMaxMultiplexingGain < repMaxMultiplexingGain 2 L := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have hLpos : (0 : ℝ) < L := by linarith
  have h8 : (0 : ℝ) < 8 * (L : ℝ) - 2 := by linarith
  have h2 : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
  rw [repStdCrossover_def, standardDfMaxMultiplexingGain_def, repMaxMultiplexingGain_def]
  refine ⟨div_pos hLpos h8, ?_, ?_⟩
  · rw [div_lt_div_iff₀ h8 (by norm_num)]
    linarith
  · push_cast
    rw [div_lt_div_iff₀ (by norm_num) h2]
    linarith

/-! ### 3. Two-Source Superposition-Coded Comparisons and Benchmark Values -/

/-- At `L = 1`, two-source superposition-coded concurrent DF has the exact same DMT curve as
space-time-coded standard DF relaying. -/
@[simp]
theorem supConcurrentDfDmt_two_one (N : ℕ) (r : ℝ) :
    supConcurrentDfDmt 2 1 N r = standardDfDmt N r := by
  rw [supConcurrentDfDmt_def, standardDfDmt_def]
  norm_num

/-- At `L = 1`, the maximal multiplexing gain of two-source superposition-coded concurrent DF
equals `standardDfMaxMultiplexingGain`. -/
@[simp]
theorem supMaxMultiplexingGain_two_one :
    supMaxMultiplexingGain 2 1 = standardDfMaxMultiplexingGain := by
  rw [supMaxMultiplexingGain_def, standardDfMaxMultiplexingGain_def]
  norm_num

/-- At `r = 0`, space-time-coded standard DF and two-source superposition-coded concurrent DF
achieve the same maximal diversity gain `3 * N`. -/
theorem standardDfDmt_zero_eq_supConcurrentDfDmt_two (L N : ℕ) :
    standardDfDmt N 0 = supConcurrentDfDmt 2 L N 0 := by
  rw [standardDfDmt_zero, supConcurrentDfDmt_zero]

/-- For `2 ≤ L` and `1 ≤ N`, two-source superposition-coded concurrent DF strictly dominates
space-time-coded standard DF for every `0 < r`. -/
theorem standardDfDmt_lt_supConcurrentDfDmt_two {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N)
    {r : ℝ} (hr : 0 < r) :
    standardDfDmt N r < supConcurrentDfDmt 2 L N r := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hNpos : (0 : ℝ) < 3 * (N : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hN)
  rw [standardDfDmt_def, supConcurrentDfDmt_def]
  have hslope : (2 * (L : ℝ) + 2) / L < 4 := by
    rw [div_lt_iff₀ hLpos]
    linarith
  have hmul : ((2 * L + 2 : ℝ) / L) * r < 4 * r :=
    mul_lt_mul_of_pos_right hslope hr
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hmul 1) hNpos

/-- For `2 ≤ L` and `0 ≤ r`, space-time-coded standard DF never exceeds two-source
superposition-coded concurrent DF. -/
theorem standardDfDmt_le_supConcurrentDfDmt_two {L : ℕ} (hL : 2 ≤ L) {r : ℝ} (hr : 0 ≤ r)
    (N : ℕ) :
    standardDfDmt N r ≤ supConcurrentDfDmt 2 L N r := by
  rcases hr.eq_or_lt with rfl | hrpos
  · exact (standardDfDmt_zero_eq_supConcurrentDfDmt_two L N).le
  · rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp [standardDfDmt_def, supConcurrentDfDmt_def]
    · exact (standardDfDmt_lt_supConcurrentDfDmt_two hL hNpos hrpos).le

/-- Truncated nonnegative DMT dominance: for `2 ≤ L` and `1 ≤ N`, `max 0 (standardDfDmt N r)`
is strictly below `max 0 (supConcurrentDfDmt 2 L N r)` on `0 < r < supMaxMultiplexingGain 2 L`. -/
theorem max_zero_standardDfDmt_lt_max_zero_supConcurrentDfDmt_two {L N : ℕ} (hL : 2 ≤ L)
    (hN : 1 ≤ N) {r : ℝ} (hr0 : 0 < r) (hrmax : r < supMaxMultiplexingGain 2 L) :
    max 0 (standardDfDmt N r) < max 0 (supConcurrentDfDmt 2 L N r) := by
  have hLpos : 0 < L := by omega
  have hsup_pos : 0 < supConcurrentDfDmt 2 L N r :=
    (supConcurrentDfDmt_pos_iff hLpos hN).mpr hrmax
  have hlt : standardDfDmt N r < supConcurrentDfDmt 2 L N r :=
    standardDfDmt_lt_supConcurrentDfDmt_two hL hN hr0
  rw [max_eq_right hsup_pos.le]
  exact max_lt hsup_pos hlt

/-- For `2 ≤ L`, `standardDfMaxMultiplexingGain < supMaxMultiplexingGain 2 L`. -/
theorem standardDfMaxMultiplexingGain_lt_supMaxMultiplexingGain_two {L : ℕ} (hL : 2 ≤ L) :
    standardDfMaxMultiplexingGain < supMaxMultiplexingGain 2 L := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hden : (0 : ℝ) < 2 * (L : ℝ) + 2 := by positivity
  rw [standardDfMaxMultiplexingGain_def, supMaxMultiplexingGain_def]
  push_cast
  rw [div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- Multiplexing-gain difference between two-source repetition-coded and superposition-coded
concurrent DF relaying. -/
theorem repMaxMultiplexingGain_two_sub_supMaxMultiplexingGain (L : ℕ) :
    repMaxMultiplexingGain 2 L - supMaxMultiplexingGain 2 L =
      (L : ℝ) / ((2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 2)) := by
  have h1 : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (L : ℝ) + 2) ≠ 0 := by positivity
  rw [repMaxMultiplexingGain_def, supMaxMultiplexingGain_def]
  push_cast
  field_simp [h1, h2]
  ring

/-- For `1 ≤ L`, two-source repetition-coded concurrent DF has strictly larger maximal
multiplexing gain than superposition-coded concurrent DF. -/
theorem repMaxMultiplexingGain_two_sub_supMaxMultiplexingGain_pos {L : ℕ} (hL : 1 ≤ L) :
    0 < repMaxMultiplexingGain 2 L - supMaxMultiplexingGain 2 L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [repMaxMultiplexingGain_two_sub_supMaxMultiplexingGain]
  positivity

/-- The maximal multiplexing gain gap between two-source repetition-coded and
superposition-coded concurrent DF converges to `0` as `L → ∞`. -/
theorem tendsto_repMaxMultiplexingGain_two_sub_supMaxMultiplexingGain :
    Tendsto (fun L : ℕ ↦ repMaxMultiplexingGain 2 L - supMaxMultiplexingGain 2 L)
      atTop (𝓝 0) := by
  have hle : ∀ᶠ L : ℕ in atTop,
      repMaxMultiplexingGain 2 L - supMaxMultiplexingGain 2 L ≤ 1 / (4 * (L : ℝ) + 2) := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have h1 : (0 : ℝ) < (2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 2) := by positivity
    have h2 : (0 : ℝ) < 4 * (L : ℝ) + 2 := by positivity
    rw [repMaxMultiplexingGain_two_sub_supMaxMultiplexingGain, div_le_div_iff₀ h1 h2]
    nlinarith
  have h0 : ∀ᶠ L : ℕ in atTop,
      (0 : ℝ) ≤ repMaxMultiplexingGain 2 L - supMaxMultiplexingGain 2 L := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact (repMaxMultiplexingGain_two_sub_supMaxMultiplexingGain_pos hL).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_linear (by norm_num : (0 : ℝ) < 4)) h0 hle

/-- The maximal multiplexing gain of two-source superposition-coded concurrent DF converges to
`1 / 2` as `L → ∞`. -/
theorem tendsto_supMaxMultiplexingGain_two :
    Tendsto (fun L : ℕ ↦ supMaxMultiplexingGain 2 L) atTop (𝓝 (1 / 2)) := by
  have hrew : (fun L : ℕ ↦ supMaxMultiplexingGain 2 L) =
      fun L : ℕ ↦ repMaxMultiplexingGain 2 L -
        (repMaxMultiplexingGain 2 L - supMaxMultiplexingGain 2 L) := by
    funext L
    ring
  rw [hrew]
  simpa using tendsto_repMaxMultiplexingGain_two.sub
    tendsto_repMaxMultiplexingGain_two_sub_supMaxMultiplexingGain

/-- Multiplexing-gain crossover threshold `L / (2 * L + 4)` between two-source repetition-coded
and superposition-coded concurrent DF relaying. -/
noncomputable def repSupCrossover (L : ℕ) : ℝ :=
  (L : ℝ) / (2 * (L : ℝ) + 4)

/-- Definitional expansion of `repSupCrossover`. -/
theorem repSupCrossover_def (L : ℕ) :
    repSupCrossover L = (L : ℝ) / (2 * (L : ℝ) + 4) :=
  rfl

/-- Evaluation of `repSupCrossover` at `L = 1`. -/
@[simp]
theorem repSupCrossover_one :
    repSupCrossover 1 = 1 / 6 := by
  rw [repSupCrossover_def]
  norm_num

private lemma sup_sub_rep_two_eq {L : ℕ} (hL : 1 ≤ L) (N : ℕ) (r : ℝ) :
    supConcurrentDfDmt 2 L N r - repConcurrentDfDmt 2 L N r =
      (N : ℝ) * (1 - ((2 * (L : ℝ) + 4) / L) * r) := by
  have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  rw [supConcurrentDfDmt_def, repConcurrentDfDmt_def]
  push_cast
  field_simp [hL0]
  ring

/-- For `1 ≤ L` and `1 ≤ N`, repetition-coded concurrent DF has at most the diversity gain of
superposition-coded concurrent DF precisely when `r ≤ repSupCrossover L`. -/
theorem repConcurrentDfDmt_two_le_supConcurrentDfDmt_two_iff {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (r : ℝ) :
    repConcurrentDfDmt 2 L N r ≤ supConcurrentDfDmt 2 L N r ↔ r ≤ repSupCrossover L := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hslope : (0 : ℝ) < (2 * (L : ℝ) + 4) / L := by positivity
  rw [← sub_nonneg, sup_sub_rep_two_eq hL, repSupCrossover_def,
    mul_nonneg_iff_of_pos_left hNpos, sub_nonneg, mul_comm _ r, ← le_div_iff₀ hslope,
    one_div, inv_div]

/-- For `1 ≤ L` and `1 ≤ N`, repetition-coded concurrent DF has strictly smaller diversity gain
than superposition-coded concurrent DF precisely when `r < repSupCrossover L`. -/
theorem repConcurrentDfDmt_two_lt_supConcurrentDfDmt_two_iff {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (r : ℝ) :
    repConcurrentDfDmt 2 L N r < supConcurrentDfDmt 2 L N r ↔ r < repSupCrossover L := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hslope : (0 : ℝ) < (2 * (L : ℝ) + 4) / L := by positivity
  rw [← sub_pos, sup_sub_rep_two_eq hL, repSupCrossover_def,
    mul_pos_iff_of_pos_left hNpos, sub_pos, mul_comm _ r, ← lt_div_iff₀ hslope,
    one_div, inv_div]

/-- For `1 ≤ L`, two-source repetition-coded and superposition-coded concurrent DF intersect at
`r = repSupCrossover L`. -/
theorem repConcurrentDfDmt_two_eq_supConcurrentDfDmt_two_at_repSupCrossover {L : ℕ}
    (hL : 1 ≤ L) (N : ℕ) :
    repConcurrentDfDmt 2 L N (repSupCrossover L) =
      supConcurrentDfDmt 2 L N (repSupCrossover L) := by
  have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  have hden : 2 * (L : ℝ) + 4 ≠ 0 := by positivity
  symm
  rw [← sub_eq_zero, sup_sub_rep_two_eq hL, repSupCrossover_def,
    ← inv_div (2 * (L : ℝ) + 4) (L : ℝ), mul_inv_cancel₀ (div_ne_zero hden hL0),
    sub_self, mul_zero]

/-- For `1 ≤ L` and `1 ≤ N`, repetition-coded concurrent DF strictly exceeds superposition-coded
concurrent DF precisely when `repSupCrossover L < r`. -/
theorem supConcurrentDfDmt_two_lt_repConcurrentDfDmt_two_iff {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (r : ℝ) :
    supConcurrentDfDmt 2 L N r < repConcurrentDfDmt 2 L N r ↔ repSupCrossover L < r := by
  rw [← not_le, repConcurrentDfDmt_two_le_supConcurrentDfDmt_two_iff hL hN, not_le]

/-- For `1 ≤ L`, `0 < repSupCrossover L < supMaxMultiplexingGain 2 L`. -/
theorem repSupCrossover_pos_and_lt_supMax {L : ℕ} (hL : 1 ≤ L) :
    0 < repSupCrossover L ∧ repSupCrossover L < supMaxMultiplexingGain 2 L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hden1 : (0 : ℝ) < 2 * (L : ℝ) + 4 := by positivity
  have hden2 : (0 : ℝ) < 2 * (L : ℝ) + 2 := by positivity
  rw [repSupCrossover_def, supMaxMultiplexingGain_def]
  push_cast
  refine ⟨div_pos hLpos hden1, ?_⟩
  exact div_lt_div_of_pos_left hLpos hden2 (by linarith)

/-- For `2 ≤ L`, the standard-DF crossover `repStdCrossover L` lies strictly below the
superposition-DF crossover `repSupCrossover L`. -/
theorem repStdCrossover_lt_repSupCrossover {L : ℕ} (hL : 2 ≤ L) :
    repStdCrossover L < repSupCrossover L := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hden1 : (0 : ℝ) < 2 * (L : ℝ) + 4 := by positivity
  rw [repStdCrossover_def, repSupCrossover_def]
  exact div_lt_div_of_pos_left hLpos hden1 (by linarith)

/-- Benchmark DMT intercepts and maximal multiplexing gains for `N = 2, L = 15`. -/
theorem benchmark_two_fifteen_intercepts_and_maxGains :
    tdmaDirectDmt 2 2 0 = 2 ∧
      repConcurrentDfDmt 2 15 2 0 = 4 ∧
      standardDfDmt 2 0 = 6 ∧
      supConcurrentDfDmt 2 15 2 0 = 6 ∧
      tdmaMaxMultiplexingGain 2 = 1 / 2 ∧
      standardDfMaxMultiplexingGain = 1 / 4 ∧
      repMaxMultiplexingGain 2 15 = 15 / 31 ∧
      supMaxMultiplexingGain 2 15 = 15 / 32 := by
  norm_num [tdmaDirectDmt_def, repConcurrentDfDmt_def, standardDfDmt_def, supConcurrentDfDmt_def,
    tdmaMaxMultiplexingGain_def, standardDfMaxMultiplexingGain_def, repMaxMultiplexingGain_def,
    supMaxMultiplexingGain_def]

/-- Benchmark crossover points (`15 / 118`, `15 / 34`, `15 / 32`) and matching DMT values for
`N = 2, L = 15`. -/
theorem benchmark_two_fifteen_crossovers :
    repStdCrossover 15 = 15 / 118 ∧
      repSupCrossover 15 = 15 / 34 ∧
      repConcurrentDfDmt 2 15 2 (15 / 118) = 174 / 59 ∧
      standardDfDmt 2 (15 / 118) = 174 / 59 ∧
      repConcurrentDfDmt 2 15 2 (15 / 34) = 6 / 17 ∧
      supConcurrentDfDmt 2 15 2 (15 / 34) = 6 / 17 ∧
      tdmaDirectDmt 2 2 (15 / 32) = 1 / 8 ∧
      repConcurrentDfDmt 2 15 2 (15 / 32) = 1 / 8 := by
  norm_num [repStdCrossover_def, repSupCrossover_def, repConcurrentDfDmt_def, standardDfDmt_def,
    supConcurrentDfDmt_def, tdmaDirectDmt_def]

/-- Total ordering of the key multiplexing-gain thresholds at `L = 15`:
`0 < 15 / 118 < 1 / 4 < 15 / 34 < 15 / 32 < 15 / 31 < 1 / 2`. -/
theorem benchmark_two_fifteen_ordering :
    0 < repStdCrossover 15 ∧
      repStdCrossover 15 < standardDfMaxMultiplexingGain ∧
      standardDfMaxMultiplexingGain < repSupCrossover 15 ∧
      repSupCrossover 15 < supMaxMultiplexingGain 2 15 ∧
      supMaxMultiplexingGain 2 15 < repMaxMultiplexingGain 2 15 ∧
      repMaxMultiplexingGain 2 15 < tdmaMaxMultiplexingGain 2 := by
  norm_num [repStdCrossover_def, standardDfMaxMultiplexingGain_def, repSupCrossover_def,
    supMaxMultiplexingGain_def, repMaxMultiplexingGain_def, tdmaMaxMultiplexingGain_def]

/-! ### 4. M-Source Generalizations and Asymptotics -/

/-- At `M = 2`, `supConcurrentDfDmt` specializes to the two-source formula
`3 * N * (1 - ((2 * L + 2) / L) * r)`. -/
theorem supConcurrentDfDmt_two (L N : ℕ) (r : ℝ) :
    supConcurrentDfDmt 2 L N r = 3 * (N : ℝ) * (1 - ((2 * L + 2 : ℝ) / L) * r) := by
  rw [supConcurrentDfDmt_def]
  push_cast
  rfl

/-- At `M = 2`, `repConcurrentDfDmt` specializes to the two-source formula
`2 * N * (1 - ((2 * L + 1) / L) * r)`. -/
theorem repConcurrentDfDmt_two (L N : ℕ) (r : ℝ) :
    repConcurrentDfDmt 2 L N r = 2 * (N : ℝ) * (1 - ((2 * L + 1 : ℝ) / L) * r) := by
  rw [repConcurrentDfDmt_def]
  push_cast
  rfl

/-- At `M = 1`, `supConcurrentDfDmt` specializes to single-source superposition-coded successive
relaying `3 * N * (1 - ((L + 2) / L) * r)`. -/
theorem supConcurrentDfDmt_one (L N : ℕ) (r : ℝ) :
    supConcurrentDfDmt 1 L N r = 3 * (N : ℝ) * (1 - ((L + 2 : ℝ) / L) * r) := by
  rw [supConcurrentDfDmt_def]
  simp

/-- At `M = 1`, `repConcurrentDfDmt` specializes to single-source repetition-coded successive
relaying `2 * N * (1 - ((L + 1) / L) * r)`. -/
theorem repConcurrentDfDmt_one (L N : ℕ) (r : ℝ) :
    repConcurrentDfDmt 1 L N r = 2 * (N : ℝ) * (1 - ((L + 1 : ℝ) / L) * r) := by
  rw [repConcurrentDfDmt_def]
  simp

/-- For `1 ≤ N`, superposition-coded concurrent DF strictly improves the maximal diversity gain
over repetition-coded concurrent DF (from `2 * N` to `3 * N`). -/
theorem repConcurrentDfDmt_zero_lt_supConcurrentDfDmt_zero {N : ℕ} (hN : 1 ≤ N) (M L : ℕ) :
    repConcurrentDfDmt M L N 0 < supConcurrentDfDmt M L N 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [repConcurrentDfDmt_zero, supConcurrentDfDmt_zero]
  linarith

/-- The maximal diversity gain improvement of superposition-coded over repetition-coded
concurrent DF equals `N`. -/
theorem supConcurrentDfDmt_zero_sub_repConcurrentDfDmt_zero (M L N : ℕ) :
    supConcurrentDfDmt M L N 0 - repConcurrentDfDmt M L N 0 = (N : ℝ) := by
  rw [supConcurrentDfDmt_zero, repConcurrentDfDmt_zero]
  ring

/-- Maximal multiplexing gain difference between `M`-source repetition-coded and
superposition-coded concurrent DF relaying. -/
theorem repMaxMultiplexingGain_sub_supMaxMultiplexingGain (M L : ℕ) :
    repMaxMultiplexingGain M L - supMaxMultiplexingGain M L =
      (L : ℝ) / (((M : ℝ) * L + 1) * ((M : ℝ) * L + 2)) := by
  have h1 : (M : ℝ) * (L : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (M : ℝ) * (L : ℝ) + 2 ≠ 0 := by positivity
  rw [repMaxMultiplexingGain_def, supMaxMultiplexingGain_def]
  field_simp [h1, h2]
  ring

/-- For `1 ≤ L`, `M`-source repetition-coded concurrent DF has strictly larger maximal
multiplexing gain than `M`-source superposition-coded concurrent DF. -/
theorem repMaxMultiplexingGain_sub_supMaxMultiplexingGain_pos (M : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    0 < repMaxMultiplexingGain M L - supMaxMultiplexingGain M L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [repMaxMultiplexingGain_sub_supMaxMultiplexingGain]
  positivity

/-- For `1 ≤ M`, the multiplexing loss of `M`-source superposition-coded concurrent DF relative
to TDMA direct transmission equals `2 / (M * (M * L + 2))`. -/
theorem tdmaMaxMultiplexingGain_sub_supMaxMultiplexingGain {M : ℕ} (hM : 1 ≤ M) (L : ℕ) :
    tdmaMaxMultiplexingGain M - supMaxMultiplexingGain M L =
      2 / ((M : ℝ) * ((M : ℝ) * L + 2)) := by
  have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have h2 : (M : ℝ) * (L : ℝ) + 2 ≠ 0 := by positivity
  rw [tdmaMaxMultiplexingGain_def, supMaxMultiplexingGain_def]
  field_simp [hM0, h2]
  ring

/-- For `1 ≤ M`, the `M`-normalized multiplexing loss of superposition-coded concurrent DF
relative to TDMA equals `2 / (M * L + 2)`. -/
theorem mul_tdmaMaxMultiplexingGain_sub_supMaxMultiplexingGain {M : ℕ} (hM : 1 ≤ M) (L : ℕ) :
    (M : ℝ) * (tdmaMaxMultiplexingGain M - supMaxMultiplexingGain M L) =
      2 / ((M : ℝ) * L + 2) := by
  have hM0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  rw [tdmaMaxMultiplexingGain_sub_supMaxMultiplexingGain hM L]
  field_simp [hM0]

/-- For fixed `1 ≤ M`, the maximal multiplexing gain of `M`-source repetition-coded concurrent
DF converges to `tdmaMaxMultiplexingGain M = 1 / M` as `L → ∞`. -/
theorem tendsto_repMaxMultiplexingGain_atTop_L {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun L : ℕ ↦ repMaxMultiplexingGain M L) atTop
      (𝓝 (tdmaMaxMultiplexingGain M)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hid : (fun L : ℕ ↦ repMaxMultiplexingGain M L) =
      fun L : ℕ ↦ tdmaMaxMultiplexingGain M - 1 / ((M : ℝ) * ((M : ℝ) * L + 1)) := by
    funext L
    have hden : (M : ℝ) * (L : ℝ) + 1 ≠ 0 := by positivity
    rw [repMaxMultiplexingGain_def, tdmaMaxMultiplexingGain_def]
    field_simp [hMpos.ne', hden]
    ring
  have hlim : Tendsto (fun L : ℕ ↦ 1 / ((M : ℝ) * ((M : ℝ) * L + 1))) atTop (𝓝 0) := by
    have hmul : (fun L : ℕ ↦ 1 / ((M : ℝ) * ((M : ℝ) * L + 1))) =
        fun L : ℕ ↦ 1 / ((M : ℝ) * (M : ℝ) * (L : ℝ) + (M : ℝ)) := by
      funext L
      ring_nf
    rw [hmul]
    exact tendsto_const_div_linear (mul_pos hMpos hMpos)
  rw [hid]
  simpa using tendsto_const_nhds.sub hlim

/-- For fixed `1 ≤ M`, the maximal multiplexing gain of `M`-source superposition-coded
concurrent DF converges to `tdmaMaxMultiplexingGain M = 1 / M` as `L → ∞`. -/
theorem tendsto_supMaxMultiplexingGain_atTop_L {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun L : ℕ ↦ supMaxMultiplexingGain M L) atTop
      (𝓝 (tdmaMaxMultiplexingGain M)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hid : (fun L : ℕ ↦ supMaxMultiplexingGain M L) =
      fun L : ℕ ↦ tdmaMaxMultiplexingGain M - 2 / ((M : ℝ) * ((M : ℝ) * L + 2)) := by
    funext L
    rw [← tdmaMaxMultiplexingGain_sub_supMaxMultiplexingGain hM L]
    ring
  have hlim : Tendsto (fun L : ℕ ↦ 2 / ((M : ℝ) * ((M : ℝ) * L + 2))) atTop (𝓝 0) := by
    have hmul : (fun L : ℕ ↦ 2 / ((M : ℝ) * ((M : ℝ) * L + 2))) =
        fun L : ℕ ↦ 2 / ((M : ℝ) * (M : ℝ) * (L : ℝ) + 2 * (M : ℝ)) := by
      funext L
      ring_nf
    rw [hmul]
    exact tendsto_const_div_linear (mul_pos hMpos hMpos)
  rw [hid]
  simpa using tendsto_const_nhds.sub hlim

/-- For fixed `1 ≤ M`, the maximal multiplexing gain gap between `M`-source repetition-coded
and superposition-coded concurrent DF converges to `0` as `L → ∞`. -/
theorem tendsto_rep_sub_supMaxMultiplexingGain_atTop_L {M : ℕ} (hM : 1 ≤ M) :
    Tendsto (fun L : ℕ ↦ repMaxMultiplexingGain M L - supMaxMultiplexingGain M L)
      atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun L : ℕ ↦ tdmaMaxMultiplexingGain M - tdmaMaxMultiplexingGain M) atTop (𝓝 0) := by
    simp
  have hdiff : Tendsto (fun L : ℕ ↦ repMaxMultiplexingGain M L - supMaxMultiplexingGain M L)
      atTop (𝓝 (tdmaMaxMultiplexingGain M - tdmaMaxMultiplexingGain M)) :=
    (tendsto_repMaxMultiplexingGain_atTop_L hM).sub (tendsto_supMaxMultiplexingGain_atTop_L hM)
  simpa using hdiff

/-- For fixed `1 ≤ L`, the maximal multiplexing gain gap between `M`-source repetition-coded
and superposition-coded concurrent DF converges to `0` as `M → ∞`. -/
theorem tendsto_rep_sub_supMaxMultiplexingGain_atTop_M {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun M : ℕ ↦ repMaxMultiplexingGain M L - supMaxMultiplexingGain M L)
      atTop (𝓝 0) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hle : ∀ᶠ M : ℕ in atTop,
      repMaxMultiplexingGain M L - supMaxMultiplexingGain M L ≤ 1 / ((L : ℝ) * (M : ℝ) + 2) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
    have h1 : (0 : ℝ) < ((M : ℝ) * L + 1) * ((M : ℝ) * L + 2) := by positivity
    have h2 : (0 : ℝ) < (L : ℝ) * (M : ℝ) + 2 := by positivity
    rw [repMaxMultiplexingGain_sub_supMaxMultiplexingGain, div_le_div_iff₀ h1 h2]
    have hML : (L : ℝ) ≤ (M : ℝ) * L := le_mul_of_one_le_left hLpos.le hM1
    nlinarith
  have h0 : ∀ᶠ M : ℕ in atTop,
      (0 : ℝ) ≤ repMaxMultiplexingGain M L - supMaxMultiplexingGain M L := by
    filter_upwards with M
    exact (repMaxMultiplexingGain_sub_supMaxMultiplexingGain_pos M hL).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_linear hLpos) h0 hle

/-- For fixed `1 ≤ L`, the `M`-normalized multiplexing loss of superposition-coded concurrent DF
relative to TDMA converges to `0` as `M → ∞`. -/
theorem tendsto_mul_tdma_sub_supMaxMultiplexingGain_atTop_M {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) * (tdmaMaxMultiplexingGain M - supMaxMultiplexingGain M L))
      atTop (𝓝 0) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hcongr :
      (fun M : ℕ ↦ (M : ℝ) * (tdmaMaxMultiplexingGain M - supMaxMultiplexingGain M L)) =ᶠ[atTop]
        fun M : ℕ ↦ 2 / ((L : ℝ) * (M : ℝ) + 2) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [mul_tdmaMaxMultiplexingGain_sub_supMaxMultiplexingGain hM L, mul_comm (M : ℝ) L]
  exact (tendsto_const_div_linear hLpos).congr' hcongr.symm

/-! ### 5. Section IV Parameter Choices, Monotonicity, and 2-BPCU Rate Matching -/

/-- Worst-case maximal multiplexing gain `1 / 3` for two-source repetition-coded concurrent DF at
frame length `L = 1`. -/
@[simp]
theorem repMaxMultiplexingGain_two_one :
    repMaxMultiplexingGain 2 1 = 1 / 3 := by
  rw [repMaxMultiplexingGain_def]
  norm_num

/-- Worst-case maximal multiplexing gain `1 / 3` for two-source superposition-coded concurrent DF
at frame length `L = 2`. -/
@[simp]
theorem supMaxMultiplexingGain_two_two :
    supMaxMultiplexingGain 2 2 = 1 / 3 := by
  rw [supMaxMultiplexingGain_def]
  norm_num

/-- The maximal multiplexing gain of `M`-source repetition-coded concurrent DF is strictly
increasing in the frame length `L`. -/
theorem strictMono_repMaxMultiplexingGain (M : ℕ) :
    StrictMono (repMaxMultiplexingGain M) := by
  intro L₁ L₂ hL
  have h1 : (0 : ℝ) < (M : ℝ) * L₁ + 1 := by positivity
  have h2 : (0 : ℝ) < (M : ℝ) * L₂ + 1 := by positivity
  have hlt : (L₁ : ℝ) < L₂ := Nat.cast_lt.mpr hL
  rw [repMaxMultiplexingGain_def, repMaxMultiplexingGain_def, div_lt_div_iff₀ h1 h2]
  nlinarith

/-- The maximal multiplexing gain of `M`-source superposition-coded concurrent DF is strictly
increasing in the frame length `L`. -/
theorem strictMono_supMaxMultiplexingGain (M : ℕ) :
    StrictMono (supMaxMultiplexingGain M) := by
  intro L₁ L₂ hL
  have h1 : (0 : ℝ) < (M : ℝ) * L₁ + 2 := by positivity
  have h2 : (0 : ℝ) < (M : ℝ) * L₂ + 2 := by positivity
  have hlt : (L₁ : ℝ) < L₂ := Nat.cast_lt.mpr hL
  rw [supMaxMultiplexingGain_def, supMaxMultiplexingGain_def, div_lt_div_iff₀ h1 h2]
  nlinarith

/-- For `1 ≤ L₁ ≤ L₂` and `0 ≤ r`, the repetition-coded concurrent DF DMT is nondecreasing in
the frame length `L`. -/
theorem repConcurrentDfDmt_mono_L (M : ℕ) {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂) (N : ℕ)
    {r : ℝ} (hr : 0 ≤ r) :
    repConcurrentDfDmt M L₁ N r ≤ repConcurrentDfDmt M L₂ N r := by
  have h1 : (0 : ℝ) < L₁ := Nat.cast_pos.mpr hL₁
  have h2 : (0 : ℝ) < L₂ := lt_of_lt_of_le h1 (Nat.cast_le.mpr hL)
  have hLle : (L₁ : ℝ) ≤ L₂ := Nat.cast_le.mpr hL
  have hslope : ((M * L₂ + 1 : ℝ) / L₂) ≤ ((M * L₁ + 1 : ℝ) / L₁) := by
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  rw [repConcurrentDfDmt_def, repConcurrentDfDmt_def]
  gcongr

/-- For `1 ≤ L₁ < L₂`, `1 ≤ N`, and `0 < r`, the repetition-coded concurrent DF DMT is strictly
increasing in the frame length `L`. -/
theorem repConcurrentDfDmt_strictMono_L (M : ℕ) {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ < L₂)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    repConcurrentDfDmt M L₁ N r < repConcurrentDfDmt M L₂ N r := by
  have h1 : (0 : ℝ) < L₁ := Nat.cast_pos.mpr hL₁
  have hLlt : (L₁ : ℝ) < L₂ := Nat.cast_lt.mpr hL
  have h2 : (0 : ℝ) < L₂ := h1.trans hLlt
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) := mul_pos two_pos (Nat.cast_pos.mpr hN)
  have hslope : ((M * L₂ + 1 : ℝ) / L₂) < ((M * L₁ + 1 : ℝ) / L₁) := by
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith
  rw [repConcurrentDfDmt_def, repConcurrentDfDmt_def]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_right hslope hr) 1) hNpos

/-- For `1 ≤ L₁ ≤ L₂` and `0 ≤ r`, the superposition-coded concurrent DF DMT is nondecreasing in
the frame length `L`. -/
theorem supConcurrentDfDmt_mono_L (M : ℕ) {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂) (N : ℕ)
    {r : ℝ} (hr : 0 ≤ r) :
    supConcurrentDfDmt M L₁ N r ≤ supConcurrentDfDmt M L₂ N r := by
  have h1 : (0 : ℝ) < L₁ := Nat.cast_pos.mpr hL₁
  have h2 : (0 : ℝ) < L₂ := lt_of_lt_of_le h1 (Nat.cast_le.mpr hL)
  have hLle : (L₁ : ℝ) ≤ L₂ := Nat.cast_le.mpr hL
  have hslope : ((M * L₂ + 2 : ℝ) / L₂) ≤ ((M * L₁ + 2 : ℝ) / L₁) := by
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  rw [supConcurrentDfDmt_def, supConcurrentDfDmt_def]
  gcongr

/-- For `1 ≤ L₁ < L₂`, `1 ≤ N`, and `0 < r`, the superposition-coded concurrent DF DMT is
strictly increasing in the frame length `L`. -/
theorem supConcurrentDfDmt_strictMono_L (M : ℕ) {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ < L₂)
    {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    supConcurrentDfDmt M L₁ N r < supConcurrentDfDmt M L₂ N r := by
  have h1 : (0 : ℝ) < L₁ := Nat.cast_pos.mpr hL₁
  have hLlt : (L₁ : ℝ) < L₂ := Nat.cast_lt.mpr hL
  have h2 : (0 : ℝ) < L₂ := h1.trans hLlt
  have hNpos : (0 : ℝ) < 3 * (N : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hN)
  have hslope : ((M * L₂ + 2 : ℝ) / L₂) < ((M * L₁ + 2 : ℝ) / L₁) := by
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith
  rw [supConcurrentDfDmt_def, supConcurrentDfDmt_def]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_right hslope hr) 1) hNpos

/-- For `1 ≤ L₁ ≤ L₂` and `0 ≤ r`, the truncated nonnegative DMT of repetition-coded concurrent
DF is nondecreasing in `L`. -/
theorem max_zero_repConcurrentDfDmt_mono_L (M : ℕ) {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂)
    (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    max 0 (repConcurrentDfDmt M L₁ N r) ≤ max 0 (repConcurrentDfDmt M L₂ N r) :=
  max_le_max_left 0 (repConcurrentDfDmt_mono_L M hL₁ hL N hr)

/-- For `1 ≤ L₁ ≤ L₂` and `0 ≤ r`, the truncated nonnegative DMT of superposition-coded
concurrent DF is nondecreasing in `L`. -/
theorem max_zero_supConcurrentDfDmt_mono_L (M : ℕ) {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL : L₁ ≤ L₂)
    (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    max 0 (supConcurrentDfDmt M L₁ N r) ≤ max 0 (supConcurrentDfDmt M L₂ N r) :=
  max_le_max_left 0 (supConcurrentDfDmt_mono_L M hL₁ hL N hr)

/-- Exact DMT values at `N = 2, r = 1 / 6` for the four protocols in the outage-probability
comparison (`L = 1` for repetition-coded, `L = 2` for superposition-coded). -/
theorem outageSlope_two_oneSixth_values :
    tdmaDirectDmt 2 2 (1 / 6) = 4 / 3 ∧
      standardDfDmt 2 (1 / 6) = 2 ∧
      repConcurrentDfDmt 2 1 2 (1 / 6) = 2 ∧
      supConcurrentDfDmt 2 2 2 (1 / 6) = 3 := by
  norm_num [tdmaDirectDmt_def, standardDfDmt_def, repConcurrentDfDmt_def, supConcurrentDfDmt_def]

/-- Ordering `4 / 3 < 2 = 2 < 3` of the high-SNR outage slopes at `N = 2, r = 1 / 6`. -/
theorem outageSlope_two_oneSixth_ordering :
    tdmaDirectDmt 2 2 (1 / 6) < standardDfDmt 2 (1 / 6) ∧
      standardDfDmt 2 (1 / 6) = repConcurrentDfDmt 2 1 2 (1 / 6) ∧
      repConcurrentDfDmt 2 1 2 (1 / 6) < supConcurrentDfDmt 2 2 2 (1 / 6) := by
  rcases outageSlope_two_oneSixth_values with ⟨h1, h2, h3, h4⟩
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Average transmission rate in bits per channel use (BPCU) for uncoded modulation of
constellation size `modSize` transmitting `codewordsPerFrame` codewords across `slotsPerFrame`
channel uses. -/
noncomputable def uncodedBpcu (codewordsPerFrame slotsPerFrame modSize : ℝ) : ℝ :=
  (codewordsPerFrame / slotsPerFrame) * Real.logb 2 modSize

/-- Definitional expansion of `uncodedBpcu`. -/
theorem uncodedBpcu_def (codewordsPerFrame slotsPerFrame modSize : ℝ) :
    uncodedBpcu codewordsPerFrame slotsPerFrame modSize =
      (codewordsPerFrame / slotsPerFrame) * Real.logb 2 modSize :=
  rfl

/-- Zero codewords per frame yield `0` BPCU. -/
@[simp]
theorem uncodedBpcu_zero_left (slotsPerFrame modSize : ℝ) :
    uncodedBpcu 0 slotsPerFrame modSize = 0 := by
  rw [uncodedBpcu_def, zero_div, zero_mul]

/-- A constellation of size `1` carries `0` BPCU. -/
@[simp]
theorem uncodedBpcu_one_mod (codewordsPerFrame slotsPerFrame : ℝ) :
    uncodedBpcu codewordsPerFrame slotsPerFrame 1 = 0 := by
  rw [uncodedBpcu_def, Real.logb_one, mul_zero]

private lemma logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]
  norm_num

private lemma logb_two_eight : Real.logb 2 8 = 3 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]
  norm_num

private lemma logb_two_sixteen : Real.logb 2 16 = 4 := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]
  norm_num

/-- Two-source TDMA direct transmission (`2 * L` codewords in `2 * L` slots with 4-QAM) achieves
`2` BPCU for every `1 ≤ L`. -/
theorem tdmaDirect_uncodedBpcu {L : ℕ} (hL : 1 ≤ L) :
    uncodedBpcu (2 * (L : ℝ)) (2 * (L : ℝ)) 4 = 2 := by
  have hL0 : 2 * (L : ℝ) ≠ 0 := by
    have : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    positivity
  rw [uncodedBpcu_def, div_self hL0, one_mul, logb_two_four]

/-- Two-source space-time-coded standard DF relaying (`2 * L` codewords in `4 * L` slots with
16-QAM) achieves `2` BPCU for every `1 ≤ L`. -/
theorem standardDf_uncodedBpcu {L : ℕ} (hL : 1 ≤ L) :
    uncodedBpcu (2 * (L : ℝ)) (4 * (L : ℝ)) 16 = 2 := by
  have hL0 : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  rw [uncodedBpcu_def, logb_two_sixteen]
  field_simp [hL0]

/-- Repetition-coded concurrent DF relaying (`L = 1`, `2` codewords in `3` slots with 8-QAM)
achieves `2` BPCU. -/
theorem repConcurrentDf_uncodedBpcu_one :
    uncodedBpcu 2 3 8 = 2 := by
  rw [uncodedBpcu_def, logb_two_eight]
  norm_num

/-- Superposition-coded concurrent DF relaying (`L = 2`, `4` codewords in `6` slots with 8-QAM)
achieves `2` BPCU. -/
theorem supConcurrentDf_uncodedBpcu_two :
    uncodedBpcu 4 6 8 = 2 := by
  rw [uncodedBpcu_def, logb_two_eight]
  norm_num

end Papers.arxiv_0804_4701
