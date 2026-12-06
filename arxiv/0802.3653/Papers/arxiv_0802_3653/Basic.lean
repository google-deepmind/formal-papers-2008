module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony B. Morton, "A Note on Walking
   Versus Waiting", arXiv:0802.3653 (v1), https://arxiv.org/abs/0802.3653. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Single-Stop Walking Versus Waiting: Foundations and Calculus

Core definitions and first- and second-order calculus for the single-stop walking-versus-waiting
problem with continuous bus arrival density $p(t)$. A traveller covers distance $d$ at walking
speed $v_w$ or bus speed $v_b$, choosing between waiting indefinitely (Strategy A), walking
immediately (Strategy B), or waiting up to a threshold $T_W$ before walking (Strategy C).

## Main declarations

- `timeSavingRate`, `travelTimeDiff`: unit-distance time-saving rate $q = 1/v_w - 1/v_b$ and total
  travel-time difference $T_\delta = d/v_w - d/v_b$.
- `IsArrivalDensity`, `survivalProb`, `appearanceRate`: probability density predicate on
  $(0,\infty)$, complementary distribution function $R(t) = 1 - \int_0^t p(\tau)\,\mathrm{d}\tau$,
  tail limit $R(t) \to 0$, and hazard / appearance rate $\lambda(t) = p(t) / R(t)$.
- `expectedTravelTime`, `expectedTravelTimeA`, `expectedTravelTimeB`, `expectedTravelTime_zero`,
  `tendsto_expectedTravelTime_atTop`: expected overall travel time $E[T_t]$ under Strategy C and
  its boundary limits at $T_W = 0$ (Strategy B) and $T_W \to \infty$ (Strategy A).
- `hasDerivAt_survivalProb`, `hasDerivAt_expectedTravelTime`,
  `hasDerivAt_expectedTravelTime_eq_zero_iff`, `hasDerivAt_deriv_expectedTravelTime`,
  `hasDerivAt_appearanceRate`, `appearanceRate_deriv_log_chain`,
  `secondDeriv_expectedTravelTime_eq_neg_mul_deriv_appearanceRate`:
  first and second derivatives of $E[T_t]$ with respect to $T_W$ and classification of stationary
  points via the sign of $\lambda'(T_W)$.

## Source correspondence

Formalizes the first section (*The Case of No Intermediate Stops*) and Strategy A travel-time
formula of `main.tex` (`arXiv:0802.3653v1`):
- `\label{eq:exptt}`: `expectedTravelTime`.
- `\label{eq:expttd}` and `\label{eq:expttd2}`: `hasDerivAt_expectedTravelTime`.
- `\label{eq:rdef}`: `survivalProb` (`survivalProb_zero`, `antitoneOn_survivalProb`,
  `survivalProb_nonneg`, `survivalProb_le_one`, `tendsto_survivalProb_atTop`).
- `\label{eq:tddef}`: `travelTimeDiff`, `timeSavingRate`.
- `\label{eq:expttopt}`: `appearanceRate`, `hasDerivAt_expectedTravelTime_eq_zero_iff`.
- `\label{eq:expttdd}`: `hasDerivAt_deriv_expectedTravelTime`.
- `\label{eq:optsign}`: `hasDerivAt_appearanceRate`, `appearanceRate_deriv_log_chain`,
  `secondDeriv_expectedTravelTime_eq_neg_mul_deriv_appearanceRate`,
  `secondDeriv_expectedTravelTime_pos_of_deriv_appearanceRate_neg`,
  `secondDeriv_expectedTravelTime_neg_of_deriv_appearanceRate_pos`.
- `\label{eq:exptta}`: `expectedTravelTimeA`, `tendsto_expectedTravelTime_atTop`,
  `expectedTravelTimeA_le_expectedTravelTimeB_iff`,
  `expectedTravelTimeA_lt_expectedTravelTimeB_iff`.

## Formalization notes

See `Papers/arxiv-0802.3653/README.md` (`## Formalization Notes`) and
`Papers/arxiv-0802.3653/ProbabilityAndHazard.lean` regarding the local integrability and diverging
cumulative-hazard condition needed for the hazard-rate reconstruction claim in line 139 of
`main.tex`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_0802_3653

/-! ### Travel-time parameters -/

/-- Unit-distance time-saving rate $q = 1/v_w - 1/v_b$ between walking speed $v_w$ and bus speed
$v_b$. -/
noncomputable def timeSavingRate (vw vb : ℝ) : ℝ := 1 / vw - 1 / vb

/-- Definitional expansion of `timeSavingRate`. -/
theorem timeSavingRate_def (vw vb : ℝ) : timeSavingRate vw vb = 1 / vw - 1 / vb := rfl

/-- When the bus is strictly faster than walking ($0 < v_w < v_b$), the time-saving rate $q$ is
strictly positive. -/
theorem timeSavingRate_pos {vw vb : ℝ} (hvw : 0 < vw) (hvb : vw < vb) :
    0 < timeSavingRate vw vb := by
  rw [timeSavingRate_def, sub_pos]
  exact one_div_lt_one_div_of_lt hvw hvb

/-- When the bus is at least as fast as walking ($0 < v_w \le v_b$), the time-saving rate $q$ is
nonnegative. -/
theorem timeSavingRate_nonneg {vw vb : ℝ} (hvw : 0 < vw) (hvb : vw ≤ vb) :
    0 ≤ timeSavingRate vw vb := by
  rw [timeSavingRate_def, sub_nonneg]
  exact one_div_le_one_div_of_le hvw hvb

/-- Travel-time difference $T_\delta = d/v_w - d/v_b$ between walking and riding the bus over
distance $d$. -/
noncomputable def travelTimeDiff (d vw vb : ℝ) : ℝ := d / vw - d / vb

/-- Definitional expansion of `travelTimeDiff`. -/
theorem travelTimeDiff_def (d vw vb : ℝ) : travelTimeDiff d vw vb = d / vw - d / vb := rfl

/-- The travel-time difference factors as $T_\delta = d \cdot q$. -/
theorem travelTimeDiff_eq_mul_timeSavingRate (d vw vb : ℝ) :
    travelTimeDiff d vw vb = d * timeSavingRate vw vb := by
  rw [travelTimeDiff_def, timeSavingRate_def]
  ring

/-- For positive journey distance $d > 0$ and $0 < v_w < v_b$, the travel-time difference
$T_\delta$ is strictly positive. -/
theorem travelTimeDiff_pos {d vw vb : ℝ} (hd : 0 < d) (hvw : 0 < vw) (hvb : vw < vb) :
    0 < travelTimeDiff d vw vb := by
  rw [travelTimeDiff_eq_mul_timeSavingRate]
  exact mul_pos hd (timeSavingRate_pos hvw hvb)

/-! ### Arrival probability density and survival function -/

/-- A function $p : \mathbb{R} \to \mathbb{R}$ is an arrival probability density on $[0, \infty)$
if it is nonnegative on $[0, \infty)$, integrable on $(0, \infty)$, and integrates to $1$. -/
def IsArrivalDensity (p : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 ≤ p t) ∧ MeasureTheory.IntegrableOn p (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, p t = 1

/-- Definitional expansion of `IsArrivalDensity`. -/
theorem isArrivalDensity_def (p : ℝ → ℝ) :
    IsArrivalDensity p ↔
      (∀ t, 0 ≤ t → 0 ≤ p t) ∧ MeasureTheory.IntegrableOn p (Set.Ioi 0) ∧
        ∫ t in Set.Ioi 0, p t = 1 :=
  Iff.rfl

/-- An arrival density is nonnegative on $[0, \infty)$. -/
theorem IsArrivalDensity.nonneg {p : ℝ → ℝ} (hp : IsArrivalDensity p) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ p t :=
  hp.1 t ht

/-- An arrival density is integrable on $(0, \infty)$. -/
theorem IsArrivalDensity.integrableOn {p : ℝ → ℝ} (hp : IsArrivalDensity p) :
    MeasureTheory.IntegrableOn p (Set.Ioi 0) :=
  hp.2.1

/-- An arrival density has unit integral over $(0, \infty)$. -/
theorem IsArrivalDensity.integral_Ioi_eq_one {p : ℝ → ℝ} (hp : IsArrivalDensity p) :
    ∫ t in Set.Ioi 0, p t = 1 :=
  hp.2.2

/-- An arrival density is interval integrable on $a..b$ whenever $0 \le a$ and $0 \le b$. -/
theorem IsArrivalDensity.intervalIntegrable {p : ℝ → ℝ} (hp : IsArrivalDensity p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable p volume a b := by
  rw [intervalIntegrable_iff]
  refine hp.integrableOn.mono_set fun x hx ↦ ?_
  rw [Set.mem_Ioi]
  exact lt_of_le_of_lt (le_min ha hb) hx.1

/-- Complementary cumulative distribution function $R(t) = 1 - \int_0^t p(\tau)\,\mathrm{d}\tau$,
representing the probability that no bus has arrived by time $t$. -/
noncomputable def survivalProb (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - ∫ τ in (0 : ℝ)..t, p τ

/-- Definitional expansion of `survivalProb`. -/
theorem survivalProb_def (p : ℝ → ℝ) (t : ℝ) :
    survivalProb p t = 1 - ∫ τ in (0 : ℝ)..t, p τ := rfl

/-- Survival probability at $t = 0$ equals $1$. -/
@[simp]
theorem survivalProb_zero (p : ℝ → ℝ) : survivalProb p 0 = 1 := by
  simp [survivalProb_def]

/-- For a nonnegative locally interval-integrable density on $[0, \infty)$, `survivalProb p` is
antitone on $[0, \infty)$. -/
theorem antitoneOn_survivalProb {p : ℝ → ℝ} (hnn : ∀ t, 0 ≤ t → 0 ≤ p t)
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable p volume 0 t) :
    AntitoneOn (survivalProb p) (Set.Ici 0) := by
  intro s hs t ht hst
  rw [survivalProb_def, survivalProb_def]
  have hint_st : IntervalIntegrable p volume s t := by
    have ht_int := hint t ht
    rw [intervalIntegrable_iff, Set.uIoc_of_le ht] at ht_int
    rw [intervalIntegrable_iff, Set.uIoc_of_le hst]
    exact ht_int.mono_set (Set.Ioc_subset_Ioc_left hs)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint s hs) hint_st
  have hnonneg : 0 ≤ ∫ τ in s..t, p τ :=
    intervalIntegral.integral_nonneg hst fun τ hτ ↦ hnn τ (hs.trans hτ.1)
  linarith

/-- For an arrival probability density $p$, $0 \le R(t)$ for all $t \ge 0$. -/
theorem survivalProb_nonneg {p : ℝ → ℝ} (hp : IsArrivalDensity p) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ survivalProb p t := by
  rw [survivalProb_def, sub_nonneg, intervalIntegral.integral_of_le ht, ← hp.integral_Ioi_eq_one]
  refine setIntegral_mono_set hp.integrableOn ?_ Set.Ioc_subset_Ioi_self.eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact hp.nonneg (le_of_lt hτ)

/-- For a nonnegative function $p$ on $[0, \infty)$, $R(t) \le 1$ for all $t \ge 0$. -/
theorem survivalProb_le_one {p : ℝ → ℝ} (hnn : ∀ t, 0 ≤ t → 0 ≤ p t) {t : ℝ} (ht : 0 ≤ t) :
    survivalProb p t ≤ 1 := by
  rw [survivalProb_def, sub_le_self_iff]
  exact intervalIntegral.integral_nonneg ht fun τ hτ ↦ hnn τ hτ.1

/-- For an arrival probability density $p$, $R(t) \to 0$ as $t \to \infty$. -/
theorem tendsto_survivalProb_atTop {p : ℝ → ℝ} (hp : IsArrivalDensity p) :
    Filter.Tendsto (survivalProb p) Filter.atTop (nhds 0) := by
  have hp_lim : Filter.Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, p τ) Filter.atTop (nhds 1) := by
    rw [← hp.integral_Ioi_eq_one]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hp.integrableOn Filter.tendsto_id
  have heq : survivalProb p = fun t ↦ 1 - ∫ τ in (0 : ℝ)..t, p τ := rfl
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim

/-! ### Appearance (hazard) rate -/

/-- Appearance rate (hazard rate) $\lambda(t) = p(t) / R(t)$ for arrival density $p$ and survival
probability $R$. -/
noncomputable def appearanceRate (p : ℝ → ℝ) (t : ℝ) : ℝ := p t / survivalProb p t

/-- Definitional expansion of `appearanceRate`. -/
theorem appearanceRate_def (p : ℝ → ℝ) (t : ℝ) :
    appearanceRate p t = p t / survivalProb p t := rfl

/-- For an arrival probability density $p$, the appearance rate $\lambda(t)$ is nonnegative on
$[0, \infty)$. -/
theorem appearanceRate_nonneg {p : ℝ → ℝ} (hp : IsArrivalDensity p) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ appearanceRate p t :=
  div_nonneg (hp.nonneg ht) (survivalProb_nonneg hp ht)

/-! ### Expected travel times under Strategies A, B, and C -/

/-- Expected travel time $E[T_t]$ under Strategy C (wait at most $T_W$, then walk):
$\int_0^{T_W} (d/v_b + \tau) p(\tau)\,\mathrm{d}\tau +
(1 - \int_0^{T_W} p(\tau)\,\mathrm{d}\tau)(d/v_w + T_W)$. -/
noncomputable def expectedTravelTime (p : ℝ → ℝ) (d vw vb tw : ℝ) : ℝ :=
  (∫ τ in (0 : ℝ)..tw, (d / vb + τ) * p τ) +
    (1 - ∫ τ in (0 : ℝ)..tw, p τ) * (d / vw + tw)

/-- Expected travel time $E_B[T_t] = d / v_w$ under Strategy B (walk immediately). -/
noncomputable def expectedTravelTimeB (d vw : ℝ) : ℝ := d / vw

/-- Expected travel time $E_A[T_t] = d / v_b + \int_0^\infty \tau p(\tau)\,\mathrm{d}\tau$ under
Strategy A (wait indefinitely for the bus). -/
noncomputable def expectedTravelTimeA (p : ℝ → ℝ) (d vb : ℝ) : ℝ :=
  d / vb + ∫ τ in Set.Ioi (0 : ℝ), τ * p τ

/-- Definitional expansion of `expectedTravelTime`. -/
theorem expectedTravelTime_def (p : ℝ → ℝ) (d vw vb tw : ℝ) :
    expectedTravelTime p d vw vb tw =
      (∫ τ in (0 : ℝ)..tw, (d / vb + τ) * p τ) +
        (1 - ∫ τ in (0 : ℝ)..tw, p τ) * (d / vw + tw) :=
  rfl

/-- Definitional expansion of `expectedTravelTimeB`. -/
theorem expectedTravelTimeB_def (d vw : ℝ) : expectedTravelTimeB d vw = d / vw := rfl

/-- Definitional expansion of `expectedTravelTimeA`. -/
theorem expectedTravelTimeA_def (p : ℝ → ℝ) (d vb : ℝ) :
    expectedTravelTimeA p d vb = d / vb + ∫ τ in Set.Ioi (0 : ℝ), τ * p τ := rfl

/-- At $T_W = 0$, Strategy C reduces to Strategy B with expected travel time $d / v_w$. -/
@[simp]
theorem expectedTravelTime_zero (p : ℝ → ℝ) (d vw vb : ℝ) :
    expectedTravelTime p d vw vb 0 = expectedTravelTimeB d vw := by
  simp [expectedTravelTime_def, expectedTravelTimeB_def]

/-- As $T_W \to \infty$, Strategy C converges to Strategy A whenever $p$ is an arrival density
with finite mean $\int_0^\infty \tau p(\tau)\,\mathrm{d}\tau$. -/
theorem tendsto_expectedTravelTime_atTop {p : ℝ → ℝ} (hp : IsArrivalDensity p)
    (hint : MeasureTheory.IntegrableOn (fun τ ↦ τ * p τ) (Set.Ioi 0)) (d vw vb : ℝ) :
    Filter.Tendsto (expectedTravelTime p d vw vb) Filter.atTop
      (nhds (expectedTravelTimeA p d vb)) := by
  have hp_lim : Filter.Tendsto (fun tw ↦ ∫ τ in (0 : ℝ)..tw, p τ) Filter.atTop (nhds 1) := by
    rw [← hp.integral_Ioi_eq_one]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hp.integrableOn Filter.tendsto_id
  have htp_lim : Filter.Tendsto (fun tw ↦ ∫ τ in (0 : ℝ)..tw, τ * p τ) Filter.atTop
      (nhds (∫ τ in Set.Ioi (0 : ℝ), τ * p τ)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id
  have hfirst : Filter.Tendsto (fun tw ↦ ∫ τ in (0 : ℝ)..tw, (d / vb + τ) * p τ) Filter.atTop
      (nhds (expectedTravelTimeA p d vb)) := by
    have heq : (fun tw ↦ ∫ τ in (0 : ℝ)..tw, (d / vb + τ) * p τ) =ᶠ[Filter.atTop]
        fun tw ↦ (d / vb) * (∫ τ in (0 : ℝ)..tw, p τ) + ∫ τ in (0 : ℝ)..tw, τ * p τ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with tw htw
      have hi1 : IntervalIntegrable (fun τ ↦ (d / vb) * p τ) volume 0 tw :=
        (hp.intervalIntegrable le_rfl htw).const_mul (d / vb)
      have hi2 : IntervalIntegrable (fun τ ↦ τ * p τ) volume 0 tw := by
        rw [intervalIntegrable_iff]
        refine hint.mono_set fun x hx ↦ ?_
        rw [Set.uIoc_of_le htw] at hx
        exact hx.1
      have hfun : (fun τ ↦ (d / vb + τ) * p τ) =
          fun τ ↦ (d / vb) * p τ + τ * p τ := by
        ext τ; ring
      rw [hfun, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    refine Filter.Tendsto.congr' heq.symm ?_
    rw [expectedTravelTimeA_def]
    simpa using ((tendsto_const_nhds (x := d / vb)).mul hp_lim).add htp_lim
  have htail_tp : Filter.Tendsto (fun tw ↦ ∫ τ in Set.Ioi tw, τ * p τ) Filter.atTop (nhds 0) := by
    have heq : (fun tw ↦ ∫ τ in Set.Ioi tw, τ * p τ) =ᶠ[Filter.atTop]
        fun tw ↦ (∫ τ in Set.Ioi (0 : ℝ), τ * p τ) - ∫ τ in (0 : ℝ)..tw, τ * p τ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with tw htw
      have hsplit := MeasureTheory.setIntegral_union
        (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := tw)) measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi htw))
      rw [Set.Ioc_union_Ioi_eq_Ioi htw, ← intervalIntegral.integral_of_le htw] at hsplit
      linarith
    refine Filter.Tendsto.congr' heq.symm ?_
    simpa using (tendsto_const_nhds (x := ∫ τ in Set.Ioi (0 : ℝ), τ * p τ)).sub htp_lim
  have htw_surv : Filter.Tendsto (fun tw ↦ tw * (1 - ∫ τ in (0 : ℝ)..tw, p τ))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_tp ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with tw htw
      exact mul_nonneg htw (survivalProb_nonneg hp htw)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with tw htw
      have hsplit := MeasureTheory.setIntegral_union
        (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := tw)) measurableSet_Ioi
        (hp.integrableOn.mono_set Set.Ioc_subset_Ioi_self)
        (hp.integrableOn.mono_set (Set.Ioi_subset_Ioi htw))
      rw [Set.Ioc_union_Ioi_eq_Ioi htw, hp.integral_Ioi_eq_one,
        ← intervalIntegral.integral_of_le htw] at hsplit
      have hrem : 1 - ∫ τ in (0 : ℝ)..tw, p τ = ∫ τ in Set.Ioi tw, p τ := by linarith
      rw [hrem, ← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on
        ((hp.integrableOn.mono_set (Set.Ioi_subset_Ioi htw)).const_mul tw)
        (hint.mono_set (Set.Ioi_subset_Ioi htw)) measurableSet_Ioi fun τ hτ ↦ ?_
      exact mul_le_mul_of_nonneg_right (le_of_lt hτ) (hp.nonneg (htw.trans (le_of_lt hτ)))
  have hsecond : Filter.Tendsto (fun tw ↦ (1 - ∫ τ in (0 : ℝ)..tw, p τ) * (d / vw + tw))
      Filter.atTop (nhds 0) := by
    have heq : (fun tw ↦ (1 - ∫ τ in (0 : ℝ)..tw, p τ) * (d / vw + tw)) =
        fun tw ↦ (d / vw) * (1 - ∫ τ in (0 : ℝ)..tw, p τ) +
          tw * (1 - ∫ τ in (0 : ℝ)..tw, p τ) := by
      ext tw; ring
    rw [heq]
    have hconst_part : Filter.Tendsto (fun tw ↦ (d / vw) * (1 - ∫ τ in (0 : ℝ)..tw, p τ))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := d / vw)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim)
    simpa using hconst_part.add htw_surv
  have hsum := hfirst.add hsecond
  rw [add_zero] at hsum
  exact hsum

/-- Strategy A has expected travel time no larger than Strategy B if and only if the expected
bus arrival time is at most $T_\delta$. -/
theorem expectedTravelTimeA_le_expectedTravelTimeB_iff (p : ℝ → ℝ) (d vw vb : ℝ) :
    (∫ τ in Set.Ioi (0 : ℝ), τ * p τ) ≤ travelTimeDiff d vw vb ↔
      expectedTravelTimeA p d vb ≤ expectedTravelTimeB d vw := by
  rw [expectedTravelTimeA_def, expectedTravelTimeB_def, travelTimeDiff_def]
  constructor <;> intro h <;> linarith

/-- Strategy A strictly improves on Strategy B if and only if the expected bus arrival time is
strictly less than $T_\delta$. -/
theorem expectedTravelTimeA_lt_expectedTravelTimeB_iff (p : ℝ → ℝ) (d vw vb : ℝ) :
    (∫ τ in Set.Ioi (0 : ℝ), τ * p τ) < travelTimeDiff d vw vb ↔
      expectedTravelTimeA p d vb < expectedTravelTimeB d vw := by
  rw [expectedTravelTimeA_def, expectedTravelTimeB_def, travelTimeDiff_def]
  constructor <;> intro h <;> linarith

/-! ### First and second derivative calculus for single-stop expected travel time -/

/-- The survival probability $R(t) = 1 - \int_0^t p(\tau)\,\mathrm{d}\tau$ has derivative
$-p(t)$ wherever $p$ is continuous and integrable on $0..t$. -/
theorem hasDerivAt_survivalProb {p : ℝ → ℝ} {tw : ℝ} (hint : IntervalIntegrable p volume 0 tw)
    (hmeas : StronglyMeasurableAtFilter p (𝓝 tw)) (hcont : ContinuousAt p tw) :
    HasDerivAt (survivalProb p) (-p tw) tw :=
  (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).const_sub 1

/-- First derivative of expected travel time with respect to wait threshold $T_W$:
$\frac{\partial}{\partial T_W} E[T_t] = R(T_W) - T_\delta p(T_W)$. -/
theorem hasDerivAt_expectedTravelTime {p : ℝ → ℝ} {tw : ℝ}
    (hint : IntervalIntegrable p volume 0 tw) (hmeas : StronglyMeasurableAtFilter p (𝓝 tw))
    (hcont : ContinuousAt p tw) (d vw vb : ℝ) :
    HasDerivAt (expectedTravelTime p d vw vb)
      (survivalProb p tw - travelTimeDiff d vw vb * p tw) tw := by
  let g : ℝ → ℝ := fun τ ↦ (d / vb + τ) * p τ
  have hint_g : IntervalIntegrable g volume 0 tw := by
    have hfun : g = fun τ ↦ (d / vb) * p τ + τ * p τ := by
      ext τ; dsimp [g]; ring
    rw [hfun]
    refine (hint.const_mul (d / vb)).add ?_
    exact hint.continuousOn_mul continuous_id.continuousOn
  have hmeas_g : StronglyMeasurableAtFilter g (𝓝 tw) := by
    rcases hmeas with ⟨s, hs, hms⟩
    exact ⟨s, hs, ((continuous_const.add continuous_id).aestronglyMeasurable).mul hms⟩
  have hcont_g : ContinuousAt g tw :=
    (continuousAt_const.add continuousAt_id).mul hcont
  have hd1 := intervalIntegral.integral_hasDerivAt_right hint_g hmeas_g hcont_g
  have hd2 := hasDerivAt_survivalProb hint hmeas hcont
  have hd3 : HasDerivAt (fun t : ℝ ↦ d / vw + t) 1 tw := by
    simpa using (hasDerivAt_id tw).const_add (d / vw)
  have hsum := hd1.add (hd2.mul hd3)
  have hval : g tw + (-p tw * (d / vw + tw) + survivalProb p tw * 1) =
      survivalProb p tw - travelTimeDiff d vw vb * p tw := by
    dsimp [g]
    rw [travelTimeDiff_def]
    ring
  rwa [hval] at hsum

/-- Stationarity criterion: when $T_\delta > 0$ and $R(T_W) > 0$, the first derivative
$R(T_W) - T_\delta p(T_W)$ vanishes if and only if $\lambda(T_W) = 1 / T_\delta$. -/
theorem hasDerivAt_expectedTravelTime_eq_zero_iff {p : ℝ → ℝ} {d vw vb tw : ℝ}
    (htd : 0 < travelTimeDiff d vw vb) (hR : 0 < survivalProb p tw) :
    survivalProb p tw - travelTimeDiff d vw vb * p tw = 0 ↔
      appearanceRate p tw = (travelTimeDiff d vw vb)⁻¹ := by
  rw [appearanceRate_def, div_eq_iff hR.ne', sub_eq_zero]
  constructor
  · intro h
    calc p tw = (travelTimeDiff d vw vb)⁻¹ * (travelTimeDiff d vw vb * p tw) := by
          rw [inv_mul_cancel_left₀ htd.ne']
      _ = (travelTimeDiff d vw vb)⁻¹ * survivalProb p tw := by rw [← h]
  · intro h
    calc survivalProb p tw = travelTimeDiff d vw vb * ((travelTimeDiff d vw vb)⁻¹ *
          survivalProb p tw) := by rw [mul_inv_cancel_left₀ htd.ne']
      _ = travelTimeDiff d vw vb * p tw := by rw [← h]

/-- Second derivative of expected travel time with respect to $T_W$:
$\frac{\partial^2}{\partial T_W^2} E[T_t] = -p(T_W) - T_\delta p'(T_W)$. -/
theorem hasDerivAt_deriv_expectedTravelTime {p : ℝ → ℝ} {p' tw : ℝ}
    (hint : IntervalIntegrable p volume 0 tw) (hmeas : StronglyMeasurableAtFilter p (𝓝 tw))
    (hp' : HasDerivAt p p' tw) (d vw vb : ℝ) :
    HasDerivAt (fun t ↦ survivalProb p t - travelTimeDiff d vw vb * p t)
      (-p tw - travelTimeDiff d vw vb * p') tw := by
  have hdR := hasDerivAt_survivalProb hint hmeas hp'.continuousAt
  exact hdR.sub (hp'.const_mul (travelTimeDiff d vw vb))

/-- Derivative of the appearance rate $\lambda(t) = p(t) / R(t)$:
$\lambda'(T_W) = \frac{p'(T_W) R(T_W) + p(T_W)^2}{R(T_W)^2}$. -/
theorem hasDerivAt_appearanceRate {p : ℝ → ℝ} {p' tw : ℝ}
    (hint : IntervalIntegrable p volume 0 tw) (hmeas : StronglyMeasurableAtFilter p (𝓝 tw))
    (hp' : HasDerivAt p p' tw) (hR : survivalProb p tw ≠ 0) :
    HasDerivAt (appearanceRate p)
      ((p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) tw := by
  have hdR := hasDerivAt_survivalProb hint hmeas hp'.continuousAt
  have hd := hp'.div hdR hR
  have hval : (p' * survivalProb p tw - p tw * -p tw) / survivalProb p tw ^ 2 =
      (p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2 := by ring
  rwa [hval] at hd

/-- At a stationary point $\lambda(T_W) = 1 / T_\delta$ with $T_\delta > 0$ and $R(T_W) > 0$,
the normalized second-derivative quantity satisfies the chain of identities
$-\!\left(\frac{1}{T_\delta} + \frac{p'}{p}\right)
  = -\!\left(\frac{p}{R} + \frac{p'}{p}\right)
  = -\frac{\lambda'}{\lambda}
  = -T_\delta \lambda'$. -/
theorem appearanceRate_deriv_log_chain {p : ℝ → ℝ} {d vw vb tw p' : ℝ}
    (htd : 0 < travelTimeDiff d vw vb) (hR : 0 < survivalProb p tw)
    (hstat : appearanceRate p tw = (travelTimeDiff d vw vb)⁻¹) :
    -(1 / travelTimeDiff d vw vb + p' / p tw) =
      -(p tw / survivalProb p tw + p' / p tw) ∧
    -(p tw / survivalProb p tw + p' / p tw) =
      -(((p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) /
        appearanceRate p tw) ∧
    -(((p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) /
        appearanceRate p tw) =
      -travelTimeDiff d vw vb *
        ((p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) := by
  have hR_ne : survivalProb p tw ≠ 0 := hR.ne'
  have hp_pos : 0 < p tw := by
    rw [appearanceRate_def] at hstat
    exact (div_pos_iff_of_pos_right hR).mp (hstat ▸ inv_pos.mpr htd)
  have hp_ne : p tw ≠ 0 := hp_pos.ne'
  have h1 : (1 : ℝ) / travelTimeDiff d vw vb = p tw / survivalProb p tw := by
    rw [one_div, ← hstat, appearanceRate_def]
  have h2 : -(p tw / survivalProb p tw + p' / p tw) =
      -(((p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) /
        appearanceRate p tw) := by
    rw [appearanceRate_def]
    field_simp
    ring
  have h3 : -(((p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) /
        appearanceRate p tw) =
      -travelTimeDiff d vw vb *
        ((p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) := by
    rw [hstat, div_inv_eq_mul]
    ring
  exact ⟨by rw [h1], h2, h3⟩

/-- At a stationary point $\lambda(T_W) = 1 / T_\delta$ with $T_\delta > 0$ and $R(T_W) > 0$,
the second derivative $-p(T_W) - T_\delta p'(T_W)$ equals both
$-T_\delta p(T_W) (\lambda'(T_W) / \lambda(T_W))$ and $-T_\delta^2 p(T_W) \lambda'(T_W)$. -/
theorem secondDeriv_expectedTravelTime_eq_neg_mul_deriv_appearanceRate {p : ℝ → ℝ}
    {d vw vb tw p' : ℝ} (htd : 0 < travelTimeDiff d vw vb) (hR : 0 < survivalProb p tw)
    (hstat : appearanceRate p tw = (travelTimeDiff d vw vb)⁻¹) :
    -p tw - travelTimeDiff d vw vb * p' =
      -travelTimeDiff d vw vb * p tw *
        (((p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) /
          appearanceRate p tw) ∧
    -p tw - travelTimeDiff d vw vb * p' =
      -(travelTimeDiff d vw vb) ^ 2 * p tw *
        ((p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) := by
  have htd_ne : travelTimeDiff d vw vb ≠ 0 := htd.ne'
  have hR_ne : survivalProb p tw ≠ 0 := hR.ne'
  have hrel : p tw * travelTimeDiff d vw vb = survivalProb p tw := by
    rw [appearanceRate_def, div_eq_iff hR_ne] at hstat
    calc p tw * travelTimeDiff d vw vb
        = ((travelTimeDiff d vw vb)⁻¹ * survivalProb p tw) * travelTimeDiff d vw vb := by
          rw [hstat]
      _ = survivalProb p tw := by field_simp
  have hp_ne : p tw ≠ 0 := by
    intro hp0
    rw [hp0, zero_mul] at hrel
    exact hR_ne hrel.symm
  have h2 : -p tw - travelTimeDiff d vw vb * p' =
      -(travelTimeDiff d vw vb) ^ 2 * p tw *
        ((p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) := by
    rw [← hrel]
    field_simp
    ring
  refine ⟨?_, h2⟩
  rw [hstat, div_inv_eq_mul, h2]
  ring

/-- At a stationary point with $T_\delta > 0$ and $R(T_W) > 0$, a strictly falling appearance rate
($\lambda'(T_W) < 0$) implies a strictly positive second derivative (strict local minimum). -/
theorem secondDeriv_expectedTravelTime_pos_of_deriv_appearanceRate_neg {p : ℝ → ℝ}
    {d vw vb tw p' : ℝ} (htd : 0 < travelTimeDiff d vw vb) (hR : 0 < survivalProb p tw)
    (hstat : appearanceRate p tw = (travelTimeDiff d vw vb)⁻¹)
    (hlam' : (p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2 < 0) :
    0 < -p tw - travelTimeDiff d vw vb * p' := by
  rw [(secondDeriv_expectedTravelTime_eq_neg_mul_deriv_appearanceRate htd hR hstat).2]
  have hp_pos : 0 < p tw := by
    rw [appearanceRate_def] at hstat
    have hpos : 0 < p tw / survivalProb p tw := by
      rw [hstat]; exact inv_pos.mpr htd
    exact (div_pos_iff_of_pos_right hR).mp hpos
  have hcoeff : 0 < (travelTimeDiff d vw vb) ^ 2 * p tw := mul_pos (sq_pos_of_pos htd) hp_pos
  nlinarith

/-- At a stationary point with $T_\delta > 0$ and $R(T_W) > 0$, a strictly rising appearance rate
($\lambda'(T_W) > 0$) implies a strictly negative second derivative (strict local maximum). -/
theorem secondDeriv_expectedTravelTime_neg_of_deriv_appearanceRate_pos {p : ℝ → ℝ}
    {d vw vb tw p' : ℝ} (htd : 0 < travelTimeDiff d vw vb) (hR : 0 < survivalProb p tw)
    (hstat : appearanceRate p tw = (travelTimeDiff d vw vb)⁻¹)
    (hlam' : 0 < (p' * survivalProb p tw + p tw ^ 2) / survivalProb p tw ^ 2) :
    -p tw - travelTimeDiff d vw vb * p' < 0 := by
  rw [(secondDeriv_expectedTravelTime_eq_neg_mul_deriv_appearanceRate htd hR hstat).2]
  have hp_pos : 0 < p tw := by
    rw [appearanceRate_def] at hstat
    have hpos : 0 < p tw / survivalProb p tw := by
      rw [hstat]; exact inv_pos.mpr htd
    exact (div_pos_iff_of_pos_right hR).mp hpos
  have hcoeff : 0 < (travelTimeDiff d vw vb) ^ 2 * p tw := mul_pos (sq_pos_of_pos htd) hp_pos
  nlinarith

end Papers.arxiv_0802_3653
