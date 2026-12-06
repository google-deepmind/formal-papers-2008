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

public import Papers.arxiv_0802_3653.Basic
public import Papers.arxiv_0802_3653.IntermediateStops

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Intermediate Stops: Walk-Distance Derivative and Boundary Regimes

Distance-derivative calculus and monotonicity analysis for the intermediate-stop
walking-versus-waiting strategy with respect to the intermediate stop distance $d_1 \in [0, d]$.

## Main declarations

- `hasDerivAt_intermediateExpectedTravelTimeExpanded_dist`,
  `hasDerivAt_intermediateExpectedTravelTimeExpanded_dist_of_isArrivalDensity`,
  `hasDerivAt_intermediateExpectedTravelTime_dist`: partial derivative of $E[T_t]$ with respect
  to $d_1$: $\frac{\partial}{\partial d_1} E[T_t] = q^2 (d - d_1)[(1 - P_C)p(T_1) - p(T_1 + T_W)]$.
- `deriv_intermediateExpectedTravelTime_dist_zero_tw`,
  `intermediateExpectedTravelTimeExpanded_zero_tw_eq`,
  `intermediateExpectedTravelTimeExpanded_zero_tw_sub`,
  `intermediateExpectedTravelTimeExpanded_zero_tw_sub_eq_integral_deriv`,
  `antitoneOn_intermediateExpectedTravelTimeExpanded_zero_tw`,
  `intermediateExpectedTravelTimeExpanded_zero_tw_le_expectedTravelTimeB`,
  `intermediateExpectedTravelTimeExpanded_zero_tw_lt_expectedTravelTimeB`,
  `marginalReduction_zero_tw_le_at_zero`, `marginalReduction_zero_tw_lt_at_zero`:
  exact reduction formula, monotonicity, strict improvement over Strategy B when $P_C > 0$, and
  maximal marginal reduction at $d_1 = 0$ when $T_W = 0$.
- `deriv_intermediateExpectedTravelTime_dist_large_tw`,
  `intermediateExpectedTravelTimeExpanded_large_tw_sub`,
  `monotoneOn_intermediateExpectedTravelTimeExpanded_large_tw`,
  `expectedTravelTime_le_intermediateExpectedTravelTimeExpanded_large_tw`,
  `expectedTravelTime_lt_intermediateExpectedTravelTimeExpanded_large_tw`:
  exact loss formula and monotonicity when $T_W$ exceeds the arrival support bound, showing that
  walking to an intermediate stop to wait indefinitely is worse than waiting at the start.

## Source correspondence

Formalizes lines 261–284 (*Intermediate Stops*, distance derivative and boundary regimes) of
`main.tex` (`arXiv:0802.3653v1`):
- `\label{eq:expttd3}`: `hasDerivAt_intermediateExpectedTravelTimeExpanded_dist`,
  `hasDerivAt_intermediateExpectedTravelTimeExpanded_dist_of_isArrivalDensity`,
  `hasDerivAt_intermediateExpectedTravelTime_dist`.
- Lines 270–276 ($T_W = 0$ regime, integral quantification, strict optimality, and maximal
  marginal gain at $d_1 = 0$): `deriv_intermediateExpectedTravelTime_dist_zero_tw`,
  `deriv_intermediateExpectedTravelTime_dist_zero_tw_nonpos`,
  `deriv_intermediateExpectedTravelTime_dist_zero_tw_neg`,
  `intermediateExpectedTravelTimeExpanded_zero_tw_eq`,
  `intermediateExpectedTravelTimeExpanded_zero_tw_sub`,
  `intermediateExpectedTravelTimeExpanded_zero_tw_sub_eq_integral_deriv`,
  `antitoneOn_intermediateExpectedTravelTimeExpanded_zero_tw`,
  `intermediateExpectedTravelTimeExpanded_zero_tw_le_expectedTravelTimeB`,
  `intermediateExpectedTravelTimeExpanded_zero_tw_lt_expectedTravelTimeB`,
  `marginalReduction_zero_tw_le_at_zero`, `marginalReduction_zero_tw_lt_at_zero`.
- Lines 278–283 (large-$T_W$ regime and loss quantification):
  `deriv_intermediateExpectedTravelTime_dist_large_tw`,
  `deriv_intermediateExpectedTravelTime_dist_large_tw_nonneg`,
  `deriv_intermediateExpectedTravelTime_dist_large_tw_pos`,
  `intermediateExpectedTravelTimeExpanded_large_tw_sub`,
  `monotoneOn_intermediateExpectedTravelTimeExpanded_large_tw`,
  `expectedTravelTime_le_intermediateExpectedTravelTimeExpanded_large_tw`,
  `expectedTravelTime_lt_intermediateExpectedTravelTimeExpanded_large_tw`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_0802_3653

/-! ### Partial derivative with respect to walk distance $d_1$ (Eq. (17)) -/

private theorem hasDerivAt_intermediateExpectedTravelTimeExpanded_dist_core {p : ℝ → ℝ}
    {d d1 vw vb pc tw : ℝ}
    (hev_int1 : ∀ᶠ x in 𝓝 d1, IntervalIntegrable p volume 0 (walkTimeGain x vw vb))
    (hev_int2 : ∀ᶠ x in 𝓝 d1,
      IntervalIntegrable p volume (walkTimeGain x vw vb) (walkTimeGain x vw vb + tw))
    (hint_hi : IntervalIntegrable p volume 0 (walkTimeGain d1 vw vb + tw))
    (hmeas1 : StronglyMeasurableAtFilter p (𝓝 (walkTimeGain d1 vw vb)))
    (hcont1 : ContinuousAt p (walkTimeGain d1 vw vb))
    (hmeas2 : StronglyMeasurableAtFilter p (𝓝 (walkTimeGain d1 vw vb + tw)))
    (hcont2 : ContinuousAt p (walkTimeGain d1 vw vb + tw)) :
    HasDerivAt (fun x ↦ intermediateExpectedTravelTimeExpanded p d x vw vb pc tw)
      (timeSavingRate vw vb ^ 2 * (d - d1) *
        ((1 - pc) * p (walkTimeGain d1 vw vb) - p (walkTimeGain d1 vw vb + tw))) d1 := by
  let q := timeSavingRate vw vb
  let t1 := walkTimeGain d1 vw vb
  let g : ℝ → ℝ := fun u ↦ (d / vb + u) * p u
  have hcont_lin : Continuous (fun u : ℝ ↦ d / vb + u) := continuous_const.add continuous_id
  have hint1 : IntervalIntegrable p volume 0 t1 := hev_int1.self_of_nhds
  have hint_g1 : IntervalIntegrable g volume 0 t1 := hint1.continuousOn_mul hcont_lin.continuousOn
  have hint_g2 : IntervalIntegrable g volume 0 (t1 + tw) :=
    hint_hi.continuousOn_mul hcont_lin.continuousOn
  have hmeas_g1 : StronglyMeasurableAtFilter g (𝓝 t1) := by
    rcases hmeas1 with ⟨s, hs, hms⟩
    exact ⟨s, hs, hcont_lin.aestronglyMeasurable.mul hms⟩
  have hmeas_g2 : StronglyMeasurableAtFilter g (𝓝 (t1 + tw)) := by
    rcases hmeas2 with ⟨s, hs, hms⟩
    exact ⟨s, hs, hcont_lin.aestronglyMeasurable.mul hms⟩
  have hcont_g1 : ContinuousAt g t1 := hcont_lin.continuousAt.mul hcont1
  have hcont_g2 : ContinuousAt g (t1 + tw) := hcont_lin.continuousAt.mul hcont2
  have hd_t1 : HasDerivAt (fun x ↦ walkTimeGain x vw vb) q d1 := hasDerivAt_walkTimeGain d1 vw vb
  have hd_t1_tw : HasDerivAt (fun x ↦ walkTimeGain x vw vb + tw) q d1 := hd_t1.add_const tw
  have hd_int1 : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..walkTimeGain x vw vb, g τ) (g t1 * q) d1 := by
    have hd := (intervalIntegral.integral_hasDerivAt_right hint_g1 hmeas_g1 hcont_g1).comp d1 hd_t1
    convert hd using 1
    rfl
  have hd_int2 : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..walkTimeGain x vw vb, p τ) (p t1 * q) d1 := by
    have hd := (intervalIntegral.integral_hasDerivAt_right hint1 hmeas1 hcont1).comp d1 hd_t1
    convert hd using 1
    rfl
  have hd_int3_hi : HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..(walkTimeGain x vw vb + tw), g u)
      (g (t1 + tw) * q) d1 := by
    have hd :=
      (intervalIntegral.integral_hasDerivAt_right hint_g2 hmeas_g2 hcont_g2).comp d1 hd_t1_tw
    convert hd using 1
    rfl
  have hd_int3 : HasDerivAt
      (fun x ↦ ∫ u in walkTimeGain x vw vb..(walkTimeGain x vw vb + tw), g u)
      (g (t1 + tw) * q - g t1 * q) d1 := by
    refine (hd_int3_hi.sub hd_int1).congr_of_eventuallyEq ?_
    filter_upwards [hev_int1, hev_int2] with x hx1 hx2
    have hg1 : IntervalIntegrable g volume 0 (walkTimeGain x vw vb) :=
      hx1.continuousOn_mul hcont_lin.continuousOn
    have hg2 : IntervalIntegrable g volume (walkTimeGain x vw vb) (walkTimeGain x vw vb + tw) :=
      hx2.continuousOn_mul hcont_lin.continuousOn
    have hadd := intervalIntegral.integral_add_adjacent_intervals hg1 hg2
    dsimp only [Pi.sub_apply]
    linarith
  have hd_surv : HasDerivAt (fun x ↦ survivalProb p (walkTimeGain x vw vb + tw))
      (-p (t1 + tw) * q) d1 := by
    have hd :=
      ((intervalIntegral.integral_hasDerivAt_right hint_hi hmeas2 hcont2).const_sub 1).comp d1
        hd_t1_tw
    convert hd using 1
    rfl
  have hd_sum := (((hd_int1.const_mul pc).add (hd_int2.const_mul ((1 - pc) * (d / vw)))).add
    hd_int3).add (hd_surv.mul_const (d / vw + tw))
  have hd_congr : HasDerivAt (fun x ↦ intermediateExpectedTravelTimeExpanded p d x vw vb pc tw)
      (pc * (g t1 * q) + (1 - pc) * (d / vw) * (p t1 * q) +
        (g (t1 + tw) * q - g t1 * q) + -p (t1 + tw) * q * (d / vw + tw)) d1 := by
    refine hd_sum.congr_of_eventuallyEq ?_
    filter_upwards [hev_int1, hev_int2] with x hx1 hx2
    simp only [Pi.add_apply]
    rw [intermediateExpectedTravelTimeExpanded_eq_shifted d x vw vb pc tw hx1 hx2]
    have hcomm : (∫ τ in (0 : ℝ)..walkTimeGain x vw vb, (τ + d / vb) * p τ) =
        ∫ τ in (0 : ℝ)..walkTimeGain x vw vb, g τ :=
      intervalIntegral.integral_congr fun τ _ ↦ by dsimp [g]; ring
    rw [hcomm]
  have hval : pc * (g t1 * q) + (1 - pc) * (d / vw) * (p t1 * q) +
      (g (t1 + tw) * q - g t1 * q) + -p (t1 + tw) * q * (d / vw + tw) =
      q ^ 2 * (d - d1) * ((1 - pc) * p t1 - p (t1 + tw)) := by
    dsimp [g, q, t1]
    rw [walkTimeGain_def, timeSavingRate_def]
    ring
  rwa [hval] at hd_congr

/-- Partial derivative of `intermediateExpectedTravelTimeExpanded` with respect to $d_1$ for any
continuous density $p$:
$\frac{\partial}{\partial d_1} E[T_t] = q^2 (d - d_1) [(1 - P_C) p(T_1) - p(T_1 + T_W)]$. -/
theorem hasDerivAt_intermediateExpectedTravelTimeExpanded_dist {p : ℝ → ℝ} (hp : Continuous p)
    (d d1 vw vb pc tw : ℝ) :
    HasDerivAt (fun x ↦ intermediateExpectedTravelTimeExpanded p d x vw vb pc tw)
      (timeSavingRate vw vb ^ 2 * (d - d1) *
        ((1 - pc) * p (walkTimeGain d1 vw vb) - p (walkTimeGain d1 vw vb + tw))) d1 :=
  hasDerivAt_intermediateExpectedTravelTimeExpanded_dist_core
    (Eventually.of_forall fun x ↦ hp.intervalIntegrable 0 (walkTimeGain x vw vb))
    (Eventually.of_forall fun x ↦
      hp.intervalIntegrable (walkTimeGain x vw vb) (walkTimeGain x vw vb + tw))
    (hp.intervalIntegrable 0 (walkTimeGain d1 vw vb + tw))
    (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt
    (hp.stronglyMeasurableAtFilter _ _) hp.continuousAt

/-- Partial derivative of `intermediateExpectedTravelTimeExpanded` with respect to $d_1$ for any
arrival density `IsArrivalDensity p` at an interior point where $T_1 > 0$, $T_1 + T_W > 0$, and $p$
is continuous at $T_1$ and $T_1 + T_W$. -/
theorem hasDerivAt_intermediateExpectedTravelTimeExpanded_dist_of_isArrivalDensity {p : ℝ → ℝ}
    (hp : IsArrivalDensity p) {d d1 vw vb pc tw : ℝ}
    (ht1 : 0 < walkTimeGain d1 vw vb) (ht12 : 0 < walkTimeGain d1 vw vb + tw)
    (hmeas1 : StronglyMeasurableAtFilter p (𝓝 (walkTimeGain d1 vw vb)))
    (hcont1 : ContinuousAt p (walkTimeGain d1 vw vb))
    (hmeas2 : StronglyMeasurableAtFilter p (𝓝 (walkTimeGain d1 vw vb + tw)))
    (hcont2 : ContinuousAt p (walkTimeGain d1 vw vb + tw)) :
    HasDerivAt (fun x ↦ intermediateExpectedTravelTimeExpanded p d x vw vb pc tw)
      (timeSavingRate vw vb ^ 2 * (d - d1) *
        ((1 - pc) * p (walkTimeGain d1 vw vb) - p (walkTimeGain d1 vw vb + tw))) d1 := by
  have hcont_walk : Continuous (fun x ↦ walkTimeGain x vw vb) := by
    have heq : (fun x ↦ walkTimeGain x vw vb) = fun x ↦ x * timeSavingRate vw vb := by
      ext x; exact walkTimeGain_eq_mul_timeSavingRate x vw vb
    rw [heq]
    exact continuous_id.mul continuous_const
  have hev1 : ∀ᶠ x in 𝓝 d1, 0 < walkTimeGain x vw vb :=
    hcont_walk.continuousAt.eventually (Ioi_mem_nhds ht1)
  have hev2 : ∀ᶠ x in 𝓝 d1, 0 < walkTimeGain x vw vb + tw :=
    (hcont_walk.add continuous_const).continuousAt.eventually (Ioi_mem_nhds ht12)
  have hev_int1 : ∀ᶠ x in 𝓝 d1, IntervalIntegrable p volume 0 (walkTimeGain x vw vb) := by
    filter_upwards [hev1] with x hx
    exact hp.intervalIntegrable le_rfl hx.le
  have hev_int2 : ∀ᶠ x in 𝓝 d1,
      IntervalIntegrable p volume (walkTimeGain x vw vb) (walkTimeGain x vw vb + tw) := by
    filter_upwards [hev1, hev2] with x hx1 hx2
    exact hp.intervalIntegrable hx1.le hx2.le
  exact hasDerivAt_intermediateExpectedTravelTimeExpanded_dist_core hev_int1 hev_int2
    (hp.intervalIntegrable le_rfl ht12.le) hmeas1 hcont1 hmeas2 hcont2

/-- Partial derivative of `intermediateExpectedTravelTime` with respect to $d_1$ whenever
$\Pr(M) \ne 0$ and $\Pr(\bar{M}) \ne 0$ at $d_1$:
$\frac{\partial}{\partial d_1} E[T_t] = q^2 (d - d_1) [(1 - P_C) p(T_1) - p(T_1 + T_W)]$. -/
theorem hasDerivAt_intermediateExpectedTravelTime_dist {p : ℝ → ℝ} (hp : Continuous p)
    {d d1 vw vb pc tw : ℝ} (hpm : missBusProb p d1 vw vb ≠ 0)
    (hpbar : notMissBusProb p d1 vw vb ≠ 0) :
    HasDerivAt (fun x ↦ intermediateExpectedTravelTime p d x vw vb pc tw)
      (timeSavingRate vw vb ^ 2 * (d - d1) *
        ((1 - pc) * p (walkTimeGain d1 vw vb) - p (walkTimeGain d1 vw vb + tw))) d1 := by
  have hcont_pm : Continuous (fun x ↦ missBusProb p x vw vb) := by
    have hprim : Continuous (fun t ↦ ∫ τ in (0 : ℝ)..t, p τ) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hp.intervalIntegrable a b) 0
    have hwalk : Continuous (fun x ↦ walkTimeGain x vw vb) :=
      (continuous_id.div_const vw).sub (continuous_id.div_const vb)
    exact hprim.comp hwalk
  have hcont_pbar : Continuous (fun x ↦ notMissBusProb p x vw vb) :=
    continuous_const.sub hcont_pm
  have hev_pm : ∀ᶠ x in 𝓝 d1, missBusProb p x vw vb ≠ 0 :=
    hcont_pm.continuousAt.eventually_ne hpm
  have hev_pbar : ∀ᶠ x in 𝓝 d1, notMissBusProb p x vw vb ≠ 0 :=
    hcont_pbar.continuousAt.eventually_ne hpbar
  refine (hasDerivAt_intermediateExpectedTravelTimeExpanded_dist hp d d1 vw vb pc tw)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hev_pm, hev_pbar] with x hx_pm hx_pbar
  exact intermediateExpectedTravelTime_eq_expanded hx_pm hx_pbar

/-! ### Immediate departure ($T_W = 0$): integral reduction, monotonicity, and marginal gain -/

/-- At $T_W = 0$, the $d_1$-derivative simplifies to $-q^2 (d - d_1) P_C p(T_1)$. -/
theorem deriv_intermediateExpectedTravelTime_dist_zero_tw (p : ℝ → ℝ) (d d1 vw vb pc : ℝ) :
    timeSavingRate vw vb ^ 2 * (d - d1) *
      ((1 - pc) * p (walkTimeGain d1 vw vb) - p (walkTimeGain d1 vw vb + 0)) =
      -(timeSavingRate vw vb ^ 2 * (d - d1) * pc * p (walkTimeGain d1 vw vb)) := by
  simp only [add_zero]
  ring

/-- At $T_W = 0$, the $d_1$-derivative is nonpositive whenever $d_1 \le d$, $P_C \ge 0$, and
$p(T_1) \ge 0$. -/
theorem deriv_intermediateExpectedTravelTime_dist_zero_tw_nonpos {p : ℝ → ℝ}
    {d d1 vw vb pc : ℝ} (hd1 : d1 ≤ d) (hpc : 0 ≤ pc) (hp : 0 ≤ p (walkTimeGain d1 vw vb)) :
    timeSavingRate vw vb ^ 2 * (d - d1) *
      ((1 - pc) * p (walkTimeGain d1 vw vb) - p (walkTimeGain d1 vw vb + 0)) ≤ 0 := by
  rw [deriv_intermediateExpectedTravelTime_dist_zero_tw, neg_nonpos]
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hd1)) hpc) hp

/-- At $T_W = 0$, the $d_1$-derivative is strictly negative whenever $d_1 < d$, $0 < v_w < v_b$,
$P_C > 0$, and $p(T_1) > 0$. -/
theorem deriv_intermediateExpectedTravelTime_dist_zero_tw_neg {p : ℝ → ℝ}
    {d d1 vw vb pc : ℝ} (hd1 : d1 < d) (hvw : 0 < vw) (hvb : vw < vb)
    (hpc : 0 < pc) (hp : 0 < p (walkTimeGain d1 vw vb)) :
    timeSavingRate vw vb ^ 2 * (d - d1) *
      ((1 - pc) * p (walkTimeGain d1 vw vb) - p (walkTimeGain d1 vw vb + 0)) < 0 := by
  rw [deriv_intermediateExpectedTravelTime_dist_zero_tw, neg_lt_zero]
  have hq : 0 < timeSavingRate vw vb ^ 2 := sq_pos_of_pos (timeSavingRate_pos hvw hvb)
  exact mul_pos (mul_pos (mul_pos hq (sub_pos.mpr hd1)) hpc) hp

/-- Exact integral formula at $T_W = 0$ for any integrable arrival density:
$E(d_1, 0) = d/v_w - P_C \int_0^{T_1} (T_\delta - \tau) p(\tau)\,\mathrm{d}\tau$. -/
theorem intermediateExpectedTravelTimeExpanded_zero_tw_eq {p : ℝ → ℝ} {d d1 vw vb pc : ℝ}
    (hint : IntervalIntegrable p volume 0 (walkTimeGain d1 vw vb)) :
    intermediateExpectedTravelTimeExpanded p d d1 vw vb pc 0 =
      expectedTravelTimeB d vw -
        pc * ∫ τ in (0 : ℝ)..walkTimeGain d1 vw vb, (travelTimeDiff d vw vb - τ) * p τ := by
  set t1 := walkTimeGain d1 vw vb
  have htp_int : IntervalIntegrable (fun τ ↦ τ * p τ) volume 0 t1 :=
    hint.continuousOn_mul continuous_id.continuousOn
  have hfun1 : (fun τ ↦ (τ + d / vb) * p τ) = fun τ ↦ τ * p τ + (d / vb) * p τ := by
    ext τ; ring
  have hfun2 : (fun τ ↦ (travelTimeDiff d vw vb - τ) * p τ) =
      fun τ ↦ travelTimeDiff d vw vb * p τ - τ * p τ := by
    ext τ; ring
  rw [intermediateExpectedTravelTimeExpanded_def, expectedTravelTimeB_def, notMissBusProb_def,
    missBusProb_def]
  simp only [intervalIntegral.integral_same, sub_zero, add_zero]
  rw [hfun1, hfun2, intervalIntegral.integral_add htp_int (hint.const_mul (d / vb)),
    intervalIntegral.integral_sub (hint.const_mul (travelTimeDiff d vw vb)) htp_int,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, travelTimeDiff_def]
  ring

/-- Difference between two intermediate stops at $T_W = 0$:
$E(d_2, 0) - E(d_1, 0) = -P_C \int_{T_1(d_1)}^{T_1(d_2)}
(T_\delta - \tau) p(\tau)\,\mathrm{d}\tau$. -/
theorem intermediateExpectedTravelTimeExpanded_zero_tw_sub {p : ℝ → ℝ}
    {d d1 d2 vw vb pc : ℝ}
    (hint1 : IntervalIntegrable p volume 0 (walkTimeGain d1 vw vb))
    (hint2 : IntervalIntegrable p volume 0 (walkTimeGain d2 vw vb))
    (hint12 : IntervalIntegrable p volume (walkTimeGain d1 vw vb) (walkTimeGain d2 vw vb)) :
    intermediateExpectedTravelTimeExpanded p d d2 vw vb pc 0 -
        intermediateExpectedTravelTimeExpanded p d d1 vw vb pc 0 =
      -(pc * ∫ τ in walkTimeGain d1 vw vb..walkTimeGain d2 vw vb,
        (travelTimeDiff d vw vb - τ) * p τ) := by
  rw [intermediateExpectedTravelTimeExpanded_zero_tw_eq hint2,
    intermediateExpectedTravelTimeExpanded_zero_tw_eq hint1]
  have hlin : Continuous (fun τ : ℝ ↦ travelTimeDiff d vw vb - τ) :=
    continuous_const.sub continuous_id
  have h1 : IntervalIntegrable (fun τ ↦ (travelTimeDiff d vw vb - τ) * p τ) volume 0
      (walkTimeGain d1 vw vb) := hint1.continuousOn_mul hlin.continuousOn
  have h2 : IntervalIntegrable (fun τ ↦ (travelTimeDiff d vw vb - τ) * p τ) volume
      (walkTimeGain d1 vw vb) (walkTimeGain d2 vw vb) := hint12.continuousOn_mul hlin.continuousOn
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [← hadd]
  ring

/-- Quantifying the reduction at $T_W = 0$ by integrating the $d_1$-derivative (Eq. `(17)`):
$\int_{d_1}^{d_2} \frac{\partial E}{\partial x}(x, 0)\,\mathrm{d}x = E(d_2, 0) - E(d_1, 0)$. -/
theorem intermediateExpectedTravelTimeExpanded_zero_tw_sub_eq_integral_deriv {p : ℝ → ℝ}
    (hp : Continuous p) (d d1 d2 vw vb pc : ℝ) :
    ∫ x in d1..d2,
        -(timeSavingRate vw vb ^ 2 * (d - x) * pc * p (walkTimeGain x vw vb)) =
      intermediateExpectedTravelTimeExpanded p d d2 vw vb pc 0 -
        intermediateExpectedTravelTimeExpanded p d d1 vw vb pc 0 := by
  have hderiv : ∀ x ∈ Set.uIcc d1 d2,
      HasDerivAt (fun y ↦ intermediateExpectedTravelTimeExpanded p d y vw vb pc 0)
        (-(timeSavingRate vw vb ^ 2 * (d - x) * pc * p (walkTimeGain x vw vb))) x := by
    intro x _
    have hd := hasDerivAt_intermediateExpectedTravelTimeExpanded_dist hp d x vw vb pc 0
    rwa [deriv_intermediateExpectedTravelTime_dist_zero_tw] at hd
  have hcont_f : Continuous (fun x : ℝ ↦
      -(timeSavingRate vw vb ^ 2 * (d - x) * pc * p (walkTimeGain x vw vb))) := by
    have hw : Continuous (fun x ↦ walkTimeGain x vw vb) :=
      (continuous_id.div_const vw).sub (continuous_id.div_const vb)
    exact ((((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const).mul
      (hp.comp hw))).neg
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_f.intervalIntegrable d1 d2)

/-- At $T_W = 0$, the expected travel time is antitone in $d_1 \in [0, d]$ for every nonnegative
locally interval-integrable arrival density $p$, $0 < v_w < v_b$, and $P_C \ge 0$. -/
theorem antitoneOn_intermediateExpectedTravelTimeExpanded_zero_tw {p : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ p t) (hint : ∀ t, 0 ≤ t → IntervalIntegrable p volume 0 t)
    {d vw vb pc : ℝ} (hvw : 0 < vw) (hvb : vw < vb) (hpc : 0 ≤ pc) :
    AntitoneOn (fun x ↦ intermediateExpectedTravelTimeExpanded p d x vw vb pc 0)
      (Set.Icc 0 d) := by
  intro d1 hd1 d2 hd2 hd12
  have ht1 : 0 ≤ walkTimeGain d1 vw vb := walkTimeGain_nonneg hd1.1 hvw hvb
  have ht2 : 0 ≤ walkTimeGain d2 vw vb := walkTimeGain_nonneg hd2.1 hvw hvb
  have ht12 : walkTimeGain d1 vw vb ≤ walkTimeGain d2 vw vb := by
    rw [walkTimeGain_eq_mul_timeSavingRate, walkTimeGain_eq_mul_timeSavingRate]
    exact mul_le_mul_of_nonneg_right hd12 (timeSavingRate_nonneg hvw hvb.le)
  have hint12 : IntervalIntegrable p volume (walkTimeGain d1 vw vb) (walkTimeGain d2 vw vb) := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le ht12]
    have h2 := hint _ ht2
    rw [intervalIntegrable_iff, Set.uIoc_of_le ht2] at h2
    exact h2.mono_set (Set.Ioc_subset_Ioc_left ht1)
  have hsub := intermediateExpectedTravelTimeExpanded_zero_tw_sub (d := d) (pc := pc)
    (hint _ ht1) (hint _ ht2) hint12
  have hnonneg : 0 ≤ ∫ τ in walkTimeGain d1 vw vb..walkTimeGain d2 vw vb,
      (travelTimeDiff d vw vb - τ) * p τ := by
    refine intervalIntegral.integral_nonneg ht12 fun τ hτ ↦ ?_
    have hle_td : τ ≤ travelTimeDiff d vw vb := by
      refine hτ.2.trans ?_
      rw [walkTimeGain_eq_mul_timeSavingRate, travelTimeDiff_eq_mul_timeSavingRate]
      exact mul_le_mul_of_nonneg_right hd2.2 (timeSavingRate_nonneg hvw hvb.le)
    exact mul_nonneg (sub_nonneg.mpr hle_td) (hnn τ (ht1.trans hτ.1))
  have hprod : 0 ≤ pc * ∫ τ in walkTimeGain d1 vw vb..walkTimeGain d2 vw vb,
      (travelTimeDiff d vw vb - τ) * p τ := mul_nonneg hpc hnonneg
  linarith

/-- Walking to any intermediate stop $d_1 \in [0, d]$ with $T_W = 0$ yields an expected travel
time no greater than Strategy B ($d / v_w$). -/
theorem intermediateExpectedTravelTimeExpanded_zero_tw_le_expectedTravelTimeB {p : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ p t) (hint : ∀ t, 0 ≤ t → IntervalIntegrable p volume 0 t)
    {d d1 vw vb pc : ℝ} (hd1_nonneg : 0 ≤ d1) (hd1_le : d1 ≤ d) (hvw : 0 < vw) (hvb : vw < vb)
    (hpc : 0 ≤ pc) :
    intermediateExpectedTravelTimeExpanded p d d1 vw vb pc 0 ≤ expectedTravelTimeB d vw := by
  have hanti := antitoneOn_intermediateExpectedTravelTimeExpanded_zero_tw (d := d) (vw := vw)
    (vb := vb) (pc := pc) hnn hint hvw hvb hpc
  have hle := hanti ⟨le_rfl, hd1_nonneg.trans hd1_le⟩ ⟨hd1_nonneg, hd1_le⟩ hd1_nonneg
  simpa using hle

private lemma integral_travelTimeDiff_sub_mul_pos {p : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ p t) (hint : ∀ t, 0 ≤ t → IntervalIntegrable p volume 0 t)
    {a b t0 : ℝ} (hab : a ≤ b) (ha : 0 < a) (ht0 : t0 ∈ Set.Ioo 0 a)
    (hcont : ContinuousAt p t0) (hp_pos : 0 < p t0) :
    0 < ∫ τ in (0 : ℝ)..a, (b - τ) * p τ := by
  have hint_a := hint a ha.le
  let f : ℝ → ℝ := fun τ ↦ (b - τ) * p τ
  have hcont_f : ContinuousAt f t0 := (continuousAt_const.sub continuousAt_id).mul hcont
  have hf_pos : 0 < f t0 := mul_pos (sub_pos.mpr (ht0.2.trans_le hab)) hp_pos
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont_f (f t0 / 2) (half_pos hf_pos)
  let δ : ℝ := min (r / 2) (min (t0 / 2) ((a - t0) / 2))
  have hδ_pos : 0 < δ := by
    have ht01 : 0 < t0 / 2 := half_pos ht0.1
    have ht02 : 0 < (a - t0) / 2 := half_pos (sub_pos.mpr ht0.2)
    have hr2 : 0 < r / 2 := half_pos hr
    exact lt_min hr2 (lt_min ht01 ht02)
  have hδ_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδ_t0 : δ ≤ t0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_at0 : δ ≤ (a - t0) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let u := t0 - δ
  let v := t0 + δ
  have huv : u < v := by linarith
  have hu0 : 0 ≤ u := by linarith [ht0.1]
  have hv_le : v ≤ a := by linarith [sub_pos.mpr ht0.2]
  have hint_full : IntervalIntegrable f volume 0 a :=
    hint_a.continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have hmono_uv : u ∈ Set.uIcc 0 a := by
    rw [Set.uIcc_of_le ha.le]; exact ⟨hu0, huv.le.trans hv_le⟩
  have hmono_vv : v ∈ Set.uIcc 0 a := by
    rw [Set.uIcc_of_le ha.le]; exact ⟨hu0.trans huv.le, hv_le⟩
  have hint_0u := hint_full.mono_set (Set.uIcc_subset_uIcc_left hmono_uv)
  have hint_uv := hint_full.mono_set (Set.uIcc_subset_uIcc hmono_uv hmono_vv)
  have hint_vt := hint_full.mono_set (Set.uIcc_subset_uIcc_right hmono_vv)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_0u (hint_uv.trans hint_vt)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_uv hint_vt
  have hpos_uv : 0 < ∫ τ in u..v, f τ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint_uv (fun τ hτ ↦ ?_) huv
    have hdist : dist τ t0 < r := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hfdist : dist (f τ) (f t0) < f t0 / 2 := hball hdist
    rw [Real.dist_eq, abs_lt] at hfdist
    linarith
  have hnn_0u : 0 ≤ ∫ τ in (0 : ℝ)..u, f τ := by
    refine intervalIntegral.integral_nonneg hu0 fun τ hτ ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr (hτ.2.trans (huv.le.trans (hv_le.trans hab))))
      (hnn τ hτ.1)
  have hnn_vt : 0 ≤ ∫ τ in v..a, f τ := by
    refine intervalIntegral.integral_nonneg hv_le fun τ hτ ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr (hτ.2.trans hab)) (hnn τ ((hu0.trans huv.le).trans hτ.1))
  linarith

/-- Whenever $P_C > 0$, $0 < d_1 \le d$, $0 < v_w < v_b$, and $p$ is positive and continuous at
some point $t_0 \in (0, T_1)$, walking to the intermediate stop with $T_W = 0$ strictly beats
Strategy B. -/
theorem intermediateExpectedTravelTimeExpanded_zero_tw_lt_expectedTravelTimeB {p : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ p t) (hint : ∀ t, 0 ≤ t → IntervalIntegrable p volume 0 t)
    {d d1 vw vb pc t0 : ℝ} (hd1_le : d1 ≤ d) (hvw : 0 < vw) (hvb : vw < vb)
    (hpc : 0 < pc) (ht0 : t0 ∈ Set.Ioo 0 (walkTimeGain d1 vw vb)) (hcont : ContinuousAt p t0)
    (hp_pos : 0 < p t0) :
    intermediateExpectedTravelTimeExpanded p d d1 vw vb pc 0 < expectedTravelTimeB d vw := by
  have ht1_pos : 0 < walkTimeGain d1 vw vb := ht0.1.trans ht0.2
  have ht1_le : walkTimeGain d1 vw vb ≤ travelTimeDiff d vw vb := by
    rw [walkTimeGain_eq_mul_timeSavingRate, travelTimeDiff_eq_mul_timeSavingRate]
    exact mul_le_mul_of_nonneg_right hd1_le (timeSavingRate_nonneg hvw hvb.le)
  rw [intermediateExpectedTravelTimeExpanded_zero_tw_eq (hint (walkTimeGain d1 vw vb) ht1_pos.le)]
  have hpos := integral_travelTimeDiff_sub_mul_pos hnn hint ht1_le ht1_pos ht0 hcont hp_pos
  linarith [mul_pos hpc hpos]

/-- Marginal reduction rate $|{\partial E}/{\partial d_1}|$ at $T_W = 0$ is maximized at the start
of the journey ($d_1 = 0$) due to the factor $(d - d_1)$, for equal arrival-density magnitude. -/
theorem marginalReduction_zero_tw_le_at_zero {q d d1 pc dens : ℝ} (hd1 : 0 ≤ d1) (hpc : 0 ≤ pc)
    (hdens : 0 ≤ dens) :
    q ^ 2 * (d - d1) * pc * dens ≤ q ^ 2 * (d - 0) * pc * dens := by
  have hsub : d - d1 ≤ d - 0 := by linarith
  have hcoeff : 0 ≤ q ^ 2 * pc * dens := mul_nonneg (mul_nonneg (sq_nonneg q) hpc) hdens
  calc q ^ 2 * (d - d1) * pc * dens
      = (q ^ 2 * pc * dens) * (d - d1) := by ring
    _ ≤ (q ^ 2 * pc * dens) * (d - 0) := mul_le_mul_of_nonneg_left hsub hcoeff
    _ = q ^ 2 * (d - 0) * pc * dens := by ring

/-- Strict form of `marginalReduction_zero_tw_le_at_zero`: for $d_1 > 0$, $q > 0$, $P_C > 0$, and
positive density magnitude, the marginal reduction is strictly larger at $d_1 = 0$. -/
theorem marginalReduction_zero_tw_lt_at_zero {q d d1 pc dens : ℝ} (hd1 : 0 < d1) (hq : 0 < q)
    (hpc : 0 < pc) (hdens : 0 < dens) :
    q ^ 2 * (d - d1) * pc * dens < q ^ 2 * (d - 0) * pc * dens := by
  have hsub : d - d1 < d - 0 := by linarith
  have hcoeff : 0 < q ^ 2 * pc * dens := mul_pos (mul_pos (sq_pos_of_pos hq) hpc) hdens
  calc q ^ 2 * (d - d1) * pc * dens
      = (q ^ 2 * pc * dens) * (d - d1) := by ring
    _ < (q ^ 2 * pc * dens) * (d - 0) := mul_lt_mul_of_pos_left hsub hcoeff
    _ = q ^ 2 * (d - 0) * pc * dens := by ring

/-! ### Large-$T_W$ regime: loss quantification and monotonicity -/

/-- When $T_W$ is large enough that $p(T_1 + T_W) = 0$, the $d_1$-derivative simplifies to
$q^2 (d - d_1)(1 - P_C) p(T_1)$. -/
theorem deriv_intermediateExpectedTravelTime_dist_large_tw {p : ℝ → ℝ}
    {d d1 vw vb pc tw : ℝ} (hp_zero : p (walkTimeGain d1 vw vb + tw) = 0) :
    timeSavingRate vw vb ^ 2 * (d - d1) *
      ((1 - pc) * p (walkTimeGain d1 vw vb) - p (walkTimeGain d1 vw vb + tw)) =
      timeSavingRate vw vb ^ 2 * (d - d1) * (1 - pc) * p (walkTimeGain d1 vw vb) := by
  rw [hp_zero]
  ring

/-- When $p(T_1 + T_W) = 0$, the $d_1$-derivative is nonnegative whenever $d_1 \le d$, $P_C \le 1$,
and $p(T_1) \ge 0$. -/
theorem deriv_intermediateExpectedTravelTime_dist_large_tw_nonneg {p : ℝ → ℝ}
    {d d1 vw vb pc tw : ℝ} (hp_zero : p (walkTimeGain d1 vw vb + tw) = 0)
    (hd1 : d1 ≤ d) (hpc : pc ≤ 1) (hp : 0 ≤ p (walkTimeGain d1 vw vb)) :
    0 ≤ timeSavingRate vw vb ^ 2 * (d - d1) *
      ((1 - pc) * p (walkTimeGain d1 vw vb) - p (walkTimeGain d1 vw vb + tw)) := by
  rw [deriv_intermediateExpectedTravelTime_dist_large_tw hp_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hd1)) (sub_nonneg.mpr hpc))
    hp

/-- When $p(T_1 + T_W) = 0$, the $d_1$-derivative is strictly positive whenever $d_1 < d$,
$0 < v_w < v_b$, $P_C < 1$, and $p(T_1) > 0$. -/
theorem deriv_intermediateExpectedTravelTime_dist_large_tw_pos {p : ℝ → ℝ}
    {d d1 vw vb pc tw : ℝ} (hp_zero : p (walkTimeGain d1 vw vb + tw) = 0)
    (hd1 : d1 < d) (hvw : 0 < vw) (hvb : vw < vb)
    (hpc : pc < 1) (hp : 0 < p (walkTimeGain d1 vw vb)) :
    0 < timeSavingRate vw vb ^ 2 * (d - d1) *
      ((1 - pc) * p (walkTimeGain d1 vw vb) - p (walkTimeGain d1 vw vb + tw)) := by
  rw [deriv_intermediateExpectedTravelTime_dist_large_tw hp_zero]
  have hq : 0 < timeSavingRate vw vb ^ 2 := sq_pos_of_pos (timeSavingRate_pos hvw hvb)
  exact mul_pos (mul_pos (mul_pos hq (sub_pos.mpr hd1)) (sub_pos.mpr hpc)) hp

private lemma intervalIntegrable_sub_of_nonneg {p : ℝ → ℝ}
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable p volume 0 t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable p volume a b := by
  have hb : 0 ≤ b := ha.trans hab
  rw [intervalIntegrable_iff, Set.uIoc_of_le hab]
  have h := hint b hb
  rw [intervalIntegrable_iff, Set.uIoc_of_le hb] at h
  exact h.mono_set (Set.Ioc_subset_Ioc_left ha)

/-- Exact loss formula in the large-$T_W$ regime ($p = 0$ on $[T, \infty)$ with $T \ge 0$ and
$T_W \ge T$):
$E(d_2, T_W) - E(d_1, T_W) = (1 - P_C)\int_{T_1(d_1)}^{T_1(d_2)}
(T_\delta - \tau) p(\tau)\,\mathrm{d}\tau$. -/
theorem intermediateExpectedTravelTimeExpanded_large_tw_sub {p : ℝ → ℝ}
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable p volume 0 t) {T : ℝ} (hT : 0 ≤ T)
    (hp_supp : ∀ t, T ≤ t → p t = 0) {d d1 d2 vw vb pc tw : ℝ}
    (hd1 : 0 ≤ d1) (hd12 : d1 ≤ d2) (hvw : 0 < vw) (hvb : vw < vb) (htw : T ≤ tw) :
    intermediateExpectedTravelTimeExpanded p d d2 vw vb pc tw -
        intermediateExpectedTravelTimeExpanded p d d1 vw vb pc tw =
      (1 - pc) * ∫ τ in walkTimeGain d1 vw vb..walkTimeGain d2 vw vb,
        (travelTimeDiff d vw vb - τ) * p τ := by
  set t1 := walkTimeGain d1 vw vb
  set t2 := walkTimeGain d2 vw vb
  have htw0 : 0 ≤ tw := hT.trans htw
  have hd2 : 0 ≤ d2 := hd1.trans hd12
  have ht1 : 0 ≤ t1 := walkTimeGain_nonneg hd1 hvw hvb
  have ht2 : 0 ≤ t2 := walkTimeGain_nonneg hd2 hvw hvb
  have ht12 : t1 ≤ t2 := by
    rw [show t1 = d1 * timeSavingRate vw vb from walkTimeGain_eq_mul_timeSavingRate d1 vw vb,
      show t2 = d2 * timeSavingRate vw vb from walkTimeGain_eq_mul_timeSavingRate d2 vw vb]
    exact mul_le_mul_of_nonneg_right hd12 (timeSavingRate_nonneg hvw hvb.le)
  have hint0_1 := hint t1 ht1
  have hint0_2 := hint t2 ht2
  have hint_12 : IntervalIntegrable p volume t1 t2 := intervalIntegrable_sub_of_nonneg hint ht1 ht12
  have hint_1w : IntervalIntegrable p volume t1 (t1 + tw) :=
    intervalIntegrable_sub_of_nonneg hint ht1 (by linarith)
  have hint_2w : IntervalIntegrable p volume t2 (t2 + tw) :=
    intervalIntegrable_sub_of_nonneg hint ht2 (by linarith)
  have hsh1 := intermediateExpectedTravelTimeExpanded_eq_shifted (p := p) d d1 vw vb pc tw
    hint0_1 hint_1w
  have hsh2 := intermediateExpectedTravelTimeExpanded_eq_shifted (p := p) d d2 vw vb pc tw
    hint0_2 hint_2w
  have hp_hi_zero : ∫ u in (t1 + tw)..(t2 + tw), p u = 0 := by
    rw [intervalIntegral.integral_congr fun u hu ↦ ?_]
    · exact intervalIntegral.integral_zero
    · rw [Set.uIcc_of_le (by linarith)] at hu
      exact hp_supp u (by linarith [hu.1, ht1, htw])
  have hgp_hi_zero : ∫ u in (t1 + tw)..(t2 + tw), (d / vb + u) * p u = 0 := by
    rw [intervalIntegral.integral_congr fun u hu ↦ ?_]
    · exact intervalIntegral.integral_zero
    · rw [Set.uIcc_of_le (by linarith)] at hu
      simp [hp_supp u (by linarith [hu.1, ht1, htw])]
  have hint_tw_hi : IntervalIntegrable p volume (t1 + tw) (t2 + tw) :=
    intervalIntegrable_sub_of_nonneg hint (by linarith) (by linarith)
  have hsurv_eq : survivalProb p (t2 + tw) = survivalProb p (t1 + tw) := by
    have h0_1w := hint0_1.trans hint_1w
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0_1w hint_tw_hi
    rw [hp_hi_zero, add_zero] at hadd
    rw [survivalProb_def, survivalProb_def, hadd]
  have hg12_eq :
      (∫ u in t2..(t2 + tw), (d / vb + u) * p u) - (∫ u in t1..(t1 + tw), (d / vb + u) * p u) =
        -(∫ u in t1..t2, (d / vb + u) * p u) := by
    let g : ℝ → ℝ := fun u ↦ (d / vb + u) * p u
    have hg_12 : IntervalIntegrable g volume t1 t2 :=
      hint_12.continuousOn_mul (continuous_const.add continuous_id).continuousOn
    have hg_1w : IntervalIntegrable g volume t1 (t1 + tw) :=
      hint_1w.continuousOn_mul (continuous_const.add continuous_id).continuousOn
    have hg_2w : IntervalIntegrable g volume t2 (t2 + tw) :=
      hint_2w.continuousOn_mul (continuous_const.add continuous_id).continuousOn
    have hg_hi : IntervalIntegrable g volume (t1 + tw) (t2 + tw) :=
      hint_tw_hi.continuousOn_mul (continuous_const.add continuous_id).continuousOn
    have hA := intervalIntegral.integral_add_adjacent_intervals hg_12 hg_2w
    have hB := intervalIntegral.integral_add_adjacent_intervals hg_1w hg_hi
    rw [hgp_hi_zero, add_zero] at hB
    change (∫ u in t2..(t2 + tw), g u) - (∫ u in t1..(t1 + tw), g u) = -(∫ u in t1..t2, g u)
    linarith
  have hp_sub : (∫ τ in (0 : ℝ)..t2, p τ) - (∫ τ in (0 : ℝ)..t1, p τ) = ∫ τ in t1..t2, p τ := by
    have h := intervalIntegral.integral_add_adjacent_intervals hint0_1 hint_12
    linarith
  have hgp_sub : (∫ τ in (0 : ℝ)..t2, (τ + d / vb) * p τ) -
      (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * p τ) = ∫ τ in t1..t2, (d / vb + τ) * p τ := by
    have hfun : (fun τ ↦ (τ + d / vb) * p τ) = fun τ ↦ (d / vb + τ) * p τ := by
      ext τ; ring
    have hg01 : IntervalIntegrable (fun τ ↦ (d / vb + τ) * p τ) volume 0 t1 :=
      hint0_1.continuousOn_mul (continuous_const.add continuous_id).continuousOn
    have hg12 : IntervalIntegrable (fun τ ↦ (d / vb + τ) * p τ) volume t1 t2 :=
      hint_12.continuousOn_mul (continuous_const.add continuous_id).continuousOn
    have h := intervalIntegral.integral_add_adjacent_intervals hg01 hg12
    rw [hfun]
    linarith
  have htp_12 : IntervalIntegrable (fun τ ↦ τ * p τ) volume t1 t2 :=
    hint_12.continuousOn_mul continuous_id.continuousOn
  have hsplit_main : ∫ τ in t1..t2, (d / vb + τ) * p τ =
      (d / vb) * (∫ τ in t1..t2, p τ) + ∫ τ in t1..t2, τ * p τ := by
    have hfun : (fun τ ↦ (d / vb + τ) * p τ) = fun τ ↦ (d / vb) * p τ + τ * p τ := by
      ext τ; ring
    rw [hfun, intervalIntegral.integral_add (hint_12.const_mul (d / vb)) htp_12,
      intervalIntegral.integral_const_mul]
  have htarget : ∫ τ in t1..t2, (travelTimeDiff d vw vb - τ) * p τ =
      travelTimeDiff d vw vb * (∫ τ in t1..t2, p τ) - ∫ τ in t1..t2, τ * p τ := by
    have hfun : (fun τ ↦ (travelTimeDiff d vw vb - τ) * p τ) =
        fun τ ↦ travelTimeDiff d vw vb * p τ - τ * p τ := by
      ext τ; ring
    rw [hfun, intervalIntegral.integral_sub (hint_12.const_mul (travelTimeDiff d vw vb)) htp_12,
      intervalIntegral.integral_const_mul]
  rw [hsh1, hsh2]
  change (pc * (∫ τ in (0 : ℝ)..t2, (τ + d / vb) * p τ) +
      (1 - pc) * (d / vw) * (∫ τ in (0 : ℝ)..t2, p τ) +
      (∫ u in t2..(t2 + tw), (d / vb + u) * p u) + survivalProb p (t2 + tw) * (d / vw + tw)) -
    (pc * (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * p τ) +
      (1 - pc) * (d / vw) * (∫ τ in (0 : ℝ)..t1, p τ) +
      (∫ u in t1..(t1 + tw), (d / vb + u) * p u) + survivalProb p (t1 + tw) * (d / vw + tw)) = _
  rw [hsurv_eq, htarget, travelTimeDiff_def]
  have halg : (pc * (∫ τ in (0 : ℝ)..t2, (τ + d / vb) * p τ) +
        (1 - pc) * (d / vw) * (∫ τ in (0 : ℝ)..t2, p τ) +
        (∫ u in t2..(t2 + tw), (d / vb + u) * p u) +
        survivalProb p (t1 + tw) * (d / vw + tw)) -
      (pc * (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * p τ) +
        (1 - pc) * (d / vw) * (∫ τ in (0 : ℝ)..t1, p τ) +
        (∫ u in t1..(t1 + tw), (d / vb + u) * p u) +
        survivalProb p (t1 + tw) * (d / vw + tw)) =
      pc * ((∫ τ in (0 : ℝ)..t2, (τ + d / vb) * p τ) -
          (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * p τ)) +
        (1 - pc) * (d / vw) * ((∫ τ in (0 : ℝ)..t2, p τ) - (∫ τ in (0 : ℝ)..t1, p τ)) +
        ((∫ u in t2..(t2 + tw), (d / vb + u) * p u) -
          (∫ u in t1..(t1 + tw), (d / vb + u) * p u)) := by ring
  rw [halg, hgp_sub, hp_sub, hg12_eq, hsplit_main]
  ring

/-- When $p$ vanishes on $[T, \infty)$ ($T \ge 0$) and $T_W \ge T$, the expected travel time is
monotone in $d_1 \in [0, d]$ whenever $0 < v_w < v_b$, $P_C \le 1$, and $p$ is nonnegative and
locally interval-integrable on $[0, \infty)$. -/
theorem monotoneOn_intermediateExpectedTravelTimeExpanded_large_tw {p : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ p t) (hint : ∀ t, 0 ≤ t → IntervalIntegrable p volume 0 t)
    {T : ℝ} (hT : 0 ≤ T) (hp_supp : ∀ t, T ≤ t → p t = 0) {d vw vb pc tw : ℝ}
    (hvw : 0 < vw) (hvb : vw < vb) (hpc : pc ≤ 1) (htw : T ≤ tw) :
    MonotoneOn (fun x ↦ intermediateExpectedTravelTimeExpanded p d x vw vb pc tw)
      (Set.Icc 0 d) := by
  intro d1 hd1 d2 hd2 hd12
  have hsub := intermediateExpectedTravelTimeExpanded_large_tw_sub hint hT hp_supp
    (d := d) (pc := pc) (tw := tw) hd1.1 hd12 hvw hvb htw
  have ht1 : 0 ≤ walkTimeGain d1 vw vb := walkTimeGain_nonneg hd1.1 hvw hvb
  have ht12 : walkTimeGain d1 vw vb ≤ walkTimeGain d2 vw vb := by
    rw [walkTimeGain_eq_mul_timeSavingRate, walkTimeGain_eq_mul_timeSavingRate]
    exact mul_le_mul_of_nonneg_right hd12 (timeSavingRate_nonneg hvw hvb.le)
  have hnonneg : 0 ≤ ∫ τ in walkTimeGain d1 vw vb..walkTimeGain d2 vw vb,
      (travelTimeDiff d vw vb - τ) * p τ := by
    refine intervalIntegral.integral_nonneg ht12 fun τ hτ ↦ ?_
    have hle_td : τ ≤ travelTimeDiff d vw vb := by
      refine hτ.2.trans ?_
      rw [walkTimeGain_eq_mul_timeSavingRate, travelTimeDiff_eq_mul_timeSavingRate]
      exact mul_le_mul_of_nonneg_right hd2.2 (timeSavingRate_nonneg hvw hvb.le)
    exact mul_nonneg (sub_nonneg.mpr hle_td) (hnn τ (ht1.trans hτ.1))
  have hprod : 0 ≤ (1 - pc) * ∫ τ in walkTimeGain d1 vw vb..walkTimeGain d2 vw vb,
      (travelTimeDiff d vw vb - τ) * p τ := mul_nonneg (sub_nonneg.mpr hpc) hnonneg
  linarith

/-- Walking to an intermediate stop $d_1 \in [0, d]$ only to wait at least $T$ (where $p = 0$ on
$[T, \infty)$ with $T \ge 0$) yields an expected travel time no better than waiting $T_W$ at the
starting point. -/
theorem expectedTravelTime_le_intermediateExpectedTravelTimeExpanded_large_tw {p : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ p t) (hint : ∀ t, 0 ≤ t → IntervalIntegrable p volume 0 t)
    {T : ℝ} (hT : 0 ≤ T) (hp_supp : ∀ t, T ≤ t → p t = 0) {d d1 vw vb pc tw : ℝ}
    (hd1_nonneg : 0 ≤ d1) (hd1_le : d1 ≤ d) (hvw : 0 < vw) (hvb : vw < vb)
    (hpc : pc ≤ 1) (htw : T ≤ tw) :
    expectedTravelTime p d vw vb tw ≤
      intermediateExpectedTravelTimeExpanded p d d1 vw vb pc tw := by
  have hmono := monotoneOn_intermediateExpectedTravelTimeExpanded_large_tw (d := d) (vw := vw)
    (vb := vb) (pc := pc) (tw := tw) hnn hint hT hp_supp hvw hvb hpc htw
  have hle := hmono ⟨le_rfl, hd1_nonneg.trans hd1_le⟩ ⟨hd1_nonneg, hd1_le⟩ hd1_nonneg
  simpa using hle

/-- Strict version of `expectedTravelTime_le_intermediateExpectedTravelTimeExpanded_large_tw` when
$P_C < 1$, $0 < d_1 \le d$, and $p$ is positive and continuous at some point $t_0 \in (0, T_1)$. -/
theorem expectedTravelTime_lt_intermediateExpectedTravelTimeExpanded_large_tw {p : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ p t) (hint : ∀ t, 0 ≤ t → IntervalIntegrable p volume 0 t)
    {T : ℝ} (hT : 0 ≤ T) (hp_supp : ∀ t, T ≤ t → p t = 0) {d d1 vw vb pc tw t0 : ℝ}
    (hd1_le : d1 ≤ d) (hvw : 0 < vw) (hvb : vw < vb)
    (hpc : pc < 1) (htw : T ≤ tw) (ht0 : t0 ∈ Set.Ioo 0 (walkTimeGain d1 vw vb))
    (hcont : ContinuousAt p t0) (hp_pos : 0 < p t0) :
    expectedTravelTime p d vw vb tw <
      intermediateExpectedTravelTimeExpanded p d d1 vw vb pc tw := by
  have ht1_pos : 0 < walkTimeGain d1 vw vb := ht0.1.trans ht0.2
  have hd1_pos : 0 < d1 := by
    rw [walkTimeGain_eq_mul_timeSavingRate] at ht1_pos
    exact pos_of_mul_pos_left ht1_pos (timeSavingRate_nonneg hvw hvb.le)
  have hsub := intermediateExpectedTravelTimeExpanded_large_tw_sub hint hT hp_supp
    (d := d) (pc := pc) (tw := tw) le_rfl hd1_pos.le hvw hvb htw
  rw [walkTimeGain_zero, intermediateExpectedTravelTimeExpanded_zero_dist] at hsub
  have ht1_le : walkTimeGain d1 vw vb ≤ travelTimeDiff d vw vb := by
    rw [walkTimeGain_eq_mul_timeSavingRate, travelTimeDiff_eq_mul_timeSavingRate]
    exact mul_le_mul_of_nonneg_right hd1_le (timeSavingRate_nonneg hvw hvb.le)
  have hpos := integral_travelTimeDiff_sub_mul_pos hnn hint ht1_le ht1_pos ht0 hcont hp_pos
  linarith [mul_pos (sub_pos.mpr hpc) hpos]

end Papers.arxiv_0802_3653
