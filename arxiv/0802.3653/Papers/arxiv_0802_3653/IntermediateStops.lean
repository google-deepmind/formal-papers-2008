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

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Intermediate Stops: Conditional Expectations and Wait-Time Calculus

Formalization of the intermediate-stop extension of the walking-versus-waiting problem with
continuous bus arrival density $p(t)$. The traveller walks a distance $d_1$ to an intermediate
bus stop and then waits up to a threshold $T_W$ before walking the remaining distance $d - d_1$,
catching a bus en route with probability $P_C$ if one passes while walking the initial segment.

## Main declarations

- `walkTimeGain`, `remainingTravelTimeDiff`, `reEvaluate_intermediate_stop_decision_iff`,
  `missBusProb`, `notMissBusProb`: walk time gain $T_1 = d_1 / v_w - d_1 / v_b$, remaining
  travel-time difference $T_{\delta 1} = (d - d_1)(1 / v_w - 1 / v_b)$, decision-threshold
  invariance under re-evaluation at $d_1$, en-route bus-pass probability
  $\Pr(M) = \int_0^{T_1} p(\tau)\,\mathrm{d}\tau$, and complementary probability
  $\Pr(\bar{M}) = 1 - \Pr(M) = R(T_1)$.
- `condExpectedTravelTimeNotMiss`, `condExpectedTravelTimeMiss`,
  `intermediateExpectedTravelTime`, `intermediateExpectedTravelTimeExpanded`: conditional
  expected travel times $E[T_t \mid \bar{M}]$ and $E[T_t \mid M]$, overall expected travel
  time $E[T_t] = \Pr(M) E[T_t \mid M] + \Pr(\bar{M}) E[T_t \mid \bar{M}]$, its denominator-free
  expanded representation, and reduction to `expectedTravelTime` at $d_1 = 0$.
- `hasDerivAt_intermediateExpectedTravelTime_tw`,
  `hasDerivAt_deriv_intermediateExpectedTravelTime_tw`: first and second partial derivatives of
  $E[T_t]$ with respect to the waiting threshold $T_W$.

## Source correspondence

Formalizes lines 195–260 (*Intermediate Stops*, conditional expectations and $T_W$-derivatives)
of `main.tex` (`arXiv:0802.3653v1`):
- Lines 197–202 (re-evaluating Strategies A and B at $d_1$):
  `reEvaluate_intermediate_stop_decision_iff`, `reEvaluate_intermediate_stop_decision_lt_iff`.
- `\label{eq:prm}`: `walkTimeGain`, `missBusProb`, `notMissBusProb`,
  `notMissBusProb_eq_survivalProb`.
- `\label{eq:expttintbm}`: `condExpectedTravelTimeNotMiss`.
- `\label{eq:expttintm}`: `condExpectedTravelTimeMiss`.
- `\label{eq:expttint}`: `intermediateExpectedTravelTime`,
  `intermediateExpectedTravelTime_eq_expanded`, `intermediateExpectedTravelTime_zero_dist`.
- `\label{eq:expttd1}`: `hasDerivAt_intermediateExpectedTravelTime_tw`.
- `\label{eq:expttdd1}`: `hasDerivAt_deriv_intermediateExpectedTravelTime_tw`.
- `\label{eq:tdd}`: `remainingTravelTimeDiff`, `remainingTravelTimeDiff_eq_sub`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_0802_3653

/-! ### Intermediate-stop parameters and en-route bus probabilities -/

/-- Walk time gain $T_1 = d_1 / v_w - d_1 / v_b$ accumulated while walking distance $d_1$ to an
intermediate stop instead of riding the bus. -/
noncomputable def walkTimeGain (d1 vw vb : ℝ) : ℝ := d1 / vw - d1 / vb

/-- Definitional expansion of `walkTimeGain`. -/
theorem walkTimeGain_def (d1 vw vb : ℝ) : walkTimeGain d1 vw vb = d1 / vw - d1 / vb := rfl

/-- The walk time gain factors as $T_1 = d_1 \cdot q$. -/
theorem walkTimeGain_eq_mul_timeSavingRate (d1 vw vb : ℝ) :
    walkTimeGain d1 vw vb = d1 * timeSavingRate vw vb := by
  rw [walkTimeGain_def, timeSavingRate_def]
  ring

/-- At $d_1 = 0$, the walk time gain $T_1$ vanishes. -/
@[simp]
theorem walkTimeGain_zero (vw vb : ℝ) : walkTimeGain 0 vw vb = 0 := by
  simp [walkTimeGain_def]

/-- When $d_1 \ge 0$ and $0 < v_w < v_b$, the walk time gain $T_1$ is nonnegative. -/
theorem walkTimeGain_nonneg {d1 vw vb : ℝ} (hd1 : 0 ≤ d1) (hvw : 0 < vw) (hvb : vw < vb) :
    0 ≤ walkTimeGain d1 vw vb := by
  rw [walkTimeGain_eq_mul_timeSavingRate]
  exact mul_nonneg hd1 (timeSavingRate_nonneg hvw hvb.le)

/-- Derivative of `walkTimeGain · vw vb` with respect to $d_1$ equals $q = 1/v_w - 1/v_b$. -/
theorem hasDerivAt_walkTimeGain (d1 vw vb : ℝ) :
    HasDerivAt (fun x ↦ walkTimeGain x vw vb) (timeSavingRate vw vb) d1 := by
  have hd : HasDerivAt (fun x : ℝ ↦ x * timeSavingRate vw vb) (1 * timeSavingRate vw vb) d1 :=
    (hasDerivAt_id d1).mul_const (timeSavingRate vw vb)
  rw [one_mul] at hd
  exact hd.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ walkTimeGain_eq_mul_timeSavingRate x vw vb)

/-- Remaining travel-time difference $T_{\delta 1} = (d - d_1)(1/v_w - 1/v_b)$ between walking
and riding the bus from the intermediate stop at distance $d_1$ to the destination at $d$. -/
noncomputable def remainingTravelTimeDiff (d d1 vw vb : ℝ) : ℝ :=
  (d - d1) * (1 / vw - 1 / vb)

/-- Definitional expansion of `remainingTravelTimeDiff`. -/
theorem remainingTravelTimeDiff_def (d d1 vw vb : ℝ) :
    remainingTravelTimeDiff d d1 vw vb = (d - d1) * (1 / vw - 1 / vb) := rfl

/-- The remaining travel-time difference equals $(d - d_1) \cdot q$. -/
theorem remainingTravelTimeDiff_eq_mul_timeSavingRate (d d1 vw vb : ℝ) :
    remainingTravelTimeDiff d d1 vw vb = (d - d1) * timeSavingRate vw vb := rfl

/-- Decomposition $T_{\delta 1} = T_\delta - T_1$. -/
theorem remainingTravelTimeDiff_eq_sub (d d1 vw vb : ℝ) :
    remainingTravelTimeDiff d d1 vw vb = travelTimeDiff d vw vb - walkTimeGain d1 vw vb := by
  rw [remainingTravelTimeDiff_def, travelTimeDiff_def, walkTimeGain_def]
  ring

/-- At $d_1 = 0$, $T_{\delta 1}$ reduces to $T_\delta$. -/
@[simp]
theorem remainingTravelTimeDiff_zero (d vw vb : ℝ) :
    remainingTravelTimeDiff d 0 vw vb = travelTimeDiff d vw vb := by
  simp [remainingTravelTimeDiff_eq_sub]

/-- Re-evaluating the choice between Strategies A and B at an intermediate stop at distance $d_1$
(where the remaining travel-time difference is $T_{\delta 1}$ and the expected waiting time has
decreased by $T_1$) yields the exact same decision threshold as at the starting stop. -/
theorem reEvaluate_intermediate_stop_decision_iff (expectedWait d d1 vw vb : ℝ) :
    expectedWait - walkTimeGain d1 vw vb ≤ remainingTravelTimeDiff d d1 vw vb ↔
      expectedWait ≤ travelTimeDiff d vw vb := by
  rw [remainingTravelTimeDiff_eq_sub]
  constructor <;> intro h <;> linarith

/-- Strict version of the intermediate-stop decision-threshold invariance between Strategies A
and B. -/
theorem reEvaluate_intermediate_stop_decision_lt_iff (expectedWait d d1 vw vb : ℝ) :
    expectedWait - walkTimeGain d1 vw vb < remainingTravelTimeDiff d d1 vw vb ↔
      expectedWait < travelTimeDiff d vw vb := by
  rw [remainingTravelTimeDiff_eq_sub]
  constructor <;> intro h <;> linarith

/-- Probability $\Pr(M) = \int_0^{T_1} p(\tau)\,\mathrm{d}\tau$ that a bus passes en route while
the traveller walks distance $d_1$ to the intermediate stop. -/
noncomputable def missBusProb (p : ℝ → ℝ) (d1 vw vb : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..walkTimeGain d1 vw vb, p τ

/-- Definitional expansion of `missBusProb`. -/
theorem missBusProb_def (p : ℝ → ℝ) (d1 vw vb : ℝ) :
    missBusProb p d1 vw vb = ∫ τ in (0 : ℝ)..walkTimeGain d1 vw vb, p τ := rfl

/-- At $d_1 = 0$, the en-route bus-pass probability $\Pr(M)$ is zero. -/
@[simp]
theorem missBusProb_zero (p : ℝ → ℝ) (vw vb : ℝ) : missBusProb p 0 vw vb = 0 := by
  simp [missBusProb_def]

/-- Complementary probability $\Pr(\bar{M}) = 1 - \Pr(M)$ that no bus passes en route before the
traveller reaches the intermediate stop. -/
noncomputable def notMissBusProb (p : ℝ → ℝ) (d1 vw vb : ℝ) : ℝ :=
  1 - missBusProb p d1 vw vb

/-- Definitional expansion of `notMissBusProb`. -/
theorem notMissBusProb_def (p : ℝ → ℝ) (d1 vw vb : ℝ) :
    notMissBusProb p d1 vw vb = 1 - missBusProb p d1 vw vb := rfl

/-- Identification $\Pr(\bar{M}) = R(T_1)$. -/
theorem notMissBusProb_eq_survivalProb (p : ℝ → ℝ) (d1 vw vb : ℝ) :
    notMissBusProb p d1 vw vb = survivalProb p (walkTimeGain d1 vw vb) := rfl

/-- At $d_1 = 0$, the complementary probability $\Pr(\bar{M})$ equals $1$. -/
@[simp]
theorem notMissBusProb_zero (p : ℝ → ℝ) (vw vb : ℝ) : notMissBusProb p 0 vw vb = 1 := by
  simp [notMissBusProb_def]

/-! ### Conditional and overall expected travel times -/

/-- Expected overall travel time $E[T_t \mid \bar{M}]$ conditional on no bus passing while the
traveller walks distance $d_1$ to the intermediate stop, followed by waiting up to $T_W$. -/
noncomputable def condExpectedTravelTimeNotMiss (p : ℝ → ℝ) (d d1 vw vb tw : ℝ) : ℝ :=
  let t1 := walkTimeGain d1 vw vb
  let pbar := notMissBusProb p d1 vw vb
  d1 / vw + (∫ τ in (0 : ℝ)..tw, ((d - d1) / vb + τ) * (p (τ + t1) / pbar)) +
    (1 - ∫ τ in (0 : ℝ)..tw, p (τ + t1) / pbar) * ((d - d1) / vw + tw)

/-- Definitional expansion of `condExpectedTravelTimeNotMiss`. -/
theorem condExpectedTravelTimeNotMiss_def (p : ℝ → ℝ) (d d1 vw vb tw : ℝ) :
    condExpectedTravelTimeNotMiss p d d1 vw vb tw =
      d1 / vw +
        (∫ τ in (0 : ℝ)..tw, ((d - d1) / vb + τ) * (p (τ + walkTimeGain d1 vw vb) /
          notMissBusProb p d1 vw vb)) +
        (1 - ∫ τ in (0 : ℝ)..tw, p (τ + walkTimeGain d1 vw vb) /
          notMissBusProb p d1 vw vb) * ((d - d1) / vw + tw) :=
  rfl

/-- Expected overall travel time $E[T_t \mid M]$ conditional on a bus passing while the
traveller walks distance $d_1$, with catch probability $P_C$. -/
noncomputable def condExpectedTravelTimeMiss (p : ℝ → ℝ) (d d1 vw vb pc : ℝ) : ℝ :=
  let t1 := walkTimeGain d1 vw vb
  let pm := missBusProb p d1 vw vb
  pc * (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * (p τ / pm)) + (1 - pc) * (d / vw)

/-- Definitional expansion of `condExpectedTravelTimeMiss`. -/
theorem condExpectedTravelTimeMiss_def (p : ℝ → ℝ) (d d1 vw vb pc : ℝ) :
    condExpectedTravelTimeMiss p d d1 vw vb pc =
      pc * (∫ τ in (0 : ℝ)..walkTimeGain d1 vw vb,
        (τ + d / vb) * (p τ / missBusProb p d1 vw vb)) + (1 - pc) * (d / vw) :=
  rfl

/-- Overall expected travel time $E[T_t] = \Pr(M) E[T_t \mid M] + \Pr(\bar{M}) E[T_t \mid \bar{M}]$
for walking distance $d_1$ to an intermediate stop and waiting up to $T_W$. -/
noncomputable def intermediateExpectedTravelTime (p : ℝ → ℝ) (d d1 vw vb pc tw : ℝ) : ℝ :=
  missBusProb p d1 vw vb * condExpectedTravelTimeMiss p d d1 vw vb pc +
    notMissBusProb p d1 vw vb * condExpectedTravelTimeNotMiss p d d1 vw vb tw

/-- Definitional expansion of `intermediateExpectedTravelTime`. -/
theorem intermediateExpectedTravelTime_def (p : ℝ → ℝ) (d d1 vw vb pc tw : ℝ) :
    intermediateExpectedTravelTime p d d1 vw vb pc tw =
      missBusProb p d1 vw vb * condExpectedTravelTimeMiss p d d1 vw vb pc +
        notMissBusProb p d1 vw vb * condExpectedTravelTimeNotMiss p d d1 vw vb tw :=
  rfl

/-- Denominator-free expanded form of `intermediateExpectedTravelTime`, obtained by clearing the
conditional denominators $\Pr(M)$ and $\Pr(\bar{M})$. -/
noncomputable def intermediateExpectedTravelTimeExpanded (p : ℝ → ℝ)
    (d d1 vw vb pc tw : ℝ) : ℝ :=
  let t1 := walkTimeGain d1 vw vb
  let pm := missBusProb p d1 vw vb
  let pbar := notMissBusProb p d1 vw vb
  pc * (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * p τ) + (1 - pc) * (d / vw) * pm +
    (pbar * (d1 / vw) + (∫ τ in (0 : ℝ)..tw, ((d - d1) / vb + τ) * p (τ + t1)) +
      (pbar - ∫ τ in (0 : ℝ)..tw, p (τ + t1)) * ((d - d1) / vw + tw))

/-- Definitional expansion of `intermediateExpectedTravelTimeExpanded`. -/
theorem intermediateExpectedTravelTimeExpanded_def (p : ℝ → ℝ) (d d1 vw vb pc tw : ℝ) :
    intermediateExpectedTravelTimeExpanded p d d1 vw vb pc tw =
      pc * (∫ τ in (0 : ℝ)..walkTimeGain d1 vw vb, (τ + d / vb) * p τ) +
        (1 - pc) * (d / vw) * missBusProb p d1 vw vb +
        (notMissBusProb p d1 vw vb * (d1 / vw) +
          (∫ τ in (0 : ℝ)..tw, ((d - d1) / vb + τ) * p (τ + walkTimeGain d1 vw vb)) +
          (notMissBusProb p d1 vw vb -
            ∫ τ in (0 : ℝ)..tw, p (τ + walkTimeGain d1 vw vb)) * ((d - d1) / vw + tw)) :=
  rfl

private theorem notMissBusProb_mul_condExpectedTravelTimeNotMiss {p : ℝ → ℝ}
    {d d1 vw vb tw : ℝ} (hpbar : notMissBusProb p d1 vw vb ≠ 0) :
    notMissBusProb p d1 vw vb * condExpectedTravelTimeNotMiss p d d1 vw vb tw =
      notMissBusProb p d1 vw vb * (d1 / vw) +
        (∫ τ in (0 : ℝ)..tw, ((d - d1) / vb + τ) * p (τ + walkTimeGain d1 vw vb)) +
        (notMissBusProb p d1 vw vb -
          ∫ τ in (0 : ℝ)..tw, p (τ + walkTimeGain d1 vw vb)) * ((d - d1) / vw + tw) := by
  let t1 := walkTimeGain d1 vw vb
  let pbar := notMissBusProb p d1 vw vb
  have h1 : (∫ τ in (0 : ℝ)..tw, ((d - d1) / vb + τ) * (p (τ + t1) / pbar)) =
      (∫ τ in (0 : ℝ)..tw, ((d - d1) / vb + τ) * p (τ + t1)) / pbar := by
    have hfun : (fun τ ↦ ((d - d1) / vb + τ) * (p (τ + t1) / pbar)) =
        fun τ ↦ (((d - d1) / vb + τ) * p (τ + t1)) / pbar := by
      ext τ; ring
    rw [hfun, intervalIntegral.integral_div]
  have h2 : (∫ τ in (0 : ℝ)..tw, p (τ + t1) / pbar) =
      (∫ τ in (0 : ℝ)..tw, p (τ + t1)) / pbar :=
    intervalIntegral.integral_div pbar (fun τ ↦ p (τ + t1))
  rw [condExpectedTravelTimeNotMiss_def]
  change pbar * (d1 / vw + (∫ τ in (0 : ℝ)..tw, ((d - d1) / vb + τ) * (p (τ + t1) / pbar)) +
    (1 - ∫ τ in (0 : ℝ)..tw, p (τ + t1) / pbar) * ((d - d1) / vw + tw)) = _
  rw [h1, h2]
  dsimp [pbar] at hpbar ⊢
  field_simp
  dsimp [t1]
  ring

/-- Whenever $\Pr(M) \ne 0$ and $\Pr(\bar{M}) \ne 0$, `intermediateExpectedTravelTime` equals
its denominator-free expanded form `intermediateExpectedTravelTimeExpanded`. -/
theorem intermediateExpectedTravelTime_eq_expanded {p : ℝ → ℝ} {d d1 vw vb pc tw : ℝ}
    (hpm : missBusProb p d1 vw vb ≠ 0) (hpbar : notMissBusProb p d1 vw vb ≠ 0) :
    intermediateExpectedTravelTime p d d1 vw vb pc tw =
      intermediateExpectedTravelTimeExpanded p d d1 vw vb pc tw := by
  let t1 := walkTimeGain d1 vw vb
  let pm := missBusProb p d1 vw vb
  have h0 : (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * (p τ / pm)) =
      (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * p τ) / pm := by
    have hfun : (fun τ ↦ (τ + d / vb) * (p τ / pm)) = fun τ ↦ ((τ + d / vb) * p τ) / pm := by
      ext τ; ring
    rw [hfun, intervalIntegral.integral_div]
  rw [intermediateExpectedTravelTime_def, intermediateExpectedTravelTimeExpanded_def,
    notMissBusProb_mul_condExpectedTravelTimeNotMiss hpbar, condExpectedTravelTimeMiss_def]
  change pm * (pc * (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * (p τ / pm)) + (1 - pc) * (d / vw)) + _ = _
  rw [h0]
  have hmiss : pm * (pc * ((∫ τ in (0 : ℝ)..t1, (τ + d / vb) * p τ) / pm) + (1 - pc) * (d / vw)) =
      pc * (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * p τ) + (1 - pc) * (d / vw) * pm := by
    dsimp [pm] at hpm ⊢
    field_simp
  rw [hmiss]

/-- At $d_1 = 0$ (no walk to an intermediate stop), `intermediateExpectedTravelTime` reduces to
the single-stop expected travel time `expectedTravelTime`. -/
@[simp]
theorem intermediateExpectedTravelTime_zero_dist (p : ℝ → ℝ) (d vw vb pc tw : ℝ) :
    intermediateExpectedTravelTime p d 0 vw vb pc tw = expectedTravelTime p d vw vb tw := by
  rw [intermediateExpectedTravelTime_def, missBusProb_zero, notMissBusProb_zero,
    condExpectedTravelTimeNotMiss_def, expectedTravelTime_def]
  simp

/-- At $d_1 = 0$, `intermediateExpectedTravelTimeExpanded` reduces to `expectedTravelTime`. -/
@[simp]
theorem intermediateExpectedTravelTimeExpanded_zero_dist (p : ℝ → ℝ) (d vw vb pc tw : ℝ) :
    intermediateExpectedTravelTimeExpanded p d 0 vw vb pc tw =
      expectedTravelTime p d vw vb tw := by
  rw [intermediateExpectedTravelTimeExpanded_def, missBusProb_zero, notMissBusProb_zero,
    expectedTravelTime_def]
  simp

/-- Rewrites `intermediateExpectedTravelTimeExpanded` by shifting the waiting integrals by $T_1$,
exposing the explicit dependence on $T_1 = d_1 q$ and $T_1 + T_W$. -/
theorem intermediateExpectedTravelTimeExpanded_eq_shifted {p : ℝ → ℝ} (d d1 vw vb pc tw : ℝ)
    (hint0 : IntervalIntegrable p volume 0 (walkTimeGain d1 vw vb))
    (hint1 : IntervalIntegrable p volume (walkTimeGain d1 vw vb) (walkTimeGain d1 vw vb + tw)) :
    intermediateExpectedTravelTimeExpanded p d d1 vw vb pc tw =
      pc * (∫ τ in (0 : ℝ)..walkTimeGain d1 vw vb, (τ + d / vb) * p τ) +
        (1 - pc) * (d / vw) * (∫ τ in (0 : ℝ)..walkTimeGain d1 vw vb, p τ) +
        (∫ u in walkTimeGain d1 vw vb..(walkTimeGain d1 vw vb + tw), (d / vb + u) * p u) +
        survivalProb p (walkTimeGain d1 vw vb + tw) * (d / vw + tw) := by
  let t1 := walkTimeGain d1 vw vb
  have hshift1 : (∫ τ in (0 : ℝ)..tw, p (τ + t1)) = ∫ u in t1..(t1 + tw), p u := by
    simp [intervalIntegral.integral_comp_add_right, add_comm tw t1]
  have hshift2 : (∫ τ in (0 : ℝ)..tw, ((d - d1) / vb + τ) * p (τ + t1)) =
      (∫ u in t1..(t1 + tw), (d / vb + u) * p u) -
        (d1 / vw) * (∫ u in t1..(t1 + tw), p u) := by
    have hfun : (fun τ ↦ ((d - d1) / vb + τ) * p (τ + t1)) =
        fun τ ↦ (d / vb + (τ + t1)) * p (τ + t1) - (d1 / vw) * p (τ + t1) := by
      ext τ
      dsimp [t1, walkTimeGain]
      ring
    have hi_a : IntervalIntegrable (fun τ ↦ (d / vb + (τ + t1)) * p (τ + t1)) volume 0 tw := by
      have hi_u : IntervalIntegrable (fun u ↦ (d / vb + u) * p u) volume t1 (t1 + tw) :=
        hint1.continuousOn_mul (continuous_const.add continuous_id).continuousOn
      convert hi_u.comp_add_right t1 using 1 <;> ring
    have hi_b : IntervalIntegrable (fun τ ↦ (d1 / vw) * p (τ + t1)) volume 0 tw := by
      have hcomp : IntervalIntegrable (fun τ ↦ p (τ + t1)) volume 0 tw := by
        convert hint1.comp_add_right t1 using 1 <;> ring
      exact hcomp.const_mul (d1 / vw)
    rw [hfun, intervalIntegral.integral_sub hi_a hi_b, intervalIntegral.integral_const_mul, hshift1]
    rw [intervalIntegral.integral_comp_add_right (fun u ↦ (d / vb + u) * p u) t1,
      zero_add, add_comm tw t1]
  have hsurv : notMissBusProb p d1 vw vb - ∫ τ in (0 : ℝ)..tw, p (τ + t1) =
      survivalProb p (t1 + tw) := by
    rw [hshift1, notMissBusProb_def, missBusProb_def, survivalProb_def]
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint0 hint1
    linarith
  rw [intermediateExpectedTravelTimeExpanded_def]
  change pc * (∫ τ in (0 : ℝ)..t1, (τ + d / vb) * p τ) +
    (1 - pc) * (d / vw) * (∫ τ in (0 : ℝ)..t1, p τ) +
    (notMissBusProb p d1 vw vb * (d1 / vw) +
      (∫ τ in (0 : ℝ)..tw, ((d - d1) / vb + τ) * p (τ + t1)) +
      (notMissBusProb p d1 vw vb - ∫ τ in (0 : ℝ)..tw, p (τ + t1)) *
        ((d - d1) / vw + tw)) = _
  rw [hshift2, hsurv]
  have hpbar_eq : notMissBusProb p d1 vw vb =
      survivalProb p (t1 + tw) + ∫ u in t1..(t1 + tw), p u := by
    rw [notMissBusProb_def, missBusProb_def, survivalProb_def]
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint0 hint1
    linarith
  rw [hpbar_eq]
  ring

/-! ### Partial derivatives with respect to wait threshold $T_W$ -/

/-- First partial derivative of intermediate-stop expected travel time with respect to wait
threshold $T_W$:
$\frac{\partial}{\partial T_W} E[T_t] = R(T_W + T_1) - T_{\delta 1} p(T_W + T_1)$. -/
theorem hasDerivAt_intermediateExpectedTravelTime_tw {p : ℝ → ℝ} {d d1 vw vb pc tw : ℝ}
    (hpbar : notMissBusProb p d1 vw vb ≠ 0)
    (hint0 : IntervalIntegrable p volume 0 (walkTimeGain d1 vw vb))
    (hint : IntervalIntegrable (fun τ ↦ p (τ + walkTimeGain d1 vw vb)) volume 0 tw)
    (hmeas : StronglyMeasurableAtFilter (fun τ ↦ p (τ + walkTimeGain d1 vw vb)) (𝓝 tw))
    (hcont : ContinuousAt p (tw + walkTimeGain d1 vw vb)) :
    HasDerivAt (intermediateExpectedTravelTime p d d1 vw vb pc)
      (survivalProb p (tw + walkTimeGain d1 vw vb) -
        remainingTravelTimeDiff d d1 vw vb * p (tw + walkTimeGain d1 vw vb)) tw := by
  let t1 := walkTimeGain d1 vw vb
  let pbar := notMissBusProb p d1 vw vb
  let q : ℝ → ℝ := fun τ ↦ p (τ + t1)
  let g : ℝ → ℝ := fun τ ↦ ((d - d1) / vb + τ) * q τ
  have hint_g : IntervalIntegrable g volume 0 tw := by
    have hfun : g = fun τ ↦ ((d - d1) / vb) * q τ + τ * q τ := by
      ext τ; dsimp [g]; ring
    rw [hfun]
    exact (hint.const_mul ((d - d1) / vb)).add (hint.continuousOn_mul continuous_id.continuousOn)
  have hmeas_g : StronglyMeasurableAtFilter g (𝓝 tw) := by
    rcases hmeas with ⟨s, hs, hms⟩
    exact ⟨s, hs, ((continuous_const.add continuous_id).aestronglyMeasurable).mul hms⟩
  have hcont' : ContinuousAt p (tw + t1) := hcont
  have hadd_cont : ContinuousAt (fun τ ↦ τ + t1) tw :=
    (continuous_id.add continuous_const).continuousAt
  have hcont_q : ContinuousAt q tw :=
    ContinuousAt.comp (g := p) (f := fun τ ↦ τ + t1) hcont' hadd_cont
  have hcont_g : ContinuousAt g tw :=
    (continuousAt_const.add continuousAt_id).mul hcont_q
  have hd1 := intervalIntegral.integral_hasDerivAt_right hint_g hmeas_g hcont_g
  have hd2 : HasDerivAt (fun t ↦ pbar - ∫ τ in (0 : ℝ)..t, q τ) (-q tw) tw :=
    (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_q).const_sub pbar
  have hd3 : HasDerivAt (fun t : ℝ ↦ (d - d1) / vw + t) 1 tw := by
    simpa using (hasDerivAt_id tw).const_add ((d - d1) / vw)
  have hd_notmiss : HasDerivAt
      (fun t ↦ pbar * (d1 / vw) + (∫ τ in (0 : ℝ)..t, g τ) +
        (pbar - ∫ τ in (0 : ℝ)..t, q τ) * ((d - d1) / vw + t))
      (g tw + (-q tw * ((d - d1) / vw + tw) + (pbar - ∫ τ in (0 : ℝ)..tw, q τ) * 1)) tw :=
    ((hd1.const_add (pbar * (d1 / vw))).add (hd2.mul hd3))
  have hd_full := hd_notmiss.const_add
    (missBusProb p d1 vw vb * condExpectedTravelTimeMiss p d d1 vw vb pc)
  have heq : (fun t ↦ missBusProb p d1 vw vb * condExpectedTravelTimeMiss p d d1 vw vb pc +
      (pbar * (d1 / vw) + (∫ τ in (0 : ℝ)..t, g τ) +
        (pbar - ∫ τ in (0 : ℝ)..t, q τ) * ((d - d1) / vw + t))) =
      intermediateExpectedTravelTime p d d1 vw vb pc := by
    ext t
    rw [intermediateExpectedTravelTime_def, notMissBusProb_mul_condExpectedTravelTimeNotMiss hpbar]
  rw [heq] at hd_full
  have hint_shift : IntervalIntegrable p volume t1 (tw + t1) := by
    have hcomp : IntervalIntegrable (fun x ↦ p (x + -t1 + t1)) volume (0 - -t1) (tw - -t1) :=
      hint.comp_add_right (-t1)
    have hfun : (fun x ↦ p (x + -t1 + t1)) = p := by
      ext x; simp
    rw [hfun, sub_neg_eq_add, sub_neg_eq_add, zero_add] at hcomp
    exact hcomp
  have hrem : pbar - ∫ τ in (0 : ℝ)..tw, q τ = survivalProb p (tw + t1) := by
    have hshift : (∫ τ in (0 : ℝ)..tw, q τ) = ∫ u in t1..(tw + t1), p u := by
      dsimp [q]
      simp [intervalIntegral.integral_comp_add_right]
    rw [hshift, survivalProb_def]
    dsimp [pbar, notMissBusProb, missBusProb, t1]
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint0 hint_shift
    linarith
  have hval : g tw + (-q tw * ((d - d1) / vw + tw) + (pbar - ∫ τ in (0 : ℝ)..tw, q τ) * 1) =
      survivalProb p (tw + t1) - remainingTravelTimeDiff d d1 vw vb * p (tw + t1) := by
    rw [hrem]
    dsimp [g, q, remainingTravelTimeDiff]
    ring
  rwa [hval] at hd_full

/-- Second partial derivative of intermediate-stop expected travel time with respect to $T_W$:
$\frac{\partial^2}{\partial T_W^2} E[T_t] = -p(T_W + T_1) - T_{\delta 1} p'(T_W + T_1)$. -/
theorem hasDerivAt_deriv_intermediateExpectedTravelTime_tw {p : ℝ → ℝ} {p' tw : ℝ}
    (d d1 vw vb : ℝ) (hint : IntervalIntegrable p volume 0 (tw + walkTimeGain d1 vw vb))
    (hmeas : StronglyMeasurableAtFilter p (𝓝 (tw + walkTimeGain d1 vw vb)))
    (hp' : HasDerivAt p p' (tw + walkTimeGain d1 vw vb)) :
    HasDerivAt
      (fun t ↦ survivalProb p (t + walkTimeGain d1 vw vb) -
        remainingTravelTimeDiff d d1 vw vb * p (t + walkTimeGain d1 vw vb))
      (-p (tw + walkTimeGain d1 vw vb) - remainingTravelTimeDiff d d1 vw vb * p') tw := by
  let t1 := walkTimeGain d1 vw vb
  have ht : HasDerivAt (fun t : ℝ ↦ t + t1) 1 tw := (hasDerivAt_id tw).add_const t1
  have hdR := (hasDerivAt_survivalProb hint hmeas hp'.continuousAt).comp tw ht
  have hdp := hp'.comp tw ht
  have hd := hdR.sub (hdp.const_mul (remainingTravelTimeDiff d d1 vw vb))
  convert hd using 1
  · rfl
  · ring

end Papers.arxiv_0802_3653
