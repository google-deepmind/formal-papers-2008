module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramnik Arora, "A Note on Walk versus Wait:
   Lazy Mathematician Wins", arXiv:0803.3106 (v1), https://arxiv.org/abs/0803.3106. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0803_3106.Corrections

/-!
# Residual Waiting Term and Main Dominance Result (`arXiv:0803.3106v1`)

Formalizes Section `Residual term` and the concluding validity claim of Ramnik Arora's note
(`arXiv:0803.3106v1`): evaluating the residual waiting-time integral when a bus passes en route
to the second bus stop, proving its strict positivity under `d₂ / vW < tB`, and showing that
waiting at the first bus stop remains strictly superior to walking to the second stop after
applying all four corrections.

## Main declarations

- `Papers.arxiv_0803_3106.residual_integrand_eq`: algebraic simplification showing the
  integrand `(1 / tB) * ((tB - t) - (d₂ - vW * t) / vW)` is constant in `t`.
- `Papers.arxiv_0803_3106.uniformResidualTerm_eq` and
  `Papers.arxiv_0803_3106.uniformResidualTerm_eq_one_sub`: closed-form evaluations of
  `uniformResidualTerm d₂ vW tB`.
- `Papers.arxiv_0803_3106.uniformResidualTerm_pos` and
  `Papers.arxiv_0803_3106.uniformResidualTerm_le_quarter`: strict positivity for
  `0 < d₂ / vW < tB` and upper bound `tB / 4`.
- `Papers.arxiv_0803_3106.bus_passes_en_route_iff` and
  `Papers.arxiv_0803_3106.bus_passes_before_stop_two_of_ge`: kinematic characterization of when
  a bus passes the mathematician before the second stop.
- `Papers.arxiv_0803_3106.lazy_mathematician_dominates_pathwise` and
  `Papers.arxiv_0803_3106.lazy_mathematician_strictly_better_when_passed`: pathwise dominance
  of waiting at the first bus stop over walking to the second stop.
- `Papers.arxiv_0803_3106.generalizedExpectedTime_sub_waitAtStopOneExpectedTime_uniform` and
  `Papers.arxiv_0803_3106.totalCorrectedExpectedTime_sub_waitAtStopOneExpectedTime_uniform`:
  exact expected-time gaps between walking to the second stop and waiting at the first stop.
- `Papers.arxiv_0803_3106.lazy_mathematician_wins_corrected_uniform`: strict expected-time
  superiority of waiting at the first bus stop under Arora's full corrected model.
- `Papers.arxiv_0803_3106.intended_domain_nonvacuous`: concrete intended-domain witness
  jointly satisfying every hypothesis of `lazy_mathematician_wins_corrected_uniform`.

## Source correspondence

- `main.tex` lines 113–133 (Section `Residual term`):
  `residual_integrand_eq`, `uniformResidualTerm_eq`, `uniformResidualTerm_eq_one_sub`,
  `uniformResidualTerm_pos`, `uniformResidualTerm_le_quarter`, `bus_passes_en_route_iff`,
  `bus_passes_before_stop_two_of_ge`.
- `main.tex` line 135 (Concluding validity statement):
  `lazy_mathematician_dominates_pathwise`, `lazy_mathematician_strictly_better_when_passed`,
  `generalizedExpectedTime_sub_waitAtStopOneExpectedTime_uniform`,
  `totalCorrectedExpectedTime_sub_waitAtStopOneExpectedTime_uniform`,
  `lazy_mathematician_wins_corrected_uniform`, `intended_domain_nonvacuous`.
-/

@[expose] public section

namespace Papers.arxiv_0803_3106

open MeasureTheory intervalIntegral TauCeti.Probability

/-! ### Section `Residual term` -/

/-- For `vW ≠ 0`, the remaining walking time `(d₂ - vW * t) / vW` equals `d₂ / vW - t`, so the
`t`-dependence in `(tB - t) - (d₂ - vW * t) / vW` cancels identically. -/
theorem residual_integrand_eq {vW : ℝ} (hvW : vW ≠ 0) (d₂ tB t : ℝ) :
    (1 / tB) * ((tB - t) - (d₂ - vW * t) / vW) = (1 / tB) * (tB - d₂ / vW) := by
  have hwalk : (d₂ - vW * t) / vW = d₂ / vW - t := by
    rw [sub_div, mul_div_cancel_left₀ t hvW]
  rw [hwalk]
  ring

/-- Closed-form evaluation of `uniformResidualTerm d₂ vW tB` for `vW ≠ 0`. -/
theorem uniformResidualTerm_eq {vW : ℝ} (hvW : vW ≠ 0) (d₂ tB : ℝ) :
    uniformResidualTerm d₂ vW tB = (d₂ / vW) * ((tB - d₂ / vW) / tB) := by
  rw [uniformResidualTerm_def]
  have hfun :
      (fun t ↦ (1 / tB) * ((tB - t) - (d₂ - vW * t) / vW)) =
        (fun _ ↦ (1 / tB) * (tB - d₂ / vW)) := by
    ext t
    exact residual_integrand_eq hvW d₂ tB t
  rw [hfun, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Equivalent factored closed form `(d₂ / vW) * (1 - d₂ / (vW * tB))` of `uniformResidualTerm`
when `vW ≠ 0` and `tB ≠ 0`. -/
theorem uniformResidualTerm_eq_one_sub {vW tB : ℝ} (hvW : vW ≠ 0) (htB : tB ≠ 0) (d₂ : ℝ) :
    uniformResidualTerm d₂ vW tB = (d₂ / vW) * (1 - d₂ / (vW * tB)) := by
  rw [uniformResidualTerm_eq hvW, sub_div, div_self htB, div_div]

/-- Under the standing assumptions `0 < d₂`, `0 < vW`, `0 < tB`, and `d₂ / vW < tB`, the residual
expected waiting time `uniformResidualTerm d₂ vW tB` is strictly positive. -/
theorem uniformResidualTerm_pos {d₂ vW tB : ℝ}
    (hd₂ : 0 < d₂) (hvW : 0 < vW) (htB : 0 < tB) (hlt : d₂ / vW < tB) :
    0 < uniformResidualTerm d₂ vW tB := by
  rw [uniformResidualTerm_eq (ne_of_gt hvW)]
  exact mul_pos (div_pos hd₂ hvW) (div_pos (sub_pos.mpr hlt) htB)

/-- For any `vW ≠ 0` and `0 < tB`, the uniform residual waiting time satisfies the sharp quadratic
upper bound `uniformResidualTerm d₂ vW tB ≤ tB / 4` (attained at `d₂ / vW = tB / 2`). -/
theorem uniformResidualTerm_le_quarter {vW tB : ℝ} (hvW : vW ≠ 0) (htB : 0 < tB) (d₂ : ℝ) :
    uniformResidualTerm d₂ vW tB ≤ tB / 4 := by
  rw [uniformResidualTerm_eq hvW]
  have hsq : 0 ≤ (tB / 2 - d₂ / vW) ^ 2 / tB := div_nonneg (sq_nonneg _) (le_of_lt htB)
  have hid : tB / 4 - (d₂ / vW) * ((tB - d₂ / vW) / tB) = (tB / 2 - d₂ / vW) ^ 2 / tB := by
    field_simp [ne_of_gt htB]
    ring
  linarith

/-- A bus traveling at speed `vB` that arrives at stop 1 at time `t₁` reaches the second bus stop
strictly before the mathematician arrives (`t₁ + d₂ / vB < d₂ / vW`) if and only if
`t₁ < d₂ / vW - d₂ / vB`. -/
theorem bus_passes_en_route_iff (d₂ vW vB t₁ : ℝ) :
    t₁ + d₂ / vB < d₂ / vW ↔ t₁ < d₂ / vW - d₂ / vB := by
  constructor <;> intro h <;> linarith

/-- If the walking time to stop 2 exceeds the bus headway by at least `d₂ / vB`
(`tB ≤ d₂ / vW - d₂ / vB`), then every bus arriving at stop 1 during `[0, tB]` reaches stop 2
at or before the mathematician arrives (`t₁ + d₂ / vB ≤ d₂ / vW`). -/
theorem bus_passes_before_stop_two_of_ge {d₂ vW vB tB t₁ : ℝ}
    (ht₁ : t₁ ≤ tB) (hge : tB ≤ d₂ / vW - d₂ / vB) :
    t₁ + d₂ / vB ≤ d₂ / vW := by
  linarith

/-! ### Concluding Validity of Waiting at Stop 1 -/

/-- Pathwise dominance of waiting at the first bus stop: for every stop-1 bus arrival time `t₁`
and non-negative bus period `tB`, `pathwiseStopOneTime d vW vB t₁` is at most
`pathwiseStopTwoTime d d₂ vW vB tB t₁`. -/
theorem lazy_mathematician_dominates_pathwise {d d₂ vW vB tB t₁ : ℝ} (htB : 0 ≤ tB) :
    pathwiseStopOneTime d vW vB t₁ ≤ pathwiseStopTwoTime d d₂ vW vB tB t₁ := by
  rw [pathwiseStopOneTime_def, pathwiseStopTwoTime_def]
  split_ifs with hcatch
  · exact le_rfl
  · exact min_le_min_left (d / vW) (by linarith)

/-- Whenever the first bus passes the mathematician before the second stop
(`t₁ + d₂ / vB < d₂ / vW`), `0 < tB`, and riding the first bus from stop 1 beats walking
(`t₁ + d / vB < d / vW`), waiting at stop 1 strictly beats walking to stop 2. -/
theorem lazy_mathematician_strictly_better_when_passed {d d₂ vW vB tB t₁ : ℝ}
    (htB : 0 < tB) (hpass : t₁ + d₂ / vB < d₂ / vW) (hbus : t₁ + d / vB < d / vW) :
    pathwiseStopOneTime d vW vB t₁ < pathwiseStopTwoTime d d₂ vW vB tB t₁ := by
  rw [pathwiseStopOneTime_def, pathwiseStopTwoTime_def, ite_eq_right (not_le.mpr hpass)]
  rw [min_eq_right (le_of_lt hbus)]
  exact lt_min (by linarith) (by linarith)

private theorem waitAtStopOneExpectedTime_uniform {d vW vB tB tW : ℝ}
    (htW : 0 ≤ tW) (htWB : tW ≤ tB) :
    waitAtStopOneExpectedTime (uniformPDFReal 0 tB) d vW vB tW =
      (tW / tB) * (d / vB + tW / 2) + (1 - tW / tB) * (d / vW + tW) := by
  rw [waitAtStopOneExpectedTime_def]
  have hcongr₁ :
      ∀ t ∈ Set.uIoc 0 tW,
        uniformPDFReal 0 tB t * (d / vB + t) = (1 / tB) * (d / vB + t) := by
    intro t ht
    rw [Set.uIoc_of_le htW] at ht
    have hmem : t ∈ Set.Ioc (0 : ℝ) tB := ⟨ht.1, le_trans ht.2 htWB⟩
    rw [uniformPDFReal_of_mem hmem, sub_zero, one_div]
  have hcongr₂ :
      ∀ t ∈ Set.uIoc 0 tW, uniformPDFReal 0 tB t = (1 / tB : ℝ) := by
    intro t ht
    rw [Set.uIoc_of_le htW] at ht
    have hmem : t ∈ Set.Ioc (0 : ℝ) tB := ⟨ht.1, le_trans ht.2 htWB⟩
    rw [uniformPDFReal_of_mem hmem, sub_zero, one_div]
  rw [integral_congr_ae (Filter.Eventually.of_forall hcongr₁),
    integral_congr_ae (Filter.Eventually.of_forall hcongr₂),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (continuous_id'.intervalIntegrable 0 tW),
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    integral_id, smul_eq_mul, smul_eq_mul]
  ring

/-- Exact expected-time difference between `generalizedExpectedTime` (walking to stop 2 without
the residual term) and `waitAtStopOneExpectedTime` under uniform stop-1 arrivals
`TauCeti.Probability.uniformPDFReal 0 tB`: the gap equals `(tW / tB) * d₂ * (1 / vW - 1 / vB)`. -/
theorem generalizedExpectedTime_sub_waitAtStopOneExpectedTime_uniform {d d₂ vW vB tB tW : ℝ}
    (htW : 0 ≤ tW)
    (hlo : 0 ≤ d₂ / vW - d₂ / vB) (hhi : tW + d₂ / vW - d₂ / vB ≤ tB) :
    generalizedExpectedTime (uniformPDFReal 0 tB) d d₂ vW vB tW -
      waitAtStopOneExpectedTime (uniformPDFReal 0 tB) d vW vB tW =
      (tW / tB) * d₂ * (1 / vW - 1 / vB) := by
  have htWB : tW ≤ tB := by linarith
  rw [generalizedExpectedTime_def, generalizedEqFourLhs_uniform htW hlo hhi,
    waitAtStopOneExpectedTime_uniform htW htWB]
  have hsubW : (d - d₂) / vW = d / vW - d₂ / vW := sub_div d d₂ vW
  have hsubB : (d - d₂) / vB = d / vB - d₂ / vB := sub_div d d₂ vB
  rw [hsubW, hsubB]
  ring

/-- Exact expected-time difference between Arora's full corrected model
`totalCorrectedExpectedTime` and waiting at the first bus stop `waitAtStopOneExpectedTime`
under uniform stop-1 arrivals `TauCeti.Probability.uniformPDFReal 0 tB`. -/
theorem totalCorrectedExpectedTime_sub_waitAtStopOneExpectedTime_uniform {d d₂ vW vB tB tW : ℝ}
    (hvW : vW ≠ 0) (htB : tB ≠ 0) (htW : 0 ≤ tW)
    (hlo : 0 ≤ d₂ / vW - d₂ / vB) (hhi : tW + d₂ / vW - d₂ / vB ≤ tB) :
    totalCorrectedExpectedTime (uniformPDFReal 0 tB) d d₂ vW vB tB tW -
      waitAtStopOneExpectedTime (uniformPDFReal 0 tB) d vW vB tW =
      (tW / tB) * d₂ * (1 / vW - 1 / vB) + (d₂ / vW) * (1 - d₂ / (vW * tB)) := by
  rw [totalCorrectedExpectedTime_def, uniformResidualTerm_eq_one_sub hvW htB d₂]
  have hbase :=
    generalizedExpectedTime_sub_waitAtStopOneExpectedTime_uniform (d := d) htW hlo hhi
  linarith

/-- Main theorem confirming the concluding statement of `arXiv:0803.3106v1`: under
`0 < d₂`, `0 < vW < vB`, `0 < tB`, `d₂ / vW < tB`, and `0 ≤ tW` with
`tW + d₂ / vW - d₂ / vB ≤ tB`, waiting at the first bus stop yields a strictly smaller expected
travel time than walking to the second bus stop even after incorporating Arora's distance,
time-shift, generalization, and residual-waiting corrections. -/
theorem lazy_mathematician_wins_corrected_uniform {d d₂ vW vB tB tW : ℝ}
    (hd₂ : 0 < d₂) (hvW : 0 < vW) (hvwb : vW < vB)
    (htB : 0 < tB) (hlt : d₂ / vW < tB) (htW : 0 ≤ tW)
    (hhi : tW + d₂ / vW - d₂ / vB ≤ tB) :
    waitAtStopOneExpectedTime (uniformPDFReal 0 tB) d vW vB tW <
      totalCorrectedExpectedTime (uniformPDFReal 0 tB) d d₂ vW vB tB tW := by
  have hvB : 0 < vB := lt_trans hvW hvwb
  have hlo : 0 ≤ d₂ / vW - d₂ / vB :=
    sub_nonneg.mpr (le_of_lt (div_lt_div_of_pos_left hd₂ hvW hvwb))
  have hdiff :=
    totalCorrectedExpectedTime_sub_waitAtStopOneExpectedTime_uniform
      (d := d) (ne_of_gt hvW) (ne_of_gt htB) htW hlo hhi
  have hterm₁ : 0 ≤ (tW / tB) * d₂ * (1 / vW - 1 / vB) := by
    have hinv : 0 < 1 / vW - 1 / vB := sub_pos.mpr (one_div_lt_one_div_of_lt hvW hvwb)
    exact mul_nonneg (mul_nonneg (div_nonneg htW (le_of_lt htB)) (le_of_lt hd₂)) (le_of_lt hinv)
  have hterm₂ : 0 < (d₂ / vW) * (1 - d₂ / (vW * tB)) := by
    have hfrac : d₂ / (vW * tB) < 1 := by
      rw [← div_div, div_lt_one htB]
      exact hlt
    exact mul_pos (div_pos hd₂ hvW) (sub_pos.mpr hfrac)
  linarith

/-- Concrete intended-domain witness (`d = 4`, `d₂ = 1`, `vW = 4`, `vB = 20`, `tB = 1 / 2`,
`tW = 1 / 4`) verifying that all hypotheses of `lazy_mathematician_wins_corrected_uniform` are
jointly satisfied on a physical walk-versus-wait instance. -/
theorem intended_domain_nonvacuous :
    waitAtStopOneExpectedTime (uniformPDFReal 0 (1 / 2)) 4 4 20 (1 / 4) <
      totalCorrectedExpectedTime (uniformPDFReal 0 (1 / 2)) 4 1 4 20 (1 / 2) (1 / 4) := by
  apply lazy_mathematician_wins_corrected_uniform <;> norm_num

end Papers.arxiv_0803_3106
