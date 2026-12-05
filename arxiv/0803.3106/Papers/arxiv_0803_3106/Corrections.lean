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

public import Papers.arxiv_0803_3106.Model
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Distance, Time-Shift, and Generalization Corrections (`arXiv:0803.3106v1`)

Formalizes the three analytical corrections in Sections `Distance`, `Time`, and `Generalisation`
of Ramnik Arora's note (`arXiv:0803.3106v1`) on Chen, Kominers, and Sinnott (`arXiv:0801.0297`).

## Main declarations

- `Papers.arxiv_0803_3106.originalEqFourLhs_sub_distanceCorrectedEqFourLhs`: exact overcount
  `(1 - ∫_0^{tW} p(t) dt) * (d₂ / vW)` in the original second term due to double-counting `d₂`.
- `Papers.arxiv_0803_3106.distance_overcount_pos`: strict positivity of the overcount when
  `0 < d₂`, `0 < vW`, and `∫_0^{tW} p(t) dt < 1`.
- `Papers.arxiv_0803_3106.distance_corrected_total_walk_decomp`: decomposition of total walking
  time into catching a bus at the second stop versus walking the remaining distance `d - d₂`.
- `Papers.arxiv_0803_3106.bus_arrival_at_stop_two_iff`: kinematic equivalence showing a bus
  reaches the second stop after waiting duration `tWait` iff it reached the first stop at
  `correctedArrivalTime d₂ vW vB tWait`.
- `Papers.arxiv_0803_3106.stop_two_waiting_prob_eq_shifted_integral`: change-of-variables
  identity equating the shifted waiting integral on `[0, tW]` to the stop-1 arrival integral.
- `Papers.arxiv_0803_3106.generalizedBusTerm_change_of_variables`: change of variables expressing
  `generalizedBusTerm` in terms of the stop-1 bus arrival time.
- `Papers.arxiv_0803_3106.generalizedBusTerm_uniform` and
  `Papers.arxiv_0803_3106.generalizedEqFourLhs_uniform`: specialization and closed-form
  evaluation of the generalized terms for `TauCeti.Probability.uniformPDFReal 0 tB`.

## Source correspondence

- `main.tex` lines 83–91 (Section `Distance`):
  `originalEqFourLhs_sub_distanceCorrectedEqFourLhs`, `distance_overcount_pos`,
  `distance_corrected_total_walk_decomp`.
- `main.tex` lines 93–100 (Section `Time`):
  `bus_arrival_at_stop_two_iff`, `correctedArrivalTime_sub_self`,
  `correctedArrivalTime_gt_of_bus_faster`, `stop_two_waiting_prob_eq_shifted_integral`,
  `uniform_stop_two_waiting_prob`.
- `main.tex` lines 102–111 (Section `Generalisation`):
  `generalizedBusTerm_change_of_variables`, `generalizedBusTerm_uniform`,
  `generalizedEqFourLhs_uniform`.
-/

@[expose] public section

namespace Papers.arxiv_0803_3106

open MeasureTheory intervalIntegral TauCeti.Probability

/-! ### Section `Distance` -/

/-- Replacing the full distance `d` with the remaining distance `d - d₂` in the second term
removes the exact overcount `(1 - ∫_0^{tW} p(t) dt) * (d₂ / vW)` caused by double-counting the
initial walk of length `d₂` when no bus arrives within `tW`. -/
theorem originalEqFourLhs_sub_distanceCorrectedEqFourLhs
    (p : ℝ → ℝ) (d d₂ vW vB tB tW : ℝ) :
    originalEqFourLhs p d d₂ vW vB tB tW -
      distanceCorrectedEqFourLhs p d d₂ vW vB tB tW =
      (1 - ∫ t in (0 : ℝ)..tW, p t) * (d₂ / vW) := by
  rw [originalEqFourLhs_def, distanceCorrectedEqFourLhs_def, distanceCorrectedNoBusTerm_def]
  have hsub : (d - d₂) / vW = d / vW - d₂ / vW := sub_div d d₂ vW
  rw [hsub]
  ring

/-- When `0 < d₂`, `0 < vW`, and `∫_0^{tW} p(t) dt < 1`, the original Equation 4 left-hand side
strictly overestimates the distance-corrected expression. -/
theorem distance_overcount_pos (p : ℝ → ℝ) {d d₂ vW vB tB tW : ℝ}
    (hd₂ : 0 < d₂) (hvW : 0 < vW) (hp : (∫ t in (0 : ℝ)..tW, p t) < 1) :
    distanceCorrectedEqFourLhs p d d₂ vW vB tB tW <
      originalEqFourLhs p d d₂ vW vB tB tW := by
  have hdiff := originalEqFourLhs_sub_distanceCorrectedEqFourLhs p d d₂ vW vB tB tW
  have hpos : 0 < (1 - ∫ t in (0 : ℝ)..tW, p t) * (d₂ / vW) :=
    mul_pos (sub_pos.mpr hp) (div_pos hd₂ hvW)
  linarith

/-- Adding the initial walk time `d₂ / vW` to `distanceCorrectedNoBusTerm` decomposes the walking
contribution into walking `d₂` when a bus arrives within `tW` and walking `d` plus waiting `tW`
when no bus arrives within `tW`. -/
theorem distance_corrected_total_walk_decomp (p : ℝ → ℝ) (d d₂ vW tW : ℝ) :
    d₂ / vW + distanceCorrectedNoBusTerm p d d₂ vW tW =
      (∫ t in (0 : ℝ)..tW, p t) * (d₂ / vW) +
        (1 - ∫ t in (0 : ℝ)..tW, p t) * (d / vW + tW) := by
  rw [distanceCorrectedNoBusTerm_def]
  have hsub : (d - d₂) / vW = d / vW - d₂ / vW := sub_div d d₂ vW
  rw [hsub]
  ring

/-! ### Section `Time` -/

/-- A bus traveling at speed `vB` that passes the first bus stop at time `t₁` reaches the second
bus stop at distance `d₂` at absolute time `stopTwoArrivalTime d₂ vW tWait = d₂ / vW + tWait`
if and only if `t₁ = correctedArrivalTime d₂ vW vB tWait = tWait - d₂ / vB + d₂ / vW`. -/
theorem bus_arrival_at_stop_two_iff (d₂ vW vB t₁ tWait : ℝ) :
    t₁ + d₂ / vB = stopTwoArrivalTime d₂ vW tWait ↔
      t₁ = correctedArrivalTime d₂ vW vB tWait := by
  rw [stopTwoArrivalTime_def, correctedArrivalTime_def]
  constructor <;> intro h <;> linarith

/-- Difference between the corrected stop-1 arrival time and the waiting time `t` at the second
bus stop. -/
theorem correctedArrivalTime_sub_self (d₂ vW vB t : ℝ) :
    correctedArrivalTime d₂ vW vB t - t = d₂ / vW - d₂ / vB := by
  rw [correctedArrivalTime_def]
  ring

/-- When the bus is faster than walking (`0 < vW < vB`) and `0 < d₂`, a bus reaching the second
stop after waiting duration `t` must have arrived at the first stop strictly after time `t`. -/
theorem correctedArrivalTime_gt_of_bus_faster {d₂ vW vB : ℝ}
    (hd₂ : 0 < d₂) (hvW : 0 < vW) (hvwb : vW < vB) (t : ℝ) :
    t < correctedArrivalTime d₂ vW vB t := by
  have hvB : 0 < vB := lt_trans hvW hvwb
  have hlt : d₂ / vB < d₂ / vW := div_lt_div_of_pos_left hd₂ hvW hvwb
  rw [correctedArrivalTime_def]
  linarith

/-- Integrating the shifted arrival density `p (correctedArrivalTime d₂ vW vB t)` over waiting
times `t ∈ [0, tW]` at the second stop equals integrating `p` over the corresponding stop-1
arrival window `[d₂ / vW - d₂ / vB, tW + d₂ / vW - d₂ / vB]`. -/
theorem stop_two_waiting_prob_eq_shifted_integral (p : ℝ → ℝ) (d₂ vW vB tW : ℝ) :
    (∫ t in (0 : ℝ)..tW, p (correctedArrivalTime d₂ vW vB t)) =
      ∫ s in (d₂ / vW - d₂ / vB)..(tW + d₂ / vW - d₂ / vB), p s := by
  have hshift :
      (fun t ↦ p (correctedArrivalTime d₂ vW vB t)) =
        (fun t ↦ p (t + (d₂ / vW - d₂ / vB))) := by
    ext t
    rw [correctedArrivalTime_def]
    ring_nf
  rw [hshift, integral_comp_add_right p (d₂ / vW - d₂ / vB), zero_add, add_sub_assoc]

/-- Under a uniform stop-1 arrival density `TauCeti.Probability.uniformPDFReal 0 tB`, if the
shifted arrival interval `[d₂ / vW - d₂ / vB, tW + d₂ / vW - d₂ / vB]` lies inside `[0, tB]`
with `0 ≤ tW`, the probability of catching a bus within waiting duration `tW` at the second stop
equals `tW / tB`. -/
theorem uniform_stop_two_waiting_prob {d₂ vW vB tB tW : ℝ}
    (htW : 0 ≤ tW)
    (hlo : 0 ≤ d₂ / vW - d₂ / vB) (hhi : tW + d₂ / vW - d₂ / vB ≤ tB) :
    (∫ t in (0 : ℝ)..tW, uniformPDFReal 0 tB (correctedArrivalTime d₂ vW vB t)) =
      tW / tB := by
  rw [stop_two_waiting_prob_eq_shifted_integral]
  have hcongr :
      ∀ s ∈ Set.uIoc (d₂ / vW - d₂ / vB) (tW + d₂ / vW - d₂ / vB),
        uniformPDFReal 0 tB s = (1 / tB : ℝ) := by
    intro s hs
    have hle : d₂ / vW - d₂ / vB ≤ tW + d₂ / vW - d₂ / vB := by linarith
    rw [Set.uIoc_of_le hle] at hs
    have hmem : s ∈ Set.Ioc (0 : ℝ) tB := ⟨lt_of_le_of_lt hlo hs.1, le_trans hs.2 hhi⟩
    rw [uniformPDFReal_of_mem hmem, sub_zero, one_div]
  rw [integral_congr_ae (Filter.Eventually.of_forall hcongr),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ### Section `Generalisation` -/

/-- Change of variables rewriting `generalizedBusTerm` in terms of the stop-1 bus arrival time
`s = t - d₂ / vB + d₂ / vW`: a bus arriving at stop 1 at time `s` yields total travel time from
the second stop equal to `d / vB + s - d₂ / vW`. -/
theorem generalizedBusTerm_change_of_variables (p : ℝ → ℝ) (d d₂ vW vB tW : ℝ) :
    generalizedBusTerm p d d₂ vW vB tW =
      ∫ s in (d₂ / vW - d₂ / vB)..(tW + d₂ / vW - d₂ / vB),
        p s * (d / vB + s - d₂ / vW) := by
  rw [generalizedBusTerm_def]
  have hshift :
      (fun t ↦ p (correctedArrivalTime d₂ vW vB t) * ((d - d₂) / vB + t)) =
        (fun t ↦
          (fun s ↦ p s * (d / vB + s - d₂ / vW)) (t + (d₂ / vW - d₂ / vB))) := by
    ext t
    rw [correctedArrivalTime_def, sub_div d d₂ vB]
    ring_nf
  rw [hshift,
    integral_comp_add_right (fun s ↦ p s * (d / vB + s - d₂ / vW)) (d₂ / vW - d₂ / vB),
    zero_add, add_sub_assoc]

/-- Specializing `generalizedBusTerm` to `TauCeti.Probability.uniformPDFReal 0 tB` recovers the
uniform integral `∫_0^{tW} (1 / tB) * ((d - d₂) / vB + t) dt` and evaluates it in closed form. -/
theorem generalizedBusTerm_uniform {d d₂ vW vB tB tW : ℝ}
    (htW : 0 ≤ tW)
    (hlo : 0 ≤ d₂ / vW - d₂ / vB) (hhi : tW + d₂ / vW - d₂ / vB ≤ tB) :
    generalizedBusTerm (uniformPDFReal 0 tB) d d₂ vW vB tW =
      (tW / tB) * ((d - d₂) / vB + tW / 2) := by
  rw [generalizedBusTerm_def]
  have hcongr :
      ∀ t ∈ Set.uIoc 0 tW,
        uniformPDFReal 0 tB (correctedArrivalTime d₂ vW vB t) * ((d - d₂) / vB + t) =
          (1 / tB) * ((d - d₂) / vB + t) := by
    intro t ht
    rw [Set.uIoc_of_le htW] at ht
    rw [correctedArrivalTime_def]
    have hmem : t - d₂ / vB + d₂ / vW ∈ Set.Ioc (0 : ℝ) tB := by
      refine ⟨?_, ?_⟩ <;> linarith [ht.1, ht.2]
    rw [uniformPDFReal_of_mem hmem, sub_zero, one_div]
  rw [integral_congr_ae (Filter.Eventually.of_forall hcongr), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (continuous_id'.intervalIntegrable 0 tW),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- Closed-form evaluation of `generalizedEqFourLhs` for a uniform stop-1 arrival density
`TauCeti.Probability.uniformPDFReal 0 tB` when `[d₂ / vW - d₂ / vB, tW + d₂ / vW - d₂ / vB]`
lies inside `[0, tB]`. -/
theorem generalizedEqFourLhs_uniform {d d₂ vW vB tB tW : ℝ}
    (htW : 0 ≤ tW)
    (hlo : 0 ≤ d₂ / vW - d₂ / vB) (hhi : tW + d₂ / vW - d₂ / vB ≤ tB) :
    generalizedEqFourLhs (uniformPDFReal 0 tB) d d₂ vW vB tW =
      (tW / tB) * ((d - d₂) / vB + tW / 2) +
        (1 - tW / tB) * ((d - d₂) / vW + tW) := by
  rw [generalizedEqFourLhs_def, generalizedNoBusTerm_def,
    generalizedBusTerm_uniform htW hlo hhi,
    uniform_stop_two_waiting_prob htW hlo hhi]

end Papers.arxiv_0803_3106
