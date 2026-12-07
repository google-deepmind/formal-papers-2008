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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Walk versus Wait Model Definitions (`arXiv:0803.3106v1`)

Defines the kinematic travel-time quantities, the original expected travel-time expressions
reproduced from Chen, Kominers, and Sinnott (`arXiv:0801.0297`), and Ramnik Arora's corrected
and generalized expressions for walking to a second bus stop at distance `d₂` before waiting up to
time `tW` (`arXiv:0803.3106v1`).

## Main declarations

- `Papers.arxiv_0803_3106.walkTime`: deterministic time `d / vW` to walk distance `d` at speed
  `vW`.
- `Papers.arxiv_0803_3106.busTime`: deterministic time `d / vB` for a bus to travel `d` at `vB`.
- `Papers.arxiv_0803_3106.stopTwoArrivalTime`: absolute time `d₂ / vW + tWait` after walking `d₂`
  and waiting `tWait` at the second bus stop.
- `Papers.arxiv_0803_3106.correctedArrivalTime`: stop-1 arrival time `t - d₂ / vB + d₂ / vW`
  required for a bus to reach the second bus stop after waiting duration `t`.
- `Papers.arxiv_0803_3106.originalExpectedTime` and `Papers.arxiv_0803_3106.originalEqFourLhs`:
  the uncorrected expressions reproduced in the introduction of `arXiv:0803.3106v1`.
- `Papers.arxiv_0803_3106.distanceCorrectedNoBusTerm` and
  `Papers.arxiv_0803_3106.distanceCorrectedEqFourLhs`: the distance-corrected no-bus branch from
  Section `Distance`.
- `Papers.arxiv_0803_3106.generalizedBusTerm`, `Papers.arxiv_0803_3106.generalizedNoBusTerm`,
  `Papers.arxiv_0803_3106.generalizedEqFourLhs`, and
  `Papers.arxiv_0803_3106.generalizedExpectedTime`: general-density expected travel times using
  the shifted waiting-time density `p (t - d₂ / vB + d₂ / vW)` from Section `Generalisation`.
- `Papers.arxiv_0803_3106.uniformResidualTerm` and
  `Papers.arxiv_0803_3106.totalCorrectedExpectedTime`: the residual waiting-time integral when a
  bus passes en route to the second stop from Section `Residual term`.
- `Papers.arxiv_0803_3106.waitAtStopOneExpectedTime`,
  `Papers.arxiv_0803_3106.pathwiseStopOneTime`, and
  `Papers.arxiv_0803_3106.pathwiseStopTwoTime`: baseline waiting-at-stop-1 expected and
  pathwise arrival times for comparing strategies.

## Source correspondence

- `main.tex` lines 73–81: `originalExpectedTime`,
  `originalEqFourLhs`.
- `main.tex` lines 83–91 (Section `Distance`):
  `distanceCorrectedNoBusTerm`, `distanceCorrectedEqFourLhs`.
- `main.tex` lines 93–100 (Section `Time`):
  `stopTwoArrivalTime`, `correctedArrivalTime`.
- `main.tex` lines 102–111 (Section `Generalisation`):
  `generalizedBusTerm`, `generalizedNoBusTerm`, `generalizedEqFourLhs`, `generalizedExpectedTime`.
- `main.tex` lines 113–135 (Section `Residual term`):
  `uniformResidualTerm`, `totalCorrectedExpectedTime`, `waitAtStopOneExpectedTime`,
  `pathwiseStopOneTime`, `pathwiseStopTwoTime`.
-/

public section

namespace Papers.arxiv_0803_3106

open MeasureTheory intervalIntegral

/-- Deterministic time `d / vW` required to walk distance `d` at walking speed `vW`. -/
noncomputable def walkTime (d vW : ℝ) : ℝ := d / vW

/-- Unfolding lemma for `walkTime`. -/
theorem walkTime_def (d vW : ℝ) : walkTime d vW = d / vW := by unfold walkTime; rfl

/-- Deterministic time `d / vB` required for a bus to travel distance `d` at bus speed `vB`. -/
noncomputable def busTime (d vB : ℝ) : ℝ := d / vB

/-- Unfolding lemma for `busTime`. -/
theorem busTime_def (d vB : ℝ) : busTime d vB = d / vB := by unfold busTime; rfl

/-- Absolute clock time `d₂ / vW + tWait` at which the mathematician finishes waiting duration
`tWait` after walking distance `d₂` from the first stop to the second stop at speed `vW`. -/
noncomputable def stopTwoArrivalTime (d₂ vW tWait : ℝ) : ℝ := d₂ / vW + tWait

/-- Unfolding lemma for `stopTwoArrivalTime`. -/
theorem stopTwoArrivalTime_def (d₂ vW tWait : ℝ) :
    stopTwoArrivalTime d₂ vW tWait = d₂ / vW + tWait := by unfold stopTwoArrivalTime; rfl

/-- Arrival time `t - d₂ / vB + d₂ / vW` at the first bus stop required for a bus traveling at
speed `vB` to reach the second bus stop at distance `d₂` after waiting duration `t` (measured
from the mathematician's arrival at the second stop at time `d₂ / vW`). -/
noncomputable def correctedArrivalTime (d₂ vW vB t : ℝ) : ℝ := t - d₂ / vB + d₂ / vW

/-- Unfolding lemma for `correctedArrivalTime`. -/
theorem correctedArrivalTime_def (d₂ vW vB t : ℝ) :
    correctedArrivalTime d₂ vW vB t = t - d₂ / vB + d₂ / vW := by unfold correctedArrivalTime; rfl

/-- Original expected travel-time expression reproduced in the introduction of `arXiv:0803.3106v1`
from Chen, Kominers, and Sinnott (`arXiv:0801.0297`), using the unshifted distance `d` in the
second term and omitting `+ t` inside the first integrand. -/
noncomputable def originalExpectedTime (p : ℝ → ℝ) (d d₂ vW vB tB tW : ℝ) : ℝ :=
  d₂ / vW + (∫ _ in (0 : ℝ)..tW, (1 / tB) * ((d - d₂) / vB)) +
    (1 - ∫ t in (0 : ℝ)..tW, p t) * (d / vW + tW)

/-- Unfolding lemma for `originalExpectedTime`. -/
theorem originalExpectedTime_def (p : ℝ → ℝ) (d d₂ vW vB tB tW : ℝ) :
    originalExpectedTime p d d₂ vW vB tB tW =
      d₂ / vW + (∫ _ in (0 : ℝ)..tW, (1 / tB) * ((d - d₂) / vB)) +
        (1 - ∫ t in (0 : ℝ)..tW, p t) * (d / vW + tW) := by
  unfold originalExpectedTime; rfl

/-- Left-hand side of Equation 4 reproduced in the introduction of `arXiv:0803.3106v1` from
Chen, Kominers, and Sinnott (`arXiv:0801.0297`), using density `1 / tB` in the first term and
unshifted total distance `d` in the second term. -/
noncomputable def originalEqFourLhs (p : ℝ → ℝ) (d d₂ vW vB tB tW : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tW, (1 / tB) * ((d - d₂) / vB + t)) +
    (1 - ∫ t in (0 : ℝ)..tW, p t) * (d / vW + tW)

/-- Unfolding lemma for `originalEqFourLhs`. -/
theorem originalEqFourLhs_def (p : ℝ → ℝ) (d d₂ vW vB tB tW : ℝ) :
    originalEqFourLhs p d d₂ vW vB tB tW =
      (∫ t in (0 : ℝ)..tW, (1 / tB) * ((d - d₂) / vB + t)) +
        (1 - ∫ t in (0 : ℝ)..tW, p t) * (d / vW + tW) := by
  unfold originalEqFourLhs; rfl

/-- Distance-corrected second term `(1 - ∫_0^{tW} p(t) dt) * ((d - d₂) / vW + tW)` from Section
`Distance`, replacing the full distance `d` with the remaining walking distance `d - d₂`. -/
noncomputable def distanceCorrectedNoBusTerm (p : ℝ → ℝ) (d d₂ vW tW : ℝ) : ℝ :=
  (1 - ∫ t in (0 : ℝ)..tW, p t) * ((d - d₂) / vW + tW)

/-- Unfolding lemma for `distanceCorrectedNoBusTerm`. -/
theorem distanceCorrectedNoBusTerm_def (p : ℝ → ℝ) (d d₂ vW tW : ℝ) :
    distanceCorrectedNoBusTerm p d d₂ vW tW =
      (1 - ∫ t in (0 : ℝ)..tW, p t) * ((d - d₂) / vW + tW) := by
  unfold distanceCorrectedNoBusTerm; rfl

/-- Left-hand side of Equation 4 after replacing the second term with
`distanceCorrectedNoBusTerm`. -/
noncomputable def distanceCorrectedEqFourLhs (p : ℝ → ℝ) (d d₂ vW vB tB tW : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tW, (1 / tB) * ((d - d₂) / vB + t)) +
    distanceCorrectedNoBusTerm p d d₂ vW tW

/-- Unfolding lemma for `distanceCorrectedEqFourLhs`. -/
theorem distanceCorrectedEqFourLhs_def (p : ℝ → ℝ) (d d₂ vW vB tB tW : ℝ) :
    distanceCorrectedEqFourLhs p d d₂ vW vB tB tW =
      (∫ t in (0 : ℝ)..tW, (1 / tB) * ((d - d₂) / vB + t)) +
        distanceCorrectedNoBusTerm p d d₂ vW tW := by
  unfold distanceCorrectedEqFourLhs; rfl

/-- Generalized first term `∫_0^{tW} p(t - d₂ / vB + d₂ / vW) * ((d - d₂) / vB + t) dt` from
Section `Generalisation`, integrating against the shifted arrival density at the second stop. -/
noncomputable def generalizedBusTerm (p : ℝ → ℝ) (d d₂ vW vB tW : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tW, p (correctedArrivalTime d₂ vW vB t) * ((d - d₂) / vB + t)

/-- Unfolding lemma for `generalizedBusTerm`. -/
theorem generalizedBusTerm_def (p : ℝ → ℝ) (d d₂ vW vB tW : ℝ) :
    generalizedBusTerm p d d₂ vW vB tW =
      ∫ t in (0 : ℝ)..tW, p (correctedArrivalTime d₂ vW vB t) * ((d - d₂) / vB + t) := by
  unfold generalizedBusTerm; rfl

/-- Generalized no-bus term using the shifted arrival density `p(t - d₂ / vB + d₂ / vW)` and
the corrected remaining walking distance `d - d₂`. -/
noncomputable def generalizedNoBusTerm (p : ℝ → ℝ) (d d₂ vW vB tW : ℝ) : ℝ :=
  (1 - ∫ t in (0 : ℝ)..tW, p (correctedArrivalTime d₂ vW vB t)) * ((d - d₂) / vW + tW)

/-- Unfolding lemma for `generalizedNoBusTerm`. -/
theorem generalizedNoBusTerm_def (p : ℝ → ℝ) (d d₂ vW vB tW : ℝ) :
    generalizedNoBusTerm p d d₂ vW vB tW =
      (1 - ∫ t in (0 : ℝ)..tW, p (correctedArrivalTime d₂ vW vB t)) * ((d - d₂) / vW + tW) := by
  unfold generalizedNoBusTerm; rfl

/-- Combined generalized left-hand side of Equation 4 incorporating both the shifted arrival
density `p(t - d₂ / vB + d₂ / vW)` and the corrected remaining distance `d - d₂`. -/
noncomputable def generalizedEqFourLhs (p : ℝ → ℝ) (d d₂ vW vB tW : ℝ) : ℝ :=
  generalizedBusTerm p d d₂ vW vB tW + generalizedNoBusTerm p d d₂ vW vB tW

/-- Unfolding lemma for `generalizedEqFourLhs`. -/
theorem generalizedEqFourLhs_def (p : ℝ → ℝ) (d d₂ vW vB tW : ℝ) :
    generalizedEqFourLhs p d d₂ vW vB tW =
      generalizedBusTerm p d d₂ vW vB tW + generalizedNoBusTerm p d d₂ vW vB tW := by
  unfold generalizedEqFourLhs; rfl

/-- Generalized expected travel time from the first bus stop when walking distance `d₂` to the
second stop and waiting up to duration `tW` under stop-1 bus arrival density `p`. -/
noncomputable def generalizedExpectedTime (p : ℝ → ℝ) (d d₂ vW vB tW : ℝ) : ℝ :=
  d₂ / vW + generalizedEqFourLhs p d d₂ vW vB tW

/-- Unfolding lemma for `generalizedExpectedTime`. -/
theorem generalizedExpectedTime_def (p : ℝ → ℝ) (d d₂ vW vB tW : ℝ) :
    generalizedExpectedTime p d d₂ vW vB tW =
      d₂ / vW + generalizedEqFourLhs p d d₂ vW vB tW := by
  unfold generalizedExpectedTime; rfl

/-- Additional expected waiting time `∫_0^{d₂ / vW} (1 / tB) * ((tB - t) - (d₂ - vW * t) / vW) dt`
from Section `Residual term` when a bus passes while the mathematician is walking to the second
bus stop under uniform arrivals on `[0, tB]` with period `tB`. -/
noncomputable def uniformResidualTerm (d₂ vW tB : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(d₂ / vW), (1 / tB) * ((tB - t) - (d₂ - vW * t) / vW)

/-- Unfolding lemma for `uniformResidualTerm`. -/
theorem uniformResidualTerm_def (d₂ vW tB : ℝ) :
    uniformResidualTerm d₂ vW tB =
      ∫ t in (0 : ℝ)..(d₂ / vW), (1 / tB) * ((tB - t) - (d₂ - vW * t) / vW) := by
  unfold uniformResidualTerm; rfl

/-- Total corrected expected travel time including the uniform residual waiting-time term. -/
noncomputable def totalCorrectedExpectedTime (p : ℝ → ℝ) (d d₂ vW vB tB tW : ℝ) : ℝ :=
  generalizedExpectedTime p d d₂ vW vB tW + uniformResidualTerm d₂ vW tB

/-- Unfolding lemma for `totalCorrectedExpectedTime`. -/
theorem totalCorrectedExpectedTime_def (p : ℝ → ℝ) (d d₂ vW vB tB tW : ℝ) :
    totalCorrectedExpectedTime p d d₂ vW vB tB tW =
      generalizedExpectedTime p d d₂ vW vB tW + uniformResidualTerm d₂ vW tB := by
  unfold totalCorrectedExpectedTime; rfl

/-- Expected travel time when waiting at the first bus stop up to duration `tW` and walking the
entire distance `d` if no bus arrives within `tW`. -/
noncomputable def waitAtStopOneExpectedTime (p : ℝ → ℝ) (d vW vB tW : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tW, p t * (d / vB + t)) +
    (1 - ∫ t in (0 : ℝ)..tW, p t) * (d / vW + tW)

/-- Unfolding lemma for `waitAtStopOneExpectedTime`. -/
theorem waitAtStopOneExpectedTime_def (p : ℝ → ℝ) (d vW vB tW : ℝ) :
    waitAtStopOneExpectedTime p d vW vB tW =
      (∫ t in (0 : ℝ)..tW, p t * (d / vB + t)) +
        (1 - ∫ t in (0 : ℝ)..tW, p t) * (d / vW + tW) := by
  unfold waitAtStopOneExpectedTime; rfl

/-- Pathwise arrival time at the destination when waiting at the first bus stop for a bus arriving
at stop 1 at time `t₁` (with walking fallback `d / vW`). -/
noncomputable def pathwiseStopOneTime (d vW vB t₁ : ℝ) : ℝ :=
  min (d / vW) (t₁ + d / vB)

/-- Unfolding lemma for `pathwiseStopOneTime`. -/
theorem pathwiseStopOneTime_def (d vW vB t₁ : ℝ) :
    pathwiseStopOneTime d vW vB t₁ = min (d / vW) (t₁ + d / vB) := by
  unfold pathwiseStopOneTime; rfl

/-- Pathwise arrival time at the destination when walking distance `d₂` to the second bus stop:
if the first bus reaches stop 2 at `t₁ + d₂ / vB ≥ d₂ / vW`, the mathematician boards it at stop 2
and arrives at `t₁ + d / vB`; otherwise the first bus passes en route and the mathematician
catches the periodic next bus arriving at stop 1 at `t₁ + tB` (with walking fallback `d / vW`). -/
noncomputable def pathwiseStopTwoTime (d d₂ vW vB tB t₁ : ℝ) : ℝ :=
  if d₂ / vW ≤ t₁ + d₂ / vB then
    min (d / vW) (t₁ + d / vB)
  else
    min (d / vW) (t₁ + tB + d / vB)

/-- Unfolding lemma for `pathwiseStopTwoTime`. -/
theorem pathwiseStopTwoTime_def (d d₂ vW vB tB t₁ : ℝ) :
    pathwiseStopTwoTime d d₂ vW vB tB t₁ =
      if d₂ / vW ≤ t₁ + d₂ / vB then
        min (d / vW) (t₁ + d / vB)
      else
        min (d / vW) (t₁ + tB + d / vB) := by
  unfold pathwiseStopTwoTime; rfl

end Papers.arxiv_0803_3106
