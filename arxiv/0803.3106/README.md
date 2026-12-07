# A Note on Walk versus Wait: Lazy Mathematician Wins

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ramnik Arora's note *A Note on Walk versus Wait: Lazy Mathematician Wins* (`arXiv:0803.3106v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Note on Walk versus Wait: Lazy Mathematician Wins*
- **Author(s)**: Ramnik Arora
- **Copyright**: Copyright © 2008 Ramnik Arora (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0803.3106 (`arXiv:0803.3106v1`); arXiv math.HO (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This formalization covers all definitions, algebraic identities, change-of-variables formulas, closed-form interval integrals, and dominance conclusions in `arXiv:0803.3106v1` under standard Lean axioms:

1. **Introduction (`main.tex` lines 73–81)**: Formalizes the baseline expressions `originalExpectedTime` and `originalEqFourLhs` reproduced from Chen, Kominers, and Sinnott (`arXiv:0801.0297`).
2. **Distance (`main.tex` lines 83–91)**: Proves in `originalEqFourLhs_sub_distanceCorrectedEqFourLhs` and `distance_overcount_pos` that using total distance `d` instead of remaining distance `d - d₂` in the no-bus branch overcounts expected travel time by `(1 - ∫_0^{tW} p(t) dt) * (d₂ / vW)`.
3. **Time (`main.tex` lines 93–100)**: Proves in `bus_arrival_at_stop_two_iff` and `stop_two_waiting_prob_eq_shifted_integral` that a bus reaches the second stop after waiting time `t` if and only if it arrived at the first stop at `correctedArrivalTime d₂ vW vB t = t - d₂ / vB + d₂ / vW`, shifting the waiting-time density to `p(t - d₂ / vB + d₂ / vW)`.
4. **Generalisation (`main.tex` lines 102–111)**: Formulates `generalizedBusTerm` and `generalizedEqFourLhs` for general arrival densities `p`, establishes the change-of-variables identity `generalizedBusTerm_change_of_variables`, and specializes to `TauCeti.Probability.uniformPDFReal 0 tB` in `generalizedBusTerm_uniform` and `generalizedEqFourLhs_uniform`.
5. **Residual term & Dominance (`main.tex` lines 113–135)**: Evaluates `uniformResidualTerm` in closed form as `(d₂ / vW) * (1 - d₂ / (vW * tB))` (`uniformResidualTerm_eq_one_sub`), proves its strict positivity under `0 < d₂ / vW < tB` (`uniformResidualTerm_pos`), characterizes when a bus passes en route (`bus_passes_en_route_iff`), and proves both pathwise (`lazy_mathematician_dominates_pathwise`, `lazy_mathematician_strictly_better_when_passed`) and expected-time (`lazy_mathematician_wins_corrected_uniform`) dominance of waiting at the first bus stop under the full corrected model.

## File Map

| Module / File | Content |
|:--- |:--- |
| `Papers/arxiv_0803_3106/Model.lean` | Kinematic travel times, original expressions, and corrected/generalized definitions |
| `Papers/arxiv_0803_3106/Corrections.lean` | Distance overcount, arrival-time shift, change of variables, and uniform specialization |
| `Papers/arxiv_0803_3106/ResidualAndMain.lean` | Residual waiting-time integral evaluation, positivity, and lazy-mathematician dominance |

## Formalization Notes

- **En-route bus-passing condition (Section `Residual term`, `main.tex` lines 129–130)**: The text remarks that if `d₂ / vW < tB` fails, the bus will necessarily pass the mathematician before arrival. Because a bus arriving at the first stop at time `t₁` requires travel time `d₂ / vB` to reach the second stop, it passes before the second stop iff `t₁ + d₂ / vB < d₂ / vW` (`bus_passes_en_route_iff`). Guaranteeing that every bus with `t₁ ≤ tB` reaches the second stop at or before the mathematician therefore requires the strengthened hypothesis `tB ≤ d₂ / vW - d₂ / vB` (`bus_passes_before_stop_two_of_ge`) rather than `tB ≤ d₂ / vW` alone (`bus_passes_naive_threshold_counterexample` verifies that when `d₂ = 1`, `vW = 1`, `vB = 2`, and `tB = t₁ = 3 / 4`, we have `tB ≤ d₂ / vW = 1` yet `t₁ + d₂ / vB = 5 / 4 > 1`). This local refinement does not affect the residual integral or any main dominance theorem.
- **Uniform support-containment guard (Sections `Time` and `Generalisation`, `main.tex` lines 93–111)**: When specializing the shifted density `p (t - d₂ / vB + d₂ / vW)` to `TauCeti.Probability.uniformPDFReal 0 tB`, the exact closed-form uniform identities (`uniform_stop_two_waiting_prob`, `generalizedBusTerm_uniform`, `generalizedEqFourLhs_uniform`, `generalizedExpectedTime_sub_waitAtStopOneExpectedTime_uniform`, and `totalCorrectedExpectedTime_sub_waitAtStopOneExpectedTime_uniform`) explicitly include the domain hypotheses `0 ≤ tW`, `0 ≤ d₂ / vW - d₂ / vB`, and `tW + d₂ / vW - d₂ / vB ≤ tB` so that the shifted waiting interval `[d₂ / vW - d₂ / vB, tW + d₂ / vW - d₂ / vB]` lies inside `[0, tB]`. By contrast, the main dominance theorem `lazy_mathematician_wins_corrected_uniform` drops the upper support guard `tW + d₂ / vW - d₂ / vB ≤ tB` and holds for all `0 ≤ tW` under the standing non-negative distance hypothesis `0 ≤ d` (witnessed beyond the unshifted support window by `intended_domain_nonvacuous_large_wait`).
- **Uniform density notation typo (Section `Generalisation`, `main.tex` line 105)**: Line 105 prints `1 / t_d` in prose where the uniform stop-1 arrival density `1 / t_b` used throughout the rest of the note (`main.tex` lines 76, 80, 121, 125, and 129) is intended; the formalization consistently uses `tB` (`uniformPDFReal 0 tB`).
