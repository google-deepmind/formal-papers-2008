# On Base Station Localization for State Estimation over Lossy Networks (`arXiv:0809.4089v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ufuk Topcu, Kenneth Hsu, and Kameshwar Poolla, *On Base Station
Localization for State Estimation over Lossy Networks* (`arXiv:0809.4089v1`, 2008-09-24).

## Formalization Notes

The notes below record two minor mathematical statement discrepancies identified while formalizing
Ufuk Topcu, Kenneth Hsu, and Kameshwar Poolla, *On Base Station Localization for State Estimation
over Lossy Networks* (`arXiv:0809.4089v1`, 2008-09-24,
`base_station.tex`). Both discrepancies are
internal typographic transpositions resolved by the manuscript's own proofs and probability tables.
Each entry cites the exact compiled LaTeX location in `arXiv:0809.4089v1`, provides compiling Lean
counterexamples on positive-definite Kalman systems satisfying every standing assumption of the
paper, and identifies the amended statements proved in the formalization.

---

### 1. Section 3.2.1 (Unnumbered Expected-Covariance Display): Transposed $M_1$ and $M_2$ Coefficients

- **Source location:** `base_station.tex` (`arXiv:0809.4089v1`),
  Section 3.2.1 (*Vector-valued Measurements, Same Covariances*), unnumbered display equation,
  lines 129–132:
  $$\mathbf{E}[P_{k+1} \mid P_k] = S - f(d) f(1 - d) M_1 - \bigl(f(d) - 2 f(d) f(1 - d) + f(1 - d)\bigr) M_2.$$
- **Statement discrepancy:** Immediately above (`base_station.tex:108–115`), the probability table
  shows that $P_{k+1}$ takes the value $S - M_2$ when both sensor packets arrive (probability
  $f(d) f(1 - d)$), $S - M_1$ when exactly one sensor packet arrives (probability
  $f(d) - 2 f(d) f(1 - d) + f(1 - d)$), and $S$ when both packets are lost (probability
  $(1 - f(d))(1 - f(1 - d))$). Summing values times probabilities yields
  $$\mathbf{E}[P_{k+1} \mid P_k] = S - f(d) f(1 - d) M_2 - \bigl(f(d) - 2 f(d) f(1 - d) + f(1 - d)\bigr) M_1,$$
  which is the formula $J_{k+1}(d)$ subsequently written and differentiated in the proof of
  Proposition 1 (`base_station.tex:146–149`). In lines 130–131, the symbols $M_1$ and $M_2$ are
  interchanged.
- **Counterexamples (`HomogeneousTwoSensor.lean`, `Examples.lean`):**
  - `Papers.arxiv_0809_4089.homogExpectedCov_ne_swapped_witness` (`Fin 1` state and measurement spaces,
    $A = Q = P = C = R = 1$, $f(x) = e^{-x}$, $d = 0 \in [0, 1]$) and
  - `Papers.arxiv_0809_4089.homogExpectedCov_ne_swapped_fin_two_witness` (`Fin 2` state and measurement
    spaces, $A = Q = P = C = R = I_2$, $f(x) = e^{-x}$, $d = 0 \in [0, 1]$)
  verify all standing positive-definiteness and arrival-profile hypotheses ($P \succ 0$,
  $Q \succ 0$, $R \succ 0$, invertible $A$, $C \neq 0$, smooth convex antitone
  $f : [0, 1] \to [0, 1]$ with $f(0) = 1$) and prove that `expectedErrorCov` strictly differs from
  the expression with $M_1$ and $M_2$ swapped.
- **Amended statements (`HomogeneousTwoSensor.lean`):**
  - `Papers.arxiv_0809_4089.expectedErrorCov_homog_eq` proves that for all $P \succeq 0$ and $R \succ 0$,
    `expectedErrorCov` equals `homogExpectedCov`, i.e.
    $S - f(d) f(1 - d) M_2 - (f(d) - 2 f(d) f(1 - d) + f(1 - d)) M_1$.
  - Proposition 1 and Corollary 1 hold as stated
    for `expectedErrorCov` (`Papers.arxiv_0809_4089.concaveOn_expectedErrorCov_homog_of_deriv2`,
    `Papers.arxiv_0809_4089.isLeast_expectedErrorCov_homog_zero_and_one_of_deriv2`).

---

### 2. Section 3.2.2, Lemma 1: Reversed Loewner Inequality Sign

- **Source location:** `base_station.tex` (`arXiv:0809.4089v1`),
  Section 3.2.2 (*Scalar-valued Measurements, Same Covariances*), Lemma 1,
  line 201 (and cited in the proof of Proposition 2 at line 299):
  > Then, $M_0 - M_1 - M_2 \succeq 0$.
- **Statement discrepancy:** Under Loewner ordering ($X \succeq Y$ iff $X - Y$ is positive
  semidefinite, `base_station.tex:27–28`), the joint two-sensor covariance reduction $M_0$ is
  subadditive relative to the sum $M_1 + M_2$ of the individual single-sensor reductions:
  $$M_0 - M_1 - M_2 = -\frac{t\bigl(t(r_1 + r_2) + 2 r_1 r_2\bigr)}{\bigl(t(r_1 + r_2) + r_1 r_2\bigr)(t + r_1)(t + r_2)}\, A P_k C^* C P_k A^* \preceq 0,$$
  where $t = C P_k C^* \ge 0$ and $r_1 = R_1 > 0$, $r_2 = R_2 > 0$. Indeed, the manuscript's own
  proof (`base_station.tex:234–253`) factors $M_0 - M_1 - M_2 = A P_k C^* H C P_k A^*$ and proves
  that $H$ has a positive denominator and a nonpositive numerator ($H \le 0$), which yields
  $M_0 - M_1 - M_2 \preceq 0$ (equivalently $M_1 + M_2 - M_0 \succeq 0$). Moreover, in the proof of
  Proposition 2 (`base_station.tex:293–301`), the third term of $J_{k+1}''(d)$ is
  $-2 f'(d) f'(1 - d) (M_1 + M_2 - M_0)$; since $f'(d) \le 0$ and $f'(1 - d) \le 0$, one has
  $-2 f'(d) f'(1 - d) \le 0$, so $M_1 + M_2 - M_0 \succeq 0$ ($M_0 - M_1 - M_2 \preceq 0$) is the
  direction required for $J_{k+1}''(d) \preceq 0$.
- **Counterexamples (`ScalarTwoSensor.lean`, `Examples.lean`):**
  - `Papers.arxiv_0809_4089.not_posSemidef_scalarSensorCovBoth_sub_witness` (`Fin 1` state space,
    $A = Q = P = C = R_1 = R_2 = 1$, giving $M_0 - M_1 - M_2 = -\frac{1}{3} I_1 \not\succeq 0$) and
  - `Papers.arxiv_0809_4089.not_posSemidef_scalarSensorCovBoth_sub_fin_two_witness` (`Fin 2` Schur-stable
    state space with distinct eigenvalues $\frac{1}{2}, \frac{1}{3}$ inside the unit disk,
    $C = [1\;\;1]$, $P = Q = I_2$, and unequal noise covariances $R_1 = 2$, $R_2 = 1$)
  satisfy all standing assumptions ($P \succ 0$, $Q \succ 0$, $R_1, R_2 \succ 0$) and prove
  $\neg (M_0 - M_1 - M_2).\mathrm{PosSemidef}$.
- **Amended statements (`ScalarTwoSensor.lean`):**
  - `Papers.arxiv_0809_4089.scalarSensorCovBoth_sub_eq_smul`,
    `Papers.arxiv_0809_4089.scalarSensorCovBoth_sub_le_zero`, and
    `Papers.arxiv_0809_4089.posSemidef_scalarSensorCov_sum_sub_both` establish the exact rank-one
    factorization and $M_0 - M_1 - M_2 \preceq 0$ ($M_1 + M_2 - M_0 \succeq 0$) for all
    $P \succeq 0$ and $R_1, R_2 \succ 0$.
  - Using this amended Lemma 1 inequality, Proposition 2 and Corollary 2 hold without modification
    (`Papers.arxiv_0809_4089.concaveOn_expectedErrorCov_scalar_of_deriv2`,
    `Papers.arxiv_0809_4089.isLeast_expectedErrorCov_scalar_zero_or_one_of_deriv2`,
    `Papers.arxiv_0809_4089.isLeast_expectedErrorCov_scalar_one_of_le_of_deriv2`).

## Source & Attribution

- **Title:** *On Base Station Localization for State Estimation over Lossy Networks*
- **Authors:** Ufuk Topcu, Kenneth Hsu, and Kameshwar Poolla (Department of Mechanical Engineering,
  University of California at Berkeley)
- **Copyright:** Copyright © 2008 Ufuk Topcu, Kenneth Hsu, and Kameshwar Poolla (retained under the
  source license below)
- **Source:** https://arxiv.org/abs/0809.4089 (`arXiv:0809.4089v1`, submitted 2008-09-24; compiled
  from `main1.tex`)
- **Source Paper License:** Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties:** The original work is licensed without warranties of any kind, as
  set forth in Sections 5–6 of https://creativecommons.org/licenses/by/3.0/legalcode.
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv-0809.4089.lean` and
  `Papers/arxiv-0809.4089/*.lean`, together with `README.md`, constitute an
  AI-generated formalization adapted from the `arXiv:0809.4089v1` preprint. Mathematical
  definitions, propositions, lemmas, corollaries, proofs, and illustrative examples have been
  translated and verified in Lean 4, with two minor typographic discrepancies repaired and
  documented in `## Formalization Notes`. No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope

- **Compiled source coverage:** Formalizes every formalizable definition, display identity, lemma,
  proposition, corollary, illustrative example, and planar three-sensor counterexample along the
  active `\input` tree of `main1.tex` (`abstract.tex`, `intro.tex`, `preliminaries.tex`,
  `base_station.tex`, `general.tex`, `conclusion.tex`, and `examples/{ex1,ex2,ex3}.tex`, stopping
  at `\end{document}`; `% \input{notation.tex}` is commented out in `main1.tex:89`).
- **Narrative and empirical prose:** Section 1 (`intro.tex`), lines 10–26 of Section 4
  (`general.tex`, qualitative simulation remarks on $N$ collinear sensors without a formal theorem),
  and Section 5 (`conclusion.tex`) contain narrative commentary only.

## Module Overview & Source Mapping

All declarations below live in `namespace Papers.arxiv_0809_4089`.

| Source section (`arXiv:0809.4089v1`) | Module | Key Lean declarations | Status |
|:--- |:--- |:--- |:--- |
| Matrix Loewner order, entrywise second derivatives, Boyd–Vandenberghe concavity criterion, and endpoint minimization (`base_station.tex:27–28, 155–178, 285–311`) | [`LoewnerConcavity.lean`](Papers/arxiv_0809_4089/LoewnerConcavity.lean) | `Papers.arxiv_0809_4089.concaveOn_matrix_iff_forall_dotProduct_mulVec`, `Papers.arxiv_0809_4089.entryDerivWithin2`, `Papers.arxiv_0809_4089.concaveOn_matrix_of_entryDerivWithin2_nonpos`, `Papers.arxiv_0809_4089.twoSensorMatrixCombo`, `Papers.arxiv_0809_4089.concaveOn_twoSensorMatrixCombo_of_deriv2`, `Papers.arxiv_0809_4089.concaveOn_twoSensorMatrixCombo`, `Papers.arxiv_0809_4089.fromRows_transpose_mul_fromBlocks_inv_mul_fromRows`, `Papers.arxiv_0809_4089.isLeast_Icc_zero_and_one_of_concaveOn_of_eq` | Faithful / Generalizes |
| Sec. 2.1, Kalman filtering & multi-sensor stacking (`preliminaries.tex:13–70`, Eq. (1)–(2)) | [`PacketLossKalman.lean`](Papers/arxiv_0809_4089/PacketLossKalman.lean) | `Papers.arxiv_0809_4089.predictorKalmanGain`, `Papers.arxiv_0809_4089.predictorStateStep`, `Papers.arxiv_0809_4089.isLeast_range_linearPredictorErrorCov`, `Papers.arxiv_0809_4089.linearPredictorErrorCov_eq_kalmanCovarianceStep_iff`, `Papers.arxiv_0809_4089.predictorStateSeq_error_of_isGaussianRealization`, `Papers.arxiv_0809_4089.sensorBlkCol`, `Papers.arxiv_0809_4089.sensorBlkDiag`, `Papers.arxiv_0809_4089.vecCov_stackedSensorNoise` | Faithful |
| Sec. 2.2, Kalman filtering with packet losses (`preliminaries.tex:76–106`) | [`PacketLossKalman.lean`](Papers/arxiv_0809_4089/PacketLossKalman.lean) | `Papers.arxiv_0809_4089.subsetSensorObs`, `Papers.arxiv_0809_4089.subsetSensorNoise`, `Papers.arxiv_0809_4089.packetKalmanGain`, `Papers.arxiv_0809_4089.packetKalmanStateStep`, `Papers.arxiv_0809_4089.packetKalmanCovStep`, `Papers.arxiv_0809_4089.packetKalmanCovStep_orderEmbOfFin`, `Papers.arxiv_0809_4089.packetKalmanCovStep_mono_subset` | Faithful |
| Sec. 3.1 & 3.2, Bernoulli arrivals, conditional expected error covariance, and collinear clamping (`base_station.tex:13–84`) | [`PacketLossKalman.lean`](Papers/arxiv_0809_4089/PacketLossKalman.lean), [`Examples.lean`](Papers/arxiv_0809_4089/Examples.lean) | `Papers.arxiv_0809_4089.packetSubsetProb`, `Papers.arxiv_0809_4089.packetGainWeight`, `Papers.arxiv_0809_4089.expectedErrorCov`, `Papers.arxiv_0809_4089.expectedErrorCov_eq_sub_sum_packetGainWeight`, `Papers.arxiv_0809_4089.expectedErrorCov_fin_two_clamp_Icc_le`, `Papers.arxiv_0809_4089.integral_packetKalmanCovStep_eq_expectedErrorCov`, `Papers.arxiv_0809_4089.exists_bernoulliArrival_realization`, `Papers.arxiv_0809_4089.expectedErrorCov_antitone` | Faithful / Generalizes |
| Sec. 3.2.1, Homogeneous vector-valued two-sensor case: probability table, unnumbered expected-covariance display, Proposition 1, and Corollary 1 (`base_station.tex:90–179`) | [`HomogeneousTwoSensor.lean`](Papers/arxiv_0809_4089/HomogeneousTwoSensor.lean) | `Papers.arxiv_0809_4089.homogSensorCovOne`, `Papers.arxiv_0809_4089.homogSensorCovTwo`, `Papers.arxiv_0809_4089.homogExpectedCov`, `Papers.arxiv_0809_4089.expectedErrorCov_homog_eq`, `Papers.arxiv_0809_4089.homogExpectedCov_ne_swapped_witness`, `Papers.arxiv_0809_4089.entryDerivWithin2_homogExpectedCov`, `Papers.arxiv_0809_4089.concaveOn_expectedErrorCov_homog_of_deriv2`, `Papers.arxiv_0809_4089.concaveOn_expectedErrorCov_homog`, `Papers.arxiv_0809_4089.isLeast_expectedErrorCov_homog_zero_and_one_of_deriv2`, `Papers.arxiv_0809_4089.isLeast_range_expectedErrorCov_homog_zero_and_one` | Faithful / Generalizes / Repaired (see `## Formalization Notes`) |
| Sec. 3.2.2, Scalar measurements with heterogeneous noise covariances: Lemma 1, Proposition 2, and Corollary 2 (`base_station.tex:185–311`) | [`ScalarTwoSensor.lean`](Papers/arxiv_0809_4089/ScalarTwoSensor.lean) | `Papers.arxiv_0809_4089.scalarSensorCovBoth`, `Papers.arxiv_0809_4089.scalarSensorCovOne`, `Papers.arxiv_0809_4089.scalarSensorCovTwo`, `Papers.arxiv_0809_4089.scalarSensorCovBoth_sub_eq_smul`, `Papers.arxiv_0809_4089.scalarSensorCovBoth_sub_le_zero`, `Papers.arxiv_0809_4089.not_posSemidef_scalarSensorCovBoth_sub_witness`, `Papers.arxiv_0809_4089.entryDerivWithin2_scalarExpectedCov`, `Papers.arxiv_0809_4089.concaveOn_expectedErrorCov_scalar_of_deriv2`, `Papers.arxiv_0809_4089.concaveOn_expectedErrorCov_scalar`, `Papers.arxiv_0809_4089.isLeast_expectedErrorCov_scalar_zero_or_one_of_deriv2`, `Papers.arxiv_0809_4089.isLeast_expectedErrorCov_scalar_one_of_le_of_deriv2`, `Papers.arxiv_0809_4089.isLeast_range_expectedErrorCov_scalar_zero_or_one` | Faithful / Generalizes / Repaired (see `## Formalization Notes`) |
| Sec. 3.2.3, Exponential arrival example $f(d) = e^{-d}$ and trace comparison (`base_station.tex:318–345`, `examples/ex1.tex`) | [`Examples.lean`](Papers/arxiv_0809_4089/Examples.lean) | `Papers.arxiv_0809_4089.expArrivalProfile`, `Papers.arxiv_0809_4089.trace_le_of_le`, `Papers.arxiv_0809_4089.trace_lt_of_le_of_ne`, `Papers.arxiv_0809_4089.expectedErrorCov_exp_zero_le_half`, `Papers.arxiv_0809_4089.trace_expectedErrorCov_exp_zero_lt_half`, `Papers.arxiv_0809_4089.exampleTwoStateA`, `Papers.arxiv_0809_4089.norm_lt_one_of_mem_spectrum_exampleTwoStateA`, `Papers.arxiv_0809_4089.exampleTwoState_joint_nonvacuity` | Faithful |
| Sec. 4, Planar equilateral-triangle three-sensor centroid local minimum and non-sensor global optimum (`general.tex:28–42`, `examples/ex3.tex`) | [`Examples.lean`](Papers/arxiv_0809_4089/Examples.lean) | `Papers.arxiv_0809_4089.spatialExpectedErrorCov`, `Papers.arxiv_0809_4089.equilateralSensors`, `Papers.arxiv_0809_4089.equilateralCentroid`, `Papers.arxiv_0809_4089.nonempty_interior_convexHull_equilateralSensors`, `Papers.arxiv_0809_4089.packetCovReduction_equilateral`, `Papers.arxiv_0809_4089.isStrictLocalMin_equilateralCentroid`, `Papers.arxiv_0809_4089.isLocalMin_equilateralCentroid`, `Papers.arxiv_0809_4089.equilateralCentroid_lt_sensor`, `Papers.arxiv_0809_4089.exists_nonSensor_isLeast_equilateral` | Faithful |

## Joint Non-Vacuity & Benchmark Witnesses

- **Two-state Schur-stable benchmark (`Papers.arxiv_0809_4089.exampleTwoState_joint_nonvacuity` in [`Examples.lean`](Papers/arxiv_0809_4089/Examples.lean)):** Instantiates $A = \begin{bmatrix} 1/2 & 1/4 \\ 0 & 1/3 \end{bmatrix}$ (whose complex eigenvalues $1/2$ and $1/3$ lie strictly inside the unit disk, `Papers.arxiv_0809_4089.norm_lt_one_of_mem_spectrum_exampleTwoStateA`), $C = \begin{bmatrix} 1 & 1 \end{bmatrix}$, $P = Q = I_2$, exponential packet-arrival profile $f(d) = e^{-d}$, and both homogeneous ($R_1 = R_2 = 1$) and heterogeneous ($R_1 = 2$, $R_2 = 1$) measurement-noise covariances, simultaneously verifying the hypotheses and conclusions of Proposition 1, Corollary 1, amended Lemma 1, Proposition 2, Corollary 2, and strict midpoint trace domination $\mathrm{tr}(J(0)) < \mathrm{tr}(J(1/2))$.
- **Planar equilateral-triangle three-sensor configuration (`Papers.arxiv_0809_4089.isStrictLocalMin_equilateralCentroid` and `Papers.arxiv_0809_4089.exists_nonSensor_isLeast_equilateral` in [`Examples.lean`](Papers/arxiv_0809_4089/Examples.lean)):** Instantiates three sensors at the vertices of a side-$0.5$ equilateral triangle in `EuclideanSpace ℝ (Fin 2)` (whose convex hull has nonempty interior containing the centroid) with $P_k = I$, $C_i = 0.6$, $R_i = 1$, and $f(d) = e^{-d}$, proving both that the centroid is a strict local minimum of the expected error covariance and that every global minimizer over the convex hull or over $\mathbb{R}^2$ lies strictly outside the sensor vertex set.
