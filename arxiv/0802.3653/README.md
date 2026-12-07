# A Note on Walking Versus Waiting (`arXiv:0802.3653v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anthony B. Morton's paper *A Note on Walking Versus Waiting* (`arXiv:0802.3653v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Hazard-rate reconstruction hypotheses (`main.tex`, line 139, `arXiv:0802.3653v1`)**:
   - **Compiled source claim**: Any nonnegative real measurable function $\lambda(t)$ on $(0, T)$ (for $T \in \mathbb{R}_+ \cup \{\infty\}$) can be the appearance rate of a bus arrival time probability density $p(t)$ (with $p(t) = R(t) = 0$ for $t \ge T$ when $T$ is finite).
   - **Clarification needed for formalization**: For $p(t) = \lambda(t)\exp\!\left(-\int_0^t \lambda(\tau)\,\mathrm{d}\tau\right)$ to be well-defined and integrate to $1$ on $(0, T)$, $\lambda$ must be locally integrable on $[0, T)$ and satisfy the diverging cumulative-hazard condition $\int_0^T \lambda(\tau)\,\mathrm{d}\tau = \infty$ (equivalently, $\lim_{t \to T^-} \exp(-\int_0^t \lambda(\tau)\,\mathrm{d}\tau) = 0$). Without diverging cumulative hazard, any continuous/AC survival function $R(t) = \exp(-\int_0^t \lambda(\tau)\,\mathrm{d}\tau)$ stays bounded away from $0$ as $t \to T^-$, preventing $\int_0^T p(\tau)\,\mathrm{d}\tau = 1$ (for $T = \infty$ this leaves a nonzero defect probability at infinity; for finite $T$ an integrable hazard places positive mass at $t \ge T$, forcing a jump discontinuity rather than $R(t) = 0$ on $[T, \infty)$). Without local integrability near $0$, $\int_0^t \lambda(\tau)\,\mathrm{d}\tau$ can already diverge for all $t > 0$ (e.g., $\lambda(t) = 1/t$).
   - **Verified formalization and counterexamples (`Papers/arxiv-0802.3653/ProbabilityAndHazard.lean`)**:
     - Positive reconstruction theorems proved under these hypotheses: `isArrivalDensity_hazardDensity_of_tendsto_atTop` ($T = \infty$) and `isArrivalDensity_truncatedHazardDensity` (finite $T > 0$).
     - Counterexample for $T = \infty$ (`no_isArrivalDensity_of_appearanceRate_exp_neg`): $\lambda(t) = e^{-t}$ is smooth, nonnegative, and measurable on $(0, \infty)$ with $\int_0^\infty e^{-t}\,\mathrm{d}t = 1 < \infty$, and no arrival probability density $p$ with $R(t) > 0$ on $[0, \infty)$ has appearance rate $e^{-t}$.
     - Counterexample for $T = 1$ (`no_isArrivalDensity_of_appearanceRate_const_one_Ioo`): $\lambda(t) = 1$ is bounded, nonnegative, and measurable on $(0, 1)$ with $\int_0^1 1\,\mathrm{d}t = 1 < \infty$, and no arrival probability density $p$ with $R(t) > 0$ on $[0, 1)$ and $p(t) = 0$ on $[1, \infty)$ has appearance rate $1$ on $(0, 1)$.

## Axioms

All theorems in this formalization are proved using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, `admit`, or custom `axiom` declarations.

## Source & Attribution

- **Title**: *A Note on Walking Versus Waiting*
- **Author(s)**: Anthony B. Morton
- **Copyright**: Copyright © 2008 Anthony B. Morton (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0802.3653 (`arXiv:0802.3653v1`); arXiv math.HO (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The formalization covers all definitions, calculus identities, measure-theoretic probability interpretations, distribution analyses, and intermediate-stop optimization results of `arXiv:0802.3653v1` (equations `(1)`–`(23)` and surrounding claims), parameterized by journey distance $d$, walking speed $v_w$, bus speed $v_b$, bus arrival probability density $p(t)$, and en-route catching probability $P_C$:

1. **Single-Stop Model, Measure Bridges & Hazard Reconstruction**:
   - Expected overall travel time $E[T_t](T_W)$ under Strategy C (wait up to $T_W$, then walk), its boundary limits $E[T_t](0) = d/v_w$ (Strategy B) and $\lim_{T_W \to \infty} E[T_t](T_W) = d/v_b + \int_0^\infty \tau p(\tau)\,\mathrm{d}\tau = E_A[T_t]$ (Strategy A), and the A-vs-B comparison criterion $\mathbb{E}[T] \le T_\delta = d/v_w - d/v_b$.
   - Canonical measure bridges identifying the induced arrival probability measure `arrivalMeasure p`, Lebesgue expectations of `strategyCTravelTime`, the complementary CDF $1 - \mathrm{cdf}(\mu, t)$, and the cumulative-hazard derivative $\frac{\mathrm{d}}{\mathrm{d}t}(-\log(1 - \mathrm{cdf}(\mu, t)))$.
   - General hazard-rate reconstruction from any nonnegative locally interval-integrable hazard rate $\lambda$ with diverging cumulative hazard $\int_0^T \lambda(\tau)\,\mathrm{d}\tau = \infty$ (both for $T = \infty$ and finite $T$), together with counterexamples documenting why those two hypotheses are necessary on line 139 of `main.tex` (see `## Formalization Notes`).
   - First derivative $\frac{\partial}{\partial T_W} E[T_t] = R(T_W) - T_\delta p(T_W)$, stationarity condition $\lambda(T_W) = 1/T_\delta$, and second-derivative identity $\frac{\partial^2}{\partial T_W^2} E[T_t] = -T_\delta p(T_W)\frac{\lambda'(T_W)}{\lambda(T_W)} = -T_\delta^2 p(T_W)\lambda'(T_W)$ classifying stationary points as minima when $\lambda'(T_W) < 0$ and maxima when $\lambda'(T_W) > 0$.
2. **Hazard Monotonicity, Uniform Arrivals & Exponential Arrivals**:
   - Global reduction showing that whenever $\lambda$ is strictly increasing on $(a, b)$, $(0, \infty)$, or bounded support $(0, T)$, optimal single-stop play reduces to comparing Strategy A and Strategy B (illustrated with Weibull $k = 2$ arrivals), while strictly falling $\lambda$ can admit a strict interior optimal wait threshold $T_W^*$ (illustrated with Lomax arrivals).
   - Complete analysis of uniform bus arrivals $p(t) = \frac{1}{T}\mathbf{1}_{(0,T)}(t)$ (bridged to `TauCeti.Probability.uniformMeasure 0 T`) across all regimes: $T < T_\delta$, $T = T_\delta$, $T_\delta < T < 2T_\delta$, $T > 2T_\delta$, and the marginal case $T = 2T_\delta$.
   - Exponential / Poisson arrival densities $p(t) = \lambda e^{-\lambda t}\mathbf{1}_{[0,\infty)}(t)$ (bridged to `ProbabilityTheory.expMeasure lam`), including strict monotonicity regimes for $T_\delta < 1/\lambda$ vs $1/\lambda < T_\delta$ and $T_W$-invariance when $1/\lambda = T_\delta$.
3. **Intermediate Stops & Walk-and-Catch Optimality**:
   - Decision-threshold invariance under re-evaluation at $d_1$, conditional expected travel times $E[T_t \mid \bar{M}]$ and $E[T_t \mid M]$, overall expected travel time $E[T_t](d_1, T_W)$, partial derivatives with respect to $T_W$ and $d_1$:
     $$\frac{\partial}{\partial T_W} E[T_t] = R(T_W + T_1) - T_{\delta 1} p(T_W + T_1), \qquad \frac{\partial}{\partial d_1} E[T_t] = q^2 (d - d_1) \big[(1 - P_C) p(T_1) - p(T_1 + T_W)\big],$$
     integral reduction/loss formulas, strict improvement for $T_W = 0$ with maximal marginal advantage at $d_1 = 0$, and strict loss when walking to wait past the support bound $T$ with $P_C < 1$.
   - Optimal walk-and-catch expected travel time $E_*[T_t] = d/v_w - P_C \int_0^{T_\delta} (T_\delta - \tau) p(\tau)\,\mathrm{d}\tau$, decomposition $E_A[T_t] - E_*[T_t]$, uniform threshold $P_C > 2(T/T_\delta) - (T/T_\delta)^2$ for $T > T_\delta$, and equivalence $E_*[T_t] < E_A[T_t] \iff P_C > 1$ when $T < T_\delta$.

## Module Structure

| Module | Source Section / Equations | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-0802.3653.lean`](Papers/arxiv_0802_3653/) | Umbrella export | Re-exports all formalization modules |
| [`Papers/arxiv-0802.3653/Basic.lean`](Papers/arxiv_0802_3653/Basic.lean) | *The Case of No Intermediate Stops*, Eqs. `(1)`–`(8)`, `(19)` | Parameters $q, T_\delta$, `IsArrivalDensity`, $R(t)$, $\lambda(t)$, $E[T_t](T_W)$, Strategy A/B limits, $\partial E[T_t]/\partial T_W$, $\partial^2 E[T_t]/\partial T_W^2$ |
| [`Papers/arxiv-0802.3653/ProbabilityAndHazard.lean`](Papers/arxiv_0802_3653/ProbabilityAndHazard.lean) | *The Case of No Intermediate Stops*, line 95, Eqs. `(1)`, `(6)`, `(19)`, line 139 | Measure bridges (`arrivalMeasure`, $1 - \mathrm{cdf}$, cumulative-hazard derivative), Lebesgue expectation proofs, general $T = \infty$ and finite-$T$ hazard reconstruction, line 139 counterexamples |
| [`Papers/arxiv-0802.3653/HazardMonotonicity.lean`](Papers/arxiv_0802_3653/HazardMonotonicity.lean) | *The Case of No Intermediate Stops*, lines 157–160, 184–188 | Rising/falling appearance-rate optimality on bounded and infinite horizons; Weibull and Lomax non-vacuity witnesses |
| [`Papers/arxiv-0802.3653/SingleStopDistributions.lean`](Papers/arxiv_0802_3653/SingleStopDistributions.lean) | *The Case of No Intermediate Stops*, Eq. `(9)`, lines 161–183, 189–193 | Uniform & exponential arrivals (`uniformMeasure`/`expMeasure` bridges), uniform cases ($T < T_\delta$, $T = T_\delta$, $T_\delta < T < 2T_\delta$, $T = 2T_\delta$, $T > 2T_\delta$), exponential regimes |
| [`Papers/arxiv-0802.3653/IntermediateStops.lean`](Papers/arxiv_0802_3653/IntermediateStops.lean) | *Intermediate Stops*, Eqs. `(10)`–`(16)`, lines 197–202 | Re-evaluation invariance, conditional expectations $E[T_t \mid \bar{M}]$, $E[T_t \mid M]$, $E[T_t](d_1, T_W)$, partial derivatives wrt $T_W$ |
| [`Papers/arxiv-0802.3653/IntermediateStopOptimization.lean`](Papers/arxiv_0802_3653/IntermediateStopOptimization.lean) | *Intermediate Stops*, Eq. `(17)`, lines 261–284 | Partial derivative wrt $d_1$, $T_W = 0$ and large-$T_W$ integral reduction/loss, monotonicity, strict optimality, marginal gain at $d_1 = 0$ |
| [`Papers/arxiv-0802.3653/WalkAndCatchComparison.lean`](Papers/arxiv_0802_3653/WalkAndCatchComparison.lean) | *Intermediate Stops*, Eqs. `(18)`, `(20)`–`(23)` | Optimal walk-and-catch $E_*[T_t]$, $E_A[T_t] - E_*[T_t]$, uniform thresholds for $T > T_\delta$ and $T < T_\delta$ |
