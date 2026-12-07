# The Square Negative Correlation Property for Generalized Orlicz Balls (`arXiv:0803.0433v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Jakub Onufry Wojtaszczyk, *The square negative correlation property for generalized Orlicz balls* (`arXiv:0803.0433v1`, `main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The square negative correlation property for generalized Orlicz balls*
- **Author**: Jakub Onufry Wojtaszczyk
- **Copyright**: Copyright © 2008 Jakub Onufry Wojtaszczyk (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/0803.0433 (`arXiv:0803.0433v1`, submitted March 4, 2008; published in *Geometric Aspects of Functional Analysis*, Israel Seminar 2004–2005, Lecture Notes in Mathematics, pp. 305–313)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided on an "as-is" basis, without warranties or conditions of any kind, either express or implied (see Sections 5 and 6 of https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_0803_0433/*.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:0803.0433v1`, translating and formalizing its mathematical definitions, theorems, corollaries, and proofs in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope and Module Structure

Every definition, theorem, corollary, and counterexample in Sections 1–5 of `arXiv:0803.0433v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem`s and zero conditional open-conjecture hypotheses. All paper declarations live inside `namespace Papers.arxiv_0803_0433` across [`Papers/arxiv_0803_0433/`](Papers/arxiv_0803_0433/):

- **Supporting general infrastructure**:
  - `TauCeti.MeasureTheory.Integral.PrekopaLeindler` and `PaperLib.Geometry.IsotropicConvex.*` (`LogConcaveIsotropic`, `LogConcaveMarginals`): Prékopa–Leindler and Brunn–Minkowski slice log-concavity, isotropic convex bodies (`Convex.IsIsotropic`), isotropic constants (`Convex.isotropicConstant`), uniform convex-body probability measures (`Convex.uniformBodyMeasure`), and log-concave projection marginals.
  - `PaperLib.Geometry.Convex.UnconditionalConvex.*` (`Basic`, `MomentBound`, `CentralLimit`, `Sharpness`): coordinate sign-flip linear isometries (`PaperLib.EuclideanSpace.signFlip`), invertible diagonal rescalings into isotropic position (`PaperLib.EuclideanSpace.diagLinearEquiv`, `PaperLib.Convex.IsUnconditional.exists_diagLinearEquiv_isIsotropic`), the Kwapień–Latała–Oleszkiewicz fourth-moment comparison inequality $\mathbb{E}[X_i^4] \le 6 (\mathbb{E}[X_i^2])^2$ for symmetric log-concave marginals (`PaperLib.MeasureTheory.IsLogConcaveMeasure.integral_coord_pow_four_le_six_mul_sq`), and the Meckes–Meckes quantitative normal approximation in Kolmogorov distance for linear marginals of sign-flip invariant probability measures (`PaperLib.ProbabilityTheory.sSup_abs_measureReal_inner_le_sub_cdf_gaussianReal_le`, built on `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate`).

| Module | Source section (`main.tex`) | Key Lean declarations (`Papers.arxiv_0803_0433.*`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_0803_0433/Defs.lean) | Section 1 (Introduction & Notation, lines 148–190), Section 4 ($\varepsilon$-concentration, line 313) | `radialVarianceParam`, `radialVarianceParam_sq_eq_mul_variance_div_expectation_sq`, `IsNormConcentrated`, `IsYoungFunction`, `generalizedOrliczBall`, `IsGeneralizedOrliczBall`, `isGeneralizedOrliczBall_iff_exists_gauge_le`, `exists_diagScale_isGeneralizedOrliczBall_and_isIsotropic`, `embedTwoCoords`, `crossSectionMass`, `setIntegral_comp_twoCoords_eq_integral_crossSectionMass_mul`, `memLp_two_comp_coord_of_even_monotoneOn` |
| [`GeneralFormula.lean`](Papers/arxiv_0803_0433/GeneralFormula.lean) | Section 2 (Theorem 2.1, Corollary 2.2, Corollary 2.3, Eq. (1)) | `covariance_comp_coord_eq_integral_crossSectionMass`, `covariance_comp_coord_eq_inv_volume_sq_mul_integral`, `covariance_comp_coord_eq_sixteen_mul_integral_pos`, `covariance_comp_coord_nonpos_of_crossSectionMass_le`, `covariance_comp_coord_nonneg_of_crossSectionMass_ge`, `covariance_comp_coord_nonpos_of_isUnconditional`, `covariance_comp_coord_pos_of_isUnconditional` |
| [`OrliczBalls.lean`](Papers/arxiv_0803_0433/OrliczBalls.lean) | Section 3 (Theorem 3.1, Eq. (2), Corollary 3.2, Eq. (3)) | `logConcave_mul_add_le`, `crossSectionMass_mul_ge_of_isGeneralizedOrliczBall`, `covariance_comp_coord_nonpos_of_isGeneralizedOrliczBall`, `covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall`, `covariance_sq_coord_nonpos_rpow` |
| [`Consequences.lean`](Papers/arxiv_0803_0433/Consequences.lean) | Section 4 (Theorem 4.1, Corollary 4.2, $\varepsilon$-concentration, Corollary 4.3) | `integral_coord_pow_four_le_six_mul_of_isGeneralizedOrliczBall`, `variance_norm_sq_le_five_mul_of_isGeneralizedOrliczBall`, `radialVarianceParam_le_sqrt_five_of_isGeneralizedOrliczBall`, `norm_sq_and_norm_deviation_le_of_isGeneralizedOrliczBall`, `isNormConcentrated_sqrt_five_mul_rpow_neg_third_of_isGeneralizedOrliczBall`, `projDensity`, `exists_const_sSup_abs_setIntegral_projDensity_sub_gaussianPDFReal_le`, `exists_heterogeneous_isotropic_generalizedOrliczBall_three` |
| [`Counterexample.lean`](Papers/arxiv_0803_0433/Counterexample.lean) | Section 5 ($1$-symmetric counterexample) | `counterexampleBall`, `gauge_counterexampleBall_eq`, `crossSectionMass_counterexampleBall`, `crossSectionMass_mul_le_counterexampleBall`, `covariance_comp_coord_pos_counterexampleBall`, `covariance_sq_coord_pos_counterexampleBall`, `isotropicCounterexampleBody`, `isIsotropic_isotropicCounterexampleBody`, `covariance_comp_coord_pos_isotropicCounterexampleBody`, `covariance_sq_coord_pos_isotropicCounterexampleBody`, `not_isGeneralizedOrliczBall_isotropicCounterexampleBody` |

## Formalization Notes

- **Benign dimension and integrability guards**: Identities dividing by $n$ or $\sqrt{n}$ (`radialVarianceParam_sq`, `variance_norm_sq_le_five_mul_of_isGeneralizedOrliczBall`, `norm_sq_and_norm_deviation_le_of_isGeneralizedOrliczBall`, etc.) include the explicit positive-dimension hypothesis `1 ≤ n` to guard real division against `n = 0`. General $L^2$ covariance identities in [`GeneralFormula.lean`](Papers/arxiv_0803_0433/GeneralFormula.lean) take `MemLp` hypotheses for $f(X_i)$ and $g(X_j)$, which are discharged automatically in `covariance_comp_coord_nonpos_of_isUnconditional` and all Section 3–5 results via `memLp_two_comp_coord_of_even_monotoneOn`.
- **Section 5 isotropic normalization**: Section 5 defines the unnormalized unit ball $K = \{(x, y, z) \in \mathbb{R}^3 \mid |x| + \max\{|y|, |z|\} \le 1\}$ (`counterexampleBall`, volume $8/3$), whereas Section 1 sets isotropic position as a standing convention; [`Counterexample.lean`](Papers/arxiv_0803_0433/Counterexample.lean) establishes positive square covariance on both `counterexampleBall` and its positive diagonal isotropic rescaling `isotropicCounterexampleBody`.

## Verification Commands

```bash
lake build --no-ansi -q \
  Papers.arxiv_0803_0433.Defs \
  Papers.arxiv_0803_0433.GeneralFormula \
  Papers.arxiv_0803_0433.OrliczBalls \
  Papers.arxiv_0803_0433.Consequences \
  Papers.arxiv_0803_0433.Counterexample
lake exe runLinter --no-build \
  Papers.arxiv_0803_0433.Defs \
  Papers.arxiv_0803_0433.GeneralFormula \
  Papers.arxiv_0803_0433.OrliczBalls \
  Papers.arxiv_0803_0433.Consequences \
  Papers.arxiv_0803_0433.Counterexample
lake exe module-system \
  Papers.arxiv_0803_0433.Defs \
  Papers.arxiv_0803_0433.GeneralFormula \
  Papers.arxiv_0803_0433.OrliczBalls \
  Papers.arxiv_0803_0433.Consequences \
  Papers.arxiv_0803_0433.Counterexample
lake exe axioms --module \
  Papers.arxiv_0803_0433.Defs \
  Papers.arxiv_0803_0433.GeneralFormula \
  Papers.arxiv_0803_0433.OrliczBalls \
  Papers.arxiv_0803_0433.Consequences \
  Papers.arxiv_0803_0433.Counterexample
```
