# Competition between Transients in the Rate of Approach to a Fixed Point

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Judy Day, Jonathan Rubin, Carson C. Chow
- **Source**: `arXiv:0804.0248v1` (DOI `10.1137/080718929`, *SIAM Journal on Applied Dynamical Systems*)
- **Source file**: `Day_Article.tex`
- **Namespace**: `Papers.arxiv_0804_0248`
- **Entry module**: `Papers/arxiv-0804.0248.lean`

## Scope

This formalization covers the mathematical definitions, propositions, theorems, lemmas, and analytical examples across Sections 2, 3, and 4 of `arXiv:0804.0248v1` (excluding only numerical simulations and figure plots). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

| Module | Paper Section | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-0804.0248/Defs.lean` | Sections 2.1–2.2, 3.1 | `nonnegQuad`, `planarField`, `IsSolOn`, `IsForwardSol`, `IsStableRealNodeAtZero`, `basinPos`, `basinPosRight`, `StandingAssumptions`, `ExhibitsTolerance` (Definition 2.3), `NotExhibitsTolerance` (Definition 2.4), `preconditioningInit` (Eq. (2.4)), `exists_Ioo_crossing_of_exhibitsTolerance` (Proposition 2.5), `exists_ball_exhibitsTolerance_left` (Proposition 2.6), `exists_ball_exhibitsTolerance_right` (Proposition 2.7), `notExhibitsTolerance_of_eq_neg` (Proposition 3.1) |
| `Papers/arxiv-0804.0248/Excitability.lean` | Section 3.1 | `IsExcitable` (Definition 3.2), `excitableReturnTime` ($t_r$, Definition 3.3), `excitableMaxX` ($M$, Definition 3.7), `excitableMaxMinTime` ($t_m$), `excitableMaxMaxTime` ($t_M$), `excitableGraphSegment` ($G$, Definition 3.4), `excitableLeftSegment` ($L$, Definition 3.5), `excitableBoundaryCurve`, `excitableRegionS` ($S$, Definition 3.5), `excitableRegionT` ($T$, Definition 3.6), `excitableRegionTHat` ($\hat{T}$, Definition 3.9), `IsExcitable.landmarks`, `IsExcitable.isJordanCurve_boundaryCurve` |
| `Papers/arxiv-0804.0248/ExcitableTolerance.lean` | Section 3.1 | `excitableRegionT_nonempty`, `exhibitsTolerance_of_mem_excitableGraphSegment`, `exhibitsTolerance_of_mem_excitableRegionT` (Proposition 3.8), `exhibitsTolerance_of_mem_excitableRegionTHat` (Proposition 3.10), `excitable_tolerance_witness` |
| `Papers/arxiv-0804.0248/Inhibition.lean` | Sections 3.2–3.3 | `xIsocline` (Definition 3.11), `IsRegionOfInhibition` (Definition 3.12), `IsStrictRegionOfInhibition`, `IsBoundedBelow` (Definition 3.13), `IsBoundedBelowNonneg`, `IsBoundedAbove` (Definition 3.15), `inhibition1_boundary_counterexample`, `exists_regionOfInhibition_of_strict_a3`, `exists_regionOfInhibition_of_nonneg_times` (Proposition 3.14), `exists_regionOfInhibition_of_excitable` (Remark 7), `notExhibitsTolerance_of_isBoundedAbove`, `notExhibitsTolerance_of_isBoundedAbove_nonnegQuad`, `notExhibitsTolerance_of_isBoundedAbove_strict` (Proposition 3.16), `segment_passageTime_eq_integral`, `passageTime_eq_sum_integral` (Eq. (3.5)), `sum_div_le_of_norm_f_le`, `le_sum_div_of_norm_f_ge`, `exhibitsTolerance_of_isocline_timeCond` (Eq. (3.6)), `xHatM`, `timeregion_iff_regionexpand`, `xM_lt_xHatM`, `exhibitsTolerance_of_excitable_timeEstimate` (Eqs. (3.7)–(3.8)) |
| `Papers/arxiv-0804.0248/Examples.lean` | Section 3.4 | Example 3.17 (`ex317F`, `ex317G`, `ex317_locallyLipschitzOn`, `ex317_isStableRealNodeAtZero`, `ex317IsoCurve`, `ex317_mem_xIsocline_iff`, `ex317IsoCurve_deriv`, `ex317IsoCurve_isMinOn`, `ex317_isRegionOfInhibition`, `ex317_cases_1a_2a`, `ex317_case1c`, `ex317Delta`, `ex317_integral_inv_eq_delta`, `ex317_delcond_iff_delcond2`, `ex317Yb`, `ex317_delcond3_implies_delcond2`, `ex317_exhibitsTolerance_of_delcond3`) and Example 3.18 / general inhibitory models (`genModel1F`, `genModel2F`, `genModel3F`, `prodInhibF`, `prodInhib_hasDerivAt_snd`, `prodInhib_isRegionOfInhibition_of_h_pos`, `prodInhib_sign_change_of_h_neg`) |
| `Papers/arxiv-0804.0248/NonlinearExamples.lean` | Section 3.4 | Example 3.19 (`ex318F`, `ex318G`, `ex318_locallyLipschitzOn`, `ex318_isStableRealNodeAtZero`, `ex318IsoTop`, `ex318IsoBot`, `ex318_mem_xIsocline_iff`, `ex318_isStrictRegionOfInhibition_below`, `ex318_not_regionOfInhibition_above`, `ex318_case1_and_speed`, `ex318_tolerance_at_two_zero`) and Example 3.20 (`ex319F`, `ex319G`, `ex319_locallyLipschitzOn`, `ex319_isStableRealNodeAtZero`, `ex319_equilibria_stability`, `ex319IsoTop`, `ex319IsoBot`, `ex319SubAlpha`, `ex319SubBeta`, `ex319SubGamma`, `ex319SubDelta`, `ex319_subregions_inhibition`, `ex319_fst_pos_of_init_pos`, `ex319_case2_exclusion`, `ex319_case3_dichotomy`) |
| `Papers/arxiv-0804.0248/LinearSystems.lean` | Sections 4.1–4.2 | `linearF`, `linearG`, `linear_isStableRealNodeAtZero`, `linear_case1a_notExhibitsTolerance` (Proposition 4.1), `linear_case1b_notExhibitsTolerance` (Proposition 4.2), `linear_case1c_exhibitsTolerance_iff`, `linear_case1c_eventually_lt_iff`, `linear_case1c_threshold_props`, `linear_case1c_threshold_iff` (Proposition 4.3), `linear_case1c_zero_threshold_witness`, `linear_case2a_notExhibitsTolerance` (Proposition 4.4), `linear_case2bi_exhibitsTolerance_iff`, `linear_case2bi_threshold_and_degree`, `linear_case2bi_threshold_iff` (Proposition 4.5(i)), `linear_case2bi_max_not_attained_counterexample`, `linear_case2bii_notExhibitsTolerance_of_fst_eq_zero`, `linear_case2bii_exhibitsTolerance_iff`, `linear_case2bii_counterexample` (Proposition 4.5(ii)) |
| `Papers/arxiv-0804.0248/LinearRegions.lean` | Section 4.3 | `evcExpansion`, `evcA_basinPos_eq`, `evcB_basinPos_eq`, `evcC_basinPos_eq`, `evcD_basinPos_eq`, `evcA_region1a_subregions_spec`, `evcA_region1a_partition`, `evcA_region1a_notExhibitsTolerance`, `evcATolRegion`, `evcA_exhibitsTolerance_iff`, `evcA_region2a_exhibitsTolerance_iff`, `evcA_region3a_exhibitsTolerance_iff`, `evcBTolRegion`, `evcB_exhibitsTolerance_iff`, `evcB_region1b_exhibitsTolerance_iff`, `evcB_region2b_exhibitsTolerance_iff`, `evcB_region3b_exhibitsTolerance_iff` |
| `Papers/arxiv-0804.0248/LinearRegionsSummary.lean` | Section 4.3 | `evcCTolRegion`, `evcC_exhibitsTolerance_iff`, `evcC_region1c_exhibitsTolerance_iff`, `evcC_region2c_exhibitsTolerance_iff`, `evcDTolRegion`, `evcD_exhibitsTolerance_iff`, `evcD_region1d_exhibitsTolerance_iff`, `evcA_summary`, `evcB_summary`, `evcC_summary`, `evcD_summary`, `table1_evc_summary` (Table 1), `evcA_witness`, `evcB_witness`, `evcC_witness`, `evcD_witness` |
| `Papers/arxiv-0804.0248.lean` | Top-level | Re-exports all nine modules above |

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled text of Judy Day, Jonathan Rubin, and Carson C. Chow, *Competition between transients in the rate of approach to a fixed point* (`arXiv:0804.0248v1`, `Day_Article.tex`), together with Lean 4 counterexample witnesses and sharp amended statements in `namespace Papers.arxiv_0804_0248`.

### 1. Proposition 3.14 at the Boundary $x_p = x_r$ (`arXiv:0804.0248v1`, Section 3.2, lines 433–447)

- **Source statement**: Assume `(A1)`, `(A2)`, and `(A3)` ($x_r \le x_p$) hold and that $\psi$ is bounded below by $\phi$ ($\phi_2(s_1) < \psi_2(s_2)$ whenever $\phi_1(s_1) = \psi_1(s_2)$ for $s_1, s_2 > 0$, Definition 3.13). If the system exhibits tolerance, then there exist a region of inhibition $\Omega$ and $t_1, t_2 \in \mathbb{R}^+$ such that $\psi_1(t_1) = \phi_1(t_2)$ with $\psi(t_1), \phi(t_2) \in \Omega$.
- **Note**: When `(A3)` holds with equality $x_p = x_r$, the crossing time $t^*$ produced by Proposition 2.5 can equal $0$ rather than lying in $\mathbb{R}^+ = (0, \infty)$. Because the bounded-below condition only constrains $s_1, s_2 > 0$, tolerance can occur immediately at $t^* = 0$ (where $f(\psi(0)) < f(\phi(0))$ despite $\psi_2(0) < \phi_2(0)$) while all positive-time crossings $s_1, s_2 > 0$ with $\phi_1(s_1) = \psi_1(s_2)$ satisfy $\phi_2(s_1) < \psi_2(s_2)$ and $f(\phi_1(s_1), \phi_2(s_1)) < f(\psi_1(s_2), \psi_2(s_2))$.
- **Lean counterexample**: `Papers.arxiv_0804_0248.inhibition1_boundary_counterexample` (`Papers/arxiv-0804.0248/Inhibition.lean`), instantiated on the planar system $\dot{x} = x(-1 + 2y)$, $\dot{y} = -2y$ ($f_y = 2x > 0$ on $(0, \infty) \times [0, \infty)$) with $\phi(0) = (1, 2)$ and $\psi(0) = (1, 1/4)$.
- **Amended statements**:
  - `Papers.arxiv_0804_0248.exists_regionOfInhibition_of_strict_a3` (under strict `(A3)`, $x_r < x_p$).
  - `Papers.arxiv_0804_0248.exists_regionOfInhibition_of_nonneg_times` (requiring $\phi_2(s_1) < \psi_2(s_2)$ for all $s_1, s_2 \ge 0$, with $t_1, t_2 \ge 0$ in the conclusion).

### 2. Positivity of $T$ and Maximum Attainment in Proposition 4.3 and Proposition 4.5(i) (`arXiv:0804.0248v1`, Sections 4.1–4.2, lines 1020–1025 and 1125–1130)

- **Source statements**:
  1. Proposition 4.3 (lines 1020–1025) and Proposition 4.5(i) (lines 1125–1130) assert that there exists $T > 0$ given by $T = \frac{\ln[(d_2 - c_2)/(c_1 - d_1)]}{\lambda_1 - \lambda_2}$ (resp. $T = \frac{d_1 - c_1}{c_2 - d_2}$) such that tolerance holds for all $t > T$.
  2. Proposition 4.5(i) (line 1130) further states that $\max_{t > T}\{(c_2 - d_2) t e^{\lambda t}\} = \frac{d_2 - c_2}{\lambda e}$, attained at $t = -1/\lambda$.
- **Note**:
  1. When `(A3)` holds with equality $x_p = x_r$, $d_1 + d_2 = c_1 + c_2$ (resp. $d_1 = c_1$), so the closed-form threshold formula $T$ equals $0$ rather than strictly positive $T > 0$ (while $\exists T' > 0$ still holds, e.g., $T' = 1$).
  2. In Proposition 4.5(i), the global maximum of $t \mapsto (c_2 - d_2) t e^{\lambda t}$ on $(0, \infty)$ occurs at $t = -1/\lambda$, which lies in $(T, \infty)$ if and only if $T < -1/\lambda$. Whenever $T \ge -1/\lambda$, the function is strictly decreasing on $(T, \infty)$ and never attains $\frac{d_2 - c_2}{\lambda e}$ on $t > T$.
- **Counterexample and formalization**:
  - `Papers.arxiv_0804_0248.linear_case1c_zero_threshold_witness` and `Papers.arxiv_0804_0248.linear_case1c_threshold_props` (`Papers/arxiv-0804.0248/LinearSystems.lean`).
  - `Papers.arxiv_0804_0248.linear_case2bi_max_not_attained_counterexample` and `Papers.arxiv_0804_0248.linear_case2bi_threshold_and_degree` (`Papers/arxiv-0804.0248/LinearSystems.lean`).

### 3. Proposition 4.5(ii) When $v_1 \neq 0$ and $\bar{v}_1 \neq 0$ (`arXiv:0804.0248v1`, Section 4.2, line 1131)

- **Source statement**: Under `(A1)`–`(A3)` with $\lambda_1 = \lambda_2 = \lambda < 0$ having a one-dimensional eigenspace spanned by $v$ and generalized eigenvector $\bar{v}$, Proposition 4.5(ii) states: *"If $\bar{v}_1 \neq 0$, then (4.1) will not exhibit tolerance for $\langle (x_r, y_r), (x_p, y_p) \rangle$."*
- **Note**: Because $\phi_1(t) - \psi_1(t) = \bigl[((c_1 - d_1)v_1 + (c_2 - d_2)\bar{v}_1) + (c_2 - d_2)v_1 t\bigr] e^{\lambda t}$, the linear-in-$t$ term $(c_2 - d_2)v_1 t$ dominates for large $t$ whenever $v_1 \neq 0$. Thus tolerance occurs whenever $(c_2 - d_2)v_1 > 0$, even when $\bar{v}_1 \neq 0$. The source conclusion holds precisely when $v_1 = 0$ (which automatically forces $\bar{v}_1 \neq 0$ by linear independence of $v$ and $\bar{v}$).
- **Counterexample and formalization**:
  - `Papers.arxiv_0804_0248.linear_case2bii_counterexample` (`Papers/arxiv-0804.0248/LinearSystems.lean`), instantiated with $A = \begin{pmatrix} 0 & -1 \\ 1 & -2 \end{pmatrix}$ ($\lambda = -1$, $v = (1, 1)$, $\bar{v} = (1, 0)$), $\phi(0) = (3, 1)$, and $\psi(0) = (4, 3)$, where $\bar{v}_1 = 1 \neq 0$ and $\psi_1(2) = 6e^{-2} < 7e^{-2} = \phi_1(2)$.
  - `Papers.arxiv_0804_0248.linear_case2bii_notExhibitsTolerance_of_fst_eq_zero` and `Papers.arxiv_0804_0248.linear_case2bii_exhibitsTolerance_iff` (`Papers/arxiv-0804.0248/LinearSystems.lean`).

## Source & Attribution

- **Title**: *Competition between transients in the rate of approach to a fixed point*
- **Author(s)**: Judy Day, Jonathan Rubin, Carson C. Chow
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0804.0248 (`arXiv:0804.0248v1`); DOI: https://doi.org/10.1137/080718929; *SIAM Journal on Applied Dynamical Systems*
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
