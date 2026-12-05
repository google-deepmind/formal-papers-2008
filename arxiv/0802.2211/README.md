# Boundary Effects on the Dynamics of Chains of Coupled Oscillators (`arXiv:0802.2211v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of D. Bambusi, A. Carati, and T. Penati,
*"Boundary effects on the dynamics of chains of coupled oscillators"* (`arXiv:0802.2211v1`),
strictly inside `namespace Papers.arxiv_0802_2211` and built on canonical shared carriers from
`Mathlib`, `TauCeti`, and `PaperLib`.

## Source & Attribution

- **Title**: *Boundary effects on the dynamics of chains of coupled oscillators*
- **Author(s)**: D. Bambusi, A. Carati, T. Penati
- **Copyright**: Copyright © 2008 D. Bambusi, A. Carati, T. Penati (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0802.2211 (`arXiv:0802.2211v1`; staged manuscript
  `BambusiCaratiPenati.tex`, dated `17/10/08`); DOI:
  https://doi.org/10.1088/0951-7715/22/4/013; *Nonlinearity* **22** (2009), no. 4, 923–946
  (`arXiv math.DS (2008)`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  (https://creativecommons.org/licenses/by/3.0/, legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of
  CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source
  preprint (`arXiv:0802.2211v1`). No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Sobolev regularity & asymptotic ranges** (full details under `## Formalization Notes` below,
  with compile-checked counterexamples in [`Errata.lean`](Papers/arxiv_0802_2211/Errata.lean) and
  [`ErrataTrajectory.lean`](Papers/arxiv_0802_2211/ErrataTrajectory.lean)):
  - **Remark 2.2 (Periodic cubic NLS well-posedness)**: proved unconditionally for arbitrary
    coupling `(α, β : ℝ)` both in global `H^r` Sobolev spaces (`σ' = 0`,
    `exists_twoSidedPeriodicNLS_sobolev`) and with finite-time (`[-T₀, T₀]`) analytic-strip
    persistence (`0 < σ' < σ` for any `0 < σ`, `exists_twoSidedPeriodicNLS_analytic`).
  - **Theorem 2.1 (Periodic BC)**: proved for all `1 / 2 < s` and arbitrary coupling `(α, β : ℝ)`
    in a strictly positive analytic strip `0 < σ' < σ` (`PhaseSpace N s σ'`), both for unit-ball
    data `‖φ₀‖ ≤ 1` (`theorem_2_1_pbc_analytic`) and for arbitrary radius `‖φ₀‖ ≤ B₀`
    (`theorem_2_1_pbc_sobolev`); the curve-level version `theorem_2_1_pbc_of_curve` covers any
    `0 ≤ σ'`.
  - **Theorem 2.1 (Dirichlet BC)**: proved across the full range `1 / 2 < s < 5 / 2` (`σ' = 0`)
    (`theorem_2_1_dbc_analytic`, `theorem_2_1_dbc_sobolev`, `theorem_2_1_dbc_intrinsic`). Here
    **Lemma 4.1** is proved across all `1 / 2 < s < 5 / 2` via Duhamel integration by parts against
    the `O(μ²)` dispersion remainder (`NLSLemma41DBC.lean`).
  - **Lemma 4.2**: lossless `O(1)` control of `z₂` in `H^{s,0}` holds on `1 / 2 < s < 3 / 2`
    (`lemma_4_2_dbc_low_analytic`, `lemma_4_2_dbc_low_sobolev`), while across the full range
    `1 / 2 < s < 5 / 2` it yields the `s₁`-loss bound `‖z₂(t)‖_{s - s₁, 0} ≤ C₂ μ^{s₁ - 1}` for
    `0 ≤ s₁ ≤ 1` with `1 / 2 < s - s₁` (`lemma_4_2_dbc_analytic`, `lemma_4_2_dbc_sobolev`). At
    `s = 2`, the lossless `H^{2,0}` bound fails on the exact `hamTotal` trajectory
    (`erratum_lemma_4_2_s2_trajectory_blowup`).
  - **Theorem 2.2**: proved in full generality as `O(μ^{1 - b} + μ^{r - s})` on `|t| ≤ T / μ^b`
    for `1 / 2 < s < r < 5 / 2`, `r ≤ s + 1`, `0 < b < 1` (`theorem_2_2_dbc_general`), and in the
    pure `O(μ^{1 - b})` form (`theorem_2_2_dbc_analytic`, `theorem_2_2_dbc_sobolev`) for all
    `0 < b < 1` when `1 / 2 < s ≤ 3 / 2` and for `s - 3 / 2 < b < 1` when `3 / 2 < s < 5 / 2`. At
    `s = 2`, `b = 1 / 4`, the pure `O(μ^{1 - b})` estimate fails on the exact `hamTotal` trajectory
    (`erratum_theorem_2_2_s2_b14_trajectory_counterexample`).
  - **Spectral optimality (`(2.23)`–`(2.24)`) & joint non-vacuity**: verified on the benchmark odd
    initial datum `φ⁰(x) = i sin x` (`theorem_2_2_spectral_lower_bound_sobolev`,
    `theorem_2_2_spectral_lower_bound_analytic`, `dbcZ10_sobolev_norm_unbounded`,
    `theorem_2_2_sobolev_threshold_sharp`, `joint_nonvacuity_sobolev`,
    `joint_nonvacuity_analytic`).
- **Numerical evidence figures**: Figures 1–4 (`FIG1`–`FIG4`, Section 2.2) illustrate numerical
  simulations of averaged harmonic energies and carry no additional formal theorem statements.

## Canonical Upstream Carriers

- **`Mathlib`**: real/complex analysis, `ContDiff` calculus, `Lp`/`Memℓp`, `Finset`/`tsum`, and
  spectral/trigonometric bounds.
- **`TauCeti`**: `TauCeti.CircleSobolev` (`TauCeti.Analysis.Sobolev.Circle.*`), fractional
  multiplier smoothing (`TauCeti.Analysis.Sobolev.Circle.FractionalPrecomp`), two-sided
  Grönwall bounds (`TauCeti.Analysis.ODE.Gronwall.TwoSided`), and canonical symplectic
  Hamiltonian vector fields & flows (`TauCeti.SymplecticForm`,
  `TauCeti.Geometry.Symplectic.Hamiltonian.*`).
- **`PaperLib`**: symmetric multilinear operators (`PaperLib.Algebra.Group.SymmetricMultilinear`)
  and 1D periodic semiclassical cubic NLS PDE well-posedness and propagator (`IsPeriodicSemiclassicalNLS1D`,
  `PaperLib.Analysis.PDE.SemiclassicalNLS.{Basic,GlobalWellPosedness,Propagator}`).

## Formalization Correspondence Table

| Source Result (`arXiv:0802.2211v1`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Lattice, `(2.8)`, `(2.10)`, `(3.8)`–`(3.9)` | `LatticeIdx`, `latticeSpacing`, `stepSeq`, `discreteLaplacian`, `modeFreq`, `fourierBasisPBC`, `fourierBasisDBC` | [`LatticeFourier.lean`](Papers/arxiv_0802_2211/LatticeFourier.lean) |
| Phase space, rescaling `(2.9)`, symplectic form | `WeightedSeq`, `PhaseSpace`, `toSiteSeq`, `ofSiteSeq`, `fromRescaledFourier`, `toRescaledFourier`, `phaseSymplecticForm` | [`PhaseSpace.lean`](Papers/arxiv_0802_2211/PhaseSpace.lean) |
| Analytic Sobolev spaces `H^{s,σ}`, `H^s_o` (`(2.12)`, `(2.14)`–`(2.16)`) | `AnalyticCircleSobolev`, `evalAnalytic`, `trigToExpCoeff`, `IsOddAnalytic`, `oddProj`, `mulAnalytic`, `interpSeq` | [`SobolevSpace.lean`](Papers/arxiv_0802_2211/SobolevSpace.lean), [`SobolevInterpolation.lean`](Papers/arxiv_0802_2211/SobolevInterpolation.lean) |
| Fractional step multiplier `sgn(x)` & `s_j φ²` (`Lemma 3.6`) | `circleSign`, `oddStepBilin`, `oddStepSq`, `evalPaper_oddStepSq`, `not_summable_oddSinSqTrigCoeff_of_five_halves_le` | [`FractionalStepMultiplier.lean`](Papers/arxiv_0802_2211/FractionalStepMultiplier.lean), [`OddStepSmoothness.lean`](Papers/arxiv_0802_2211/OddStepSmoothness.lean) |
| Hamiltonians `(2.1)`–`(2.6)`, `Remark 3.1`, `(3.57)`–`(3.60)`, `(3.70)` | `hamH00`, `hamH01`, `hamH0`, `hamH1`, `hamH1PBC`, `hamH2`, `hamTotal`, `hamTotalPBC`, `IsSkewSymmetric`, `DBCPhaseSpace`, `dbcExtend`, `psiCoeff`, `toPsiSite`, `toXiSite`, `toEtaSite` | [`KleinGordonHamiltonian.lean`](Papers/arxiv_0802_2211/KleinGordonHamiltonian.lean) |
| Abstract homological equation & Lie flow (`Lemmas 3.1`–`3.3`) | `IsHomogHamClass`, `hamVecNorm`, `homologL0Inv1`, `homologSol1`, `lieFlow`, `lieTransform`, `lieSeriesTerm` | [`HomogeneousPolynomials.lean`](Papers/arxiv_0802_2211/HomogeneousPolynomials.lean), [`HomologicalEquation.lean`](Papers/arxiv_0802_2211/HomologicalEquation.lean), [`LieFlow.lean`](Papers/arxiv_0802_2211/LieFlow.lean), [`LieSeries.lean`](Papers/arxiv_0802_2211/LieSeries.lean) |
| Abstract Birkhoff normal form (`Theorem 3.2`) | `birkhoffTransform`, `birkhoffNormalForm`, `birkhoff_normal_form`, `birkhoff_remainder_bound`, `birkhoff_reflectPhase` | [`AbstractNormalForm.lean`](Papers/arxiv_0802_2211/AbstractNormalForm.lean) |
| Discrete splitting & smoothing (`Remarks 3.5`–`3.7`, `Lemma 3.8`) | `weightedCast`, `phaseCast`, `poissonBracket_hamH00_hamH01`, `discreteLaplacianSeq`, `norm_cast_discreteLaplacianSeq_le`, `norm_cast_fromRescaledFourier_sub_le` | [`SobolevDiscreteOperators.lean`](Papers/arxiv_0802_2211/SobolevDiscreteOperators.lean), [`SobolevMixedBounds.lean`](Papers/arxiv_0802_2211/SobolevMixedBounds.lean), [`MixedHomologicalBounds.lean`](Papers/arxiv_0802_2211/MixedHomologicalBounds.lean) |
| Explicit `χ₁₀`, `H₂₀`, `Z = Z₀ + Z_r` (`Lemma 3.7`, `Corollaries 3.4`–`3.5`) | `chi10`, `chi10PBC`, `chi10Skew`, `hamH20PBC_eq_sum_psi`, `hamZ0`, `hamZrPBC`, `hamZrSkew`, `norm_phaseCast_hamiltonianVectorField_hamZrPBC_le` | [`KleinGordonExplicitChi1.lean`](Papers/arxiv_0802_2211/KleinGordonExplicitChi1.lean), [`KleinGordonChi1Splitting.lean`](Papers/arxiv_0802_2211/KleinGordonChi1Splitting.lean), [`KleinGordonQuarticTerm.lean`](Papers/arxiv_0802_2211/KleinGordonQuarticTerm.lean), [`KleinGordonQuarticSplitting.lean`](Papers/arxiv_0802_2211/KleinGordonQuarticSplitting.lean), [`KleinGordonNormalForm.lean`](Papers/arxiv_0802_2211/KleinGordonNormalForm.lean) |
| Klein–Gordon normal form (`Theorem 3.1`) | `kgNormalFormPBC`, `kgTransformPBC`, `theorem_3_1_pbc`, `kgNormalFormSkew`, `kgTransformSkew`, `theorem_3_1_dbc` | [`KleinGordonNormalFormTheorem.lean`](Papers/arxiv_0802_2211/KleinGordonNormalFormTheorem.lean) |
| Periodic cubic NLS & `Remark 2.2` | `nlsGammaTilde`, `nlsGamma`, `IsTwoSidedPeriodicNLS`, `exists_twoSidedPeriodicNLS_sobolev`, `exists_twoSidedPeriodicNLS_analytic` | [`AnalyticNLSCore.lean`](Papers/arxiv_0802_2211/AnalyticNLSCore.lean), [`AnalyticNLS.lean`](Papers/arxiv_0802_2211/AnalyticNLS.lean) |
| Appendix A (`Lemmas A.1`–`A.3`) & lattice rescaling (`(2.17)`, `(4.1)`–`(4.7)`) | `norm_le_gronwallBound_of_integral_le`, `duhamel_gronwall_approx_osc`, `gridEmbed`, `nlsPsiApprox`, `nlsZApprox`, `norm_phaseCast_hamiltonianVectorField_hamH0Rescaled_sub_hamHNLS0_le` | [`GronwallDuhamel.lean`](Papers/arxiv_0802_2211/GronwallDuhamel.lean), [`NLSLatticeRescaling.lean`](Papers/arxiv_0802_2211/NLSLatticeRescaling.lean), [`NLSDuhamelComparison.lean`](Papers/arxiv_0802_2211/NLSDuhamelComparison.lean) |
| `Lemma 4.1` (PBC & DBC) | `lemma_4_1_pbc_analytic`, `lemma_4_1_pbc_sobolev`, `lemma_4_1_dbc_analytic`, `lemma_4_1_dbc_sobolev` | [`NLSLemma41.lean`](Papers/arxiv_0802_2211/NLSLemma41.lean), [`NLSLemma41DBC.lean`](Papers/arxiv_0802_2211/NLSLemma41DBC.lean) |
| `Theorem 2.1` & `Remark 2.1` | `theorem_2_1_pbc_analytic`, `theorem_2_1_pbc_sobolev`, `remark_2_1_alpha_zero_pbc_skew`, `remark_2_1_pbc_sobolev_dbc_subcase`, `theorem_2_1_dbc_analytic`, `theorem_2_1_dbc_sobolev`, `theorem_2_1_dbc_intrinsic` | [`MainTheorems.lean`](Papers/arxiv_0802_2211/MainTheorems.lean) |
| `Lemma 4.2` & `Theorem 2.2` (`(2.21)`–`(2.22)`) | `dbcZ10`, `psiCoeff_dbcZ10_of_purelyImaginary`, `lemma_4_2_dbc_analytic`, `lemma_4_2_dbc_sobolev`, `lemma_4_2_dbc_low_analytic`, `lemma_4_2_dbc_low_sobolev`, `theorem_2_2_dbc_general`, `theorem_2_2_dbc_analytic`, `theorem_2_2_dbc_sobolev` | [`ShortTimeResponse.lean`](Papers/arxiv_0802_2211/ShortTimeResponse.lean), [`ShortTimeBounds.lean`](Papers/arxiv_0802_2211/ShortTimeBounds.lean), [`ShortTimeExpansion.lean`](Papers/arxiv_0802_2211/ShortTimeExpansion.lean), [`ShortTimeTheorems.lean`](Papers/arxiv_0802_2211/ShortTimeTheorems.lean) |
| Spectral optimality (`(2.23)`–`(2.24)`) & joint non-vacuity | `phiZeroDatumAnalytic`, `phiZeroDatumUnit`, `sqrt_latticeSpacing_mul_coeff_stepSq_phiZeroDatum`, `psiCoeff_dbcZ10_phiZeroDatum_lower_bound`, `theorem_2_2_spectral_lower_bound_sobolev`, `theorem_2_2_spectral_lower_bound_analytic`, `dbcZ10_sobolev_norm_unbounded`, `theorem_2_2_sobolev_threshold_sharp`, `joint_nonvacuity_sobolev`, `joint_nonvacuity_analytic` | [`SpectralAliasing.lean`](Papers/arxiv_0802_2211/SpectralAliasing.lean), [`SpectralOptimality.lean`](Papers/arxiv_0802_2211/SpectralOptimality.lean) |
| Statement discrepancies & exact-trajectory counterexamples | `erratum_01_nls_dispersion_and_sqrt2_scaling` through `erratum_12_gronwall_lemma_a3_constants`, `erratum_lemma_4_2_s2_trajectory_blowup`, `erratum_theorem_2_2_s2_b14_trajectory_counterexample` | [`Errata.lean`](Papers/arxiv_0802_2211/Errata.lean), [`ErrataNormalForm.lean`](Papers/arxiv_0802_2211/ErrataNormalForm.lean), [`ErrataTrajectoryDecomposition.lean`](Papers/arxiv_0802_2211/ErrataTrajectoryDecomposition.lean), [`ErrataTrajectory.lean`](Papers/arxiv_0802_2211/ErrataTrajectory.lean) |

## Formalization Notes

During formalization of `BambusiCaratiPenati.tex` (`arXiv:0802.2211v1`,
staged manuscript dated `17/10/08`), sixteen mathematical adjustments and statement-level
discrepancies between the compiled LaTeX formulas/estimates and the formal operators were
identified; the twelve formula/bound discrepancies are verified by compile-checked counterexamples
under standard Lean axioms in [`Errata.lean`](Papers/arxiv_0802_2211/Errata.lean) and
[`ErrataTrajectory.lean`](Papers/arxiv_0802_2211/ErrataTrajectory.lean), and all sixteen are paired with sharp repaired
statements covering all downstream results:

1. **NLS dispersion factor `1/2`, signs, `X_{Z₀}` factor `2`, and `1/√2` scaling**
   (`BambusiCaratiPenati.tex:435` `(2.13)`, `BambusiCaratiPenati.tex:1652–1702`, `arXiv:0802.2211v1`):
   Equations `(2.13)`, `(4.4)`, and `(4.6)` omit the `1/2` factor in front of `φ_xx` (with swapped
   signs in `(2.13)`/`(4.4)`), `(4.1)` (`BambusiCaratiPenati.tex:1653`) omits the factor `2` in
   `X_{Z₀}(ψ)_j = 2 i γ̃ |ψ_j|² ψ_j`, and `(4.7)` (`BambusiCaratiPenati.tex:1702`) writes
   `ψ^a_j(t) = μ e^{it} φ^a(μ j, a μ² t)` without the `1/√2` normalization from
   `ψ_j = (p_j + i q_j)/√2` (`(3.70)`). Since `|ψ_j(μ z^a)|² = (1/2) μ² |φ|²`, the factor `2` in
   `X_{Z₀}` and `1/2` in `|ψ|²` cancel, yielding `-i ∂_τ φ = -(1/2) ∂_{xx} φ + γ |φ|² φ`
   (`IsTwoSidedPeriodicNLS`, `nlsGamma`). Verified in
   `Papers.arxiv_0802_2211.erratum_01_nls_dispersion_and_sqrt2_scaling`.

2. **Leading short-time response bracket and missing step factor**
   (`BambusiCaratiPenati.tex:523–524` `(2.21)`, `BambusiCaratiPenati.tex:1869`, `arXiv:0802.2211v1`):
   Equation `(2.21)` and the unnumbered display at `BambusiCaratiPenati.tex:1869` (directly after
   `(4.14)`) print `4 e^{it} - 3 e^{2it} - e^{-2it} - 6 i e^{it} + 6 i` and omit `s_j = sgn(x)` for
   purely imaginary odd data `z(0) = μ (0, z₀)` (`φ⁰ = i z₀`). Evaluating the Duhamel integral
   against `X_{χ₁₀}` gives
   `(p₁₀ + i q₁₀)ˆ_k = (α / 12) (4 i e^{i ω_k t} + 3 i e^{2it} - i e^{-2it} - 6 i) (s z₀²)ˆ_k`
   with `ψ₁₀ = (p₁₀ + i q₁₀) / √2` (`dbcZ10`, `psiCoeff_dbcZ10_of_purelyImaginary`), preserving
   skew-symmetry and `O(|α|/k³)` spectral decay. Verified at `N = 2, k = 1, j = -1` in
   `Papers.arxiv_0802_2211.erratum_02_dbc_z10_bracket_and_step`.

3. **Typographical inequality in the discrete step sequence**
   (`BambusiCaratiPenati.tex:705` `(3.8)`, `arXiv:0802.2211v1`):
   Equation `(3.8)` prints `s_j = -1` for `j ≤ 1`, overlapping with `s₁ = 1` and `s₀ = 0`.
   Formalized with the intended `s_j = -1` for `j ≤ -1` (`stepSeq`). Verified in
   `Papers.arxiv_0802_2211.erratum_03_stepSeq_definition_typo`.

4. **`sgn` domain typo and sign of `H₀₁` in complex coordinates**
   (`BambusiCaratiPenati.tex:1267–1274` [line `1272`], `BambusiCaratiPenati.tex:1379` `(3.58)`,
   `arXiv:0802.2211v1`):
   Line `1272` defines `sgn(x) = -1` for `x < 1` (intended `x < 0`), and `(3.58)` writes
   `H₀₁ = (a/2) ⟨q, -Δ₁ q⟩` instead of `+(a/2) ⟨q, Δ₁ q⟩`. Formalized with `circleSign` (`x < 0` on
   `(-π, 0)`) and the positive semidefinite Laplacian `+(a/2) ⟨q, Δ₁ q⟩` (`hamH01_eq_sum_laplacian`,
   `hamH01_eq_xi_eta_laplacian`). Verified in
   `Papers.arxiv_0802_2211.erratum_04_sgn_and_hamH01_sign`.

5. **Discrete Laplacian eigenvalue and operator norm**
   (`BambusiCaratiPenati.tex:1445–1457` `Remark 3.7`, `(3.65)`, `arXiv:0802.2211v1`):
   Remark `3.7` and `(3.65)` state that `Δ₁` acts on mode `k` by `sin²(k μ)` with operator norm
   `≤ 1`. In fact `(Δ₁ q)_j = 2 q_j - q_{j+1} - q_{j-1}` has eigenvalue `4 sin²(k μ / 2)`, giving
   `‖Δ₁ q‖_{s - s₁, σ} ≤ 4 μ^{s₁} ‖q‖_{s, σ}` for `0 ≤ s₁ ≤ 2` (`norm_cast_discreteLaplacianSeq_le`),
   attaining norm `4` at the Nyquist mode `k = -(N + 1)`. Verified in
   `Papers.arxiv_0802_2211.erratum_05_discrete_laplacian_eigenvalue_norm`.

6. **Homological inverse norm bounds (`L₀⁻¹` and `(L₀ + L₁)⁻¹`) and harmonic flow period**
   (`BambusiCaratiPenati.tex:947–1012` `Lemma 3.3`, `(3.32)`, `(3.34)`–`(3.40)`;
   `BambusiCaratiPenati.tex:1508` unnumbered display in the proof of `Lemma 3.7`,
   `arXiv:0802.2211v1`):
   Lemma `3.3` uses period `T = 1` instead of the true `2π`-period of `harmonicFlow` in
   `(3.34)`–`(3.40)`, concluding `‖L₀⁻¹‖ ≤ 1/2` (`(3.40)` and the unnumbered `‖X_{χ₁₀}‖ ≤ (1/2) ‖X_{H₁}‖`
   display in the proof of Lemma `3.7`) and `‖X_{(L₀ + L₁)⁻¹ f}‖ ≤ (1 / (2 (1 - 3 a))) ‖X_f‖`
   (`(3.32)`). Integrating over `[0, π]` via the half-period symmetry `Ψ^π(z) = -z` yields the
   unperturbed bounds `‖X_{L₀⁻¹ f}‖ ≤ (π / 2) ‖X_f‖` for degree `3` (`hamVecNorm_homologL0Inv1_le`)
   and `‖X_{L₀⁻¹ f}‖ ≤ (π / 4) ‖X_f‖` for degree `4` (`hamVecNorm_homologL0Inv2_le`). For the full
   perturbed inverse `(L₀ + L₁)⁻¹` across `0 ≤ a < 1 / 3`, centering the frequency split around the
   midpoint `(1 + √(1 + 4 a)) / 2` gives a convergent Neumann series with contraction ratio
   `q(a) = (3 π / 2) (√(1 + 4 a) - 1) / (√(1 + 4 a) + 1) < 1` (`homologicalRatio`) and
   `‖X_{(L₀ + L₁)⁻¹ f}‖ ≤ homologicalConst a * ‖X_f‖` (`hamVecNorm_homologSol1_le`,
   `hamVecNorm_homologSol2_le`), where
   `homologicalConst a = (π / (1 + √(1 + 4 a))) / (1 - (3 π / 2) (√(1 + 4 a) - 1) / (√(1 + 4 a) + 1))`.
   Moreover, at `a = 0, α = 1`, both `hamVecNorm (chi10PBC 1)` and `hamVecNorm (chi10Skew 1)` are at
   least `(2/3) ‖X_{H₁}‖` (`> (1/2) ‖X_{H₁}‖`). Verified in
   `Papers.arxiv_0802_2211.erratum_06_homological_inverse_norm_bound`.

7. **Explicit formula for `χ₁₀` in complex coordinates**
   (`BambusiCaratiPenati.tex:761–766` `Theorem 3.1` item 2, `(3.15)`;
   `BambusiCaratiPenati.tex:1470–1492` `Lemma 3.7`, `arXiv:0802.2211v1`):
   Item 2 of Theorem `3.1` (`(3.15)`) prints an overall minus sign and exchanges `(ξ, η)` with
   `(ψ, ψ̄)`, yielding a non-real expression, while the statement of Lemma `3.7` omits `s_j`.
   Formalized with the exact real-valued `χ₁₀` (`chi10`, `chi10_eq_sum_psi`, `chi10_eq_sum_xi_eta`).
   Verified in `Papers.arxiv_0802_2211.erratum_07_theorem_3_1_chi10_formula`.

8. **Spurious factor `i` in `H₂₀(ψ, ψ̄)`**
   (`BambusiCaratiPenati.tex:1582–1597` `Corollary 3.4`, `(3.72)`, `arXiv:0802.2211v1`):
   Substituting `i η_j = ψ̄_j` into the unnumbered `(ξ, η)` expansion directly following `(3.69)`
   (`BambusiCaratiPenati.tex:1530–1536`) leaves spurious factors `i` on the `ψ³ ψ̄` and `ψ ψ̄³`
   terms in `(3.72)` (making `(3.72)` non-real in general). Repaired in `hamH20PBC_eq_sum_psi` and
   `hamH20_eq_sum_psi_of_isSkewSymmetric`. Verified in
   `Papers.arxiv_0802_2211.erratum_08_corollary_3_4_spurious_i` (refuting compiled
   `Corollary 3.4`, `(3.72)`).

9. **Sobolev index shift in `Lemma 4.1`**
   (`BambusiCaratiPenati.tex:1719–1753` `Lemma 4.1`, `arXiv:0802.2211v1`):
   The unnumbered `eqnarray*` at `BambusiCaratiPenati.tex:1747–1753` in the proof of Lemma `4.1`
   bounds `‖X_{Z_r}(ψ^a)‖_{s,0}` via Corollary `3.5` (`(3.75)`) at `s₁ = 1` on `ψ^a ∈ H^{s + 1, 0}`,
   which requires `s + 1 < 5 / 2`, i.e. `s < 3 / 2` (as `oddStepSq` leaves `H^{r,0}` for
   `r ≥ 5/2`). Lemma `4.1` and Theorem `2.1` DBC are proved across the full stated range
   `1 / 2 < s < 5 / 2` by replacing that step with Duhamel integration by parts in time against the
   dispersive phase `1 - ω_k` (`NLSLemma41DBC.lean`). Verified in
   `Papers.arxiv_0802_2211.erratum_09_lemma_4_1_sobolev_shift_range`.

10. **Sobolev regularity range for `z₂` in `Lemma 4.2`**
    (`BambusiCaratiPenati.tex:1792–1823` `Lemma 4.2`, `(4.12)`, `arXiv:0802.2211v1`):
    Lemma `4.2` claims a lossless `O(1)` bound `‖z₂‖_{s,0} ≤ C₂` across all `1 / 2 < s < 5 / 2`
    (citing `(3.67)` at `s₁ = 1` on `ψ^a ∈ H^{s + 1, 0}`), which fails for `s ≥ 3 / 2` because the
    leading discrepancy in `X_{χ₁} - X_{χ₁₀}` decays only like `k^{-3}` and fails to remain
    uniformly bounded in `H^{s,0}` on the exact trajectory. Lossless `‖z₂‖_{s,0} ≤ C₂` is proved
    for `1 / 2 < s < 3 / 2` (`lemma_4_2_dbc_low_analytic`, `lemma_4_2_dbc_low_sobolev`), and across
    `1 / 2 < s < 5 / 2` we prove `‖z₂‖_{s - s₁, 0} ≤ C₂ μ^{s₁ - 1}` for `0 ≤ s₁ ≤ 1`,
    `1 / 2 < s - s₁` (`lemma_4_2_dbc_analytic`, `lemma_4_2_dbc_sobolev`). Verified both structurally
    in `Papers.arxiv_0802_2211.erratum_10_lemma_4_2_z2_regularity_range` and on the exact
    `hamTotal` trajectory at `s = 2` (`a = 1/100, α = β = 1, T = π/2, φ⁰ = phiZeroDatumUnit 2 1`) in
    `Papers.arxiv_0802_2211.erratum_lemma_4_2_s2_trajectory_blowup`.

11. **Short-time asymptotic exponent `μ^{1 - b}` in `Theorem 2.2`**
    (`BambusiCaratiPenati.tex:533–542` `Theorem 2.2`, `(2.22)`, `arXiv:0802.2211v1`):
    Theorem `2.2` (`(2.22)`) claims `‖z₁(t) - z₁₀(t)‖_{s,0} ≤ C μ^{1 - b}` on `|t| ≤ T / μ^b` for
    all `0 < b < 1` and `1 / 2 < s < 5 / 2`, whereas for `3 / 2 < s < 5 / 2` the spatial `H^{r,0}`
    approximation error contributes `μ^{r - s}` with `r < 5 / 2`, exceeding `μ^{1 - b}` whenever
    `b ≤ s - 3 / 2`. We prove the full bound `O(μ^{1 - b} + μ^{r - s})`
    (`theorem_2_2_dbc_general`) and the pure `O(μ^{1 - b})` form for all `0 < b < 1` when
    `1 / 2 < s ≤ 3 / 2` and for `s - 3 / 2 < b < 1` when `3 / 2 < s < 5 / 2`
    (`theorem_2_2_dbc_analytic`, `theorem_2_2_dbc_sobolev`). Verified both structurally in
    `Papers.arxiv_0802_2211.erratum_11_theorem_2_2_short_time_exponent` and on the exact
    `hamTotal` trajectory at `s = 2, b = 1 / 4` in
    `Papers.arxiv_0802_2211.erratum_theorem_2_2_s2_b14_trajectory_counterexample`.

12. **Constants and time-interval modulus in `Lemma A.3`**
    (`BambusiCaratiPenati.tex:1981–2014` `Lemma A.3`, `(A.8)`, `arXiv:0802.2211v1`):
    Estimate `(A.8)` writes `e^{ρ₁ t}` instead of `e^{12 ρ₁ C² |t|}`, omitting the factor
    `3 (2 C)² = 12 C²` from `‖dP(w)‖ ≤ 3 ρ₁ ‖w‖²` on `‖w‖ ≤ 2 C` and the absolute value `|t|` on
    symmetric intervals `[-T, T]`. Formalized with `12 ρ₁ C² |t|` in `duhamel_gronwall_approx_osc`
    and `gronwallBound_le_exp_mul`, and refuted for the printed constant by an explicit cubic ODE
    counterexample on `[-1/100, 1/100]` in
    `Papers.arxiv_0802_2211.erratum_12_gronwall_lemma_a3_constants`.

13. **Nyquist-mode strict contraction in the interpolation operator `I` (`Remark 3.4`)**
    (`BambusiCaratiPenati.tex:1164–1171` `Remark 3.4`, `(3.49)`, `arXiv:0802.2211v1`):
    Remark `3.4` (`(3.49)`) states `‖I q‖_{s,σ} = ‖q‖_{s,σ}` for all lattice sequences `q`. At the
    Nyquist mode `k = -(N + 1)`, preserving exact grid interpolation `(R ∘ I)(q) = q`
    (`evalAnalytic_interpSeq`) scales the continuous trigonometric coefficient by `√(μ / 2)` rather
    than `√μ` (reflecting the `√2` normalization ratio between the discrete Nyquist cosine and the
    continuous cosine basis), so a pure Nyquist mode satisfies `‖I q‖_{s,σ} = ‖q‖_{s,σ} / √2 < ‖q‖_{s,σ}`.
    The formalization proves the general contraction `‖I q‖_{s,σ} ≤ ‖q‖_{s,σ}` (`norm_interpSeq_le`),
    which suffices for Corollary `3.3`, and exact isometry `‖I q‖_{s,σ} = ‖q‖_{s,σ}` whenever the
    Nyquist coefficient vanishes (`norm_interpSeq_eq`), including all skew-symmetric DBC sequences
    (`norm_interpSeq_eq_of_skew`).

14. **Cubic `O(‖z‖³)` term in the first-order transformation remainder of `Theorem 3.1`**
    (`BambusiCaratiPenati.tex:759–772` `Theorem 3.1` item 2, `(3.16)`, `arXiv:0802.2211v1`):
    Equation `(3.16)` bounds `R_T(z) = T(z) - (z + X_{χ₁₀}(z))` by `C μ^{s₁} ‖z‖²_{s,σ}` alone.
    Splitting `T(z) - (z + X_{χ₁₀}(z)) = (T(z) - (z + X_{χ₁}(z))) + X_{χ₁ᵣ}(z)`, the second term
    satisfies `O(μ^{s₁} ‖z‖²)` while the Lie-transform Taylor remainder `T(z) - (z + X_{χ₁}(z))`
    contributes a `μ`-independent `O(‖z‖³)` term. Both `theorem_3_1_pbc` and `theorem_3_1_dbc`
    explicitly retain the sharp bound `C₁ μ^{s₁} ‖z‖² + C₂ ‖z‖³`.

15. **Globally `C^∞` radial-cutoff symplectic flows vs. real analyticity in `Theorems 3.1`–`3.2`**
    (`BambusiCaratiPenati.tex:730–799` `Theorem 3.1`, `BambusiCaratiPenati.tex:850–870` `Theorem 3.2`,
    `arXiv:0802.2211v1`):
    Theorems `3.1` and `3.2` state that the canonical transformation `T` is analytic in a
    neighborhood of the origin. The formalization constructs `lieFlow` (`LieFlow.lean`) as the global
    flow of a smooth radial cutoff (`Real.smoothTransition`) agreeing identically with the polynomial
    generator `χ` on `Metric.ball 0 (lieOuterRadius r M)`. This yields global `ContDiff ℝ ∞`
    symplectomorphisms (`birkhoffTransform`, `kgTransformPBC`, `kgTransformSkew`, `kgTransformDBC`)
    that coincide identically with the exact untruncated polynomial Lie flows on the
    `N, s, σ`-independent balls `Metric.ball 0 (birkhoffRadius ...)` and
    `Metric.ball 0 (kgRadius ...)`.

16. **Globally reflection-invariant cubic extension off `IsSkewSymmetric` (`Remark 3.1`)**
    (`BambusiCaratiPenati.tex:690–723` `Remark 3.1`, `(3.7)`–`(3.8)`, `arXiv:0802.2211v1`):
    The step-extended cubic Hamiltonian `H₁(p, q) = (α / 3) ∑_j s_j q_j³` (`hamH1`) is
    reflection-invariant on `IsSkewSymmetric` (where `q_{-(N+1)} = 0`), but acquires a Nyquist
    boundary discrepancy `(2 α / 3) q_{-(N+1)}³` under `reflectPhase` off `IsSkewSymmetric`
    (`hamH1_reflectPhase`). To apply the abstract Birkhoff normal form (`Theorem 3.2`) with global
    reflection equivariance, the DBC normal-form construction (`LatticeNonlinearitySmoothness.lean`,
    `KleinGordonNormalFormTheorem.lean`) defines `hamH1Skew α := hamH1 α ∘ skewProj` (and
    analogously `hamZ0Skew`), which agrees identically with `hamH1` and `hamZ0` — together with
    their Hamiltonian vector fields and trajectories — on `IsSkewSymmetric` and hence on the
    intrinsic Dirichlet phase space `DBCPhaseSpace`.

## Verification

Build and inspect axioms from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_0802_2211'
```
