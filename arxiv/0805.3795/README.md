# Approximating with Gaussians (`arXiv:0805.3795v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Craig Calcaterra and Axel Boldt, *Approximating with Gaussians* (`arXiv:0805.3795v1`).

## Formalization Notes

All entries below refer to the compiled LaTeX source of Craig Calcaterra and Axel Boldt, *Approximating with Gaussians* (`arXiv:0805.3795v1`, `AppGaussCalcaterraBoldt.tex`), using the shared compiled theorem counter (Theorem 1, Proposition 2, Theorem 3, Remark 4, Remark 5, Theorem 6, Corollary 7, Proposition 8, Corollary 9). All paper declarations live inside `namespace Papers.arxiv_0805_3795` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Verified Statement Discrepancies

#### 1. Backward-difference remainder sign and mean-value interval in Section 2 (proof of Proposition 2)

* **Source location**: Section 2, proof of Proposition 2 (lines 412–426 of `arXiv:0805.3795v1`).
* **Note**: The displayed pointwise backward-difference identity writes the remainder factor as `k^{n+1}` instead of `(-k)^{n+1}` (omitting the alternating sign `(-1)^{n+1}` when `n` is even) and states that all intermediate points `ξ_k` lie between `x` and `x + n t` rather than between `x` and `x - k t` (equivalently inside `[x - n t, x]` for `t > 0`).
* **Formal counterexamples**:
  - `Real.not_exists_backwardDiff_cube_eq_positive_pow` (`Papers/arxiv_0805_3795/FiniteDifference.lean`): for `g(y) = y^3` and `n = 2`, no `ξ_k` satisfies the displayed identity with `k^{n+1}` in place of `(-k)^{n+1}`.
  - `Real.not_exists_backwardDiff_gaussian_xi_mem_Icc_add` (`Papers/arxiv_0805_3795/FiniteDifference.lean`): for `g(y) = exp (-y^2)`, `n = 1`, `x = 1`, and `t = 1`, no `ξ ∈ [1, 2]` satisfies the identity since the actual backward-difference remainder evaluates `g''` on `[0, 1]`.
* **Formalization**: `Real.exists_iteratedDeriv_eq_backwardDiff_sub_error` (`Papers/arxiv_0805_3795/FiniteDifference.lean`) establishes the exact remainder with `(-k : ℝ) ^ (n + 1)` and `ξ_k` between `x` and `x - k t`, from which Proposition 2 (`Real.isBigO_lp_div_backward_diff_gaussian`) follows cleanly.

#### 2. Fourier shift sign in Section 4 (proof of Theorem 6)

* **Source location**: Section 4, proof of Theorem 6 (line 1190 of `arXiv:0805.3795v1`).
* **Note**: Under the Fourier transform convention `𝓕[f](s) = (2π)^{-1/2} ∫_ℝ f(x) e^{-i s x} dx`, the displayed shift rule states `𝓕[f(x + r)](s) = e^{-i r s} 𝓕[f](s)`. By substitution `u = x + r`, the actual shift rules are `𝓕[f(x + r)](s) = e^{+i r s} 𝓕[f](s)` and `𝓕[f(x - r)](s) = e^{-i r s} 𝓕[f](s)` (and the remainder of the proof at lines 1238–1253 applies the `x - n t` shift to obtain `e^{-i n t s}`).
* **Formal counterexample**: `MeasureTheory.not_ae_eq_paperFourierTransformLp_translate_add_neg` (`Papers/arxiv_0805_3795/GaussianWeightedFourier.lean`) refutes `𝓕[f(x + 1)](s) = e^{-i s} 𝓕[f](s)` almost everywhere for `f(x) = exp (-x^2)`.
* **Formalization**: `MeasureTheory.coeFn_paperFourierTransformLp_translate_add` (`e^{+i r s}`) and `MeasureTheory.coeFn_paperFourierTransformLp_translate_sub` (`e^{-i r s}`) in `Papers/arxiv_0805_3795/GaussianWeightedFourier.lean`.

#### 3. Missing normalization factor in the Section 4 convolution bound (proof of Theorem 6)

* **Source location**: Section 4, proof of Theorem 6 (lines 1212–1222 of `arXiv:0805.3795v1`).
* **Note**: The displayed Cauchy–Schwarz estimate for `f₂(x) = (2π)^{-1/2} (e^{-·^2} * 𝓕⁻¹[f])(x)` writes
  `∫ |∫ (2π)^{-1/2} g(x - y) e^{-y^2} dy|^2 dx ≤ (2π)^{-1} ∫∫ |g(x - y)|^2 e^{-2 y^2} dy dx`,
  omitting the factor `∫ e^{-y^2} dy = √π` from Cauchy–Schwarz on `e^{-y^2/2} · (g(x - y) e^{-y^2/2})` (and squaring `e^{-y^2}` to `e^{-2 y^2}` in the integrand).
* **Formal counterexample**: `MeasureTheory.not_norm_sq_gaussianConvFun_le_double_integral` (`Papers/arxiv_0805_3795/GaussianWeightedFourier.lean`) shows that for `g(x) = exp (-x^2)` the left-hand side exceeds the displayed right-hand side (`√π / 4 > 1 / 4` after canceling common factors).
* **Formalization**: `MeasureTheory.norm_gaussianConvLp_le` (`‖f₂‖₂ ≤ (1 / √2) ‖g‖₂`) and `MeasureTheory.norm_sq_gaussianConvLp_le` (`‖f₂‖₂² ≤ (1 / 2) ‖g‖₂²`) in `Papers/arxiv_0805_3795/GaussianWeightedFourier.lean`, proved via Young's convolution inequality (`‖e^{-·^2}‖₁ = √π`).

#### 4. Coefficient prefactor and integrability hypothesis in Section 4 (proof of Corollary 7)

* **Source location**: Section 4, proof of Corollary 7 (lines 1300–1313 of `arXiv:0805.3795v1`).
* **Note**:
  1. Substituting `f₂(x) = (2π)^{-1/2} (e^{-·^2} * 𝓕⁻¹[f])(x)` into Theorem 3's prefactor `(-1)^n / (n! √π)` yields `(-1)^n / (n! √2 π)` rather than `(-1)^n / (n! 2π)` (the constant `(2π)^{-1/2} · π^{-1/2} = (√2 π)^{-1}`, not `(2π)^{-1}`).
  2. As in Theorem 3, the untruncated integral coefficient formula requires `f₂(x) e^{x^2 / 2}` to be integrable / square-integrable (on a general bounded-interval target `f ∈ L²([a, b], ℝ)`, the cutoff `f₂ · χ_{[-M, M]}` is used instead).
* **Formal counterexamples**:
  - `MeasureTheory.lowFreqTrigCoeff_zero_ne_two_pi_formula` (`Papers/arxiv_0805_3795/LowFrequencyTrig.lean`): for `f = 𝓕[e^{-x^2}]` at `N = 0, n = 0`, `lowFreqTrigCoeff f 0 t 0 = 1 / √2 ≠ 1 / 2`.
  - `MeasureTheory.lowFreqTrigCoeff_ne_two_pi_formula_of_memLp` (`Papers/arxiv_0805_3795/LowFrequencyTrig.lean`): for `g(x) = e^{-3x^2}` and `f = 𝓕[g] ≠ 0`, `f₂(x) e^{x^2 / 2} = (2√2)^{-1} e^{-x^2/4} ∈ L²(ℝ)` holds while the `1 / (2π)` prefactor differs from the true coefficient.
* **Formalization**: `MeasureTheory.lowFreqTrigCoeff` (with `(-1)^n / (n! √2 π)`), `MeasureTheory.exists_lowFreqTrigCoeff_gaussianWeightedNorm_lt_of_memLp`, `MeasureTheory.exists_cutoff_lowFreqTrigCoeff_interval_lt`, and the unconditional Corollary 7 `MeasureTheory.exists_lowFreqTrig_interval_lt` in `Papers/arxiv_0805_3795/LowFrequencyTrig.lean`.

#### 5. Lower summation index in Section 6 (Appendix remainder sum)

* **Source location**: Section 6, Appendix (line 1668 of `arXiv:0805.3795v1`).
* **Note**: The evaluated `(n + 1)`-point Taylor expansion writes the remainder sum starting from `i = 1` (`∑_{i=1}^n c_i k_i^{n+1} f^{(n+1)}(ξ_i)`) instead of `i = 0`, omitting the `i = 0` term `c_0 k_0^{n+1} f^{(n+1)}(ξ_0)`. That term vanishes for forward-difference nodes `k_0 = 0` (and is restored on line 1688), but is nonzero for general distinct nodes with `k_0 ≠ 0`.
* **Formal counterexample**: `Real.not_exists_finiteDiff_sum_drop_zero` (`Papers/arxiv_0805_3795/FiniteDifference.lean`) exhibits `nodes = ![1, 2]`, `k = 1`, `f(y) = y^2`, `x = 0`, `t = 1`.
* **Formalization**: `Real.exists_iteratedDeriv_eq_finiteDiff_sub_error` (`Papers/arxiv_0805_3795/FiniteDifference.lean`) sums over all `i ∈ Finset.range (n + 1)` starting at `i = 0`.

### Minor Typographical Notes

* **Section 1 (line 141 of `arXiv:0805.3795v1`)**: The piecewise display defining `χ_{[-11, -10]}` prints the interval condition with reversed endpoints `x ∈ [-10, -11]` instead of `x ∈ [-11, -10]`. Formalized on the intended interval `[-11, -10]` in `MeasureTheory.exists_gaussianBumpCoeff_approx_indicator_neg_eleven_neg_ten` (`Papers/arxiv_0805_3795/MainTheorem.lean`).
* **Section 4, proof of Proposition 8 (line 1348 of `arXiv:0805.3795v1`)**: The odd-part formula `(g(x) - g(-x)) / 2` is printed with subscript `g_e` instead of `g_o`. Formalized cleanly as `Real.evenPart` and `Real.oddPart` (`Papers/arxiv_0805_3795/LowFrequencyTrig.lean`).

## Source & Attribution

* **Title**: Approximating with Gaussians
* **Authors**: Craig Calcaterra, Axel Boldt
* **Copyright**: Copyright © 2008 Craig Calcaterra, Axel Boldt (retained under the source license)
* **Source**: [arXiv:0805.3795](https://arxiv.org/abs/0805.3795) (`arXiv:0805.3795v1`, dated 2008-05-25)
* **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — [license summary](https://creativecommons.org/licenses/by/3.0/), [legal code](https://creativecommons.org/licenses/by/3.0/legalcode)
* **Disclaimer of Warranties**: The original paper is provided as-is without warranties of any kind (Sections 5–6 of the CC BY 3.0 legal code).
* **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_0805_3795.lean`, `Papers/arxiv_0805_3795/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, theorems, and proofs of `arXiv:0805.3795v1` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Scope**: Every formalizable theorem, proposition, corollary, remark, concrete example, and appendix derivation in the compiled text of `arXiv:0805.3795v1` (`AppGaussCalcaterraBoldt.tex`) is formalized across nine modules under `namespace Papers.arxiv_0805_3795`, including both `L²(e^{x²/2})` and `L¹(e^{x²/2})` convergence regimes for the explicit Hermite/backward-difference coefficients, continuous least-squares normal equations, Gaussian-weighted low-frequency trigonometric density, uniform `C([a, b], ℝ)` approximation and algebraic non-closure, distributional Gaussian filters on `𝓢'(ℝ, ℂ)`, and bang-bang controllability of the transport-source PDE `u_t = c₁(t) u_x + c₂(t) e^{-x²}`.
* **Statement Discrepancies**: Five minor proof/coefficient discrepancies in `arXiv:0805.3795v1` (verified with formal Lean counterexamples and amended statements) and two typographical notes are documented in `## Formalization Notes`.

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_0805_3795`.

| Source Section (`arXiv:0805.3795v1`) | Module | Key Declarations |
|:--- |:--- |:--- |
| §1 (Theorem 1), §2 (Theorem 3) | [MainTheorem.lean](Papers/arxiv_0805_3795/MainTheorem.lean) | `Real.gaussianBumpCoeff`, `MeasureTheory.exists_gaussianTranslateLp_sum_lt`, `MeasureTheory.exists_gaussianBumpCoeff_sum_lt_of_integrable`, `MeasureTheory.exists_cutoff_and_gaussianBumpCoeff_lt`, `MeasureTheory.dense_span_gaussianTranslateLp_Ici` |
| §2 (Proposition 2), §6 (Appendix, Equations (8)–(9)) | [FiniteDifference.lean](Papers/arxiv_0805_3795/FiniteDifference.lean) | `Real.gaussianFun`, `Real.exists_iteratedDeriv_eq_backwardDiff_sub_error`, `Real.isBigO_lp_div_backward_diff_gaussian`, `Real.finiteDiffCoeffs`, `Real.exists_iteratedDeriv_eq_finiteDiff_sub_error` |
| §2 (Hermite orthogonality and expansion, Equations (3)–(5)) | [HermiteExpansion.lean](Papers/arxiv_0805_3795/HermiteExpansion.lean) | `Real.physHermite`, `Real.hermiteDerivCoeff`, `MeasureTheory.tendsto_hermiteDerivCoeff_sum_of_memLp`, `MeasureTheory.tendsto_hermiteDerivCoeff_indicator_Icc_sum` |
| §2 (Theorem 3, `L¹(e^{x²/2})` regime) | [HermiteTail.lean](Papers/arxiv_0805_3795/HermiteTail.lean) | `Real.integrable_mul_exp_sq_iteratedDeriv_of_integrable`, `MeasureTheory.tendsto_hermiteDerivCoeff_sum_of_integrable` |
| §2 (Remark 4, Remark 5), §4 (4D non-density), §5 (flows & Corollary 9) | [SignalApplications.lean](Papers/arxiv_0805_3795/SignalApplications.lean) | `ContinuousMap.exists_norm_sub_sum_gaussianTranslate_lt`, `ContinuousMap.not_mul_mem_span_gaussianTranslate_Icc`, `MeasureTheory.topologicalClosure_span_gaussianTranslateLp_dyadic_eq_top`, `MeasureTheory.funTranslationFlow`, `MeasureTheory.tendsto_commutator_funTranslationFlow_vecTranslationFlow`, `TemperedDistribution.gaussianFilterDist`, `MeasureTheory.exists_gaussianFilter_sum_delta_approx` |
| §3 (Least-squares normal equations) | [LeastSquares.lean](Papers/arxiv_0805_3795/LeastSquares.lean) | `Real.gaussianGramMatrix`, `Real.posDef_gaussianGramMatrix`, `MeasureTheory.leastSquaresCoeffs`, `MeasureTheory.eq_leastSquaresCoeffs_iff_normal_eq`, `MeasureTheory.leastSquaresError_leastSquaresCoeffs_lt_of_ne` |
| §4 (Gaussian-weighted Fourier & convolution bounds) | [GaussianWeightedFourier.lean](Papers/arxiv_0805_3795/GaussianWeightedFourier.lean) | `MeasureTheory.gaussianWeightMeasure`, `MeasureTheory.gaussianWeightedNorm`, `MeasureTheory.paperFourierTransformLp`, `MeasureTheory.gaussianConvLp`, `MeasureTheory.norm_gaussianConvLp_le` |
| §4 (Theorem 6, Corollary 7, Proposition 8) | [LowFrequencyTrig.lean](Papers/arxiv_0805_3795/LowFrequencyTrig.lean) | `MeasureTheory.exists_lowFreqExp_gaussianWeightedNorm_lt`, `MeasureTheory.exists_lowFreqTrig_interval_lt`, `MeasureTheory.exists_dyadic_lowFreqTrig_interval_lt`, `MeasureTheory.lowFreqTrigCoeff`, `MeasureTheory.exists_lowFreqCos_interval_lt` |
| §5 (Equation (7), bang-bang PDE control) | [BangBangControl.lean](Papers/arxiv_0805_3795/BangBangControl.lean) | `MeasureTheory.continuous_gaussianTranslateLp`, `MeasureTheory.exists_bangBang_exact_gaussianSum`, `MeasureTheory.exists_bangBang_gaussianControl_approx`, `MeasureTheory.exists_bangBang_exact_gaussianTranslate_neg_ten` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_0805_3795
```
