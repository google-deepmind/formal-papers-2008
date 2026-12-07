# An Isomorphism Between the Completion of an Algebra and Its Carathéodory Extension (`arXiv:0803.1749v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jun Tanaka, *An isomorphism between the completion of an Algebra and its Caratheodory Extension* (`arXiv:0803.1749v1`, 2008-03-12), based on the staged source `main.tex`. All main isometry and $\sigma$-algebra isomorphism theorems are formalized explicitly in the **finite-measure regime** ($\mu(X) < \infty$, `[Fact (μ Set.univ ≠ ∞)]`); the preprint's proposed extension to arbitrary $\sigma$-finite measures with $\mu(X) = \infty$ is formally refuted in [`Errata.lean`](Papers/arxiv_0803_1749/Errata.lean) (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *An isomorphism between the completion of an Algebra and its Caratheodory Extension*
- **Author(s)**: Jun Tanaka
- **Copyright**: Copyright © 2008 Jun Tanaka (retained by the author under CC BY 3.0; no separate copyright line appears in `main.tex`)
- **Source**: [`https://arxiv.org/abs/0803.1749`](https://arxiv.org/abs/0803.1749) (`arXiv:0803.1749v1`, 2008-03-12; `arXiv math.FA`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0), canonical URL [`https://creativecommons.org/licenses/by/3.0/`](https://creativecommons.org/licenses/by/3.0/), legal code [`https://creativecommons.org/licenses/by/3.0/legalcode`](https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without warranties of any kind (see Sections 5 and 6 of the CC BY 3.0 license at [`https://creativecommons.org/licenses/by/3.0/legalcode`](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules ([`Papers/arxiv-0803.1749.lean`](Papers/arxiv_0803_1749/) and `Papers/arxiv-0803.1749/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4 (explicitly scoped to the finite-measure regime, with the two statement notes recorded in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Mathematical scope**: The formalization proves the full construction and main theorems for every algebra of sets `Ω : Set (Set X)` equipped with a **finite** σ-subadditive additive content `μ : AddContent ℝ≥0∞ Ω` (`μ.IsSigmaSubadditive`, `[Fact (μ Set.univ ≠ ∞)]`):
  - metric and Boolean completion `SetAlgebraCompletion hΩ μ` of `Ω / ~`, with lifted valuation `completionMeasure` and unique countable unions `completionSigmaUnion`;
  - identification `isCauchyLimitSet_iff_isCaratheodory` between the Cauchy limit-point σ-algebra `IsCauchyLimitSet hΩ μ` and the Carathéodory σ-algebra of `caratheodoryOuterMeasure`;
  - isometric equivalence `≃ᵢ` (Theorem 1), Boolean order isomorphism `≃o`, and σ-algebra isomorphism `IsSigmaAlgebraIso` (Theorem 2, matching Definition 3) onto `CauchyLimitQuotient hΩ μ` and onto `MeasureAlgebra (caratheodoryExtensionMeasure hΩ μ hσ)` (Section 3).
  - Two discrepancies in the source preprint—requiring finite total measure `μ Set.univ ≠ ∞` rather than arbitrary σ-finiteness, and replacing the non-vanishing tail `⋃_{i ≥ N+1} S_i` in Lemma 2 with the monotone residual `(⋃ i, S i) \ (⋃ i < N, S i)`—are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Formalization Notes

The items below record two statement discrepancies found while formalizing Jun Tanaka, *An isomorphism between the completion of an Algebra and its Caratheodory Extension* (`arXiv:0803.1749v1`, staged 2008-03-12 source in `main.tex`).

### 1. Finite total measure vs. arbitrary σ-finite measures

- **Source location (`arXiv:0803.1749v1`, 2008-03-12)**: Abstract (`main.tex:39`), Section 1 (`main.tex:54` and `main.tex:62`), and Section 3 (`main.tex:294`).
- **Note**: Line 54 writes *"Let ($X$, $\Omega$, $\mu$) denote a measure space where $\mu(X)$ is finite from the $\sigma$-finite property"*, line 62 states *"The $\sigma$-finite case follows from the finite case"* for the identification of the Cauchy limit-point family $\widetilde{\mathbf{S}}$ with the Carathéodory extension, and the Abstract and Section 3 Conclusion state the isomorphism and isometry theorems for an arbitrary $\sigma$-finite measure $\mu$. While the body of Sections 1–2 operates under the standing finite-measure assumption $\mu(X) < \infty$, the extension of these statements to arbitrary $\sigma$-finite measures with $\mu(X) = \infty$ does not hold without changing the metric and completion construction.
- **Counterexample (`Errata.lean`)**: In [`Papers.arxiv_0803_1749.erratum_sigmaFinite_counterexample`](Papers/arxiv_0803_1749/Errata.lean), consider $X = \mathbb{N}$, the algebra `finiteOrCofinite ℕ` of finite and cofinite subsets of $\mathbb{N}$, and the counting content `countContent` (`countContent_isSigmaSubadditive`, `countContent_sigmaFinite`). This space satisfies all σ-finite measure axioms on an algebra of sets, yet:
  1. `countContent Set.univ = ∞` (so $\mu(X)$ is not finite);
  2. `evenNaturals` is Carathéodory-measurable with respect to `caratheodoryOuterMeasure` (`IsCaratheodory`), whereas `¬ IsCauchyLimitSet ... evenNaturals` because every finite or cofinite set has infinite symmetric difference with `evenNaturals`;
  3. every singleton `{2 * k}` belongs to `IsCauchyLimitSet`, yet `⋃ k, {2 * k} = evenNaturals` does not, so `IsCauchyLimitSet` is not a σ-algebra;
  4. `SetAlgebraCompletion` is countable (since `SetAlgebraQuotient` is countable and discrete in its extended uniformity), whereas `MeasureAlgebra` of `caratheodoryExtensionMeasure` embeds `Set ℕ`, so no bijection (and hence no isometry or σ-algebra isomorphism) exists between them.
- **Amended formalization**: All completion, `IsCauchyLimitSet`, and Carathéodory-extension isomorphism theorems in [`CauchyLimitSets.lean`](Papers/arxiv_0803_1749/CauchyLimitSets.lean) and [`MainResult.lean`](Papers/arxiv_0803_1749/MainResult.lean) explicitly assume finite total mass `[Fact (μ Set.univ ≠ ∞)]`.

### 2. Tail-union bound in Lemma 2

- **Source location (`arXiv:0803.1749v1`, 2008-03-12)**: Section 2, Lemma 2 (`main.tex:215-221`).
- **Note**: Under the finite-measure assumption $\mu(X) < \infty$, Lemma 2 asserts the construction of $N_L, K_L$ such that $Y_L = \bigcup_{i=1}^{N_L} B^i_{K_L}$ satisfies
  $$\mu^{\ast}\!\left(\bigcup_{i=1}^{\infty} S_i \triangle \bigcup_{i=1}^{N_L} B^i_{K_L}\right) \le \mu^{\ast}\!\left(\bigcup_{i=N_L+1}^{\infty} S_i\right) + \mu^{\ast}\!\left(\bigcup_{i=1}^{N_L} S_i \triangle \bigcup_{i=1}^{N_L} B^i_{K_L}\right) < \frac{1}{L}.$$
  When the sets $S_i$ are not pairwise disjoint (or $\mu^\ast(\limsup_i S_i) > 0$), the term $\mu^\ast(\bigcup_{i=N_L+1}^\infty S_i)$ need not converge to $0$ as $N_L \to \infty$, so no $N_L, K_L$ satisfy the stated middle inequality.
- **Counterexample (`Errata.lean`)**: In [`Papers.arxiv_0803_1749.erratum_lemma_le1_tail_bound_counterexample`](Papers/arxiv_0803_1749/Errata.lean), on the probability space `(Unit, Set.univ, unitProbContent)` (`unitProbContent Set.univ = 1 ≠ ∞`), taking `S i = Set.univ` and `B i n = Set.univ` satisfies every hypothesis of Lemma 2, yet for every `L ≥ 1` and every `N, K : ℕ`, `caratheodoryOuterMeasure ... (⋃ i ≥ N + 1, S i) = 1`, so the middle sum is `≥ 1` and never `< (L : ℝ≥0∞)⁻¹`.
- **Amended formalization**: In [`Papers.arxiv_0803_1749.exists_finUnion_approx_of_tendsto`](Papers/arxiv_0803_1749/MainResult.lean) and [`Papers.arxiv_0803_1749.completionMk_finUnion_approx_eq_sigmaUnion`](Papers/arxiv_0803_1749/MainResult.lean), the tail term $\bigcup_{i=N_L+1}^\infty S_i$ is replaced by the monotone set-difference residual $(\bigcup_{i=0}^\infty S_i) \setminus (\bigcup_{i < N_L} S_i)$, whose outer measure converges to $0$ as $N_L \to \infty$ when $\mu(X) < \infty$ and yields the exact conclusion $\overline{\{Y_L\}} = \bigcup_i E_i$.

## Module Structure and Source Correspondence

Umbrella module: [`Papers/arxiv-0803.1749.lean`](Papers/arxiv_0803_1749/) (`'Papers.arxiv_0803_1749'`, all declarations in `namespace Papers.arxiv_0803_1749`).

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_0803_1749/Defs.lean) | Section 1 (lines 51–82), Section 2 Definition 1 (lines 117–120) | `caratheodoryOuterMeasure`, `SymmDiffNull`, `IsMuCauchy`, `SetAlgebraQuotient`, `SetAlgebraCompletion`, `completionMk`, `exists_rep_of_mem_completion`, `completionMeasure`, `completionSigmaUnion`, `eq_completionSigmaUnion_of_spec` |
| [`CauchyLimitSets.lean`](Papers/arxiv_0803_1749/CauchyLimitSets.lean) | Section 1 (lines 56, 62, 80) and Section 3 (line 294) | `exists_strictMono_tendsto_limsup`, `IsCauchyLimitSet`, `isCauchyLimitSet_iff_isCaratheodory`, `cauchyLimitMeasurableSpace`, `caratheodoryExtensionMeasure`, `CauchyLimitQuotient`, `cauchyLimitSigmaUnion`, `cauchyLimitQuotientOrderIsoMeasureAlgebra`, `cauchyLimitQuotientIsometricMeasureAlgebra` |
| [`MainResult.lean`](Papers/arxiv_0803_1749/MainResult.lean) | Section 2 (Definition 2, Remark 1, Lemma 1, Theorem 1, Definition 3, Lemma 2, Theorem 2) and Section 3 | `completionToSet`, `isCauchyLimitSet_completionToSet`, `symmDiffNull_limsup_of_completionMk_eq`, `completionToQuotient`, `completionIsometricCauchyLimit`, `IsSigmaAlgebraIso`, `exists_finUnion_approx_of_tendsto`, `completionMk_finUnion_approx_eq_sigmaUnion`, `isSigmaAlgebraIso_completionToQuotient`, `completionOrderIsoCauchyLimit`, `completionOrderIsoMeasureAlgebra`, `completionIsometricMeasureAlgebra`, `isSigmaAlgebraIso_completionToMeasureAlgebra` |
| [`Witnesses.lean`](Papers/arxiv_0803_1749/Witnesses.lean) | Non-vacuity and strict-enlargement witness | `finiteOrCofinite`, `evenNaturals`, `geomSeriesMeasure`, `geomContent`, `geom_intended_domain_witness` |
| [`Errata.lean`](Papers/arxiv_0803_1749/Errata.lean) | Counterexamples for `## Formalization Notes` | `countContent`, `erratum_sigmaFinite_counterexample`, `unitProbContent`, `erratum_lemma_le1_tail_bound_counterexample` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_0803_1749'
lake exe axioms --module 'Papers.arxiv_0803_1749'
```
