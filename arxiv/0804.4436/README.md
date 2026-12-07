# Uniqueness Theorems for Point Source Expansions: DIDACKS V (`arXiv:0804.4436v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alan Rufty's preprint *Uniqueness Theorems for Point Source Expansions: DIDACKS V* (`arXiv:0804.4436v1`).

## Formalization Notes

All main numbered definitions, lemmas, and theorems in Alan Rufty's *Uniqueness Theorems for Point Source Expansions: DIDACKS V* (`arXiv:0804.4436v1`, compiled text in `main.tex` prior to `\end{document}`) are mathematically sound and hold verbatim as stated. Four intermediate display equations in Sections 5 and 7 contain typographical misprints under the paper's standing assumptions; each is recorded below alongside its compiling Lean counterexample on genuine intended-domain carriers and its proved amended statement.

### 1. First-order planar multipole display (`Section 5`, Equation `(37a)`)

- **Source location**: `arXiv:0804.4436v1`, Section 5, Equation `(37a)` (`main.tex` line 468).
- **Note**: The second equality in Equation `(37a)` prints
  $$\mathbb{B}_k^{(1)} = -\,\frac{x - x_k}{|\vec{X} - \vec{X}_k|^2},$$
  repeating $x - x_k$ from $\mathbb{A}_k^{(1)}$ in place of $y - y_k$. Earlier in Equation `(17)` (`main.tex` line 297) and by the defining relation $\mathbb{B}_k^{(1)} \equiv \mathbb{M}_2^{[k]} = \frac{\partial}{\partial y} \ln |\vec{X} - \vec{X}_k|^{-1}$ (Equation `(34)`, `main.tex` line 452), the numerator is $y - y_k$:
  $$\mathbb{B}_k^{(1)} = -\,\frac{y - y_k}{|\vec{X} - \vec{X}_k|^2}.$$
- **Lean counterexample**: [`Papers.arxiv_0804_4436.erratum_Av1_counterexample`](Papers/arxiv_0804_4436/PlanarMultipoles.lean#L963-L973) exhibits $X_0 = (1/2, 0)^T$ ($0 < \lVert X_0 \rVert < 1$) and $X = (0, 1)^T$ ($1 \le \lVert X \rVert$) where $\mathbb{B}_1^{(1)}(X_0, X) \neq -(X_0 - X_{0,0}) / \lVert X - X_0 \rVert^2$.
- **Formalized statement**: [`Papers.arxiv_0804_4436.planarMultipoleB_one_eq`](Papers/arxiv_0804_4436/PlanarMultipoles.lean#L566-L568).

### 2. Third-order pole exponent display (`Section 5`, Equation `(38b)`)

- **Source location**: `arXiv:0804.4436v1`, Section 5, Equation `(38b)` (`main.tex` line 479).
- **Note**: The left-hand side prints $\mathrm{Re}\!\left\{\frac{\mu_k}{(z - z_k)^6}\right\}$ instead of $\mathrm{Re}\!\left\{\frac{\mu_k}{(z - z_k)^3}\right\}$ (which is written with exponent $3$ on the next line in Equation `(39b)`, `main.tex` line 486).
- **Lean counterexample**: [`Papers.arxiv_0804_4436.erratum_Pvals_counterexample`](Papers/arxiv_0804_4436/PlanarMultipoles.lean#L978-L992) exhibits $X_0 = (1/2, 0)^T$ ($0 < \lVert X_0 \rVert < 1$), $X = (2, 0)^T$ ($1 \le \lVert X \rVert$), and $\mu = 1$ where the exponent-$6$ left-hand side does not equal the third-order rational expression.
- **Formalized statement**: [`Papers.arxiv_0804_4436.re_mul_higherPoleBasis_three_eq`](Papers/arxiv_0804_4436/PlanarMultipoles.lean#L722-L731).

### 3. Shifted-block Schur matrix $\mathbf{C}_m$ (`Section 7`, Equation `(61)`)

- **Source location**: `arXiv:0804.4436v1`, Section 7, Equation `(61)` (`main.tex` line 692).
- **Note**: Taking the $N_k$ rows starting at row $m N_k + 1$ in place of $N_k + 1$ in the Schur complement derivation of Equation `(57)` (`main.tex` line 674) yields
  $$\mathbf{C}_m = m N_k \mathbf{I} - \mathbf{G}^{-1}\mathbf{N}\mathbf{G} + \mathbf{X}^{-m N_k}\mathbf{G}^{-1}\mathbf{N}\mathbf{G}\mathbf{X}^{m N_k},$$
  whereas Equation `(61)` prints $-\,\mathbf{G}^{-1}\mathbf{N}\mathbf{G}^{-1}$ with $\mathbf{G}^{-1}$ at the right end of the middle term.
- **Lean counterexample**: [`Papers.arxiv_0804_4436.erratum_Cmatrix3_counterexample`](Papers/arxiv_0804_4436/MixedExpansions.lean#L930-L946) exhibits $N_k = 2$, $m = 1$, and distinct interior nodes $z_0 = (1/2, 1/3)$ where the printed expression with $-\,\mathbf{G}^{-1}\mathbf{N}\mathbf{G}^{-1}$ differs from the Schur-complement matrix with $-\,\mathbf{G}^{-1}\mathbf{N}\mathbf{G}$.
- **Formalized statement**: [`Papers.arxiv_0804_4436.schur_reduction_mixedPole`](Papers/arxiv_0804_4436/MixedExpansions.lean#L513-L567) (for the $m = 1$ Schur reduction of Equation `(57)` and Equation `(59)`).

### 4. Mixed logarithmic and simple-pole elimination display (`Section 7`, Equation `(71)`)

- **Source location**: `arXiv:0804.4436v1`, Section 7, Equation `(71)` (`main.tex` line 775; see also Equations `(68)`–`(70)` at lines 727–773).
- **Note**: In the mixed logarithmic and simple-pole expansion without second-order poles, substituting $\boldsymbol{\rho}'' = -\mathbf{G}^{-1}(\mathbf{N} + \mathbf{I})\mathbf{G}\mathbf{X}\boldsymbol{\mu}$ (where $\rho''_k = z_k^2 \rho_k$) into $\mathbf{G}\mathbf{X}^{N_k}\boldsymbol{\rho}'' + [\mathbf{N} + (N_k + 1)\mathbf{I}]\mathbf{G}\mathbf{X}^{N_k + 1}\boldsymbol{\mu} = 0$ and multiplying on the left by $\mathbf{X}^{-(N_k + 1)}\mathbf{G}^{-1}$ yields
  $$\bigl[(N_k \mathbf{I} - \mathbf{X}^{-1}\mathbf{G}^{-1}\mathbf{N}\mathbf{G}\mathbf{X}) + \mathbf{X}^{-(N_k + 1)}\mathbf{G}^{-1}\mathbf{N}\mathbf{G}\mathbf{X}^{N_k + 1}\bigr]\boldsymbol{\mu} = \mathbf{X}^{-1}\mathbf{G}^{-1}\mathbf{C}\mathbf{G}\mathbf{X}\boldsymbol{\mu} = 0,$$
  whereas Equation `(71)` omits the inner conjugation by $\mathbf{X}$. The paper's verbal conclusion immediately following Equation `(71)`—that combined logarithmic and simple-pole basis functions are linearly independent whenever $\mathbf{C}$ is nonsingular—remains true.
- **Lean counterexample**: [`Papers.arxiv_0804_4436.erratum_muEqn2_counterexample`](Papers/arxiv_0804_4436/MixedExpansions.lean#L952-L977) exhibits $N_k = 2$, $z_0 = (1/2, 1/3)$, and $\boldsymbol{\mu} = (1, 0)$ where the printed matrix action differs from both $\mathbf{X}^{-1}\mathbf{G}^{-1}\mathbf{C}\mathbf{G}\mathbf{X}\boldsymbol{\mu}$ and the conjugated operator.
- **Amended statements**: [`Papers.arxiv_0804_4436.mixedLogSimplePoleExpansion_eq_zero_of_isUnit_ruftyC`](Papers/arxiv_0804_4436/MixedExpansions.lean#L591-L673) and [`Papers.arxiv_0804_4436.mixedLogPoleExpansion_eq_zero_iff`](Papers/arxiv_0804_4436/MixedExpansions.lean#L829-L895).

## Source & Attribution

- **Title**: *Uniqueness Theorems for Point Source Expansions: DIDACKS V*
- **Author(s)**: Alan Rufty
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0804.4436 (`arXiv:0804.4436v1`); arXiv math-ph (2008)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formal definition, lemma, and theorem in the compiled text of `arXiv:0804.4436v1` (`Definition 3.1`, `Lemma 1`–`Lemma 3`, `Theorem 1`–`Theorem 8`, plus the mixed-type matrix reduction of Section 7 and the branch-cut/series analysis of Appendix A) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` placeholders:

1. **Complex uniqueness and planar harmonic transfer (`Section 3`)**: Formalizes bounded analytic vanishing-at-infinity bases on $\{z \in \mathbb{C} : \lvert z \rvert \ge 1\}$ (`IsUniqueComplexExpansion`), their planar counterparts (`IsUniqueR2Expansion`), and the uniqueness-preserving theorem that real and imaginary parts of a unique complex basis form a unique harmonic basis in $\mathbb{R}^2$.
2. **Complex pole and logarithmic uniqueness (`Section 4` & `Appendix A`)**: Proves branch-cut-free analyticity and power-series expansions on $\{z \in \mathbb{C} : \lvert z \rvert \ge 1\}$ for logarithmic sources $\psi_k(z) = \ln(z / (z - z_k))$ with $\lvert z_k \rvert < 1$, and establishes linear independence on $\{\lvert z \rvert \ge 1\}$ for finite collections of distinct interior simple poles, logarithmic sources, and poles of arbitrary fixed order $m \ge 1$ via Vandermonde nonsingularity.
3. **Planar point-mass, dipole, and higher-order multipole uniqueness (`Section 5`)**: Defines planar point-mass, normalized logarithmic, point-dipole, and higher-order multipole basis functions ($n = 1, 2, 3$) via coordinate Fréchet derivatives, establishes their closed-form rational expressions and complex harmonic completions, and proves linear independence on $\{\vec{X} \in \mathbb{R}^2 : \lvert \vec{X} \rvert \ge 1\}$ for planar point masses (both normalized and unnormalized), point dipoles, and multipoles of orders $1 \le n \le 3$.
4. **Spatial reduction and $\mathbb{R}^3$ uniqueness (`Section 6`)**: Proves that $N_k$ distinct points in $\mathbb{R}^N$ ($N > 1$) determine at most $2 N_k (N_k - 1)$ unit directions (bounded sharply by $N_k (N_k - 1)$) and admit an orthogonal transformation making their hyperplane projections pairwise distinct and nonvanishing; evaluates the exact improper and Lebesgue axial integrals reducing $\mathbb{R}^3$ point-mass and point-dipole counterexamples to $\mathbb{R}^2$ counterexamples; and proves uniqueness of finite $\mathbb{R}^3$ point-mass and point-dipole expansions on $\{\vec{X} \in \mathbb{R}^3 : \lvert \vec{X} \rvert \ge 1\}$.
5. **Mixed-type expansions and matrix $\mathbf{C}$ (`Section 7`)**: Formalizes the $2 N_k \times 2 N_k$ Laurent-coefficient system and Schur complement reduction to $\mathbf{C} = N_k \mathbf{I} - \mathbf{N} + \mathbf{U}^{-1}\mathbf{N}\mathbf{U}$ ($\mathbf{U} = \mathbf{G}\mathbf{X}^{N_k}\mathbf{G}^{-1}$), and resolves the invertibility question raised in Section 7 by proving unconditionally via annihilating Hermite polynomials that $\det \mathbf{C} \neq 0$ for all distinct nonzero complex nodes and that mixed expansions of logarithmic, simple-pole, and double-pole sources are linearly independent.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3, Definition 3.1 | `ComplexUniqueness.lean` | `IsUniqueComplexExpansion`, `IsUniqueR2Expansion` |
| Section 3, Theorem 1 | `ComplexUniqueness.lean` | `complexToR2_uniqueness`, `isUniqueR2Expansion_of_isUniqueComplexExpansion` |
| Section 4, Theorem 2 | `ComplexUniqueness.lean` | `simplePoleExpansion_eq_zero_iff`, `isUniqueComplexExpansion_simplePole` |
| Section 4, Theorem 3 & Appendix A | `ComplexUniqueness.lean` | `analyticOnNhd_complexLogBasis`, `complexLogBasis_hasSum`, `complexLogExpansion_eq_zero_iff` |
| Section 4, Theorem 4 | `ComplexUniqueness.lean` | `higherPoleExpansion_eq_zero_iff`, `isUniqueComplexExpansion_higherPole` |
| Section 5, Equations (33)–(39) & Theorem 5 | `PlanarMultipoles.lean` | `planarMultipoleA`, `planarMultipoleB`, `r2HigherMultipole_eq_zero_iff` |
| Section 5, Theorem 6 | `PlanarMultipoles.lean` | `r2NormalizedPointMass_eq_zero_iff`, `r2PointMass_eq_zero_iff`, `r2PointDipole_eq_zero_iff`, `r2PointQuadrupole_eq_zero_iff` |
| Section 6, Lemma 1 & Axial Integrals | `SpatialGeometry.lean` | `distinctPointDirections_card_le`, `exists_rotation_proj_injective`, `integral_inv_sqrt_sub_inv_sqrt`, `integral_inv_sqrt_cube`, `integral_sub_div_sqrt_cube` |
| Section 6, Lemma 2 & Theorem 7 | `SpatialUniqueness.lean` | `exists_r2PointMassCounterexample_of_r3`, `r3PointMass_eq_zero_iff` |
| Section 6, Lemma 3 & Theorem 8 | `SpatialUniqueness.lean` | `exists_r2PointDipoleCounterexample_of_r3`, `r3PointDipole_eq_zero_iff` |
| Section 7, Schur Reduction & Matrix $\mathbf{C}$ | `MixedExpansions.lean` | `ruftyU`, `ruftyC`, `schur_reduction_mixedPole`, `isUnit_det_ruftyC`, `mixedPoleExpansion_eq_zero_iff`, `mixedLogPoleExpansion_eq_zero_iff` |
| Intended-Domain & Sharpness Witnesses | `SpatialUniqueness.lean`, `MixedExpansions.lean` | `r3_intended_domain_witness`, `complex_and_planar_intended_domain_witness`, `sharpness_complexLog_zero_node` |
