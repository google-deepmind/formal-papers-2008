# Formalization of `arXiv:0804.0117v1`: Commutative Rings of Two-Variable Matrix Differential Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a Commutative Ring of Two Variable Differential Operators with Matrix Coefficients*
- **Author(s)**: A. E. Mironov
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0804.0117 (`arXiv:0804.0117v1`); arXiv math-ph (2008)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory contains a Lean 4 formalization of A. E. Mironov, *"On a Commutative Ring of Two Variable Differential Operators with Matrix Coefficients"* (`arXiv:0804.0117v1`, `main.tex`), conducted entirely inside `namespace Papers.arxiv_0804_0117`.

- **Canonical carriers**: Built directly on `TauCeti.ComplexProjectiveSpace`, `TauCeti.analyticGerms`, `TauCeti.differentialOperators`, and `PaperLib` projective, analytic-germ, Siegel upper half-space, and Riemann theta (`AlgebraicGeometry.riemannTheta`) carriers.
- **Formalization notes**: All compiled results of the paper are formalized. Theorem 1 (`exists_algHom_injective_matrixDiffOp2`) and Lemma 1 (`linearIndependent_baBasis`) hold unconditionally as stated; Lemma 2, Theorem 2, and the Section 3.2 explicit operators incorporate four repairable mathematical adjustments detailed in [Formalization Notes](#formalization-notes) alongside standard-Lean-axioms counterexamples in [`ExplicitErrata.lean`](Papers/arxiv_0804_0117/ExplicitErrata.lean).

---

## Module Map

All 15 modules live under [`Papers/arxiv_0804_0117/`](Papers/arxiv_0804_0117/) and are imported directly (no umbrella root module).

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| [`ProjectiveGamma.lean`](Papers/arxiv_0804_0117/ProjectiveGamma.lean) | §§1, 2.2 | `CP1`, quotient surface `Gamma`, bihomogeneous forms `(1)` and `(4)`, `3`-dimensional solution space `finrank_sectionEq4Submodule`, and commutative ring `MeromorphicGammaRing` ($A_f$). |
| [`GammaCoordinate.lean`](Papers/arxiv_0804_0117/GammaCoordinate.lean) | §§2.2, 3.1 | Standard projective basis `stdVec1`, `stdVec2`, normalized curve `fStd K`, `GL (Fin 2) ℂ` coordinate reductions, and degenerate monomial form `w₁ z₂`. |
| [`GammaDivisibility.lean`](Papers/arxiv_0804_0117/GammaDivisibility.lean) | §3.1 | Vanishing divisibility on `{f = 0}` and finite-intersection curve-restriction cancellation `dvd_of_dvd_mul_at_intersection`. |
| [`AnalyticDiffOp.lean`](Papers/arxiv_0804_0117/AnalyticDiffOp.lean) | §1 | Analytic germs `AnalyticGerm2 p₀`, partial derivations `partialX`/`partialY`, Ore/Weyl ring `DiffOp2 p₀`, faithful action landing in `TauCeti.differentialOperators`, and `MatrixDiffOp2 p₀`. |
| [`GeneralConstruction.lean`](Papers/arxiv_0804_0117/GeneralConstruction.lean) | §§1, 2.1 | Uniqueness-implies-freeness (`linearIndependent_of_unique_matrix_solution`), spectral closure (`smul_mem_span_of_matrix_eigen`), `ringHomOfUniqueMatrixEigen`, order filtration rank formula `(3)` (`finrank_filtrationRank2Submodule`), $g = 2$ specialization (`rank2_formula_nakayashiki_g2`), Nakayashiki theta quotient periodicity (`nakayashikiThetaQuotient_add_latticePoint`), and graded-freeness counterexample (`free_diffOp2_module_nonstandard_filtration_rank`). |
| [`BakerAkhiezerAmbient.lean`](Papers/arxiv_0804_0117/BakerAkhiezerAmbient.lean) | §2.2 | Ambient Baker–Akhiezer quotient space `BakerAkhiezerAmbient`, faithful evaluation `evalBA`, and `DiffOp2 p₀`-module structure. |
| [`BakerAkhiezerModule.lean`](Papers/arxiv_0804_0117/BakerAkhiezerModule.lean) | §2.2 | `MeromorphicGammaRing`-action, equivalence `(5) ↔ (5')` (`satisfiesGluingId5_iff_num`), filtration `baFiltrationSubmodule` ($M(n)$), and `baModule` ($M = \bigcup_{n \ge 1} M(n)$). |
| [`BakerAkhiezerRank.lean`](Papers/arxiv_0804_0117/BakerAkhiezerRank.lean) | §2.2 | Coordinate characterization of `(5')`, freeness and exact rank `finrank_baFiltrationSubmodule` ($n(n+1)$), matching `(3)` at $m_0 = 1$. |
| [`BakerAkhiezerFreeness.lean`](Papers/arxiv_0804_0117/BakerAkhiezerFreeness.lean) | §3.1 | Top-order symbol expansion, **Lemma 1** (`linearIndependent_baBasis`), **repaired Lemma 2** (`baFiltrationSubmodule_eq_filtrationRank2Submodule`, `baModule_eq_span`), and **repaired Theorem 2** (`unique_diffOp2_rep_of_mem_baModule`). |
| [`OperatorEmbedding.lean`](Papers/arxiv_0804_0117/OperatorEmbedding.lean) | §1, §3.1 | Homomorphism `baEigenOpAlgHom`, non-degenerate & degenerate reductions, unconditional **Theorem 1** (`exists_algHom_injective_matrixDiffOp2`), and non-vacuity (`nonvacuous_theorem1_stdZero`). |
| [`ExplicitSetup.lean`](Papers/arxiv_0804_0117/ExplicitSetup.lean) | §3.2 | Explicit curve `exF`, sections `exF₁`, `exF₂`, intersection points `exP₁`, `exP₂`, `exQ₁`, `exQ₂`, Baker–Akhiezer basis `exPsi₁`, `exPsi₂`, ratio formula `(10)`, determinant `exDet`, and generators `exLam₁`–`exLam₄`. |
| [`ExplicitEmbedding.lean`](Papers/arxiv_0804_0117/ExplicitEmbedding.lean) | §3.2 | Distinctness `exPQ_pairwise_distinct`, sharp non-degeneracy locus `germEval_exDet_ne_zero_iff` (`e^x ≠ e^y`), `exBaEigenOpAlgHom`, and cleared polynomial criterion (`cleared_row1_eq`, `cleared_row2_eq`). |
| [`ExplicitOperators.lean`](Papers/arxiv_0804_0117/ExplicitOperators.lean) | §3.2 | Global cleared identity `op2_row0_cleared_mulVec` (valid at `(0, 0)`), repaired explicit operators `exOp₁`–`exOp₄`, and eigenfunction equations `exOp₁_mulVec`, `exOp₂_mulVec`. |
| [`ExplicitCommutingOps.lean`](Papers/arxiv_0804_0117/ExplicitCommutingOps.lean) | §3.2 | Eigenfunction equations `exOp₃_mulVec`, `exOp₄_mulVec`, identifications `exOp₁_eq_exBaEigenOpAlgHom`–`exOp₄_eq_exBaEigenOpAlgHom`, pairwise commutativity `exOp_commute`, and non-vacuity witness `nonvacuous_explicitExample_log2`. |
| [`ExplicitErrata.lean`](Papers/arxiv_0804_0117/ExplicitErrata.lean) | §§3.1, 3.2 | Counterexamples and negated universal disproofs (`literal_lemma2_disproof`, `literal_theorem2_disproof`, `paperOp2_ne_eigen_at_log2`, `paperOp3_ne_eigen_at_log2`, `paperOp4_ne_eigen_at_log2`). |

---

## Main Formalized Results

- **Theorem 1** (`Papers.arxiv_0804_0117.exists_algHom_injective_matrixDiffOp2`): For every pair of distinct points `[v₁] ≠ [v₂] ∈ ℂP¹`, every nonzero bidegree-`(1, 1)` form `f` satisfying `(1)` with `A ≠ 0`, and every base point `p₀ ∈ ℂ × ℂ`, there exists an injective `ℂ`-algebra homomorphism `D : MeromorphicGammaRing v₁ v₂ f A hf1 hf0 →ₐ[ℂ] MatrixDiffOp2 p₀`.
- **Rank Formula `(3)`** (`Papers.arxiv_0804_0117.finrank_filtrationRank2Submodule`): Under linear independence of `ψ₁, ψ₂` over `DiffOp2 p₀`, `M(m)` has `AnalyticGerm2 p₀`-rank `m(m + 1)/2 + (m - m₀ + 1)(m - m₀ + 2)/2` for `m ≥ m₀ ≥ 1` (and `n(n + 1)` for `baFiltrationSubmodule` at `m₀ = 1`).
- **Lemma 1** (`Papers.arxiv_0804_0117.linearIndependent_baBasis`): Under `{f = 0} ∩ {f₁ = 0} ⊆ {[P₁], [P₂]}`, `f₂(Pᵢ) ≠ 0`, and `det(hᵢ(Pⱼ)) ≠ 0` in `AnalyticGerm2 p₀`, `(ψ₁, ψ₂)` is `DiffOp2 p₀`-linearly independent.
- **Repaired Lemma 2 & Theorem 2** (`Papers.arxiv_0804_0117.baFiltrationSubmodule_eq_filtrationRank2Submodule`, `baModule_eq_span`, `unique_diffOp2_rep_of_mem_baModule`): Adding `germEval p₀ det ≠ 0` yields `M(n) = N(n)` for all `n ≥ 1` and `M = N`, giving unique representations `φ = d₁ • ψ₁ + d₂ • ψ₂` over `DiffOp2 p₀`.
- **Section 3.2 Commuting Operators** (`Papers.arxiv_0804_0117.exOp_commute`, `nonvacuous_explicitExample_log2`): Away from `e^x = e^y`, the four explicit `2 × 2` second-order matrix differential operators `exOp₁`–`exOp₄` satisfy `D(λᵢ) ψ = λᵢ ψ` and pairwise commute `[D(λᵢ), D(λⱼ)] = 0`.

## Formalization Notes

Source paper: A. E. Mironov, *"On a Commutative Ring of Two Variable Differential Operators with Matrix Coefficients"*, `arXiv:0804.0117v1` (`main.tex`).

This formalization documents four mathematical discrepancies between the compiled source text in `arXiv:0804.0117v1` and the exact mathematical statements proved in Lean 4. Every discrepancy below is repairable (Theorem 1 remains true unconditionally, and all downstream results in Section 3 hold under the sharp base-point determinant condition and corrected operator coefficients), and each literal discrepancy is disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`ExplicitErrata.lean`](Papers/arxiv_0804_0117/ExplicitErrata.lean).

---

### 1. Base-Point Non-Vanishing Omitted in Literal Lemma 2 and Theorem 2 (`main.tex:584–592, 689–714`, `arXiv:0804.0117v1`)

- **Compiled claim**: Section 3.1 asserts `M = N` (Theorem 2, `main.tex:584–592`) and `M(n) = N(n)` for `n ≥ 1` (Lemma 2, `main.tex:689–714`) at an expansion point `p₀ = (x₀, y₀)` (fixed at `p₀ = (0, 0)` in Section 2.2, `main.tex:517`), assuming Eq. (10) (`h₁(P₁) h₂(P₂) - h₁(P₂) h₂(P₁) ≠ 0` as a holomorphic germ in `𝒪_{p₀}`). However, the proof of Lemma 2 (`main.tex:692–714`) deduces `M(n) = N(n)` directly from the inclusion `N(n) ⊆ M(n)` and equal `𝒪_{p₀}`-ranks `rank_{𝒪} M(n) = rank_{𝒪} N(n) = n(n + 1)`. Over the non-field local ring `𝒪_{p₀}`, equal rank does not imply equality of a free submodule `N(n) ⊆ M(n)` unless the transition matrix is invertible over `𝒪_{p₀}` (unit determinant in `𝒪_{p₀}`). In particular, the statement omits the pointwise base-point non-vanishing condition `germEval p₀ (det(hᵢ(Pⱼ))) ≠ 0`; in Section 3.2 (`A = 1, Λ = 1, c₁ = 1, c₂ = -1`), `exDet p₀` is nonzero as an analytic germ at every `p₀ ∈ ℂ²`, whereas its pointwise evaluation vanishes on the codimension-1 family of complex lines `e^{x₀} = e^{y₀}` (`x₀ - y₀ ∈ 2πiℤ`, where the pointwise base-point condition `Λ A e^{-x₀ c₁ - y₀ c₂} ≠ 1` fails — including at `p₀ = (0, 0)`).
- **Counterexample at `p₀ = (0, 0)`**:
  - For the Section 3.2 setup (`exF`, `exF₁`, `exF₂`, `exP₁`, `exP₂`, `exH₁`, `exH₂`) at `p₀ = (0, 0)`, all standing hypotheses of Sections 2.2–3.1 hold: `exHᵢ(exPⱼ) ≠ 0` and `exDet (0, 0) ≠ 0` in `AnalyticGerm2 (0, 0)` (`Papers.arxiv_0804_0117.exDet_ne_zero`, `Papers.arxiv_0804_0117.eval_exH_exP_origin_ne_zero`), and `(exPsi₁ (0, 0), exPsi₂ (0, 0))` is `DiffOp2 (0, 0)`-linearly independent (`Papers.arxiv_0804_0117.linearIndependent_diffOp2_exPsi_zero`).
  - Yet `germEval (0, 0) (exDet (0, 0)) = 0` (`Papers.arxiv_0804_0117.germEval_zero_exDet`), and `exLam₂ • exPsi₁ (0, 0) ∈ M(3) ⊆ M` does not lie in `N = DiffOp2 (0, 0) • exPsi₁ (0, 0) + DiffOp2 (0, 0) • exPsi₂ (0, 0)` (`Papers.arxiv_0804_0117.exLam₂_smul_exPsi₁_not_mem_span_zero`).
  - Standard-Lean-axioms disproof theorems: `Papers.arxiv_0804_0117.literal_lemma2_disproof` and `Papers.arxiv_0804_0117.literal_theorem2_disproof`.
- **Sharp repair**: Adding the base-point evaluation condition `germEval p₀ (h₁(P₁) h₂(P₂) - h₁(P₂) h₂(P₁)) ≠ 0` (which in Section 3.2 is `Complex.exp p₀.1 ≠ Complex.exp p₀.2`, proved in `Papers.arxiv_0804_0117.germEval_exDet_ne_zero_iff`) repairs Lemma 2 (`Papers.arxiv_0804_0117.baFiltrationSubmodule_eq_filtrationRank2Submodule`, `Papers.arxiv_0804_0117.baModule_eq_span`) and Theorem 2 (`Papers.arxiv_0804_0117.unique_diffOp2_rep_of_mem_baModule`). For Theorem 1 (`Papers.arxiv_0804_0117.exists_algHom_injective_matrixDiffOp2`), one can always choose `h₁, h₂` with `germEval p₀ det ≠ 0` at any given `p₀ ∈ ℂ × ℂ`, so Theorem 1 holds unconditionally for every `p₀`.

---

### 2. Denominator in `[D(λ₂)]₂₂` (`main.tex:805`, `arXiv:0804.0117v1`)

- **Compiled claim**: In Section 3.2 (`main.tex:805`), the `(∂_x + ∂_y)` term of `[D(λ₂)]₂₂` is printed as
  $$+\frac{e^y(2e^x+e^y)}{8(e^x-e^y)^2}(\partial_x+\partial_y)$$
  with denominator `8`.
- **Disproof**: Defining `Papers.arxiv_0804_0117.paperOp2` literally from `main.tex:787–806`, `Papers.arxiv_0804_0117.paperOp2_ne_eigen_at_log2` proves at `p₀ = (Complex.log 2, 0)` that `paperOp2 p₀ log2_exp_ne` fails `D(λ₂) ψ = λ₂ ψ`.
- **Repair**: The denominator `8` should be `4`, i.e., `+\frac{e^y(2e^x+e^y)}{4(e^x-e^y)^2}(\partial_x+\partial_y)` (consistent with the cleared `16`-fold action identity `lam2_r2_poly`), verified by `Papers.arxiv_0804_0117.exOp₂_mulVec` and `Papers.arxiv_0804_0117.exOp₂_eq_exBaEigenOpAlgHom`.

---

### 3. Sign and Derivative Term in `[D(λ₃)]₁₂` (`main.tex:814`, `arXiv:0804.0117v1`)

- **Compiled claim**: In Section 3.2 (`main.tex:814`), the `(1, 2)` entry `[D(λ₃)]₁₂` is printed as
  $$\frac{e^{x+y}}{8(e^y-e^x)^2}(\partial_x-\partial_y)^2.$$
- **Disproof**: Defining `Papers.arxiv_0804_0117.paperOp3` literally from `main.tex:810–827`, `Papers.arxiv_0804_0117.paperOp3_ne_eigen_at_log2` proves at `p₀ = (Complex.log 2, 0)` that `paperOp3 p₀ log2_exp_ne` fails `D(λ₃) ψ = λ₃ ψ`.
- **Repair**: `[D(λ₃)]₁₂` should be
  $$-\frac{e^{x+y}}{8(e^y-e^x)^2}(\partial_x+\partial_y)^2,$$
  verified by `Papers.arxiv_0804_0117.exOp₃_mulVec` and `Papers.arxiv_0804_0117.exOp₃_eq_exBaEigenOpAlgHom`.

---

### 4. Denominator Sign in the `∂_y` Term of `[D(λ₄)]₂₁` (`main.tex:845`, `arXiv:0804.0117v1`)

- **Compiled claim**: In Section 3.2 (`main.tex:845`), the `∂_y` term of `[D(λ₄)]₂₁` is printed as
  $$\frac{9e^x-3e^{2x-y}+5e^y+e^{2y-x}}{e^x-e^y}\partial_y$$
  with denominator `e^x - e^y`.
- **Disproof**: Defining `Papers.arxiv_0804_0117.paperOp4` literally from `main.tex:831–856`, `Papers.arxiv_0804_0117.paperOp4_ne_eigen_at_log2` proves at `p₀ = (Complex.log 2, 0)` that `paperOp4 p₀ log2_exp_ne` fails `D(λ₄) ψ = λ₄ ψ`.
- **Repair**: The denominator in the `∂_y` term should be `e^y - e^x` (equivalently, negating that coefficient relative to `e^x - e^y`, opposite in sign to the `∂_x` term's denominator `e^x - e^y`, analogous to `[D(λ₂)]₂₁` and `[D(λ₃)]₂₁`), verified by `Papers.arxiv_0804_0117.exOp₄_mulVec`, `Papers.arxiv_0804_0117.exOp₄_eq_exBaEigenOpAlgHom`, `Papers.arxiv_0804_0117.exOp_commute`, and `Papers.arxiv_0804_0117.nonvacuous_explicitExample_log2`.
