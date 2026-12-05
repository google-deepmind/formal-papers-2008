# Formalization of `arXiv:0807.1697v1`

## Formalization Notes

All references below are to `main.tex` (`arXiv:0807.1697v1`). Every mathematical discrepancy noted here is accompanied by a compiling counterexample and its sharpened theorem in `Papers/arxiv-0807.1697/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Equation `(4)` (`main.tex:148–150`)

- **Compiled source**:
  $$\frac{\partial U(x-\xi)}{\partial x_2} + i \frac{\partial U(x-\xi)}{\partial x_2} = e(x_2 - \xi_2)\,\delta(x_1 - \xi_1).$$
- **Note**: The second term prints $\partial U/\partial x_2$ instead of $\partial U/\partial x_1$. For the distributional kernel `fundamentalDist`, evaluating $(\partial_{x_2} + i\,\partial_{x_2}) V$ on a smooth product bump supported in $\{x_1 > 0\}$ yields a non-zero integral while the right-hand side vanishes (`literalEq4_fails_fundamentalDist` in `Papers/arxiv-0807.1697/FredholmProperty.lean`).
- **Formalized statement**: `cauchyRiemann_fundamentalDist` (`Papers/arxiv-0807.1697/FundamentalSolution.lean`) establishes $(\partial_{e_2} + i\,\partial_{e_1}) V = \delta_0(y_1) \otimes \bigl(\tfrac{1}{2}\operatorname{sign}(y_2)\bigr)$ in $\mathcal{D}'(\mathbb{R}^2, \mathbb{C})$, from which `theorem_one_fundamentalSolution` deduces Theorem 1.

### 2. Equation `(6)` (`main.tex:158–160`)

- **Compiled source**:
  $$U(x - \xi) = \frac{1}{2\pi} \int_0^{x_2} \frac{\theta(t - \xi_2) + \theta(\xi_2 - t)}{t - \xi_2 + i(x_1 - \xi_1)} \, dt.$$
- **Counterexample**: Using the fixed lower integration limit $0$ produces a kernel `literalKernel6` that is neither translation-invariant (`literalKernel6_not_translation_invariant`: `literalKernel6 (1, 0) (0, 1) ≠ literalKernel6 (1, 1) (0, 2)`) nor annihilated by $\partial_{x_2} + i\,\partial_{x_1}$ on $\{x_1 \neq \xi_1\}$ (`literalKernel6_fails_eq4` at $(1, 0)$ with $\xi = (0, 1)$ in `Papers/arxiv-0807.1697/FundamentalSolution.lean`).
- **Formalized statement**: `fundamentalKernel` uses the translation-invariant symmetric antiderivative $V(y_1, y_2) = (2\pi)^{-1}\bigl(\tfrac{1}{2}\log(y_1^2 + y_2^2) - i\arctan(y_2 / y_1)\bigr)$ consistent with `(3)` and `(5)`, satisfying both `(4)` (`cauchyRiemann_fundamentalDist`) and Theorem 1 (`theorem_one_fundamentalSolution`).

### 3. Equation `(7)` (`main.tex:173–179`)

- **Compiled source**:
  `main.tex:175` prints $-\frac{\partial U(x)}{\partial x_2}$ instead of $\frac{\partial u(x)}{\partial x_2}$ and $\gamma'_2(x_1)$ instead of $\gamma'_1(x_1)$ on $x_2 = \gamma_1(x_1)$, and equates the classical boundary integral to $u(\xi)$ for $\xi \in D$ and $\tfrac{1}{2}u(\xi)$ for $\xi \in \Gamma$ (typeset as $\Im$ at `main.tex:178`).
- **Counterexample**: Even with the $\partial u/\partial x_2$ and $\gamma'_1$ integrand typos corrected (`classicalGreenBoundaryLHS`), for the constant composite solution $u \equiv 1$ on `unitDiscDomain` (`Metric.ball 0 1`) at $\xi = 0 \in D$, `classicalGreenBoundaryLHS_unitDiscDomain_one_zero` (`Papers/arxiv-0807.1697/GreenIdentities.lean`) proves `classicalGreenBoundaryLHS unitDiscDomain (fun _ ↦ 1) 0 = 0 ≠ 1`. Integrating `(1)` against $V(x - \xi)$ and applying `(4)` leaves a vertical jump contribution `distributionalEq4BoundaryTerm` along $x_1 = \xi_1$, so `classicalGreenBoundaryLHS D u ξ = u ξ - (1/2) (u(ξ₁, γ₁ ξ₁) + u(ξ₁, γ₂ ξ₁))` for $\xi \in D$ (`classicalGreenBoundaryLHS_eq_interior`).
- **Formalized statement**: Adding `distributionalEq4BoundaryTerm` recovers the exact RHS $u(\xi)$ on $D$ (`eq7_with_distributional_boundary_interior`) and $\tfrac{1}{2}u(\xi)$ on $\Gamma_1 \cup \Gamma_2$ (`eq7_with_distributional_boundary_lowerGraph`, `eq7_with_distributional_boundary_upperGraph`), yielding `(8)` (`necessary_cond_eq8`).

### 4. Theorems 3 and 4 (`main.tex:269–288`): Missing Nonzero Coefficient Hypotheses $\alpha_1, \alpha_2 \neq 0$

- **Compiled source**: Neither Theorem 3 (`main.tex:269–273`) nor Theorem 4 (`main.tex:283–288`, which assumes the hypotheses of Theorem 3 together with linear independence of the boundary operators `(2)` at `main.tex:131`) states $\alpha_1 \neq 0$ and $\alpha_2 \neq 0$, even though `(15)` (`main.tex:262`) divides by $\alpha_1$ and $\alpha_2$. When $\alpha_1 = 0$ and $\alpha_2 = 1$, the boundary conditions $\ell_1 u = \partial_{x_2} u|_{\Gamma_1}$ and $\ell_2 u = \partial_{x_2} u|_{\Gamma_2} + u|_{\Gamma_2}$ are linearly independent.
- **Counterexample**: On `unitDiscDomain` (`IsLyapunovVerticalDomain unitDiscDomain (1 / 2)`), when $\alpha_1 = 0$ and $\alpha_2 = 1$, `theorem_four_fails_when_alpha1_zero` and `infinite_cokernel_when_alpha1_zero` (`Papers/arxiv-0807.1697/AlphaZeroCounterexample.lean`) show that the boundary value problem `(1)–(2)` fails to have a finite-codimensional range: `{bumpData n | n : ℕ}` spans an infinite-dimensional subspace of $C^1([-1, 1])$ boundary data vanishing at $\pm 1$ whose intersection with the range of `(1)–(2)` is $\{0\}$.
- **Formalized statement**: `regularization_eq15` (`Papers/arxiv-0807.1697/Regularization.lean`), `theorem_three_regularization` (`Papers/arxiv-0807.1697/RegularizedKernels.lean`), and `theorem_four_fredholm_property` (`Papers/arxiv-0807.1697/FredholmProperty.lean`) explicitly assume `α₁ ≠ 0` and `α₂ ≠ 0`.

### 5. Theorems 3 and 4 (`main.tex:269–288`): Corner Singularity at $a_1, b_1$ and Restriction to $[c, d] \subset (a_1, b_1)$

- **Compiled source**: Theorem 3 (`main.tex:269–273`) asserts that `(15)` is a regular relation on $[a_1, b_1]$, and Theorem 4 (`main.tex:283–288`) asserts globally on $[a_1, b_1]$ that `(1)–(2)` is Fredholm by reduction to a system of Fredholm integral equations of the second kind with weakly singular kernels for any bounded $x_2$-convex Lyapunov domain $D$.
- **Counterexample**: On the unit disc `unitDiscDomain` (`Metric.ball 0 1`, `a₁ = -1`, `b₁ = 1`, satisfying `isLyapunovVerticalDomain_unitDiscDomain`), the upper and lower graphs meet tangentially with vertical tangents at $\xi_1 = \pm 1$. At $\xi_1 = -1$, `not_integrableOn_graphK2Ker_unitDisc_neg_one` (`Papers/arxiv-0807.1697/FredholmProperty.lean`) proves that the off-diagonal boundary kernel `graphK2Ker unitDiscDomain.γ₂ (unitDiscDomain.lowerGraph (-1))` appearing in `(15)` behaves like $(4\pi)^{-1}(\eta_1 + 1)^{-1}$ as $\eta_1 \to -1^+$ and is not integrable on $[-1, 1]$.
- **Formalized statement**:
  - `theorem_three_regularization` (`Papers/arxiv-0807.1697/RegularizedKernels.lean`) proves global continuity on $[a_1, b_1]$ of the boundary-data Hilbert transform and pointwise validity of `(14)–(15)` on $(a_1, b_1)$, while restricting $L^1([a_1, b_1])$-continuity of the four kernels `kernel14₁`, `kernel14₂`, `kernel15₁`, `kernel15₂` and continuity of `rhs14`, `rhs15` to every compact interior subinterval $[c, d] \subset (a_1, b_1)$.
  - `theorem_four_fredholm_property` (`Papers/arxiv-0807.1697/FredholmProperty.lean`) establishes compactness of `interiorFredholmKernelOp` and the index-zero Fredholm property of the truncated interior operator `interiorFredholmOp = 1 + interiorFredholmKernelOp` on $C([c, d], \mathbb{C})^2$ for every compact interior subinterval $[c, d] \subset (a_1, b_1)$, together with a one-way necessary interior reduction satisfied by every classical solution $u$ of `(1)–(2)` whose right-hand side carries the $u$-dependent outer-collar remainder `(interiorFredholmCollar₁, interiorFredholmCollar₂)` over $[a_1, c] \cup [d, b_1]$ (rather than global Fredholmness of the BVP `(1)–(2)` itself on $[a_1, b_1]$).

### Typographical Notes

- In `(15)` (`main.tex:262`), the left-hand side bracket prints $u(\xi_1, \gamma_1(\xi_1)) + u(x_1, \gamma_2(\xi_1))$ using the dummy integration variable $x_1$ instead of $\xi_1$; `regularization_eq15` (`Papers/arxiv-0807.1697/Regularization.lean`) uses $u(\xi_1, \gamma_2(\xi_1))$.
- In `(3)`'s inner-product note (`main.tex:142`), $(\alpha_1 x - \xi)$ stands for $(\alpha, x - \xi)$; in `(7)` (`main.tex:178`), $\Im$ stands for $\Gamma$; and the inverse-problem section (`main.tex:295–301`) reuses the source equation labels from `(1)` and `(2)` (compiling as equations `(16)` and `(17)` in `main.tex`).

## Source & Attribution

- **Title**: *Investigation of solutions of boundary value problems for a composite type equation with non-local boundary conditions*
- **Author(s)**: N. A. Aliev, A. M. Aliev
- **Copyright**: Copyright © 2008 N. A. Aliev, A. M. Aliev (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0807.1697v1 (`arXiv:0807.1697v1`); arXiv math.AP (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes N. A. Aliev and A. M. Aliev (2008), *"Investigation of solutions of boundary value problems for a composite type equation with non-local boundary conditions"* (`arXiv:0807.1697v1`, compiled source `main.tex`), inside `namespace Papers.arxiv_0807_1697` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Every compiled definition, equation, proposition, and theorem (Theorems 1–4) is formalized alongside concrete non-vacuity witnesses on the open unit disc `unitDiscDomain` (`unitDiscJointWitness`, `isCompositeSolution_im_unitDiscDomain`, `isCompositeSolution_star_sq_unitDiscDomain`). Statement discrepancies identified in `arXiv:0807.1697v1` — specifically the repaired derivative index in `(4)`, the translation-invariant kernel replacing `(6)`, the distributional `(4)` boundary jump in `(7)`, the variable typo in `(15)`, the missing hypotheses `α₁, α₂ ≠ 0` in Theorems 3 and 4, and the restriction of Theorem 3's kernel/RHS regularity and Theorem 4's `C([c, d], ℂ)²` Fredholm operator (one-way necessary interior reduction with `u`-dependent collar terms) to compact interior subintervals `[c, d] ⊂ (a₁, b₁)` due to endpoint corner singularities — are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`. The two open inverse problems in the paper's "Unsolved problems" section (§§1–2, Tikhonov–Lavrent'ev and Stephan) are formalized as problem predicates (`TikhonovLavrentievInverseProblem` and `StephanInverseProblem` in `Defs.lean`); the source paper states no theorems about them.

## Module Map

All modules are exported through [Papers/arxiv-0807.1697.lean](Papers/arxiv_0807_1697/):

- `Defs.lean` — `VerticalConvexDomain`, `IsLyapunovVerticalDomain`, differential and boundary operators `(1)`–`(2)` (`compositeOp`, `IsCompositeSolution`, `lowerBoundaryOp`, `upperBoundaryOp`, `SatisfiesBVP`), inverse problem predicates (`TikhonovLavrentievInverseProblem`, `StephanInverseProblem`), and the `unitDiscDomain` Lyapunov witness.
- `FundamentalSolution.lean` — translation-invariant kernel `fundamentalKernel` `(3)`, distributional form `fundamentalDist`, `(5)` (`lineDerivOp_fundamentalDist_e2`), corrected `(4)` (`cauchyRiemann_fundamentalDist`), **Theorem 1** (`theorem_one_fundamentalSolution`), and counterexamples for literal `(6)` (`literalKernel6_not_translation_invariant`, `literalKernel6_fails_eq4`).
- `GreenSlab.lean` — interior `C²` regularity of `∂_{x₂} u`, local derivatives of `V`, and vertical-slit Green integration (`green_slit_integral_eq`).
- `GreenIdentities.lean` — boundary formula `(7)` with distributional jump term (`classicalGreenBoundaryLHS_eq_interior`, `eq7_with_distributional_boundary_{interior,lowerGraph,upperGraph}`), the `u ≡ 1` witness (`classicalGreenBoundaryLHS_unitDiscDomain_one_zero`), and necessary condition `(8)` (`necessary_cond_eq8`).
- `CauchyInteriorFormula.lean` — interior Cauchy-type integral representation for `∂_{x₂} u` (`cauchy_formula_interior_derivX2`).
- `GraphKernelBounds.lean` — `K₂` boundary pullback `graphK2Ker`, tangential kernel `tangK2Ker`, Hölder-Lyapunov difference bounds, and integrability estimates.
- `TangentialK2PV.lean` — Cauchy principal value along the tangent line (`hasCauchyPV_K2_graph_and_limit`).
- `BoundaryK2Jump.lean` — Sokhotski–Plemelj boundary jump limit of `∂_{x₂} u` on Lyapunov graphs (`boundary_K2_PV_and_eq`).
- `NecessaryConditions.lean` — singular boundary integral equations `(9)`–`(12)` and **Theorem 2** (`theorem_two_necessary_conditions`).
- `KernelSplit.lean` — diagonal splitting `graphK2Ker = cauchy + diagK2Rem`, `C¹`-boundary Hilbert transform continuity, and logarithmic kernel bounds.
- `KernelVBounds.lean` — `kernelV`, its Cauchy principal value `kernelVPV`, and pointwise bounds.
- `KernelVUniform.lean` — uniform truncated principal-value bounds (`norm_cauchyPVTrunc_kernelV_le`, `norm_kernelVPV_le`).
- `KernelInterchange.lean` — Poincaré–Bertrand / Fubini integral interchange (`hasCauchyPV_kernelV_integral`) and radial `L¹`-continuity criteria (`l1_continuousOn_of_interior_radial_bound`, `l1_continuousOn_kernelVPV`, `l1_continuousOn_kernelV`).
- `Regularization.lean` — regularized equations `(13)` (`regularization_eq13_1`–`regularization_eq13_4`), `(14)` (`regularization_eq14`), and `(15)` (`regularization_eq15`).
- `RegularizedKernels.lean` — `IsL1ContinuousOnIcc` regularity of `kernel14₁..15₂` and forcing terms `rhs14, rhs15`, proving **Theorem 3** (`theorem_three_regularization`).
- `CompactKernelOps.lean` — `IsComplexL1ContinuousKernel`, `2 × 2` block compact operators (`block2ComplexKernelCLM`), and index-zero Fredholm perturbation (`isFredholm_one_add_block2ComplexKernelCLM`, `index_one_add_block2ComplexKernelCLM`).
- `AlphaZeroCounterexample.lean` — infinite-codimension range failure of Theorem 4 on `unitDiscDomain` when `α₁ = 0` (`theorem_four_fails_when_alpha1_zero`, `infinite_cokernel_when_alpha1_zero`).
- `FredholmProperty.lean` — interior `[c, d] ⊂ (a₁, b₁)` `2 × 2` Fredholm system `interiorFredholmOp`, **Theorem 4** (`theorem_four_fredholm_property`), corner endpoint non-integrability witness (`not_integrableOn_graphK2Ker_unitDisc_neg_one`), joint non-vacuity witness (`unitDiscJointWitness`), and literal `(4)` counterexample (`literalEq4_fails_fundamentalDist`).
