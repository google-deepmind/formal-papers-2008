# Quadratic-Argument Approach to Nonlinear Schrödinger Equation and Coupled Ones (`arXiv:0806.4929v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaoping Xu, *"Quadratic-Argument Approach to Nonlinear Schrödinger Equation and Coupled Ones"* (`arXiv:0806.4929v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and formula discrepancies found in `main.tex` (`arXiv:0806.4929v1`) during Lean 4 formalization, together with the amended statements and compiling counterexamples in `Papers.arxiv_0806_4929`.

1. **Section 1, eq. `(1.9)` (`main.tex`, line 193) — sign in Galilean boost phase for `T_2(\varphi)`**:
   The printed transformation writes
   $$T_2(\varphi) = e^{[2(d_1 x + d_3 y) + (d_1^2 + d_3^2)t]i / 4c_2}\varphi(t, x - d_1 t + d_2, y - d_3 t + d_4)$$
   with `+(d_1^2 + d_3^2)t` instead of `-(d_1^2 + d_3^2)t` as in `(1.5)` and `(1.8)`. The printed `+` sign adds a residual `-(d_1^2 + d_3^2)/(2 c_2) \varphi` to `i \varphi_t + c_2(\varphi_{xx} + \varphi_{yy}) + (a_2|\psi|^2 + b_2|\varphi|^2)\varphi`.
   - **Formalized statement**: `solvesCoupledNLSAt_coupledSymmetryT2` in `Papers/arxiv_0806_4929/Symmetries.lean` using `-(d_1^2 + d_3^2)t`.
   - **Compiling counterexample**: `not_solvesCoupledNLSAt_coupledSymmetryT2Printed` in `Papers/arxiv_0806_4929/Symmetries.lean` (`(a_1, b_1, c_1, a_2, b_2, c_2) = (1, 1, 1, 1, 1, 1)`, `\psi = \varphi = e^{2 t i}`, `d_1 = 1, d_2 = d_3 = d_4 = 0`).

2. **Section 1, eq. `(1.10)` (`main.tex`, lines 198–199) — component-swap parameter pairing**:
   The printed symmetry writes `(\psi, a_1, b_1, c_1) \leftrightarrow (\varphi, a_2, b_2, c_2)` rather than swapping the cross- and self-coupling constants `(a_1, b_1) \leftrightarrow (b_2, a_2)`. Swapping `(\psi, \varphi)` exchanges `|\psi|^2` and `|\varphi|^2` inside the nonlinearities `(a_1|\psi|^2 + b_1|\varphi|^2)\psi` and `(a_2|\psi|^2 + b_2|\varphi|^2)\varphi`, so invariance requires `(\psi, a_1, b_1, c_1) \leftrightarrow (\varphi, b_2, a_2, c_2)`.
   - **Formalized statement**: `solvesCoupledNLSAt_swap` in `Papers/arxiv_0806_4929/Symmetries.lean`.
   - **Compiling counterexample**: `not_solvesCoupledNLSAt_swap_printed` in `Papers/arxiv_0806_4929/Symmetries.lean` (`(a_1, b_1, c_1, a_2, b_2, c_2) = (1, 2, 1, 3, 4, 1)`, `\psi = e^{t i}`, `\varphi = 0`).

3. **Section 2, eq. `(2.14)` (`main.tex`, line 272) — exponent of `\mathrm{cn}\,s` in ODE**:
   The printed identity writes `(\mathrm{cn}\,s)'' = -2 m^2 \mathrm{cn}^2 s + (2 m^2 - 1)\mathrm{cn}\,s` with `\mathrm{cn}^2 s` instead of `-2 m^2 \mathrm{cn}^3 s + (2 m^2 - 1)\mathrm{cn}\,s`.
   - **Formalized statement**: `deriv_deriv_jacobiCnExt` in `Papers/arxiv_0806_4929/SpecialFunctions.lean`.
   - **Compiling counterexamples**: `not_deriv_deriv_jacobiCnExt_printed` (at `m = 1, s = 1`) and `exists_sq_lt_one_not_deriv_deriv_jacobiCnExt_printed` (at `m = 1/2 \in (0, 1)`) in `Papers/arxiv_0806_4929/SpecialFunctions.lean`.

4. **Section 2, Remark 2.2 eq. `(2.28)`, Remark 2.4 eq. `(2.43)`, and Remark 2.6 eq. `(2.68)` (`main.tex`, lines 313, 377, 459) — sign in Galilean boost phase**:
   All three formulas result from applying `T_2` in `(1.5)` to `(2.27)`, `(2.42)`, and `(2.59)`, respectively, and each prints a `+` sign before the quadratic boost time term (`+(d_3^2 + d_4^2)t`, `+(d_5^2 + d_6^2)t`, `+(d_1^2 + d_3^2)t`) rather than the `-` sign required by `(1.5)`.
   - **Amended theorems**: `solvesNLSAt_rem22_boosted` and `solvesNLSAt_rem24_boosted` in `Papers/arxiv_0806_4929/SingleNLS.lean`; `solvesNLSAt_rem26_boosted` in `Papers/arxiv_0806_4929/SingleNLSSpherical.lean`.
   - **Compiling counterexamples**: `not_solvesNLSAt_rem22_printed` and `not_solvesNLSAt_rem24_printed` in `Papers/arxiv_0806_4929/SingleNLS.lean`; `not_solvesNLSAt_rem26_printed` in `Papers/arxiv_0806_4929/SingleNLSSpherical.lean`.

5. **Section 3, Theorem 3.1 eq. `(3.35)` (`main.tex`, line 601) — dispersion constant in `\varphi`**:
   The second component `\varphi` in `(3.35)` prints `e^{(2 - m^2) c_1 t i}` instead of `e^{(2 - m^2) c_2 t i}` as derived in `(3.22)`.
   - **Formalized statement**: `solvesCoupledNLSAt_thm31_dn` in `Papers/arxiv_0806_4929/CoupledStationary.lean`.
   - **Compiling counterexample**: `not_solvesCoupledNLSAt_thm31_dn_printed` in `Papers/arxiv_0806_4929/CoupledStationary.lean`.

6. **Section 3, Remark 3.2 eqs. `(3.41)`–`(3.42)` (`main.tex`, lines 625–630) — phase sign and shift parameter**:
   Both `(3.41)` and `(3.42)` result from applying `T_2` to `(3.26)`, printing `+(d_1^2 + d_3^2)t` in the phase instead of `-(d_1^2 + d_3^2)t` and `(y - d_2 t + d_4)^2` instead of `(y - d_3 t + d_4)^2` in the denominator.
   - **Formalized statement**: `solvesCoupledNLSAt_rem32_radial_boosted` in `Papers/arxiv_0806_4929/CoupledStationary.lean`.
   - **Compiling counterexample**: `not_solvesCoupledNLSAt_rem32_printed` in `Papers/arxiv_0806_4929/CoupledStationary.lean`.

7. **Section 3, Theorem 3.3 eqs. `(3.50)`–`(3.51)` (`main.tex`, lines 665–670) — quadratic phase denominator `2` vs `4`**:
   Both `(3.50)` and `(3.51)` print `e^{x^2 i / (2 c_1 t)}`, `e^{(x - d)^2 i / (2 c_2 (t - \ell))}`, and `e^{y^2 i / (2 c_2 (t - \ell))}` with factor `2` instead of `4` as assumed in Case 3 (`\phi = x^2/(4 c_1 t) + \beta_1`, `\mu = (x - d)^2/(4 c_2 (t - \ell)) + \beta_2` and `y^2/(4 c_2 (t - \ell)) + \beta_2`).
   - **Amended theorems**: `solvesCoupledNLSAt_thm33_collinear` and `solvesCoupledNLSAt_thm33_orthogonal` in `Papers/arxiv_0806_4929/CoupledCylindrical.lean`.
   - **Compiling counterexamples**: `not_solvesCoupledNLSAt_thm33_collinear_printed` and `not_solvesCoupledNLSAt_thm33_orthogonal_printed` in `Papers/arxiv_0806_4929/CoupledCylindrical.lean`.

8. **Section 3, Case 4 eq. `(3.56)` and Theorem 3.4 eqs. `(3.58)`–`(3.59)` (`main.tex`, lines 693–695, 705–710) — logarithmic antiderivative sign, symbol, coupling constant, and focal denominator**:
   Integrating `1 / ((t - d_1)(t - d_2))` gives `(d_1 - d_2)^{-1} \ln((t - d_1)/(t - d_2))`, so `(3.56)` and `(3.58)`–`(3.59)` carry the opposite sign `(d_2 - d_1)^{-1}` (and `(3.58)`–`(3.59)` print the undefined symbol `\ell_2` in place of `d_2`). In addition, `(3.59)` prints `b_1 k_2^2` instead of `b_2 k_2^2` in the power exponents of `(t - d_1)` and `(t - d_2)`, and prints `y^2 i / (4 c_2 (t - d_1))` instead of `y^2 i / (4 c_2 (t - d_2))`.
   - **Formalized statement**: `solvesCoupledNLSAt_thm34_anisotropic` in `Papers/arxiv_0806_4929/CoupledCylindrical.lean`.
   - **Compiling counterexample**: `not_solvesCoupledNLSAt_thm34_anisotropic_printed` in `Papers/arxiv_0806_4929/CoupledCylindrical.lean`.

9. **Section 3, Case 5 eqs. `(3.65)`–`(3.66)` and Theorem 3.5 eqs. `(3.70)`–`(3.73)` (`main.tex`, lines 730–737, 755–774) — logarithmic antiderivative sign on `(t - \ell_1)/(t - \ell_2)`**:
   Integrating `1 / ((t - \ell_1)(t - \ell_2))` yields `(\ell_1 - \ell_2)^{-1} \ln((t - \ell_1)/(t - \ell_2))`, whereas `(3.65)`–`(3.66)` and `(3.70)`–`(3.73)` print `(\ell_2 - \ell_1)^{-1}` with the opposite sign (in contrast to `\ell^{-1} \ln((t - \ell)/t)` in `(3.65)` and `(3.72)`–`(3.73)`, whose derivative `+1 / (t(t - \ell))` already has the correct sign).
   - **Amended theorems**: `solvesCoupledNLSAt_thm35_semi_anisotropic` and `solvesCoupledNLSAt_thm35_anisotropic` in `Papers/arxiv_0806_4929/CoupledAnisotropic.lean`.
   - **Compiling counterexamples**: `not_solvesCoupledNLSAt_thm35_semi_anisotropic_printed` and `not_solvesCoupledNLSAt_thm35_anisotropic_printed` in `Papers/arxiv_0806_4929/CoupledAnisotropic.lean`.

**Note on minor typographic lapses in intermediate prose (already corrected in the theorem statements of `main.tex`)**:
In intermediate prose equations, `main.tex` prints `t^{-5t/2}` for `t^{-5/2}` in `(2.31)`–`(2.32)`, `t - c` for `t - d` in `(2.37)`–`(2.38)`, `\iota` without subscripts in `(3.8)`, `(3.14)`, `(3.15)`, `\xi` for `\eta` in `(3.52)`, `\eta` for `\varphi` in `(3.37)` and `(3.40)`, `c_1` for `c_2` in `(3.62)`, and `+a_2 k_1^2 / t` missing `t - \ell` in `(3.64)` as well as `\frac{a_j k_1^2}{t}` in `(3.67)`; the corresponding theorem statements `(2.41)`, `(3.25)`–`(3.32)`, `(3.58)`–`(3.61)`, and `(3.68)`–`(3.73)` carry the corrected expressions (up to the formalization notes listed in items 5, 8, and 9 above). Likewise, in `Theorem 2.1`, `Theorem 2.3`, `Theorem 2.5`, `Remark 2.4`, `Theorem 3.4`, `Theorem 3.5`, `Theorem 3.6`, and `Theorem 3.7`, the formalization includes the standard domain conditions implicit in the paper's convention (nonzero denominators, `c \ne 0` / `c_j \ne 0`, positive bases for complex fractional powers and real square roots, non-vanishing `\cos` for `\tan`/`\sec`, and non-vanishing `\ell_1 x + \ell_2 y + \ell_3 t` for `\coth`/`\mathrm{csch}`).

## Source & Attribution

- **Title**: *Quadratic-Argument Approach to Nonlinear Schrodinger Equation and Coupled Ones*
- **Author(s)**: Xiaoping Xu
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0806.4929 (`arXiv:0806.4929v1`); arXiv math-ph (2008)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All results in Sections 1–3 of `main.tex` (`arXiv:0806.4929v1`) are formalized under standard Lean axioms as classical `C^2` pointwise PDE solutions (`SolvesNLSAt` and `SolvesCoupledNLSAt`, bridged to `InnerProductSpace.laplacian` on `EuclideanSpace ℝ (Fin 2)` via `transverseLaplacian_eq_laplacian`) inside `namespace Papers.arxiv_0806_4929`:

- **Section 1 (Point Symmetries, eqs. `(1.1)`–`(1.10)`)**: invariance of the single and coupled 2D cubic NLS equations under scaling-rotation-phase transformations `T_1`, Galilean boosts `T_2`, and component swap (with repaired phase sign in `(1.9)` and repaired coupling swap in `(1.10)`).
- **Section 2 (Single 2D Cubic NLS, Theorems 2.1, 2.3, 2.5 & Remarks 2.2, 2.4, 2.6)**: polar amplitude-phase reduction `(2.1)`–`(2.6)`, special-function second-order ODE identities `(2.10)`–`(2.15)` (repaired `cn³` in `(2.14)`), two-sided separatrix limits `m → 1` in `(2.16)` via `TauCeti.Real.jacobiSnExt`, `jacobiCnExt`, and `jacobiDnExt`, all 9 stationary-envelope families in Theorem 2.1, both cylindrical/anisotropic families in Theorem 2.3, the constant-amplitude and all 9 spherical lens families in Theorem 2.5, and the symmetry-orbit solutions of Remarks 2.2, 2.4, and 2.6 (with repaired Galilean phase signs).
- **Section 3 (Coupled 2D Cubic NLS, Theorems 3.1, 3.3–3.7 & Remark 3.2)**: Cramer's rule amplitude balance, all 11 stationary and harmonic-in-time families in Theorem 3.1 (including degenerate-determinant resonant `(\sin, \cos)` and `(\cosh, \sinh)` solutions and repaired `c_2` in `(3.35)`), symmetry orbits in Remark 3.2, collinear and orthogonal cylindrical families in Theorem 3.3 (repaired denominator `4`), cylindrical-anisotropic and cylindrical-isotropic families in Theorem 3.4, double-isotropic, semi-anisotropic, and fully anisotropic families in Theorem 3.5 (repaired logarithmic antiderivative sign), resonant spherical waves in Theorem 3.6, and all 9 nondegenerate spherical similarity families in Theorem 3.7.
- **Discrepancies & Counterexamples**: explicit repairs and compiling smooth counterexamples for all 9 printed formula discrepancies are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_0806_4929.lean`](Papers/arxiv_0806_4929/) | Top-level export module |
| [`Defs.lean`](Papers/arxiv_0806_4929/Defs.lean) | Coordinate derivatives, Euclidean Laplacian bridge, `SolvesNLSAt`, `SolvesCoupledNLSAt`, polar waves, `cpow` ray lemmas, `T_1`/`T_2` |
| [`Symmetries.lean`](Papers/arxiv_0806_4929/Symmetries.lean) | `T_1`, `T_2`, and component-swap invariance + counterexamples to printed `(1.9)` and `(1.10)` |
| [`SpecialFunctions.lean`](Papers/arxiv_0806_4929/SpecialFunctions.lean) | `C^2` regularity and cubic ODEs for `tan`, `sec`, `coth`, `csch`, `jacobiSnExt`, `jacobiCnExt`, `jacobiDnExt`; `m → 1` limits; 2D inverse-distance Laplacian; `(2.14)` counterexamples |
| [`Reductions.lean`](Papers/arxiv_0806_4929/Reductions.lean) | Polar amplitude-phase equivalences, stationary 1D/2D reductions, and spherical lens similarity reductions |
| [`SingleNLS.lean`](Papers/arxiv_0806_4929/SingleNLS.lean) | Section 2 Cases 1–3, Theorems 2.1 & 2.3, Remarks 2.2 & 2.4 + counterexamples |
| [`SingleNLSSpherical.lean`](Papers/arxiv_0806_4929/SingleNLSSpherical.lean) | Section 2 Case 4, Theorem 2.5, Remark 2.6 + counterexample + non-vacuity witnesses |
| [`CoupledStationary.lean`](Papers/arxiv_0806_4929/CoupledStationary.lean) | Section 3 Cases 1–2, Cramer balance, Theorem 3.1, Remark 3.2 + counterexamples + joint non-vacuity |
| [`CoupledCylindrical.lean`](Papers/arxiv_0806_4929/CoupledCylindrical.lean) | Separable quadratic-phase reduction engine, Section 3 Cases 3–4, Theorems 3.3 & 3.4 + counterexamples |
| [`CoupledAnisotropic.lean`](Papers/arxiv_0806_4929/CoupledAnisotropic.lean) | Section 3 Case 5, Theorem 3.5 + counterexamples |
| [`CoupledSpherical.lean`](Papers/arxiv_0806_4929/CoupledSpherical.lean) | Section 3 Case 6, Theorems 3.6 & 3.7 + non-vacuity witnesses |
