# An Algorithm for Singular Value Decomposition of Matrices in Blocks (`arXiv:0804.4305v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alvaro Francisco Huertas-Rosero, *An Algorithm for Singular Value
Decomposition of Matrices in Blocks* (`arXiv:0804.4305v2`, DCS Technical Report Series TR-2008-269,
`2008-06-07`).

## Source & Attribution

- **Title**: *An Algorithm for Singular Value Decomposition of Matrices in Blocks* (recorded in
  arXiv metadata as *An Algorigtm for Singular Value Decomposition of Matrices in Blocks*)
- **Author**: Alvaro Francisco Huertas-Rosero (`\'Avaro Francisco Huertas-Rosero` in the `.tex`
  header)
- **Technical Report / Date**: Department of Computing Science (DCS) Technical Report Series,
  TR-2008-269 (`2008-06-07`)
- **Source**: https://arxiv.org/abs/0804.4305 (formalized version: `arXiv:0804.4305v2`; compiled
  TeX source: `SVD_block_algorithm.tex`)
- **Copyright**: Copyright © 2008 Alvaro Francisco Huertas-Rosero, retained under the Creative
  Commons Attribution 3.0 Unported license.
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode).
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Sections 5 and 6 of the CC BY 3.0 legal code
  (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-0804.4305/` (exported
  by `Papers/arxiv-0804.4305.lean`) together with `README.md` (`## Formalization Notes`) constitute
  an AI-generated formalization adapted from `arXiv:0804.4305v2`, translating and proving its
  mathematical definitions, equations, and algorithmic properties in Lean 4 (including documented
  repairs for typographic and algebraic discrepancies noted in `## Formalization Notes`). No
  endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_0804_4305` are proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved
conjecture hypotheses:

- **Sections 2–7**: Every mathematical definition, algebraic identity, orthogonal block
  transformation, spectral extremality principle, and algorithmic step in Sections 2–7 (Eqs. 1–35
  and the 9-step block-SVD pipeline) is formalized over real matrices `Matrix (Fin m) (Fin n) ℝ`
  and block-partitioned matrices `Matrix (Fin m₁ ⊕ Fin m₂) (Fin n₁ ⊕ Fin n₂) ℝ`.
- **Section 8**: All mathematical definitions and structural properties introduced in Section 8 —
  four-block squared Frobenius norm decomposition, diagonal-block trace conservation on `Aᵀ * A`,
  nuclear-norm off-diagonal nondiagonality, global convergence of nondiagonality to zero under
  iterated trace-trick steps, single-step and multi-step nondiagonality oscillation on positive
  definite Gram matrices, and the `1 / n` damped block Householder schedule at perfect-square
  iterations `n = k ^ 2` — are proved in full generality and witnessed on concrete non-degenerate
  matrices. Empirical MATLAB 6.5 wall-clock timings and floating-point summary numbers for the
  external `17780 × 3204` document-term dataset (which is not included in the arXiv source
  archive) are not re-simulated numerically.

## Section-to-Module Mapping

| Paper section (`SVD_block_algorithm.tex`) | Module | Representative declarations (`Papers.arxiv_0804_4305.*`) |
| :--- | :--- | :--- |
| §2.1 Householder transformations & first-column / first-row elimination (lines 28–84, Eqs. 1–6) | `Papers/arxiv_0804_4305/HouseholderElim.lean` | `Papers.arxiv_0804_4305.rowHouseholder`, `Papers.arxiv_0804_4305.rowHouseholder_elimFirstCol`, `Papers.arxiv_0804_4305.exists_rowHouseholder_elimFirstCol_fin_four`, `Papers.arxiv_0804_4305.colHouseholder_elimFirstRow`, `Papers.arxiv_0804_4305.partitionedFirstRowCol`, `Papers.arxiv_0804_4305.colElimHouseholder`, `Papers.arxiv_0804_4305.colElimHouseholder_mul_partitionedFirstRowCol` |
| §2.1 Two-sided bidiagonalization & §2.2 iterative bidiagonal QR sweep (lines 89–120) | `Papers/arxiv_0804_4305/BidiagonalQR.lean` | `Papers.arxiv_0804_4305.exists_householder_steps_isUpperBidiagonal`, `Papers.arxiv_0804_4305.exists_orthogonal_isUpperBidiagonal`, `Papers.arxiv_0804_4305.bidiagSweep_exists_orthogonal_isLowerTriangular`, `Papers.arxiv_0804_4305.bidiagSweep_singularValues_eq`, `Papers.arxiv_0804_4305.bidiagSweep_frobenius_sq_eq`, `Papers.arxiv_0804_4305.bidiagSweep_top_diag_sq_eq` |
| §2.3 Economy SVD via `Aᵀ * A` & §§3–4 Rayleigh quotient, Frobenius trace, norm sorting (lines 121–185, Eqs. 7–15) | `Papers/arxiv_0804_4305/EconomySVD.lean` | `Papers.arxiv_0804_4305.economySVD_outer_ne_one_of_lt`, `Papers.arxiv_0804_4305.economySVDLeftSlice`, `Papers.arxiv_0804_4305.economySVD_cfc_inv_sqrt_mul_sqrt`, `Papers.arxiv_0804_4305.economySVD_factorization`, `Papers.arxiv_0804_4305.economySVD_exists_compactSVD`, `Papers.arxiv_0804_4305.rayleighSingular_mul_transpose_self`, `Papers.arxiv_0804_4305.rayleighSingular_transpose_mul_self`, `Papers.arxiv_0804_4305.eq_eigenvector_of_rayleighSingular_mul_transpose_self_eq`, `Papers.arxiv_0804_4305.eq_eigenvector_of_rayleighSingular_transpose_mul_self_eq`, `Papers.arxiv_0804_4305.economySVD_trace_eq_sum_sq_singularValues`, `Papers.arxiv_0804_4305.rowNormVec`, `Papers.arxiv_0804_4305.colNormVec`, `Papers.arxiv_0804_4305.normSortMatrix`, `Papers.arxiv_0804_4305.normSortMatrix_frobenius_subset_le` |
| §5 Generalized block Householder matrices & subspace reflection (lines 186–207, Eqs. 16–17) | `Papers/arxiv_0804_4305/BlockHouseholder.lean` | `Papers.arxiv_0804_4305.blockHouseholder`, `Papers.arxiv_0804_4305.blockHouseholderFin`, `Papers.arxiv_0804_4305.blockHouseholder_mem_orthogonalGroup`, `Papers.arxiv_0804_4305.blockHouseholderSubspaceCols`, `Papers.arxiv_0804_4305.blockHouseholder_diagonal_eq_one_sub_two_smul`, `Papers.arxiv_0804_4305.blockHouseholder_mulVec_subspaceCols` |
| §5 Polar off-diagonal block annihilation & commuting repair (lines 208–235, Eqs. 18–20) | `Papers/arxiv_0804_4305/PolarBlockAnnihilation.lean` | `Papers.arxiv_0804_4305.blockHouseholder_polar_factor`, `Papers.arxiv_0804_4305.blockHouseholder_polar_annihilate_of_commute`, `Papers.arxiv_0804_4305.blockHouseholder_polar_annihilate_comm_witness` |
| §5 GSVD / cosine–sine annihilation, §7 step 6 & §8 `1 / k` damping (lines 236–245, 385, 421, Eq. 21) | `Papers/arxiv_0804_4305/CosineSineDamping.lean` | `Papers.arxiv_0804_4305.exists_cosineSineBlockFactors`, `Papers.arxiv_0804_4305.exists_blockHouseholder_annihilate_lowerLeft`, `Papers.arxiv_0804_4305.exists_blockHouseholder_annihilate_upperRight`, `Papers.arxiv_0804_4305.dampedBlockHouseholder`, `Papers.arxiv_0804_4305.dampedBlockHouseholder_annihilate_damped`, `Papers.arxiv_0804_4305.dampedBlockHouseholder_toBlocks₁₂_eq`, `Papers.arxiv_0804_4305.dampedBlockHouseholder_undamped_toBlocks₁₂_eq`, `Papers.arxiv_0804_4305.dampedBlockHouseholder_nuclearNorm_mul_le` |
| §6 Scalar `2 × 2` reflections & block congruence (lines 246–287, Eqs. 22–26) | `Papers/arxiv_0804_4305/ScalarCongruence.lean` | `Papers.arxiv_0804_4305.scalarSymmReflector`, `Papers.arxiv_0804_4305.scalarSymmParam`, `Papers.arxiv_0804_4305.scalarSymmReflector_conj_scalarSymmTwoByTwo`, `Papers.arxiv_0804_4305.symmBlockReflector_conj_fromBlocks` |
| §6 Subspace-isolation unitary `S` & `4 × 4` block form (lines 292–322, Eqs. 27–30) | `Papers/arxiv_0804_4305/SubspaceIsolation.lean` | `Papers.arxiv_0804_4305.subspaceIsolationMatrix`, `Papers.arxiv_0804_4305.subspaceIsolation_conj_of_offDiag_svd`, `Papers.arxiv_0804_4305.exists_subspaceIsolation_offDiag_svd` |
| §6 Reduced `2r × 2r` diagonalization, `U_total` & strict trace increase (lines 323–376, Eqs. 31–35) | `Papers/arxiv_0804_4305/TraceTrick.lean` | `Papers.arxiv_0804_4305.traceTrickReducedMatrix`, `Papers.arxiv_0804_4305.traceTrickTotalUnitary`, `Papers.arxiv_0804_4305.traceTrick_conj_blocks`, `Papers.arxiv_0804_4305.exists_traceTrickReduced_eigendecomp`, `Papers.arxiv_0804_4305.traceTrick_block11_trace_gt_of_offDiag_ne_zero` |
| §§3–4, §7 steps 1, 4–6 & §8 Tables 1–2, nondiagonality (lines 174, 182–185, 380–385, 393–420) | `Papers/arxiv_0804_4305/BlockPartition.lean` | `Papers.arxiv_0804_4305.ensureTallMatrix`, `Papers.arxiv_0804_4305.frobColCut`, `Papers.arxiv_0804_4305.partitionSquareTopLeft`, `Papers.arxiv_0804_4305.fourBlock_trace_transpose_mul_self`, `Papers.arxiv_0804_4305.toBlocks_trace_add`, `Papers.arxiv_0804_4305.exists_step6_block12_annihilator`, `Papers.arxiv_0804_4305.blockNondiagonality` |
| §7 steps 8–9 Two-block economy SVD slice extraction & residual bounds (lines 387–389) | `Papers/arxiv_0804_4305/BlockEconomySVD.lean` | `Papers.arxiv_0804_4305.blockEconomyRightSlice`, `Papers.arxiv_0804_4305.blockEconomyLeftSlice`, `Papers.arxiv_0804_4305.blockEconomySVD_proj_factorization`, `Papers.arxiv_0804_4305.blockEconomySVD_frobenius_residual_sq_eq_toBlocks₂₂_trace`, `Papers.arxiv_0804_4305.blockEconomySVD_gram_residual_le_nondiagonality`, `Papers.arxiv_0804_4305.blockEconomySVD_exact_of_blockNondiagonality_zero` |
| §6 Eq. 35 iteration, §7 step 7 invariants & monotonicity (lines 367–375, 386) | `Papers/arxiv_0804_4305/TraceTrickIteration.lean` | `Papers.arxiv_0804_4305.traceTrickStepOrthogonal`, `Papers.arxiv_0804_4305.traceTrickStep`, `Papers.arxiv_0804_4305.traceTrickIter`, `Papers.arxiv_0804_4305.traceTrickIterOrthogonal`, `Papers.arxiv_0804_4305.monotone_traceTrickIter_block11_trace` |
| §8 Global convergence of off-diagonal blocks & nondiagonality (lines 417–456) | `Papers/arxiv_0804_4305/BlockSVDConvergence.lean` | `Papers.arxiv_0804_4305.exists_tendsto_traceTrickIter_block11_trace`, `Papers.arxiv_0804_4305.tendsto_traceTrickIter_toBlocks₁₂_zero`, `Papers.arxiv_0804_4305.tendsto_traceTrickIter_blockNondiagonality_zero`, `Papers.arxiv_0804_4305.tendsto_traceTrickIter_offDiag_frobenius_sq_zero` |
| §8 Finite-step nondiagonality oscillation & `1 / n` square-step damping (lines 421, 452) | `Papers/arxiv_0804_4305/OscillationAndDamping.lean` | `Papers.arxiv_0804_4305.exists_posDef_gram_nondiagonality_increase_one_step`, `Papers.arxiv_0804_4305.dampedSquareStepHouseholder`, `Papers.arxiv_0804_4305.dampedSquareStepSchedule`, `Papers.arxiv_0804_4305.dampedSquareStepIter`, `Papers.arxiv_0804_4305.tendsto_inv_nat_smul_offDiag_zero` |
| §7 End-to-end 9-step block-SVD pipeline, perturbation bounds & witnesses (lines 377–389) | `Papers/arxiv_0804_4305/BlockSVDPipeline.lean` | `Papers.arxiv_0804_4305.blockPartitionMatrix`, `Papers.arxiv_0804_4305.blockSVDPipeline_spec`, `Papers.arxiv_0804_4305.blockSVDPipeline_frobTwoThirds_uninit`, `Papers.arxiv_0804_4305.blockSVDPipeline_frobTwoThirds`, `Papers.arxiv_0804_4305.blockSVDPipeline_spectrum_sq_dist_le`, `Papers.arxiv_0804_4305.blockSVDPipeline_singularValue_sq_dist_le`, `Papers.arxiv_0804_4305.blockSVDPipeline_fin4_fin3_witness`, `Papers.arxiv_0804_4305.blockSVDPipeline_fin3_id_witness` |

## Formalization Notes

Several display equations and intermediate algebraic steps in `SVD_block_algorithm.tex` (`arXiv:0804.4305v2`, DCS Technical Report TR-2008-269, `2008-06-07`) contain minor typographic, sign, or subscript discrepancies relative to the intended algebraic identities under the paper's standing assumptions. Each discrepancy is witnessed by a compiling standard-Lean-axioms counterexample theorem and accompanied by the repaired statement in `Papers.arxiv_0804_4305`:

1. **Section 2.1, Eq. (3) (`SVD_block_algorithm.tex:51`) — Trailing factor `k` in the fourth component of `\hat{R}`**
   - *Source*: Prints the fourth component of the 4-vector `\hat{R}` as `\frac{Xk}{\sqrt{d^2 + g^2 + k^2}}k` (with a repeated factor `k`).
   - *Note*: The extra factor `k` prevents `\hat{R}` from having unit Euclidean norm when `|k| ≠ 1` and `X ≠ 0` (witnessed on `(d, g, k) = (0, 0, 2)` for arbitrary `a` and nonzero `X` in `Papers.arxiv_0804_4305.rowHouseholder_eq3_printed_not_unit`). Omitting the repeated `k` restores unit norm (`Papers.arxiv_0804_4305.rowHouseholder_eq2_fin_four`).

2. **Section 2.1, Eq. (4) (`SVD_block_algorithm.tex:56`) — Missing square root and sign pairing in `X`**
   - *Source*: Prints `X = \frac{a + \mathrm{Norm}}{2\,\mathrm{Norm}}` paired with `+\sqrt{1 - X^2}` in Eq. (3) to map `(a, d, g, k)^t` to `(+\mathrm{Norm}, 0, 0, 0)^t` in Eq. (2).
   - *Note*: The expression `(a + \mathrm{Norm}) / (2\,\mathrm{Norm})` equals `X^2` for target `(+\mathrm{Norm}, 0, 0, 0)^t` (and `1 - X^2` for target `(-\mathrm{Norm}, 0, 0, 0)^t`) rather than `X`; moreover, mapping to `(+\mathrm{Norm}, 0, 0, 0)^t` requires opposite signs on the head and tail components of `\hat{R}` when `a < \mathrm{Norm}` (witnessed on `(a, d, g, k) = (0, 1, 0, 0)` in `Papers.arxiv_0804_4305.rowHouseholder_eq4_printed_counterexample`). Repaired formulas for both `+‖x‖ e₀` and `-‖x‖ e₀` are proved in `Papers.arxiv_0804_4305.rowHouseholder_elimFirstCol`, `Papers.arxiv_0804_4305.rowHouseholder_elimFirstCol_posHead`, `Papers.arxiv_0804_4305.rowHouseholder_elimFirstCol_negTarget`, and `Papers.arxiv_0804_4305.rowHouseholder_eq2_fin_four`.

3. **Section 2.1, Eq. (6) (`SVD_block_algorithm.tex:75–81`) — Sign and symbol slips in the block product `H_M M`**
   - *Source*: Writes `- M_{col} M_{row} \hat{V}_{row} + M_{col} \hat{V}_{col} M_{block}` in the `(1, 2)` block of `N \cdot H_M M` and writes `M_{row}` / `\hat{M}_{col}` in place of `\hat{V}_{row}` / `\hat{V}_{col}` in the `(2, 2)` block.
   - *Note*: Expanding Eq. (5) gives `+ M_0 M_{row} \hat{V}_{row} + M_{col} \hat{V}_{col} M_{block}` in the `(1, 2)` block and `M_{col} M_{row} \hat{V}_{col}^t \hat{V}_{row} - N M_{block} + (N - M_0) \hat{V}_{col}^t \hat{V}_{col} M_{block}` in the `(2, 2)` block (counterexample on a `2 × 2` partitioned matrix in `Papers.arxiv_0804_4305.colElimHouseholder_eq6_printed_counterexample`; exact block product in `Papers.arxiv_0804_4305.colElimHouseholder_mul_partitionedFirstRowCol`).

4. **Section 2.2 (`SVD_block_algorithm.tex:119`) — Per-entry diagonal increase in a single bidiagonal QR sweep**
   - *Source*: States that in each step `B \mapsto Q^t B Q` (where `B Q` is lower triangular with `Q` orthogonal), the square of *every* diagonal element increases by the squares of the other elements in its row.
   - *Note*: Right multiplication `B \mapsto B Q` concentrates the squared norm of row `0` into `(B Q)_{00}^2 = B_{00}^2 + B_{01}^2`, whereas subsequent left multiplication by `Q^t` mixes rows and can decrease lower diagonal entries on a single step: for the full-rank upper bidiagonal matrix `B = [[1, 1], [0, 1]]`, every orthogonal `Q` making `B Q` lower triangular gives `((B Q)_{11})^2 = 1 / 2 < 1` (`Papers.arxiv_0804_4305.bidiagSweep_line119_rightStep_counterexample`) and `((Q^t B Q)_{11})^2 = 1 / 4 < 1 = B_{11}^2` (`Papers.arxiv_0804_4305.bidiagSweep_line119_counterexample`). Singular-value preservation, Frobenius-norm conservation, and row-0 norm concentration are proved in `Papers.arxiv_0804_4305.bidiagSweep_singularValues_eq`, `Papers.arxiv_0804_4305.bidiagSweep_frobenius_sq_eq`, and `Papers.arxiv_0804_4305.bidiagSweep_top_diag_sq_eq`.

5. **Section 5, Eq. (16) (`SVD_block_algorithm.tex:191`) — Omitted minus sign in the `(2, 2)` block**
   - *Source*: Prints the `(2, 2)` block of `H` as `1_{(N-n)\times(N-n)} V(1_{m\times m}+\alpha)V^t` without the subtraction sign between `1_{(N-n)\times(N-n)}` and `V(1_{m\times m}+\alpha)V^t` (whereas Eqs. (17) and (19) include the minus sign).
   - *Note*: Without the minus sign, `H` fails to be involutory or orthogonal even for `1 × 1` blocks (`Papers.arxiv_0804_4305.blockHouseholder_eq16_missing_minus_counterexample`). With `1 - V (1 + \alpha) V^t`, symmetry, involutivity, and orthogonality hold in general (`Papers.arxiv_0804_4305.isSymm_blockHouseholder`, `Papers.arxiv_0804_4305.blockHouseholder_mul_self`, `Papers.arxiv_0804_4305.blockHouseholder_mem_orthogonalGroup`).

6. **Section 5, Eq. (20) (`SVD_block_algorithm.tex:231–234`) — Exponent on `S_{11}` and commutativity in polar block annihilation**
   - *Source*: Sets `\alpha = (1 + S_{21} S_{11}^2 S_{21})^{-1/2}` and `\beta = (1 - \alpha^2)^{1/2}` to annihilate `V (\beta S_{11} - \alpha S_{21})`.
   - *Note*: First, `\beta S_{11} = \alpha S_{21}` requires `S_{11}^{-1}` rather than `S_{11}`, so the positive exponent `+2` fails even for `1 × 1` positive definite scalars (`S₁₁ = 2, S₂₁ = 1` gives `\beta S₁₁ - \alpha S₂₁ = 3 / \sqrt{5} \neq 0` in `Papers.arxiv_0804_4305.blockHouseholder_eq20_exponent_counterexample`). Second, when `m \ge 2` and symmetric positive definite `S₁₁, S₂₁` do not commute, no symmetric commuting pair `(\alpha, \beta)` with `\alpha^2 + \beta^2 = 1` satisfies `\beta S₁₁ = \alpha S₂₁` in general (`Papers.arxiv_0804_4305.blockHouseholder_eq20_noncomm_counterexample`). Under commutativity and invertibility of `S₁₁`, setting `Q = S₁₁^{-1} S₂₁`, `\alpha = (1 + Q^2)^{-1/2}`, and `\beta = \alpha Q` annihilates the `(2, 1)` block (`Papers.arxiv_0804_4305.blockHouseholder_polar_annihilate_of_commute`); for arbitrary non-commuting blocks without invertibility assumptions, the cosine–sine / GSVD construction annihilates off-diagonal blocks unconditionally (`Papers.arxiv_0804_4305.exists_blockHouseholder_annihilate_lowerLeft`, `Papers.arxiv_0804_4305.exists_blockHouseholder_annihilate_upperRight`).

7. **Section 6, Eqs. (22), (23), and (25) (`SVD_block_algorithm.tex:250–274`) — Scalar `2 × 2` symmetric reflection formulas**
   - *Source*: For `M = [[A, B], [B, C]]` conjugated by `U = [[\sqrt{1-x^2}, x], [x, -\sqrt{1-x^2}]]`, Eq. (22) prints diagonal entries `\frac{1}{2}(A+B) \pm \sqrt{\frac{1}{2}(A-B)^2 + C^2}`, Eq. (23) prints `(1 - x^2) B + x\sqrt{1 - x^2} A = x\sqrt{1 - x^2} C + x^2 B`, and Eq. (25) gives the unsigned positive root `x = \sqrt{(\Delta - (A - C)) / (2\Delta)}` (`\Delta = \sqrt{(A-C)^2 + 4B^2}`).
   - *Note*: Eq. (22) swaps `B` and `C` on the diagonal right-hand side (`Papers.arxiv_0804_4305.scalarSymmTwoByTwo_eq22_printed_counterexample`), Eq. (23) reverses the signs on the `A` and `C` terms relative to `(1 - 2x^2) B - x\sqrt{1-x^2}(A - C)` (`Papers.arxiv_0804_4305.scalarSymmTwoByTwo_eq23_printed_counterexample`), and Eq. (25) requires the negative sign `-\sqrt{(\Delta - (A - C)) / (2\Delta)}` when `B < 0` (`Papers.arxiv_0804_4305.scalarSymmTwoByTwo_eq25_negB_counterexample`). With the signed parameter `Papers.arxiv_0804_4305.scalarSymmParam`, exact diagonalization holds for all `A, B, C : ℝ` (`Papers.arxiv_0804_4305.scalarSymmReflector_conj_scalarSymmTwoByTwo`).

8. **Section 6, Eq. (26) (`SVD_block_algorithm.tex:284`) — Omitted `y^t B z` term in `(2, 2)` block congruence**
   - *Source*: Writes the `(2, 2)` block of `[[x, y], [y^t, z]] [[A, B], [B^t, C]] [[x, y], [y^t, z]]` as `y^t A y + z B^t y + z C z`.
   - *Note*: Block multiplication includes the fourth summand `y^t B z`, giving `y^t A y + z B^t y + y^t B z + z C z` (counterexample in `Papers.arxiv_0804_4305.symmBlockReflector_eq26_missing_term_counterexample`; full identity in `Papers.arxiv_0804_4305.symmBlockReflector_conj_fromBlocks`).

9. **Section 6, Eq. (28) and line 308 (`SVD_block_algorithm.tex:302–305, 308`) — Subblock `(1, 2)` of `S^t (A^t A) S` and recovery of `\mathrm{Trace}((A^t A)_{11})`**
   - *Source*: Eq. (28) writes `(U_1)^t (A^t A)_{12} \bar{U}_1` in subblock `(1, 2)` (corrected to `(U_1)^t (A^t A)_{11} \bar{U}_1` in Eq. (30), with analogous block-subscript swaps across lines 302–305), and line 308 states that `\mathrm{Trace}((A^t A)_{11})` is the sum of the first and third diagonal subblocks of `S^t (A^t A) S`.
   - *Note*: Subblock `(1, 2)` is `U_1^t (A^t A)_{11} \bar{U}_1`, and `\mathrm{Trace}((A^t A)_{11})` equals the sum of the traces of the *first and second* diagonal subblocks `U_1^t (A^t A)_{11} U_1` and `\bar{U}_1^t (A^t A)_{11} \bar{U}_1` (counterexample in `Papers.arxiv_0804_4305.subspaceIsolation_eq28_and_line308_counterexample`; proved in `Papers.arxiv_0804_4305.subspaceIsolation_conj_blocks` and `Papers.arxiv_0804_4305.subspaceIsolation_trace_first_two_blocks`).

10. **Section 6, Eqs. (32)–(33) (`SVD_block_algorithm.tex:349, 356–357`) — Transpose on `Y` and block index `(A^t A)_{22}` in `X` and `Z`**
    - *Source*: Eq. (32) places `Y` at `(2, 3)` and `Y^t` at `(3, 2)` while Eq. (33) defines `Y = (\beta_2)^t (U_1)^t (A^t A)_{11} \bar{U}_1`, and Eq. (33) writes `(A^t A)_{11}` instead of `(A^t A)_{22}` in `X = (\beta_1)^t (U_2)^t (A^t A)_{11} \bar{U}_2` and `Z = (\alpha_2)^t (U_2)^t (A^t A)_{11} \bar{U}_2`.
    - *Note*: Position `(3, 2)` is `Y` and `(2, 3)` is `Y^t`, and `U_2, \bar{U}_2` act on `(A^t A)_{22}`, giving `X = \beta_1^t U_2^t (A^t A)_{22} \bar{U}_2` and `Z = \alpha_2^t U_2^t (A^t A)_{22} \bar{U}_2` (counterexample in `Papers.arxiv_0804_4305.traceTrick_eq33_printed_XZ_counterexample`; full identity in `Papers.arxiv_0804_4305.traceTrick_conj_blocks`).
