# Spectral Measure of Robustness in Complex Networks (`arXiv:0802.2564v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jun Wu, Yue-Jin Tan, Hong-Zhong Deng, Yong Li, Bin Liu, and Xin Lv**,
*"Spectral Measure of Robustness in Complex Networks"* (`arXiv:0802.2564v1`).

## Source & Attribution

- **Title**: *Spectral Measure of Robustness in Complex Networks*
- **Author(s)**: Jun Wu, Yue-Jin Tan, Hong-Zhong Deng, Yong Li, Bin Liu, Xin Lv
- **Copyright**: Copyright © 2008 Jun Wu, Yue-Jin Tan, Hong-Zhong Deng, Yong Li, Bin Liu, Xin Lv (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0802.2564 (`arXiv:0802.2564`, version `arXiv:0802.2564v1`); arXiv cond-mat.stat-mech / cond-mat.dis-nn / math.CO (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, spectral and walk-counting identity, monotonicity theorem, spectral enclosure, extremal bound, asymptotic limit, Figure 1 concrete comparison, Fiedler-inequality collapse mechanism, and deterministic edge-elimination monotonicity result in `arXiv:0802.2564v1` is formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses.

The numerical Monte Carlo averages over 100 Barabási–Albert random-network realizations ($N = 1000$, $\langle k \rangle \approx 6$) and the critical percolation removal fraction curves $f_c^R$ plotted in Figure 2 (`prl_wu.tex:128–151`) are empirical simulation experiments rather than mathematical theorems; alongside the theoretical results, the formalization covers all mathematical structures underlying that comparison (Fiedler's inequality, minimum-degree collapse to zero connectivity, disconnected-network discrimination, deterministic edge-elimination score functions, and strict monotonicity along arbitrary edge-deletion sequences).

All paper-specific constructions and results live inside `namespace Papers.arxiv_0802_2564`:

1. **Closed walks, redundancy sum, and natural connectivity (`prl_wu.tex:83–107`, Eqs. (1)–(3))**:
   - `closedWalkCount` and Eq. (1) identities (`closedWalkCount_eq_trace_adjMatrix_nat`, `closedWalkCount_eq_trace_adjMatrix_real`, `closedWalkCount_eq_sum_adjMatrix_prod`, `closedWalkCount_eq_sum_adjEigenvalues_pow`, `closedWalkCount_two_eq_sum_degrees`, `closedWalkCount_two_eq_two_mul_card_edgeFinset`).
   - `redundancyIndex` bridged to canonical `SimpleGraph.estradaIndex`, with Eq. (2) convergence and series interchange (`hasSum_closedWalkCount_div_factorial`, `hasSum_sum_adjEigenvalues_pow_div_factorial`, `redundancyIndex_eq_sum_exp_adjEigenvalues`, `tsum_closedWalkCount_eq_sum_exp_adjEigenvalues`).
   - `naturalConnectivity` and Eq. (3) (`naturalConnectivity_eq_log_sum_exp_adjEigenvalues`, `naturalConnectivity_eq_log_tsum_closedWalkCount`, `Iso.naturalConnectivity_eq`).
2. **Walk-decomposition monotonicity, spectral enclosure, extremal bounds, and asymptotics (`prl_wu.tex:109–125`, Eq. (4))**:
   - `addEdge` and the walk-decomposition proof (`closedWalkCount_addEdge_eq_add`, `closedWalkCountWithoutEdge_eq_closedWalkCount`, `closedWalkCountWithEdge_two_eq`, `redundancyIndex_add_one_le_addEdge`, `naturalConnectivity_lt_addEdge`), general subgraph monotonicity (`naturalConnectivity_mono`, `naturalConnectivity_strictMono`, `naturalConnectivity_eq_iff_eq_of_le`), and edge deletion (`naturalConnectivity_deleteEdges_lt`).
   - Spectral average enclosure `minAdjEigenvalue_le_naturalConnectivity` and `naturalConnectivity_le_maxAdjEigenvalue` ($\lambda_N \le \bar\lambda \le \lambda_1$).
   - Empty and complete graph spectra (`adjEigenvalues_bot`, `adjEigenvalues_top_zero`, `adjEigenvalues_top_of_pos`, `naturalConnectivity_bot`, `naturalConnectivity_top`), Eq. (4) bounds (`naturalConnectivity_nonneg`, `naturalConnectivity_le_completeGraph`, `naturalConnectivity_eq_zero_iff`, `naturalConnectivity_eq_top_iff`), and large-$N$ asymptotics (`tendsto_naturalConnectivity_completeGraph_sub`, `tendsto_naturalConnectivity_completeGraph_div`).
3. **Figure 1 six-vertex comparison (`prl_wu.tex:109–116`)**:
   - `fig1a` and `fig1b`, showing equal edge connectivity `2` (`fig1a_edgeConnectivity`, `fig1b_edgeConnectivity`) and equal algebraic connectivity $3 - \sqrt{5} \in (0.7639, 0.7640)$ (`fig1a_algebraicConnectivity`, `fig1b_algebraicConnectivity`, `fig1_algebraicConnectivity_ne_paper_typo`), while natural connectivity strictly separates them with $1.0878 < \bar\lambda(G_a) < 1.0879$ and $1.3508 < \bar\lambda(G_b) < 1.3509$ (`fig1a_naturalConnectivity_bounds`, `fig1b_naturalConnectivity_bounds`, `fig1_naturalConnectivity_lt`).
4. **Disconnected-graph discrimination, Fiedler's inequality, and edge elimination (`prl_wu.tex:71–73, 128–154`)**:
   - `disconnected_separation` and the concrete `Fin 4` witness `disconn_fin4_separation` showing $a = \kappa_E = \delta = 0$ on disconnected graphs whereas $\bar\lambda > 0$ and remains strictly monotone.
   - `SimpleGraph.fiedler_inequality`, `fiedler_inequality_noncomplete`, `minDegree_zero_forces_connectivities_zero`, deterministic edge-elimination score functions (`richRichEdgeScore`, `richPoorEdgeScore`), and sequential trajectory monotonicity (`naturalConnectivity_edgeElimination_strictAnti`).

## Module Map

- `PaperLib/Combinatorics/AlgebraicConnectivity/FiedlerInequality.lean`: paper-independent formalization of Fiedler's 1973 inequality $a(G) \le \kappa(G) \le \kappa_E(G) \le \delta(G)$ for finite non-complete graphs $G \ne \top$ (`SimpleGraph.algebraicConnectivity_le_vertexConnectivity`, `SimpleGraph.algebraicConnectivity_le_edgeConnectivity`, `SimpleGraph.vertexConnectivity_le_minDegree`, `SimpleGraph.algebraicConnectivity_le_minDegree`, `SimpleGraph.fiedler_inequality`), together with sharpness and strict-inequality witnesses on $C_4$, $K_3$, and $P_4$.
- `Papers/arxiv-0802.2564/Basic.lean`: `closedWalkCount`, `redundancyIndex`, `naturalConnectivity`, and Eqs. (1)–(3).
- `Papers/arxiv-0802.2564/MonotonicityAndBounds.lean`: edge addition, walk-decomposition monotonicity, edge deletion, spectral enclosure, empty/complete graph spectra, Eq. (4) bounds, and large-$N$ asymptotics.
- `Papers/arxiv-0802.2564/FigureOne.lean`: Figure 1(a)–(b) graphs, exact edge and algebraic connectivities, Fiedler checks, and numerical natural connectivity bounds.
- `Papers/arxiv-0802.2564/Comparison.lean`: Figure 1 monotonicity bridge, walk-decomposition erratum witnesses, disconnected-network collapse vs. natural connectivity separation, Fiedler/minimum-degree collapse, and edge-elimination strategy monotonicity.
- `Papers/arxiv-0802.2564.lean`: top-level umbrella module re-exporting all four paper modules.

## Formalization Notes

Formalization notes and statement discrepancies for Jun Wu, Yue-Jin Tan, Hong-Zhong Deng, Yong Li, Bin Liu, and Xin Lv, *"Spectral Measure of Robustness in Complex Networks"* (`arXiv:0802.2564v1`, `prl_wu.tex`):

1. **Algebraic connectivity of the Figure 1 comparison graphs (`prl_wu.tex:109`)**:
   The text states that both six-vertex graphs in Figure 1 share identical edge connectivity `2` and identical algebraic connectivity `0.7369`. While both graphs indeed share edge connectivity `2` and identical algebraic connectivity, the exact common algebraic connectivity of both Figure 1(a) and Figure 1(b) is $3 - \sqrt{5} \approx 0.763932$ (consistent with a two-digit transposition `0.7639` → `0.7369`).
   - **Formalized proof and discrepancy witness**: `Papers.arxiv_0802_2564.fig1a_algebraicConnectivity` and `Papers.arxiv_0802_2564.fig1b_algebraicConnectivity` (`Papers/arxiv-0802.2564/FigureOne.lean`) prove `fig1a.algebraicConnectivity = 3 - Real.sqrt 5` and `fig1b.algebraicConnectivity = 3 - Real.sqrt 5`; `fig1_algebraicConnectivity_bounds` verifies `0.7639 < fig1a.algebraicConnectivity < 0.7640`; and `fig1_algebraicConnectivity_ne_paper_typo` proves `fig1a.algebraicConnectivity ≠ 0.7369` and `fig1b.algebraicConnectivity ≠ 0.7369`.

2. **Walk-decomposition prime-label transposition (`prl_wu.tex:109`)**:
   In the edge-addition monotonicity argument, `prl_wu.tex:109` writes $\hat n_k = \hat n'_k + \hat n''_k$, defining $\hat n'_k$ as the number of closed walks of length $k$ in $G + e$ containing the added edge $e$ and $\hat n''_k$ as the number containing no $e$, and then states $\hat n'_k = n_k$ and $\hat n''_k \ge 0$ (and $\hat n_k > n_k$ at $k = 2$ via $\hat n_2 = n_2 + 2$). As literally written with $\hat n'_k$ denoting walks containing $e$, the equation $\hat n'_k = n_k$ does not hold in general (e.g., at $k = 0$, $\hat n'_0 = 0 \ne N = n_0$, and at $k = 2$, $\hat n'_2 = 2 \ne 2M = n_2$ whenever $M \ne 1$); the intended assignment is $\hat n''_k = n_k$ and $\hat n'_k \ge 0$ (with $\hat n'_2 = 2$).
   - **Formalized counterexamples and repair**: `Papers.arxiv_0802_2564.erratum_walk_decomposition_swap_k0` (`Papers/arxiv-0802.2564/Comparison.lean`) exhibits `closedWalkCountWithEdge (⊥ : SimpleGraph (Fin 2)) 0 1 0 = 0 ≠ 2 = closedWalkCount (⊥ : SimpleGraph (Fin 2)) 0`, and `erratum_walk_decomposition_swap_k2` exhibits `closedWalkCountWithEdge (SimpleGraph.pathGraph 3) 0 2 2 = 2 ≠ 4 = closedWalkCount (SimpleGraph.pathGraph 3) 2`. The intended identity $\hat n_k = \hat n'_k + n_k$ with $\hat n''_k = n_k$ and $\hat n'_2 = 2$ is formalized in `closedWalkCountWithoutEdge_eq_closedWalkCount`, `closedWalkCountWithEdge_two_eq` (`Papers/arxiv-0802.2564/MonotonicityAndBounds.lean`), and `walk_decomposition_without_edge_eq` (`Papers/arxiv-0802.2564/Comparison.lean`).
