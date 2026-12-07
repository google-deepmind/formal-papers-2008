# Super Edge-Graceful Paths

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sylwia Cichacz, Dalibor Froncek, and Wenjie Xu, *Super edge-graceful paths*
(`arXiv:0804.3640v1`).

## Source & Attribution

- **Title**: *Super edge-graceful paths*
- **Author(s)**: Sylwia Cichacz, Dalibor Froncek, Wenjie Xu
- **Copyright**: Copyright © 2008 Sylwia Cichacz, Dalibor Froncek, Wenjie Xu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0804.3640 (`arXiv:0804.3640v1`); arXiv math.CO (2008-04-23)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, constructions, theorems, and corollaries in the paper (`arXiv:0804.3640v1`) are
proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
additional axioms:

1. **Super edge-graceful labelings and graphs**: for a finite simple graph $G = (V, E)$, an edge
   labeling $f \colon E(G) \to \mathbb{Z}$ induces vertex labels
   $f^*(v) = \sum_{u \in N_G(v)} f(\{v, u\})$ and is super edge-graceful when $f$ bijects $E(G)$
   onto $T(|E(G)|)$ and $f^*$ bijects $V(G)$ onto $T(|V(G)|)$, where
   $T(m) = \{0, \pm 1, \dots, \pm (m-1)/2\}$ for odd $m$ and $\{\pm 1, \dots, \pm m/2\}$ for
   even $m$.
2. **Inverse path labelings and zero-bridge joining**: two edge labelings $f, f'$ of a path $P_m$
   are inverse when $f(e) = -f'(e)$ on every edge $e$; joining two edge-label lists across a
   $0$-labeled bridge edge concatenates their induced vertex-sum lists.
3. **Complete classification of super edge-graceful paths (Theorem 1)**: the path graph $P_n$
   (`SimpleGraph.pathGraph n`) is super edge-graceful if and only if $n \neq 2$ and $n \neq 4$,
   established by the impossibility proofs for $P_2$ and $P_4$, small concrete witnesses for
   $P_1, P_3, P_6, P_{10}$, and the seven explicit modulo-16 residue constructions ($4k + 1$,
   $4k + 3$, $8k$, $8k + 6$, $8k + 4$, $16k + 2$, and $16k + 10$).
4. **Super edge-gracefulness of odd cycles (Corollary 2)**: closing any odd super edge-graceful
   path $P_n$ ($n \ge 3$) with a $0$-labeled edge produces a super edge-graceful labeling of the
   cycle graph $C_n$ (`SimpleGraph.cycleGraph n`), and $C_1$ is super edge-graceful, so $C_n$ is
   super edge-graceful for every odd $n$.

## Module Overview

| Source section / result | Module | Key declarations |
|:--- |:--- |:--- |
| Abstract & Section 1 (definitions) and Section 2 (odd path-to-cycle closure & small witnesses) | `PaperLib/Combinatorics/SimpleGraph/SuperEdgeGraceful.lean` | `SimpleGraph.superEdgeGracefulTargetFinset`, `SimpleGraph.inducedVertexLabel`, `SimpleGraph.IsSuperEdgeGracefulLabeling`, `SimpleGraph.IsSuperEdgeGraceful`, `SimpleGraph.isSuperEdgeGraceful_cycleGraph_of_isSuperEdgeGraceful_pathGraph`, `SimpleGraph.isSuperEdgeGraceful_pathGraph_one`, `SimpleGraph.not_isSuperEdgeGraceful_pathGraph_two`, `SimpleGraph.isSuperEdgeGraceful_pathGraph_three`, `SimpleGraph.not_isSuperEdgeGraceful_pathGraph_four` |
| Section 2 (inverse path labelings, zero-bridge joining, `P_6` and `P_{10}` witnesses) | `Papers/arxiv_0804_3640/Basic.lean` | `pathEdgeEquiv`, `pathEdgeLabelingOfList`, `vertexLabelAt`, `vertexSumList`, `isSuperEdgeGraceful_pathGraph_of_list`, `IsHalfSymmetricTarget`, `isSuperEdgeGraceful_pathGraph_of_inv_join`, `isSuperEdgeGraceful_of_bridge_lists`, `IsInversePathLabeling`, `isSuperEdgeGraceful_pathGraph_six`, `isSuperEdgeGraceful_pathGraph_ten` |
| Section 2, Theorem 1 (Cases 1–5) | `Papers/arxiv_0804_3640/SmallResidues.lean` | `isSuperEdgeGraceful_pathGraph_four_mul_add_one`, `isSuperEdgeGraceful_pathGraph_four_mul_add_three`, `isSuperEdgeGraceful_pathGraph_eight_mul`, `isSuperEdgeGraceful_pathGraph_eight_mul_add_six`, `isSuperEdgeGraceful_pathGraph_eight_mul_add_four` |
| Section 2, Theorem 1 (Case 6: `16k + 2`) | `Papers/arxiv_0804_3640/ModSixteenTwo.lean` | `q3Label`, `q4Label`, `modSixteenCaseSixLeftList`, `modSixteenCaseSixRightList`, `isSuperEdgeGraceful_pathGraph_sixteen_mul_add_two` |
| Section 2, Theorem 1 (Case 7: `16k + 10`) | `Papers/arxiv_0804_3640/ModSixteenTen.lean` | `q5Label`, `q6Label`, `modSixteenCaseSevenLeftList`, `modSixteenCaseSevenRightList`, `isSuperEdgeGraceful_pathGraph_sixteen_mul_add_ten` |
| Section 2, Theorem 1 & Corollary 2 | `Papers/arxiv_0804_3640/Main.lean` | `isSuperEdgeGraceful_pathGraph_iff`, `isSuperEdgeGraceful_pathGraph_of_ne_two_of_ne_four`, `isSuperEdgeGraceful_cycleGraph_of_odd` |
| Umbrella export | `Papers/arxiv-0804.3640.lean` | Re-exports all paper modules under `Papers.arxiv_0804_3640` |
