# Formalization of `arXiv:0804.0901v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of Hao Pan and Li-Lu Zhao, *Clique numbers of
graphs and irreducible exact $m$-covers of $\mathbb{Z}$* (`arXiv:0804.0901v3`, `2008-04-06`),
from `main.tex`.

## Source & Attribution

- **Title**: Clique numbers of graphs and irreducible exact $m$-covers of $\mathbb{Z}$
- **Authors**: Hao Pan, Li-Lu Zhao
- **Copyright**: Copyright © 2008 Hao Pan and Li-Lu Zhao (retained by the authors under the source
  license).
- **Source**: [https://arxiv.org/abs/0804.0901](https://arxiv.org/abs/0804.0901) (`arXiv:0804.0901v3`,
  `2008-04-06`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/),
  full legal text at
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Disclaimer of Warranties**: The original work and this formalization are provided "as is",
  without warranty of any kind, as set out in Sections 5 and 6 of the CC BY 3.0 legal code
  ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-0804.0901.lean`,
  `Papers/arxiv-0804.0901/*.lean`) and accompanying documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint, translating its definitions,
  constructions, and proofs into Lean 4. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Formalization Notes

All compiled theorem and lemma statements in `main.tex`
(`arXiv:0804.0901v3`, `2008-04-06`) hold as stated. One inductive proof step requires adjustment:

- **Proof of Lemma 2.1 (`main.tex:157-172`, `arXiv:0804.0901v3`)**:
  In the inductive step for $|V| > 2$, the proof sets $V' = V \setminus \{v_0\}$ and $G' = G[V']$,
  picks a neighbor $v_1 \in V'$ of $v_0$, and applies the induction hypothesis directly to $G'$ to
  obtain an acyclic orientation $\overrightarrow{G'}$ in which every vertex of $V' \setminus \{v_1\}$
  is reachable from $v_1$. Whenever $v_0$ is a cut vertex of $G$, $G'$ is disconnected, so neither
  connectedness nor single-source reachability from $v_1$ holds on $G'$. The compiling
  counterexample `Papers.arxiv_0804_0901.proofStep_cutVertex_counterexample` in
  [`Orientation.lean`](Papers/arxiv_0804_0901/Orientation.lean) verifies this on the 3-vertex path $P_3$ (`Fin 3`, edges
  `0-1` and `1-2`) with root $v_0 = 1$: `P3.Connected` holds while
  `(P3.induce ({0, 2} : Set (Fin 3))).Connected` fails and no acyclic orientation of
  `P3.induce {0, 2}` has a directed path from `0` to `2`. Lemma 2.1 itself holds unconditionally
  for every finite connected simple graph (`Papers.arxiv_0804_0901.exists_acyclicOrientation_reachable`
  in [`Orientation.lean`](Papers/arxiv_0804_0901/Orientation.lean)), proved via lexicographic BFS height
  `(G.dist v₀ u, e u)` using `SimpleGraph.AcyclicOrientation.ofHeight`.

## Formalization Scope and Module Structure

- **Umbrella module**: [`Papers/arxiv-0804.0901.lean`](Papers/arxiv_0804_0901/)
  (`'Papers.arxiv_0804_0901'`, declarations in `namespace Papers.arxiv_0804_0901`).
- **Prerequisite modules**: `PaperLib.Combinatorics.Digraph.Acyclic`,
  `PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation`,
  `PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirth`, and `PaperLib.Data.Int.CoveringSystem`
  (all verified under standard Lean axioms with zero megatheorems and zero `sorry`s).

| Module | Source section (`main.tex`) | Main Lean declarations |
| :--- | :--- | :--- |
| [`Orientation.lean`](Papers/arxiv_0804_0901/Orientation.lean) | Section 2 (Lemmas 2.1–2.4) | `proofStep_cutVertex_counterexample`, `exists_acyclicOrientation_reachable`, `exists_cliqueFree_three_chromaticNumber_eq`, `exists_connected_cliqueFree_three_not_colorable`, `longestPathLen`, `maxPathLen`, `levelSet`, `inNeighbors`, `inNeighbors_subset_biUnion_levelSet`, `biUnion_inNeighbors_levelSet_subset`, `levelSet_nonempty_of_le` |
| [`CliquePartition.lean`](Papers/arxiv_0804_0901/CliquePartition.lean) | Sections 1–2 (Theorem 1.1, Theorem 1.2, construction of $G^{(m)}$) | `vertexLayerAt`, `vertexLayerAt_zero`, `vertexLayerAt_succ`, `vertexLayer`, `expandedVertex`, `expandedRoot`, `expandedGraph`, `expandedGraph_cliqueNum_eq`, `expandedGraph_partition_property`, `exists_graph_cliqueNum_eq_partition`, `exists_graph_cliqueNum_eq_partition_sup`, `exists_graph_cliqueNum_eq_bipartition_sum_gt` |
| [`CoveringSystems.lean`](Papers/arxiv_0804_0901/CoveringSystems.lean) | Sections 1 and 3 (Lemma 3.1, Theorem 1.3, Choi's `m = 2` example) | `coveringWeight`, `maxCoveringWeight`, `IsMCover`, `isMCover_append`, `IsExactMCover`, `isExactMCover_append`, `IsIntersectionGraph`, `cliqueNum_eq_maxCoveringWeight`, `exists_intersectionGraph_system`, `exists_exactMCover_not_union_two_oneCovers`, `exists_exactMCover_not_union_two_exactCovers`, `choiExactTwoCover`, `isExactMCover_choiExactTwoCover`, `choiExactTwoCover_not_union_two_oneCovers` |
| [`LongestPath.lean`](Papers/arxiv_0804_0901/LongestPath.lean) | Section 4 (Theorem 4.1) | `longestSimplePathLen`, `exists_partition_longestSimplePathLen_lt`, `longestSimplePathLen_induce_eq_zero_of_isIndepSet`, `exists_bipartition_both_longestSimplePathLen_lt`, `exists_kPartition_forall_longestSimplePathLen_lt`, `exists_graph_longestSimplePathLen_eq` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_0804_0901'
```
