# Formalization of `arXiv:0804.0475v1`: Cohen–Macaulay Monomial Ideals of Codimension 2

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Cohen-Macaulay Monomial Ideals of Codimension 2*
- **Author(s)**: Muhammad Naeem
- **Copyright**: Copyright © 2008 Muhammad Naeem (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0804.0475 (`arXiv:0804.0475v1`); arXiv math.AC (2008-04-03)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Muhammad Naeem, *Cohen-Macaulay Monomial Ideals of Codimension 2* (`arXiv:0804.0475v1`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems. All definitions, propositions, lemmas, corollaries, theorems, and examples compiled in `main.tex` are proved inside `namespace Papers.arxiv_0804_0475` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (multivariate polynomial ideals, monomial ideals, Cohen–Macaulay rings, Hilbert–Burch resolutions, graded projective resolutions, matroids, simple graphs, trees, and chordal junction trees).

Three minor source discrepancies in `arXiv:0804.0475v1` are recorded in [Formalization Notes](#formalization-notes), each paired with a Lean counterexample theorem and a sharp repaired theorem.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_0804_0475` | Root export module re-exporting all submodules below. |
| `Papers.arxiv_0804_0475.Defs` | Core predicates (`IsCohenMacaulayMonomialCodimTwo`, `HasLinearResolution`), monic monomial arithmetic, Taylor coefficients/relations, geodesic step maps `firstStep` / `lastStep` (Definition 1.1), generic and substituted tree matrices and ideals, relation trees `relationTrees` ($\mathcal{T}(I)$), and Taylor graphs `taylorGraph` ($G(I)$). |
| `Papers.arxiv_0804_0475.GenericTreeIdeal` | Leaf-removal tree induction, Proposition 1.2, Proposition 1.4, and Lemma 2.2. |
| `Papers.arxiv_0804_0475.HilbertBurchConverse` | Converse Hilbert–Burch criterion, linear-resolution Hilbert–Burch criterion, Corollary 1.3, Theorem 1.5(b), sharp properness criterion `substitutedTreeIdeal_ne_top_iff`, and `finThree_unitIdeal_counterexample`. |
| `Papers.arxiv_0804_0475.TaylorSyzygies` | Generation of the first syzygy module by Taylor relations, perfection, projective dimension `2` of $S/I$, and projectivity of the first syzygy module. |
| `Papers.arxiv_0804_0475.RelationTrees` | Graded Nakayama basis characterization, acyclicity and tree property of relation graphs, `finFive_triUnionEdge_not_isTree` counterexample, nonemptiness of $\mathcal{T}(I)$, Proposition 2.4, and $\mathcal{T}(I) \subseteq \mathcal{T}(G(I))$. |
| `Papers.arxiv_0804_0475.StructureAndExamples` | Theorem 1.5(a) and sharp equivalence, Proposition 2.1, Proposition 2.3, and the Section 2 explicit 4-generator / 6-variable example witnessing $\mathcal{T}(I) \subsetneq \mathcal{T}(G(I))$. |
| `Papers.arxiv_0804_0475.LinearResolutionTrees` | Linear-resolution characterization of the first syzygy module, leaf-peeling $K$-linear independence of tree Taylor relations, and Theorem 2.5 ($\mathcal{T}(I) = \mathcal{T}(G(I))$). |
| `Papers.arxiv_0804_0475.ChordalCharacterization` | Theorem 2.6 (chordal + singleton maximal-clique overlap characterization of Taylor graphs of codimension-2 Cohen–Macaulay monomial ideals with linear resolution), `finOne_chordal_counterexample`, and the 7-vertex chordal example `secTwoSevenVertexGraph`. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`, `arXiv:0804.0475v1`) | Lean Declaration(s) in `Papers.arxiv_0804_0475` |
| --- | --- |
| Section 1, relation trees & Hilbert–Burch matrices (`main.tex:287–336`) | `taylorRelation_span_syzygyModule`, `IsCohenMacaulayMonomialCodimTwo.projectiveDimension_quotient_eq_two`, `isAcyclic_of_isHilbertBurchTaylorRows`, `isTree_of_mem_relationTrees`, `nonempty_relationTrees`, `finFive_triUnionEdge_not_isTree` |
| Section 1, generic matrix $A(\Gamma)$ & star example (`main.tex:338–363`) | `genericMatrix`, `genericStarFourMatrix`, `genericStarFourMatrix_entries`, `genericTreeIdeal` |
| Definition 1.1 (`main.tex:364–372`) | `firstStep`, `lastStep` |
| Proposition 1.2 (`main.tex:375–435`) | `rowMatrixSignedMinor_treeRelationMatrix_eq_pm_prod`, `signedMaximalMinor_genericMatrix_eq_pm_prod` |
| Corollary 1.3 (`main.tex:441–452`) | `isCohenMacaulayMonomialCodimTwo_genericTreeIdeal`, `hasLinearResolution_genericTreeIdeal` |
| Proposition 1.4 (`main.tex:458–525`) | `genericTreeIdeal_eq_iInf`, `genericTreeIdeal_eq_iInf_lt` |
| Theorem 1.5(a)–(b) (`main.tex:532–636`) | `exists_tree_structure_of_isCohenMacaulayMonomialCodimTwo`, `structure_codim_two_cm_monomial`, `structure_codim_two_cm_monomial_fin`, `isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal`, `isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal_of_ne_one`, `substitutedTreeIdeal_ne_top_iff`, `theorem_1_5_iff`, `finThree_unitIdeal_counterexample` |
| Section 2, 4-generator / 6-variable example (`main.tex:648–671`, `841–857`) | `secTwoExampleGen`, `secTwoExampleIdeal`, `secTwoGamma1`, `secTwoGamma2`, `secTwoGamma3`, `relationTreesOfIndexing_secTwoExampleGen`, `secTwoGamma3_minors_eq_X2_mul_ideal`, `exists_relationTrees_ssubset_spanningTreeGraphs` |
| Proposition 2.1 (`main.tex:677–682`, `734–742`) | `relationTreesOfIndexing_genericTreeGen`, `relationTrees_genericTreeIdeal` |
| Lemma 2.2 (`main.tex:692–731`) | `adj_iff_monicLcm_genericTreeGen`, `degree_monicExponent_monicLcm_genericTreeGen` |
| Proposition 2.3 (`main.tex:749–768`) | `prodExceptGen`, `prodExceptIdeal`, `isCohenMacaulayMonomialCodimTwo_prodExceptIdeal`, `hasLinearResolution_prodExceptIdeal`, `relationTreesOfIndexing_prodExceptGen`, `relationTrees_prodExceptIdeal` |
| Proposition 2.4 (`main.tex:796–825`) | `relationTreesOfIndexing_matroid`, `relationTrees_matroid`, `relationTrees_card_and_exchange` |
| Section 2, Taylor graph inclusion (`main.tex:828–840`) | `taylorGraph`, `spanningTreeGraphs`, `relationTrees_subset_spanningTreeGraphs` |
| Theorem 2.5 (`main.tex:861–939`) | `exists_degree_eq_of_hasLinearResolution`, `taylorGraphOfIndexing_adj_iff_isLinearTaylorPair`, `linearIndependent_K_taylorRelation_of_isTree`, `relationTreesOfIndexing_eq_spanningTreeGraphs_of_hasLinearResolution`, `relationTrees_eq_spanningTreeGraphs_of_hasLinearResolution` |
| Theorem 2.6 (`main.tex:951–1155`) | `IsLinearCMCodimTwoTaylorGraph`, `isClique_range_of_cycle_taylorGraphOfIndexing`, `isChordal_taylorGraphOfIndexing`, `subsingleton_inter_of_maximal_isClique_taylorGraphOfIndexing`, `isLinearCMCodimTwoTaylorGraph_of_isChordal`, `theorem_2_6`, `theorem_2_6_iff`, `theorem_2_6_cliqueOverlapDefect_iff`, `finOne_chordal_counterexample` |
| Section 2, 7-vertex chordal example (`main.tex:1008–1104`) | `secTwoSevenVertexGraph`, `secTwoSevenVertexGraph_connected`, `secTwoSevenVertexGraph_isChordal`, `secTwoSevenVertexGraph_maximalCliques`, `secTwoSevenVertexGraph_subsingleton_inter`, `isLinearCMCodimTwoTaylorGraph_secTwoSevenVertexGraph` |

## Formalization Notes

This document records minor discrepancies encountered in the compiled LaTeX source `main.tex` of Muhammad Naeem, *Cohen-Macaulay Monomial Ideals of Codimension 2* (`arXiv:0804.0475v1`, 2008-04-03), together with Lean 4 counterexamples and sharp repaired theorems proved under standard Lean axioms in `namespace Papers.arxiv_0804_0475`.

### 1. Section 1: Graph-theoretic criterion in the proof that a relation graph is a tree (`main.tex:331–334`)

- **Compiled claim (`main.tex:331–334`, `arXiv:0804.0475v1`)**: After showing that the relation graph $\Gamma$ on $m + 1$ vertices with $m$ edges has no isolated vertex, the text deduces that $\Gamma$ must be a tree.
- **Discrepancy**: Having $m + 1$ vertices, $m$ edges, and no isolated vertex does not imply that a simple graph is a tree (it can be disconnected with a cycle in one component).
- **Counterexample**: `Papers.arxiv_0804_0475.finFive_triUnionEdge_not_isTree` (in `RelationTrees.lean`) exhibits `finFiveTriUnionEdge` ($C_3 \sqcup K_2$ on `Fin 5`), which has $5$ vertices, $4$ edges, and no isolated vertex, yet is disconnected and not a tree.
- **Repair**: The relation graph $\Gamma$ is indeed a tree, because any cycle in $\Gamma$ yields a nontrivial $S$-linear dependence among the $m$ rows of the Hilbert–Burch matrix, contradicting their $S$-linear independence. Acyclicity is proved directly in `isAcyclic_of_isHilbertBurchTaylorRows`, and the tree property is proved in `isTree_of_mem_relationTreesOfIndexing` and `isTree_of_mem_relationTrees`.

### 2. Theorem 1.5(b) (`main.tex:543–547`): Omitted properness hypothesis

- **Compiled claim (`main.tex:543–547`, `arXiv:0804.0475v1`)**: Given a tree $\Gamma$ on $[m + 1]$ and monomials $u_{ij}, u_{ji} \in S$ for each edge $\{i, j\} \in E(\Gamma)$ satisfying $\gcd(u_{i b(i, j)}, u_{j e(i, j)}) = 1$ for all $i < j$, the ideal $I = \bigl(\prod_{i \neq j} u_{i b(i, j)} : j \in [m + 1]\bigr)$ is claimed to be Cohen–Macaulay of codimension $2$.
- **Discrepancy**: Without requiring $I \neq S$ (or ruling out edge monomials equal to $1$ that make one of the generators equal to $1$), the pairwise $\gcd$ condition still holds for assignments producing the unit ideal $I = (1)$, which does not have codimension $2$.
- **Counterexample**: `Papers.arxiv_0804_0475.finThree_unitIdeal_counterexample` (in `HilbertBurchConverse.lean`) exhibits the 3-vertex path tree $0 - 1 - 2$ over $K[x_0, x_1]$ with $u_{01} = 1$, $u_{10} = x_0$, $u_{12} = 1$, $u_{21} = x_1$, which satisfies the pairwise $\gcd$ condition for all $i \neq j$, yet yields `substitutedTreeIdeal hΓ u = ⊤` and fails `IsCohenMacaulayMonomialCodimTwo`.
- **Repair**: `substitutedTreeIdeal_ne_top_iff` gives the sharp characterization of properness (`substitutedTreeIdeal hΓ u ≠ ⊤`), `isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal` proves Theorem 1.5(b) under the sharp condition `substitutedTreeIdeal hΓ u ≠ ⊤` (with `isCohenMacaulayMonomialCodimTwo_substitutedTreeIdeal_of_ne_one` covering the sufficient condition `u i j ≠ 1`), and `theorem_1_5_iff` establishes the full equivalence.

### 3. Theorem 2.6 (`main.tex:951–960`): Single-vertex boundary case $|V| = 1$

- **Compiled claim (`main.tex:951–960`, `arXiv:0804.0475v1`)**: For any finite connected simple graph $G$, the theorem claims equivalence between (a) $G$ being a Taylor graph of a Cohen–Macaulay monomial ideal of codimension $2$ with linear resolution, and (b) $G$ being chordal with any two distinct maximal cliques sharing at most one vertex.
- **Discrepancy**: For the 1-vertex graph $K_1$ on `Fin 1`, $G$ is finite, connected, chordal, and vacuously satisfies the maximal-clique overlap condition, so (b) holds. However, every Cohen–Macaulay monomial ideal of codimension $2$ has at least $2$ minimal monomial generators (`IsCohenMacaulayMonomialCodimTwo.two_le_card_gens`), so its Taylor graph has at least $2$ vertices and cannot be isomorphic to $K_1$. (Note also that the case of a single maximal clique with $|V| \ge 2$, i.e. $G \cong K_{m+1}$ for $m \ge 1$, is valid and is handled uniformly by our rooted-junction-tree construction without requiring a second maximal clique $C_2$.)
- **Counterexample**: `Papers.arxiv_0804_0475.finOne_chordal_counterexample` (in `ChordalCharacterization.lean`) proves that `(⊥ : SimpleGraph (Fin 1))` is connected, chordal, and satisfies the maximal-clique overlap condition, yet is not isomorphic to `taylorGraph I` for any codimension-2 Cohen–Macaulay monomial ideal $I$.
- **Repair**: `theorem_2_6` proves `(a) ↔ (b)` under `[Nontrivial V]` (`2 ≤ Fintype.card V`), `theorem_2_6_iff` proves the sharp general equivalence `(a) ↔ (b) ∧ 2 ≤ Fintype.card V`, and `theorem_2_6_cliqueOverlapDefect_iff` gives the equivalent form using `SimpleGraph.cliqueOverlapDefect`.
