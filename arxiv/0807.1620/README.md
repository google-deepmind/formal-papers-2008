# Finding Short Cycles in an Embedded Graph in Polynomial Time (`arXiv:0807.1620`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Han Ren and Ni Cao, *"Finding Short Cycles in an Embedded Graph in Polynomial Time"* (`arXiv:0807.1620`, 2008-07-10), from `main.tex`.

## Source & Attribution

- **Title**: *Finding Short Cycles in an Embedded Graph in Polynomial Time*
- **Author(s)**: Han Ren, Ni Cao
- **Copyright**: Copyright © 2008 Han Ren, Ni Cao (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0807.1620 (`arXiv:0807.1620v1`); arXiv math.CO (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate structural lemmas, Theorem A, Theorem B (both combinatorial correctness and deterministic multi-stack Turing-machine polynomial-time computability via `Computability.ComputableInPolyTime`), and the projective-plane Corollary are formally verified in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or external megatheorems.

One minor statement omission in the paper is logged and resolved in [Formalization Notes](#formalization-notes): Lemma 2 (`main.tex:265-271`) omits the standing isometric hypothesis `(1)` (`IsIsometricCycle`) in its literal wording. We provide a formal counterexample to the unguarded statement (`lemma2_literal_counterexample` on `c6ChordGraph` and `c6ChordScheme`) alongside a crossing-free real projective-plane realization of $C_6 + \{0, 3\}$ with matching edge signatures (`rp2C6ChordGraph` and `rp2C6ChordDrawing`), prove the repaired Lemma 2 (`lemma2_isometric` and `lemma2_branched_prefix`) under `IsIsometricCycle`, and establish Theorem A, Theorem B, and the projective-plane Corollary unconditionally without any extra hypotheses.

## Module Architecture

Root export module: `Papers/arxiv_0807_1620.lean` (under namespace `Papers.arxiv_0807_1620`).

1. **`Papers/arxiv_0807_1620/Defs.lean`** — Generalized embedding schemes $\Pi = (\pi, \lambda)$ (`GeneralizedEmbeddingScheme`), $\Pi$-twosided/onesided cycles (`IsTwosided`, `IsOnesided`), local vertex switching (`localSwitch`, `EmbeddingSchemeEquiv`), spanning-tree gauge normalization (`gaugeNormalization`), BFS spanning trees (`IsBfsTree`, `exists_isBfsTree`), fundamental cycles and candidate sets $\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}$ (`fundamentalSimpleCycle`, `fundamentalCycleSet`, `twoCycleXorSet`, `candidateCycleSet`), cycle distance (`cycleDist`), isometric/non-isometric predicates (`IsIsometricCycle`, `IsNonIsometricCycle`), shortest-cycle predicates (`IsShortestTwosided`, `IsShortestEven`, `IsShortestCycle`), and Thomassen's 3-path-condition (`SatisfiesThreePathCondition`).
2. **`Papers/arxiv_0807_1620/CyclePaths.lean`** — Cycle vertex/arc splitting (`exists_arc_split`, `cycle_path_eq_arc_or_arc`), exact `cycleDist` min-arc characterization, isometric/non-isometric trichotomy, and antipodal/opposite-edge decompositions for even and odd cycles (`exists_even_opposite_vertices`, `exists_odd_opposite_vertices`).
3. **`Papers/arxiv_0807_1620/DetourPaths.lean`** — Combining internally disjoint paths into simple cycles (`simpleCycle_of_two_paths`), minimum-distance shortcut decomposition (`exists_shortcut_split_of_isNonIsometricCycle`), and shortest-path detour extraction along isometric arcs.
4. **`Papers/arxiv_0807_1620/TreeBranching.lean`** — Walk prefix/subwalk comparisons, BFS tree unique-path branching at the last common vertex $\alpha$ (`tree_branched_vertex_split`), and symmetric-difference characterizations of fundamental cycles (`edges_fundamentalSimpleCycle_symmDiff`).
5. **`Papers/arxiv_0807_1620/ErrataLemmas.lean`** — 3-path-condition Remark (`isIsometricCycle_of_threePathCondition`), Lemma 2 counterexample on $C_6 + \{0, 3\}$ (`c6ChordGraph`, `lemma2_literal_counterexample`), repaired Lemma 2 (`lemma2_isometric`, `lemma2_branched_prefix`), isometric onesided/odd fundamental-cycle membership, and Lemma 1 (`lemma1_nonIsometric_shortestTwosided`, `lemma1_mem_candidateCycleSet`).
6. **`Papers/arxiv_0807_1620/MainTheorem.lean`** — Finite-support gauge normalization, Lemma 3 covering Case 1 (Subcases 1.1 and 1.2) and Case 2 (`lemma3_isometric_shortestTwosided`), and Theorem A (`theoremA_partA`, `theoremA_partB`, `theoremA_partC`, `theoremA`).
7. **`Papers/arxiv_0807_1620/GraphMasks.lean`** — Flat `n × n` Boolean row-major edge masks (`adjMaskOfSimpleGraph`, `xorMask`, `negMaskOfScheme`) and exact Finset/signature parity correspondences (`isTwosidedMask_iff_isTwosidedEdgeSet`).
8. **`Papers/arxiv_0807_1620/BfsMasks.lean`** — Computable BFS layering and parent-pointer masks (`bfsDistLayers`, `bfsParentIdx`, `computableBfsTree`, `treeRootPathMask`), proof of `computableBfsTree_isBfsTree`, and bridge to `SimpleGraph.bfsQueueSearch`.
9. **`Papers/arxiv_0807_1620/CycleMaskAlgo.lean`** — Computable simple-cycle recognition (`isSimpleCycleMask_iff_isSimpleCycleEdgeSet`), candidate enumeration $\mathcal{C}_1 \cup \mathcal{C}_2$ (`computableCandidateMasks`), exact equivalence with `candidateCycleSet`, and polynomial size bounds (`candidateMasks_poly_bounds`: $|\mathcal{C}_1| \le n^3$, $|\mathcal{C}_2| \le n^6$, $|\mathcal{C}| \le n^3 + n^6$).
10. **`Papers/arxiv_0807_1620/Algorithm.lean`** — Selection algorithms `findShortestTwosidedMask` and `findAllShortestEvenMasks`, deduplication (`findAllShortestEvenMasks_nodup`), and unconditional Theorem B correctness (`findShortestTwosidedMask_correct`, `findAllShortestEvenMasks_correct`, `theoremB_correct`).
11. **`Papers/arxiv_0807_1620/PolyTime.lean`** — Injective polynomial-length encodings (`encodeFinGraphMask`, `EmbeddedFinGraph`, `encodeEmbeddedFinGraph`, `encodeOptionMask`, `encodeMaskList`) and `ArrayMachine` proofs establishing `Computability.ComputableInPolyTime` (`TM2ComputableInPolyTime`) for Theorem B (`findShortestTwosidedMask_computableInPolyTime`, `findShortestTwosidedMask_scheme_computableInPolyTime`, `findAllShortestEvenMasks_computableInPolyTime`, `theoremB`).
12. **`Papers/arxiv_0807_1620/ProjectivePlane.lean`** — Projective-plane drawings `RP2Drawing` in `TauCeti.RealProjectiveSpace 2`, covering monodromy along `RealProjectiveSpace.mk 2 : S² → ℝP²`, exact equivalence between $\Pi$-twosided cycles and contractible loops in `TauCeti.contractibleLoops` (`isTwosided_iff_cycleLoop_mem_contractibleLoops`, `RP2Drawing.isTwosided_iff_isContractibleCycle`), and concrete crossing-free embeddings (`rp2C6ChordDrawing`, `k4UpperCapRP2Drawing`).
13. **`Papers/arxiv_0807_1620/Corollary.lean`** — Unconditional polynomial-time projective-plane Corollary (`findShortestTwosidedMask_rp2_correct`, `corollary_shortestContractible_rp2`) and end-to-end non-vacuity witnesses (`rp2C6ChordDrawing_corollary_witness`, `k4UpperCapRP2Drawing_corollary_witness`).

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_0807_1620.*`) |
| :--- | :--- |
| Generalized embedding scheme, $\Pi$-twosidedness, local switches, spanning-tree gauge (`main.tex:176-204`) | `GeneralizedEmbeddingScheme`, `IsTwosided`, `localSwitch`, `EmbeddingSchemeEquiv.isTwosided_iff`, `gaugeNormalization` |
| BFS trees and cycle collections $\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}$ (`main.tex:125-135`) | `IsBfsTree`, `exists_isBfsTree`, `fundamentalCycleSet`, `twoCycleXorSet`, `candidateCycleSet` |
| Theorem A (a), (b), (c) (`main.tex:138-145`) | `theoremA_partA`, `theoremA_partB`, `theoremA_partC`, `theoremA` |
| Theorem B (`main.tex:154-156`) | `findShortestTwosidedMask_correct`, `findAllShortestEvenMasks_correct`, `theoremB_correct`, `theoremB` |
| Corollary (`main.tex:166-168`) | `RP2Drawing.isTwosided_iff_isContractibleCycle`, `corollary_shortestContractible_rp2` |
| Remark on 3-path-condition (`main.tex:217-220`) | `isIsometricCycle_of_threePathCondition`, `isIsometricCycle_of_isShortestCycle` |
| Lemma 1 (`main.tex:224-227`) | `lemma1_nonIsometric_shortestTwosided`, `lemma1_mem_candidateCycleSet` |
| Lemma 2 (`main.tex:265-271`) & branched vertex (`main.tex:275-280`) | `lemma2_literal_counterexample` (Formalization note), `lemma2_isometric`, `lemma2_branched_prefix` |
| Lemma 3 (`main.tex:284-287`) | `lemma3_isometric_shortestTwosided` |

## Verification

Verified on Lean `v4.36.0` via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_0807_1620'`
- `lake exe axioms --module 'Papers.arxiv_0807_1620'`

## Formalization Notes

Source: Han Ren and Ni Cao, *"Finding Short Cycles in an Embedded Graph in Polynomial Time"*, `arXiv:0807.1620` (`main.tex`).

### 1. Lemma 2 (`main.tex:265-271`) omits the isometric distance hypothesis `(1)`

#### Compiled statement in the source

At `main.tex:265-271`, Lemma 2 reads:

> **Lemma 2.** Let $C$ be a shortest $\Pi$-twosided cycle in a $\Pi$-embedded graph $G$. Then for any three vertices $x, u, v$ of $C$ with $d_C(x, u) = d_C(x, v) = \lfloor (|C| - 1)/2 \rfloor$, any shortest $(x - u)$-path $P$ and $x \overleftarrow{C} v$ have no inner vertex in common.

Immediately preceding this statement, the prose (`main.tex:260`) introduces Section 2's second case by writing *"Now we turn to the cycles satisfying (1)"* (where `(1)` is the isometric condition $\forall x, y \in V(C),\, d_C(x, y) = d_G(x, y)$), so the intended hypothesis on $C$ is that $C$ satisfies `(1)` in addition to being a shortest $\Pi$-twosided cycle. Without `(1)`, the literal statement does not hold.

#### Counterexample (`Papers.arxiv_0807_1620.lemma2_literal_counterexample`)

Let $G$ be the connected 6-vertex graph `c6ChordGraph` on `Fin 6` consisting of the 6-cycle $0 - 1 - 2 - 3 - 4 - 5 - 0$ together with the single chord $\{0, 3\}$, and equip $G$ with the generalized embedding scheme `c6ChordScheme` assigning signature $-1$ to $\{0, 3\}$ and $+1$ to every cycle edge (`Papers/arxiv_0807_1620/ErrataLemmas.lean`):

* Every 4-cycle uses $\{0, 3\}$ once and is therefore $\Pi$-onesided; the outer 6-cycle `c6Cycle` ($0 - 1 - 2 - 3 - 4 - 5 - 0$) has all signatures $+1$ and is a shortest $\Pi$-twosided cycle (`c6Cycle_isShortestTwosided`), of length $6$.
* Take $x = 1$, $u = 3$, $v = 5$ on `c6Cycle`. Then $d_C(1, 3) = d_C(1, 5) = 2 = \lfloor (6 - 1)/2 \rfloor$, with opposite cycle arcs $A_u = (1 - 2 - 3)$ and $A_v = (1 - 0 - 5)$.
* However, $C$ fails condition `(1)` because $d_G(0, 3) = 1 < 3 = d_C(0, 3)$ and $d_G(1, 3) = 2$: the shortest $(1 - 3)$-path $P = (1 - 0 - 3)$ in $G$ (sharing length $2 = d_G(1, 3)$ with $A_u$) passes through the inner vertex $0$, which is also an inner vertex of $A_v = (1 - 0 - 5)$.
* Moreover, the same graph topology $C_6 + \{0, 3\}$ with the same edge-signature pattern (`-1` on $\{0, 3\}$ and `+1` on all $C_6$ edges) is realized by the crossing-free topological drawing `rp2C6ChordDrawing` of `rp2C6ChordGraph` in $\mathbb{RP}^2$ (`TauCeti.RealProjectiveSpace 2`), proved in `Papers.arxiv_0807_1620.rp2C6ChordDrawing_edgeSign_chord`, `Papers.arxiv_0807_1620.rp2C6ChordDrawing_edgeSign_c6`, and `Papers.arxiv_0807_1620.exists_rp2Drawing_c6Chord_contractible_witness` (`Papers/arxiv_0807_1620/ProjectivePlane.lean`), where both 4-cycles are non-contractible and the outer 6-cycle `rp2C6Cycle` is shortest contractible—showing that the literal Lemma 2 obstruction arises on genuine projective-plane embeddings.

This literal counterexample is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in:
* `Papers.arxiv_0807_1620.c6ChordGraph_connected`
* `Papers.arxiv_0807_1620.c6Cycle_isShortestTwosided`
* `Papers.arxiv_0807_1620.lemma2_literal_counterexample` (`Papers/arxiv_0807_1620/ErrataLemmas.lean`)

#### Sharp repair and downstream verification

Adding the intended isometric hypothesis `IsIsometricCycle G γ` (condition `(1)` from `main.tex:212`, which is already in force whenever Lemma 2 is invoked in Lemma 3) restores both Lemma 2 and the branched-vertex property (`main.tex:275-280`):

* `Papers.arxiv_0807_1620.lemma2_isometric` (`Papers/arxiv_0807_1620/ErrataLemmas.lean`): for any isometric simple cycle `γ` (`IsIsometricCycle G γ`), any shortest $(x, u)$-path $P$ meets the opposite arc $A_v$ only at $x$.
* `Papers.arxiv_0807_1620.lemma2_branched_prefix` (`Papers/arxiv_0807_1620/ErrataLemmas.lean`): for an isometric simple cycle `γ` and a BFS spanning tree $T_x$, any common prefix $P_0$ of the tree paths from $x$ to $u$ and $v$ up to the branched vertex $\alpha$ intersects $V(\gamma)$ only at $x$.

Notice also that `lemma2_isometric` holds for **every** isometric simple cycle `γ` in $G$ (without even requiring `γ` to be shortest $\Pi$-twosided). All downstream results—Lemma 1, Lemma 3, Theorem A, Theorem B, and the projective-plane Corollary—are proved unconditionally using this repaired isometric form.
