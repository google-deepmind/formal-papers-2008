# Uncountable Graphs and Invariant Measures on the Set of Universal Countable Graphs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of F. V. Petrov and A. M. Vershik, *"Uncountable Graphs and Invariant Measures on the Set of Universal Countable Graphs"* (`arXiv:0804.3386v3`, source manuscript dated `30.06.09`).

## Formalization Notes

Source manuscript: `main.tex` (`arXiv:0804.3386v3`, dated `30.06.09`, Petrov–Vershik).

### 1. Omitted Atomlessness Hypothesis in Theorem 4 and Corollary 1 (`main.tex:505–536`)

#### Note

In Section 2.2 (`main.tex:361–372`, Definition 2), a **measurable graph** $(X, m, E)$ is defined on a standard Lebesgue space $(X, m)$ equipped with a **continuous** (atomless) Borel probability measure $m$. In Section 2.3 (`main.tex:502–536`), however, Theorem 4 and Corollary 1 require only that $m$ be a **nondegenerate** Borel probability measure (assigning positive measure to every nonempty open set), without assuming that $m$ is atomless:

- Theorem 4 (`main.tex:505–511`) states that for every topologically universal (respectively, topologically universal $K_s$-free, $s > 2$) graph $(X, E)$ and every nondegenerate Borel probability measure $m$ on $X$, the triple $(X, E, m)$ is a universal measurable (respectively, universal measurable $K_s$-free) graph in the sense of Section 2.2.
- Corollary 1 (`main.tex:530–536`) concludes that $\mu_{\{X, m, E\}}$ is an $\mathfrak{S}^{\mathbb{N}}$-invariant measure concentrated on the set of universal (respectively, triangle-free or $K_s$-free universal) countable graphs.

Both claims fail when $m$ is nondegenerate (`IsOpenPosMeasure m`) yet possesses an atom (`¬ NullSingletonClass m`): first, $(X, m)$ does not satisfy Definition 2's atomlessness assumption; second, for any $m$-atom $x_0 \in X$, almost every i.i.d. sequence $(x_k)_{k \in \mathbb{N}} \sim m^{\infty}$ visits $x_0$ at least twice ($x_i = x_j = x_0$ for some $i \neq j$), producing twin vertices $i, j$ in the sampled graph that violate the extension property (for $A = \{i\}$, $B = \{j\}$, no vertex $z$ can be adjacent to $x_i = x_0$ and non-adjacent to $x_j = x_0$). Thus the vertex-randomization measure assigns probability $0$ rather than $1$ to countable universality and $K_s$-free countable universality.

#### Compiling Counterexample & Adjusted formulation

- **Witness** (`Papers/arxiv_0804_3386/ContinuousGraphs.lean`): `atomicMixedMeasure` defines the Borel measure $\frac{1}{2}\mathcal{N}(0, 1) + \frac{1}{2}\delta_0$ on $\mathbb{R}$, proved to be a probability measure (`isProbabilityMeasure_atomicMixedMeasure`) and positive on all nonempty open sets (`isOpenPosMeasure_atomicMixedMeasure`), while having an atom at $0$ (`not_nullSingletonClass_atomicMixedMeasure`).
- **Counterexample theorem**: `counterexample_theorem4_corollary1_atomic` proves that for **every** topological graph $T$ on $\mathbb{R}$, pushing forward `Measure.infinitePi (fun _ ↦ atomicMixedMeasure)` along `vertexMap T.edgeSet` gives measure `0` both to `{G | G.IsCountablyUniversal}` and to `{G | G.IsCountablyUniversalCliqueFree s}` for every $s \ge 3$. Concrete instances on the paper's Section 3 graphs (`shiftUniversalGraph`, `shiftTriangleFreeGraph`, `cliqueFreeTopGraph s hs`) are verified in `InvariantMeasures.lean` (`counterexample_shiftUniversal_atomic`, `counterexample_shiftTriangleFree_atomic`, `counterexample_cliqueFreeTopGraph_atomic`).
- **Formalization**: Adding the atomlessness hypothesis `[NullSingletonClass m]` (matching Definition 2) yields the true statements formalized in `theorem4_universal`, `theorem4_clique_free`, `corollary1_universal`, `corollary1_clique_free`, and `corollary1_triangle_free`.

### 2. Proof-Step Adjustments (Statements Valid as Written)

The statements of Theorem 5 (Parts 1 and 2) in `main.tex:580–589` hold unconditionally as written; the following local adjustments occur in the paper's proof sketches:

1. **Diagonal intersection in the Theorem 5.2 base square (`main.tex:759–760`)**: The proof sketch sets $Z_1 = [a, 2a] \times [a, 2a]$ ($a > 0$), which meets the diagonal $\{(x, x) : x \in \mathbb{R}\}$ and violates the topological-graph requirement that the edge set be disjoint from the diagonal (`main.tex:465`). In `CliqueFreeUniversal.lean`, replacing the base with the off-diagonal symmetric union `baseEdgeSet = ([1, 2] × [3, 4]) ∪ ([3, 4] × [1, 2])` preserves nonempty interior and symmetry while satisfying `baseEdgeSet_loopless`. In the surrounding lines `main.tex:762–764`, the index $[-M_k, M_k]$ should read $[-M_{n-1}, M_{n-1}]$, cliques of size $n - 1$ should read $s - 1$, and $M_n$ needs to include the black intervals $\gamma_n^b$ as well as the white intervals.
2. **Inductive step bound in Theorem 5.1 (`main.tex:691`)**: To keep subsequent layers $Z_{>n}$ outside $\{|c' - y| : c' \in C,\ y \in \gamma_n^b\}$ (and to maintain $x > 2 M_{n-1}$ in the triangle-free case), the cumulative upper bound at step $n$ must dominate both $c + \max_{i,j}\{|a_i|, |a'_i|, |b_j|, |b'_j|\} + \varepsilon$ and $2 M_{n-1}$; `ShiftInvariantUniversal.lean` maintains `bound` satisfying all three inequalities simultaneously.
3. **Minor notation slips**: `main.tex:412` writes "topologically universal" in the subsection on measurable universality (`Theorem 2`), and `main.tex:484–485` writes "$m$-tuples" / "complete $m$-graph" alongside $K_s$ for the forbidden clique size $s$.

## Source & Attribution

- **Title**: *Uncountable Graphs and Invariant Measures on the Set of Universal Countable Graphs*
- **Author(s)**: F. V. Petrov, A. M. Vershik
- **Copyright**: Copyright © 2008 F. V. Petrov, A. M. Vershik (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0804.3386 (`arXiv:0804.3386v3`, updated 2009-06-30; originally submitted 2008-04-21); arXiv math.CO (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all definitions, constructions, and mathematical results from Sections 1–4 of `main.tex`:
- **Section 2**: Extension criteria for countable universality and $K_s$-free universality (Theorem 1), Borel measurability of universality predicates on `SimpleGraph ℕ`, Borel/measurable/topological graphs (Definitions 1–4), witness criteria for measurable universality (Theorem 2), vertex-randomization invariant measures and cylinder formula (Theorem 3), repaired topological-to-measurable universality (Theorem 4 and Corollary 1 with atomlessness `[NullSingletonClass m]`, accompanied by the compiling atomic-measure counterexample `atomicMixedMeasure` documented in `## Formalization Notes`), and left $G$-invariant topological Cayley graphs (Remark 1).
- **Section 3**: Inductive construction of shift-invariant universal and triangle-free universal graphs on `ℚ` and `ℝ` (Theorem 5, Part 1), standard Gaussian examples shown distinct from all Erdős–Rényi random graph laws, nonexistence of abelian/shift-invariant $K_s$-free universal graphs for $s \ge 4$ and existence of non-shift-invariant topologically $K_s$-free universal graphs on `ℝ` for $s > 3$ (Theorem 5, Part 2), Gaussian $K_s$-free ergodic measures, and impossibility of left-invariant topologically universal graphs on compact Polish groups.
- **Section 4**: Complete isomorphism classification of vertex-randomization laws via purity and modulo-null isomorphism (Theorem 6), degree distribution invariant, uncountable families of pairwise mutually singular permutation-ergodic measures on universal and $K_s$-free universal graphs, double randomization (Definitions 5–6, cylinder formula, Theorem 7), Aldous representation (Theorem 8), non-reducibility of edge randomization (Erdős–Rényi laws), universality criterion and complete list of permutation-ergodic invariant measures on countably universal graphs (Theorem 9), and reduction to vertex randomization for $K_s$-free universal graphs with $s \ge 3$ (Theorem 10).
- *(Section 5 of the paper presents open problems and historical remarks without new theorem statements.)*

All declarations are checked **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms. Theorem 4 and Corollary 1 require the atomlessness hypothesis (`NullSingletonClass m`) from Definition 2; see [Formalization Notes](#formalization-notes) for the statement discrepancy and counterexample.

## Module Map

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_0804_3386`](Papers/arxiv_0804_3386/) | Root export module | Re-exports all seven formalization modules |
| [`Defs.lean`](Papers/arxiv_0804_3386/Defs.lean) | Continuous graph definitions & randomization maps | `BorelGraph`, `MeasurableGraph`, `TopologicalGraph`, `vertexMap`, `doubleRandomization`, `IsUniversalGeneralizedGraph` |
| [`ContinuousGraphs.lean`](Papers/arxiv_0804_3386/ContinuousGraphs.lean) | Section 2 criteria, measures & atomic formalization note | `theorem1_triangle_free`, `theorem1_clique_free`, `theorem2_universal_iff`, `theorem2_clique_free_iff`, `theorem3_universal`, `theorem3_clique_free`, `cylinder_formula`, `theorem4_universal`, `theorem4_clique_free`, `corollary1_universal`, `corollary1_clique_free`, `counterexample_theorem4_corollary1_atomic`, `remark1_leftGroupInvariant` |
| [`ShiftInvariantUniversal.lean`](Papers/arxiv_0804_3386/ShiftInvariantUniversal.lean) | Section 3.1 shift-invariant construction & Gaussian example | `shiftUniversalGraph`, `shiftTriangleFreeGraph`, `theorem5_part1_universal`, `theorem5_part1_triangle_free`, `gaussian_topologicalGraph_vertexMeasure_ne_erdosRenyi` |
| [`CliqueFreeUniversal.lean`](Papers/arxiv_0804_3386/CliqueFreeUniversal.lean) | Section 3.2 $K_s$-free construction, non-Cayley & compact results | `theorem5_part2_no_vaddInvariant_abelian`, `cliqueFreeTopGraph`, `theorem5_part2_exists`, `gaussianCliqueFreeMeasure`, `no_leftGroupInvariant_topologicallyUniversal_of_compact` |
| [`InvariantMeasures.lean`](Papers/arxiv_0804_3386/InvariantMeasures.lean) | Section 4.1 classification & uncountable singular families | `theorem6_pure_vertexMeasure_eq_iff_isIso`, `theorem6_universal_vertexMeasure_eq_iff_isIso`, `theorem6_cliqueFree_vertexMeasure_eq_iff_isIso`, `degreeDist`, `degreeDist_eq_of_isIso`, `exists_uncountably_many_ergodic_universal_measures`, `exists_uncountably_many_ergodic_cliqueFree_measures` |
| [`DoubleRandomization.lean`](Papers/arxiv_0804_3386/DoubleRandomization.lean) | Section 4.2.1 double randomization & universal complete list | `doubleRandomization_cylinder_formula`, `theorem7_doubleRandomization_isPermErgodic`, `theorem8_aldous_representation`, `doubleRandomization_eq_vertexMeasure_imp_isDeterministic`, `erdosRenyi_not_vertexMeasure`, `theorem9_iff`, `theorem9_ergodic_universal_complete_list` |
| [`CliqueFreeReduction.lean`](Papers/arxiv_0804_3386/CliqueFreeReduction.lean) | Section 4.2.2 reduction to vertex randomization ($s \ge 3$) | `theorem10_cliqueFree_vertexRandomization_only` |

## Upstream Reusable Library Modules

The paper-independent dense-graph-limit and Fraïssé extension prerequisites were developed on top of `Mathlib` and `TauCeti` in:
- `PaperLib.Combinatorics.DenseGraphLimits.DeterministicGraphon`: indicator graphons `Graphon.ofRel`, determinism predicate `Graphon.IsDeterministic`, cylinder formulas, and representation of deterministic graphons on atomless standard Borel spaces.
- `PaperLib.Combinatorics.DenseGraphLimits.PureGraphon`: `Graphon.IsPure`, modulo-null isomorphism rigidity of pure graphons, twin-free pure quotients `Graphon.exists_pure_quotient`, permutation-ergodic graph laws `DenseGraphLimits.IsPermInvariant` / `DenseGraphLimits.IsPermErgodic`, Aldous representation `DenseGraphLimits.exists_graphon_of_isPermErgodic`, and mutual singularity of distinct ergodic laws.
- `PaperLib.Combinatorics.SimpleGraph.CliqueFreeExtension`: `SimpleGraph.HasCliqueFreeExtensionProperty`, `SimpleGraph.IsCountablyUniversal`, `SimpleGraph.IsCountablyUniversalCliqueFree`, back-and-forth characterization, Henson's existence theorem, and Henson's non-existence theorem for translation-invariant graphs on abelian groups.
