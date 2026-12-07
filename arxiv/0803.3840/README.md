# Set Families with a Forbidden Subposet (`arXiv:0803.3840v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Boris Bukh, *Set families with a forbidden subposet* (`arXiv:0803.3840v3`), proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Set families with a forbidden subposet*
- **Author(s)**: Boris Bukh
- **Copyright**: Copyright © 2008 Boris Bukh (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0803.3840 (`arXiv:0803.3840v3`); arXiv math.CO (2008; revised November 2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, conjecture statements, propositions, lemmas, and theorems in
`treeposetturan.tex` are formalized under standard Lean axioms on
canonical shared carriers (`Finset.posetEx`, `Order.IsWeakSubposet`, `Order.posetDepth`,
`SimpleGraph.hasse`, `SimpleGraph.IsTree`, `Order.EventuallyMonotoneZ`, `Order.monotoneLevelEx`,
and `Finset.BukhPosetConjecture` from `PaperLib.Combinatorics.SetFamily.MonotoneLevels` and
`PaperLib.Combinatorics.SetFamily.ForbiddenSubposet`):

- **Bukh's Middle-Levels Poset Conjecture** (Introduction, `treeposetturan.tex` lines 106–131):
  formalized in `PaperLib.Combinatorics.SetFamily.MonotoneLevels` as
  `Finset.BukhPosetConjecture` and `Finset.SatisfiesBukhConjecture`, together with the
  distributive lattice $\mathrm{Mon}(\mathbb{Z})$ (`Order.EventuallyMonotoneZ`), level antichains
  (`Order.IsMonotoneLevel`), and the level extremal invariant $l(P)$ (`Order.monotoneLevelEx`).
- **Theorem 1**: proved unconditionally for every finite poset $P$ whose Hasse
  diagram $H(P)$ is a tree (`Papers.arxiv_0803_3840.satisfiesBukhConjecture_of_hasse_isTree`,
  `Papers.arxiv_0803_3840.treePoset_posetEx_asymptotic_and_monotoneLevelEx`, and
  `Papers.arxiv_0803_3840.monotoneLevelEx_eq_posetDepth_sub_one`).
- **Proof Idea section**: Lemma 2, the height-$2$ case of Theorem 1, and
  Proposition 3 are proved in `GraphAndComparablePairs.lean`.
- **Main Proof machinery**: Lemma 4, Lemma 5,
  Lemma 6, and the repaired Lemma 7 (see
  `## Formalization Notes`) are proved in `MarkedChainCount.lean`, `TreePosetSaturation.lean`,
  `TreePosetLeafInterval.lean`, and `MainLemma.lean`.

## Formalization Notes

### Universal maximal-chain conclusion in Lemma 7 (`treeposetturan.tex:428-441`, `arXiv:0803.3840v3`)

#### Compiled statement

Lemma 7 (`treeposetturan.tex:428-441`) considers a saturated finite poset
$P$ of height $h(P) = k \ge 2$ whose Hasse diagram $H(P)$ is a tree, a set family
$\mathcal{F} \subseteq 2^{[n]}$ with every set of size in $[n/4, 3n/4]$ and every chain meeting
$\mathcal{F}$ in at most $K$ sets, and a family $\mathcal{L}$ of $k$-marked chains with markers
in $\mathcal{F}$ satisfying
$$|\mathcal{L}| \ge \frac{\binom{|P|+1}{2} 4^{K+1}}{n} n!.$$
Its conclusion asserts that there exists an embedding $\pi : P \to \mathcal{F}$ in which **every**
maximal chain of $P$ is mapped to the set of markers of some $k$-marked chain in $\mathcal{L}$.

#### Discrepancy and compiling counterexample

The universal quantifier over *every* maximal chain of $P$ does not hold for arbitrary subfamilies
$\mathcal{L}$ of $k$-marked chains: in the inductive step (`treeposetturan.tex:542-554`), extending
an embedding from $P \setminus I$ to $P$ adds a single $k$-marked chain $\tilde{L} \in \mathcal{L}$
covering one maximal chain $C \supseteq I$, which need not cover additional maximal chains
through $I$ when the attachment vertex has degree $\ge 3$ on both sides.

A concrete counterexample satisfying every hypothesis of Lemma 7 is formalized under
standard Lean axioms in `Papers.arxiv_0803_3840.exists_counterexample_literal_mainlemma`
(`Papers/arxiv_0803_3840/MainLemmaCounterexample.lean`):

- Take $P = \mathrm{DoubleFork5}$ on five elements $\{v_1, v_2, x, y_1, y_2\}$ with
  $v_1, v_2 < x < y_1, y_2$. Then $H(P) \cong K_{1,4}$ is a tree, $h(P) = 3$, and $P$ is saturated
  with four maximal chains $\{v_a, x, y_b\}$ ($a, b \in \{1, 2\}$).
- Choose a prime $p \ge 3842$, set $n = p^2$, $m = \lfloor n / 2 \rfloor$, $K = 3$, and let
  $\mathcal{F} = \{F \subseteq \mathrm{Fin}\,n : |F| \in \{m - 1, m, m + 1\}\}$. Every chain meets
  $\mathcal{F}$ in at most $3$ sets and all set sizes lie in $[n/4, 3n/4]$.
- Identify $\mathrm{Fin}\,n \simeq \mathbb{F}_p \times \mathbb{F}_p$ and let $\mathcal{L}$ consist
  of all $3$-marked chains $(M, F_1, F_2, F_3)$ in $\mathcal{F}$ whose consecutive differences
  $i \in F_2 \setminus F_3$ and $j \in F_1 \setminus F_2$ satisfy the polarity relation
  $i \neq j$ and $x(i) x(j) + y(i) + y(j) = 0$ in $\mathbb{F}_p$. Then
  $$|\mathcal{L}| \ge p^2 (p - 1) (n - 2)! = \frac{1}{p + 1} n! \ge \frac{3840}{n} n! = \frac{\binom{6}{2} 4^4}{n} n!.$$
- Any embedding $\pi : \mathrm{DoubleFork5} \to \mathcal{F}$ sending all four maximal chains
  $\{v_a, x, y_b\}$ to marker sets in $\mathcal{L}$ would force distinct $i_1, i_2 \in \pi(x)$ and
  distinct $j_1, j_2 \notin \pi(x)$ forming a $K_{2,2}$ in the polarity graph, which is impossible
  over the field $\mathbb{F}_p$.

#### Sharp repair and impact on Theorem 1

The inductive proof in `treeposetturan.tex:442-555` establishes the sharp **spanning
maximal-chain** conclusion: there exists an injective monotone embedding $\pi : P \to \mathcal{F}$
such that every $p \in P$ lies in at least one maximal chain $C$ of $P$ whose image $\pi(C)$ is
the marker set of some $L \in \mathcal{L}$
(`Papers.arxiv_0803_3840.exists_embedding_spanning_markedChains` in
`Papers/arxiv_0803_3840/MainLemma.lean`). Moreover, when $\mathcal{L}$ is the full family of all
$k$-marked chains in $\mathcal{F}$ (the sole case invoked in the proof of Theorem 1), every maximal
chain of $P$ automatically maps to the marker set of some chain in $\mathcal{L}$
(`Papers.arxiv_0803_3840.exists_embedding_all_maximal_chains_markedChainsIn`). Theorem 1
and all other results of the paper hold unconditionally as stated.

### Fixed-$s$ bottleneck parameterization (`treeposetturan.tex:454,467,522-530`)

In the proof of Lemma 7, $s = k - |I|$ ($1 \le s < k$) is fixed at line 454 and lines 522–530
bound bad $k$-marked chains for that fixed $s$ by $(4 |P| \binom{K}{s}^2 / n) n! \le
(|P| 4^{K + 1} / n) n!$ (while line 467 momentarily writes "for some $s$"). Accordingly,
`IsTopBottleneck`, `goodMarkedChains`, `badMarkedChains`, and `card_badMarkedChains_le`
(`Papers/arxiv_0803_3840/MarkedChainCount.lean`) are parameterized explicitly by `hs : s ≤ k`
(and `1 ≤ s < k`), matching the fixed-$s$ argument used in the proof.

### Positivity and nonemptiness guards

Where the manuscript divides by $n$, $k$, or $|V|$, the formalization includes the explicit
nonzero-denominator / nonemptiness hypotheses `1 ≤ n`, `1 ≤ k`, and `[Nonempty V]`
(`isWeakSubposet_of_posetDepth_eq_two`, `exists_avgDegree_threshold_isContained`,
`le_card_markedChainsIn_of_card_ge`, `card_badMarkedChains_le`, and
`exists_embedding_spanning_markedChains`).

## Module Map

- `Papers/arxiv_0803_3840/TreePosetBasic.lean`: `IsChainSaturated`, poset height
  (`Order.posetDepth`), maximal chain extension, and order-duality invariance.
- `Papers/arxiv_0803_3840/GraphAndComparablePairs.lean`: comparable-pair supersaturation
  (`le_card_strictSubsetPairs_of_card_ge`), height-$2$ tree-poset embedding
  (`isWeakSubposet_of_posetDepth_eq_two`), and average-degree tree containment
  (`exists_avgDegree_threshold_isContained`).
- `Papers/arxiv_0803_3840/MarkedChainCount.lean`: maximal Boolean chains, $k$-marked chains,
  supersaturated $k$-marked chain count (`le_card_markedChainsIn_of_card_ge`), and top-prefix
  bottleneck bad-chain bounds (`card_badMarkedChains_le`, `le_card_goodMarkedChains`).
- `Papers/arxiv_0803_3840/TreePosetSaturation.lean`: induced-subposet saturation of finite
  tree-Hasse posets preserving height (`exists_saturated_tree_poset_orderEmbedding`).
- `Papers/arxiv_0803_3840/TreePosetLeafInterval.lean`: leaf-interval removal in saturated
  tree-Hasse posets (`exists_leaf_interval_sdiff_saturated`, `exists_lowerLeafInterval_or_dual`,
  `isLowerLeafInterval_maximal_chain_split`).
- `Papers/arxiv_0803_3840/MainLemmaCounterexample.lean`: the height-$3$ tree-Hasse poset
  `DoubleFork5` and prime-polarity counterexample (`exists_counterexample_literal_mainlemma`)
  refuting the literal universal-maximal-chain conclusion of Lemma 7.
- `Papers/arxiv_0803_3840/MainLemma.lean`: repaired spanning-maximal-chain form of Lemma 7
  (`exists_embedding_spanning_markedChains`), weak-subposet corollary
  (`isWeakSubposet_of_card_markedChains_ge`), and full-family marker realization
  (`exists_embedding_all_maximal_chains_markedChainsIn`).
- `Papers/arxiv_0803_3840/MonotoneTreeLevel.lean`: embedding of tree-Hasse posets into any $h(P)$
  distinct levels of $\mathrm{Mon}(\mathbb{Z})$ (`isWeakSubposet_biUnion_monotoneLevels_of_hasse_isTree`)
  and exact evaluation $l(P) = h(P) - 1$ (`monotoneLevelEx_eq_posetDepth_sub_one`).
- `Papers/arxiv_0803_3840/MainTheorem.lean`: Chernoff middle-layer truncation, Theorem 1
  (`satisfiesBukhConjecture_of_hasse_isTree`, `treePoset_posetEx_asymptotic_and_monotoneLevelEx`),
  and non-chain witness (`doubleFork5_mainthm_witness`).
