# Formalization of `arXiv:0807.1214`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *The Rank of the Endomorphism Monoid of a Partition*
**Authors:** João Araújo and Csaba Schneider (2008)
**Source:** [arXiv:0807.1214](https://arxiv.org/abs/0807.1214) (`arXiv:0807.1214v1`)
**Umbrella module:** `Papers.arxiv_0807_1214` (`Papers/arxiv-0807.1214.lean`)
**Namespace:** `Papers.arxiv_0807_1214` (all declarations below live in this namespace)

## Formalization Notes

Paper: João Araújo and Csaba Schneider, *"The Rank of the Endomorphism Monoid of a Partition"*,
[arXiv:0807.1214](https://arxiv.org/abs/0807.1214) (`arXiv:0807.1214v1`, 2008).

---

### 1. Typographical Inequality Sign in the Definition of $\Gamma(X, \mathcal{P})$

#### Source Context

- **Section 1 (`arXiv:0807.1214v1`, p. 2, lines 161–164 of `main.tex`):**
  > $$\Gamma(X, \mathcal{P}) = \{ f \in \mathrm{T}(X, \mathcal{P}) \mid (\forall P_i, P_j \in \mathcal{P})\ \text{either } P_i f \cap P_j \neq \emptyset \text{ or } P_i f = P_j \}.$$
- **Downstream uses (`arXiv:0807.1214v1`):**
  Line 166 states $\Gamma(X, \mathcal{P}) \le \mathrm{T}(X, \mathcal{P})$, Lemma 2.1(iii)
  (line 342) identifies $\Gamma(X, \mathcal{P}) = \mathrm{S}(Y) \wr \mathrm{T}(Z)$,
  Lemma 3.2 (line 415) states
  $\mathrm{rank}(\Gamma(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 1$, and Theorem 1.1
  (line 175) states $\mathrm{rank}\,\Gamma(X, \mathcal{P}) = 3$.

#### Analysis

In the printed display on line 162, $P_i f \cap P_j \neq \emptyset$ is a typographical slip for
$P_i f \cap P_j = \emptyset$:

- Every $f \in \mathrm{T}(X, \mathcal{P})$ maps each block $P_i \in \mathcal{P}$ into a single block
  $P_k \in \mathcal{P}$. Whenever $|\mathcal{P}| \ge 2$, there exists a block
  $P_j \in \mathcal{P} \setminus \{P_k\}$. Because distinct blocks of $\mathcal{P}$ are disjoint and
  nonempty, $P_i f \subseteq P_k$ forces both $P_i f \cap P_j = \emptyset$ and $P_i f \neq P_j$.
  Hence the literally printed set is empty whenever $|\mathcal{P}| \ge 2$ (in particular, it does
  not contain $\mathrm{id}$ for any non-trivial uniform partition of a finite set $X$ with
  $|X| \ge 3$).
- With $P_i f \cap P_j = \emptyset$ in place of $P_i f \cap P_j \neq \emptyset$, the condition
  $(\forall P_i, P_j \in \mathcal{P})(P_i f \cap P_j = \emptyset \lor P_i f = P_j)$ on
  $f \in \mathrm{T}(X, \mathcal{P})$ is equivalent to requiring that every block $P_i \in \mathcal{P}$
  maps surjectively onto some block $P_j \in \mathcal{P}$, matching $\mathrm{S}(Y) \wr \mathrm{T}(Z)$
  in Lemma 2.1(iii), Lemma 3.2, and Theorem 1.1.

#### Lean Witnesses and Formalized Definition

- **Literal-set emptiness (`WreathMonoid.lean`, `MainTheorem.lean`):**
  `Semigroup.partitionGammaLiteralSet_eq_empty_of_nontrivial` proves
  `partitionGammaLiteralSet P = ∅` for every partition `P` with `P.Nontrivial` (and
  `Semigroup.partitionGammaLiteralSet_eq_empty` for `2 ≤ P.ncard` on `[Finite X]`);
  `Semigroup.witness_prod_fin3_fin2` and `Semigroup.witness_fin6_two_three` instantiate this on
  non-trivial uniform partitions of sets of cardinality $6 \ge 3$.
- **Repaired submonoid (`WreathMonoid.lean`):**
  `Semigroup.partitionGammaMonoid` and `Semigroup.mem_partitionGammaMonoid_iff_disjoint_or_eq`
  establish the equivalence between block surjectivity and the condition
  `Disjoint (f.unop '' A) B ∨ f.unop '' A = B`, from which Lemma 2.1(iii)
  (`Semigroup.partitionGammaMonoid_prodSndPartition`), Lemma 3.2
  (`Semigroup.relRank_partitionGammaMonoid_sym_eq_one`), and Theorem 1.1
  (`Semigroup.rank_partitionGammaMonoid_eq_three`) follow.

---

### 2. Implicit Non-Triviality Hypothesis on $\mathcal{P}$ in Lemma 3.2

#### Source Context

- **Lemma 3.2 (`arXiv:0807.1214v1`, Section 3, p. 4, lines 408–417 of `main.tex`):**
  > If $X$ is a finite set and $\mathcal{P}$ is a uniform partition of $X$, then
  > $\mathrm{rank}(\mathrm{T}(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 2$, and
  > $\mathrm{rank}(\Gamma(X, \mathcal{P}): \mathrm{S}(X, \mathcal{P})) =
  > \mathrm{rank}(\Sigma(X, \mathcal{P}): \mathrm{S}(X, \mathcal{P})) = 1$.

#### Analysis

Theorem 1.1 (line 174) explicitly assumes $\mathcal{P}$ is a *non-trivial* uniform
partition of $X$ ($|\mathcal{P}| \notin \{1, |X|\}$, so both block size $n \ge 2$ and block count
$m \ge 2$). In Lemma 3.2, the word "non-trivial" was omitted from the statement, although its proof
uses distinct elements $1, 2 \in Y$ (lines 439–441 and 500) and $1, 2 \in Z$ (lines 443 and 509) and
asserts on lines 490–492 that $\mathrm{S}(Y) \wr \mathrm{S}(Z)$ is a proper submonoid of both
$\mathrm{T}(Y) \wr \mathrm{S}(Z)$ and $\mathrm{S}(Y) \wr \mathrm{T}(Z)$.

For $|X| = 3$ (satisfying $|X| \ge 3$), both trivial uniform partitions yield smaller relative ranks:

1. **Universal partition $\mathcal{P} = \{X\}$ ($m = 1, n = 3$):**
   $\mathrm{T}(X, \mathcal{P}) = \mathrm{T}(X)$ and
   $\Gamma(X, \mathcal{P}) = \mathrm{S}(X) = \mathrm{S}(X, \mathcal{P})$, so
   $\mathrm{rank}(\mathrm{T}(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 1 \neq 2$ and
   $\mathrm{rank}(\Gamma(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 0 \neq 1$.
2. **Discrete partition $\mathcal{P} = \{\{x\} \mid x \in X\}$ ($n = 1, m = 3$):**
   $\mathrm{T}(X, \mathcal{P}) = \mathrm{T}(X)$ and
   $\Sigma(X, \mathcal{P}) = \mathrm{S}(X) = \mathrm{S}(X, \mathcal{P})$, so
   $\mathrm{rank}(\mathrm{T}(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 1 \neq 2$ and
   $\mathrm{rank}(\Sigma(X, \mathcal{P}) : \mathrm{S}(X, \mathcal{P})) = 0 \neq 1$.

#### Lean Witnesses and Formalized Statements

- **Boundary witnesses on `Fin 3` (`RelativeRank.lean`):**
  `Semigroup.counterexample_relRank_fin3_univ` and `Semigroup.counterexample_relRank_fin3_disc`
  (with exact values `Semigroup.relRank_partitionEndMonoid_fin3_univ_isUnit`,
  `Semigroup.relRank_partitionGammaMonoid_fin3_univ_isUnit`,
  `Semigroup.relRank_partitionEndMonoid_fin3_disc_isUnit`, and
  `Semigroup.relRank_partitionSigmaMonoid_fin3_disc_isUnit`).
- **Amended Lemma 3.2 (`RelativeRank.lean`):**
  `Semigroup.relRank_partitionEndMonoid_sym_eq_two`,
  `Semigroup.relRank_partitionEndMonoid_isUnit_eq_two`,
  `Semigroup.relRank_partitionGammaMonoid_sym_eq_one`,
  `Semigroup.relRank_partitionGammaMonoid_isUnit_eq_one`,
  `Semigroup.relRank_partitionSigmaMonoid_sym_eq_one`, and
  `Semigroup.relRank_partitionSigmaMonoid_isUnit_eq_one` under `Setoid.IsUniformPartition P` and
  `¬ Setoid.IsTrivialPartition P`.

---

### 3. Low-Degree and Characteristic-$2$ Coincidence Cases in Lemma 4.1

#### Source Context

- **Lemma 4.1 (`arXiv:0807.1214v1`, Section 4, p. 5, lines 580–589 of `main.tex`):**
  > If $X = \{1, \ldots, n\}$, then the permutation module for $\mathrm{S}(X)$ over a field
  > $\mathbb{F}$ of characteristic $p$ has precisely two proper non-trivial submodules:
  > $U_1 = \{(a, a, \ldots, a) \mid a \in \mathbb{F}\}$ and
  > $U_2 = \{(a_1, \ldots, a_n) \mid a_1 + \cdots + a_n = 0\}$. Further, if $p \mid n$ then
  > $U_1 \le U_2$; otherwise $V = U_1 \oplus U_2$.

#### Analysis

Lemma 4.1 (numbered Lemma 4.1 in compiled `main.tex` since `\newtheorem{theorem}`
and `\newtheorem{thm}` use separate counters) cites Kleidman–Liebeck Lemma 5.3.4 (which assumes
$n \ge 3$) without stating a lower bound
on $n$, and is invoked in the proof of Theorem 4.1 at $(m, p) = (2, 2)$ over $\mathbb{F}_2$ (lines
857–860):

- For every $n \in \mathbb{N}$ and every field $\mathbb{F}$, every $\mathrm{S}(X)$-invariant
  submodule of $\mathbb{F}^n$ belongs to $\{0, U_1, U_2, \mathbb{F}^n\}$, and for all $n \ge 2$ the
  set of proper non-trivial submodules equals $\{U_1, U_2\}$ (so an element outside $U_1 \cup U_2$
  always generates $\mathbb{F}^n$, preserving the validity of lines 857–860).
- However, the count of *distinct* proper non-trivial submodules is $2$ if and only if $n \ge 3$ or
  $(n = 2 \text{ and } \mathrm{char}\,\mathbb{F} \neq 2)$:
  - At $n = 2$ and $\mathrm{char}\,\mathbb{F} = 2$ (e.g., $\mathbb{F} = \mathbb{F}_2$),
    $U_1 = \{(0, 0), (1, 1)\} = U_2$, so there is $1$ proper non-trivial submodule rather than $2$.
  - At $n = 1$, $U_1 = \mathbb{F}^1$ and $U_2 = 0$, so there are $0$ proper non-trivial submodules.

#### Lean Witnesses and Formalized Statements

- **Boundary witnesses (`PermModuleAndStrips.lean`):**
  `Equiv.Perm.diagSubmodule_eq_zeroSumSubmodule_zmod2_two`,
  `Equiv.Perm.ncard_properNontrivialPermSubmodules_zmod2_two` (`= 1`), and
  `Equiv.Perm.properNontrivialPermSubmodules_one_eq_empty`.
- **Unconditional lattice & exact count (`PermModuleAndStrips.lean`):**
  `Equiv.Perm.eq_bot_or_diag_or_zeroSum_or_top_of_isPermInvariant` (all $n$),
  `Equiv.Perm.properNontrivialPermSubmodules_eq` ($n \ge 2$),
  `Equiv.Perm.ncard_properNontrivialPermSubmodules_eq_two_iff`
  ($n \ge 3 \lor (n = 2 \land \mathrm{ringChar}\,F \neq 2)$),
  `Equiv.Perm.ncard_properNontrivialPermSubmodules_eq_two` ($n \ge 3$),
  `Equiv.Perm.diagSubmodule_le_zeroSumSubmodule_of_dvd`, and
  `Equiv.Perm.isCompl_diagSubmodule_zeroSumSubmodule_of_not_dvd`.

---

### Proof-Level Formalization Notes (Theorem 4.1)

The statement of Theorem 4.1 holds verbatim for all $|X| \ge 3$ and all uniform
partitions $\mathcal{P}$ without any modification of hypotheses:

1. **Base case $(n, m) = (3, 2)$ (`main.tex`, lines 700–702):** Where the preprint notes that
   $(n, m) = (3, 2)$ can be checked with GAP or Magma, `PermWreathRank.lean` gives a short
   symbolic proof directly from the generators $x$ and $y$.
2. **Signed conjugation on $A_3^m$ and $(A_4 / V_4)^m$ (`main.tex`, lines 695–696 and 756–757):**
   For $n = 3$ ($A \cong C_3^m$) and $n = 4$ ($A / U^m \cong C_3^m$), conjugation by an arbitrary
   lift $(\pi_1, \ldots, \pi_m)\sigma \in M$ permutes coordinates together with $\pm 1$ signs from
   odd base components $\pi_i$. `PermWreathRank.lean` establishes $A \le M$ directly by explicit
   conjugation with the generators $x$ and $y$, avoiding any assumption that $M$ acts without sign
   twists prior to proving $S \le M$.

## Source & Attribution

- **Title**: *The Rank of the Endomorphism Monoid of a Partition*
- **Author(s)**: João Araújo and Csaba Schneider
- **Source**: [https://arxiv.org/abs/0807.1214](https://arxiv.org/abs/0807.1214) (arXiv record: [`arXiv:0807.1214v1`](https://arxiv.org/abs/0807.1214v1), submitted 2008-07-08)
- **Copyright**: Copyright © 2008 João Araújo and Csaba Schneider (retained by the original authors under CC BY 3.0).
- **Source Paper License**: [Creative Commons Attribution 3.0 Unported (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/) ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 3.0 subject to its disclaimer of warranties and limitation of liability (Sections 5 and 6 of [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-0807.1214.lean` and `Papers/arxiv-0807.1214/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs, and statement boundary notes were recorded in `## Formalization Notes`. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:0807.1214v1`
(Sections 1–4) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
imported megatheorems and no unproved external assumptions. Even the $(n, m) = (3, 2)$ base case of
Theorem 4.1 (for which the paper refers to GAP or Magma) is proved directly in Lean by elementary
group algebra.

Right-acting transformations on a set $X$ are modeled on `(Function.End X)ᵐᵒᵖ`, aligning directly
with diagram-order composition $(x f) g = x (f g)$, `Setoid.IsPartition`,
`Semigroup.equivPreserving`, `Semigroup.doubleEquivPreserving`, `Group.rank`, and
`TauCeti.WreathProduct`.

## Build

```bash
lake build
```

## Module Layout

| File | Scope |
|:--- |:--- |
| `Papers/arxiv-0807.1214/MonoidRank.lean` | Monoid rank `Monoid.rank`, relative rank `Monoid.relRank`, Dedekind-finiteness and unit-group rank additivity on finite monoids (Lemma 3.1), symmetric-group rank, and Howie's generation and rank theorem for finite full transformation monoids. |
| `Papers/arxiv-0807.1214/WreathMonoid.lean` | Uniform and trivial partitions (`Setoid.IsUniformPartition`, `Setoid.IsTrivialPartition`, `Setoid.isTrivialPartition_iff_ncard`), $\mathrm{T}(X, \mathcal{P})$, $\Sigma(X, \mathcal{P})$, $\Gamma(X, \mathcal{P})$ (plus the literal-set boundary check), $\mathrm{S}(X, \mathcal{P})$, Straubing–Meldrum transformation wreath products $S \wr R$, Equations `(1)`–`(6)`, and Lemma 2.1. |
| `Papers/arxiv-0807.1214/GroupWreath.lean` | Permutation-group wreath products $G \wr H$ for arbitrary permutation groups $G, H$ (`Semigroup.IsPermGroupSubmonoid`, `Semigroup.permSubgroupSubmonoid`), Lemma 4.3, semidirect-product isomorphisms $G \wr H \simeq G^Z \rtimes H$ (`TauCeti.PermSubgroupWreathProduct`, `TauCeti.WreathProduct`), and `PermutationWreathProduct` calculation identities. |
| `Papers/arxiv-0807.1214/PermModuleAndStrips.lean` | Submodule classification of the natural symmetric-group permutation module over arbitrary fields (Lemma 4.1 and boundary cases), heterogeneous direct-product strips, Scott's subdirect strip decomposition (Lemma 4.2), and the primitive `Equiv.Perm (Fin m)` block-diagonal dichotomy. |
| `Papers/arxiv-0807.1214/RelativeRank.lean` | Wreath relative generation equations `(9)`–`(11)`, kernel-inclusion obstruction proving $\mathrm{rank}(\mathrm{T}(Y) \wr \mathrm{T}(Z) : \mathrm{S}(Y) \wr \mathrm{S}(Z)) = 2$ (Equations `(7)`–`(8)`), Lemma 3.2 for non-trivial uniform partitions, and trivial-partition boundary witnesses on `Fin 3`. |
| `Papers/arxiv-0807.1214/PermWreathRank.lean` | Explicit two-element generation and rank-$2$ proof for $\mathrm{S}(Y) \wr \mathrm{S}(Z)$ and $\mathrm{S}(X, \mathcal{P})$ across all degrees ($n = 2$, $n = 3$, $n = 4$, $n \ge 5$, and the $C_2 \wr S_m$ parity quotient; Theorem 4.1). |
| `Papers/arxiv-0807.1214/MainTheorem.lean` | Theorem 1.1 (`rank T(X, 𝒫) = 4`, `rank Σ(X, 𝒫) = rank Γ(X, 𝒫) = 3`), `Setoid` and wreath specializations, single-coordinate four-generator bound, trivial-partition rank formulas, and concrete non-degenerate witnesses on `Fin 3 × Fin 2` and `Fin 6`. |
| `Papers/arxiv-0807.1214.lean` | Umbrella module re-exporting all seven formalization modules. |
| `## Formalization Notes` | Boundary-case and formalization notes with Lean counterexamples and exact amended statements. |

## Paper-to-Lean Correspondence

All Lean declarations below are defined inside `namespace Papers.arxiv_0807_1214`.

| Paper item (`arXiv:0807.1214v1`) | Module | Lean declaration(s) (under `Papers.arxiv_0807_1214`) |
|:--- |:--- |:--- |
| Section 1: generating sets, empty-word identity convention, and $\mathrm{rank}\,S$ | `MonoidRank.lean` | `Monoid.rank`, `Monoid.rank_spec`, `Monoid.isLeast_rank`, `Monoid.rank_eq_group_rank`, `Semigroup.rank_endOp_eq_three` |
| Section 1: partitions, uniform and trivial partitions, $\mathrm{T}(X, \mathcal{P})$, $\Sigma(X, \mathcal{P})$, $\Gamma(X, \mathcal{P})$, $\mathrm{S}(X, \mathcal{P})$ | `WreathMonoid.lean` | `Setoid.IsUniformPartition`, `Setoid.IsTrivialPartition`, `Setoid.isTrivialPartition_iff_ncard`, `Setoid.isTrivialPartition_iff_mkClasses_eq_top_or_bot`, `Semigroup.partitionEndMonoid`, `Semigroup.partitionSigmaMonoid`, `Semigroup.partitionGammaMonoid`, `Semigroup.mem_partitionGammaMonoid_iff_disjoint_or_eq`, `Semigroup.partitionSymSubmonoid`, `Semigroup.partitionSymGroup` |
| Theorem 1.1: $\mathrm{rank}\,\mathrm{T}(X, \mathcal{P}) = 4$ and $\mathrm{rank}\,\Sigma(X, \mathcal{P}) = \mathrm{rank}\,\Gamma(X, \mathcal{P}) = 3$ for $|X| \ge 3$ and non-trivial uniform $\mathcal{P}$ | `MainTheorem.lean` | `Semigroup.rank_partitionMonoids_main`, `Semigroup.rank_partitionEndMonoid_eq_four`, `Semigroup.rank_partitionSigmaMonoid_eq_three`, `Semigroup.rank_partitionGammaMonoid_eq_three`, `Semigroup.rank_equivPreserving_eq_four`, `Semigroup.rank_doubleEquivPreserving_eq_three`, `Semigroup.witness_prod_fin3_fin2`, `Semigroup.witness_fin6_two_three` |
| Section 2, Equations `(1)`–`(6)`: Straubing–Meldrum wreath product $S \wr R$, faithful action on $Y \times Z$, $\overline{S}_i$, $\overline{R}$, $\vartheta$, and conjugation | `WreathMonoid.lean` | `Semigroup.TransWreath`, `Semigroup.wreathVartheta`, `Semigroup.TransWreath.toEndOp`, `Semigroup.TransWreath.toEndOp_injective`, `Semigroup.wreathSubmonoid`, `Semigroup.TransWreath.singleBaseHom`, `Semigroup.TransWreath.topHom`, `Semigroup.TransWreath.mul_base_eq_wreathVartheta`, `Semigroup.TransWreath.topHom_mul_baseHom_mul_topHom_inv`, `Semigroup.TransWreath.map_conjTopHom_mrange_singleBaseHom` |
| Lemma 2.1: wreath identifications of $\mathrm{T}(X, \mathcal{P})$, $\Sigma(X, \mathcal{P})$, $\Gamma(X, \mathcal{P})$, and $\mathrm{S}(X, \mathcal{P})$ on $Y \times Z$ | `WreathMonoid.lean` | `Semigroup.partitionEndMonoid_prodSndPartition`, `Semigroup.partitionSigmaMonoid_prodSndPartition`, `Semigroup.partitionGammaMonoid_prodSndPartition`, `Semigroup.partitionSymSubmonoid_prodSndPartition` |
| Section 3 & Lemma 3.1: relative rank $\mathrm{rank}(S : U)$, $\langle U \cap G \rangle = G$, and $\mathrm{rank}\,S = \mathrm{rank}(S : G) + \mathrm{rank}\,G$ | `MonoidRank.lean` | `Monoid.relRank`, `Monoid.isLeast_relRank`, `Monoid.closure_inter_isUnit_submonoid_of_finite`, `Monoid.isUnit_submonoid_le_closure_inter_of_finite`, `Monoid.rank_eq_relRank_isUnit_add_rank_units`, `Monoid.rank_eq_relRank_isUnit_add_group_rank_units`, `Monoid.rank_eq_relRank_isUnit_add_rank_isUnitSubmonoid` |
| Lemma 3.2 & Equations `(7)`–`(11)`: relative ranks of $\mathrm{T}(X, \mathcal{P})$, $\Gamma(X, \mathcal{P})$, and $\Sigma(X, \mathcal{P})$ modulo $\mathrm{S}(X, \mathcal{P})$ (see `## Formalization Notes` for trivial uniform partitions) | `RelativeRank.lean` | `Semigroup.closure_wreathSubmonoid_sym_union_wreathAlphaEnd`, `Semigroup.closure_wreathSubmonoid_sym_union_wreathBetaEnd`, `Semigroup.closure_wreathSubmonoid_sym_union_wreathAlphaEnd_wreathBetaEnd`, `Semigroup.relRank_wreathSubmonoid_top_top_eq_two`, `Semigroup.relRank_partitionEndMonoid_sym_eq_two`, `Semigroup.relRank_partitionGammaMonoid_sym_eq_one`, `Semigroup.relRank_partitionSigmaMonoid_sym_eq_one` |
| Theorem 4.1 & Section 4 remarks: two-element generation and $\mathrm{rank}\,\mathrm{S}(X, \mathcal{P}) = 2$ for $|X| \ge 3$ and uniform $\mathcal{P}$ (plus four-generator bound) | `PermWreathRank.lean`, `MainTheorem.lean` | `Semigroup.exists_two_generators_partitionSymGroup`, `Semigroup.exists_two_generators_partitionSymSubmonoid`, `Semigroup.rank_partitionSymGroup_eq_two`, `Semigroup.rank_units_partitionEndMonoid_eq_two`, `Semigroup.rank_partitionSymSubmonoid_eq_two`, `WreathProduct.rank_perm_eq_two`, `WreathProduct.rank_perm_le_four` |
| Lemma 4.1: submodules $U_1, U_2$ and characteristic-$p$ splitting of the natural permutation module for $\mathrm{S}(X)$ (see `## Formalization Notes` for $n = 1$ and $(n, p) = (2, 2)$) | `PermModuleAndStrips.lean` | `Equiv.Perm.permInvariantSubmoduleOrderIso`, `Equiv.Perm.eq_bot_or_diag_or_zeroSum_or_top_of_isPermInvariant`, `Equiv.Perm.properNontrivialPermSubmodules_eq`, `Equiv.Perm.ncard_properNontrivialPermSubmodules_eq_two_iff`, `Equiv.Perm.ncard_properNontrivialPermSubmodules_eq_two`, `Equiv.Perm.diagSubmodule_le_zeroSumSubmodule_of_dvd`, `Equiv.Perm.isCompl_diagSubmodule_zeroSumSubmodule_of_not_dvd` |
| Lemma 4.2: subdirect subgroups of finite direct products of non-abelian finite simple groups decompose as direct products of pairwise disjoint full strips | `PermModuleAndStrips.lean` | `Subgroup.IsStrip`, `Subgroup.stripSupport`, `Subgroup.AreDisjointStrips`, `Subgroup.IsFullStrip`, `Subgroup.IsNontrivialStrip`, `Subgroup.isNontrivialStrip_iff_ncard`, `Subgroup.IsSubdirect`, `Subgroup.exists_partition_fullStrip_mulEquiv_of_isSubdirect`, `Subgroup.eq_top_or_exists_fullDiagonal_of_perm_invariant` |
| Lemma 4.3: product, inverse, power, and top-projection identities in $G \wr H$ for permutation groups $G, H$ | `GroupWreath.lean`, `WreathMonoid.lean` | `Semigroup.IsPermGroupSubmonoid`, `Semigroup.transWreathPermSubgroupMulEquiv`, `Semigroup.TransWreath.mul_eq_conj`, `Semigroup.TransWreath.inv_eq_conj`, `Semigroup.TransWreath.pow_eq_list_prod_conj`, `Semigroup.TransWreath.projTopHom`, `Semigroup.TransWreath.projTopHom_baseHom_mul_topHom`, `PermutationWreathProduct.inl_mul_inr_mul_inl_mul_inr`, `PermutationWreathProduct.inl_mul_inr_inv`, `PermutationWreathProduct.inl_mul_inr_pow`, `PermutationWreathProduct.pow_left_eq_list_prod`, `Semigroup.transWreathSymMulEquivWreathProduct` |
