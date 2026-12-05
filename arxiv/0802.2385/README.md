# Essential Variables and Positions in Terms (`arXiv:0802.2385v1`)

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Slavcho Shtrakov, *Essential variables and positions in terms*, `arXiv:0802.2385v1` (*Algebra Universalis*, Vol. 61, No. 3–4, 2009, pp. 381–397).

## Formalization Notes

During the formalization of Slavcho Shtrakov, *Essential variables and positions in terms*, `arXiv:0802.2385v1` (`main.tex`), the following statement discrepancies and implicit side conditions were identified and resolved with explicit counterexamples and amended formulations in Lean 4.

### 1. Corollary 2.3

- **Preprint statement**: If $t \approx s \in \Sigma$ and $x_i \in Fic(t, \Sigma)$, then $x_i$ is fictive for $s$ with respect to each algebra $\mathcal{A} \in Mod(\Sigma)$ ($x_i \in Fic(s, \mathcal{A})$).
- **Note**: By Definition 2.3 `(i)`, $Fic(s, \mathcal{A}) \subseteq var(s)$ consists of variables occurring in $s$ that are not essential for $s$ in $\mathcal{A}$. When $x_i$ occurs in $t$ and is $\Sigma$-fictive for $t$, it need not occur in $s$ (for instance, in left-zero bands $f(x_1, x_2) \approx x_1$, $x_2 \in Fic(f(x_1, x_2), L0)$ while $x_2 \notin var(x_1)$), so $x_i \in Fic(s, \mathcal{A})$ requires the side condition $x_i \in var(s)$.
- **Formalization**: `Papers.arxiv_0802_2385.mem_ficVars_of_mem_sigmaFicVars` (`Papers/arxiv_0802_2385/Essential.lean`) adds the explicit hypothesis `(hxs : x ∈ varSet s)` and generalizes `(t, s) ∈ S` to `SemModels S t s`.

### 2. Corollary 2.7 `(i)` (`main.tex:766`)

- **Preprint statement**: For arbitrary terms $t, u \in W_\tau(X)$, $P^{t^\Sigma(u \leftarrow u)}_u = \Sigma P^{t^\Sigma(u \leftarrow u)}_u$.
- **Note**: When $u$ contains a proper subterm $w \neq u$ with $\Sigma \models u \approx w$, substituting $u$ at a prefix-minimal position of $t$ creates a nested occurrence of $w$ inside $u$, so $\Sigma P^{t^\Sigma(u \leftarrow u)}_u$ contains non-prefix-minimal positions.
- **Counterexample & sharp condition**:
  - `Papers.arxiv_0802_2385.corollary2_7_i_counterexample` (`Papers/arxiv_0802_2385/SigmaComposition.lean`): in rectangular bands `rbAxioms`, for $t = u = f(x_1, x_1)$, we have $t^{RB}(u \leftarrow u) = f(x_1, x_1)$, so $[1] \in \Sigma P^{t^{RB}(u \leftarrow u)}_u$ while $[] \prec [1]$ prevents $[1] \in P^{t^{RB}(u \leftarrow u)}_u$.
  - `Papers.arxiv_0802_2385.minSigmaPositions_sigmaComp_self_eq` (`Papers/arxiv_0802_2385/SigmaComposition.lean`): proves $P^{t^\Sigma(u \leftarrow u)}_u = \Sigma P^{t^\Sigma(u \leftarrow u)}_u$ under the sharp condition that no proper subterm of $u$ is $\Sigma$-equivalent to $u$.

### 3. Proposition 2.3 (`main.tex:774-777`)

- **Preprint statement**: If $\Sigma \models t \approx s$ and $\Sigma \models r \approx v$, then
  $$P^t_r \subseteq PFic(t, \Sigma) \iff P^s_v \subseteq PFic(s, \Sigma).$$
- **Note**: The equivalence fails in general when $\Sigma \models t \approx s$, because $t$ and $s$ can have $\Sigma$-equivalent subterms at positions with different essentiality behavior. In addition, the preprint's proof argument (`main.tex:778-790`) infers $\Sigma \models t^\Sigma(r \leftarrow w) \approx t$ from $P^t_r \subseteq PFic(t, \Sigma)$, which also fails when $|P^t_r| \ge 2$ because two prefix-incomparable positions in $P^t_r$ can each be individually $\Sigma$-fictive without their simultaneous replacement $t^\Sigma(r \leftarrow w)$ being $\Sigma$-equivalent to $t$.
- **Counterexamples & follow-up analysis**:
  - `Papers.arxiv_0802_2385.proposition2_3_counterexample` (`Papers/arxiv_0802_2385/SigmaComposition.lean`):
    1. In rectangular bands `rbAxioms`, $t = f(f(x_1, x_2), f(x_1, x_3))$ and $s = f(x_1, f(f(x_1, x_2), x_3))$ satisfy $RB \models t \approx s$, and for $r = f(x_1, x_2)$ we have $P^s_r = \{[2, 1]\} \subseteq PFic(s, RB)$ whereas $P^t_r = \{[1]\} \not\subseteq PFic(t, RB)$, giving a counterexample to Proposition 2.3.
    2. For $\Sigma = \{f(g(x_1), g(x_2)) \approx f(g(x_1), x_3),\; f(x_1, g(x_2)) \approx f(x_4, g(x_2)),\; g(x_1) \approx g(x_2)\}$, $t' = f(g(x_1), g(x_2))$, and $r' = g(x_1)$, we have $P^{t'}_{r'} = \{[1], [2]\} \subseteq PFic(t', \Sigma)$, yet $\Sigma \not\models {t'}^\Sigma(r' \leftarrow x_5) \approx t'$.
  - `Papers.arxiv_0802_2385.minSigmaPositions_semModels_of_subsingleton_subset_sigmaFicPositions` (`Papers/arxiv_0802_2385/SigmaComposition.lean`): proves $\Sigma \models t^\Sigma(r \leftarrow w) \approx t$ whenever $P^t_r$ has at most one element and $P^t_r \subseteq PFic(t, \Sigma)$.

### 4. Theorem 3.1 `(ii)` (`main.tex:1004-1005`)

- **Preprint statement**: If $\Sigma_1 \subseteq \Sigma_2 \subseteq Id(\tau)$, then $\Sigma_1 R(\Sigma_1) \subseteq \Sigma_2 R(\Sigma_2)$.
- **Note**: Enlarging the equational theory shrinks the sets of $\Sigma$-essential subterms ($SEss(t, \Sigma_2) \subseteq SEss(t, \Sigma_1)$ by Proposition 2.1), restricting rule $\Sigma R_1$ in the larger theory.
- **Counterexample**:
  - `Papers.arxiv_0802_2385.theorem3_1_ii_counterexample` (`Papers/arxiv_0802_2385/StabilityExamples.lean`): the semigroup associativity axiom `sgAxioms` is contained in $D(RB)$, yet $f(f(x_1, x_1), x_2) \approx f(x_1, x_1) \in \Sigma R(SG) \setminus \Sigma R(D(RB))$.

### 5. Theorem 3.1 `(iii)` (`main.tex:1007`)

- **Preprint statement**: Theorem 3.1 `(iii)` (`main.tex:1007`) states $\Sigma R(\Sigma R(\Sigma)) = \Sigma R(\Sigma)$.
- **Note**: Because $\Sigma R(\Sigma)$ need not be $D_5$-closed at $\Sigma$-fictive positions (see Note 6 below), idempotence of $\Sigma R$ is proved under $D_5$-closure of $\Sigma R(S)$ or whenever $\Sigma R(S) \subseteq D(S)$.
- **Amended formulations**:
  - `Papers.arxiv_0802_2385.sigmaRClosure_sigmaRClosure` and `Papers.arxiv_0802_2385.sigmaRClosure_sigmaRClosure_of_semModels` (`Papers/arxiv_0802_2385/StableVarieties.lean`): prove $\Sigma R(\Sigma R(S)) = \Sigma R(S)$ without assuming `IsSigmaRClosed S` under $D_5$-closure of $\Sigma R(S)$ (or whenever $\Sigma R(S) \subseteq D(S)$).

### 6. Theorem 3.3, Lemma 3.1, and Theorem 3.2 (`main.tex:1012-1112`)

- **Preprint statement**: Theorem 3.3 (`main.tex:1087-1112`) states that $\Sigma R(\Sigma)$ is closed under $D_5$ (and hence is a fully invariant congruence) for every $\Sigma \subseteq Id(\tau)$, and Lemma 3.1 and Theorem 3.2 invoke $D_5$-closure of $\Sigma R(\Sigma)$.
- **Note**: In the proof of Theorem 3.3 (`main.tex:1093-1111`), rule $D_5$ is derived from $\Sigma R_1$ only when the replaced position $p$ of $r$ is $\Sigma$-essential ($p \in PEss(r, \Sigma)$); when $p \in PFic(r, \Sigma)$ is $\Sigma$-fictive, rule $\Sigma R_1$ does not apply. Consequently, $\Sigma R(\Sigma)$ and arbitrary $\Sigma R$-closed sets need not satisfy $D_5$ unless $D_5$-closure holds at fictive positions.
- **Counterexample & amended formulations**:
  - `Papers.arxiv_0802_2385.theorem3_3_d5_counterexample` and `Papers.arxiv_0802_2385.semModelsSigmaR_d5Counter_not_sigmaRDerives` (`Papers/arxiv_0802_2385/StableVarieties.lean`): in signature $(1, 2)$ with unary $g$ and binary $f$ and $S = \{f(x_1, x_2) \approx x_1,\; g(f(x_1, x_2)) \approx g(x_2)\}$, replacing at the $S$-fictive position $[1]$ of $g(f(x_1, x_2))$ yields $g(x_1) \approx g(x_2) \in D(S) \setminus \Sigma R(S)$, showing that $\Sigma R(S)$ is not $D$-deductively closed and that $D_5$-closure is sharp in Theorem 3.2.
  - `Papers.arxiv_0802_2385.isDDeductivelyClosed_of_isSigmaRClosed` and `Papers.arxiv_0802_2385.isFullyInvariant_of_isSigmaRClosed` (`Papers/arxiv_0802_2385/StableVarieties.lean`): prove that any $\Sigma R$-closed set $S$ containing $D(S)$ is $D$-deductively closed and induces a fully invariant congruence.

### 7. Semantic Consequence in Theorem 3.2 & Lemma 3.2 (`main.tex:978-981, 1018-1085, 1144-1152`)

- **Preprint statement**: Literal semantic satisfaction $\mathcal{A} \models_{\Sigma R} t \approx s$ (`main.tex:978-981`) requires only that $\mathcal{A} \models t^\Sigma(r \leftarrow v) \approx s^\Sigma(r \leftarrow v)$ for all $r \in SEss(t, \Sigma) \cap SEss(s, \Sigma)$ and all $v \in W_\tau(X)$, without requiring $\mathcal{A} \models t \approx s$.
- **Note**: Whenever $SEss(t, \Sigma) \cap SEss(s, \Sigma) = \emptyset$, every algebra $\mathcal{A}$ satisfies $\mathcal{A} \models_{\Sigma R} t \approx s$ vacuously, falsifying soundness of the literal formula (`SemModelsSigmaRVerbatim`).
- **Counterexample & semantic model formulation**:
  - `Papers.arxiv_0802_2385.theorem3_2_verbatim_counterexample` (`Papers/arxiv_0802_2385/StabilityExamples.lean`): for $\Sigma = \emptyset$, $SEss(f(x_1, x_1), \emptyset) \cap SEss(f(x_2, x_2), \emptyset) = \emptyset$, whereas the two-element left-zero band refutes $f(x_1, x_1) \approx f(x_2, x_2)$.
  - `Papers.arxiv_0802_2385.IsSigmaRModel`, `Papers.arxiv_0802_2385.SemModelsSigmaR`, `Papers.arxiv_0802_2385.SigmaRDerives.sound`, `Papers.arxiv_0802_2385.semModelsSigmaR_iff_sigmaRDerives`, and `Papers.arxiv_0802_2385.semModelsSigmaR_iff_semModels_sigmaRClosure` (`Papers/arxiv_0802_2385/StableVarieties.lean`): define semantic $\Sigma R$-models `IsSigmaRModel S M` purely via `SatisfiesEquation M` ($M \models S$ and $Id(M)$ closed under $\Sigma R_1$ relative to $S$), define $S \models_{\Sigma R} t \approx s$ as satisfaction in all `IsSigmaRModel S M`, prove Theorem 3.2 via the quotient term algebra `(sigmaRClosureCongruence hd5).Quotient`, and deduce Lemma 3.2 from Theorem 3.2, Lemma 3.1, and Birkhoff completeness.

### 8. Collapse of Semigroup Closure $\Sigma R(SG)$ (`main.tex:1139-1141`)

- **Preprint statement**: After deriving $f(f(x_1, x_1), x_2) \approx f(x_1, x_1) \in \Sigma R(SG)$, `main.tex:1139-1141` remarks that $Mod(\Sigma R(SG))$ is a subvariety of $SG$ containing $RB$.
- **Note**: Applying one further $\Sigma R_1$ step to $f(f(x_1, x_1), x_2) \approx f(x_1, x_1)$ with $r = v = f(x_1, x_1)$ and $u = w = x_1$ derives $f(x_1, x_2) \approx x_1$, and the left-right dual derivation yields $f(x_1, x_2) \approx x_2$. By transitivity, $x_1 \approx x_2 \in \Sigma R(SG)$, so $\Sigma R(SG)$ collapses to the trivial inconsistent theory of all magma equations and $Mod(\Sigma R(SG))$ contains only one-element algebras (and thus does not contain nontrivial rectangular bands).
- **Formalization**:
  - `Papers.arxiv_0802_2385.var1_eq_var2_mem_sigmaRClosure_sgAxioms`, `Papers.arxiv_0802_2385.sigmaRClosure_sgAxioms_eq_univ`, and `Papers.arxiv_0802_2385.not_rb_subvariety_sigmaRClosure_sgAxioms` (`Papers/arxiv_0802_2385/StabilityExamples.lean`).

### 9. Proposition 3.2 & Remark 3.1 (`main.tex:1270-1358`)

- **Preprint statement**: Proposition 3.2 (`main.tex:1267-1269`) states that there exists a stable variety which is not solid; its proof (`main.tex:1270-1340`) claims that $LA = Mod(\{f(f(x_1, x_2), x_1) \approx f(x_1, x_1)\})$ is stable, and Remark 3.1 (`main.tex:1352-1358`) makes the analogous claims for $RA = Mod(\{f(x_1, f(x_2, x_1)) \approx f(x_1, x_1)\})$, $L0$, and $R0$.
- **Note**: The existential statement of Proposition 3.2 is true and witnessed by both left-zero bands $L0 = Mod(\{f(x_1, x_2) \approx x_1\})$ and right-zero bands $R0 = Mod(\{f(x_1, x_2) \approx x_2\})$. However, neither $LA$ nor $RA$ is stable: in $LA$, replacing the $LA$-essential subterm $f(x_1, x_2)$ by $x_3$ in $f(f(x_1, x_2), x_1) \approx f(f(f(x_1, x_2), x_1), x_1)$ yields $f(x_3, x_1) \approx f(f(x_3, x_1), x_1)$, refuted in a 3-element $LA$-algebra (and dually for $RA$).
- **Counterexamples & verified witnesses**:
  - `Papers.arxiv_0802_2385.not_isStableVariety_laAxioms` and `Papers.arxiv_0802_2385.not_isStableVariety_raAxioms` (`Papers/arxiv_0802_2385/LeftAbsorption.lean`): 3-element algebras refuting `IsStableVariety laAxioms` and `IsStableVariety raAxioms`.
  - `Papers.arxiv_0802_2385.isStableVariety_l0Axioms`, `Papers.arxiv_0802_2385.isStableVariety_r0Axioms`, `Papers.arxiv_0802_2385.not_isSolidVariety_l0Axioms`, and `Papers.arxiv_0802_2385.proposition3_2_exists_stable_not_solid` (`Papers/arxiv_0802_2385/LeftAbsorption.lean`): prove stability of `L0` and `R0` and establish Proposition 3.2.

### 10. Theorem 4.1 (`main.tex:1409-1511`)

- **Preprint statement**: If $\Sigma$ is a set of $\Sigma$-balanced identities and there is a $\Sigma R$-deduction of $t \approx s$ from $\Sigma$, then $t \approx s$ is $\Sigma$-balanced.
- **Note**: Unrestricted $\Sigma R$-deductions fail to preserve $\Sigma$-balancedness under both $D_4$ and $\Sigma R_1$:
  1. **Rule $D_4$**: For $S = \{f(x_1, x_1) \approx x_1\}$ (`idemAxioms`), every axiom in $S$ is $S$-balanced, yet substituting $x_1 \mapsto f(x_1, x_2)$ yields $f(f(x_1, x_2), f(x_1, x_2)) \approx f(x_1, x_2)$, where $|EP_{x_1}| = 2 \neq 1$.
  2. **Rule $\Sigma R_1$ and Case `(iib)` (`main.tex:1482-1485`)**: In rectangular bands `RB`, $t = f(f(x_1, x_2), f(x_1, x_3))$ and $s = f(f(x_1, x_2), x_3)$ satisfy $RB \models t \approx s$ and are `RB`-balanced, with $r = v = f(x_1, x_2)$ `RB`-essential in both; yet replacing $r$ by $u = w = f(x_4, x_5)$ produces $t' = f(f(x_4, x_5), f(x_1, x_3))$ and $s' = f(f(x_4, x_5), x_3)$, where $|EP^{t'}_{f(x_1, x_3)}| = 1 \neq 0 = |EP^{s'}_{f(x_1, x_3)}|$. Moreover, on the one-axiom $S$-balanced unary theory $S = \{g(g(g(x_1))) \approx g(g(x_1))\}$ (`unaryStabAxioms`), a single $\Sigma R_1$ step with $r = v = g(x_1)$ and $u = w = x_2$ (and zero $D_4$ steps) derives $g(g(x_2)) \approx g(x_2)$, which fails $S$-balancedness at $q = g(g(x_2))$.
- **Counterexamples & guarded preservation**:
  - `Papers.arxiv_0802_2385.theorem4_1_d4_counterexample`, `Papers.arxiv_0802_2385.theorem4_1_case_iib_counterexample`, and `Papers.arxiv_0802_2385.theorem4_1_sigmaR1_counterexample` (`Papers/arxiv_0802_2385/SigmaBalanced.lean`).
  - `Papers.arxiv_0802_2385.IsSigmaBalanced.relabel`, `Papers.arxiv_0802_2385.IsSigmaBalanced.indComp_var_of_notMem`, `Papers.arxiv_0802_2385.IsSigmaBalanced.sigmaComp_of_semModels_root`, `Papers.arxiv_0802_2385.IsSigmaBalanced.sigmaComp_of_sigmaSubterms_empty`, `Papers.arxiv_0802_2385.IsSigmaBalanced.sigmaComp_var_of_fresh`, `Papers.arxiv_0802_2385.GuardedSigmaBalancedDerives`, `Papers.arxiv_0802_2385.GuardedSigmaBalancedDerives.isSigmaBalanced`, and `Papers.arxiv_0802_2385.guardedSigmaBalancedDerives_nonvacuous` (`Papers/arxiv_0802_2385/SigmaBalanced.lean`): formalize guarded $\Sigma R$-deductions (with fresh-variable $D_4$ and guarded $\Sigma R_1$ steps) that genuinely preserve `IsSigmaBalanced S`.

## Source & Attribution

- **Title**: *Essential variables and positions in terms*
- **Author(s)**: Slavcho Shtrakov
- **Copyright**: Copyright © 2008 Slavcho Shtrakov (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0802.2385 (`arXiv:0802.2385v1`); J. Algebra Universalis, Vol. 61, No 3-4, (2009), pp. 381-397
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, corollaries, and algebraic examples across Sections 1–4 of `arXiv:0802.2385v1` (`main.tex`) on canonical first-order terms `FirstOrder.Language.Term` and structures `FirstOrder.Language.Structure`:

- **Section 2 (Compositions, essential variables, and essential positions)**:
  - Inductive composition $t(r \leftarrow s)$ (`indComp`, Definition 2.1) and positional composition $t(p; r)$ (`replaceAt`, Definition 2.2), together with the four algebraic laws in Remark 2.1 and Example 2.1.
  - $\Sigma$-essential and $\Sigma$-fictive variables (`sigmaEssVars`, `sigmaFicVars`, Definition 2.3), antitonicity (Proposition 2.1), the replacement characterization (Theorem 2.1), and Corollaries 2.1–2.3.
  - $\Sigma$-essential and $\Sigma$-fictive positions and subterms (`sigmaEssPositions`, `sigmaFicPositions`, `sigmaEssSubterms`, `sigmaFicSubterms`, Definition 2.4), prefix closure (Theorem 2.2 and Corollary 2.4), invariance under replacement at $\Sigma$-fictive positions (Theorem 2.3 and Corollaries 2.5–2.6), and the Boolean algebra and rectangular band examples (Example 2.2).
  - $\Sigma$-composition $t^\Sigma(r \leftarrow s)$ (`sigmaComp`, Definition 2.5), Example 2.3, Proposition 2.2, and counterexamples plus sharp conditions for Corollary 2.7 `(i)` and Proposition 2.3.
- **Section 3 (Stable varieties and globally invariant congruences)**:
  - $D$-deductive closure (`IsDDeductivelyClosed`, Definition 3.1), Birkhoff completeness (`dDerives_iff_semModels`), equivalence with fully invariant congruences, and the essential/fictive rule decomposition (Proposition 3.1).
  - $\Sigma R$-deductive closure (`IsSigmaRClosed`, `sigmaRClosure`, Definition 3.2), closure properties including idempotence $\Sigma R(\Sigma R(S)) = \Sigma R(S)$ and the monotonicity counterexample (Theorem 3.1), semantic $\Sigma R$-models `IsSigmaRModel` and quotient-term-algebra completeness of $\Sigma R$-equational logic (Theorem 3.2 and Lemmas 3.1–3.2), and full invariance of $\Sigma R$-closed theories together with $D(SG) \subsetneq \Sigma R(SG)$ and the triviality collapse $\Sigma R(SG) = \mathrm{Set.univ}$ (`x₁ ≈ x₂`) for semigroups `SG` (Theorem 3.3).
  - Globally invariant congruences and stable varieties (`IsGloballyInvariant`, `IsStableVariety`, Definition 3.3), stability of rectangular bands `RB` (Example 3.1), non-solidity of `LA`, `RA`, `L0`, and `R0` (Remark 3.1), non-stability of `LA` and `RA`, and stability of `L0` and `R0` establishing Proposition 3.2 and Remark 3.1.
- **Section 4 ($\Sigma$-balanced identities)**:
  - $\Sigma$-balanced identities (`IsSigmaBalanced`, Definition 4.1), explicit rectangular-band calculations (Example 4.1), formal counterexamples to unrestricted $D_4$ and $\Sigma R_1$ preservation in Theorem 4.1, and guarded $\Sigma R$-deductions preserving `IsSigmaBalanced` (`GuardedSigmaBalancedDerives`).

The statement discrepancies and side conditions identified during formalization (in Corollary 2.3, Corollary 2.7 `(i)`, Proposition 2.3, Theorem 3.1 `(ii)`, Theorem 3.1 `(iii)`, Theorem 3.3 / Lemma 3.1 / Theorem 3.2, semantic consequence in Theorem 3.2 / Lemma 3.2, the collapse of $\Sigma R(SG)$, Proposition 3.2 / Remark 3.1, and Theorem 4.1) are documented with explicit counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_0802_2385.lean`](Papers/arxiv_0802_2385/): root export module importing all formalization components.
- [`Papers/arxiv_0802_2385/Basic.lean`](Papers/arxiv_0802_2385/Basic.lean): `varSet`, `subterms`, `depth`, `indComp` (Definition 2.1), `positions`, `subtermAt`, `replaceAt` (Definition 2.2), Remark 2.1, and Example 2.1.
- [`Papers/arxiv_0802_2385/DClosure.lean`](Papers/arxiv_0802_2385/DClosure.lean): `SemModels`, `IsDDeductivelyClosed` (Definition 3.1), `DDerives`, `dClosure`, Birkhoff completeness, and fully invariant congruences.
- [`Papers/arxiv_0802_2385/Essential.lean`](Papers/arxiv_0802_2385/Essential.lean): `essVars`, `sigmaEssVars` (Definition 2.3), Proposition 2.1, Theorem 2.1, Corollaries 2.1–2.3, `sigmaEssPositions`, `sigmaFicPositions`, `sigmaEssSubterms`, `sigmaFicSubterms` (Definition 2.4), Theorems 2.2–2.3, Corollaries 2.4–2.6, and Proposition 3.1.
- [`Papers/arxiv_0802_2385/RectangularBands.lean`](Papers/arxiv_0802_2385/RectangularBands.lean): Boolean algebra example (`main.tex:646-654`), rectangular band decision criterion `rb_semModels_iff`, and Example 2.2.
- [`Papers/arxiv_0802_2385/SigmaComposition.lean`](Papers/arxiv_0802_2385/SigmaComposition.lean): `sigmaSubterms`, `sigmaPositions`, `minSigmaPositions`, `sigmaComp` (Definition 2.5), Example 2.3, Proposition 2.2, Corollary 2.7, and Proposition 2.3.
- [`Papers/arxiv_0802_2385/StableVarieties.lean`](Papers/arxiv_0802_2385/StableVarieties.lean): `IsSigmaRClosed`, `SigmaRDerives`, `sigmaRClosure` (Definition 3.2), `IsSigmaRModel`, `SemModelsSigmaR`, Theorem 3.1 `(i)` & `(iii)`, Theorem 3.3 (`D_5` closure), Lemma 3.1, Theorem 3.2, and Lemma 3.2.
- [`Papers/arxiv_0802_2385/StabilityExamples.lean`](Papers/arxiv_0802_2385/StabilityExamples.lean): semigroup counterexamples and `ΣR(SG)` triviality (`sgAxioms`), `IsGloballyInvariant` and `IsStableVariety` (Definition 3.3), stability of `RB` (Example 3.1), and non-solidity of `LA`, `RA`, `L0`, and `R0`.
- [`Papers/arxiv_0802_2385/LeftAbsorption.lean`](Papers/arxiv_0802_2385/LeftAbsorption.lean): counterexamples showing `¬ IsStableVariety laAxioms` and `¬ IsStableVariety raAxioms`, and proofs of `IsStableVariety l0Axioms`, `IsStableVariety r0Axioms`, and Proposition 3.2.
- [`Papers/arxiv_0802_2385/SigmaBalanced.lean`](Papers/arxiv_0802_2385/SigmaBalanced.lean): `epFinset`, `IsSigmaBalanced` (Definition 4.1), Example 4.1, `D_4` and `ΣR_1` counterexamples to Theorem 4.1, and `GuardedSigmaBalancedDerives`.
