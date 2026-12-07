# `arxiv-0806.2940`: Construction of a Lattice on the Completion Space of an Algebra and an Isomorphism to Its Carathéodory Extension

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Jun Tanaka and Peter F. McLoughlin (printed as Peter F. Mcloughlin in `main.tex`), *Construction of A Lattice on the completion space of an algebra and an isomorphism to its Caratheodory Extension*, [arXiv:0806.2940](https://arxiv.org/abs/0806.2940) (`arXiv:0806.2940`, 2008).

## Source & Attribution

- **Title**: Construction of A Lattice on the completion space of an algebra and an isomorphism to its Caratheodory Extension
- **Authors**: Jun Tanaka, Peter F. McLoughlin (printed as Peter F. Mcloughlin in `main.tex`)
- **Copyright**: Copyright © 2008 Jun Tanaka and Peter F. McLoughlin
- **Source**: [arXiv:0806.2940v2](https://arxiv.org/abs/0806.2940) (`arXiv:0806.2940`, submitted 2008-06-18, metadata updated 2009-07-06; `main.tex` date: August 10, 2008)
- **License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0), [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legalcode: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Warranty Disclaimer**: Provided "AS IS" without warranties or representations of any kind (see CC BY 3.0, Sections 5–6).
- **Modifications / Adaptation Notice**: The Lean 4 formalization files (`Papers/arxiv_0806_2940.lean`, `Papers/arxiv_0806_2940/CompletionSpace.lean`, `Papers/arxiv_0806_2940/Isomorphism.lean`) and `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original authors or the licensor is implied.

## Formalization Notes

Reference: Jun Tanaka and Peter F. McLoughlin, *Construction of A Lattice on the completion space of an algebra and an isomorphism to its Caratheodory Extension*, [arXiv:0806.2940](https://arxiv.org/abs/0806.2940).

### Note 1: Overlapping-Sets Tail Bound in Lemma 4.12

1. **Location**: `arXiv:0806.2940` (`main.tex`), Section 4, Lemma 4.12 (following Remark 4.11), TeX lines 415–422.
   The printed display (line 420) bounds the symmetric difference by:
   $$\mu^*\!\left(\bigcup_{i=1}^{\infty} S_i \triangle \bigcup_{i=1}^{N_L} B^i_{K_L}\right) \le \mu^*\!\left(\bigcup_{i=N_L+1}^{\infty} S_i\right) + \mu^*\!\left(\bigcup_{i=1}^{N_L} S_i \triangle \bigcup_{i=1}^{N_L} B^i_{K_L}\right) < \frac{1}{L}.$$

2. **Note**:
   When the limit sets $S_i$ are pairwise overlapping with positive measure, the unsubtracted tail $\mu^*\!\left(\bigcup_{i=N_L+1}^{\infty} S_i\right)$ need not tend to $0$ as $N_L \to \infty$, so the middle expression cannot in general be made strictly less than $1/L$ (even though the outer-measure convergence of $\bigcup_{i=1}^{N_L} B^i_{K_L}$ to $\bigcup_{i=1}^{\infty} S_i$ holds). For example, take Lebesgue measure restricted to $[0, 1] \subseteq \mathbb{R}$ on the Borel set algebra $\Omega$, with constant sets $S_i = [0, 1]$ and constant sequences $B^i_n = [0, 1]$ for all $i, n$. Then $\mu^*(S_i \triangle B^i_n) = 0$ and $\bigcup_{i=1}^{\infty} S_i = [0, 1]$, yet for every $N_L, K_L, L$ one has
   $$\mu^*\!\left(\bigcup_{i=N_L+1}^{\infty} S_i\right) + \mu^*\!\left(\bigcup_{i=1}^{N_L} S_i \triangle \bigcup_{i=1}^{N_L} B^i_{K_L}\right) = 1 + 0 = 1 \not< \frac{1}{L}.$$

3. **Lean counterexample**:
   - `Papers.arxiv_0806_2940.erratum_le1_tail_counterexample_real` in `Papers/arxiv_0806_2940/CompletionSpace.lean`, verified on Lebesgue measure restricted to $[0, 1] \subseteq \mathbb{R}$ with $S_i = B^i_n = [0, 1]$, proving that the literal displayed bound fails for all $N, K : \mathbb{N} \to \mathbb{N}$ and all $L : \mathbb{N}$ (using `(L : ℝ) + 1` in `0`-indexed Lean conventions).

4. **Formalized statement**:
   - `Papers.arxiv_0806_2940.existsUnique_countableJoin_approx` in `Papers/arxiv_0806_2940/CompletionSpace.lean` (built on `MeasureTheory.PremeasureCompletion.exists_cauchySeq_iSup_approx`) replaces the unsubtracted tail union $\bigcup_{i=N_L+1}^{\infty} S_i$ by the set-difference tail
     $$\left(\bigcup_{i=1}^{\infty} S_i\right) \setminus \left(\bigcup_{i=1}^{N_L} S_i\right),$$
     whose outer measure tends to $0$ by continuity from below on the Carathéodory extension ($\mu^*(\bigcup_{i=1}^\infty S_i) < \infty$). With this sharp tail, the sum bound `< 1 / ((L : ℝ) + 1)`, Cauchy property of $(Y_L)$, and uniqueness of the countable join $\bigvee_{i=0}^\infty E_i$ hold for arbitrary overlapping sequences $(E_i)$.

---

### Editorial / Notational Clarifications

- **Duplicate source labels (`le:1` and `le:4`)**: In `main.tex`, the LaTeX label key `le:1` is assigned to both Lemma 3.3 (Section 3, line 237) and Lemma 4.12 (Section 4, line 415), and the label key `le:4` is assigned to both Lemma 4.4 (line 310, well-definedness of $\vee$) and Lemma 4.6 (line 345, well-definedness of $\wedge$). Each lemma is formalized distinctly: `Papers.arxiv_0806_2940.cauchySeq_measureReal_of_isMuCauchySeq` (Lemma 3.3), `Papers.arxiv_0806_2940.existsUnique_countableJoin_approx` (Lemma 4.12), `Papers.arxiv_0806_2940.elementOfSeq_sup_congr` (Lemma 4.4), and `Papers.arxiv_0806_2940.elementOfSeq_inf_congr` (Lemma 4.6).
- **Quotient convention in the proof of Theorem 5.4 (line 607)**: The proof of Theorem 5.4 writes *"Since $\widetilde{\mathbf{S}}$ is a complete Heyting algebra of countable type, the proof follows from Theorem 5.3."* Because Theorem 5.3 is an isomorphism between $\overline{\Omega}$ and the quotient $\widetilde{\mathbf{S}}/{\sim}$, the intermediate complete Heyting algebra of countable type is the quotient $\widetilde{\mathbf{S}}/{\sim}$ (`Papers.arxiv_0806_2940.cauchyClosureQuotient_isCountableTypeCompleteHeytingAlgebra`), matching `Papers.arxiv_0806_2940.limitPointQuotientF_isSigmaAlgebraLatticeIso`.
- **Finite-union index note in Lemma 4.12 (`existsUnique_countableJoin_approx`)**: When $N_L = 0$ in `0`-indexed Lean conventions, the proof of Lemma 4.12 requires $N_L \ge 1$ (and $N_L > n$); in `Papers.arxiv_0806_2940.existsUnique_countableJoin_approx`, the choice satisfies `∀ L, L + 1 ≤ N L`, ensuring nonemptiness of `Finset.range (N L)` as well as eventual domination of every `n`.

## Overview & Scope

Every formalizable definition, lemma, theorem, and remark in compiled `main.tex` (Sections 1–6, lines 61–613, ending strictly before `\end{document}` at line 700) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms:

- **Fréchet–Nikodym metric completion of finite set-algebra contents**: `MeasureTheory.PremeasureCompletion` realizes the Hausdorff metric completion $(\bar{d}, \overline{\Omega})$ of a finite content $m : \Omega \to [0, \infty]$ on a set algebra `IsSetAlgebra Ω` under $d(A, B) = m(A \triangle B).\mathrm{toReal}$, carrying lifted Boolean operations, the valuations `Papers.arxiv_0806_2940.barMu` and `Papers.arxiv_0806_2940.barMuReal`, and under countable additivity a `CompleteBooleanAlgebra` (`Order.Frame`) structure and isometric order/lattice isomorphism onto both the Cauchy-approximation quotient `m.CauchyClosureQuotient hΩ` ($\widetilde{\mathbf{S}}/{\sim}$) and the Carathéodory measure algebra `MeasureAlgebra (m.caratheodoryMeasure hΩ hmσ)`.
- **Explicit diagonal countable joins and complete Heyting algebra structure**: Sections 1–5 construct $\bigvee_{i=0}^\infty E_i$ via explicit diagonal Cauchy approximations $Y_L = \bigcup_{i < N_L} B^i_{K_L}$, establish countable additivity of $\bar{\mu}$, prove well-definedness and isometric isomorphism of $F_{\sim} : \overline{\Omega} \to \widetilde{\mathbf{S}}/{\sim}$ (Theorem 5.2), prove preservation of binary joins, countable joins, meets, and complements (Theorem 5.3), and show $(\overline{\Omega}, \wedge, \vee)$ is a complete Heyting algebra of countable type (Theorem 5.4).
- **$\sigma$-finite reduction and joint non-vacuity**: Section 6 connects the completion isomorphism to the Carathéodory measure algebra (`Papers.arxiv_0806_2940.completion_isomorphism_caratheodory_conclusion`) and formalizes the $\sigma$-finite reduction (`Papers.arxiv_0806_2940.IsSigmaFinitePremeasure`, `Papers.arxiv_0806_2940.mem_cauchyClosure_iff_forall_restrictSetContent`) via finite restrictions $m_k(A) = m(A \cap X_k)$. Non-vacuity is verified jointly on Lebesgue measure restricted to $[0, 1] \subseteq \mathbb{R}$ and on counting measure on $\mathbb{N}$.

To build the paper formalization:

```bash
lake build
```

## Section-to-Module Mapping

| Source Location (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_0806_2940`) | Module |
|---|---|---|
| Section 1, Definition 1.1 (L120–124) | `barMu`, `barMuReal`, `barMu_eq_barDist_bot_and_tendsto`, `barMuReal_eq_dist_bot_and_tendsto` | `CompletionSpace` |
| Section 1, Definition 1.2 (L130–134) | `IsMuCauchySeq`, `isMuCauchySeq_iff`, `isMuCauchySeq_iff_cauchySeq` | `CompletionSpace` |
| Section 1, Definition 1.3 (L137–140) | `AeEqByOuterMeasure`, `aeEqByOuterMeasure_equivalence` | `CompletionSpace` |
| Section 1, $(\widetilde{\mu}, \widetilde{\mathbf{S}})$ (L144–146) | `cauchyClosure_isSigmaAlgebra`, `mem_cauchyClosure_iff_caratheodoryMeasurable`, `tildeMu`, `tildeMu_eq_tendsto_of_mem`, `tildeMu_isCountablyAdditive`, `tildeMuQuot`, `tildeMuQuot_mk` | `Isomorphism` |
| Section 2, Definition 2.1 (L155–169) | `limitPointF`, `limitPointF_mem_cauchyClosure`, `tendsto_outerMeasure_limitPointF`, `aeEqByOuterMeasure_limitPointF_of_tendsto` | `CompletionSpace` |
| Section 2, Definition 2.2 (L173–186) | `IsSigmaAlgebraLatticeIso` | `CompletionSpace` |
| Section 3, lattice complement & Definitions 3.1–3.2 (L195–227) | `IsLatticeComplement`, `IsLatticeSigmaAlgebra`, `IsCompleteHeytingAlgebra`, `IsCountableTypeCompleteHeytingAlgebra` | `CompletionSpace` |
| Section 3, Lemma 3.3 (L237–248) | `abs_measureReal_sub_le_measureReal_symmDiff_of_mem`, `cauchySeq_measureReal_of_isMuCauchySeq` | `CompletionSpace` |
| Section 3, Lemmas 3.4–3.5 (L253–280) | `outerMeasure_union_symmDiff_union_le`, `isMuCauchySeq_union_and_compl` | `CompletionSpace` |
| Section 4, Definitions 4.1–4.2 & Remark 4.3 (L290–307) | `elementOfSeq`, `elementOfSet`, `elementOfSeq_sup`, `elementOfSeq_inf`, `elementOfSeq_compl`, `inf_eq_bot_iff_barMu_eq_zero`, `le_iff_barMu_inf_compl_eq_zero`, `le_iff_inf_eq_left` | `CompletionSpace` |
| Section 4, Lemmas 4.4–4.7 (L310–364) | `elementOfSeq_sup_congr`, `elementOfSeq_compl_congr`, `elementOfSeq_inf_congr`, `isLatticeComplement_premeasureCompletion` | `CompletionSpace` |
| Section 4, Lemmas 4.8–4.9, Theorem 4.10 & Remark 4.11 (L368–412) | `barMu_sup_le`, `barMu_sup_of_disjoint`, `completion_booleanAlgebra_and_finitelyAdditive`, `barDist_eq_barMu_symmDiff`, `dist_eq_barMuReal_symmDiff` | `CompletionSpace` |
| Section 4, Lemma 4.12 (repaired) & Definition 4.14 (L415–457, 487–488) | `countableJoin`, `existsUnique_countableJoin_approx`, `erratum_le1_tail_counterexample_real` | `CompletionSpace` |
| Section 4, Lemma 4.13 & Theorem 4.15 (L460–497) | `barMu_countableJoin_of_pairwise_disjoint`, `barMu_countableJoin_eq_tsum`, `completion_isLatticeSigmaAlgebra_and_countablyAdditive` | `CompletionSpace` |
| Section 5, Lemma 5.1 (L508–525) | `aeEqByOuterMeasure_of_eq_elementOfSeq`, `limitPointQuotientF`, `limitPointQuotientF_eq_orderIsoCauchyClosureQuotient` | `Isomorphism` |
| Section 5, Theorem 5.2 (L532–553) | `surjective_limitPointQuotientF`, `tendsto_measureReal_symmDiff_eq_outerMeasure`, `dist_limitPointQuotientF`, `limitPointQuotientF_isometry`, `injective_limitPointQuotientF`, `bijective_limitPointQuotientF`, `limitPointIsometryEquiv` | `Isomorphism` |
| Section 5, Theorem 5.3 (L561–599) | `limitPointF_sup_aeEq`, `limitPointF_compl_aeEq`, `limitPointF_inf_aeEq`, `limitPointF_countableJoin_aeEq`, `limitPointQuotientF_isSigmaAlgebraLatticeIso`, `limitPointOrderIso` | `Isomorphism` |
| Section 5, Theorem 5.4 (L602–608) | `isCountableTypeCompleteHeytingAlgebra_of_isSigmaAlgebraLatticeIso`, `cauchyClosureQuotient_isCompleteHeytingAlgebra`, `completion_isCompleteHeytingAlgebra`, `completion_isCountableTypeCompleteHeytingAlgebra` | `Isomorphism` |
| Section 6, Conclusion & $\sigma$-finite reduction (L611–613) | `toCaratheodoryMeasureAlgebra`, `completion_isomorphism_caratheodory_conclusion`, `IsSigmaFinitePremeasure`, `restrictSetContent`, `iSup_outerMeasure_restrictSetContent_eq`, `isCaratheodory_iff_forall_restrictSetContent`, `mem_cauchyClosure_iff_forall_restrictSetContent` | `Isomorphism` |
| Non-vacuity witnesses | `exists_arxiv_0806_2940_witness_real_lebesgue`, `exists_arxiv_0806_2940_witness_sigma_finite_nat` | `Isomorphism` |
