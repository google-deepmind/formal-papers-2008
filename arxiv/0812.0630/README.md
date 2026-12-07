# The Uniqueness Problem of Sequence Product on Operator Effect Algebra $\mathcal{E}(H)$

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Uniqueness Problem of Sequence Product on Operator Effect Algebra $\varepsilon (H)$*
- **Author(s)**: Liu Weihua, Wu Junde
- **Copyright**: Copyright © 2008 Liu Weihua, Wu Junde (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0812.0630 (`arXiv:0812.0630v3`); DOI: https://doi.org/10.1088/1751-8113/42/18/185206; J. Phys. A: Math. Theor. 42 (2009), 185206-185215
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and the negative resolution of Gudder's Problem 1.1 in Liu Weihua and Wu Junde's *The Uniqueness Problem of Sequence Product on Operator Effect Algebra $\mathcal{E}(H)$* (`arXiv:0812.0630v3`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **General Hilbert spaces** (`[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]`): Quantum effects $\mathcal{E}(H)$ (`QuantumEffect H`), sharp projections $\mathcal{P}(H)$ (`IsProjectionEffect`), the generalized Lüders sequential product $A \circ_L B = A^{1/2} B A^{1/2}$ (`ludersProduct`), all abstract properties of sequential products in Section 2 (Lemmas 2.1–2.6 and the real-linear self-adjoint extension in Theorem 2.7), the Borel complex-power functional calculus $A^z$ and range/kernel projections $P_0, P_1$, and Theorem 4.1 verifying axioms `(S1)–(S3)` for the twisted sequential product $A \circ B = A^{1/2} A^i B A^{-i} A^{1/2}$ (as well as the one-parameter family $A^{1/2} A^{it} B A^{-it} A^{1/2}$ of Remark 1) hold without any finite-dimensionality hypothesis.
- **Two-dimensional Hilbert spaces** (`Module.finrank ℂ H = 2`): Section 3 proves Lemma 3.1 (agreement of every sequential product with $E B E$ on sharp projections), Corollary 3.2 (agreement on scalar multiples $aE$ for $a \in [0, 1]$), and Theorem 3.2 (existence of a phase $\theta \in \mathbb{R}$ scaling off-diagonal entries by $e^{\pm i\theta}$), while Section 4 proves Corollary 4.4 giving the explicit matrix form with $\theta = \ln(a^2) - \ln(b^2)$.
- **Finite-dimensional Hilbert spaces** (`[FiniteDimensional ℂ H]`, matching the paper's $\dim(H) < \infty$ assumption): Theorems 4.2 and 4.3 establish that $A \circ B = B \circ A \iff AB = BA$ and that the twisted sequential product satisfies all five axioms `(S1)–(S5)`, refuting Gudder's Problem 1.1 on every finite-dimensional complex Hilbert space with $2 \le \dim(H)$ and concretely on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`).

## Module Structure & Source Correspondence

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_0812_0630.Defs` | Section 1 | `QuantumEffect`, `QuantumEffect.IsProjectionEffect`, `ludersProduct`, `IsSequentialProduct`, `instIsSequentialProductLuders` |
| `Papers.arxiv_0812_0630.AbstractProperties` | Section 2 (Lemmas 2.1–2.6, Theorem 2.7) | `seq_scale_right`, `comm_and_seq_eq_of_le_projection`, `comm_scale_one_projection`, `comm_projection_scale_projection`, `scale_one_seq_eq`, `scale_seq_eq_seq_scale`, `seqSelfAdjointExtend`, `seqSelfAdjointExtend_add`, `seqSelfAdjointExtend_smul` |
| `Papers.arxiv_0812_0630.TwoDimCharacterization` | Section 3 (Lemma 3.1, Corollary 3.2, Theorem 3.2) | `projection_seq_eq_mul_of_finrank_two`, `projection_seq_eq_luders_of_finrank_two`, `coe_scale_projection_seq_eq_of_finrank_two`, `scale_projection_seq_eq_luders_of_finrank_two`, `exists_phase_seq_of_finrank_two`, `exists_phase_matrix_seq_of_finrank_two` |
| `Papers.arxiv_0812_0630.BorelPower` | Section 4 (Functional calculus $f_z(A), P_0, P_1$) | `scalarPowerFun`, `complexPower`, `rangeProj`, `kerProj`, `isStarProjection_rangeProj`, `rangeProj_add_kerProj`, `adjoint_complexPower_imag`, `complexPower_imag_comp_neg` |
| `Papers.arxiv_0812_0630.TwistedSequentialProduct` | Section 4 (Theorems 4.1–4.3, Corollary 4.4, Problem 1.1, Remarks 1–2) | `parametricTwistedProduct`, `twistedLudersProduct`, `parametricTwistedProduct_add`, `one_parametricTwistedProduct`, `comm_of_parametricTwistedProduct_eq_zero`, `parametricTwistedProduct_comm_iff`, `isSequentialProduct_parametricTwistedProduct`, `instIsSequentialProductTwisted`, `twistedLudersProduct_matrix_of_finrank_two`, `twoDimTwistedProduct`, `isSequentialProduct_twoDimTwistedProduct`, `exists_twistedLudersProduct_ne_ludersProduct_of_two_le_finrank`, `twistedLudersProduct_ne_ludersProduct_finTwo`, `twistedKrausOp`, `sum_twistedKrausOp_mul_adjoint` |
| `Papers.arxiv_0812_0630` | Full paper | Re-exports all five modules above |
