# Superposition-Coded Concurrent Decode-and-Forward Relaying (`arXiv:0804.4701v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of **Chao Wang, Yijia Fan, Ioannis Krikidis, John S. Thompson, and H. Vincent Poor**, *Superposition-Coded Concurrent Decode-and-Forward Relaying* (`ISIT08_Final_Submission.tex`, `arXiv:0804.4701v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Superposition-Coded Concurrent Decode-and-Forward Relaying*
- **Author(s)**: Chao Wang, Yijia Fan, Ioannis Krikidis, John S. Thompson, H. Vincent Poor
- **Copyright**: Copyright © 2008 Chao Wang, Yijia Fan, Ioannis Krikidis, John S. Thompson, H. Vincent Poor (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0804.4701 (`arXiv:0804.4701v1`); arXiv cs.IT (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

This formalization covers all formalizable mathematical models, outage bounds, diversity-multiplexing tradeoff (DMT) theorems, protocol comparisons, asymptotic limits, and theoretical simulation-parameter identities in `arXiv:0804.4701v1`:

- **System model**: $M$ single-antenna sources, two half-duplex single-antenna relays assuming perfect source-relay decoding, and one $N$-antenna destination under slow flat block Rayleigh fading (independent $\mathcal{CN}(0, I_N)$ channel vectors) and uniform per-slot transmit power allocation over $ML + 2$ time slots carrying $L$ codewords per source.
- **Theorem 1 & Corollary 1**: The achievable per-source DMT of superposition-coded concurrent decode-and-forward (DF) relaying is
  $$d(r) = 3N\left(1 - \frac{ML + 2}{L} r\right) \qquad \left(0 \le r \le \frac{L}{ML + 2}\right),$$
  specializing at $M = 2$ to $d(r) = 3N\left(1 - \frac{2L + 2}{L} r\right)$. Both general admissible rate schedules $R(\rho)$ with $R(\rho) / \log \rho \to r$ and bounded away from zero (`msource_superposition_dmt`, `twosource_superposition_dmt`), positive logarithmic rate schedules $R(\rho) = r \log \rho$ (`*_of_pos`), and fixed positive rates at $r = 0$ (`*_zero`) are proved directly from the Rayleigh channel model via Cauchy–Binet minor bounds, parity-alternating relay block selections, and Gamma negative-moment Markov inequalities, without importing external conjectures or axioms.
- **Protocol comparisons & Section IV analyses**: Comparisons among TDMA direct transmission, space-time-coded standard DF relaying, repetition-coded concurrent DF relaying, and superposition-coded concurrent DF relaying, including exact crossover points $L / (8L - 2)$ and $L / (2L + 4)$, strict dominance for $L \ge 2$, $M \to \infty$ and $L \to \infty$ multiplexing-gain limits, frame-length monotonicity, numerical checks for Figures 3 and 4 ($N = 2, L = 15$ and $N = 2, r = 1/6$), and uncoded $2$-BPCU QAM modulation rate matching.
- **Unformalized empirical plots**: The Monte-Carlo outage and bit-error-rate curves in Figures 4 and 5 (`program121.eps`, `program01.eps`) are numerical simulation plots rather than theorem statements; all analytical diversity orders, parameter identities, and uncoded $2$-BPCU rates discussed alongside them in Section IV are formalized.

## Module Structure

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [ChannelModel.lean](Papers/arxiv_0804_4701/ChannelModel.lean) | Canonical Rayleigh fading product space `ChannelSpace M N` and `rayleighChannelMeasure`, `Gamma(N, 1)` squared channel norms `nodeNormSq`, time-slot node/power schedule (`slotNode`, `slotCoeff`), `(ML + 2)N × ML` matrix `channelMatrix`, MAC subset outage events (`subsetOutageEvent`, `macOutageEvent`, `macOutageProb`), Weinstein–Aronszajn identity, and `M = 2, L = 2, N = 2` non-vacuity witness (`witness_channelModel_nonvacuous`). Corresponds to Section II-B (Eqs. (2)–(3) and (5)–(7)) and Section III / Fig. 1(e). |
| [MatrixBounds.lean](Papers/arxiv_0804_4701/MatrixBounds.lean) | Spectral determinant identities and bounds (`pow_card_mul_det_gram_le_det_one_add_re`, `det_one_add_smul_gram_col_eq`), Cauchy–Binet minor expansion and upper/lower block-triangular Frobenius product lower bounds (`prod_blockNormSq_le_det_gram_re_of_upperTriangular`, `prod_blockNormSq_le_det_gram_re_of_lowerTriangular`), parity-alternating row-block selection `rowBlockParity` and `card_filter_rowBlockParity_ge`, and exponent-balancing inequality `pow_mul_pow_le_max_sq`. |
| [GammaTails.lean](Papers/arxiv_0804_4701/GammaTails.lean) | Small-argument Gamma lower-tail polynomial bounds (`measureReal_sum_gammaMeasure_lt_ge`), negative-moment product Markov inequality (`measureReal_le_of_prod_rpow_neg_ge`), and high-SNR asymptotic log-ratio and outage-threshold lemmas (`tendsto_neg_log_div_log_of_bounds`, `eventually_exp_le_rpow`, `eventually_rpow_le_min_outageThreshold`). |
| [MainTheorems.lean](Papers/arxiv_0804_4701/MainTheorems.lean) | Entrywise characterization of the two-source MIMO matrix (`channelMatrix_twoSource_entry`, Eq. (3)), finite-SNR and high-SNR upper and lower outage bounds (`subsetOutageProb_le`, `macOutageProb_le_eventually`, `macOutageProb_ge_eventually`), **Corollary 1** (`msource_superposition_dmt`, `msource_superposition_dmt_of_pos`, `msource_superposition_dmt_zero`), **Theorem 1** (`twosource_superposition_dmt`, `twosource_superposition_dmt_of_pos`, `twosource_superposition_dmt_zero`), and joint multi-regime non-vacuity witness (`witness_superposition_dmt_secIV`). |
| [Comparisons.lean](Papers/arxiv_0804_4701/Comparisons.lean) | DMT comparison curves (`tdmaDirectDmt`, `standardDfDmt`, `repConcurrentDfDmt`, `supConcurrentDfDmt`), maximal multiplexing gains, Section II-A multiplexing loss and crossover `repStdCrossover`, Section II-B `L = 1` equivalence, `2 ≤ L` strict dominance, crossover `repSupCrossover`, `N = 2, L = 15` benchmark values (Fig. 3), Section III `M = 1` / `M = 2` specializations and large-`ML` limits, and Section IV monotonicity, `N = 2, r = 1 / 6` outage slopes (Fig. 4), and `uncodedBpcu` 2-BPCU QAM rate matching. |
| [../arxiv-0804.4701.lean](Papers/arxiv_0804_4701/) | Top-level umbrella module re-exporting all five submodules. |

## Verification

All modules build cleanly in Lean 4 (`v4.36.0`) using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.
