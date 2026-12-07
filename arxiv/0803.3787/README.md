# Formalization of *New Proof of the Equation $\sum_{k=1}^\infty \frac{\mu(k)}{k} = 0$* (`arXiv:0803.3787v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Edmund Landau's 1899 Berlin doctoral dissertation (*Neuer Beweis der Gleichung $\sum \mu(k)/k = 0$*, Friedrich-Wilhelms University in Berlin, 15 July 1899), translated into English by Michael J. Coons (`arXiv:0803.3787v2`).

## Formalization Notes

Source formalized: Edmund Landau (1899), *New Proof of the Equation $\sum_{k=1}^\infty \frac{\mu(k)}{k}=0.$*, translated into English by Michael J. Coons, `arXiv:0803.3787v2`.

### 1. Section 3 (`main.tex` line 237, `arXiv:0803.3787v2`): Exponential Threshold Denominator $\frac{1}{2}\delta$ vs. $\frac{1}{3}\delta$

- **Source location**: `main.tex`, line 237 (`arXiv:0803.3787v2`, Section 3, between Equations (19) and (20)).
- **Printed statement**: After establishing $|h(x)| \le 3G - 2 + \frac{2}{3}\delta + \frac{2}{3}\delta \log x$, the text writes:
  > *"thus for all $x \ge e^{\frac{3G - 2 + \frac{2}{3}\delta}{\frac{1}{2}\delta}}$, we have $3G - 2 + \frac{2}{3}\delta \le \frac{1}{3}\delta \log x$, so that $|h(x)| \le \frac{1}{3}\delta \log x + \frac{2}{3}\delta \log x = \delta \log x$."*
- **Mathematical note**: Taking logarithms of $x \ge e^{(3G - 2 + \frac{2}{3}\delta)/(\frac{1}{2}\delta)}$ yields $3G - 2 + \frac{2}{3}\delta \le \frac{1}{2}\delta \log x$ rather than $\frac{1}{3}\delta \log x$; the denominator $\frac{1}{2}\delta$ is a typographical slip for $\frac{1}{3}\delta$. Because $3G - 2 + \frac{2}{3}\delta > 0$ for all $G \ge 1$ and $\delta > 0$, equality at $x = e^{(3G - 2 + \frac{2}{3}\delta)/(\frac{1}{2}\delta)}$ always violates $3G - 2 + \frac{2}{3}\delta \le \frac{1}{3}\delta \log x$.
- **Counterexample in Lean**: `Papers.arxiv_0803_3787.not_linear_term_le_one_third_mul_log_at_half_threshold` in `Papers/arxiv_0803_3787/ChebyshevEstimate.lean` exhibits $\delta = 3 > 0$, $G = 1 \ge 1$ (satisfying Equation (14), $|\varepsilon(\nu)| \le 1 = \delta / 3$ for all $\nu \ge G$), and $x = e^2 > 1$, for which $x = e^{(3G - 2 + \frac{2}{3}\delta)/(\frac{1}{2}\delta)}$ holds while $3G - 2 + \frac{2}{3}\delta = 3 > 2 = \frac{1}{3}\delta \log x$.
- **Amended statement in Lean**: Replacing $\frac{1}{2}\delta$ with $\frac{1}{3}\delta$, i.e. $x \ge e^{(3G - 2 + \frac{2}{3}\delta)/(\frac{1}{3}\delta)}$, yields $3G - 2 + \frac{2}{3}\delta \le \frac{1}{3}\delta \log x$, $|h(x)| \le \delta \log x$, Equation (20) $|h(x) / \log x| \le \delta$, and the Section 3 limit $\lim_{x \to \infty} h(x) / \log x = 0$ without affecting any downstream result; see `Papers.arxiv_0803_3787.linear_term_le_one_third_mul_log_of_exp_le`, `Papers.arxiv_0803_3787.abs_primeMoebiusSum_le_mul_log`, `Papers.arxiv_0803_3787.abs_primeMoebiusSum_div_log_le`, and `Papers.arxiv_0803_3787.tendsto_primeMoebiusSum_div_log` in `Papers/arxiv_0803_3787/ChebyshevEstimate.lean`.

## Source & Attribution

- **Title**: *New Proof of the Equation $\sum_{k=1}^\infty \frac{\mu(k)}{k}=0.$*
- **Author(s)**: Edmund Landau (English translation by Michael J. Coons)
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification (`Translation © M. J. Coons 2007.`).
- **Source**: https://arxiv.org/abs/0803.3787 (`arXiv:0803.3787v2`); arXiv `math.HO` (2008)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

All mathematical definitions, identities, quantitative inequalities, and asymptotic limits across the Introduction and Sections 1–4 of `arXiv:0803.3787v2` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external axioms:

- **External input proved from foundational libraries**: Landau's proof takes as its single analytic input the Prime Number Theorem of Hadamard (1896) and de la Vallée Poussin (1896) in Chebyshev form, $\lim_{x \to \infty} \vartheta(x) / x = 1$. In this formalization, `Papers.arxiv_0803_3787.tendsto_theta_div_atTop` is proved unconditionally under standard Lean axioms from `ArithmeticFunction.theta_isEquivalent_id` (which specializes the Prime Ideal Theorem over $\mathbb{Q}$).
- **Ordered partial sums vs. unconditional summability**: Following Landau's explicit definition (`main.tex` line 148), $\sum_{k=1}^\infty \frac{\mu(k)}{k} = 0$ is formalized via convergence of ordered partial sums $\lim_{x \to \infty} \sum_{k=1}^{\lfloor x \rfloor} \frac{\mu(k)}{k} = 0$ (`tendsto_moebiusRecipSum_atTop`, `tendsto_sum_Icc_floor_moebius_div_atTop`) and $\lim_{N \to \infty} \sum_{k=1}^N \frac{\mu(k)}{k} = 0$ (`tendsto_sum_Icc_moebius_div_atTop`, `tendsto_sum_range_moebius_div_atTop`). In addition, `not_summable_moebius_div` proves that $k \mapsto \mu(k) / k$ is not unconditionally (absolutely) summable in $\mathbb{R}$, confirming that the series converges conditionally rather than absolutely.
- **Historical disputation theses**: The unnumbered `Theses` appendix (`main.tex` lines 253–265) records five non-mathematical philosophical disputation theses attached to Landau's 1899 Berlin doctoral defense and contains no formal mathematical propositions.
- **Typographical note**: One typographical denominator slip in `main.tex` line 237 ($\frac{1}{2}\delta$ in place of $\frac{1}{3}\delta$ in an intermediate exponential threshold) is documented with a counterexample and amended inequality in `## Formalization Notes` and `ChebyshevEstimate.lean`.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_0803_3787` and are re-exported by `Papers/arxiv_0803_3787.lean`:

| Paper Section (`main.tex`) | Lean Module | Key Results |
|:--- |:--- |:--- |
| Introduction & Section 1 (lines 141–175, Eqs. (1)–(6)) + Eq. (8) def | `Papers/arxiv_0803_3787/MoebiusSums.lean` | Three-clause characterization of $\mu(k)$ (`moebius_spec`); Prime Number Theorem $\lim_{x \to \infty} \vartheta(x)/x = 1$ (`tendsto_theta_div_atTop`); definitions of $g(x)$ (`moebiusRecipSum`), $f(x)$ (`moebiusLogRecipSum`), and $h(x)$ (`primeMoebiusSum`); Gram's identity $\sum_{\nu=1}^{\lfloor x \rfloor} \frac{1}{\nu} g(x/\nu) = 1$ (`sum_inv_mul_moebiusRecipSum_div`); uniform bound $\lvert g(x) \rvert \le 1$ (`abs_moebiusRecipSum_le_one`); von Mangoldt's bound $\lvert \log x \cdot g(x) - f(x) \rvert \le 3 + \gamma$ (`abs_log_mul_moebiusRecipSum_sub_le`); equivalence $g(x) \to 0 \iff f(x)/\log x \to 0$ (`tendsto_moebiusRecipSum_nhds_zero_iff`). |
| Section 2 (lines 176–191, Eqs. (7)–(8)) | `Papers/arxiv_0803_3787/PrimePowerDecomposition.lean` | Prime-power coefficient $F(p, x)$ (`primeLogCoeff`, `primeLogCoeff_eq_neg_sum_Icc`); prime decomposition $f(x) = \sum_{p \le x} F(p, x) \log p$ (`moebiusLogRecipSum_eq_sum_primesLE_primeLogCoeff`); decomposition $f(x) = -h(x) - R(x)$ (`moebiusLogRecipSum_eq_neg_primeMoebiusSum_sub`); higher-prime-power bound $\lvert R(x) \rvert < 2 \sum_{\nu=1}^\infty (\log \nu)/\nu^2$ (`abs_primeHigherPowerMoebiusSum_lt_two_mul_tsum`); reduction to $h(x)/\log x \to 0$ (`tendsto_moebiusRecipSum_iff_primeMoebiusSum_div_log`). |
| Section 3 (lines 192–240, Eqs. (9)–(20)) | `Papers/arxiv_0803_3787/ChebyshevEstimate.lean` | First-difference representation of $h(x)$ (`primeMoebiusSum_eq_sum_theta_diff`); Chebyshev error $\varepsilon(x)$ (`chebyshevRelError`) with Mertens bound $\vartheta(x) < 2x$ (`theta_lt_two_mul`), $\lvert \varepsilon(x) \rvert \le 1$ (`abs_chebyshevRelError_le_one`), and $\varepsilon(x) \to 0$ (`tendsto_chebyshevRelError_atTop`); Abel summation identity for $h(x) - 1$ (`primeMoebiusSum_sub_one_eq_abel`); telescoping variation and harmonic bounds; quantitative estimate $\lvert h(x)/\log x \rvert \le \delta$ (`abs_primeMoebiusSum_div_log_le`) and $\lim_{x \to \infty} h(x)/\log x = 0$ (`tendsto_primeMoebiusSum_div_log`). |
| Section 3 Conclusion & Section 4 (lines 62, 148, 239–246) | `Papers/arxiv_0803_3787/MertensAsymptotic.lean` | $\lim_{x \to \infty} f(x)/\log x = 0$ (`tendsto_moebiusLogRecipSum_div_log`); real-cutoff and integer partial-sum forms of $\sum_{k=1}^\infty \mu(k)/k = 0$ (`tendsto_moebiusRecipSum_atTop`, `tendsto_sum_Icc_moebius_div_atTop`, `tendsto_sum_range_moebius_div_atTop`) and non-absolute convergence (`not_summable_moebius_div`); Mertens function $M(x) = \sum_{k=1}^{\lfloor x \rfloor} \mu(k)$ (`mertensSum`), Abel summation identity $M(x) = -\sum_{k=1}^{\lfloor x \rfloor - 1} g(k) + g(x)\lfloor x \rfloor$ (`mertensSum_eq_neg_sum_add_mul_floor`), threshold bound (`abs_mertensSum_div_le_of_threshold`), and $\lim_{x \to \infty} M(x)/x = 0$ (`tendsto_mertensSum_div_atTop`, `tendsto_mertensSum_natCast_div_atTop`). |
