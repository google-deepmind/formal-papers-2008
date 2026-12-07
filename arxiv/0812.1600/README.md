# $K$-Trivials are $\mathrm{NCR}$ (`arXiv:0812.1600v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source audited: `main.tex` (`arXiv:0812.1600v1`, submitted
2008-12-08).

### 1. Strict Inflationariness in the Convergence Modulus (`main.tex`, lines 186–202, Theorem 1.7)

- **Source statement**: For a $\Delta^0_2$ sequence $X(n) = \lim_{t \to \infty} X_t(n)$ with
  computable approximation $X_t(n)$, lines 186–190 define $g_X(n)$ literally as the least $s$
  such that $X_t(m) = X(m)$ for all $t \ge s$ and all $m \le n$, and set $f_X(0) = g_X(0)$,
  $f_X(n + 1) = g_X(f_X(n))$. Theorem 1.7 (Reimann and Slaman, lines 198–202) then
  states that if $X$ is $1$-random relative to a representation $m$ of a continuous probability
  measure $\mu$, the granularity function $s_m$ is eventually bounded by $f_X$.
- **Note**: Under the literal unshifted definition of $g_X$, $g_X$ can possess fixed points
  ($g_X(k) = k$); in particular, whenever a computable approximation satisfies $X_t(0) = X(0)$
  for all $t$, one obtains $g_X(0) = 0$ and hence $f_X(n) = 0$ for all $n$. By contrast, for
  every continuous probability measure $\mu$ and every representation $m$ of $\mu$, the empty
  cylinder $[\emptyset] = 2^\omega$ has measure $1 \ge 2^{-n}$, forcing $s_m(n) \ge 1$ for all
  $n$ (`Papers.arxiv_0812_1600.one_le_granularity`), so $s_m(n) \le f_X(n)$ fails everywhere.
- **Counterexample**: Formalized on canonical carriers (`fairCoinRepresentation`,
  `Computability.fairCoinMeasure`, `rawConvergenceModulus`, `rawIteratedModulus`, `granularity`) in
  `Papers.arxiv_0812_1600.exists_delta02_oneRandom_not_eventually_le_rawIteratedModulus`
  (`Papers/arxiv_0812_1600/Granularity.lean`): taking $X$ to be the leftmost infinite path of the
  closed $\Pi^0_1$ class $(\mathrm{universalMLTest}(1))^c$ (which is $\Delta^0_2$ and Martin-Löf
  random, hence $1$-random relative to `fairCoinRepresentation`) and setting $X_t(0) := X(0)$
  with $X_t(k)$ the computable stage approximation to $X(k)$ for $k \ge 1$ produces a valid
  computable approximation with $\mathrm{rawIteratedModulus}(n) = 0$ for every $n$ and
  $\mathrm{granularity}(n) \ge 1$ for every $n$.
- **Formalization**: Requiring $g_X(n)$ to be strictly inflationary—defining $g_X(n)$ as the least
  $s > n$ such that $X_t(m) = X(m)$ for all $t \ge s$ and $m \le n$ (`convergenceModulus`,
  equivalently $\max(\mathrm{rawConvergenceModulus}(n), n + 1)$)—makes the iterated modulus
  `iteratedModulus` strictly increasing with $n < f_X(n)$. Under this amended definition,
  Theorem 1.7 holds unconditionally (`granularity_eventually_le_iteratedModulus` and
  `pureGranularity_eventually_le_iteratedModulus`).

## Source & Attribution

- **Title**: *K-trivials are NCR*
- **Author(s)**: Antonio Montalban, Theodore A. Slaman
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0812.1600 (`arXiv:0812.1600v1`, submitted 2008-12-08); arXiv math.LO (2008)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all compiled definitions, constructions, intermediate lemmas, and
theorems in `main.tex` (`arXiv:0812.1600v1`) inside `namespace Papers.arxiv_0812_1600`, built on
`Mathlib`, `TauCeti`, and paper-independent foundational modules in `PaperLib`
(`PaperLib.Computability.AlgorithmicRandomness.{OracleTest,KTrivial,KTrivialLowness}`). The
development covers cylinder sets, measure representations, oracle-r.e. tests, relativized
$1$-randomness, Solovay's equivalence, and `IsNCR1` (`Defs.lean`); granularity and Reimann–Slaman's
Theorem 1.7 together with the unshifted-modulus counterexample and doubly monotone c.e.
oracle approximation (`Granularity.lean`); the priority-confirmation machine and measure bounds
(`ConfirmationMachine.lean`); Nies's c.e. $K$-trivial covering theorem (Theorem 1.9) and
Barmpalias's proof of Theorem 1.10 from the Kjos-Hanssen–Nies characterization of
$K$-triviality (`OracleCovering.lean`); and the priority-confirmation plus Kleene recursion theorem
construction for Theorem 2.1 (`isNCR1_of_isKTrivial`, `MainTheorem.lean`).

## Module Map

| Module | Contents | Source Correspondence (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_0812_1600/Defs.lean` | Notation 1.1, Defs. 1.2–1.6, Solovay equivalence, computable $\in \mathrm{NCR}_1$ | Section 1.1 (`lines 88–156`) |
| `Papers/arxiv_0812_1600/Granularity.lean` | Granularity $s_m$, moduli $g_X, f_X$, Theorem 1.7, counterexample, $f(n,s)$ | Section 1.1 & 2 (`lines 184–207, 300–315`) |
| `Papers/arxiv_0812_1600/OracleCovering.lean` | Definition 1.8, Theorem 1.9, Barmpalias's proof of Theorem 1.10 | Section 1.2 (`lines 211–281`) |
| `Papers/arxiv_0812_1600/ConfirmationMachine.lean` | Clopen picker, priority state machine, oracle bound, $\lambda(V)$ budget | Section 2 (`lines 317–418`) |
| `Papers/arxiv_0812_1600/MainTheorem.lean` | Recursion-theorem threshold, compactness confirmation, Theorem 2.1 | Section 2 (`lines 290–418`) |

Supporting paper-independent `PaperLib` modules:
- `PaperLib/Computability/AlgorithmicRandomness/OracleTest.lean`: oracle-c.e. open sets,
  families, relativized Martin-Löf tests, and `Computability.universalOracleMLTest`.
- `PaperLib/Computability/AlgorithmicRandomness/KTrivial.lean`: `Computability.IsKTrivial`,
  `Computability.IsLowForMartinLofRandom`, and unconditional properties.
- `PaperLib/Computability/AlgorithmicRandomness/KTrivialLowness.lean`: base cases, sharpness
  counterexamples, and the published Nies / Kjos-Hanssen theorems (derived from the single
  consolidated megatheorem pillar `PaperLib.Computability.nies_ce_isLowForMartinLofRandom_cover`).

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --root Papers`
