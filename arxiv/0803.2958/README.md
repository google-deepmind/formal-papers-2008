# Formalization of *Generalizations of Popoviciu's inequality* (`arXiv:0803.2958v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Canonical real-analysis and linear-algebra carriers**: Convex functions use Mathlib's `ConvexOn ℝ I f` on arbitrary convex intervals `I : Set ℝ`; finite tuples use `Fin n → ℝ` with zero-sum vectors modeled as the concrete subspace `Papers.arxiv_0803_2958.zeroSum n : Submodule ℝ (Fin n → ℝ)`; majorization connects directly to `TauCeti.MajorizedBy`; integer-upper binomial coefficients $\binom{r}{k}$ use `Papers.arxiv_0803_2958.binom r k` defined via Mathlib's `Ring.choose r k.toNat` for $k \ge 0$. All paper-specific declarations are scoped inside `namespace Papers.arxiv_0803_2958`.
- **Unnecessary hypotheses omitted (strict generalizations)**: In Theorems 11, 12, 12b, 13, 14, and 14b, the nonnegativity assumptions on `a i`, `a₀` (and `b s` in Theorem 14b) and `0 < n` in Theorem 10/11 are omitted because the arguments never use them, giving strictly stronger Lean theorems that specialize immediately to the printed statements.
- **Explicit non-degeneracy hypotheses**: Theorem 14b (`Papers.arxiv_0803_2958.popoviciu_criterion_necessary`) states `I.Nontrivial` explicitly so two distinct points $u < v$ exist in $I$: when $I = \emptyset$ and $n \ge 1$, the inequality hypothesis holds vacuously for arbitrary $a, a_0, b, r$; when $I = \{c\}$ is a singleton, the inequality holds for all convex $f$ on $\{c\}$ if and only if total weights balance ($\sum_i (a_i + a_0) w_i = \sum_{s \in S} b_s \sum_v r_{s,v} w_v$), which still fails to force the per-coordinate equalities or pairwise inequalities whenever $n \ge 2$ (for instance, with $n = 2$, $w = (1, 1)$, $a = (1, 0)$, $a_0 = 0$, $S = \{0\}$, $b = (1)$, and $r_0 = (0, 1)$, both total weighted sums equal $1$ while the first coordinate fails $1 + 0 \ne 0$). Theorems 5b and 15b guard all subset/shifted denominator weights from vanishing, matching the paper's assumptions and extending to `n = 1` and out-of-range `m`.

**Paper:** Darij Grinberg, *Generalizations of Popoviciu's inequality* (`arXiv:0803.2958v1`, `main.tex`, dated 20 March 2008).

All theorem statements in the paper (Theorems 1a–17) hold as stated. One minor discrepancy occurs in the unproved proof sketch of Theorem 14b in Section 6, where the suggested unscaled test vector need not recover the pairwise inequality under unequal weights `w`. This formalization proves Theorem 14b unconditionally by rescaling the perturbation inversely by the weights.

---

### 1. Unscaled Test Vector in the Proof Sketch of Theorem 14b

- **Source location:** `arXiv:0803.2958v1`, `main.tex`, Section 6, proof sketch following Theorem 14b (lines 1790–1800).
- **Printed statement:** To deduce $a_i + a_j \ge \sum_{s \in S} b_s |r_{s,i} - r_{s,j}|$ for distinct $i, j$ from the validity of the weighted Popoviciu-type inequality on an interval $I = [-1, 1]$ for all convex $f$ and positive weights $w_1, \dots, w_n > 0$, the proof sketch suggests taking $f(x) = |x|$ and setting $x_i = 1$, $x_j = -1$, and $x_k = 0$ for $k \notin \{i, j\}$.
- **Discrepancy:** When the weights $w_i$ and $w_j$ are unequal ($w_i \ne w_j$), the weighted mean $(\sum_{v=1}^n w_v x_v) / \sum_{v=1}^n w_v = (w_i - w_j) / \sum_{v=1}^n w_v$ does not vanish, and the right-hand side terms evaluate to $b_s |r_{s,i} w_i - r_{s,j} w_j|$ rather than $b_s |r_{s,i} - r_{s,j}|$. Consequently, the single unscaled test with $f(t) = |t|$ and $x = e_i - e_j$ can hold even when $a_i + a_j < \sum_{s \in S} b_s |r_{s,i} - r_{s,j}|$.
- **Counterexample (`Papers.arxiv_0803_2958.popoviciu_criterion_unscaled_sketch_counterexample` in `Papers/arxiv_0803_2958/Criterion.lean`):** With $n = 2$, $S = \{1, 2\}$, positive weights $(w_1, w_2) = (3, 1)$, coordinate coefficients $(a_1, a_2) = (2, 0)$, scalar mean coefficient $a = 2$ (denoted `a₀ : ℝ` in Lean alongside 0-indexed `a : Fin 2 → ℝ := ![2, 0]`), weights $(b_1, b_2) = (1, 1)$, and matrix $r = \begin{pmatrix} 3 & 0 \\ 1 & 2 \end{pmatrix}$, all nonnegativity, nonzero-sum, and equality hypotheses $a_i + a = \sum_{s \in S} b_s r_{s,i}$ ($i \in \{1, 2\}$) hold, and testing $f(t) = |t|$ at $x = (1, -1)$ yields
  $$\sum_{s \in S} b_s \left|\sum_{v=1}^{2} r_{s,v} w_v x_v\right| = |9| + |1| = 10 \le 6 + 0 + 2 \cdot |2| = 10,$$
  whereas $a_1 + a_2 = 2 < 4 = |3 - 0| + |1 - 2| = \sum_{s \in S} b_s |r_{s,1} - r_{s,2}|$ (in Lean's 0-based `Fin 2` indexing, `a 0 + a 1 = 2 < 4 = ∑ s ∈ S, b s * |r s 0 - r s 1|`).
- **Repaired proof (`Papers.arxiv_0803_2958.popoviciu_criterion_necessary` in `Papers/arxiv_0803_2958/Criterion.lean`):** Rescaling the two nonzero coordinates inversely by the weights—taking $x_i = m + \delta / w_i$, $x_j = m - \delta / w_j$, and $x_k = m$ for $k \notin \{i, j\}$ with $m = (u + v)/2$ and sufficiently small $\delta = \frac{v - u}{2} \min(w_i, w_j) > 0$ inside $[u, v] \subseteq I$, together with the shifted convex test function $f(t) = |t - m|$—cancels the weighted mean ($(\sum_v w_v x_v)/(\sum_v w_v) = m$) and yields $(a_i + a_j)\delta \ge (\sum_{s \in S} b_s |r_{s,i} - r_{s,j}|)\delta$, establishing Theorem 14b in full generality on any nontrivial convex set $I \subseteq \mathbb{R}$.

## Source & Attribution

- **Title**: Generalizations of Popoviciu's inequality
- **Author**: Darij Grinberg
- **Source**: https://arxiv.org/abs/0803.2958 (`arXiv:0803.2958v1`, `main.tex`, dated 20 March 2008)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (`CC-PDDC`, https://creativecommons.org/licenses/publicdomain/)
- **Provenance & Modification Notice**: These Lean 4 modules (`Papers/arxiv-0803.2958.lean` and `Papers/arxiv-0803.2958/*.lean`) and companion documentation (`README.md`) constitute an AI-generated Lean 4 formalization derived from the public-domain preprint. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

This directory provides a complete formalization of Darij Grinberg's preprint *Generalizations of Popoviciu's inequality* (`arXiv:0803.2958v1`, `main.tex`) in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no conditional or external axioms, and all theorems proved unconditionally under the source paper's mathematical hypotheses (handling degenerate $n = 0, 1$ and $m \le 0$ / $m > n$ boundary cases explicitly as well).

One formalization note regarding the unscaled test tuple in the brief proof sketch of Theorem 14b (`main.tex`, lines 1791–1800) when weights are unequal—along with a compiling Lean counterexample showing why weight-rescaled perturbations are needed in the necessity proof—is documented in `## Formalization Notes`. Every theorem statement in the paper (Theorems 1a–17) holds as stated.

## Module Structure & Source Correspondence

All public declarations live in `namespace Papers.arxiv_0803_2958`.

| Module | Source Location (`main.tex`) | Principal Lean Declarations (under `Papers.arxiv_0803_2958`) |
|:--- |:--- |:--- |
| `Papers/arxiv_0803_2958/Interpolation.lean` | §1 Theorems 1a–1b, §2 Theorem 6 & Lemma 7, §3 Theorems 8a, 8b, 9 (lines 88–572) | `jensen_weighted`, `jensen_uniform`, `slope_le_adjacent`, `exists_abs_interpolation`, `weighted_karamata_symm`, `karamata_symm`, `majorizedBy_iff_forall_sum_abs_le`, `majorizedBy_iff_sum_abs_le_on_range`, `karamata_of_majorizedBy` |
| `Papers/arxiv_0803_2958/ZeroSumCones.lean` | §4 Theorems 10–11, §5 Theorems 12, 12b, 13 (lines 573–1505) | `zeroSum`, `posSupport`, `negSupport`, `exists_nonneg_sum_basis_sub_of_mem_zeroSum`, `nonneg_zeroSum_abs_linear_iff`, `nonneg_abs_sum_sub_linear_pred_iff`, `nonneg_abs_sum_add_abs_total_iff`, `sum_abs_weighted_nonneg` |
| `Papers/arxiv_0803_2958/Criterion.lean` | §6 Theorems 14 & 14b (lines 1506–1801) | `popoviciu_criterion`, `popoviciu_criterion_necessary`, `popoviciu_criterion_unscaled_sketch_counterexample` |
| `Papers/arxiv_0803_2958/Popoviciu.lean` | §1 Theorems 2a–5b, §7 Proof of Theorem 5b (lines 134–245, 1802–2030) | `binom`, `binom_add_one`, `popoviciu_generalized_weighted`, `popoviciu_generalized`, `popoviciu_cirtoaje_two`, `popoviciu_cirtoaje_pred`, `popoviciu_weighted_three`, `popoviciu_three` |
| `Papers/arxiv_0803_2958/CyclicInequalities.lean` | Abstract & §8 Theorems 15a–17 (lines 49–55, 2032–2365) | `cyclicShift`, `cyclicShiftEquiv`, `popoviciu_cyclic_weighted`, `popoviciu_cyclic`, `cirtoaje_off_diag_sum`, `rozenberg_four_pow_ineq` |
| `Papers/arxiv-0803.2958.lean` | Umbrella module re-exporting all five submodules | Re-exports all modules above |
