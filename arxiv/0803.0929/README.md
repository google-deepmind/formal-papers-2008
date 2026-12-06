# Formalization of `arXiv:0803.0929v4` — *Graph Sparsification by Effective Resistances*

Standalone Lean 4 formalization of the mathematical core of Daniel A. Spielman and Nikhil
Srivastava's *Graph Sparsification by Effective Resistances* (`arXiv:0803.0929v4`). It covers
the following:

- Sampling `q = O(n log n / ε²)` edges with probabilities proportional to `w_e R_e` gives, with
  constant probability, a spectral sparsifier: `(1 - ε) xᵀ L x ≤ xᵀ L̃ x ≤ (1 + ε) xᵀ L x` for
  all `x` (Theorem 1).
- Constant-factor resistance estimates suffice (Corollary 6).
- Johnson–Lindenstrauss sketches combined with approximate Laplacian solves give such estimates
  (Theorem 2, correctness part).
- An extra degree-boundedness property can be added (Lemma 11 and Theorem 12).

## Source & Attribution

- **Title**: *Graph Sparsification by Effective Resistances*
- **Author(s)**: Daniel A. Spielman, Nikhil Srivastava
- **Copyright**: Copyright © 2008 the author(s) (retained under CC BY 3.0).
- **Source**: <https://arxiv.org/abs/0803.0929> (`arXiv:0803.0929v4`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0)
  (<https://creativecommons.org/licenses/by/3.0/>, legal code:
  <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of
  CC BY 3.0; see <https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. They include
  statement repairs, which are documented below under Formalization Notes. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

The formalization proves every mathematical statement of the paper. Algorithmic ingredients enter
as explicit hypotheses rather than being formalized:

- the guarantee of the Johnson–Lindenstrauss sketch (Lemma 7, Achlioptas);
- the accuracy guarantee of the Spielman–Teng solver (Theorem 8).

The running-time claims are **not** formalized: the `Õ(m log r / ε²)` bound of Theorem 2, the
`Õ(m / ε²)` bound of Theorem 12, and the Spielman–Teng running time.

The sampling model is exactly `Sparsify(G, q)`:

- `q` independent draws with replacement from a distribution `p` on the edges
  (`sampleMeasure`, a product measure on `Fin q → Edge N`).
- Each edge is reweighted by `S(e, e) = (# times e is sampled) / (q p_e)` (`sampleScale`).
- `L̃ = Bᵀ W^{1/2} S W^{1/2} B` (`sampleLaplacian`).

Graphs are `PaperLib` resistor networks (`ElectricalNetwork.ResistorNetwork`): symmetric
nonnegative conductances, with edges exactly the pairs of positive conductance (`Edge N`).

## Section-to-Lean Correspondence

| Source Location (`arXiv:0803.0929v4`) | Mathematical Content | Lean Declaration(s) |
| :--- | :--- | :--- |
| §2.1–2.3 | Incidence matrix `B`, `L = Bᵀ W B`, `L⁺`, effective resistance `R_e = b_e L⁺ b_eᵀ`, `∑ w_e R_e = n - 1` | `incidence`, `transpose_incidence_mul_weightDiag_mul_incidence`, `lapPinv`, `Edge.resistance`, `Edge.resistance_eq_mpEffectiveResistance`, `sum_weight_mul_resistance` (`Basic.lean`) |
| §3, Lemma 3 (`lempi`) | `Π = W^{1/2} B L⁺ Bᵀ W^{1/2}` is a projection with `im Π = im W^{1/2} B`, eigenvalues in `{0, 1}` (`n - 1` ones), `Π(e, e) = ‖Π(·, e)‖² = w_e R_e` | `projMatrix`, `projMatrix_mul_self`, `range_projMatrix`, `lemma3_eigenvalues`, `projMatrix_apply_self_eq_sum_sq`, `lemma3` (`Projection.lean`) |
| §3, Lemma 4 (`lemS`) | `‖Π S Π - Π Π‖₂ ≤ ε` ⇒ `(1 ± ε)` quadratic-form bounds | `lemma4` (`Projection.lean`) |
| §3, `Sparsify` and Eq. `defS` | Sampling measure, `S`, `L̃`, `p_e = w_e R_e / (n - 1)` | `EdgeDist`, `sampleMeasure`, `sampleScale`, `sampleLaplacian`, `resistanceDist` (`Sparsify.lean`) |
| §3, Lemma 5 (`lemrud`) | Rudelson–Vershynin bound as quoted — **false** | `lemma5_counterexample` (`Rudelson.lean`) |
| §3, Theorem 1 (`mainthm`) | Effective-resistance sampling gives a `(1 ± ε)` spectral sparsifier with probability `≥ 1/2` | `theorem1`, `theorem1_explicit`, `sparsify_approx_prob(_sharp)` (`MainTheorem.lean`); concentration step `measureReal_norm_gt_le_of_norm_le` (`Sparsify.lean`) |
| §3, Corollary 6 (`approxok`) | Sampling with approximate resistances `Z_e` | `corollary6` (paper orientation), `corollary6_explicit` (`MainTheorem.lean`) |
| §4, Theorem 2 (`th2`), proof | `R_uv = ‖W^{1/2} B L⁺ (χ_u - χ_v)‖²`; JL ⇒ `(1 ± ε)` estimates; with solver error ⇒ `(1 ± ε)²` | `mpEffectiveResistance_eq_embedding_distSq`, `theorem2_jl`, `theorem2_correctness` (`Resistances.lean`) |
| §4, Lemma 9 (`lem:error2`) | Solver precision `δ` ⇒ `(1 ± ε)²` resistance estimates | `lemma9` (`Resistances.lean`) |
| §4, Proposition 10 (`pro:resistances`) | `R_uv ≥ 2 / (n w_max)` (for `u ≠ v`) | `prop10`, `prop10_diag_counterexample` (`Resistances.lean`) |
| §5, Lemma 11 (`mindeg`) | `∑_{e ∋ v} w̃_e / w_e ≤ 2 deg(v)` for all `v` w.h.p. | `lemma11`, `lemma11_explicit`, `measureReal_degRatio_gt_le` (`MinDegree.lean`) |
| §5, Theorem 12 | Sampling from `p'` gives Eq. `xtlx` and Eq. `ultraprop` simultaneously with probability `≥ 1/2` | `theorem12`, `theorem12_requirements`, `theorem12_correctness`, `sum_degWeight_le_one` (`MinDegree.lean`) |
| Non-vacuity | Joint hypotheses of the headline theorems are satisfiable | `NonVacuity.lean` |

All declarations live in `namespace Papers.arxiv_0803_0929`.

## Formalization Notes

### Proof route for Theorem 1

The paper bounds `E ‖Π S Π - Π Π‖₂` using Lemma 5 and then applies Markov's inequality. As
quoted, Lemma 5 is false (see below), so the formalization does not use it. Instead it applies
Tropp's Matrix Chernoff inequality (`PaperLib`, `Matrix.matrix_chernoff_norm_avg_sub_one_gt`) to
the i.i.d. isotropic PSD matrices `p_e⁻¹ Π(·, e) Π(·, e)ᵀ + (I - Π)`:

- The mean is `I`.
- The spectral norm is at most `α² n`.
- The empirical average minus `I` is exactly `Π S Π - Π Π` (`avg_sampleMatrix_sub_one`).

Using deviation `0.99 ε` and the Bernstein comparison `h(δ) ≥ 3δ²/8`, this shows that
`q ≥ 9 C² n log n / ε²` with any `C ≥ 1` (natural logarithm) gives failure probability at most
`(n - 1)/n² ≤ 1/n`. The paper's statement requires only probability `≥ 1/2`. The paper's extra
hypotheses "`n` sufficiently large" and `ε > 1/√n` are kept in `theorem1` for fidelity but are
not needed. Since `9 C² n log n / ε²` need not be an integer, `theorem1` uses
`q = ⌈9 C² n log n / ε²⌉`.

### Lemma 5 as quoted is false

The quoted bound
`E ‖(1/q) ∑ y_i y_iᵀ - E y yᵀ‖₂ ≤ min(C M √(log q / q), 1)` fails for **every** constant `C`,
because of the cap at `1`.

Take `d = 1`, `y = 2` with probability `1/4` and `y = 0` otherwise, so that `M = 2` and
`E y² = 1`, and take `q = 2`. Then `E |(y₁² + y₂²)/2 - 1| = 9/8 > 1`
(`lemma5_counterexample`).

The case `q = 1` also fails, since `log 1 = 0`. The original Rudelson–Vershynin theorem has
no such cap.

### Corollary 6

- **Orientation.** The displayed conclusion bounds `xᵀ L x` in terms of `xᵀ L̃ x`, which is the
  reverse of Theorem 1. `corollary6` proves the paper's orientation, with constant `C = 2`.
  `corollary6_explicit` proves Theorem 1's orientation, with any `C ≥ 1`.
- **Added hypothesis `εα ≤ 1`.** The proof ("proceed as in Theorem 1 with an extra factor
  `α`") controls a deviation of size `εα`. That control is only meaningful, and only available
  through the concentration step, when `εα ≤ 1`. We did not determine whether the statement
  remains true for `εα > 1`.
- **Explicit sampling hypothesis.** The key fact `p'_e ≥ p_e / α²` is derived from the
  hypotheses on `Z`, exactly as in the paper's proof.

### Section 4 (Theorem 2, Lemma 9, Proposition 10)

- **Correctness only.** Theorem 2 is formalized as a correctness statement:
  - The JL guarantee for the vectors `W^{1/2} B L⁺ χ_v` (`hJL`; Lemma 7) is a hypothesis. It
    yields `(1 ± ε)` estimates for `Z = Q W^{1/2} B L⁺` (`theorem2_jl`).
  - The solver guarantee `‖z_i - z̃_i‖_L ≤ δ ‖z_i‖_L` (`hrow`; Theorem 8) is a hypothesis.
    Combined with the paper's precision `δ`, it yields `(1 ± ε)²` estimates
    (`theorem2_correctness`).
  - The `1 - 1/n` success probability of the random sign matrix and the running time are not
    formalized.
- **Lemma 9 hypotheses.** Lemma 9 needs `0 < ε < 1` (for `ε ≥ 1` the square-root guard
  degenerates and `(1 - ε)²` is no longer a valid lower bound) and `δ ≥ 0`. `w_min` and `w_max`
  may be any lower and upper bounds on the edge weights.
- **Lemma 9 proof route.** The proof uses the Dirichlet bound
  `(x(u) - x(v))² ≤ R_uv · xᵀ L x` (`sq_sub_le_mpEffectiveResistance_mul`) in place of the
  paper's path, Cauchy–Schwarz, and Proposition 10 argument. This gives the stronger
  intermediate estimate `‖(Z - Z̃)(χ_u - χ_v)‖² ≤ R_uv δ² (1 + ε)(n - 1)`, from which the paper's
  conclusion follows for the paper's `δ`.
- **Proposition 10.** The statement is false for `u = v`, since `R_uu = 0`
  (`prop10_diag_counterexample`). It is proved for `u ≠ v` (`prop10`) by testing the Dirichlet
  bound with `χ_u - χ_v`, which is the energy form of the paper's Rayleigh-monotonicity
  comparison with `w_max K_n`.
- **Typo in Theorem 8.** The Spielman–Teng guarantee is stated with `ε` where the solver
  precision `δ` is meant.

### Lemma 11

The quoted Bennett inequality,
`P[|D_v - E D_v| > E D_v] ≤ exp(-(E D_v)² / (Var(D_v)(1 + E D_v / q)))`, is not valid.

For a single edge with `p = 0.01` and `q = 1000`, it gives a bound of about `4.1 · 10⁻⁵`, but
`P[D > 2] = P[Bin(1000, 0.01) > 20] ≈ 1.5 · 10⁻³`.

The formalization instead uses the correct Bennett inequality (`PaperLib`) in Bernstein form,
with range bound `n deg(v) / β`. This gives per-vertex failure probability
`exp(-3 β q / (8 n))` (`measureReal_degRatio_gt_le`). After a union bound, `lemma11` holds with
`q ≥ 6 n log n / β` in place of the paper's `q > 4 n log n / β`. The hypothesis `β < 1` is not
needed.

### Theorem 12

The theorem is formalized for its correctness only; the running time is not formalized.

- **Normalization.** The paper's
  `p'_e = ½ (w_e ‖Z b_e‖² / ∑ w ‖Z b‖² + 1 / (n min(deg u, deg v)))` is not a probability
  distribution in general. We prove `∑_e 1 / (n min(deg u, deg v)) ≤ 1`
  (`sum_degWeight_le_one`), and the inequality can be strict: on a three-vertex path the sum is
  `2/3`. `theorem12` therefore normalizes the degree term.
- **Requirements.** `theorem12_requirements` shows that the normalized `p'` meets the
  requirements of Corollary 6 with `α = 2` and of Lemma 11 with `β = 1/2`. This holds whenever
  the resistance estimates satisfy `(1 - η) R_e ≤ r_e ≤ (1 + η) R_e` with `η ≤ 1/3`; Theorem 2
  produces such estimates.
- **Success probability.** The two guarantees as stated, `1/2` and `1 - 1/n`, do not combine
  to give probability `1/2`. `theorem12_correctness` combines the sharper bounds
  `1 - (n - 1)/n²` and `1 - 1/n²`, using `q ≥ 36 n log n / ε²` with `0 < ε ≤ 1`, and gets
  `1 - 1/n ≥ 1/2`.

### Other

- **Lemma 4.** The nonnegativity hypothesis on `S` is not used by the paper's proof and is
  omitted.
- **Edge orientation.** Edges carry an arbitrary but fixed orientation (`Edge.tail`,
  `Edge.head`), as in §2.1. Effective resistances are the Moore–Penrose quantities
  `(χ_u - χ_v)ᵀ L⁺ (χ_u - χ_v)` from `PaperLib`.
- **Verification.** All modules compile `sorry`-free with `0` warnings under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`). They use no `megatheorem`s.
