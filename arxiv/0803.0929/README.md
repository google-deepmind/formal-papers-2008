# Formalization of `arXiv:0803.0929v4` — *Graph Sparsification by Effective Resistances*

Standalone Lean 4 formalization of the mathematical core of Daniel A. Spielman and Nikhil
Srivastava's *Graph Sparsification by Effective Resistances* (`arXiv:0803.0929v4`). It covers
the following:

- Sampling `q = O(n log n / ε²)` edges with probabilities proportional to `w_e R_e` gives, with
  constant probability, a spectral sparsifier: `(1 - ε) xᵀ L x ≤ xᵀ L̃ x ≤ (1 + ε) xᵀ L x` for
  all `x` (Theorem 1).
- Constant-factor resistance estimates suffice (Corollary 6).
- Random `±1/√k` Johnson–Lindenstrauss projections preserve all pairwise squared distances with
  probability at least `1 - 1/n` (Lemma 7), and combined with approximate Laplacian solves give
  `(1 ± ε)` resistance estimates with probability at least `1 - 1/n` (Theorem 2).
- An extra degree-boundedness property (along with the `≤ q` edge-support bound) can be added
  (Lemma 11 and Theorem 12).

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

The formalization proves the mathematical core of the paper — including Achlioptas's
Johnson–Lindenstrauss lemma (Lemma 7) and the `1 - 1/n` probabilistic dimension-reduction
guarantee of Theorem 2 — with Lemma 5 refuted as quoted and documented repairs where needed (see
Formalization Notes below). The external Spielman–Teng Laplacian solver (Theorem 8) is not
formalized; its `L`-norm accuracy guarantee enters Theorem 2 as an explicit hypothesis.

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
| §3, `Sparsify` and Eq. (3) | Sampling measure, `S`, `L̃`, `p_e = w_e R_e / (n - 1)`, `≤ q` edge-support bound | `EdgeDist`, `sampleMeasure`, `sampleScale`, `card_sampleScale_ne_zero_le`, `sampleLaplacian`, `resistanceDist` (`Sparsify.lean`) |
| §3, Lemma 5 (`lemrud`) | Rudelson–Vershynin bound as quoted — **false** | `lemma5_counterexample` (`Rudelson.lean`) |
| §1.1 / §3, Theorem 1 (`mainthm`) | Effective-resistance sampling gives a `(1 ± ε)` spectral sparsifier with probability `≥ 1/2` | `theorem1`, `theorem1_explicit`, `sparsify_approx_prob(_sharp)` (`MainTheorem.lean`); concentration step `measureReal_norm_gt_le_of_norm_le` (`Sparsify.lean`) |
| §3, Corollary 6 (`approxok`) | Sampling with approximate resistances `Z_e` | `corollary6` (paper orientation), `corollary6_explicit`, `corollary6_unbounded_counterexample` (`MainTheorem.lean`) |
| §4, Lemma 7 (`achlioptas`) | Random `±1/√k` JL matrix (`k ≥ 24 log n / ε²`, `0 < ε ≤ 1`) preserves all pairwise squared distances within `1 ± ε` w.p. `≥ 1 - 1/n` | `rademacherJLMeasure`, `rademacherJL_tail_bound`, `lemma7`, `lemma7_large_eps_counterexample` (`AchlioptasJL.lean`) |
| §1.1 / §4, Theorem 2 (`th2`) | `R_uv = ‖W^{1/2} B L⁺ (χ_u - χ_v)‖²`; probabilistic `k = ⌈24 log n / ε²⌉` JL + solver accuracy ⇒ `(1 ± ε)` estimates w.p. `≥ 1 - 1/n` | `mpEffectiveResistance_eq_embedding_distSq`, `theorem2_jl`, `theorem2_explicit`, `theorem2`, `theorem2_correctness` (`Resistances.lean`) |
| §4, Lemma 9 (`lem:error2`) | Solver precision `δ` ⇒ `(1 ± ε)²` resistance estimates | `lemma9` (`Resistances.lean`) |
| §4, Proposition 10 (`pro:resistances`) | `R_uv ≥ 2 / (n w_max)` (for `u ≠ v`) | `prop10`, `prop10_diag_counterexample` (`Resistances.lean`) |
| §5, Lemma 11 (`mindeg`) | `∑_{e ∋ v} w̃_e / w_e ≤ 2 deg(v)` for all `v` w.h.p. | `lemma11`, `lemma11_explicit`, `lemma11_four_counterexample`, `measureReal_degRatio_gt_le` (`MinDegree.lean`) |
| §5, Theorem 12 | Sampling from `p'` gives `≤ q` edges, Eq. (2), and Eq. (7) simultaneously with probability `≥ 1/2` | `theorem12`, `theorem12_requirements`, `theorem12_correctness`, `sum_degWeight_le_one` (`MinDegree.lean`) |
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
`(n - 1)/n² ≤ 1/n`. The paper's statement requires only probability `≥ 1/2`. Only `ε > 1/√n` is
kept in `theorem1` for fidelity, whereas "`n` sufficiently large" is dropped (the theorem holds for
every `n` admitting an `EdgeDist`, i.e. `n ≥ 2`). Since `9 C² n log n / ε²` need not be an integer,
`theorem1` uses `q = ⌈9 C² n log n / ε²⌉`.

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
  `α`") controls a deviation of size `εα`. Without `εα ≤ 1`, the conclusion fails: on the
  three-vertex path `P_3` with `ε = 1`, `α = q + 2`, `Z(e₁) = R_{e₁}/α`, and
  `Z(e₂) = 2α - R_{e₁}/α`, `e₁` is unsampled with probability `(1 - p'(e₁))^q > 1/2`, violating
  `xᵀ L x ≤ (1 + εα) xᵀ L̃ x` (`corollary6_unbounded_counterexample`).
- **Explicit sampling hypothesis.** The key fact `p'_e ≥ p_e / α²` is derived from the
  hypotheses on `Z`, exactly as in the paper's proof.

### Section 4 (Lemma 7, Theorem 2, Lemma 9, Proposition 10)

- **Lemma 7 (`AchlioptasJL.lean`).** Formalized over the product probability measure
  `rademacherJLMeasure k E` of i.i.d. uniform `±1/√k` matrices. Using the Gaussian integral
  identity (`exp(h x²) = E_g[exp(√(2h) x g)]`) with `cosh t ≤ exp(t²/2)` and
  `ε - log(1 + ε) ≥ (3/10) ε²` on `[0, 1]` for the upper tail and
  `exp(-u) ≤ 1 - u + u²/2` with `E[⟨r, v⟩⁴] ≤ 3 c⁴` for the lower tail gives the sharp per-vector
  bound `2 exp(-3 k ε² / 20) ≤ 2 exp(-k ε² / 8)` for all `0 < ε ≤ 1`, yielding the paper's exact
  threshold `k ≥ 24 log n / ε²` and `1 - 1/n` success probability (`lemma7`). For large `ε > 1`,
  the bound fails (`lemma7_large_eps_counterexample`, with `±1/5` vectors in `ℝ^{25}`, `ε = 22`,
  `k = 1`).
- **Probabilistic Theorem 2 (`Resistances.lean`).** Applying `lemma7_sharp` (at `19/20 · ε`, which
  still holds with `k = ⌈24 log n / ε²⌉` since `(3/20)(19/20)² · 24 = 3.249 ≥ 3`) together with
  solver accuracy `δ ≤ (ε/100) √(2(1 - ε) w_min / ((1 + ε) n³ w_max))` (requiring `0 < w_min`)
  proves `theorem2` and `theorem2_explicit` with the paper's exact constant `24`: with probability
  at least `1 - 1/n` over `Q ~ rademacherJLMeasure k (Edge N)`, both `Z = Q W^{1/2} B L⁺` and
  every `k × n` row-approximation `Z̃` satisfying `‖z_i - z̃_i‖_L ≤ δ ‖z_i‖_L` achieve the sharp
  `(1 ± ε)` effective-resistance estimates for all `u, v`. The external Spielman–Teng solver
  (Theorem 8) and running-time bounds are not formalized.
- **Lemma 9 hypotheses.** Lemma 9 needs `0 < ε < 1`, `0 < w_min ≤ w_max`, and `δ ≥ 0`: for `ε > 1`
  the radicand is negative and `(1 - ε)² > 0` fails as a lower bound, while at `ε = 1` the paper's
  proof divides by `1 - ε = 0`.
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
`q ≥ (16 / 3) n log n / β` in place of the paper's `q > 4 n log n / β`. The hypothesis `β < 1` is
not needed. Moreover, `q > 4 n log n / β` itself fails on `K_{1, n-1}` for large `n` with `β = 1/2`
(`lemma11_four_counterexample`).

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
