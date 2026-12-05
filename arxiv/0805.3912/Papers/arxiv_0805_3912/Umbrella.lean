module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Aletti, Enea G. Bongiorno, Vincenzo
   Capasso, "A set-valued framework for birth-and-growth process", arXiv:0805.3912 (v1),
   https://arxiv.org/abs/0805.3912, DOI: https://doi.org/10.1051/ps/2010009. Original paper
   copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0805_3912.Hyperspace
public import Papers.arxiv_0805_3912.MeasurableSets
public import Papers.arxiv_0805_3912.Model
public import Papers.arxiv_0805_3912.SupportIntegral
public import Papers.arxiv_0805_3912.GrowthIntegral
public import Papers.arxiv_0805_3912.TimePartition
public import Papers.arxiv_0805_3912.GeometricProcess
public import Papers.arxiv_0805_3912.DiscreteEvolution
public import Papers.arxiv_0805_3912.SpecialRegimes

/-!
# A Set-Valued Framework for Birth-and-Growth Process (`arXiv:0805.3912v1`)

Formalizes Giacomo Aletti, Enea G. Bongiorno, and Vincenzo Capasso,
*"A set-valued framework for birth-and-growth process"* (`arXiv:0805.3912v1`,
DOI `10.1051/ps/2010009`), completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module structure

- `Papers.«arxiv-0805.3912».Hyperspace`: hyperspace families (`nonemptySubsets`, `closedSubsets`,
  `nonemptyClosedSubsets`, `boundedCloseds`, `convexCloseds`, `boundedConvexCloseds`), closed
  Minkowski addition, the non-closedness counterexample in `ℝ`, Hausdorff norm, and support
  function duality (Section 1, Equation (1)).
- `Papers.«arxiv-0805.3912».MeasurableSets`: Effros measurability (`IsWeaklyMeasurable`,
  `IsWeaklyMeasurableCloseds`, `MeasureTheory.IsEffrosMeasurable`), Himmelberg and Castaing
  representations (Proposition 1.1), and measurability of closed Minkowski addition,
  intersections, and Minkowski subtraction (Section 1).
- `Papers.«arxiv-0805.3912».Model`: standing assumptions `(A-0)`–`(A-6)` bundled in
  `BirthGrowthModel` on canonical `MeasureTheory.Filtration` and
  `MeasureTheory.Filtration.SatisfiesUsualConditions` carriers, previsible $\sigma$-algebras
  (Proposition 2.1), and predictable real-valued processes (Proposition 3.3) (Sections 2–3).
- `Papers.«arxiv-0805.3912».SupportIntegral`: history $\sigma$-algebra
  $\widetilde{\mathcal{F}}_{t^-}$, Proposition 3.1 (including $t_0 < t$ history measurability,
  full-interval $\mathcal{F}_t$-adaptedness, and the $t = t_0$ counterexample; see
  `Papers/arxiv-0805.3912/README.md`), Lemma 3.4, and support-function commutation
  $s(\varphi, \int_a^b G\,d\tau) = \int_a^b s(\varphi, G)\,d\tau$ (Section 3).
- `Papers.«arxiv-0805.3912».GrowthIntegral`: growth Aumann integral
  `BirthGrowthModel.growthIntegral`, compactness and closedness in reflexive Banach spaces via
  Eberlein–Šmulian and Mazur's lemma (Theorem 3.2), and additivity
  $\int_{t_1}^{t_2} G \oplus \int_{t_2}^{t_3} G = \int_{t_1}^{t_3} G$ (Section 3).
- `Papers.«arxiv-0805.3912».TimePartition`: partitions of $[a, b]$, refinement, mesh, single-point
  insertion, uniform partitions, lower and upper Riemann–Aumann sums (Equations (5)–(6),
  Proposition 4.1), and Lemma 4.2 on $\mu_\lambda$-a.e. interval monotonicity of the Aumann
  integral (Section 4).
- `Papers.«arxiv-0805.3912».GeometricProcess`: comparison and Hausdorff convergence of $s_P(t)$
  and $S_P(t)$ (Propositions 4.3–4.6, Corollary 4.7, Equation (7)), the Geometric Random Process
  $\Theta_t$ (Definition 4.8), prefix-partition monotonicity (Lemma 4.11), and
  $\mathcal{F}_t$-adaptedness and monotonicity of $\Theta_t$ (Theorem 4.9) (Section 4).
- `Papers.«arxiv-0805.3912».DiscreteEvolution`: partition concatenation `TimePartition.concat`,
  lower/upper tail nucleation-growth sums, mesh-controlled Hausdorff bounds, and the exact
  partition decomposition identity for $s_{P^s \cup P^{\mathrm{tail}}}(t)$ (Section 5).
- `Papers.«arxiv-0805.3912».SpecialRegimes`: the tail nucleation-growth operator $N_{s, t}$,
  Equation (8) ($\Theta_t = (\Theta_s \oplus \int_s^t G\,d\tau) \cup N_{s, t}$), the discrete-time
  recursion $\Theta_k = (\Theta_{k-1} \oplus G_k) \cup B_k$ (Section 5), the special Boolean
  ($G \equiv \{0\}$) and pure-growth ($B_t \equiv B_{t_0}$) regimes (Remark 4.10), and an
  intended-domain consistency witness `exists_nondegenerate_birthGrowthModel`.
-/

@[expose] public section

namespace Papers.arxiv_0805_3912

end Papers.arxiv_0805_3912
