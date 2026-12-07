# A Set-Valued Framework for Birth-and-Growth Process (`arXiv:0805.3912v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giacomo Aletti, Enea G. Bongiorno, and Vincenzo Capasso,
*"A set-valued framework for birth-and-growth process"* (`arXiv:0805.3912v1`,
DOI `10.1051/ps/2010009`). Every definition, proposition, lemma, theorem, corollary,
and remark across Sections 1–5 of `main.tex` is
formalized in `namespace Papers.arxiv_0805_3912`.

## Source & Attribution

- **Title**: *A set-valued framework for birth-and-growth process*
- **Author(s)**: Giacomo Aletti, Enea G. Bongiorno, Vincenzo Capasso
- **Copyright**: Copyright © 2008 Giacomo Aletti, Enea G. Bongiorno, Vincenzo Capasso (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0805.3912 (`arXiv:0805.3912v1`); DOI: https://doi.org/10.1051/ps/2010009; Published (math.PR, DOI 10.1051/ps/2010009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Mapping

| Paper Section | Lean Module / File | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (Hyperspaces, Eq. (1) & Support Functions) | `Papers/arxiv-0805.3912/Hyperspace.lean` | `nonemptyClosedSubsets`, `boundedCloseds`, `convexCloseds`, `boundedConvexCloseds`, `closedAddSet`, `closedAdd`, `exists_closed_add_not_isClosed_real`, `hausdorffNorm`, `supportFun`, `hausdorffDist_eq_sSup_supportFun` (Eq. (1)) |
| Section 1 (Measurability of Random Sets & Prop. 1.1) | `Papers/arxiv-0805.3912/MeasurableSets.lean` | `IsWeaklyMeasurable`, `IsWeaklyMeasurableCloseds`, `effrosMeasurableSpace`, `isWeaklyMeasurable_iff_forall_infDist` (Prop. 1.1), `exists_castaing_of_isWeaklyMeasurable`, `isWeaklyMeasurable_closure_add`, `isWeaklyMeasurableCloseds_inter`, `isWeaklyMeasurableCloseds_minkowskiSub`, `isWeaklyMeasurableCloseds_compl_interior` |
| Section 2 (Model Assumptions `(A-0)`–`(A-6)` & Prop. 2.1) & Prop. 3.3 | `Papers/arxiv-0805.3912/Model.lean` | `BirthGrowthModel`, `iccOrderBot`, `IsAdaptedSetProcess`, `previsibleMeasurableSpace_eq_previsibleRectMeasurableSpace` (Prop. 2.1), `IsPredictableReal` (Prop. 3.3) |
| Section 3 (History $\sigma$-Algebra, Prop. 3.1 & Lem. 3.4) | `Papers/arxiv-0805.3912/SupportIntegral.lean` | `historySigmaAlgebra`, `historySigmaAlgebra_initial`, `BirthGrowthModel.isWeaklyMeasurable_G_trajectory`, `BirthGrowthModel.isWeaklyMeasurable_G_history`, `BirthGrowthModel.isWeaklyMeasurable_G_adapted`, `exists_birthGrowthModel_not_isWeaklyMeasurable_G_history_initial`, `not_forall_isWeaklyMeasurable_G_history`, `measurable_supportFun_of_isWeaklyMeasurable` (Lem. 3.4), `BirthGrowthModel.supportFun_intervalAumannIntegral_G` |
| Section 3 (Closedness & RaCS Growth Integral, Thm. 3.2) | `Papers/arxiv-0805.3912/GrowthIntegral.lean` | `BirthGrowthModel.growthIntegral`, `BirthGrowthModel.isClosed_intervalAumannIntegral_G`, `BirthGrowthModel.isWeaklyMeasurable_growthIntegral_adapted` (Thm. 3.2), `BirthGrowthModel.closedAdd_growthIntegral` |
| Section 4 (Partitions, Eqs. (5)–(6), Prop. 4.1 & Lem. 4.2) | `Papers/arxiv-0805.3912/TimePartition.lean` | `TimePartition`, `TimePartition.insertPoint`, `TimePartition.uniform`, `setAumannIntegral_mono_of_zero_mem_ae`, `setAumannIntegral_nonemptyCloseds_mono_of_zero_mem_ae`, `intervalAumannIntegral_mono_of_zero_mem_ae`, `intervalAumannIntegral_mono_of_zero_mem` (Lem. 4.2), `BirthGrowthModel.lowerRiemannAumannSum` (Eq. (5)), `BirthGrowthModel.upperRiemannAumannSum` (Eq. (6), Prop. 4.1) |
| Section 4 (Geometric Process $\Theta_t$, Props. 4.3–4.6, Cor. 4.7, Eq. (7), Def. 4.8, Thm. 4.9 & Lem. 4.11) | `Papers/arxiv-0805.3912/GeometricProcess.lean` | `BirthGrowthModel.tendsto_hausdorffDist_lower_upper` (Props. 4.3–4.6), `BirthGrowthModel.geometricProcess_eq_iInter_and_closure_iUnion` (Cor. 4.7, Eq. (7)), `BirthGrowthModel.geometricProcess` (Def. 4.8), `BirthGrowthModel.riemannAumannSum_le_of_prefix_range` (Lem. 4.11), `BirthGrowthModel.geometricProcess_mono`, `BirthGrowthModel.geometricProcess_mono_ae`, `BirthGrowthModel.isAdaptedSetProcess_geometricProcess` (Thm. 4.9) |
| Section 5 (Partition Concatenation & Tail Sums) | `Papers/arxiv-0805.3912/DiscreteEvolution.lean` | `TimePartition.concat`, `BirthGrowthModel.lowerTailRiemannAumannSum`, `BirthGrowthModel.upperTailRiemannAumannSum`, `BirthGrowthModel.hausdorffEDist_lowerTail_upperTail_le`, `BirthGrowthModel.lowerRiemannAumannSum_concat` |
| Section 5 (Eq. (8) & Discrete Evolution) & Remark 4.10 | `Papers/arxiv-0805.3912/SpecialRegimes.lean` | `BirthGrowthModel.tailNucleationGrowth`, `BirthGrowthModel.geometricProcess_eq_closedAdd_union_tail` (Eq. (8)), `BirthGrowthModel.discreteProcess`, `BirthGrowthModel.discreteProcess_eq_geometricProcess`, `BirthGrowthModel.geometricProcess_eq_B_of_nullGrowth`, `BirthGrowthModel.geometricProcess_eq_initial_closedAdd_of_constNucleation` (Remark 4.10), `exists_nondegenerate_birthGrowthModel` |

## Formalization Notes

The notes below record minor boundary conditions and implicit hypotheses made explicit
during formalization of `main.tex` (`arXiv:0805.3912v1`).
All main results in Sections 1–5 hold with no impact on the paper's core conclusions.

### 1. Section 1 RaCS Closure Operations Codomain (`main.tex:412`)

In Section 1 (`main.tex:412`), the list of measurability-preserving
operations on random closed sets notes that finite intersection $X_1 \cap X_2$ may take the
empty set as a value, while grouping Minkowski subtraction $X_1 \ominus X_2$ and the complement
of the interior $(\mathrm{Int}\,X)^c$ alongside operations valued in nonempty closed sets.
Both $X_1 \ominus X_2$ and $(\mathrm{Int}\,X)^c$ can also be empty on nonempty closed inputs
(for example, $\{0\} \ominus [0, 1] = \emptyset$ and $(\mathrm{Int}\,\mathbb{R})^c = \emptyset$).
In `Papers/arxiv-0805.3912/MeasurableSets.lean`, the closure theorems
`isWeaklyMeasurableCloseds_minkowskiSub`, `isWeaklyMeasurableCloseds_compl_interior`, and
`isWeaklyMeasurableCloseds_inter` therefore target `Closeds E` (allowing $\emptyset$), while
the nonemptiness-preserving operations (`isWeaklyMeasurable_closure_add`,
`isWeaklyMeasurable_smul_closure`, `isWeaklyMeasurable_closure_iUnion`) remain valued in
`NonemptyCloseds E`.

### 2. Explicit Hypotheses in Proposition 2.1 (`main.tex:502-554`)

Proposition 2.1 (`main.tex:513-517`) characterizes the previsible
$\sigma$-algebra $\mathcal{P}$ generated by left-continuous set-valued processes as the
$\sigma$-algebra $\mathcal{P}'$ generated by predictable rectangles $A \times \{t_0\}$
($A \in \mathfrak{F}_{t_0}$) and $A \times (s, t]$ ($A \in \mathfrak{F}_s$). Four hypotheses
that are either used implicitly in the paper's proof or needed at degenerate endpoints are
stated explicitly in `previsibleMeasurableSpace_eq_previsibleRectMeasurableSpace`
(`Papers/arxiv-0805.3912/Model.lean`):

1. **Adaptedness (`IsAdaptedSetProcess ℱ X`)**: The informal definition of $\mathcal{P}$
   (`main.tex:502-506`) omits adaptedness from the bullet text, though the proof explicitly
   invokes adaptedness of the generating processes at `main.tex:536` and `main.tex:552` to
   place the generating sets inside $\mathcal{P}'$. Accordingly, `previsibleMeasurableSpace`
   is generated by adapted left-continuous processes.
2. **Nontrivial ambient space (`[Nontrivial E]`)**: The reverse inclusion
   $\mathcal{P}' \subseteq \mathcal{P}$ constructs a two-valued indicator process using a
   nonzero vector $b \in \mathfrak{X} \setminus \{0\}$ (`main.tex:543`). On a trivial Banach
   space (`PUnit`), `NonemptyCloseds PUnit` is a singleton, so `previsibleMeasurableSpace`
   collapses to $\bot$ while `previsibleRectMeasurableSpace` remains nontrivial.
3. **Everywhere `hausdorffEDist` left-continuity**: `HasLeftContinuousTrajectories` uses
   pointwise left-continuity in the extended Hausdorff distance `Metric.hausdorffEDist`
   rather than $\mathbb{P}$-a.s. left-continuity in the real-valued `hausdorffDist`, avoiding
   null-set exceptions outside $\mathcal{P}'$ and ensuring faithful distance control on
   unbounded closed sets.
4. **Nondegenerate time interval (`t₀ < T`)**: Stated explicitly so the half-open rectangle
   generators $(s, t] \subset [t_0, T]$ are non-vacuous.

### 3. Initial Endpoint $t = t_0$ and Index Convention in Proposition 3.1 Bullet 2 (`main.tex:578-584`)

In Section 3 (`main.tex:578-584`), under Assumptions `(A-3)`–`(A-6)`,
Proposition 3.1 bullet 2 states that

$$
G(\cdot, t) \in \mathcal{U}[\Omega, \widetilde{\mathfrak{F}}_{t^-}, \mathbb{P}; \mathbb{F}_{bc}(\mathfrak{X})]
\quad \text{for each } t \in [t_0, T],
$$

where $\widetilde{\mathfrak{F}}_{t^-} = \sigma(\mathfrak{F}_s : 0 \le s < t) \subseteq \mathfrak{F}$
is the history $\sigma$-algebra.

Two boundary/notational points arise in this bullet:

1. **Lower index $t_0$ vs. $0$ (`main.tex:582` and `main.tex:611`)**:
   In Section 2 (`main.tex:452-456`), the filtration
   $\{\mathfrak{F}_t\}_{t \in [t_0, T]}$ is indexed by $[t_0, T] \subset \mathbb{R}$ rather
   than $[0, T]$ or $\mathbb{R}_+$ (compare Proposition 2.1 at
   `main.tex:513-517`, which uses $A \times \{t_0\}$ with
   $A \in \mathfrak{F}_{t_0}$ and $A \times (s, t]$ with $(s, t] \subset [t_0, T]$). Writing
   $0 \le s < t$ in `main.tex:582` (and similarly writing
   $\{\mathfrak{F}_t\}_{t \in \mathbb{R}_+}$ and $A \times \{0\}$ with $A \in \mathfrak{F}_0$ in
   `main.tex:611`) implicitly specializes to $t_0 = 0$; for general
   $[t_0, T]$, the strict-past history $\sigma$-algebra is
   $\widetilde{\mathfrak{F}}_{t^-} = \sigma(\mathfrak{F}_s : t_0 \le s < t)$
   (`Papers.arxiv_0805_3912.historySigmaAlgebra`).
2. **Boundary behavior at $t = t_0$ (`main.tex:578-583`)**:
   Even when $t_0 = 0$ and $T = 1$, at the left endpoint $t = t_0$ the strict-past index set
   $\{s \in [t_0, T] : s < t_0\}$ is empty, so
   $\widetilde{\mathfrak{F}}_{t_0^-} = \sigma(\emptyset) = \{\emptyset, \Omega\} = \bot$
   (`Papers.arxiv_0805_3912.historySigmaAlgebra_initial`). Meanwhile, by Proposition 2.1
   (`main.tex:513-517`), the previsible $\sigma$-algebra $\mathcal{P}$
   contains $A \times \{t_0\}$ for every $A \in \mathfrak{F}_{t_0}$, so Assumption `(A-6)` allows
   $G(\cdot, t_0)$ to be any $\mathfrak{F}_{t_0}$-measurable bounded convex closed random set
   containing $0$. On $\Omega = \mathrm{Bool}$ with uniform probability
   $\mathbb{P} = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$, discrete
   filtration $\mathfrak{F}_t = \top$ on $[0, 1]$, $B_t(\omega) = [0, t]$, and constant-in-time
   adapted left-continuous growth $G(\mathrm{true}, t) = [0, 1]$, $G(\mathrm{false}, t) = \{0\}$
   bounded by $K = [0, 1]$, all standing assumptions `(A-0)`–`(A-6)` hold, yet
   $\{\omega \mid G(\omega, 0) \cap (0, \infty) \neq \emptyset\} = \{\mathrm{true}\}
   \notin \bot = \widetilde{\mathfrak{F}}_{0^-}$ with $\mathbb{P}(\{\mathrm{true}\}) = 1/2$.
   Thus $G(\cdot, 0)$ is neither $\widetilde{\mathfrak{F}}_{0^-}$-weakly measurable nor
   $\mathbb{P}$-a.e. equal to any $\widetilde{\mathfrak{F}}_{0^-}$-weakly measurable random set.

**Formalization and downstream impact (`Papers/arxiv-0805.3912/SupportIntegral.lean`)**:
For all $t \in (t_0, T]$, `BirthGrowthModel.isWeaklyMeasurable_G_history` proves
$\widetilde{\mathfrak{F}}_{t^-}$-weak measurability; for all $t \in [t_0, T]$ (including $t = t_0$),
`BirthGrowthModel.isWeaklyMeasurable_G_adapted` proves $\mathfrak{F}_t$-weak measurability; and
`exists_birthGrowthModel_not_isWeaklyMeasurable_G_history_initial` /
`not_forall_isWeaklyMeasurable_G_history` formalize the $t = t_0$ witness. Proposition 3.1 bullet 3,
Theorem 3.2, and all results in Sections 4–5 rely only on $\mathfrak{F}_t$-adaptedness and
$\mathcal{P}$-measurability of $G$, so every downstream result holds across all $t \in [t_0, T]$.

### 4. Prefix Partition Condition in Lemma 4.11 (`main.tex:1013-1050`)

Lemma 4.11 (`main.tex:1013-1017`) states that for $t_0 \le s < t \le T$
and partitions $\Pi^s$ of $[t_0, s]$ and $\Pi^t$ of $[t_0, t]$ satisfying $\Pi^s \subset \Pi^t$,
both lower and upper Riemann–Aumann sums are increasing: $s_{\Pi^s}(s) \subseteq s_{\Pi^t}(t)$
and $S_{\Pi^s}(s) \subseteq S_{\Pi^t}(t)$. The paper's proof (`main.tex:1028-1029`) relies on
the stronger prefix compatibility condition $\Pi^s = \Pi^t \cap [t_0, s]$ (so no extra points of
$\Pi^t$ fall strictly inside $[t_0, s]$).

Without the prefix condition, the upper-sum inequality $S_{\Pi^s}(s) \subseteq S_{\Pi^t}(t)$
can fail when $\Pi^t$ refines $\Pi^s$ on $[t_0, s]$ (since refining shrinks upper sums by
Proposition 4.4). Explicitly, on $[0, 2]$ with $B_u = \{0\}$ for $u < 1$, $B_u = \{0, 10\}$ for
$u \ge 1$, $G(u) = [0, 1]$ on $[0, 1]$, and $G(u) = \{0\}$ on $(1, 2]$, taking $\Pi^s = \{0, 1\}$
on $[0, 1]$ and $\Pi^t = \{0, 1/2, 1, 2\}$ on $[0, 2]$ satisfies $\Pi^s \subset \Pi^t$, yet
$11 \in S_{\Pi^s}(1)$ (via $10 \in B_1 \setminus \mathrm{int}(B_0)$ plus $\int_0^1 1\,d\tau = 1$)
whereas $S_{\Pi^t}(2) \subseteq (-\infty, 21/2]$ (since on $[1/2, 1]$ the nucleation $10$ grows
only over $[1/2, 2]$ by $\int_{1/2}^1 1\,d\tau = 1/2$).

**Formalization and downstream impact (`Papers/arxiv-0805.3912/GeometricProcess.lean`)**:
`BirthGrowthModel.riemannAumannSum_le_of_prefix_range` formalizes Lemma 4.11 under the exact
prefix condition `Set.range partS.pts = Set.range partT.pts ∩ Icc t₀ s`, and
`BirthGrowthModel.riemannAumannSum_le_of_extendRight` supplies the right-extension constructor
used in Theorem 4.9. Because Theorem 4.9 (`BirthGrowthModel.geometricProcess_mono`,
`BirthGrowthModel.geometricProcess_mono_ae`) only extends a refinement sequence on $[t_0, s]$
to $[t_0, t]$ by appending points in $(s, t]$, Theorem 4.9 holds without modification.
