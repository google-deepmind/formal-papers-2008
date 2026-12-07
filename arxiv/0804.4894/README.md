# Formalization of `arXiv:0804.4894v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three statement discrepancies in the compiled source `main.tex` (`arXiv:0804.4894v1`), together with compiling counterexamples over finite fields of odd characteristic and the amended statements used in the formalization of Theorem 1.1.

### 1. Lemma 2.1 (lines 197–199; Section 6, lines 411–442): $\mathrm{SO}_d(\mathbb{F}_q)$ vs. $\mathrm{O}_d(\mathbb{F}_q)$

- **Source statement**: Claims that if two non-degenerate $k$-simplices $P = (V_0, \dots, V_k)$ and $P' = (V'_0, \dots, V'_k)$ in $\mathbb{F}_q^d$ satisfy $\lVert V_i - V_j \rVert = \lVert V'_i - V'_j \rVert$ for all $i, j$, then there exist $\tau \in \mathbb{F}_q^d$ and $O \in \mathrm{SO}_d(\mathbb{F}_q)$ such that $\tau + O(P) = P'$. In Section 6, the proof reduces to $V_1, \dots, V_k \in \mathbb{F}_q^k$ (implicitly taking $k = d$ non-isotropic) and produces an orthogonal linear map $T$ without checking $\det(T) = 1$ or extending from a degenerate/isotropic $k$-dimensional span when $k < d$.
- **Why it fails**:
  1. When $k = d = 2$, reflections of a non-degenerate triangle preserve all pairwise quadratic distances yet need not admit any orientation-preserving isometry in $\mathrm{SO}_2(\mathbb{F}_q)$ (even up to vertex permutations for scalene triangles).
  2. When $k = 1 < d = 2$, the span of a single isotropic vector ($v_1^2 + v_2^2 = 0$) is degenerate, and distinct isotropic lines in $\mathbb{F}_q^2$ are swapped by reflections in $\mathrm{O}_2(\mathbb{F}_q) \setminus \mathrm{SO}_2(\mathbb{F}_q)$ rather than by $\mathrm{SO}_2(\mathbb{F}_q)$.
- **Formal counterexamples ([SimplexErrata.lean](Papers/arxiv_0804_4894/SimplexErrata.lean))**:
  - `erratum_lemma_uptocrap_ordered_zmod3`: Over $\mathbb{Z}/3\mathbb{Z}$ ($k = d = 2$), the non-degenerate ordered simplices $((0,0), (1,0), (0,1))$ and $((0,0), (1,0), (0,-1))$ have identical pairwise quadratic norms yet admit no $\tau$ and $O \in \mathrm{SO}_2(\mathbb{Z}/3\mathbb{Z})$ with $O V_i + \tau = V'_i$.
  - `erratum_lemma_uptocrap_unordered_zmod7`: Over $\mathbb{Z}/7\mathbb{Z}$ ($k = d = 2$), the non-degenerate scalene triangles $((0,0), (1,0), (0,2))$ and $((0,0), (1,0), (0,5))$ have pairwise distances $\{1, 4, 5\}$ yet admit no $\tau$, $O \in \mathrm{SO}_2(\mathbb{Z}/7\mathbb{Z})$, and permutation $\sigma \in S_3$ with $O V_i + \tau = V'_{\sigma(i)}$.
  - `erratum_lemma_uptocrap_isotropic_zmod5`: Over $\mathbb{Z}/5\mathbb{Z}$ ($k = 1 < d = 2$), the non-degenerate isotropic $1$-simplices $((0,0), (1,2))$ and $((0,0), (1,3))$ have identical edge norm $0$ yet admit no $\tau$, $O \in \mathrm{SO}_2(\mathbb{Z}/5\mathbb{Z})$, and $\sigma \in S_2$ mapping one to the other.
- **Repair ([SimplexCongruence.lean](Papers/arxiv_0804_4894/SimplexCongruence.lean))**:
  - `simplex_congruence_orthogonalGroup` proves the general statement for all $k, d \in \mathbb{N}$ over any field $F$ with $\mathrm{char}(F) \ne 2$ with $O \in \mathrm{O}_d(F)$ (`Matrix.orthogonalGroup (Fin d) F`), deduced from Witt's extension theorem for arbitrary subspaces (`Matrix.exists_orthogonalGroup_mulVec_eq_of_dotProduct_eq` in `PaperLib.LinearAlgebra.QuadraticForm.WittExtension`).
  - For the paper's main reduction from realized distance triples to $T_3(E)$, `quadNormSq_sub_eq_of_triangleRel` and `card_distanceTriples_le_card_triangleClasses` observe directly that $\mathrm{SO}_2(F)$-congruence preserves ordered pairwise quadratic distances, yielding $|\{(a, b, c) \in F^3 : |T_{a,b,c}(E)| > 0\}| \le |T_3(E)|$ without requiring orientation-reversing congruences.

### 2. Lemma 3.3 (lines 319–335): Omitted zero-frequency term in $\sum_{x \in E} |E \cap S_a(x)|^2$

- **Source statement**: Claims that for sufficiently large $q$, $\sum_{x \in E} |E \cap S_a(x)|^2 \le 8 q |E|$. Writing $|E \cap S_a(x)| = A + B(x)$ with $A = |E| |S_a| q^{-2}$, the proof states that plugging in $A$ leads to a better bound than claimed and bounds only $\sum_{x \in E} |B(x)|^2 \le 4 q |E|$.
- **Why it fails**: Summing the constant main term $A$ over $x \in E$ contributes $|E| A^2 = |E|^3 |S_a|^2 q^{-4} \approx |E|^3 q^{-2}$, which grows faster than $8 q |E|$ whenever $|E| \gg q^{3/2}$.
- **Formal counterexample ([ErrataCounterexamples.lean](Papers/arxiv_0804_4894/ErrataCounterexamples.lean))**:
  - `erratum_lemma_icantasteit_counterexample`: For every threshold $q_0 \in \mathbb{N}$, there exists a prime $p \ge \max(q_0, 11)$ (so $\mathrm{char}(\mathbb{Z}/p\mathbb{Z}) \ne 2$) such that taking $E = (\mathbb{Z}/p\mathbb{Z})^2$ and $a = 1 \ne 0$ gives
    $$\sum_{x \in E} |E \cap S_a(x)|^2 \ge p^2 (p - 1)^2 > 8 p^3 = 8 p |E|.$$
- **Repair ([HingeEstimate.lean](Papers/arxiv_0804_4894/HingeEstimate.lean))**:
  - `sum_card_inter_sphereAt_sq_le` proves that for any finite field $F$ with $\mathrm{char}(F) \ne 2$, any $E \subseteq F^2$, and any $a \ne 0$,
    $$\sum_{x \in E} |E \cap S_a(x)|^2 \le \frac{2 |E|^3 |S_a|^2}{q^4} + 8 q |E|.$$

### 3. Theorem 2.2 (lines 203–205; Section 3, lines 337–349): Omitted $O(|E|^2 / \sqrt{q})$ error term in hinge count

- **Source statement**: States that for $E \subset \mathbb{F}_q^2$ and $a, b \ne 0$,
  $$|\{(x, y, z) \in E^3 : \lVert x - y \rVert = a,\, \lVert x - z \rVert = b\}| = |E|^3 q^{-2} + O(q |E|).$$
- **Why it fails**: Substituting the missing $|E|^3 |S_a|^2 q^{-4}$ contribution from Lemma 3.3 into Cauchy–Schwarz for $R(a, b)$ produces an error bound of order $|E|^2 / \sqrt{q} + q |E|$. In addition, the zero-frequency term $I = |D_a| |E| |S_b| q^{-2}$ already differs from $|E|^3 q^{-2}$ by $O(|E|^2 / \sqrt{q})$ via Theorem 3.1 ($|D_a| = |E|^2 q^{-1} + O(\sqrt{q} |E|)$). When $|E| \asymp q^2$, the $|E|^2 / \sqrt{q} \asymp q^{7/2}$ discrepancy dominates $O(q |E|) = O(q^3)$.
- **Formal counterexample ([ErrataCounterexamples.lean](Papers/arxiv_0804_4894/ErrataCounterexamples.lean), [CircleFourierExtremum.lean](Papers/arxiv_0804_4894/CircleFourierExtremum.lean))**:
  - `erratum_theorem_whatwereallyprove_counterexample`: For every constant $C \in \mathbb{R}$ and threshold $q_0 \in \mathbb{N}$, there exist a prime $p \ge q_0$ ($\mathrm{char}(\mathbb{Z}/p\mathbb{Z}) \ne 2$), a set of $(p + 1)/2$ parallel lines $E = A \times \mathbb{Z}/p\mathbb{Z}$ with $A = \{0, 1, \dots, (p-1)/2\} \subset \mathbb{Z}/p\mathbb{Z}$, and nonzero $a = b \in (\mathbb{Z}/p\mathbb{Z})^\times$ (selected by second-moment extremality of the circle Fourier coefficient $\widehat{S_a}(1, 0)$) satisfying
    $$\bigl|\mathrm{hingeCount}(E, a, b) - |E|^3 / p^2\bigr| > C p |E|.$$
    Specifically, $\mathrm{distCount}(a, E, E) - |E|^2 / p \gg p^{5/2}$, which forces $|\mathrm{hingeCount}(E, a, a) - |E|^3 / p^2| \gg p^{7/2} = \sqrt{p} \cdot p |E|$ by Cauchy–Schwarz.
- **Repair ([HingeEstimate.lean](Papers/arxiv_0804_4894/HingeEstimate.lean), [MainTheorem.lean](Papers/arxiv_0804_4894/MainTheorem.lean))**:
  - `abs_hingeCount_sub_le` proves
    $$\bigl|\mathrm{hingeCount}(E, a, b) - |E|^3 / q^2\bigr| \le \frac{9 |E|^2}{\sqrt{q}} + 6 q |E|.$$
  - `hingeCount_ge_half_of_le` proves that whenever $|E| \ge 36 q \sqrt{q}$ and $a, b \ne 0$, $\mathrm{hingeCount}(E, a, b) \ge \frac{1}{2} |E|^3 / q^2$, so the main asymptotic $\mathrm{hingeCount}(E, a, b) \asymp |E|^3 / q^2$ and Theorem 1.1 remain valid in the full range $|E| \ge C q^{3/2}$.

## Source & Attribution

- **Title**: *An analog of the Furstenberg-Katznelson-Weiss theorem on triangles in sets of positive density in finite field geometries*
- **Author(s)**: David Covert, Derrick Hart, Alex Iosevich, Ignacio Uriarte-Tuero
- **Copyright**: Copyright © 2008 David Covert, Derrick Hart, Alex Iosevich, Ignacio Uriarte-Tuero (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0804.4894 (`arXiv:0804.4894v1`); arXiv math.CO (2008)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Standing assumptions**: Results involving division by `2` or `4`, quadratic Gauss sums, or quadratic characters include the paper's standing odd-characteristic assumption `ringChar F ≠ 2`.
- **Source statement repairs**: Every compiled definition, lemma, proposition, and theorem in `main.tex` (`arXiv:0804.4894v1`) is formalized. Three intermediate statements in the preprint (Lemma 2.1, Lemma 3.3, and Theorem 2.2) fail literally as written; compiling counterexamples and proved repairs restoring the main theorem (`Theorem 1.1` with explicit constants `C = 36` and `c = 1/8`) are provided and detailed in `## Formalization Notes`.

## Module Map (`Papers.arxiv_0804_4894`)

| Module | Main declarations | Source reference (`main.tex`) |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_0804_4894/Defs.lean) | `triangleRel`, `triangleSetoid`, `triangleClasses`, `triangleDistanceSet`, `hingeSet`, `hingeCount`, `twoPointSet`, `sphereAt` | Definitions of $T_3(E)$, $T_{a,b,c}(E)$, hinges, $D_a$, $S_a(x)$ |
| [BourgainExample.lean](Papers/arxiv_0804_4894/BourgainExample.lean) | `parallelogram_identity`, `quadNormSq_sub_eq_sumset`, `bourgainSumset`, `bourgainSet`, `not_midpoint_mem_bourgainSet`, `card_bourgainSet_ge`, `bourgainExample_zmod_prime` | Subsection 1.1 (finite-field Bourgain example) |
| [IntersectingCircles.lean](Papers/arxiv_0804_4894/IntersectingCircles.lean) | `card_inter_sphereAt_le_two`, `card_inter_sphereAt_nonempty_ge` | Lemma 2.3 and Section 7 |
| [FourierAndSpheres.lean](Papers/arxiv_0804_4894/FourierAndSpheres.lean) | `orthogonality`, `fourier_zero`, `plancherel`, `fourier_inversion`, `norm_vecFourier_sphereIndicator_le_rpow`, `abs_card_sphere_sub_pow_le`, `abs_distCount_sub_le`, `abs_distCount_fin_two_sub_le` | Lemma 2.4, Theorem 3.1, Lemma 3.2 (Sections 2.1, 4, 5) |
| [KloostermanBound.lean](Papers/arxiv_0804_4894/KloostermanBound.lean) | `kloostermanSum`, `norm_kloostermanSum_le`, `norm_kloostermanSum_le_all` | Theorem 5.1 (Weil's twisted Kloosterman bound) |
| [SimplexCongruence.lean](Papers/arxiv_0804_4894/SimplexCongruence.lean) | `orthogonalGroup_mem_iff_forall_quadNormSq_mulVec`, `simplex_congruence_orthogonalGroup`, `triangleDistTriple`, `card_distanceTriples_le_card_triangleClasses` | Amended Lemma 2.1 (Section 6) and Eq. (2.1) reduction |
| [HingeEstimate.lean](Papers/arxiv_0804_4894/HingeEstimate.lean) | `sum_card_inter_sphereAt_sq_le`, `abs_hingeCount_sub_le`, `hingeCount_ge_half_of_le` | Amended Lemma 3.3 and Theorem 2.2 (Section 3) |
| [MainTheorem.lean](Papers/arxiv_0804_4894/MainTheorem.lean) | `card_distanceTriples_ge_of_density`, `card_triangleClasses_ge_of_density`, `main_theorem`, `witness_main_triangle_bound` | Theorem 1.1 and Section 2 |
| [SimplexErrata.lean](Papers/arxiv_0804_4894/SimplexErrata.lean) | `erratum_lemma_uptocrap_ordered_zmod3`, `erratum_lemma_uptocrap_unordered_zmod7`, `erratum_lemma_uptocrap_isotropic_zmod5` | Counterexamples to `SO_d` in Lemma 2.1 |
| [CircleFourierExtremum.lean](Papers/arxiv_0804_4894/CircleFourierExtremum.lean) | `exists_max_circle_fourier_zmod_prime`, `norm_exp_geom_sum_half_prime` | Extremal circle Fourier and half-circle sum bounds |
| [ErrataCounterexamples.lean](Papers/arxiv_0804_4894/ErrataCounterexamples.lean) | `erratum_lemma_icantasteit_counterexample`, `erratum_theorem_whatwereallyprove_counterexample` | Counterexamples to Lemma 3.3 and Theorem 2.2 |

## Supporting Library Modules

Two general prerequisite theories used by this formalization are provided in `PaperLib` under standard Lean axioms:

- `PaperLib.LinearAlgebra.QuadraticForm.WittExtension`: Witt's extension theorem for arbitrary (possibly degenerate or isotropic) subspaces of a finite-dimensional nondegenerate quadratic space, together with the orthogonal-group matrix corollary `Matrix.exists_orthogonalGroup_mulVec_eq_of_dotProduct_eq`.
- `PaperLib.NumberTheory.Kloosterman.WeilBound.TwistedBound`: Weil's $2\sqrt{|F|}$ bound for multiplicatively twisted Kloosterman sums (`AddChar.norm_mulCharKloostermanSum_le_two_mul_sqrt_card`), proved via Kummer and Artin–Schreier function-field $L$-series.
