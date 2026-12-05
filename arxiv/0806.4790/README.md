# AMS Without 4-Wise Independence on Product Domains (`arXiv:0806.4790`)

Lean 4 formalization of Vladimir Braverman, Kai-Min Chung, Zhenming Liu, Michael Mitzenmacher, and Rafail Ostrovsky, *"AMS Without 4-Wise Independence on Product Domains"* (`arXiv:0806.4790`).

All compiled definitions, worked examples, figures, lemmas, theorems, corollaries, and structural sharpness remarks in `main.tex` are formalized under `namespace Papers.arxiv_0806_4790` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *AMS Without 4-Wise Independence on Product Domains*
- **Author(s)**: Vladimir Braverman, Kai-Min Chung, Zhenming Liu, Michael Mitzenmacher, Rafail Ostrovsky
- **Copyright**: Copyright © 2008 Vladimir Braverman, Kai-Min Chung, Zhenming Liu, Michael Mitzenmacher, Rafail Ostrovsky (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0806.4790 (`arXiv:0806.4790`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_0806_4790.lean` — Top-level entry point re-exporting all submodules.
- `Papers/arxiv_0806_4790/Defs.lean` — Empirical joint and marginal distributions on `[n]^k`, discrepancy vector `v`, squared and unsquared `ℓ₂` norms, Definition 1 (`IsFourWiseDistinct`, proven equivalent to `Cslib.Probability.IsKWiseIndependentHash 4` for `4 ≤ |X|` and `|Y| = 2`), canonical binary signs (`bitSign`, `bitSignReal`), product sign hash `H`, product AMS sketch `Y`, unbiasedness `𝔼[Y] = ‖v‖²`, `k = 2` discrepancy bound `‖v‖² ≤ 1 / 2`, and exact closed-form constant-vector moments.
- `Papers/arxiv_0806_4790/CaseTwo.lean` — Bounding-rectangle decomposition (`M`, `M⁻¹`), both worked examples (`main.tex:377-387`), exact fiber sizes (`36`, `6`, `6`, `1`), Lemma 1 (`\label{lem:varx}`: `𝔼[Y²] ≤ 9 (𝔼[Y])²` and `Var[Y] ≤ 8 (𝔼[Y])²`), exact valid-quadruple count `|𝒟| = (3 n² - 2 n)²`, sharpness `Var[Y] > 3 (𝔼[Y])²` for `n ≥ 3`, and Figure 1 (`twoDApproxAlg`).
- `Papers/arxiv_0806_4790/GeneralVariance.lean` — Definitions 2–6 (projections `Φ_S`, `Φ_S⁻¹`, pair groups `σ_S(c, d)`, projected hashing `H_S`, hyper-projections `Υ_{S, c}(v)`, pair similarity `~` and dominance `≺`), Lemma 3, diagonalized variance identity, Cauchy–Schwarz chain proving `Var[Y] ≤ (3^k - 1) (𝔼[Y])² ≤ 3^k (𝔼[Y])²` (Lemma 2), and the public counterexample to the literal missing-square typo at `main.tex:512`.
- `Papers/arxiv_0806_4790/Streaming.lean` — Generic median-of-means product-sketch amplification (`productMoM`), Theorem 2, explicit `k`-dimensional trinomial-hash one-pass streaming algorithms (`indepMoM`, `indepMoML2`) with both public-coin (`SpaceLE`) and seed-inclusive encoding bounds, Theorem 1, Corollary 2 (`main.tex:528-534`), and Corollary 1 (`main.tex:198-205`).
- `Papers/arxiv_0806_4790/Witnesses.lean` — Proof that `H` is not 4-wise independent (`main.tex:188`), uniform `Ω(3^k)` variance tightness on constant vectors (`main.tex:515`), concrete non-independent 2-D and 3-D streams, and joint intended-domain non-vacuity witnesses (`witness_joint_nonvacuity`).

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_0806_4790` | Notes |
| :--- | :--- | :--- |
| Main Theorem remark (`main.tex:185-188`) | `productHash`, `productSketch`, `not_isFourWiseDistinct_productHash`, `not_isKWiseIndependentHash_four_productBitHash` | Product sketch `Y` and proof that `H` is never 4-wise independent for `k ≥ 2, n ≥ 2`. |
| Corollary 1 (`main.tex:198-205`) | `indepMoML2`, `corollary_l2_independence`, `corollary_l2_independence_asymptotic` | One-pass `(1 ± ε, δ)` streaming estimator for `‖v‖` via `Real.sqrt` post-processing. |
| Model & discrepancy vector (`main.tex:220-250`) | `empiricalProb`, `marginalProb`, `productMarginalProb`, `independenceDiffVec`, `sqL2Norm`, `l2Norm` | Empirical joint/marginal distributions and `ℓ₂` discrepancy `v` (Eq. `\ref{eqn:alpha}`). |
| Definition 1 (`main.tex:256-260`) | `IsFourWiseDistinct`, `isFourWiseDistinct_of_isKWiseIndependentHash`, `isKWiseIndependentHash_four_of_isFourWiseDistinct` | Literal 4-distinct-point definition proven equivalent to `Cslib.Probability.IsKWiseIndependentHash 4` for `|X| ≥ 4, |Y| = 2`. |
| Figure 1 (`\label{fig:algx}`, `main.tex:304-316`) | `TwoDState`, `twoDApproxAlg`, `state_twoDApproxAlg`, `run_twoDApproxAlg_eq_productSketch`, `run_indepSingleStoredAlg_two_eq_twoDApproxAlg` | One-pass 2-D sketch routine computing `Y` identically to `indepSingleStoredAlg` at `k = 2`. |
| Lemma 1 (`\label{lem:varx}`, `main.tex:324-326`) | `expect_sq_productSketch_two_le`, `variance_productSketch_two_le`, `lemma_varx` | `𝔼[Y] = ‖v‖²`, `𝔼[Y²] ≤ 9 (𝔼[Y])²`, and `Var[Y] ≤ 8 (𝔼[Y])²` via bounding-rectangle fibers. |
| Worked Examples (`main.tex:377-387`) | `BoundingRect`, `boundingRect`, `rectFiber`, `example_nondegenerate_rect`, `example_degenerate_interval` | Exact bounding-rectangle classifications for the non-degenerate and degenerate examples. |
| Sharpness vs. Indyk–McGregor (`main.tex:466-478`) | `card_validQuad2DSet`, `variance_productSketch_two_const_gt_three` | Exact `\|𝒟\| = (3 n² - 2 n)²` and `Var[Y] > 3 (𝔼[Y])²` for `n ≥ 3`, `c ≠ 0`. |
| Theorem 1 (`\label{thm:case2}`, `main.tex:485-501`) | `theorem_case2`, `theorem_case2_asymptotic`, `sqL2Norm_independenceDiffVec_le_half_two` | One-pass `k = 2` streaming algorithm achieving both relative error `ε ‖v‖²` and additive error `ε`. |
| Lemma 2 (`\label{lem:main_lemma}`, `main.tex:512-513`) | `variance_productSketch_le_three_pow_sub_one`, `lemma_main`, `counterexample_lemma_main_literal_l2Norm` | `𝔼[Y] = ‖v‖²` and `Var[Y] ≤ (3^k - 1) (𝔼[Y])² ≤ 3^k (𝔼[Y])²` (see `## Formalization Notes`). |
| Tightness remark (`main.tex:515`) | `variance_productSketch_const`, `variance_productSketch_const_ge_third_three_pow` | Exact uniform-vector variance and `Var[Y] ≥ (1 / 3) 3^k (𝔼[Y])²` for `k ≥ 1, n ≥ 3 k`. |
| Theorem 2 (`\label{tm:main1}`, `main.tex:517-524`) | `productMoMSketch`, `productMoM`, `theorem_main1`, `theorem_main1_asymptotic` | Generic median-of-means amplification in `O(3^k ε⁻² log(1/δ) b)` bits. |
| Corollary 2 (`main.tex:528-534`) | `indepMoM`, `corollary_l2_sq_independence`, `corollary_l2_sq_independence_asymptotic` | One-pass `(1 ± ε, δ)` streaming estimator for `‖v‖²` on `k`-tuples. |
| Definition 2 (`\label{def:projection}`, `main.tex:593-596`) | `projVec`, `invProjVec`, `projVecEquiv` | Coordinate projection `Φ_S` and inverse projection `Φ_S⁻¹`. |
| Definition 3 (`\label{def:pairs projection}`, `main.tex:603-608`) | `pairGroup`, `card_pairGroup`, `productSketchErr_eq_sum_pairGroup` | Pair groups `σ_S(c, d)` of size `n^{\|Sᶜ\|}` and Eq. `\ref{eq:errdecompose}`. |
| Definition 4 (`\label{def:projectedhashing}`, `main.tex:619-622`) | `projHash`, `productHash_mul_eq_projHash_of_mem_pairGroup` | Projected hash `H_S` collapsing `H(p) H(q)` on `σ_S(c, d)`. |
| Definition 5 (`\label{def:hyperproj}`, `main.tex:630-631`) | `hyperProj`, `sum_pairGroup_eq_dotProduct_hyperProj`, `productSketchErr_eq_sum_inner`, `sum_hyperProj_dot_self` | Hyper-projections `Υ_{S, c}(v)`, Eq. `\ref{eq: turn_to_inner_prod}`, and Parseval identity. |
| Definition 6 (`\label{def:similar pairs}`, `main.tex:643-650`) | `AreSimilarPairs`, `DominatedBy`, `domRep`, `domRep_unique`, `card_similarPairs_of_dominatedBy`, `productSketchErr_eq_final` | Similarity `~`, dominance `≺`, class size `2^{\|S\|}`, and Eq. `\ref{eq:final_err}`. |
| Lemma 3 (`\label{lem:vanish}`, `main.tex:668-675`) | `lemma_vanish`, `lemma_vanish_iff`, `variance_productSketch_eq_sum` | Cross-term orthogonality and diagonalized variance identity Eq. `\ref{eq:simplified_var}`. |

## Upstream Library Reuse

This formalization directly reuses canonical probability and streaming interfaces from `CslibFrontier` and `Mathlib`:

- `Cslib.Probability.IsKWiseIndependentHash` and its sign-moment lemmas (`expect_sign_mul_sign`, `expect_sign_mul_sign_mul_sign_mul_sign`, `expect_sum_mul_sign_pow_four`) from `CslibFrontier.Probability.KWiseIndependent` and `CslibFrontier.Probability.KWiseIndependent.TugOfWar`.
- `Cslib.Probability.trinomialPolyHash`, `trinomialStep`, `trinomialDeg`, `isKWiseIndependentHash_trinomialPolyHash`, and logarithmic degree bounds from `CslibFrontier.Probability.KWiseIndependent.Trinomial` for explicit `O(log n)`-seed 4-wise independent coordinate hashes.
- `Cslib.Probability.medianOfMeans` and `dens_abs_medianOfMeans_sub_gt_le` from `CslibFrontier.Probability.MedianOfMeans`.
- `Cslib.Streaming.Algorithm`, `Randomized`, `Algorithm.SpaceLE`, `Randomized.Solves`, `Randomized.SpaceLE`, and `Algorithm.reduce` from `CslibFrontier.Computability.Streaming.Basic`.
- `Fintype.prod_expect`, `Finset.sq_sum_eq_sum_sq_add_sum_offDiag`, and `Cslib.median` from `CslibFrontier.Foundations.Data.Finset.*`.
- `hammingDist` from `Mathlib.InformationTheory.Hamming` and `Finset.sum_mul_sq_le_sq_mul_sq` from `Mathlib.Algebra.Order.Chebyshev`.

## Formalization Notes

- **Lemma 2 (`\label{lem:main_lemma}`, `main.tex:512`, `arXiv:0806.4790`)**: The statement of Lemma 2 writes `E[Y] = ||v||` (missing the exponent `2`), whereas the proof in Section 4.1 (`main.tex:575`) establishes `E[Y] = ||v||^2` and Theorem 2 (`main.tex:521`) estimates `||v||^2`. For `k = 3`, `n = 4`, and the single-entry vector `v` with `v 0 = 2` and `v p = 0` otherwise, `E[Y] = 4 = ||v||^2` while `||v|| = 2`; this discrepancy is formally verified under standard Lean axioms by `Papers.arxiv_0806_4790.counterexample_lemma_main_literal_l2Norm` (with standing hypotheses inhabited on `trinomialSignHash 4` in `Papers.arxiv_0806_4790.witness_joint_nonvacuity`). The repaired statement `E[Y] = ||v||^2` and `Var[Y] ≤ (3^k - 1) (E[Y])^2 ≤ 3^k (E[Y])^2` is proved in `Papers.arxiv_0806_4790.lemma_main` and used for all downstream results (`theorem_main1`, `corollary_l2_sq_independence`, `corollary_l2_independence`).

## Parameter and Scope Notes

- **Theorem 1 (`\label{thm:case2}`, `main.tex:485-501`)**: Because `‖v‖² ≤ 1 / 2` for every 2-D empirical independence discrepancy vector (`sqL2Norm_independenceDiffVec_le_half_two`), `theorem_case2` and `theorem_case2_asymptotic` simultaneously guarantee relative error `|Med - ‖v‖²| ≤ ε ‖v‖²` and literal additive error `|Med - ‖v‖²| ≤ ε` for all `ε, δ ∈ (0, 1)` (with pure `log(1 / δ) (log m + log n)` scaling for `δ ≤ 1 / 2`, `m ≥ 2`, `n ≥ 2`).
- **Corollaries 1 & 2 (`main.tex:198-205`, `main.tex:528-534`)**: Maintaining one copy of the `k`-dimensional independence sketch stores `k` independent 4-wise independent hash seeds on `[n]` together with `k + 1` counters in `[-m, m]` and the stream length, yielding `μ(n, m, k) = O((k + 1)(log m + log n))` bits per copy. Accordingly, `corollary_l2_sq_independence_asymptotic` and `corollary_l2_independence_asymptotic` prove the explicit uniform seed-inclusive bit bound `8448 * (k + 1) * 3^k * ε⁻² * log(1 / δ) * (log m + log n)` for `k ≥ 1`, `n ≥ 2`, `m ≥ 2`, `ε ∈ (0, 1)`, `δ ∈ (0, 1 / 2]` (which matches `O(3^k ε⁻² log(1 / δ) (log m + log n))` for fixed `k` while keeping the linear `k`-dependence explicit uniformly in `k`).
