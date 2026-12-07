# AMS Without 4-Wise Independence on Product Domains (`arXiv:0806.4790`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir Braverman, Kai-Min Chung, Zhenming Liu, Michael Mitzenmacher, and Rafail Ostrovsky, *"AMS Without 4-Wise Independence on Product Domains"* (`arXiv:0806.4790`).

All compiled definitions, worked examples, figures, lemmas, theorems, corollaries, and structural sharpness remarks in `main.tex` are formalized under `namespace Papers.arxiv_0806_4790` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *AMS Without 4-Wise Independence on Product Domains*
- **Author(s)**: Vladimir Braverman, Kai-Min Chung, Zhenming Liu, Michael Mitzenmacher, Rafail Ostrovsky
- **Copyright**: Copyright © 2008 Vladimir Braverman, Kai-Min Chung, Zhenming Liu, Michael Mitzenmacher, Rafail Ostrovsky (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0806.4790 (`arXiv:0806.4790v5`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_0806_4790/Defs.lean` — Empirical joint and marginal distributions on `[n]^k`, discrepancy vector `v`, squared and unsquared `ℓ₂` norms, Definition 1 (`IsFourWiseDistinct`, proven equivalent to `Cslib.Probability.IsKWiseIndependentHash 4` for `4 ≤ |X|` and `|Y| = 2`), canonical binary signs (`bitSign`, `bitSignReal`), product sign hash `H`, product AMS sketch `Y`, unbiasedness `𝔼[Y] = ‖v‖²`, `k = 2` discrepancy bound `‖v‖² ≤ 1 / 2`, and exact closed-form constant-vector moments.
- `Papers/arxiv_0806_4790/CaseTwo.lean` — Bounding-rectangle decomposition (`M`, `M⁻¹`), both worked examples (`main.tex:377-387`), exact fiber sizes (`36`, `6`, `6`, `1`), Lemma 1 (`main.tex:324-326`: `𝔼[Y²] ≤ 9 (𝔼[Y])²` and `Var[Y] ≤ 8 (𝔼[Y])²`), exact valid-quadruple count `|𝒟| = (3 n² - 2 n)²`, sharpness `Var[Y] > 3 (𝔼[Y])²` for `n ≥ 3`, and Figure 1 (`twoDApproxAlg`).
- `Papers/arxiv_0806_4790/GeneralVariance.lean` — Definitions 2–6 (projections `Φ_S`, `Φ_S⁻¹`, pair groups `σ_S(c, d)`, projected hashing `H_S`, hyper-projections `Υ_{S, c}(v)`, pair similarity `~` and dominance `≺`), Lemma 3, diagonalized variance identity, Cauchy–Schwarz chain proving `Var[Y] ≤ (3^k - 1) (𝔼[Y])² ≤ 3^k (𝔼[Y])²` (Lemma 2), and the public counterexample to the literal missing-square typo at `main.tex:512`.
- `Papers/arxiv_0806_4790/Streaming.lean` — Generic median-of-means product-sketch amplification (`productMoM`), Theorem 2, explicit `k`-dimensional trinomial-hash one-pass streaming algorithms (`indepMoM`, `indepMoML2`) with both public-coin (`SpaceLE`) and seed-inclusive encoding bounds, Theorem 1 (`theorem_case2`, `theorem_case2_unrestricted_eps`), Corollary 2 (`main.tex:528-534`), Corollary 1 (`main.tex:198-205`), fixed-`k` big-`O` variants for all `ε > 0`, and the public-coin single-copy lower bound `spaceLE_indepSingleStoredAlg_lower_bound`.
- `Papers/arxiv_0806_4790/Witnesses.lean` — Proof that `H` is not 4-wise independent (`main.tex:188`), uniform `Ω(3^k)` variance tightness on constant vectors (`main.tex:515`), concrete non-independent 2-D and 3-D streams, and joint intended-domain non-vacuity witnesses (`witness_joint_nonvacuity`).

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_0806_4790` | Notes |
| :--- | :--- | :--- |
| Main Theorem remark (`main.tex:185-188`) | `productHash`, `productSketch`, `not_isFourWiseDistinct_productHash`, `not_isKWiseIndependentHash_four_productBitHash` | Product sketch `Y` and proof that `H` is never 4-wise independent for `k ≥ 2, n ≥ 2`. |
| Corollary 1 (`main.tex:198-205`) | `indepMoML2`, `corollary_l2_independence`, `corollary_l2_independence_asymptotic`, `corollary_l2_independence_fixed_k` | One-pass `(1 ± ε, δ)` streaming estimator for `‖v‖` via `Real.sqrt` post-processing. |
| Model & discrepancy vector (`main.tex:220-250`) | `empiricalProb`, `marginalProb`, `productMarginalProb`, `independenceDiffVec`, `sqL2Norm`, `l2Norm` | Empirical joint/marginal distributions and `ℓ₂` discrepancy `v` (Eq. (1), `main.tex:246`). |
| Definition 1 (`main.tex:256-260`) | `IsFourWiseDistinct`, `isFourWiseDistinct_of_isKWiseIndependentHash`, `isKWiseIndependentHash_four_of_isFourWiseDistinct` | Literal 4-distinct-point definition proven equivalent to `Cslib.Probability.IsKWiseIndependentHash 4` for `|X| ≥ 4, |Y| = 2`. |
| Figure 1 (`main.tex:304-316`) | `TwoDState`, `twoDApproxAlg`, `state_twoDApproxAlg`, `run_twoDApproxAlg_eq_productSketch`, `run_indepSingleStoredAlg_two_eq_twoDApproxAlg` | One-pass 2-D sketch routine computing `Y` identically to `indepSingleStoredAlg` at `k = 2`. |
| Lemma 1 (`main.tex:324-326`) | `expect_sq_productSketch_two_le`, `variance_productSketch_two_le`, `lemma_varx` | `𝔼[Y] = ‖v‖²`, `𝔼[Y²] ≤ 9 (𝔼[Y])²`, and `Var[Y] ≤ 8 (𝔼[Y])²` via bounding-rectangle fibers. |
| Worked Examples (`main.tex:377-387`) | `BoundingRect`, `boundingRect`, `rectFiber`, `example_nondegenerate_rect`, `example_degenerate_interval` | Exact bounding-rectangle classifications for the non-degenerate and degenerate examples. |
| Sharpness vs. Indyk–McGregor (`main.tex:466-478`) | `card_validQuad2DSet`, `variance_productSketch_two_const_gt_three` | Exact `\|𝒟\| = (3 n² - 2 n)²` and `Var[Y] > 3 (𝔼[Y])²` for `n ≥ 3`, `c ≠ 0`. |
| Theorem 1 (`main.tex:485-501`) | `theorem_case2`, `theorem_case2_asymptotic`, `theorem_case2_unrestricted_eps`, `sqL2Norm_independenceDiffVec_le_half_two` | One-pass `k = 2` streaming algorithm achieving both relative error `ε ‖v‖²` and additive error `ε`. |
| Lemma 2 (`main.tex:512-513`) | `variance_productSketch_le_three_pow_sub_one`, `lemma_main`, `counterexample_lemma_main_literal_l2Norm` | `𝔼[Y] = ‖v‖²` and `Var[Y] ≤ (3^k - 1) (𝔼[Y])² ≤ 3^k (𝔼[Y])²` (see `## Formalization Notes`). |
| Tightness remark (`main.tex:515`) | `variance_productSketch_const`, `variance_productSketch_const_ge_third_three_pow` | Exact uniform-vector variance and `Var[Y] ≥ (1 / 3) 3^k (𝔼[Y])²` for `k ≥ 1, n ≥ 3 k`. |
| Theorem 2 (`main.tex:517-524`) | `productMoMSketch`, `productMoM`, `theorem_main1`, `theorem_main1_asymptotic` | Generic median-of-means amplification in `O(3^k ε⁻² log(1/δ) b)` bits. |
| Corollary 2 (`main.tex:528-534`) | `indepMoM`, `corollary_l2_sq_independence`, `corollary_l2_sq_independence_asymptotic`, `corollary_l2_sq_independence_fixed_k` | One-pass `(1 ± ε, δ)` streaming estimator for `‖v‖²` on `k`-tuples. |
| Definition 2 (`main.tex:593-596`) | `projVec`, `invProjVec`, `projVecEquiv` | Coordinate projection `Φ_S` and inverse projection `Φ_S⁻¹`. |
| Definition 3 (`main.tex:603-608`) | `pairGroup`, `card_pairGroup`, `productSketchErr_eq_sum_pairGroup` | Pair groups `σ_S(c, d)` of size `n^{\|Sᶜ\|}` and Eq. (5) (`main.tex:611`). |
| Definition 4 (`main.tex:619-622`) | `projHash`, `productHash_mul_eq_projHash_of_mem_pairGroup` | Projected hash `H_S` collapsing `H(p) H(q)` on `σ_S(c, d)`. |
| Definition 5 (`main.tex:630-631`) | `hyperProj`, `sum_pairGroup_eq_dotProduct_hyperProj`, `productSketchErr_eq_sum_inner`, `sum_hyperProj_dot_self` | Hyper-projections `Υ_{S, c}(v)`, Eq. (7) (`main.tex:634`), and Parseval identity. |
| Definition 6 (`main.tex:643-650`) | `AreSimilarPairs`, `DominatedBy`, `domRep`, `domRep_unique`, `card_similarPairs_of_dominatedBy`, `productSketchErr_eq_final` | Similarity `~`, dominance `≺`, class size `2^{\|S\|}`, and Eq. (8) (`main.tex:653`). |
| Lemma 3 (`main.tex:668-675`) | `lemma_vanish`, `lemma_vanish_iff`, `variance_productSketch_eq_sum` | Cross-term orthogonality and diagonalized variance identity Eq. (10) (`main.tex:678`). |

## Upstream Library Reuse

This formalization directly reuses canonical probability and streaming interfaces from `CslibFrontier` and `Mathlib`:

- `Cslib.Probability.IsKWiseIndependentHash` and its sign-moment lemmas (`expect_sign_mul_sign`, `expect_sign_mul_sign_mul_sign_mul_sign`, `expect_sum_mul_sign_pow_four`) from `CslibFrontier.Probability.KWiseIndependent` and `CslibFrontier.Probability.KWiseIndependent.TugOfWar`.
- `Cslib.Probability.trinomialPolyHash`, `trinomialStep`, `trinomialDeg`, `isKWiseIndependentHash_trinomialPolyHash`, and logarithmic degree bounds from `CslibFrontier.Probability.KWiseIndependent.Trinomial` for explicit `O(log n)`-seed 4-wise independent coordinate hashes.
- `Cslib.Probability.medianOfMeans` and `dens_abs_medianOfMeans_sub_gt_le` from `CslibFrontier.Probability.MedianOfMeans`.
- `Cslib.Streaming.Algorithm`, `Randomized`, `Algorithm.SpaceLE`, `Randomized.Solves`, `Randomized.SpaceLE`, and `Algorithm.reduce` from `CslibFrontier.Computability.Streaming.Basic`.
- `Fintype.prod_expect`, `Finset.sq_sum_eq_sum_sq_add_sum_offDiag`, and `Cslib.median` from `CslibFrontier.Foundations.Data.Finset.*`.
- `hammingDist` from `Mathlib.InformationTheory.Hamming` and `Finset.sum_mul_sq_le_sq_mul_sq` from `Mathlib.Algebra.Order.Chebyshev`.

## Formalization Notes

- **Lemma 2 (`main.tex:512`, `arXiv:0806.4790`)**: The statement of Lemma 2 writes `E[Y] = ||v||` (missing the exponent `2`), whereas the proof in Section 4.1 (`main.tex:575`) establishes `E[Y] = ||v||^2` and Theorem 2 (`main.tex:521`) estimates `||v||^2`. For `k = 3`, `n = 4`, and the single-entry vector `v` with `v 0 = 2` and `v p = 0` otherwise, `E[Y] = 4 = ||v||^2` while `||v|| = 2`; this discrepancy is formally verified under standard Lean axioms by `Papers.arxiv_0806_4790.counterexample_lemma_main_literal_l2Norm` (with standing hypotheses inhabited on `trinomialSignHash 4` in `Papers.arxiv_0806_4790.witness_joint_nonvacuity`). The repaired statement `E[Y] = ||v||^2` and `Var[Y] ≤ (3^k - 1) (E[Y])^2 ≤ 3^k (E[Y])^2` is proved in `Papers.arxiv_0806_4790.lemma_main` and used for all downstream results (`theorem_main1`, `corollary_l2_sq_independence`, `corollary_l2_independence`).
- **Corollaries 1 & 2 (`main.tex:198-205`, `main.tex:528-534`) — uniform vs. fixed-`k` space complexity**: Maintaining one copy of the `k`-dimensional independence sketch stores `k` independent 4-wise independent hash seeds on `[n]` together with `k + 1` counters in `[-m, m]` and the stream length, yielding `μ(n, m, k) = O((k + 1)(log m + log n))` bits per copy. Even with free public randomness (without storing hash seeds), `spaceLE_indepSingleStoredAlg_lower_bound` and `spaceLE_indepSingleStoredAlg_log_lower_bound` formally verify that for `n ≥ 2` a single copy of `indepSingleStoredAlg` reaches at least `(m + 1)^k` distinct memory states on streams of length at most `m`, forcing `b ≥ k log₂(m + 1)` bits per copy; hence the printed `O(3^k ε⁻² log(1 / δ) (log m + log n))` bound cannot hold uniformly in `k` for this algorithm. Accordingly:
  - Uniformly in `k ≥ 1`, `corollary_l2_sq_independence_asymptotic` and `corollary_l2_independence_asymptotic` prove the explicit seed-inclusive bit bound `8448 * (k + 1) * 3^k * ε⁻² * log(1 / δ) * (log m + log n)` (while `theorem_main1` preserves the exact `3^k` factor relative to `μ`).
  - For every **fixed** `k ≥ 1`, `corollary_l2_sq_independence_fixed_k` and `corollary_l2_independence_fixed_k` prove the exact big-`O` form `∃ C > 0, ∀ n ≥ 2, m ≥ 2, ε > 0, δ ∈ (0, 1 / 2], ... B ≤ C * 3^k * ε⁻² * log(1 / δ) * (log m + log n)` (with `C = 8448 * (k + 1)`), matching the printed statement of Corollaries 1 and 2.

## Parameter and Scope Notes

- **Theorem 1 (`main.tex:485-501`) and Corollaries 1 & 2 (`main.tex:198-205`, `main.tex:528-534`) parameter regime**:
  - `Theorem 2` (`main.tex:518`) explicitly specifies `ε, δ ∈ (0, 1)`.
  - `Theorem 1` (`main.tex:485`), `Corollary 1` (`main.tex:198`), and `Corollary 2` (`main.tex:528`) state `∀ ε > 0, δ > 0` with `O(ε⁻² log(1 / δ) (log m + log n))` space. When `δ ≥ 1`, `log(1 / δ) ≤ 0` (making any positive `log(1 / δ)` bit bound impossible for `δ > 1`, while failure probability `≤ 1 ≤ δ` is vacuous); when `n = 1` or `m = 1`, `log 1 = 0`. Thus the pure `log(1 / δ) (log m + log n)` scaling holds in the standard asymptotic regime `δ ∈ (0, 1 / 2]` and `n, m ≥ 2` (with `log(1 / δ) + 1` and `log(m + 2) + log(n + 2)` covering all `δ ∈ (0, 1)` and `n, m ≥ 0`).
  - For `ε ≥ 1` (with `n, m ≥ 2`, `δ ∈ (0, 1 / 2]`, and `k ≥ 1`), the `0`-bit deterministic zero estimator satisfies the relative-error bound (and, since `‖v‖² ≤ 1 / 2` for `k = 2` by `sqL2Norm_independenceDiffVec_le_half_two`, the additive bound `|0 - ‖v‖²| ≤ ε` in Theorem 1 as well), so `theorem_case2_unrestricted_eps`, `corollary_l2_sq_independence_fixed_k`, and `corollary_l2_independence_fixed_k` cover all `ε > 0` without requiring `ε < 1`.
  - For `k = 2`, `theorem_case2` and `theorem_case2_asymptotic` simultaneously guarantee relative error `|Med - ‖v‖²| ≤ ε ‖v‖²` and literal additive error `|Med - ‖v‖²| ≤ ε`.
