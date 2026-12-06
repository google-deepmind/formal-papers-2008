module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jakub Onufry Wojtaszczyk,
"The square negative correlation property for generalized Orlicz balls",
arXiv:0803.0433 (v1), https://arxiv.org/abs/0803.0433. Original paper copyright
(c) 2008 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_0803_0433.Defs

import Papers.arxiv_0803_0433.OrliczBalls
import PaperLib.Geometry.Convex.UnconditionalConvex.CentralLimit
import PaperLib.Geometry.Convex.UnconditionalConvex.MomentBound

/-!
# Concentration of the Euclidean Norm and Central Limit Property for Generalized Orlicz Balls

This module formalizes Section 4 (*The consequences*) of Jakub Onufry Wojtaszczyk's paper
*"The square negative correlation property for generalized Orlicz balls"* (`arXiv:0803.0433v1`),
deducing radial norm concentration and quantitative one-dimensional normal approximation for
isotropic generalized Orlicz balls $K \subseteq \mathbb{R}^n$ from the square negative correlation
inequality $\mathrm{cov}_{\mu_K}(X_i^2, X_j^2) \le 0$:

- **Coordinate and Euclidean fourth-moment bounds and radial variance bound**:
  combining symmetric log-concave fourth-moment comparison $\mathbb{E}_K[X_i^4] \le 6 L_K^4$ with
  pairwise nonpositive square covariances yields
  $n^2 L_K^4 \le \mathbb{E}_K[\|X\|^4] \le (n^2 + 5n) L_K^4$,
  $\mathrm{Var}_K(\|X\|^2) \le 5 n L_K^4$, and the universal radial variance bound
  $\sigma_K \le \sqrt{5}$
  (`Papers.arxiv_0803_0433.radialVarianceParam_le_sqrt_five_of_isGeneralizedOrliczBall`).
- **Chebyshev thin-shell deviation bounds and $\varepsilon$-norm concentration**:
  for every $t > 0$ in dimension $n \ge 1$,
  $\mathbb{P}_K(|\|X\|^2 / n - L_K^2| \ge t) \le 5 L_K^4 / (n t^2)$ and
  $\mathbb{P}_K(|\|X\| / \sqrt{n} - L_K| \ge t) \le 5 L_K^2 / (n t^2)$, confirming the
  $\varepsilon$-concentration property `Papers.arxiv_0803_0433.IsNormConcentrated` with
  $\varepsilon = \sqrt{5}\, n^{-1/3}$.
- **Quantitative Central Limit Property for one-dimensional projections**:
  for the marginal probability density `Papers.arxiv_0803_0433.projDensity K θ` ($g_\theta$) of
  $\langle X, \theta\rangle$ along any unit vector $\theta \in S^{n-1}$ and the centered Gaussian
  density $g$ of variance $L_K^2$, the integrated Kolmogorov distance satisfies
  $\sup_{t \in \mathbb{R}} \bigl|\int_{-\infty}^t (g_\theta(s) - g(s))\,ds\bigr|
    \le c\, \|\theta\|_3^{3/2}$
  with explicit absolute constant $c = 214$.
- **Three-dimensional heterogeneous isotropic generalized Orlicz witness**:
  `Papers.arxiv_0803_0433.exists_heterogeneous_isotropic_generalizedOrliczBall_three` constructs
  a genuinely non-$\ell_p$ isotropic generalized Orlicz ball in $\mathbb{R}^3$ from Young functions
  of distinct polynomial growth degrees $(2, 4, 6)$ satisfying all Section 3 and Section 4
  conclusions simultaneously.

## Main declarations

All declarations live in `namespace Papers.arxiv_0803_0433`:
- **Fourth-moment & radial variance bounds**:
  `integral_coord_pow_four_le_six_mul_of_isGeneralizedOrliczBall`,
  `integral_norm_pow_four_le_sum_coord_pow_four_add`,
  `integral_norm_pow_four_bounds_of_isGeneralizedOrliczBall`,
  `variance_norm_sq_le_five_mul_of_isGeneralizedOrliczBall`,
  `radialVarianceParam_le_sqrt_five_of_isGeneralizedOrliczBall`.
- **Euclidean norm deviation & $\varepsilon$-concentration**:
  `measureReal_abs_norm_sq_div_sub_ge_le_of_isGeneralizedOrliczBall`,
  `measureReal_abs_norm_div_sqrt_sub_ge_le_of_isGeneralizedOrliczBall`,
  `norm_sq_and_norm_deviation_le_of_isGeneralizedOrliczBall`,
  `isNormConcentrated_sqrt_five_mul_rpow_neg_third_of_isGeneralizedOrliczBall`.
- **Projection density & Central Limit Property**:
  `projDensity`, `projDensity_def`, `projDensity_nonneg`,
  `hasPDF_inner_of_isGeneralizedOrliczBall`, `integrableOn_Iic_projDensity`,
  `setIntegral_Iic_projDensity_eq_measureReal`,
  `abs_setIntegral_projDensity_sub_gaussianPDFReal_le_of_isGeneralizedOrliczBall`,
  `bddAbove_range_abs_setIntegral_projDensity_sub_gaussianPDFReal`,
  `sSup_abs_setIntegral_projDensity_sub_gaussianPDFReal_le_of_isGeneralizedOrliczBall`,
  `exists_const_sSup_abs_setIntegral_projDensity_sub_gaussianPDFReal_le`.
- **Heterogeneous 3D isotropic Orlicz witness**:
  `exists_heterogeneous_isotropic_generalizedOrliczBall_three`.

## Source correspondence

`main.tex` (Section 4, lines 294–317):
- Theorem 4.1 (fourth-moment bounds and $\sigma_K \le \sqrt{5}$, lines 298–305):
  `integral_coord_pow_four_le_six_mul_of_isGeneralizedOrliczBall`,
  `integral_norm_pow_four_le_sum_coord_pow_four_add`,
  `integral_norm_pow_four_bounds_of_isGeneralizedOrliczBall`,
  `variance_norm_sq_le_five_mul_of_isGeneralizedOrliczBall`,
  `radialVarianceParam_le_sqrt_five_of_isGeneralizedOrliczBall`.
- Corollary 4.2 and $\varepsilon$-concentration with $\varepsilon = \sqrt{5}\, n^{-1/3}$
  (lines 307–313):
  `measureReal_abs_norm_sq_div_sub_ge_le_of_isGeneralizedOrliczBall`,
  `measureReal_abs_norm_div_sqrt_sub_ge_le_of_isGeneralizedOrliczBall`,
  `norm_sq_and_norm_deviation_le_of_isGeneralizedOrliczBall`,
  `isNormConcentrated_sqrt_five_mul_rpow_neg_third_of_isGeneralizedOrliczBall`.
- Corollary 4.3 (projection density $g_\theta$ and quantitative normal approximation,
  lines 315–316):
  `projDensity`, `hasPDF_inner_of_isGeneralizedOrliczBall`,
  `integrableOn_Iic_projDensity`, `setIntegral_Iic_projDensity_eq_measureReal`,
  `abs_setIntegral_projDensity_sub_gaussianPDFReal_le_of_isGeneralizedOrliczBall`,
  `sSup_abs_setIntegral_projDensity_sub_gaussianPDFReal_le_of_isGeneralizedOrliczBall`,
  `exists_const_sSup_abs_setIntegral_projDensity_sub_gaussianPDFReal_le`.
-/

public section

noncomputable section

open Convex MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_0803_0433

/-! ### 1. Fourth-Moment Bounds, Norm-Squared Variance, and $\sigma_K \le \sqrt{5}$ -/

private lemma isLogConcaveMeasure_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K) :
    IsLogConcaveMeasure (uniformBodyMeasure K) :=
  let hbody := hK.isConvexBody
  isLogConcaveMeasure_uniformBodyMeasure hbody.convex hbody.isCompact hbody.nonempty_interior

private lemma integrable_coord_pow_four_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K) (i : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) ^ 4) (uniformBodyMeasure K) := by
  have hbody := hK.isConvexBody
  have hfin : IsFiniteMeasure (uniformBodyMeasure K) :=
    PaperLib.Convex.isFiniteMeasure_uniformBodyMeasure_of_isBounded hbody.isBounded
  exact (memLp_two_comp_coord_of_even_monotoneOn hbody.measurableSet hbody.isBounded i
    (fun t ↦ by ring) (fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab 4)).integrable one_le_two

private lemma isotropicConstant_pos_of_isGeneralizedOrliczBall {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) : 0 < isotropicConstant K := by
  have hfinrank : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rwa [finrank_euclideanSpace_fin]
  exact hiso.isotropicConstant_pos hfinrank hK.isConvexBody.volume_ne_top
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact hK.isCompact)

/-- **Coordinate fourth-moment bound on isotropic generalized Orlicz balls**: for any isotropic
generalized Orlicz ball $K \subseteq \mathbb{R}^n$ and any coordinate index $i$,
$$\mathbb{E}_{\mu_K}[X_i^4] \le 6 L_K^4.$$ -/
theorem integral_coord_pow_four_le_six_mul_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) (i : Fin n) :
    ∫ x, (x i) ^ 4 ∂(uniformBodyMeasure K) ≤ 6 * (isotropicConstant K) ^ 4 :=
  hK.isUnconditional.integral_uniformBodyMeasure_coord_pow_four_le_six_mul hK.isConvexBody hiso i

/-- **Expansion bound for the fourth Euclidean moment on isotropic generalized Orlicz balls**:
for any isotropic generalized Orlicz ball $K \subseteq \mathbb{R}^n$, square negative correlation of
distinct coordinates implies
$$\mathbb{E}_{\mu_K}[\|X\|^4] \le \sum_{i=1}^n \mathbb{E}_{\mu_K}[X_i^4] + n(n - 1) L_K^4.$$ -/
theorem integral_norm_pow_four_le_sum_coord_pow_four_add {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) :
    ∫ x, ‖x‖ ^ 4 ∂(uniformBodyMeasure K) ≤
      (∑ i : Fin n, ∫ x, (x i) ^ 4 ∂(uniformBodyMeasure K)) +
        (n : ℝ) * ((n : ℝ) - 1) * (isotropicConstant K) ^ 4 := by
  have hbody := hK.isConvexBody
  have hfin : IsFiniteMeasure (uniformBodyMeasure K) :=
    PaperLib.Convex.isFiniteMeasure_uniformBodyMeasure_of_isBounded hbody.isBounded
  have hLp2 (i : Fin n) : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) ^ 2) 2
      (uniformBodyMeasure K) :=
    memLp_two_comp_coord_of_even_monotoneOn hbody.measurableSet hbody.isBounded i
      (fun t ↦ neg_sq t) (fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha hab 2)
  have hint_prod (i j : Fin n) :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) ^ 2 * (x j) ^ 2)
        (uniformBodyMeasure K) := (hLp2 i).integrable_mul (hLp2 j)
  have hnorm4 (x : EuclideanSpace ℝ (Fin n)) :
      ‖x‖ ^ 4 = ∑ i : Fin n, ∑ j : Fin n, (x i) ^ 2 * (x j) ^ 2 := by
    calc ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
      _ = (∑ i : Fin n, (x i) ^ 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      _ = ∑ i : Fin n, ∑ j : Fin n, (x i) ^ 2 * (x j) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
  simp_rw [hnorm4]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
  have hrow (i : Fin n) : ∫ x, (∑ j : Fin n, (x i) ^ 2 * (x j) ^ 2) ∂(uniformBodyMeasure K) ≤
      (∫ x, (x i) ^ 4 ∂(uniformBodyMeasure K)) +
        ((n : ℝ) - 1) * (isotropicConstant K) ^ 4 := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∫ x, (x i) ^ 2 * (x i) ^ 2 ∂(uniformBodyMeasure K) =
        ∫ x, (x i) ^ 4 ∂(uniformBodyMeasure K) :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
    have hoff : ∑ j ∈ Finset.univ.erase i,
          ∫ x, (x i) ^ 2 * (x j) ^ 2 ∂(uniformBodyMeasure K) ≤
        ∑ _j ∈ Finset.univ.erase i, (isotropicConstant K) ^ 4 :=
      Finset.sum_le_sum fun j hj ↦
        (integral_sq_coord_mul_le_of_isGeneralizedOrliczBall hK
          (Finset.ne_of_mem_erase hj).symm).trans_eq <| by
          open PaperLib.Convex.IsIsotropic in
          rw [integral_uniformBodyMeasure_coord_sq_eq_isotropicConstant_sq hK.isCompact hiso i,
            integral_uniformBodyMeasure_coord_sq_eq_isotropicConstant_sq hK.isCompact hiso j]
          ring
    have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
      have hi1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hi1, Nat.cast_one]
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hoff
    linarith
  calc ∑ i : Fin n, ∫ x, (∑ j : Fin n, (x i) ^ 2 * (x j) ^ 2) ∂(uniformBodyMeasure K)
      ≤ ∑ i : Fin n, ((∫ x, (x i) ^ 4 ∂(uniformBodyMeasure K)) +
          ((n : ℝ) - 1) * (isotropicConstant K) ^ 4) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : Fin n, ∫ x, (x i) ^ 4 ∂(uniformBodyMeasure K)) +
          (n : ℝ) * ((n : ℝ) - 1) * (isotropicConstant K) ^ 4 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-- **Squared-norm variance bound on isotropic generalized Orlicz balls**: for any isotropic
generalized Orlicz ball $K \subseteq \mathbb{R}^n$,
$$\mathrm{Var}_{\mu_K}(\|X\|^2) \le 5 n L_K^4.$$ -/
theorem variance_norm_sq_le_five_mul_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) :
    ProbabilityTheory.variance (fun x ↦ ‖x‖ ^ 2) (uniformBodyMeasure K) ≤
      5 * (n : ℝ) * (isotropicConstant K) ^ 4 := by
  have hprob := (isLogConcaveMeasure_of_isGeneralizedOrliczBall hK).isProbabilityMeasure
  exact PaperLib.ProbabilityTheory.variance_norm_sq_le_five_mul
    (integrable_coord_pow_four_of_isGeneralizedOrliczBall hK)
    (PaperLib.Convex.IsIsotropic.integral_uniformBodyMeasure_coord_sq_eq_isotropicConstant_sq
      hK.isCompact hiso)
    (integral_coord_pow_four_le_six_mul_of_isGeneralizedOrliczBall hK hiso)
    (fun _ _ hij ↦ covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall hK hij)

/-- **Two-sided fourth-moment sandwich for the Euclidean norm on isotropic generalized Orlicz
balls**: for every isotropic generalized Orlicz ball $K \subseteq \mathbb{R}^n$,
$$n^2 L_K^4 \le \mathbb{E}_{\mu_K}[\|X\|^4] \le (n^2 + 5n) L_K^4.$$ -/
theorem integral_norm_pow_four_bounds_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) :
    (n : ℝ) ^ 2 * (isotropicConstant K) ^ 4 ≤ ∫ x, ‖x‖ ^ 4 ∂(uniformBodyMeasure K) ∧
      ∫ x, ‖x‖ ^ 4 ∂(uniformBodyMeasure K) ≤
        ((n : ℝ) ^ 2 + 5 * (n : ℝ)) * (isotropicConstant K) ^ 4 := by
  have hlc := isLogConcaveMeasure_of_isGeneralizedOrliczBall hK
  have hprob : IsProbabilityMeasure (uniformBodyMeasure K) := hlc.isProbabilityMeasure
  have hLp_norm_sq : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) 2
      (uniformBodyMeasure K) :=
    (memLp_two_iff_integrable_sq (continuous_norm.pow 2).aestronglyMeasurable).mpr
      ((hlc.integrable_norm_pow 4).congr (ae_of_all _ fun _ ↦ by simp only [Pi.pow_apply]; ring))
  have hvar_eq : ProbabilityTheory.variance (fun x ↦ ‖x‖ ^ 2) (uniformBodyMeasure K) =
      (∫ x, ‖x‖ ^ 4 ∂(uniformBodyMeasure K)) - (n : ℝ) ^ 2 * (isotropicConstant K) ^ 4 := by
    rw [ProbabilityTheory.variance_eq_sub hLp_norm_sq,
      PaperLib.Convex.IsIsotropic.integral_uniformBodyMeasure_norm_sq hK.isCompact hiso]
    have h4 : ∫ x, (((fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ^ 2) x)
        ∂(uniformBodyMeasure K) = ∫ x, ‖x‖ ^ 4 ∂(uniformBodyMeasure K) :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [Pi.pow_apply]; ring)
    rw [h4]; ring
  have hvar_nn := ProbabilityTheory.variance_nonneg (fun x ↦ ‖x‖ ^ 2) (uniformBodyMeasure K)
  have hvar_le := variance_norm_sq_le_five_mul_of_isGeneralizedOrliczBall hK hiso
  exact ⟨by linarith, by linarith⟩

/-- **Universal radial variance bound $\sigma_K \le \sqrt{5}$ for isotropic generalized Orlicz
balls**: every isotropic generalized Orlicz ball $K \subseteq \mathbb{R}^n$ satisfies
`Papers.arxiv_0803_0433.radialVarianceParam K ≤ √5`. -/
theorem radialVarianceParam_le_sqrt_five_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) :
    radialVarianceParam K ≤ √5 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [radialVarianceParam_def]
    simp only [Nat.cast_zero, zero_mul, div_zero, Real.sqrt_zero]
    positivity
  · have hL : 0 < isotropicConstant K :=
      isotropicConstant_pos_of_isGeneralizedOrliczBall hn hK hiso
    have hden : 0 < (n : ℝ) * (isotropicConstant K) ^ 4 :=
      mul_pos (Nat.cast_pos.mpr hn) (pow_pos hL 4)
    rw [radialVarianceParam_def]
    refine Real.sqrt_le_sqrt ((div_le_iff₀ hden).mpr ?_)
    calc ProbabilityTheory.variance (fun x ↦ ‖x‖ ^ 2) (uniformBodyMeasure K)
        ≤ 5 * (n : ℝ) * (isotropicConstant K) ^ 4 :=
          variance_norm_sq_le_five_mul_of_isGeneralizedOrliczBall hK hiso
      _ = 5 * ((n : ℝ) * (isotropicConstant K) ^ 4) := by ring

/-! ### 2. Chebyshev Deviation Tail Bounds and $\varepsilon$-Norm Concentration -/

/-- **Deviation tail bound for $\|X\|^2 / n$ on isotropic generalized Orlicz balls**: for every
isotropic generalized Orlicz ball $K \subseteq \mathbb{R}^n$ ($n \ge 1$) and every $t > 0$,
$$\mathbb{P}_K\Bigl(\bigl|\|X\|^2 / n - L_K^2\bigr| \ge t\Bigr) \le \frac{5 L_K^4}{n t^2}.$$ -/
theorem measureReal_abs_norm_sq_div_sub_ge_le_of_isGeneralizedOrliczBall {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) {t : ℝ} (ht : 0 < t) :
    (uniformBodyMeasure K).real {x | t ≤ |‖x‖ ^ 2 / (n : ℝ) - (isotropicConstant K) ^ 2|} ≤
      5 * (isotropicConstant K) ^ 4 / ((n : ℝ) * t ^ 2) := by
  have hprob := (isLogConcaveMeasure_of_isGeneralizedOrliczBall hK).isProbabilityMeasure
  exact PaperLib.ProbabilityTheory.measureReal_abs_norm_sq_div_sub_ge_le hn
    (integrable_coord_pow_four_of_isGeneralizedOrliczBall hK)
    (PaperLib.Convex.IsIsotropic.integral_uniformBodyMeasure_coord_sq_eq_isotropicConstant_sq
      hK.isCompact hiso)
    (integral_coord_pow_four_le_six_mul_of_isGeneralizedOrliczBall hK hiso)
    (fun _ _ hij ↦ covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall hK hij) ht

/-- **Thin-shell deviation tail bound for $\|X\| / \sqrt{n}$ on isotropic generalized Orlicz
balls**: for every isotropic generalized Orlicz ball $K \subseteq \mathbb{R}^n$ ($n \ge 1$) and
every $t > 0$,
$$\mathbb{P}_K\Bigl(\bigl|\|X\| / \sqrt{n} - L_K\bigr| \ge t\Bigr) \le \frac{5 L_K^2}{n t^2}.$$ -/
theorem measureReal_abs_norm_div_sqrt_sub_ge_le_of_isGeneralizedOrliczBall {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) {t : ℝ} (ht : 0 < t) :
    (uniformBodyMeasure K).real {x | t ≤ |‖x‖ / √(n : ℝ) - isotropicConstant K|} ≤
      5 * (isotropicConstant K) ^ 2 / ((n : ℝ) * t ^ 2) := by
  have hprob := (isLogConcaveMeasure_of_isGeneralizedOrliczBall hK).isProbabilityMeasure
  exact PaperLib.ProbabilityTheory.measureReal_abs_norm_div_sqrt_sub_ge_le hn
    (isotropicConstant_pos_of_isGeneralizedOrliczBall hn hK hiso)
    (integrable_coord_pow_four_of_isGeneralizedOrliczBall hK)
    (PaperLib.Convex.IsIsotropic.integral_uniformBodyMeasure_coord_sq_eq_isotropicConstant_sq
      hK.isCompact hiso)
    (integral_coord_pow_four_le_six_mul_of_isGeneralizedOrliczBall hK hiso)
    (fun _ _ hij ↦ covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall hK hij) ht

/-- **Combined squared-norm and Euclidean-norm deviation inequalities on isotropic generalized
Orlicz balls**: for every isotropic generalized Orlicz ball $K \subseteq \mathbb{R}^n$ ($n \ge 1$)
and every $t > 0$, both $\mathbb{P}_K(|\|X\|^2 / n - L_K^2| \ge t) \le 5 L_K^4 / (n t^2)$ and
$\mathbb{P}_K(|\|X\| / \sqrt{n} - L_K| \ge t) \le 5 L_K^2 / (n t^2)$ hold simultaneously. -/
theorem norm_sq_and_norm_deviation_le_of_isGeneralizedOrliczBall {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) {t : ℝ} (ht : 0 < t) :
    (uniformBodyMeasure K).real {x | t ≤ |‖x‖ ^ 2 / (n : ℝ) - (isotropicConstant K) ^ 2|} ≤
        5 * (isotropicConstant K) ^ 4 / ((n : ℝ) * t ^ 2) ∧
      (uniformBodyMeasure K).real {x | t ≤ |‖x‖ / √(n : ℝ) - isotropicConstant K|} ≤
        5 * (isotropicConstant K) ^ 2 / ((n : ℝ) * t ^ 2) :=
  ⟨measureReal_abs_norm_sq_div_sub_ge_le_of_isGeneralizedOrliczBall hn hK hiso ht,
    measureReal_abs_norm_div_sqrt_sub_ge_le_of_isGeneralizedOrliczBall hn hK hiso ht⟩

/-- **$\varepsilon$-norm concentration for isotropic generalized Orlicz balls**: in every dimension
$n \ge 1$, any isotropic generalized Orlicz ball $K \subseteq \mathbb{R}^n$ satisfies
`Papers.arxiv_0803_0433.IsNormConcentrated` with $\varepsilon = \sqrt{5}\, n^{-1/3}$. -/
theorem isNormConcentrated_sqrt_five_mul_rpow_neg_third_of_isGeneralizedOrliczBall
    {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsGeneralizedOrliczBall K) (hiso : IsIsotropic K) :
    IsNormConcentrated K (√5 * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
  rw [isNormConcentrated_iff]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set r : ℝ := (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
  set ε : ℝ := √5 * r
  have hε_pos : 0 < ε := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hr_pos
  have hL_pos : 0 < isotropicConstant K :=
    isotropicConstant_pos_of_isGeneralizedOrliczBall hn hK hiso
  have htail := measureReal_abs_norm_div_sqrt_sub_ge_le_of_isGeneralizedOrliczBall hn hK hiso
    (mul_pos hε_pos hL_pos)
  have hr_sq : (n : ℝ) * ε ^ 2 = 5 / r := by
    dsimp only [ε, r]
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast (_ ^ _) 2,
      ← Real.rpow_mul hn_pos.le,
      show -(1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = -(2 / 3 : ℝ) by push_cast; norm_num]
    calc (n : ℝ) * (5 * (n : ℝ) ^ (-(2 / 3 : ℝ)))
        = 5 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = 5 * (n : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num
      _ = 5 / (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [Real.rpow_neg hn_pos.le, div_inv_eq_mul]
  have hsimp : 5 * (isotropicConstant K) ^ 2 / ((n : ℝ) * (ε * isotropicConstant K) ^ 2) = r := by
    rw [mul_pow, ← mul_assoc, hr_sq]
    field_simp [hL_pos.ne', hr_pos.ne']
  have hr_le : r ≤ ε := by
    dsimp only [ε]
    exact le_mul_of_one_le_left hr_pos.le (Real.one_le_sqrt.mpr (by norm_num))
  exact (htail.trans_eq hsimp).trans hr_le

/-! ### 3. One-Dimensional Projection Density and Quantitative Central Limit Property -/

/-- The real-valued **one-dimensional marginal projection density** $g_\theta \colon \mathbb{R} \to
\mathbb{R}$ of the linear functional $x \mapsto \langle x, \theta\rangle$ under
`Convex.uniformBodyMeasure K` with respect to Lebesgue measure on $\mathbb{R}$. -/
@[expose] noncomputable def projDensity {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  (MeasureTheory.pdf (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, θ⟫)
    (uniformBodyMeasure K) MeasureTheory.volume s).toReal

/-- Definitional unfolding of `Papers.arxiv_0803_0433.projDensity`. -/
theorem projDensity_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    projDensity K θ s =
      (MeasureTheory.pdf (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, θ⟫)
        (uniformBodyMeasure K) MeasureTheory.volume s).toReal := rfl

/-- The projection density `Papers.arxiv_0803_0433.projDensity K θ` is everywhere nonnegative. -/
theorem projDensity_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    0 ≤ projDensity K θ s := ENNReal.toReal_nonneg

/-- For every generalized Orlicz ball $K \subseteq \mathbb{R}^n$ and every nonzero vector
$\theta \ne 0$, the linear projection $x \mapsto \langle x, \theta\rangle$ admits a probability
density function with respect to Lebesgue measure under `Convex.uniformBodyMeasure K`. -/
theorem hasPDF_inner_of_isGeneralizedOrliczBall {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) :
    MeasureTheory.HasPDF (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, θ⟫)
      (uniformBodyMeasure K) MeasureTheory.volume :=
  PaperLib.MeasureTheory.IsLogConcaveMeasure.hasPDF_inner
    (isLogConcaveMeasure_of_isGeneralizedOrliczBall hK) hθ

/-- For every generalized Orlicz ball $K \subseteq \mathbb{R}^n$, nonzero vector $\theta \ne 0$,
and threshold $t \in \mathbb{R}$, `Papers.arxiv_0803_0433.projDensity K θ` is
Lebesgue-integrable on $(-\infty, t]$. -/
theorem integrableOn_Iic_projDensity {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) (t : ℝ) :
    IntegrableOn (projDensity K θ) (Set.Iic t) MeasureTheory.volume :=
  PaperLib.MeasureTheory.IsLogConcaveMeasure.integrableOn_Iic_pdf_inner
    (isLogConcaveMeasure_of_isGeneralizedOrliczBall hK) hθ t

/-- Integrating `Papers.arxiv_0803_0433.projDensity K θ` over $(-\infty, t]$ recovers the
half-space probability $\mathbb{P}_K(\langle X, \theta\rangle \le t)$ for any generalized Orlicz
ball $K$ and $\theta \ne 0$. -/
theorem setIntegral_Iic_projDensity_eq_measureReal {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) (t : ℝ) :
    ∫ s in Set.Iic t, projDensity K θ s = (uniformBodyMeasure K).real {x | ⟪x, θ⟫ ≤ t} :=
  PaperLib.MeasureTheory.IsLogConcaveMeasure.setIntegral_Iic_pdf_inner_eq_measureReal
    (isLogConcaveMeasure_of_isGeneralizedOrliczBall hK) hθ t

/-- **Pointwise integrated density normal approximation for isotropic generalized Orlicz balls**:
for any isotropic generalized Orlicz ball $K \subseteq \mathbb{R}^n$, any unit vector
$\theta \in S^{n-1}$, and any threshold $t \in \mathbb{R}$,
$$\Bigl|\int_{-\infty}^t \bigl(g_\theta(s) - g_{\mathcal{N}(0, L_K^2)}(s)\bigr)\,ds\Bigr|
  \le 214\, \|\theta\|_3^{3/2}.$$ -/
theorem abs_setIntegral_projDensity_sub_gaussianPDFReal_le_of_isGeneralizedOrliczBall
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) (t : ℝ) :
    |∫ s in Set.Iic t,
        (projDensity K θ s -
          ProbabilityTheory.gaussianPDFReal 0
            ⟨(isotropicConstant K) ^ 2, sq_nonneg (isotropicConstant K)⟩ s)| ≤
      214 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) := by
  have hθ_ne : θ ≠ 0 := fun h0 ↦ by simp [h0] at hθ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact False.elim (hθ_ne (Subsingleton.elim θ 0))
  have hlc := isLogConcaveMeasure_of_isGeneralizedOrliczBall hK
  have hprob : IsProbabilityMeasure (uniformBodyMeasure K) := hlc.isProbabilityMeasure
  have hL_pos : 0 < isotropicConstant K :=
    isotropicConstant_pos_of_isGeneralizedOrliczBall hn hK hiso
  set v : ℝ≥0 := ⟨(isotropicConstant K) ^ 2, sq_nonneg (isotropicConstant K)⟩
  rw [integral_sub (integrableOn_Iic_projDensity hK hθ_ne t)
      (ProbabilityTheory.integrable_gaussianPDFReal 0 v).integrableOn,
    setIntegral_Iic_projDensity_eq_measureReal hK hθ_ne t,
    PaperLib.ProbabilityTheory.integral_Iic_gaussianPDFReal_zero_eq_cdf hL_pos t]
  exact PaperLib.ProbabilityTheory.abs_measureReal_inner_le_sub_cdf_gaussianReal_le
    hK.isUnconditional.measurePreserving_signFlip_uniformBodyMeasure hL_pos
    (integrable_coord_pow_four_of_isGeneralizedOrliczBall hK)
    (PaperLib.Convex.IsIsotropic.integral_uniformBodyMeasure_coord_sq_eq_isotropicConstant_sq
      hK.isCompact hiso)
    (integral_coord_pow_four_le_six_mul_of_isGeneralizedOrliczBall hK hiso)
    (fun _ _ hij ↦ covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall hK hij) hθ t

/-- Boundedness above of the Kolmogorov distance range
$t \mapsto \bigl|\int_{-\infty}^t (g_\theta(s) - g_{\mathcal{N}(0, L_K^2)}(s))\,ds\bigr|$ for any
isotropic generalized Orlicz ball $K$ and unit vector $\theta$. -/
theorem bddAbove_range_abs_setIntegral_projDensity_sub_gaussianPDFReal
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    BddAbove (Set.range fun t : ℝ ↦
      |∫ s in Set.Iic t,
        (projDensity K θ s -
          ProbabilityTheory.gaussianPDFReal 0
            ⟨(isotropicConstant K) ^ 2, sq_nonneg (isotropicConstant K)⟩ s)|) :=
  ⟨214 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ), by
    rintro _ ⟨t, rfl⟩
    exact abs_setIntegral_projDensity_sub_gaussianPDFReal_le_of_isGeneralizedOrliczBall
      hK hiso hθ t⟩

/-- **Quantitative Central Limit Property for isotropic generalized Orlicz balls (explicit constant
$214$)**: for any isotropic generalized Orlicz ball $K \subseteq \mathbb{R}^n$ and any unit vector
$\theta \in S^{n-1}$,
$$\sup_{t \in \mathbb{R}} \Bigl|\int_{-\infty}^t
    \bigl(g_\theta(s) - g_{\mathcal{N}(0, L_K^2)}(s)\bigr)\,ds\Bigr|
  \le 214\, \|\theta\|_3^{3/2}.$$ -/
theorem sSup_abs_setIntegral_projDensity_sub_gaussianPDFReal_le_of_isGeneralizedOrliczBall
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (hiso : IsIsotropic K) {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    sSup (Set.range fun t : ℝ ↦
      |∫ s in Set.Iic t,
        (projDensity K θ s -
          ProbabilityTheory.gaussianPDFReal 0
            ⟨(isotropicConstant K) ^ 2, sq_nonneg (isotropicConstant K)⟩ s)|) ≤
      214 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨t, rfl⟩
    exact abs_setIntegral_projDensity_sub_gaussianPDFReal_le_of_isGeneralizedOrliczBall
      hK hiso hθ t

/-- **Central Limit Property for isotropic generalized Orlicz balls (absolute constant form)**:
there exists an absolute constant $c > 0$, independent of dimension $n$, body $K$, and direction
$\theta$, such that every isotropic generalized Orlicz ball $K \subseteq \mathbb{R}^n$ and every
unit vector $\theta \in S^{n-1}$ satisfy
$$\sup_{t \in \mathbb{R}} \Bigl|\int_{-\infty}^t
    \bigl(g_\theta(s) - g_{\mathcal{N}(0, L_K^2)}(s)\bigr)\,ds\Bigr|
  \le c\, \|\theta\|_3^{3/2}.$$ -/
theorem exists_const_sSup_abs_setIntegral_projDensity_sub_gaussianPDFReal_le :
    ∃ c > (0 : ℝ), ∀ {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))},
      IsGeneralizedOrliczBall K → IsIsotropic K →
      ∀ {θ : EuclideanSpace ℝ (Fin n)}, ‖θ‖ = 1 →
        sSup (Set.range fun t : ℝ ↦
          |∫ s in Set.Iic t,
            (projDensity K θ s -
              ProbabilityTheory.gaussianPDFReal 0
                ⟨(isotropicConstant K) ^ 2, sq_nonneg (isotropicConstant K)⟩ s)|) ≤
          c * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) :=
  ⟨214, by norm_num, fun {_} {_} hK hiso {_} hθ ↦
    sSup_abs_setIntegral_projDensity_sub_gaussianPDFReal_le_of_isGeneralizedOrliczBall
      hK hiso hθ⟩

/-! ### 4. Joint Non-Vacuity Witness: Heterogeneous 3D Isotropic Generalized Orlicz Ball -/

/-- **Heterogeneous three-dimensional isotropic generalized Orlicz ball witness**: rescaling the
mixed-degree Young functions $(|t|^2, |t|^4, |t|^6)$ into isotropic position produces a genuine
non-$\ell_p$ generalized Orlicz ball $K \subseteq \mathbb{R}^3$ simultaneously satisfying square
negative correlation, $\sigma_K \le \sqrt{5}$, $\varepsilon$-norm concentration with
$\varepsilon = \sqrt{5} \cdot 3^{-1/3}$, and normal approximation error at most
$214 \cdot 3^{-1/4}$ along the main unit diagonal. -/
theorem exists_heterogeneous_isotropic_generalizedOrliczBall_three :
    let f : Fin 3 → ℝ → ℝ := ![fun t ↦ |t| ^ 2, fun t ↦ |t| ^ 4, fun t ↦ |t| ^ 6]
    let θ₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(√3)⁻¹, (√3)⁻¹, (√3)⁻¹]
    ∃ (K : Set (EuclideanSpace ℝ (Fin 3))) (c : Fin 3 → ℝ),
      (∀ i, 0 < c i) ∧
      K = generalizedOrliczBall (fun i t ↦ f i (c i * t)) ∧
      (¬ ∃ α > 0, ∀ t ≥ 0, f 1 (c 1 * t) = α * f 0 (c 0 * t)) ∧
      IsGeneralizedOrliczBall K ∧
      IsIsotropic K ∧
      (∀ ⦃i j : Fin 3⦄, i ≠ j →
        ProbabilityTheory.covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2)
          (uniformBodyMeasure K) ≤ 0) ∧
      radialVarianceParam K ≤ √5 ∧
      IsNormConcentrated K (√5 * (3 : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ‖θ₀‖ = 1 ∧
      sSup (Set.range fun t : ℝ ↦
        |∫ s in Set.Iic t,
          (projDensity K θ₀ s -
            ProbabilityTheory.gaussianPDFReal 0
              ⟨(isotropicConstant K) ^ 2, sq_nonneg (isotropicConstant K)⟩ s)|) ≤
        214 * (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro f θ₀
  have hf : ∀ i : Fin 3, IsYoungFunction (f i) := fun i ↦ by
    fin_cases i
    · exact (isYoungFunction_rpow (by norm_num : (1 : ℝ) ≤ 2)).congr fun _ _ ↦ by norm_cast
    · exact (isYoungFunction_rpow (by norm_num : (1 : ℝ) ≤ 4)).congr fun _ _ ↦ by norm_cast
    · exact (isYoungFunction_rpow (by norm_num : (1 : ℝ) ≤ 6)).congr fun _ _ ↦ by norm_cast
  obtain ⟨c, hc, hK_orlicz, hK_iso⟩ :=
    exists_diagScale_isGeneralizedOrliczBall_and_isIsotropic (n := 3) (by omega) hf
  set K : Set (EuclideanSpace ℝ (Fin 3)) := generalizedOrliczBall (fun i t ↦ f i (c i * t))
  have hnonprop : ¬ ∃ α > 0, ∀ t ≥ 0, f 1 (c 1 * t) = α * f 0 (c 0 * t) := by
    rintro ⟨_, _, hrel⟩
    have h1 := hrel 1 zero_le_one
    have h2 := hrel 2 zero_le_two
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      abs_of_pos (hc 1), abs_of_pos (hc 0), abs_mul, abs_of_pos (zero_lt_two' ℝ)] at h1 h2
    have hc1_pos : 0 < (c 1) ^ 4 := pow_pos (hc 1) 4
    linarith [show (c 1 * 2) ^ 4 = 16 * (c 1) ^ 4 by ring,
      show (c 0 * 2) ^ 2 = 4 * (c 0) ^ 2 by ring]
  have hθ₀_eq : θ₀ = WithLp.toLp 2 fun _ : Fin 3 ↦ (√((3 : ℕ) : ℝ))⁻¹ := by
    ext i; fin_cases i <;> simp [θ₀]
  obtain ⟨hθ_norm, hθ_lp3⟩ :=
    PaperLib.Convex.norm_const_inv_sqrt_and_toLp_three_rpow (n := 3) (by omega)
  have hθ₀_norm : ‖θ₀‖ = 1 := hθ₀_eq ▸ hθ_norm
  have hθ₀_lp3 : ‖WithLp.toLp 3 (WithLp.ofLp θ₀)‖ ^ (3 / 2 : ℝ) = (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [hθ₀_eq]; simpa using hθ_lp3
  have hconc : IsNormConcentrated K (√5 * (3 : ℝ) ^ (-(1 / 3 : ℝ))) := by
    simpa only [Nat.cast_ofNat] using
      isNormConcentrated_sqrt_five_mul_rpow_neg_third_of_isGeneralizedOrliczBall
        (n := 3) (by omega) hK_orlicz hK_iso
  refine ⟨K, c, hc, rfl, hnonprop, hK_orlicz, hK_iso,
    fun _ _ hij ↦ covariance_sq_coord_nonpos_of_isGeneralizedOrliczBall hK_orlicz hij,
    radialVarianceParam_le_sqrt_five_of_isGeneralizedOrliczBall hK_orlicz hK_iso,
    hconc, hθ₀_norm, ?_⟩
  exact (sSup_abs_setIntegral_projDensity_sub_gaussianPDFReal_le_of_isGeneralizedOrliczBall
    hK_orlicz hK_iso hθ₀_norm).trans_eq (by rw [hθ₀_lp3])

end Papers.arxiv_0803_0433

end
