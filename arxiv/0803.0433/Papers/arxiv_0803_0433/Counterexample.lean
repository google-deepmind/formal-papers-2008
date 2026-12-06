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

import Papers.arxiv_0803_0433.GeneralFormula

/-!
# Counterexample to Square Negative Correlation for $1$-Symmetric Convex Bodies

This module formalizes Section 5 (*The counterexample for 1-symmetric bodies*) of Jakub Onufry
Wojtaszczyk's paper *"The square negative correlation property for generalized Orlicz balls"*
(`arXiv:0803.0433v1`), showing that the square negative correlation property fails in general in
the class of $1$-symmetric (unconditional) convex bodies:

- **The three-dimensional $1$-symmetric norm ball (`Papers.arxiv_0803_0433.counterexampleBall`)**:
  $K = \{(x_0, x_1, x_2) \in \mathbb{R}^3 \mid |x_0| + \max\{|x_1|, |x_2|\} \le 1\}$, proved to be
  a full-dimensional unconditional centered symmetric convex body whose Minkowski gauge equals
  $\|(x_0, x_1, x_2)\|_K = |x_0| + \max\{|x_1|, |x_2|\}$
  (`Papers.arxiv_0803_0433.gauge_counterexampleBall_eq`,
  `Papers.arxiv_0803_0433.norm_minkowski_counterexampleBall`), while escaping the class of
  generalized Orlicz balls
  (`Papers.arxiv_0803_0433.not_isGeneralizedOrliczBall_counterexampleBall`).
- **Explicit cross-section slice mass and reversed log-supermodularity**:
  at coordinate pair $(1, 2)$, the one-dimensional slice mass $m(y, z)$ equals
  $2(1 - \max\{|y|, |z|\})$ for $|y|, |z| \le 1$ and $0$ otherwise
  (`Papers.arxiv_0803_0433.crossSectionMass_counterexampleBall`). On $\{0 \le \bar y,\,
  0 \le z \le y \le 1,\, 0 \le \bar z \le y\}$, the cross-mass difference factors as
  $m(y, \bar z) m(\bar y, z) - m(y, z) m(\bar y, \bar z) =
  4(1 - y)(\max\{\bar y, \bar z\} - \max\{\bar y, z\})$
  (`Papers.arxiv_0803_0433.crossSectionMass_mul_sub_counterexampleBall`), yielding global
  nonpositivity for all $0 < \bar y < y$, $0 < \bar z < z$
  (`Papers.arxiv_0803_0433.crossSectionMass_mul_le_counterexampleBall`) and a uniform positive
  gap $\ge 2 / 25$ on $(7/10, 8/10) \times (3/10, 4/10) \times (5/10, 6/10) \times (1/10, 2/10)$
  (`Papers.arxiv_0803_0433.le_crossSectionMass_mul_sub_counterexampleBall`).
- **Strictly positive coordinate covariance (unnormalized and isotropic)**:
  every pair of even functions $f, g \colon \mathbb{R} \to \mathbb{R}$ strictly increasing on
  $[0, \infty)$ — in particular $t \mapsto t^2$ — has strictly positive covariance
  $0 < \mathrm{cov}_{\mu_K}(f(X_1), g(X_2))$ both on `Papers.arxiv_0803_0433.counterexampleBall`
  (`Papers.arxiv_0803_0433.covariance_comp_coord_pos_counterexampleBall`,
  `Papers.arxiv_0803_0433.covariance_sq_coord_pos_counterexampleBall`) and on its positive
  diagonal rescaling into isotropic position
  `Papers.arxiv_0803_0433.isotropicCounterexampleBody`
  (`Papers.arxiv_0803_0433.covariance_comp_coord_pos_isotropicCounterexampleBody`,
  `Papers.arxiv_0803_0433.covariance_sq_coord_pos_isotropicCounterexampleBody`).

## Main declarations

All declarations live in `namespace Papers.arxiv_0803_0433`:
- **Three-dimensional $1$-symmetric norm ball**:
  `counterexampleBall`, `counterexampleBall_def`, `mem_counterexampleBall_iff`,
  `convex_counterexampleBall`, `isClosed_counterexampleBall`,
  `isBounded_counterexampleBall`, `isCompact_counterexampleBall`,
  `zero_mem_interior_counterexampleBall`, `isUnconditional_counterexampleBall`,
  `isCenteredSymmetricConvexBody_counterexampleBall`,
  `isConvexBody_counterexampleBall`, `gauge_counterexampleBall_eq`,
  `norm_minkowski_counterexampleBall`,
  `not_isGeneralizedOrliczBall_counterexampleBall`.
- **Cross-section mass formula and reversed inequality**:
  `crossSectionMass_counterexampleBall`, `crossSectionMass_counterexampleBall_comm`,
  `crossSectionMass_mul_sub_counterexampleBall`,
  `crossSectionMass_mul_le_counterexampleBall`,
  `le_crossSectionMass_mul_sub_counterexampleBall`.
- **Positive covariance & isotropic normalization**:
  `covariance_comp_coord_nonneg_counterexampleBall`,
  `covariance_comp_coord_pos_counterexampleBall`,
  `covariance_sq_coord_pos_counterexampleBall`,
  `isotropicCounterexampleScale`, `isotropicCounterexampleScale_def`,
  `isotropicCounterexampleScale_pos`, `isotropicCounterexampleBody`,
  `isotropicCounterexampleBody_def`, `isotropicCounterexampleBody_spec`,
  `isUnconditional_isotropicCounterexampleBody`,
  `isConvexBody_isotropicCounterexampleBody`,
  `isIsotropic_isotropicCounterexampleBody`,
  `isCenteredSymmetricConvexBody_isotropicCounterexampleBody`,
  `not_isGeneralizedOrliczBall_isotropicCounterexampleBody`,
  `covariance_comp_coord_isotropicCounterexampleBody`,
  `covariance_comp_coord_nonneg_isotropicCounterexampleBody`,
  `covariance_comp_coord_pos_isotropicCounterexampleBody`,
  `covariance_sq_coord_pos_isotropicCounterexampleBody`.

## Source correspondence

`main.tex` (Section 5, lines 318–323):
- Norm ball $K \subset \mathbb{R}^3$ of $\|(x, y, z)\| = |x| + \max\{|y|, |z|\}$ (line 319):
  `counterexampleBall`, `isCenteredSymmetricConvexBody_counterexampleBall`,
  `isUnconditional_counterexampleBall`, `gauge_counterexampleBall_eq`,
  `norm_minkowski_counterexampleBall`.
- Cross-section slice formula $m(y, z) = 2(1 - \max\{|y|, |z|\})$ on $[-1, 1]^2$ and reversed
  cross-mass identity/inequality (lines 319–322):
  `crossSectionMass_counterexampleBall`,
  `crossSectionMass_mul_sub_counterexampleBall`,
  `crossSectionMass_mul_le_counterexampleBall`,
  `le_crossSectionMass_mul_sub_counterexampleBall`.
- Strictly positive coordinate covariance for symmetric strictly increasing functions and squares,
  on both the unit norm ball and its isotropic normalization (line 322):
  `covariance_comp_coord_pos_counterexampleBall`,
  `covariance_sq_coord_pos_counterexampleBall`,
  `isotropicCounterexampleBody`,
  `covariance_comp_coord_pos_isotropicCounterexampleBody`,
  `covariance_sq_coord_pos_isotropicCounterexampleBody`.

Formalization notes on Section 5 (`main.tex` lines 319–322):
- **Isotropic normalization**: Section 1 (`Notation`, line 171) sets the standing convention that
  $K \subset \mathbb{R}^3$ has volume $1$ and is in isotropic position, whereas the closed unit
  ball $K = \{(x, y, z) \in \mathbb{R}^3 \mid |x| + \max\{|y|, |z|\} \le 1\}$ in Section 5 has
  volume $8/3$ and unequal coordinate second moments. Both the unnormalized unit ball
  (`Papers.arxiv_0803_0433.counterexampleBall`) and its positive diagonal rescaling into
  isotropic position (`Papers.arxiv_0803_0433.isotropicCounterexampleBody`) are formalized and
  proved to have strictly positive coordinate covariance.
- **Support cutoff and strict monotonicity**: The algebraic expansion on line 321 applies on the
  support region $y \le 1$ (for $y > 1$, $m(y, \bar z) = m(y, z) = 0$ so the reversed cross-mass
  inequality holds trivially with equality). On line 322, strict positivity
  $0 < \mathrm{cov}_{\mu_K}(f(X_1), g(X_2))$ requires $f$ and $g$ to be strictly increasing on
  $[0, \infty)$ (`StrictMonoOn`), whereas nondecreasing (`MonotoneOn`) even functions satisfy
  $0 \le \mathrm{cov}_{\mu_K}(f(X_1), g(X_2))$.
-/

public section
noncomputable section
open Convex MeasureTheory ProbabilityTheory Set
open PaperLib.Convex (IsUnconditional isUnconditional_iff)

namespace Papers.arxiv_0803_0433

/-! ### 1. The $1$-Symmetric Norm Ball $K \subset \mathbb{R}^3$ and Its Minkowski Gauge -/

/-- The three-dimensional $1$-symmetric convex body
$K = \{(x_0, x_1, x_2) \in \mathbb{R}^3 \mid |x_0| + \max\{|x_1|, |x_2|\} \le 1\}$, closed unit
ball of the norm $\|(x_0, x_1, x_2)\| = |x_0| + \max\{|x_1|, |x_2|\}$. -/
@[expose] def counterexampleBall : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | |x 0| + max |x 1| |x 2| ≤ 1}
theorem counterexampleBall_def :
    counterexampleBall = {x : EuclideanSpace ℝ (Fin 3) | |x 0| + max |x 1| |x 2| ≤ 1} := rfl
@[simp, grind =] theorem mem_counterexampleBall_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ counterexampleBall ↔ |x 0| + max |x 1| |x 2| ≤ 1 := Iff.rfl

private lemma continuous_counterexampleNorm :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ |x 0| + max |x 1| |x 2|) :=
  (EuclideanSpace.proj 0).continuous.abs.add
    ((EuclideanSpace.proj 1).continuous.abs.max (EuclideanSpace.proj 2).continuous.abs)

private lemma counterexampleNorm_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    |(r • x) 0| + max |(r • x) 1| |(r • x) 2| = |r| * (|x 0| + max |x 1| |x 2|) := by
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg r)]; ring

/-- `Papers.arxiv_0803_0433.counterexampleBall` is convex in $\mathbb{R}^3$. -/
theorem convex_counterexampleBall : Convex ℝ counterexampleBall := by
  intro x hx y hy a b ha hb hab
  rw [mem_counterexampleBall_iff] at hx hy ⊢
  have hlin (i : Fin 3) : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hmax : max |(a • x + b • y) 1| |(a • x + b • y) 2| ≤
      a * max |x 1| |x 2| + b * max |y 1| |y 2| :=
    max_le
      ((hlin 1).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      ((hlin 2).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))
  calc |(a • x + b • y) 0| + max |(a • x + b • y) 1| |(a • x + b • y) 2|
      ≤ (a * |x 0| + b * |y 0|) + (a * max |x 1| |x 2| + b * max |y 1| |y 2|) :=
        add_le_add (hlin 0) hmax
    _ = a * (|x 0| + max |x 1| |x 2|) + b * (|y 0| + max |y 1| |y 2|) := by ring
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- `Papers.arxiv_0803_0433.counterexampleBall` is closed in $\mathbb{R}^3$. -/
theorem isClosed_counterexampleBall : IsClosed counterexampleBall :=
  isClosed_le continuous_counterexampleNorm continuous_const

/-- `Papers.arxiv_0803_0433.counterexampleBall` is bounded in $\mathbb{R}^3$. -/
theorem isBounded_counterexampleBall : Bornology.IsBounded counterexampleBall := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset
    fun x hx ↦ ?_
  rw [mem_counterexampleBall_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx0 : |x 0| ≤ 1 := by linarith [le_trans (abs_nonneg (x 1)) (le_max_left |x 1| |x 2|)]
  have hx1 : |x 1| ≤ 1 := (le_max_left |x 1| |x 2|).trans (by linarith [abs_nonneg (x 0)])
  have hx2 : |x 2| ≤ 1 := (le_max_right |x 1| |x 2|).trans (by linarith [abs_nonneg (x 0)])
  have hsq : ‖x‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  nlinarith [norm_nonneg x]

/-- `Papers.arxiv_0803_0433.counterexampleBall` is compact in $\mathbb{R}^3$. -/
theorem isCompact_counterexampleBall : IsCompact counterexampleBall :=
  Metric.isCompact_of_isClosed_isBounded isClosed_counterexampleBall isBounded_counterexampleBall
/-- The origin lies in the interior of `Papers.arxiv_0803_0433.counterexampleBall`. -/
theorem zero_mem_interior_counterexampleBall :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior counterexampleBall :=
  mem_interior.mpr ⟨{x | |x 0| + max |x 1| |x 2| < 1},
    fun _ hx ↦ mem_counterexampleBall_iff.mpr hx.le,
    isOpen_lt continuous_counterexampleNorm continuous_const, by simp⟩
/-- `Papers.arxiv_0803_0433.counterexampleBall` is unconditional ($1$-symmetric). -/
theorem isUnconditional_counterexampleBall : IsUnconditional counterexampleBall :=
  isUnconditional_iff.mpr fun ε x hx ↦ by
    rw [mem_counterexampleBall_iff] at hx ⊢
    simpa only [PaperLib.EuclideanSpace.abs_signFlip_apply] using hx
/-- `Papers.arxiv_0803_0433.counterexampleBall` is a centered symmetric convex body. -/
theorem isCenteredSymmetricConvexBody_counterexampleBall :
    IsCenteredSymmetricConvexBody counterexampleBall :=
  (isCenteredSymmetricConvexBody_iff _).mpr
    ⟨convex_counterexampleBall, isClosed_counterexampleBall, isBounded_counterexampleBall,
      zero_mem_interior_counterexampleBall,
      fun _ hx ↦ isUnconditional_counterexampleBall.neg_mem hx⟩
/-- `Papers.arxiv_0803_0433.counterexampleBall` is a full-dimensional convex body in
$\mathbb{R}^3$. -/
theorem isConvexBody_counterexampleBall : IsConvexBody counterexampleBall :=
  isConvexBody_iff.mpr ⟨convex_counterexampleBall, isCompact_counterexampleBall,
    ⟨0, zero_mem_interior_counterexampleBall⟩⟩

/-- **Minkowski gauge formula**: for every $x \in \mathbb{R}^3$, the Minkowski gauge of
`Papers.arxiv_0803_0433.counterexampleBall` equals $|x_0| + \max\{|x_1|, |x_2|\}$, identifying
`Papers.arxiv_0803_0433.counterexampleBall` as the closed unit ball of the norm
$\|(x_0, x_1, x_2)\| = |x_0| + \max\{|x_1|, |x_2|\}$. -/
theorem gauge_counterexampleBall_eq (x : EuclideanSpace ℝ (Fin 3)) :
    gauge counterexampleBall x = |x 0| + max |x 1| |x 2| := by
  have hK := isCenteredSymmetricConvexBody_counterexampleBall
  set s : ℝ := |x 0| + max |x 1| |x 2|
  have hs_nonneg : 0 ≤ s :=
    add_nonneg (abs_nonneg _) ((abs_nonneg (x 1)).trans (le_max_left _ _))
  rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
  · have hx0 : x 0 = 0 := abs_eq_zero.mp (by
      linarith [abs_nonneg (x 0), (abs_nonneg (x 1)).trans (le_max_left |x 1| |x 2|)])
    have hmax0 : max |x 1| |x 2| ≤ 0 := by linarith [abs_nonneg (x 0)]
    have hx1 : x 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 1), le_max_left |x 1| |x 2|])
    have hx2 : x 2 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 2), le_max_right |x 1| |x 2|])
    have hx_zero : x = 0 := by ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    rw [hx_zero, hK.gauge_eq_zero_iff.mpr rfl, hs0]
  · let y : EuclideanSpace ℝ (Fin 3) := s⁻¹ • x
    have hy_norm : |y 0| + max |y 1| |y 2| = 1 := by
      dsimp only [y]
      rw [counterexampleNorm_smul, abs_of_pos (inv_pos.mpr hs_pos)]
      exact inv_mul_cancel₀ hs_pos.ne'
    have hy_le : gauge counterexampleBall y ≤ 1 :=
      hK.mem_iff_gauge_le_one.mp (mem_counterexampleBall_iff.mpr hy_norm.le)
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_norm
    have hg_pos : 0 < gauge counterexampleBall y := hK.pos_gauge_of_ne_zero hy_ne
    set g : ℝ := gauge counterexampleBall y
    have hginv_mem : g⁻¹ • y ∈ counterexampleBall := by
      refine hK.mem_iff_gauge_le_one.mpr ?_
      rw [hK.gauge_smul, abs_of_pos (inv_pos.mpr hg_pos)]
      exact (inv_mul_cancel₀ hg_pos.ne').le
    have hge_one : 1 ≤ g := by
      rw [mem_counterexampleBall_iff, counterexampleNorm_smul,
        abs_of_pos (inv_pos.mpr hg_pos), hy_norm, mul_one] at hginv_mem
      exact (inv_le_one₀ hg_pos).mp hginv_mem
    have hg_eq_one : gauge counterexampleBall y = 1 := le_antisymm hy_le hge_one
    dsimp only [y] at hg_eq_one
    rw [hK.gauge_smul, abs_of_pos (inv_pos.mpr hs_pos)] at hg_eq_one
    calc gauge counterexampleBall x
        = s * (s⁻¹ * gauge counterexampleBall x) := by
          rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      _ = s := by rw [hg_eq_one, mul_one]

/-- On `Convex.MinkowskiNormedSpace counterexampleBall _`, the induced Banach space norm is
$\|x\| = |x_0| + \max\{|x_1|, |x_2|\}$, whose closed unit ball equals
`Papers.arxiv_0803_0433.counterexampleBall` via
`Convex.MinkowskiNormedSpace.closedBall_zero_one_eq`. -/
theorem norm_minkowski_counterexampleBall
    (x : MinkowskiNormedSpace counterexampleBall isCenteredSymmetricConvexBody_counterexampleBall) :
    ‖x‖ = |x.ofMinkowski 0| + max |x.ofMinkowski 1| |x.ofMinkowski 2| := by
  rw [MinkowskiNormedSpace.norm_eq_gauge, gauge_counterexampleBall_eq]

/-- `Papers.arxiv_0803_0433.counterexampleBall` is not a generalized Orlicz ball
(`Papers.arxiv_0803_0433.IsGeneralizedOrliczBall`), witnessing geometrically why the
$\max\{|x_1|, |x_2|\}$ coupling escapes coordinatewise additive Young-function balls. -/
theorem not_isGeneralizedOrliczBall_counterexampleBall :
    ¬ IsGeneralizedOrliczBall counterexampleBall := by
  intro h
  obtain ⟨f, hf, hEq⟩ := isGeneralizedOrliczBall_iff.mp h
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ if i = 0 then 0 else 1
  have hu_mem : u ∈ generalizedOrliczBall f := by
    rw [← hEq, mem_counterexampleBall_iff]
    change |(0 : ℝ)| + max |(1 : ℝ)| |(1 : ℝ)| ≤ 1
    norm_num
  rw [mem_generalizedOrliczBall_iff, Fin.sum_univ_three] at hu_mem
  change f 0 |(0 : ℝ)| + f 1 |(1 : ℝ)| + f 2 |(1 : ℝ)| ≤ 1 at hu_mem
  rw [abs_zero, abs_one, (hf 0).map_zero, zero_add] at hu_mem
  have hf1_lt : f 1 1 < 1 := by linarith [(hf 2).pos_of_pos zero_lt_one]
  have hcont : ContinuousAt (f 1) 1 :=
    (hf 1).continuousOn.continuousAt (Ici_mem_nhds zero_lt_one)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (gt_mem_nhds hf1_lt))
  let t : ℝ := 1 + ε / 2
  have ht_gt : 1 < t := by dsimp [t]; linarith
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt
  have hft_lt : f 1 t < 1 := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show t - 1 = ε / 2 by dsimp [t]; ring,
      abs_of_pos (half_pos hε_pos)]
    linarith)
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ if i = 1 then t else 0
  have hv_orlicz : v ∈ generalizedOrliczBall f := by
    rw [mem_generalizedOrliczBall_iff, Fin.sum_univ_three]
    change f 0 |(0 : ℝ)| + f 1 |t| + f 2 |(0 : ℝ)| ≤ 1
    rw [abs_zero, abs_of_pos ht_pos, (hf 0).map_zero, (hf 2).map_zero]
    linarith
  rw [← hEq, mem_counterexampleBall_iff] at hv_orlicz
  change |(0 : ℝ)| + max |t| |(0 : ℝ)| ≤ 1 at hv_orlicz
  rw [abs_zero, abs_of_pos ht_pos, zero_add, max_eq_left ht_pos.le] at hv_orlicz
  linarith

/-! ### 2. Explicit Cross-Section Slice Mass and Reversed Log-Supermodular Inequality -/

private instance instUniqueOtherCoordThree : Unique {k : Fin 3 // k ≠ 1 ∧ k ≠ 2} where
  default := ⟨0, by decide⟩
  uniq := fun ⟨k, hk1, hk2⟩ ↦ Subtype.ext (by
    fin_cases k
    · rfl
    · exact (hk1 rfl).elim
    · exact (hk2 rfl).elim)

/-- **Explicit cross-section slice mass of `Papers.arxiv_0803_0433.counterexampleBall`**: at
coordinates $(1, 2)$ and level $(y, z) \in \mathbb{R}^2$, the one-dimensional cross-section slice
mass equals $2(1 - \max\{|y|, |z|\})$ when $|y| \le 1$ and $|z| \le 1$, and $0$ otherwise. -/
theorem crossSectionMass_counterexampleBall (y z : ℝ) :
    crossSectionMass counterexampleBall 1 2 y z =
      if |y| ≤ 1 ∧ |z| ≤ 1 then 2 * (1 - max |y| |z|) else 0 := by
  rw [crossSectionMass_def]
  set e := MeasurableEquiv.funUnique {k : Fin 3 // k ≠ 1 ∧ k ≠ 2} ℝ
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_funUnique {k : Fin 3 // k ≠ 1 ∧ k ≠ 2} ℝ
  set r : ℝ := 1 - max |y| |z|
  have hset :
      {w : {k : Fin 3 // k ≠ 1 ∧ k ≠ 2} → ℝ |
        embedTwoCoords 1 2 y z w ∈ counterexampleBall} =
        e ⁻¹' Set.Icc (-r) r := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_counterexampleBall_iff, Set.mem_preimage, Set.mem_Icc]
    have h0 : embedTwoCoords 1 2 y z w 0 = e w :=
      embedTwoCoords_apply_other (by decide) (by decide) y z w
    have h1 : embedTwoCoords 1 2 y z w 1 = y :=
      embedTwoCoords_apply_left 1 2 y z w
    have h2 : embedTwoCoords 1 2 y z w 2 = z :=
      embedTwoCoords_apply_right (by decide : (1 : Fin 3) ≠ 2) y z w
    rw [h0, h1, h2, ← abs_le]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset, measureReal_def, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet,
    ← measureReal_def]
  split_ifs with hyz
  · have hr_nonneg : 0 ≤ r := sub_nonneg.mpr (max_le hyz.1 hyz.2)
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  · have hr_neg : r < 0 := by
      have hgt : 1 < max |y| |z| := not_le.mp fun hle ↦
        hyz ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
      linarith
    rw [Set.Icc_eq_empty_of_lt (by linarith), measureReal_empty]

/-- Coordinate-exchange symmetry $m(y, z) = m(z, y)$ of `Papers.arxiv_0803_0433.crossSectionMass`
on `Papers.arxiv_0803_0433.counterexampleBall` at coordinates $(1, 2)$. -/
theorem crossSectionMass_counterexampleBall_comm (y z : ℝ) :
    crossSectionMass counterexampleBall 1 2 y z =
      crossSectionMass counterexampleBall 1 2 z y := by
  simp only [crossSectionMass_counterexampleBall, and_comm, max_comm]

/-- **Algebraic cross-mass factorization on $[0, 1]$**: when $0 \le \bar y$, $0 \le z \le y \le 1$,
and $0 \le \bar z \le y$, the cross-section mass difference satisfies
$$m(y, \bar z)\, m(\bar y, z) - m(y, z)\, m(\bar y, \bar z)
  = 4(1 - y)\bigl(\max\{\bar y, \bar z\} - \max\{\bar y, z\}\bigr).$$ -/
theorem crossSectionMass_mul_sub_counterexampleBall {y yb z zb : ℝ}
    (hyb0 : 0 ≤ yb) (hz0 : 0 ≤ z) (hzb0 : 0 ≤ zb)
    (hzy : z ≤ y) (hzby : zb ≤ y) (hy1 : y ≤ 1) :
    crossSectionMass counterexampleBall 1 2 y zb *
        crossSectionMass counterexampleBall 1 2 yb z -
      crossSectionMass counterexampleBall 1 2 y z *
        crossSectionMass counterexampleBall 1 2 yb zb =
      4 * (1 - y) * (max yb zb - max yb z) := by
  have hy0 : 0 ≤ y := hz0.trans hzy
  have hz1 : z ≤ 1 := hzy.trans hy1
  have hzb1 : zb ≤ 1 := hzby.trans hy1
  rw [crossSectionMass_counterexampleBall y zb, crossSectionMass_counterexampleBall yb z,
    crossSectionMass_counterexampleBall y z, crossSectionMass_counterexampleBall yb zb,
    abs_of_nonneg hy0, abs_of_nonneg hyb0, abs_of_nonneg hz0, abs_of_nonneg hzb0,
    max_eq_left hzby, max_eq_left hzy]
  by_cases hyb1 : yb ≤ 1
  · simp only [hy1, hz1, hzb1, hyb1, and_self, ↓reduceIte]
    ring
  · have hyb_gt : 1 < yb := lt_of_not_ge hyb1
    simp only [hy1, hz1, hzb1, hyb1, and_self, false_and, ↓reduceIte,
      max_eq_left (hzb1.trans hyb_gt.le), max_eq_left (hz1.trans hyb_gt.le)]
    ring

private lemma crossSectionMass_mul_le_of_le {y yb z zb : ℝ}
    (hyb : 0 < yb) (hy : yb < y) (hzb : 0 < zb) (hz : zb < z) (hzy : z ≤ y) :
    crossSectionMass counterexampleBall 1 2 y zb *
        crossSectionMass counterexampleBall 1 2 yb z ≤
      crossSectionMass counterexampleBall 1 2 y z *
        crossSectionMass counterexampleBall 1 2 yb zb := by
  by_cases hy1 : y ≤ 1
  · refine sub_nonpos.mp ?_
    rw [crossSectionMass_mul_sub_counterexampleBall hyb.le (hzb.trans hz).le hzb.le
      hzy (hz.le.trans hzy) hy1]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (sub_nonpos.mpr (max_le_max_left yb hz.le))
  · have hy_abs_gt : ¬ |y| ≤ 1 := by
      rw [abs_of_pos (hyb.trans hy)]
      exact hy1
    rw [crossSectionMass_counterexampleBall y zb, crossSectionMass_counterexampleBall y z]
    simp only [hy_abs_gt, false_and, ↓reduceIte, zero_mul, le_rfl]

/-- **Global reversed cross-section mass inequality on
`Papers.arxiv_0803_0433.counterexampleBall`**: for all $0 < \bar y < y$ and $0 < \bar z < z$,
$$m(y, \bar z)\, m(\bar y, z) \le m(y, z)\, m(\bar y, \bar z),$$
reversing the log-submodular inequality satisfied by generalized Orlicz balls. -/
theorem crossSectionMass_mul_le_counterexampleBall {y yb z zb : ℝ}
    (hyb : 0 < yb) (hy : yb < y) (hzb : 0 < zb) (hz : zb < z) :
    crossSectionMass counterexampleBall 1 2 y zb *
        crossSectionMass counterexampleBall 1 2 yb z ≤
      crossSectionMass counterexampleBall 1 2 y z *
        crossSectionMass counterexampleBall 1 2 yb zb := by
  rcases le_total z y with hzy | hyz
  · exact crossSectionMass_mul_le_of_le hyb hy hzb hz hzy
  · rw [crossSectionMass_counterexampleBall_comm y zb,
      crossSectionMass_counterexampleBall_comm yb z,
      crossSectionMass_counterexampleBall_comm y z,
      crossSectionMass_counterexampleBall_comm yb zb,
      mul_comm (crossSectionMass counterexampleBall 1 2 zb y)]
    exact crossSectionMass_mul_le_of_le hzb hz hyb hy hyz

/-- **Quantitative positive lower bound on a product sub-box**: for $y \in (7/10, 8/10)$,
$\bar y \in (3/10, 4/10)$, $z \in (5/10, 6/10)$, and $\bar z \in (1/10, 2/10)$,
$$\frac{2}{25} \le m(y, z)\, m(\bar y, \bar z) - m(y, \bar z)\, m(\bar y, z).$$ -/
theorem le_crossSectionMass_mul_sub_counterexampleBall {y yb z zb : ℝ}
    (hy : y ∈ Set.Ioo (7 / 10 : ℝ) (8 / 10))
    (hyb : yb ∈ Set.Ioo (3 / 10 : ℝ) (4 / 10))
    (hz : z ∈ Set.Ioo (5 / 10 : ℝ) (6 / 10))
    (hzb : zb ∈ Set.Ioo (1 / 10 : ℝ) (2 / 10)) :
    (2 / 25 : ℝ) ≤
      crossSectionMass counterexampleBall 1 2 y z *
          crossSectionMass counterexampleBall 1 2 yb zb -
        crossSectionMass counterexampleBall 1 2 y zb *
          crossSectionMass counterexampleBall 1 2 yb z := by
  have hident := crossSectionMass_mul_sub_counterexampleBall
    (y := y) (yb := yb) (z := z) (zb := zb)
    (by linarith [hyb.1]) (by linarith [hz.1]) (by linarith [hzb.1])
    (by linarith [hz.2, hy.1]) (by linarith [hzb.2, hy.1]) (by linarith [hy.2])
  have hmax1 : max yb zb = yb := max_eq_left (by linarith [hzb.2, hyb.1])
  have hmax2 : max yb z = z := max_eq_right (by linarith [hyb.2, hz.1])
  rw [hmax1, hmax2] at hident
  have hneg :
      crossSectionMass counterexampleBall 1 2 y z *
          crossSectionMass counterexampleBall 1 2 yb zb -
        crossSectionMass counterexampleBall 1 2 y zb *
          crossSectionMass counterexampleBall 1 2 yb z =
        4 * (1 - y) * (z - yb) := by linarith
  rw [hneg]
  nlinarith [hy.2, hyb.2, hz.1]

/-! ### 3. Strictly Positive Coordinate Covariance & Isotropic Normalization -/

/-- For any even functions $f, g \colon \mathbb{R} \to \mathbb{R}$ nondecreasing on $[0, \infty)$,
the coordinate covariance $\mathrm{cov}_{\mu_K}(f(X_1), g(X_2))$ under
`Convex.uniformBodyMeasure counterexampleBall` is nonnegative. -/
theorem covariance_comp_coord_nonneg_counterexampleBall {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hg_mono : MonotoneOn g (Set.Ici 0)) :
    0 ≤ ProbabilityTheory.covariance (fun x ↦ f (x 1)) (fun x ↦ g (x 2))
      (uniformBodyMeasure counterexampleBall) :=
  covariance_comp_coord_nonneg_of_isUnconditional
    isCenteredSymmetricConvexBody_counterexampleBall
    isUnconditional_counterexampleBall (by decide : (1 : Fin 3) ≠ 2)
    hf_even hg_even hf_mono hg_mono
    fun _ _ _ _ hyb hy hzb hz ↦ crossSectionMass_mul_le_counterexampleBall hyb hy hzb hz

/-- **Strictly positive coordinate covariance on `Papers.arxiv_0803_0433.counterexampleBall`**:
for any even functions $f, g \colon \mathbb{R} \to \mathbb{R}$ strictly increasing on $[0, \infty)$,
$$0 < \mathrm{cov}_{\mu_K}\bigl(f(X_1), g(X_2)\bigr)$$
under the uniform probability measure on `Papers.arxiv_0803_0433.counterexampleBall`. -/
theorem covariance_comp_coord_pos_counterexampleBall {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_strict : StrictMonoOn f (Set.Ici 0)) (hg_strict : StrictMonoOn g (Set.Ici 0)) :
    0 < ProbabilityTheory.covariance (fun x ↦ f (x 1)) (fun x ↦ g (x 2))
      (uniformBodyMeasure counterexampleBall) :=
  covariance_comp_coord_pos_of_isUnconditional
    isCenteredSymmetricConvexBody_counterexampleBall
    isUnconditional_counterexampleBall (by decide : (1 : Fin 3) ≠ 2)
    hf_even hg_even hf_strict hg_strict
    (fun _ _ _ _ hyb hy hzb hz ↦ crossSectionMass_mul_le_counterexampleBall hyb hy hzb hz)
    (a₁ := 7 / 10) (b₁ := 8 / 10) (a₂ := 3 / 10) (b₂ := 4 / 10)
    (c₁ := 5 / 10) (d₁ := 6 / 10) (c₂ := 1 / 10) (d₂ := 2 / 10) (δ := 2 / 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun _ _ _ _ hy hyb hz hzb ↦ le_crossSectionMass_mul_sub_counterexampleBall hy hyb hz hzb

/-- **Failure of square negative correlation on `Papers.arxiv_0803_0433.counterexampleBall`**:
the squared coordinates $X_1^2$ and $X_2^2$ have strictly positive covariance under
`Convex.uniformBodyMeasure counterexampleBall`. -/
theorem covariance_sq_coord_pos_counterexampleBall :
    0 < ProbabilityTheory.covariance (fun x ↦ (x 1) ^ 2) (fun x ↦ (x 2) ^ 2)
      (uniformBodyMeasure counterexampleBall) :=
  covariance_comp_coord_pos_counterexampleBall
    (fun t ↦ neg_sq t) (fun t ↦ neg_sq t)
    (fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha (by decide))
    (fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha (by decide))

/-- Positive diagonal scaling factors $(c_0, c_1, c_2) \in (0, \infty)^3$ rescaling
`Papers.arxiv_0803_0433.counterexampleBall` into isotropic position via
`PaperLib.EuclideanSpace.diagLinearEquiv`. -/
@[expose] noncomputable def isotropicCounterexampleScale : Fin 3 → ℝ :=
  (isUnconditional_counterexampleBall.exists_diagLinearEquiv_isIsotropic
    (by decide : 1 ≤ 3) isConvexBody_counterexampleBall).choose
theorem isotropicCounterexampleScale_def :
    isotropicCounterexampleScale =
      (isUnconditional_counterexampleBall.exists_diagLinearEquiv_isIsotropic
        (by decide : 1 ≤ 3) isConvexBody_counterexampleBall).choose := rfl
/-- Every coordinate of `Papers.arxiv_0803_0433.isotropicCounterexampleScale` is strictly
positive. -/
theorem isotropicCounterexampleScale_pos (i : Fin 3) : 0 < isotropicCounterexampleScale i :=
  (isUnconditional_counterexampleBall.exists_diagLinearEquiv_isIsotropic
    (by decide : 1 ≤ 3) isConvexBody_counterexampleBall).choose_spec.choose i

/-- The **isotropic $1$-symmetric counterexample body** in $\mathbb{R}^3$, obtained by applying the
positive diagonal linear equivalence `Papers.arxiv_0803_0433.isotropicCounterexampleScale` to
`Papers.arxiv_0803_0433.counterexampleBall` so that it has volume $1$, barycenter $0$, and
isotropic second moments while preserving $1$-symmetry and strictly positive square coordinate
correlation. -/
@[expose] noncomputable def isotropicCounterexampleBody : Set (EuclideanSpace ℝ (Fin 3)) :=
  PaperLib.EuclideanSpace.diagLinearEquiv isotropicCounterexampleScale
    (fun i ↦ (isotropicCounterexampleScale_pos i).ne') '' counterexampleBall
theorem isotropicCounterexampleBody_def :
    isotropicCounterexampleBody =
      PaperLib.EuclideanSpace.diagLinearEquiv isotropicCounterexampleScale
        (fun i ↦ (isotropicCounterexampleScale_pos i).ne') '' counterexampleBall := rfl
/-- Defining specification of `Papers.arxiv_0803_0433.isotropicCounterexampleBody`: it is
simultaneously unconditional ($1$-symmetric), a full-dimensional convex body, and in isotropic
position. -/
theorem isotropicCounterexampleBody_spec :
    IsUnconditional isotropicCounterexampleBody ∧
      IsConvexBody isotropicCounterexampleBody ∧
      IsIsotropic isotropicCounterexampleBody :=
  (isUnconditional_counterexampleBall.exists_diagLinearEquiv_isIsotropic
    (by decide : 1 ≤ 3) isConvexBody_counterexampleBall).choose_spec.choose_spec
/-- `Papers.arxiv_0803_0433.isotropicCounterexampleBody` is unconditional ($1$-symmetric). -/
theorem isUnconditional_isotropicCounterexampleBody :
    IsUnconditional isotropicCounterexampleBody := isotropicCounterexampleBody_spec.1
/-- `Papers.arxiv_0803_0433.isotropicCounterexampleBody` is a full-dimensional convex body in
$\mathbb{R}^3$. -/
theorem isConvexBody_isotropicCounterexampleBody :
    IsConvexBody isotropicCounterexampleBody := isotropicCounterexampleBody_spec.2.1
/-- `Papers.arxiv_0803_0433.isotropicCounterexampleBody` is in isotropic position
(`volume.real = 1`, barycenter $0$, and constant directional second moments). -/
theorem isIsotropic_isotropicCounterexampleBody :
    IsIsotropic isotropicCounterexampleBody := isotropicCounterexampleBody_spec.2.2
/-- `Papers.arxiv_0803_0433.isotropicCounterexampleBody` is a centered symmetric convex body in
$\mathbb{R}^3$. -/
theorem isCenteredSymmetricConvexBody_isotropicCounterexampleBody :
    IsCenteredSymmetricConvexBody isotropicCounterexampleBody :=
  isUnconditional_isotropicCounterexampleBody.isCenteredSymmetricConvexBody
    isConvexBody_isotropicCounterexampleBody

/-- `Papers.arxiv_0803_0433.isotropicCounterexampleBody` is not a generalized Orlicz ball. -/
theorem not_isGeneralizedOrliczBall_isotropicCounterexampleBody :
    ¬ IsGeneralizedOrliczBall isotropicCounterexampleBody := by
  intro horl
  let c := isotropicCounterexampleScale
  have hc_inv : ∀ i : Fin 3, 0 < (c i)⁻¹ := fun i ↦ inv_pos.mpr (isotropicCounterexampleScale_pos i)
  have himg := horl.image_diagLinearEquiv_pos (fun i ↦ (c i)⁻¹) hc_inv
  have hcomp :
      (PaperLib.EuclideanSpace.diagLinearEquiv (fun i ↦ (c i)⁻¹)
          (fun i ↦ (hc_inv i).ne')) ∘
        (PaperLib.EuclideanSpace.diagLinearEquiv c
          (fun i ↦ (isotropicCounterexampleScale_pos i).ne')) = id := by
    funext x; ext i
    simp [c, ← mul_assoc, inv_mul_cancel₀ (isotropicCounterexampleScale_pos i).ne']
  rw [isotropicCounterexampleBody_def, ← Set.image_comp, hcomp, Set.image_id] at himg
  exact not_isGeneralizedOrliczBall_counterexampleBall himg

/-- Diagonal pushforward identity for coordinate covariances on
`Papers.arxiv_0803_0433.isotropicCounterexampleBody`: for any coordinates $i, j$ and functions
$f, g \colon \mathbb{R} \to \mathbb{R}$, $\mathrm{cov}_{\mu}(f(X_i), g(X_j))$ on
`Papers.arxiv_0803_0433.isotropicCounterexampleBody` equals
$\mathrm{cov}_{\mu_K}(f(c_i X_i), g(c_j X_j))$ on `Papers.arxiv_0803_0433.counterexampleBall`. -/
theorem covariance_comp_coord_isotropicCounterexampleBody (i j : Fin 3) (f g : ℝ → ℝ) :
    ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j))
        (uniformBodyMeasure isotropicCounterexampleBody) =
      ProbabilityTheory.covariance
        (fun x ↦ f (isotropicCounterexampleScale i * x i))
        (fun x ↦ g (isotropicCounterexampleScale j * x j))
        (uniformBodyMeasure counterexampleBall) := by
  let T := PaperLib.EuclideanSpace.diagLinearEquiv isotropicCounterexampleScale
    (fun k ↦ (isotropicCounterexampleScale_pos k).ne')
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (uniformBodyMeasure counterexampleBall)
      (uniformBodyMeasure isotropicCounterexampleBody) := by
    rw [isotropicCounterexampleBody_def]
    exact PaperLib.EuclideanSpace.measurePreserving_diagLinearEquiv_uniformBodyMeasure
      isotropicCounterexampleScale (fun k ↦ (isotropicCounterexampleScale_pos k).ne')
      isConvexBody_counterexampleBall.volumeReal_pos
      isConvexBody_counterexampleBall.volume_ne_top
  have he (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
      (e x) k = isotropicCounterexampleScale k * x k := by
    change (T x) k = _
    exact PaperLib.EuclideanSpace.diagLinearEquiv_apply _ _ x k
  rw [← hmp.map_eq,
    ProbabilityTheory.covariance_map_equiv (fun x ↦ f (x i)) (fun x ↦ g (x j)) e]
  simp only [Function.comp_def, he]

/-- For any even functions $f, g \colon \mathbb{R} \to \mathbb{R}$ nondecreasing on $[0, \infty)$,
the coordinate covariance $\mathrm{cov}_{\mu}(f(X_1), g(X_2))$ on the isotropic $1$-symmetric body
`Papers.arxiv_0803_0433.isotropicCounterexampleBody` is nonnegative. -/
theorem covariance_comp_coord_nonneg_isotropicCounterexampleBody {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hg_mono : MonotoneOn g (Set.Ici 0)) :
    0 ≤ ProbabilityTheory.covariance (fun x ↦ f (x 1)) (fun x ↦ g (x 2))
      (uniformBodyMeasure isotropicCounterexampleBody) := by
  have hc1 := isotropicCounterexampleScale_pos 1
  have hc2 := isotropicCounterexampleScale_pos 2
  rw [covariance_comp_coord_isotropicCounterexampleBody 1 2 f g]
  exact covariance_comp_coord_nonneg_counterexampleBall
    (fun t ↦ by simpa [mul_neg] using hf_even (isotropicCounterexampleScale 1 * t))
    (fun t ↦ by simpa [mul_neg] using hg_even (isotropicCounterexampleScale 2 * t))
    (fun _ ha _ hb hab ↦ hf_mono (mul_nonneg hc1.le ha) (mul_nonneg hc1.le hb)
      (mul_le_mul_of_nonneg_left hab hc1.le))
    (fun _ ha _ hb hab ↦ hg_mono (mul_nonneg hc2.le ha) (mul_nonneg hc2.le hb)
      (mul_le_mul_of_nonneg_left hab hc2.le))

/-- **Strictly positive coordinate covariance on the isotropic $1$-symmetric body
`Papers.arxiv_0803_0433.isotropicCounterexampleBody`**: for any even functions
$f, g \colon \mathbb{R} \to \mathbb{R}$ strictly increasing on $[0, \infty)$,
$$0 < \mathrm{cov}_{\mu}\bigl(f(X_1), g(X_2)\bigr)$$
under the uniform probability measure on
`Papers.arxiv_0803_0433.isotropicCounterexampleBody`. -/
theorem covariance_comp_coord_pos_isotropicCounterexampleBody {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_strict : StrictMonoOn f (Set.Ici 0)) (hg_strict : StrictMonoOn g (Set.Ici 0)) :
    0 < ProbabilityTheory.covariance (fun x ↦ f (x 1)) (fun x ↦ g (x 2))
      (uniformBodyMeasure isotropicCounterexampleBody) := by
  have hc1 := isotropicCounterexampleScale_pos 1
  have hc2 := isotropicCounterexampleScale_pos 2
  rw [covariance_comp_coord_isotropicCounterexampleBody 1 2 f g]
  exact covariance_comp_coord_pos_counterexampleBall
    (fun t ↦ by simpa [mul_neg] using hf_even (isotropicCounterexampleScale 1 * t))
    (fun t ↦ by simpa [mul_neg] using hg_even (isotropicCounterexampleScale 2 * t))
    (fun _ ha _ hb hab ↦ hf_strict (mul_nonneg hc1.le ha) (mul_nonneg hc1.le hb)
      (mul_lt_mul_of_pos_left hab hc1))
    (fun _ ha _ hb hab ↦ hg_strict (mul_nonneg hc2.le ha) (mul_nonneg hc2.le hb)
      (mul_lt_mul_of_pos_left hab hc2))

/-- **Isotropic $1$-symmetric counterexample to square negative correlation**: on the volume-$1$
isotropic unconditional convex body `Papers.arxiv_0803_0433.isotropicCounterexampleBody` in
$\mathbb{R}^3$, the squared coordinates $X_1^2$ and $X_2^2$ have strictly positive covariance. -/
theorem covariance_sq_coord_pos_isotropicCounterexampleBody :
    0 < ProbabilityTheory.covariance (fun x ↦ (x 1) ^ 2) (fun x ↦ (x 2) ^ 2)
      (uniformBodyMeasure isotropicCounterexampleBody) :=
  covariance_comp_coord_pos_isotropicCounterexampleBody
    (fun t ↦ neg_sq t) (fun t ↦ neg_sq t)
    (fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha (by decide))
    (fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha (by decide))

end Papers.arxiv_0803_0433

end
