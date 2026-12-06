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

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.OrliczFunction
public import PaperLib.Geometry.Convex.UnconditionalConvex.Basic

import Mathlib.Analysis.Convex.Continuous

/-!
# Definitions, Generalized Orlicz Balls, and Two-Coordinate Cross-Section Slices

Foundational definitions and structural APIs for Jakub Onufry Wojtaszczyk's paper
*"The square negative correlation property for generalized Orlicz balls"* (`arXiv:0803.0433v1`):
- **Radial variance parameter and Euclidean norm concentration**: `radialVarianceParam`
  ($\sigma_K$) and `IsNormConcentrated` ($\varepsilon$-norm concentration around
  $\sqrt{n}\, L_K$), with $\mathbb{E}_K[\|X\|^2] = n L_K^2$ and
  $\sigma_K^2 = n\,\mathrm{Var}_K(\|X\|^2) / (\mathbb{E}_K[\|X\|^2])^2$.
- **Young functions and generalized Orlicz balls**: `IsYoungFunction`,
  `generalizedOrliczBall`, and `IsGeneralizedOrliczBall`, with automatic continuity,
  equivalence with `PaperLib.MusielakOrliczSeq.IsOrliczFunction`, convex-body and Minkowski gauge
  norm APIs, and isotropic diagonal rescaling.
- **Two-coordinate cross-section slice mass and Fubini integration**:
  `embedTwoCoords`, `embedTwoCoordsMeasurableEquiv`,
  `crossSectionMass` ($m(y, z)$), Fubini slice integration, unconditional sign invariance,
  and automatic $L^2$/$L^1$ integrability of even monotone coordinate functions on bounded bodies.

## Main declarations

- **Radial variance & concentration**: `radialVarianceParam`,
  `radialVarianceParam_sq`,
  `radialVarianceParam_sq_eq_mul_variance_div_expectation_sq`, `IsNormConcentrated`.
- **Young functions & Orlicz balls**: `IsYoungFunction`,
  `IsYoungFunction.continuousOn`, `IsYoungFunction.tendsto_atTop`,
  `isYoungFunction_iff_isOrliczFunction`, `IsYoungFunction.comp_mul_pos`,
  `isYoungFunction_rpow`, `not_isYoungFunction_zero`,
  `generalizedOrliczBall`, `IsGeneralizedOrliczBall`,
  `isGeneralizedOrliczBall_rpow`, `isGeneralizedOrliczBall_iff_exists_gauge_le`,
  `IsGeneralizedOrliczBall.image_diagLinearEquiv_pos`,
  `exists_diagScale_isGeneralizedOrliczBall_and_isIsotropic`.
- **Cross-section slices & automatic $L^2$ membership**: `embedTwoCoords`,
  `embedTwoCoordsEquiv`, `embedTwoCoordsMeasurableEquiv`,
  `measurePreserving_embedTwoCoordsMeasurableEquiv`, `crossSectionMass`,
  `measurable_crossSectionMass`, `integrable_crossSectionMass`,
  `integral_crossSectionMass`, `integrableOn_comp_twoCoords_iff`,
  `integrable_crossSectionMass_mul_of_integrableOn`,
  `setIntegral_comp_twoCoords_eq_integral_crossSectionMass_mul`,
  `crossSectionMass_neg_left`, `crossSectionMass_neg_right`,
  `memLp_two_comp_coord_of_even_monotoneOn`,
  `integrableOn_comp_coord_of_even_monotoneOn`,
  `integrableOn_coord_mul_of_even_monotoneOn`.

## Source correspondence

`main.tex`:
- Section 1 & Notation (lines 148–186): `radialVarianceParam`,
  `radialVarianceParam_sq_eq_mul_variance_div_expectation_sq`, `IsYoungFunction`,
  `generalizedOrliczBall`, `IsGeneralizedOrliczBall`,
  `isGeneralizedOrliczBall_iff_exists_gauge_le`, `isYoungFunction_rpow`.
- Section 2 (lines 188–190, 200, 208): `crossSectionMass`,
  `setIntegral_comp_twoCoords_eq_integral_crossSectionMass_mul`,
  `crossSectionMass_neg_left`, `crossSectionMass_neg_right`,
  `memLp_two_comp_coord_of_even_monotoneOn`.
- Section 4 (line 313): `IsNormConcentrated`.
-/

public section
noncomputable section
open Convex Filter MeasureTheory ProbabilityTheory Set Topology
open PaperLib.Convex (IsUnconditional isUnconditional_iff)
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_0803_0433

/-! ### 1. Radial Variance Parameter $\sigma_K$ and $\varepsilon$-Norm Concentration -/

/-- The **radial variance parameter** $\sigma_K \ge 0$ of a body $K \subseteq \mathbb{R}^n$,
defined by $\sigma_K = \sqrt{\mathrm{Var}_{\mu_K}(\|X\|^2) / (n L_K^4)}$, where $\mu_K$ is
`Convex.uniformBodyMeasure K` and $L_K$ is `Convex.isotropicConstant K`. -/
@[expose] noncomputable def radialVarianceParam {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  √(ProbabilityTheory.variance (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      (Convex.uniformBodyMeasure K) / ((n : ℝ) * (Convex.isotropicConstant K) ^ 4))
theorem radialVarianceParam_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    radialVarianceParam K =
      √(ProbabilityTheory.variance (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
          (uniformBodyMeasure K) / ((n : ℝ) * (isotropicConstant K) ^ 4)) := rfl
/-- The radial variance parameter `Papers.arxiv_0803_0433.radialVarianceParam K` is always
nonnegative. -/
theorem radialVarianceParam_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ radialVarianceParam K := Real.sqrt_nonneg _

/-- Squared radial variance formula $\sigma_K^2 = \mathrm{Var}_{\mu_K}(\|X\|^2) / (n L_K^4)$ in
positive dimension when $L_K > 0$. -/
theorem radialVarianceParam_sq {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hL : 0 < isotropicConstant K) :
    (radialVarianceParam K) ^ 2 =
      ProbabilityTheory.variance (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        (uniformBodyMeasure K) / ((n : ℝ) * (isotropicConstant K) ^ 4) := by
  have hden : 0 < (n : ℝ) * (isotropicConstant K) ^ 4 :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) (pow_pos hL 4)
  rw [radialVarianceParam_def]
  exact Real.sq_sqrt (div_nonneg (variance_nonneg _ _) hden.le)

/-- Equivalent dimensionless formula
$\sigma_K^2 = n\,\mathrm{Var}_{\mu_K}(\|X\|^2) / (\mathbb{E}_{\mu_K}[\|X\|^2])^2$ for any compact
isotropic set $K \subseteq \mathbb{R}^n$ in dimension $n \ge 1$. -/
theorem radialVarianceParam_sq_eq_mul_variance_div_expectation_sq {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hiso : IsIsotropic K) :
    (radialVarianceParam K) ^ 2 =
      (n : ℝ) * ProbabilityTheory.variance (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        (uniformBodyMeasure K) / (∫ x, ‖x‖ ^ 2 ∂(uniformBodyMeasure K)) ^ 2 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hfinrank : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rwa [finrank_euclideanSpace_fin]
  have hsq : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) K :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hK
  have hL : 0 < isotropicConstant K :=
    hiso.isotropicConstant_pos hfinrank hK.measure_lt_top.ne hsq
  rw [radialVarianceParam_sq hn hL,
    PaperLib.Convex.IsIsotropic.integral_uniformBodyMeasure_norm_sq hK hiso]
  have hL_ne : isotropicConstant K ≠ 0 := hL.ne'
  field_simp [hn_real, hL_ne]

/-- A body $K \subseteq \mathbb{R}^n$ satisfies the **$\varepsilon$-norm concentration property**
if $\mathbb{P}_K\bigl(|\|X\| / \sqrt{n} - L_K| \ge \varepsilon L_K\bigr) \le \varepsilon$ under
`Convex.uniformBodyMeasure K`. -/
@[expose] def IsNormConcentrated {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) : Prop :=
  (Convex.uniformBodyMeasure K).real
    {x | ε * Convex.isotropicConstant K ≤ |‖x‖ / √(n : ℝ) - Convex.isotropicConstant K|} ≤ ε
theorem isNormConcentrated_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    IsNormConcentrated K ε = ((uniformBodyMeasure K).real
      {x | ε * isotropicConstant K ≤ |‖x‖ / √(n : ℝ) - isotropicConstant K|} ≤ ε) := rfl
@[simp, grind =] theorem isNormConcentrated_iff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ} :
    IsNormConcentrated K ε ↔ (uniformBodyMeasure K).real
      {x | ε * isotropicConstant K ≤ |‖x‖ / √(n : ℝ) - isotropicConstant K|} ≤ ε := Iff.rfl

/-! ### 2. Young Functions and Generalized Orlicz Balls -/

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is a **Young function** on $[0, \infty)$ if it
is convex on $[0, \infty)$, strictly increasing on $[0, \infty)$, and satisfies $f(0) = 0$. -/
@[expose] def IsYoungFunction (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici 0) f ∧ StrictMonoOn f (Set.Ici 0) ∧ f 0 = 0
theorem isYoungFunction_def (f : ℝ → ℝ) :
    IsYoungFunction f = (ConvexOn ℝ (Set.Ici 0) f ∧ StrictMonoOn f (Set.Ici 0) ∧ f 0 = 0) := rfl
@[simp, grind =] theorem isYoungFunction_iff {f : ℝ → ℝ} :
    IsYoungFunction f ↔ ConvexOn ℝ (Set.Ici 0) f ∧ StrictMonoOn f (Set.Ici 0) ∧ f 0 = 0 := Iff.rfl
/-- Convexity of a Young function on $[0, \infty)$. -/
theorem IsYoungFunction.convexOn {f : ℝ → ℝ} (hf : IsYoungFunction f) :
    ConvexOn ℝ (Set.Ici 0) f := hf.1
/-- Strict monotonicity of a Young function on $[0, \infty)$. -/
theorem IsYoungFunction.strictMonoOn {f : ℝ → ℝ} (hf : IsYoungFunction f) :
    StrictMonoOn f (Set.Ici 0) := hf.2.1
/-- Monotonicity of a Young function on $[0, \infty)$. -/
theorem IsYoungFunction.monotoneOn {f : ℝ → ℝ} (hf : IsYoungFunction f) :
    MonotoneOn f (Set.Ici 0) := hf.strictMonoOn.monotoneOn
/-- Vanishing of a Young function at $0$. -/
theorem IsYoungFunction.map_zero {f : ℝ → ℝ} (hf : IsYoungFunction f) : f 0 = 0 := hf.2.2
/-- Strict positivity of a Young function on $(0, \infty)$. -/
theorem IsYoungFunction.pos_of_pos {f : ℝ → ℝ} (hf : IsYoungFunction f) {t : ℝ} (ht : 0 < t) :
    0 < f t := by
  rw [← hf.map_zero]; exact hf.strictMonoOn (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht
/-- Nonnegativity of a Young function on $[0, \infty)$. -/
theorem IsYoungFunction.nonneg {f : ℝ → ℝ} (hf : IsYoungFunction f) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  rw [← hf.map_zero]; exact hf.monotoneOn (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
/-- On $[0, \infty)$, a Young function vanishes if and only if its argument is $0$. -/
theorem IsYoungFunction.eq_zero_iff {f : ℝ → ℝ} (hf : IsYoungFunction f) {t : ℝ} (ht : 0 ≤ t) :
    f t = 0 ↔ t = 0 :=
  ⟨fun h ↦ by by_contra hne; exact (hf.pos_of_pos (lt_of_le_of_ne ht (Ne.symm hne))).ne' h,
    fun h ↦ h ▸ hf.map_zero⟩
/-- Star-shaped scaling $f(\theta t) \le \theta f(t)$ for $\theta \in [0, 1]$ and $t \ge 0$. -/
theorem IsYoungFunction.map_mul_le {f : ℝ → ℝ} (hf : IsYoungFunction f) {θ t : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t) : f (θ * t) ≤ θ * f t := by
  simpa [smul_eq_mul, hf.map_zero] using
    hf.convexOn.2 ht (le_rfl : (0 : ℝ) ∈ Ici 0) hθ0 (sub_nonneg.mpr hθ1) (add_sub_cancel θ 1)
/-- `Papers.arxiv_0803_0433.IsYoungFunction` depends only on the restriction of $f$ to
$[0, \infty)$. -/
theorem IsYoungFunction.congr {f g : ℝ → ℝ} (hf : IsYoungFunction f)
    (hfg : Set.EqOn f g (Set.Ici 0)) : IsYoungFunction g :=
  ⟨hf.convexOn.congr hfg, hf.strictMonoOn.congr hfg,
    (hfg (le_rfl : (0 : ℝ) ∈ Ici 0)).symm.trans hf.map_zero⟩

/-- Every Young function is automatically continuous on $[0, \infty)$: on $(0, \infty)$ by
convexity on an open interval, and at $0^+$ by the squeeze $0 \le f(t) \le t f(1)$ on $[0, 1]$. -/
theorem IsYoungFunction.continuousOn {f : ℝ → ℝ} (hf : IsYoungFunction f) :
    ContinuousOn f (Set.Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [ContinuousWithinAt, hf.map_zero]
    have hlo : ∀ᶠ s in 𝓝[≥] (0 : ℝ), (0 : ℝ) ≤ f s := by
      filter_upwards [self_mem_nhdsWithin] with _ hs; exact hf.nonneg hs
    have hhi : ∀ᶠ s in 𝓝[≥] (0 : ℝ), f s ≤ s * f 1 := by
      filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ)] with _ hs
      simpa using hf.map_mul_le hs.1 hs.2 zero_le_one
    have hc : Continuous (fun s : ℝ ↦ s * f 1) := continuous_id.mul continuous_const
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hc.continuousWithinAt (s := Ici (0 : ℝ)) (x := 0)).tendsto) hlo hhi
  · have hcont_int : ContinuousOn f (Ioi 0) := by
      simpa [interior_Ici] using hf.convexOn.continuousOn_interior
    exact (hcont_int.continuousAt (Ioi_mem_nhds ht_pos)).continuousWithinAt

/-- Every Young function diverges to $+\infty$ as $t \to +\infty$. -/
theorem IsYoungFunction.tendsto_atTop {f : ℝ → ℝ} (hf : IsYoungFunction f) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  have hf1 : 0 < f 1 := hf.pos_of_pos zero_lt_one
  refine ⟨max 1 (M / f 1), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hle : f 1 ≤ t⁻¹ * f t := by
    simpa [inv_mul_cancel₀ ht0.ne'] using
      hf.map_mul_le (inv_nonneg.mpr ht0.le) (inv_le_one_of_one_le₀ ht1) ht0.le
  have hmul : t * f 1 ≤ f t := by
    have h := mul_le_mul_of_nonneg_left hle ht0.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at h
  exact ((div_le_iff₀ hf1).mp ((le_max_right _ _).trans ht)).trans hmul

/-- Equivalence between `Papers.arxiv_0803_0433.IsYoungFunction` and
`PaperLib.MusielakOrliczSeq.IsOrliczFunction`. -/
theorem isYoungFunction_iff_isOrliczFunction {f : ℝ → ℝ} :
    IsYoungFunction f ↔ PaperLib.MusielakOrliczSeq.IsOrliczFunction f := by
  refine ⟨fun hf ↦ PaperLib.MusielakOrliczSeq.isOrliczFunction_iff.mpr
    ⟨hf.continuousOn, hf.convexOn, hf.map_zero, fun _ ht ↦ hf.pos_of_pos ht⟩, fun hf ↦ ?_⟩
  let Φ := PaperLib.MusielakOrliczSeq.OrliczFun.ofIsOrliczFunction f hf
  exact ⟨Φ.convexOn, Φ.strictMonoOn, Φ.map_zero⟩

/-- Positive argument scaling $t \mapsto f(c t)$ ($c > 0$) preserves
`Papers.arxiv_0803_0433.IsYoungFunction`. -/
theorem IsYoungFunction.comp_mul_pos {f : ℝ → ℝ} (hf : IsYoungFunction f) {c : ℝ} (hc : 0 < c) :
    IsYoungFunction (fun t ↦ f (c * t)) := by
  refine ⟨⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun x hx y hy hxy ↦ hf.strictMonoOn (mul_nonneg hc.le hx) (mul_nonneg hc.le hy)
      (mul_lt_mul_of_pos_left hxy hc), by simp [hf.map_zero]⟩
  simp only [smul_eq_mul]
  rw [show c * (a * x + b * y) = a * (c * x) + b * (c * y) by ring]
  simpa only [smul_eq_mul] using hf.convexOn.2 (mul_nonneg hc.le hx) (mul_nonneg hc.le hy) ha hb hab

/-- Power functions $t \mapsto |t|^p$ are Young functions for every $p \ge 1$. -/
theorem isYoungFunction_rpow {p : ℝ} (hp : 1 ≤ p) : IsYoungFunction (fun t : ℝ ↦ |t| ^ p) :=
  (isYoungFunction_iff_isOrliczFunction.mpr
    (PaperLib.MusielakOrliczSeq.OrliczFun.power p hp).isOrliczFunction).congr fun _ ht ↦ by
      simp [abs_of_nonneg ht]

/-- Negative witness: the identically zero function is not a Young function. -/
theorem not_isYoungFunction_zero : ¬ IsYoungFunction (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.pos_of_pos zero_lt_one)

/-- The **generalized Orlicz ball** $K = \{x \in \mathbb{R}^n \mid \sum_{i=1}^n f_i(|x_i|) \le 1\}$
associated to an $n$-tuple of coordinate functions $f_1, \dots, f_n$. -/
@[expose] def generalizedOrliczBall {n : ℕ} (f : Fin n → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∑ i : Fin n, f i |x i| ≤ 1}
theorem generalizedOrliczBall_def {n : ℕ} (f : Fin n → ℝ → ℝ) :
    generalizedOrliczBall f = {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, f i |x i| ≤ 1} := rfl
@[simp, grind =] theorem mem_generalizedOrliczBall_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ generalizedOrliczBall f ↔ ∑ i : Fin n, f i |x i| ≤ 1 := Iff.rfl
private lemma continuous_sum_young_abs {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, f i |x i|) := by
  suffices ∀ s : Finset (Fin n),
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, f i |x i|) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    have hi : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ f i |x i|) :=
      (hf i).continuousOn.comp_continuous (EuclideanSpace.proj i).continuous.abs
        fun x ↦ abs_nonneg (x i)
    have hadd : Continuous
        (fun x : EuclideanSpace ℝ (Fin n) ↦ f i |x i| + ∑ j ∈ s, f j |x j|) := hi.add ih
    exact hadd.congr fun x ↦ (Finset.sum_insert (f := fun j : Fin n ↦ f j |x j|) his).symm
/-- Every generalized Orlicz ball defined by Young functions is convex. -/
theorem convex_generalizedOrliczBall {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) : Convex ℝ (generalizedOrliczBall f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_generalizedOrliczBall_iff] at hx hy ⊢
  have hterm (i : Fin n) : f i |(a • x + b • y) i| ≤ a * f i |x i| + b * f i |y i| := by
    have htri : |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    exact ((hf i).monotoneOn (abs_nonneg _)
      (add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))) htri).trans
      (by simpa only [smul_eq_mul] using
        (hf i).convexOn.2 (abs_nonneg (x i)) (abs_nonneg (y i)) ha hb hab)
  calc ∑ i : Fin n, f i |(a • x + b • y) i|
      ≤ ∑ i : Fin n, (a * f i |x i| + b * f i |y i|) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = a * (∑ i : Fin n, f i |x i|) + b * (∑ i : Fin n, f i |y i|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith
/-- Every generalized Orlicz ball defined by Young functions is closed in $\mathbb{R}^n$. -/
theorem isClosed_generalizedOrliczBall {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) : IsClosed (generalizedOrliczBall f) :=
  isClosed_le (continuous_sum_young_abs hf) continuous_const
/-- Every generalized Orlicz ball defined by Young functions is bounded in $\mathbb{R}^n$. -/
theorem isBounded_generalizedOrliczBall {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) : Bornology.IsBounded (generalizedOrliczBall f) := by
  let Φ : Fin n → PaperLib.MusielakOrliczSeq.OrliczFun := fun i ↦
    PaperLib.MusielakOrliczSeq.OrliczFun.ofIsOrliczFunction (f i)
      (isYoungFunction_iff_isOrliczFunction.mp (hf i))
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
    (r := √(∑ i : Fin n, ((Φ i).inv 1) ^ 2))).subset fun x hx ↦ ?_
  rw [mem_generalizedOrliczBall_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsingle : f i |x i| ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ (hf j).nonneg (abs_nonneg (x j))) (Finset.mem_univ i)).trans hx
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg (x i))
    (((Φ i).le_inv_iff zero_le_one (abs_nonneg (x i))).mpr hsingle) 2
/-- Every generalized Orlicz ball defined by Young functions is compact. -/
theorem isCompact_generalizedOrliczBall {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) : IsCompact (generalizedOrliczBall f) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_generalizedOrliczBall hf) (isBounded_generalizedOrliczBall hf)
/-- The origin lies in the interior of every generalized Orlicz ball defined by Young functions. -/
theorem zero_mem_interior_generalizedOrliczBall {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (generalizedOrliczBall f) :=
  mem_interior.mpr ⟨{x | ∑ i : Fin n, f i |x i| < 1},
    fun _ hx ↦ mem_generalizedOrliczBall_iff.mpr (le_of_lt hx),
    isOpen_lt (continuous_sum_young_abs hf) continuous_const, by simp [(hf _).map_zero]⟩
/-- Every generalized Orlicz ball is unconditional ($1$-symmetric). -/
theorem isUnconditional_generalizedOrliczBall {n : ℕ} (f : Fin n → ℝ → ℝ) :
    IsUnconditional (generalizedOrliczBall f) := isUnconditional_iff.mpr fun ε x hx ↦ by
  rw [mem_generalizedOrliczBall_iff] at hx ⊢
  simpa only [PaperLib.EuclideanSpace.abs_signFlip_apply] using hx
/-- Every generalized Orlicz ball defined by Young functions is a centered symmetric convex body,
equipping `EuclideanSpace ℝ (Fin n)` with the generalized Orlicz norm
`gauge (generalizedOrliczBall f)` via `Convex.MinkowskiNormedSpace`. -/
theorem isCenteredSymmetricConvexBody_generalizedOrliczBall {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) :
    IsCenteredSymmetricConvexBody (generalizedOrliczBall f) :=
  (isCenteredSymmetricConvexBody_iff _).mpr
    ⟨convex_generalizedOrliczBall hf, isClosed_generalizedOrliczBall hf,
      isBounded_generalizedOrliczBall hf, zero_mem_interior_generalizedOrliczBall hf,
      fun _ hx ↦ (isUnconditional_generalizedOrliczBall f).neg_mem hx⟩
/-- Luxemburg–Minkowski gauge characterization: for Young functions $f_i$, the Minkowski gauge of
`Papers.arxiv_0803_0433.generalizedOrliczBall f` is at most $1$ if and only if
$\sum_i f_i(|x_i|) \le 1$. -/
theorem gauge_generalizedOrliczBall_le_one_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) (x : EuclideanSpace ℝ (Fin n)) :
    gauge (generalizedOrliczBall f) x ≤ 1 ↔ ∑ i : Fin n, f i |x i| ≤ 1 :=
  (isCenteredSymmetricConvexBody_generalizedOrliczBall hf).mem_iff_gauge_le_one.symm.trans
    mem_generalizedOrliczBall_iff
/-- Every generalized Orlicz ball defined by Young functions is a full-dimensional convex body. -/
theorem isConvexBody_generalizedOrliczBall {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) : IsConvexBody (generalizedOrliczBall f) :=
  isConvexBody_iff.mpr ⟨convex_generalizedOrliczBall hf, isCompact_generalizedOrliczBall hf,
    ⟨0, zero_mem_interior_generalizedOrliczBall hf⟩⟩
/-- Every generalized Orlicz ball defined by Young functions has positive real Lebesgue volume. -/
theorem volume_real_pos_generalizedOrliczBall {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) : 0 < volume.real (generalizedOrliczBall f) :=
  (isConvexBody_generalizedOrliczBall hf).volumeReal_pos
/-- Every generalized Orlicz ball defined by Young functions has finite Lebesgue measure. -/
theorem volume_ne_top_generalizedOrliczBall {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) : volume (generalizedOrliczBall f) ≠ ⊤ :=
  (isConvexBody_generalizedOrliczBall hf).volume_ne_top

/-- Applying a positive diagonal linear equivalence
`PaperLib.EuclideanSpace.diagLinearEquiv c` ($c_i > 0$) maps
`Papers.arxiv_0803_0433.generalizedOrliczBall f` onto the generalized Orlicz ball with
coordinate functions $t \mapsto f_i(c_i^{-1} t)$. -/
theorem image_diagLinearEquiv_generalizedOrliczBall_pos {n : ℕ} (f : Fin n → ℝ → ℝ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    PaperLib.EuclideanSpace.diagLinearEquiv c (fun i ↦ (hc i).ne') '' generalizedOrliczBall f =
      generalizedOrliczBall (fun i t ↦ f i ((c i)⁻¹ * t)) := by
  let T := PaperLib.EuclideanSpace.diagLinearEquiv c (fun i ↦ (hc i).ne')
  ext y; refine ⟨?_, fun hy ↦ ⟨T.symm y, ?_, T.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_generalizedOrliczBall_iff] at hx ⊢
    have hsum : (∑ i : Fin n, f i ((c i)⁻¹ * |(T x) i|)) = ∑ i : Fin n, f i |x i| :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [PaperLib.EuclideanSpace.diagLinearEquiv_apply, abs_mul, abs_of_pos (hc i),
          inv_mul_cancel_left₀ (hc i).ne']
    rwa [hsum]
  · rw [mem_generalizedOrliczBall_iff] at hy ⊢
    have hsum : (∑ i : Fin n, f i |(T.symm y) i|) = ∑ i : Fin n, f i ((c i)⁻¹ * |y i|) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [PaperLib.EuclideanSpace.diagLinearEquiv_symm_apply, abs_mul,
          abs_of_pos (inv_pos.mpr (hc i))]
    rwa [hsum]

/-- A subset $K \subseteq \mathbb{R}^n$ is a **generalized Orlicz ball** if
$K = \{x \mid \sum_{i=1}^n f_i(|x_i|) \le 1\}$ for some Young functions $f_1, \dots, f_n$. -/
@[expose] def IsGeneralizedOrliczBall {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ f : Fin n → ℝ → ℝ, (∀ i, IsYoungFunction (f i)) ∧ K = generalizedOrliczBall f
theorem isGeneralizedOrliczBall_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsGeneralizedOrliczBall K =
      (∃ f : Fin n → ℝ → ℝ, (∀ i, IsYoungFunction (f i)) ∧ K = generalizedOrliczBall f) := rfl
@[simp, grind =] theorem isGeneralizedOrliczBall_iff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsGeneralizedOrliczBall K ↔
      ∃ f : Fin n → ℝ → ℝ, (∀ i, IsYoungFunction (f i)) ∧ K = generalizedOrliczBall f := Iff.rfl
/-- `Papers.arxiv_0803_0433.generalizedOrliczBall f` satisfies
`Papers.arxiv_0803_0433.IsGeneralizedOrliczBall` whenever every $f_i$ is a Young function. -/
theorem isGeneralizedOrliczBall_generalizedOrliczBall {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IsYoungFunction (f i)) :
    IsGeneralizedOrliczBall (generalizedOrliczBall f) := ⟨f, hf, rfl⟩
/-- Positive witness: the unit $\ell_p^n$ ball $\{x \in \mathbb{R}^n \mid \sum_i |x_i|^p \le 1\}$
is a generalized Orlicz ball for every $p \ge 1$. -/
theorem isGeneralizedOrliczBall_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    IsGeneralizedOrliczBall {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |x i| ^ p ≤ 1} :=
  ⟨fun _ t ↦ |t| ^ p, fun _ ↦ isYoungFunction_rpow hp, by ext x; simp⟩
/-- Every generalized Orlicz ball is a full-dimensional convex body. -/
theorem IsGeneralizedOrliczBall.isConvexBody {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsGeneralizedOrliczBall K) : IsConvexBody K :=
  let ⟨_, hf, hEq⟩ := hK; hEq ▸ isConvexBody_generalizedOrliczBall hf
/-- Every generalized Orlicz ball is a centered symmetric convex body. -/
theorem IsGeneralizedOrliczBall.isCenteredSymmetricConvexBody {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K) :
    IsCenteredSymmetricConvexBody K :=
  let ⟨_, hf, hEq⟩ := hK; hEq ▸ isCenteredSymmetricConvexBody_generalizedOrliczBall hf
/-- Every generalized Orlicz ball is unconditional ($1$-symmetric). -/
theorem IsGeneralizedOrliczBall.isUnconditional {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsGeneralizedOrliczBall K) : IsUnconditional K :=
  let ⟨f, _, hEq⟩ := hK; hEq ▸ isUnconditional_generalizedOrliczBall f
/-- Every generalized Orlicz ball is compact. -/
theorem IsGeneralizedOrliczBall.isCompact {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsGeneralizedOrliczBall K) : IsCompact K :=
  let ⟨_, hf, hEq⟩ := hK; hEq ▸ isCompact_generalizedOrliczBall hf

/-- **Equivalence with positive-radius balls in generalized Orlicz norms**: a subset
$K \subseteq \mathbb{R}^n$ is a generalized Orlicz ball iff $K$ is the closed ball of radius
$r > 0$ around $0$ in the Minkowski gauge norm of a generalized Orlicz ball. -/
theorem isGeneralizedOrliczBall_iff_exists_gauge_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsGeneralizedOrliczBall K ↔ ∃ (f : Fin n → ℝ → ℝ) (r : ℝ),
      (∀ i, IsYoungFunction (f i)) ∧ 0 < r ∧ K = {x | gauge (generalizedOrliczBall f) x ≤ r} := by
  refine ⟨fun ⟨f, hf, hK⟩ ↦ ⟨f, 1, hf, zero_lt_one, ?_⟩, fun ⟨f, r, hf, hr, hK⟩ ↦ ?_⟩
  · subst hK; ext x
    exact (isCenteredSymmetricConvexBody_generalizedOrliczBall hf).mem_iff_gauge_le_one
  · subst hK
    have hbody := isCenteredSymmetricConvexBody_generalizedOrliczBall hf
    have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
    refine ⟨fun i t ↦ f i (r⁻¹ * t), fun i ↦ (hf i).comp_mul_pos hrinv, ?_⟩
    ext x; simp only [Set.mem_ofPred_eq, mem_generalizedOrliczBall_iff]
    have hle : gauge (generalizedOrliczBall f) x ≤ r ↔
        r⁻¹ * gauge (generalizedOrliczBall f) x ≤ 1 := by rw [inv_mul_le_iff₀ hr, mul_one]
    have hg : r⁻¹ * gauge (generalizedOrliczBall f) x =
        gauge (generalizedOrliczBall f) (r⁻¹ • x) := by
      rw [hbody.gauge_smul r⁻¹ x, abs_of_pos hrinv]
    have hsum : (∑ i : Fin n, f i |(r⁻¹ • x) i|) = ∑ i : Fin n, f i (r⁻¹ * |x i|) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hrinv]
    rw [hle, hg, ← hbody.mem_iff_gauge_le_one, mem_generalizedOrliczBall_iff, hsum]

/-- Positive diagonal linear equivalences preserve
`Papers.arxiv_0803_0433.IsGeneralizedOrliczBall`. -/
theorem IsGeneralizedOrliczBall.image_diagLinearEquiv_pos {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsGeneralizedOrliczBall K)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    IsGeneralizedOrliczBall
      (PaperLib.EuclideanSpace.diagLinearEquiv c (fun i ↦ (hc i).ne') '' K) := by
  obtain ⟨f, hf, rfl⟩ := hK
  rw [image_diagLinearEquiv_generalizedOrliczBall_pos f c hc]
  exact ⟨fun i t ↦ f i ((c i)⁻¹ * t), fun i ↦ (hf i).comp_mul_pos (inv_pos.mpr (hc i)), rfl⟩

/-- **Existence of an isotropic diagonal rescaling within generalized Orlicz balls**: for $n \ge 1$
and Young functions $f_1, \dots, f_n$, there exist scalars $c_1, \dots, c_n > 0$ such that
`Papers.arxiv_0803_0433.generalizedOrliczBall (fun i t ↦ f i (c i * t))` is both a generalized
Orlicz ball and isotropic. -/
theorem exists_diagScale_isGeneralizedOrliczBall_and_isIsotropic {n : ℕ} (hn : 1 ≤ n)
    {f : Fin n → ℝ → ℝ} (hf : ∀ i, IsYoungFunction (f i)) :
    ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧
      IsGeneralizedOrliczBall (generalizedOrliczBall (fun i t ↦ f i (c i * t))) ∧
      IsIsotropic (generalizedOrliczBall (fun i t ↦ f i (c i * t))) := by
  obtain ⟨d, hd, _, _, hiso⟩ :=
    (isUnconditional_generalizedOrliczBall f).exists_diagLinearEquiv_isIsotropic hn
      (isConvexBody_generalizedOrliczBall hf)
  rw [image_diagLinearEquiv_generalizedOrliczBall_pos f d hd] at hiso
  exact ⟨fun i ↦ (d i)⁻¹, fun i ↦ inv_pos.mpr (hd i),
    ⟨fun i t ↦ f i ((d i)⁻¹ * t), fun i ↦ (hf i).comp_mul_pos (inv_pos.mpr (hd i)), rfl⟩, hiso⟩

/-! ### 3. Two-Coordinate Cross-Section Embeddings and Volume Preservation -/

/-- Embed two distinguished coordinate values $(y, z) \in \mathbb{R}^2$ at indices
$i, j \in \mathrm{Fin}\,n$ together with the remaining $(n - 2)$ coordinates
$w \colon \{k \mid k \ne i \land k \ne j\} \to \mathbb{R}$ into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def embedTwoCoords {n : ℕ} (i j : Fin n) (y z : ℝ)
    (w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ if hk1 : k = i then y else if hk2 : k = j then z else w ⟨k, hk1, hk2⟩
theorem embedTwoCoords_def {n : ℕ} (i j : Fin n) (y z : ℝ)
    (w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) :
    embedTwoCoords i j y z w =
      WithLp.toLp 2 fun k ↦ if hk1 : k = i then y else if hk2 : k = j then z else w ⟨k, hk1, hk2⟩ :=
  rfl
@[simp, grind =] theorem embedTwoCoords_apply_left {n : ℕ} (i j : Fin n) (y z : ℝ)
    (w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) : embedTwoCoords i j y z w i = y := by
  simp [embedTwoCoords]
@[simp, grind =] theorem embedTwoCoords_apply_right {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (y z : ℝ) (w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) : embedTwoCoords i j y z w j = z := by
  simp [embedTwoCoords, hij.symm]
@[simp, grind =] theorem embedTwoCoords_apply_other {n : ℕ} {i j k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ j) (y z : ℝ) (w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) :
    embedTwoCoords i j y z w k = w ⟨k, hki, hkj⟩ := by simp [embedTwoCoords, hki, hkj]

private def twoCoordIndexEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Fin 2 ≃ {k : Fin n // k = i ∨ k = j} where
  toFun m := if m = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
  invFun k := if k.1 = i then 0 else 1
  left_inv m := by fin_cases m <;> simp [hij.symm]
  right_inv := fun ⟨k, hk⟩ ↦ by rcases hk with rfl | rfl <;> simp [hij.symm]

/-- Explicit bijection between
$(\mathbb{R} \times \mathbb{R}) \times (\{k \mid k \ne i \land k \ne j\} \to \mathbb{R})$ and
`EuclideanSpace ℝ (Fin n)` for $i \ne j$. -/
@[expose] def embedTwoCoordsEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (ℝ × ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) ≃ EuclideanSpace ℝ (Fin n) where
  toFun p := embedTwoCoords i j p.1.1 p.1.2 p.2
  invFun x := ((x i, x j), fun k ↦ x k.1)
  left_inv := fun ⟨⟨y, z⟩, w⟩ ↦ Prod.ext (Prod.ext (by simp) (by simp [hij]))
    (funext fun k ↦ embedTwoCoords_apply_other k.2.1 k.2.2 y z w)
  right_inv x := by
    ext k
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hij]
      · simp [hki, hkj]
theorem embedTwoCoordsEquiv_def {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (p : (ℝ × ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ)) :
    embedTwoCoordsEquiv hij p = embedTwoCoords i j p.1.1 p.1.2 p.2 := rfl
@[simp, grind =] theorem embedTwoCoordsEquiv_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (p : (ℝ × ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ)) :
    embedTwoCoordsEquiv hij p = embedTwoCoords i j p.1.1 p.1.2 p.2 := rfl
@[simp, grind =] theorem embedTwoCoordsEquiv_symm_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) :
    (embedTwoCoordsEquiv hij).symm x = ((x i, x j), fun k ↦ x k.1) := rfl

private noncomputable def auxTwoCoordsMeasurableEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (ℝ × ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  ((MeasurableEquiv.prodCongr
      (MeasurableEquiv.finTwoArrow.symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin n // k = i ∨ k = j} ↦ ℝ)
          (twoCoordIndexEquiv hij)))
      (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin n // ¬ (k = i ∨ k = j)} ↦ ℝ)
        (Equiv.subtypeEquivRight (fun _ ↦ not_or.symm)))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ)
      (fun k : Fin n ↦ k = i ∨ k = j)).symm).trans
    (MeasurableEquiv.toLp 2 (Fin n → ℝ))
private lemma auxTwoCoordsMeasurableEquiv_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (auxTwoCoordsMeasurableEquiv hij :
      (ℝ × ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) → EuclideanSpace ℝ (Fin n)) =
      embedTwoCoordsEquiv hij := by
  funext ⟨⟨y, z⟩, w⟩; ext k
  change (Equiv.piEquivPiSubtypeProd (fun m : Fin n ↦ m = i ∨ m = j) (fun _ ↦ ℝ)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : {m : Fin n // m = i ∨ m = j} ↦ ℝ)
        (twoCoordIndexEquiv hij) (MeasurableEquiv.finTwoArrow.symm (y, z)),
       MeasurableEquiv.piCongrLeft (fun _ : {m : Fin n // ¬ (m = i ∨ m = j)} ↦ ℝ)
        (Equiv.subtypeEquivRight (fun _ ↦ not_or.symm)) w) k =
    embedTwoCoords i j y z w k
  by_cases hki : k = i
  · subst hki
    rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left_of_eq_true (eq_true (Or.inl rfl)),
      embedTwoCoords_apply_left]
    exact MeasurableEquiv.piCongrLeft_apply_apply (twoCoordIndexEquiv hij) (β := fun _ ↦ ℝ)
      (MeasurableEquiv.finTwoArrow.symm (y, z)) 0
  · by_cases hkj : k = j
    · subst hkj
      rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left_of_eq_true (eq_true (Or.inr rfl)),
        embedTwoCoords_apply_right hij]
      have hidx : (⟨k, of_eq_true (eq_true (Or.inr rfl))⟩ : {m : Fin n // m = i ∨ m = k}) =
          twoCoordIndexEquiv hij 1 := by simp [twoCoordIndexEquiv]
      rw [hidx]
      exact MeasurableEquiv.piCongrLeft_apply_apply (twoCoordIndexEquiv hij) (β := fun _ ↦ ℝ)
        (MeasurableEquiv.finTwoArrow.symm (y, z)) 1
    · have hnot : ¬ (k = i ∨ k = j) := not_or.mpr ⟨hki, hkj⟩
      rw [Equiv.piEquivPiSubtypeProd_symm_apply, embedTwoCoords_apply_other hki hkj]
      simp only [hnot, ↓reduceDIte]
      let u : {m : Fin n // m ≠ i ∧ m ≠ j} := ⟨k, hki, hkj⟩
      exact MeasurableEquiv.piCongrLeft_apply_apply
        (Equiv.subtypeEquivRight (fun _ ↦ not_or.symm)) (β := fun _ ↦ ℝ) w u
private lemma measurePreserving_auxTwoCoordsMeasurableEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (auxTwoCoordsMeasurableEquiv hij) volume volume := by
  have hp1 : MeasurePreserving
      (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have hp2 := volume_measurePreserving_piCongrLeft
    (fun _ : {k : Fin n // k = i ∨ k = j} ↦ ℝ) (twoCoordIndexEquiv hij)
  have hp3 := volume_measurePreserving_piCongrLeft
    (fun _ : {k : Fin n // ¬ (k = i ∨ k = j)} ↦ ℝ)
    (Equiv.subtypeEquivRight (fun _ ↦ not_or.symm))
  have hp4 := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ)
    (fun k : Fin n ↦ k = i ∨ k = j)).symm
  exact (PiLp.volume_preserving_toLp (Fin n)).comp (hp4.comp ((hp2.comp hp1).prod hp3))

/-- Volume-preserving measurable equivalence between
$(\mathbb{R} \times \mathbb{R}) \times (\{k \mid k \ne i \land k \ne j\} \to \mathbb{R})$ and
`EuclideanSpace ℝ (Fin n)` sending $((y, z), w)$ to `embedTwoCoords i j y z w`
for $i \ne j$. -/
@[expose] noncomputable def embedTwoCoordsMeasurableEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (ℝ × ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) where
  toEquiv := embedTwoCoordsEquiv hij
  measurable_toFun := by
    rw [← auxTwoCoordsMeasurableEquiv_eq hij]; exact (auxTwoCoordsMeasurableEquiv hij).measurable
  measurable_invFun := by
    have hsymm : ⇑(embedTwoCoordsEquiv hij).symm = ⇑(auxTwoCoordsMeasurableEquiv hij).symm := by
      funext x; apply (embedTwoCoordsEquiv hij).injective
      rw [Equiv.apply_symm_apply, ← auxTwoCoordsMeasurableEquiv_eq hij]
      exact ((auxTwoCoordsMeasurableEquiv hij).apply_symm_apply x).symm
    exact hsymm ▸ (auxTwoCoordsMeasurableEquiv hij).measurable_invFun
@[simp, grind =] theorem embedTwoCoordsMeasurableEquiv_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (p : (ℝ × ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ)) :
    embedTwoCoordsMeasurableEquiv hij p = embedTwoCoords i j p.1.1 p.1.2 p.2 := rfl
@[simp, grind =] theorem embedTwoCoordsMeasurableEquiv_symm_apply {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n)) :
    (embedTwoCoordsMeasurableEquiv hij).symm x = ((x i, x j), fun k ↦ x k.1) := rfl
/-- `embedTwoCoordsMeasurableEquiv` preserves Lebesgue measure for $i \ne j$. -/
theorem measurePreserving_embedTwoCoordsMeasurableEquiv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (embedTwoCoordsMeasurableEquiv hij) volume volume := by
  have heq : (embedTwoCoordsMeasurableEquiv hij :
      (ℝ × ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) → EuclideanSpace ℝ (Fin n)) =
      auxTwoCoordsMeasurableEquiv hij := (auxTwoCoordsMeasurableEquiv_eq hij).symm
  rw [heq]; exact measurePreserving_auxTwoCoordsMeasurableEquiv hij

/-! ### 4. Cross-Section Slice Mass $m(y, z)$, Fubini Integration, and Automatic $L^2$ Membership -/

/-- The $(n - 2)$-dimensional Lebesgue **cross-section slice mass** $m(y, z)$ of
$K \subseteq \mathbb{R}^n$ at coordinates $(i, j)$ and level $(y, z) \in \mathbb{R}^2$. -/
@[expose] noncomputable def crossSectionMass {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) (y z : ℝ) : ℝ :=
  MeasureTheory.volume.real
    {w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ | embedTwoCoords i j y z w ∈ K}
theorem crossSectionMass_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) (y z : ℝ) :
    crossSectionMass K i j y z = volume.real
      {w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ | embedTwoCoords i j y z w ∈ K} := rfl
/-- The cross-section slice mass $m(y, z)$ is always nonnegative. -/
theorem crossSectionMass_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) (y z : ℝ) : 0 ≤ crossSectionMass K i j y z := measureReal_nonneg

private lemma continuous_uncurry_embedTwoCoords {n : ℕ} (i j : Fin n) :
    Continuous (fun q : (ℝ × ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) ↦
      embedTwoCoords i j q.1.1 q.1.2 q.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  by_cases hk1 : k = i
  · subst hk1
    have hc : Continuous (fun q : (ℝ × ℝ) × ({m : Fin n // m ≠ k ∧ m ≠ j} → ℝ) ↦ q.1.1) :=
      continuous_fst.comp continuous_fst
    simpa [embedTwoCoords_def] using hc
  · by_cases hk2 : k = j
    · subst hk2
      have hc : Continuous (fun q : (ℝ × ℝ) × ({m : Fin n // m ≠ i ∧ m ≠ k} → ℝ) ↦ q.1.2) :=
        continuous_snd.comp continuous_fst
      simpa [embedTwoCoords_def, hk1] using hc
    · let u : {m : Fin n // m ≠ i ∧ m ≠ j} := ⟨k, hk1, hk2⟩
      have hc : Continuous (fun q : (ℝ × ℝ) × ({m : Fin n // m ≠ i ∧ m ≠ j} → ℝ) ↦ q.2 u) :=
        (continuous_apply u).comp continuous_snd
      simpa [embedTwoCoords_def, hk1, hk2, u] using hc

/-- For any measurable set $K \subseteq \mathbb{R}^n$, $(y, z) \mapsto m(y, z)$ is Borel
measurable on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_crossSectionMass {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hmeas : MeasurableSet K) (i j : Fin n) :
    Measurable (fun p : ℝ × ℝ ↦ crossSectionMass K i j p.1 p.2) := by
  have hpre : MeasurableSet
      {q : (ℝ × ℝ) × ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) |
        embedTwoCoords i j q.1.1 q.1.2 q.2 ∈ K} :=
    hmeas.preimage (continuous_uncurry_embedTwoCoords i j).measurable
  simpa [crossSectionMass_def, measureReal_def] using
    (measurable_measure_prodMk_left hpre).ennreal_toReal
/-- Strong a.e.-measurability of $(y, z) \mapsto m(y, z)$ for measurable $K$. -/
theorem aestronglyMeasurable_crossSectionMass {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hmeas : MeasurableSet K) (i j : Fin n) (μ : Measure (ℝ × ℝ) := by volume_tac) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ crossSectionMass K i j p.1 p.2) μ :=
  (measurable_crossSectionMass hmeas i j).aestronglyMeasurable
/-- For any measurable set $K \subseteq \mathbb{R}^n$ of finite volume and $i \ne j$, the
cross-section slice mass $(y, z) \mapsto m(y, z)$ is integrable on $\mathbb{R}^2$. -/
theorem integrable_crossSectionMass {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hmeas : MeasurableSet K) (hfin : volume K ≠ ⊤) {i j : Fin n} (hij : i ≠ j) :
    Integrable (fun p : ℝ × ℝ ↦ crossSectionMass K i j p.1 p.2) volume := by
  let e := embedTwoCoordsMeasurableEquiv hij
  have he := measurePreserving_embedTwoCoordsMeasurableEquiv hij
  have hSfin : volume (e ⁻¹' K) ≠ ⊤ := by rwa [he.measure_preimage hmeas.nullMeasurableSet]
  exact Measure.integrable_measure_prodMk_left (e.measurable hmeas) hSfin
private lemma indicator_comp_embedTwoCoords {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {i j : Fin n} (hij : i ≠ j) (H : ℝ → ℝ → ℝ) (p : ℝ × ℝ)
    (w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ) :
    (K.indicator fun x : EuclideanSpace ℝ (Fin n) ↦ H (x i) (x j))
        (embedTwoCoordsMeasurableEquiv hij (p, w)) =
      (Prod.mk p ⁻¹' (embedTwoCoordsMeasurableEquiv hij ⁻¹' K)).indicator
        (fun _ ↦ H p.1 p.2) w := by
  by_cases hw : embedTwoCoordsMeasurableEquiv hij (p, w) ∈ K
  · have hmem : w ∈ Prod.mk p ⁻¹' (embedTwoCoordsMeasurableEquiv hij ⁻¹' K) := hw
    rw [Set.indicator_of_mem hw, Set.indicator_of_mem hmem,
      embedTwoCoordsMeasurableEquiv_apply,
      embedTwoCoords_apply_left, embedTwoCoords_apply_right hij]
  · have hmem : w ∉ Prod.mk p ⁻¹' (embedTwoCoordsMeasurableEquiv hij ⁻¹' K) := hw
    rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hmem]

/-- **Fubini two-coordinate slice integration (forward implication)**: for any measurable set
$K \subseteq \mathbb{R}^n$, $i \ne j$, and $H \colon \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
with $x \mapsto H(x_i, x_j)$ integrable on $K$, $(y, z) \mapsto m(y, z)\, H(y, z)$ is integrable on
$\mathbb{R}^2$ and $\int_K H(x_i, x_j)\,dx = \int_{\mathbb{R}^2} m(y, z)\, H(y, z)\,dy\,dz$. -/
theorem integrable_crossSectionMass_mul_of_integrableOn {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K) {i j : Fin n} (hij : i ≠ j)
    {H : ℝ → ℝ → ℝ} (hint : IntegrableOn (fun x ↦ H (x i) (x j)) K volume) :
    Integrable (fun p : ℝ × ℝ ↦ crossSectionMass K i j p.1 p.2 * H p.1 p.2) volume ∧
      ∫ x in K, H (x i) (x j) =
        ∫ p : ℝ × ℝ, crossSectionMass K i j p.1 p.2 * H p.1 p.2 := by
  let e := embedTwoCoordsMeasurableEquiv hij
  have he := measurePreserving_embedTwoCoordsMeasurableEquiv hij
  have hSm : MeasurableSet (e ⁻¹' K) := e.measurable hmeas
  let g : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator fun x ↦ H (x i) (x j)
  have hcomp_int : Integrable (g ∘ e)
      ((volume : Measure (ℝ × ℝ)).prod
        (volume : Measure ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ))) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr ((integrable_indicator_iff hmeas).mpr hint)
  have hslice_eq : ∀ p : ℝ × ℝ,
      (∫ w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ, (g ∘ e) (p, w)) =
        crossSectionMass K i j p.1 p.2 * H p.1 p.2 := fun p ↦ by
    have hfun : (fun w ↦ (g ∘ e) (p, w)) =
        (Prod.mk p ⁻¹' (e ⁻¹' K)).indicator (fun _ ↦ H p.1 p.2) :=
      funext (indicator_comp_embedTwoCoords hij H p)
    rw [hfun, integral_indicator (measurable_prodMk_left hSm), setIntegral_const, smul_eq_mul]; rfl
  refine ⟨hcomp_int.integral_prod_left.congr (ae_of_all _ hslice_eq), ?_⟩
  calc ∫ x in K, H (x i) (x j)
      = ∫ x, g x := (integral_indicator hmeas).symm
    _ = ∫ z, (g ∘ e) z := (he.integral_comp e.measurableEmbedding g).symm
    _ = ∫ p : ℝ × ℝ, ∫ w, (g ∘ e) (p, w) := integral_prod (g ∘ e) hcomp_int
    _ = ∫ p : ℝ × ℝ, crossSectionMass K i j p.1 p.2 * H p.1 p.2 := by simp_rw [hslice_eq]

/-- Set-integral Fubini identity
$\int_K H(x_i, x_j)\,dx = \int_{\mathbb{R}^2} m(y, z)\, H(y, z)\,dy\,dz$ for $i \ne j$. -/
theorem setIntegral_comp_twoCoords_eq_integral_crossSectionMass_mul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K) {i j : Fin n} (hij : i ≠ j)
    {H : ℝ → ℝ → ℝ} (hint : IntegrableOn (fun x ↦ H (x i) (x j)) K volume) :
    ∫ x in K, H (x i) (x j) =
      ∫ p : ℝ × ℝ, crossSectionMass K i j p.1 p.2 * H p.1 p.2 :=
  (integrable_crossSectionMass_mul_of_integrableOn hmeas hij hint).2

/-- Integrating $m(y, z)$ over $\mathbb{R}^2$ recovers $|K|$ for measurable finite-volume $K$
and $i \ne j$. -/
theorem integral_crossSectionMass {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hmeas : MeasurableSet K) (hfin : volume K ≠ ⊤) {i j : Fin n} (hij : i ≠ j) :
    ∫ p : ℝ × ℝ, crossSectionMass K i j p.1 p.2 = volume.real K := by
  simpa [setIntegral_const] using (setIntegral_comp_twoCoords_eq_integral_crossSectionMass_mul
    hmeas hij (H := fun _ _ ↦ (1 : ℝ)) (integrableOn_const hfin)).symm

/-- **Fubini two-coordinate slice integrability equivalence**: for a finite-volume measurable set
$K \subseteq \mathbb{R}^n$, $i \ne j$, and an a.e.-measurable $(y, z) \mapsto H(y, z)$ on
$\mathbb{R}^2$, $x \mapsto H(x_i, x_j)$ is integrable on $K$ iff $(y, z) \mapsto m(y, z)\, H(y, z)$
is integrable on $\mathbb{R}^2$. -/
theorem integrableOn_comp_twoCoords_iff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K) (hfin : volume K ≠ ⊤)
    {i j : Fin n} (hij : i ≠ j) {H : ℝ → ℝ → ℝ}
    (hH : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ H p.1 p.2) volume) :
    IntegrableOn (fun x ↦ H (x i) (x j)) K volume ↔
      Integrable (fun p : ℝ × ℝ ↦ crossSectionMass K i j p.1 p.2 * H p.1 p.2) volume := by
  refine ⟨fun hint ↦ (integrable_crossSectionMass_mul_of_integrableOn hmeas hij hint).1,
    fun hprod ↦ ?_⟩
  let e := embedTwoCoordsMeasurableEquiv hij
  have he := measurePreserving_embedTwoCoordsMeasurableEquiv hij
  have hSm : MeasurableSet (e ⁻¹' K) := e.measurable hmeas
  have hSfin : ((volume : Measure (ℝ × ℝ)).prod
      (volume : Measure ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ))) (e ⁻¹' K) ≠ ⊤ := by
    change volume (e ⁻¹' K) ≠ ⊤; rwa [he.measure_preimage hmeas.nullMeasurableSet]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator fun x ↦ H (x i) (x j)
  have hcomp_eq : g ∘ e = (e ⁻¹' K).indicator (fun z ↦ H z.1.1 z.1.2) := by
    ext ⟨p, w⟩; exact indicator_comp_embedTwoCoords hij H p w
  have haesm : AEStronglyMeasurable (g ∘ e) ((volume : Measure (ℝ × ℝ)).prod
      (volume : Measure ({k : Fin n // k ≠ i ∧ k ≠ j} → ℝ))) :=
    hcomp_eq ▸ hH.comp_fst.indicator hSm
  have hae_int : ∀ᵐ p : ℝ × ℝ ∂volume,
      Integrable (fun w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ ↦ (g ∘ e) (p, w)) volume := by
    filter_upwards [Measure.ae_measure_lt_top hSm hSfin] with p hp
    have hfun : (fun w ↦ (g ∘ e) (p, w)) =
        (Prod.mk p ⁻¹' (e ⁻¹' K)).indicator (fun _ ↦ H p.1 p.2) :=
      funext (indicator_comp_embedTwoCoords hij H p)
    rw [hfun, integrable_indicator_iff (measurable_prodMk_left hSm)]
    exact integrableOn_const hp.ne eNorm_ne_top
  have hnorm_slice : ∀ p : ℝ × ℝ,
      (∫ w : {k : Fin n // k ≠ i ∧ k ≠ j} → ℝ, ‖(g ∘ e) (p, w)‖) =
        ‖crossSectionMass K i j p.1 p.2 * H p.1 p.2‖ := fun p ↦ by
    have hfun : (fun w ↦ ‖(g ∘ e) (p, w)‖) =
        (Prod.mk p ⁻¹' (e ⁻¹' K)).indicator (fun _ ↦ ‖H p.1 p.2‖) := by
      ext w; dsimp only [Function.comp_apply, g, e]
      rw [indicator_comp_embedTwoCoords hij H p w]
      by_cases hw : w ∈ Prod.mk p ⁻¹' (e ⁻¹' K)
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, norm_zero]
    rw [hfun, integral_indicator (measurable_prodMk_left hSm), setIntegral_const, smul_eq_mul,
      norm_mul, Real.norm_of_nonneg (crossSectionMass_nonneg K i j p.1 p.2)]; rfl
  exact (integrable_indicator_iff hmeas).mp ((he.integrable_comp_emb e.measurableEmbedding).mp
    ((integrable_prod_iff haesm).mpr
      ⟨hae_int, hprod.norm.congr (ae_of_all _ fun p ↦ (hnorm_slice p).symm)⟩))

/-- Uncurried planar Fubini slice integration formula for
$H \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
theorem setIntegral_comp_pair_eq_integral_crossSectionMass_mul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K) {i j : Fin n} (hij : i ≠ j)
    {H : ℝ × ℝ → ℝ} (hint : IntegrableOn (fun x ↦ H (x i, x j)) K volume) :
    Integrable (fun p : ℝ × ℝ ↦ crossSectionMass K i j p.1 p.2 * H p) volume ∧
      ∫ x in K, H (x i, x j) = ∫ p : ℝ × ℝ, crossSectionMass K i j p.1 p.2 * H p :=
  integrable_crossSectionMass_mul_of_integrableOn hmeas hij (H := fun y z ↦ H (y, z)) hint
/-- Left-marginal Fubini identity: $\int_K f(x_i)\,dx = \int_{\mathbb{R}^2} m(y, z)\, f(y)\,dy\,dz$
for $i \ne j$. -/
theorem setIntegral_comp_coord_left_eq_integral_crossSectionMass_mul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K) {i j : Fin n} (hij : i ≠ j)
    {f : ℝ → ℝ} (hint : IntegrableOn (fun x ↦ f (x i)) K volume) :
    Integrable (fun p : ℝ × ℝ ↦ crossSectionMass K i j p.1 p.2 * f p.1) volume ∧
      ∫ x in K, f (x i) = ∫ p : ℝ × ℝ, crossSectionMass K i j p.1 p.2 * f p.1 :=
  integrable_crossSectionMass_mul_of_integrableOn hmeas hij (H := fun y _ ↦ f y) hint
/-- Right-marginal Fubini identity: $\int_K g(x_j)\,dx = \int_{\mathbb{R}^2} m(y, z)\, g(z)\,dy\,dz$
for $i \ne j$. -/
theorem setIntegral_comp_coord_right_eq_integral_crossSectionMass_mul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K) {i j : Fin n} (hij : i ≠ j)
    {g : ℝ → ℝ} (hint : IntegrableOn (fun x ↦ g (x j)) K volume) :
    Integrable (fun p : ℝ × ℝ ↦ crossSectionMass K i j p.1 p.2 * g p.2) volume ∧
      ∫ x in K, g (x j) = ∫ p : ℝ × ℝ, crossSectionMass K i j p.1 p.2 * g p.2 :=
  integrable_crossSectionMass_mul_of_integrableOn hmeas hij (H := fun _ z ↦ g z) hint
/-- Product-functional Fubini identity:
$\int_K f(x_i)\, g(x_j)\,dx = \int_{\mathbb{R}^2} m(y, z)\, (f(y)\, g(z))\,dy\,dz$ for $i \ne j$. -/
theorem setIntegral_coord_mul_eq_integral_crossSectionMass_mul {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K) {i j : Fin n} (hij : i ≠ j)
    {f g : ℝ → ℝ} (hint : IntegrableOn (fun x ↦ f (x i) * g (x j)) K volume) :
    Integrable (fun p : ℝ × ℝ ↦ crossSectionMass K i j p.1 p.2 * (f p.1 * g p.2)) volume ∧
      ∫ x in K, f (x i) * g (x j) =
        ∫ p : ℝ × ℝ, crossSectionMass K i j p.1 p.2 * (f p.1 * g p.2) :=
  integrable_crossSectionMass_mul_of_integrableOn hmeas hij (H := fun y z ↦ f y * g z) hint
/-- Expectation Fubini identity under `Convex.uniformBodyMeasure K` on an isotropic body:
$\mathbb{E}_K[H(X_i, X_j)] = \int_{\mathbb{R}^2} m(y, z)\, H(y, z)\,dy\,dz$ for $i \ne j$. -/
theorem integral_uniformBodyMeasure_comp_twoCoords_eq {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K) (hiso : IsIsotropic K)
    {i j : Fin n} (hij : i ≠ j) {H : ℝ → ℝ → ℝ}
    (hint : IntegrableOn (fun x ↦ H (x i) (x j)) K volume) :
    ∫ x, H (x i) (x j) ∂(uniformBodyMeasure K) =
      ∫ p : ℝ × ℝ, crossSectionMass K i j p.1 p.2 * H p.1 p.2 := by
  rw [integral_uniformBodyMeasure_eq, (isIsotropic_iff.mp hiso).1, inv_one, one_smul,
    setIntegral_comp_twoCoords_eq_integral_crossSectionMass_mul hmeas hij hint]

/-- Left-coordinate reflection invariance of $m(y, z)$ on any unconditional set $K$. -/
theorem crossSectionMass_neg_left {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hunc : IsUnconditional K) (i j : Fin n) (y z : ℝ) :
    crossSectionMass K i j (-y) z = crossSectionMass K i j y z := by
  rw [crossSectionMass_def, crossSectionMass_def]; congr 1; ext w
  let ε : Fin n → Bool := fun k ↦ decide (k = i)
  have hflip : PaperLib.EuclideanSpace.signFlip ε (embedTwoCoords i j y z w) =
      embedTwoCoords i j (-y) z w := by
    ext k; by_cases hki : k = i
    · subst hki; simp [ε]
    · by_cases hkj : k = j
      · subst hkj; simp [embedTwoCoords_def, ε, hki]
      · simp [embedTwoCoords_def, ε, hki, hkj]
  simpa only [Set.mem_ofPred_eq, ← hflip] using hunc.signFlip_mem_iff ε
/-- Right-coordinate reflection invariance of $m(y, z)$ on any unconditional set $K$. -/
theorem crossSectionMass_neg_right {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hunc : IsUnconditional K) (i j : Fin n) (y z : ℝ) :
    crossSectionMass K i j y (-z) = crossSectionMass K i j y z := by
  by_cases hij : i = j
  · subst hij; rw [crossSectionMass_def, crossSectionMass_def]; congr 1; ext w
    have heq : embedTwoCoords i i y (-z) w =
        embedTwoCoords i i y z w := by
      ext k; by_cases hki : k = i <;> simp [embedTwoCoords_def, hki]
    simp [heq]
  · rw [crossSectionMass_def, crossSectionMass_def]; congr 1; ext w
    let ε : Fin n → Bool := fun k ↦ decide (k = j)
    have hflip : PaperLib.EuclideanSpace.signFlip ε (embedTwoCoords i j y z w) =
        embedTwoCoords i j y (-z) w := by
      ext k; by_cases hki : k = i
      · subst hki; simp [ε, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [embedTwoCoords_def, ε, hki]
        · simp [embedTwoCoords_def, ε, hki, hkj]
    simpa only [Set.mem_ofPred_eq, ← hflip] using hunc.signFlip_mem_iff ε
/-- Absolute-value invariance $m(|y|, z) = m(y, z)$ on any unconditional set $K$. -/
theorem crossSectionMass_abs_left {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hunc : IsUnconditional K) (i j : Fin n) (y z : ℝ) :
    crossSectionMass K i j |y| z = crossSectionMass K i j y z := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg hy, crossSectionMass_neg_left hunc]
/-- Absolute-value invariance $m(y, |z|) = m(y, z)$ on any unconditional set $K$. -/
theorem crossSectionMass_abs_right {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hunc : IsUnconditional K) (i j : Fin n) (y z : ℝ) :
    crossSectionMass K i j y |z| = crossSectionMass K i j y z := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_neg hz, crossSectionMass_neg_right hunc]

/-! ### 5. Automatic $L^2$ and $L^1$ Integrability of Even Monotone Coordinate Functions -/

private lemma even_apply_abs {f : ℝ → ℝ} (hf_even : Function.Even f) (t : ℝ) :
    f |t| = f t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht, hf_even t]
private lemma measurable_of_even_monotoneOn {f : ℝ → ℝ} (hf_even : Function.Even f)
    (hf_mono : MonotoneOn f (Set.Ici 0)) : Measurable f := by
  let g : ℝ → ℝ := fun t ↦ f (max 0 t)
  have hg_mono : Monotone g := fun a b hab ↦
    hf_mono (le_max_left 0 a) (le_max_left 0 b) (max_le_max_left 0 hab)
  have hfeq : f = fun t ↦ g |t| := funext fun t ↦ by
    dsimp [g]; rw [max_eq_right (abs_nonneg t), even_apply_abs hf_even t]
  exact hfeq ▸ hg_mono.measurable.comp continuous_abs.measurable
private lemma norm_comp_coord_le_of_even_monotoneOn {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded K) (i : Fin n)
    {f : ℝ → ℝ} (hf_even : Function.Even f) (hf_mono : MonotoneOn f (Set.Ici 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f (x i)‖ ≤ C := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R' : ℝ := max 0 R
  refine ⟨max |f 0| |f R'|, (abs_nonneg _).trans (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_right 0 R)
  have hxi : |x i| ≤ R' := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx_norm
  have hlo : f 0 ≤ f (x i) := by
    rw [← even_apply_abs hf_even (x i)]
    exact hf_mono (le_rfl : (0 : ℝ) ∈ Ici 0) (abs_nonneg _) (abs_nonneg _)
  have hhi : f (x i) ≤ f R' := by
    rw [← even_apply_abs hf_even (x i)]
    exact hf_mono (abs_nonneg _) (le_max_left 0 R) hxi
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (f 0), le_max_left |f 0| |f R'|],
    by linarith [le_abs_self (f R'), le_max_right |f 0| |f R'|]⟩

/-- **Automatic $L^2$ membership for even monotone coordinate functions**: if
$K \subseteq \mathbb{R}^n$ is measurable and bounded and $f \colon \mathbb{R} \to \mathbb{R}$ is
even and nondecreasing on $[0, \infty)$, then $x \mapsto f(x_i)$ belongs to $L^2(\mu_K)$. -/
theorem memLp_two_comp_coord_of_even_monotoneOn {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K)
    (hbdd : Bornology.IsBounded K) (i : Fin n) {f : ℝ → ℝ}
    (hf_even : Function.Even f) (hf_mono : MonotoneOn f (Set.Ici 0)) :
    MeasureTheory.MemLp (fun x ↦ f (x i)) 2 (Convex.uniformBodyMeasure K) := by
  have hfin : IsFiniteMeasure (uniformBodyMeasure K) :=
    PaperLib.Convex.isFiniteMeasure_uniformBodyMeasure_of_isBounded hbdd
  have hfm : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ f (x i)) :=
    (measurable_of_even_monotoneOn hf_even hf_mono).comp
      (EuclideanSpace.proj i).continuous.measurable
  obtain ⟨C, _, hC⟩ := norm_comp_coord_le_of_even_monotoneOn hbdd i hf_even hf_mono
  have hae_mem : ∀ᵐ x ∂(uniformBodyMeasure K), x ∈ K := by
    rw [ae_iff]; change (uniformBodyMeasure K) Kᶜ = 0
    rw [uniformBodyMeasure_def, smul_apply, Measure.restrict_apply hmeas.compl,
      Set.compl_inter_self, measure_empty, smul_zero]
  exact MemLp.of_bound hfm.aestronglyMeasurable C (hae_mem.mono fun x hx ↦ hC x hx)
/-- Every even function $f \colon \mathbb{R} \to \mathbb{R}$ nondecreasing on $[0, \infty)$ gives a
Lebesgue-integrable coordinate function $x \mapsto f(x_i)$ on any bounded measurable set $K$. -/
theorem integrableOn_comp_coord_of_even_monotoneOn {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K)
    (hbdd : Bornology.IsBounded K) (i : Fin n) {f : ℝ → ℝ}
    (hf_even : Function.Even f) (hf_mono : MonotoneOn f (Set.Ici 0)) :
    IntegrableOn (fun x ↦ f (x i)) K volume := by
  have hfin : Fact (volume K < ⊤) := ⟨hbdd.measure_lt_top⟩
  have hfm : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ f (x i)) :=
    (measurable_of_even_monotoneOn hf_even hf_mono).comp
      (EuclideanSpace.proj i).continuous.measurable
  obtain ⟨C, _, hC⟩ := norm_comp_coord_le_of_even_monotoneOn hbdd i hf_even hf_mono
  exact (MemLp.of_bound hfm.aestronglyMeasurable C
    ((ae_restrict_mem hmeas).mono fun x hx ↦ hC x hx)).integrable le_rfl
/-- For any bounded measurable set $K \subseteq \mathbb{R}^n$ and even functions $f, g$
nondecreasing on $[0, \infty)$, $x \mapsto f(x_i)\, g(x_j)$ is Lebesgue-integrable on $K$. -/
theorem integrableOn_coord_mul_of_even_monotoneOn {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hmeas : MeasurableSet K)
    (hbdd : Bornology.IsBounded K) (i j : Fin n) {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hg_even : Function.Even g) (hg_mono : MonotoneOn g (Set.Ici 0)) :
    IntegrableOn (fun x ↦ f (x i) * g (x j)) K volume := by
  have hfin : Fact (volume K < ⊤) := ⟨hbdd.measure_lt_top⟩
  have hfm : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ f (x i)) :=
    (measurable_of_even_monotoneOn hf_even hf_mono).comp
      (EuclideanSpace.proj i).continuous.measurable
  have hgm : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ g (x j)) :=
    (measurable_of_even_monotoneOn hg_even hg_mono).comp
      (EuclideanSpace.proj j).continuous.measurable
  obtain ⟨Cf, hCf0, hCf⟩ := norm_comp_coord_le_of_even_monotoneOn hbdd i hf_even hf_mono
  obtain ⟨Cg, _, hCg⟩ := norm_comp_coord_le_of_even_monotoneOn hbdd j hg_even hg_mono
  have hmul_m : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ f (x i) * g (x j)) := hfm.mul hgm
  exact (MemLp.of_bound hmul_m.aestronglyMeasurable (Cf * Cg)
    ((ae_restrict_mem hmeas).mono fun x hx ↦ by
      dsimp only; rw [norm_mul]
      exact mul_le_mul (hCf x hx) (hCg x hx) (norm_nonneg _) hCf0)).integrable le_rfl

end Papers.arxiv_0803_0433

end
