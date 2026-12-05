module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Aliev, A. M. Aliev, "Investigation of
   solutions of boundary value problems for a composite type equation with non-local boundary
   conditions", arXiv:0807.1697 (v1), https://arxiv.org/abs/0807.1697. Original paper copyright
   (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_0807_1697.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.OrderClosed

/-!
# Counterexample to Theorem 4 of `arXiv:0807.1697v1` when `α₁ = 0`

On `unitDiscDomain` (`IsLyapunovVerticalDomain unitDiscDomain (1 / 2)`), taking `α₁ = 0` and
`α₂ = 1` gives linearly independent constant-coefficient boundary operators `(2)` whose BVP
`(1)–(2)` is not Fredholm: its range misses an infinite-dimensional subspace of `C¹([-1, 1])`
data vanishing at `±1`. Because `z ↦ ∂_{x₂} u (z̄)` is holomorphic on `ball 0 1` and continuous on
`closedBall 0 1`, vanishing on `[-1, 0]` forces `∂_{x₂} u ≡ 0` on `closedBall 0 1`. Verified
under standard Lean axioms. See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_0807_1697

/-! ### Anti-holomorphic characterization of `∂_{x₂} u` -/

/-- For any classical solution `u` of `(1)` on `D`, `z ↦ derivX2 u (star z)` is holomorphic on
`(starRingEnd ℂ) '' D.interiorRegion`. -/
theorem antiHolomorphic_of_isCompositeSolution {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) :
    DifferentiableOn ℂ (fun z ↦ derivX2 u (star z)) ((starRingEnd ℂ) '' D.interiorRegion) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hu_cont, _, _, _, hu_pde⟩ := (isCompositeSolution_def D u).mp hu
  have hd2_at : HasFDerivAt (derivX2 u) (fderiv ℝ (derivX2 u) w)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ) (starRingEnd ℂ w)) := by
    rw [show (Complex.conjCLE : ℂ →L[ℝ] ℂ) (starRingEnd ℂ w) = w by simp]
    exact (((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.contDiffAt.comp w
      ((hu_cont.contDiffAt (D.isOpen_interiorRegion.mem_nhds hw)).fderiv_right
        (m := 1) (by norm_num))).differentiableAt one_ne_zero).hasFDerivAt
  have hf_at : HasFDerivAt (fun x ↦ derivX2 u (star x))
      ((fderiv ℝ (derivX2 u) w).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (starRingEnd ℂ w) :=
    hd2_at.comp (starRingEnd ℂ w) Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  refine (differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hf_at.differentiableAt, by
    rw [hf_at.fderiv]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, Complex.conj_I, map_one, map_neg]
    have hpde := hu_pde w hw; rw [compositeOp_def, derivX2_apply, derivX1_apply] at hpde
    rw [add_eq_zero_iff_eq_neg.mp hpde, neg_neg, smul_eq_mul]⟩).differentiableWithinAt

/-- On `unitDiscDomain`, `z ↦ derivX2 u (star z)` belongs to `DiffContOnCl ℂ · (ball 0 1)` for
every classical solution `u` of `(1)`. -/
theorem diffContOnCl_derivX2_star_unitDisc {u : ℂ → ℂ}
    (hu : IsCompositeSolution unitDiscDomain u) :
    DiffContOnCl ℂ (fun z ↦ derivX2 u (star z)) (Metric.ball (0 : ℂ) 1) := by
  have himg : (starRingEnd ℂ) '' unitDiscDomain.interiorRegion = Metric.ball (0 : ℂ) 1 := by
    rw [unitDiscDomain_interiorRegion_eq_ball]; ext z
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa [Complex.norm_conj] using hw,
      fun hz ↦ ⟨starRingEnd ℂ z, by simpa [Complex.norm_conj] using hz, by simp⟩⟩
  refine ⟨himg ▸ antiHolomorphic_of_isCompositeSolution hu, ?_⟩
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact (unitDiscDomain_region_eq_closedBall ▸
    ((isCompositeSolution_def _ u).mp hu).2.2.2.1).comp continuous_star.continuousOn
    fun z hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-! ### Fourfold-rotation uniqueness on the unit disc -/

private lemma mem_upperLeftQuarter_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) (hre : w.re ≤ 0)
    (him : 0 ≤ w.im) : w.re ∈ Set.Icc (-1 : ℝ) 0 ∧ w.im = Real.sqrt (1 - w.re ^ 2) := by
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using
      (by rw [Complex.normSq_eq_norm_sq, hw, one_pow] : Complex.normSq w = 1)
  exact ⟨⟨by nlinarith [sq_nonneg w.im], hre⟩,
    by rw [show 1 - w.re ^ 2 = w.im ^ 2 by linarith, Real.sqrt_sq him]⟩

private lemma diffContOnCl_comp_unitMul {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) 1)) {c : ℂ} (hc : ‖c‖ = 1) :
    DiffContOnCl ℂ (fun z ↦ f (c * z)) (Metric.ball (0 : ℂ) 1) := by
  refine ⟨hf.differentiableOn.comp (differentiable_id.const_mul c).differentiableOn fun z hz ↦ by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hc] using hz, ?_⟩
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact (closure_ball (0 : ℂ) one_ne_zero ▸ hf.continuousOn).comp
    (continuous_const.mul continuous_id).continuousOn fun z hz ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_mul, hc] using hz

private lemma exists_ball_ne_zero {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hgnz : ¬ Set.EqOn g 0 (Metric.ball (0 : ℂ) 1)) {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball x r ⊆ Metric.ball (0 : ℂ) 1) : ∃ y ∈ Metric.ball x r, ∃ r' > 0,
      Metric.ball y r' ⊆ Metric.ball x r ∧ ∀ w ∈ Metric.ball y r', g w ≠ 0 := by
  by_contra hnone; push Not at hnone
  refine hgnz (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball
    (hsub (Metric.mem_ball_self hr)) (Filter.eventually_of_mem (Metric.ball_mem_nhds x hr)
      fun y hy ↦ by
        by_contra hgy
        obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
          (isOpen_ball.mem_nhds hy) ((hg y (hsub hy)).continuousAt.eventually_ne hgy))
        obtain ⟨w, hw, hgw⟩ := hnone y hy r' hr' fun w hw ↦ (hball' hw).1
        exact (hball' hw).2 hgw))

/-- If `f` is holomorphic on `ball 0 1`, continuous on `closedBall 0 1`, and vanishes on the
conjugate image `{⟨x₁, √(1 - x₁²)⟩ | x₁ ∈ [-1, 0]}` of the lower-left quarter-circle, then `f`
vanishes identically on `ball (0 : ℂ) 1`. -/
theorem eqZero_ball_of_vanish_lowerLeftQuarter {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) 1))
    (hvan : ∀ z ∈ ({z : ℂ | z.re ∈ Set.Icc (-1 : ℝ) 0 ∧ z.im = Real.sqrt (1 - z.re ^ 2)}),
      f z = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 := by
  let F : ℂ → ℂ := fun z ↦ f z * f (Complex.I * z) * f (-z) * f (-Complex.I * z)
  have hf_rot : ∀ {c : ℂ}, ‖c‖ = 1 →
      DiffContOnCl ℂ (fun z ↦ f (c * z)) (Metric.ball (0 : ℂ) 1) :=
    fun hc ↦ diffContOnCl_comp_unitMul hf hc
  have hF : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) 1) :=
    ⟨((hf.differentiableOn.mul (hf_rot Complex.norm_I).differentiableOn).mul (by simpa using
        (hf_rot (by simp : ‖(-1 : ℂ)‖ = 1)).differentiableOn)).mul
        (hf_rot (by simp : ‖-Complex.I‖ = 1)).differentiableOn,
      ((hf.continuousOn.mul (hf_rot Complex.norm_I).continuousOn).mul (by simpa using
        (hf_rot (by simp : ‖(-1 : ℂ)‖ = 1)).continuousOn)).mul
        (hf_rot (by simp : ‖-Complex.I‖ = 1)).continuousOn⟩
  have hq : ∀ {w : ℂ}, ‖w‖ = 1 → w.re ≤ 0 → 0 ≤ w.im → f w = 0 := fun hw hre him ↦
    hvan _ (mem_upperLeftQuarter_of_norm_eq_one hw hre him)
  have hF_zero : Set.EqOn F 0 (closure (Metric.ball (0 : ℂ) 1)) :=
    Complex.eqOn_closure_of_eqOn_frontier Metric.isBounded_ball hF diffContOnCl_const
      fun z hz ↦ by
        have hnorm := mem_sphere_zero_iff_norm.mp (Metric.frontier_ball_subset_sphere hz)
        rcases le_total z.re 0 with hre | hre <;> rcases le_total 0 z.im with him | him
        · simp [F, hq hnorm hre him]
        · have hf3 := hq (by simp [hnorm] : ‖-Complex.I * z‖ = 1) (by simp; linarith)
            (by simp; linarith)
          rw [neg_mul] at hf3; simp [F, hf3]
        · simp [F, hq (by simp [hnorm] : ‖Complex.I * z‖ = 1) (by simp; linarith)
            (by simp; linarith)]
        · simp [F, hq (by simp [hnorm] : ‖-z‖ = 1) (by simp; linarith) (by simp; linarith)]
  by_contra hnot; push Not at hnot; obtain ⟨z₀, hz₀, hfz₀⟩ := hnot
  have step : ∀ (c : ℂ) {x : ℂ} {r : ℝ}, ‖c‖ = 1 → 0 < r →
      Metric.ball x r ⊆ Metric.ball (0 : ℂ) 1 → ∃ y ∈ Metric.ball x r, ∃ r' > 0,
        Metric.ball y r' ⊆ Metric.ball x r ∧ ∀ w ∈ Metric.ball y r', f (c * w) ≠ 0 := by
    intro c x r hc hr hsub
    refine exists_ball_ne_zero ((hf_rot hc).differentiableOn.analyticOnNhd isOpen_ball)
      (fun heq ↦ ?_) hr hsub
    have hmem : c⁻¹ * z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, hc] using hz₀
    have hc_ne : c ≠ 0 := fun h ↦ by simp [h] at hc
    exact hfz₀ (by simpa [mul_inv_cancel_left₀ hc_ne] using heq hmem)
  obtain ⟨y₁, _, r₁, hr₁, hsub₁, hnz₁⟩ := step 1 norm_one one_pos Subset.rfl
  obtain ⟨y₂, _, r₂, hr₂, hsub₂, hnz₂⟩ := step Complex.I Complex.norm_I hr₁ hsub₁
  obtain ⟨y₃, _, r₃, hr₃, hsub₃, hnz₃⟩ := step (-1) (by simp) hr₂ (hsub₂.trans hsub₁)
  obtain ⟨y₄, hy₄, r₄, hr₄, _, hnz₄⟩ :=
    step (-Complex.I) (by simp) hr₃ (hsub₃.trans (hsub₂.trans hsub₁))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simpa using hnz₁ y₄ (hsub₂ (hsub₃ hy₄)))
    (hnz₂ y₄ (hsub₃ hy₄))) (by simpa using hnz₃ y₄ hy₄)) (hnz₄ y₄ (Metric.mem_ball_self hr₄))
    (hF_zero (subset_closure (hsub₁ (hsub₂ (hsub₃ hy₄)))))

/-- Continuous extension of `eqZero_ball_of_vanish_lowerLeftQuarter` to the closed unit disc. -/
theorem eqZero_closedBall_of_vanish_lowerLeftQuarter {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) 1))
    (hvan : ∀ z ∈ ({z : ℂ | z.re ∈ Set.Icc (-1 : ℝ) 0 ∧ z.im = Real.sqrt (1 - z.re ^ 2)}),
      f z = 0) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f z = 0 := by
  have hball := eqZero_ball_of_vanish_lowerLeftQuarter hf hvan
  intro z hz; rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
  have : Filter.NeBot (𝓝[Metric.ball (0 : ℂ) 1] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  exact tendsto_nhds_unique ((hf.continuousOn.continuousWithinAt hz).mono_left
    (nhdsWithin_mono z subset_closure)) (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun w hw ↦ (hball w hw).symm))

/-! ### Explicit `C¹([-1, 1])` boundary family vanishing at `±1` and `[-1, 0]` -/

/-- Explicit family of `C¹(ℝ, ℂ)` functions supported in `[0, ∞)` and vanishing at `±1` and on
`(-∞, 0]`: `bumpData n x = x^{n+2}(1 - x)^2` for `x ≥ 0`, and `0` for `x < 0`. -/
@[expose] def bumpData (n : ℕ) (x : ℝ) : ℂ :=
  if 0 ≤ x then ((x ^ (n + 2) * (1 - x) ^ 2 : ℝ) : ℂ) else 0

/-- Definitional formula for `bumpData`. -/
theorem bumpData_def (n : ℕ) :
    bumpData n = fun x ↦ if 0 ≤ x then ((x ^ (n + 2) * (1 - x) ^ 2 : ℝ) : ℂ) else 0 := rfl

@[simp, grind =]
theorem bumpData_apply (n : ℕ) (x : ℝ) :
    bumpData n x = if 0 ≤ x then ((x ^ (n + 2) * (1 - x) ^ 2 : ℝ) : ℂ) else 0 := rfl

theorem bumpData_eq_zero_of_nonpos (n : ℕ) {x : ℝ} (hx : x ≤ 0) : bumpData n x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt <;> simp [*, not_le.mpr]

theorem bumpData_neg_one (n : ℕ) : bumpData n (-1) = 0 := by simp
theorem bumpData_one (n : ℕ) : bumpData n 1 = 0 := by simp

private lemma hasDerivAt_bumpPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((t ^ (n + 2) * (1 - t) ^ 2 : ℝ) : ℂ))
      ((((n : ℝ) + 2) * x ^ (n + 1) * (1 - x) ^ 2 - 2 * x ^ (n + 2) * (1 - x) : ℝ) : ℂ) x := by
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - x)) x :=
    (((hasDerivAt_id x).const_sub (1 : ℝ)).pow 2).congr_deriv (by simp only [id_eq]; ring)
  refine (((hasDerivAt_pow (n + 2) x).mul h2).congr_deriv ?_).ofReal_comp; push_cast; ring

/-- Every `bumpData n` is globally `C¹` on `ℝ`. -/
theorem contDiff_bumpData (n : ℕ) : ContDiff ℝ 1 (bumpData n) := by
  let d : ℝ → ℂ := fun x ↦ if 0 ≤ x then
    ((((n : ℝ) + 2) * x ^ (n + 1) * (1 - x) ^ 2 - 2 * x ^ (n + 2) * (1 - x) : ℝ) : ℂ) else 0
  have hd_cont : Continuous d := Continuous.if_le (Complex.continuous_ofReal.comp (by fun_prop))
    continuous_const continuous_const continuous_id fun x hx ↦ by simp [← hx]
  have hd_at : ∀ x : ℝ, HasDerivAt (bumpData n) (d x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [show d x = 0 by simp [d, not_le.mpr hlt]]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hlt] with t ht; exact bumpData_eq_zero_of_nonpos n ht.le)
    · rw [show d 0 = 0 by simp [d], hasDerivAt_iff_tendsto, show bumpData n 0 = 0 by simp]
      have hlim : Filter.Tendsto (fun t : ℝ ↦ |t ^ (n + 1) * (1 - t) ^ 2|) (𝓝 0) (𝓝 0) := by
        simpa using (by fun_prop : Continuous fun t : ℝ ↦ |t ^ (n + 1) * (1 - t) ^ 2|).tendsto 0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun t ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) fun t ↦ ?_
      simp only [sub_zero, smul_zero, Real.norm_eq_abs, bumpData_apply]; split_ifs with ht
      · rcases eq_or_lt_of_le ht with rfl | htpos
        · simp
        · rw [Complex.norm_real, Real.norm_eq_abs, show t ^ (n + 2) * (1 - t) ^ 2 =
              t * (t ^ (n + 1) * (1 - t) ^ 2) by ring, abs_mul, abs_of_pos htpos, ← mul_assoc,
            inv_mul_cancel₀ htpos.ne', one_mul]
      · rw [norm_zero, mul_zero]; positivity
    · rw [show d x = ((((n : ℝ) + 2) * x ^ (n + 1) * (1 - x) ^ 2 -
          2 * x ^ (n + 2) * (1 - x) : ℝ) : ℂ) by simp [d, le_of_lt hgt]]
      exact (hasDerivAt_bumpPoly n x).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hgt] with t ht; simp [bumpData_apply, le_of_lt ht])
  exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd_at x).differentiableAt,
    (funext fun x ↦ (hd_at x).deriv) ▸ hd_cont⟩

theorem exists_Ioo_ne_zero_of_linearComb (s : Finset ℕ) (c : ℕ → ℂ) (hc : ∃ i ∈ s, c i ≠ 0) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, (∑ i ∈ s, c i * bumpData i x) ≠ 0 := by
  let Q : ℂ[X] := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (i + 2)
  let P : ℂ[X] := Q * (1 - Polynomial.X) ^ 2
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨i₀, hi₀, hci₀⟩ := hc; intro hQ0
    have hc0 : (Polynomial.lcoeff ℂ (i₀ + 2)) Q = c i₀ := by
      simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      exact (Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [hne.symm])
        (fun h ↦ False.elim (h hi₀))).trans (by simp)
    rw [Polynomial.lcoeff_apply, hQ0, Polynomial.coeff_zero] at hc0; exact hci₀ hc0.symm
  have hP_ne : P ≠ 0 :=
    mul_ne_zero hQ_ne fun h ↦ by simpa using congrArg (fun p : ℂ[X] ↦ p.eval 0) h
  by_contra hnone; push Not at hnone
  obtain ⟨t, ht_sub, ht_card⟩ := ((Set.Ioo_infinite (zero_lt_one' ℝ)).image
    Complex.ofReal_injective.injOn).exists_subset_card_eq (P.natDegree + 1)
  refine hP_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P t (fun z hz ↦ ?_)
    (by omega))
  obtain ⟨x, hx, rfl⟩ := ht_sub hz; change Polynomial.evalRingHom (x : ℂ) P = 0
  simp only [P, Q, map_mul, map_pow, map_sub, map_one, map_sum, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, Finset.sum_mul, mul_assoc]
  simpa [bumpData_apply, le_of_lt hx.1] using hnone x hx

/-- The boundary family `{bumpData n | n : ℕ}` restricted to `[-1, 1]` is linearly independent
over `ℂ`. -/
theorem linearIndependent_bumpData_Icc :
    LinearIndependent ℂ (fun n : ℕ ↦ Set.domRestrict (Set.Icc (-1 : ℝ) 1) (bumpData n)) := by
  rw [linearIndependent_iff']; intro s c hsum i hi; by_contra hci
  obtain ⟨x, hx, hne⟩ := exists_Ioo_ne_zero_of_linearComb s c ⟨i, hi, hci⟩
  have h0 := congrFun hsum ⟨x, ⟨by linarith [hx.1], le_of_lt hx.2⟩⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply]
    at h0; exact hne h0

/-! ### Non-Fredholm failure of Theorem 4 when `α₁ = 0` -/

/-- No non-trivial finite linear combination of `{bumpData n}` can be attained by any solution of
the BVP `(1)–(2)` on `unitDiscDomain` with `α₁ = 0` (for any `α₂ : ℂ` and `φ₂ : ℝ → ℂ`). -/
theorem not_satisfiesBVP_alpha1_zero_of_linearComb (s : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∃ i ∈ s, c i ≠ 0) (α₂ : ℂ) (φ₂ : ℝ → ℂ) (u : ℂ → ℂ) :
    ¬ SatisfiesBVP unitDiscDomain 0 α₂ (∑ i ∈ s, c i • bumpData i) φ₂ u := by
  intro hbvp; obtain ⟨hu, hlow, _⟩ := (satisfiesBVP_def _ _ _ _ _ _).mp hbvp
  have hf_zero := eqZero_closedBall_of_vanish_lowerLeftQuarter
    (diffContOnCl_derivX2_star_unitDisc hu) fun z ⟨hz_re, hz_im⟩ ↦ by
      have hlow_z := hlow z.re (by simpa using ⟨hz_re.1, hz_re.2.trans zero_le_one⟩)
      simp only [lowerBoundaryOp_apply, zero_mul, add_zero, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hlow_z
      change derivX2 u (star z) = 0
      rw [show star z = unitDiscDomain.lowerGraph z.re from
        Complex.ext (by simp) (by simp [hz_im]), hlow_z]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [bumpData_eq_zero_of_nonpos i hz_re.2, mul_zero]
  obtain ⟨x, hx, hne⟩ := exists_Ioo_ne_zero_of_linearComb s c hc
  have hx_Icc : x ∈ Set.Icc unitDiscDomain.a₁ unitDiscDomain.b₁ := by
    simpa [unitDiscDomain_a₁, unitDiscDomain_b₁] using ⟨by linarith [hx.1], le_of_lt hx.2⟩
  have hfz₀ : derivX2 u (star (star (unitDiscDomain.lowerGraph x))) = 0 := by
    have hmem : unitDiscDomain.lowerGraph x ∈ Metric.closedBall (0 : ℂ) 1 :=
      unitDiscDomain_region_eq_closedBall ▸ unitDiscDomain.lowerGraph_mem_region hx_Icc
    exact hf_zero _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem)
  have hlow_x := hlow x hx_Icc
  simp only [lowerBoundaryOp_apply, zero_mul, add_zero, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hlow_x
  rw [star_star, hlow_x] at hfz₀; exact hne hfz₀

/-- Explicit failure of Theorem 4 of `arXiv:0807.1697v1` when `α₁ = 0` and `α₂ = 1` on
`unitDiscDomain`: `(bumpData 0, 0)` is a `C¹([-1, 1])` boundary datum vanishing at `±1` with no
solution to `(1)–(2)`. -/
theorem theorem_four_fails_when_alpha1_zero :
    (∃ u, SatisfiesBVP unitDiscDomain 0 1 (bumpData 0) 0 u) → False := by
  rintro ⟨u, hu⟩; exact not_satisfiesBVP_alpha1_zero_of_linearComb {0} (fun _ ↦ 1)
    ⟨0, Finset.mem_singleton_self 0, one_ne_zero⟩ 1 0 u (by simpa using hu)

/-- The boundary data family `{bumpData n}` spans an infinite-dimensional subspace of
`C¹([-1, 1])` functions vanishing at `±1` that intersects the range of `(1)–(2)` at `0` only
when `α₁ = 0` (for arbitrary `α₂` and `φ₂`). -/
theorem infinite_cokernel_when_alpha1_zero :
    LinearIndependent ℂ (fun n : ℕ ↦ Set.domRestrict (Set.Icc (-1 : ℝ) 1) (bumpData n)) ∧
      (∀ φ₁ ∈ Submodule.span ℂ (Set.range bumpData),
        ContDiff ℝ 1 φ₁ ∧ φ₁ (-1) = 0 ∧ φ₁ 1 = 0) ∧
      ∀ g ∈ Submodule.span ℂ
          (Set.range (fun n : ℕ ↦ Set.domRestrict (Set.Icc (-1 : ℝ) 1) (bumpData n))),
        g ≠ 0 → ∀ (φ₁ : ℝ → ℂ), Set.domRestrict (Set.Icc (-1 : ℝ) 1) φ₁ = g →
          ∀ (α₂ : ℂ) (φ₂ : ℝ → ℂ) (u : ℂ → ℂ), ¬ SatisfiesBVP unitDiscDomain 0 α₂ φ₁ φ₂ u := by
  refine ⟨linearIndependent_bumpData_Icc, fun φ₁ hφ₁ ↦ Submodule.span_induction
    (p := fun f _ ↦ ContDiff ℝ 1 f ∧ f (-1) = 0 ∧ f 1 = 0)
    (by rintro _ ⟨n, rfl⟩; exact ⟨contDiff_bumpData n, bumpData_neg_one n, bumpData_one n⟩)
    ⟨contDiff_const, rfl, rfl⟩
    (by rintro f₁ f₂ _ _ ⟨hf₁, h1a, h1b⟩ ⟨hf₂, h2a, h2b⟩
        exact ⟨hf₁.add hf₂, by simp [h1a, h2a], by simp [h1b, h2b]⟩)
    (by rintro c f _ ⟨hf, ha, hb⟩; exact ⟨hf.const_smul c, by simp [ha], by simp [hb]⟩) hφ₁,
    fun g hg hgnz φ₁ hres α₂ φ₂ u hbvp ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  have hcsupp : ∃ i ∈ c.support, c i ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hgnz (hc ▸ Finset.sum_eq_zero fun i hi ↦ by simp [hnone i hi])
  obtain ⟨hu, hlow, hup⟩ := (satisfiesBVP_def _ _ _ _ _ _).mp hbvp
  refine not_satisfiesBVP_alpha1_zero_of_linearComb c.support c hcsupp α₂ φ₂ u
    ((satisfiesBVP_def _ _ _ _ _ _).mpr ⟨hu, fun x₁ hx₁ ↦ ?_, hup⟩)
  have hx₁' : x₁ ∈ Set.Icc (-1 : ℝ) 1 := by simpa using hx₁
  have h1 := hlow x₁ hx₁; have h2 := congrFun hres ⟨x₁, hx₁'⟩; have h3 := congrFun hc ⟨x₁, hx₁'⟩
  simp only [Set.domRestrict_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    at h2 h3 ⊢; rw [h1, h2, ← h3]

end Papers.arxiv_0807_1697
