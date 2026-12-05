module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Bambusi, A. Carati, T. Penati, "Boundary
   effects on the dynamics of chains of coupled oscillators", arXiv:0802.2211,
   https://arxiv.org/abs/0802.2211, DOI: https://doi.org/10.1088/0951-7715/22/4/013. Original
   paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0802_2211.FractionalStepMultiplier

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smoothness of the Odd Step-Quadratic Nonlinearity and Sharp `k⁻³` Decay

This module formalizes the Sobolev regularity and `ContDiff ℝ ⊤` smoothness of the continuous
interpolating nonlinearity `T^c_1(u)(x) = sgn(x) u(x)²` on the odd circle Sobolev subspace
`H^s_o(𝕋)` for `1 / 2 < s < 5 / 2` (Lemma 3.6) and the exact `k⁻³` sine-series decay for
`φ⁰(x) = i sin x` proving sharpness of the threshold `s < 5 / 2` (`(2.19)`–`(2.20)`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».oddStepBilin`, `oddStepSq`, `oddStepSqConst`, `evalPaper_oddStepSq`,
  `isOddAnalytic_oddStepSq`, `norm_oddStepSq_le`, `contDiff_oddStepSq`: Lemma 3.6 (`\label{A.3}`)
  smoothness and quadratic Sobolev bound of `u ↦ circleSign · (oddProj u)²` for `1/2 < s < 5/2`.
* `Papers.«arxiv-0802.2211».oddSinSqTrigCoeff`, `oddSinSqTrigCoeff_of_odd_pos`,
  `le_abs_oddSinSqTrigCoeff_of_odd`, `abs_oddSinSqTrigCoeff_le_of_odd`, `phiZeroDatum`,
  `not_summable_oddSinSqTrigCoeff_of_five_halves_le`: exact sine coefficients and `k⁻³` decay
  `(2.19)`–`(2.20)` (`\label{ne.1}`–`\label{ne.2}`), proving sharpness at `s = 5/2`.

## Source correspondence

* Equations `(2.19)`–`(2.20)` (`\label{ne.1}`–`\label{ne.2}`) from Section 2.2.
* Lemma 3.6 (`\label{A.3}`) from Appendix A.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real DiscreteConvolution

namespace Papers.arxiv_0802_2211

open TauCeti (CircleSobolev)

/-! ### Section 1: Lemma 3.6 (`\label{A.3}`) — Smoothness of `u ↦ sgn · u²` on `1/2 < s < 5/2` -/

private def analyticCoeffCLM {s σ : ℝ} (k : ℤ) : AnalyticCircleSobolev s σ →L[ℂ] ℂ :=
  LinearMap.mkContinuous { toFun u := u.coeff k, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    (analyticWeight (-s) (-σ) k) fun u ↦ u.norm_coeff_le k

private theorem analyticCoeffCLM_apply {s σ : ℝ} (k : ℤ) (u : AnalyticCircleSobolev s σ) :
    analyticCoeffCLM k u = u.coeff k :=
  rfl

private theorem analyticBilin_ext_single {s : ℝ}
    {B₁ B₂ : AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev s 0 →L[ℂ] ℂ}
    (h : ∀ (m n : ℤ) (c₁ c₂ : ℂ),
      B₁ (AnalyticCircleSobolev.single m c₁) (AnalyticCircleSobolev.single n c₂) =
        B₂ (AnalyticCircleSobolev.single m c₁) (AnalyticCircleSobolev.single n c₂)) :
    B₁ = B₂ := by
  let e := AnalyticCircleSobolev.analyticZeroEquivCircleSobolev (s := s)
  have hsingle : ∀ (m : ℤ) (c : ℂ),
      e.symm (CircleSobolev.single m c) = AnalyticCircleSobolev.single m c := fun m c ↦ by
    ext j; simp [e, AnalyticCircleSobolev.coeff_analyticZeroEquivCircleSobolev_symm]
  have hrow : ∀ (m : ℤ) (c₁ : ℂ) (b : CircleSobolev s ℂ),
      B₁ (e.symm (CircleSobolev.single m c₁)) (e.symm b) =
        B₂ (e.symm (CircleSobolev.single m c₁)) (e.symm b) := fun m c₁ ↦ by
    have heq : (B₁ (e.symm (CircleSobolev.single m c₁))).comp e.symm.toContinuousLinearMap =
        (B₂ (e.symm (CircleSobolev.single m c₁))).comp e.symm.toContinuousLinearMap :=
      CircleSobolev.continuousLinearMap_ext_single fun n c₂ ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsingle]
        exact h m n c₁ c₂
    exact fun b ↦ congrArg (fun L : CircleSobolev s ℂ →L[ℂ] ℂ ↦ L b) heq
  have hall : ∀ a b : CircleSobolev s ℂ, B₁ (e.symm a) (e.symm b) = B₂ (e.symm a) (e.symm b) :=
    fun a b ↦ by
      have heq : (B₁.flip (e.symm b)).comp e.symm.toContinuousLinearMap =
          (B₂.flip (e.symm b)).comp e.symm.toContinuousLinearMap :=
        CircleSobolev.continuousLinearMap_ext_single fun m c₁ ↦ by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
            ContinuousLinearEquiv.coe_coe]
          exact hrow m c₁ b
      exact congrArg (fun L : CircleSobolev s ℂ →L[ℂ] ℂ ↦ L a) heq
  ext u v
  simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hall (e u) (e v)

private def oddStepBaseBilin {s : ℝ} (hs1 : 1 / 2 < s) :
    AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev s 0 →L[ℂ]
      AnalyticCircleSobolev (min s 1) 0 :=
  let ht1 : 1 / 2 < min s 1 := lt_min hs1 (by norm_num)
  let inc := AnalyticCircleSobolev.inclusion (min_le_left s 1) (le_rfl : (0 : ℝ) ≤ 0)
  let M := (mulAnalytic ht1 (by linarith) le_rfl le_rfl).bilinearComp
    ((oddSignMul ht1 (min_le_right s 1)).comp inc) (oddProj.comp inc)
  ((2 : ℂ) * Real.sqrt (2 * Real.pi))⁻¹ • (M + M.flip)

private theorem evalAnalytic_oddStepBaseBilin {s : ℝ} (hs1 : 1 / 2 < s)
    (u v : AnalyticCircleSobolev s 0) (x : ℝ) :
    evalAnalytic (lt_min hs1 (by norm_num)) le_rfl (oddStepBaseBilin hs1 u v) x =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * circleSign x *
        evalAnalytic hs1 le_rfl (oddProj u) x * evalAnalytic hs1 le_rfl (oddProj v) x := by
  have hodd_inc : ∀ w : AnalyticCircleSobolev s 0,
      oddProj (AnalyticCircleSobolev.inclusion (min_le_left s 1) le_rfl w) =
        AnalyticCircleSobolev.inclusion (min_le_left s 1) le_rfl (oddProj w) := fun w ↦ by
    ext k; simp
  dsimp only [oddStepBaseBilin]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply, evalAnalytic_smul,
    evalAnalytic_add, evalAnalytic_mulAnalytic, evalAnalytic_oddSignMul, hodd_inc,
    evalAnalytic_inclusion]
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [two_ne_zero, hsq]; ring

private theorem isOddAnalytic_oddStepBaseBilin {s : ℝ} (hs1 : 1 / 2 < s)
    (u v : AnalyticCircleSobolev s 0) :
    IsOddAnalytic (oddStepBaseBilin hs1 u v) := by
  rw [isOddAnalytic_iff_evalAnalytic_neg (lt_min hs1 (by norm_num)) le_rfl]
  intro x
  rw [evalAnalytic_oddStepBaseBilin, evalAnalytic_oddStepBaseBilin, circleSign_neg,
    (isOddAnalytic_iff_evalAnalytic_neg hs1 le_rfl (oddProj u)).1 (isOddAnalytic_oddProj u),
    (isOddAnalytic_iff_evalAnalytic_neg hs1 le_rfl (oddProj v)).1 (isOddAnalytic_oddProj v),
    Complex.ofReal_neg]
  ring

private theorem coeff_zero_oddStepBaseBilin {s : ℝ} (hs1 : 1 / 2 < s)
    (u v : AnalyticCircleSobolev s 0) :
    (oddStepBaseBilin hs1 u v).coeff 0 = 0 := by
  have h0 := (isOddAnalytic_def _).1 (isOddAnalytic_oddStepBaseBilin hs1 u v) 0
  rw [neg_zero] at h0
  linear_combination (1 / 2 : ℂ) * h0

private def oddStepD1Bilin {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev s 0 →L[ℂ]
      AnalyticCircleSobolev (s - 1) 0 :=
  let D := (AnalyticCircleSobolev.deriv (by linarith : (s - 1) + 1 ≤ s)).comp oddProj
  let S := oddSignMul_one.comp (AnalyticCircleSobolev.inclusion hs1.le le_rfl)
  let M := (mulAnalytic (by norm_num : (1 : ℝ) / 2 < 1) (by linarith) (by linarith)
    le_rfl).bilinearComp D S
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • (M + M.flip)

private theorem ibp_oddStepD1 {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2)
    (u v : AnalyticCircleSobolev s 0) (k : ℤ) :
    (Complex.I * k) * (oddStepBaseBilin (by linarith : 1 / 2 < s) u v).coeff k =
      (oddStepD1Bilin hs1 hs2 u v).coeff k := by
  have hs_half : 1 / 2 < s := by linarith
  let B₁ := (Complex.I * k : ℂ) •
    ((ContinuousLinearMap.compL ℂ _ _ _ (analyticCoeffCLM k)).comp (oddStepBaseBilin hs_half))
  let B₂ := (ContinuousLinearMap.compL ℂ _ _ _ (analyticCoeffCLM k)).comp (oddStepD1Bilin hs1 hs2)
  have heq : B₁ = B₂ := by
    refine analyticBilin_ext_single fun m n c₁ c₂ ↦ ?_
    simp only [B₁, B₂, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, analyticCoeffCLM_apply, smul_eq_mul]
    let u3 : AnalyticCircleSobolev 3 0 := AnalyticCircleSobolev.single m c₁
    let v3 : AnalyticCircleSobolev 3 0 := AnalyticCircleSobolev.single n c₂
    have hm1 : min s 1 ≤ min (3 : ℝ) 1 := by
      simp only [min_eq_right hs1.le, min_eq_right (by norm_num : (1 : ℝ) ≤ 3), le_rfl]
    have hsgn_eq : ∀ (p : ℤ) (c : ℂ),
        oddSignMul (lt_min hs_half (by norm_num)) (min_le_right s 1)
          (AnalyticCircleSobolev.inclusion (min_le_left s 1) le_rfl
            (AnalyticCircleSobolev.single p c)) =
        AnalyticCircleSobolev.inclusion hm1 le_rfl
          (oddSignMul (lt_min (by norm_num : (1 : ℝ) / 2 < 3) (by norm_num)) (min_le_right 3 1)
            (AnalyticCircleSobolev.inclusion (min_le_left 3 1) le_rfl
              (AnalyticCircleSobolev.single p c : AnalyticCircleSobolev 3 0))) := fun p c ↦ by
      have hinc : AnalyticCircleSobolev.inclusion (min_le_left s 1) le_rfl
          (AnalyticCircleSobolev.single p c : AnalyticCircleSobolev s 0) =
          AnalyticCircleSobolev.inclusion hm1 le_rfl
            (AnalyticCircleSobolev.inclusion (min_le_left 3 1) le_rfl
              (AnalyticCircleSobolev.single p c : AnalyticCircleSobolev 3 0)) := by ext j; simp
      rw [hinc, ← inclusion_oddSignMul]
    have hbase_eq :
        (oddStepBaseBilin hs_half (AnalyticCircleSobolev.single m c₁)
          (AnalyticCircleSobolev.single n c₂)).coeff k =
          (oddStepBaseBilin (by norm_num : (1 : ℝ) / 2 < 3) u3 v3).coeff k := by
      dsimp only [oddStepBaseBilin, u3, v3]
      simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
        AnalyticCircleSobolev.coeff_smul, AnalyticCircleSobolev.coeff_add, Pi.smul_apply,
        Pi.add_apply, coeff_mulAnalytic, hsgn_eq]
      congr 2 <;> congr 1 <;> (ext j; simp)
    have hd1_eq :
        (oddStepD1Bilin hs1 hs2 (AnalyticCircleSobolev.single m c₁)
          (AnalyticCircleSobolev.single n c₂)).coeff k =
          (oddStepD1Bilin (by norm_num : (1 : ℝ) < 2) le_rfl
            (AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) le_rfl u3)
            (AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) le_rfl v3)).coeff k := by
      have hsu : ∀ (p : ℤ) (c : ℂ),
          oddSignMul_one (AnalyticCircleSobolev.inclusion hs1.le le_rfl
            (AnalyticCircleSobolev.single p c)) =
          oddSignMul_one (AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) le_rfl
            (AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) le_rfl
              (AnalyticCircleSobolev.single p c : AnalyticCircleSobolev 3 0))) :=
        fun p c ↦ congrArg oddSignMul_one (by ext j; simp)
      dsimp only [oddStepD1Bilin, u3, v3]
      simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
        AnalyticCircleSobolev.coeff_smul, AnalyticCircleSobolev.coeff_add, Pi.smul_apply,
        Pi.add_apply, coeff_mulAnalytic, hsu]
      congr 2 <;> congr 1 <;> (ext j; simp)
    rw [hbase_eq, hd1_eq,
      coeff_eq_integral_evalAnalytic (lt_min (by norm_num : (1 : ℝ) / 2 < 3) (by norm_num)),
      coeff_eq_integral_evalAnalytic (by norm_num : (1 : ℝ) / 2 < (2 : ℝ) - 1)]
    let U := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 3) le_rfl (oddProj u3)
    let V := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 3) le_rfl (oddProj v3)
    let U' := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 2) le_rfl
      (AnalyticCircleSobolev.deriv (by norm_num : (2 : ℝ) + 1 ≤ 3) (oddProj u3))
    let V' := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 2) le_rfl
      (AnalyticCircleSobolev.deriv (by norm_num : (2 : ℝ) + 1 ≤ 3) (oddProj v3))
    let E : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * k * x)
    have hU_cont : Continuous U := continuous_evalAnalytic _ _ _
    have hV_cont : Continuous V := continuous_evalAnalytic _ _ _
    have hU'_cont : Continuous U' := continuous_evalAnalytic _ _ _
    have hV'_cont : Continuous V' := continuous_evalAnalytic _ _ _
    have hE_cont : Continuous E := by fun_prop
    have hp0 : ∀ x : ℝ, evalAnalytic (lt_min (by norm_num : (1 : ℝ) / 2 < 3) (by norm_num)) le_rfl
        (oddStepBaseBilin (by norm_num : (1 : ℝ) / 2 < 3) u3 v3) x *
        Complex.exp (-Complex.I * k * x) =
        (circleSign x : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (U x * V x * E x)) := fun x ↦ by
      rw [evalAnalytic_oddStepBaseBilin]; dsimp [U, V, E]; ring
    have hp1 : ∀ x : ℝ, evalAnalytic (by norm_num : (1 : ℝ) / 2 < (2 : ℝ) - 1) le_rfl
        (oddStepD1Bilin (by norm_num : (1 : ℝ) < 2) le_rfl
          (AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) le_rfl u3)
          (AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) le_rfl v3)) x *
        Complex.exp (-Complex.I * k * x) =
        (circleSign x : ℂ) *
          ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ((U' x * V x + U x * V' x) * E x)) := fun x ↦ by
      have hd_inc : ∀ w : AnalyticCircleSobolev 3 0,
          AnalyticCircleSobolev.deriv (by norm_num : ((2 : ℝ) - 1) + 1 ≤ 2)
            (oddProj (AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) le_rfl w)) =
          AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) - 1 ≤ 2) le_rfl
            (AnalyticCircleSobolev.deriv (by norm_num : (2 : ℝ) + 1 ≤ 3) (oddProj w)) :=
        fun _ ↦ by ext j; simp
      have ho_inc : ∀ w : AnalyticCircleSobolev 3 0,
          oddProj (AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) le_rfl
            (AnalyticCircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) le_rfl w)) =
          AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) le_rfl (oddProj w) :=
        fun _ ↦ by ext j; simp
      dsimp only [oddStepD1Bilin]
      simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply, evalAnalytic_smul,
        evalAnalytic_add, evalAnalytic_mulAnalytic, evalAnalytic_oddSignMul_one, hd_inc, ho_inc,
        evalAnalytic_inclusion]
      dsimp [U, V, U', V', E]; ring
    simp_rw [hp0, hp1]
    rw [integral_circleSign_mul_eq_sub _ (by fun_prop),
      integral_circleSign_mul_eq_sub _ (by fun_prop)]
    have hibp : ∀ (a b : ℝ), U a = 0 → U b = 0 →
        (Complex.I * k) *
            (∫ x in a..b, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (U x * V x * E x)) =
          ∫ x in a..b, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ((U' x * V x + U x * V' x) * E x) :=
      fun a b ha hb ↦ by
        let Φ : ℝ → ℂ := fun x ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (U x * V x * E x)
        have hΦ : ∀ x : ℝ, HasDerivAt Φ
            ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ((U' x * V x + U x * V' x) * E x) -
              (Complex.I * k) * Φ x) x := fun x ↦ by
          have hE : HasDerivAt E (-Complex.I * k * E x) x :=
            ((hasDerivAt_id x).ofReal_comp.const_mul (-Complex.I * (k : ℂ))).cexp.congr_deriv
              (by dsimp [E]; ring)
          exact ((((hasDerivAt_evalAnalytic (by norm_num : (1 : ℝ) / 2 < 2)
            (by norm_num : (2 : ℝ) + 1 ≤ 3) (oddProj u3) x).mul
            (hasDerivAt_evalAnalytic (by norm_num : (1 : ℝ) / 2 < 2)
              (by norm_num : (2 : ℝ) + 1 ≤ 3) (oddProj v3) x)).mul hE).const_mul _).congr_deriv
            (by dsimp [Φ, U, V, U', V']; ring)
        have hi1 : IntervalIntegrable
            (fun x ↦ (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ((U' x * V x + U x * V' x) * E x))
            volume a b := (by fun_prop : Continuous _).intervalIntegrable a b
        have hi2 : IntervalIntegrable (fun x ↦ (Complex.I * k) * Φ x) volume a b :=
          (show Continuous fun x ↦ (Complex.I * k) * Φ x by
            dsimp [Φ]; fun_prop).intervalIntegrable a b
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hΦ x) (hi1.sub hi2)
        have hΦa : Φ a = 0 := by dsimp [Φ]; rw [ha]; ring
        have hΦb : Φ b = 0 := by dsimp [Φ]; rw [hb]; ring
        rw [hΦb, hΦa, sub_zero, intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul] at hftc
        have hpull : (∫ x in a..b, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (U x * V x * E x)) =
            (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ x in a..b, U x * V x * E x :=
          intervalIntegral.integral_const_mul _ _
        have hpull' : (∫ x in a..b, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
              ((U' x * V x + U x * V' x) * E x)) =
            (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
              ∫ x in a..b, (U' x * V x + U x * V' x) * E x :=
          intervalIntegral.integral_const_mul _ _
        have hpull2 : (∫ x in a..b, (Complex.I * k) * Φ x) =
            (Complex.I * k) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
              ∫ x in a..b, U x * V x * E x) := by
          dsimp [Φ]; rw [intervalIntegral.integral_const_mul, hpull]
        have hftc' : (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
              ∫ x in a..b, (U' x * V x + U x * V' x) * E x =
            (Complex.I * k) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
              ∫ x in a..b, U x * V x * E x) := by
          rw [hpull2] at hftc
          exact sub_eq_zero.1 hftc
        rw [hpull, hpull', ← hftc']
    have hUneg : U (-Real.pi) = 0 := by
      simpa [U, Int.cast_neg, Int.cast_one] using
        evalAnalytic_int_mul_pi_of_isOdd (by norm_num : (1 : ℝ) / 2 < 3) le_rfl
          (isOddAnalytic_oddProj u3) (-1)
    have hUzero : U 0 = 0 :=
      evalAnalytic_zero_of_isOdd (by norm_num : (1 : ℝ) / 2 < 3) le_rfl (isOddAnalytic_oddProj u3)
    have hUpi : U Real.pi = 0 :=
      evalAnalytic_pi_of_isOdd (by norm_num : (1 : ℝ) / 2 < 3) le_rfl (isOddAnalytic_oddProj u3)
    have hiL := hibp (-Real.pi) 0 hUneg hUzero
    have hiR := hibp 0 Real.pi hUzero hUpi
    have hcomb : (Complex.I * k) * (-(∫ x in (-Real.pi)..0, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          (U x * V x * E x)) +
        ∫ x in (0 : ℝ)..Real.pi, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (U x * V x * E x)) =
        -(∫ x in (-Real.pi)..0, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          ((U' x * V x + U x * V' x) * E x)) +
        ∫ x in (0 : ℝ)..Real.pi, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          ((U' x * V x + U x * V' x) * E x) := by
      linear_combination -hiL + hiR
    calc (Complex.I * k) * ((2 * (Real.pi : ℂ))⁻¹ *
            (-(∫ x in (-Real.pi)..0, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (U x * V x * E x)) +
              ∫ x in (0 : ℝ)..Real.pi, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (U x * V x * E x)))
        = (2 * (Real.pi : ℂ))⁻¹ * ((Complex.I * k) *
            (-(∫ x in (-Real.pi)..0, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (U x * V x * E x)) +
              ∫ x in (0 : ℝ)..Real.pi, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
                (U x * V x * E x))) := by ring
      _ = (2 * (Real.pi : ℂ))⁻¹ *
            (-(∫ x in (-Real.pi)..0, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
                ((U' x * V x + U x * V' x) * E x)) +
              ∫ x in (0 : ℝ)..Real.pi, (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
                ((U' x * V x + U x * V' x) * E x)) := by rw [hcomb]
  have huv := congrArg
    (fun B : AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev s 0 →L[ℂ] ℂ ↦ B u v) heq
  simpa only [B₁, B₂, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    analyticCoeffCLM_apply, smul_eq_mul] using huv

private def oddStepD2Bilin {s : ℝ} (hs1 : 2 < s) (hs2 : s < 5 / 2) :
    AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev s 0 →L[ℂ]
      AnalyticCircleSobolev (s - 2) 0 :=
  let D1 := (AnalyticCircleSobolev.deriv (by linarith : (s - 1) + 1 ≤ s)).comp oddProj
  let D2 := (AnalyticCircleSobolev.deriv (by linarith : (s - 2) + 1 ≤ s - 1)).comp D1
  let S := oddSignMul_one.comp (AnalyticCircleSobolev.inclusion (by linarith : 1 ≤ s) le_rfl)
  let P1 := (mulAnalytic (by linarith : 1 / 2 < s - 1) (by linarith) le_rfl le_rfl).bilinearComp
    D1 D1
  let T1 := (2 : ℂ) • ((ContinuousLinearMap.compL ℂ _ _ _
    (mulAnalytic (by linarith : 1 / 2 < s - 1) (by linarith : 0 ≤ s - 2) (by linarith) le_rfl
      (sgnSobolev (r := s - 2) (by linarith)))).comp P1)
  let M2 := (mulAnalytic (by norm_num : (1 : ℝ) / 2 < 1) (by linarith : 0 ≤ s - 2)
    (by linarith) le_rfl).bilinearComp D2 S
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • (T1 + M2 + M2.flip)

private theorem ibp_oddStepD2 {s : ℝ} (hs1 : 2 < s) (hs2 : s < 5 / 2)
    (u v : AnalyticCircleSobolev s 0) (k : ℤ) :
    (-(k : ℂ) ^ 2) * (oddStepBaseBilin (by linarith : 1 / 2 < s) u v).coeff k =
      (oddStepD2Bilin hs1 hs2 u v).coeff k := by
  have hs_half : 1 / 2 < s := by linarith
  let B₁ := (-(k : ℂ) ^ 2) •
    ((ContinuousLinearMap.compL ℂ _ _ _ (analyticCoeffCLM k)).comp (oddStepBaseBilin hs_half))
  let B₂ := (ContinuousLinearMap.compL ℂ _ _ _ (analyticCoeffCLM k)).comp (oddStepD2Bilin hs1 hs2)
  have heq : B₁ = B₂ := by
    refine analyticBilin_ext_single fun m n c₁ c₂ ↦ ?_
    simp only [B₁, B₂, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, analyticCoeffCLM_apply, smul_eq_mul]
    let u4 : AnalyticCircleSobolev 4 0 := AnalyticCircleSobolev.single m c₁
    let v4 : AnalyticCircleSobolev 4 0 := AnalyticCircleSobolev.single n c₂
    have hm1 : min s 1 ≤ min (4 : ℝ) 1 := by
      simp only [min_eq_right (by linarith : 1 ≤ s), min_eq_right (by norm_num : (1 : ℝ) ≤ 4),
        le_rfl]
    have hsgn_eq : ∀ (p : ℤ) (c : ℂ),
        oddSignMul (lt_min hs_half (by norm_num)) (min_le_right s 1)
          (AnalyticCircleSobolev.inclusion (min_le_left s 1) le_rfl
            (AnalyticCircleSobolev.single p c)) =
        AnalyticCircleSobolev.inclusion hm1 le_rfl
          (oddSignMul (lt_min (by norm_num : (1 : ℝ) / 2 < 4) (by norm_num)) (min_le_right 4 1)
            (AnalyticCircleSobolev.inclusion (min_le_left 4 1) le_rfl
              (AnalyticCircleSobolev.single p c : AnalyticCircleSobolev 4 0))) := fun p c ↦ by
      have hinc : AnalyticCircleSobolev.inclusion (min_le_left s 1) le_rfl
          (AnalyticCircleSobolev.single p c : AnalyticCircleSobolev s 0) =
          AnalyticCircleSobolev.inclusion hm1 le_rfl
            (AnalyticCircleSobolev.inclusion (min_le_left 4 1) le_rfl
              (AnalyticCircleSobolev.single p c : AnalyticCircleSobolev 4 0)) := by ext j; simp
      rw [hinc, ← inclusion_oddSignMul]
    have hbase_eq :
        (oddStepBaseBilin hs_half (AnalyticCircleSobolev.single m c₁)
          (AnalyticCircleSobolev.single n c₂)).coeff k =
          (oddStepBaseBilin (by norm_num : (1 : ℝ) / 2 < 4) u4 v4).coeff k := by
      dsimp only [oddStepBaseBilin, u4, v4]
      simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
        AnalyticCircleSobolev.coeff_smul, AnalyticCircleSobolev.coeff_add, Pi.smul_apply,
        Pi.add_apply, coeff_mulAnalytic, hsgn_eq]
      congr 2 <;> congr 1 <;> (ext j; simp)
    let du4 := AnalyticCircleSobolev.deriv (by norm_num : (3 : ℝ) + 1 ≤ 4) (oddProj u4)
    let dv4 := AnalyticCircleSobolev.deriv (by norm_num : (3 : ℝ) + 1 ≤ 4) (oddProj v4)
    let d2u4 := AnalyticCircleSobolev.deriv (by norm_num : (2 : ℝ) + 1 ≤ 3) du4
    let d2v4 := AnalyticCircleSobolev.deriv (by norm_num : (2 : ℝ) + 1 ≤ 3) dv4
    let su4 := oddSignMul_one (AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) le_rfl
      u4)
    let sv4 := oddSignMul_one (AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) le_rfl
      v4)
    let p1_4 := mulAnalytic (by norm_num : (1 : ℝ) / 2 < 3) (by norm_num : (0 : ℝ) ≤ 3) le_rfl
      le_rfl du4 dv4
    let w23 : AnalyticCircleSobolev 1 0 :=
      mulAnalytic (by norm_num : (1 : ℝ) / 2 < 1) zero_le_one le_rfl le_rfl
        (AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) le_rfl d2u4) sv4 +
      mulAnalytic (by norm_num : (1 : ℝ) / 2 < 1) zero_le_one le_rfl le_rfl
        (AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) le_rfl d2v4) su4
    have hd2_decomp :
        (oddStepD2Bilin hs1 hs2 (AnalyticCircleSobolev.single m c₁)
          (AnalyticCircleSobolev.single n c₂)).coeff k =
          (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
            ((2 : ℂ) * (mulAnalytic (by norm_num : (1 : ℝ) / 2 < 3) (by linarith : 0 ≤ s - 2)
                (by linarith) le_rfl (sgnSobolev (r := s - 2) (by linarith)) p1_4).coeff k +
              w23.coeff k) := by
      have hsu : oddSignMul_one (AnalyticCircleSobolev.inclusion (by linarith : 1 ≤ s) le_rfl
          (AnalyticCircleSobolev.single m c₁)) = su4 :=
        congrArg oddSignMul_one (by ext j; simp [u4])
      have hsv : oddSignMul_one (AnalyticCircleSobolev.inclusion (by linarith : 1 ≤ s) le_rfl
          (AnalyticCircleSobolev.single n c₂)) = sv4 :=
        congrArg oddSignMul_one (by ext j; simp [v4])
      dsimp only [oddStepD2Bilin, w23]
      simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, AnalyticCircleSobolev.coeff_smul,
        AnalyticCircleSobolev.coeff_add, Pi.smul_apply, Pi.add_apply, coeff_mulAnalytic, hsu, hsv]
      rw [add_assoc]
      congr 1; congr 1
      · congr 1; congr 1; ext j; simp [p1_4, du4, dv4, u4, v4]
      · congr 1
        · congr 1; ext j; simp [d2u4, du4, u4]
        · congr 1; ext j; simp [d2v4, dv4, v4]
    rw [hbase_eq, hd2_decomp,
      coeff_eq_integral_evalAnalytic (lt_min (by norm_num : (1 : ℝ) / 2 < 4) (by norm_num)),
      coeff_mulAnalytic_sgnSobolev (by linarith : 0 ≤ s - 2) (by linarith : s - 2 < 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 3) p1_4 k,
      coeff_eq_integral_evalAnalytic (by norm_num : (1 : ℝ) / 2 < 1) w23 k]
    let U := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 4) le_rfl (oddProj u4)
    let V := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 4) le_rfl (oddProj v4)
    let U' := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 3) le_rfl du4
    let V' := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 3) le_rfl dv4
    let U'' := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 2) le_rfl d2u4
    let V'' := evalAnalytic (by norm_num : (1 : ℝ) / 2 < 2) le_rfl d2v4
    let E : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * k * x)
    have hU_cont : Continuous U := continuous_evalAnalytic _ _ _
    have hV_cont : Continuous V := continuous_evalAnalytic _ _ _
    have hU'_cont : Continuous U' := continuous_evalAnalytic _ _ _
    have hV'_cont : Continuous V' := continuous_evalAnalytic _ _ _
    have hU''_cont : Continuous U'' := continuous_evalAnalytic _ _ _
    have hV''_cont : Continuous V'' := continuous_evalAnalytic _ _ _
    have hE_cont : Continuous E := by fun_prop
    have hp0 : ∀ x : ℝ, evalAnalytic (lt_min (by norm_num : (1 : ℝ) / 2 < 4) (by norm_num)) le_rfl
        (oddStepBaseBilin (by norm_num : (1 : ℝ) / 2 < 4) u4 v4) x *
        Complex.exp (-Complex.I * k * x) =
        (circleSign x : ℂ) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (U x * V x * E x)) := fun x ↦ by
      rw [evalAnalytic_oddStepBaseBilin]; dsimp [U, V, E]; ring
    have hp1_pt : ∀ x : ℝ, (circleSign x : ℂ) *
        evalAnalytic (by norm_num : (1 : ℝ) / 2 < 3) le_rfl p1_4 x *
        Complex.exp (-Complex.I * k * x) =
        (circleSign x : ℂ) * (U' x * V' x * E x) := fun x ↦ by
      dsimp only [p1_4]; rw [evalAnalytic_mulAnalytic]; dsimp [U', V', E]; ring
    have hw23_pt : ∀ x : ℝ, evalAnalytic (by norm_num : (1 : ℝ) / 2 < 1) le_rfl w23 x *
        Complex.exp (-Complex.I * k * x) =
        (circleSign x : ℂ) * ((U'' x * V x + U x * V'' x) * E x) := fun x ↦ by
      have ho : ∀ w : AnalyticCircleSobolev 4 0,
          oddProj (AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) le_rfl w) =
          AnalyticCircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) le_rfl (oddProj w) :=
        fun _ ↦ by ext j; simp
      dsimp only [w23, su4, sv4]
      rw [evalAnalytic_add, evalAnalytic_mulAnalytic, evalAnalytic_mulAnalytic,
        evalAnalytic_oddSignMul_one, evalAnalytic_oddSignMul_one, ho u4, ho v4]
      simp only [evalAnalytic_inclusion]; dsimp [U, V, U'', V'', E]; ring
    simp_rw [hp0, hp1_pt, hw23_pt]
    rw [integral_circleSign_mul_eq_sub _ (by fun_prop),
      integral_circleSign_mul_eq_sub _ (by fun_prop),
      integral_circleSign_mul_eq_sub _ (by fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hibp2 : ∀ (a b : ℝ), U a = 0 → V a = 0 → U b = 0 → V b = 0 →
        (-(k : ℂ) ^ 2) * (∫ x in a..b, U x * V x * E x) =
          (2 : ℂ) * (∫ x in a..b, U' x * V' x * E x) +
            ∫ x in a..b, (U'' x * V x + U x * V'' x) * E x :=
      fun a b hUa hVa hUb hVb ↦ by
        let Ψ : ℝ → ℂ := fun x ↦ ((U' x * V x + U x * V' x) + Complex.I * k * (U x * V x)) * E x
        have hΨ : ∀ x : ℝ, HasDerivAt Ψ
            ((2 : ℂ) * (U' x * V' x * E x) + (U'' x * V x + U x * V'' x) * E x +
              (k : ℂ) ^ 2 * (U x * V x * E x)) x := fun x ↦ by
          have hUd1 := hasDerivAt_evalAnalytic (by norm_num : (1 : ℝ) / 2 < 3)
            (by norm_num : (3 : ℝ) + 1 ≤ 4) (oddProj u4) x
          have hVd1 := hasDerivAt_evalAnalytic (by norm_num : (1 : ℝ) / 2 < 3)
            (by norm_num : (3 : ℝ) + 1 ≤ 4) (oddProj v4) x
          have hUd2 := hasDerivAt_evalAnalytic (by norm_num : (1 : ℝ) / 2 < 2)
            (by norm_num : (2 : ℝ) + 1 ≤ 3) du4 x
          have hVd2 := hasDerivAt_evalAnalytic (by norm_num : (1 : ℝ) / 2 < 2)
            (by norm_num : (2 : ℝ) + 1 ≤ 3) dv4 x
          have hE : HasDerivAt E (-Complex.I * k * E x) x :=
            ((hasDerivAt_id x).ofReal_comp.const_mul (-Complex.I * (k : ℂ))).cexp.congr_deriv
              (by dsimp [E]; ring)
          have hmul : HasDerivAt
              (fun y ↦ ((U' y * V y + U y * V' y) + Complex.I * k * (U y * V y)) * E y)
              (((U'' x * V x + U' x * V' x) + (U' x * V' x + U x * V'' x) +
                Complex.I * k * (U' x * V x + U x * V' x)) * E x +
                ((U' x * V x + U x * V' x) + Complex.I * k * (U x * V x)) *
                  (-Complex.I * k * E x)) x :=
            (((hUd2.mul hVd1).add (hUd1.mul hVd2)).add
              ((hUd1.mul hVd1).const_mul (Complex.I * k))).mul hE
          refine hmul.congr_deriv ?_
          calc (((U'' x * V x + U' x * V' x) + (U' x * V' x + U x * V'' x) +
                  Complex.I * k * (U' x * V x + U x * V' x)) * E x +
                ((U' x * V x + U x * V' x) + Complex.I * k * (U x * V x)) *
                  (-Complex.I * k * E x))
              = (2 : ℂ) * (U' x * V' x * E x) + (U'' x * V x + U x * V'' x) * E x -
                  Complex.I ^ 2 * ((k : ℂ) ^ 2 * (U x * V x * E x)) := by ring
            _ = (2 : ℂ) * (U' x * V' x * E x) + (U'' x * V x + U x * V'' x) * E x +
                  (k : ℂ) ^ 2 * (U x * V x * E x) := by rw [Complex.I_sq]; ring
        have hiA : IntervalIntegrable (fun x ↦ (2 : ℂ) * (U' x * V' x * E x)) volume a b :=
          (by fun_prop : Continuous _).intervalIntegrable a b
        have hiB : IntervalIntegrable (fun x ↦ (U'' x * V x + U x * V'' x) * E x) volume a b :=
          (by fun_prop : Continuous _).intervalIntegrable a b
        have hiC : IntervalIntegrable (fun x ↦ (k : ℂ) ^ 2 * (U x * V x * E x)) volume a b :=
          (by fun_prop : Continuous _).intervalIntegrable a b
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hΨ x)
          ((hiA.add hiB).add hiC)
        have hΨa : Ψ a = 0 := by dsimp [Ψ]; rw [hUa, hVa]; ring
        have hΨb : Ψ b = 0 := by dsimp [Ψ]; rw [hUb, hVb]; ring
        rw [hΨb, hΨa, sub_zero, intervalIntegral.integral_add (hiA.add hiB) hiC,
          intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hftc
        linear_combination -hftc
    have hUneg : U (-Real.pi) = 0 := by
      simpa [U, Int.cast_neg, Int.cast_one] using
        evalAnalytic_int_mul_pi_of_isOdd (by norm_num : (1 : ℝ) / 2 < 4) le_rfl
          (isOddAnalytic_oddProj u4) (-1)
    have hVneg : V (-Real.pi) = 0 := by
      simpa [V, Int.cast_neg, Int.cast_one] using
        evalAnalytic_int_mul_pi_of_isOdd (by norm_num : (1 : ℝ) / 2 < 4) le_rfl
          (isOddAnalytic_oddProj v4) (-1)
    have hU0 : U 0 = 0 :=
      evalAnalytic_zero_of_isOdd (by norm_num : (1 : ℝ) / 2 < 4) le_rfl (isOddAnalytic_oddProj u4)
    have hV0 : V 0 = 0 :=
      evalAnalytic_zero_of_isOdd (by norm_num : (1 : ℝ) / 2 < 4) le_rfl (isOddAnalytic_oddProj v4)
    have hUpi : U Real.pi = 0 :=
      evalAnalytic_pi_of_isOdd (by norm_num : (1 : ℝ) / 2 < 4) le_rfl (isOddAnalytic_oddProj u4)
    have hVpi : V Real.pi = 0 :=
      evalAnalytic_pi_of_isOdd (by norm_num : (1 : ℝ) / 2 < 4) le_rfl (isOddAnalytic_oddProj v4)
    have hiL := hibp2 (-Real.pi) 0 hUneg hVneg hU0 hV0
    have hiR := hibp2 0 Real.pi hU0 hV0 hUpi hVpi
    have hcomb : (-(k : ℂ) ^ 2) * (-(∫ x in (-Real.pi)..0, U x * V x * E x) +
          ∫ x in (0 : ℝ)..Real.pi, U x * V x * E x) =
        (2 : ℂ) * (-(∫ x in (-Real.pi)..0, U' x * V' x * E x) +
            ∫ x in (0 : ℝ)..Real.pi, U' x * V' x * E x) +
          (-(∫ x in (-Real.pi)..0, (U'' x * V x + U x * V'' x) * E x) +
            ∫ x in (0 : ℝ)..Real.pi, (U'' x * V x + U x * V'' x) * E x) := by
      linear_combination -hiL + hiR
    have hLHS : (-(k : ℂ) ^ 2) * ((2 * (Real.pi : ℂ))⁻¹ *
            (-((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ x in (-Real.pi)..0, U x * V x * E x) +
              (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Real.pi, U x * V x * E x)) =
        (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ((2 * (Real.pi : ℂ))⁻¹ *
            ((-(k : ℂ) ^ 2) * (-(∫ x in (-Real.pi)..0, U x * V x * E x) +
              ∫ x in (0 : ℝ)..Real.pi, U x * V x * E x))) := by
      ring
    rw [hLHS, hcomb]; ring
  have huv := congrArg
    (fun B : AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev s 0 →L[ℂ] ℂ ↦ B u v) heq
  simpa only [B₁, B₂, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    analyticCoeffCLM_apply, smul_eq_mul] using huv

private def oddStepRawConst (s : ℝ) : ℝ :=
  if h0 : 1 / 2 < s ∧ s ≤ 1 then max 1 ‖oddStepBaseBilin h0.1‖
  else if h1 : 1 < s ∧ s ≤ 2 then max 1 ‖oddStepD1Bilin h1.1 h1.2‖
  else if h2 : 2 < s ∧ s < 5 / 2 then max 1 ‖oddStepD2Bilin h2.1 h2.2‖
  else 1

/-- Positive Sobolev bound constant `C₇(s)` for `oddStepBilin` and `oddStepSq` across
`1 / 2 < s < 5 / 2` (Lemma 3.6 `\label{A.3}`). -/
def oddStepSqConst (s : ℝ) : ℝ :=
  max 1 (oddStepRawConst s)

private theorem oddStepSqConst_eq (s : ℝ) :
    oddStepSqConst s = max 1 (oddStepRawConst s) := by
  rfl

theorem oddStepSqConst_pos (s : ℝ) : 0 < oddStepSqConst s :=
  zero_lt_one.trans_le (le_max_left 1 _)

private theorem oddStepCoeff_memℓp_and_bound {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u v : AnalyticCircleSobolev s 0) :
    Memℓp (fun k ↦ analyticWeight s 0 k • (oddStepBaseBilin hs1 u v).coeff k) 2 ∧
      ∀ w : AnalyticCircleSobolev s 0, w.coeff = (oddStepBaseBilin hs1 u v).coeff →
        ‖w‖ ≤ oddStepSqConst s * ‖u‖ * ‖v‖ := by
  by_cases hle1 : s ≤ 1
  · have hwt : ∀ k : ℤ,
        analyticWeight s 0 k * ‖(oddStepBaseBilin hs1 u v).coeff k‖ ≤
          1 * (analyticWeight (min s 1) 0 k * ‖(oddStepBaseBilin hs1 u v).coeff k‖) := fun k ↦ by
      conv_rhs => rw [one_mul]; arg 1; rw [min_eq_left hle1]
    refine ⟨AnalyticCircleSobolev.memℓp_of_forall_le hwt, fun w hw ↦ ?_⟩
    have hnw : ‖w‖ ≤ 1 * ‖oddStepBaseBilin hs1 u v‖ :=
      AnalyticCircleSobolev.norm_le_of_forall_le fun k ↦ by rw [hw]; exact hwt k
    have hc : ‖oddStepBaseBilin hs1‖ ≤ oddStepSqConst s := by
      rw [oddStepSqConst_eq]; dsimp only [oddStepRawConst]
      rw [dite_eq_left ⟨hs1, hle1⟩]
      exact (le_max_right 1 _).trans (le_max_right 1 _)
    exact (hnw.trans (by rw [one_mul]; exact (oddStepBaseBilin hs1).le_opNorm₂ u v)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg u)) (norm_nonneg v))
  · have hgt1 : 1 < s := not_le.1 hle1
    by_cases hle2 : s ≤ 2
    · have hwt : ∀ k : ℤ,
          analyticWeight s 0 k * ‖(oddStepBaseBilin hs1 u v).coeff k‖ ≤
            1 * (analyticWeight (s - 1) 0 k * ‖(oddStepD1Bilin hgt1 hle2 u v).coeff k‖) :=
        fun k ↦ by
          rw [one_mul]
          rcases eq_or_ne k 0 with rfl | hk
          · rw [coeff_zero_oddStepBaseBilin, norm_zero, mul_zero]
            exact mul_nonneg (analyticWeight_nonneg _ _ _) (norm_nonneg _)
          · have hibp := congrArg norm (ibp_oddStepD1 hgt1 hle2 u v k)
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast] at hibp
            rw [analyticWeight_def, analyticWeight_def, zero_mul, Real.exp_zero, mul_one, mul_one,
              ← hibp, ← modeBracket_eq_abs hk, ← mul_assoc,
              ← Real.rpow_add_one (modeBracket_pos k).ne', sub_add_cancel]
      refine ⟨AnalyticCircleSobolev.memℓp_of_forall_le hwt, fun w hw ↦ ?_⟩
      have hnw : ‖w‖ ≤ 1 * ‖oddStepD1Bilin hgt1 hle2 u v‖ :=
        AnalyticCircleSobolev.norm_le_of_forall_le fun k ↦ by rw [hw]; exact hwt k
      have hc : ‖oddStepD1Bilin hgt1 hle2‖ ≤ oddStepSqConst s := by
        rw [oddStepSqConst_eq]; dsimp only [oddStepRawConst]
        rw [dite_eq_right (fun h ↦ hle1 h.2), dite_eq_left ⟨hgt1, hle2⟩]
        exact (le_max_right 1 _).trans (le_max_right 1 _)
      exact (hnw.trans (by rw [one_mul]; exact (oddStepD1Bilin hgt1 hle2).le_opNorm₂ u v)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg u))
          (norm_nonneg v))
    · have hgt2 : 2 < s := not_le.1 hle2
      have hwt : ∀ k : ℤ,
          analyticWeight s 0 k * ‖(oddStepBaseBilin hs1 u v).coeff k‖ ≤
            1 * (analyticWeight (s - 2) 0 k * ‖(oddStepD2Bilin hgt2 hs2 u v).coeff k‖) :=
        fun k ↦ by
          rw [one_mul]
          rcases eq_or_ne k 0 with rfl | hk
          · rw [coeff_zero_oddStepBaseBilin, norm_zero, mul_zero]
            exact mul_nonneg (analyticWeight_nonneg _ _ _) (norm_nonneg _)
          · have hibp := congrArg norm (ibp_oddStepD2 hgt2 hs2 u v k)
            rw [norm_mul, norm_neg, norm_pow, Complex.norm_intCast] at hibp
            rw [analyticWeight_def, analyticWeight_def, zero_mul, Real.exp_zero, mul_one, mul_one,
              ← hibp, ← modeBracket_eq_abs hk, ← mul_assoc]
            have hpow : modeBracket k ^ (s - 2) * modeBracket k ^ 2 = modeBracket k ^ s := by
              rw [← Real.rpow_natCast, ← Real.rpow_add (modeBracket_pos k)]
              congr 1; push_cast; ring
            rw [hpow]
      refine ⟨AnalyticCircleSobolev.memℓp_of_forall_le hwt, fun w hw ↦ ?_⟩
      have hnw : ‖w‖ ≤ 1 * ‖oddStepD2Bilin hgt2 hs2 u v‖ :=
        AnalyticCircleSobolev.norm_le_of_forall_le fun k ↦ by rw [hw]; exact hwt k
      have hc : ‖oddStepD2Bilin hgt2 hs2‖ ≤ oddStepSqConst s := by
        rw [oddStepSqConst_eq]; dsimp only [oddStepRawConst]
        rw [dite_eq_right (fun h ↦ hle1 h.2), dite_eq_right (fun h ↦ hle2 h.2),
          dite_eq_left ⟨hgt2, hs2⟩]
        exact (le_max_right 1 _).trans (le_max_right 1 _)
      exact (hnw.trans (by rw [one_mul]; exact (oddStepD2Bilin hgt2 hs2).le_opNorm₂ u v)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg u))
          (norm_nonneg v))

private def oddStepBilinAux {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u v : AnalyticCircleSobolev s 0) : AnalyticCircleSobolev s 0 where
  coeff := (oddStepBaseBilin hs1 u v).coeff
  memℓp := (oddStepCoeff_memℓp_and_bound hs1 hs2 u v).1

/-- Continuous symmetric `ℂ`-bilinear operator `(u, v) ↦ circleSign · (oddProj u) · (oddProj v)`
on `AnalyticCircleSobolev s 0` (paper-normalized) for `1 / 2 < s < 5 / 2`. -/
def oddStepBilin {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2) :
    AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev s 0 →L[ℂ] AnalyticCircleSobolev s 0 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (oddStepBilinAux hs1 hs2)
      (fun _ _ _ ↦ by ext k; simp [oddStepBilinAux])
      (fun _ _ _ ↦ by ext k; simp [oddStepBilinAux])
      (fun _ _ _ ↦ by ext k; simp [oddStepBilinAux])
      (fun _ _ _ ↦ by ext k; simp [oddStepBilinAux]))
    (oddStepSqConst s) fun u v ↦ (oddStepCoeff_memℓp_and_bound hs1 hs2 u v).2 _ rfl

theorem oddStepBilin_symm {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u v : AnalyticCircleSobolev s 0) :
    oddStepBilin hs1 hs2 u v = oddStepBilin hs1 hs2 v u := by
  ext k
  change (oddStepBaseBilin hs1 u v).coeff k = (oddStepBaseBilin hs1 v u).coeff k
  dsimp only [oddStepBaseBilin]
  simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply,
    AnalyticCircleSobolev.coeff_smul, AnalyticCircleSobolev.coeff_add, Pi.smul_apply, Pi.add_apply]
  congr 1; exact add_comm _ _

theorem isOddAnalytic_oddStepBilin {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u v : AnalyticCircleSobolev s 0) :
    IsOddAnalytic (oddStepBilin hs1 hs2 u v) := by
  have h := (isOddAnalytic_def (oddStepBaseBilin hs1 u v)).1
    (isOddAnalytic_oddStepBaseBilin hs1 u v)
  rw [isOddAnalytic_def]
  intro k
  exact h k

theorem evalAnalytic_oddStepBilin {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u v : AnalyticCircleSobolev s 0) (x : ℝ) :
    evalAnalytic hs1 le_rfl (oddStepBilin hs1 hs2 u v) x =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * circleSign x *
        evalAnalytic hs1 le_rfl (oddProj u) x * evalAnalytic hs1 le_rfl (oddProj v) x := by
  have hinc : AnalyticCircleSobolev.inclusion (min_le_left s 1) le_rfl (oddStepBilin hs1 hs2 u v) =
      oddStepBaseBilin hs1 u v := by ext k; rw [AnalyticCircleSobolev.coeff_inclusion]; rfl
  rw [← evalAnalytic_inclusion (lt_min hs1 (by norm_num)) (min_le_left s 1) le_rfl le_rfl,
    hinc, evalAnalytic_oddStepBaseBilin]

theorem evalPaper_oddStepBilin {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u v : AnalyticCircleSobolev s 0) (x : ℝ) :
    evalPaper hs1 le_rfl (oddStepBilin hs1 hs2 u v) x =
      circleSign x * evalPaper hs1 le_rfl (oddProj u) x * evalPaper hs1 le_rfl (oddProj v) x := by
  rw [evalPaper_def, evalAnalytic_oddStepBilin, evalPaper_def, evalPaper_def]; ring

theorem norm_oddStepBilin_le {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u v : AnalyticCircleSobolev s 0) :
    ‖oddStepBilin hs1 hs2 u v‖ ≤ oddStepSqConst s * ‖u‖ * ‖v‖ :=
  (oddStepCoeff_memℓp_and_bound hs1 hs2 u v).2 _ rfl

/-- Continuous quadratic operator `T^c_1(u) = circleSign · (oddProj u)²` on
`AnalyticCircleSobolev s 0` for `1 / 2 < s < 5 / 2` (Lemma 3.6 `\label{A.3}`). -/
def oddStepSq {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u : AnalyticCircleSobolev s 0) : AnalyticCircleSobolev s 0 :=
  oddStepBilin hs1 hs2 u u

theorem oddStepSq_def {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u : AnalyticCircleSobolev s 0) :
    oddStepSq hs1 hs2 u = oddStepBilin hs1 hs2 u u := by
  rfl

@[simp]
theorem oddStepSq_zero {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2) :
    oddStepSq hs1 hs2 0 = 0 := by
  simp [oddStepSq_def]

@[simp]
theorem oddStepSq_oddProj {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u : AnalyticCircleSobolev s 0) :
    oddStepSq hs1 hs2 (oddProj u) = oddStepSq hs1 hs2 u := by
  have := fact_two_pi_pos
  have heq : CircleSobolev.toContinuousMap (2 * Real.pi) hs1
      (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddStepSq hs1 hs2 (oddProj u))) =
      CircleSobolev.toContinuousMap (2 * Real.pi) hs1
        (AnalyticCircleSobolev.toCircleSobolev le_rfl (oddStepSq hs1 hs2 u)) := by
    ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [← evalAnalytic_def, ← evalAnalytic_def, oddStepSq_def, oddStepSq_def,
      evalAnalytic_oddStepBilin, evalAnalytic_oddStepBilin,
      oddProj_eq_self (isOddAnalytic_oddProj u)]
  have hcs := CircleSobolev.toContinuousMap_injective (2 * Real.pi) hs1 heq
  ext k
  simpa only [AnalyticCircleSobolev.coeff_toCircleSobolev] using
    congrArg (fun b : CircleSobolev s ℂ ↦ b.coeff k) hcs

/-- `oddStepSq u` lies in the odd Sobolev subspace `IsOddAnalytic` (Lemma 3.6 `\label{A.3}`). -/
theorem isOddAnalytic_oddStepSq {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u : AnalyticCircleSobolev s 0) :
    IsOddAnalytic (oddStepSq hs1 hs2 u) :=
  isOddAnalytic_oddStepBilin hs1 hs2 u u

/-- Exact pointwise evaluation formula
`evalPaper (oddStepSq u) x = circleSign x * (evalPaper (oddProj u) x)²`. -/
theorem evalPaper_oddStepSq {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u : AnalyticCircleSobolev s 0) (x : ℝ) :
    evalPaper hs1 le_rfl (oddStepSq hs1 hs2 u) x =
      circleSign x * (evalPaper hs1 le_rfl (oddProj u) x) ^ 2 := by
  rw [oddStepSq_def, evalPaper_oddStepBilin]; ring

theorem evalAnalytic_oddStepSq {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u : AnalyticCircleSobolev s 0) (x : ℝ) :
    evalAnalytic hs1 le_rfl (oddStepSq hs1 hs2 u) x =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * circleSign x *
        (evalAnalytic hs1 le_rfl (oddProj u) x) ^ 2 := by
  rw [oddStepSq_def, evalAnalytic_oddStepBilin]; ring

/-- Quadratic Sobolev norm bound `‖oddStepSq u‖_{s,0} ≤ oddStepSqConst s * ‖u‖_{s,0}²` across
the full range `1 / 2 < s < 5 / 2` (Lemma 3.6 `\label{A.3}`). -/
theorem norm_oddStepSq_le {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2)
    (u : AnalyticCircleSobolev s 0) :
    ‖oddStepSq hs1 hs2 u‖ ≤ oddStepSqConst s * ‖u‖ ^ 2 := by
  rw [oddStepSq_def, sq, ← mul_assoc]
  exact norm_oddStepBilin_le hs1 hs2 u u

/-- Compatibility of `oddStepSq` with `AnalyticCircleSobolev.inclusion` across
`1 / 2 < t ≤ s < 5 / 2`. -/
theorem inclusion_oddStepSq {t s : ℝ} (ht1 : 1 / 2 < t) (hts : t ≤ s) (hs2 : s < 5 / 2)
    (u : AnalyticCircleSobolev s 0) :
    AnalyticCircleSobolev.inclusion hts le_rfl (oddStepSq (ht1.trans_le hts) hs2 u) =
      oddStepSq ht1 (hts.trans_lt hs2) (AnalyticCircleSobolev.inclusion hts le_rfl u) := by
  have := fact_two_pi_pos
  have heq : CircleSobolev.toContinuousMap (2 * Real.pi) ht1
      (AnalyticCircleSobolev.toCircleSobolev le_rfl
        (AnalyticCircleSobolev.inclusion hts le_rfl (oddStepSq (ht1.trans_le hts) hs2 u))) =
      CircleSobolev.toContinuousMap (2 * Real.pi) ht1
        (AnalyticCircleSobolev.toCircleSobolev le_rfl
          (oddStepSq ht1 (hts.trans_lt hs2) (AnalyticCircleSobolev.inclusion hts le_rfl u))) := by
    ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [← evalAnalytic_def, ← evalAnalytic_def, evalAnalytic_inclusion, evalAnalytic_oddStepSq,
      evalAnalytic_oddStepSq]
    have ho : oddProj (AnalyticCircleSobolev.inclusion hts le_rfl u) =
        AnalyticCircleSobolev.inclusion hts le_rfl (oddProj u) := by ext k; simp
    rw [ho, evalAnalytic_inclusion]
  have hcs := CircleSobolev.toContinuousMap_injective (2 * Real.pi) ht1 heq
  ext k
  simpa only [AnalyticCircleSobolev.coeff_toCircleSobolev] using
    congrArg (fun b : CircleSobolev t ℂ ↦ b.coeff k) hcs

/-- Complex `C^∞` smoothness of `oddStepSq` on `AnalyticCircleSobolev s 0` (`1 / 2 < s < 5 / 2`). -/
theorem contDiff_complex_oddStepSq {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2) :
    ContDiff ℂ ⊤ (oddStepSq hs1 hs2) :=
  (oddStepBilin hs1 hs2).contDiff.clm_apply contDiff_id

/-- Real `C^∞` smoothness (`ContDiff ℝ ⊤`) of `oddStepSq` on `AnalyticCircleSobolev s 0`
(Lemma 3.6 `\label{A.3}`). -/
theorem contDiff_oddStepSq {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 5 / 2) :
    ContDiff ℝ ⊤ (oddStepSq hs1 hs2) :=
  (contDiff_complex_oddStepSq hs1 hs2).restrict_scalars ℝ

/-! ### Section 2: Equations `(2.19)`–`(2.20)` — Exact `k⁻³` Decay & Sharpness at `s = 5/2` -/

/-- Real trigonometric Fourier coefficient of the odd-extended profile
`x ↦ circleSign x * sin(x)²` from `(2.19)`–`(2.20)` (`\label{ne.1}`–`\label{ne.2}`). -/
def oddSinSqTrigCoeff (k : ℤ) : ℝ :=
  ∫ x in (-Real.pi)..Real.pi, circleSign x * Real.sin x ^ 2 * realTrigBasis k x

theorem oddSinSqTrigCoeff_def (k : ℤ) :
    oddSinSqTrigCoeff k =
      ∫ x in (-Real.pi)..Real.pi, circleSign x * Real.sin x ^ 2 * realTrigBasis k x := by
  rfl

private theorem oddSinSqTrigCoeff_split (k : ℤ) :
    oddSinSqTrigCoeff k =
      -(∫ x in (-Real.pi)..0, Real.sin x ^ 2 * realTrigBasis k x) +
        ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2 * realTrigBasis k x := by
  have hcont_tb : Continuous (realTrigBasis k) := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · rw [show realTrigBasis k = fun x ↦ Real.cos ((-k) * x) / Real.sqrt Real.pi from
        funext (realTrigBasis_of_neg hk)]; fun_prop
    · rw [show realTrigBasis 0 = fun _ ↦ 1 / Real.sqrt (2 * Real.pi) from
        funext realTrigBasis_zero]; fun_prop
    · rw [show realTrigBasis k = fun x ↦ Real.sin (k * x) / Real.sqrt Real.pi from
        funext (realTrigBasis_of_pos hk)]; fun_prop
  have hc := congrArg Complex.re (integral_circleSign_mul_eq_sub
    (fun x ↦ ((Real.sin x ^ 2 * realTrigBasis k x : ℝ) : ℂ)) (by fun_prop))
  have hre : ∀ (a b : ℝ) (g : ℝ → ℝ),
      (∫ x in a..b, (g x : ℂ)).re = ∫ x in a..b, g x := fun a b g ↦ by
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  simp only [← Complex.ofReal_mul, ← mul_assoc, Complex.add_re, Complex.neg_re, hre] at hc
  rw [oddSinSqTrigCoeff_def]
  exact hc

/-- Cosine modes `k ≤ 0` of `x ↦ circleSign x * sin(x)²` vanish by oddness. -/
theorem oddSinSqTrigCoeff_of_nonpos {k : ℤ} (hk : k ≤ 0) : oddSinSqTrigCoeff k = 0 := by
  rw [oddSinSqTrigCoeff_split]
  have heven : ∀ x : ℝ,
      Real.sin (-x) ^ 2 * realTrigBasis k (-x) = Real.sin x ^ 2 * realTrigBasis k x := fun x ↦ by
    rw [Real.sin_neg, even_two.neg_pow]
    rcases hk.lt_or_eq with hlt | rfl
    · rw [realTrigBasis_of_neg hlt, realTrigBasis_of_neg hlt, mul_neg, Real.cos_neg]
    · rw [realTrigBasis_zero, realTrigBasis_zero]
  have h := intervalIntegral.integral_comp_neg
    (f := fun x ↦ Real.sin x ^ 2 * realTrigBasis k x) (a := 0) (b := Real.pi)
  simp only [neg_zero, heven] at h
  rw [← h, neg_add_cancel]

/-- For positive sine modes `0 < k`, `oddSinSqTrigCoeff k` reduces to
`(2 / √π) ∫₀^π sin(x)² sin(k x) dx`. -/
theorem oddSinSqTrigCoeff_eq_integral_Ioo {k : ℤ} (hk : 0 < k) :
    oddSinSqTrigCoeff k =
      (2 / Real.sqrt Real.pi) * ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2 * Real.sin (k * x) := by
  rw [oddSinSqTrigCoeff_split]
  have hodd : ∀ x : ℝ,
      Real.sin (-x) ^ 2 * realTrigBasis k (-x) = -(Real.sin x ^ 2 * realTrigBasis k x) :=
    fun x ↦ by
      rw [Real.sin_neg, even_two.neg_pow, realTrigBasis_of_pos hk, realTrigBasis_of_pos hk,
        mul_neg, Real.sin_neg]; ring
  have h := intervalIntegral.integral_comp_neg
    (f := fun x ↦ Real.sin x ^ 2 * realTrigBasis k x) (a := 0) (b := Real.pi)
  simp only [neg_zero, hodd, intervalIntegral.integral_neg] at h
  rw [← h, neg_neg, ← two_mul]
  have hpt : (fun x : ℝ ↦ Real.sin x ^ 2 * realTrigBasis k x) =
      fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * (Real.sin x ^ 2 * Real.sin (k * x)) := by
    ext x; rw [realTrigBasis_of_pos hk]; ring
  rw [hpt, intervalIntegral.integral_const_mul]; ring

private theorem integral_sin_int_mul_zero_pi (m : ℤ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * x)) =
      if m = 0 then 0 else (1 - (-1 : ℝ) ^ m.natAbs) / m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [ite_eq_right hm]
    have hmc : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    let F : ℝ → ℝ := fun x ↦ -Real.cos ((m : ℝ) * x) / m
    have hF : ∀ x : ℝ, HasDerivAt F (Real.sin ((m : ℝ) * x)) x := fun x ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (m : ℝ) * y) (m : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (m : ℝ)
      exact (h1.cos.neg.div_const (m : ℝ)).congr_deriv (by field_simp [hmc])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      ((show Continuous fun x : ℝ ↦ Real.sin ((m : ℝ) * x) by fun_prop).intervalIntegrable 0
        Real.pi)
    rw [hftc]; dsimp [F]
    have hcos_pi : Real.cos ((m : ℝ) * Real.pi) = (-1 : ℝ) ^ m.natAbs := by
      rw [Real.cos_int_mul_pi]
      rcases Int.natAbs_eq m with h | h
      · conv_lhs => rw [h]
        exact zpow_natCast (-1 : ℝ) m.natAbs
      · conv_lhs => rw [h]
        rw [zpow_neg, zpow_natCast]
        rcases Nat.even_or_odd m.natAbs with hev | hodd
        · rw [hev.neg_one_pow, inv_one]
        · rw [hodd.neg_one_pow]; norm_num
    rw [mul_zero, Real.cos_zero, hcos_pi]; ring

private theorem sin_sq_mul_sin_eq (r x : ℝ) :
    Real.sin x ^ 2 * Real.sin (r * x) =
      (2 * Real.sin (r * x) - Real.sin ((r + 2) * x) - Real.sin ((r - 2) * x)) / 4 := by
  have h1 : Real.sin ((r + 2) * x) =
      Real.sin (r * x) * Real.cos (2 * x) + Real.cos (r * x) * Real.sin (2 * x) := by
    rw [add_mul, Real.sin_add]
  have h2 : Real.sin ((r - 2) * x) =
      Real.sin (r * x) * Real.cos (2 * x) - Real.cos (r * x) * Real.sin (2 * x) := by
    rw [sub_mul, Real.sin_sub]
  have h3 : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  rw [h1, h2, h3]; ring

/-- Even modes of `x ↦ circleSign x * sin(x)²` vanish identically. -/
theorem oddSinSqTrigCoeff_of_even {k : ℤ} (hk : Even k) : oddSinSqTrigCoeff k = 0 := by
  rcases le_or_gt k 0 with hle | hpos
  · exact oddSinSqTrigCoeff_of_nonpos hle
  · rw [oddSinSqTrigCoeff_eq_integral_Ioo hpos]
    have hpt : (fun x : ℝ ↦ Real.sin x ^ 2 * Real.sin (k * x)) =
        fun x : ℝ ↦ (2 * Real.sin (k * x) - Real.sin (((k + 2 : ℤ) : ℝ) * x) -
          Real.sin (((k - 2 : ℤ) : ℝ) * x)) / 4 := by
      ext x; push_cast; exact sin_sq_mul_sin_eq k x
    have hi_int : ∀ m : ℤ,
        IntervalIntegrable (fun x : ℝ ↦ Real.sin ((m : ℝ) * x)) volume 0 Real.pi :=
      fun m ↦ (show Continuous fun x : ℝ ↦ Real.sin ((m : ℝ) * x) by fun_prop).intervalIntegrable
        0 Real.pi
    have hev_zero : ∀ m : ℤ, Even m → (∫ x in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * x)) = 0 :=
      fun m hm ↦ by
        rw [integral_sin_int_mul_zero_pi]
        rcases eq_or_ne m 0 with rfl | hne
        · rw [ite_eq_left rfl]
        · rw [ite_eq_right hne, (Int.natAbs_even.2 hm).neg_one_pow, sub_self, zero_div]
    rw [hpt, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (((hi_int k).const_mul 2).sub (hi_int (k + 2)))
        (hi_int (k - 2)),
      intervalIntegral.integral_sub ((hi_int k).const_mul 2) (hi_int (k + 2)),
      intervalIntegral.integral_const_mul,
      hev_zero k hk, hev_zero (k + 2) (hk.add even_two), hev_zero (k - 2) (hk.sub even_two)]
    ring

/-- Exact formula `(2.20)` (`\label{ne.2}`): for every positive odd frequency `k`,
`oddSinSqTrigCoeff k = -8 / (√π * k * (k² - 4))`. -/
theorem oddSinSqTrigCoeff_of_odd_pos {k : ℤ} (hkpos : 0 < k) (hkodd : Odd k) :
    oddSinSqTrigCoeff k = -8 / (Real.sqrt Real.pi * (k : ℝ) * ((k : ℝ) ^ 2 - 4)) := by
  rw [oddSinSqTrigCoeff_eq_integral_Ioo hkpos]
  have hpt : (fun x : ℝ ↦ Real.sin x ^ 2 * Real.sin (k * x)) =
      fun x : ℝ ↦ (2 * Real.sin (k * x) - Real.sin (((k + 2 : ℤ) : ℝ) * x) -
        Real.sin (((k - 2 : ℤ) : ℝ) * x)) / 4 := by
    ext x; push_cast; exact sin_sq_mul_sin_eq k x
  have hi_int : ∀ m : ℤ,
      IntervalIntegrable (fun x : ℝ ↦ Real.sin ((m : ℝ) * x)) volume 0 Real.pi :=
    fun m ↦ (show Continuous fun x : ℝ ↦ Real.sin ((m : ℝ) * x) by fun_prop).intervalIntegrable
      0 Real.pi
  have hodd_val : ∀ m : ℤ, Odd m → (∫ x in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * x)) = 2 / m :=
    fun m hm ↦ by
      have hne : m ≠ 0 := by rintro rfl; exact Int.not_even_iff_odd.2 hm Even.zero
      rw [integral_sin_int_mul_zero_pi, ite_eq_right hne, (Int.natAbs_odd.2 hm).neg_one_pow]; ring
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
  have hkp2_ne : (k : ℝ) + 2 ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hkpos
    linarith
  have hkm2_ne : (k : ℝ) - 2 ≠ 0 := by
    intro h
    have hkeq : k = 2 := by
      have : (k : ℝ) = (2 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    subst hkeq; exact (Int.not_even_iff_odd.2 hkodd) even_two
  have hsq_ne : (k : ℝ) ^ 2 - 4 ≠ 0 := by
    rw [show (k : ℝ) ^ 2 - 4 = ((k : ℝ) + 2) * ((k : ℝ) - 2) by ring]
    exact mul_ne_zero hkp2_ne hkm2_ne
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [hpt, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (((hi_int k).const_mul 2).sub (hi_int (k + 2))) (hi_int (k - 2)),
    intervalIntegral.integral_sub ((hi_int k).const_mul 2) (hi_int (k + 2)),
    intervalIntegral.integral_const_mul,
    hodd_val k hkodd, hodd_val (k + 2) (hkodd.add_even even_two),
    hodd_val (k - 2) (hkodd.sub_even even_two)]
  push_cast; field_simp [hk_ne, hkp2_ne, hkm2_ne, hsq_ne, hpi_ne]; ring

/-- Fundamental mode `k = 1` value `oddSinSqTrigCoeff 1 = 8 / (3 √π)`. -/
theorem oddSinSqTrigCoeff_one : oddSinSqTrigCoeff 1 = 8 / (3 * Real.sqrt Real.pi) := by
  rw [oddSinSqTrigCoeff_of_odd_pos zero_lt_one odd_one]; norm_num; ring

/-- Exact `k⁻³` lower bound `(8 / √π) / k³ ≤ |oddSinSqTrigCoeff k|` for all odd `k ≥ 3`
(`(2.20)` `\label{ne.2}`). -/
theorem le_abs_oddSinSqTrigCoeff_of_odd {k : ℤ} (hkodd : Odd k) (hk3 : 3 ≤ k) :
    (8 / Real.sqrt Real.pi) / (k : ℝ) ^ 3 ≤ |oddSinSqTrigCoeff k| := by
  have hkpos : 0 < k := by omega
  have hkr3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk_pos : (0 : ℝ) < k := by linarith
  have hsq_pos : 0 < (k : ℝ) ^ 2 - 4 := by nlinarith
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [oddSinSqTrigCoeff_of_odd_pos hkpos hkodd, neg_div, abs_neg,
    abs_of_pos (div_pos (by norm_num) (mul_pos (mul_pos hpi_pos hk_pos) hsq_pos)), div_div]
  refine div_le_div_of_nonneg_left (by norm_num) (mul_pos (mul_pos hpi_pos hk_pos) hsq_pos) ?_
  nlinarith

/-- Exact `k⁻³` upper bound `|oddSinSqTrigCoeff k| ≤ (72 / (5 √π)) / k³` for all odd `k ≥ 3`
(`(2.20)` `\label{ne.2}`). -/
theorem abs_oddSinSqTrigCoeff_le_of_odd {k : ℤ} (hkodd : Odd k) (hk3 : 3 ≤ k) :
    |oddSinSqTrigCoeff k| ≤ (72 / (5 * Real.sqrt Real.pi)) / (k : ℝ) ^ 3 := by
  have hkpos : 0 < k := by omega
  have hkr3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk_pos : (0 : ℝ) < k := by linarith
  have hsq_pos : 0 < (k : ℝ) ^ 2 - 4 := by nlinarith
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [oddSinSqTrigCoeff_of_odd_pos hkpos hkodd, neg_div, abs_neg,
    abs_of_pos (div_pos (by norm_num) (mul_pos (mul_pos hpi_pos hk_pos) hsq_pos)), div_div,
    div_le_div_iff₀ (mul_pos (mul_pos hpi_pos hk_pos) hsq_pos) (by positivity)]
  have h59 : 5 * (k : ℝ) ^ 2 ≤ 9 * ((k : ℝ) ^ 2 - 4) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left h59 (mul_pos hpi_pos hk_pos).le
  nlinarith

/-- Benchmark initial profile `φ⁰(x) = i sin x` from `(2.19)` (`\label{ne.1}`). -/
def phiZeroDatum (s : ℝ) : AnalyticCircleSobolev s 0 :=
  (Complex.I * Real.sqrt Real.pi : ℂ) • trigToExpCoeff (AnalyticCircleSobolev.single 1 1)

theorem phiZeroDatum_def (s : ℝ) :
    phiZeroDatum s =
      (Complex.I * Real.sqrt Real.pi : ℂ) • trigToExpCoeff (AnalyticCircleSobolev.single 1 1) := by
  rfl

theorem isOddAnalytic_phiZeroDatum (s : ℝ) : IsOddAnalytic (phiZeroDatum s) := by
  have hbase : IsOddAnalytic
      (trigToExpCoeff (AnalyticCircleSobolev.single (s := s) (σ := 0) 1 1)) := by
    rw [isOddAnalytic_trigToExpCoeff_iff]
    intro k hk; rw [AnalyticCircleSobolev.coeff_single, Pi.single_eq_of_ne (by omega)]
  rw [isOddAnalytic_def] at hbase ⊢
  intro k
  simp only [phiZeroDatum_def, AnalyticCircleSobolev.coeff_smul, Pi.smul_apply, hbase k, smul_neg]

/-- Pointwise evaluation `evalPaper (phiZeroDatum s) x = i sin x` (`(2.19)` `\label{ne.1}`). -/
theorem evalPaper_phiZeroDatum {s : ℝ} (hs1 : 1 / 2 < s) (x : ℝ) :
    evalPaper hs1 le_rfl (phiZeroDatum s) x = Complex.I * Real.sin x := by
  rw [phiZeroDatum_def, evalPaper_smul, evalPaper_def, evalAnalytic_trigToExpCoeff,
    tsum_eq_single 1 (fun k hk ↦ by simp [hk]),
    AnalyticCircleSobolev.coeff_single, Pi.single_eq_same, one_mul,
    realTrigBasis_of_pos zero_lt_one]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  push_cast; simp only [one_mul]; field_simp [hpi]

/-- Trigonometric Fourier coefficients of `oddStepSq (phiZeroDatum s)` equal
`-oddSinSqTrigCoeff k` (`(2.20)` `\label{ne.2}`). -/
theorem coeff_trigToExpCoeff_symm_oddStepSq_phiZeroDatum {s : ℝ} (hs1 : 1 / 2 < s)
    (hs2 : s < 5 / 2) (k : ℤ) :
    (trigToExpCoeff.symm (oddStepSq hs1 hs2 (phiZeroDatum s))).coeff k =
      -(oddSinSqTrigCoeff k : ℂ) := by
  rw [coeff_trigToExpCoeff_symm_eq_integral hs1, oddSinSqTrigCoeff_def]
  have hpt : (fun x : ℝ ↦
        evalPaper hs1 le_rfl (oddStepSq hs1 hs2 (phiZeroDatum s)) x * (realTrigBasis k x : ℂ)) =
      fun x : ℝ ↦ -((circleSign x * Real.sin x ^ 2 * realTrigBasis k x : ℝ) : ℂ) := by
    ext x
    rw [evalPaper_oddStepSq, oddProj_eq_self (isOddAnalytic_phiZeroDatum s),
      evalPaper_phiZeroDatum]
    push_cast; ring_nf; simp [Complex.I_sq]
  rw [hpt, intervalIntegral.integral_neg, intervalIntegral.integral_ofReal]

/-- Sharpness of the Sobolev threshold `s < 5 / 2` in Lemma 3.6 and Theorem 2.1: for every
`s ≥ 5 / 2`, the weighted `H^{s,0}` series of `oddSinSqTrigCoeff` diverges. -/
theorem not_summable_oddSinSqTrigCoeff_of_five_halves_le {s : ℝ} (hs : 5 / 2 ≤ s) :
    ¬ Summable (fun k : ℕ ↦
        ((2 * k + 3 : ℕ) : ℝ) ^ (2 * s) * |oddSinSqTrigCoeff (2 * (k : ℤ) + 3)| ^ 2) ∧
      ¬ Memℓp (fun k : ℤ ↦ analyticWeight s 0 k • (oddSinSqTrigCoeff k : ℂ)) 2 := by
  have hnot_odd : ¬ Summable (fun k : ℕ ↦
      ((2 * k + 3 : ℕ) : ℝ) ^ (2 * s) * |oddSinSqTrigCoeff (2 * (k : ℤ) + 3)| ^ 2) := by
    intro hsum
    have hdiv_base : ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := fun h1 ↦
      Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 h1)
    refine hdiv_base (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hsum.mul_left (3 * Real.pi / 64)))
    set m : ℕ := 2 * k + 3
    have hm_int : (2 * (k : ℤ) + 3) = (m : ℤ) := rfl
    have hmr_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      exact_mod_cast hm1
    have hmr_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hlow := le_abs_oddSinSqTrigCoeff_of_odd (k := (m : ℤ))
      ⟨k + 1, by dsimp [m]; omega⟩ (by dsimp [m]; omega)
    rw [Int.cast_natCast] at hlow
    have hlow_sq : (64 / Real.pi) / (m : ℝ) ^ 6 ≤ |oddSinSqTrigCoeff (m : ℤ)| ^ 2 := by
      calc (64 / Real.pi) / (m : ℝ) ^ 6
          = ((8 / Real.sqrt Real.pi) / (m : ℝ) ^ 3) ^ 2 := by
            rw [div_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]; ring
        _ ≤ |oddSinSqTrigCoeff (m : ℤ)| ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
    have hpow5 : (m : ℝ) ^ 5 ≤ (m : ℝ) ^ (2 * s) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hmr_ge1 (by push_cast; linarith)
    have hterm : (64 / Real.pi) * (m : ℝ)⁻¹ ≤
        (m : ℝ) ^ (2 * s) * |oddSinSqTrigCoeff (m : ℤ)| ^ 2 := by
      calc (64 / Real.pi) * (m : ℝ)⁻¹
          = (m : ℝ) ^ 5 * ((64 / Real.pi) / (m : ℝ) ^ 6) := by field_simp [hmr_pos.ne']
        _ ≤ (m : ℝ) ^ (2 * s) * |oddSinSqTrigCoeff (m : ℤ)| ^ 2 :=
            mul_le_mul hpow5 hlow_sq (by positivity) (by positivity)
    have hm_le : (m : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by dsimp [m]; push_cast; linarith
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 3 * (m : ℝ)⁻¹ := by
      rw [show 3 * (m : ℝ)⁻¹ = ((m : ℝ) / 3)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (by linarith)
    rw [hm_int]
    calc ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 3 * (m : ℝ)⁻¹ := hinv
      _ = (3 * Real.pi / 64) * ((64 / Real.pi) * (m : ℝ)⁻¹) := by field_simp [Real.pi_pos.ne']
      _ ≤ (3 * Real.pi / 64) * ((m : ℝ) ^ (2 * s) * |oddSinSqTrigCoeff (m : ℤ)| ^ 2) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
  refine ⟨hnot_odd, fun hmem ↦ hnot_odd ?_⟩
  have hsumZ := (AnalyticCircleSobolev.memℓp_iff _).1 hmem
  have hcomp : Summable (fun k : ℕ ↦
      (analyticWeight s 0 (2 * (k : ℤ) + 3) * ‖(oddSinSqTrigCoeff (2 * (k : ℤ) + 3) : ℂ)‖) ^ 2) :=
    hsumZ.comp_injective (fun a b (hab : 2 * (a : ℤ) + 3 = 2 * (b : ℤ) + 3) ↦ by omega)
  refine hcomp.congr fun k ↦ ?_
  have hne : (2 * (k : ℤ) + 3) ≠ 0 := by omega
  have hpos : (0 : ℝ) < ((2 * (k : ℤ) + 3 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * (k : ℤ) + 3)
  rw [analyticWeight_def, zero_mul, Real.exp_zero, mul_one, modeBracket_eq_abs hne,
    abs_of_pos hpos, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    ← Real.rpow_natCast (((2 * (k : ℤ) + 3 : ℤ) : ℝ) ^ s), ← Real.rpow_mul hpos.le]
  have hcast : ((2 * (k : ℤ) + 3 : ℤ) : ℝ) = ((2 * k + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]; congr 2; push_cast; ring


end Papers.arxiv_0802_2211
