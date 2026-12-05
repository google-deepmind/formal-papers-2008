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

public import PaperLib.Analysis.PDE.SemiclassicalNLS.GlobalWellPosedness
public import Papers.arxiv_0802_2211.AnalyticNLSCore
public import Papers.arxiv_0802_2211.AnalyticNLSDuhamel
public import Papers.arxiv_0802_2211.GronwallDuhamel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Sobolev.Circle.Lp

/-!
# Periodic Cubic NLS Global Sobolev Regularity and Analytic Strip Persistence

This module formalizes two-sided global existence, uniqueness, oddness preservation, all-order
`H^r` Sobolev bounds (`σ' = 0`), and unconditional finite-time analytic strip persistence
(`0 < σ' < σ`) via Cauchy-Schwarz strip-halving and Duhamel step gluing for the 1D `2π`-periodic
cubic NLS modulation equation of `arXiv:0802.2211v1`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0802.2211».nlsSobolevBound`, `exists_twoSidedPeriodicNLS_sobolev`: global
  existence, uniqueness, oddness preservation, and explicit `H^r` (`r ≥ 1`) bounds on `[-T₀, T₀]`.
* `Papers.«arxiv-0802.2211».exists_twoSidedPeriodicNLS_analytic`: unconditional finite-time
  analytic strip persistence (`0 < σ' < σ`, uniform bound independent of initial datum `φ₀` on
  `‖φ₀‖ ≤ B₀`) on `[-T₀, T₀]`.

## Source correspondence & notes

* Equations `(2.13)`–`(2.14)`, Remark `2.2` (`\label{r.e}`), `(3.19)`, and `(4.1)`–`(4.7)` of
  `arXiv:0802.2211v1`. Note `(2.13)` and `(4.4)` omit the factor `1/2` in front of `∂_{xx} φ`
  required by `(4.1)` and `(2.15)`/`(4.3)` (`Errata.lean`). For Remark `2.2` (`\label{r.e}`),
  `0 ≤ σ' < σ` requires `0 < σ`; this module proves global `H^r` Sobolev well-posedness (`σ' = 0`)
  and unconditional finite-time analytic-strip persistence (`0 < σ' < σ`) on every `[-T₀, T₀]`
  without any small-coupling restriction on `γ`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal ContDiff

namespace Papers.arxiv_0802_2211

open TauCeti (CircleSobolev)

/-! ### Global existence, uniqueness, oddness, and all-order `H^r` bounds (`σ' = 0`) -/

private theorem integral_twoPi_norm_sq_toContinuousMap' {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      ‖@CircleSobolev.toContinuousMap s ℂ _ _ (2 * Real.pi) fact_two_pi_pos _ hs a
        (x : AddCircle (2 * Real.pi))‖ ^ 2 =
      (2 * Real.pi) * ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ s by linarith) a‖ ^ 2 := by
  have _ : Fact (0 < 2 * Real.pi) := fact_two_pi_pos
  have hc : ∫ x in (0 : ℝ)..(2 * Real.pi),
      starRingEnd ℂ
          (CircleSobolev.toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi))) *
        CircleSobolev.toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi)) =
      ((2 * Real.pi : ℝ) : ℂ) * @inner ℂ (CircleSobolev 0 ℂ) _
        (CircleSobolev.inclusion (by linarith) a) (CircleSobolev.inclusion (by linarith) a) := by
    have h1 := ((CircleSobolev.toLpₗᵢ (2 * Real.pi)).inner_map_map
      (CircleSobolev.inclusion (by linarith) a) (CircleSobolev.inclusion (by linarith) a)).symm
    rw [h1, CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * Real.pi) hs a,
      ContinuousMap.inner_toLp, AddCircle.integral_haarAddCircle]
    have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun z ↦
      CircleSobolev.toContinuousMap (2 * Real.pi) hs a z *
        starRingEnd ℂ (CircleSobolev.toContinuousMap (2 * Real.pi) hs a z))
    rw [zero_add] at hpre
    rw [← hpre, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast Real.two_pi_pos.ne'), one_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have h := congrArg Complex.re hc
  have hint : IntervalIntegrable (fun x : ℝ ↦
      starRingEnd ℂ
          (CircleSobolev.toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi))) *
        CircleSobolev.toContinuousMap (2 * Real.pi) hs a (x : AddCircle (2 * Real.pi)))
      volume 0 (2 * Real.pi) :=
    ((Complex.continuous_conj.comp ((ContinuousMap.continuous _).comp
      QuotientAddGroup.continuous_mk)).mul ((ContinuousMap.continuous _).comp
        QuotientAddGroup.continuous_mk)).intervalIntegrable _ _
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint,
    ← CircleSobolev.inner_toℓ2, inner_self_eq_norm_sq_to_K, CircleSobolev.norm_toℓ2] at h
  simpa only [Complex.reCLM_apply, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul, Complex.coe_algebraMap,
    ← Complex.ofReal_pow, Complex.ofReal_re] using h

private theorem norm_h1_sq_le_two_mul_l2_add_deriv' {R : ℝ} (hR1 : 1 ≤ R)
    (a : CircleSobolev R ℂ) :
    ‖CircleSobolev.inclusion hR1 a‖ ^ 2 ≤
      2 * (‖CircleSobolev.inclusion (by linarith : 0 ≤ R) a‖ ^ 2 +
        ‖@CircleSobolev.derivative 0 R ℂ _ _ (2 * Real.pi) fact_two_pi_pos
          (by linarith : 0 + 1 ≤ R) a‖ ^ 2) := by
  have _ : Fact (0 < 2 * Real.pi) := fact_two_pi_pos
  have hs1 := CircleSobolev.hasSum_sq_weight_mul_norm_coeff (CircleSobolev.inclusion hR1 a)
  have hs0 := CircleSobolev.hasSum_sq_weight_mul_norm_coeff
    (CircleSobolev.inclusion (by linarith : 0 ≤ R) a)
  have hsd := CircleSobolev.hasSum_sq_weight_mul_norm_coeff
    (CircleSobolev.derivative (2 * Real.pi) (by linarith : 0 + 1 ≤ R) a)
  rw [← hs1.tsum_eq, ← ((hs0.add hsd).mul_left 2).tsum_eq]
  refine hs1.summable.tsum_le_tsum (fun k ↦ ?_) ((hs0.add hsd).mul_left 2).summable
  have hfac : (2 * ↑Real.pi * Complex.I * (k : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (k : ℂ) := by
    push_cast; field_simp [show (2 * (Real.pi : ℂ)) ≠ 0 by exact_mod_cast Real.two_pi_pos.ne']
  simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative, smul_eq_mul, hfac,
    CircleSobolev.weight_zero_left, one_mul, CircleSobolev.weight_def 1, Real.rpow_one,
    norm_mul, Complex.norm_I, Complex.norm_intCast]
  nlinarith [sq_nonneg (‖a.coeff k‖ - |(k : ℝ)| * ‖a.coeff k‖)]

private theorem kinetic_le_of_conserved_unit_eps {ε lam M₀ K₀ P₀ : ℝ} (hε : |ε| = 1) (hP₀ : 0 ≤ P₀)
    {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi)) (hf : ContDiff ℝ 1 f)
    (hmass : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2 = M₀)
    (henergy : (ε ^ 2 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv f x‖ ^ 2) +
        (lam * ε / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 4) =
      (ε ^ 2 / 2) * K₀ + (lam * ε / 2) * P₀) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv f x‖ ^ 2 ≤
      2 * (K₀ + |lam| * P₀ + |lam| * M₀ ^ 2 / (2 * Real.pi)) +
        2 * (2 * |lam| * M₀ * Real.sqrt M₀) ^ 2 := by
  have hε2 : ε ^ 2 = 1 := by rw [← sq_abs, hε, one_pow]
  set Kt := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv f x‖ ^ 2
  set Pt := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 4
  have hKt : 0 ≤ Kt := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hPt : 0 ≤ Pt := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity
  have hL4 : Pt ≤ ((1 / (2 * Real.pi)) * M₀ + 2 * Real.sqrt M₀ * Real.sqrt Kt) * M₀ := by
    simpa only [hmass] using TauCeti.PDE.periodic_integral_norm_pow_four_le hper hf
  have h1 : (1 / 2) * Kt ≤ (1 / 2) * K₀ + (|lam| / 2) * P₀ + (|lam| / 2) * Pt := by
    rw [hε2] at henergy
    have hlam1 : (lam * ε / 2) * P₀ ≤ (|lam| / 2) * P₀ := by
      have h := le_abs_self ((lam * ε / 2) * P₀)
      rwa [show |lam * ε / 2 * P₀| = |lam| / 2 * P₀ by
        rw [abs_mul, abs_div, abs_mul, hε, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hP₀]] at h
    have hlam2 : -((lam * ε / 2) * Pt) ≤ (|lam| / 2) * Pt := by
      have h := neg_le_abs ((lam * ε / 2) * Pt)
      rwa [show |lam * ε / 2 * Pt| = |lam| / 2 * Pt by
        rw [abs_mul, abs_div, abs_mul, hε, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hPt]] at h
    linarith
  have h2 := h1.trans (show (1 / 2) * K₀ + (|lam| / 2) * P₀ + (|lam| / 2) * Pt ≤
      (1 / 2) * K₀ + (|lam| / 2) * P₀ +
        (|lam| / 2) * (((1 / (2 * Real.pi)) * M₀ + 2 * Real.sqrt M₀ * Real.sqrt Kt) * M₀) by gcongr)
  set C₁ := K₀ + |lam| * P₀ + |lam| * M₀ ^ 2 / (2 * Real.pi)
  set C₂ := 2 * |lam| * M₀ * Real.sqrt M₀
  have halg : (|lam| / 2) * (((1 / (2 * Real.pi)) * M₀ + 2 * Real.sqrt M₀ * Real.sqrt Kt) * M₀) =
      (|lam| * M₀ ^ 2 / (2 * Real.pi)) / 2 + (C₂ * Real.sqrt Kt) / 2 := by
    dsimp only [C₂]; ring
  have hquad : Kt ≤ C₁ + C₂ * Real.sqrt Kt := by dsimp only [C₁]; linarith
  nlinarith [sq_nonneg (C₂ - Real.sqrt Kt / 2), Real.sq_sqrt hKt]

/-- Explicit a priori `H^{r,0}` norm bound on `[-T₀, T₀]` for solutions of `IsTwoSidedPeriodicNLS`
with initial datum `φ₀ ∈ AnalyticCircleSobolev s σ` (`‖φ₀‖ ≤ B₀`), depending only on
`(r, s, σ, γ, T₀, B₀)`. -/
def nlsSobolevBound (r s σ γ T₀ B₀ : ℝ) : ℝ :=
  let R := max r 3
  let B_a := (2 : ℝ) ^ R * expToSobolevConst s R σ * max B₀ 0
  let lam := |γ| / (2 * Real.pi)
  let M_b := 2 * Real.pi * B_a ^ 2
  let P_b := 2 * Real.pi * (1 + 4 * Real.pi) * B_a ^ 4
  let K_max := 2 * (M_b + lam * P_b + lam * M_b ^ 2 / (2 * Real.pi)) +
    2 * (2 * lam * M_b * Real.sqrt M_b) ^ 2
  let M₁ := Real.sqrt ((M_b + K_max) / Real.pi)
  B_a * Real.exp (lam * TauCeti.PDE.tameConst R *
    (CircleSobolev.mulConst 1 + 2 * TauCeti.PDE.tameConst R) * M₁ ^ 2 * max T₀ 0)

theorem nlsSobolevBound_nonneg (r s σ γ T₀ B₀ : ℝ) : 0 ≤ nlsSobolevBound r s σ γ T₀ B₀ := by
  dsimp only [nlsSobolevBound]
  have hBa : 0 ≤ (2 : ℝ) ^ max r 3 * expToSobolevConst s (max r 3) σ * max B₀ 0 := by
    have := expToSobolevConst_pos s (max r 3) σ; positivity
  exact mul_nonneg hBa (Real.exp_pos _).le

theorem nlsSobolevBound_mono_norm (r s σ γ T₀ : ℝ) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    nlsSobolevBound r s σ γ T₀ B₁ ≤ nlsSobolevBound r s σ γ T₀ B₂ := by
  dsimp only [nlsSobolevBound]; set R := max r 3
  have hc := expToSobolevConst_pos s R σ
  have ht := TauCeti.PDE.tameConst_nonneg R
  have hm : 0 ≤ CircleSobolev.mulConst 1 := zero_le_one.trans CircleSobolev.one_le_mulConst
  have hmax : max B₁ 0 ≤ max B₂ 0 := max_le_max_right 0 hB
  gcongr

private theorem exists_analyticDuhamel_sobolev {r s σ sgn γ T₀ : ℝ}
    (hs : 1 / 2 < s) (hσ : 0 < σ) (hT₀ : 0 ≤ T₀) (hsgn : |sgn| = 1)
    (φ₀ : AnalyticCircleSobolev s σ) :
    let R := max r 3
    ∃ u : C(Set.Icc 0 T₀, AnalyticCircleSobolev R 0),
      u = analyticDuhamel (by linarith [le_max_right r 3]) le_rfl sgn γ T₀ hT₀
        (expToSobolevLift s R hσ φ₀) u ∧
      ∀ t : Set.Icc 0 T₀, ‖u t‖ ≤ nlsSobolevBound r s σ γ T₀ ‖φ₀‖ := by
  intro R
  have hR3 : 3 ≤ R := le_max_right r 3
  have hR : 1 / 2 < R := by linarith
  have hR1 : 1 / 2 < R - 1 := by linarith
  have _ : Fact (0 < 2 * Real.pi) := fact_two_pi_pos
  have _ : Fact (1 / 2 < R) := ⟨hR⟩
  let u₀ : AnalyticCircleSobolev R 0 := expToSobolevLift s R hσ φ₀
  let e := AnalyticCircleSobolev.analyticZeroEquivCircleSobolev (s := R)
  have he_apply (v : AnalyticCircleSobolev R 0) :
      e v = AnalyticCircleSobolev.toCircleSobolev le_rfl v :=
    congrArg (fun f : AnalyticCircleSobolev R 0 →L[ℂ] CircleSobolev R ℂ ↦ f v)
      AnalyticCircleSobolev.coe_analyticZeroEquivCircleSobolev
  let a₀ : CircleSobolev R ℂ := e u₀
  let ε : ℝ := -sgn
  let lam : ℝ := -(sgn * γ) / (2 * Real.pi)
  have hε_abs : |ε| = 1 := by rw [abs_neg, hsgn]
  have hε_ne : ε ≠ 0 := abs_ne_zero.1 (hε_abs.trans_ne one_ne_zero)
  have hlam_abs : |lam| = |γ| / (2 * Real.pi) := by
    rw [abs_div, abs_neg, abs_mul, hsgn, one_mul, abs_of_pos Real.two_pi_pos]
  set B_a : ℝ := (2 : ℝ) ^ R * expToSobolevConst s R σ * max ‖φ₀‖ 0
  have hBa_nn : 0 ≤ B_a := by have := expToSobolevConst_pos s R σ; positivity
  have ha₀_le : ‖a₀‖ ≤ B_a := by
    have h1 : ‖a₀‖ ≤ (2 : ℝ) ^ max R 0 * ‖u₀‖ := by
      rw [show a₀ = AnalyticCircleSobolev.toCircleSobolev le_rfl u₀ from he_apply u₀]
      exact AnalyticCircleSobolev.norm_toCircleSobolev_le le_rfl u₀
    rw [max_eq_left (by linarith : 0 ≤ R)] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (norm_expToSobolevLift_le s R hσ φ₀)
      (by positivity)).trans_eq (by dsimp only [B_a]; rw [max_eq_left (norm_nonneg φ₀)]; ring))
  have he_symm_le (a : CircleSobolev R ℂ) : ‖e.symm a‖ ≤ ‖a‖ := by
    have hsq : ‖e.symm a‖ ^ 2 ≤ ‖a‖ ^ 2 :=
      hasSum_le (fun k ↦ by
        have hw := AnalyticCircleSobolev.analyticWeight_zero_le_circleWeight R k
        rw [max_eq_right (by linarith : -R ≤ 0), Real.rpow_zero, one_mul] at hw
        exact pow_le_pow_left₀ (mul_nonneg (analyticWeight_nonneg R 0 k) (norm_nonneg _))
          (by rw [show (e.symm a).coeff k = a.coeff k from congrFun
                (AnalyticCircleSobolev.coeff_analyticZeroEquivCircleSobolev_symm a) k]
              exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)) 2)
        (AnalyticCircleSobolev.hasSum_sq_weight_mul_norm_coeff (e.symm a))
        (CircleSobolev.hasSum_sq_weight_mul_norm_coeff a)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  have he_schrod (τ : ℝ) (a : CircleSobolev R ℂ) :
      e.symm (TauCeti.PDE.circleSchrodinger ε τ a) = analyticSchrodinger (sgn * τ) (e.symm a) := by
    ext k; dsimp only [e]
    rw [AnalyticCircleSobolev.coeff_analyticZeroEquivCircleSobolev_symm,
      TauCeti.PDE.coeff_circleSchrodinger, coeff_analyticSchrodinger,
      AnalyticCircleSobolev.coeff_analyticZeroEquivCircleSobolev_symm]
    congr 2; dsimp only [ε]; push_cast; ring
  have he_cubic (a : CircleSobolev R ℂ) :
      e.symm (TauCeti.PDE.circleCubic a) =
        ((2 * Real.pi : ℝ) : ℂ) • analyticCubic hR le_rfl (e.symm a) := by
    apply e.injective
    rw [e.apply_symm_apply, map_smul, he_apply, toCircleSobolev_analyticCubic hR le_rfl (e.symm a),
      Complex.coe_smul, smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul,
      ← he_apply, e.apply_symm_apply]
  have hpull {T₁ : ℝ} (hT₁ : 0 ≤ T₁) {uc : C(Set.Icc 0 T₁, CircleSobolev R ℂ)}
      (huc : uc = TauCeti.PDE.circleDuhamel ε lam 0 T₁ hT₁ a₀ uc) :
      let ua : C(Set.Icc 0 T₁, AnalyticCircleSobolev R 0) :=
        ⟨fun t ↦ e.symm (uc t), e.symm.continuous.comp uc.continuous⟩
      ua = analyticDuhamel hR le_rfl sgn γ T₁ hT₁ u₀ ua := by
    intro ua; ext1 t
    have ht := congrArg (fun f : C(Set.Icc 0 T₁, CircleSobolev R ℂ) ↦ e.symm (f t)) huc
    have hint_c : IntervalIntegrable (fun τ : ℝ ↦ TauCeti.PDE.circleSchrodinger ε (-τ)
        (TauCeti.PDE.circleCubic (uc (Set.projIcc 0 T₁ hT₁ τ)))) volume 0 t.1 :=
      ((TauCeti.PDE.continuous_circleSchrodinger_uncurry ε).comp (continuous_neg.prodMk
        (TauCeti.PDE.continuous_circleCubic.comp
          (uc.continuous.comp continuous_projIcc)))).intervalIntegrable _ _
    simp only [TauCeti.PDE.circleDuhamel_apply, sub_zero, map_sub, map_smul, he_schrod] at ht
    rw [show e.symm a₀ = u₀ from e.symm_apply_apply u₀] at ht
    have hcomm := ((e.symm : CircleSobolev R ℂ →L[ℂ] AnalyticCircleSobolev R 0).restrictScalars
      ℝ).intervalIntegral_comp_comm hint_c
    change ∫ τ in (0 : ℝ)..t.1, e.symm (TauCeti.PDE.circleSchrodinger ε (-τ)
        (TauCeti.PDE.circleCubic (uc (Set.projIcc 0 T₁ hT₁ τ)))) =
      e.symm (∫ τ in (0 : ℝ)..t.1, TauCeti.PDE.circleSchrodinger ε (-τ)
        (TauCeti.PDE.circleCubic (uc (Set.projIcc 0 T₁ hT₁ τ)))) at hcomm
    have ht' : e.symm (uc t) = analyticSchrodinger (sgn * t.1) u₀ - (Complex.I * (lam : ℂ)) •
        analyticSchrodinger (sgn * t.1) (∫ τ in (0 : ℝ)..t.1, e.symm
          (TauCeti.PDE.circleSchrodinger ε (-τ)
            (TauCeti.PDE.circleCubic (uc (Set.projIcc 0 T₁ hT₁ τ))))) := by
      rw [← hcomm] at ht; exact ht
    have hcongr : (∫ τ in (0 : ℝ)..t.1, e.symm (TauCeti.PDE.circleSchrodinger ε (-τ)
        (TauCeti.PDE.circleCubic (uc (Set.projIcc 0 T₁ hT₁ τ))))) =
        ((2 * Real.pi : ℝ) : ℂ) • ∫ τ in (0 : ℝ)..t.1,
          analyticSchrodinger (-(sgn * τ))
            (analyticCubic hR le_rfl (ua (Set.projIcc 0 T₁ hT₁ τ))) := by
      rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        rw [he_schrod, he_cubic, map_smul, mul_neg]; rfl
    rw [hcongr, map_smul, smul_smul, sub_eq_add_neg, ← neg_smul] at ht'
    refine ht'.trans ?_
    have hpi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
    have hcoef : -(Complex.I * ((lam : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * ((sgn * γ : ℝ) : ℂ) := by
      dsimp only [lam]; rw [Complex.ofReal_div, mul_assoc, div_mul_cancel₀ _ hpi_c]; push_cast; ring
    change _ = analyticSchrodinger (sgn * t.1) u₀ + (Complex.I * ((sgn * γ : ℝ) : ℂ)) •
        analyticSchrodinger (sgn * t.1) (∫ τ in (0 : ℝ)..t.1,
          analyticSchrodinger (-(sgn * τ)) (analyticCubic hR le_rfl (ua (Set.projIcc 0 T₁ hT₁ τ))))
    rw [hcoef]
  let b₀ : ℝ → ℂ := fun x ↦
    CircleSobolev.toContinuousMap (2 * Real.pi) hR a₀ (x : AddCircle (2 * Real.pi))
  have hb₀_eq : b₀ = fun x ↦ (Real.sqrt (2 * Real.pi) : ℂ) * evalPaper hs hσ.le φ₀ x := by
    ext x
    have hrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne'
    dsimp only [b₀, a₀]; rw [he_apply u₀]
    rw [← evalPaper_expStripLift hs hR le_rfl hσ φ₀ x, evalPaper_def, ← mul_assoc,
      mul_inv_cancel₀ hrt, one_mul, evalAnalytic_def]
    congr 1; exact congrArg (fun v ↦ CircleSobolev.toContinuousMap (2 * Real.pi) hR v)
      (CircleSobolev.ext (funext fun k ↦ by
        rw [AnalyticCircleSobolev.coeff_toCircleSobolev,
          AnalyticCircleSobolev.coeff_toCircleSobolev, coeff_expToSobolevLift, coeff_expStripLift]))
  have hb₀_per : Function.Periodic b₀ (2 * Real.pi) := fun x ↦ by
    rw [hb₀_eq]; exact mul_eq_mul_left_iff.2 (Or.inl (evalPaper_periodic hs hσ.le φ₀ x))
  have hb₀_C3 : ContDiff ℝ 3 b₀ := by
    rw [hb₀_eq]; exact contDiff_const.mul ((contDiff_infty_evalPaper hs hσ φ₀).of_le (by simp))
  let M₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖b₀ x‖ ^ 2
  let K₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv b₀ x‖ ^ 2
  let P₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖b₀ x‖ ^ 4
  have hM₀_nn : 0 ≤ M₀ := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hP₀_nn : 0 ≤ P₀ :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity
  set M_b : ℝ := 2 * Real.pi * B_a ^ 2
  set P_b : ℝ := 2 * Real.pi * (1 + 4 * Real.pi) * B_a ^ 4
  have hM₀_le : M₀ ≤ M_b := by
    have hm := integral_twoPi_norm_sq_toContinuousMap' hR a₀
    have hn := (CircleSobolev.norm_inclusion_le (by linarith : 0 ≤ R) a₀).trans ha₀_le
    dsimp only [M₀, b₀]; rw [hm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) Real.two_pi_pos.le
  have hK₀_le : K₀ ≤ M_b := by
    let D₁ := CircleSobolev.derivative (E := ℂ) (s := R - 1) (t := R) (2 * Real.pi) (by linarith)
    have hdx (x : ℝ) : deriv b₀ x =
        CircleSobolev.toContinuousMap (2 * Real.pi) hR1 (D₁ a₀) (x : AddCircle (2 * Real.pi)) :=
      (CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi) hR1 (by linarith) a₀ x).deriv
    have hk : K₀ = (2 * Real.pi) *
        ‖CircleSobolev.inclusion (by linarith : 0 ≤ R - 1) (D₁ a₀)‖ ^ 2 := by
      dsimp only [K₀]; simp_rw [hdx]; exact integral_twoPi_norm_sq_toContinuousMap' hR1 (D₁ a₀)
    have hnd : ‖D₁ a₀‖ ≤ ‖a₀‖ := (CircleSobolev.norm_derivative_le (T := 2 * Real.pi)
      (by linarith) a₀).trans_eq (by rw [div_self Real.two_pi_pos.ne', one_mul])
    have hn : ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ R - 1 by linarith) (D₁ a₀)‖ ≤ B_a :=
      ((CircleSobolev.norm_inclusion_le (show (0 : ℝ) ≤ R - 1 by linarith) (D₁ a₀)).trans
        hnd).trans ha₀_le
    rw [hk]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
      Real.two_pi_pos.le
  have hP₀_le : P₀ ≤ P_b := by
    have h4 := TauCeti.PDE.periodic_integral_norm_pow_four_le hb₀_per (hb₀_C3.of_le (by norm_num))
    change P₀ ≤ ((1 / (2 * Real.pi)) * M₀ + 2 * Real.sqrt M₀ * Real.sqrt K₀) * M₀ at h4
    have hsr : Real.sqrt M₀ * Real.sqrt K₀ ≤ M_b :=
      (mul_le_mul (Real.sqrt_le_sqrt hM₀_le) (Real.sqrt_le_sqrt hK₀_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
    have hfac : (1 / (2 * Real.pi)) * M₀ + 2 * Real.sqrt M₀ * Real.sqrt K₀ ≤
        (1 / (2 * Real.pi)) * M_b + 2 * M_b := by rw [mul_assoc (2 : ℝ)]; gcongr
    refine h4.trans ((mul_le_mul hfac hM₀_le hM₀_nn (by positivity)).trans_eq ?_)
    dsimp only [M_b, P_b]; field_simp [Real.two_pi_pos.ne']; ring
  set K_max : ℝ := 2 * (M_b + (|γ| / (2 * Real.pi)) * P_b +
      (|γ| / (2 * Real.pi)) * M_b ^ 2 / (2 * Real.pi)) +
    2 * (2 * (|γ| / (2 * Real.pi)) * M_b * Real.sqrt M_b) ^ 2
  set M₁ : ℝ := Real.sqrt ((M_b + K_max) / Real.pi)
  set K_gr : ℝ := (|γ| / (2 * Real.pi)) * TauCeti.PDE.tameConst R *
    (CircleSobolev.mulConst 1 + 2 * TauCeti.PDE.tameConst R) * M₁ ^ 2
  have hK_gr_nn : 0 ≤ K_gr := by
    have := TauCeti.PDE.tameConst_nonneg R
    have : 0 ≤ CircleSobolev.mulConst 1 := zero_le_one.trans CircleSobolev.one_le_mulConst
    positivity
  set R_max : ℝ := B_a * Real.exp (K_gr * max T₀ 0)
  have hR_max_eq : R_max = nlsSobolevBound r s σ γ T₀ ‖φ₀‖ := rfl
  have h_apriori : ∀ {T₁ : ℝ} (hT₁ : 0 ≤ T₁) (_ : T₁ ≤ T₀)
      (uc : C(Set.Icc 0 T₁, CircleSobolev R ℂ)),
      uc = TauCeti.PDE.circleDuhamel ε lam 0 T₁ hT₁ a₀ uc →
      ∀ t : Set.Icc 0 T₁, ‖uc t‖ ≤ R_max := by
    intro T₁ hT₁ hT₁T uc huc
    obtain ⟨uFull, huF_cont, huF0, huF_eq, huF_der⟩ :=
      extend_analyticDuhamel hR3 le_rfl hT₁ u₀ (hpull hT₁ huc)
    let c : ℝ := Real.sqrt (2 * Real.pi)
    have hpde_b : TauCeti.PDE.IsPeriodicSemiclassicalNLS1D ε lam T₁
        (fun τ x ↦ (c : ℂ) * evalPaper hR le_rfl (uFull τ) x) :=
      isPeriodicSemiclassicalNLS1D_of_curve (S := Set.Icc 0 T₁) hR3 le_rfl Subset.rfl
        (Real.sqrt_nonneg _) huF_cont fun τ hτ ↦ by
          convert huF_der τ using 1
          rw [Set.projIcc_of_mem hT₁ hτ, ← huF_eq τ hτ]
          ext k; simp only [AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_sub,
            AnalyticCircleSobolev.coeff_smul, AnalyticCircleSobolev.coeff_inclusion,
            coeff_laplacianAnalytic, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hcsq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = (2 : ℂ) * (Real.pi : ℂ) := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt Real.two_pi_pos.le]; push_cast; ring
          have hpinz : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
          dsimp only [c, ε, lam]; push_cast
          have hlhs : Complex.I * (-(sgn : ℂ) * (γ : ℂ) / (2 * (Real.pi : ℂ)) *
              (Real.sqrt (2 * Real.pi) : ℂ) ^ 2) = -(Complex.I * ((sgn : ℂ) * (γ : ℂ))) := by
            rw [hcsq]; field_simp [hpinz]
          linear_combination -((analyticCubic (by linarith) le_rfl (uFull τ)).coeff k) * hlhs
    let b : ℝ → ℝ → ℂ := fun τ x ↦ (c : ℂ) * evalPaper hR le_rfl (uFull τ) x
    have hb_cm (τ : ℝ) (x : ℝ) :
        b τ x = CircleSobolev.toContinuousMap (2 * Real.pi) hR (e (uFull τ))
          (x : AddCircle (2 * Real.pi)) := by
      have hrt : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.two_pi_pos).ne'
      dsimp only [b]; rw [evalPaper_def, ← mul_assoc, mul_inv_cancel₀ hrt, one_mul,
        evalAnalytic_def, he_apply (uFull τ)]
    have hb0 : b 0 = b₀ := funext fun x ↦ by rw [hb_cm 0 x, huF0]
    obtain ⟨u_ref, _, _, hmass_ref, henergy_ref, huniq_ref⟩ :=
      TauCeti.PDE.exists_unique_periodicCubicNLS1D hε_ne lam hT₁ hb₀_per hb₀_C3
    have hb_ref (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T₁) : b τ = u_ref τ :=
      funext fun x ↦ huniq_ref b hpde_b (fun y ↦ congrFun hb0 y) τ hτ x
    have hE_split {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {w : ℝ → ℝ → ℂ} {τ : ℝ} (hw : w τ = f) :
        TauCeti.PDE.semiclassicalEnergy1D ε lam w τ =
          (ε ^ 2 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv f x‖ ^ 2) +
            (lam * ε / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 4) := by
      rw [TauCeti.PDE.semiclassicalEnergy1D_def, hw]
      exact (intervalIntegral.integral_add
        (f := fun x ↦ (ε ^ 2 / 2) * ‖deriv f x‖ ^ 2)
        (g := fun x ↦ (lam * ε / 2) * ‖f x‖ ^ 4)
        ((continuous_const.mul ((hf.continuous_deriv le_rfl).norm.pow 2)).intervalIntegrable
          0 (2 * Real.pi))
        ((continuous_const.mul (hf.continuous.norm.pow 4)).intervalIntegrable
          0 (2 * Real.pi))).trans (by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul])
    have hH1 (t : Set.Icc 0 T₁) :
        ‖CircleSobolev.inclusion (by linarith : 1 ≤ R) (uc t)‖ ≤ M₁ := by
      have he_ut : e (uFull t.1) = uc t := by rw [huF_eq t.1 t.2]; exact e.apply_symm_apply (uc t)
      have hbt_C1 : ContDiff ℝ 1 (b t.1) :=
        ((TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff.1 hpde_b).2.2.1 t.1 t.2).of_le (by norm_num)
      have hm_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖b t.1 x‖ ^ 2 = M₀ := by
        have hm := hmass_ref t.1 t.2
        rwa [TauCeti.PDE.semiclassicalMass1D_def, TauCeti.PDE.semiclassicalMass1D_def,
          ← hb_ref t.1 t.2, ← hb_ref 0 ⟨le_rfl, hT₁⟩, hb0] at hm
      have hE_eq : (ε ^ 2 / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t.1) x‖ ^ 2) +
            (lam * ε / 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖b t.1 x‖ ^ 4) =
          (ε ^ 2 / 2) * K₀ + (lam * ε / 2) * P₀ := by
        have hEq := henergy_ref t.1 t.2
        rwa [hE_split hbt_C1 (hb_ref t.1 t.2).symm,
          hE_split (hb₀_C3.of_le (by norm_num)) ((hb_ref 0 ⟨le_rfl, hT₁⟩).symm.trans hb0)] at hEq
      have hKt_le : ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t.1) x‖ ^ 2 ≤ K_max := by
        have hk := kinetic_le_of_conserved_unit_eps hε_abs hP₀_nn
          ((TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff.1 hpde_b).2.1 t.1 t.2) hbt_C1 hm_eq hE_eq
        rw [hlam_abs] at hk; exact hk.trans (by dsimp only [K_max]; gcongr)
      have hl2 : (2 * Real.pi) *
          ‖CircleSobolev.inclusion (by linarith : 0 ≤ R) (uc t)‖ ^ 2 ≤ M_b := by
        rw [← he_ut, ← integral_twoPi_norm_sq_toContinuousMap' hR (e (uFull t.1))]
        simpa only [← hb_cm t.1, hm_eq] using hM₀_le
      have hder_le : (2 * Real.pi) *
          ‖CircleSobolev.derivative (2 * Real.pi) (by linarith : 0 + 1 ≤ R) (uc t)‖ ^ 2 ≤
          K_max := by
        let D₁ := CircleSobolev.derivative (E := ℂ) (s := R - 1) (t := R) (2 * Real.pi)
          (by linarith)
        have hdx (x : ℝ) : deriv (b t.1) x =
            CircleSobolev.toContinuousMap (2 * Real.pi) hR1 (D₁ (uc t))
              (x : AddCircle (2 * Real.pi)) := by
          rw [show b t.1 = fun y : ℝ ↦ CircleSobolev.toContinuousMap (2 * Real.pi) hR (uc t)
            (y : AddCircle (2 * Real.pi)) from funext fun y ↦ by rw [hb_cm, he_ut]]
          exact (CircleSobolev.hasDerivAt_toContinuousMap (2 * Real.pi) hR1 (by linarith)
            (uc t) x).deriv
        calc (2 * Real.pi) *
              ‖CircleSobolev.derivative (2 * Real.pi) (by linarith : 0 + 1 ≤ R) (uc t)‖ ^ 2
            = (2 * Real.pi) *
                ‖CircleSobolev.inclusion (by linarith : 0 ≤ R - 1) (D₁ (uc t))‖ ^ 2 :=
              congrArg (fun z : CircleSobolev 0 ℂ ↦ (2 * Real.pi) * ‖z‖ ^ 2)
                (by ext k; simp [D₁])
          _ = ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv (b t.1) x‖ ^ 2 := by
              rw [← integral_twoPi_norm_sq_toContinuousMap' hR1 (D₁ (uc t))]
              exact intervalIntegral.integral_congr fun x _ ↦ by
                have hd := hdx x; rw [hd]
          _ ≤ K_max := hKt_le
      have hsq : ‖CircleSobolev.inclusion (by linarith : 1 ≤ R) (uc t)‖ ^ 2 ≤
          (M_b + K_max) / Real.pi := by
        have h1 := norm_h1_sq_le_two_mul_l2_add_deriv' (by linarith : 1 ≤ R) (uc t)
        rw [le_div_iff₀ Real.pi_pos]
        have heq_d : @CircleSobolev.derivative 0 R ℂ _ _ (2 * Real.pi) fact_two_pi_pos
            (by linarith : 0 + 1 ≤ R) (uc t) =
            CircleSobolev.derivative (2 * Real.pi) (by linarith : 0 + 1 ≤ R) (uc t) := rfl
        rw [heq_d] at h1
        have h1' : Real.pi * ‖CircleSobolev.inclusion (by linarith : 1 ≤ R) (uc t)‖ ^ 2 ≤
            (2 * Real.pi) * ‖CircleSobolev.inclusion (by linarith : 0 ≤ R) (uc t)‖ ^ 2 +
            (2 * Real.pi) *
              ‖CircleSobolev.derivative (2 * Real.pi) (by linarith : 0 + 1 ≤ R) (uc t)‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le; linarith
        rw [mul_comm _ Real.pi]
        exact h1'.trans (add_le_add hl2 hder_le)
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    let x : ℝ → CircleSobolev R ℂ := fun τ ↦ uc (Set.projIcc 0 T₁ hT₁ τ)
    have hx_cont : Continuous x := uc.continuous.comp continuous_projIcc
    have hint_le : ∀ τ ∈ Set.Icc 0 T₁,
        ‖x τ‖ ≤ B_a + ∫ θ in (0 : ℝ)..τ, (K_gr * ‖x θ‖ + 0) := fun τ hτ ↦ by
      have he := congrArg (fun f : C(Set.Icc 0 T₁, CircleSobolev R ℂ) ↦ f ⟨τ, hτ⟩) huc
      dsimp only [x]; rw [Set.projIcc_of_mem hT₁ hτ, he, TauCeti.PDE.circleDuhamel_apply, sub_zero]
      have hnorm_I : ‖Complex.I * (lam : ℂ)‖ = |γ| / (2 * Real.pi) := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hlam_abs]
      have h0 : ‖TauCeti.PDE.circleSchrodinger ε τ a₀‖ ≤ B_a := by
        rw [TauCeti.PDE.norm_circleSchrodinger]; exact ha₀_le
      have h1 : ‖TauCeti.PDE.circleSchrodinger ε (⟨τ, hτ⟩ : Set.Icc 0 T₁).1 a₀ -
          (Complex.I * (lam : ℂ)) • TauCeti.PDE.circleSchrodinger ε (⟨τ, hτ⟩ : Set.Icc 0 T₁).1
            (∫ θ in (0 : ℝ)..(⟨τ, hτ⟩ : Set.Icc 0 T₁).1,
              TauCeti.PDE.circleSchrodinger ε (-θ) (TauCeti.PDE.circleCubic (x θ)))‖ ≤
          B_a + (|γ| / (2 * Real.pi)) * ‖∫ θ in (0 : ℝ)..τ,
            TauCeti.PDE.circleSchrodinger ε (-θ) (TauCeti.PDE.circleCubic (x θ))‖ := by
        refine (norm_sub_le _ _).trans (add_le_add h0 ?_)
        rw [norm_smul, hnorm_I, TauCeti.PDE.norm_circleSchrodinger]
      have hg : Continuous fun θ : ℝ ↦ TauCeti.PDE.circleSchrodinger ε (-θ)
          (TauCeti.PDE.circleCubic (x θ)) :=
        (TauCeti.PDE.continuous_circleSchrodinger_uncurry ε).comp
          (continuous_neg.prodMk (TauCeti.PDE.continuous_circleCubic.comp hx_cont))
      have hint : (|γ| / (2 * Real.pi)) * ‖∫ θ in (0 : ℝ)..τ,
          TauCeti.PDE.circleSchrodinger ε (-θ) (TauCeti.PDE.circleCubic (x θ))‖ ≤
          ∫ θ in (0 : ℝ)..τ, (K_gr * ‖x θ‖ + 0) := by
        refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hτ.1)
          (by positivity)).trans ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hτ.1
          ((continuous_const.mul hg.norm).intervalIntegrable _ _)
          (((continuous_const.mul hx_cont.norm).add continuous_const).intervalIntegrable _ _)
          fun θ _ ↦ ?_
        rw [TauCeti.PDE.norm_circleSchrodinger (s := R), add_zero]
        have htame := TauCeti.PDE.norm_circleCubic_tame_le (by linarith : 1 ≤ R) (x θ)
        have htR := TauCeti.PDE.tameConst_nonneg R
        have hm1 : 0 ≤ CircleSobolev.mulConst 1 := zero_le_one.trans CircleSobolev.one_le_mulConst
        have hh1 := hH1 (Set.projIcc 0 T₁ hT₁ θ)
        have hstep : TauCeti.PDE.tameConst R *
              (CircleSobolev.mulConst 1 + 2 * TauCeti.PDE.tameConst R) *
              ‖CircleSobolev.inclusion (by linarith : 1 ≤ R) (x θ)‖ ^ 2 * ‖x θ‖ ≤
            TauCeti.PDE.tameConst R *
              (CircleSobolev.mulConst 1 + 2 * TauCeti.PDE.tameConst R) * M₁ ^ 2 * ‖x θ‖ := by
          dsimp only [x]; gcongr
        refine (mul_le_mul_of_nonneg_left (htame.trans hstep) (by positivity)).trans_eq
          (by dsimp only [K_gr]; ring)
      exact h1.trans (add_le_add le_rfl hint)
    have hgr := norm_le_gronwallBound_of_integral_le hT₁ hK_gr_nn hx_cont.continuousOn hint_le
    intro t
    have ht := hgr t.1 t.2; dsimp only [x] at ht
    rw [Set.projIcc_of_mem hT₁ t.2, gronwallBound_ε0] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hBa_nn)
    rw [max_eq_left hT₀]; exact mul_le_mul_of_nonneg_left (t.2.2.trans hT₁T) hK_gr_nn
  let δ : ℝ := TauCeti.PDE.localMildTime lam R R_max
  have hδ_pos : 0 < δ := TauCeti.PDE.localMildTime_pos lam R R_max
  have hstep : ∀ n : ℕ, ∃ uc : C(Set.Icc 0 (min T₀ ((n : ℝ) * δ)), CircleSobolev R ℂ),
      uc = TauCeti.PDE.circleDuhamel ε lam 0 (min T₀ ((n : ℝ) * δ))
        (le_min hT₀ (by positivity)) a₀ uc := by
    intro n; induction n with
    | zero =>
      refine TauCeti.PDE.exists_local_circleSobolev_mild ε lam 0 (min T₀ ((0 : ℕ) * δ))
        (le_min hT₀ (by positivity)) a₀ ?_
      rw [show min T₀ ((0 : ℕ) * δ) = 0 by simp [hT₀], sub_zero]
      exact (TauCeti.PDE.localMildTime_pos lam R ‖a₀‖).le
    | succ n ih =>
      let t₁ : ℝ := min T₀ ((n : ℝ) * δ); let t₂ : ℝ := min T₀ (((n + 1 : ℕ) : ℝ) * δ)
      obtain ⟨uc₁, huc₁⟩ := ih
      have ht₁ : 0 ≤ t₁ := le_min hT₀ (by positivity)
      have ht₁₂ : t₁ ≤ t₂ := min_le_min_left T₀ (by push_cast; nlinarith)
      have hnorm := h_apriori ht₁ (min_le_left _ _) uc₁ huc₁ ⟨t₁, ht₁, le_rfl⟩
      have hdt : t₂ - t₁ ≤ TauCeti.PDE.localMildTime lam R ‖uc₁ ⟨t₁, ht₁, le_rfl⟩‖ := by
        have hle_δ : t₂ - t₁ ≤ δ := by
          dsimp only [t₁, t₂]
          rcases le_total T₀ ((n : ℝ) * δ) with h1 | h1
          · rw [min_eq_left h1, min_eq_left (by push_cast; nlinarith), sub_self]; exact hδ_pos.le
          · rw [min_eq_right h1]
            have h2 : min T₀ (((n + 1 : ℕ) : ℝ) * δ) ≤ ((n + 1 : ℕ) : ℝ) * δ := min_le_right _ _
            push_cast at h2 ⊢; linarith
        exact hle_δ.trans (TauCeti.PDE.localMildTime_le_of_le lam R (norm_nonneg _) hnorm)
      obtain ⟨uc₂, huc₂⟩ :=
        TauCeti.PDE.exists_local_circleSobolev_mild ε lam t₁ t₂ ht₁₂ (uc₁ ⟨t₁, ht₁, le_rfl⟩) hdt
      exact TauCeti.PDE.exists_glue_circleDuhamel ht₁ ht₁₂ huc₁ huc₂
  obtain ⟨n, hn⟩ := exists_nat_gt (T₀ / δ)
  have hcast : ∀ {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂), t₁ = t₂ →
      (∃ uc : C(Set.Icc 0 t₁, CircleSobolev R ℂ),
        uc = TauCeti.PDE.circleDuhamel ε lam 0 t₁ ht₁ a₀ uc) →
      ∃ uc : C(Set.Icc 0 t₂, CircleSobolev R ℂ),
        uc = TauCeti.PDE.circleDuhamel ε lam 0 t₂ ht₂ a₀ uc := by
    rintro t₁ _ ht₁ _ rfl h; exact h
  obtain ⟨uc, huc⟩ := hcast (le_min hT₀ (by positivity)) hT₀
    (min_eq_left ((div_lt_iff₀ hδ_pos).1 hn).le) (hstep n)
  refine ⟨⟨fun t ↦ e.symm (uc t), e.symm.continuous.comp uc.continuous⟩, hpull hT₀ huc, fun t ↦ ?_⟩
  exact (he_symm_le (uc t)).trans ((h_apriori hT₀ le_rfl uc huc t).trans_eq hR_max_eq)

/-- **Global classical well-posedness, uniqueness, oddness preservation, and all-order `H^r`
Sobolev regularity (`σ' = 0`)**: for every `s > 1/2`, `σ > 0`, `r ≥ 1`, `T₀ ≥ 0`, `γ ∈ ℝ`, and
`φ₀ ∈ AnalyticCircleSobolev s σ`, there exists a unique classical solution `φ` of
`IsTwoSidedPeriodicNLS γ T₀` with `φ(0, x) = evalPaper φ₀(x)`, represented on `[-T₀, T₀]` by a
continuous `AnalyticCircleSobolev r 0` trajectory `φ_sob` that is `C¹` in `AnalyticCircleSobolev
(r - 2) 0`, uniformly bounded by `nlsSobolevBound r s σ γ T₀ ‖φ₀‖`, and odd whenever `φ₀` is odd. -/
theorem exists_twoSidedPeriodicNLS_sobolev {r s σ γ T₀ : ℝ}
    (hs : 1 / 2 < s) (hσ : 0 < σ) (hr : 1 ≤ r) (hT₀ : 0 ≤ T₀)
    (φ₀ : AnalyticCircleSobolev s σ) :
    ∃ (φ : ℝ → ℝ → ℂ) (φ_sob : ℝ → AnalyticCircleSobolev r 0),
      IsTwoSidedPeriodicNLS γ T₀ φ ∧
      (∀ x : ℝ, φ 0 x = evalPaper hs hσ.le φ₀ x) ∧
      (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS γ T₀ ψ →
        (∀ x : ℝ, ψ 0 x = evalPaper hs hσ.le φ₀ x) →
        ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ x : ℝ, ψ τ x = φ τ x) ∧
      Continuous φ_sob ∧
      φ_sob 0 = expToSobolevLift s r hσ φ₀ ∧
      (∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt
        (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r) le_rfl (φ_sob τ'))
        (-(Complex.I / 2) • laplacianAnalytic (by linarith : (r - 2) + 2 ≤ r) (φ_sob τ) +
          (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r) le_rfl
            (analyticCubic (by linarith : 1 / 2 < r) le_rfl (φ_sob τ))) τ) ∧
      (∀ τ ∈ Set.Icc (-T₀) T₀, ∀ x : ℝ,
        evalPaper (by linarith : 1 / 2 < r) le_rfl (φ_sob τ) x = φ τ x) ∧
      (∀ τ ∈ Set.Icc (-T₀) T₀, ‖φ_sob τ‖ ≤ nlsSobolevBound r s σ γ T₀ ‖φ₀‖) ∧
      (IsOddAnalytic φ₀ → ∀ τ ∈ Set.Icc (-T₀) T₀,
        IsOddAnalytic (φ_sob τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) := by
  let R := max r 3
  have hrR : r ≤ R := le_max_left r 3; have hr2 : 1 / 2 < r := by linarith
  have hR : 1 / 2 < R := by linarith [le_max_right r 3]
  obtain ⟨uPos, hPos, hbPos⟩ := exists_analyticDuhamel_sobolev (r := r) (γ := γ) hs hσ hT₀
    (by norm_num : |(1 : ℝ)| = 1) φ₀
  obtain ⟨uNeg, hNeg, hbNeg⟩ := exists_analyticDuhamel_sobolev (r := r) (γ := γ) hs hσ hT₀
    (by norm_num : |(-1 : ℝ)| = 1) φ₀
  obtain ⟨u, hu_cont, hu0, hu_pos, hu_neg, hu_der, hpde⟩ :=
    glue_analyticDuhamel_twoSided (le_max_right r 3) le_rfl hT₀ (expToSobolevLift s R hσ φ₀)
      hPos hNeg
  let φ : ℝ → ℝ → ℂ := fun τ x ↦ evalPaper hR le_rfl (u τ) x
  let φ_sob : ℝ → AnalyticCircleSobolev r 0 :=
    fun τ ↦ AnalyticCircleSobolev.inclusion hrR le_rfl (u τ)
  have hφ0 (x : ℝ) : φ 0 x = evalPaper hs hσ.le φ₀ x := by
    dsimp only [φ]; rw [hu0]
    exact evalPaper_of_coeff_eq hR le_rfl hs hσ.le (coeff_expToSobolevLift s R hσ φ₀) x
  have heval_eq (τ : ℝ) (x : ℝ) : evalPaper hr2 le_rfl (φ_sob τ) x = φ τ x :=
    evalPaper_inclusion hr2 hrR le_rfl le_rfl (u τ) x
  refine ⟨φ, φ_sob, hpde, hφ0,
    fun ψ hψ hψ0 ↦ hψ.eq_of_init_eq hpde fun x ↦ (hψ0 x).trans (hφ0 x).symm,
    (AnalyticCircleSobolev.inclusion hrR le_rfl).continuous.comp hu_cont,
    by ext k; simp [φ_sob, hu0],
    fun τ hτ ↦ project_curve_hasDerivAt hr2 hrR le_rfl (hu_der τ hτ),
    fun τ _ x ↦ heval_eq τ x, fun τ hτ ↦ ?_, fun hodd τ hτ ↦ ?_⟩
  · refine (AnalyticCircleSobolev.norm_inclusion_le hrR le_rfl (u τ)).trans ?_
    rcases le_total 0 τ with h0 | h0
    · rw [hu_pos τ ⟨h0, hτ.2⟩]; exact hbPos ⟨τ, h0, hτ.2⟩
    · have hneg_mem : -τ ∈ Set.Icc 0 T₀ := ⟨neg_nonneg.2 h0, by linarith [hτ.1]⟩
      rw [show u τ = u (-(-τ)) by rw [neg_neg], hu_neg (-τ) hneg_mem]
      exact hbNeg ⟨-τ, hneg_mem⟩
  · have hodd0 : ∀ x : ℝ, φ 0 (-x) = -φ 0 x := fun x ↦ by
      rw [hφ0 (-x), hφ0 x]; exact (isOddAnalytic_iff_evalPaper_neg hs hσ.le φ₀).1 hodd x
    have hodd_φ := hpde.odd_of_init_odd hodd0 τ hτ
    refine ⟨(isOddAnalytic_iff_evalPaper_neg hr2 le_rfl (φ_sob τ)).2 fun x ↦ ?_, hodd_φ⟩
    rw [heval_eq τ (-x), heval_eq τ x]; exact hodd_φ x

/-! ### Unconditional finite-time analytic strip persistence (`0 < σ' < σ`) -/

private theorem norm_inclusion_half_strip_sq_le {R ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : AnalyticCircleSobolev R ρ) :
    ‖AnalyticCircleSobolev.inclusion le_rfl (by linarith : ρ / 2 ≤ ρ) w‖ ^ 2 ≤
      ‖AnalyticCircleSobolev.inclusion le_rfl hρ w‖ * ‖w‖ := by
  let w₀ : AnalyticCircleSobolev R 0 := AnalyticCircleSobolev.inclusion le_rfl hρ w
  let w₁ : AnalyticCircleSobolev R (ρ / 2) :=
    AnalyticCircleSobolev.inclusion le_rfl (by linarith : ρ / 2 ≤ ρ) w
  rcases eq_or_lt_of_le (norm_nonneg w₀) with hw₀ | hw₀_pos
  · have hcoeff (k : ℤ) : w.coeff k = 0 := by
      have hs0 := AnalyticCircleSobolev.hasSum_norm_sq w₀
      have hterm := hs0.summable.le_tsum k (fun m _ ↦ mul_nonneg (analyticWeight_nonneg _ _ m)
        (sq_nonneg _))
      rw [hs0.tsum_eq, ← hw₀, zero_pow two_ne_zero] at hterm
      simp only [w₀, AnalyticCircleSobolev.coeff_inclusion] at hterm
      have hwp : 0 < analyticWeight (2 * R) (2 * 0) k := by
        rw [analyticWeight_def]
        exact mul_pos (Real.rpow_pos_of_pos (modeBracket_pos k) _) (Real.exp_pos _)
      have hn : ‖w.coeff k‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hterm hwp
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hn (sq_nonneg _)))
    have hw₁0 : w₁ = 0 := by ext k; simp [w₁, hcoeff k]
    change ‖w₁‖ ^ 2 ≤ ‖w₀‖ * ‖w‖
    rw [hw₁0, norm_zero, sq, zero_mul, ← hw₀, zero_mul]
  · rcases eq_or_lt_of_le (norm_nonneg w) with hw | hw_pos
    · have hw₁0 : ‖w₁‖ = 0 := le_antisymm
        ((AnalyticCircleSobolev.norm_inclusion_le le_rfl (by linarith : ρ / 2 ≤ ρ) w).trans
          hw.symm.le) (norm_nonneg _)
      change ‖w₁‖ ^ 2 ≤ ‖w₀‖ * ‖w‖
      rw [hw₁0, ← hw]; simp
    · let t : ℝ := ‖w‖ / ‖w₀‖
      have ht : 0 < t := div_pos hw_pos hw₀_pos
      have hs0 := (AnalyticCircleSobolev.hasSum_norm_sq w₀).mul_left t
      have hs1 := (AnalyticCircleSobolev.hasSum_norm_sq w₁).mul_left 2
      have hsρ := (AnalyticCircleSobolev.hasSum_norm_sq w).mul_left t⁻¹
      have hsum : 2 * ‖w₁‖ ^ 2 ≤ t * ‖w₀‖ ^ 2 + t⁻¹ * ‖w‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) hs1 (hs0.add hsρ)
        simp only [w₀, w₁, AnalyticCircleSobolev.coeff_inclusion]
        set E : ℝ := Real.exp (ρ * |(k : ℝ)|)
        set P : ℝ := modeBracket k ^ (2 * R)
        have hP : 0 ≤ P := Real.rpow_nonneg (modeBracket_pos k).le _
        have hw1k : analyticWeight (2 * R) (2 * (ρ / 2)) k = P * E := by
          rw [analyticWeight_def, show 2 * (ρ / 2) * |(k : ℝ)| = ρ * |(k : ℝ)| by ring]
        have hw0k : analyticWeight (2 * R) (2 * 0) k = P := by
          rw [analyticWeight_def, mul_zero, zero_mul, Real.exp_zero, mul_one]
        have hwρk : analyticWeight (2 * R) (2 * ρ) k = P * E ^ 2 := by
          rw [analyticWeight_def, show 2 * ρ * |(k : ℝ)| = ρ * |(k : ℝ)| + ρ * |(k : ℝ)| by ring,
            Real.exp_add, ← sq]
        have hE : 2 * E ≤ t + t⁻¹ * E ^ 2 := by
          field_simp [ht.ne']; nlinarith [sq_nonneg (E - t)]
        rw [hw1k, hw0k, hwρk]
        have hc : 0 ≤ P * ‖w.coeff k‖ ^ 2 := mul_nonneg hP (sq_nonneg _)
        nlinarith
      have hrhs : t * ‖w₀‖ ^ 2 + t⁻¹ * ‖w‖ ^ 2 = 2 * (‖w₀‖ * ‖w‖) := by
        dsimp only [t]; field_simp [hw₀_pos.ne', hw_pos.ne']; ring
      linarith

private theorem div_pow_two_le {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) : ρ / (2 : ℝ) ^ m ≤ ρ :=
  div_le_self hρ (one_le_pow₀ one_le_two)

private theorem norm_inclusion_div_pow_two_le {R M : ℝ} (hM : 0 ≤ M) :
    ∀ (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (w : AnalyticCircleSobolev R ρ),
      ‖AnalyticCircleSobolev.inclusion le_rfl hρ w‖ ≤ M →
      ‖w‖ ≤ M * (2 : ℝ) ^ (2 ^ m) →
      ‖AnalyticCircleSobolev.inclusion le_rfl (div_pow_two_le hρ m) w‖ ≤ 2 * M := by
  intro m
  induction m with
  | zero =>
    intro ρ hρ w _ hw
    refine (AnalyticCircleSobolev.norm_inclusion_le le_rfl (div_pow_two_le hρ 0) w).trans ?_
    simpa only [pow_zero, pow_one, mul_comm M 2] using hw
  | succ m ih =>
    intro ρ hρ w hw₀ hw
    let w' : AnalyticCircleSobolev R (ρ / 2) :=
      AnalyticCircleSobolev.inclusion le_rfl (by linarith : ρ / 2 ≤ ρ) w
    have hw'_sq : ‖w'‖ ^ 2 ≤ (M * (2 : ℝ) ^ (2 ^ m)) ^ 2 := by
      have hpow : (2 : ℝ) ^ (2 ^ (m + 1)) = ((2 : ℝ) ^ (2 ^ m)) ^ 2 := by
        rw [pow_succ, pow_mul]
      calc ‖w'‖ ^ 2 ≤ ‖AnalyticCircleSobolev.inclusion le_rfl hρ w‖ * ‖w‖ :=
            norm_inclusion_half_strip_sq_le hρ w
        _ ≤ M * (M * (2 : ℝ) ^ (2 ^ (m + 1))) := by gcongr
        _ = (M * (2 : ℝ) ^ (2 ^ m)) ^ 2 := by rw [hpow]; ring
    have hw' : ‖w'‖ ≤ M * (2 : ℝ) ^ (2 ^ m) :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hw'_sq
    have hρ2 : 0 ≤ ρ / 2 := by positivity
    have hw'₀ : ‖AnalyticCircleSobolev.inclusion le_rfl hρ2 w'‖ ≤ M := by
      rwa [show AnalyticCircleSobolev.inclusion le_rfl hρ2 w' =
          AnalyticCircleSobolev.inclusion le_rfl hρ w from by ext k; simp [w']]
    have hstep := ih hρ2 w' hw'₀ hw'
    have h_eq : ∀ {σ₁ σ₂ : ℝ} (heq : σ₁ = σ₂) (u₁ : AnalyticCircleSobolev R σ₁)
        (u₂ : AnalyticCircleSobolev R σ₂), (∀ k, u₁.coeff k = u₂.coeff k) → ‖u₁‖ = ‖u₂‖ := by
      rintro _ _ rfl u₁ u₂ h
      have hu : u₁ = u₂ := by ext k; exact h k
      rw [hu]
    calc ‖AnalyticCircleSobolev.inclusion le_rfl (div_pow_two_le hρ (m + 1)) w‖
        = ‖AnalyticCircleSobolev.inclusion le_rfl (div_pow_two_le hρ2 m) w'‖ :=
          h_eq (by rw [pow_succ', div_div]) _ _ fun k ↦ by simp [w']
      _ ≤ 2 * M := hstep

private def analyticDuhamelFrom {R σ' : ℝ} (hR : 1 / 2 < R) (hσ' : 0 ≤ σ')
    (sgn γ t₁ t₂ : ℝ) (ht₁₂ : t₁ ≤ t₂) (u₁ : AnalyticCircleSobolev R σ')
    (u : C(Set.Icc t₁ t₂, AnalyticCircleSobolev R σ')) :
    C(Set.Icc t₁ t₂, AnalyticCircleSobolev R σ') where
  toFun t :=
    analyticSchrodinger (sgn * (t.1 - t₁)) u₁ + (Complex.I * ((sgn * γ : ℝ) : ℂ)) •
      analyticSchrodinger (sgn * t.1) (∫ s in t₁..t.1,
        analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u (Set.projIcc t₁ t₂ ht₁₂ s))))
  continuous_toFun := by
    have hg : Continuous fun s : ℝ ↦
        analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u (Set.projIcc t₁ t₂ ht₁₂ s))) :=
      continuous_analyticSchrodinger_uncurry.comp
        (((continuous_const (y := sgn)).mul continuous_id).neg.prodMk
          ((continuous_analyticCubic hR hσ').comp (u.continuous.comp continuous_projIcc)))
    have hint : Continuous fun r : ℝ ↦ ∫ s in t₁..r,
        analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u (Set.projIcc t₁ t₂ ht₁₂ s))) :=
      continuous_iff_continuousAt.2 fun r ↦
        (hg.integral_hasStrictDerivAt t₁ r).hasDerivAt.continuousAt
    exact ((continuous_analyticSchrodinger_apply u₁).comp
      ((continuous_const (y := sgn)).mul
        (continuous_subtype_val.sub continuous_const))).add
      ((continuous_analyticSchrodinger_uncurry.comp
        (((continuous_const (y := sgn)).mul continuous_subtype_val).prodMk
          (hint.comp continuous_subtype_val))).const_smul (Complex.I * ((sgn * γ : ℝ) : ℂ)))

private theorem analyticDuhamel_eq_analyticDuhamelFrom {R σ' sgn γ T₀ : ℝ}
    (hR : 1 / 2 < R) (hσ' : 0 ≤ σ') (hT₀ : 0 ≤ T₀) (u₀ : AnalyticCircleSobolev R σ')
    (u : C(Set.Icc 0 T₀, AnalyticCircleSobolev R σ')) :
    analyticDuhamel hR hσ' sgn γ T₀ hT₀ u₀ u =
      analyticDuhamelFrom hR hσ' sgn γ 0 T₀ hT₀ u₀ u := by
  ext t k; simp [analyticDuhamel_apply, analyticDuhamelFrom]

private theorem exists_analyticDuhamelFrom_step {R σ' sgn γ t₁ t₂ M : ℝ}
    (hR : 1 / 2 < R) (hσ' : 0 ≤ σ') (ht₁₂ : t₁ ≤ t₂) (hsgn : |sgn| = 1) (hM : 0 ≤ M)
    (ht_step : t₂ - t₁ ≤
      (2 * (|γ| * ((2 * Real.pi)⁻¹ * mulAnalyticConst R R ^ 2) * (3 * (4 * M) ^ 2) + 1))⁻¹)
    {v₁ : AnalyticCircleSobolev R σ'} (hv₁ : ‖v₁‖ ≤ 2 * M) :
    ∃ u : C(Set.Icc t₁ t₂, AnalyticCircleSobolev R σ'),
      u = analyticDuhamelFrom hR hσ' sgn γ t₁ t₂ ht₁₂ v₁ u ∧
      ∀ t : Set.Icc t₁ t₂, ‖u t‖ ≤ 4 * M := by
  let Rb : ℝ := 4 * M
  have hRb_nn : 0 ≤ Rb := by positivity
  let Kcub : ℝ := (2 * Real.pi)⁻¹ * mulAnalyticConst R R ^ 2
  have hKcub_nn : 0 ≤ Kcub := by have := mulAnalyticConst_pos R hR; positivity
  set D : ℝ := |γ| * Kcub * (3 * Rb ^ 2)
  have hD_nn : 0 ≤ D := by positivity
  have hsmall : D * (t₂ - t₁) ≤ 1 / 2 := by
    have h1 : D * (t₂ - t₁) ≤ D * (2 * (D + 1))⁻¹ :=
      mul_le_mul_of_nonneg_left ht_step hD_nn
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hnorm_I : ‖Complex.I * ((sgn * γ : ℝ) : ℂ)‖ = |γ| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn,
      one_mul]
  let S : Set C(Set.Icc t₁ t₂, AnalyticCircleSobolev R σ') := Metric.closedBall 0 Rb
  have hself : Set.MapsTo (analyticDuhamelFrom hR hσ' sgn γ t₁ t₂ ht₁₂ v₁) S S := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    rw [ContinuousMap.norm_le _ hRb_nn]; intro t
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun τ ↦
        analyticSchrodinger (-(sgn * τ)) (analyticCubic hR hσ' (u (Set.projIcc t₁ t₂ ht₁₂ τ))))
      (a := t₁) (b := t.1) (C := Kcub * Rb ^ 3) fun τ _ ↦ by
        rw [norm_analyticSchrodinger]
        have huτ : ‖u (Set.projIcc t₁ t₂ ht₁₂ τ)‖ ≤ Rb :=
          (ContinuousMap.norm_coe_le_norm u _).trans hu
        exact (norm_analyticCubic_le hR hσ' _).trans (by dsimp only [Kcub]; gcongr)
    have hdt : |t.1 - t₁| ≤ t₂ - t₁ := by
      rw [abs_of_nonneg (sub_nonneg.2 t.2.1)]; exact sub_le_sub_right t.2.2 t₁
    have hnl : ‖(Complex.I * ((sgn * γ : ℝ) : ℂ)) • analyticSchrodinger (sgn * t.1)
        (∫ τ in t₁..t.1, analyticSchrodinger (-(sgn * τ))
          (analyticCubic hR hσ' (u (Set.projIcc t₁ t₂ ht₁₂ τ))))‖ ≤ Rb / 2 := by
      rw [norm_smul, hnorm_I, norm_analyticSchrodinger]
      have h1 : |γ| * Kcub * Rb ^ 2 * (t₂ - t₁) ≤ 1 / 2 := by
        have hle3 : |γ| * Kcub * Rb ^ 2 * (t₂ - t₁) ≤ D * (t₂ - t₁) := by
          have hnn : 0 ≤ |γ| * Kcub * (t₂ - t₁) :=
            mul_nonneg (mul_nonneg (abs_nonneg _) hKcub_nn) (sub_nonneg.2 ht₁₂)
          dsimp only [D]; nlinarith [sq_nonneg Rb]
        exact hle3.trans hsmall
      calc |γ| * ‖∫ τ in t₁..t.1, _‖
          ≤ |γ| * (Kcub * Rb ^ 3 * |t.1 - t₁|) := mul_le_mul_of_nonneg_left hint (abs_nonneg _)
        _ ≤ |γ| * (Kcub * Rb ^ 3 * (t₂ - t₁)) := by gcongr
        _ = (|γ| * Kcub * Rb ^ 2 * (t₂ - t₁)) * Rb := by ring
        _ ≤ (1 / 2) * Rb := mul_le_mul_of_nonneg_right h1 hRb_nn
        _ = Rb / 2 := by ring
    exact (norm_add_le _ _).trans
      (by rw [norm_analyticSchrodinger]; dsimp only [Rb] at *; linarith)
  have hlip : LipschitzOnWith (1 / 2 : ℝ≥0)
      (analyticDuhamelFrom hR hσ' sgn γ t₁ t₂ ht₁₂ v₁) S :=
    lipschitzOnWith_iff_dist_le_mul.2 fun u hu v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hu hv
      rw [ContinuousMap.dist_le (by positivity)]; intro t
      have hg (w : C(Set.Icc t₁ t₂, AnalyticCircleSobolev R σ')) :
          IntervalIntegrable (fun τ : ℝ ↦ analyticSchrodinger (-(sgn * τ))
            (analyticCubic hR hσ' (w (Set.projIcc t₁ t₂ ht₁₂ τ)))) volume t₁ t.1 :=
        (continuous_analyticSchrodinger_uncurry.comp
          (((continuous_const (y := sgn)).mul continuous_id).neg.prodMk
            ((continuous_analyticCubic hR hσ').comp
              (w.continuous.comp continuous_projIcc)))).intervalIntegrable _ _
      have hdiff : analyticDuhamelFrom hR hσ' sgn γ t₁ t₂ ht₁₂ v₁ u t -
            analyticDuhamelFrom hR hσ' sgn γ t₁ t₂ ht₁₂ v₁ v t =
          (Complex.I * ((sgn * γ : ℝ) : ℂ)) • analyticSchrodinger (sgn * t.1)
            (∫ τ in t₁..t.1, analyticSchrodinger (-(sgn * τ))
              (analyticCubic hR hσ' (u (Set.projIcc t₁ t₂ ht₁₂ τ)) -
                analyticCubic hR hσ' (v (Set.projIcc t₁ t₂ ht₁₂ τ)))) := by
        simp only [analyticDuhamelFrom, ContinuousMap.coe_mk, add_sub_add_left_eq_sub, ← smul_sub,
          ← map_sub, ← intervalIntegral.integral_sub (hg u) (hg v)]
      rw [dist_eq_norm, hdiff, norm_smul, hnorm_I, norm_analyticSchrodinger]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun τ ↦
          analyticSchrodinger (-(sgn * τ)) (analyticCubic hR hσ' (u (Set.projIcc t₁ t₂ ht₁₂ τ)) -
            analyticCubic hR hσ' (v (Set.projIcc t₁ t₂ ht₁₂ τ))))
        (a := t₁) (b := t.1) (C := Kcub * (3 * Rb ^ 2) * dist u v) fun τ _ ↦ by
          rw [norm_analyticSchrodinger]
          have huτ : ‖u (Set.projIcc t₁ t₂ ht₁₂ τ)‖ ≤ Rb :=
            (ContinuousMap.norm_coe_le_norm u _).trans hu
          have hvτ : ‖v (Set.projIcc t₁ t₂ ht₁₂ τ)‖ ≤ Rb :=
            (ContinuousMap.norm_coe_le_norm v _).trans hv
          have hdτ : ‖u (Set.projIcc t₁ t₂ ht₁₂ τ) - v (Set.projIcc t₁ t₂ ht₁₂ τ)‖ ≤ dist u v := by
            rw [dist_eq_norm]; exact ContinuousMap.norm_coe_le_norm (u - v) _
          calc ‖analyticCubic hR hσ' (u (Set.projIcc t₁ t₂ ht₁₂ τ)) -
                analyticCubic hR hσ' (v (Set.projIcc t₁ t₂ ht₁₂ τ))‖
              ≤ Kcub * (‖u (Set.projIcc t₁ t₂ ht₁₂ τ)‖ ^ 2 +
                  ‖u (Set.projIcc t₁ t₂ ht₁₂ τ)‖ * ‖v (Set.projIcc t₁ t₂ ht₁₂ τ)‖ +
                  ‖v (Set.projIcc t₁ t₂ ht₁₂ τ)‖ ^ 2) *
                  ‖u (Set.projIcc t₁ t₂ ht₁₂ τ) - v (Set.projIcc t₁ t₂ ht₁₂ τ)‖ :=
                norm_analyticCubic_sub_le hR hσ' _ _
            _ ≤ Kcub * (Rb ^ 2 + Rb * Rb + Rb ^ 2) * dist u v := by gcongr
            _ = Kcub * (3 * Rb ^ 2) * dist u v := by ring
      have hdt : |t.1 - t₁| ≤ t₂ - t₁ := by
        rw [abs_of_nonneg (sub_nonneg.2 t.2.1)]; exact sub_le_sub_right t.2.2 t₁
      calc |γ| * ‖∫ τ in t₁..t.1, _‖
          ≤ |γ| * (Kcub * (3 * Rb ^ 2) * dist u v * |t.1 - t₁|) :=
            mul_le_mul_of_nonneg_left hint (abs_nonneg _)
        _ ≤ |γ| * (Kcub * (3 * Rb ^ 2) * dist u v * (t₂ - t₁)) := by gcongr
        _ = (D * (t₂ - t₁)) * dist u v := by dsimp only [D]; ring
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u v :=
          mul_le_mul_of_nonneg_right (by simpa using hsmall) dist_nonneg
  have hcontr : ContractingWith (1 / 2 : ℝ≥0)
      (hself.restrict (analyticDuhamelFrom hR hσ' sgn γ t₁ t₂ ht₁₂ v₁) S S) :=
    ⟨by norm_num, fun x y ↦ hlip x.2 y.2⟩
  obtain ⟨u, huS, hfix, _⟩ := ContractingWith.exists_fixedPoint'
    (s := S) Metric.isClosed_closedBall.isComplete hself hcontr
    (x := (0 : C(Set.Icc t₁ t₂, AnalyticCircleSobolev R σ')))
    (Metric.mem_closedBall_self hRb_nn) (edist_ne_top _ _)
  rw [Metric.mem_closedBall, dist_zero_right] at huS
  exact ⟨u, hfix.symm, fun t ↦ (ContinuousMap.norm_coe_le_norm u t).trans huS⟩

private theorem glue_analyticDuhamelFrom {R σ' sgn γ t₁ t₂ : ℝ}
    (hR : 1 / 2 < R) (hσ' : 0 ≤ σ') (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    {u₀ : AnalyticCircleSobolev R σ'}
    {u₁ : C(Set.Icc 0 t₁, AnalyticCircleSobolev R σ')}
    {u₂ : C(Set.Icc t₁ t₂, AnalyticCircleSobolev R σ')}
    (hu₁ : u₁ = analyticDuhamel hR hσ' sgn γ t₁ ht₁ u₀ u₁)
    (hu₂ : u₂ = analyticDuhamelFrom hR hσ' sgn γ t₁ t₂ ht₁₂ (u₁ ⟨t₁, ht₁, le_rfl⟩) u₂) :
    let ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
    ∃ u : C(Set.Icc 0 t₂, AnalyticCircleSobolev R σ'),
      u = analyticDuhamel hR hσ' sgn γ t₂ ht₂ u₀ u ∧
      (∀ t : Set.Icc 0 t₁, u ⟨t.1, t.2.1, t.2.2.trans ht₁₂⟩ = u₁ t) ∧
      (∀ t : Set.Icc t₁ t₂, u ⟨t.1, ht₁.trans t.2.1, t.2.2⟩ = u₂ t) := by
  intro ht₂
  have hjoint : u₁ ⟨t₁, ht₁, le_rfl⟩ = u₂ ⟨t₁, le_rfl, ht₁₂⟩ := by
    have he := congrArg (fun f : C(Set.Icc t₁ t₂, AnalyticCircleSobolev R σ') ↦
      f ⟨t₁, le_rfl, ht₁₂⟩) hu₂
    simpa [analyticDuhamelFrom] using he.symm
  let u : C(Set.Icc 0 t₂, AnalyticCircleSobolev R σ') :=
    { toFun t := if t.1 ≤ t₁ then u₁ (Set.projIcc 0 t₁ ht₁ t.1) else u₂ (Set.projIcc t₁ t₂ ht₁₂ t.1)
      continuous_toFun := Continuous.if_le (u₁.continuous.comp (continuous_projIcc.comp
        continuous_subtype_val)) (u₂.continuous.comp (continuous_projIcc.comp
          continuous_subtype_val)) continuous_subtype_val continuous_const fun t ht ↦ by
        rw [ht, Set.projIcc_right ht₁, Set.projIcc_left ht₁₂, hjoint] }
  have hu_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ t₁) :
      u ⟨t, ht0, ht1.trans ht₁₂⟩ = u₁ ⟨t, ht0, ht1⟩ := by
    dsimp only [u, ContinuousMap.coe_mk]
    split_ifs
    rw [Set.projIcc_of_mem ht₁ ⟨ht0, ht1⟩]
  have hu_ge (t : ℝ) (ht1 : t₁ ≤ t) (ht2 : t ≤ t₂) :
      u ⟨t, ht₁.trans ht1, ht2⟩ = u₂ ⟨t, ht1, ht2⟩ := by
    dsimp only [u, ContinuousMap.coe_mk]
    split_ifs with h_le
    · have heq : t = t₁ := le_antisymm h_le ht1
      subst heq; rw [Set.projIcc_right ht₁, hjoint]
    · rw [Set.projIcc_of_mem ht₁₂ ⟨ht1, ht2⟩]
  refine ⟨u, ?_, fun t ↦ hu_le t.1 t.2.1 t.2.2, fun t ↦ hu_ge t.1 t.2.1 t.2.2⟩
  ext t k
  have hu_eq : u t = analyticDuhamel hR hσ' sgn γ t₂ ht₂ u₀ u t := by
    rcases le_or_gt t.1 t₁ with hle | hgt
    · have h1 := congrArg (fun f : C(Set.Icc 0 t₁, AnalyticCircleSobolev R σ') ↦
        f ⟨t.1, t.2.1, hle⟩) hu₁
      have hI : ∫ s in (0 : ℝ)..t.1, analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u₁ (Set.projIcc 0 t₁ ht₁ s))) =
          ∫ s in (0 : ℝ)..t.1, analyticSchrodinger (-(sgn * s))
            (analyticCubic hR hσ' (u (Set.projIcc 0 t₂ ht₂ s))) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le t.2.1] at hs
          have hs1 : s ≤ t₁ := hs.2.trans hle
          rw [Set.projIcc_of_mem ht₂ ⟨hs.1, hs1.trans ht₁₂⟩, Set.projIcc_of_mem ht₁ ⟨hs.1, hs1⟩,
            hu_le s hs.1 hs1]
      rw [hu_le t.1 t.2.1 hle, h1, analyticDuhamel_apply, analyticDuhamel_apply, hI]
    · have h1 := congrArg (fun f : C(Set.Icc 0 t₁, AnalyticCircleSobolev R σ') ↦
        f ⟨t₁, ht₁, le_rfl⟩) hu₁
      have h2 := congrArg (fun f : C(Set.Icc t₁ t₂, AnalyticCircleSobolev R σ') ↦
        f ⟨t.1, hgt.le, t.2.2⟩) hu₂
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u (Set.projIcc 0 t₂ ht₂ s)))) volume 0 t₁ :=
        (continuous_analyticSchrodinger_uncurry.comp
          (((continuous_const (y := sgn)).mul continuous_id).neg.prodMk
            ((continuous_analyticCubic hR hσ').comp
              (u.continuous.comp continuous_projIcc)))).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u (Set.projIcc 0 t₂ ht₂ s)))) volume t₁ t.1 :=
        (continuous_analyticSchrodinger_uncurry.comp
          (((continuous_const (y := sgn)).mul continuous_id).neg.prodMk
            ((continuous_analyticCubic hR hσ').comp
              (u.continuous.comp continuous_projIcc)))).intervalIntegrable _ _
      have hI1 : ∫ s in (0 : ℝ)..t₁, analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u₁ (Set.projIcc 0 t₁ ht₁ s))) =
          ∫ s in (0 : ℝ)..t₁, analyticSchrodinger (-(sgn * s))
            (analyticCubic hR hσ' (u (Set.projIcc 0 t₂ ht₂ s))) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le ht₁] at hs
          rw [Set.projIcc_of_mem ht₁ hs, Set.projIcc_of_mem ht₂ ⟨hs.1, hs.2.trans ht₁₂⟩,
            hu_le s hs.1 hs.2]
      have hI2 : ∫ s in t₁..t.1, analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u₂ (Set.projIcc t₁ t₂ ht₁₂ s))) =
          ∫ s in t₁..t.1, analyticSchrodinger (-(sgn * s))
            (analyticCubic hR hσ' (u (Set.projIcc 0 t₂ ht₂ s))) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hgt.le] at hs
          rw [Set.projIcc_of_mem ht₁₂ ⟨hs.1, hs.2.trans t.2.2⟩,
            Set.projIcc_of_mem ht₂ ⟨ht₁.trans hs.1, hs.2.trans t.2.2⟩,
            hu_ge s hs.1 (hs.2.trans t.2.2)]
      rw [hu_ge t.1 hgt.le t.2.2, h2]
      dsimp only [analyticDuhamelFrom, ContinuousMap.coe_mk] at h1 ⊢
      rw [analyticDuhamel_apply] at h1 ⊢
      rw [h1, map_add, map_smul, ← analyticSchrodinger_add, ← analyticSchrodinger_add,
        show sgn * (t.1 - t₁) + sgn * t₁ = sgn * t.1 by ring, hI1, hI2, add_assoc, ← smul_add,
        ← map_add, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  exact congrArg (fun v : AnalyticCircleSobolev R σ' ↦ v.coeff k) hu_eq

private theorem inclusion_analyticDuhamel {R ρ₁ ρ₂ sgn γ t₁ : ℝ}
    (hR : 1 / 2 < R) (hρ₂ : 0 ≤ ρ₂) (hρ₂₁ : ρ₂ ≤ ρ₁) (ht₁ : 0 ≤ t₁)
    {v₀ : AnalyticCircleSobolev R ρ₁}
    {u : C(Set.Icc 0 t₁, AnalyticCircleSobolev R ρ₁)}
    (hu : u = analyticDuhamel hR (hρ₂.trans hρ₂₁) sgn γ t₁ ht₁ v₀ u) :
    let inc : AnalyticCircleSobolev R ρ₁ →L[ℂ] AnalyticCircleSobolev R ρ₂ :=
      AnalyticCircleSobolev.inclusion le_rfl hρ₂₁
    let u' : C(Set.Icc 0 t₁, AnalyticCircleSobolev R ρ₂) :=
      { toFun t := inc (u t), continuous_toFun := inc.continuous.comp u.continuous }
    u' = analyticDuhamel hR hρ₂ sgn γ t₁ ht₁ (inc v₀) u' := by
  intro inc u'; ext t k
  have ht := congrArg (fun f : C(Set.Icc 0 t₁, AnalyticCircleSobolev R ρ₁) ↦ f t) hu
  have hg : IntervalIntegrable (fun s : ℝ ↦ analyticSchrodinger (-(sgn * s))
      (analyticCubic hR (hρ₂.trans hρ₂₁) (u (Set.projIcc 0 t₁ ht₁ s)))) volume 0 t.1 :=
    (continuous_analyticSchrodinger_uncurry.comp
      (((continuous_const (y := sgn)).mul continuous_id).neg.prodMk
        ((continuous_analyticCubic hR (hρ₂.trans hρ₂₁)).comp
          (u.continuous.comp continuous_projIcc)))).intervalIntegrable _ _
  have hint_comm := (inc.restrictScalars ℝ).intervalIntegral_comp_comm hg
  dsimp only [ContinuousLinearMap.coe_restrictScalars'] at hint_comm
  have hI : inc (∫ s in (0 : ℝ)..t.1, analyticSchrodinger (-(sgn * s))
      (analyticCubic hR (hρ₂.trans hρ₂₁) (u (Set.projIcc 0 t₁ ht₁ s)))) =
      ∫ s in (0 : ℝ)..t.1, analyticSchrodinger (-(sgn * s))
        (analyticCubic hR hρ₂ (u' (Set.projIcc 0 t₁ ht₁ s))) := by
    rw [← hint_comm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [inclusion_analyticSchrodinger, inclusion_analyticCubic hR le_rfl hρ₂ hρ₂₁]
    rfl
  have h1 : u' t = analyticDuhamel hR hρ₂ sgn γ t₁ ht₁ (inc v₀) u' t := by
    change inc (u t) = _; rw [ht]
    rw [analyticDuhamel_apply, analyticDuhamel_apply, map_add, map_smul,
      inclusion_analyticSchrodinger, inclusion_analyticSchrodinger, hI]
  exact congrArg (fun v : AnalyticCircleSobolev R ρ₂ ↦ v.coeff k) h1

private theorem analyticDuhamel_zero_unique {R sgn γ t₁ : ℝ}
    (hR : 1 / 2 < R) (ht₁ : 0 ≤ t₁) (hsgn : |sgn| = 1) (v₀ : AnalyticCircleSobolev R 0)
    {u₁ u₂ : C(Set.Icc 0 t₁, AnalyticCircleSobolev R 0)}
    (hu₁ : u₁ = analyticDuhamel hR le_rfl sgn γ t₁ ht₁ v₀ u₁)
    (hu₂ : u₂ = analyticDuhamel hR le_rfl sgn γ t₁ ht₁ v₀ u₂) : u₁ = u₂ := by
  let Kcub : ℝ := (2 * Real.pi)⁻¹ * mulAnalyticConst R R ^ 2
  have hKcub_nn : 0 ≤ Kcub := by have := mulAnalyticConst_pos R hR; positivity
  let B : ℝ := max ‖u₁‖ ‖u₂‖
  have hB_nn : 0 ≤ B := le_max_of_le_left (norm_nonneg u₁)
  let K_gr : ℝ := |γ| * Kcub * (3 * B ^ 2)
  have hK_gr_nn : 0 ≤ K_gr := by positivity
  let d : ℝ → AnalyticCircleSobolev R 0 :=
    fun s ↦ u₁ (Set.projIcc 0 t₁ ht₁ s) - u₂ (Set.projIcc 0 t₁ ht₁ s)
  have hd_cont : Continuous d :=
    (u₁.continuous.comp continuous_projIcc).sub (u₂.continuous.comp continuous_projIcc)
  have hg (w : C(Set.Icc 0 t₁, AnalyticCircleSobolev R 0)) (t : ℝ) :
      IntervalIntegrable (fun s : ℝ ↦ analyticSchrodinger (-(sgn * s))
        (analyticCubic hR le_rfl (w (Set.projIcc 0 t₁ ht₁ s)))) volume 0 t :=
    (continuous_analyticSchrodinger_uncurry.comp
      (((continuous_const (y := sgn)).mul continuous_id).neg.prodMk
        ((continuous_analyticCubic hR le_rfl).comp
          (w.continuous.comp continuous_projIcc)))).intervalIntegrable _ _
  have hint_le : ∀ t ∈ Set.Icc 0 t₁, ‖d t‖ ≤ 0 + ∫ s in (0 : ℝ)..t, (K_gr * ‖d s‖ + 0) := by
    intro t ht
    have h1 := congrArg (fun f : C(Set.Icc 0 t₁, AnalyticCircleSobolev R 0) ↦ f ⟨t, ht⟩) hu₁
    have h2 := congrArg (fun f : C(Set.Icc 0 t₁, AnalyticCircleSobolev R 0) ↦ f ⟨t, ht⟩) hu₂
    have hdiff : d t = (Complex.I * ((sgn * γ : ℝ) : ℂ)) • analyticSchrodinger (sgn * t)
        (∫ s in (0 : ℝ)..t, analyticSchrodinger (-(sgn * s))
          (analyticCubic hR le_rfl (u₁ (Set.projIcc 0 t₁ ht₁ s)) -
            analyticCubic hR le_rfl (u₂ (Set.projIcc 0 t₁ ht₁ s)))) := by
      dsimp only [d]; rw [Set.projIcc_of_mem ht₁ ht]
      conv_lhs => rw [h1, h2]
      simp only [analyticDuhamel_apply, add_sub_add_left_eq_sub, ← smul_sub,
        ← map_sub, ← intervalIntegral.integral_sub (hg u₁ t) (hg u₂ t)]
    have hnorm_smul : ‖Complex.I * ((sgn * γ : ℝ) : ℂ)‖ = |γ| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn,
        one_mul]
    have hnorm_I : ‖(Complex.I * ((sgn * γ : ℝ) : ℂ)) • analyticSchrodinger (sgn * t)
        (∫ s in (0 : ℝ)..t, analyticSchrodinger (-(sgn * s))
          (analyticCubic hR le_rfl (u₁ (Set.projIcc 0 t₁ ht₁ s)) -
            analyticCubic hR le_rfl (u₂ (Set.projIcc 0 t₁ ht₁ s))))‖ =
        |γ| * ‖∫ s in (0 : ℝ)..t, analyticSchrodinger (-(sgn * s))
          (analyticCubic hR le_rfl (u₁ (Set.projIcc 0 t₁ ht₁ s)) -
            analyticCubic hR le_rfl (u₂ (Set.projIcc 0 t₁ ht₁ s)))‖ := by
      rw [norm_smul, hnorm_smul, norm_analyticSchrodinger]
    have hcont_diff : Continuous fun s : ℝ ↦ analyticSchrodinger (-(sgn * s))
        (analyticCubic hR le_rfl (u₁ (Set.projIcc 0 t₁ ht₁ s)) -
          analyticCubic hR le_rfl (u₂ (Set.projIcc 0 t₁ ht₁ s))) :=
      continuous_analyticSchrodinger_uncurry.comp
        (((continuous_const (y := sgn)).mul continuous_id).neg.prodMk
          (((continuous_analyticCubic hR le_rfl).comp (u₁.continuous.comp continuous_projIcc)).sub
            ((continuous_analyticCubic hR le_rfl).comp (u₂.continuous.comp continuous_projIcc))))
    rw [hdiff, zero_add, hnorm_I]
    refine (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm ht.1) (abs_nonneg _)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1
      ((continuous_const.mul hcont_diff.norm).intervalIntegrable _ _)
      (((continuous_const.mul hd_cont.norm).add continuous_const).intervalIntegrable _ _)
      fun s _ ↦ ?_
    rw [norm_analyticSchrodinger, add_zero]
    have h1s : ‖u₁ (Set.projIcc 0 t₁ ht₁ s)‖ ≤ B :=
      (ContinuousMap.norm_coe_le_norm u₁ _).trans (le_max_left _ _)
    have h2s : ‖u₂ (Set.projIcc 0 t₁ ht₁ s)‖ ≤ B :=
      (ContinuousMap.norm_coe_le_norm u₂ _).trans (le_max_right _ _)
    have hquad : ‖u₁ (Set.projIcc 0 t₁ ht₁ s)‖ ^ 2 +
        ‖u₁ (Set.projIcc 0 t₁ ht₁ s)‖ * ‖u₂ (Set.projIcc 0 t₁ ht₁ s)‖ +
        ‖u₂ (Set.projIcc 0 t₁ ht₁ s)‖ ^ 2 ≤ 3 * B ^ 2 := by
      nlinarith [norm_nonneg (u₁ (Set.projIcc 0 t₁ ht₁ s)),
        norm_nonneg (u₂ (Set.projIcc 0 t₁ ht₁ s))]
    have hcub : ‖analyticCubic hR le_rfl (u₁ (Set.projIcc 0 t₁ ht₁ s)) -
          analyticCubic hR le_rfl (u₂ (Set.projIcc 0 t₁ ht₁ s))‖ ≤
        Kcub * (3 * B ^ 2) * ‖d s‖ :=
      (norm_analyticCubic_sub_le hR le_rfl _ _).trans (by dsimp only [Kcub, d]; gcongr)
    exact (mul_le_mul_of_nonneg_left hcub (abs_nonneg _)).trans_eq (by dsimp only [K_gr]; ring)
  have hgr := norm_le_gronwallBound_of_integral_le ht₁ hK_gr_nn hd_cont.continuousOn hint_le
  ext t k
  have ht := hgr t.1 t.2
  rw [gronwallBound_ε0, zero_mul] at ht
  have hd0 : d t.1 = 0 := norm_le_zero_iff.1 ht
  dsimp only [d] at hd0; rw [Set.projIcc_of_mem ht₁ t.2] at hd0
  exact congrArg (fun v : AnalyticCircleSobolev R 0 ↦ v.coeff k) (sub_eq_zero.1 hd0)

private theorem exists_analyticDuhamel_strip_halving {r s σ sgn γ T₀ B₀ : ℝ}
    (hs : 1 / 2 < s) (hσ : 0 < σ) (hT₀ : 0 ≤ T₀) (_hB₀ : 0 ≤ B₀) (hsgn : |sgn| = 1)
    {φ₀ : AnalyticCircleSobolev s σ} (hφ₀ : ‖φ₀‖ ≤ B₀) :
    let R := max r 3
    let M : ℝ := max (nlsSobolevBound r s σ γ T₀ B₀) 1
    let Kcub : ℝ := (2 * Real.pi)⁻¹ * mulAnalyticConst R R ^ 2
    let t_step : ℝ := (2 * (|γ| * Kcub * (3 * (4 * M) ^ 2) + 1))⁻¹
    let K_step : ℕ := ⌈T₀ / t_step⌉₊
    let m₀ : ℕ := ⌈expStripLiftConst s R σ (σ / 2) * max B₀ 0 / M⌉₊
    let σ' : ℝ := (σ / 2) / (2 : ℝ) ^ m₀ / (2 : ℝ) ^ K_step
    0 < σ' ∧ σ' < σ ∧
      ∃ u : C(Set.Icc 0 T₀, AnalyticCircleSobolev R σ'),
        u = analyticDuhamel (by linarith [le_max_right r 3])
          (by positivity : 0 ≤ σ') sgn γ T₀ hT₀
          (expStripLift s R (by
            have h1 : (σ / 2) / (2 : ℝ) ^ m₀ / (2 : ℝ) ^ K_step ≤ σ / 2 :=
              (div_pow_two_le (by positivity) K_step).trans (div_pow_two_le (by positivity) m₀)
            linarith) φ₀) u ∧
        ∀ t : Set.Icc 0 T₀, ‖u t‖ ≤ 4 * M := by
  intro R M Kcub t_step K_step m₀ σ'
  have hR : 1 / 2 < R := by linarith [le_max_right r 3]
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have ht_step_pos : 0 < t_step := by
    have := (mulAnalyticConst_pos R hR).le; dsimp only [t_step, Kcub]; positivity
  let ρ₀ : ℝ := (σ / 2) / (2 : ℝ) ^ m₀
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hρ₀_le : ρ₀ ≤ σ / 2 := div_pow_two_le (by positivity) m₀
  have hσ'_pos : 0 < σ' := by positivity
  have hσ'_lt : σ' < σ := by
    have : σ' ≤ ρ₀ := div_pow_two_le hρ₀_pos.le K_step; linarith
  obtain ⟨uSob, huSob, hbSob⟩ := exists_analyticDuhamel_sobolev (r := r) (γ := γ) hs hσ hT₀ hsgn φ₀
  have hbSob_M : ∀ t : Set.Icc 0 T₀, ‖uSob t‖ ≤ M := fun t ↦
    (hbSob t).trans ((nlsSobolevBound_mono_norm r s σ γ T₀ hφ₀).trans (le_max_left _ _))
  have hinit_sob : ‖expToSobolevLift s R hσ φ₀‖ ≤ M := by
    have he := congrArg (fun f : C(Set.Icc 0 T₀, AnalyticCircleSobolev R 0) ↦
      f ⟨0, le_rfl, hT₀⟩) huSob
    have he0 : uSob ⟨0, le_rfl, hT₀⟩ = expToSobolevLift s R hσ φ₀ := by
      simpa [analyticDuhamel_apply] using he
    rw [← he0]; exact hbSob_M ⟨0, le_rfl, hT₀⟩
  have hm₀_bd : expStripLiftConst s R σ (σ / 2) * max B₀ 0 ≤ M * (2 : ℝ) ^ (2 ^ m₀) := by
    have hm1 : expStripLiftConst s R σ (σ / 2) * max B₀ 0 / M ≤ (m₀ : ℝ) := Nat.le_ceil _
    have hm2 : (m₀ : ℝ) ≤ (2 : ℝ) ^ (2 ^ m₀) := by
      have h1 : m₀ ≤ 2 ^ m₀ := Nat.lt_two_pow_self.le
      have h2 : 2 ^ m₀ ≤ 2 ^ (2 ^ m₀) := Nat.lt_two_pow_self.le
      exact_mod_cast h1.trans h2
    rw [mul_comm M _]; exact (div_le_iff₀ hM).1 (hm1.trans hm2)
  let u_half : AnalyticCircleSobolev R (σ / 2) := expStripLift s R (by linarith) φ₀
  have hu_half_0 :
      ‖AnalyticCircleSobolev.inclusion le_rfl (by linarith : 0 ≤ σ / 2) u_half‖ ≤ M := by
    rwa [show AnalyticCircleSobolev.inclusion le_rfl (by linarith : 0 ≤ σ / 2) u_half =
        expToSobolevLift s R hσ φ₀ from by
      ext k; simp [u_half, AnalyticCircleSobolev.coeff_inclusion, coeff_expStripLift,
        coeff_expToSobolevLift]]
  have hu_half_bd : ‖u_half‖ ≤ M * (2 : ℝ) ^ (2 ^ m₀) :=
    (norm_expStripLift_le s R (by linarith) φ₀).trans (by
      have hc := (expStripLiftConst_pos s R σ (σ / 2)).le
      exact (mul_le_mul_of_nonneg_left (hφ₀.trans (le_max_left _ _)) hc).trans hm₀_bd)
  have hρ₀_bd : ‖expStripLift s R (by linarith : ρ₀ < σ) φ₀‖ ≤ 2 * M := by
    have heq : expStripLift s R (by linarith : ρ₀ < σ) φ₀ =
        AnalyticCircleSobolev.inclusion le_rfl (div_pow_two_le (by positivity) m₀) u_half := by
      ext k; simp [u_half, AnalyticCircleSobolev.coeff_inclusion, coeff_expStripLift]
    rw [heq]
    exact norm_inclusion_div_pow_two_le hM.le m₀ (by positivity) u_half hu_half_0 hu_half_bd
  have hstep_ind : ∀ n : ℕ,
      let ρn : ℝ := ρ₀ / (2 : ℝ) ^ n
      let tn : ℝ := min T₀ ((n : ℝ) * t_step)
      have htn : 0 ≤ tn := le_min hT₀ (by positivity)
      have hρn : 0 ≤ ρn := by positivity
      have hρnσ : ρn < σ := by
        have : ρn ≤ ρ₀ := div_pow_two_le hρ₀_pos.le n; linarith
      ∃ w : C(Set.Icc 0 tn, AnalyticCircleSobolev R ρn),
        w = analyticDuhamel hR hρn sgn γ tn htn (expStripLift s R hρnσ φ₀) w ∧
        ∀ t : Set.Icc 0 tn, ‖w t‖ ≤ 4 * M := by
    intro n; induction n with
    | zero =>
      dsimp only
      have htn : 0 ≤ min T₀ (((0 : ℕ) : ℝ) * t_step) := le_min hT₀ (by positivity)
      have hρ0 : 0 ≤ ρ₀ / (2 : ℝ) ^ 0 := by positivity
      have hρ0σ : ρ₀ / (2 : ℝ) ^ 0 < σ := by simp [hρ₀_le.trans_lt (half_lt_self hσ)]
      have heq0 : min T₀ ((0 : ℕ) * t_step) = 0 := by simp [hT₀]
      have hv0 : ‖expStripLift s R hρ0σ φ₀‖ ≤ 2 * M := by
        have h_eq : ∀ {σ₁ σ₂ : ℝ} (heq : σ₁ = σ₂) (u₁ : AnalyticCircleSobolev R σ₁)
            (u₂ : AnalyticCircleSobolev R σ₂), (∀ k, u₁.coeff k = u₂.coeff k) →
            ‖u₁‖ = ‖u₂‖ := by
          rintro _ _ rfl u₁ u₂ h
          have hu : u₁ = u₂ := by ext k; exact h k
          rw [hu]
        rw [h_eq (by ring : ρ₀ / (2 : ℝ) ^ 0 = ρ₀) _ (expStripLift s R (by linarith : ρ₀ < σ) φ₀)
          fun k ↦ by simp [coeff_expStripLift]]
        exact hρ₀_bd
      obtain ⟨u, hu, hb⟩ := exists_analyticDuhamelFrom_step (t₁ := 0)
        (t₂ := min T₀ ((0 : ℕ) * t_step)) hR hρ0 htn hsgn hM.le
        (by rw [heq0, sub_zero]; exact ht_step_pos.le) hv0
      rw [← analyticDuhamel_eq_analyticDuhamelFrom] at hu
      exact ⟨u, hu, hb⟩
    | succ n ih =>
      dsimp only
      let ρn : ℝ := ρ₀ / (2 : ℝ) ^ n
      let ρn1 : ℝ := ρ₀ / (2 : ℝ) ^ (n + 1)
      let t1 : ℝ := min T₀ ((n : ℝ) * t_step)
      let t2 : ℝ := min T₀ (((n + 1 : ℕ) : ℝ) * t_step)
      have ht1 : 0 ≤ t1 := le_min hT₀ (by positivity)
      have ht2 : 0 ≤ t2 := le_min hT₀ (by positivity)
      have hρn : 0 ≤ ρn := by positivity
      have hρn1 : 0 ≤ ρn1 := by positivity
      have hρnσ : ρn < σ := by
        have : ρn ≤ ρ₀ := div_pow_two_le hρ₀_pos.le n; linarith
      have hρn1σ : ρn1 < σ := by
        have : ρn1 ≤ ρ₀ := div_pow_two_le hρ₀_pos.le (n + 1); linarith
      obtain ⟨w₁, hw₁, hb₁⟩ := ih
      have ht12 : t1 ≤ t2 := min_le_min_left T₀ (by push_cast; nlinarith)
      have hdt : t2 - t1 ≤ t_step := by
        dsimp only [t1, t2]
        rcases le_total T₀ ((n : ℝ) * t_step) with h1 | h1
        · rw [min_eq_left h1, min_eq_left (by push_cast; nlinarith), sub_self]; exact ht_step_pos.le
        · rw [min_eq_right h1]
          have h2 : min T₀ (((n + 1 : ℕ) : ℝ) * t_step) ≤ ((n + 1 : ℕ) : ℝ) * t_step :=
            min_le_right _ _
          push_cast at h2 ⊢; linarith
      have hρn1_le : ρn1 ≤ ρn :=
        div_le_div_of_nonneg_left hρ₀_pos.le (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
      let inc_half : AnalyticCircleSobolev R ρn →L[ℂ] AnalyticCircleSobolev R ρn1 :=
        AnalyticCircleSobolev.inclusion le_rfl hρn1_le
      let w₁' : C(Set.Icc 0 t1, AnalyticCircleSobolev R ρn1) :=
        { toFun t := inc_half (w₁ t), continuous_toFun := inc_half.continuous.comp w₁.continuous }
      have hw₁' := inclusion_analyticDuhamel hR hρn1 hρn1_le ht1 hw₁
      have hinit_eq : inc_half (expStripLift s R hρnσ φ₀) = expStripLift s R hρn1σ φ₀ := by
        ext k; simp [inc_half, AnalyticCircleSobolev.coeff_inclusion, coeff_expStripLift]
      change w₁' = analyticDuhamel hR hρn1 sgn γ t1 ht1 (inc_half (expStripLift s R hρnσ φ₀)) w₁'
        at hw₁'
      rw [hinit_eq] at hw₁'
      have hb₁' : ∀ t : Set.Icc 0 t1, ‖w₁' t‖ ≤ 4 * M := fun t ↦
        (AnalyticCircleSobolev.norm_inclusion_le le_rfl hρn1_le (w₁ t)).trans (hb₁ t)
      let inc₀ : AnalyticCircleSobolev R ρn →L[ℂ] AnalyticCircleSobolev R 0 :=
        AnalyticCircleSobolev.inclusion le_rfl hρn
      let w₁_0 : C(Set.Icc 0 t1, AnalyticCircleSobolev R 0) :=
        { toFun t := inc₀ (w₁ t), continuous_toFun := inc₀.continuous.comp w₁.continuous }
      have hw₁_0 := inclusion_analyticDuhamel hR le_rfl hρn ht1 hw₁
      have hinit0 : inc₀ (expStripLift s R hρnσ φ₀) = expToSobolevLift s R hσ φ₀ := by
        ext k; simp [inc₀, AnalyticCircleSobolev.coeff_inclusion, coeff_expStripLift,
          coeff_expToSobolevLift]
      change w₁_0 = analyticDuhamel hR le_rfl sgn γ t1 ht1 (inc₀ (expStripLift s R hρnσ φ₀)) w₁_0
        at hw₁_0
      rw [hinit0] at hw₁_0
      let uSob₁ : C(Set.Icc 0 t1, AnalyticCircleSobolev R 0) :=
        { toFun t := uSob ⟨t.1, t.2.1, t.2.2.trans (min_le_left _ _)⟩
          continuous_toFun := uSob.continuous.comp
            (continuous_subtype_val.subtype_mk fun t ↦ ⟨t.2.1, t.2.2.trans (min_le_left _ _)⟩) }
      have huSob₁ : uSob₁ = analyticDuhamel hR le_rfl sgn γ t1 ht1
          (expToSobolevLift s R hσ φ₀) uSob₁ := by
        ext t k
        have he := congrArg (fun f : C(Set.Icc 0 T₀, AnalyticCircleSobolev R 0) ↦
          f ⟨t.1, t.2.1, t.2.2.trans (min_le_left _ _)⟩) huSob
        have hI : ∫ s in (0 : ℝ)..t.1, analyticSchrodinger (-(sgn * s))
            (analyticCubic hR le_rfl (uSob (Set.projIcc 0 T₀ hT₀ s))) =
            ∫ s in (0 : ℝ)..t.1, analyticSchrodinger (-(sgn * s))
              (analyticCubic hR le_rfl (uSob₁ (Set.projIcc 0 t1 ht1 s))) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le t.2.1] at hs
            rw [Set.projIcc_of_mem hT₀ ⟨hs.1, (hs.2.trans t.2.2).trans (min_le_left _ _)⟩,
              Set.projIcc_of_mem ht1 ⟨hs.1, hs.2.trans t.2.2⟩]
            rfl
        have hinc_t : uSob₁ t = analyticDuhamel hR le_rfl sgn γ t1 ht1
            (expToSobolevLift s R hσ φ₀) uSob₁ t := by
          dsimp only [uSob₁, ContinuousMap.coe_mk] at he ⊢
          rw [he, analyticDuhamel_apply, analyticDuhamel_apply, hI]
        exact congrArg (fun v : AnalyticCircleSobolev R 0 ↦ v.coeff k) hinc_t
      have hw0_eq : w₁_0 = uSob₁ := analyticDuhamel_zero_unique hR ht1 hsgn _ hw₁_0 huSob₁
      have hv₁_0 : ‖AnalyticCircleSobolev.inclusion le_rfl hρn (w₁ ⟨t1, ht1, le_rfl⟩)‖ ≤ M := by
        have hpt := congrArg (fun f : C(Set.Icc 0 t1, AnalyticCircleSobolev R 0) ↦
          f ⟨t1, ht1, le_rfl⟩) hw0_eq
        change AnalyticCircleSobolev.inclusion le_rfl hρn (w₁ ⟨t1, ht1, le_rfl⟩) =
          uSob ⟨t1, ht1, min_le_left _ _⟩ at hpt
        rw [hpt]; exact hbSob_M _
      have hv₁_bd : ‖w₁' ⟨t1, ht1, le_rfl⟩‖ ≤ 2 * M := by
        have hsq : ‖AnalyticCircleSobolev.inclusion le_rfl (by linarith : ρn / 2 ≤ ρn)
              (w₁ ⟨t1, ht1, le_rfl⟩)‖ ^ 2 ≤ (2 * M) ^ 2 := by
          calc ‖AnalyticCircleSobolev.inclusion le_rfl (by linarith : ρn / 2 ≤ ρn)
                  (w₁ ⟨t1, ht1, le_rfl⟩)‖ ^ 2
              ≤ ‖AnalyticCircleSobolev.inclusion le_rfl hρn (w₁ ⟨t1, ht1, le_rfl⟩)‖ *
                  ‖w₁ ⟨t1, ht1, le_rfl⟩‖ := norm_inclusion_half_strip_sq_le hρn _
            _ ≤ M * (4 * M) := by gcongr; exact hb₁ _
            _ = (2 * M) ^ 2 := by ring
        have hle2 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
        have h_eq : ∀ {σ₁ σ₂ : ℝ} (heq : σ₁ = σ₂) (u₁ : AnalyticCircleSobolev R σ₁)
            (u₂ : AnalyticCircleSobolev R σ₂), (∀ k, u₁.coeff k = u₂.coeff k) →
            ‖u₁‖ = ‖u₂‖ := by
          rintro _ _ rfl u₁ u₂ h
          have hu : u₁ = u₂ := by ext k; exact h k
          rw [hu]
        have h_norm : ‖w₁' ⟨t1, ht1, le_rfl⟩‖ =
            ‖AnalyticCircleSobolev.inclusion le_rfl (by linarith : ρn / 2 ≤ ρn)
              (w₁ ⟨t1, ht1, le_rfl⟩)‖ :=
          h_eq (by dsimp [ρn, ρn1, ρ₀]; rw [pow_succ']; ring) _ _ fun k ↦ by simp [w₁', inc_half]
        exact h_norm ▸ hle2
      obtain ⟨w₂, hw₂, hb₂⟩ := exists_analyticDuhamelFrom_step hR hρn1 ht12 hsgn hM.le hdt hv₁_bd
      obtain ⟨w, hw, hweq1, hweq2⟩ := glue_analyticDuhamelFrom hR hρn1 ht1 ht12 hw₁' hw₂
      refine ⟨w, hw, fun t ↦ ?_⟩
      rcases le_or_gt t.1 t1 with hle | hgt
      · rw [show w t = w₁' ⟨t.1, t.2.1, hle⟩ from hweq1 ⟨t.1, t.2.1, hle⟩]
        exact hb₁' ⟨t.1, t.2.1, hle⟩
      · rw [show w t = w₂ ⟨t.1, hgt.le, t.2.2⟩ from hweq2 ⟨t.1, hgt.le, t.2.2⟩]
        exact hb₂ ⟨t.1, hgt.le, t.2.2⟩
  obtain ⟨w, hw, hwb⟩ := hstep_ind K_step
  have hT_eq : min T₀ ((K_step : ℝ) * t_step) = T₀ :=
    min_eq_left ((div_le_iff₀ ht_step_pos).1 (Nat.le_ceil (T₀ / t_step)))
  have hcast : ∀ {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (heq : t₁ = t₂)
      (hσ'_le : 0 ≤ σ') (hσ'_lt : σ' < σ),
      (∃ u : C(Set.Icc 0 t₁, AnalyticCircleSobolev R σ'),
        u = analyticDuhamel hR hσ'_le sgn γ t₁ ht₁ (expStripLift s R hσ'_lt φ₀) u ∧
        ∀ t : Set.Icc 0 t₁, ‖u t‖ ≤ 4 * M) →
      ∃ u : C(Set.Icc 0 t₂, AnalyticCircleSobolev R σ'),
        u = analyticDuhamel hR hσ'_le sgn γ t₂ ht₂ (expStripLift s R hσ'_lt φ₀) u ∧
        ∀ t : Set.Icc 0 t₂, ‖u t‖ ≤ 4 * M := by
    rintro t₁ _ ht₁ _ rfl _ _ h; exact h
  refine ⟨hσ'_pos, hσ'_lt, hcast (le_min hT₀ (by positivity)) hT₀ hT_eq _ _ ⟨w, hw, hwb⟩⟩

/-- **Unconditional finite-time analytic strip persistence for 1D periodic cubic NLS**: for every
`s > 1/2`, `r > 1/2`, `σ > 0`, `T₀ ≥ 0`, `B₀ ≥ 0`, and `γ ∈ ℝ`, there exist a strip width
`0 < σ' < σ` and uniform analytic bound `B_an ≥ 0` (independent of `φ₀`) such that for every
`φ₀ ∈ AnalyticCircleSobolev s σ` with `‖φ₀‖ ≤ B₀`, the unique classical solution `φ` of
`IsTwoSidedPeriodicNLS γ T₀` with `φ(0, x) = evalPaper φ₀(x)` lifts to a continuous analytic
trajectory `φ_an : ℝ → AnalyticCircleSobolev r σ'` on `[-T₀, T₀]` satisfying `‖φ_an τ‖ ≤ B_an`,
`C¹` differentiability in `AnalyticCircleSobolev (r - 2) σ'`, and oddness preservation. -/
theorem exists_twoSidedPeriodicNLS_analytic {r s σ γ T₀ B₀ : ℝ}
    (hs : 1 / 2 < s) (hr : 1 / 2 < r) (hσ : 0 < σ) (hT₀ : 0 ≤ T₀) (hB₀ : 0 ≤ B₀) :
    ∃ (σ' B_an : ℝ) (hσ' : 0 < σ') (hσσ' : σ' < σ), 0 ≤ B_an ∧
      ∀ {φ₀ : AnalyticCircleSobolev s σ}, ‖φ₀‖ ≤ B₀ →
        ∃ (φ : ℝ → ℝ → ℂ) (φ_an : ℝ → AnalyticCircleSobolev r σ'),
          IsTwoSidedPeriodicNLS γ T₀ φ ∧
          (∀ x : ℝ, φ 0 x = evalPaper hs hσ.le φ₀ x) ∧
          (∀ ψ : ℝ → ℝ → ℂ, IsTwoSidedPeriodicNLS γ T₀ ψ →
            (∀ x : ℝ, ψ 0 x = evalPaper hs hσ.le φ₀ x) →
            ∀ τ ∈ Set.Icc (-T₀) T₀, ∀ x : ℝ, ψ τ x = φ τ x) ∧
          Continuous φ_an ∧
          φ_an 0 = expStripLift s r hσσ' φ₀ ∧
          (∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt
            (fun τ' : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r) le_rfl
              (φ_an τ'))
            (-(Complex.I / 2) • laplacianAnalytic (by linarith : (r - 2) + 2 ≤ r) (φ_an τ) +
              (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r)
                le_rfl (analyticCubic hr hσ'.le (φ_an τ))) τ) ∧
          (∀ τ ∈ Set.Icc (-T₀) T₀, ∀ x : ℝ, evalPaper hr hσ'.le (φ_an τ) x = φ τ x) ∧
          (∀ τ ∈ Set.Icc (-T₀) T₀, ‖φ_an τ‖ ≤ B_an) ∧
          (IsOddAnalytic φ₀ → ∀ τ ∈ Set.Icc (-T₀) T₀,
            IsOddAnalytic (φ_an τ) ∧ ∀ x : ℝ, φ τ (-x) = -φ τ x) := by
  let R := max r 3
  let M : ℝ := max (nlsSobolevBound r s σ γ T₀ B₀) 1
  let Kcub : ℝ := (2 * Real.pi)⁻¹ * mulAnalyticConst R R ^ 2
  let t_step : ℝ := (2 * (|γ| * Kcub * (3 * (4 * M) ^ 2) + 1))⁻¹
  let K_step : ℕ := ⌈T₀ / t_step⌉₊
  let m₀ : ℕ := ⌈expStripLiftConst s R σ (σ / 2) * max B₀ 0 / M⌉₊
  let σ' : ℝ := (σ / 2) / (2 : ℝ) ^ m₀ / (2 : ℝ) ^ K_step
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  have hσ'_pos : 0 < σ' := by positivity
  have hσ'_lt : σ' < σ := by
    have h1 : σ' ≤ (σ / 2) / (2 : ℝ) ^ m₀ := div_pow_two_le (by positivity) K_step
    have h2 : (σ / 2) / (2 : ℝ) ^ m₀ ≤ σ / 2 := div_pow_two_le (by positivity) m₀
    linarith
  refine ⟨σ', 4 * M, hσ'_pos, hσ'_lt, by positivity, fun {φ₀} hφ₀ ↦ ?_⟩
  have hrR : r ≤ R := le_max_left r 3
  let u₀ := expStripLift s R hσ'_lt φ₀
  obtain ⟨_, _, uPos, hPos, hbPos⟩ := exists_analyticDuhamel_strip_halving (r := r) (γ := γ)
    hs hσ hT₀ hB₀ (by norm_num : |(1 : ℝ)| = 1) hφ₀
  obtain ⟨_, _, uNeg, hNeg, hbNeg⟩ := exists_analyticDuhamel_strip_halving (r := r) (γ := γ)
    hs hσ hT₀ hB₀ (by norm_num : |(-1 : ℝ)| = 1) hφ₀
  obtain ⟨u, hu_cont, hu0, hu_pos, hu_neg, hu_der, hpde⟩ :=
    glue_analyticDuhamel_twoSided (le_max_right r 3) hσ'_pos.le hT₀ u₀ hPos hNeg
  let φ : ℝ → ℝ → ℂ := fun τ x ↦ evalPaper (by linarith : 1 / 2 < R) hσ'_pos.le (u τ) x
  let φ_an : ℝ → AnalyticCircleSobolev r σ' :=
    fun τ ↦ AnalyticCircleSobolev.inclusion hrR le_rfl (u τ)
  have hφ0 (x : ℝ) : φ 0 x = evalPaper hs hσ.le φ₀ x := by
    dsimp only [φ]; rw [hu0]; exact evalPaper_expStripLift hs (by linarith) hσ'_pos.le hσ'_lt φ₀ x
  have heval_eq (τ : ℝ) (x : ℝ) : evalPaper hr hσ'_pos.le (φ_an τ) x = φ τ x :=
    evalPaper_inclusion hr hrR hσ'_pos.le le_rfl (u τ) x
  refine ⟨φ, φ_an, hpde, hφ0,
    fun ψ hψ hψ0 ↦ hψ.eq_of_init_eq hpde fun x ↦ (hψ0 x).trans (hφ0 x).symm,
    (AnalyticCircleSobolev.inclusion hrR le_rfl).continuous.comp hu_cont,
    by ext k; simp [φ_an, hu0, u₀],
    fun τ hτ ↦ project_curve_hasDerivAt hr hrR hσ'_pos.le (hu_der τ hτ),
    fun τ _ x ↦ heval_eq τ x, fun τ hτ ↦ ?_, fun hodd τ hτ ↦ ?_⟩
  · refine (AnalyticCircleSobolev.norm_inclusion_le hrR le_rfl (u τ)).trans ?_
    rcases le_total 0 τ with h0 | h0
    · rw [hu_pos τ ⟨h0, hτ.2⟩]; exact hbPos ⟨τ, h0, hτ.2⟩
    · have hneg_mem : -τ ∈ Set.Icc 0 T₀ := ⟨neg_nonneg.2 h0, by linarith [hτ.1]⟩
      rw [show u τ = u (-(-τ)) by rw [neg_neg], hu_neg (-τ) hneg_mem]
      exact hbNeg ⟨-τ, hneg_mem⟩
  · have hodd0 : ∀ x : ℝ, φ 0 (-x) = -φ 0 x := fun x ↦ by
      rw [hφ0 (-x), hφ0 x]
      exact (isOddAnalytic_iff_evalPaper_neg hs hσ.le φ₀).1 hodd x
    have hodd_φ := hpde.odd_of_init_odd hodd0 τ hτ
    refine ⟨(isOddAnalytic_iff_evalPaper_neg hr hσ'_pos.le (φ_an τ)).2 fun x ↦ ?_, hodd_φ⟩
    rw [heval_eq τ (-x), heval_eq τ x]; exact hodd_φ x

end Papers.arxiv_0802_2211

end
