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

public import Papers.arxiv_0802_2211.AnalyticNLSCore

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Periodic Cubic NLS Duhamel Operator and Two-Sided Classical Gluing

This module separates the Duhamel integral operator `analyticDuhamel`, two-sided classical gluing
`glue_analyticDuhamel_twoSided`, and Sobolev projection differentiation `project_curve_hasDerivAt`
for the 1D `2π`-periodic cubic NLS modulation equation of `arXiv:0802.2211v1` (`(2.13)`,
`(4.4)`–`(4.7)`), under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real NNReal ContDiff

namespace Papers.arxiv_0802_2211

open TauCeti (CircleSobolev)

private theorem differentiableAt_uncurry_of_hasDerivAt' {f dx : ℝ → ℝ → ℂ} {dt : ℂ} {t₀ x₀ : ℝ}
    (hdt : HasDerivAt (fun s ↦ f s x₀) dt t₀) (hdx : ∀ t x, HasDerivAt (f t) (dx t x) x)
    (hcdx : ContinuousAt (Function.uncurry dx) (t₀, x₀)) :
    DifferentiableAt ℝ (Function.uncurry f) (t₀, x₀) := by
  let L : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dt).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dx t₀ x₀)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨L, hasFDerivAt_iff_tendsto.2 (Metric.tendsto_nhds.2 fun η hη ↦ ?_)⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1
    (Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto.1 hdt) (η / 3) (by linarith))
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 hcdx (η / 3) (by linarith)
  refine Metric.eventually_nhds_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨t, x⟩ htx ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; rw [Prod.dist_eq, max_lt_iff] at htx
  have hrem1 : ‖f t x₀ - f t₀ x₀ - (t - t₀) • dt‖ ≤ (η / 3) * ‖(t, x) - (t₀, x₀)‖ := by
    by_cases ht : t = t₀
    · subst ht; simp only [sub_self, zero_smul, norm_zero]; positivity
    · have hlt := h1 (lt_of_lt_of_le htx.1 (min_le_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have hle := (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ht))).1 hlt.le
      rw [mul_comm] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
  have hrem2 : ‖f t x - f t x₀ - (x - x₀) • dx t₀ x₀‖ ≤ (η / 3) * ‖(t, x) - (t₀, x₀)‖ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ ↦ f t y - (y - x₀) • dx t₀ x₀) (f' := fun y : ℝ ↦ dx t y - dx t₀ x₀)
      (s := Set.uIcc x₀ x) (fun y _ ↦ ((hdx t y).fun_sub
        (by simpa using ((hasDerivAt_id y).sub_const x₀).smul_const (dx t₀ x₀))).hasDerivWithinAt)
      (fun y hy ↦ by
        have hyx : dist y x₀ ≤ dist x x₀ := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases le_total x₀ x with hle | hle
          · rw [Set.uIcc_of_le hle] at hy
            rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hy.2]
          · rw [Set.uIcc_of_ge hle] at hy
            rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hy.1]
        have hd : dist (t, y) (t₀, x₀) < δ₂ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨lt_of_lt_of_le htx.1 (min_le_right _ _),
            hyx.trans_lt (lt_of_lt_of_le htx.2 (min_le_right _ _))⟩
        exact (dist_eq_norm (dx t y) (dx t₀ x₀) ▸ h2 hd).le)
      (convex_uIcc x₀ x) Set.left_mem_uIcc Set.right_mem_uIcc
    exact (by simpa only [sub_self, zero_smul, sub_zero, sub_right_comm] using hmvt :
      ‖f t x - f t x₀ - (x - x₀) • dx t₀ x₀‖ ≤ (η / 3) * ‖x - x₀‖).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
  by_cases hp : (t, x) = (t₀, x₀)
  · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; simp [hη]
  · have hpos : 0 < ‖(t, x) - (t₀, x₀)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    rw [show Function.uncurry f (t, x) - Function.uncurry f (t₀, x₀) - L ((t, x) - (t₀, x₀)) =
        (f t x₀ - f t₀ x₀ - (t - t₀) • dt) + (f t x - f t x₀ - (x - x₀) • dx t₀ x₀) by
      simp [L]; abel]
    have htri : ‖(f t x₀ - f t₀ x₀ - (t - t₀) • dt) +
        (f t x - f t x₀ - (x - x₀) • dx t₀ x₀)‖ ≤ (2 * η / 3) * ‖(t, x) - (t₀, x₀)‖ :=
      (norm_add_le _ _).trans (by linarith)
    calc ‖(t, x) - (t₀, x₀)‖⁻¹ * _
        ≤ ‖(t, x) - (t₀, x₀)‖⁻¹ * ((2 * η / 3) * ‖(t, x) - (t₀, x₀)‖) := by gcongr
      _ = 2 * η / 3 := by field_simp [hpos.ne']
      _ < η := by linarith

/-- Forward/backward mild Duhamel integral map on `C([0, T₀], AnalyticCircleSobolev R σ')`. -/
@[expose] def analyticDuhamel {R σ' : ℝ} (hR : 1 / 2 < R) (hσ' : 0 ≤ σ')
    (sgn γ T₀ : ℝ) (hT₀ : 0 ≤ T₀) (u₀ : AnalyticCircleSobolev R σ')
    (u : C(Set.Icc 0 T₀, AnalyticCircleSobolev R σ')) :
    C(Set.Icc 0 T₀, AnalyticCircleSobolev R σ') where
  toFun t :=
    analyticSchrodinger (sgn * t.1) u₀ + (Complex.I * ((sgn * γ : ℝ) : ℂ)) •
      analyticSchrodinger (sgn * t.1) (∫ s in (0 : ℝ)..t.1,
        analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u (Set.projIcc 0 T₀ hT₀ s))))
  continuous_toFun := by
    have hg : Continuous fun s : ℝ ↦
        analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u (Set.projIcc 0 T₀ hT₀ s))) :=
      continuous_analyticSchrodinger_uncurry.comp
        (((continuous_const (y := sgn)).mul continuous_id).neg.prodMk
          ((continuous_analyticCubic hR hσ').comp (u.continuous.comp continuous_projIcc)))
    have hint : Continuous fun r : ℝ ↦ ∫ s in (0 : ℝ)..r,
        analyticSchrodinger (-(sgn * s))
          (analyticCubic hR hσ' (u (Set.projIcc 0 T₀ hT₀ s))) :=
      continuous_iff_continuousAt.2 fun r ↦
        (hg.integral_hasStrictDerivAt 0 r).hasDerivAt.continuousAt
    exact ((continuous_analyticSchrodinger_apply u₀).comp
      ((continuous_const (y := sgn)).mul continuous_subtype_val)).add
      ((continuous_analyticSchrodinger_uncurry.comp
        (((continuous_const (y := sgn)).mul continuous_subtype_val).prodMk
          (hint.comp continuous_subtype_val))).const_smul (Complex.I * ((sgn * γ : ℝ) : ℂ)))

@[simp]
theorem analyticDuhamel_apply {R σ' : ℝ} (hR : 1 / 2 < R) (hσ' : 0 ≤ σ')
    (sgn γ T₀ : ℝ) (hT₀ : 0 ≤ T₀) (u₀ : AnalyticCircleSobolev R σ')
    (u : C(Set.Icc 0 T₀, AnalyticCircleSobolev R σ')) (t : Set.Icc 0 T₀) :
    analyticDuhamel hR hσ' sgn γ T₀ hT₀ u₀ u t =
      analyticSchrodinger (sgn * t.1) u₀ + (Complex.I * ((sgn * γ : ℝ) : ℂ)) •
        analyticSchrodinger (sgn * t.1) (∫ s in (0 : ℝ)..t.1,
          analyticSchrodinger (-(sgn * s))
            (analyticCubic hR hσ' (u (Set.projIcc 0 T₀ hT₀ s)))) :=
  rfl

theorem isPeriodicSemiclassicalNLS1D_of_curve {R σ' ε lam T : ℝ} {S : Set ℝ}
    (hR3 : 3 ≤ R) (hσ' : 0 ≤ σ') (hsub : Set.Icc 0 T ⊆ S) {c : ℝ} (hc : 0 ≤ c)
    {u : ℝ → AnalyticCircleSobolev R σ'} (hu_cont : Continuous u)
    (hu_der : ∀ τ ∈ S, HasDerivAt
      (fun s : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : R - 2 ≤ R) le_rfl (u s))
      ((Complex.I * ((ε / 2 : ℝ) : ℂ)) • laplacianAnalytic (by linarith) (u τ) -
        (Complex.I * ((lam * c ^ 2 : ℝ) : ℂ)) •
          AnalyticCircleSobolev.inclusion (by linarith : R - 2 ≤ R) le_rfl
            (analyticCubic (by linarith : 1 / 2 < R) hσ' (u τ))) τ) :
    TauCeti.PDE.IsPeriodicSemiclassicalNLS1D ε lam T
      (fun τ x ↦ (c : ℂ) * evalPaper (by linarith : 1 / 2 < R) hσ' (u τ) x) := by
  have _ : Fact (0 < 2 * Real.pi) := fact_two_pi_pos
  have hR : 1 / 2 < R := by linarith
  have hR1 : 1 / 2 < R - 1 := by linarith
  have hR2 : 1 / 2 < R - 2 := by linarith
  let b : ℝ → ℝ → ℂ := fun τ x ↦ (c : ℂ) * evalPaper hR hσ' (u τ) x
  let ev (t : ℝ) (ht : 1 / 2 < t) (x : ℝ) : AnalyticCircleSobolev t σ' →L[ℂ] ℂ :=
    ((c : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹) •
      ((ContinuousMap.evalCLM ℂ (x : AddCircle (2 * Real.pi))).comp
        ((CircleSobolev.toContinuousMap (2 * Real.pi) ht).comp
          (AnalyticCircleSobolev.toCircleSobolev hσ')))
  have hev_apply (t : ℝ) (ht : 1 / 2 < t) (x : ℝ) (w : AnalyticCircleSobolev t σ') :
      ev t ht x w = (c : ℂ) * evalPaper ht hσ' w x := by
    simp only [ev, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousMap.evalCLM_apply, smul_eq_mul, evalPaper_def, evalAnalytic_def, mul_assoc]
  have hcont_eval {t : ℝ} (ht : 1 / 2 < t) {w : ℝ → AnalyticCircleSobolev t σ'}
      (hw : Continuous w) :
      Continuous (Function.uncurry fun τ x ↦ (c : ℂ) * evalPaper ht hσ' (w τ) x) := by
    rw [show (Function.uncurry fun τ x ↦ (c : ℂ) * evalPaper ht hσ' (w τ) x) =
        fun p : ℝ × ℝ ↦ ((c : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹) *
          CircleSobolev.toContinuousMap (2 * Real.pi) ht
            (AnalyticCircleSobolev.toCircleSobolev hσ' (w p.1))
            (p.2 : AddCircle (2 * Real.pi)) from
      funext fun p ↦ by
        rw [Function.uncurry_apply_pair, evalPaper_def, evalAnalytic_def, mul_assoc]]
    exact continuous_const.mul (continuous_eval.comp
      ((((CircleSobolev.toContinuousMap (2 * Real.pi) ht).continuous.comp
        ((AnalyticCircleSobolev.toCircleSobolev hσ').continuous.comp hw)).comp
          continuous_fst).prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd)))
  have hb_dx (τ x : ℝ) : HasDerivAt (b τ)
      ((c : ℂ) * evalPaper hR1 hσ' (AnalyticCircleSobolev.deriv (by linarith) (u τ)) x) x :=
    (hasDerivAt_evalPaper hR1 (by linarith) hσ' (u τ) x).const_mul (c : ℂ)
  have hb_dxx (τ x : ℝ) : HasDerivAt (deriv (b τ))
      ((c : ℂ) * evalPaper hR2 hσ' (laplacianAnalytic (by linarith) (u τ)) x) x := by
    rw [show deriv (b τ) = fun y ↦ (c : ℂ) *
        evalPaper hR1 hσ' (AnalyticCircleSobolev.deriv (by linarith) (u τ)) y from
      funext fun y ↦ (hb_dx τ y).deriv]
    convert (hasDerivAt_evalPaper hR2 (show (R - 2) + 1 ≤ R - 1 by linarith) hσ'
      (AnalyticCircleSobolev.deriv (by linarith) (u τ)) x).const_mul (c : ℂ) using 2
    exact evalPaper_of_coeff_eq hR2 hσ' hR2 hσ' (by
      ext k; simp only [coeff_laplacianAnalytic, AnalyticCircleSobolev.coeff_deriv]
      ring_nf; rw [Complex.I_sq]; ring) x
  have hdx_cont : Continuous fun p : ℝ × ℝ ↦ deriv (b p.1) p.2 := by
    simp_rw [fun τ x ↦ (hb_dx τ x).deriv]
    exact hcont_eval hR1
      ((AnalyticCircleSobolev.deriv (s := R - 1) (t := R) (by linarith)).continuous.comp hu_cont)
  have hdxx_cont : Continuous fun p : ℝ × ℝ ↦ deriv (deriv (b p.1)) p.2 := by
    simp_rw [fun τ x ↦ (hb_dxx τ x).deriv]
    exact hcont_eval hR2
      ((laplacianAnalytic (t := R - 2) (r := R) (by linarith)).continuous.comp hu_cont)
  have hb_dt : ∀ τ ∈ Set.Icc 0 T, ∀ x : ℝ, HasDerivAt (fun s ↦ b s x)
      (Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (b τ)) x -
        Complex.I * (lam : ℂ) * ((‖b τ x‖ ^ 2 : ℝ) : ℂ) * b τ x) τ := fun τ hτ x ↦ by
    have hd := ((ev (R - 2) hR2 x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ
      (hu_der τ (hsub hτ))
    convert hd using 1
    · ext s; simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        hev_apply, evalPaper_inclusion, b]
    · simp only [ContinuousLinearMap.coe_restrictScalars', map_sub, hev_apply,
        evalPaper_smul, evalPaper_inclusion, evalPaper_analyticCubic, (hb_dxx τ x).deriv, b,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
      push_cast; ring
  rw [TauCeti.PDE.isPeriodicSemiclassicalNLS1D_iff]
  refine ⟨hcont_eval hR hu_cont,
    fun τ _ x ↦ by dsimp only; rw [evalPaper_periodic hR hσ' (u τ) x],
    fun τ _ ↦ contDiff_const.mul (by
      have hinc_eq : evalPaper hR hσ' (u τ) =
          evalPaper (show 1 / 2 < R - 2 + (2 : ℕ) by push_cast; linarith) hσ'
            (AnalyticCircleSobolev.inclusion (show (R - 2) + (2 : ℕ) ≤ R by push_cast; linarith)
              le_rfl (u τ)) :=
        funext fun x ↦ evalPaper_of_coeff_eq hR hσ' _ hσ' (by ext k; simp) x
      rw [hinc_eq]
      exact contDiff_nat_evalPaper 2 hR2 hσ' _),
    hdx_cont.continuousOn, hdxx_cont.continuousOn,
    fun τ hτ x ↦ differentiableAt_uncurry_of_hasDerivAt' (hb_dt τ hτ x) hb_dx (by
      rw [show Function.uncurry (fun s y ↦ (c : ℂ) *
          evalPaper hR1 hσ' (AnalyticCircleSobolev.deriv (by linarith) (u s)) y) =
        fun p : ℝ × ℝ ↦ deriv (b p.1) p.2 from funext fun p ↦ ((hb_dx p.1 p.2).deriv).symm]
      exact hdx_cont.continuousAt),
    hb_dt⟩

theorem extend_analyticDuhamel {R σ' sgn γ T₀ : ℝ}
    (hR3 : 3 ≤ R) (hσ' : 0 ≤ σ') (hT₀ : 0 ≤ T₀) (u₀ : AnalyticCircleSobolev R σ')
    {u : C(Set.Icc 0 T₀, AnalyticCircleSobolev R σ')}
    (hu : u = analyticDuhamel (by linarith) hσ' sgn γ T₀ hT₀ u₀ u) :
    ∃ uFull : ℝ → AnalyticCircleSobolev R σ',
      Continuous uFull ∧ uFull 0 = u₀ ∧
      (∀ t : ℝ, ∀ ht : t ∈ Set.Icc 0 T₀, uFull t = u ⟨t, ht⟩) ∧
      ∀ t : ℝ, HasDerivAt
        (fun s ↦ AnalyticCircleSobolev.inclusion (by linarith : R - 2 ≤ R) le_rfl (uFull s))
        ((-(Complex.I / 2) * (sgn : ℂ)) • laplacianAnalytic (by linarith) (uFull t) +
          (Complex.I * ((sgn * γ : ℝ) : ℂ)) •
            AnalyticCircleSobolev.inclusion (by linarith : R - 2 ≤ R) le_rfl
              (analyticCubic (by linarith : 1 / 2 < R) hσ'
                (u (Set.projIcc 0 T₀ hT₀ t)))) t := by
  have hR : 1 / 2 < R := by linarith
  let g : ℝ → AnalyticCircleSobolev R σ' := fun s ↦
    analyticSchrodinger (-(sgn * s)) (analyticCubic hR hσ' (u (Set.projIcc 0 T₀ hT₀ s)))
  have hg : Continuous g := continuous_analyticSchrodinger_uncurry.comp
    (((continuous_const (y := sgn)).mul continuous_id).neg.prodMk
      ((continuous_analyticCubic hR hσ').comp (u.continuous.comp continuous_projIcc)))
  let w : ℝ → AnalyticCircleSobolev R σ' := fun t ↦
    u₀ + (Complex.I * ((sgn * γ : ℝ) : ℂ)) • ∫ s in (0 : ℝ)..t, g s
  have hw_der (t : ℝ) : HasDerivAt w ((Complex.I * ((sgn * γ : ℝ) : ℂ)) • g t) t := by
    simpa [w] using (hasDerivAt_const t u₀).fun_add
      ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_smul (Complex.I * ((sgn * γ : ℝ) : ℂ)))
  let uFull : ℝ → AnalyticCircleSobolev R σ' := fun t ↦ analyticSchrodinger (sgn * t) (w t)
  refine ⟨uFull, continuous_analyticSchrodinger_uncurry.comp
      (((continuous_const (y := sgn)).mul continuous_id).prodMk
        (continuous_iff_continuousAt.2 fun t ↦ (hw_der t).continuousAt)),
    by simp [uFull, w], fun t ht ↦ by
      have he := congrArg (fun f : C(Set.Icc 0 T₀, AnalyticCircleSobolev R σ') ↦ f ⟨t, ht⟩) hu
      simpa only [uFull, w, g, analyticDuhamel, ContinuousMap.coe_mk, map_add, map_smul] using
        he.symm,
    fun t ↦ ?_⟩
  convert hasDerivAt_inclusion_analyticSchrodinger_comp (t := R - 2) (r := R) (by linarith) sgn
    (hw_der t) using 1
  have hc : analyticSchrodinger (sgn * t) ((Complex.I * ((sgn * γ : ℝ) : ℂ)) • g t) =
      (Complex.I * ((sgn * γ : ℝ) : ℂ)) • analyticCubic hR hσ' (u (Set.projIcc 0 T₀ hT₀ t)) := by
    dsimp only [g]
    rw [map_smul, ← analyticSchrodinger_add, add_neg_cancel, analyticSchrodinger_zero,
      ContinuousLinearMap.id_apply]
  rw [hc, map_smul]; dsimp only [uFull]; rw [add_comm]

/-- Glue forward (`sgn = 1`) and backward (`sgn = -1`) `analyticDuhamel` fixed points on `[0, T₀]`
into a continuous, `C¹`-in-`H^{r-2}` classical `IsTwoSidedPeriodicNLS γ T₀` curve on `[-T₀, T₀]`. -/
theorem glue_analyticDuhamel_twoSided {R σ' γ T₀ : ℝ}
    (hR3 : 3 ≤ R) (hσ' : 0 ≤ σ') (hT₀ : 0 ≤ T₀) (u₀ : AnalyticCircleSobolev R σ')
    {uPos uNeg : C(Set.Icc 0 T₀, AnalyticCircleSobolev R σ')}
    (hPos : uPos = analyticDuhamel (by linarith) hσ' 1 γ T₀ hT₀ u₀ uPos)
    (hNeg : uNeg = analyticDuhamel (by linarith) hσ' (-1) γ T₀ hT₀ u₀ uNeg) :
    ∃ u : ℝ → AnalyticCircleSobolev R σ',
      Continuous u ∧ u 0 = u₀ ∧
      (∀ τ : ℝ, ∀ hτ : τ ∈ Set.Icc 0 T₀, u τ = uPos ⟨τ, hτ⟩) ∧
      (∀ τ : ℝ, ∀ hτ : τ ∈ Set.Icc 0 T₀, u (-τ) = uNeg ⟨τ, hτ⟩) ∧
      (∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt
        (fun s : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : R - 2 ≤ R) le_rfl (u s))
        (-(Complex.I / 2) • laplacianAnalytic (by linarith) (u τ) +
          (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion (by linarith : R - 2 ≤ R) le_rfl
            (analyticCubic (by linarith : 1 / 2 < R) hσ' (u τ))) τ) ∧
      IsTwoSidedPeriodicNLS γ T₀
        (fun τ x ↦ evalPaper (by linarith : 1 / 2 < R) hσ' (u τ) x) := by
  have hR : 1 / 2 < R := by linarith
  let inc := AnalyticCircleSobolev.inclusion (t := R - 2) (s := R) (τ := σ') (σ := σ')
    (by linarith) le_rfl
  obtain ⟨uFP, hcP, h0P, heqP, hderP⟩ := extend_analyticDuhamel hR3 hσ' hT₀ u₀ hPos
  obtain ⟨uFN, hcN, h0N, heqN, hderN⟩ := extend_analyticDuhamel hR3 hσ' hT₀ u₀ hNeg
  let u : ℝ → AnalyticCircleSobolev R σ' := fun τ ↦ if τ ≤ 0 then uFN (-τ) else uFP τ
  have hu0 : u 0 = u₀ := by simp [u, h0N]
  have huPos0 : uPos ⟨0, le_rfl, hT₀⟩ = u₀ := by rw [← heqP 0 ⟨le_rfl, hT₀⟩, h0P]
  have hu_cont : Continuous u := Continuous.if_le (hcN.comp continuous_neg) hcP
    continuous_id continuous_const fun τ hτ ↦ by subst hτ; simp [h0P, h0N]
  let F' (v : AnalyticCircleSobolev R σ') : AnalyticCircleSobolev (R - 2) σ' :=
    -(Complex.I / 2) • laplacianAnalytic (by linarith) v +
      (Complex.I * (γ : ℂ)) • inc (analyticCubic hR hσ' v)
  have hderN_comp (τ : ℝ) (hτ : -τ ∈ Set.Icc 0 T₀) (huτ : u τ = uFN (-τ)) :
      HasDerivAt (fun s ↦ inc (uFN (-s))) (F' (u τ)) τ := by
    have hd := (hderN (-τ)).scomp τ (hasDerivAt_neg τ)
    rw [Set.projIcc_of_mem hT₀ hτ, ← heqN (-τ) hτ, ← huτ] at hd
    convert hd using 1
    · rfl
    · dsimp only [F', inc]; ext k
      rw [AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_smul,
        AnalyticCircleSobolev.coeff_smul, AnalyticCircleSobolev.coeff_inclusion,
        AnalyticCircleSobolev.coeff_real_smul, AnalyticCircleSobolev.coeff_add,
        AnalyticCircleSobolev.coeff_smul, AnalyticCircleSobolev.coeff_smul,
        AnalyticCircleSobolev.coeff_inclusion]
      simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      push_cast; ring
  have hderP_at (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T₀) (huτ : u τ = uFP τ) :
      HasDerivAt (fun s ↦ inc (uFP s)) (F' (u τ)) τ := by
    convert hderP τ using 1
    rw [Set.projIcc_of_mem hT₀ hτ, ← heqP τ hτ, ← huτ]
    dsimp only [F', inc]; push_cast; simp only [mul_one, one_mul]
  have hu_der : ∀ τ ∈ Set.Icc (-T₀) T₀, HasDerivAt (fun s ↦ inc (u s)) (F' (u τ)) τ :=
    fun τ hτ ↦ by
      rcases lt_trichotomy τ 0 with hlt | rfl | hgt
      · refine (hderN_comp τ ⟨by linarith, by linarith [hτ.1]⟩
          (by dsimp [u]; rw [ite_eq_left hlt.le])).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 0)
        dsimp only [u]; rw [ite_eq_left hs.le]
      · have hL : HasDerivWithinAt (fun s ↦ inc (u s)) (F' (u 0)) (Set.Iic 0) 0 :=
          (hderN_comp 0 ⟨by simp, by simp [hT₀]⟩ (by simp [u])).hasDerivWithinAt.congr
            (fun s (hs : s ≤ 0) ↦ by dsimp only [u]; rw [ite_eq_left hs]) (by simp [u])
        have hR' : HasDerivWithinAt (fun s ↦ inc (u s)) (F' (u 0)) (Set.Ici 0) 0 :=
          (hderP_at 0 ⟨le_rfl, hT₀⟩ (by simp [u, h0N, h0P])).hasDerivWithinAt.congr
            (fun s (hs : 0 ≤ s) ↦ by
              rcases hs.eq_or_lt with rfl | hp
              · simp [u, h0N, h0P]
              · dsimp only [u]; rw [ite_eq_right hp.not_ge]) (by simp [u, h0N, h0P])
        exact hasDerivWithinAt_univ.1 (by rw [← Set.Iic_union_Ici]; exact hL.union hR')
      · refine (hderP_at τ ⟨hgt.le, hτ.2⟩
          (by dsimp [u]; rw [ite_eq_right hgt.not_ge])).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : 0 < s)
        dsimp only [u]; rw [ite_eq_right hs.not_ge]
  have hpde_pos : TauCeti.PDE.IsPeriodicSemiclassicalNLS1D (-1) (-γ) T₀
      (fun τ x ↦ evalPaper hR hσ' (u τ) x) := by
    simpa only [Complex.ofReal_one, one_mul] using
      isPeriodicSemiclassicalNLS1D_of_curve (S := Set.Icc (-T₀) T₀) hR3 hσ'
        (Set.Icc_subset_Icc (neg_nonpos.2 hT₀) le_rfl) zero_le_one hu_cont fun τ hτ ↦ by
          convert hu_der τ hτ using 1
          dsimp only [F', inc]; ext k
          simp only [AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_sub,
            AnalyticCircleSobolev.coeff_smul, AnalyticCircleSobolev.coeff_inclusion,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_smul, Pi.neg_apply,
            AnalyticCircleSobolev.coeff_neg]
          push_cast; ring
  have hpde_neg : TauCeti.PDE.IsPeriodicSemiclassicalNLS1D 1 γ T₀
      (fun τ x ↦ evalPaper hR hσ' (u (-τ)) x) := by
    simpa only [Complex.ofReal_one, one_mul] using
      isPeriodicSemiclassicalNLS1D_of_curve (S := Set.Icc 0 T₀) (u := fun τ ↦ u (-τ)) hR3 hσ'
        Subset.rfl zero_le_one (hu_cont.comp continuous_neg) fun τ hτ ↦ by
          convert (hu_der (-τ) ⟨neg_le_neg hτ.2, by linarith [hτ.1]⟩).scomp τ
            (hasDerivAt_neg τ) using 1
          · rfl
          · dsimp only [F', inc]; ext k
            simp only [AnalyticCircleSobolev.coeff_add, AnalyticCircleSobolev.coeff_sub,
              AnalyticCircleSobolev.coeff_smul, AnalyticCircleSobolev.coeff_real_smul,
              AnalyticCircleSobolev.coeff_inclusion, AnalyticCircleSobolev.coeff_neg,
              Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Complex.real_smul,
              Complex.ofReal_one, smul_eq_mul, neg_smul]
            push_cast; ring
  exact ⟨u, hu_cont, hu0, fun τ hτ ↦ by
      rcases hτ.1.eq_or_lt with rfl | hp
      · rw [hu0, huPos0]
      · dsimp only [u]; rw [ite_eq_right hp.not_ge]; exact heqP τ hτ,
    fun τ hτ ↦ by dsimp only [u]; rw [ite_eq_left (neg_nonpos.2 hτ.1), neg_neg]; exact heqN τ hτ,
    hu_der, (isTwoSidedPeriodicNLS_def γ T₀ _).2 ⟨hT₀, hpde_pos, hpde_neg⟩⟩

/-- Restrict the `H^R → H^{R-2}` time derivative of an NLS curve down to `H^r → H^{r-2}`
(`r ≤ R`). -/
theorem project_curve_hasDerivAt {r R σ' γ : ℝ} (hr : 1 / 2 < r) (hrR : r ≤ R)
    (hσ' : 0 ≤ σ') {u : ℝ → AnalyticCircleSobolev R σ'} {τ : ℝ}
    (hd : HasDerivAt
      (fun s : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : R - 2 ≤ R) le_rfl (u s))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (R - 2) + 2 ≤ R) (u τ) +
        (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion (by linarith : R - 2 ≤ R) le_rfl
          (analyticCubic (by linarith : 1 / 2 < R) hσ' (u τ))) τ) :
    let ur : ℝ → AnalyticCircleSobolev r σ' :=
      fun s ↦ AnalyticCircleSobolev.inclusion hrR le_rfl (u s)
    HasDerivAt
      (fun s : ℝ ↦ AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r) le_rfl (ur s))
      (-(Complex.I / 2) • laplacianAnalytic (by linarith : (r - 2) + 2 ≤ r) (ur τ) +
        (Complex.I * (γ : ℂ)) • AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r) le_rfl
          (analyticCubic hr hσ' (ur τ))) τ := by
  intro ur
  let inc2 := AnalyticCircleSobolev.inclusion (t := r - 2) (s := R - 2) (τ := σ') (σ := σ')
    (by linarith) le_rfl
  convert (inc2.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hd using 1
  · ext s k; simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      AnalyticCircleSobolev.coeff_inclusion, inc2, ur]
  · simp only [ContinuousLinearMap.coe_restrictScalars', map_add, map_smul]
    congr 2
    · ext k; simp [inc2, ur]
    · have hinc_cub : inc2 (AnalyticCircleSobolev.inclusion (by linarith : R - 2 ≤ R) le_rfl
          (analyticCubic (by linarith : 1 / 2 < R) hσ' (u τ))) =
          AnalyticCircleSobolev.inclusion (by linarith : r - 2 ≤ r) le_rfl
            (AnalyticCircleSobolev.inclusion hrR le_rfl
              (analyticCubic (hr.trans_le hrR) (hσ'.trans le_rfl) (u τ))) := by
        ext k; simp only [AnalyticCircleSobolev.coeff_inclusion, inc2]
      rw [hinc_cub, inclusion_analyticCubic hr hrR hσ' le_rfl (u τ)]

end Papers.arxiv_0802_2211

end
