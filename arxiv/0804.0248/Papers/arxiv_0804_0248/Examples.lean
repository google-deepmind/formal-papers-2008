module

public import Papers.arxiv_0804_0248.Inhibition

/-!
# Nonlinear Isocline and Inhibition Examples I (`arXiv:0804.0248v1`, Section 3.4)

Formalization of the first half of Section 3.4 (`\label{sub: examples}`, `Day_Article.tex`
lines 534–726) of Judy Day, Jonathan Rubin, and Carson C. Chow, *Competition between transients in
the rate of approach to a fixed point* (`arXiv:0804.0248v1`, DOI `10.1137/080718929`,
`Day_Article.tex`):

1. **Example 3.17 (`\label{EX: Isoclines_NL_Example2}`, lines 538–700)**:
   - Vector field (`\label{System: NLExample2}`):
     `ex317F x y = x ^ 2 / (1 + y) - x`, `ex317G x y = x ^ 2 - y / 2`.
   - Local Lipschitz continuity on `nonnegQuad` (`ex317_locallyLipschitzOn`) and stable real node
     at `(0, 0)` (`ex317_isStableRealNodeAtZero`).
   - Isoclines (`\label{EQN: Iso_NL_ex2}`): `ex317IsoCurve`, `ex317_mem_xIsocline_iff`, derivative
     (`ex317IsoCurve_deriv`), local minimum at $x = -2C$ for $C < 0$ (`ex317IsoCurve_isMinOn`), and
     nullclines (`ex317_nullclines`).
   - Global inhibition on `nonnegQuad` (`ex317_isRegionOfInhibition` and
     `ex317_isStrictRegionOfInhibition_pos`), plus Cases 1(a), 2(a), and 1(c)
     (`ex317_cases_1a_2a`, `ex317_case1c`).
   - Passage-time integral `ex317Delta` (`\label{tw}`), exact evaluation
     `ex317_integral_inv_eq_delta`, algebraic equivalence `ex317_delcond_iff_delcond2`
     (`\label{delcond}` $\iff$ `\label{delcond2}`), affine lower bound `ex317Yb` (`\label{yb}`),
     monotonicity step `ex317_delcond3_implies_delcond2`, and ODE trajectory theorem
     `ex317_exhibitsTolerance_of_delcond3` (`\label{delcond3}` $\implies$ `ExhibitsTolerance φ ψ`).

2. **Example 3.18: General Inhibitory Models (lines 701–725)**:
   - Global inhibition on `nonnegQuad` for `genModel1F` ($a x^n / (1 + b y) - c x$), `genModel2F`
     ($a x - b y^n$), and `genModel3F` ($a x^n / (1 + b y^m) - c x$).
   - Product of two inhibitory terms `prodInhibF` ($(a x + b y)(c x / (1 + d y) + h)$): exact
     $\partial_y f$ formula (`prodInhib_hasDerivAt_snd`), global inhibition for $h > 0$
     (`prodInhib_isRegionOfInhibition_of_h_pos`), and sign change of $\partial_y f$ on `nonnegQuad`
     for $h < 0$ (`prodInhib_sign_change_of_h_neg`).

Examples 3.19 and 3.20 (lines 727–923) are formalized in
`Papers.«arxiv-0804.0248».NonlinearExamples`.

## Formalization notes

None for the declarations in this module.
-/

public section

open Filter MeasureTheory Metric Set Topology intervalIntegral

namespace Papers.arxiv_0804_0248

/-! ### 1. Example 3.17 (`\label{EX: Isoclines_NL_Example2}`) -/

section Example317

/-- First component `f(x, y) = x^2 / (1 + y) - x` of `\label{System: NLExample2}`. -/
noncomputable def ex317F (x y : ℝ) : ℝ :=
  x ^ 2 / (1 + y) - x

/-- Second component `g(x, y) = x^2 - y / 2` of `\label{System: NLExample2}`. -/
noncomputable def ex317G (x y : ℝ) : ℝ :=
  x ^ 2 - y / 2

/-- The vector field `(ex317F, ex317G)` is locally Lipschitz on `nonnegQuad`. -/
theorem ex317_locallyLipschitzOn :
    LocallyLipschitzOn nonnegQuad (planarField ex317F ex317G) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | -1 < p.2} :=
    (convex_Ioi (-1 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hcont : ContDiffOn ℝ 1 (planarField ex317F ex317G) {p : ℝ × ℝ | -1 < p.2} := by
    rw [planarField_def]
    refine ContDiffOn.prodMk (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · exact (((contDiffAt_fst.pow 2).div (contDiffAt_const.add contDiffAt_snd)
        (by dsimp at hp; linarith)).sub contDiffAt_fst).contDiffWithinAt
    · exact ((contDiffAt_fst.pow 2).sub (contDiffAt_snd.div_const 2)).contDiffWithinAt
  have hloc : LocallyLipschitzOn {p : ℝ × ℝ | -1 < p.2} (planarField ex317F ex317G) :=
    hcont.locallyLipschitzOn hconv
  exact hloc.mono fun p hp ↦ by
    change -1 < p.2
    have := (mem_nonnegQuad_iff.mp hp).2
    linarith

/-- `(0, 0)` is a stable real node for `\label{System: NLExample2}` (line 550). -/
theorem ex317_isStableRealNodeAtZero : IsStableRealNodeAtZero ex317F ex317G := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (-1 : ℝ) else 0) else (if j = 0 then 0 else -1 / 2)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ ex317F p.1 p.2)
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
      simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).pow 2
    have hinv1 : HasDerivAt (fun y : ℝ ↦ (1 + y)⁻¹) (-1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).inv (by norm_num)).congr_deriv (by norm_num)
    have hinv : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + p.2)⁻¹)
        ((-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      have hc := hinv1.comp_hasFDerivAt (0, 0)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))
      exact (show HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + p.2)⁻¹) _ (0, 0) from hc).congr_fderiv
        (ContinuousLinearMap.ext fun p ↦ by simp)
    have hsub := (hnum.mul hinv).sub ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))
    exact (hsub.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp [ex317F, div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ ex317G p.1 p.2)
      ((-1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, 0) := by
      simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).pow 2
    have hlin : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.2)
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul (1 / 2 : ℝ)
    exact ((hsq.sub hlin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp [ex317G]; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp; ring)
  have hfderiv : HasFDerivAt (planarField ex317F ex317G) (ODE.prodMatrixCLM J) (0, 0) := by
    rw [planarField_def]
    refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_)
    · simp [J, ODE.prodMatrixCLM_apply]
    · simp [J, ODE.prodMatrixCLM_apply]
  exact isStableRealNodeAtZero_of_hasFDerivAt (by simp [planarField_apply, ex317F, ex317G])
    hfderiv (by simp [J, Matrix.trace_fin_two]; norm_num)
    (by simp [J, Matrix.det_fin_two]; norm_num)
    (by simp [J, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num)

/-- Explicit `x`-isocline curve `\label{EQN: Iso_NL_ex2}`: `y = (x^2 - x - C) / (x + C)`. -/
noncomputable def ex317IsoCurve (C x : ℝ) : ℝ :=
  (x ^ 2 - x - C) / (x + C)

/-- Characterization of `xIsocline ex317F C` via `\label{EQN: Iso_NL_ex2}`. -/
theorem ex317_mem_xIsocline_iff {C x y : ℝ} (hy : 1 + y ≠ 0) (hxC : x + C ≠ 0) :
    (x, y) ∈ xIsocline ex317F C ↔ y = ex317IsoCurve C x := by
  rw [mem_xIsocline_iff]
  dsimp [ex317F, ex317IsoCurve]
  constructor
  · intro h
    have h1 : x ^ 2 - x * (1 + y) = C * (1 + y) := by
      have := congrArg (fun z ↦ z * (1 + y)) h
      rw [sub_mul, div_mul_cancel₀ _ hy] at this
      exact this
    have h2 : y * (x + C) = x ^ 2 - x - C := by linarith
    exact eq_div_of_mul_eq hxC h2
  · rintro rfl
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      apply hy
      field_simp [hxC]
      ring
    have h1 : 1 + (x ^ 2 - x - C) / (x + C) = x ^ 2 / (x + C) := by
      field_simp [hxC]
      ring
    rw [h1, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx0)]
    ring

/-- Derivative of `ex317IsoCurve C` for `x + C ≠ 0`, vanishing at `x = -2 * C` (line 565). -/
theorem ex317IsoCurve_deriv {C x : ℝ} (hxC : x + C ≠ 0) :
    HasDerivAt (ex317IsoCurve C) (((x + C) ^ 2 - C ^ 2) / (x + C) ^ 2) x := by
  have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2 - u - C) (2 * x - 1) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x :=
      ((hasDerivAt_id x).pow 2).congr_deriv (by simp)
    exact (h1.sub (hasDerivAt_id x)).sub_const C
  have hden : HasDerivAt (fun u : ℝ ↦ u + C) 1 x := (hasDerivAt_id x).add_const C
  refine (hnum.div hden hxC).congr_deriv ?_
  field_simp [hxC]
  ring

/-- Line 565: for `C < 0`, the right branch of `ex317IsoCurve C` (`x > -C`) attains its strict
minimum at `x = -2 * C > -C > 0` (`IsMinOn` on `Ioi (-C)`, `IsMinOn` on `Ioi (-C) ∩ Ioi 0`, and
`IsLocalMin` at `-2 * C`). -/
theorem ex317IsoCurve_isMinOn {C : ℝ} (hC : C < 0) :
    -2 * C ∈ Ioi (-C) ∧
    IsMinOn (ex317IsoCurve C) (Ioi (-C)) (-2 * C) ∧
    IsLocalMin (ex317IsoCurve C) (-2 * C) := by
  have hmem : -2 * C ∈ Ioi (-C) := by change -C < -2 * C; linarith
  have hmin : IsMinOn (ex317IsoCurve C) (Ioi (-C)) (-2 * C) := by
    intro x hx
    change ex317IsoCurve C (-2 * C) ≤ ex317IsoCurve C x
    have hxC : 0 < x + C := by linarith [mem_Ioi.mp hx]
    have h2C : -2 * C + C = -C := by ring
    have hdiff : ex317IsoCurve C x - ex317IsoCurve C (-2 * C) = (x + 2 * C) ^ 2 / (x + C) := by
      dsimp [ex317IsoCurve]
      rw [h2C]
      have hC_ne : C ≠ 0 := hC.ne
      field_simp [hxC.ne', hC_ne]
      ring
    linarith [div_nonneg (sq_nonneg (x + 2 * C)) hxC.le]
  exact ⟨hmem, hmin, hmin.isLocalMin (Ioi_mem_nhds hmem)⟩

/-- Partial derivative `∂_y ex317F(x, y) = -x^2 / (1 + y)^2` for `1 + y ≠ 0`. -/
theorem ex317_hasDerivAt_snd {x y : ℝ} (hy : 1 + y ≠ 0) :
    HasDerivAt (fun z ↦ ex317F x z) (-(x ^ 2) / (1 + y) ^ 2) y := by
  have hden : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := (hasDerivAt_id y).const_add (1 : ℝ)
  have hdiv := ((hasDerivAt_const y (x ^ 2)).div hden hy).sub_const x
  refine hdiv.congr_deriv ?_
  field_simp [hy]
  ring

/-- Line 565: the entire first quadrant `nonnegQuad` is a region of inhibition for
`\label{System: NLExample2}`. -/
theorem ex317_isRegionOfInhibition : IsRegionOfInhibition ex317F nonnegQuad := by
  refine isRegionOfInhibition_of_deriv_snd_nonpos Subset.rfl
    (fun x y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      exact mem_nonnegQuad_iff.mpr
        ⟨(mem_nonnegQuad_iff.mp hy₁).1,
         by nlinarith [(mem_nonnegQuad_iff.mp hy₁).2, (mem_nonnegQuad_iff.mp hy₂).2]⟩)
    (fun x y hp ↦ ex317_hasDerivAt_snd (by linarith [(mem_nonnegQuad_iff.mp hp).2]))
    (fun x y hp ↦ ?_)
  have hpos : 0 < (1 + y) ^ 2 := by nlinarith [(mem_nonnegQuad_iff.mp hp).2]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) hpos.le

/-- On `{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2}`, `∂_y ex317F < 0`, so it is a strict region of
inhibition. -/
theorem ex317_isStrictRegionOfInhibition_pos :
    IsStrictRegionOfInhibition ex317F {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} := by
  refine isStrictRegionOfInhibition_of_deriv_snd_neg
    (fun p hp ↦ mem_nonnegQuad_iff.mpr ⟨hp.1.le, hp.2⟩)
    (fun x y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      exact ⟨hy₁.1, by nlinarith [hy₁.2, hy₂.2]⟩)
    (fun x y hp ↦ ex317_hasDerivAt_snd (by linarith [hp.2]))
    (fun x y hp ↦ ?_)
  have hpos : 0 < (1 + y) ^ 2 := by nlinarith [hp.2]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hp.1)) hpos

/-- Nullcline formulas (line 646): `x`-nullcline (`x ≠ 0, 1 + y ≠ 0`) is `y = x - 1` and
`y`-nullcline is `y = 2 * x^2`. -/
theorem ex317_nullclines {x y : ℝ} (hx : x ≠ 0) (hy : 1 + y ≠ 0) :
    (ex317F x y = 0 ↔ y = x - 1) ∧ (ex317G x y = 0 ↔ y = 2 * x ^ 2) := by
  refine ⟨?_, ?_⟩
  · dsimp [ex317F]
    constructor
    · intro h
      have h1 : x ^ 2 - x * (1 + y) = 0 := by
        have := congrArg (fun z ↦ z * (1 + y)) h
        rw [sub_mul, div_mul_cancel₀ _ hy, zero_mul] at this
        exact this
      have h2 : x * (x - 1 - y) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with rfl | h0
      · exact absurd rfl hx
      · linarith
    · rintro rfl
      field_simp [hy]
      ring
  · dsimp [ex317G]
    constructor <;> intro h <;> linarith

/-- Example 3.17 Cases 1(a) and 2(a) (lines 593–596): for an `n`-excitable reference trajectory
`φ` under `StandingAssumptions`, every `(x_p, y_p) ∈ excitableRegionT φ` (`R₁`) exhibits
tolerance, and every `(x_p, y_p) ∈ excitableRegionTHat ex317F ex317G φ` (`R₂`) on which
`ex317F ≤ 0` exhibits tolerance. -/
theorem ex317_cases_1a_2a {n : ℕ} {φ ψ : ℝ → ℝ × ℝ} (hex : IsExcitable n ex317F ex317G φ)
    (h : StandingAssumptions ex317F ex317G φ ψ) :
    (ψ 0 ∈ excitableRegionT φ → ExhibitsTolerance φ ψ) ∧
      ((∀ p ∈ excitableRegionTHat ex317F ex317G φ, ex317F p.1 p.2 ≤ 0) →
        ψ 0 ∈ excitableRegionTHat ex317F ex317G φ → ExhibitsTolerance φ ψ) :=
  ⟨fun hT ↦ (exhibitsTolerance_of_mem_excitableRegionT hex h hT).2,
   fun hf hTHat ↦ exhibitsTolerance_of_mem_excitableRegionTHat hex h hTHat hf⟩

/-- Example 3.17 Case 1(c) (line 633): points in `nonnegQuad` with `x_p > M` that are bounded
above by `φ` fail tolerance (Proposition 3.16 on `nonnegQuad`), and points on the backward orbit
`φ(-t̂)` with monotone `φ₁, ψ₁` fail tolerance (Proposition 3.1). -/
theorem ex317_case1c {φ ψ : ℝ → ℝ × ℝ} (h : StandingAssumptions ex317F ex317G φ ψ) :
    (excitableMaxX φ < (ψ 0).1 → IsBoundedAbove φ ψ → NotExhibitsTolerance φ ψ) ∧
    (∀ {tHat : ℝ}, 0 < tHat → IsSolOn ex317F ex317G (Ici (-tHat)) φ →
      (∀ t ≥ -tHat, φ t ∈ nonnegQuad) → φ (-tHat) = ψ 0 →
      AntitoneOn (fun t ↦ (φ t).1) (Ici 0) → AntitoneOn (fun t ↦ (ψ t).1) (Ici 0) →
      NotExhibitsTolerance φ ψ) :=
  ⟨fun hxp hba ↦
    notExhibitsTolerance_of_isBoundedAbove_nonnegQuad h hxp hba ex317_isRegionOfInhibition,
   fun htHat hext hext_nn hneg hφ_m hψ_m ↦
    notExhibitsTolerance_of_eq_neg h htHat hext hext_nn hneg hφ_m hψ_m⟩

/-- Passage-time integral function `\Delta(w, a, b)` (`\label{tw}`, line 652):
`\Delta(w, a, b) = \log(|1 + w - b| / |1 + w - a|) + \log(a / b)`. -/
noncomputable def ex317Delta (w a b : ℝ) : ℝ :=
  Real.log (|1 + w - b| / |1 + w - a|) + Real.log (a / b)

/-- Explicit defining formula for `ex317Delta`. -/
theorem ex317Delta_def (w a b : ℝ) :
    ex317Delta w a b = Real.log (|1 + w - b| / |1 + w - a|) + Real.log (a / b) := by rfl

/-- Exact evaluation of `\label{tw}`: when `0 < 1 + w`, `0 < a`, `0 < b`, and `1 + w ∉ uIcc a b`,
`∫ u in a..b, (u ^ 2 / (1 + w) - u)⁻¹ = ex317Delta w a b`. -/
theorem ex317_integral_inv_eq_delta {w a b : ℝ} (hw : 0 < 1 + w) (ha : 0 < a) (hb : 0 < b)
    (hnotmem : 1 + w ∉ uIcc a b) :
    (∫ u in a..b, (u ^ 2 / (1 + w) - u)⁻¹) = ex317Delta w a b := by
  have hu_pos : ∀ u ∈ uIcc a b, 0 < u := fun u hu ↦ by
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hu_ne_w : ∀ u ∈ uIcc a b, u - (1 + w) ≠ 0 := fun u hu h0 ↦
    hnotmem ((sub_eq_zero.mp h0) ▸ hu)
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun x ↦ Real.log |x - (1 + w)| - Real.log x) ((u ^ 2 / (1 + w) - u)⁻¹) u := by
    intro u hu
    have hd1 : HasDerivAt (fun x ↦ Real.log |x - (1 + w)|) ((u - (1 + w))⁻¹) u := by
      rcases lt_or_gt_of_ne (hu_ne_w u hu) with hlt | hgt
      · have hu_lt : u < 1 + w := sub_neg.mp hlt
        have hpos_rev : 0 < (1 + w) - u := sub_pos.mpr hu_lt
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.log ((1 + w) - x)) ((u - (1 + w))⁻¹) u := by
          have hc := (Real.hasDerivAt_log hpos_rev.ne').comp u
            ((hasDerivAt_const u (1 + w)).sub (hasDerivAt_id u))
          exact (show HasDerivAt (fun x : ℝ ↦ Real.log ((1 + w) - x)) _ u from hc).congr_deriv (by
            field_simp [hu_ne_w u hu, hpos_rev.ne']
            ring)
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds hu_lt] with x hx
        have hx' : x - (1 + w) < 0 := sub_neg.mpr hx
        rw [abs_of_neg hx', neg_sub]
      · have hu_gt : 1 + w < u := sub_pos.mp hgt
        have hsub_pos : 0 < u - (1 + w) := sub_pos.mpr hu_gt
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (x - (1 + w))) ((u - (1 + w))⁻¹) u := by
          have hc := (Real.hasDerivAt_log hsub_pos.ne').comp u
            ((hasDerivAt_id u).sub_const (1 + w))
          exact (show HasDerivAt (fun x : ℝ ↦ Real.log (x - (1 + w))) _ u from hc).congr_deriv
            (by ring)
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds hu_gt] with x hx
        rw [abs_of_pos (sub_pos.mpr hx)]
    have hd2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log (hu_pos u hu).ne'
    refine (hd1.sub hd2).congr_deriv ?_
    have hu0 : u ≠ 0 := (hu_pos u hu).ne'
    have huw : u - (1 + w) ≠ 0 := hu_ne_w u hu
    field_simp [hw.ne', hu0, huw]
    ring
  have hint : IntervalIntegrable (fun u ↦ (u ^ 2 / (1 + w) - u)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuousOn_id.pow 2 |>.div_const (1 + w)).sub continuousOn_id).inv₀ fun u hu h0 ↦ ?_
    change u ^ 2 / (1 + w) - u = 0 at h0
    have hu0 : u ≠ 0 := (hu_pos u hu).ne'
    have huw : u - (1 + w) ≠ 0 := hu_ne_w u hu
    have hmul : u * (u - (1 + w)) = 0 := by
      have := congrArg (fun z ↦ z * (1 + w)) h0
      rw [sub_mul, div_mul_cancel₀ _ hw.ne', zero_mul] at this
      linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hu0 h1
    · exact huw h2
  rw [integral_eq_sub_of_hasDerivAt hderiv hint, ex317Delta_def]
  have hwb : |b - (1 + w)| ≠ 0 := abs_ne_zero.mpr (hu_ne_w b right_mem_uIcc)
  have hwa : |a - (1 + w)| ≠ 0 := abs_ne_zero.mpr (hu_ne_w a left_mem_uIcc)
  rw [abs_sub_comm b (1 + w), abs_sub_comm a (1 + w),
    Real.log_div (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]), Real.log_div ha.ne' hb.ne']
  ring

/-- Equivalence between `\label{delcond}` and `\label{delcond2}` (lines 666–696), covering both the
excitable regime `1 + y_r < x_r ≤ x_M` (e.g. `(x_r, y_r) = (4, 0)` in Example 3.17(a)) and the
non-excitable regime `x_M < 1 + y_r` (including `x_M = x_r` in Examples 3.17(b),(c)). -/
theorem ex317_delcond_iff_delcond2 {x_r x_M x_f x_p y_r y_f y_ψ : ℝ}
    (hxr : 0 < x_r) (hxf : 0 < x_f) (hxp : 0 < x_p)
    (hxMr : x_r ≤ x_M) (hxMf : x_f < x_M) (hxp_xf : x_f < x_p)
    (hyr : 1 + y_r < x_r ∨ x_M < 1 + y_r) (hyf : x_M < 1 + y_f) (hyψ : x_p < 1 + y_ψ) :
    ex317Delta y_ψ x_p x_f < ex317Delta y_r x_r x_M + ex317Delta y_f x_M x_f ↔
      ((1 + y_ψ - x_f) * x_p) / (1 + y_ψ - x_p) <
        (x_r * (1 - x_f + y_f) * (x_M - 1 - y_r)) / ((1 - x_M + y_f) * (x_r - 1 - y_r)) := by
  have hxM : 0 < x_M := hxr.trans_le hxMr
  have h1 : |1 + y_ψ - x_f| = 1 + y_ψ - x_f := abs_of_pos (by linarith)
  have h2 : |1 + y_ψ - x_p| = 1 + y_ψ - x_p := abs_of_pos (by linarith)
  have h5 : |1 + y_f - x_f| = 1 + y_f - x_f := abs_of_pos (by linarith)
  have h6 : |1 + y_f - x_M| = 1 + y_f - x_M := abs_of_pos (by linarith)
  have hquot_yr : |1 + y_r - x_M| / |1 + y_r - x_r| = (x_M - 1 - y_r) / (x_r - 1 - y_r) ∧
      0 < (x_M - 1 - y_r) / (x_r - 1 - y_r) ∧ x_r - 1 - y_r ≠ 0 := by
    rcases hyr with hlt | hgt
    · have ha : |1 + y_r - x_M| = x_M - 1 - y_r := by
        rw [abs_of_neg (by linarith)]; ring
      have hb : |1 + y_r - x_r| = x_r - 1 - y_r := by
        rw [abs_of_neg (by linarith)]; ring
      rw [ha, hb]
      exact ⟨rfl, div_pos (by linarith) (by linarith), by linarith⟩
    · have ha : |1 + y_r - x_M| = 1 + y_r - x_M := abs_of_pos (by linarith)
      have hb : |1 + y_r - x_r| = 1 + y_r - x_r := abs_of_pos (by linarith)
      rw [ha, hb]
      refine ⟨?_, div_pos_of_neg_of_neg (by linarith) (by linarith), by linarith⟩
      have hne1 : 1 + y_r - x_r ≠ 0 := by linarith
      have hne2 : x_r - 1 - y_r ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
  rw [ex317Delta_def, ex317Delta_def, ex317Delta_def, h1, h2, hquot_yr.1, h5, h6]
  have h_lhs :
      Real.log ((1 + y_ψ - x_f) / (1 + y_ψ - x_p)) + Real.log (x_p / x_f) =
        Real.log (((1 + y_ψ - x_f) * x_p) / ((1 + y_ψ - x_p) * x_f)) := by
    rw [← Real.log_mul (div_ne_zero (by linarith) (by linarith)) (div_ne_zero hxp.ne' hxf.ne'),
      div_mul_div_comm]
  have hpos1 : (x_M - 1 - y_r) / (x_r - 1 - y_r) ≠ 0 := hquot_yr.2.1.ne'
  have hpos2 : x_r / x_M ≠ 0 := div_ne_zero hxr.ne' hxM.ne'
  have hpos3 : (1 + y_f - x_f) / (1 + y_f - x_M) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  have hpos4 : x_M / x_f ≠ 0 := div_ne_zero hxM.ne' hxf.ne'
  have h_rhs :
      Real.log ((x_M - 1 - y_r) / (x_r - 1 - y_r)) + Real.log (x_r / x_M) +
        (Real.log ((1 + y_f - x_f) / (1 + y_f - x_M)) + Real.log (x_M / x_f)) =
        Real.log ((x_r * (1 - x_f + y_f) * (x_M - 1 - y_r)) /
          ((1 - x_M + y_f) * (x_r - 1 - y_r) * x_f)) := by
    rw [← Real.log_mul hpos1 hpos2, ← Real.log_mul hpos3 hpos4,
      ← Real.log_mul (mul_ne_zero hpos1 hpos2) (mul_ne_zero hpos3 hpos4)]
    congr 1
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    field_simp [hxM.ne', hxf.ne', hquot_yr.2.2,
      show (1 + y_f - x_M) ≠ 0 by linarith, show (1 - x_M + y_f) ≠ 0 by linarith]
    ring
  rw [h_lhs, h_rhs]
  have hpos_l : 0 < ((1 + y_ψ - x_f) * x_p) / ((1 + y_ψ - x_p) * x_f) :=
    div_pos (mul_pos (by linarith) hxp) (mul_pos (by linarith) hxf)
  have hpos_r : 0 < (x_r * (1 - x_f + y_f) * (x_M - 1 - y_r)) /
      ((1 - x_M + y_f) * (x_r - 1 - y_r) * x_f) := by
    have hfac : (x_r * (1 - x_f + y_f) * (x_M - 1 - y_r)) /
        ((1 - x_M + y_f) * (x_r - 1 - y_r) * x_f) =
        ((x_r * (1 - x_f + y_f)) / ((1 - x_M + y_f) * x_f)) *
          ((x_M - 1 - y_r) / (x_r - 1 - y_r)) := by
      field_simp [hxf.ne', hquot_yr.2.2, show (1 - x_M + y_f) ≠ 0 by linarith]
    rw [hfac]
    exact mul_pos (div_pos (mul_pos hxr (by linarith)) (mul_pos (by linarith) hxf)) hquot_yr.2.1
  rw [Real.log_lt_log_iff hpos_l hpos_r]
  have hdiv_eq1 : ((1 + y_ψ - x_f) * x_p) / ((1 + y_ψ - x_p) * x_f) =
      (((1 + y_ψ - x_f) * x_p) / (1 + y_ψ - x_p)) / x_f := by rw [div_div]
  have hdiv_eq2 : (x_r * (1 - x_f + y_f) * (x_M - 1 - y_r)) /
      ((1 - x_M + y_f) * (x_r - 1 - y_r) * x_f) =
      ((x_r * (1 - x_f + y_f) * (x_M - 1 - y_r)) / ((1 - x_M + y_f) * (x_r - 1 - y_r))) / x_f := by
    rw [div_div]
  rw [hdiv_eq1, hdiv_eq2, div_lt_div_iff_of_pos_right hxf]

/-- Affine lower bound `y_b` on `y_ψ` (`\label{yb}`, line 685). -/
noncomputable def ex317Yb (y_f x_p x_f y_p : ℝ) : ℝ :=
  y_f + (y_p - y_f) * Real.exp (-ex317Delta y_f x_p x_f / 2)

/-- Explicit defining formula for `ex317Yb`. -/
theorem ex317Yb_def (y_f x_p x_f y_p : ℝ) :
    ex317Yb y_f x_p x_f y_p = y_f + (y_p - y_f) * Real.exp (-ex317Delta y_f x_p x_f / 2) := by
  rfl

/-- Monotonicity step Equation (3.15) → Equation (3.13) (lines 684–693) stated directly on
`ex317Yb y_f x_p x_f y_p`: since `w ↦ ((1 + w - x_f) * x_p) / (1 + w - x_p)` is strictly decreasing
for `1 + w > x_p > x_f > 0`, `ex317Yb y_f x_p x_f y_p < y_ψ` and Equation (3.15) imply
Equation (3.13). -/
theorem ex317_delcond3_implies_delcond2 {x_r x_M x_f x_p y_r y_f y_p y_ψ : ℝ}
    (hxp : 0 < x_p) (hxp_xf : x_f < x_p) (hyf : x_p < 1 + y_f) (hyp : y_f ≤ y_p)
    (hyb_lt : ex317Yb y_f x_p x_f y_p < y_ψ)
    (hcond3 : ((1 + ex317Yb y_f x_p x_f y_p - x_f) * x_p) /
        (1 + ex317Yb y_f x_p x_f y_p - x_p) <
      (x_r * (1 - x_f + y_f) * (x_M - 1 - y_r)) / ((1 - x_M + y_f) * (x_r - 1 - y_r))) :
    ((1 + y_ψ - x_f) * x_p) / (1 + y_ψ - x_p) <
      (x_r * (1 - x_f + y_f) * (x_M - 1 - y_r)) / ((1 - x_M + y_f) * (x_r - 1 - y_r)) := by
  let y_b := ex317Yb y_f x_p x_f y_p
  have hyb_ge : y_f ≤ y_b := by
    dsimp [y_b, ex317Yb]
    have hexp_nn : 0 ≤ (y_p - y_f) * Real.exp (-ex317Delta y_f x_p x_f / 2) :=
      mul_nonneg (sub_nonneg.mpr hyp) (Real.exp_pos _).le
    linarith
  have hdec : ((1 + y_ψ - x_f) * x_p) / (1 + y_ψ - x_p) <
      ((1 + y_b - x_f) * x_p) / (1 + y_b - x_p) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hdiff : 0 < x_p * (x_p - x_f) * (y_ψ - y_b) :=
      mul_pos (mul_pos hxp (by linarith)) (by linarith)
    linarith
  exact hdec.trans hcond3

private lemma ex317_antideriv_continuousOn {s : Set ℝ} {w : ℝ} {x : ℝ → ℝ}
    (hx : ContinuousOn x s) (hpos : ∀ t ∈ s, 0 < x t) (hne : ∀ t ∈ s, x t - (1 + w) ≠ 0) :
    ContinuousOn (fun t ↦ Real.log |x t - (1 + w)| - Real.log (x t)) s :=
  ((hx.sub continuousOn_const).abs.log fun t ht ↦ abs_ne_zero.mpr (hne t ht)).sub
    (hx.log fun t ht ↦ (hpos t ht).ne')

private lemma ex317_antideriv_hasDerivAt {w u : ℝ} (hw : 0 < 1 + w) (hu : 0 < u)
    (hne : u - (1 + w) ≠ 0) :
    HasDerivAt (fun x ↦ Real.log |x - (1 + w)| - Real.log x) ((ex317F u w)⁻¹) u := by
  have hd1 : HasDerivAt (fun x ↦ Real.log |x - (1 + w)|) ((u - (1 + w))⁻¹) u := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hu_lt : u < 1 + w := sub_neg.mp hlt
      have hpos_rev : 0 < (1 + w) - u := sub_pos.mpr hu_lt
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.log ((1 + w) - x)) ((u - (1 + w))⁻¹) u := by
        have hc := (Real.hasDerivAt_log hpos_rev.ne').comp u
          ((hasDerivAt_const u (1 + w)).sub (hasDerivAt_id u))
        exact (show HasDerivAt (fun x : ℝ ↦ Real.log ((1 + w) - x)) _ u from hc).congr_deriv (by
          field_simp [hne, hpos_rev.ne']
          ring)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hu_lt] with x hx
      rw [abs_of_neg (sub_neg.mpr hx), neg_sub]
    · have hu_gt : 1 + w < u := sub_pos.mp hgt
      have hsub_pos : 0 < u - (1 + w) := sub_pos.mpr hu_gt
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (x - (1 + w))) ((u - (1 + w))⁻¹) u := by
        have hc := (Real.hasDerivAt_log hsub_pos.ne').comp u
          ((hasDerivAt_id u).sub_const (1 + w))
        exact (show HasDerivAt (fun x : ℝ ↦ Real.log (x - (1 + w))) _ u from hc).congr_deriv
          (by ring)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hu_gt] with x hx
      rw [abs_of_pos (sub_pos.mpr hx)]
  have hd2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  refine (hd1.sub hd2).congr_deriv ?_
  dsimp [ex317F]
  field_simp [hw.ne', hu.ne', hne]
  ring

private lemma ex317_antideriv_diff {w a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha_ne : a - (1 + w) ≠ 0) (hb_ne : b - (1 + w) ≠ 0) :
    (Real.log |b - (1 + w)| - Real.log b) - (Real.log |a - (1 + w)| - Real.log a) =
      ex317Delta w a b := by
  rw [ex317Delta_def, abs_sub_comm b (1 + w), abs_sub_comm a (1 + w),
    Real.log_div (by rwa [abs_sub_comm, abs_ne_zero]) (by rwa [abs_sub_comm, abs_ne_zero]),
    Real.log_div ha.ne' hb.ne']
  ring

/-- ODE-level passage-time tolerance theorem for Example 3.17 (lines 650–696): for forward
trajectories `φ, ψ` under `StandingAssumptions ex317F ex317G φ ψ`, let `t_M ∈ [0, t_φ]` be the
turning time of `φ` (`t_M = 0` covers non-excitable initial conditions `(b)` and `(c)` with
`x_M = x_r`), `x_f = (φ t_φ).1 = (ψ t_ψ).1`, and `y_f = 2 * x_f ^ 2`. If `(ψ 0).2 > y_f` and
`(ψ 0).1 < 1 + y_f`, then along `ψ` on `[0, t_ψ]` we obtain the strict lower bound
`(ψ t).2 > ex317Yb y_f (ψ 0).1 x_f (ψ 0).2` (`\label{yb}`) and
`t_ψ < ex317Delta (ex317Yb y_f (ψ 0).1 x_f (ψ 0).2) (ψ 0).1 x_f`, while along `φ` on `[0, t_φ]`
we obtain `ex317Delta (φ 0).2 (φ 0).1 (φ t_M).1 + ex317Delta y_f (φ t_M).1 x_f ≤ t_φ`. Hence
condition `\label{delcond3}` implies `t_ψ < t_φ`, `(ψ t_ψ).1 < (φ t_ψ).1`, and
`ExhibitsTolerance φ ψ`. -/
theorem ex317_exhibitsTolerance_of_delcond3 {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions ex317F ex317G φ ψ)
    {t_M t_φ t_ψ x_f : ℝ}
    (htM_nn : 0 ≤ t_M) (htM_le : t_M ≤ t_φ) (htψ_pos : 0 < t_ψ)
    (hxf_pos : 0 < x_f)
    (hφ_end : (φ t_φ).1 = x_f) (hψ_end : (ψ t_ψ).1 = x_f)
    (hφ_gt_xf : ∀ t ∈ Ico 0 t_φ, x_f < (φ t).1)
    (hψ_ge_xf : ∀ t ∈ Icc 0 t_ψ, x_f ≤ (ψ t).1)
    (hxf_lt_M : x_f < (φ t_M).1) (hxf_lt_xp : x_f < (ψ 0).1)
    (hxMr : (φ 0).1 ≤ (φ t_M).1)
    (hyr_side : 1 + (φ 0).2 < (φ 0).1 ∨ (φ t_M).1 < 1 + (φ 0).2)
    (hφ_seg1 : ∀ t ∈ Ico 0 t_M, (φ 0).2 ≤ (φ t).2 ∧ 1 + (φ 0).2 < (φ t).1)
    (hφ_seg2 : ∀ t ∈ Icc t_M t_φ, (φ t).2 ≤ 2 * x_f ^ 2 ∧
      (φ t).1 < 1 + 2 * x_f ^ 2 ∧ 0 < (φ t).1)
    (hyp_gt : 2 * x_f ^ 2 < (ψ 0).2) (hxp_lt : (ψ 0).1 < 1 + 2 * x_f ^ 2)
    (hcond3 :
      ((1 + ex317Yb (2 * x_f ^ 2) (ψ 0).1 x_f (ψ 0).2 - x_f) * (ψ 0).1) /
        (1 + ex317Yb (2 * x_f ^ 2) (ψ 0).1 x_f (ψ 0).2 - (ψ 0).1) <
      ((φ 0).1 * (1 - x_f + 2 * x_f ^ 2) * ((φ t_M).1 - 1 - (φ 0).2)) /
        ((1 - (φ t_M).1 + 2 * x_f ^ 2) * ((φ 0).1 - 1 - (φ 0).2))) :
    let y_f := 2 * x_f ^ 2
    let y_b := ex317Yb y_f (ψ 0).1 x_f (ψ 0).2
    (∀ t ∈ Icc 0 t_ψ, y_b < (ψ t).2) ∧
    t_ψ < t_φ ∧
    ExhibitsTolerance φ ψ := by
  intro y_f y_b
  have hyf_nn : 0 ≤ y_f := by dsimp [y_f]; positivity
  have h1yf_pos : 0 < 1 + y_f := by linarith
  have hyM_lt : (φ t_M).1 < 1 + 2 * x_f ^ 2 := (hφ_seg2 t_M ⟨le_rfl, htM_le⟩).2.1
  -- Step 1: lower bound (ψ t).2 ≥ y_f + ((ψ 0).2 - y_f) * exp (-t / 2) > y_f on [0, t_ψ]
  let Gψ : ℝ → ℝ := fun t ↦ ((ψ t).2 - y_f) * Real.exp (t / 2)
  have hGψ_cont : ContinuousOn Gψ (Icc 0 t_ψ) :=
    ((h.psi_sol.continuousOn_snd.mono Icc_subset_Ici_self).sub continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn
  have hGψ_deriv : ∀ t ∈ Ioo 0 t_ψ,
      HasDerivAt Gψ (((ψ t).1 ^ 2 - x_f ^ 2) * Real.exp (t / 2)) t := fun t ht ↦ by
    have hd_snd : HasDerivAt (fun s ↦ (ψ s).2 - y_f) (ex317G (ψ t).1 (ψ t).2) t :=
      (h.psi_sol.hasDerivAt_snd_of_pos ht.1).sub_const y_f
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
      have hc := (Real.hasDerivAt_exp (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
      exact (show HasDerivAt (fun s ↦ Real.exp (s / 2)) _ t from hc).congr_deriv (by ring)
    refine (hd_snd.mul hd_exp).congr_deriv ?_
    dsimp [ex317G, y_f]
    ring
  have hGψ_mono : MonotoneOn Gψ (Icc 0 t_ψ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t_ψ) hGψ_cont
      (fun t ht ↦
        (hGψ_deriv t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hGψ_deriv t ht).deriv]
    have hge := hψ_ge_xf t ⟨ht.1.le, ht.2.le⟩
    exact mul_nonneg (by nlinarith [hxf_pos]) (Real.exp_pos _).le
  have hψ2_lower_exp : ∀ t ∈ Icc 0 t_ψ,
      y_f + ((ψ 0).2 - y_f) * Real.exp (-t / 2) ≤ (ψ t).2 := fun t ht ↦ by
    have hle : Gψ 0 ≤ Gψ t := hGψ_mono ⟨le_rfl, htψ_pos.le⟩ ht ht.1
    dsimp [Gψ] at hle
    simp only [zero_div, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-t / 2)).le
    have hexp_cancel : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [mul_assoc, hexp_cancel, mul_one] at hmul
    linarith
  have hψ2_gt_yf : ∀ t ∈ Icc 0 t_ψ, y_f < (ψ t).2 := fun t ht ↦ by
    have := hψ2_lower_exp t ht
    have hpos : 0 < ((ψ 0).2 - y_f) * Real.exp (-t / 2) :=
      mul_pos (sub_pos.mpr hyp_gt) (Real.exp_pos _)
    linarith
  have hψ1_pos : ∀ t ∈ Icc 0 t_ψ, 0 < (ψ t).1 := fun t ht ↦
    hxf_pos.trans_le (hψ_ge_xf t ht)
  -- Show (ψ t).1 < 1 + y_f on [0, t_ψ] since ex317F < 0 whenever 0 < x < 1 + y_f and y > y_f
  have hψ1_lt_1yf : ∀ t ∈ Icc 0 t_ψ, (ψ t).1 < 1 + y_f := by
    by_contra hnot
    push Not at hnot
    let B : Set ℝ := {t ∈ Icc 0 t_ψ | 1 + y_f ≤ (ψ t).1}
    have hB_ne : B.Nonempty := by obtain ⟨t, ht, hge⟩ := hnot; exact ⟨t, ht, hge⟩
    have hB_bdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1.1⟩
    have hB_closed : IsClosed B := by
      have : B = {t ∈ Icc 0 t_ψ | 0 ≤ (ψ t).1 - (1 + y_f)} := by ext t; simp [B, sub_nonneg]
      rw [this]
      exact ((h.psi_sol.continuousOn_fst.mono Icc_subset_Ici_self).sub
        continuousOn_const).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₀ := sInf B
    have ht₀_mem : t₀ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
      linarith [h0 ▸ ht₀_mem.2, hxp_lt]
    have ht₀_eq : (ψ t₀).1 = 1 + y_f := by
      refine le_antisymm ?_ ht₀_mem.2
      by_contra hgt
      push Not at hgt
      have hcont : ContinuousAt (fun s ↦ (ψ s).1) t₀ :=
        (h.psi_sol.hasDerivAt_fst_of_pos ht₀_pos).continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (lt_mem_nhds hgt))
      let s := max (t₀ - δ / 2) (t₀ / 2)
      have hs_lt : s < t₀ := max_lt (by linarith) (by linarith)
      have hs_nn : 0 ≤ s := le_trans (by linarith) (le_max_right _ _)
      have hs_dist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        have : t₀ - δ / 2 ≤ s := le_max_left _ _
        linarith
      have hs_mem : s ∈ B := ⟨⟨hs_nn, hs_lt.le.trans ht₀_mem.1.2⟩, (hball hs_dist).le⟩
      exact not_lt_of_ge (csInf_le hB_bdd hs_mem) hs_lt
    have hf_neg_t₀ : ex317F (ψ t₀).1 (ψ t₀).2 < 0 := by
      dsimp [ex317F]
      rw [ht₀_eq]
      have hy_gt := hψ2_gt_yf t₀ ht₀_mem.1
      have hdiv_lt : (1 + y_f) ^ 2 / (1 + (ψ t₀).2) < 1 + y_f := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have hd_t₀ := h.psi_sol.hasDerivAt_fst_of_pos ht₀_pos
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd_t₀
    have hev := hslope.eventually (gt_mem_nhds hf_neg_t₀)
    have hev_left : ∀ᶠ s in 𝓝[<] t₀, slope (fun r ↦ (ψ r).1) t₀ s < 0 :=
      hev.filter_mono (nhdsWithin_mono t₀ (fun s (hs : s ∈ Iio t₀) ↦ ne_of_lt hs))
    obtain ⟨s, hs_sl, hs_ioo⟩ := (hev_left.and (Ioo_mem_nhdsLT ht₀_pos)).exists
    rw [slope_def_field] at hs_sl
    have hs_gt : (ψ t₀).1 < (ψ s).1 := by
      have hnum_pos : 0 < (ψ s).1 - (ψ t₀).1 := by
        by_contra hle
        push Not at hle
        have : 0 ≤ ((ψ s).1 - (ψ t₀).1) / (s - t₀) :=
          div_nonneg_of_nonpos hle (sub_nonpos.mpr hs_ioo.2.le)
        linarith
      linarith
    have hs_mem : s ∈ B := ⟨⟨hs_ioo.1.le, hs_ioo.2.le.trans ht₀_mem.1.2⟩, by linarith⟩
    exact not_lt_of_ge (csInf_le hB_bdd hs_mem) hs_ioo.2
  -- Step 2: FTC on ψ with w ≥ y_f gives t_ψ < ex317Delta w (ψ 0).1 x_f
  let H : ℝ → ℝ → ℝ := fun w x ↦ Real.log |x - (1 + w)| - Real.log x
  have hψ_delta_gt : ∀ w : ℝ, y_f ≤ w → (∀ t ∈ Ioo 0 t_ψ, w < (ψ t).2) →
      t_ψ < ex317Delta w (ψ 0).1 x_f := fun w hw_ge hw_lt ↦ by
    have h1w_pos : 0 < 1 + w := by linarith
    have hψ1_lt_1w : ∀ t ∈ Icc 0 t_ψ, (ψ t).1 < 1 + w := fun t ht ↦
      (hψ1_lt_1yf t ht).trans_le (by linarith)
    let Φ : ℝ → ℝ := fun t ↦ H w (ψ t).1 - t
    have hΦ_cont : ContinuousOn Φ (Icc 0 t_ψ) :=
      (ex317_antideriv_continuousOn (h.psi_sol.continuousOn_fst.mono Icc_subset_Ici_self)
        hψ1_pos fun t ht ↦ by linarith [hψ1_lt_1w t ht]).sub continuousOn_id
    have hΦ_deriv : ∀ t ∈ Ioo 0 t_ψ,
        HasDerivAt Φ (ex317F (ψ t).1 (ψ t).2 * (ex317F (ψ t).1 w)⁻¹ - 1) t := fun t ht ↦ by
      have ht_icc : t ∈ Icc 0 t_ψ := ⟨ht.1.le, ht.2.le⟩
      have hne : (ψ t).1 - (1 + w) ≠ 0 := by linarith [hψ1_lt_1w t ht_icc]
      have hdH := ex317_antideriv_hasDerivAt h1w_pos (hψ1_pos t ht_icc) hne
      have hd_comp := hdH.comp t (h.psi_sol.hasDerivAt_fst_of_pos ht.1)
      exact ((hd_comp.sub (hasDerivAt_id t)).congr_deriv (by ring))
    have hΦ_strict : StrictMonoOn Φ (Icc 0 t_ψ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 t_ψ) hΦ_cont fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hΦ_deriv t ht).deriv]
      have ht_icc : t ∈ Icc 0 t_ψ := ⟨ht.1.le, ht.2.le⟩
      have hx_pos := hψ1_pos t ht_icc
      have hx_lt := hψ1_lt_1w t ht_icc
      have hy_gt := hw_lt t ht
      have hfw_neg : ex317F (ψ t).1 w < 0 := by
        dsimp [ex317F]
        have hdiv : (ψ t).1 ^ 2 / (1 + w) < (ψ t).1 := by
          rw [div_lt_iff₀ h1w_pos]
          nlinarith
        linarith
      have hflt : ex317F (ψ t).1 (ψ t).2 < ex317F (ψ t).1 w := by
        dsimp [ex317F]
        have hdiv : (ψ t).1 ^ 2 / (1 + (ψ t).2) < (ψ t).1 ^ 2 / (1 + w) :=
          div_lt_div_of_pos_left (sq_pos_of_pos hx_pos) h1w_pos (by linarith)
        linarith
      have hquot_gt : 1 < ex317F (ψ t).1 (ψ t).2 * (ex317F (ψ t).1 w)⁻¹ := by
        rw [← div_eq_mul_inv, one_lt_div_of_neg hfw_neg]
        exact hflt
      linarith
    have hlt_end : Φ 0 < Φ t_ψ := hΦ_strict ⟨le_rfl, htψ_pos.le⟩ ⟨htψ_pos.le, le_rfl⟩ htψ_pos
    dsimp [Φ, H] at hlt_end
    have hdiff := ex317_antideriv_diff (w := w) h.psi_init_pos hxf_pos
      (by linarith [hψ1_lt_1w 0 ⟨le_rfl, htψ_pos.le⟩]) (by linarith [hxf_lt_xp, hxp_lt])
    rw [hψ_end] at hlt_end
    linarith
  have htψ_lt_yf : t_ψ < ex317Delta y_f (ψ 0).1 x_f :=
    hψ_delta_gt y_f le_rfl fun t ht ↦ hψ2_gt_yf t ⟨ht.1.le, ht.2.le⟩
  have hyb_lt_ψ2 : ∀ t ∈ Icc 0 t_ψ, y_b < (ψ t).2 := fun t ht ↦ by
    have hexp_lt : Real.exp (-ex317Delta y_f (ψ 0).1 x_f / 2) < Real.exp (-t / 2) :=
      Real.exp_lt_exp.mpr (by linarith [ht.2, htψ_lt_yf])
    have hmul_lt : ((ψ 0).2 - y_f) * Real.exp (-ex317Delta y_f (ψ 0).1 x_f / 2) <
        ((ψ 0).2 - y_f) * Real.exp (-t / 2) :=
      mul_lt_mul_of_pos_left hexp_lt (sub_pos.mpr hyp_gt)
    have hlow := hψ2_lower_exp t ht
    dsimp [y_b, ex317Yb]
    linarith
  have hyb_ge_yf : y_f ≤ y_b := by
    dsimp [y_b, ex317Yb]
    have hexp_nn : 0 ≤ ((ψ 0).2 - y_f) * Real.exp (-ex317Delta y_f (ψ 0).1 x_f / 2) :=
      mul_nonneg (sub_pos.mpr hyp_gt).le (Real.exp_pos _).le
    linarith
  have htψ_lt_yb : t_ψ < ex317Delta y_b (ψ 0).1 x_f :=
    hψ_delta_gt y_b hyb_ge_yf fun t ht ↦ hyb_lt_ψ2 t ⟨ht.1.le, ht.2.le⟩
  -- Step 3: Lower bound on t_φ along φ on [0, t_M] and [t_M, t_φ]
  have hseg1_bound : ex317Delta (φ 0).2 (φ 0).1 (φ t_M).1 ≤ t_M := by
    rcases htM_nn.eq_or_lt with rfl | htM_pos
    · rw [ex317Delta_def, div_self (abs_ne_zero.mpr (by
        rcases hyr_side with h1 | h2 <;> linarith)),
        div_self h.phi_init_pos.ne', Real.log_one, add_zero]
    · let w₀ := (φ 0).2
      have h1w₀_pos : 0 < 1 + w₀ := by
        linarith [(mem_nonnegQuad_iff.mp (h.phi_nonneg 0 le_rfl)).2]
      have hφ1_gt_1w₀ : ∀ t ∈ Icc 0 t_M, 1 + w₀ < (φ t).1 := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact (hφ_seg1 0 ⟨le_rfl, htM_pos⟩).2.trans_le hxMr
        · exact (hφ_seg1 t ⟨ht.1, hlt⟩).2
      have hφ1_pos_1 : ∀ t ∈ Icc 0 t_M, 0 < (φ t).1 := fun t ht ↦
        h1w₀_pos.trans (hφ1_gt_1w₀ t ht)
      let Ψ₁ : ℝ → ℝ := fun t ↦ t - H w₀ (φ t).1
      have hΨ₁_cont : ContinuousOn Ψ₁ (Icc 0 t_M) :=
        continuousOn_id.sub (ex317_antideriv_continuousOn
          (h.phi_sol.continuousOn_fst.mono Icc_subset_Ici_self) hφ1_pos_1
          fun t ht ↦ by linarith [hφ1_gt_1w₀ t ht])
      have hΨ₁_deriv : ∀ t ∈ Ioo 0 t_M,
          HasDerivAt Ψ₁ (1 - ex317F (φ t).1 (φ t).2 * (ex317F (φ t).1 w₀)⁻¹) t := fun t ht ↦ by
        have ht_icc : t ∈ Icc 0 t_M := ⟨ht.1.le, ht.2.le⟩
        have hne : (φ t).1 - (1 + w₀) ≠ 0 := by linarith [hφ1_gt_1w₀ t ht_icc]
        have hdH := ex317_antideriv_hasDerivAt h1w₀_pos (hφ1_pos_1 t ht_icc) hne
        have hd_comp := hdH.comp t (h.phi_sol.hasDerivAt_fst_of_pos ht.1)
        exact (((hasDerivAt_id t).sub hd_comp).congr_deriv (by ring))
      have hΨ₁_mono : MonotoneOn Ψ₁ (Icc 0 t_M) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t_M) hΨ₁_cont
          (fun t ht ↦
            (hΨ₁_deriv t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hΨ₁_deriv t ht).deriv]
        obtain ⟨hy_ge, hx_gt_0⟩ := hφ_seg1 t ⟨ht.1.le, ht.2⟩
        have hx_pos : 0 < (φ t).1 := h1w₀_pos.trans hx_gt_0
        have hfw₀_pos : 0 < ex317F (φ t).1 w₀ := by
          dsimp [ex317F]
          have hdiv : (φ t).1 < (φ t).1 ^ 2 / (1 + w₀) := by
            rw [lt_div_iff₀ h1w₀_pos]
            nlinarith
          linarith
        have hfle : ex317F (φ t).1 (φ t).2 ≤ ex317F (φ t).1 w₀ := by
          dsimp [ex317F]
          have hdiv : (φ t).1 ^ 2 / (1 + (φ t).2) ≤ (φ t).1 ^ 2 / (1 + w₀) :=
            div_le_div_of_nonneg_left (sq_nonneg _) h1w₀_pos (by linarith)
          linarith
        have hquot_le : ex317F (φ t).1 (φ t).2 * (ex317F (φ t).1 w₀)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hfw₀_pos]
          exact hfle
        linarith
      have hle_end : Ψ₁ 0 ≤ Ψ₁ t_M := hΨ₁_mono ⟨le_rfl, htM_pos.le⟩ ⟨htM_pos.le, le_rfl⟩ htM_pos.le
      dsimp [Ψ₁, H] at hle_end
      have hdiff := ex317_antideriv_diff (w := w₀) h.phi_init_pos
        (hφ1_pos_1 t_M ⟨htM_pos.le, le_rfl⟩)
        (by linarith [hφ1_gt_1w₀ 0 ⟨le_rfl, htM_pos.le⟩])
        (by linarith [hφ1_gt_1w₀ t_M ⟨htM_pos.le, le_rfl⟩])
      linarith
  have hseg2_bound : ex317Delta y_f (φ t_M).1 x_f ≤ t_φ - t_M := by
    have htM_lt_tφ : t_M < t_φ := lt_of_le_of_ne htM_le fun heq ↦ by
      linarith [heq ▸ hφ_end, hxf_lt_M]
    let Ψ₂ : ℝ → ℝ := fun t ↦ t - H y_f (φ t).1
    have hΨ₂_cont : ContinuousOn Ψ₂ (Icc t_M t_φ) :=
      continuousOn_id.sub (ex317_antideriv_continuousOn
        (h.phi_sol.continuousOn_fst.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htM_nn)))
        (fun t ht ↦ (hφ_seg2 t ht).2.2)
        (fun t ht ↦ by linarith [(hφ_seg2 t ht).2.1]))
    have hΨ₂_deriv : ∀ t ∈ Ioo t_M t_φ,
        HasDerivAt Ψ₂ (1 - ex317F (φ t).1 (φ t).2 * (ex317F (φ t).1 y_f)⁻¹) t := fun t ht ↦ by
      have ht_icc : t ∈ Icc t_M t_φ := ⟨ht.1.le, ht.2.le⟩
      obtain ⟨_, hx_lt, hx_pos⟩ := hφ_seg2 t ht_icc
      have hne : (φ t).1 - (1 + y_f) ≠ 0 := by linarith
      have hdH := ex317_antideriv_hasDerivAt h1yf_pos hx_pos hne
      have hd_comp := hdH.comp t (h.phi_sol.hasDerivAt_fst_of_pos (htM_nn.trans_lt ht.1))
      exact (((hasDerivAt_id t).sub hd_comp).congr_deriv (by ring))
    have hΨ₂_mono : MonotoneOn Ψ₂ (Icc t_M t_φ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t_M t_φ) hΨ₂_cont
        (fun t ht ↦
          (hΨ₂_deriv t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hΨ₂_deriv t ht).deriv]
      obtain ⟨hy_le, hx_lt_yf, hx_pos⟩ := hφ_seg2 t ⟨ht.1.le, ht.2.le⟩
      have hfy_neg : ex317F (φ t).1 y_f < 0 := by
        dsimp [ex317F]
        have hdiv : (φ t).1 ^ 2 / (1 + y_f) < (φ t).1 := by
          rw [div_lt_iff₀ h1yf_pos]
          nlinarith
        linarith
      have hfge : ex317F (φ t).1 y_f ≤ ex317F (φ t).1 (φ t).2 := by
        dsimp [ex317F]
        have h1yt_pos : 0 < 1 + (φ t).2 := by
          linarith [(mem_nonnegQuad_iff.mp (h.phi_nonneg t (htM_nn.trans ht.1.le))).2]
        have hdiv : (φ t).1 ^ 2 / (1 + y_f) ≤ (φ t).1 ^ 2 / (1 + (φ t).2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) h1yt_pos (by linarith)
        linarith
      have hquot_le : ex317F (φ t).1 (φ t).2 * (ex317F (φ t).1 y_f)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one_of_neg hfy_neg]
        exact hfge
      linarith
    have hle_end : Ψ₂ t_M ≤ Ψ₂ t_φ :=
      hΨ₂_mono ⟨le_rfl, htM_lt_tφ.le⟩ ⟨htM_lt_tφ.le, le_rfl⟩ htM_lt_tφ.le
    dsimp [Ψ₂, H] at hle_end
    have hdiff := ex317_antideriv_diff (w := y_f) (hxf_pos.trans hxf_lt_M) hxf_pos
      (by linarith [hyM_lt]) (by linarith [hxf_lt_M, hyM_lt])
    rw [hφ_end] at hle_end
    linarith
  -- Step 4: Combine via ex317_delcond_iff_delcond2
  have hdel : ex317Delta y_b (ψ 0).1 x_f <
      ex317Delta (φ 0).2 (φ 0).1 (φ t_M).1 + ex317Delta y_f (φ t_M).1 x_f := by
    refine (ex317_delcond_iff_delcond2 h.phi_init_pos hxf_pos h.psi_init_pos hxMr
      hxf_lt_M hxf_lt_xp hyr_side hyM_lt (by linarith [hxp_lt, hyb_ge_yf])).mpr ?_
    exact hcond3
  have ht_lt : t_ψ < t_φ := by linarith [htψ_lt_yb, hseg1_bound, hseg2_bound, hdel]
  have hcross : (ψ t_ψ).1 < (φ t_ψ).1 := by
    rw [hψ_end]
    exact hφ_gt_xf t_ψ ⟨htψ_pos.le, ht_lt⟩
  exact ⟨hyb_lt_ψ2, ht_lt, exhibitsTolerance_iff.mpr ⟨t_ψ, htψ_pos, hcross⟩⟩

end Example317

/-! ### 2. Example 3.18: General Inhibitory Models (Lines 701–725) -/

section GeneralInhibitoryModels

/-- First general inhibitory model `f(x, y) = a x^n / (1 + b y) - c x` (line 704). -/
noncomputable def genModel1F (a b c : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  a * x ^ n / (1 + b * y) - c * x

/-- Second general inhibitory model `f(x, y) = a x - b y^n` (line 705). -/
def genModel2F (a b : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  a * x - b * y ^ n

/-- Third general inhibitory model `f(x, y) = a x^n / (1 + b y^m) - c x` (line 706). -/
noncomputable def genModel3F (a b c : ℝ) (n m : ℕ) (x y : ℝ) : ℝ :=
  a * x ^ n / (1 + b * y ^ m) - c * x

/-- `nonnegQuad` is a region of inhibition for `genModel1F` whenever `0 ≤ a`, `0 ≤ b`. -/
theorem genModel1_isRegionOfInhibition {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    IsRegionOfInhibition (genModel1F a b c n) nonnegQuad := by
  refine isRegionOfInhibition_iff.mpr ⟨Subset.rfl, fun x y₁ y₂ hp₁ hp₂ hy ↦ ?_⟩
  dsimp [genModel1F]
  have hx : 0 ≤ a * x ^ n := mul_nonneg ha (pow_nonneg (mem_nonnegQuad_iff.mp hp₁).1 n)
  have hd1 : 0 < 1 + b * y₁ := by nlinarith [(mem_nonnegQuad_iff.mp hp₁).2]
  have hd2 : 1 + b * y₁ ≤ 1 + b * y₂ := by nlinarith
  have hdiv : a * x ^ n / (1 + b * y₂) ≤ a * x ^ n / (1 + b * y₁) :=
    div_le_div_of_nonneg_left hx hd1 hd2
  linarith

/-- `nonnegQuad` is a region of inhibition for `genModel2F` whenever `0 ≤ b`. -/
theorem genModel2_isRegionOfInhibition {a b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    IsRegionOfInhibition (genModel2F a b n) nonnegQuad := by
  refine isRegionOfInhibition_iff.mpr ⟨Subset.rfl, fun x y₁ y₂ hp₁ hp₂ hy ↦ ?_⟩
  dsimp [genModel2F]
  have hpow : y₁ ^ n ≤ y₂ ^ n := pow_le_pow_left₀ (mem_nonnegQuad_iff.mp hp₁).2 hy n
  nlinarith

/-- `nonnegQuad` is a region of inhibition for `genModel3F` whenever `0 ≤ a`, `0 ≤ b`. -/
theorem genModel3_isRegionOfInhibition {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n m : ℕ) :
    IsRegionOfInhibition (genModel3F a b c n m) nonnegQuad := by
  refine isRegionOfInhibition_iff.mpr ⟨Subset.rfl, fun x y₁ y₂ hp₁ hp₂ hy ↦ ?_⟩
  dsimp [genModel3F]
  have hx : 0 ≤ a * x ^ n := mul_nonneg ha (pow_nonneg (mem_nonnegQuad_iff.mp hp₁).1 n)
  have hd1 : 0 < 1 + b * y₁ ^ m := by
    have : 0 ≤ y₁ ^ m := pow_nonneg (mem_nonnegQuad_iff.mp hp₁).2 m
    nlinarith
  have hd2 : 1 + b * y₁ ^ m ≤ 1 + b * y₂ ^ m := by
    have : y₁ ^ m ≤ y₂ ^ m := pow_le_pow_left₀ (mem_nonnegQuad_iff.mp hp₁).2 hy m
    nlinarith
  have hdiv : a * x ^ n / (1 + b * y₂ ^ m) ≤ a * x ^ n / (1 + b * y₁ ^ m) :=
    div_le_div_of_nonneg_left hx hd1 hd2
  linarith

/-- Product of two inhibitory terms `f(x, y) = (a x + b y)(c x / (1 + d y) + h)` (line 717). -/
noncomputable def prodInhibF (a b c d h x y : ℝ) : ℝ :=
  (a * x + b * y) * (c * x / (1 + d * y) + h)

/-- Exact partial derivative `∂_y prodInhibF` matching line 722:
`∂_y f(x, y) = (c x (b - a d x) + b h (1 + d y)^2) / (1 + d y)^2`. -/
theorem prodInhib_hasDerivAt_snd {a b c d h x y : ℝ} (hden : 1 + d * y ≠ 0) :
    HasDerivAt (fun z ↦ prodInhibF a b c d h x z)
      ((c * x * (b - a * d * x) + b * h * (1 + d * y) ^ 2) / (1 + d * y) ^ 2) y := by
  have hd1 : HasDerivAt (fun z : ℝ ↦ a * x + b * z) b y := by
    simpa using ((hasDerivAt_id y).const_mul b).const_add (a * x)
  have hden_d : HasDerivAt (fun z : ℝ ↦ 1 + d * z) d y := by
    simpa using ((hasDerivAt_id y).const_mul d).const_add (1 : ℝ)
  have hd2 : HasDerivAt (fun z : ℝ ↦ c * x / (1 + d * z) + h)
      (-(c * x * d) / (1 + d * y) ^ 2) y := by
    refine (((hasDerivAt_const y (c * x)).div hden_d hden).add_const h).congr_deriv ?_
    field_simp [hden]
    ring
  refine (hd1.mul hd2).congr_deriv ?_
  field_simp [hden]
  ring

/-- Line 724: if `b < 0`, `a, c, d > 0`, and `h > 0`, then `nonnegQuad` is a region of
inhibition for `prodInhibF`. -/
theorem prodInhib_isRegionOfInhibition_of_h_pos {a b c d h : ℝ}
    (ha : 0 < a) (hb : b < 0) (hc : 0 < c) (hd : 0 < d) (hh : 0 < h) :
    IsRegionOfInhibition (prodInhibF a b c d h) nonnegQuad := by
  refine isRegionOfInhibition_of_deriv_snd_nonpos Subset.rfl
    (fun x y₁ hy₁ y₂ hy₂ a' b' ha' hb' hab' ↦ by
      simp only [smul_eq_mul]
      exact mem_nonnegQuad_iff.mpr
        ⟨(mem_nonnegQuad_iff.mp hy₁).1,
         by nlinarith [(mem_nonnegQuad_iff.mp hy₁).2, (mem_nonnegQuad_iff.mp hy₂).2]⟩)
    (fun x y hp ↦ prodInhib_hasDerivAt_snd (by nlinarith [(mem_nonnegQuad_iff.mp hp).2]))
    (fun x y hp ↦ ?_)
  have hx0 : 0 ≤ x := (mem_nonnegQuad_iff.mp hp).1
  have hy0 : 0 ≤ y := (mem_nonnegQuad_iff.mp hp).2
  have hden_pos : 0 < (1 + d * y) ^ 2 := sq_pos_of_pos (by nlinarith)
  refine div_nonpos_of_nonpos_of_nonneg ?_ hden_pos.le
  have h1 : c * x * (b - a * d * x) ≤ 0 := by
    have hadx : 0 ≤ a * d * x := mul_nonneg (mul_nonneg ha.le hd.le) hx0
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le hx0) (by linarith)
  have h2 : b * h * (1 + d * y) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_neg_of_neg_of_pos hb hh).le hden_pos.le
  linarith

/-- Line 725: if `b < 0`, `a, c, d > 0`, and `h < 0`, then `∂_y prodInhibF` changes sign on
`nonnegQuad`: it is strictly positive at `(0, 0)` and strictly negative at `(x, 0)` for
sufficiently large `x`. -/
theorem prodInhib_sign_change_of_h_neg {a b c d h : ℝ}
    (ha : 0 < a) (hb : b < 0) (hc : 0 < c) (hd : 0 < d) (hh : h < 0) :
    ∃ x₂ > 0,
      HasDerivAt (fun z ↦ prodInhibF a b c d h 0 z) (b * h) 0 ∧ 0 < b * h ∧
      ∃ fy₂ : ℝ, HasDerivAt (fun z ↦ prodInhibF a b c d h x₂ z) fy₂ 0 ∧ fy₂ < 0 := by
  let x₂ : ℝ := ((-b) * (-h)) / (a * c * d) + 1
  have hx₂_gt1 : 1 < x₂ := by
    dsimp [x₂]
    linarith [div_pos (mul_pos (neg_pos.mpr hb) (neg_pos.mpr hh)) (mul_pos (mul_pos ha hc) hd)]
  have hx₂ : 0 < x₂ := by linarith
  refine ⟨x₂, hx₂, ?_, mul_pos_of_neg_of_neg hb hh,
    (c * x₂ * (b - a * d * x₂) + b * h * (1 + d * 0) ^ 2) / (1 + d * 0) ^ 2,
    prodInhib_hasDerivAt_snd (by norm_num), ?_⟩
  · exact (prodInhib_hasDerivAt_snd (a := a) (b := b) (c := c) (d := d) (h := h)
      (x := 0) (y := 0) (by norm_num)).congr_deriv (by ring)
  · simp only [mul_zero, add_zero, one_pow, div_one]
    have h1 : c * x₂ * b < 0 := mul_neg_of_pos_of_neg (mul_pos hc hx₂) hb
    have hacd : 0 < a * c * d := mul_pos (mul_pos ha hc) hd
    have h2 : b * h < a * c * d * x₂ := by
      have hmul : (a * c * d) * x₂ = (-b) * (-h) + a * c * d := by
        dsimp [x₂]; field_simp [hacd.ne']
      linarith [show (-b) * (-h) = b * h by ring]
    have hmul2 : b * h < a * c * d * x₂ * x₂ := by
      have hpos_acd : 0 < a * c * d * x₂ := mul_pos hacd hx₂
      nlinarith
    have h3 : c * x₂ * (b - a * d * x₂) + b * h =
        c * x₂ * b + (b * h - a * c * d * x₂ * x₂) := by ring
    linarith

end GeneralInhibitoryModels

end Papers.arxiv_0804_0248
