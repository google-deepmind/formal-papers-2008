module

public import Papers.arxiv_0804_0248.Examples

/-!
# Nonlinear Isocline and Inhibition Examples II (`arXiv:0804.0248v1`, Section 3.4)

Formalization of Examples 3.19 and 3.20 (`\label{sub: examples}`, `Day_Article.tex` lines 727–923)
of Judy Day, Jonathan Rubin, and Carson C. Chow, *Competition between transients in the rate of
approach to a fixed point* (`arXiv:0804.0248v1`, DOI `10.1137/080718929`,
`Day_Article.tex`):

1. **Example 3.19 (`\label{EX: Isoclines_NL_Example1}`, lines 727–815)**:
   - Vector field (`\label{System: NLExample1}`):
     `ex318F x y = (0.5 * x - y) * (0.1 * x / (1 + y) - 1)`, `ex318G x y = 0.4 * x - y`.
   - Local Lipschitz continuity on `nonnegQuad` (`ex318_locallyLipschitzOn`) and stable real node
     at `(0, 0)` (`ex318_isStableRealNodeAtZero`).
   - Quadratic isocline branches `ex318IsoTop` / `ex318IsoBot`
     (`\label{EQN: Iso_NL_ex1_Top curves}`, `\label{EQN: Iso_NL_ex1_Bottom curves}`,
     `ex318_mem_xIsocline_iff`).
   - Inhibition boundary $y = -1 + \sqrt{x(x + 2)/20}$ (`20(1 + y)^2 = x(x + 2)`, where
     $1/\sqrt{20} \approx 0.2236$; `ex318_hasDerivAt_snd`, `ex318_isStrictRegionOfInhibition_below`,
     `ex318_not_regionOfInhibition_above`).
   - Case 1 phase-plane exclusion (`ex318_case1_and_speed`) proved directly from `φ` staying above
     the inhibition boundary (`x(x + 2) ≤ 20(1 + y)^2`) and `IsBoundedBelowNonneg φ ψ`, plus
     trajectory crossing and `ExhibitsTolerance` for `φ(0) = (2, 1/2)` vs `ψ(0) = (2, 0)`
     (`ex318_tolerance_at_two_zero`).

2. **Example 3.20 (`\label{EX: Isoclines_NL_Example3}`, lines 818–922)**:
   - Vector field (`\label{System: NLExample3}`):
     `ex319F x y = x * ((1 + y ^ 2) / (1 - y + y ^ 2) - 1.9)`, `ex319G x y = x - y`.
   - Local Lipschitz continuity on `nonnegQuad` (`ex319_locallyLipschitzOn`) and equilibria
     (`ex319_isStableRealNodeAtZero`, `ex319_equilibria_stability`): `(0, 0)` stable real node,
     `(y_-, y_-)` (`y_- = (19 - √37) / 18 ≈ 0.72`) saddle point, and `(y_+, y_+)`
     (`y_+ = (19 + √37) / 18 ≈ 1.4`) stable spiral.
   - Quadratic isocline branches `ex319IsoTop` / `ex319IsoBot`
     (`\label{EQN: Iso_NL_ex3_Top curves}`, `\label{EQN: Iso_NL_ex3_Bottom curves}`,
     `ex319_mem_xIsocline_iff`) and disjoint subregions $\alpha, \beta, \gamma, \delta$
     (`ex319SubAlpha`, `ex319SubBeta`, `ex319SubGamma`, `ex319SubDelta`) with inhibition
     classification (`ex319_subregions_inhibition`).
   - Strict positivity of `φ₁(t)` along forward solutions (`ex319_fst_pos_of_init_pos`), Case 2
     phase-plane exclusion (`ex319_case2_exclusion`), and Case 3 subregion dichotomy
     (`ex319_case3_dichotomy`).

## Formalization notes

None for the declarations in this module. (The declaration prefixes `ex318*` and `ex319*`
correspond to compiled Examples 3.19 and 3.20, respectively, following the `siamltex` shared
theorem/example counter.)
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_0804_0248

/-! ### 1. Example 3.19 (`\label{EX: Isoclines_NL_Example1}`) -/

section Example318

/-- First component `f(x, y) = (0.5 x - y)(0.1 x / (1 + y) - 1)` of `\label{System: NLExample1}`. -/
noncomputable def ex318F (x y : ℝ) : ℝ :=
  (1 / 2 * x - y) * (1 / 10 * x / (1 + y) - 1)

/-- Second component `g(x, y) = 0.4 x - y` of `\label{System: NLExample1}`. -/
noncomputable def ex318G (x y : ℝ) : ℝ :=
  2 / 5 * x - y

/-- The vector field `(ex318F, ex318G)` is locally Lipschitz on `nonnegQuad`. -/
theorem ex318_locallyLipschitzOn :
    LocallyLipschitzOn nonnegQuad (planarField ex318F ex318G) := by
  have hconv : Convex ℝ {p : ℝ × ℝ | -1 < p.2} :=
    (convex_Ioi (-1 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hcont : ContDiffOn ℝ 1 (planarField ex318F ex318G) {p : ℝ × ℝ | -1 < p.2} := by
    rw [planarField_def]
    refine ContDiffOn.prodMk (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · exact (((contDiffAt_const.mul contDiffAt_fst).sub contDiffAt_snd).mul
        ((((contDiffAt_const.mul contDiffAt_fst).div (contDiffAt_const.add contDiffAt_snd)
          (by dsimp at hp; linarith))).sub contDiffAt_const)).contDiffWithinAt
    · exact ((contDiffAt_const.mul contDiffAt_fst).sub contDiffAt_snd).contDiffWithinAt
  exact (hcont.locallyLipschitzOn hconv).mono fun p hp ↦ by
    change -1 < p.2
    linarith [(mem_nonnegQuad_iff.mp hp).2]

/-- `(0, 0)` is a stable real node for `\label{System: NLExample1}` (line 736). -/
theorem ex318_isStableRealNodeAtZero : IsStableRealNodeAtZero ex318F ex318G := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (-1 / 2 : ℝ) else 1) else (if j = 0 then 2 / 5 else -1)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ ex318F p.1 p.2)
      ((-1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
    have ha : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 / 2 * p.1 - p.2)
        ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul (1 / 2 : ℝ)).sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))
    have hb_num : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 / 10 * p.1)
        ((1 / 10 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul (1 / 10 : ℝ)
    have hb_inv1 : HasDerivAt (fun y : ℝ ↦ (1 + y)⁻¹) (-1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).inv (by norm_num)).congr_deriv (by norm_num)
    have hb_inv : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + p.2)⁻¹)
        ((-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      have hc := hb_inv1.comp_hasFDerivAt (0, 0)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))
      exact (show HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + p.2)⁻¹) _ (0, 0) from hc).congr_fderiv
        (ContinuousLinearMap.ext fun p ↦ by simp)
    have hb : HasFDerivAt (fun p : ℝ × ℝ ↦ 1 / 10 * p.1 / (1 + p.2) - 1)
        ((1 / 10 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      have hdiv := (hb_num.mul hb_inv).sub_const (1 : ℝ)
      exact (hdiv.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by simp [div_eq_mul_inv])).congr_fderiv
        (ContinuousLinearMap.ext fun p ↦ by simp)
    have hmul := ha.mul hb
    exact (show HasFDerivAt (fun p : ℝ × ℝ ↦ ex318F p.1 p.2) _ (0, 0) from hmul).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp; ring)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ ex318G p.1 p.2)
      ((2 / 5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).const_mul (2 / 5 : ℝ)).sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))
  have hfderiv : HasFDerivAt (planarField ex318F ex318G) (ODE.prodMatrixCLM J) (0, 0) := by
    rw [planarField_def]
    refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_)
    · simp [J, ODE.prodMatrixCLM_apply]
    · simp [J, ODE.prodMatrixCLM_apply, sub_eq_add_neg]
  exact isStableRealNodeAtZero_of_hasFDerivAt (by simp [planarField_apply, ex318F, ex318G])
    hfderiv (by simp [J, Matrix.trace_fin_two]; norm_num)
    (by simp [J, Matrix.det_fin_two]; norm_num)
    (by simp [J, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num)

/-- Top isocline branch `y^{(1)}` (`\label{EQN: Iso_NL_ex1_Top curves}`, line 739). -/
noncomputable def ex318IsoTop (C x : ℝ) : ℝ :=
  3 / 10 * x - 1 / 2 + 1 / 2 * C +
    1 / 10 * Real.sqrt (4 * x ^ 2 + 20 * x + 30 * x * C + 25 + 50 * C + 25 * C ^ 2)

/-- Bottom isocline branch `y^{(2)}` (`\label{EQN: Iso_NL_ex1_Bottom curves}`, line 742). -/
noncomputable def ex318IsoBot (C x : ℝ) : ℝ :=
  3 / 10 * x - 1 / 2 + 1 / 2 * C -
    1 / 10 * Real.sqrt (4 * x ^ 2 + 20 * x + 30 * x * C + 25 + 50 * C + 25 * C ^ 2)

/-- Characterization of `xIsocline ex318F C` via `\label{EQN: Iso_NL_ex1_Top curves}` and
`\label{EQN: Iso_NL_ex1_Bottom curves}` when the discriminant is nonnegative. -/
theorem ex318_mem_xIsocline_iff {C x y : ℝ} (hy : 1 + y ≠ 0)
    (hdisc : 0 ≤ 4 * x ^ 2 + 20 * x + 30 * x * C + 25 + 50 * C + 25 * C ^ 2) :
    (x, y) ∈ xIsocline ex318F C ↔ y = ex318IsoTop C x ∨ y = ex318IsoBot C x := by
  rw [mem_xIsocline_iff]
  let D := 4 * x ^ 2 + 20 * x + 30 * x * C + 25 + 50 * C + 25 * C ^ 2
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc
  have hquad :
      ex318F x y = C ↔ (10 * y - (3 * x - 5 + 5 * C)) ^ 2 = D := by
    dsimp [ex318F, D]
    have hmul_id : (1 / 2 * x - y) * (1 / 10 * x / (1 + y) - 1) * (1 + y) =
        (1 / 2 * x - y) * (1 / 10 * x - (1 + y)) := by
      have hsub : (1 / 10 * x / (1 + y) - 1) * (1 + y) = 1 / 10 * x - (1 + y) := by
        rw [sub_mul, div_mul_cancel₀ _ hy, one_mul]
      rw [mul_assoc, hsub]
    constructor
    · intro h
      have h0 : (1 / 2 * x - y) * (1 / 10 * x - (1 + y)) = C * (1 + y) := by
        rw [← hmul_id, h]
      have h1 : (x - 2 * y) * (x - 10 * (1 + y)) = 20 * C * (1 + y) := by
        linear_combination 20 * h0
      linear_combination 5 * h1
    · intro h
      have h1 : (x - 2 * y) * (x - 10 * (1 + y)) = 20 * C * (1 + y) := by
        linear_combination (1 / 5 : ℝ) * h
      have h2 : (1 / 2 * x - y) * (1 / 10 * x - (1 + y)) = C * (1 + y) := by linarith
      have h3 : (1 / 2 * x - y) * (1 / 10 * x / (1 + y) - 1) * (1 + y) = C * (1 + y) :=
        hmul_id.trans h2
      exact mul_right_cancel₀ hy h3
  rw [hquad, ← hsq, sq_eq_sq_iff_eq_or_eq_neg]
  dsimp [ex318IsoTop, ex318IsoBot, D]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- Partial derivative `∂_y ex318F(x, y) = (20 (1 + y)^2 - x (x + 2)) / (20 (1 + y)^2)`
(line 747). -/
theorem ex318_hasDerivAt_snd {x y : ℝ} (hy : 1 + y ≠ 0) :
    HasDerivAt (fun z ↦ ex318F x z) ((20 * (1 + y) ^ 2 - x * (x + 2)) / (20 * (1 + y) ^ 2)) y := by
  have hd1 : HasDerivAt (fun z : ℝ ↦ 1 / 2 * x - z) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (1 / 2 * x)
  have hden : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := (hasDerivAt_id y).const_add (1 : ℝ)
  have hd2 : HasDerivAt (fun z : ℝ ↦ 1 / 10 * x / (1 + z) - 1)
      (-(1 / 10 * x) / (1 + y) ^ 2) y := by
    refine (((hasDerivAt_const y (1 / 10 * x)).div hden hy).sub_const (1 : ℝ)).congr_deriv ?_
    field_simp [hy]; ring
  refine (hd1.mul hd2).congr_deriv ?_
  field_simp [hy]; ring

/-- Line 750: the region below `y = -1 + √(x(x+2)/20)` (`20(1+y)^2 < x(x+2)`) in `nonnegQuad` is
a strict region of inhibition for `ex318F`. -/
theorem ex318_isStrictRegionOfInhibition_below :
    IsStrictRegionOfInhibition ex318F
      {p : ℝ × ℝ | p ∈ nonnegQuad ∧ 20 * (1 + p.2) ^ 2 < p.1 * (p.1 + 2)} := by
  refine isStrictRegionOfInhibition_of_deriv_snd_neg (fun _ hp ↦ hp.1)
    (fun x y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      refine ⟨mem_nonnegQuad_iff.mpr
        ⟨(mem_nonnegQuad_iff.mp hy₁.1).1,
         by nlinarith [(mem_nonnegQuad_iff.mp hy₁.1).2, (mem_nonnegQuad_iff.mp hy₂.1).2]⟩, ?_⟩
      dsimp only
      rcases le_total y₁ y₂ with h12 | h21
      · have hy_le : a * y₁ + b * y₂ ≤ y₂ := by
          have : a * y₁ + b * y₂ ≤ a * y₂ + b * y₂ := by nlinarith
          linarith [show a * y₂ + b * y₂ = y₂ by linear_combination y₂ * hab]
        have h1y_nn : 0 ≤ 1 + (a * y₁ + b * y₂) := by
          nlinarith [(mem_nonnegQuad_iff.mp hy₁.1).2, (mem_nonnegQuad_iff.mp hy₂.1).2]
        have hsq_le : (1 + (a * y₁ + b * y₂)) ^ 2 ≤ (1 + y₂) ^ 2 := by nlinarith
        linarith [hy₂.2]
      · have hy_le : a * y₁ + b * y₂ ≤ y₁ := by
          have : a * y₁ + b * y₂ ≤ a * y₁ + b * y₁ := by nlinarith
          linarith [show a * y₁ + b * y₁ = y₁ by linear_combination y₁ * hab]
        have h1y_nn : 0 ≤ 1 + (a * y₁ + b * y₂) := by
          nlinarith [(mem_nonnegQuad_iff.mp hy₁.1).2, (mem_nonnegQuad_iff.mp hy₂.1).2]
        have hsq_le : (1 + (a * y₁ + b * y₂)) ^ 2 ≤ (1 + y₁) ^ 2 := by nlinarith
        linarith [hy₁.2])
    (fun x y hp ↦ ex318_hasDerivAt_snd (by linarith [(mem_nonnegQuad_iff.mp hp.1).2]))
    (fun x y hp ↦ ?_)
  have hden_pos : 0 < 20 * (1 + y) ^ 2 := by nlinarith [(mem_nonnegQuad_iff.mp hp.1).2]
  exact div_neg_of_neg_of_pos (by linarith [hp.2]) hden_pos

/-- Line 749: the portion of `nonnegQuad` above `y = -1 + √(x(x+2)/20)` (`x(x+2) < 20(1+y)^2`) is
not a region of inhibition for `ex318F`, since `y ↦ ex318F x y` is strictly increasing there. -/
theorem ex318_not_regionOfInhibition_above :
    ¬ IsRegionOfInhibition ex318F
      {p : ℝ × ℝ | p ∈ nonnegQuad ∧ p.1 * (p.1 + 2) < 20 * (1 + p.2) ^ 2} := by
  intro hΩ
  have hp1 : ((0 : ℝ), (0 : ℝ)) ∈
      {p : ℝ × ℝ | p ∈ nonnegQuad ∧ p.1 * (p.1 + 2) < 20 * (1 + p.2) ^ 2} :=
    ⟨mem_nonnegQuad_iff.mpr ⟨le_rfl, le_rfl⟩, by norm_num⟩
  have hp2 : ((0 : ℝ), (1 : ℝ)) ∈
      {p : ℝ × ℝ | p ∈ nonnegQuad ∧ p.1 * (p.1 + 2) < 20 * (1 + p.2) ^ 2} :=
    ⟨mem_nonnegQuad_iff.mpr ⟨le_rfl, by norm_num⟩, by norm_num⟩
  have hle := (isRegionOfInhibition_iff.mp hΩ).2 hp1 hp2 (by norm_num)
  dsimp [ex318F] at hle
  norm_num at hle

/-- Example 3.19 Case 1 phase-plane exclusion and initial speed comparison (lines 786–803): if `ψ`
is bounded below by `φ` on `s₁, s₂ ≥ 0` and `φ` never enters the open region of inhibition
(`(φ t).1 * ((φ t).1 + 2) ≤ 20 * (1 + (φ t).2)^2` for all `t ≥ 0`), then `y ↦ ex318F x y` is
strictly increasing between `(φ s₂).2` and `(ψ s₁).2` at every equal-`x` pair, ruling out any
region of inhibition containing both points and yielding `NotExhibitsTolerance φ ψ` by
Proposition 3.14; moreover at `(2, 0)` vs `(2, 1/2)` we have
`ex318F 2 0 < ex318F 2 (1/2) < 0`. -/
theorem ex318_case1_and_speed {φ ψ : ℝ → ℝ × ℝ} (h : StandingAssumptions ex318F ex318G φ ψ) :
    (IsBoundedBelowNonneg φ ψ →
      (∀ t ≥ 0, (φ t).1 * ((φ t).1 + 2) ≤ 20 * (1 + (φ t).2) ^ 2) →
      NotExhibitsTolerance φ ψ) ∧
    (ex318F 2 0 < ex318F 2 (1 / 2) ∧ ex318F 2 (1 / 2) < 0) := by
  refine ⟨fun hbb hφ_above ↦ ?_, ?_⟩
  · rw [notExhibitsTolerance_iff_not h.a3]
    intro htol
    obtain ⟨Ω, hΩ, s₁, s₂, hs₁, hs₂, heq, hψΩ, hφΩ⟩ :=
      exists_regionOfInhibition_of_nonneg_times h hbb htol
    have hy_lt : (φ s₂).2 < (ψ s₁).2 := isBoundedBelowNonneg_iff.mp hbb s₂ s₁ hs₂ hs₁ heq.symm
    have hy₁_nn : 0 ≤ (φ s₂).2 := (mem_nonnegQuad_iff.mp (h.phi_nonneg s₂ hs₂)).2
    let x := (φ s₂).1
    have hψΩ' : (x, (ψ s₁).2) ∈ Ω := by
      dsimp [x]; rw [← heq]; exact hψΩ
    have hle_inhib : ex318F x (ψ s₁).2 ≤ ex318F x (φ s₂).2 :=
      (isRegionOfInhibition_iff.mp hΩ).2 hφΩ hψΩ' hy_lt.le
    have hstrict : StrictMonoOn (fun y ↦ ex318F x y) (Icc (φ s₂).2 (ψ s₁).2) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun y hy ↦
          (ex318_hasDerivAt_snd (by linarith [hy.1, hy₁_nn])).continuousAt.continuousWithinAt)
        fun y hy ↦ ?_
      rw [interior_Icc] at hy
      have hy_pos : 0 < 1 + y := by linarith [hy.1, hy₁_nn]
      rw [(ex318_hasDerivAt_snd hy_pos.ne').deriv]
      have hsq_gt : (1 + (φ s₂).2) ^ 2 < (1 + y) ^ 2 := by nlinarith [hy.1, hy₁_nn]
      have hnum_pos : 0 < 20 * (1 + y) ^ 2 - x * (x + 2) := by
        linarith [hφ_above s₂ hs₂, hsq_gt]
      exact div_pos hnum_pos (by positivity)
    have hlt_f : ex318F x (φ s₂).2 < ex318F x (ψ s₁).2 :=
      hstrict ⟨le_rfl, hy_lt.le⟩ ⟨hy_lt.le, le_rfl⟩ hy_lt
    linarith
  · dsimp [ex318F]
    norm_num

/-- Lines 799–801: for trajectories `φ, ψ` under `StandingAssumptions ex318F ex318G φ ψ` starting
at `φ(0) = (2, 1/2)` and `ψ(0) = (2, 0)`, since `ex318F 2 0 = -4/5 < -13/20 = ex318F 2 (1/2) < 0`,
`ψ₁(t) < φ₁(t)` holds for all sufficiently small `t > 0`, so `ExhibitsTolerance φ ψ` holds (together
with an open neighborhood of initial conditions in `Γ^{x_r = 2}_{(0, 0)}` around `(2, 0)` by
Proposition 2.7). -/
theorem ex318_tolerance_at_two_zero {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions ex318F ex318G φ ψ)
    (hφ0 : φ 0 = (2, 1 / 2)) (hψ0 : ψ 0 = (2, 0)) :
    (∃ δ > 0, ∀ t ∈ Ioo 0 δ, (ψ t).1 < (φ t).1) ∧
    ExhibitsTolerance φ ψ ∧
    (∃ r > 0, ∀ p_k ∈ Metric.ball (2, 0) r ∩ basinPosRight ex318F ex318G 2,
      ∃ ψ_k : ℝ → ℝ × ℝ, ψ_k 0 = p_k ∧ IsForwardSol ex318F ex318G ψ_k ∧
        (∀ t ≥ 0, ψ_k t ∈ nonnegQuad) ∧ Tendsto ψ_k atTop (𝓝 (0, 0)) ∧
        ExhibitsTolerance φ ψ_k) := by
  have hd_ψ := h.psi_sol.hasDerivWithinAt_fst le_rfl
  have hd_φ := h.phi_sol.hasDerivWithinAt_fst le_rfl
  have hd_sub : HasDerivWithinAt (fun t ↦ (ψ t).1 - (φ t).1)
      (ex318F (ψ 0).1 (ψ 0).2 - ex318F (φ 0).1 (φ 0).2) (Ioi 0) 0 :=
    (hd_ψ.sub hd_φ).mono Ioi_subset_Ici_self
  have hf_neg : ex318F (ψ 0).1 (ψ 0).2 - ex318F (φ 0).1 (φ 0).2 < 0 := by
    rw [hφ0, hψ0]; dsimp [ex318F]; norm_num
  have hts := hasDerivWithinAt_iff_tendsto_slope.mp hd_sub
  rw [sdiff_singleton_eq_self (lt_irrefl 0)] at hts
  have hev := hts.eventually (gt_mem_nhds hf_neg)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hioo : ∀ t ∈ Ioo 0 δ, (ψ t).1 < (φ t).1 := fun t ht ↦ by
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
    have hsl : slope (fun s ↦ (ψ s).1 - (φ s).1) 0 t < 0 := hball ⟨hdist, ht.1⟩
    rw [slope_def_field, hφ0, hψ0] at hsl
    simp only [sub_self, sub_zero] at hsl
    have hnum_neg : (ψ t).1 - (φ t).1 < 0 := by
      have := mul_neg_of_neg_of_pos hsl ht.1
      rwa [div_mul_cancel₀ _ ht.1.ne'] at this
    linarith
  have htol : ExhibitsTolerance φ ψ :=
    exhibitsTolerance_iff.mpr ⟨δ / 2, by linarith, hioo (δ / 2) ⟨by linarith, by linarith⟩⟩
  have hball_right := exists_ball_exhibitsTolerance_right h htol
  rw [hψ0, show (φ 0).1 = 2 by rw [hφ0]] at hball_right
  exact ⟨⟨δ, hδ, hioo⟩, htol, hball_right⟩

end Example318

/-! ### 2. Example 3.20 (`\label{EX: Isoclines_NL_Example3}`) -/

section Example319

/-- First component `f(x, y) = x ((1 + y^2)/(1 - y + y^2) - 1.9)` of
`\label{System: NLExample3}`. -/
noncomputable def ex319F (x y : ℝ) : ℝ :=
  x * ((1 + y ^ 2) / (1 - y + y ^ 2) - 19 / 10)

/-- Second component `g(x, y) = x - y` of `\label{System: NLExample3}`. -/
def ex319G (x y : ℝ) : ℝ :=
  x - y

private lemma ex319_denom_pos (y : ℝ) : 0 < 1 - y + y ^ 2 := by
  have h : 1 - y + y ^ 2 = (y - 1 / 2) ^ 2 + 3 / 4 := by ring
  nlinarith [sq_nonneg (y - 1 / 2)]

/-- The vector field `(ex319F, ex319G)` is locally Lipschitz on `nonnegQuad`. -/
theorem ex319_locallyLipschitzOn :
    LocallyLipschitzOn nonnegQuad (planarField ex319F ex319G) := by
  have hcont : ContDiff ℝ 1 (planarField ex319F ex319G) := by
    rw [planarField_def, contDiff_iff_contDiffAt]
    intro p
    refine ContDiffAt.prodMk ?_ ?_
    · exact contDiffAt_fst.mul
        (((contDiffAt_const.add (contDiffAt_snd.pow 2)).div
          ((contDiffAt_const.sub contDiffAt_snd).add (contDiffAt_snd.pow 2))
          (ex319_denom_pos p.2).ne').sub contDiffAt_const)
    · exact contDiffAt_fst.sub contDiffAt_snd
  exact hcont.locallyLipschitz.locallyLipschitzOn.mono (subset_univ _)

private lemma ex319_quot_hasDerivAt (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (1 + z ^ 2) / (1 - z + z ^ 2) - 19 / 10)
      ((1 - y ^ 2) / (1 - y + y ^ 2) ^ 2) y := by
  have hden0 : 1 - y + y ^ 2 ≠ 0 := (ex319_denom_pos y).ne'
  have hnum : HasDerivAt (fun z : ℝ ↦ (1 : ℝ) + z ^ 2) (2 * y) y :=
    (((hasDerivAt_id y).pow 2).const_add (1 : ℝ)).congr_deriv (by simp)
  have hden : HasDerivAt (fun z : ℝ ↦ (1 : ℝ) - z + z ^ 2) (-1 + 2 * y) y :=
    (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
      ((hasDerivAt_id y).pow 2)).congr_deriv (by simp)
  refine ((hnum.div hden hden0).sub_const (19 / 10 : ℝ)).congr_deriv ?_
  field_simp [hden0]; ring

private lemma ex319_quot_hasFDerivAt (x y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + p.2 ^ 2) / (1 - p.2 + p.2 ^ 2) - 19 / 10)
      (((1 - y ^ 2) / (1 - y + y ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have hc := (ex319_quot_hasDerivAt y).comp_hasFDerivAt (x, y)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (x, y)))
  exact (show HasFDerivAt (fun p : ℝ × ℝ ↦ (1 + p.2 ^ 2) / (1 - p.2 + p.2 ^ 2) - 19 / 10) _ (x, y)
    from hc).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp)

/-- `(0, 0)` is a stable real node for `\label{System: NLExample3}`. -/
theorem ex319_isStableRealNodeAtZero : IsStableRealNodeAtZero ex319F ex319G := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (-9 / 10 : ℝ) else 0) else (if j = 0 then 1 else -1)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ ex319F p.1 p.2)
      ((-9 / 10 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
    have hq := ex319_quot_hasFDerivAt 0 0
    have hmul := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).mul hq
    exact (show HasFDerivAt (fun p : ℝ × ℝ ↦ ex319F p.1 p.2) _ (0, 0) from hmul).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp; norm_num)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ ex319G p.1 p.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))).sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0)))
  have hfderiv : HasFDerivAt (planarField ex319F ex319G) (ODE.prodMatrixCLM J) (0, 0) := by
    rw [planarField_def]
    refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_)
    · simp [J, ODE.prodMatrixCLM_apply]
    · simp [J, ODE.prodMatrixCLM_apply, sub_eq_add_neg]
  exact isStableRealNodeAtZero_of_hasFDerivAt (by simp [planarField_apply, ex319F, ex319G])
    hfderiv (by simp [J, Matrix.trace_fin_two]; norm_num)
    (by simp [J, Matrix.det_fin_two]; norm_num)
    (by simp [J, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num)

/-- Line 848 equilibria and linear stability: `(y_-, y_-)` (`y_- = (19 - √37) / 18 ≈ 0.72`) and
`(y_+, y_+)` (`y_+ = (19 + √37) / 18 ≈ 1.4`) are exact equilibria of `(ex319F, ex319G)`,
`(y_-, y_-)` is a saddle point (not Lyapunov stable), and `(y_+, y_+)` is a stable spiral
(locally asymptotically stable with complex conjugate eigenvalues of negative real part). -/
theorem ex319_equilibria_stability :
    let ym : ℝ := (19 - Real.sqrt 37) / 18
    let yp : ℝ := (19 + Real.sqrt 37) / 18
    planarField ex319F ex319G (ym, ym) = (0, 0) ∧
    planarField ex319F ex319G (yp, yp) = (0, 0) ∧
    ¬ ODE.IsLyapunovStable (planarField ex319F ex319G) (ym, ym) ∧
    ODE.IsLocallyAsymptoticallyStable (planarField ex319F ex319G) (yp, yp) ∧
    ∃ Jp : Matrix (Fin 2) (Fin 2) ℝ,
      HasFDerivAt (planarField ex319F ex319G) (ODE.prodMatrixCLM Jp) (yp, yp) ∧
      Jp.trace < 0 ∧ 0 < Jp.det ∧ Jp.trace ^ 2 < 4 * Jp.det := by
  intro ym yp
  have hsqrt_sq : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt6 : (6 : ℝ) < Real.sqrt 37 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt7 : Real.sqrt 37 < 7 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hym_quad : 9 * ym ^ 2 - 19 * ym + 9 = 0 := by
    dsimp [ym]; linear_combination (1 / 36 : ℝ) * hsqrt_sq
  have hyp_quad : 9 * yp ^ 2 - 19 * yp + 9 = 0 := by
    dsimp [yp]; linear_combination (1 / 36 : ℝ) * hsqrt_sq
  have hym_eq0 : planarField ex319F ex319G (ym, ym) = (0, 0) := by
    have hden : 1 - ym + ym ^ 2 ≠ 0 := (ex319_denom_pos ym).ne'
    simp only [planarField_apply, ex319F, ex319G, sub_self, Prod.mk.injEq, and_true]
    refine mul_eq_zero.mpr (Or.inr ?_)
    rw [sub_eq_zero, div_eq_iff hden]
    linarith [hym_quad]
  have hyp_eq0 : planarField ex319F ex319G (yp, yp) = (0, 0) := by
    have hden : 1 - yp + yp ^ 2 ≠ 0 := (ex319_denom_pos yp).ne'
    simp only [planarField_apply, ex319F, ex319G, sub_self, Prod.mk.injEq, and_true]
    refine mul_eq_zero.mpr (Or.inr ?_)
    rw [sub_eq_zero, div_eq_iff hden]
    linarith [hyp_quad]
  let J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦ Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      (if j = 0 then ((1 + y ^ 2) / (1 - y + y ^ 2) - 19 / 10)
       else (y * (1 - y ^ 2) / (1 - y + y ^ 2) ^ 2))
    else (if j = 0 then (1 : ℝ) else -1)
  have hf_fderiv : ∀ y : ℝ,
      HasFDerivAt (planarField ex319F ex319G) (ODE.prodMatrixCLM (J y)) (y, y) := by
    intro y
    have hq := ex319_quot_hasFDerivAt y y
    have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ ex319F p.1 p.2)
        (((1 + y ^ 2) / (1 - y + y ^ 2) - 19 / 10) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (y * (1 - y ^ 2) / (1 - y + y ^ 2) ^ 2) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) (y, y) := by
      have hmul := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (y, y))).mul hq
      exact (show HasFDerivAt (fun p : ℝ × ℝ ↦ ex319F p.1 p.2) _ (y, y) from hmul).congr_fderiv
        (ContinuousLinearMap.ext fun p ↦ by simp; ring)
    have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ ex319G p.1 p.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) (y, y) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (y, y))).sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (y, y)))
    rw [planarField_def]
    refine (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_)
    · simp [J, ODE.prodMatrixCLM_apply]
    · simp [J, ODE.prodMatrixCLM_apply, sub_eq_add_neg]
  have hcont : ContDiff ℝ 1 (planarField ex319F ex319G) := by
    rw [planarField_def, contDiff_iff_contDiffAt]
    intro p
    refine ContDiffAt.prodMk ?_ ?_
    · exact contDiffAt_fst.mul
        (((contDiffAt_const.add (contDiffAt_snd.pow 2)).div
          ((contDiffAt_const.sub contDiffAt_snd).add (contDiffAt_snd.pow 2))
          (ex319_denom_pos p.2).ne').sub contDiffAt_const)
    · exact contDiffAt_fst.sub contDiffAt_snd
  have hym_00 : (1 + ym ^ 2) / (1 - ym + ym ^ 2) - 19 / 10 = 0 := by
    rw [sub_eq_zero, div_eq_iff (ex319_denom_pos ym).ne']
    linarith [hym_quad]
  have hyp_00 : (1 + yp ^ 2) / (1 - yp + yp ^ 2) - 19 / 10 = 0 := by
    rw [sub_eq_zero, div_eq_iff (ex319_denom_pos yp).ne']
    linarith [hyp_quad]
  have hsaddle : ¬ ODE.IsLyapunovStable (planarField ex319F ex319G) (ym, ym) := by
    refine ODE.not_isLyapunovStable_of_contDiffAt_det_neg hym_eq0 hcont.contDiffAt
      (hf_fderiv ym) ?_
    simp only [J, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, hym_00, zero_mul, mul_one, zero_sub, neg_lt_zero]
    have hym_pos : 0 < ym := by dsimp [ym]; linarith
    have hym_lt1 : ym < 1 := by dsimp [ym]; linarith
    have hden_pos : 0 < (1 - ym + ym ^ 2) ^ 2 := sq_pos_of_pos (ex319_denom_pos ym)
    exact div_pos (mul_pos hym_pos (by nlinarith)) hden_pos
  have hyp_tr : (J yp).trace < 0 := by
    simp [J, Matrix.trace_fin_two, hyp_00]
  have hyp_det : 0 < (J yp).det := by
    simp only [J, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, hyp_00, zero_mul, mul_one, zero_sub, neg_pos]
    have hyp_gt1 : 1 < yp := by dsimp [yp]; linarith
    have hden_pos : 0 < (1 - yp + yp ^ 2) ^ 2 := sq_pos_of_pos (ex319_denom_pos yp)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by nlinarith)) hden_pos
  have hyp_disc : (J yp).trace ^ 2 < 4 * (J yp).det := by
    simp only [J, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, hyp_00, zero_add, zero_mul, mul_one, zero_sub]
    have hden_eq : 1 - yp + yp ^ 2 = (10 / 9) * yp := by
      linear_combination (1 / 9 : ℝ) * hyp_quad
    have hden_pos : 0 < 1 - yp + yp ^ 2 := ex319_denom_pos yp
    have hyp_bounds : 25 / 18 < yp ∧ yp < 26 / 18 := by
      dsimp [yp]; constructor <;> linarith
    have hden_lt : 1 - yp + yp ^ 2 < 13 / 8 := by linarith [hyp_bounds.2, hden_eq]
    have hden_sq_lt : (1 - yp + yp ^ 2) ^ 2 < 3 := by nlinarith
    have hnum_gt : 5 / 4 < yp * (yp ^ 2 - 1) := by
      have : (25 / 18 : ℝ) ^ 2 - 1 < yp ^ 2 - 1 := by nlinarith [hyp_bounds.1]
      nlinarith [hyp_bounds.1]
    have hdiv_gt : 1 / 4 < -(yp * (1 - yp ^ 2) / (1 - yp + yp ^ 2) ^ 2) := by
      rw [← neg_div, div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hden_pos)]
      nlinarith
    linarith
  exact ⟨hym_eq0, hyp_eq0, hsaddle,
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hyp_eq0 (hf_fderiv yp) hyp_tr hyp_det,
    J yp, hf_fderiv yp, hyp_tr, hyp_det, hyp_disc⟩

/-- Top isocline branch `y^{(1)}` (`\label{EQN: Iso_NL_ex3_Top curves}`, line 833). -/
noncomputable def ex319IsoTop (C x : ℝ) : ℝ :=
  (1 / 2 * (19 * x + 10 * C + Real.sqrt (37 * x ^ 2 - 340 * x * C - 300 * C ^ 2))) /
    (9 * x + 10 * C)

/-- Bottom isocline branch `y^{(2)}` (`\label{EQN: Iso_NL_ex3_Bottom curves}`, line 835). -/
noncomputable def ex319IsoBot (C x : ℝ) : ℝ :=
  (1 / 2 * (19 * x + 10 * C - Real.sqrt (37 * x ^ 2 - 340 * x * C - 300 * C ^ 2))) /
    (9 * x + 10 * C)

/-- Characterization of `xIsocline ex319F C` via `\label{EQN: Iso_NL_ex3_Top curves}` and
`\label{EQN: Iso_NL_ex3_Bottom curves}` when `9 * x + 10 * C ≠ 0` and discriminant `≥ 0`. -/
theorem ex319_mem_xIsocline_iff {C x y : ℝ} (hden : 9 * x + 10 * C ≠ 0)
    (hdisc : 0 ≤ 37 * x ^ 2 - 340 * x * C - 300 * C ^ 2) :
    (x, y) ∈ xIsocline ex319F C ↔ y = ex319IsoTop C x ∨ y = ex319IsoBot C x := by
  rw [mem_xIsocline_iff]
  let D := 37 * x ^ 2 - 340 * x * C - 300 * C ^ 2
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc
  have hq : 0 < 1 - y + y ^ 2 := ex319_denom_pos y
  have hquad :
      ex319F x y = C ↔ (2 * (9 * x + 10 * C) * y - (19 * x + 10 * C)) ^ 2 = D := by
    dsimp [ex319F, D]
    constructor
    · intro h
      have h1 : x * (10 * (1 + y ^ 2) - 19 * (1 - y + y ^ 2)) = 10 * C * (1 - y + y ^ 2) := by
        have := congrArg (fun z ↦ 10 * z * (1 - y + y ^ 2)) h
        have h1' : x * ((1 + y ^ 2) / (1 - y + y ^ 2) - 19 / 10) * (1 - y + y ^ 2) =
            x * ((1 + y ^ 2) - 19 / 10 * (1 - y + y ^ 2)) := by
          rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hq.ne']
        linarith
      linear_combination -4 * (9 * x + 10 * C) * h1
    · intro h
      have h1 : (9 * x + 10 * C) *
          (x * (10 * (1 + y ^ 2) - 19 * (1 - y + y ^ 2)) - 10 * C * (1 - y + y ^ 2)) = 0 := by
        linear_combination -(1 / 4 : ℝ) * h
      have h2 : x * (10 * (1 + y ^ 2) - 19 * (1 - y + y ^ 2)) = 10 * C * (1 - y + y ^ 2) := by
        have := mul_eq_zero.mp h1
        rcases this with h0 | h0
        · exact absurd h0 hden
        · linarith
      have h3 : x * ((1 + y ^ 2) / (1 - y + y ^ 2) - 19 / 10) * (1 - y + y ^ 2) =
          C * (1 - y + y ^ 2) := by
        rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hq.ne']
        linarith
      exact mul_right_cancel₀ hq.ne' h3
  rw [hquad, ← hsq, sq_eq_sq_iff_eq_or_eq_neg]
  dsimp [ex319IsoTop, ex319IsoBot, D]
  constructor
  · rintro (h | h)
    · left; exact eq_div_of_mul_eq hden (by linarith)
    · right; exact eq_div_of_mul_eq hden (by linarith)
  · rintro (rfl | rfl)
    · left; field_simp [hden]; ring
    · right; field_simp [hden]; ring

/-- Partial derivative `∂_y ex319F(x, y) = x (1 - y^2) / (1 - y + y^2)^2`. -/
theorem ex319_hasDerivAt_snd (x y : ℝ) :
    HasDerivAt (fun z ↦ ex319F x z) (x * (1 - y ^ 2) / (1 - y + y ^ 2) ^ 2) y := by
  refine ((ex319_quot_hasDerivAt y).const_mul x).congr_deriv ?_
  ring

/-- Subregion `α` (line 852): `y ≥ y_+ = (19 + √37) / 18` in `nonnegQuad`. -/
noncomputable def ex319SubAlpha : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ nonnegQuad ∧ (19 + Real.sqrt 37) / 18 ≤ p.2}

/-- Subregion `β` (line 853): `1 ≤ y < (19 + √37) / 18` in `nonnegQuad`. -/
noncomputable def ex319SubBeta : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ nonnegQuad ∧ 1 ≤ p.2 ∧ p.2 < (19 + Real.sqrt 37) / 18}

/-- Subregion `γ` (line 854): `(19 - √37) / 18 ≤ y < 1` in `nonnegQuad`. -/
noncomputable def ex319SubGamma : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ nonnegQuad ∧ (19 - Real.sqrt 37) / 18 ≤ p.2 ∧ p.2 < 1}

/-- Subregion `δ` (line 855): `0 ≤ y < (19 - √37) / 18` in `nonnegQuad`. -/
noncomputable def ex319SubDelta : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p ∈ nonnegQuad ∧ p.2 < (19 - Real.sqrt 37) / 18}

/-- Line 858: subregions `α` and `β` (where `y ≥ 1`) are regions of inhibition, while `γ` and
`δ` (where `0 ≤ y < 1` and `∂_y f > 0` for `x > 0`) are not regions of inhibition. -/
theorem ex319_subregions_inhibition :
    IsRegionOfInhibition ex319F ex319SubAlpha ∧
    IsRegionOfInhibition ex319F ex319SubBeta ∧
    ¬ IsRegionOfInhibition ex319F ex319SubGamma ∧
    ¬ IsRegionOfInhibition ex319F ex319SubDelta := by
  have hsqrt_pos : 0 < Real.sqrt 37 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt6 : (6 : ℝ) < Real.sqrt 37 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 37 < 7 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_above_one : IsRegionOfInhibition ex319F {p : ℝ × ℝ | p ∈ nonnegQuad ∧ 1 ≤ p.2} := by
    refine isRegionOfInhibition_of_deriv_snd_nonpos (fun _ hp ↦ hp.1)
      (fun x y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
        simp only [smul_eq_mul]
        exact ⟨mem_nonnegQuad_iff.mpr
          ⟨(mem_nonnegQuad_iff.mp hy₁.1).1,
           by nlinarith [(mem_nonnegQuad_iff.mp hy₁.1).2, (mem_nonnegQuad_iff.mp hy₂.1).2]⟩,
         by dsimp only; nlinarith [hy₁.2, hy₂.2]⟩)
      (fun x y _ ↦ ex319_hasDerivAt_snd x y)
      (fun x y hp ↦ ?_)
    have hden_pos : 0 < (1 - y + y ^ 2) ^ 2 := sq_pos_of_pos (ex319_denom_pos y)
    refine div_nonpos_of_nonpos_of_nonneg ?_ hden_pos.le
    have h1 : 1 - y ^ 2 ≤ 0 := by nlinarith [hp.2]
    exact mul_nonpos_of_nonneg_of_nonpos (mem_nonnegQuad_iff.mp hp.1).1 h1
  refine ⟨h_above_one.mono fun p hp ↦ ⟨hp.1, by linarith [hp.2, hsqrt_pos]⟩,
    h_above_one.mono fun p hp ↦ ⟨hp.1, hp.2.1⟩, ?_, ?_⟩
  · intro hγ
    have hp1 : ((1 : ℝ), (19 - Real.sqrt 37) / 18) ∈ ex319SubGamma := by
      change ((1 : ℝ), (19 - Real.sqrt 37) / 18) ∈ nonnegQuad ∧ _
      dsimp only
      exact ⟨mem_nonnegQuad_iff.mpr ⟨by norm_num, by linarith⟩, le_rfl, by linarith⟩
    have hp2 : ((1 : ℝ), (4 / 5 : ℝ)) ∈ ex319SubGamma := by
      change ((1 : ℝ), (4 / 5 : ℝ)) ∈ nonnegQuad ∧ _
      dsimp only
      exact ⟨mem_nonnegQuad_iff.mpr ⟨by norm_num, by norm_num⟩, by linarith, by norm_num⟩
    have hle := (isRegionOfInhibition_iff.mp hγ).2 hp1 hp2 (by linarith)
    have hgt : ex319F 1 ((19 - Real.sqrt 37) / 18) < ex319F 1 (4 / 5) := by
      have hanti : StrictMonoOn (fun y ↦ ex319F 1 y) (Icc ((19 - Real.sqrt 37) / 18) (4 / 5)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun y _ ↦ (ex319_hasDerivAt_snd 1 y).continuousAt.continuousWithinAt) fun y hy ↦ ?_
        rw [interior_Icc] at hy
        rw [(ex319_hasDerivAt_snd 1 y).deriv]
        have hden_pos : 0 < (1 - y + y ^ 2) ^ 2 := sq_pos_of_pos (ex319_denom_pos y)
        exact div_pos (by nlinarith [hy.1, hy.2, hsqrt_lt]) hden_pos
      exact hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith
  · intro hδ
    have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ ex319SubDelta := by
      change ((1 : ℝ), (0 : ℝ)) ∈ nonnegQuad ∧ _
      dsimp only
      exact ⟨mem_nonnegQuad_iff.mpr ⟨by norm_num, le_rfl⟩, by linarith⟩
    have hp2 : ((1 : ℝ), (1 / 2 : ℝ)) ∈ ex319SubDelta := by
      change ((1 : ℝ), (1 / 2 : ℝ)) ∈ nonnegQuad ∧ _
      dsimp only
      exact ⟨mem_nonnegQuad_iff.mpr ⟨by norm_num, by norm_num⟩, by linarith⟩
    have hle := (isRegionOfInhibition_iff.mp hδ).2 hp1 hp2 (by norm_num)
    dsimp [ex319F] at hle
    norm_num at hle

/-- Strict positivity of `φ₁(t)` along any forward solution of `(ex319F, ex319G)` in `nonnegQuad`
starting with `0 < (φ 0).1`: since `(1 + y^2)/(1 - y + y^2) ≥ 0`, `ex319F x y ≥ (-19/10) * x`, so
`t ↦ (φ t).1 * exp ((19/10) * t)` is nondecreasing on `[0, ∞)`. -/
theorem ex319_fst_pos_of_init_pos {φ : ℝ → ℝ × ℝ}
    (hφ : IsForwardSol ex319F ex319G φ) (hnn : ∀ t ≥ 0, φ t ∈ nonnegQuad)
    (h0 : 0 < (φ 0).1) : ∀ t ≥ 0, 0 < (φ t).1 := by
  intro t ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact h0
  · let E : ℝ → ℝ := fun s ↦ (φ s).1 * Real.exp ((19 / 10 : ℝ) * s)
    have hE_cont : ContinuousOn E (Icc 0 t) :=
      (hφ.continuousOn_fst.mono Icc_subset_Ici_self).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hE_deriv : ∀ s ∈ Ioo 0 t,
        HasDerivAt E ((φ s).1 * ((1 + (φ s).2 ^ 2) / (1 - (φ s).2 + (φ s).2 ^ 2)) *
          Real.exp ((19 / 10 : ℝ) * s)) s := fun s hs ↦ by
      have hd1 := hφ.hasDerivAt_fst_of_pos hs.1
      have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp ((19 / 10 : ℝ) * r))
          (Real.exp ((19 / 10 : ℝ) * s) * (19 / 10 : ℝ)) s := by
        have hc := (Real.hasDerivAt_exp ((19 / 10 : ℝ) * s)).comp s
          ((hasDerivAt_id s).const_mul (19 / 10 : ℝ))
        exact (show HasDerivAt (fun r : ℝ ↦ Real.exp ((19 / 10 : ℝ) * r)) _ s from hc).congr_deriv
          (by ring)
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp [ex319F]
      ring
    have hE_mono : MonotoneOn E (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hE_cont
        (fun s hs ↦
          (hE_deriv s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hE_deriv s hs).deriv]
      have hx_nn : 0 ≤ (φ s).1 := (mem_nonnegQuad_iff.mp (hnn s hs.1.le)).1
      have hquot_pos : 0 < (1 + (φ s).2 ^ 2) / (1 - (φ s).2 + (φ s).2 ^ 2) :=
        div_pos (by positivity) (ex319_denom_pos _)
      exact mul_nonneg (mul_nonneg hx_nn hquot_pos.le) (Real.exp_pos _).le
    have hle : E 0 ≤ E t := hE_mono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    dsimp [E] at hle
    simp only [mul_zero, Real.exp_zero, mul_one] at hle
    have hE_pos : 0 < (φ t).1 * Real.exp ((19 / 10 : ℝ) * t) := h0.trans_le hle
    exact pos_of_mul_pos_left hE_pos (Real.exp_pos _).le

private lemma ex319_no_crossing_outside_alpha {x y₁ y₂ : ℝ}
    (hx : 0 < x) (hy₁_nn : 0 ≤ y₁) (hy₁_lt_ym : y₁ < (19 - Real.sqrt 37) / 18)
    (hy₁_lt_y₂ : y₁ < y₂) (hy₂_lt_yp : y₂ < (19 + Real.sqrt 37) / 18) :
    ex319F x y₁ < ex319F x y₂ := by
  let ym : ℝ := (19 - Real.sqrt 37) / 18
  let yp : ℝ := (19 + Real.sqrt 37) / 18
  have hsqrt_sq : Real.sqrt 37 ^ 2 = 37 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt6 : (6 : ℝ) < Real.sqrt 37 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hym_lt1 : ym < 1 := by dsimp [ym]; linarith
  have hquad_factor : ∀ y : ℝ, -9 * y ^ 2 + 19 * y - 9 = -9 * (y - ym) * (y - yp) := fun y ↦ by
    dsimp [ym, yp]
    linear_combination -(1 / 36 : ℝ) * hsqrt_sq
  have hf_sign : ∀ y : ℝ, ex319F x y =
      x * (-9 * (y - ym) * (y - yp)) / (10 * (1 - y + y ^ 2)) := fun y ↦ by
    dsimp [ex319F]
    have hden : 1 - y + y ^ 2 ≠ 0 := (ex319_denom_pos y).ne'
    have h1 : (1 + y ^ 2) / (1 - y + y ^ 2) - 19 / 10 =
        (-9 * y ^ 2 + 19 * y - 9) / (10 * (1 - y + y ^ 2)) := by
      field_simp [hden]; ring
    rw [h1, hquad_factor y]
    ring
  have hf1_neg : ex319F x y₁ < 0 := by
    rw [hf_sign y₁]
    have h1 : y₁ - ym < 0 := sub_neg.mpr hy₁_lt_ym
    have h2 : y₁ - yp < 0 := by
      have : ym < yp := by
        dsimp [ym, yp]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 37)]
      linarith
    have hprod_pos : 0 < (y₁ - ym) * (y₁ - yp) := mul_pos_of_neg_of_neg h1 h2
    have hnum_neg : x * (-9 * (y₁ - ym) * (y₁ - yp)) < 0 := by
      have : -9 * (y₁ - ym) * (y₁ - yp) < 0 := by linarith
      exact mul_neg_of_pos_of_neg hx this
    exact div_neg_of_neg_of_pos hnum_neg (mul_pos (by norm_num) (ex319_denom_pos y₁))
  rcases le_or_gt ym y₂ with hy₂_ge_ym | hy₂_lt_ym
  · have hf2_nn : 0 ≤ ex319F x y₂ := by
      rw [hf_sign y₂]
      have h1 : 0 ≤ y₂ - ym := sub_nonneg.mpr hy₂_ge_ym
      have h2 : y₂ - yp < 0 := sub_neg.mpr hy₂_lt_yp
      have hprod_np : (y₂ - ym) * (y₂ - yp) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h2.le
      have hnum_nn : 0 ≤ x * (-9 * (y₂ - ym) * (y₂ - yp)) :=
        mul_nonneg hx.le (by linarith)
      exact div_nonneg hnum_nn (mul_pos (by norm_num) (ex319_denom_pos y₂)).le
    exact hf1_neg.trans_le hf2_nn
  · have hy₂_lt1 : y₂ < 1 := hy₂_lt_ym.trans hym_lt1
    have hstrict : StrictMonoOn (fun y ↦ ex319F x y) (Icc y₁ y₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc y₁ y₂)
        (fun y _ ↦ (ex319_hasDerivAt_snd x y).continuousAt.continuousWithinAt) fun y hy ↦ ?_
      rw [interior_Icc] at hy
      rw [(ex319_hasDerivAt_snd x y).deriv]
      have hy_nn : 0 ≤ y := hy₁_nn.trans hy.1.le
      have hy_lt1 : y < 1 := hy.2.trans hy₂_lt1
      have h1my2 : 0 < 1 - y ^ 2 := by nlinarith
      exact div_pos (mul_pos hx h1my2) (sq_pos_of_pos (ex319_denom_pos y))
    exact hstrict ⟨le_rfl, hy₁_lt_y₂.le⟩ ⟨hy₁_lt_y₂.le, le_rfl⟩ hy₁_lt_y₂

/-- Example 3.20 Case 2 exclusion (lines 890–892): if `φ` remains in subregion `δ`
(`ex319SubDelta`), `ψ` is bounded below by `φ` on `s₁, s₂ ≥ 0`, and `ψ` never enters `α`
(`∀ t ≥ 0, ψ t ∉ ex319SubAlpha`, so `ψ` stays in `β ∪ γ ∪ δ`), then `NotExhibitsTolerance φ ψ`
holds: on `β ∪ γ`, `ex319F ≥ 0` while `ex319F < 0` on `δ`, and on `δ` (`0 ≤ y < y_- < 1`),
`y ↦ ex319F x y` is strictly increasing. -/
theorem ex319_case2_exclusion {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions ex319F ex319G φ ψ)
    (hbb : IsBoundedBelowNonneg φ ψ)
    (hφ_delta : ∀ t ≥ 0, φ t ∈ ex319SubDelta)
    (hψ_not_alpha : ∀ t ≥ 0, ψ t ∉ ex319SubAlpha) :
    NotExhibitsTolerance φ ψ := by
  rw [notExhibitsTolerance_iff_not h.a3, exhibitsTolerance_iff]
  rintro ⟨τ, hτ, hlt⟩
  obtain ⟨t₁, _, _, ht₁_nn, ht₁_eq, _, hf_le⟩ :=
    exists_Ioo_crossing_of_exhibitsTolerance h hτ hlt
  have hx_pos : 0 < (φ t₁).1 :=
    ex319_fst_pos_of_init_pos h.phi_sol h.phi_nonneg h.phi_init_pos t₁ ht₁_nn
  have hy₁_nn : 0 ≤ (φ t₁).2 := (mem_nonnegQuad_iff.mp (h.phi_nonneg t₁ ht₁_nn)).2
  have hy₁_lt_ym : (φ t₁).2 < (19 - Real.sqrt 37) / 18 := (hφ_delta t₁ ht₁_nn).2
  have hy_lt : (φ t₁).2 < (ψ t₁).2 :=
    isBoundedBelowNonneg_iff.mp hbb t₁ t₁ ht₁_nn ht₁_nn ht₁_eq.symm
  have hy₂_lt_yp : (ψ t₁).2 < (19 + Real.sqrt 37) / 18 := by
    by_contra hge
    exact hψ_not_alpha t₁ ht₁_nn ⟨h.psi_nonneg t₁ ht₁_nn, not_lt.mp hge⟩
  have hf_gt : ex319F (φ t₁).1 (φ t₁).2 < ex319F (ψ t₁).1 (ψ t₁).2 := by
    rw [ht₁_eq]
    exact ex319_no_crossing_outside_alpha hx_pos hy₁_nn hy₁_lt_ym hy_lt hy₂_lt_yp
  linarith

/-- Example 3.20 Case 3 dichotomy (lines 894–901): if `φ` remains in subregion `δ`
(`ex319SubDelta`), `ψ` is bounded below by `φ` on `s₁, s₂ ≥ 0`, and `ψ` leaves `α` from time
`t_α ≥ 0` onward (`∀ t ≥ t_α, ψ t ∉ ex319SubAlpha`), then either tolerance already occurred on
`(0, t_α]` (`∃ t ∈ Ioc 0 t_α, (ψ t).1 < (φ t).1`) or `NotExhibitsTolerance φ ψ` holds. -/
theorem ex319_case3_dichotomy {φ ψ : ℝ → ℝ × ℝ}
    (h : StandingAssumptions ex319F ex319G φ ψ)
    (hbb : IsBoundedBelowNonneg φ ψ)
    (hφ_delta : ∀ t ≥ 0, φ t ∈ ex319SubDelta)
    {t_α : ℝ} (htα_nn : 0 ≤ t_α)
    (hψ_after_alpha : ∀ t ≥ t_α, ψ t ∉ ex319SubAlpha) :
    (∃ t ∈ Ioc 0 t_α, (ψ t).1 < (φ t).1) ∨ NotExhibitsTolerance φ ψ := by
  by_cases hearly : ∃ t ∈ Ioc 0 t_α, (ψ t).1 < (φ t).1
  · exact Or.inl hearly
  · refine Or.inr ?_
    push Not at hearly
    rw [notExhibitsTolerance_iff_not h.a3, exhibitsTolerance_iff]
    rintro ⟨τ, hτ, hlt⟩
    have hτ_gt_tα : t_α < τ := by
      by_contra hle
      exact absurd hlt (not_lt.mpr (hearly τ ⟨hτ, not_lt.mp hle⟩))
    let S : Set ℝ := {t ∈ Icc t_α τ | (φ t).1 ≤ (ψ t).1}
    have hS_ne : S.Nonempty := ⟨t_α, ⟨le_rfl, hτ_gt_tα.le⟩, by
      rcases htα_nn.eq_or_lt with rfl | htα_pos
      · exact h.a3
      · exact hearly t_α ⟨htα_pos, le_rfl⟩⟩
    have hS_bdd : BddAbove S := ⟨τ, fun _ hs ↦ hs.1.2⟩
    have hS_closed : IsClosed S := by
      have : S = {t ∈ Icc t_α τ | 0 ≤ (ψ t).1 - (φ t).1} := by ext t; simp [S, sub_nonneg]
      rw [this]
      exact ((h.psi_sol.continuousOn_fst.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr htα_nn))).sub
        (h.phi_sol.continuousOn_fst.mono (Icc_subset_Ici_self.trans
          (Ici_subset_Ici.mpr htα_nn)))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₁ := sSup S
    have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₁_ge_tα : t_α ≤ t₁ := ht₁_mem.1.1
    have ht₁_nn : 0 ≤ t₁ := htα_nn.trans ht₁_ge_tα
    have ht₁_lt_τ : t₁ < τ := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
      linarith [heq ▸ ht₁_mem.2, hlt]
    have hlt_right : ∀ t ∈ Ioc t₁ τ, (ψ t).1 < (φ t).1 := fun t ht ↦ by
      by_contra hge
      exact not_lt_of_ge
        (le_csSup hS_bdd ⟨⟨ht₁_ge_tα.trans ht.1.le, ht.2⟩, not_lt.mp hge⟩) ht.1
    have ht₁_eq : (ψ t₁).1 = (φ t₁).1 := by
      refine le_antisymm ?_ ht₁_mem.2
      by_contra hgt
      push Not at hgt
      have hcont_t₁ : ContinuousWithinAt (fun t ↦ (ψ t).1 - (φ t).1) (Ici t₁) t₁ :=
        ((h.psi_sol.continuousOn_fst.sub h.phi_sol.continuousOn_fst).continuousWithinAt
          ht₁_nn).mono (Ici_subset_Ici.mpr ht₁_nn)
      have hev_ioo : ∀ᶠ t in 𝓝[>] t₁, 0 < (ψ t).1 - (φ t).1 :=
        (hcont_t₁.eventually (lt_mem_nhds (sub_pos.mpr hgt))).filter_mono
          (nhdsWithin_mono t₁ Ioi_subset_Ici_self)
      obtain ⟨t, hpos, ht_ioo⟩ := (hev_ioo.and (Ioo_mem_nhdsGT ht₁_lt_τ)).exists
      exact absurd (hlt_right t ⟨ht_ioo.1, ht_ioo.2.le⟩) (not_lt.mpr (sub_pos.mp hpos).le)
    have hf_le : ex319F (ψ t₁).1 (ψ t₁).2 ≤ ex319F (φ t₁).1 (φ t₁).2 := by
      have hd_sub : HasDerivWithinAt (fun t ↦ (ψ t).1 - (φ t).1)
          (ex319F (ψ t₁).1 (ψ t₁).2 - ex319F (φ t₁).1 (φ t₁).2) (Ioi t₁) t₁ :=
        (((h.psi_sol.hasDerivWithinAt_fst ht₁_nn).sub
          (h.phi_sol.hasDerivWithinAt_fst ht₁_nn)).mono
          (Ici_subset_Ici.mpr ht₁_nn)).mono Ioi_subset_Ici_self
      have hts := hasDerivWithinAt_iff_tendsto_slope.mp hd_sub
      rw [sdiff_singleton_eq_self (lt_irrefl t₁)] at hts
      have hev_nonpos : ∀ᶠ t in 𝓝[>] t₁, slope (fun s ↦ (ψ s).1 - (φ s).1) t₁ t ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsGT ht₁_lt_τ] with t ht
        rw [slope_def_field, ht₁_eq, sub_self, sub_zero]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hlt_right t ⟨ht.1, ht.2.le⟩).le) (sub_nonneg.mpr ht.1.le)
      exact sub_nonpos.mp (le_of_tendsto hts hev_nonpos)
    have hx_pos : 0 < (φ t₁).1 :=
      ex319_fst_pos_of_init_pos h.phi_sol h.phi_nonneg h.phi_init_pos t₁ ht₁_nn
    have hy₁_nn : 0 ≤ (φ t₁).2 := (mem_nonnegQuad_iff.mp (h.phi_nonneg t₁ ht₁_nn)).2
    have hy₁_lt_ym : (φ t₁).2 < (19 - Real.sqrt 37) / 18 := (hφ_delta t₁ ht₁_nn).2
    have hy_lt : (φ t₁).2 < (ψ t₁).2 :=
      isBoundedBelowNonneg_iff.mp hbb t₁ t₁ ht₁_nn ht₁_nn ht₁_eq.symm
    have hy₂_lt_yp : (ψ t₁).2 < (19 + Real.sqrt 37) / 18 := by
      by_contra hge
      exact hψ_after_alpha t₁ ht₁_ge_tα ⟨h.psi_nonneg t₁ ht₁_nn, not_lt.mp hge⟩
    have hf_gt : ex319F (φ t₁).1 (φ t₁).2 < ex319F (ψ t₁).1 (ψ t₁).2 := by
      rw [ht₁_eq]
      exact ex319_no_crossing_outside_alpha hx_pos hy₁_nn hy₁_lt_ym hy_lt hy₂_lt_yp
    linarith

end Example319

end Papers.arxiv_0804_0248
