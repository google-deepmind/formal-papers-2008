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

public import Papers.arxiv_0807_1697.Defs
public import Papers.arxiv_0807_1697.FundamentalSolution
public import Papers.arxiv_0807_1697.GreenSlab

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Green Identities and Boundary Representation Formulas `(7)`–`(8)`

Formalizes the Green boundary formula `(7)` and the first necessary boundary condition `(8)` on
vertical-convex Lyapunov domains in `arXiv:0807.1697v1`:

* `classicalGreenBoundaryLHS`: the Lebesgue boundary integral on the left-hand side of `(7)`
  (with the typographical errors `\partial U/\partial x₂` and `\gamma₂'` on `x₂ = \gamma₁`
  corrected).
* `distributionalEq4BoundaryTerm`: the jump term `(1/2) [u(ξ₁, γ₂) sign(γ₂ - ξ₂) -
  u(ξ₁, γ₁) sign(γ₁ - ξ₂)]` coming from evaluating equation `(4)` on `Γ₁ ∪ Γ₂`.
* `classicalGreenBoundaryLHS_eq_interior` and
  `classicalGreenBoundaryLHS_unitDiscDomain_one_zero`: evaluation on `D.interiorRegion` and
  verification that `classicalGreenBoundaryLHS unitDiscDomain (fun _ ↦ 1) 0 = 0 ≠ 1`.
* `eq7_with_distributional_boundary_interior`, `eq7_with_distributional_boundary_lowerGraph`,
  `eq7_with_distributional_boundary_upperGraph`: full `(7)` on `D` and `Γ₁, Γ₂`.
* `necessary_cond_eq8`: first necessary condition `(8)` along `Γ₁`.

## Main declarations

* `Papers.«arxiv-0807.1697».classicalGreenBoundaryLHS`
* `Papers.«arxiv-0807.1697».distributionalEq4BoundaryTerm`
* `Papers.«arxiv-0807.1697».intervalIntegrable_greenBoundary_V_interior`
* `Papers.«arxiv-0807.1697».classicalGreenBoundaryLHS_eq_slit`
* `Papers.«arxiv-0807.1697».classicalGreenBoundaryLHS_eq_region`
* `Papers.«arxiv-0807.1697».classicalGreenBoundaryLHS_eq_interior`
* `Papers.«arxiv-0807.1697».classicalGreenBoundaryLHS_unitDiscDomain_one_zero`
* `Papers.«arxiv-0807.1697».eq7_with_distributional_boundary_interior`
* `Papers.«arxiv-0807.1697».eq7_with_distributional_boundary_lowerGraph`
* `Papers.«arxiv-0807.1697».eq7_with_distributional_boundary_upperGraph`
* `Papers.«arxiv-0807.1697».necessary_cond_eq8`

## Source correspondence

* `arXiv:0807.1697v1`, Necessary conditions (equations `(7)`, `(8)`).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`) for equation `(7)`'s typos
(`∂U/∂x₂` and `γ₂'` on `x₂ = γ₁`) and its distributional `(4)` boundary delta term.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### Classical and distributional boundary terms for `(7)` -/

/-- The classical Lebesgue boundary integral on the left-hand side of equation `(7)`
(with the typos `\partial U/\partial x₂` and `\gamma₂'` on `x₂ = \gamma₁(x₁)` corrected). -/
def classicalGreenBoundaryLHS (D : VerticalConvexDomain) (u : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  ∫ x₁ in D.a₁..D.b₁,
    ((u (D.upperGraph x₁) *
          derivX2 (fun z ↦ fundamentalKernelC (z - ξ)) (D.upperGraph x₁) -
        derivX2 u (D.upperGraph x₁) * fundamentalKernelC (D.upperGraph x₁ - ξ)) -
      (u (D.lowerGraph x₁) *
          derivX2 (fun z ↦ fundamentalKernelC (z - ξ)) (D.lowerGraph x₁) -
        derivX2 u (D.lowerGraph x₁) * fundamentalKernelC (D.lowerGraph x₁ - ξ)) +
      Complex.I *
        (u (D.upperGraph x₁) *
            derivX1 (fun z ↦ fundamentalKernelC (z - ξ)) (D.upperGraph x₁) -
          u (D.lowerGraph x₁) *
            derivX1 (fun z ↦ fundamentalKernelC (z - ξ)) (D.lowerGraph x₁)) +
      Complex.I * derivX2 u (D.upperGraph x₁) *
        fundamentalKernelC (D.upperGraph x₁ - ξ) * ((deriv D.γ₂ x₁ : ℝ) : ℂ) -
      Complex.I * derivX2 u (D.lowerGraph x₁) *
        fundamentalKernelC (D.lowerGraph x₁ - ξ) * ((deriv D.γ₁ x₁ : ℝ) : ℂ))

/-- Definitional formula for `classicalGreenBoundaryLHS`. -/
theorem classicalGreenBoundaryLHS_def (D : VerticalConvexDomain) (u : ℂ → ℂ) (ξ : ℂ) :
    classicalGreenBoundaryLHS D u ξ =
      ∫ x₁ in D.a₁..D.b₁,
        ((u (D.upperGraph x₁) *
              derivX2 (fun z ↦ fundamentalKernelC (z - ξ)) (D.upperGraph x₁) -
            derivX2 u (D.upperGraph x₁) * fundamentalKernelC (D.upperGraph x₁ - ξ)) -
          (u (D.lowerGraph x₁) *
              derivX2 (fun z ↦ fundamentalKernelC (z - ξ)) (D.lowerGraph x₁) -
            derivX2 u (D.lowerGraph x₁) * fundamentalKernelC (D.lowerGraph x₁ - ξ)) +
          Complex.I *
            (u (D.upperGraph x₁) *
                derivX1 (fun z ↦ fundamentalKernelC (z - ξ)) (D.upperGraph x₁) -
              u (D.lowerGraph x₁) *
                derivX1 (fun z ↦ fundamentalKernelC (z - ξ)) (D.lowerGraph x₁)) +
          Complex.I * derivX2 u (D.upperGraph x₁) *
            fundamentalKernelC (D.upperGraph x₁ - ξ) * ((deriv D.γ₂ x₁ : ℝ) : ℂ) -
          Complex.I * derivX2 u (D.lowerGraph x₁) *
            fundamentalKernelC (D.lowerGraph x₁ - ξ) * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) := by
  rfl

/-- The distributional boundary jump contribution coming from equation `(4)`
`(∂_{x₂} + i ∂_{x₁}) V(x - ξ) = (1/2) sign(x₂ - ξ₂) δ(x₁ - ξ₁)` evaluated along `Γ₁ ∪ Γ₂`. -/
def distributionalEq4BoundaryTerm (D : VerticalConvexDomain) (u : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (1 / 2 : ℂ) *
    (u (D.upperGraph ξ.re) * (Real.sign (D.γ₂ ξ.re - ξ.im) : ℂ) -
      u (D.lowerGraph ξ.re) * (Real.sign (D.γ₁ ξ.re - ξ.im) : ℂ))

/-- Definitional formula for `distributionalEq4BoundaryTerm`. -/
theorem distributionalEq4BoundaryTerm_def (D : VerticalConvexDomain) (u : ℂ → ℂ) (ξ : ℂ) :
    distributionalEq4BoundaryTerm D u ξ =
      (1 / 2 : ℂ) *
        (u (D.upperGraph ξ.re) * (Real.sign (D.γ₂ ξ.re - ξ.im) : ℂ) -
          u (D.lowerGraph ξ.re) * (Real.sign (D.γ₁ ξ.re - ξ.im) : ℂ)) := by
  rfl

/-! ### Integrability bounds and simplification of `classicalGreenBoundaryLHS` -/

private lemma intervalIntegrable_abs_log_abs_sub (ξ₁ a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ abs (Real.log |x - ξ₁|)) volume a b := by
  have h0 : IntervalIntegrable (fun x : ℝ ↦ Real.log (x - ξ₁)) volume a b := by
    simpa using
      (intervalIntegral.intervalIntegrable_log' (a := a - ξ₁) (b := b - ξ₁)).comp_sub_right ξ₁
  have h1 : IntervalIntegrable (fun x : ℝ ↦ Real.log |x - ξ₁|) volume a b :=
    h0.congr fun x _ ↦ (Real.log_abs (x - ξ₁)).symm
  exact h1.abs

private lemma norm_fundamentalKernelC_le_of_sq_pos {y₁ y₂ r₀ R : ℝ} (hr₀ : 0 < r₀)
    (hlo : r₀ ^ 2 ≤ y₁ ^ 2 + y₂ ^ 2) (hbd : y₁ ^ 2 + y₂ ^ 2 ≤ R ^ 2) :
    ‖fundamentalKernelC ⟨y₁, y₂⟩‖ ≤
      (2 * Real.pi)⁻¹ * (|Real.log r₀| + Real.log (R ^ 2 + 1) / 2 + Real.pi / 2) := by
  rw [fundamentalKernelC_apply, fundamentalKernel_def, norm_mul, norm_inv]
  have hpi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hpi]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : ‖(1 / 2 : ℂ) * (Real.log (y₁ ^ 2 + y₂ ^ 2) : ℂ) -
      Complex.I * (Real.arctan (y₂ / y₁) : ℂ)‖ ≤
      (1 / 2 : ℝ) * |Real.log (y₁ ^ 2 + y₂ ^ 2)| + Real.pi / 2 := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_real,
        Real.norm_eq_abs]
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (Real.abs_arctan_lt_pi_div_two _).le
  refine hsub.trans ?_
  have hr_pos : 0 < y₁ ^ 2 + y₂ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hr₀) hlo
  have hlog_bd : |Real.log (y₁ ^ 2 + y₂ ^ 2)| ≤ 2 * |Real.log r₀| + Real.log (R ^ 2 + 1) := by
    have hlog_R_nn : 0 ≤ Real.log (R ^ 2 + 1) := Real.log_nonneg (by linarith [sq_nonneg R])
    rcases le_or_gt (y₁ ^ 2 + y₂ ^ 2) 1 with hr1 | hr1
    · have hnonpos : Real.log (y₁ ^ 2 + y₂ ^ 2) ≤ 0 := Real.log_nonpos hr_pos.le hr1
      have hmono : Real.log (r₀ ^ 2) ≤ Real.log (y₁ ^ 2 + y₂ ^ 2) :=
        Real.log_le_log (sq_pos_of_pos hr₀) hlo
      have hsq : Real.log (r₀ ^ 2) = 2 * Real.log r₀ := by rw [Real.log_pow, Nat.cast_ofNat]
      rw [abs_of_nonpos hnonpos]
      have habs : -Real.log r₀ ≤ |Real.log r₀| := neg_le_abs _
      linarith
    · have hpos' : 0 ≤ Real.log (y₁ ^ 2 + y₂ ^ 2) := Real.log_nonneg hr1.le
      have hmono : Real.log (y₁ ^ 2 + y₂ ^ 2) ≤ Real.log (R ^ 2 + 1) :=
        Real.log_le_log hr_pos (by linarith)
      rw [abs_of_nonneg hpos']
      linarith [abs_nonneg (Real.log r₀)]
  linarith

private lemma norm_fundamentalKernelC_le (R : ℝ) {y₁ y₂ : ℝ} (hy₁ : y₁ ≠ 0)
    (hbd : y₁ ^ 2 + y₂ ^ 2 ≤ R ^ 2) :
    ‖fundamentalKernelC ⟨y₁, y₂⟩‖ ≤
      (2 * Real.pi)⁻¹ * (abs (Real.log |y₁|) + Real.log (R ^ 2 + 1) / 2 + Real.pi / 2) :=
  norm_fundamentalKernelC_le_of_sq_pos (abs_pos.mpr hy₁)
    (by rw [sq_abs]; linarith [sq_nonneg y₂]) hbd

private lemma norm_fundamentalKernelC_le_im (R : ℝ) {y₁ y₂ : ℝ} (hy₂ : y₂ ≠ 0)
    (hbd : y₁ ^ 2 + y₂ ^ 2 ≤ R ^ 2) :
    ‖fundamentalKernelC ⟨y₁, y₂⟩‖ ≤
      (2 * Real.pi)⁻¹ * (abs (Real.log |y₂|) + Real.log (R ^ 2 + 1) / 2 + Real.pi / 2) :=
  norm_fundamentalKernelC_le_of_sq_pos (abs_pos.mpr hy₂)
    (by rw [sq_abs]; linarith [sq_nonneg y₁]) hbd

private lemma greenBoundary_V_integrand_eq_slit {D : VerticalConvexDomain} (u : ℂ → ℂ)
    {ξ : ℂ} {x₁ : ℝ} (hx₁ : x₁ ≠ ξ.re) :
    ((u (D.upperGraph x₁) *
          derivX2 (fun z ↦ fundamentalKernelC (z - ξ)) (D.upperGraph x₁) -
        derivX2 u (D.upperGraph x₁) * fundamentalKernelC (D.upperGraph x₁ - ξ)) -
      (u (D.lowerGraph x₁) *
          derivX2 (fun z ↦ fundamentalKernelC (z - ξ)) (D.lowerGraph x₁) -
        derivX2 u (D.lowerGraph x₁) * fundamentalKernelC (D.lowerGraph x₁ - ξ)) +
      Complex.I *
        (u (D.upperGraph x₁) *
            derivX1 (fun z ↦ fundamentalKernelC (z - ξ)) (D.upperGraph x₁) -
          u (D.lowerGraph x₁) *
            derivX1 (fun z ↦ fundamentalKernelC (z - ξ)) (D.lowerGraph x₁)) +
      Complex.I * derivX2 u (D.upperGraph x₁) *
        fundamentalKernelC (D.upperGraph x₁ - ξ) * ((deriv D.γ₂ x₁ : ℝ) : ℂ) -
      Complex.I * derivX2 u (D.lowerGraph x₁) *
        fundamentalKernelC (D.lowerGraph x₁ - ξ) * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) =
      derivX2 u (D.lowerGraph x₁) * fundamentalKernelC (D.lowerGraph x₁ - ξ) *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
        derivX2 u (D.upperGraph x₁) * fundamentalKernelC (D.upperGraph x₁ - ξ) *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ)) := by
  have h1u := derivX1_fundamentalKernelC_sub (ξ := ξ) (z := D.upperGraph x₁) hx₁
  have h2u := derivX2_fundamentalKernelC_sub (ξ := ξ) (z := D.upperGraph x₁) hx₁
  have h1l := derivX1_fundamentalKernelC_sub (ξ := ξ) (z := D.lowerGraph x₁) hx₁
  have h2l := derivX2_fundamentalKernelC_sub (ξ := ξ) (z := D.lowerGraph x₁) hx₁
  rw [h1u, h2u, h1l, h2l]
  linear_combination
    (u (D.upperGraph x₁) * fundamentalKernelDeriv2C (D.upperGraph x₁ - ξ) -
      u (D.lowerGraph x₁) * fundamentalKernelDeriv2C (D.lowerGraph x₁ - ξ)) * Complex.I_sq

private lemma intervalIntegrable_V_graph {D : VerticalConvexDomain} {α : ℝ}
    (_hD : IsLyapunovVerticalDomain D α) {g : ℂ → ℂ} (hg : ContinuousOn g D.region)
    {γ : ℝ → ℝ} (hγ_cont : ContinuousOn γ (Set.Icc D.a₁ D.b₁))
    (hγ_mem : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, (⟨x₁, γ x₁⟩ : ℂ) ∈ D.region)
    (hγ_d_int : IntegrableOn (deriv γ) (Set.Icc D.a₁ D.b₁))
    (hγ_d_cont : ∀ c d : ℝ, D.a₁ < c → d < D.b₁ → c ≤ d →
      ∃ C : ℝ, ∀ x₁ ∈ Set.Icc c d, |deriv γ x₁| ≤ C)
    {ξ : ℂ} (hξ : ξ.re ∈ Set.Ioo D.a₁ D.b₁) :
    IntervalIntegrable (fun x₁ : ℝ ↦
      g ⟨x₁, γ x₁⟩ * fundamentalKernelC (⟨x₁, γ x₁⟩ - ξ) *
        (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))) volume D.a₁ D.b₁ := by
  set δ := min (ξ.re - D.a₁) (D.b₁ - ξ.re) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr hξ.1) (sub_pos.mpr hξ.2))
  set p := ξ.re - δ
  set q := ξ.re + δ
  have hp_gt : D.a₁ < p := by
    have h1 : δ ≤ (ξ.re - D.a₁) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith [hξ.1]
  have hq_lt : q < D.b₁ := by
    have h2 : δ ≤ (D.b₁ - ξ.re) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith [hξ.2]
  have hpq : p ≤ q := by linarith
  have hmap : ContinuousOn (fun x₁ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ)) (Set.Icc D.a₁ D.b₁) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (continuousOn_id.prodMk hγ_cont)
  have h_far : ∀ a b : ℝ, D.a₁ ≤ a → b ≤ D.b₁ → a ≤ b →
      (∀ x₁ ∈ Set.Icc a b, x₁ ≠ ξ.re) →
      IntervalIntegrable (fun x₁ : ℝ ↦
        g ⟨x₁, γ x₁⟩ * fundamentalKernelC (⟨x₁, γ x₁⟩ - ξ) *
          (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))) volume a b := by
    intro a b ha hb hab hnoξ
    have hsub : Set.Icc a b ⊆ Set.Icc D.a₁ D.b₁ := fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hc : ContinuousOn (fun x₁ : ℝ ↦
        g ⟨x₁, γ x₁⟩ * fundamentalKernelC (⟨x₁, γ x₁⟩ - ξ)) (Set.Icc a b) :=
      (hg.comp (hmap.mono hsub) fun x₁ hx₁ ↦ hγ_mem x₁ (hsub hx₁)).mul
        ((continuousOn_fundamentalKernelC_sub ξ).comp (hmap.mono hsub)
          fun x₁ hx₁ ↦ hnoξ x₁ hx₁)
    have hd : IntegrableOn (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)) (Set.Icc a b) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
        ((Complex.ofRealCLM.integrable_comp (hγ_d_int.mono_set hsub)).const_mul Complex.I)
    have hγ_ii : IntervalIntegrable (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))
        volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hd
    exact (hγ_ii.continuousOn_mul (by rwa [Set.uIcc_of_le hab])).congr
      fun x₁ _ ↦ by ring
  have hL := h_far D.a₁ p le_rfl (hpq.trans hq_lt.le) hp_gt.le
    (fun x₁ hx₁ ↦ by linarith [hx₁.2, hδ])
  have hR := h_far q D.b₁ (hp_gt.le.trans hpq) le_rfl hq_lt.le
    (fun x₁ hx₁ ↦ by linarith [hx₁.1, hδ])
  have hM : IntervalIntegrable (fun x₁ : ℝ ↦
      g ⟨x₁, γ x₁⟩ * fundamentalKernelC (⟨x₁, γ x₁⟩ - ξ) *
        (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))) volume p q := by
    have hsub_pq : Set.Icc p q ⊆ Set.Icc D.a₁ D.b₁ :=
      Set.Icc_subset_Icc hp_gt.le hq_lt.le
    obtain ⟨Cg, _, hCg⟩ := D.isCompact_region.exists_isMaxOn
      ⟨D.lowerGraph D.a₁, D.lowerGraph_mem_region (Set.left_mem_Icc.mpr D.hab.le)⟩ hg.norm
    set Mg := max ‖g Cg‖ 0
    have hMg_nn : 0 ≤ Mg := le_max_right _ _
    have hMg_bd : ∀ z ∈ D.region, ‖g z‖ ≤ Mg :=
      fun z hz ↦ (isMaxOn_iff.mp hCg z hz).trans (le_max_left _ _)
    obtain ⟨Cd, hCd⟩ := hγ_d_cont p q hp_gt hq_lt hpq
    obtain ⟨zR, _, hzR⟩ := D.isCompact_region.exists_isMaxOn
      ⟨D.lowerGraph D.a₁, D.lowerGraph_mem_region (Set.left_mem_Icc.mpr D.hab.le)⟩
      (continuousOn_id.sub continuousOn_const).norm
    set R := max ‖zR - ξ‖ 0
    have hR_nn : 0 ≤ R := le_max_right _ _
    have hR_bd : ∀ z ∈ D.region, (z - ξ).re ^ 2 + (z - ξ).im ^ 2 ≤ R ^ 2 := fun z hz ↦ by
      have hnm : ‖z - ξ‖ ≤ R := (isMaxOn_iff.mp hzR z hz).trans (le_max_left _ _)
      have hsq : ‖z - ξ‖ ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR_nn]; exact hnm)
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
    set C1 := Mg * (2 * Real.pi)⁻¹ * (1 + max Cd 0)
    have hC1_nn : 0 ≤ C1 := by positivity
    let B : ℝ → ℝ := fun x₁ ↦
      C1 * (abs (Real.log |x₁ - ξ.re|) + Real.log (R ^ 2 + 1) / 2 + Real.pi / 2)
    have hM_half : ∀ a b : ℝ, p ≤ a → b ≤ q → a ≤ b → (∀ x₁ ∈ Set.Ioo a b, x₁ ≠ ξ.re) →
        IntervalIntegrable (fun x₁ : ℝ ↦
          g ⟨x₁, γ x₁⟩ * fundamentalKernelC (⟨x₁, γ x₁⟩ - ξ) *
            (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))) volume a b := by
      intro a b ha hb hab hnoξ
      have hsub_ab : Set.Icc a b ⊆ Set.Icc D.a₁ D.b₁ :=
        fun x hx ↦ hsub_pq ⟨ha.trans hx.1, hx.2.trans hb⟩
      have hsub_ab_pq : Set.Icc a b ⊆ Set.Icc p q :=
        fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
      have hB_ab : IntervalIntegrable B volume a b :=
        (((intervalIntegrable_abs_log_abs_sub ξ.re a b).add intervalIntegrable_const).add
          intervalIntegrable_const).const_mul C1
      refine hB_ab.mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have hc : ContinuousOn (fun x₁ : ℝ ↦
            g ⟨x₁, γ x₁⟩ * fundamentalKernelC (⟨x₁, γ x₁⟩ - ξ)) (Set.Ioo a b) :=
          (hg.comp ((hmap.mono hsub_ab).mono Set.Ioo_subset_Icc_self) fun x₁ hx₁ ↦
            hγ_mem x₁ (hsub_ab (Set.Ioo_subset_Icc_self hx₁))).mul
            ((continuousOn_fundamentalKernelC_sub ξ).comp
              ((hmap.mono hsub_ab).mono Set.Ioo_subset_Icc_self) fun x₁ hx₁ ↦ hnoξ x₁ hx₁)
        have ha_d : AEStronglyMeasurable
            (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))
            (volume.restrict (Set.Ioo a b)) :=
          aestronglyMeasurable_const.sub (aestronglyMeasurable_const.mul
            (Complex.ofRealCLM.integrable_comp
              (hγ_d_int.mono_set (Set.Ioo_subset_Icc_self.trans hsub_ab))).aestronglyMeasurable)
        exact (hc.aestronglyMeasurable measurableSet_Ioo).mul ha_d
      · rw [Set.uIoc_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x₁ hx₁
        have hx₁_ab : x₁ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx₁
        have hx₁_mem : (⟨x₁, γ x₁⟩ : ℂ) ∈ D.region := hγ_mem x₁ (hsub_ab hx₁_ab)
        have hV : ‖fundamentalKernelC (⟨x₁, γ x₁⟩ - ξ)‖ ≤
            (2 * Real.pi)⁻¹ *
              (abs (Real.log |x₁ - ξ.re|) + Real.log (R ^ 2 + 1) / 2 + Real.pi / 2) := by
          have hsub_eq : (⟨x₁, γ x₁⟩ : ℂ) - ξ = ⟨x₁ - ξ.re, γ x₁ - ξ.im⟩ := rfl
          rw [hsub_eq]
          exact norm_fundamentalKernelC_le R (sub_ne_zero.mpr (hnoξ x₁ hx₁))
            (hR_bd _ hx₁_mem)
        have hγd : ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ ≤ 1 + max Cd 0 := by
          calc ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ = 1 + |deriv γ x₁| := by
                rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs]
            _ ≤ 1 + max Cd 0 := by
                linarith [hCd x₁ (hsub_ab_pq hx₁_ab), le_max_left Cd 0]
        calc ‖g ⟨x₁, γ x₁⟩ * fundamentalKernelC (⟨x₁, γ x₁⟩ - ξ) *
              (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))‖
            = ‖g ⟨x₁, γ x₁⟩‖ * ‖fundamentalKernelC (⟨x₁, γ x₁⟩ - ξ)‖ *
                ‖1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ Mg * ((2 * Real.pi)⁻¹ *
                (abs (Real.log |x₁ - ξ.re|) + Real.log (R ^ 2 + 1) / 2 + Real.pi / 2)) *
                (1 + max Cd 0) := by
              have hlog_R_nn : 0 ≤ Real.log (R ^ 2 + 1) :=
                Real.log_nonneg (by linarith [sq_nonneg R])
              refine mul_le_mul (mul_le_mul (hMg_bd _ hx₁_mem) hV (norm_nonneg _) hMg_nn)
                hγd (norm_nonneg _) (by positivity)
          _ = B x₁ := by dsimp [B, C1]; ring
    exact (hM_half p ξ.re le_rfl (by linarith) (by linarith)
      (fun x₁ hx₁ ↦ hx₁.2.ne)).trans
      (hM_half ξ.re q (by linarith) le_rfl (by linarith)
        (fun x₁ hx₁ ↦ hx₁.1.ne'))
  exact (hL.trans hM).trans hR

/-- Interval integrability of both `V`-kernel boundary terms and the full classical `(7)`
integrand on `[D.a₁, D.b₁]` for any `ξ` with `ξ.re ∈ (D.a₁, D.b₁)`. -/
theorem intervalIntegrable_greenBoundary_V_interior {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ : ℂ} (hξ : ξ.re ∈ Set.Ioo D.a₁ D.b₁) :
    IntervalIntegrable (fun x₁ : ℝ ↦
      derivX2 u (D.lowerGraph x₁) * fundamentalKernelC (D.lowerGraph x₁ - ξ) *
        (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) volume D.a₁ D.b₁ ∧
    IntervalIntegrable (fun x₁ : ℝ ↦
      derivX2 u (D.upperGraph x₁) * fundamentalKernelC (D.upperGraph x₁ - ξ) *
        (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) volume D.a₁ D.b₁ ∧
    IntervalIntegrable (fun x₁ : ℝ ↦
      ((u (D.upperGraph x₁) *
            derivX2 (fun z ↦ fundamentalKernelC (z - ξ)) (D.upperGraph x₁) -
          derivX2 u (D.upperGraph x₁) * fundamentalKernelC (D.upperGraph x₁ - ξ)) -
        (u (D.lowerGraph x₁) *
            derivX2 (fun z ↦ fundamentalKernelC (z - ξ)) (D.lowerGraph x₁) -
          derivX2 u (D.lowerGraph x₁) * fundamentalKernelC (D.lowerGraph x₁ - ξ)) +
        Complex.I *
          (u (D.upperGraph x₁) *
              derivX1 (fun z ↦ fundamentalKernelC (z - ξ)) (D.upperGraph x₁) -
            u (D.lowerGraph x₁) *
              derivX1 (fun z ↦ fundamentalKernelC (z - ξ)) (D.lowerGraph x₁)) +
        Complex.I * derivX2 u (D.upperGraph x₁) *
          fundamentalKernelC (D.upperGraph x₁ - ξ) * ((deriv D.γ₂ x₁ : ℝ) : ℂ) -
        Complex.I * derivX2 u (D.lowerGraph x₁) *
          fundamentalKernelC (D.lowerGraph x₁ - ξ) * ((deriv D.γ₁ x₁ : ℝ) : ℂ)))
      volume D.a₁ D.b₁ := by
  have h1 : IntervalIntegrable (fun x₁ : ℝ ↦
      derivX2 u (D.lowerGraph x₁) * fundamentalKernelC (D.lowerGraph x₁ - ξ) *
        (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) volume D.a₁ D.b₁ :=
    intervalIntegrable_V_graph hD hu.2.2.2.1 D.continuous_lower
      (fun x₁ hx₁ ↦ D.lowerGraph_mem_region hx₁) D.integrable_deriv_lower
      (fun c d hc hd hcd ↦ by
        obtain ⟨C, hC_nn, hC1, _⟩ := hD.2.2.2 c d hc hd
        refine ⟨|deriv D.γ₁ c| + C * |d - c| ^ α, fun x₁ hx₁ ↦ ?_⟩
        have hlip := hC1 x₁ hx₁ c (Set.left_mem_Icc.mpr hcd)
        have hdist : |x₁ - c| ≤ |d - c| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx₁.1), abs_of_nonneg (sub_nonneg.mpr hcd)]
          linarith [hx₁.2]
        have hrpow : |x₁ - c| ^ α ≤ |d - c| ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) hdist hD.1.le
        have htri : |deriv D.γ₁ x₁| ≤ |deriv D.γ₁ c| + |deriv D.γ₁ x₁ - deriv D.γ₁ c| := by
          have := abs_add_le (deriv D.γ₁ c) (deriv D.γ₁ x₁ - deriv D.γ₁ c)
          simpa using this
        linarith [mul_le_mul_of_nonneg_left hrpow hC_nn]) hξ
  have h2 : IntervalIntegrable (fun x₁ : ℝ ↦
      derivX2 u (D.upperGraph x₁) * fundamentalKernelC (D.upperGraph x₁ - ξ) *
        (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) volume D.a₁ D.b₁ :=
    intervalIntegrable_V_graph hD hu.2.2.2.1 D.continuous_upper
      (fun x₁ hx₁ ↦ D.upperGraph_mem_region hx₁) D.integrable_deriv_upper
      (fun c d hc hd hcd ↦ by
        obtain ⟨C, hC_nn, _, hC2⟩ := hD.2.2.2 c d hc hd
        refine ⟨|deriv D.γ₂ c| + C * |d - c| ^ α, fun x₁ hx₁ ↦ ?_⟩
        have hlip := hC2 x₁ hx₁ c (Set.left_mem_Icc.mpr hcd)
        have hdist : |x₁ - c| ≤ |d - c| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx₁.1), abs_of_nonneg (sub_nonneg.mpr hcd)]
          linarith [hx₁.2]
        have hrpow : |x₁ - c| ^ α ≤ |d - c| ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) hdist hD.1.le
        have htri : |deriv D.γ₂ x₁| ≤ |deriv D.γ₂ c| + |deriv D.γ₂ x₁ - deriv D.γ₂ c| := by
          have := abs_add_le (deriv D.γ₂ c) (deriv D.γ₂ x₁ - deriv D.γ₂ c)
          simpa using this
        linarith [mul_le_mul_of_nonneg_left hrpow hC_nn]) hξ
  refine ⟨h1, h2, ?_⟩
  refine (intervalIntegrable_congr_ae ?_).2 (h1.sub h2)
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ.re))] with x₁ hx₁
  exact greenBoundary_V_integrand_eq_slit u (by simpa using hx₁)

/-- For any `ξ` with `ξ.re ∈ (D.a₁, D.b₁)`, `classicalGreenBoundaryLHS D u ξ` simplifies to the
slit Green integrand of `derivX2 u * fundamentalKernelC (· - ξ)`. -/
theorem classicalGreenBoundaryLHS_eq_slit {D : VerticalConvexDomain} (u : ℂ → ℂ) (ξ : ℂ) :
    classicalGreenBoundaryLHS D u ξ =
      ∫ x₁ in D.a₁..D.b₁,
        (derivX2 u (D.lowerGraph x₁) * fundamentalKernelC (D.lowerGraph x₁ - ξ) *
            (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
          derivX2 u (D.upperGraph x₁) * fundamentalKernelC (D.upperGraph x₁ - ξ) *
            (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) := by
  rw [classicalGreenBoundaryLHS_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton ξ.re)] with x₁ hx₁ _
  exact greenBoundary_V_integrand_eq_slit u (by simpa using hx₁)

/-! ### Exact evaluation of `classicalGreenBoundaryLHS` and Equations `(7)`–`(8)` -/

private lemma continuous_fundamentalKernelC_vertical (s ξ₂ : ℝ) (hs : s ≠ 0) :
    Continuous (fun x₂ : ℝ ↦ fundamentalKernelC ⟨s, x₂ - ξ₂⟩) := by
  have h : (fun x₂ : ℝ ↦ fundamentalKernelC ⟨s, x₂ - ξ₂⟩) =
      fun x₂ ↦ fundamentalKernelC (⟨s, x₂⟩ - ⟨0, ξ₂⟩) := by
    ext x₂; congr 1; apply Complex.ext <;> simp
  rw [h]
  refine (continuousOn_fundamentalKernelC_sub ⟨0, ξ₂⟩).comp_continuous
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
    fun x₂ ↦ by simp [hs]

private lemma integrableOn_vertical_slit_term {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {t s ξ₂ : ℝ} (ht : t ∈ Set.Icc D.a₁ D.b₁) (hs : s ≠ 0) :
    IntegrableOn (fun x₂ ↦ Complex.I * derivX2 u ⟨t, x₂⟩ * fundamentalKernelC ⟨s, x₂ - ξ₂⟩)
      (Set.Ioc (D.γ₁ t) (D.γ₂ t)) := by
  have hmap : Continuous (fun x₂ : ℝ ↦ (⟨t, x₂⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hc : ContinuousOn
      (fun x₂ ↦ Complex.I * derivX2 u ⟨t, x₂⟩ * fundamentalKernelC ⟨s, x₂ - ξ₂⟩)
      (Set.Icc (D.γ₁ t) (D.γ₂ t)) :=
    (continuousOn_const.mul (hu.2.2.2.1.comp hmap.continuousOn fun x₂ hx₂ ↦ by
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      exact ⟨ht, hx₂⟩)).mul (continuous_fundamentalKernelC_vertical s ξ₂ hs).continuousOn
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma tendsto_slit_split_integral {F : ℝ → ℂ} {a b ξ₁ : ℝ} (hab : a < b)
    (hξ₁ : ξ₁ ∈ Set.Ioo a b) (hF_ii : IntervalIntegrable F volume a b) :
    Tendsto (fun ε : ℝ ↦ (∫ x₁ in a..(ξ₁ - ε), F x₁) + ∫ x₁ in (ξ₁ + ε)..b, F x₁)
      (𝓝[>] 0) (𝓝 (∫ x₁ in a..b, F x₁)) := by
  set m₁ := min (ξ₁ - a) (b - ξ₁)
  have hm₁ : 0 < m₁ := lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2)
  have hsub_lim : Tendsto (fun ε : ℝ ↦
      (∫ x₁ in a..b, F x₁) - ∫ x₁ in (ξ₁ - ε)..(ξ₁ + ε), F x₁)
      (𝓝[>] 0) (𝓝 (∫ x₁ in a..b, F x₁)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ∫ x₁ in (ξ₁ - ε)..(ξ₁ + ε), F x₁) (𝓝[>] 0) (𝓝 0) := by
      have hF_on : IntegrableOn F (Set.Icc a b) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 hF_ii
      have h_eq : Tendsto (fun ε : ℝ ↦
          ∫ x₁ in Set.Icc a b, (Set.Ioc (ξ₁ - ε) (ξ₁ + ε)).indicator F x₁)
          (𝓝[>] 0) (𝓝 (∫ _ in Set.Icc a b, (0 : ℂ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x₁ ↦ ‖F x₁‖) ?_ ?_ hF_on.norm ?_
        · filter_upwards [Ioo_mem_nhdsGT hm₁] with _ _
          exact hF_on.aestronglyMeasurable.indicator measurableSet_Ioc
        · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun x₁ ↦ ?_
          by_cases hx : x₁ ∈ Set.Ioc (ξ₁ - ε) (ξ₁ + ε) <;> simp [hx]
        · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁))]
            with x₁ hx₁
          have hne : x₁ ≠ ξ₁ := by simpa using hx₁
          have hpos : 0 < |x₁ - ξ₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
          have hnot : x₁ ∉ Set.Ioc (ξ₁ - ε) (ξ₁ + ε) := fun hmem ↦ by
            have habs : |x₁ - ξ₁| ≤ ε := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
            linarith [hε.2]
          simp [hnot]
      rw [integral_zero] at h_eq
      refine h_eq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
      have hsub_ε : Set.Ioc (ξ₁ - ε) (ξ₁ + ε) ⊆ Set.Icc a b := fun x hx ↦
        ⟨by linarith [hx.1, hε.2.trans_le (min_le_left _ _)],
         by linarith [hx.2, hε.2.trans_le (min_le_right _ _)]⟩
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub_ε,
        intervalIntegral.integral_of_le (by linarith [hε.1])]
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine hsub_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
  have hmem_m : ξ₁ - ε ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab.le]
    exact ⟨by linarith [hε.2.trans_le (min_le_left _ _)], by linarith [hξ₁.2, hε.1]⟩
  have hmem_p : ξ₁ + ε ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab.le]
    exact ⟨by linarith [hξ₁.1, hε.1], by linarith [hε.2.trans_le (min_le_right _ _)]⟩
  have h1 := hF_ii.mono_set (Set.uIcc_subset_uIcc_left hmem_m)
  have h2 := hF_ii.mono_set (Set.uIcc_subset_uIcc hmem_m hmem_p)
  have h3 := hF_ii.mono_set (Set.uIcc_subset_uIcc_right hmem_p)
  have hsum1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hsum2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
  rw [← hsum1] at hsum2
  linear_combination -hsum2

private lemma vertical_slit_interior_tendsto {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ₁ ξ₂ x₂ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁)
    (hx₂_sub : x₂ - ξ₂ ≠ 0) (hx₁_lt : D.γ₁ ξ₁ < x₂) (hx₂_lt : x₂ < D.γ₂ ξ₁) :
    Tendsto (fun ε : ℝ ↦
        Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelC ⟨-ε, x₂ - ξ₂⟩ -
          Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelC ⟨ε, x₂ - ξ₂⟩)
      (𝓝[>] 0) (𝓝 (-(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ))) := by
  set m₁ := min (ξ₁ - D.a₁) (D.b₁ - ξ₁)
  have hm₁ : 0 < m₁ := lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2)
  have ht_m : Tendsto (fun ε : ℝ ↦ ξ₁ - ε) (𝓝[>] 0) (𝓝[Set.Icc D.a₁ D.b₁] ξ₁) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ ↦ ξ₁ - ε) := by fun_prop
      simpa only [sub_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
      exact ⟨by linarith [hε.2.trans_le (min_le_left _ _)], by linarith [hξ₁.2, hε.1]⟩
  have ht_p : Tendsto (fun ε : ℝ ↦ ξ₁ + ε) (𝓝[>] 0) (𝓝[Set.Icc D.a₁ D.b₁] ξ₁) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ ↦ ξ₁ + ε) := by fun_prop
      simpa only [add_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
      exact ⟨by linarith [hξ₁.1, hε.1], by linarith [hε.2.trans_le (min_le_right _ _)]⟩
  have hc1_m := (D.continuous_lower ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_m
  have hc1_p := (D.continuous_lower ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_p
  have hc2_m := (D.continuous_upper ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_m
  have hc2_p := (D.continuous_upper ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_p
  have hz_mem : (⟨ξ₁, x₂⟩ : ℂ) ∈ D.region := by
    rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
    exact ⟨Set.Ioo_subset_Icc_self hξ₁, hx₁_lt.le, hx₂_lt.le⟩
  have hpt_m : Tendsto (fun ε : ℝ ↦ (⟨ξ₁ - ε, x₂⟩ : ℂ)) (𝓝[>] 0) (𝓝[D.region] ⟨ξ₁, x₂⟩) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ ↦ (⟨ξ₁ - ε, x₂⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_const.sub continuous_id).prodMk continuous_const)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm₁, hc1_m.eventually (isOpen_Iio.mem_nhds hx₁_lt),
        hc2_m.eventually (isOpen_Ioi.mem_nhds hx₂_lt)] with ε hε h1 h2
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      exact ⟨⟨by linarith [hε.2.trans_le (min_le_left _ _)], by linarith [hξ₁.2, hε.1]⟩,
        h1.le, h2.le⟩
  have hpt_p : Tendsto (fun ε : ℝ ↦ (⟨ξ₁ + ε, x₂⟩ : ℂ)) (𝓝[>] 0) (𝓝[D.region] ⟨ξ₁, x₂⟩) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun ε : ℝ ↦ (⟨ξ₁ + ε, x₂⟩ : ℂ)) :=
        Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_const.add continuous_id).prodMk continuous_const)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm₁, hc1_p.eventually (isOpen_Iio.mem_nhds hx₁_lt),
        hc2_p.eventually (isOpen_Ioi.mem_nhds hx₂_lt)] with ε hε h1 h2
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      exact ⟨⟨by linarith [hξ₁.1, hε.1], by linarith [hε.2.trans_le (min_le_right _ _)]⟩,
        h1.le, h2.le⟩
  have hw_m := (hu.2.2.2.1 ⟨ξ₁, x₂⟩ hz_mem).tendsto.comp hpt_m
  have hw_p := (hu.2.2.2.1 ⟨ξ₁, x₂⟩ hz_mem).tendsto.comp hpt_p
  have hlog_t : Tendsto (fun ε : ℝ ↦ Real.log ((-ε) ^ 2 + (x₂ - ξ₂) ^ 2)) (𝓝[>] 0)
      (𝓝 (Real.log ((x₂ - ξ₂) ^ 2))) := by
    have hpoly : Continuous (fun ε : ℝ ↦ (-ε) ^ 2 + (x₂ - ξ₂) ^ 2) := by fun_prop
    have h0 : ContinuousAt (fun ε : ℝ ↦ Real.log ((-ε) ^ 2 + (x₂ - ξ₂) ^ 2)) 0 :=
      ContinuousAt.log hpoly.continuousAt (by simp [hx₂_sub])
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have harc_p := Real.tendsto_arctan_div_nhdsGT_zero (x₂ - ξ₂)
  have harc_m : Tendsto (fun ε : ℝ ↦ Real.arctan ((x₂ - ξ₂) / (-ε))) (𝓝[>] 0)
      (𝓝 (-(Real.pi / 2 * Real.sign (x₂ - ξ₂)))) := by
    have heq : (fun ε : ℝ ↦ Real.arctan ((x₂ - ξ₂) / (-ε))) =
        fun ε ↦ -Real.arctan ((x₂ - ξ₂) / ε) := by
      ext ε; rw [div_neg, Real.arctan_neg]
    rw [heq]; exact harc_p.neg
  have hVm : Tendsto (fun ε : ℝ ↦ fundamentalKernelC ⟨-ε, x₂ - ξ₂⟩) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * (Real.log ((x₂ - ξ₂) ^ 2) : ℂ) -
          Complex.I * ((-(Real.pi / 2 * Real.sign (x₂ - ξ₂)) : ℝ) : ℂ)))) :=
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_t).const_mul (1 / 2 : ℂ)).sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp harc_m).const_mul Complex.I)).const_mul
      _
  have hVp : Tendsto (fun ε : ℝ ↦ fundamentalKernelC ⟨ε, x₂ - ξ₂⟩) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ *
        ((1 / 2 : ℂ) * (Real.log ((x₂ - ξ₂) ^ 2) : ℂ) -
          Complex.I * ((Real.pi / 2 * Real.sign (x₂ - ξ₂) : ℝ) : ℂ)))) := by
    have hlog_t' : Tendsto (fun ε : ℝ ↦ Real.log (ε ^ 2 + (x₂ - ξ₂) ^ 2)) (𝓝[>] 0)
        (𝓝 (Real.log ((x₂ - ξ₂) ^ 2))) := by
      simpa [neg_sq] using hlog_t
    exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_t').const_mul
      (1 / 2 : ℂ)).sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp harc_p).const_mul
        Complex.I)).const_mul _
  have hdiff := ((hw_m.const_mul Complex.I).mul hVm).sub
    ((hw_p.const_mul Complex.I).mul hVp)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlim_eq : Complex.I * derivX2 u ⟨ξ₁, x₂⟩ *
        ((2 * Real.pi : ℂ)⁻¹ *
          ((1 / 2 : ℂ) * (Real.log ((x₂ - ξ₂) ^ 2) : ℂ) -
            Complex.I * ((-(Real.pi / 2 * Real.sign (x₂ - ξ₂)) : ℝ) : ℂ))) -
      Complex.I * derivX2 u ⟨ξ₁, x₂⟩ *
        ((2 * Real.pi : ℂ)⁻¹ *
          ((1 / 2 : ℂ) * (Real.log ((x₂ - ξ₂) ^ 2) : ℂ) -
            Complex.I * ((Real.pi / 2 * Real.sign (x₂ - ξ₂) : ℝ) : ℂ))) =
      -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ) := by
    push_cast
    calc Complex.I * derivX2 u ⟨ξ₁, x₂⟩ * ((2 * (Real.pi : ℂ))⁻¹ *
          ((1 / 2 : ℂ) * (Real.log ((x₂ - ξ₂) ^ 2) : ℂ) -
            Complex.I * -((Real.pi : ℂ) / 2 * (Real.sign (x₂ - ξ₂) : ℂ)))) -
        Complex.I * derivX2 u ⟨ξ₁, x₂⟩ * ((2 * (Real.pi : ℂ))⁻¹ *
          ((1 / 2 : ℂ) * (Real.log ((x₂ - ξ₂) ^ 2) : ℂ) -
            Complex.I * ((Real.pi : ℂ) / 2 * (Real.sign (x₂ - ξ₂) : ℂ))))
        = (Complex.I * Complex.I) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ) *
            ((Real.pi : ℂ) / (2 * (Real.pi : ℂ))) := by ring
      _ = -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ) := by
          rw [Complex.I_mul_I]; field_simp [hpi0]
  rwa [hlim_eq] at hdiff

private lemma tendsto_vertical_slit_integral {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    Tendsto (fun ε : ℝ ↦
        (∫ x₂ in (D.γ₁ (ξ₁ - ε))..(D.γ₂ (ξ₁ - ε)),
            Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelC ⟨-ε, x₂ - ξ₂⟩) -
          ∫ x₂ in (D.γ₁ (ξ₁ + ε))..(D.γ₂ (ξ₁ + ε)),
            Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelC ⟨ε, x₂ - ξ₂⟩)
      (𝓝[>] 0)
      (𝓝 (∫ x₂ in (D.γ₁ ξ₁)..(D.γ₂ ξ₁),
        -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ))) := by
  obtain ⟨z1, _, hz1⟩ := isCompact_Icc.exists_isMinOn
    ⟨D.a₁, Set.left_mem_Icc.mpr D.hab.le⟩ D.continuous_lower
  obtain ⟨z2, _, hz2⟩ := isCompact_Icc.exists_isMaxOn
    ⟨D.a₁, Set.left_mem_Icc.mpr D.hab.le⟩ D.continuous_upper
  set B := max |D.γ₁ z1| |D.γ₂ z2| + 1
  have hγ_bd : ∀ x₁ ∈ Set.Icc D.a₁ D.b₁, -B ≤ D.γ₁ x₁ ∧ D.γ₂ x₁ ≤ B := fun x₁ hx₁ ↦ by
    have hlo : D.γ₁ z1 ≤ D.γ₁ x₁ := isMinOn_iff.mp hz1 x₁ hx₁
    have hhi : D.γ₂ x₁ ≤ D.γ₂ z2 := isMaxOn_iff.mp hz2 x₁ hx₁
    have h1 := neg_abs_le (D.γ₁ z1)
    have h2 := le_abs_self (D.γ₂ z2)
    exact ⟨by linarith [le_max_left |D.γ₁ z1| |D.γ₂ z2|],
      by linarith [le_max_right |D.γ₁ z1| |D.γ₂ z2|]⟩
  obtain ⟨zw, _, hzw⟩ := D.isCompact_region.exists_isMaxOn
    ⟨D.lowerGraph D.a₁, D.lowerGraph_mem_region (Set.left_mem_Icc.mpr D.hab.le)⟩
    hu.2.2.2.1.norm
  set Mw := max ‖derivX2 u zw‖ 0
  have hMw_nn : 0 ≤ Mw := le_max_right _ _
  have hMw_bd : ∀ z ∈ D.region, ‖derivX2 u z‖ ≤ Mw :=
    fun z hz ↦ (isMaxOn_iff.mp hzw z hz).trans (le_max_left _ _)
  set Rv := 1 + (B + |ξ₂|)
  set C_dom := 2 * Mw * (2 * Real.pi)⁻¹
  let dom : ℝ → ℝ := fun x₂ ↦
    (Set.Icc (-B) B).indicator
      (fun x₂ ↦ C_dom * (abs (Real.log |x₂ - ξ₂|) + Real.log (Rv ^ 2 + 1) / 2 + Real.pi / 2)) x₂
  have hdom_int : Integrable dom volume := by
    have h_ii : IntervalIntegrable (fun x₂ : ℝ ↦
        C_dom * (abs (Real.log |x₂ - ξ₂|) + Real.log (Rv ^ 2 + 1) / 2 + Real.pi / 2))
        volume (-B) B :=
      (((intervalIntegrable_abs_log_abs_sub ξ₂ (-B) B).add intervalIntegrable_const).add
        intervalIntegrable_const).const_mul C_dom
    have h_on : IntegrableOn (fun x₂ : ℝ ↦
        C_dom * (abs (Real.log |x₂ - ξ₂|) + Real.log (Rv ^ 2 + 1) / 2 + Real.pi / 2))
        (Set.Icc (-B) B) := by
      have hsub : Set.Icc (-B) B =ᵐ[volume] Set.Ioc (-B) B := Ioc_ae_eq_Icc.symm
      rw [IntegrableOn, Measure.restrict_congr_set hsub]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by linarith [show 0 ≤ B by positivity])).1 h_ii
    exact h_on.integrable_indicator measurableSet_Icc
  let g_eps : ℝ → ℝ → ℂ := fun ε x₂ ↦
    (Set.Ioc (D.γ₁ (ξ₁ - ε)) (D.γ₂ (ξ₁ - ε))).indicator
      (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelC ⟨-ε, x₂ - ξ₂⟩) x₂ -
    (Set.Ioc (D.γ₁ (ξ₁ + ε)) (D.γ₂ (ξ₁ + ε))).indicator
      (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelC ⟨ε, x₂ - ξ₂⟩) x₂
  let g_lim : ℝ → ℂ := fun x₂ ↦
    (Set.Ioc (D.γ₁ ξ₁) (D.γ₂ ξ₁)).indicator
      (fun x₂ ↦ -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ)) x₂
  have hm₁ : 0 < min (ξ₁ - D.a₁) (D.b₁ - ξ₁) :=
    lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2)
  have hm_eps : 0 < min 1 (min (ξ₁ - D.a₁) (D.b₁ - ξ₁)) := lt_min one_pos hm₁
  have h_tend : Tendsto (fun ε : ℝ ↦ ∫ x₂ : ℝ, g_eps ε x₂) (𝓝[>] 0)
      (𝓝 (∫ x₂ : ℝ, g_lim x₂)) := by
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [Ioo_mem_nhdsGT hm_eps] with ε hε
      have hε₁ : ξ₁ - ε ∈ Set.Icc D.a₁ D.b₁ :=
        ⟨by linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))],
         by linarith [hξ₁.2, hε.1]⟩
      have hε₂ : ξ₁ + ε ∈ Set.Icc D.a₁ D.b₁ :=
        ⟨by linarith [hξ₁.1, hε.1],
         by linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))]⟩
      have h1 := integrableOn_vertical_slit_term hu (ξ₂ := ξ₂) hε₁ (neg_ne_zero.mpr hε.1.ne')
      have h2 := integrableOn_vertical_slit_term hu (ξ₂ := ξ₂) hε₂ hε.1.ne'
      exact (h1.integrable_indicator measurableSet_Ioc).aestronglyMeasurable.sub
        (h2.integrable_indicator measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hm_eps] with ε hε
      have hε_le1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
      have hε₁ : ξ₁ - ε ∈ Set.Icc D.a₁ D.b₁ :=
        ⟨by linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))],
         by linarith [hξ₁.2, hε.1]⟩
      have hε₂ : ξ₁ + ε ∈ Set.Icc D.a₁ D.b₁ :=
        ⟨by linarith [hξ₁.1, hε.1],
         by linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))]⟩
      have hb1 := hγ_bd (ξ₁ - ε) hε₁
      have hb2 := hγ_bd (ξ₁ + ε) hε₂
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton ξ₂)] with x₂ hx₂
      have hx₂_ne : x₂ - ξ₂ ≠ 0 := sub_ne_zero.mpr (by simpa using hx₂)
      by_cases hxB : x₂ ∈ Set.Icc (-B) B
      · have hbd_sq : ∀ s : ℝ, |s| ≤ 1 → s ^ 2 + (x₂ - ξ₂) ^ 2 ≤ Rv ^ 2 := fun s hs ↦ by
          have h1 : s ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by rwa [abs_one])
          have h2 : |x₂ - ξ₂| ≤ B + |ξ₂| := by
            have := abs_sub x₂ ξ₂; have := abs_le.mpr hxB; linarith
          have h4 : 0 ≤ B + |ξ₂| := by dsimp [B]; positivity
          have h3 : (x₂ - ξ₂) ^ 2 ≤ (B + |ξ₂|) ^ 2 := sq_le_sq.mpr (by
            rwa [abs_of_nonneg h4])
          dsimp [Rv]
          nlinarith [sq_nonneg s, sq_nonneg (x₂ - ξ₂), h4]
        have hb_term : ∀ (t s : ℝ), t ∈ Set.Icc D.a₁ D.b₁ → |s| ≤ 1 →
            x₂ ∈ Set.Ioc (D.γ₁ t) (D.γ₂ t) →
            ‖Complex.I * derivX2 u ⟨t, x₂⟩ * fundamentalKernelC ⟨s, x₂ - ξ₂⟩‖ ≤
              Mw * (2 * Real.pi)⁻¹ *
                (abs (Real.log |x₂ - ξ₂|) + Real.log (Rv ^ 2 + 1) / 2 + Real.pi / 2) := by
          intro t s ht hs1 hmem_t
          have hz_mem : (⟨t, x₂⟩ : ℂ) ∈ D.region := by
            rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
            exact ⟨ht, hmem_t.1.le, hmem_t.2⟩
          calc ‖Complex.I * derivX2 u ⟨t, x₂⟩ * fundamentalKernelC ⟨s, x₂ - ξ₂⟩‖
              = ‖derivX2 u ⟨t, x₂⟩‖ * ‖fundamentalKernelC ⟨s, x₂ - ξ₂⟩‖ := by
                rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
            _ ≤ Mw * ((2 * Real.pi)⁻¹ *
                  (abs (Real.log |x₂ - ξ₂|) + Real.log (Rv ^ 2 + 1) / 2 + Real.pi / 2)) :=
                mul_le_mul (hMw_bd _ hz_mem)
                  (norm_fundamentalKernelC_le_im Rv hx₂_ne (hbd_sq s hs1))
                  (norm_nonneg _) hMw_nn
            _ = _ := by ring
        have hpos_dom : 0 ≤ Mw * (2 * Real.pi)⁻¹ *
            (abs (Real.log |x₂ - ξ₂|) + Real.log (Rv ^ 2 + 1) / 2 + Real.pi / 2) := by
          have hlog_R_nn : 0 ≤ Real.log (Rv ^ 2 + 1) :=
            Real.log_nonneg (by linarith [sq_nonneg Rv])
          positivity
        have htL : ‖(Set.Ioc (D.γ₁ (ξ₁ - ε)) (D.γ₂ (ξ₁ - ε))).indicator
            (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ - ε, x₂⟩ * fundamentalKernelC ⟨-ε, x₂ - ξ₂⟩)
            x₂‖ ≤
            Mw * (2 * Real.pi)⁻¹ *
              (abs (Real.log |x₂ - ξ₂|) + Real.log (Rv ^ 2 + 1) / 2 + Real.pi / 2) := by
          by_cases hm : x₂ ∈ Set.Ioc (D.γ₁ (ξ₁ - ε)) (D.γ₂ (ξ₁ - ε))
          · rw [Set.indicator_of_mem hm]
            exact hb_term (ξ₁ - ε) (-ε) hε₁
              (by rw [abs_neg, abs_of_pos hε.1]; exact hε_le1) hm
          · rw [Set.indicator_of_notMem hm, norm_zero]; exact hpos_dom
        have htR : ‖(Set.Ioc (D.γ₁ (ξ₁ + ε)) (D.γ₂ (ξ₁ + ε))).indicator
            (fun x₂ ↦ Complex.I * derivX2 u ⟨ξ₁ + ε, x₂⟩ * fundamentalKernelC ⟨ε, x₂ - ξ₂⟩)
            x₂‖ ≤
            Mw * (2 * Real.pi)⁻¹ *
              (abs (Real.log |x₂ - ξ₂|) + Real.log (Rv ^ 2 + 1) / 2 + Real.pi / 2) := by
          by_cases hm : x₂ ∈ Set.Ioc (D.γ₁ (ξ₁ + ε)) (D.γ₂ (ξ₁ + ε))
          · rw [Set.indicator_of_mem hm]
            exact hb_term (ξ₁ + ε) ε hε₂ (by rw [abs_of_pos hε.1]; exact hε_le1) hm
          · rw [Set.indicator_of_notMem hm, norm_zero]; exact hpos_dom
        have hdom_eq : dom x₂ = 2 * (Mw * (2 * Real.pi)⁻¹ *
            (abs (Real.log |x₂ - ξ₂|) + Real.log (Rv ^ 2 + 1) / 2 + Real.pi / 2)) := by
          dsimp [dom]; rw [Set.indicator_of_mem hxB]; dsimp [C_dom]; ring
        rw [hdom_eq]; exact (norm_sub_le _ _).trans (by linarith)
      · have hmL : x₂ ∉ Set.Ioc (D.γ₁ (ξ₁ - ε)) (D.γ₂ (ξ₁ - ε)) := fun hm ↦
          hxB ⟨hb1.1.trans hm.1.le, hm.2.trans hb1.2⟩
        have hmR : x₂ ∉ Set.Ioc (D.γ₁ (ξ₁ + ε)) (D.γ₂ (ξ₁ + ε)) := fun hm ↦
          hxB ⟨hb2.1.trans hm.1.le, hm.2.trans hb2.2⟩
        dsimp [g_eps, dom]
        rw [Set.indicator_of_notMem hmL, Set.indicator_of_notMem hmR,
          Set.indicator_of_notMem hxB, sub_zero, norm_zero]
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton ξ₂),
        compl_mem_ae_iff.2 (measure_singleton (D.γ₁ ξ₁)),
        compl_mem_ae_iff.2 (measure_singleton (D.γ₂ ξ₁))] with x₂ hx₂ hγ₁_ne hγ₂_ne
      have hx₂_sub : x₂ - ξ₂ ≠ 0 := sub_ne_zero.mpr (by simpa using hx₂)
      have hne1 : x₂ ≠ D.γ₁ ξ₁ := by simpa using hγ₁_ne
      have hne2 : x₂ ≠ D.γ₂ ξ₁ := by simpa using hγ₂_ne
      have ht_m : Tendsto (fun ε : ℝ ↦ ξ₁ - ε) (𝓝[>] 0) (𝓝[Set.Icc D.a₁ D.b₁] ξ₁) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hc : Continuous (fun ε : ℝ ↦ ξ₁ - ε) := by fun_prop
          simpa only [sub_zero] using
            (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
          exact ⟨by linarith [hε.2.trans_le (min_le_left _ _)], by linarith [hξ₁.2, hε.1]⟩
      have ht_p : Tendsto (fun ε : ℝ ↦ ξ₁ + ε) (𝓝[>] 0) (𝓝[Set.Icc D.a₁ D.b₁] ξ₁) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have hc : Continuous (fun ε : ℝ ↦ ξ₁ + ε) := by fun_prop
          simpa only [add_zero] using
            (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
          exact ⟨by linarith [hξ₁.1, hε.1], by linarith [hε.2.trans_le (min_le_right _ _)]⟩
      have hc1_m := (D.continuous_lower ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_m
      have hc1_p := (D.continuous_lower ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_p
      have hc2_m := (D.continuous_upper ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_m
      have hc2_p := (D.continuous_upper ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).tendsto.comp ht_p
      rcases lt_or_gt_of_ne hne1 with hx_lt1 | h1_lt_x
      · refine tendsto_const_nhds.congr' ?_
        have hn : x₂ ∉ Set.Ioc (D.γ₁ ξ₁) (D.γ₂ ξ₁) := fun h ↦ by linarith [h.1]
        dsimp only [g_lim]; rw [Set.indicator_of_notMem hn]
        filter_upwards [hc1_m.eventually (isOpen_Ioi.mem_nhds hx_lt1),
          hc1_p.eventually (isOpen_Ioi.mem_nhds hx_lt1)] with ε h1 h2
        dsimp only [Function.comp_def] at h1 h2
        dsimp only [g_eps]
        rw [Set.indicator_of_notMem (fun hm ↦ by linarith [hm.1, h1]),
          Set.indicator_of_notMem (fun hm ↦ by linarith [hm.1, h2]), sub_zero]
      · rcases lt_or_gt_of_ne hne2 with hx_lt2 | h2_lt_x
        · have hx_in : x₂ ∈ Set.Ioc (D.γ₁ ξ₁) (D.γ₂ ξ₁) := ⟨h1_lt_x, hx_lt2.le⟩
          dsimp only [g_lim]; rw [Set.indicator_of_mem hx_in]
          refine (vertical_slit_interior_tendsto hu hξ₁ hx₂_sub h1_lt_x hx_lt2).congr' ?_
          filter_upwards [hc1_m.eventually (isOpen_Iio.mem_nhds h1_lt_x),
            hc2_m.eventually (isOpen_Ioi.mem_nhds hx_lt2),
            hc1_p.eventually (isOpen_Iio.mem_nhds h1_lt_x),
            hc2_p.eventually (isOpen_Ioi.mem_nhds hx_lt2)] with ε hm1 hm2 hp1 hp2
          dsimp only [Function.comp_def] at hm1 hm2 hp1 hp2
          dsimp only [g_eps]
          rw [Set.indicator_of_mem (show x₂ ∈ Set.Ioc _ _ from ⟨hm1, hm2.le⟩),
            Set.indicator_of_mem (show x₂ ∈ Set.Ioc _ _ from ⟨hp1, hp2.le⟩)]
        · refine tendsto_const_nhds.congr' ?_
          have hn : x₂ ∉ Set.Ioc (D.γ₁ ξ₁) (D.γ₂ ξ₁) := fun h ↦ by linarith [h.2]
          dsimp only [g_lim]; rw [Set.indicator_of_notMem hn]
          filter_upwards [hc2_m.eventually (isOpen_Iio.mem_nhds h2_lt_x),
            hc2_p.eventually (isOpen_Iio.mem_nhds h2_lt_x)] with ε h1 h2
          dsimp only [Function.comp_def] at h1 h2
          dsimp only [g_eps]
          rw [Set.indicator_of_notMem (fun hm ↦ by linarith [hm.2, h1]),
            Set.indicator_of_notMem (fun hm ↦ by linarith [hm.2, h2]), sub_zero]
  have h_glim_eq : (∫ x₂ : ℝ, g_lim x₂) =
      ∫ x₂ in (D.γ₁ ξ₁)..(D.γ₂ ξ₁),
        -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ) := by
    have hle := D.lower_le_upper (Set.Ioo_subset_Icc_self hξ₁)
    dsimp [g_lim]; rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hle]
  rw [← h_glim_eq]
  refine h_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hm₁] with ε hε
  have hε₁ : ξ₁ - ε ∈ Set.Icc D.a₁ D.b₁ :=
    ⟨by linarith [hε.2.trans_le (min_le_left _ _)], by linarith [hξ₁.2, hε.1]⟩
  have hε₂ : ξ₁ + ε ∈ Set.Icc D.a₁ D.b₁ :=
    ⟨by linarith [hξ₁.1, hε.1], by linarith [hε.2.trans_le (min_le_right _ _)]⟩
  have h1 := integrableOn_vertical_slit_term hu (ξ₂ := ξ₂) hε₁ (neg_ne_zero.mpr hε.1.ne')
  have h2 := integrableOn_vertical_slit_term hu (ξ₂ := ξ₂) hε₂ hε.1.ne'
  dsimp only [g_eps]
  rw [integral_sub (h1.integrable_indicator measurableSet_Ioc)
    (h2.integrable_indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (D.lower_le_upper hε₁),
    intervalIntegral.integral_of_le (D.lower_le_upper hε₂)]

private lemma integral_sign_vertical_eq {D : VerticalConvexDomain} {u : ℂ → ℂ}
    (hu : IsCompositeSolution D u) {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁)
    (hξ₂ : ξ₂ ∈ Set.Icc (D.γ₁ ξ₁) (D.γ₂ ξ₁)) :
    (∫ x₂ in (D.γ₁ ξ₁)..(D.γ₂ ξ₁),
        -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ)) =
      u ⟨ξ₁, ξ₂⟩ - (1 / 2 : ℂ) * (u (D.lowerGraph ξ₁) + u (D.upperGraph ξ₁)) := by
  have hmap_v : Continuous (fun t : ℝ ↦ (⟨ξ₁, t⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have h_ftc : ∀ a b : ℝ, D.γ₁ ξ₁ ≤ a → a ≤ b → b ≤ D.γ₂ ξ₁ →
      ∫ x₂ in a..b, derivX2 u ⟨ξ₁, x₂⟩ = u ⟨ξ₁, b⟩ - u ⟨ξ₁, a⟩ := by
    intro a b ha hab hb
    have hsub_D : ∀ t ∈ Set.Icc a b, (⟨ξ₁, t⟩ : ℂ) ∈ D.region := fun t ht ↦ by
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      exact ⟨Set.Ioo_subset_Icc_self hξ₁, ha.trans ht.1, ht.2.trans hb⟩
    have huc : ContinuousOn (fun t : ℝ ↦ u ⟨ξ₁, t⟩) (Set.Icc a b) :=
      hu.2.1.comp hmap_v.continuousOn hsub_D
    have hwc : IntervalIntegrable (fun t : ℝ ↦ derivX2 u ⟨ξ₁, t⟩) volume a b :=
      (hu.2.2.2.1.comp hmap_v.continuousOn hsub_D).intervalIntegrable_of_Icc hab
    have hud : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s : ℝ ↦ u ⟨ξ₁, s⟩) (derivX2 u ⟨ξ₁, t⟩) t := by
      intro t ht
      have hz_int : (⟨ξ₁, t⟩ : ℂ) ∈ D.interiorRegion := by
        rw [D.mem_interiorRegion_iff]; exact ⟨hξ₁, ha.trans_lt ht.1, ht.2.trans_le hb⟩
      have hd := (hu.1.differentiableOn (by norm_num) _ hz_int).differentiableAt
        (D.isOpen_interiorRegion.mem_nhds hz_int)
      have hpair : HasDerivAt (fun s : ℝ ↦ (⟨ξ₁, s⟩ : ℂ)) Complex.I t := by
        have heq : (fun s : ℝ ↦ (⟨ξ₁, s⟩ : ℂ)) = fun s : ℝ ↦ (ξ₁ : ℂ) + (s : ℂ) * Complex.I := by
          ext s; apply Complex.ext <;> simp
        rw [heq]
        exact ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (ξ₁ : ℂ)).congr_deriv
          (by simp)
      simpa only [Function.comp_def, derivX2_apply] using hd.hasFDerivAt.comp_hasDerivAt t hpair
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab huc hud hwc
  have h1 : (∫ x₂ in (D.γ₁ ξ₁)..ξ₂,
      -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ)) =
      (1 / 2 : ℂ) * (u ⟨ξ₁, ξ₂⟩ - u (D.lowerGraph ξ₁)) := by
    have hcongr : (∫ x₂ in (D.γ₁ ξ₁)..ξ₂,
        -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ)) =
        ∫ x₂ in (D.γ₁ ξ₁)..ξ₂, (1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ := by
      rw [intervalIntegral.integral_of_le hξ₂.1, intervalIntegral.integral_of_le hξ₂.1,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun x₂ hx₂ ↦ ?_
      rw [Real.sign_of_neg (sub_neg.mpr hx₂.2)]; push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul, h_ftc (D.γ₁ ξ₁) ξ₂ le_rfl hξ₂.1 hξ₂.2]; rfl
  have h2 : (∫ x₂ in ξ₂..(D.γ₂ ξ₁),
      -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ)) =
      -(1 / 2 : ℂ) * (u (D.upperGraph ξ₁) - u ⟨ξ₁, ξ₂⟩) := by
    have hcongr : (∫ x₂ in ξ₂..(D.γ₂ ξ₁),
        -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ)) =
        ∫ x₂ in ξ₂..(D.γ₂ ξ₁), -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ := by
      rw [intervalIntegral.integral_of_le hξ₂.2, intervalIntegral.integral_of_le hξ₂.2]
      refine setIntegral_congr_fun measurableSet_Ioc fun x₂ hx₂ ↦ ?_
      rw [Real.sign_of_pos (sub_pos.mpr hx₂.1)]; push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul, h_ftc ξ₂ (D.γ₂ ξ₁) hξ₂.1 hξ₂.2 le_rfl]; rfl
  have hii1 : IntervalIntegrable (fun x₂ : ℝ ↦
      -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ)) volume (D.γ₁ ξ₁) ξ₂ := by
    have hsub_D : ∀ t ∈ Set.Icc (D.γ₁ ξ₁) ξ₂, (⟨ξ₁, t⟩ : ℂ) ∈ D.region := fun t ht ↦ by
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      exact ⟨Set.Ioo_subset_Icc_self hξ₁, ht.1, ht.2.trans hξ₂.2⟩
    have hw := ((hu.2.2.2.1.comp hmap_v.continuousOn hsub_D).intervalIntegrable_of_Icc
      (μ := volume) hξ₂.1).const_mul (1 / 2 : ℂ)
    refine (intervalIntegrable_congr_ae ?_).2 hw
    rw [Set.uIoc_of_le hξ₂.1]
    have hae : ∀ᵐ x₂ ∂(volume.restrict (Set.Ioc (D.γ₁ ξ₁) ξ₂)), x₂ ≠ ξ₂ :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₂))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with x₂ hx₂ hne
    dsimp only [Function.comp_def]
    rw [Real.sign_of_neg (sub_neg.mpr (lt_of_le_of_ne hx₂.2 hne))]; push_cast; ring
  have hii2 : IntervalIntegrable (fun x₂ : ℝ ↦
      -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ)) volume ξ₂ (D.γ₂ ξ₁) := by
    have hsub_D : ∀ t ∈ Set.Icc ξ₂ (D.γ₂ ξ₁), (⟨ξ₁, t⟩ : ℂ) ∈ D.region := fun t ht ↦ by
      rw [VerticalConvexDomain.region_def, TauCeti.Green.mem_verticalRegion]
      exact ⟨Set.Ioo_subset_Icc_self hξ₁, hξ₂.1.trans ht.1, ht.2⟩
    have hw := ((hu.2.2.2.1.comp hmap_v.continuousOn hsub_D).intervalIntegrable_of_Icc
      (μ := volume) hξ₂.2).const_mul (-(1 / 2 : ℂ))
    refine (intervalIntegrable_congr_ae ?_).2 hw
    rw [Set.uIoc_of_le hξ₂.2]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₂ hx₂
    dsimp only [Function.comp_def]
    rw [Real.sign_of_pos (sub_pos.mpr hx₂.1)]; push_cast; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hii1 hii2, h1, h2]
  ring

/-- Master evaluation of `classicalGreenBoundaryLHS D u ⟨ξ₁, ξ₂⟩` for `ξ₁ ∈ (D.a₁, D.b₁)` and
`ξ₂ ∈ [D.γ₁ ξ₁, D.γ₂ ξ₁]` on a Lyapunov vertical domain:
`classicalGreenBoundaryLHS D u ⟨ξ₁, ξ₂⟩ = u ⟨ξ₁, ξ₂⟩ - (1/2) (u(ξ₁, γ₁ ξ₁) + u(ξ₁, γ₂ ξ₁))`. -/
theorem classicalGreenBoundaryLHS_eq_region {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁)
    (hξ₂ : ξ₂ ∈ Set.Icc (D.γ₁ ξ₁) (D.γ₂ ξ₁)) :
    classicalGreenBoundaryLHS D u ⟨ξ₁, ξ₂⟩ =
      u ⟨ξ₁, ξ₂⟩ - (1 / 2 : ℂ) * (u (D.lowerGraph ξ₁) + u (D.upperGraph ξ₁)) := by
  let ξ : ℂ := ⟨ξ₁, ξ₂⟩
  have hF_ii : IntervalIntegrable (fun x₁ : ℝ ↦
      derivX2 u (D.lowerGraph x₁) * fundamentalKernelC (D.lowerGraph x₁ - ξ) *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
        derivX2 u (D.upperGraph x₁) * fundamentalKernelC (D.upperGraph x₁ - ξ) *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) volume D.a₁ D.b₁ :=
    let hii := intervalIntegrable_greenBoundary_V_interior hD hu (ξ := ξ) hξ₁
    hii.1.sub hii.2.1
  let F : ℝ → ℂ := fun x₁ ↦
    derivX2 u (D.lowerGraph x₁) * fundamentalKernelC (D.lowerGraph x₁ - ξ) *
        (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ)) -
      derivX2 u (D.upperGraph x₁) * fundamentalKernelC (D.upperGraph x₁ - ξ) *
        (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))
  have hKc : ContinuousOn (fun z ↦ fundamentalKernelC (z - ξ)) {z : ℂ | z.re ≠ ξ₁} :=
    continuousOn_fundamentalKernelC_sub ξ
  have hK₁c : ContinuousOn (fun z ↦ Complex.I * fundamentalKernelDeriv2C (z - ξ))
      {z : ℂ | z.re ≠ ξ₁} :=
    continuousOn_const.mul ((continuousOn_fundamentalKernelDeriv2C_sub ξ).mono
      fun z hz h0 ↦ hz (congrArg Complex.re h0))
  have hdK₁ : ∀ z : ℂ, z.re ≠ ξ₁ →
      HasDerivAt (fun t : ℝ ↦ fundamentalKernelC (⟨t, z.im⟩ - ξ))
        (Complex.I * fundamentalKernelDeriv2C (z - ξ)) z.re :=
    fun z hz ↦ hasDerivAt_fundamentalKernelC_sub_fst hz
  have hdK₂ : ∀ z : ℂ, z.re ≠ ξ₁ →
      HasDerivAt (fun t : ℝ ↦ fundamentalKernelC (⟨z.re, t⟩ - ξ))
        (fundamentalKernelDeriv2C (z - ξ)) z.im :=
    fun z hz ↦ hasDerivAt_fundamentalKernelC_sub_snd hz
  have hcr : ∀ z : ℂ, z.re ≠ ξ₁ →
      fundamentalKernelDeriv2C (z - ξ) +
        Complex.I * (Complex.I * fundamentalKernelDeriv2C (z - ξ)) = 0 :=
    fun z _ ↦ by rw [← mul_assoc, Complex.I_mul_I]; ring
  have h_lhs_tend := tendsto_slit_split_integral D.hab hξ₁ hF_ii
  have h_rhs_tend := tendsto_vertical_slit_integral hu (ξ₂ := ξ₂) hξ₁
  have h_eq : (∫ x₁ in D.a₁..D.b₁, F x₁) =
      ∫ x₂ in (D.γ₁ ξ₁)..(D.γ₂ ξ₁),
        -(1 / 2 : ℂ) * derivX2 u ⟨ξ₁, x₂⟩ * (Real.sign (x₂ - ξ₂) : ℂ) := by
    have : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
    refine tendsto_nhds_unique h_lhs_tend (h_rhs_tend.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hξ₁.1) (sub_pos.mpr hξ₁.2))] with ε hε
    have hgr := (green_slit_integral_eq hu hξ₁ hε hKc hK₁c hdK₁ hdK₂ hcr).2.2
    rw [hgr]
    refine congrArg₂ (· - ·)
      (intervalIntegral.integral_congr fun x₂ _ ↦ by
        simp [show (⟨ξ₁ - ε, x₂⟩ : ℂ) - ξ = ⟨-ε, x₂ - ξ₂⟩ by apply Complex.ext <;> simp [ξ]])
      (intervalIntegral.integral_congr fun x₂ _ ↦ by
        simp [show (⟨ξ₁ + ε, x₂⟩ : ℂ) - ξ = ⟨ε, x₂ - ξ₂⟩ by apply Complex.ext <;> simp [ξ]])
  rw [classicalGreenBoundaryLHS_eq_slit]
  change (∫ x₁ in D.a₁..D.b₁, F x₁) = _
  rw [h_eq, integral_sign_vertical_eq hu hξ₁ hξ₂]

/-- Interior evaluation of `classicalGreenBoundaryLHS` for `ξ ∈ D.interiorRegion`. -/
theorem classicalGreenBoundaryLHS_eq_interior {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ : ℂ} (hξ : ξ ∈ D.interiorRegion) :
    classicalGreenBoundaryLHS D u ξ =
      u ξ - (1 / 2 : ℂ) * (u (D.lowerGraph ξ.re) + u (D.upperGraph ξ.re)) := by
  rw [D.mem_interiorRegion_iff] at hξ
  simpa using classicalGreenBoundaryLHS_eq_region hD hu hξ.1 (Set.Ioo_subset_Icc_self hξ.2)

/-- Full corrected form of equation `(7)` for `ξ ∈ D.interiorRegion`, including the
distributional equation `(4)` boundary jump `distributionalEq4BoundaryTerm D u ξ`. -/
theorem eq7_with_distributional_boundary_interior {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ : ℂ} (hξ : ξ ∈ D.interiorRegion) :
    classicalGreenBoundaryLHS D u ξ + distributionalEq4BoundaryTerm D u ξ = u ξ := by
  have hξ' := hξ
  rw [D.mem_interiorRegion_iff] at hξ'
  have h1 := classicalGreenBoundaryLHS_eq_interior hD hu hξ
  rw [distributionalEq4BoundaryTerm_def, Real.sign_of_pos (sub_pos.mpr hξ'.2.2),
    Real.sign_of_neg (sub_neg.mpr hξ'.2.1), h1]
  push_cast
  ring

/-- Full corrected form of equation `(7)` on the lower boundary `Γ₁`, yielding `(1/2) u(ξ₁, γ₁ ξ₁)`.
-/
theorem eq7_with_distributional_boundary_lowerGraph {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    classicalGreenBoundaryLHS D u (D.lowerGraph ξ₁) +
        distributionalEq4BoundaryTerm D u (D.lowerGraph ξ₁) =
      (1 / 2 : ℂ) * u (D.lowerGraph ξ₁) := by
  have hle := D.lower_le_upper (Set.Ioo_subset_Icc_self hξ₁)
  have h1 := classicalGreenBoundaryLHS_eq_region hD hu hξ₁ (Set.left_mem_Icc.mpr hle)
  have hlt := D.lower_lt_upper ξ₁ hξ₁
  rw [distributionalEq4BoundaryTerm_def]
  simp only [VerticalConvexDomain.lowerGraph_apply, sub_self, Real.sign_zero,
    Real.sign_of_pos (sub_pos.mpr hlt), Complex.ofReal_one, Complex.ofReal_zero] at h1 ⊢
  rw [h1]
  ring

/-- Full corrected form of equation `(7)` on the upper boundary `Γ₂`, yielding `(1/2) u(ξ₁, γ₂ ξ₁)`.
-/
theorem eq7_with_distributional_boundary_upperGraph {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    classicalGreenBoundaryLHS D u (D.upperGraph ξ₁) +
        distributionalEq4BoundaryTerm D u (D.upperGraph ξ₁) =
      (1 / 2 : ℂ) * u (D.upperGraph ξ₁) := by
  have hle := D.lower_le_upper (Set.Ioo_subset_Icc_self hξ₁)
  have h1 := classicalGreenBoundaryLHS_eq_region hD hu hξ₁ (Set.right_mem_Icc.mpr hle)
  have hlt := D.lower_lt_upper ξ₁ hξ₁
  rw [distributionalEq4BoundaryTerm_def]
  simp only [VerticalConvexDomain.upperGraph_apply, sub_self, Real.sign_zero,
    Real.sign_of_neg (sub_neg.mpr hlt), Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_zero] at h1 ⊢
  rw [h1]
  ring

/-- **First necessary condition `(8)`**: for any composite solution `u` on a Lyapunov vertical
domain `D` and `ξ₁ ∈ (D.a₁, D.b₁)`,
`u(ξ₁, γ₁ ξ₁) = u(ξ₁, γ₂ ξ₁) - 2 ∫ ∂_{x₂}u|_{γ₂} V(γ₂ - (ξ₁, γ₁)) (1 - i γ₂')`
`  + 2 ∫ ∂_{x₂}u|_{γ₁} V(γ₁ - (ξ₁, γ₁)) (1 - i γ₁')`. -/
theorem necessary_cond_eq8 {D : VerticalConvexDomain} {α : ℝ}
    (hD : IsLyapunovVerticalDomain D α) {u : ℂ → ℂ} (hu : IsCompositeSolution D u)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ∈ Set.Ioo D.a₁ D.b₁) :
    u (D.lowerGraph ξ₁) = u (D.upperGraph ξ₁) -
      2 * (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.upperGraph x₁) *
        fundamentalKernelC (D.upperGraph x₁ - D.lowerGraph ξ₁) *
          (1 - Complex.I * ((deriv D.γ₂ x₁ : ℝ) : ℂ))) +
      2 * (∫ x₁ in D.a₁..D.b₁, derivX2 u (D.lowerGraph x₁) *
        fundamentalKernelC (D.lowerGraph x₁ - D.lowerGraph ξ₁) *
          (1 - Complex.I * ((deriv D.γ₁ x₁ : ℝ) : ℂ))) := by
  have hle := D.lower_le_upper (Set.Ioo_subset_Icc_self hξ₁)
  have h_eq := classicalGreenBoundaryLHS_eq_region hD hu hξ₁ (Set.left_mem_Icc.mpr hle)
  rw [classicalGreenBoundaryLHS_eq_slit] at h_eq
  have hii := intervalIntegrable_greenBoundary_V_interior hD hu
    (ξ := D.lowerGraph ξ₁) hξ₁
  simp only [VerticalConvexDomain.lowerGraph_apply] at h_eq hii ⊢
  rw [intervalIntegral.integral_sub hii.1 hii.2.1] at h_eq
  linear_combination -2 * h_eq

/-- Concrete non-vacuity and erratum witness for `(7)`: on `unitDiscDomain`, the constant
solution `u ≡ 1` satisfies `classicalGreenBoundaryLHS unitDiscDomain (fun _ ↦ 1) 0 = 0 ≠ 1`. -/
theorem classicalGreenBoundaryLHS_unitDiscDomain_one_zero :
    classicalGreenBoundaryLHS unitDiscDomain (fun _ ↦ (1 : ℂ)) 0 = 0 := by
  rw [classicalGreenBoundaryLHS_eq_slit]
  simp

end Papers.arxiv_0807_1697

end
