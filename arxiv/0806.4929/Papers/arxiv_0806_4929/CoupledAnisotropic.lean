module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoping Xu, "Quadratic-Argument Approach
   to Nonlinear Schrodinger Equation and Coupled Ones", arXiv:0806.4929 (v1),
   https://arxiv.org/abs/0806.4929v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0806_4929.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_0806_4929.CoupledCylindrical
import Papers.arxiv_0806_4929.Reductions

/-!
# Double-Parabolic and Anisotropic Solutions of the Coupled Cubic NLS System

This module formalizes the two-dimensional double-isotropic, semi-anisotropic, and fully
anisotropic quadratic-phase exact solution families of the coupled two-dimensional cubic nonlinear
Schrödinger system in Section 3 (Case 5, Theorem 3.5) of Xiaoping Xu, `arXiv:0806.4929v1`, together
with smooth counterexamples to the printed sign-inverted exponent formulas.

## Main declarations

* `solvesCoupledNLSAt_thm35_double_isotropic`: coupled double-isotropic parabolic wave pair with
  distinct virtual focal times `0` and `ℓ₁`.
* `solvesCoupledNLSAt_thm35_semi_anisotropic`,
  `not_solvesCoupledNLSAt_thm35_semi_anisotropic_printed`: coupled isotropic-anisotropic parabolic
  wave pair with repaired `(ℓ₁ - ℓ₂)⁻¹` exponents and smooth counterexample to printed
  `(ℓ₂ - ℓ₁)⁻¹`.
* `solvesCoupledNLSAt_thm35_anisotropic`, `not_solvesCoupledNLSAt_thm35_anisotropic_printed`:
  coupled fully anisotropic parabolic wave pair with repaired `(ℓ₁ - ℓ₂)⁻¹` exponents (retaining
  `ℓ⁻¹` on the `(t, t - ℓ)` factors) and smooth counterexample to printed `(ℓ₂ - ℓ₁)⁻¹`.

## Source correspondence

* `main.tex` (`arXiv:0806.4929v1`): Section 3, Case 5 & Theorem 3.5
  eqs. `(3.62)`–`(3.73)` (lines 717–775).

## Formalization notes

* `main.tex` lines 755–774, eqs. `(3.70)`–`(3.73)` (from `(3.65)`–`(3.66)`): the exponents of
  `t - \ell_1` and `t - \ell_2` print `(\ell_2 - \ell_1)^{-1}` instead of `(\ell_1 - \ell_2)^{-1}`,
  giving the opposite sign of `(d/dt)((\ell_1 - \ell_2)^{-1} \ln((t - \ell_1)/(t - \ell_2))) =
  1 / ((t - \ell_1)(t - \ell_2))`. By contrast, the `t` and `t - \ell` exponents in
  `(3.72)`–`(3.73)` use `\frac{1}{\ell} \ln \frac{t - \ell}{t}`, whose derivative
  `+\frac{1}{t(t - \ell)}` already has the right sign. See
  `Papers/arxiv_0806_4929/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0806_4929

open Complex Filter
open scoped Topology

section PrivateHelpers

private lemma open_pos_sub {t s x y : ℝ} (ht : 0 < t - s) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, x, y), 0 < p.1 - s :=
  ((continuousAt_fst (p := (t, x, y))).sub continuousAt_const).eventually (isOpen_Ioi.mem_nhds ht)

private def isQuadProfile (A qₓ qᵧ : ℝ → ℝ) (t S : ℝ) : Prop :=
  ContDiffAt ℝ 2 A t ∧ ContDiffAt ℝ 2 qₓ t ∧ ContDiffAt ℝ 2 qᵧ t ∧
    deriv A t + (qₓ t + qᵧ t) / 2 * A t = 0 ∧
    deriv qₓ t + qₓ t ^ 2 = 0 ∧ deriv qᵧ t + qᵧ t ^ 2 = 0 ∧ A t ^ 2 = S

private def isPhaseTerm (β : ℝ → ℝ) (t D : ℝ) : Prop := ContDiffAt ℝ 2 β t ∧ HasDerivAt β D t

private lemma isPhaseTerm_add {β₁ β₂ : ℝ → ℝ} {t D₁ D₂ : ℝ}
    (h₁ : isPhaseTerm β₁ t D₁) (h₂ : isPhaseTerm β₂ t D₂) :
    isPhaseTerm (fun τ ↦ β₁ τ + β₂ τ) t (D₁ + D₂) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

private lemma coupled_quadProfile_solves {a₁ b₁ c₁ a₂ b₂ c₂ x₁ y₁ x₂ y₂ t x y S₁ S₂ D₁ D₂ : ℝ}
    {A₁ qx₁ qy₁ β₁ A₂ qx₂ qy₂ β₂ : ℝ → ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hp₁ : isQuadProfile A₁ qx₁ qy₁ t S₁) (hp₂ : isQuadProfile A₂ qx₂ qy₂ t S₂)
    (hβ₁ : isPhaseTerm β₁ t D₁) (hβ₂ : isPhaseTerm β₂ t D₂)
    (hD₁ : D₁ = a₁ * S₁ + b₁ * S₂) (hD₂ : D₂ = a₂ * S₁ + b₂ * S₂) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (polarWave (fun τ _ _ ↦ A₁ τ) (quadPhase c₁ x₁ y₁ qx₁ qy₁ β₁))
      (polarWave (fun τ _ _ ↦ A₂ τ) (quadPhase c₂ x₂ y₂ qx₂ qy₂ β₂)) t x y := by
  obtain ⟨hA₁, hqx₁, hqy₁, htr₁, hrx₁, hry₁, hsq₁⟩ := hp₁
  obtain ⟨hA₂, hqx₂, hqy₂, htr₂, hrx₂, hry₂, hsq₂⟩ := hp₂
  obtain ⟨hξ, hφ, htr₁', hd₁⟩ := quadPolar_stats (x₀ := x₁) (y₀ := y₁) hc₁ hA₁ hqx₁ hqy₁ hβ₁.1
  obtain ⟨hη, hμ, htr₂', hd₂⟩ := quadPolar_stats (x₀ := x₂) (y₀ := y₂) hc₂ hA₂ hqx₂ hqy₂ hβ₂.1
  rw [solvesCoupledNLSAt_polarWave_iff hξ hφ hη hμ, polarDispersionCoupled2_eq]
  exact ⟨htr₁'.trans htr₁, by rw [hd₁, hrx₁, hry₁, hβ₁.2.deriv, hsq₁, hsq₂, hD₁]; ring,
    htr₂'.trans htr₂, by rw [hd₂, hrx₂, hry₂, hβ₂.2.deriv, hsq₁, hsq₂, hD₂]; ring⟩

private lemma profile_iso {t s : ℝ} (ht : t ≠ s) (k : ℝ) :
    isQuadProfile (fun τ ↦ k * (τ - s)⁻¹) (fun τ ↦ (τ - s)⁻¹) (fun τ ↦ (τ - s)⁻¹) t
      (k ^ 2 / (t - s) ^ 2) := by
  have hne : t - s ≠ 0 := sub_ne_zero.mpr ht
  have hcd : ContDiffAt ℝ 2 (fun τ ↦ (τ - s)⁻¹) t := (contDiffAt_id.sub contDiffAt_const).inv hne
  have hd := (hasDerivAt_inv_sub ht).deriv
  refine ⟨contDiffAt_const.mul hcd, hcd, hcd, ?_, by rw [hd]; ring, by rw [hd]; ring,
    by rw [mul_pow, inv_pow, div_eq_mul_inv]⟩
  rw [((hasDerivAt_inv_sub ht).const_mul k).deriv]; field_simp [hne]; ring

private lemma profile_aniso {t s₁ s₂ : ℝ} (ht₁ : 0 < t - s₁) (ht₂ : 0 < t - s₂) (k : ℝ) :
    isQuadProfile (fun τ ↦ k * (Real.sqrt (τ - s₁))⁻¹ * (Real.sqrt (τ - s₂))⁻¹)
      (fun τ ↦ (τ - s₁)⁻¹) (fun τ ↦ (τ - s₂)⁻¹) t (k ^ 2 / ((t - s₁) * (t - s₂))) := by
  have hrt₁ : Real.sqrt (t - s₁) ≠ 0 := (Real.sqrt_pos.mpr ht₁).ne'
  have hrt₂ : Real.sqrt (t - s₂) ≠ 0 := (Real.sqrt_pos.mpr ht₂).ne'
  have hd := (((hasDerivAt_inv_sqrt_sub ht₁).const_mul k).mul (hasDerivAt_inv_sqrt_sub ht₂)).deriv
  refine ⟨(contDiffAt_const.mul (((contDiffAt_id.sub contDiffAt_const).sqrt ht₁.ne').inv hrt₁)).mul
      (((contDiffAt_id.sub contDiffAt_const).sqrt ht₂.ne').inv hrt₂),
    (contDiffAt_id.sub contDiffAt_const).inv ht₁.ne',
    (contDiffAt_id.sub contDiffAt_const).inv ht₂.ne', ?_,
    by rw [(hasDerivAt_inv_sub (sub_ne_zero.mp ht₁.ne')).deriv]; ring,
    by rw [(hasDerivAt_inv_sub (sub_ne_zero.mp ht₂.ne')).deriv]; ring,
    by rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt ht₁.le, Real.sq_sqrt ht₂.le];
       field_simp [ht₁.ne', ht₂.ne']⟩
  rw [show (fun τ ↦ k * (Real.sqrt (τ - s₁))⁻¹ * (Real.sqrt (τ - s₂))⁻¹) =
    ((fun τ ↦ k * (Real.sqrt (τ - s₁))⁻¹) * fun τ ↦ (Real.sqrt (τ - s₂))⁻¹) from rfl, hd]
  dsimp only [Pi.mul_apply]; field_simp [ht₁.ne', ht₂.ne', hrt₁, hrt₂]; ring

private lemma phase_inv {t s : ℝ} (ht : t ≠ s) (α : ℝ) :
    isPhaseTerm (fun τ ↦ -α / (τ - s)) t (α / (t - s) ^ 2) := by
  have hne : t - s ≠ 0 := sub_ne_zero.mpr ht
  refine ⟨contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) hne, ?_⟩
  rw [show (fun τ : ℝ ↦ -α / (τ - s)) = fun τ ↦ -α * (τ - s)⁻¹ by ext τ; ring]
  exact (((hasDerivAt_inv_sub ht).const_mul (-α)).congr_deriv (by field_simp [hne]))

private lemma phase_ratio {t s₁ s₂ : ℝ} (hs : s₁ ≠ s₂) (ht₁ : 0 < t - s₁) (ht₂ : 0 < t - s₂)
    (α : ℝ) : isPhaseTerm (fun τ ↦ α * (s₁ - s₂)⁻¹ * (Real.log (τ - s₁) - Real.log (τ - s₂))) t
      (α / ((t - s₁) * (t - s₂))) :=
  ⟨contDiffAt_const.mul (((contDiffAt_id.sub contDiffAt_const).log ht₁.ne').sub
      ((contDiffAt_id.sub contDiffAt_const).log ht₂.ne')),
    ((((((hasDerivAt_id t).sub_const s₁).log ht₁.ne').sub
      (((hasDerivAt_id t).sub_const s₂).log ht₂.ne')).const_mul (α * (s₁ - s₂)⁻¹)).congr_deriv
      (by have h := sub_ne_zero.mpr hs; simp; field_simp [h, ht₁.ne', ht₂.ne']; ring))⟩

private lemma cpow_ne_zero_of_ne {z : ℂ} (hz : z ≠ 0) (w : ℂ) : z ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _

private lemma not_both_b1_signs {a₁ c₁ a₂ b₂ b₂' c₂ t x y : ℝ} {ψ φ : ℝ → ℝ → ℝ → ℂ}
    (hpos : SolvesCoupledNLSAt a₁ 1 c₁ a₂ b₂ c₂ ψ φ t x y)
    (hneg : SolvesCoupledNLSAt a₁ (-1) c₁ a₂ b₂' c₂ ψ φ t x y)
    (hψ : ψ t x y ≠ 0) (hφ : φ t x y ≠ 0) : False := by
  have hr₁ := ((solvesCoupledNLSAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hpos).2.2.1
  have hr₂ := ((solvesCoupledNLSAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hneg).2.2.1
  rw [coupledResidual1_def] at hr₁ hr₂
  have hdiff : (2 : ℂ) * (‖φ t x y‖ : ℂ) ^ 2 * ψ t x y = 0 := by
    have hsub := sub_eq_zero.mpr (hr₁.trans hr₂.symm)
    push_cast at hsub; linear_combination hsub
  have hφn : (‖φ t x y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφ)
  exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hφn)) hψ hdiff

end PrivateHelpers

section DoubleParabolicAndAnisotropicSolutions

/-- Coupled double-isotropic parabolic quadratic-phase wave pair solving the coupled two-dimensional
cubic nonlinear Schrödinger system for `c₁ ≠ 0`, `c₂ ≠ 0`, `t ≠ 0`, and `t ≠ ℓ₁`. -/
theorem solvesCoupledNLSAt_thm35_double_isotropic {a₁ b₁ c₁ a₂ b₂ c₂ ℓ₁ d₁ d₂ k₁ k₂ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (ht : t ≠ 0) (ht₁ : t ≠ ℓ₁) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ (k₁ : ℂ) / (t : ℂ) *
        Complex.exp (((x : ℂ) ^ 2 + (y : ℂ) ^ 2 -
          4 * (c₁ : ℂ) * (a₁ : ℂ) * (k₁ : ℂ) ^ 2) * I / (4 * (c₁ : ℂ) * (t : ℂ)) -
          (b₁ : ℂ) * (k₂ : ℂ) ^ 2 * I / ((t : ℂ) - (ℓ₁ : ℂ))))
      (fun t x y ↦ (k₂ : ℂ) / ((t : ℂ) - (ℓ₁ : ℂ)) *
        Complex.exp ((((x : ℂ) - (d₁ : ℂ)) ^ 2 + ((y : ℂ) - (d₂ : ℂ)) ^ 2 -
          4 * (c₂ : ℂ) * (b₂ : ℂ) * (k₂ : ℂ) ^ 2) * I /
          (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ₁ : ℂ))) -
          (a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I / (t : ℂ))) t x y := by
  have hopen : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, x, y), p.1 ≠ 0 ∧ p.1 ≠ ℓ₁ :=
    ((continuousAt_fst (p := (t, x, y))).eventually_ne ht).and
      ((continuousAt_fst (p := (t, x, y))).eventually_ne ht₁)
  refine (solvesCoupledNLSAt_congr_nhds ?_ ?_).mpr
    (coupled_quadProfile_solves (x₁ := 0) (y₁ := 0) (x₂ := d₁) (y₂ := d₂) hc₁ hc₂
      (profile_iso (s := 0) ht k₁) (profile_iso ht₁ k₂)
      (isPhaseTerm_add (phase_inv (s := 0) ht (a₁ * k₁ ^ 2)) (phase_inv ht₁ (b₁ * k₂ ^ 2)))
      (isPhaseTerm_add (phase_inv (s := 0) ht (a₂ * k₁ ^ 2)) (phase_inv ht₁ (b₂ * k₂ ^ 2)))
      (by simp only [sub_zero]; ring) (by simp only [sub_zero]; ring))
  · filter_upwards [hopen] with ⟨τ, u, v⟩ ⟨hτ, hτ₁⟩
    have hc₁C : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    have hτ₁C : (τ : ℂ) - (ℓ₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hτ₁)
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; field_simp [hc₁C, hτC, hτ₁C]; ring
  · filter_upwards [hopen] with ⟨τ, u, v⟩ ⟨hτ, hτ₁⟩
    have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    have hτ₁C : (τ : ℂ) - (ℓ₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hτ₁)
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero]
    congr 1
    · push_cast; field_simp [hτ₁C]
    · congr 1; push_cast; field_simp [hc₂C, hτC, hτ₁C]; ring

/-- Coupled semi-anisotropic parabolic quadratic-phase wave pair with repaired `(ℓ₁ - ℓ₂)⁻¹`
exponents solving the coupled two-dimensional cubic nonlinear Schrödinger system for `c₁ ≠ 0`,
`c₂ ≠ 0`, `ℓ₁ ≠ ℓ₂`, `t ≠ 0`, `0 < t - ℓ₁`, and `0 < t - ℓ₂`. -/
theorem solvesCoupledNLSAt_thm35_semi_anisotropic {a₁ b₁ c₁ a₂ b₂ c₂ ℓ₁ ℓ₂ d₁ d₂ k₁ k₂ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hℓ₁₂ : ℓ₁ ≠ ℓ₂) (ht : t ≠ 0) (ht₁ : 0 < t - ℓ₁)
    (ht₂ : 0 < t - ℓ₂) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ (k₁ : ℂ) *
        ((t : ℂ) - (ℓ₁ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I) *
        ((t : ℂ) - (ℓ₂ : ℂ)) ^ (-(b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I) /
        (t : ℂ) *
        Complex.exp (((x : ℂ) ^ 2 + (y : ℂ) ^ 2 -
          4 * (c₁ : ℂ) * (a₁ : ℂ) * (k₁ : ℂ) ^ 2) * I / (4 * (c₁ : ℂ) * (t : ℂ))))
      (fun t x y ↦ (k₂ : ℂ) *
        ((t : ℂ) - (ℓ₁ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I - 1 / 2) *
        ((t : ℂ) - (ℓ₂ : ℂ)) ^ (-(b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I - 1 / 2) *
        Complex.exp (((x : ℂ) - (d₁ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ₁ : ℂ))) +
          ((y : ℂ) - (d₂ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ₂ : ℂ))) -
          (a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I / (t : ℂ))) t x y := by
  have hopen := ((continuousAt_fst (p := (t, x, y))).eventually_ne ht).and
    ((open_pos_sub ht₁).and (open_pos_sub ht₂))
  refine (solvesCoupledNLSAt_congr_nhds ?_ ?_).mpr
    (coupled_quadProfile_solves (x₁ := 0) (y₁ := 0) (x₂ := d₁) (y₂ := d₂) hc₁ hc₂
      (profile_iso (s := 0) ht k₁) (profile_aniso ht₁ ht₂ k₂)
      (isPhaseTerm_add (phase_inv (s := 0) ht (a₁ * k₁ ^ 2))
        (phase_ratio hℓ₁₂ ht₁ ht₂ (b₁ * k₂ ^ 2)))
      (isPhaseTerm_add (phase_inv (s := 0) ht (a₂ * k₁ ^ 2))
        (phase_ratio hℓ₁₂ ht₁ ht₂ (b₂ * k₂ ^ 2)))
      (by simp only [sub_zero]; ring) (by simp only [sub_zero]; ring))
  · filter_upwards [hopen] with ⟨τ, u, v⟩ ⟨hτ, hτ₁, hτ₂⟩
    have hc₁C : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    have hrat := cpow_ratio_mul_I hτ₁ hτ₂ (b₁ * k₂ ^ 2 * (ℓ₁ - ℓ₂)⁻¹); push_cast at hrat
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero]
    rw [mul_assoc (k₁ : ℂ),
      show -(b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I =
        -((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹) * I by ring, hrat]
    symm; rw [show (((τ⁻¹ * u ^ 2 / (4 * c₁) + τ⁻¹ * v ^ 2 / (4 * c₁) +
        (-(a₁ * k₁ ^ 2) / τ + b₁ * k₂ ^ 2 * (ℓ₁ - ℓ₂)⁻¹ *
          (Real.log (τ - ℓ₁) - Real.log (τ - ℓ₂))) : ℝ) : ℂ) * I) =
      (((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ *
        ((Real.log (τ - ℓ₁) : ℂ) - (Real.log (τ - ℓ₂) : ℂ))) * I) +
        (((u : ℂ) ^ 2 + (v : ℂ) ^ 2 - 4 * (c₁ : ℂ) * (a₁ : ℂ) * (k₁ : ℂ) ^ 2) * I /
          (4 * (c₁ : ℂ) * (τ : ℂ))) by push_cast; field_simp [hc₁C, hτC]; ring,
      Complex.exp_add]; push_cast; field_simp [hτC]
  · filter_upwards [hopen] with ⟨τ, u, v⟩ ⟨hτ, hτ₁, hτ₂⟩
    have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    have h1C : (τ : ℂ) - (ℓ₁ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr (sub_ne_zero.mp hτ₁.ne'))
    have h2C : (τ : ℂ) - (ℓ₂ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr (sub_ne_zero.mp hτ₂.ne'))
    have hrat := cpow_ratio_sub_half hτ₁ hτ₂ (b₂ * k₂ ^ 2 * (ℓ₁ - ℓ₂)⁻¹); push_cast at hrat
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero]
    rw [mul_assoc (k₂ : ℂ),
      show -(b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I =
        -((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹) * I by ring, hrat]
    symm; rw [show ((((τ - ℓ₁)⁻¹ * (u - d₁) ^ 2 / (4 * c₂) +
        (τ - ℓ₂)⁻¹ * (v - d₂) ^ 2 / (4 * c₂) + (-(a₂ * k₁ ^ 2) / τ +
          b₂ * k₂ ^ 2 * (ℓ₁ - ℓ₂)⁻¹ * (Real.log (τ - ℓ₁) - Real.log (τ - ℓ₂))) : ℝ) : ℂ) * I) =
      (((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ *
        ((Real.log (τ - ℓ₁) : ℂ) - (Real.log (τ - ℓ₂) : ℂ))) * I) +
        ((((u : ℂ) - (d₁ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((τ : ℂ) - (ℓ₁ : ℂ))) +
          ((v : ℂ) - (d₂ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((τ : ℂ) - (ℓ₂ : ℂ))) -
          (a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I / (τ : ℂ))) by
        push_cast; field_simp [hc₂C, hτC, h1C, h2C]; ring,
      Complex.exp_add]; push_cast; ring

/-- Smooth counterexample refuting the printed `(ℓ₂ - ℓ₁)⁻¹` exponent in the coupled
semi-anisotropic parabolic wave pair at `(a₁, b₁, c₁, a₂, b₂, c₂) = (1, 1, 1, 1, 1, 1)`,
`ℓ₁ = 1`, `ℓ₂ = 2`, `d₁ = d₂ = 0`, `k₁ = k₂ = 1`, and `(t, x, y) = (3, 0, 0)`. -/
theorem not_solvesCoupledNLSAt_thm35_semi_anisotropic_printed :
    let a₁ : ℝ := 1; let b₁ : ℝ := 1; let c₁ : ℝ := 1; let a₂ : ℝ := 1; let b₂ : ℝ := 1
    let c₂ : ℝ := 1; let ℓ₁ : ℝ := 1; let ℓ₂ : ℝ := 2; let d₁ : ℝ := 0; let d₂ : ℝ := 0
    let k₁ : ℝ := 1; let k₂ : ℝ := 1
    c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ ℓ₁ ≠ ℓ₂ ∧ (3 : ℝ) ≠ 0 ∧ 0 < 3 - ℓ₁ ∧ 0 < 3 - ℓ₂ ∧
      ¬ SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
        (fun t x y ↦ (k₁ : ℂ) *
          ((t : ℂ) - (ℓ₁ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (ℓ₁ : ℂ))⁻¹ * I) *
          ((t : ℂ) - (ℓ₂ : ℂ)) ^ (-(b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (ℓ₁ : ℂ))⁻¹ * I) /
          (t : ℂ) *
          Complex.exp (((x : ℂ) ^ 2 + (y : ℂ) ^ 2 -
            4 * (c₁ : ℂ) * (a₁ : ℂ) * (k₁ : ℂ) ^ 2) * I / (4 * (c₁ : ℂ) * (t : ℂ))))
        (fun t x y ↦ (k₂ : ℂ) *
          ((t : ℂ) - (ℓ₁ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (ℓ₁ : ℂ))⁻¹ * I - 1 / 2) *
          ((t : ℂ) - (ℓ₂ : ℂ)) ^ (-(b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (ℓ₁ : ℂ))⁻¹ * I - 1 / 2) *
          Complex.exp (((x : ℂ) - (d₁ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ₁ : ℂ))) +
            ((y : ℂ) - (d₂ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ₂ : ℂ))) -
            (a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I / (t : ℂ))) 3 0 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun hsol ↦ ?_⟩
  have hneg := solvesCoupledNLSAt_thm35_semi_anisotropic (a₁ := 1) (b₁ := -1) (c₁ := 1)
    (a₂ := 1) (b₂ := -1) (c₂ := 1) (ℓ₁ := 1) (ℓ₂ := 2) (d₁ := 0) (d₂ := 0) (k₁ := 1) (k₂ := 1)
    (t := 3) (x := 0) (y := 0) one_ne_zero one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h1 : (((-1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (((1 : ℝ) : ℂ) - ((2 : ℝ) : ℂ))⁻¹) =
      (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (((2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ))⁻¹) := by norm_num
  have h2 : -((-1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (((1 : ℝ) : ℂ) - ((2 : ℝ) : ℂ))⁻¹ =
      -((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (((2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ))⁻¹ := by norm_num
  simp only [h1, h2] at hneg
  exact not_both_b1_signs hsol hneg
    (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (cpow_ne_zero_of_ne (by norm_num) _)) (cpow_ne_zero_of_ne (by norm_num) _)) (by norm_num))
      (Complex.exp_ne_zero _))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (cpow_ne_zero_of_ne (by norm_num) _))
      (cpow_ne_zero_of_ne (by norm_num) _)) (Complex.exp_ne_zero _))

/-- Coupled fully anisotropic parabolic quadratic-phase wave pair with repaired `(ℓ₁ - ℓ₂)⁻¹`
exponents and exact `ℓ⁻¹` exponents solving the coupled two-dimensional cubic nonlinear Schrödinger
system for `c₁ ≠ 0`, `c₂ ≠ 0`, `ℓ ≠ 0`, `ℓ₁ ≠ ℓ₂`, `0 < t`, `0 < t - ℓ`, `0 < t - ℓ₁`, and
`0 < t - ℓ₂`. -/
theorem solvesCoupledNLSAt_thm35_anisotropic {a₁ b₁ c₁ a₂ b₂ c₂ ℓ ℓ₁ ℓ₂ d₁ d₂ k₁ k₂ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hℓ : ℓ ≠ 0) (hℓ₁₂ : ℓ₁ ≠ ℓ₂) (ht : 0 < t)
    (htℓ : 0 < t - ℓ) (ht₁ : 0 < t - ℓ₁) (ht₂ : 0 < t - ℓ₂) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x y ↦ (k₁ : ℂ) *
        (t : ℂ) ^ (-(a₁ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I - 1 / 2) *
        ((t : ℂ) - (ℓ : ℂ)) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I - 1 / 2) *
        ((t : ℂ) - (ℓ₁ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I) *
        ((t : ℂ) - (ℓ₂ : ℂ)) ^ (-(b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I) *
        Complex.exp ((x : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (t : ℂ)) +
          (y : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * ((t : ℂ) - (ℓ : ℂ)))))
      (fun t x y ↦ (k₂ : ℂ) *
        (t : ℂ) ^ (-(a₂ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I) *
        ((t : ℂ) - (ℓ : ℂ)) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I) *
        ((t : ℂ) - (ℓ₁ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I - 1 / 2) *
        ((t : ℂ) - (ℓ₂ : ℂ)) ^ (-(b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I - 1 / 2) *
        Complex.exp (((x : ℂ) - (d₁ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ₁ : ℂ))) +
          ((y : ℂ) - (d₂ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ₂ : ℂ))))) t x y := by
  have ht0 : 0 < t - 0 := by simpa using ht
  have h0ℓ : (0 : ℝ) ≠ ℓ := hℓ.symm
  have hopen := (open_pos_sub (x := x) (y := y) ht0).and
    ((open_pos_sub htℓ).and ((open_pos_sub ht₁).and (open_pos_sub ht₂)))
  refine (solvesCoupledNLSAt_congr_nhds ?_ ?_).mpr
    (coupled_quadProfile_solves (x₁ := 0) (y₁ := 0) (x₂ := d₁) (y₂ := d₂) hc₁ hc₂
      (profile_aniso ht0 htℓ k₁) (profile_aniso ht₁ ht₂ k₂)
      (isPhaseTerm_add (phase_ratio h0ℓ ht0 htℓ (a₁ * k₁ ^ 2))
        (phase_ratio hℓ₁₂ ht₁ ht₂ (b₁ * k₂ ^ 2)))
      (isPhaseTerm_add (phase_ratio h0ℓ ht0 htℓ (a₂ * k₁ ^ 2))
        (phase_ratio hℓ₁₂ ht₁ ht₂ (b₂ * k₂ ^ 2)))
      (by simp only [sub_zero]; ring) (by simp only [sub_zero]; ring))
  · filter_upwards [hopen] with ⟨τ, u, v⟩ ⟨hτ0, hτℓ, hτ₁, hτ₂⟩
    have hc₁C : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hτ0.ne')
    have hℓC : (τ : ℂ) - (ℓ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr (sub_ne_zero.mp hτℓ.ne'))
    have hra := cpow_ratio_sub_half hτ0 hτℓ (-a₁ * k₁ ^ 2 * ℓ⁻¹); push_cast at hra
    have hrb := cpow_ratio_mul_I hτ₁ hτ₂ (b₁ * k₂ ^ 2 * (ℓ₁ - ℓ₂)⁻¹); push_cast at hrb
    simp only [sub_zero] at hra
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero, zero_sub]
    rw [show (k₁ : ℂ) * (τ : ℂ) ^ (-(a₁ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I - 1 / 2) *
          ((τ : ℂ) - (ℓ : ℂ)) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I - 1 / 2) *
          ((τ : ℂ) - (ℓ₁ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I) *
          ((τ : ℂ) - (ℓ₂ : ℂ)) ^ (-(b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I) =
        (k₁ : ℂ) * ((τ : ℂ) ^ (-(a₁ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I - 1 / 2) *
          ((τ : ℂ) - (ℓ : ℂ)) ^ (-(-(a₁ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹) * I - 1 / 2)) *
          (((τ : ℂ) - (ℓ₁ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I) *
          ((τ : ℂ) - (ℓ₂ : ℂ)) ^ (-((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹) * I)) by
          ring_nf, hra, hrb]
    symm; rw [show (((τ⁻¹ * u ^ 2 / (4 * c₁) + (τ - ℓ)⁻¹ * v ^ 2 / (4 * c₁) +
        (a₁ * k₁ ^ 2 * (-ℓ)⁻¹ * (Real.log τ - Real.log (τ - ℓ)) +
          b₁ * k₂ ^ 2 * (ℓ₁ - ℓ₂)⁻¹ * (Real.log (τ - ℓ₁) - Real.log (τ - ℓ₂))) : ℝ) : ℂ) * I) =
      ((-(a₁ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ *
        ((Real.log τ : ℂ) - (Real.log (τ - ℓ) : ℂ))) * I) +
        (((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ *
          ((Real.log (τ - ℓ₁) : ℂ) - (Real.log (τ - ℓ₂) : ℂ))) * I) +
        ((u : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (τ : ℂ)) +
          (v : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * ((τ : ℂ) - (ℓ : ℂ)))) by
        rw [inv_neg]; push_cast; field_simp [hc₁C, hτC, hℓC]; ring,
      Complex.exp_add, Complex.exp_add]; push_cast; ring
  · filter_upwards [hopen] with ⟨τ, u, v⟩ ⟨hτ0, hτℓ, hτ₁, hτ₂⟩
    have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
    have h1C : (τ : ℂ) - (ℓ₁ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr (sub_ne_zero.mp hτ₁.ne'))
    have h2C : (τ : ℂ) - (ℓ₂ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr (sub_ne_zero.mp hτ₂.ne'))
    have hra := cpow_ratio_mul_I hτ0 hτℓ (-a₂ * k₁ ^ 2 * ℓ⁻¹); push_cast at hra
    have hrb := cpow_ratio_sub_half hτ₁ hτ₂ (b₂ * k₂ ^ 2 * (ℓ₁ - ℓ₂)⁻¹); push_cast at hrb
    simp only [sub_zero] at hra
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero, zero_sub]
    rw [show (k₂ : ℂ) * (τ : ℂ) ^ (-(a₂ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I) *
          ((τ : ℂ) - (ℓ : ℂ)) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I) *
          ((τ : ℂ) - (ℓ₁ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I - 1 / 2) *
          ((τ : ℂ) - (ℓ₂ : ℂ)) ^ (-(b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I - 1 / 2) =
        (k₂ : ℂ) * ((τ : ℂ) ^ (-(a₂ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I) *
          ((τ : ℂ) - (ℓ : ℂ)) ^ (-(-(a₂ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹) * I)) *
          (((τ : ℂ) - (ℓ₁ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ * I - 1 / 2) *
          ((τ : ℂ) - (ℓ₂ : ℂ)) ^
            (-((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹) * I - 1 / 2)) by
          ring_nf, hra, hrb]
    symm; rw [show ((((τ - ℓ₁)⁻¹ * (u - d₁) ^ 2 / (4 * c₂) +
        (τ - ℓ₂)⁻¹ * (v - d₂) ^ 2 / (4 * c₂) +
        (a₂ * k₁ ^ 2 * (-ℓ)⁻¹ * (Real.log τ - Real.log (τ - ℓ)) +
          b₂ * k₂ ^ 2 * (ℓ₁ - ℓ₂)⁻¹ * (Real.log (τ - ℓ₁) - Real.log (τ - ℓ₂))) : ℝ) : ℂ) * I) =
      ((-(a₂ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ *
        ((Real.log τ : ℂ) - (Real.log (τ - ℓ) : ℂ))) * I) +
        (((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₁ : ℂ) - (ℓ₂ : ℂ))⁻¹ *
          ((Real.log (τ - ℓ₁) : ℂ) - (Real.log (τ - ℓ₂) : ℂ))) * I) +
        (((u : ℂ) - (d₁ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((τ : ℂ) - (ℓ₁ : ℂ))) +
          ((v : ℂ) - (d₂ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((τ : ℂ) - (ℓ₂ : ℂ)))) by
        rw [inv_neg]; push_cast; field_simp [hc₂C, h1C, h2C]; ring,
      Complex.exp_add, Complex.exp_add]; push_cast; ring

/-- Smooth counterexample refuting the printed `(ℓ₂ - ℓ₁)⁻¹` exponent in the coupled fully
anisotropic parabolic wave pair at `(a₁, b₁, c₁, a₂, b₂, c₂) = (1, 1, 1, 1, 1, 1)`, `ℓ = 1`,
`ℓ₁ = 1`, `ℓ₂ = 2`, `d₁ = d₂ = 0`, `k₁ = k₂ = 1`, and `(t, x, y) = (3, 0, 0)`. -/
theorem not_solvesCoupledNLSAt_thm35_anisotropic_printed :
    let a₁ : ℝ := 1; let b₁ : ℝ := 1; let c₁ : ℝ := 1; let a₂ : ℝ := 1; let b₂ : ℝ := 1
    let c₂ : ℝ := 1; let ℓ : ℝ := 1; let ℓ₁ : ℝ := 1; let ℓ₂ : ℝ := 2; let d₁ : ℝ := 0
    let d₂ : ℝ := 0; let k₁ : ℝ := 1; let k₂ : ℝ := 1
    c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ ℓ ≠ 0 ∧ ℓ₁ ≠ ℓ₂ ∧ 0 < (3 : ℝ) ∧ 0 < 3 - ℓ ∧ 0 < 3 - ℓ₁ ∧ 0 < 3 - ℓ₂ ∧
      ¬ SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
        (fun t x y ↦ (k₁ : ℂ) *
          (t : ℂ) ^ (-(a₁ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I - 1 / 2) *
          ((t : ℂ) - (ℓ : ℂ)) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I - 1 / 2) *
          ((t : ℂ) - (ℓ₁ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (ℓ₁ : ℂ))⁻¹ * I) *
          ((t : ℂ) - (ℓ₂ : ℂ)) ^ (-(b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (ℓ₁ : ℂ))⁻¹ * I) *
          Complex.exp ((x : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (t : ℂ)) +
            (y : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * ((t : ℂ) - (ℓ : ℂ)))))
        (fun t x y ↦ (k₂ : ℂ) *
          (t : ℂ) ^ (-(a₂ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I) *
          ((t : ℂ) - (ℓ : ℂ)) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * (ℓ : ℂ)⁻¹ * I) *
          ((t : ℂ) - (ℓ₁ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (ℓ₁ : ℂ))⁻¹ * I - 1 / 2) *
          ((t : ℂ) - (ℓ₂ : ℂ)) ^ (-(b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (ℓ₁ : ℂ))⁻¹ * I - 1 / 2) *
          Complex.exp (((x : ℂ) - (d₁ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ₁ : ℂ))) +
            ((y : ℂ) - (d₂ : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ₂ : ℂ))))) 3 0 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun hsol ↦ ?_⟩
  have hneg := solvesCoupledNLSAt_thm35_anisotropic (a₁ := 1) (b₁ := -1) (c₁ := 1)
    (a₂ := 1) (b₂ := -1) (c₂ := 1) (ℓ := 1) (ℓ₁ := 1) (ℓ₂ := 2) (d₁ := 0) (d₂ := 0)
    (k₁ := 1) (k₂ := 1) (t := 3) (x := 0) (y := 0) one_ne_zero one_ne_zero one_ne_zero
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (((-1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (((1 : ℝ) : ℂ) - ((2 : ℝ) : ℂ))⁻¹) =
      (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (((2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ))⁻¹) := by norm_num
  have h2 : -((-1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (((1 : ℝ) : ℂ) - ((2 : ℝ) : ℂ))⁻¹ =
      -((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (((2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ))⁻¹ := by norm_num
  simp only [h1, h2] at hneg
  exact not_both_b1_signs hsol hneg
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (cpow_ne_zero_of_ne (by norm_num) _)) (cpow_ne_zero_of_ne (by norm_num) _))
      (cpow_ne_zero_of_ne (by norm_num) _)) (cpow_ne_zero_of_ne (by norm_num) _))
      (Complex.exp_ne_zero _))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (cpow_ne_zero_of_ne (by norm_num) _)) (cpow_ne_zero_of_ne (by norm_num) _))
      (cpow_ne_zero_of_ne (by norm_num) _)) (cpow_ne_zero_of_ne (by norm_num) _))
      (Complex.exp_ne_zero _))

end DoubleParabolicAndAnisotropicSolutions

end Papers.arxiv_0806_4929
