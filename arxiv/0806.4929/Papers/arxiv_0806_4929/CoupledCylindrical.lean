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
public import Papers.arxiv_0806_4929.Reductions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cylindrical and Hybrid Parabolic Solutions of the Coupled Cubic NLS System

This module establishes the separable quadratic-phase polar reduction calculus and formalizes the
cylindrical and hybrid cylindrical-parabolic exact solutions of the coupled two-dimensional cubic
nonlinear Schrödinger system in Section 3 (Cases 3 and 4, Theorems 3.3 and 3.4) of Xiaoping Xu,
`arXiv:0806.4929v1`, with smooth counterexamples to the printed formulas. Case 5 solutions
(Theorem 3.5) are formalized in `Papers.arxiv_0806_4929.CoupledAnisotropic`.

## Main declarations

* `quadPhase`, `quadPolar_stats`, `hasDerivAt_inv_sub`, `hasDerivAt_inv_sqrt_sub`,
  `cpow_ratio_mul_I`, `cpow_ratio_sub_half`: separable quadratic-phase polar reduction and
  shifted positive-ray complex-power ratio identities.
* `solvesCoupledNLSAt_thm33_collinear`, `solvesCoupledNLSAt_thm33_orthogonal`,
  `not_solvesCoupledNLSAt_thm33_collinear_printed`,
  `not_solvesCoupledNLSAt_thm33_orthogonal_printed`: coupled cylindrical waves and counterexamples.
* `solvesCoupledNLSAt_thm34_anisotropic`, `not_solvesCoupledNLSAt_thm34_anisotropic_printed`,
  `solvesCoupledNLSAt_thm34_isotropic`: coupled cylindrical-parabolic waves and counterexample.

## Source correspondence

* `main.tex` (`arXiv:0806.4929v1`): Section 3, Case 3 & Theorem 3.3
  eqs. `(3.43)`–`(3.51)` (lines 633–670); Case 4 & Theorem 3.4 eqs. `(3.52)`–`(3.61)` (672–715).

## Formalization notes

1. `main.tex` lines 665–670, eqs. `(3.50)`–`(3.51)`: denominators print `2` instead of `4`.
2. `main.tex` lines 705–710, eqs. `(3.58)`–`(3.59)`: exponents print `(\ell_2 - d_1)^{-1}` instead
   of `(d_1 - d_2)^{-1}`, `\varphi` prints `b_1` instead of `b_2`, and `\varphi`'s `y^2` denominator
   prints `4 c_2 (t - d_1)` instead of `4 c_2 (t - d_2)`. See
   `Papers/arxiv_0806_4929/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0806_4929

open Complex Filter
open scoped Topology

section SeparableQuadraticPhaseEngine

/-- Separable quadratic spatial phase `qₓ(τ) (u - x₀)^2 / (4 c) + qᵧ(τ) (v - y₀)^2 / (4 c) + β(τ)`
with time-dependent directional curvatures `qₓ, qᵧ` and spatially uniform phase `β`. -/
noncomputable def quadPhase (c x₀ y₀ : ℝ) (qₓ qᵧ β : ℝ → ℝ) (τ u v : ℝ) : ℝ :=
  qₓ τ * (u - x₀) ^ 2 / (4 * c) + qᵧ τ * (v - y₀) ^ 2 / (4 * c) + β τ

/-- Definitional unfolding of `quadPhase`. -/
theorem quadPhase_def (c x₀ y₀ : ℝ) (qₓ qᵧ β : ℝ → ℝ) (τ u v : ℝ) :
    quadPhase c x₀ y₀ qₓ qᵧ β τ u v =
      qₓ τ * (u - x₀) ^ 2 / (4 * c) + qᵧ τ * (v - y₀) ^ 2 / (4 * c) + β τ := by rfl

/-- `C^2` regularity and explicit `polarTransport` and `polarDispersionCoupled` formulas for a
polar wave with spatially uniform amplitude `A(τ)` and separable quadratic phase `quadPhase`. -/
theorem quadPolar_stats {c x₀ y₀ t x y : ℝ} {A qₓ qᵧ β : ℝ → ℝ} (hc : c ≠ 0)
    (hA : ContDiffAt ℝ 2 A t) (hqx : ContDiffAt ℝ 2 qₓ t) (hqy : ContDiffAt ℝ 2 qᵧ t)
    (hβ : ContDiffAt ℝ 2 β t) :
    let ξ : ℝ → ℝ → ℝ → ℝ := fun τ _ _ ↦ A τ
    let θ : ℝ → ℝ → ℝ → ℝ := quadPhase c x₀ y₀ qₓ qᵧ β
    ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y) ∧ ContDiffAt ℝ 2 (uncurry3 θ) (t, x, y) ∧
      polarTransport c ξ θ t x y = deriv A t + (qₓ t + qᵧ t) / 2 * A t ∧
      ∀ a b : ℝ, ∀ η : ℝ → ℝ → ℝ → ℝ, polarDispersionCoupled a b c ξ θ η t x y =
        -A t * ((deriv qₓ t + qₓ t ^ 2) * (x - x₀) ^ 2 / (4 * c) +
          (deriv qᵧ t + qᵧ t ^ 2) * (y - y₀) ^ 2 / (4 * c) + deriv β t) +
          (a * A t ^ 2 + b * η t x y ^ 2) * A t := by
  intro ξ θ
  have hθ_x (u : ℝ) : partialX θ t u y = qₓ t * (u - x₀) / (2 * c) := by
    rw [partialX_def]; simp only [θ, quadPhase_def]
    exact (((((((hasDerivAt_id u).sub_const x₀).pow 2).const_mul (qₓ t)).div_const
      (4 * c)).add_const _).add_const _).congr_deriv (by simp; field_simp [hc]; ring) |>.deriv
  have hθ_y (v : ℝ) : partialY θ t x v = qᵧ t * (v - y₀) / (2 * c) := by
    rw [partialY_def]; simp only [θ, quadPhase_def]
    exact (((((((hasDerivAt_id v).sub_const y₀).pow 2).const_mul (qᵧ t)).div_const
      (4 * c)).const_add _).add_const _).congr_deriv (by simp; field_simp [hc]; ring) |>.deriv
  have hlin (q s z : ℝ) : deriv (fun w ↦ q * (w - s) / (2 * c)) z = q / (2 * c) :=
    (((((hasDerivAt_id z).sub_const s).const_mul q).div_const (2 * c)).congr_deriv (by ring)).deriv
  have hθ_lap : transverseLaplacian θ t x y = (qₓ t + qᵧ t) / (2 * c) := by
    rw [transverseLaplacian_def, partialXX_def, partialYY_def, funext hθ_x, funext hθ_y,
      hlin, hlin, add_div]
  have hθ_t : partialT θ t x y =
      deriv qₓ t * (x - x₀) ^ 2 / (4 * c) + deriv qᵧ t * (y - y₀) ^ 2 / (4 * c) + deriv β t := by
    rw [partialT_def]; simp only [θ, quadPhase_def]
    exact (((((hqx.differentiableAt (by norm_num)).hasDerivAt.mul_const _).div_const (4 * c)).add
      (((hqy.differentiableAt (by norm_num)).hasDerivAt.mul_const _).div_const (4 * c))).add
      (hβ.differentiableAt (by norm_num)).hasDerivAt).deriv
  refine ⟨hA.comp (t, x, y) contDiffAt_fst, ((((hqx.comp (t, x, y) contDiffAt_fst).mul
      ((contDiffAt_snd.fst.sub contDiffAt_const).pow 2)).div_const (4 * c)).add
    (((hqy.comp (t, x, y) contDiffAt_fst).mul
      ((contDiffAt_snd.snd.sub contDiffAt_const).pow 2)).div_const (4 * c))).add
    (hβ.comp (t, x, y) contDiffAt_fst), ?_, fun a b η ↦ ?_⟩
  · rw [polarTransport_def, partialT_def, hθ_lap,
      show partialX ξ t x y = 0 by simp [partialX_def, ξ],
      show partialY ξ t x y = 0 by simp [partialY_def, ξ]]; dsimp only [ξ]; field_simp [hc]; ring
  · rw [polarDispersionCoupled_def, hθ_t, hθ_x x, hθ_y y, show transverseLaplacian ξ t x y = 0 by
      simp [transverseLaplacian_def, partialXX_def, partialYY_def, partialX_def, partialY_def, ξ]]
    dsimp only [ξ]; field_simp [hc]; ring

/-- Derivative of `(τ - s)⁻¹` at any `t ≠ s`. -/
theorem hasDerivAt_inv_sub {t s : ℝ} (ht : t ≠ s) :
    HasDerivAt (fun τ : ℝ ↦ (τ - s)⁻¹) (-(t - s)⁻¹ ^ 2) t := by
  have hne : t - s ≠ 0 := sub_ne_zero.mpr ht
  exact (((hasDerivAt_id t).sub_const s).inv hne).congr_deriv
    (by dsimp only [id_eq]; field_simp [hne])

/-- Derivative of `(√(τ - s))⁻¹` on the positive ray `0 < t - s`. -/
theorem hasDerivAt_inv_sqrt_sub {t s : ℝ} (ht : 0 < t - s) :
    HasDerivAt (fun τ : ℝ ↦ (Real.sqrt (τ - s))⁻¹) (-(Real.sqrt (t - s))⁻¹ / (2 * (t - s))) t := by
  have hrt : Real.sqrt (t - s) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine ((((hasDerivAt_id t).sub_const s).sqrt ht.ne').inv hrt).congr_deriv ?_
  dsimp only [id_eq]; have hsq := Real.sq_sqrt ht.le; field_simp [hrt, ht.ne']; rw [hsq]

/-- Purely imaginary complex-power ratio identity on positive shifted rays `0 < τ - s₁` and
`0 < τ - s₂`. -/
theorem cpow_ratio_mul_I {τ s₁ s₂ : ℝ} (h₁ : 0 < τ - s₁) (h₂ : 0 < τ - s₂) (γ : ℝ) :
    ((τ : ℂ) - (s₁ : ℂ)) ^ ((γ : ℂ) * I) * ((τ : ℂ) - (s₂ : ℂ)) ^ (-(γ : ℂ) * I) =
      Complex.exp (((γ * (Real.log (τ - s₁) - Real.log (τ - s₂)) : ℝ) : ℂ) * I) := by
  rw [show (τ : ℂ) - (s₁ : ℂ) = ((τ - s₁ : ℝ) : ℂ) by push_cast; ring,
    show (τ : ℂ) - (s₂ : ℂ) = ((τ - s₂ : ℝ) : ℂ) by push_cast; ring,
    show -(γ : ℂ) * I = ((-γ : ℝ) : ℂ) * I by push_cast; ring,
    ofReal_cpow_mul_I h₁ γ, ofReal_cpow_mul_I h₂ (-γ), ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Half-integer-shifted complex-power ratio identity on positive shifted rays `0 < τ - s₁` and
`0 < τ - s₂`. -/
theorem cpow_ratio_sub_half {τ s₁ s₂ : ℝ} (h₁ : 0 < τ - s₁) (h₂ : 0 < τ - s₂) (γ : ℝ) :
    ((τ : ℂ) - (s₁ : ℂ)) ^ ((γ : ℂ) * I - 1 / 2) *
      ((τ : ℂ) - (s₂ : ℂ)) ^ (-(γ : ℂ) * I - 1 / 2) =
      (((Real.sqrt (τ - s₁))⁻¹ * (Real.sqrt (τ - s₂))⁻¹ : ℝ) : ℂ) *
        Complex.exp (((γ * (Real.log (τ - s₁) - Real.log (τ - s₂)) : ℝ) : ℂ) * I) := by
  rw [show (τ : ℂ) - (s₁ : ℂ) = ((τ - s₁ : ℝ) : ℂ) by push_cast; ring,
    show (τ : ℂ) - (s₂ : ℂ) = ((τ - s₂ : ℝ) : ℂ) by push_cast; ring,
    show -(γ : ℂ) * I = ((-γ : ℝ) : ℂ) * I by push_cast; ring,
    ofReal_cpow_mul_I_sub_half h₁ γ, ofReal_cpow_mul_I_sub_half h₂ (-γ), mul_mul_mul_comm,
    ← Complex.exp_add]
  congr 1; · (push_cast; ring)
  congr 1; push_cast; ring

private lemma open_pos_sub {t s x y : ℝ} (ht : 0 < t - s) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, x, y), 0 < p.1 - s :=
  (((continuousAt_fst (p := (t, x, y))).sub continuousAt_const).eventually (isOpen_Ioi.mem_nhds ht))

private lemma transport_eq_zero_of_residual {c R t x y : ℝ} {w : ℝ → ℝ → ℝ → ℂ}
    {ξ θ : ℝ → ℝ → ℝ → ℝ}
    (hres : I * partialT w t x y + (c : ℂ) * transverseLaplacian w t x y + (R : ℂ) * w t x y = 0)
    (hξ : ContDiffAt ℝ 2 (uncurry3 ξ) (t, x, y)) (hθ : ContDiffAt ℝ 2 (uncurry3 θ) (t, x, y))
    (heq : uncurry3 w =ᶠ[𝓝 (t, x, y)] uncurry3 (polarWave ξ θ)) :
    polarTransport c ξ θ t x y = 0 := by
  have hpt : w t x y = polarWave ξ θ t x y := heq.eq_of_nhds
  rw [partialT_congr_nhds heq, transverseLaplacian_congr_nhds heq, hpt] at hres
  have hres' : coupledResidual1 0 R c (polarWave ξ θ)
      (polarWave (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0)) t x y = 0 := by
    rw [coupledResidual1_def, norm_polarWave_sq]; simp [hres]
  rw [coupledResidual1_polarWave hξ hθ, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _),
    Complex.ext_iff] at hres'; simpa using hres'.2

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

private lemma profile_cylX {t s : ℝ} (ht : 0 < t - s) (k : ℝ) :
    isQuadProfile (fun τ ↦ k * (Real.sqrt (τ - s))⁻¹) (fun τ ↦ (τ - s)⁻¹) (fun _ ↦ 0) t
      (k ^ 2 / (t - s)) := by
  have hrt : Real.sqrt (t - s) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  refine ⟨contDiffAt_const.mul (((contDiffAt_id.sub contDiffAt_const).sqrt ht.ne').inv hrt),
    (contDiffAt_id.sub contDiffAt_const).inv ht.ne', contDiffAt_const, ?_,
    by rw [(hasDerivAt_inv_sub (sub_ne_zero.mp ht.ne')).deriv]; ring, by simp,
    by rw [mul_pow, inv_pow, Real.sq_sqrt ht.le, div_eq_mul_inv]⟩
  rw [((hasDerivAt_inv_sqrt_sub ht).const_mul k).deriv]; field_simp [ht.ne', hrt]; ring

private lemma profile_cylY {t s : ℝ} (ht : 0 < t - s) (k : ℝ) :
    isQuadProfile (fun τ ↦ k * (Real.sqrt (τ - s))⁻¹) (fun _ ↦ 0) (fun τ ↦ (τ - s)⁻¹) t
      (k ^ 2 / (t - s)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := profile_cylX ht k
  exact ⟨h1, h3, h2, by simpa [add_comm] using h4, h6, h5, h7⟩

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

private lemma phase_log {t s : ℝ} (ht : 0 < t - s) (α : ℝ) :
    isPhaseTerm (fun τ ↦ α * Real.log (τ - s)) t (α / (t - s)) :=
  ⟨contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).log ht.ne'),
    ((((hasDerivAt_id t).sub_const s).log ht.ne').const_mul α).congr_deriv (by simp; ring)⟩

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

end SeparableQuadraticPhaseEngine

section CylindricalSolutions

private lemma cpow_cyl_phi {a₂ b₂ c₂ ℓ k₁ k₂ τ w : ℝ} (hτ : 0 < τ) (hτℓ : 0 < τ - ℓ) :
    (k₂ : ℂ) * (τ : ℂ) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I) *
        ((τ : ℂ) - (ℓ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * I - 1 / 2) *
        Complex.exp ((w : ℂ) ^ 2 * I / (4 * (c₂ : ℂ) * ((τ : ℂ) - (ℓ : ℂ)))) =
      ((k₂ * (Real.sqrt (τ - ℓ))⁻¹ : ℝ) : ℂ) * Complex.exp ((((τ - ℓ)⁻¹ * w ^ 2 / (4 * c₂) +
        (a₂ * k₁ ^ 2 * Real.log τ + b₂ * k₂ ^ 2 * Real.log (τ - ℓ)) : ℝ) : ℂ) * I) := by
  rw [show (a₂ : ℂ) * (k₁ : ℂ) ^ 2 = ((a₂ * k₁ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (b₂ : ℂ) * (k₂ : ℂ) ^ 2 = ((b₂ * k₂ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (τ : ℂ) - (ℓ : ℂ) = ((τ - ℓ : ℝ) : ℂ) by push_cast; ring,
    ofReal_cpow_mul_I hτ _, ofReal_cpow_mul_I_sub_half hτℓ _]
  symm; rw [show ((((τ - ℓ)⁻¹ * w ^ 2 / (4 * c₂) + (a₂ * k₁ ^ 2 * Real.log τ +
      b₂ * k₂ ^ 2 * Real.log (τ - ℓ)) : ℝ) : ℂ) * I) =
    ((a₂ * k₁ ^ 2 * Real.log τ : ℝ) : ℂ) * I + ((b₂ * k₂ ^ 2 * Real.log (τ - ℓ) : ℝ) : ℂ) * I +
      (w : ℂ) ^ 2 * I / (4 * (c₂ : ℂ) * ((τ - ℓ : ℝ) : ℂ)) by
      push_cast; simp only [div_eq_mul_inv, mul_inv]; ring,
    Complex.exp_add, Complex.exp_add]; push_cast; ring

private lemma cyl_psi_nhds {a₁ b₁ c₁ ℓ k₁ k₂ t x y : ℝ} (ht : 0 < t) (htℓ : 0 < t - ℓ) :
    uncurry3 (fun t x _ ↦ (k₁ : ℂ) * (t : ℂ) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * I - 1 / 2) *
      ((t : ℂ) - (ℓ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * I) *
      Complex.exp ((x : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (t : ℂ)))) =ᶠ[𝓝 (t, x, y)]
    uncurry3 (polarWave (fun τ _ _ ↦ k₁ * (Real.sqrt (τ - 0))⁻¹)
      (quadPhase c₁ 0 0 (fun τ ↦ (τ - 0)⁻¹) (fun _ ↦ 0)
        (fun τ ↦ a₁ * k₁ ^ 2 * Real.log (τ - 0) + b₁ * k₂ ^ 2 * Real.log (τ - ℓ)))) := by
  filter_upwards [(open_pos_sub (s := 0) (by simpa using ht)).and (open_pos_sub htℓ)]
    with ⟨τ, u, _⟩ ⟨hτ0, hτℓ⟩
  simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero, zero_mul, zero_div, add_zero]
  rw [mul_right_comm ((k₁ : ℂ)) _ (((τ : ℂ) - (ℓ : ℂ)) ^ _),
    show (τ : ℂ) = (((τ - ℓ) : ℝ) : ℂ) - ((-ℓ : ℝ) : ℂ) by push_cast; ring]
  simpa [sub_neg_eq_add, add_comm] using
    cpow_cyl_phi (a₂ := b₁) (b₂ := a₁) (c₂ := c₁) (ℓ := -ℓ) (k₁ := k₂) (k₂ := k₁)
      (τ := τ - ℓ) (w := u) hτℓ (by linarith)

/-- Collinear coupled cylindrical quadratic-phase wave pair with repaired denominators `4 c₁ t` and
`4 c₂ (t - ℓ)` solving the coupled two-dimensional cubic nonlinear Schrödinger system for `c₁ ≠ 0`,
`c₂ ≠ 0`, `0 < t`, and `0 < t - ℓ`. -/
theorem solvesCoupledNLSAt_thm33_collinear {a₁ b₁ c₁ a₂ b₂ c₂ d ℓ k₁ k₂ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (ht : 0 < t) (htℓ : 0 < t - ℓ) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (k₁ : ℂ) * (t : ℂ) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * I - 1 / 2) *
        ((t : ℂ) - (ℓ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * I) *
        Complex.exp ((x : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (t : ℂ))))
      (fun t x _ ↦ (k₂ : ℂ) * (t : ℂ) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I) *
        ((t : ℂ) - (ℓ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * I - 1 / 2) *
        Complex.exp (((x : ℂ) - (d : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ : ℂ)))))
      t x y := by
  refine (solvesCoupledNLSAt_congr_nhds (cyl_psi_nhds ht htℓ) ?_).mpr
    (coupled_quadProfile_solves (x₁ := 0) (y₁ := 0) (x₂ := d) (y₂ := 0) hc₁ hc₂
      (profile_cylX (s := 0) (by simpa using ht) k₁) (profile_cylX htℓ k₂)
      (isPhaseTerm_add (phase_log (s := 0) (by simpa using ht) (a₁ * k₁ ^ 2))
        (phase_log htℓ (b₁ * k₂ ^ 2)))
      (isPhaseTerm_add (phase_log (s := 0) (by simpa using ht) (a₂ * k₁ ^ 2))
        (phase_log htℓ (b₂ * k₂ ^ 2))) (by ring) (by ring))
  filter_upwards [(open_pos_sub (s := 0) (by simpa using ht)).and (open_pos_sub htℓ)]
    with ⟨τ, u, _⟩ ⟨hτ0, hτℓ⟩
  simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero, zero_mul, zero_div, add_zero]
  simpa using cpow_cyl_phi (c₂ := c₂) (w := u - d) (by simpa using hτ0) hτℓ

/-- Orthogonal coupled cylindrical quadratic-phase wave pair with repaired denominators `4 c₁ t` and
`4 c₂ (t - ℓ)` solving the coupled two-dimensional cubic nonlinear Schrödinger system for `c₁ ≠ 0`,
`c₂ ≠ 0`, `0 < t`, and `0 < t - ℓ`. -/
theorem solvesCoupledNLSAt_thm33_orthogonal {a₁ b₁ c₁ a₂ b₂ c₂ ℓ k₁ k₂ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (ht : 0 < t) (htℓ : 0 < t - ℓ) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (k₁ : ℂ) * (t : ℂ) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * I - 1 / 2) *
        ((t : ℂ) - (ℓ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * I) *
        Complex.exp ((x : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (t : ℂ))))
      (fun t _ y ↦ (k₂ : ℂ) * (t : ℂ) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I) *
        ((t : ℂ) - (ℓ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * I - 1 / 2) *
        Complex.exp ((y : ℂ) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (ℓ : ℂ))))) t x y := by
  refine (solvesCoupledNLSAt_congr_nhds (cyl_psi_nhds ht htℓ) ?_).mpr
    (coupled_quadProfile_solves (x₁ := 0) (y₁ := 0) (x₂ := 0) (y₂ := 0) hc₁ hc₂
      (profile_cylX (s := 0) (by simpa using ht) k₁) (profile_cylY htℓ k₂)
      (isPhaseTerm_add (phase_log (s := 0) (by simpa using ht) (a₁ * k₁ ^ 2))
        (phase_log htℓ (b₁ * k₂ ^ 2)))
      (isPhaseTerm_add (phase_log (s := 0) (by simpa using ht) (a₂ * k₁ ^ 2))
        (phase_log htℓ (b₂ * k₂ ^ 2))) (by ring) (by ring))
  filter_upwards [(open_pos_sub (s := 0) (by simpa using ht)).and (open_pos_sub htℓ)]
    with ⟨τ, _, v⟩ ⟨hτ0, hτℓ⟩
  simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero, zero_mul, zero_div, zero_add]
  exact cpow_cyl_phi (c₂ := c₂) (w := v) (by simpa using hτ0) hτℓ

private lemma not_thm33_printed_first (φ_pr : ℝ → ℝ → ℝ → ℂ) :
    ¬ SolvesCoupledNLSAt 1 1 1 1 1 1
      (fun t x _ ↦ (1 : ℂ) * (t : ℂ) ^ ((1 : ℂ) * (1 : ℂ) ^ 2 * I - 1 / 2) *
        ((t : ℂ) - (0 : ℂ)) ^ ((1 : ℂ) * (1 : ℂ) ^ 2 * I) *
        Complex.exp ((x : ℂ) ^ 2 * I / (2 * (1 : ℂ) * (t : ℂ)))) φ_pr 1 0 0 := by
  intro hsol
  obtain ⟨hA, hq, _, htr_true, _, _, hsq⟩ := profile_cylX (t := 1) (s := 0) (by norm_num) 1
  obtain ⟨hξ_cd, hθ_cd, htr_eq, _⟩ := quadPolar_stats (c := 1) (x₀ := 0) (y₀ := 0) (t := 1)
    (x := 0) (y := 0) (A := fun τ ↦ 1 * (Real.sqrt (τ - 0))⁻¹) (qₓ := fun τ ↦ 2 * (τ - 0)⁻¹)
    (qᵧ := fun _ ↦ 0) (β := fun τ ↦ 2 * Real.log (τ - 0)) one_ne_zero hA (contDiffAt_const.mul hq)
    contDiffAt_const (phase_log (t := 1) (s := 0) (by norm_num) 2).1
  have hres := ((solvesCoupledNLSAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.1
  rw [coupledResidual1_def] at hres
  have h1 : (fun t x _ : ℝ ↦ (1 : ℂ) * (t : ℂ) ^ ((1 : ℂ) * (1 : ℂ) ^ 2 * I - 1 / 2) *
      ((t : ℂ) - (0 : ℂ)) ^ ((1 : ℂ) * (1 : ℂ) ^ 2 * I) *
      Complex.exp ((x : ℂ) ^ 2 * I / (2 * (1 : ℂ) * (t : ℂ)))) =
    fun t x _ : ℝ ↦ ((1 : ℝ) : ℂ) * (t : ℂ) ^ (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * I - 1 / 2) *
      ((t : ℂ) - ((0 : ℝ) : ℂ)) ^ (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * I) *
      Complex.exp ((x : ℂ) ^ 2 * I / (4 * ((1 / 2 : ℝ) : ℂ) * (t : ℂ))) := by
    ext t x _; push_cast; ring_nf
  have h2 : polarWave (fun τ _ _ ↦ 1 * (Real.sqrt (τ - 0))⁻¹)
      (quadPhase (1 / 2) 0 0 (fun τ ↦ (τ - 0)⁻¹) (fun _ ↦ 0)
        (fun τ ↦ 1 * 1 ^ 2 * Real.log (τ - 0) + 1 * 1 ^ 2 * Real.log (τ - 0))) =
    polarWave (fun τ _ _ ↦ 1 * (Real.sqrt (τ - 0))⁻¹)
      (quadPhase 1 0 0 (fun τ ↦ 2 * (τ - 0)⁻¹) (fun _ ↦ 0) (fun τ ↦ 2 * Real.log (τ - 0))) := by
    ext τ u v; simp only [polarWave_def, quadPhase_def]; congr 2; ring
  have htr0 := transport_eq_zero_of_residual hres hξ_cd hθ_cd (h1 ▸ h2 ▸ cyl_psi_nhds (a₁ := 1)
    (b₁ := 1) (c₁ := 1 / 2) (ℓ := 0) (k₁ := 1) (k₂ := 1) zero_lt_one (by norm_num))
  rw [htr_eq] at htr0; dsimp only at htr_true hsq
  have hzero : 1 * (Real.sqrt (1 - 0))⁻¹ = 0 := by linarith
  rw [hzero] at hsq; norm_num at hsq

/-- Smooth counterexample refuting the printed denominator `2` in the collinear coupled cylindrical
wave pair at `(a₁, b₁, c₁, a₂, b₂, c₂) = (1, 1, 1, 1, 1, 1)`, `d = 0`, `ℓ = 0`, `k₁ = k₂ = 1`, and
`(t, x, y) = (1, 0, 0)`. -/
theorem not_solvesCoupledNLSAt_thm33_collinear_printed :
    let a₁ : ℝ := 1; let b₁ : ℝ := 1; let c₁ : ℝ := 1; let a₂ : ℝ := 1; let b₂ : ℝ := 1
    let c₂ : ℝ := 1; let d : ℝ := 0; let ℓ : ℝ := 0; let k₁ : ℝ := 1; let k₂ : ℝ := 1
    c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) - ℓ ∧
      ¬ SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
        (fun t x _ ↦ (k₁ : ℂ) * (t : ℂ) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * I - 1 / 2) *
          ((t : ℂ) - (ℓ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * I) *
          Complex.exp ((x : ℂ) ^ 2 * I / (2 * (c₁ : ℂ) * (t : ℂ))))
        (fun t x _ ↦ (k₂ : ℂ) * (t : ℂ) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I) *
          ((t : ℂ) - (ℓ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * I - 1 / 2) *
          Complex.exp (((x : ℂ) - (d : ℂ)) ^ 2 * I / (2 * (c₂ : ℂ) * ((t : ℂ) - (ℓ : ℂ))))) 1 0 0 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, not_thm33_printed_first _⟩

/-- Smooth counterexample refuting the printed denominator `2` in the orthogonal coupled cylindrical
wave pair at `(a₁, b₁, c₁, a₂, b₂, c₂) = (1, 1, 1, 1, 1, 1)`, `ℓ = 0`, `k₁ = k₂ = 1`, and
`(t, x, y) = (1, 0, 0)`. -/
theorem not_solvesCoupledNLSAt_thm33_orthogonal_printed :
    let a₁ : ℝ := 1; let b₁ : ℝ := 1; let c₁ : ℝ := 1; let a₂ : ℝ := 1; let b₂ : ℝ := 1
    let c₂ : ℝ := 1; let ℓ : ℝ := 0; let k₁ : ℝ := 1; let k₂ : ℝ := 1
    c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) - ℓ ∧
      ¬ SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
        (fun t x _ ↦ (k₁ : ℂ) * (t : ℂ) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * I - 1 / 2) *
          ((t : ℂ) - (ℓ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * I) *
          Complex.exp ((x : ℂ) ^ 2 * I / (2 * (c₁ : ℂ) * (t : ℂ))))
        (fun t _ y ↦ (k₂ : ℂ) * (t : ℂ) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I) *
          ((t : ℂ) - (ℓ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * I - 1 / 2) *
          Complex.exp ((y : ℂ) ^ 2 * I / (2 * (c₂ : ℂ) * ((t : ℂ) - (ℓ : ℂ))))) 1 0 0 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, not_thm33_printed_first _⟩

end CylindricalSolutions

section HybridCylindricalParabolicSolutions

/-- Coupled cylindrical-anisotropic quadratic-phase wave pair with repaired `(d₁ - d₂)⁻¹`
exponents, `b₂` nonlinear coefficient in the second component, and `4 c₂ (t - d₂)` denominator on
`y^2`, solving the coupled system for `c₁ ≠ 0`, `c₂ ≠ 0`, `d₁ ≠ d₂`, `0 < t`, `0 < t - d₁`, and
`0 < t - d₂`. -/
theorem solvesCoupledNLSAt_thm34_anisotropic {a₁ b₁ c₁ a₂ b₂ c₂ d d₁ d₂ k₁ k₂ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hd : d₁ ≠ d₂) (ht : 0 < t) (ht₁ : 0 < t - d₁)
    (ht₂ : 0 < t - d₂) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (k₁ : ℂ) * (t : ℂ) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * I - 1 / 2) *
        ((t : ℂ) - (d₁ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((d₁ : ℂ) - (d₂ : ℂ))⁻¹ * I) *
        ((t : ℂ) - (d₂ : ℂ)) ^ (-(b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((d₁ : ℂ) - (d₂ : ℂ))⁻¹ * I) *
        Complex.exp ((x : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (t : ℂ))))
      (fun t x y ↦ (k₂ : ℂ) * (t : ℂ) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I) *
        ((t : ℂ) - (d₁ : ℂ)) ^ ((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((d₁ : ℂ) - (d₂ : ℂ))⁻¹ * I - 1 / 2) *
        ((t : ℂ) - (d₂ : ℂ)) ^ (-(b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((d₁ : ℂ) - (d₂ : ℂ))⁻¹ * I - 1 / 2) *
        Complex.exp (((x : ℂ) - (d : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (d₁ : ℂ))) +
          (y : ℂ) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (d₂ : ℂ))))) t x y := by
  have hopen := (open_pos_sub (t := t) (s := 0) (x := x) (y := y) (by simpa using ht)).and
    ((open_pos_sub ht₁).and (open_pos_sub ht₂))
  refine (solvesCoupledNLSAt_congr_nhds ?_ ?_).mpr
    (coupled_quadProfile_solves (x₁ := 0) (y₁ := 0) (x₂ := d) (y₂ := 0) hc₁ hc₂
      (profile_cylX (s := 0) (by simpa using ht) k₁) (profile_aniso ht₁ ht₂ k₂)
      (isPhaseTerm_add (phase_log (s := 0) (by simpa using ht) (a₁ * k₁ ^ 2))
        (phase_ratio hd ht₁ ht₂ (b₁ * k₂ ^ 2)))
      (isPhaseTerm_add (phase_log (s := 0) (by simpa using ht) (a₂ * k₁ ^ 2))
        (phase_ratio hd ht₁ ht₂ (b₂ * k₂ ^ 2))) (by ring) (by ring))
  · filter_upwards [hopen] with ⟨τ, u, _⟩ ⟨hτ0, hτ₁, hτ₂⟩
    have hτ : 0 < τ := by simpa using hτ0
    have hrat := cpow_ratio_mul_I hτ₁ hτ₂ (b₁ * k₂ ^ 2 * (d₁ - d₂)⁻¹); push_cast at hrat
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero, zero_mul, zero_div, add_zero]
    rw [mul_assoc ((k₁ : ℂ) * _),
      show (a₁ : ℂ) * (k₁ : ℂ) ^ 2 = ((a₁ * k₁ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show -(b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((d₁ : ℂ) - (d₂ : ℂ))⁻¹ * I =
        -((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((d₁ : ℂ) - (d₂ : ℂ))⁻¹) * I by ring,
      ofReal_cpow_mul_I_sub_half hτ _, hrat]
    symm; rw [show (((τ⁻¹ * u ^ 2 / (4 * c₁) + (a₁ * k₁ ^ 2 * Real.log τ +
        b₁ * k₂ ^ 2 * (d₁ - d₂)⁻¹ * (Real.log (τ - d₁) - Real.log (τ - d₂))) : ℝ) : ℂ) * I) =
      ((a₁ * k₁ ^ 2 * Real.log τ : ℝ) : ℂ) * I + (((b₁ : ℂ) * (k₂ : ℂ) ^ 2 *
          ((d₁ : ℂ) - (d₂ : ℂ))⁻¹ * ((Real.log (τ - d₁) : ℂ) - (Real.log (τ - d₂) : ℂ))) * I) +
        (u : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (τ : ℂ)) by
        push_cast; simp only [div_eq_mul_inv, mul_inv]; ring,
      Complex.exp_add, Complex.exp_add]; push_cast; ring
  · filter_upwards [hopen] with ⟨τ, u, v⟩ ⟨hτ0, hτ₁, hτ₂⟩
    have hτ : 0 < τ := by simpa using hτ0
    have h1C : (τ : ℂ) - (d₁ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr (sub_ne_zero.mp hτ₁.ne'))
    have h2C : (τ : ℂ) - (d₂ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr (sub_ne_zero.mp hτ₂.ne'))
    have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
    have hrat := cpow_ratio_sub_half hτ₁ hτ₂ (b₂ * k₂ ^ 2 * (d₁ - d₂)⁻¹); push_cast at hrat
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero]
    rw [mul_assoc ((k₂ : ℂ) * _),
      show (a₂ : ℂ) * (k₁ : ℂ) ^ 2 = ((a₂ * k₁ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show -(b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((d₁ : ℂ) - (d₂ : ℂ))⁻¹ * I =
        -((b₂ : ℂ) * (k₂ : ℂ) ^ 2 * ((d₁ : ℂ) - (d₂ : ℂ))⁻¹) * I by ring,
      ofReal_cpow_mul_I hτ _, hrat]
    symm; rw [show ((((τ - d₁)⁻¹ * (u - d) ^ 2 / (4 * c₂) + (τ - d₂)⁻¹ * v ^ 2 / (4 * c₂) +
        (a₂ * k₁ ^ 2 * Real.log τ + b₂ * k₂ ^ 2 * (d₁ - d₂)⁻¹ *
          (Real.log (τ - d₁) - Real.log (τ - d₂))) : ℝ) : ℂ) * I) =
      ((a₂ * k₁ ^ 2 * Real.log τ : ℝ) : ℂ) * I + (((b₂ : ℂ) * (k₂ : ℂ) ^ 2 *
          ((d₁ : ℂ) - (d₂ : ℂ))⁻¹ * ((Real.log (τ - d₁) : ℂ) - (Real.log (τ - d₂) : ℂ))) * I) +
        (((u : ℂ) - (d : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((τ : ℂ) - (d₁ : ℂ))) +
          (v : ℂ) ^ 2 * I / (4 * (c₂ : ℂ) * ((τ : ℂ) - (d₂ : ℂ)))) by
        push_cast; field_simp [hc₂C, h1C, h2C]; ring,
      Complex.exp_add, Complex.exp_add]; push_cast; ring

/-- Smooth counterexample at `d₁ = 1`, `d₂ = 2`, `ℓ₂ = 2`, `d = 0`, `k₁ = k₂ = 1`,
`(a₁, b₁, c₁, a₂, b₂, c₂) = (1, 1, 1, 1, 1, 1)`, and `(t, x, y) = (3, 0, 0)` refuting the printed
coupled cylindrical-anisotropic wave pair. -/
theorem not_solvesCoupledNLSAt_thm34_anisotropic_printed :
    let a₁ : ℝ := 1; let b₁ : ℝ := 1; let c₁ : ℝ := 1; let a₂ : ℝ := 1; let b₂ : ℝ := 1
    let c₂ : ℝ := 1; let d : ℝ := 0; let d₁ : ℝ := 1; let d₂ : ℝ := 2; let ℓ₂ : ℝ := 2
    let k₁ : ℝ := 1; let k₂ : ℝ := 1
    c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ d₁ ≠ d₂ ∧ ℓ₂ ≠ d₁ ∧ 0 < (3 : ℝ) ∧ 0 < 3 - d₁ ∧ 0 < 3 - d₂ ∧
      ¬ SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
        (fun t x _ ↦ (k₁ : ℂ) * (t : ℂ) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * I - 1 / 2) *
          ((t : ℂ) - (d₁ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (d₁ : ℂ))⁻¹ * I) *
          ((t : ℂ) - (d₂ : ℂ)) ^ (-(b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (d₁ : ℂ))⁻¹ * I) *
          Complex.exp ((x : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (t : ℂ))))
        (fun t x y ↦ (k₂ : ℂ) * (t : ℂ) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I) *
          ((t : ℂ) - (d₁ : ℂ)) ^ ((b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (d₁ : ℂ))⁻¹ * I - 1 / 2) *
          ((t : ℂ) - (d₂ : ℂ)) ^ (-(b₁ : ℂ) * (k₂ : ℂ) ^ 2 * ((ℓ₂ : ℂ) - (d₁ : ℂ))⁻¹ * I - 1 / 2) *
          Complex.exp (((x : ℂ) - (d : ℂ)) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (d₁ : ℂ))) +
            (y : ℂ) ^ 2 * I / (4 * (c₂ : ℂ) * ((t : ℂ) - (d₁ : ℂ))))) 3 0 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun hsol ↦ ?_⟩
  obtain ⟨hA, hq1, _, htr_true, _, _, hsq⟩ :=
    profile_aniso (t := 3) (s₁ := 1) (s₂ := 2) (by norm_num) (by norm_num) 1
  have hβ := (isPhaseTerm_add (phase_log (t := 3) (s := 0) (by norm_num) 1)
    (phase_ratio (t := 3) (s₁ := 1) (s₂ := 2) (by norm_num) (by norm_num) (by norm_num) (-1))).1
  obtain ⟨hη_cd, hμ_cd, htr2_eq, _⟩ := quadPolar_stats (c := 1) (x₀ := 0) (y₀ := 0) (t := 3)
    (x := 0) (y := 0) (A := fun τ ↦ 1 * (Real.sqrt (τ - 1))⁻¹ * (Real.sqrt (τ - 2))⁻¹)
    (qₓ := fun τ ↦ (τ - 1)⁻¹) (qᵧ := fun τ ↦ (τ - 1)⁻¹)
    (β := fun τ ↦ 1 * Real.log (τ - 0) + (-1) * (1 - 2)⁻¹ * (Real.log (τ - 1) - Real.log (τ - 2)))
    one_ne_zero hA hq1 hq1 hβ
  have hres := ((solvesCoupledNLSAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hsol).2.2.2
  rw [coupledResidual2_def] at hres
  have htr0 := transport_eq_zero_of_residual hres hη_cd hμ_cd ?_
  · rw [htr2_eq] at htr0; dsimp only at htr_true hsq
    have hzero : 1 * (Real.sqrt (3 - 1))⁻¹ * (Real.sqrt (3 - 2))⁻¹ = 0 := by linarith
    rw [hzero] at hsq; norm_num at hsq
  · filter_upwards [(open_pos_sub (t := 3) (s := 0) (x := 0) (y := 0) (by norm_num)).and
      ((open_pos_sub (t := 3) (s := 1) (x := 0) (y := 0) (by norm_num)).and
        (open_pos_sub (t := 3) (s := 2) (x := 0) (y := 0) (by norm_num)))]
      with ⟨τ, u, v⟩ ⟨hτ0, hτ₁, hτ₂⟩
    have hτ : 0 < τ := by simpa using hτ0
    have h1C : (τ : ℂ) - ((1 : ℝ) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr (sub_ne_zero.mp hτ₁.ne'))
    have hrat := cpow_ratio_sub_half hτ₁ hτ₂ 1; norm_num at hrat
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero]
    rw [show ((1 : ℝ) : ℂ) * (τ : ℂ) ^ (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * I) *
          ((τ : ℂ) - ((1 : ℝ) : ℂ)) ^
            (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (((2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ))⁻¹ * I - 1 / 2) *
          ((τ : ℂ) - ((2 : ℝ) : ℂ)) ^
            (-((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (((2 : ℝ) : ℂ) - ((1 : ℝ) : ℂ))⁻¹ * I - 1 / 2) =
        (τ : ℂ) ^ (((1 : ℝ) : ℂ) * I) * (((τ : ℂ) - 1) ^ (I - 1 / 2) *
          ((τ : ℂ) - 2) ^ (-I - 1 / 2)) by push_cast; ring,
      ofReal_cpow_mul_I hτ 1, hrat]
    symm; rw [show ((((τ - 1)⁻¹ * u ^ 2 / (4 * 1) + (τ - 1)⁻¹ * v ^ 2 / (4 * 1) +
        (1 * Real.log τ + (-1) * (1 - 2)⁻¹ * (Real.log (τ - 1) - Real.log (τ - 2)))) : ℝ) : ℂ) * I =
      ((1 * Real.log τ : ℝ) : ℂ) * I + (((Real.log (τ - 1) : ℂ) - (Real.log (τ - 2) : ℂ)) * I) +
        ((u : ℂ) ^ 2 * I / (4 * ((1 : ℝ) : ℂ) * ((τ : ℂ) - ((1 : ℝ) : ℂ))) +
          (v : ℂ) ^ 2 * I / (4 * ((1 : ℝ) : ℂ) * ((τ : ℂ) - ((1 : ℝ) : ℂ)))) by
        rw [show (1 : ℝ) - 2 = -1 by norm_num]; push_cast; field_simp [h1C]; ring,
      Complex.exp_add, Complex.exp_add]; push_cast; ring

/-- Coupled cylindrical-isotropic quadratic-phase wave pair solving the coupled two-dimensional
cubic nonlinear Schrödinger system for `c₁ ≠ 0`, `c₂ ≠ 0`, `0 < t`, and `t ≠ d₁`. -/
theorem solvesCoupledNLSAt_thm34_isotropic {a₁ b₁ c₁ a₂ b₂ c₂ d d₁ k₁ k₂ t x y : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (ht : 0 < t) (ht₁ : t ≠ d₁) :
    SolvesCoupledNLSAt a₁ b₁ c₁ a₂ b₂ c₂
      (fun t x _ ↦ (k₁ : ℂ) * (t : ℂ) ^ ((a₁ : ℂ) * (k₁ : ℂ) ^ 2 * I - 1 / 2) *
        Complex.exp ((x : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (t : ℂ)) -
          (b₁ : ℂ) * (k₂ : ℂ) ^ 2 * I / ((t : ℂ) - (d₁ : ℂ))))
      (fun t x y ↦ (k₂ : ℂ) * (t : ℂ) ^ ((a₂ : ℂ) * (k₁ : ℂ) ^ 2 * I) / ((t : ℂ) - (d₁ : ℂ)) *
        Complex.exp ((((x : ℂ) - (d : ℂ)) ^ 2 + (y : ℂ) ^ 2 -
          4 * (c₂ : ℂ) * (b₂ : ℂ) * (k₂ : ℂ) ^ 2) * I /
          (4 * (c₂ : ℂ) * ((t : ℂ) - (d₁ : ℂ))))) t x y := by
  have hopen : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, x, y), 0 < p.1 ∧ p.1 ≠ d₁ :=
    ((continuousAt_fst (p := (t, x, y))).eventually (isOpen_Ioi.mem_nhds ht)).and
      ((continuousAt_fst (p := (t, x, y))).eventually_ne ht₁)
  refine (solvesCoupledNLSAt_congr_nhds ?_ ?_).mpr
    (coupled_quadProfile_solves (x₁ := 0) (y₁ := 0) (x₂ := d) (y₂ := 0) hc₁ hc₂
      (profile_cylX (s := 0) (by simpa using ht) k₁) (profile_iso ht₁ k₂)
      (isPhaseTerm_add (phase_log (s := 0) (by simpa using ht) (a₁ * k₁ ^ 2))
        (phase_inv ht₁ (b₁ * k₂ ^ 2)))
      (isPhaseTerm_add (phase_log (s := 0) (by simpa using ht) (a₂ * k₁ ^ 2))
        (phase_inv ht₁ (b₂ * k₂ ^ 2))) (by ring) (by ring))
  · filter_upwards [hopen] with ⟨τ, u, _⟩ ⟨hτ, _⟩
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero, zero_mul, zero_div, add_zero]
    rw [show (a₁ : ℂ) * (k₁ : ℂ) ^ 2 = ((a₁ * k₁ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ofReal_cpow_mul_I_sub_half hτ _]
    symm; rw [show (((τ⁻¹ * u ^ 2 / (4 * c₁) +
        (a₁ * k₁ ^ 2 * Real.log τ + -(b₁ * k₂ ^ 2) / (τ - d₁)) : ℝ) : ℂ) * I) =
      ((a₁ * k₁ ^ 2 * Real.log τ : ℝ) : ℂ) * I +
        ((u : ℂ) ^ 2 * I / (4 * (c₁ : ℂ) * (τ : ℂ)) -
          (b₁ : ℂ) * (k₂ : ℂ) ^ 2 * I / ((τ : ℂ) - (d₁ : ℂ))) by
        push_cast; simp only [div_eq_mul_inv, mul_inv]; ring,
      Complex.exp_add]; push_cast; ring
  · filter_upwards [hopen] with ⟨τ, u, v⟩ ⟨hτ, hτ₁⟩
    have hc₂C : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂
    have hτ₁C : (τ : ℂ) - (d₁ : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.not.mpr hτ₁)
    simp only [uncurry3_apply, polarWave_def, quadPhase_def, sub_zero]
    rw [show (a₂ : ℂ) * (k₁ : ℂ) ^ 2 = ((a₂ * k₁ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ofReal_cpow_mul_I hτ _]
    symm; rw [show ((((τ - d₁)⁻¹ * (u - d) ^ 2 / (4 * c₂) + (τ - d₁)⁻¹ * v ^ 2 / (4 * c₂) +
        (a₂ * k₁ ^ 2 * Real.log τ + -(b₂ * k₂ ^ 2) / (τ - d₁)) : ℝ) : ℂ) * I) =
      ((a₂ * k₁ ^ 2 * Real.log τ : ℝ) : ℂ) * I +
        ((((u : ℂ) - (d : ℂ)) ^ 2 + (v : ℂ) ^ 2 -
          4 * (c₂ : ℂ) * (b₂ : ℂ) * (k₂ : ℂ) ^ 2) * I / (4 * (c₂ : ℂ) * ((τ : ℂ) - (d₁ : ℂ)))) by
        push_cast; field_simp [hc₂C, hτ₁C]; ring,
      Complex.exp_add]; push_cast; field_simp [hτ₁C]

end HybridCylindricalParabolicSolutions

end Papers.arxiv_0806_4929
