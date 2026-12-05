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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Boundary `K₂` Graph Kernel Estimates and Tangential Limit

Analytic kernel bounds and tangential limit infrastructure needed for the Sokhotski--Plemelj
boundary jump formulas on Lyapunov vertical graphs `γ : [a₁, b₁] → ℝ` in `arXiv:0807.1697v1`:

* `graphK2Ker`: graph pullback `x₁ ↦ K₂(⟨x₁, γ x₁⟩ - ξ) (1 - i γ'(x₁))`.
* `tangK2Ker`: linearized tangential approximation at `(ξ₁, γ(ξ₁))` with normal shift `s * δ`.
* `tangential_K2_limit`: exact evaluation `lim_{δ → 0⁺} ∫_{ξ₁-ρ}^{ξ₁+ρ} tangK2Ker = -s / 2`.
* `graphK2Ker_sub_tangK2Ker_le`: `O(|x₁ - ξ₁|^{α - 1})` uniform-in-`δ` remainder bound via MVT
  and local `α`-Hölder continuity of `deriv γ`.
* `integrableOn_rpow_abs_sub`, `continuousOn_deriv_of_holder`, `mvt_lip_bound`, and
  `graphK2Ker_integrableOn_far`.

## Main declarations

* `Papers.«arxiv-0807.1697».graphK2Ker`
* `Papers.«arxiv-0807.1697».tangK2Ker`
* `Papers.«arxiv-0807.1697».tangK2Ker_zero_eq`
* `Papers.«arxiv-0807.1697».tangential_K2_limit`
* `Papers.«arxiv-0807.1697».integrableOn_rpow_abs_sub`
* `Papers.«arxiv-0807.1697».continuousOn_deriv_of_holder`
* `Papers.«arxiv-0807.1697».mvt_lip_bound`
* `Papers.«arxiv-0807.1697».graphK2Ker_sub_tangK2Ker_le`
* `Papers.«arxiv-0807.1697».graphK2Ker_integrableOn_far`

## Source correspondence

* `arXiv:0807.1697v1`, Necessary conditions (equations `(9)`–`(12)`, Theorem 2).

## Formalization notes

See `Papers/arxiv-0807.1697/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_0807_1697

/-! ### Graph `K₂` kernel and tangential approximation -/

/-- Pullback of the `K₂` boundary kernel along a graph `γ : ℝ → ℝ` at observation point `ξ : ℂ`:
`graphK2Ker γ ξ x₁ = K₂(⟨x₁, γ x₁⟩ - ξ) * (1 - i γ'(x₁))`. -/
def graphK2Ker (γ : ℝ → ℝ) (ξ : ℂ) (x₁ : ℝ) : ℂ :=
  fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ξ) * (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))

@[simp]
theorem graphK2Ker_apply (γ : ℝ → ℝ) (ξ : ℂ) (x₁ : ℝ) :
    graphK2Ker γ ξ x₁ =
      fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ξ) * (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)) := by
  rfl

/-- Linearized tangential kernel at `ξ₁` with slope `m`, sign `s ∈ {1, -1}`, and normal offset
`δ`: `(2π)⁻¹ (1 - i m) ((m (x₁ - ξ₁) - s δ) + i (x₁ - ξ₁))⁻¹`. -/
def tangK2Ker (ξ₁ s m δ x₁ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (1 - Complex.I * (m : ℂ)) *
    (((m * (x₁ - ξ₁) - s * δ : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ))⁻¹

@[simp]
theorem tangK2Ker_apply (ξ₁ s m δ x₁ : ℝ) :
    tangK2Ker ξ₁ s m δ x₁ =
      (2 * Real.pi : ℂ)⁻¹ * (1 - Complex.I * (m : ℂ)) *
        (((m * (x₁ - ξ₁) - s * δ : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ))⁻¹ := by
  rfl

/-- At `δ = 0`, the tangential `K₂` kernel collapses identically to the pure Cauchy kernel
`-(2π)⁻¹ i (x₁ - ξ₁)⁻¹` independent of the slope `m`. -/
theorem tangK2Ker_zero_eq (ξ₁ s m x₁ : ℝ) :
    tangK2Ker ξ₁ s m 0 x₁ =
      -(2 * Real.pi : ℂ)⁻¹ * Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)⁻¹ := by
  dsimp only [tangK2Ker]
  rw [mul_zero, sub_zero]
  by_cases hx : x₁ = ξ₁
  · subst hx; simp
  · have hx0 : (x₁ : ℂ) - (ξ₁ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hx)
    have hm0 : (m : ℂ) + Complex.I ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp at him
    have hmul : ((m * (x₁ - ξ₁) : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ) =
        ((m : ℂ) + Complex.I) * ((x₁ : ℂ) - (ξ₁ : ℂ)) := by push_cast; ring
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hmul, mul_inv]
    push_cast
    field_simp [hpi0, hm0, hx0]
    rw [mul_add, Complex.I_mul_I]
    ring

private lemma tangK2Ker_integrand_eq (s m δ t : ℝ) (hδ : 0 < δ) (hs : s = 1 ∨ s = -1) :
    (1 - Complex.I * (m : ℂ)) *
        (((m * t - s * δ : ℝ) : ℂ) + Complex.I * (t : ℂ))⁻¹ =
      (((-(s * δ / (m ^ 2 + 1)) / ((t - s * δ * m / (m ^ 2 + 1)) ^ 2 +
            (s * δ / (m ^ 2 + 1)) ^ 2) : ℝ) : ℂ) -
        Complex.I * (((t - s * δ * m / (m ^ 2 + 1)) / ((t - s * δ * m / (m ^ 2 + 1)) ^ 2 +
            (s * δ / (m ^ 2 + 1)) ^ 2) : ℝ) : ℂ)) := by
  set d := m ^ 2 + 1
  set a := s * δ * m / d
  set b := s * δ / d
  have hd_pos : 0 < d := by positivity
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hb_ne : b ≠ 0 := div_ne_zero (mul_ne_zero hs_ne hδ.ne') hd_pos.ne'
  have hden2 : (t - a) ^ 2 + b ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hb_ne)).ne'
  have hden1 : ((m * t - s * δ : ℝ) : ℂ) + Complex.I * (t : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.ofReal_re, Complex.zero_im] at him
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, Complex.zero_re] at hre
    rw [him, mul_zero] at hre
    have hsδ : s * δ = 0 := by linarith
    exact mul_ne_zero hs_ne hδ.ne' hsδ
  set Z : ℂ := ((m * t - s * δ : ℝ) : ℂ) + Complex.I * (t : ℂ)
  set W : ℂ := ((t - a : ℝ) : ℂ) ^ 2 + ((b : ℝ) : ℂ) ^ 2
  have hZ_ne : Z ≠ 0 := hden1
  have hW_ne : W ≠ 0 := by
    dsimp only [W]
    exact_mod_cast hden2
  have hd_C : (m : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hZW : ((m : ℂ) ^ 2 + 1) * W =
      Z * (((m * t - s * δ : ℝ) : ℂ) - Complex.I * (t : ℂ)) := by
    dsimp only [Z, W, a, b, d]
    push_cast
    field_simp [hd_C]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hnum : (1 - Complex.I * (m : ℂ)) * (((m * t - s * δ : ℝ) : ℂ) - Complex.I * (t : ℂ)) =
      ((m : ℂ) ^ 2 + 1) * ((-(b : ℂ)) - Complex.I * ((t : ℂ) - (a : ℂ))) := by
    dsimp only [a, b, d]
    push_cast
    field_simp [hd_C]
    ring_nf
    simp only [Complex.I_sq]
    ring
  change (1 - Complex.I * (m : ℂ)) * Z⁻¹ =
    (((-b / ((t - a) ^ 2 + b ^ 2) : ℝ) : ℂ) -
      Complex.I * (((t - a) / ((t - a) ^ 2 + b ^ 2) : ℝ) : ℂ))
  have hrhs : (((-b / ((t - a) ^ 2 + b ^ 2) : ℝ) : ℂ) -
      Complex.I * (((t - a) / ((t - a) ^ 2 + b ^ 2) : ℝ) : ℂ)) =
      ((-(b : ℂ)) - Complex.I * ((t : ℂ) - (a : ℂ))) * W⁻¹ := by
    dsimp only [W]
    push_cast
    ring
  rw [hrhs]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hZ_ne hW_ne) hd_C)
  calc (1 - Complex.I * (m : ℂ)) * Z⁻¹ * (Z * W * ((m : ℂ) ^ 2 + 1))
      = (1 - Complex.I * (m : ℂ)) * (((m : ℂ) ^ 2 + 1) * W) * (Z⁻¹ * Z) := by ring
    _ = (1 - Complex.I * (m : ℂ)) *
          (Z * (((m * t - s * δ : ℝ) : ℂ) - Complex.I * (t : ℂ))) * 1 := by
        rw [hZW, inv_mul_cancel₀ hZ_ne]
    _ = Z * ((1 - Complex.I * (m : ℂ)) * (((m * t - s * δ : ℝ) : ℂ) - Complex.I * (t : ℂ))) := by
        ring
    _ = Z * (((m : ℂ) ^ 2 + 1) * ((-(b : ℂ)) - Complex.I * ((t : ℂ) - (a : ℂ)))) := by
        rw [hnum]
    _ = ((-(b : ℂ)) - Complex.I * ((t : ℂ) - (a : ℂ))) * (W⁻¹ * W) *
          (Z * ((m : ℂ) ^ 2 + 1)) := by
        rw [inv_mul_cancel₀ hW_ne]; ring
    _ = ((-(b : ℂ)) - Complex.I * ((t : ℂ) - (a : ℂ))) * W⁻¹ *
          (Z * W * ((m : ℂ) ^ 2 + 1)) := by
        ring

/-- Tangential Sokhotski--Plemelj jump for the linearized kernel `tangK2Ker`: for any radius
`ρ > 0`, slope `m`, and sign `s ∈ {1, -1}`, the integral over `[ξ₁ - ρ, ξ₁ + ρ]` converges
to `-s / 2` as `δ → 0⁺`. -/
theorem tangential_K2_limit (ξ₁ ρ s m : ℝ) (hρ : 0 < ρ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun δ : ℝ ↦ ∫ x₁ in (ξ₁ - ρ)..(ξ₁ + ρ), tangK2Ker ξ₁ s m δ x₁)
      (𝓝[>] 0) (𝓝 (-(s : ℂ) / 2)) := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  set d := m ^ 2 + 1
  have hd_pos : 0 < d := by positivity
  let reInt : ℝ → ℝ := fun δ ↦
    -(Real.arctan ((ρ - s * δ * m / d) / (s * δ / d)) -
      Real.arctan ((-ρ - s * δ * m / d) / (s * δ / d)))
  let imInt : ℝ → ℝ := fun δ ↦
    (1 / 2 : ℝ) * (Real.log ((ρ - s * δ * m / d) ^ 2 + (s * δ / d) ^ 2) -
      Real.log ((-ρ - s * δ * m / d) ^ 2 + (s * δ / d) ^ 2))
  have h_eq : ∀ δ > (0 : ℝ),
      ∫ x₁ in (ξ₁ - ρ)..(ξ₁ + ρ), tangK2Ker ξ₁ s m δ x₁ =
        (2 * Real.pi : ℂ)⁻¹ * ((reInt δ : ℂ) - Complex.I * (imInt δ : ℂ)) := by
    intro δ hδ
    set a := s * δ * m / d
    set b := s * δ / d
    have hb_ne : b ≠ 0 := div_ne_zero (mul_ne_zero hs_ne hδ.ne') hd_pos.ne'
    have hshift : (∫ x₁ in (ξ₁ - ρ)..(ξ₁ + ρ), tangK2Ker ξ₁ s m δ x₁) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ t in (-ρ)..ρ,
          (1 - Complex.I * (m : ℂ)) * (((m * t - s * δ : ℝ) : ℂ) + Complex.I * (t : ℂ))⁻¹ := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun t : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ((1 - Complex.I * (m : ℂ)) *
          (((m * t - s * δ : ℝ) : ℂ) + Complex.I * (t : ℂ))⁻¹)) ξ₁ (a := ξ₁ - ρ) (b := ξ₁ + ρ)
      have h2 : (∫ t in (-ρ)..ρ, (2 * Real.pi : ℂ)⁻¹ * ((1 - Complex.I * (m : ℂ)) *
          (((m * t - s * δ : ℝ) : ℂ) + Complex.I * (t : ℂ))⁻¹)) =
          (2 * Real.pi : ℂ)⁻¹ * ∫ t in (-ρ)..ρ,
            (1 - Complex.I * (m : ℂ)) * (((m * t - s * δ : ℝ) : ℂ) + Complex.I * (t : ℂ))⁻¹ :=
        intervalIntegral.integral_const_mul _ _
      rw [show (ξ₁ - ρ) - ξ₁ = -ρ by ring, show (ξ₁ + ρ) - ξ₁ = ρ by ring] at h1
      rw [← h2, ← h1]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [tangK2Ker_apply, mul_assoc]
    rw [hshift]
    congr 1
    have hre_cont : Continuous (fun t : ℝ ↦ -b / ((t - a) ^ 2 + b ^ 2)) :=
      continuous_const.div (by fun_prop) fun t ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hb_ne)).ne'
    have him_cont : Continuous (fun t : ℝ ↦ (t - a) / ((t - a) ^ 2 + b ^ 2)) :=
      (continuous_id.sub continuous_const).div (by fun_prop) fun t ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hb_ne)).ne'
    have hre_ii : IntervalIntegrable (fun t : ℝ ↦ -b / ((t - a) ^ 2 + b ^ 2)) volume (-ρ) ρ :=
      hre_cont.intervalIntegrable _ _
    have him_ii : IntervalIntegrable (fun t : ℝ ↦ (t - a) / ((t - a) ^ 2 + b ^ 2))
        volume (-ρ) ρ :=
      him_cont.intervalIntegrable _ _
    have hre_val : ∫ t in (-ρ)..ρ, -b / ((t - a) ^ 2 + b ^ 2) = reInt δ := by
      have hd : ∀ t ∈ Set.uIcc (-ρ) ρ,
          HasDerivAt (fun x : ℝ ↦ -Real.arctan ((x - a) / b)) (-b / ((t - a) ^ 2 + b ^ 2)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ ↦ (x - a) / b) b⁻¹ t := by
          simpa [one_div] using ((hasDerivAt_id t).sub_const a).div_const b
        refine (h1.arctan).neg.congr_deriv ?_
        field_simp [hb_ne]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hre_ii]
      dsimp only [reInt, a, b]
      ring
    have him_val : ∫ t in (-ρ)..ρ, (t - a) / ((t - a) ^ 2 + b ^ 2) = imInt δ := by
      have hd : ∀ t ∈ Set.uIcc (-ρ) ρ,
          HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((x - a) ^ 2 + b ^ 2))
            ((t - a) / ((t - a) ^ 2 + b ^ 2)) t := by
        intro t _
        have hpos : (t - a) ^ 2 + b ^ 2 ≠ 0 :=
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hb_ne)).ne'
        have h1 : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2 + b ^ 2) (2 * (t - a)) t := by
          have hs' := ((hasDerivAt_id t).sub_const a).pow 2
          simpa using hs'.add_const (b ^ 2)
        exact ((h1.log hpos).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd him_ii]
      dsimp only [imInt, a, b]
      ring
    have hre_c_ii : IntervalIntegrable
        (fun t : ℝ ↦ ((-b / ((t - a) ^ 2 + b ^ 2) : ℝ) : ℂ)) volume (-ρ) ρ :=
      (Complex.continuous_ofReal.comp hre_cont).intervalIntegrable _ _
    have him_c_ii : IntervalIntegrable
        (fun t : ℝ ↦ (((t - a) / ((t - a) ^ 2 + b ^ 2) : ℝ) : ℂ)) volume (-ρ) ρ :=
      (Complex.continuous_ofReal.comp him_cont).intervalIntegrable _ _
    have hc_eq : ∫ t in (-ρ)..ρ, (1 - Complex.I * (m : ℂ)) *
        (((m * t - s * δ : ℝ) : ℂ) + Complex.I * (t : ℂ))⁻¹ =
        ((∫ t in (-ρ)..ρ, -b / ((t - a) ^ 2 + b ^ 2) : ℝ) : ℂ) -
          Complex.I * ((∫ t in (-ρ)..ρ, (t - a) / ((t - a) ^ 2 + b ^ 2) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hre_c_ii (him_c_ii.const_mul Complex.I)]
      exact intervalIntegral.integral_congr fun t _ ↦ tangK2Ker_integrand_eq s m δ t hδ hs
    rw [hc_eq, hre_val, him_val]
  have hre_tend : Tendsto reInt (𝓝[>] 0) (𝓝 (-s * Real.pi)) := by
    have hq_pos : ∀ δ > (0 : ℝ),
        (ρ - s * δ * m / d) / (s * δ / d) = s * (ρ * d / δ) - m := fun δ hδ ↦ by
      rcases hs with rfl | rfl <;> field_simp [hδ.ne', hd_pos.ne']; ring
    have hq_neg : ∀ δ > (0 : ℝ),
        (-ρ - s * δ * m / d) / (s * δ / d) = s * (-ρ * d / δ) - m := fun δ hδ ↦ by
      rcases hs with rfl | rfl <;> field_simp [hδ.ne', hd_pos.ne']; ring
    have hinv : Tendsto (fun δ : ℝ ↦ ρ * d / δ) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (mul_pos hρ hd_pos)).congr fun δ ↦ by
        rw [div_eq_mul_inv]
    have hinv_neg : Tendsto (fun δ : ℝ ↦ -ρ * d / δ) (𝓝[>] 0) atBot :=
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hρ hd_pos))
        tendsto_inv_nhdsGT_zero).congr fun δ ↦ by ring
    rcases hs with rfl | rfl
    · have ht1 : Tendsto (fun δ : ℝ ↦ Real.arctan ((1 : ℝ) * (ρ * d / δ) - m)) (𝓝[>] 0)
          (𝓝 (Real.pi / 2)) :=
        (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
          (by simpa [sub_eq_add_neg] using hinv.atTop_add (tendsto_const_nhds (x := -m)))
      have ht2 : Tendsto (fun δ : ℝ ↦ Real.arctan ((1 : ℝ) * (-ρ * d / δ) - m)) (𝓝[>] 0)
          (𝓝 (-(Real.pi / 2))) :=
        (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
          (by simpa [sub_eq_add_neg] using hinv_neg.atBot_add (tendsto_const_nhds (x := -m)))
      have hsub := (ht1.sub ht2).neg
      rw [show -(Real.pi / 2 - -(Real.pi / 2)) = -(1 : ℝ) * Real.pi by ring] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      dsimp only [reInt]; rw [hq_pos δ hδ, hq_neg δ hδ]
    · have ht1 : Tendsto (fun δ : ℝ ↦ Real.arctan ((-1 : ℝ) * (ρ * d / δ) - m)) (𝓝[>] 0)
          (𝓝 (-(Real.pi / 2))) :=
        (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
          (((Tendsto.const_mul_atTop_of_neg (by norm_num) hinv).atBot_add
            (tendsto_const_nhds (x := -m))).congr fun _ ↦ (sub_eq_add_neg _ _).symm)
      have ht2 : Tendsto (fun δ : ℝ ↦ Real.arctan ((-1 : ℝ) * (-ρ * d / δ) - m)) (𝓝[>] 0)
          (𝓝 (Real.pi / 2)) :=
        (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
          (((Tendsto.const_mul_atBot_of_neg (by norm_num) hinv_neg).atTop_add
            (tendsto_const_nhds (x := -m))).congr fun _ ↦ (sub_eq_add_neg _ _).symm)
      have hsub := (ht1.sub ht2).neg
      rw [show -(-(Real.pi / 2) - Real.pi / 2) = -(-1 : ℝ) * Real.pi by ring] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      dsimp only [reInt]; rw [hq_pos δ hδ, hq_neg δ hδ]
  have him_tend : Tendsto imInt (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun δ : ℝ ↦ Real.log ((ρ - s * δ * m / d) ^ 2 + (s * δ / d) ^ 2))
        (𝓝[>] 0) (𝓝 (Real.log (ρ ^ 2))) := by
      have hc : Continuous (fun δ : ℝ ↦ (ρ - s * δ * m / d) ^ 2 + (s * δ / d) ^ 2) := by
        fun_prop
      have hlog : ContinuousAt (fun δ : ℝ ↦ Real.log ((ρ - s * δ * m / d) ^ 2 + (s * δ / d) ^ 2))
          0 := (hc.continuousAt.log (by simp [hρ.ne']))
      simpa using hlog.tendsto.mono_left nhdsWithin_le_nhds
    have hn : Tendsto (fun δ : ℝ ↦ Real.log ((-ρ - s * δ * m / d) ^ 2 + (s * δ / d) ^ 2))
        (𝓝[>] 0) (𝓝 (Real.log (ρ ^ 2))) := by
      have hc : Continuous (fun δ : ℝ ↦ (-ρ - s * δ * m / d) ^ 2 + (s * δ / d) ^ 2) := by
        fun_prop
      have hlog : ContinuousAt (fun δ : ℝ ↦ Real.log ((-ρ - s * δ * m / d) ^ 2 + (s * δ / d) ^ 2))
          0 := (hc.continuousAt.log (by simp [hρ.ne']))
      simpa [neg_sq] using hlog.tendsto.mono_left nhdsWithin_le_nhds
    simpa [imInt, sub_self, mul_zero] using (hp.sub hn).const_mul (1 / 2 : ℝ)
  have hcomb := (((Complex.continuous_ofReal.continuousAt.tendsto.comp hre_tend).sub
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp him_tend).const_mul Complex.I)).const_mul
      (2 * Real.pi : ℂ)⁻¹)
  simp only [Complex.ofReal_zero] at hcomb
  have hlim_eq : (2 * Real.pi : ℂ)⁻¹ * ((((-s * Real.pi : ℝ) : ℂ) - Complex.I * 0)) =
      -(s : ℂ) / 2 := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi0]
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (h_eq δ hδ).symm

/-! ### Hölder regularity, mean-value bounds, and kernel difference estimate -/

/-- Integrability of `x₁ ↦ |x₁ - ξ₁| ^ (α - 1)` on any compact interval `[a, b]` for `α > 0`. -/
theorem integrableOn_rpow_abs_sub {ξ₁ a b α : ℝ} (hab : a ≤ b) (hα : 0 < α) :
    IntegrableOn (fun x₁ : ℝ ↦ |x₁ - ξ₁| ^ (α - 1)) (Set.Icc a b) := by
  have hi : IntervalIntegrable (fun x₁ : ℝ ↦ |x₁ - ξ₁| ^ (α - 1)) volume a b := by
    have h_l : IntervalIntegrable (fun x₁ : ℝ ↦ (ξ₁ - x₁) ^ (α - 1)) volume (min a ξ₁) ξ₁ := by
      have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 0 (ξ₁ - min a ξ₁) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 := (h0.comp_sub_left ξ₁).symm
      simpa using h1
    have h_r : IntervalIntegrable (fun x₁ : ℝ ↦ (x₁ - ξ₁) ^ (α - 1)) volume ξ₁ (max b ξ₁) := by
      have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 0 (max b ξ₁ - ξ₁) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 := h0.comp_sub_right ξ₁
      simpa using h1
    have h_l' : IntervalIntegrable (fun x₁ : ℝ ↦ |x₁ - ξ₁| ^ (α - 1)) volume (min a ξ₁) ξ₁ := by
      refine h_l.congr_ae ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁)),
        ae_restrict_mem measurableSet_uIoc] with x₁ hx₁ hmem
      rw [Set.uIoc_of_le (min_le_right a ξ₁)] at hmem
      rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne hmem.2 (by simpa using hx₁))), neg_sub]
    have h_r' : IntervalIntegrable (fun x₁ : ℝ ↦ |x₁ - ξ₁| ^ (α - 1)) volume ξ₁ (max b ξ₁) := by
      refine h_r.congr_ae ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ξ₁)),
        ae_restrict_mem measurableSet_uIoc] with x₁ _ hmem
      rw [Set.uIoc_of_le (le_max_right b ξ₁)] at hmem
      rw [abs_of_pos (sub_pos.mpr hmem.1)]
    exact (h_l'.trans h_r').mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le ((min_le_right a ξ₁).trans (le_max_right b ξ₁))]
      exact Set.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hi

/-- Continuity of `deriv γ` on `(a₁, b₁)` from local `α`-Hölder continuity on every compact
subinterval `[c, d] ⊂ (a₁, b₁)`. -/
theorem continuousOn_deriv_of_holder {a₁ b₁ α : ℝ} (hα : 0 < α)
    {γ : ℝ → ℝ}
    (hγ_h : ∀ c d : ℝ, a₁ < c → d < b₁ → ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α) :
    ContinuousOn (deriv γ) (Set.Ioo a₁ b₁) := by
  intro x hx
  set c := (a₁ + x) / 2
  set d := (x + b₁) / 2
  have hc : a₁ < c := by dsimp [c]; linarith [hx.1]
  have hd : d < b₁ := by dsimp [d]; linarith [hx.2]
  have hcx : c < x := by dsimp [c]; linarith [hx.1]
  have hxd : x < d := by dsimp [d]; linarith [hx.2]
  obtain ⟨C, hC_nn, hC⟩ := hγ_h c d hc hd
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ > 0, C * δ ^ α < ε ∧ δ ≤ min (x - c) (d - x) := by
    let δ₀ := min ((ε / (2 * (C + 1))) ^ α⁻¹) (min (x - c) (d - x))
    have hδ₀_pos : 0 < δ₀ := lt_min (Real.rpow_pos_of_pos (by positivity) _)
      (lt_min (sub_pos.mpr hcx) (sub_pos.mpr hxd))
    refine ⟨δ₀, hδ₀_pos, ?_, min_le_right _ _⟩
    have hle : δ₀ ≤ (ε / (2 * (C + 1))) ^ α⁻¹ := min_le_left _ _
    have hpow : δ₀ ^ α ≤ ε / (2 * (C + 1)) := by
      have h1 := Real.rpow_le_rpow hδ₀_pos.le hle hα.le
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at h1
    have h2 : C * δ₀ ^ α ≤ C * (ε / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hpow hC_nn
    have h3 : C * (ε / (2 * (C + 1))) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact h2.trans_lt h3
  refine ⟨δ, hδ_pos, fun y hy hyd ↦ ?_⟩
  have hy_cd : y ∈ Set.Icc c d := by
    rw [Real.dist_eq, abs_lt] at hyd
    exact ⟨by linarith [hδ_lt.2.trans (min_le_left _ _)],
      by linarith [hδ_lt.2.trans (min_le_right _ _)]⟩
  have hx_cd : x ∈ Set.Icc c d := ⟨hcx.le, hxd.le⟩
  have hpow : |y - x| ^ α ≤ δ ^ α :=
    Real.rpow_le_rpow (abs_nonneg _) (by rw [Real.dist_eq] at hyd; exact hyd.le) hα.le
  rw [Real.dist_eq]
  exact (hC y hy_cd x hx_cd).trans_lt ((mul_le_mul_of_nonneg_left hpow hC_nn).trans_lt hδ_lt.1)

private lemma mvt_sub_tangent_bound {γ : ℝ → ℝ} {a₁ b₁ c d ξ₁ α C : ℝ}
    (hac : a₁ < c) (hdb : d < b₁) (hC_nn : 0 ≤ C) (hα : 0 < α)
    (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_h : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α)
    (hξ : ξ₁ ∈ Set.Icc c d) :
    ∀ x ∈ Set.Icc c d, |(γ x - γ ξ₁) - deriv γ ξ₁ * (x - ξ₁)| ≤ C * |x - ξ₁| ^ α * |x - ξ₁| := by
  intro x hx
  set m := deriv γ ξ₁
  let φ : ℝ → ℝ := fun t ↦ γ t - m * t
  have hsub_Ioo : Set.Icc c d ⊆ Set.Ioo a₁ b₁ := fun t ht ↦
    ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hφ_diff : DifferentiableOn ℝ φ (Set.Icc c d) := fun t ht ↦
    ((hγ_diff t (hsub_Ioo ht)).sub ((differentiableAt_id).const_mul m)).differentiableWithinAt
  have hφ_deriv : ∀ t ∈ Set.Icc c d, deriv φ t = deriv γ t - m := fun t ht ↦ by
    have hd := (hγ_diff t (hsub_Ioo ht)).hasDerivAt.sub
      (((hasDerivAt_id t).const_mul m).congr_deriv (mul_one m))
    exact hd.deriv
  have hbd : ∀ a b : ℝ, a ≤ b → a ∈ Set.Icc c d → b ∈ Set.Icc c d →
      (∀ t ∈ Set.Icc a b, |deriv γ t - m| ≤ C * (b - a) ^ α) →
      |φ b - φ a| ≤ (C * (b - a) ^ α) * (b - a) := by
    intro a b hab ha hb hdt
    have hsub_ab : Set.Icc a b ⊆ Set.Icc c d := Set.Icc_subset_Icc ha.1 hb.2
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment (hφ_diff.mono hsub_ab)
      (fun t ht ↦ by
        have ht_cd : t ∈ Set.Icc c d := hsub_ab (Set.Ico_subset_Icc_self ht)
        have hda : DifferentiableAt ℝ φ t :=
          (hγ_diff t (hsub_Ioo ht_cd)).sub (differentiableAt_id.const_mul m)
        rw [hda.derivWithin (uniqueDiffOn_Icc (lt_of_le_of_lt ht.1 ht.2) _
          (Set.Ico_subset_Icc_self ht)), Real.norm_eq_abs, hφ_deriv t ht_cd]
        exact hdt t (Set.Ico_subset_Icc_self ht)) b (Set.right_mem_Icc.mpr hab)
    simpa [Real.norm_eq_abs] using hseg
  rcases le_total ξ₁ x with hle | hge
  · have h_eq : φ x - φ ξ₁ = (γ x - γ ξ₁) - m * (x - ξ₁) := by dsimp [φ]; ring
    rw [← h_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    refine hbd ξ₁ x hle hξ hx fun t ht ↦ ?_
    have h1 := hγ_h t ⟨hξ.1.trans ht.1, ht.2.trans hx.2⟩ ξ₁ hξ
    have h2 : |t - ξ₁| ≤ x - ξ₁ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) h2 hα.le) hC_nn)
  · have h_eq : -(φ ξ₁ - φ x) = (γ x - γ ξ₁) - m * (x - ξ₁) := by dsimp [φ]; ring
    rw [← h_eq, abs_neg, abs_sub_comm x ξ₁, abs_of_nonneg (sub_nonneg.mpr hge)]
    refine hbd x ξ₁ hge hx hξ fun t ht ↦ ?_
    have h1 := hγ_h t ⟨hx.1.trans ht.1, ht.2.trans hξ.2⟩ ξ₁ hξ
    have h2 : |t - ξ₁| ≤ ξ₁ - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]; linarith [ht.1]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) h2 hα.le) hC_nn)

/-- Mean-value Lipschitz bound on `[c, d] ⊂ (a₁, b₁)` for a differentiable function `γ` with
bounded derivative `|deriv γ t| ≤ M`. -/
theorem mvt_lip_bound {γ : ℝ → ℝ} {a₁ b₁ c d : ℝ} (hac : a₁ < c) (hdb : d < b₁)
    {M : ℝ} (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_bd : ∀ t ∈ Set.Icc c d, |deriv γ t| ≤ M) :
    ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |γ x - γ y| ≤ M * |x - y| := by
  have hsub_Ioo : Set.Icc c d ⊆ Set.Ioo a₁ b₁ := fun t ht ↦
    ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hdiff : DifferentiableOn ℝ γ (Set.Icc c d) := fun t ht ↦
    (hγ_diff t (hsub_Ioo ht)).differentiableWithinAt
  have hseg : ∀ a b : ℝ, a ≤ b → a ∈ Set.Icc c d → b ∈ Set.Icc c d → |γ b - γ a| ≤ M * (b - a) :=
    fun a b hab ha hb ↦ by
      have hsub_ab : Set.Icc a b ⊆ Set.Icc c d := Set.Icc_subset_Icc ha.1 hb.2
      have h1 := norm_image_sub_le_of_norm_deriv_le_segment (hdiff.mono hsub_ab)
        (fun t ht ↦ by
          have ht_cd : t ∈ Set.Icc c d := hsub_ab (Set.Ico_subset_Icc_self ht)
          rw [(hγ_diff t (hsub_Ioo ht_cd)).derivWithin (uniqueDiffOn_Icc (lt_of_le_of_lt ht.1 ht.2)
            _ (Set.Ico_subset_Icc_self ht)), Real.norm_eq_abs]
          exact hγ_bd t ht_cd) b (Set.right_mem_Icc.mpr hab)
      simpa [Real.norm_eq_abs] using h1
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (γ x) (γ y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hseg x y hxy hx hy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hseg y x hyx hy hx

/-- Uniform-in-`δ` `O(|x₁ - ξ₁|^{α - 1})` bound on the difference between the graph pullback
`graphK2Ker γ ⟨ξ₁, γ ξ₁ + s δ⟩ x₁` and its tangential linearization `tangK2Ker`. -/
theorem graphK2Ker_sub_tangK2Ker_le {γ : ℝ → ℝ} {a₁ b₁ c d ξ₁ α C s δ x₁ : ℝ}
    (hac : a₁ < c) (hdb : d < b₁) (hC_nn : 0 ≤ C) (hα : 0 < α)
    (hγ_diff : ∀ x ∈ Set.Ioo a₁ b₁, DifferentiableAt ℝ γ x)
    (hγ_h : ∀ x ∈ Set.Icc c d, ∀ y ∈ Set.Icc c d, |deriv γ x - deriv γ y| ≤ C * |x - y| ^ α)
    (hξ : ξ₁ ∈ Set.Icc c d) (hx : x₁ ∈ Set.Icc c d) (hx_ne : x₁ ≠ ξ₁) :
    ‖graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ - tangK2Ker ξ₁ s (deriv γ ξ₁) δ x₁‖ ≤
      ((2 * Real.pi)⁻¹ * (C + (1 + |deriv γ ξ₁|) * C)) * |x₁ - ξ₁| ^ (α - 1) := by
  set m := deriv γ ξ₁
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  set A : ℂ := ((γ x₁ - (γ ξ₁ + s * δ) : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)
  set B : ℂ := ((m * (x₁ - ξ₁) - s * δ : ℝ) : ℂ) + Complex.I * ((x₁ - ξ₁ : ℝ) : ℂ)
  have hAx_ne : A ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [A, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.ofReal_re, Complex.zero_im] at him
    exact hx_ne (sub_eq_zero.mp him)
  have hBx_ne : B ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [B, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.ofReal_re, Complex.zero_im] at him
    exact hx_ne (sub_eq_zero.mp him)
  have hA_norm : |x₁ - ξ₁| ≤ ‖A‖ := by
    have h1 := Complex.abs_im_le_norm A
    simpa [A] using h1
  have hB_norm : |x₁ - ξ₁| ≤ ‖B‖ := by
    have h1 := Complex.abs_im_le_norm B
    simpa [B] using h1
  have hB_sub_A : B - A = ((m * (x₁ - ξ₁) - (γ x₁ - γ ξ₁) : ℝ) : ℂ) := by
    dsimp only [A, B]
    push_cast
    ring
  have h_inv_sub : A⁻¹ - B⁻¹ = (B - A) * (A⁻¹ * B⁻¹) := by
    field_simp [hAx_ne, hBx_ne]
  have h_id : graphK2Ker γ ⟨ξ₁, γ ξ₁ + s * δ⟩ x₁ - tangK2Ker ξ₁ s m δ x₁ =
      (2 * Real.pi : ℂ)⁻¹ *
        ((-Complex.I * (((deriv γ x₁ - m : ℝ) : ℂ)) * A⁻¹) +
          (1 - Complex.I * (m : ℂ)) * (((m * (x₁ - ξ₁) - (γ x₁ - γ ξ₁) : ℝ) : ℂ)) *
            (A⁻¹ * B⁻¹)) := by
    dsimp only [graphK2Ker, tangK2Ker]
    rw [fundamentalKernelDeriv2C_apply]
    have hA_eq : (((⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁ + s * δ⟩ : ℂ).im : ℂ) +
        Complex.I * ((⟨x₁, γ x₁⟩ - ⟨ξ₁, γ ξ₁ + s * δ⟩ : ℂ).re : ℂ)) = A := by
      dsimp only [A]
      simp only [Complex.sub_im, Complex.sub_re]
    rw [hA_eq]
    change (2 * Real.pi : ℂ)⁻¹ * A⁻¹ * (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)) -
      (2 * Real.pi : ℂ)⁻¹ * (1 - Complex.I * (m : ℂ)) * B⁻¹ = _
    calc (2 * Real.pi : ℂ)⁻¹ * A⁻¹ * (1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)) -
          (2 * Real.pi : ℂ)⁻¹ * (1 - Complex.I * (m : ℂ)) * B⁻¹
        = (2 * Real.pi : ℂ)⁻¹ *
            ((-Complex.I * (((deriv γ x₁ : ℝ) : ℂ) - (m : ℂ)) * A⁻¹) +
              (1 - Complex.I * (m : ℂ)) * (A⁻¹ - B⁻¹)) := by ring
      _ = (2 * Real.pi : ℂ)⁻¹ *
            ((-Complex.I * (((deriv γ x₁ - m : ℝ) : ℂ)) * A⁻¹) +
              (1 - Complex.I * (m : ℂ)) * (((m * (x₁ - ξ₁) - (γ x₁ - γ ξ₁) : ℝ) : ℂ)) *
                (A⁻¹ * B⁻¹)) := by
          rw [h_inv_sub, hB_sub_A]; push_cast; ring
  rw [h_id, norm_mul, norm_inv,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]]
  have hpi_inv_nn : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr hpi_pos.le
  have hx_pos : 0 < |x₁ - ξ₁| := abs_pos.mpr (sub_ne_zero.mpr hx_ne)
  have ht1 : ‖-Complex.I * (((deriv γ x₁ - m : ℝ) : ℂ)) * A⁻¹‖ ≤ C * |x₁ - ξ₁| ^ (α - 1) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_inv]
    have h1 := hγ_h x₁ hx ξ₁ hξ
    have h2 : ‖A‖⁻¹ ≤ |x₁ - ξ₁|⁻¹ := inv_anti₀ hx_pos hA_norm
    calc |deriv γ x₁ - m| * ‖A‖⁻¹
        ≤ (C * |x₁ - ξ₁| ^ α) * |x₁ - ξ₁|⁻¹ :=
          mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _))
            (mul_nonneg hC_nn (Real.rpow_nonneg hx_pos.le _))
      _ = C * |x₁ - ξ₁| ^ (α - 1) := by
          rw [Real.rpow_sub hx_pos, Real.rpow_one, div_eq_mul_inv, mul_assoc]
  have ht2 : ‖(1 - Complex.I * (m : ℂ)) * (((m * (x₁ - ξ₁) - (γ x₁ - γ ξ₁) : ℝ) : ℂ)) *
      (A⁻¹ * B⁻¹)‖ ≤ ((1 + |m|) * C) * |x₁ - ξ₁| ^ (α - 1) := by
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have h1m : ‖1 - Complex.I * (m : ℂ)‖ ≤ 1 + |m| :=
      (norm_sub_le _ _).trans (by
        rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
    have hmvt : |m * (x₁ - ξ₁) - (γ x₁ - γ ξ₁)| ≤ C * |x₁ - ξ₁| ^ α * |x₁ - ξ₁| := by
      rw [abs_sub_comm]
      exact mvt_sub_tangent_bound hac hdb hC_nn hα hγ_diff hγ_h hξ x₁ hx
    have h2A : ‖A‖⁻¹ ≤ |x₁ - ξ₁|⁻¹ := inv_anti₀ hx_pos hA_norm
    have h2B : ‖B‖⁻¹ ≤ |x₁ - ξ₁|⁻¹ := inv_anti₀ hx_pos hB_norm
    have hinv_prod : ‖A‖⁻¹ * ‖B‖⁻¹ ≤ |x₁ - ξ₁|⁻¹ * |x₁ - ξ₁|⁻¹ :=
      mul_le_mul h2A h2B (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr hx_pos.le)
    have hmul1 : ‖1 - Complex.I * (m : ℂ)‖ * |m * (x₁ - ξ₁) - (γ x₁ - γ ξ₁)| ≤
        (1 + |m|) * (C * |x₁ - ξ₁| ^ α * |x₁ - ξ₁|) :=
      mul_le_mul h1m hmvt (abs_nonneg _) (by positivity)
    calc ‖1 - Complex.I * (m : ℂ)‖ * |m * (x₁ - ξ₁) - (γ x₁ - γ ξ₁)| * (‖A‖⁻¹ * ‖B‖⁻¹)
        ≤ ((1 + |m|) * (C * |x₁ - ξ₁| ^ α * |x₁ - ξ₁|)) * (|x₁ - ξ₁|⁻¹ * |x₁ - ξ₁|⁻¹) :=
          mul_le_mul hmul1 hinv_prod (by positivity) (by positivity)
      _ = ((1 + |m|) * C) * |x₁ - ξ₁| ^ (α - 1) := by
          rw [Real.rpow_sub hx_pos, Real.rpow_one]
          field_simp [hx_pos.ne']
  have hsum_le : ‖-Complex.I * (((deriv γ x₁ - m : ℝ) : ℂ)) * A⁻¹ +
      (1 - Complex.I * (m : ℂ)) * (((m * (x₁ - ξ₁) - (γ x₁ - γ ξ₁) : ℝ) : ℂ)) * (A⁻¹ * B⁻¹)‖ ≤
      (C + (1 + |m|) * C) * |x₁ - ξ₁| ^ (α - 1) := by
    have := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    linarith
  calc (2 * Real.pi)⁻¹ * ‖_‖
      ≤ (2 * Real.pi)⁻¹ * ((C + (1 + |m|) * C) * |x₁ - ξ₁| ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left hsum_le hpi_inv_nn
    _ = ((2 * Real.pi)⁻¹ * (C + (1 + |m|) * C)) * |x₁ - ξ₁| ^ (α - 1) := by ring

/-- Integrability of `graphK2Ker γ ξ` on any subinterval `[p, q] ⊆ [a, b]` on which the curve
point `⟨x₁, γ x₁⟩` stays away from `ξ`. -/
theorem graphK2Ker_integrableOn_far {γ : ℝ → ℝ} {a b : ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc a b)) (hγ_d_int : IntegrableOn (deriv γ) (Set.Icc a b))
    {p q : ℝ} (hpq : p ≤ q) (ha : a ≤ p) (hb : q ≤ b) {ξ : ℂ}
    (hne : ∀ x₁ ∈ Set.Icc p q, (⟨x₁, γ x₁⟩ : ℂ) ≠ ξ) :
    IntegrableOn (fun x₁ : ℝ ↦ graphK2Ker γ ξ x₁) (Set.Icc p q) := by
  have hsub : Set.Icc p q ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hb
  have hmap : ContinuousOn (fun x₁ : ℝ ↦ (⟨x₁, γ x₁⟩ : ℂ)) (Set.Icc p q) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk (hγ_cont.mono hsub))
  have hc : ContinuousOn (fun x₁ : ℝ ↦ fundamentalKernelDeriv2C (⟨x₁, γ x₁⟩ - ξ))
      (Set.Icc p q) :=
    (continuousOn_fundamentalKernelDeriv2C_sub ξ).comp hmap hne
  have hd : IntegrableOn (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ)) (Set.Icc p q) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).sub
      ((Complex.ofRealCLM.integrable_comp (hγ_d_int.mono_set hsub)).const_mul Complex.I)
  have h_ii : IntervalIntegrable (fun x₁ : ℝ ↦ 1 - Complex.I * ((deriv γ x₁ : ℝ) : ℂ))
      volume p q := (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).2 hd
  have hii_mul := h_ii.continuousOn_mul (by rwa [Set.uIcc_of_le hpq])
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).1 ?_
  exact hii_mul.congr fun x₁ _ ↦ by simp only [graphK2Ker_apply]

end Papers.arxiv_0807_1697

end
