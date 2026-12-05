module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Craig Calcaterra and Axel Boldt,
"Approximating with Gaussians", arXiv:0805.3795 (v1), https://arxiv.org/abs/0805.3795.
Original paper copyright (c) 2008 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_0805_3795.FiniteDifference
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Analytic.IsolatedZeros
import Papers.arxiv_0805_3795.HermiteExpansion
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Translation Flows, Uniform Approximation on Intervals, and Gaussian Signal Synthesis

This module formalizes the geometric control-theoretic flows, interval uniform approximation,
algebraic non-closure, non-density benchmarks, and distributional Gaussian-filter signal synthesis
from Sections 2, 4, and 5 of Craig Calcaterra and Axel Boldt, *Approximating with Gaussians*
(`arXiv:0805.3795v1`):

1. **Flows on `L²(ℝ)` and Lie-bracket commutator limit (§5)**:
   The isometric function translation flow `MeasureTheory.funTranslationFlow` (`F_t(f)(x) = f(x+t)`)
   via `MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv`, vector translation
   `MeasureTheory.vecTranslationFlow` (`G_t(f) = f + t • g`), non-commutativity
   `MeasureTheory.funTranslationFlow_comp_vecTranslationFlow_ne`, cancellation
   `MeasureTheory.funTranslationFlow_vecTranslationFlow_sub`, and the `L²(ℝ)` commutator quotient
   limit `(1 / t ^ 2) • (F_t(G_t(f)) - G_t(F_t(f))) → gaussianDerivLp 1` on `𝓝[≠] 0`
   (`MeasureTheory.tendsto_commutator_funTranslationFlow_vecTranslationFlow`).
2. **Gaussian filter on `L²(ℝ)` and `𝓢'(ℝ, ℂ)`, and short-load-time signal synthesis (§5)**:
   The normalized kernel `Real.gaussianFilterKernel` (`G(x) = (1 / √π) exp (-x ^ 2)`,
   `Real.integral_gaussianFilterKernel`), classical filter `MeasureTheory.gaussianFilter`, Schwartz
   test family `SchwartzMap.gaussianFilterTestFun`, distributional filter
   `TemperedDistribution.gaussianFilterDist` (`𝒲(δ_s)(x) = G(x - s)` via
   `TemperedDistribution.gaussianFilterDist_delta`, agreeing with `gaussianFilter` on `L²(ℝ)` via
   `TemperedDistribution.gaussianFilterDist_coe_Lp`), the `L²(ℝ)` impulse-train response
   `MeasureTheory.gaussianFilterDistLp`, and both the reduction
   `MeasureTheory.exists_gaussianFilter_sum_delta_approx_of_gaussianApprox` and the unconditional
   **Signal Synthesis Corollary** (`MeasureTheory.exists_gaussianFilter_sum_delta_approx`).
3. **Uniform Gaussian approximation on `C[a, b]`, non-algebra structure, and dyadic shifts (§2)**:
   Uniform approximation on `[a, b]` (`ContinuousMap.exists_norm_sub_sum_gaussianTranslate_lt`,
   `Real.exists_uniform_sub_sum_gaussianTranslate_lt_of_continuousOn`), failure of multiplicative
   closure (`Real.not_mul_mem_span_gaussianTranslate`,
   `ContinuousMap.not_mul_mem_span_gaussianTranslate_Icc`), and dyadic step selection
   (`Real.exists_dyadic_mem_Ico`) with unconditional `[0, ε)` and dyadic closed-span density
   (`MeasureTheory.topologicalClosure_span_gaussianTranslateLp_Ico_eq_top`,
   `MeasureTheory.topologicalClosure_span_gaussianTranslateLp_dyadic_eq_top`).
4. **Finite-rank non-density benchmark for phase-shifted exponentials (§4)**:
   Factorization `Complex.sum_Icc_cexp_neg_I_mul_add`, dimension bounds
   `Complex.finrank_span_sum_cexp_neg_I_add_le_one` (`≤ 1` over `ℂ`) and
   `Complex.finrank_real_span_cexp_pm_I_add_le_four` (`≤ 4` over `ℝ`), and non-density in
   `L²([0, 2π], ℂ)` (`MeasureTheory.not_dense_span_cexp_neg_I_add_Lp`).

## Main declarations

* `MeasureTheory.funTranslationFlow`, `MeasureTheory.vecTranslationFlow`,
  `MeasureTheory.funTranslationFlow_comp_vecTranslationFlow_ne`,
  `MeasureTheory.tendsto_commutator_funTranslationFlow_vecTranslationFlow`.
* `Real.gaussianFilterKernel`, `Real.integral_gaussianFilterKernel`,
  `MeasureTheory.gaussianFilter`, `SchwartzMap.gaussianFilterTestFun`.
* `TemperedDistribution.gaussianFilterDist`, `TemperedDistribution.gaussianFilterDist_delta`,
  `TemperedDistribution.gaussianFilterDist_sum_smul_delta`,
  `TemperedDistribution.gaussianFilterDist_coe_Lp`.
* `MeasureTheory.gaussianFilterDistLp`,
  `MeasureTheory.gaussianFilterDistLp_eq_sum_gaussianTranslateLp`,
  `MeasureTheory.exists_gaussianFilter_sum_delta_approx_of_gaussianApprox`,
  `MeasureTheory.exists_gaussianFilter_sum_delta_approx`.
* `ContinuousMap.exists_norm_sub_sum_gaussianTranslate_lt`,
  `Real.exists_uniform_sub_sum_gaussianTranslate_lt_of_continuousOn`,
  `Real.not_mul_mem_span_gaussianTranslate`,
  `ContinuousMap.not_mul_mem_span_gaussianTranslate_Icc`.
* `Real.exists_dyadic_mem_Ico`,
  `MeasureTheory.topologicalClosure_span_gaussianTranslateLp_Ico_eq_top`,
  `MeasureTheory.topologicalClosure_span_gaussianTranslateLp_dyadic_eq_top`.
* `Complex.sum_Icc_cexp_neg_I_mul_add`, `Complex.finrank_span_sum_cexp_neg_I_add_le_one`,
  `Complex.finrank_real_span_cexp_pm_I_add_le_four`,
  `MeasureTheory.not_dense_span_cexp_neg_I_add_Lp`.

## Source correspondence

* Section 2, Remark 4:
  `ContinuousMap.exists_norm_sub_sum_gaussianTranslate_lt`,
  `Real.exists_uniform_sub_sum_gaussianTranslate_lt_of_continuousOn`,
  `Real.not_mul_mem_span_gaussianTranslate`,
  `ContinuousMap.not_mul_mem_span_gaussianTranslate_Icc`.
* Section 2, Remark 5: `Real.exists_dyadic_mem_Ico`,
  `MeasureTheory.topologicalClosure_span_gaussianTranslateLp_Ico_eq_top`,
  `MeasureTheory.topologicalClosure_span_gaussianTranslateLp_dyadic_eq_top`.
* Section 4, non-density remark (lines 1268–1276): `Complex.sum_Icc_cexp_neg_I_mul_add`,
  `Complex.finrank_span_sum_cexp_neg_I_add_le_one`,
  `Complex.finrank_real_span_cexp_pm_I_add_le_four`,
  `MeasureTheory.not_dense_span_cexp_neg_I_add_Lp`.
* Section 5, flows and commutator limit (lines 1380–1402): `MeasureTheory.funTranslationFlow`,
  `MeasureTheory.vecTranslationFlow`,
  `MeasureTheory.funTranslationFlow_comp_vecTranslationFlow_ne`,
  `MeasureTheory.funTranslationFlow_vecTranslationFlow_sub`,
  `MeasureTheory.tendsto_commutator_funTranslationFlow_vecTranslationFlow`.
* Section 5, Gaussian filter and Corollary 9 (lines 1453–1478):
  `Real.gaussianFilterKernel`, `Real.integral_gaussianFilterKernel`,
  `MeasureTheory.gaussianFilter`, `SchwartzMap.gaussianFilterTestFun`,
  `TemperedDistribution.gaussianFilterDist`, `TemperedDistribution.gaussianFilterDist_delta`,
  `TemperedDistribution.gaussianFilterDist_coe_Lp`, `MeasureTheory.gaussianFilterDistLp`,
  `MeasureTheory.exists_gaussianFilter_sum_delta_approx_of_gaussianApprox`,
  `MeasureTheory.exists_gaussianFilter_sum_delta_approx`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Polynomial SchwartzMap Topology

namespace Papers.arxiv_0805_3795

namespace MeasureTheory

/-! ### 1. Function translation flow, vector translation flow, and Lie-bracket commutator limit -/

private lemma add_right_comp_sub_ae (t : ℝ) :
    ((· + t) ∘ (· + -t) : ℝ → ℝ) =ᵐ[volume] id :=
  Filter.Eventually.of_forall fun x ↦ by simp [Function.comp_apply]

/-- The isometric function translation flow `F_t : L²(ℝ) ≃ₗᵢ[ℝ] L²(ℝ)` acting almost everywhere by
`(F_t f)(x) = f(x + t)`. -/
noncomputable def funTranslationFlow (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ
    (measurePreserving_add_right (volume : Measure ℝ) t)
    (measurePreserving_add_right (volume : Measure ℝ) (-t))
    (add_right_comp_sub_ae t)

/-- Explicit `Lp.compMeasurePreserving` representation of `MeasureTheory.funTranslationFlow`. -/
theorem funTranslationFlow_def (t : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    funTranslationFlow t f =
      Lp.compMeasurePreserving (· + t) (measurePreserving_add_right volume t) f :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℝ _ _ _ f

/-- Almost-everywhere pointwise formula `(F_t f)(x) = f(x + t)` for `funTranslationFlow`. -/
theorem coeFn_funTranslationFlow (t : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (funTranslationFlow t f : ℝ → ℝ) =ᵐ[volume] fun x ↦ f (x + t) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- Every function translation flow `F_t` preserves the `L²(ℝ)` norm. -/
@[grind =]
theorem norm_funTranslationFlow (t : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖funTranslationFlow t f‖ = ‖f‖ :=
  (funTranslationFlow t).norm_map f

@[simp, grind =]
theorem funTranslationFlow_zero (f : Lp ℝ 2 (volume : Measure ℝ)) :
    funTranslationFlow 0 f = f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_funTranslationFlow 0 f] with x hx
  simpa using hx

@[simp, grind =]
theorem funTranslationFlow_add (s t : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    funTranslationFlow (s + t) f = funTranslationFlow t (funTranslationFlow s f) := by
  rw [Lp.ext_iff]
  have hshift : ∀ᵐ x : ℝ ∂volume,
      (funTranslationFlow s f : ℝ → ℝ) (x + t) = f (x + t + s) :=
    (measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae_eq_comp
      (coeFn_funTranslationFlow s f)
  filter_upwards [coeFn_funTranslationFlow (s + t) f,
    coeFn_funTranslationFlow t (funTranslationFlow s f), hshift] with x hst ht hs
  rw [hst, ht, hs]
  congr 1
  ring

@[simp, grind =]
theorem funTranslationFlow_symm_apply (t : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (funTranslationFlow t).symm f = funTranslationFlow (-t) f := by
  rw [funTranslationFlow, Lp.compMeasurePreservingₗᵢEquiv_symm_apply, funTranslationFlow_def]

@[simp, grind =]
theorem funTranslationFlow_gaussianTranslateLp (t s : ℝ) :
    funTranslationFlow t (gaussianTranslateLp s) = gaussianTranslateLp (s - t) := by
  rw [Lp.ext_iff]
  have hshift : ∀ᵐ x : ℝ ∂volume,
      (gaussianTranslateLp s : ℝ → ℝ) (x + t) = Real.exp (-(x + t - s) ^ 2) :=
    (measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae_eq_comp
      (coeFn_gaussianTranslateLp s)
  filter_upwards [coeFn_funTranslationFlow t (gaussianTranslateLp s), hshift,
    coeFn_gaussianTranslateLp (s - t)] with x hflow hs hst
  rw [hflow, hs, hst]
  congr 1
  ring

/-- The vector translation flow `G_t(f) := f + t • g` in the direction of `g ∈ L²(ℝ)`. -/
noncomputable def vecTranslationFlow (g : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  f + t • g

/-- Unfolded definition of `MeasureTheory.vecTranslationFlow`. -/
theorem vecTranslationFlow_def (g : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    vecTranslationFlow g t f = f + t • g := by
  rfl

@[simp, grind =]
theorem vecTranslationFlow_apply (g : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    vecTranslationFlow g t f = f + t • g := by
  rfl

/-- At `t = 0`, the vector translation flow acts as the identity on `L²(ℝ)`. -/
@[grind =]
theorem vecTranslationFlow_zero (g f : Lp ℝ 2 (volume : Measure ℝ)) :
    vecTranslationFlow g 0 f = f := by
  rw [vecTranslationFlow_def, zero_smul, add_zero]

/-- One-parameter additive group law `G_{s + t} = G_t ∘ G_s` for `vecTranslationFlow`. -/
@[grind =]
theorem vecTranslationFlow_add (g : Lp ℝ 2 (volume : Measure ℝ)) (s t : ℝ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    vecTranslationFlow g (s + t) f = vecTranslationFlow g t (vecTranslationFlow g s f) := by
  rw [vecTranslationFlow_def, vecTranslationFlow_def, vecTranslationFlow_def, add_smul, add_assoc]

private lemma gaussianTranslateLp_ne_of_ne {s₁ s₂ : ℝ} (hne : s₁ ≠ s₂) :
    gaussianTranslateLp s₁ ≠ gaussianTranslateLp s₂ := by
  intro heq
  have hae : (fun x : ℝ ↦ Real.exp (-(x - s₁) ^ 2)) =ᵐ[volume]
      fun x : ℝ ↦ Real.exp (-(x - s₂) ^ 2) :=
    (coeFn_gaussianTranslateLp s₁).symm.trans (heq ▸ coeFn_gaussianTranslateLp s₂)
  have hcont₁ : Continuous fun x : ℝ ↦ Real.exp (-(x - s₁) ^ 2) := by fun_prop
  have hcont₂ : Continuous fun x : ℝ ↦ Real.exp (-(x - s₂) ^ 2) := by fun_prop
  have hval := congr_fun ((hcont₁.ae_eq_iff_eq volume hcont₂).mp hae) s₁
  simp only [sub_self, zero_pow two_ne_zero, neg_zero, Real.exp_zero] at hval
  have hexp_eq : Real.exp (-(s₁ - s₂) ^ 2) = 1 := hval.symm
  rw [Real.exp_eq_one_iff, neg_eq_zero, sq_eq_zero_iff] at hexp_eq
  exact hne (sub_eq_zero.mp hexp_eq)

/-- Function translation `F_t` and Gaussian vector translation `G_t` do not commute for any
nonzero step `t ≠ 0`: at `f = 0`, `F_t(G_t(0)) = t • gaussianTranslateLp (-t)` whereas
`G_t(F_t(0)) = t • gaussianTranslateLp 0`. -/
theorem funTranslationFlow_comp_vecTranslationFlow_ne {t : ℝ} (ht : t ≠ 0) :
    funTranslationFlow t (vecTranslationFlow (gaussianTranslateLp 0) t 0) ≠
      vecTranslationFlow (gaussianTranslateLp 0) t (funTranslationFlow t 0) := by
  rw [vecTranslationFlow_apply, zero_add, map_smul, funTranslationFlow_gaussianTranslateLp,
    zero_sub, map_zero, vecTranslationFlow_apply, zero_add]
  exact fun heq ↦ gaussianTranslateLp_ne_of_ne (neg_ne_zero.mpr ht) ((smul_right_inj ht).mp heq)

/-- Exact cancellation of `f` in the flow commutator: for every `g, f ∈ L²(ℝ)` and `t : ℝ`,
`F_t(G_t(f)) - G_t(F_t(f)) = t • (F_t(g) - g)`. -/
theorem funTranslationFlow_vecTranslationFlow_sub
    (g : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    funTranslationFlow t (vecTranslationFlow g t f) -
        vecTranslationFlow g t (funTranslationFlow t f) =
      t • (funTranslationFlow t g - g) := by
  rw [vecTranslationFlow_apply, vecTranslationFlow_apply, map_add, map_smul, smul_sub]
  abel

/-- Lie-bracket commutator quotient limit on `L²(ℝ)`: for any `f ∈ L²(ℝ)`,
`(1 / t ^ 2) • (F_t(G_t(f)) - G_t(F_t(f))) → d/dx (e^{-x^2}) = gaussianDerivLp 1` in `L²(ℝ)`
as `t → 0` (`t ≠ 0`), where `G_t` is vector translation along `e^{-x^2}`. -/
theorem tendsto_commutator_funTranslationFlow_vecTranslationFlow
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto
      (fun t : ℝ ↦
        (1 / t ^ 2) •
          (funTranslationFlow t (vecTranslationFlow (gaussianTranslateLp 0) t f) -
            vecTranslationFlow (gaussianTranslateLp 0) t (funTranslationFlow t f)))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (gaussianDerivLp 1)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t₀, ht₀, happrox⟩ := exists_norm_gaussianDerivLp_sub_backward_diff_lt 1 hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) ht₀), self_mem_nhdsWithin]
    with t ht_ball ht_ne
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
  rw [Set.mem_compl_singleton_iff] at ht_ne
  have hneg_ne : -t ≠ 0 := neg_ne_zero.mpr ht_ne
  have hneg_lt : |-t| < t₀ := by rwa [abs_neg]
  have hcomm :
      (1 / t ^ 2) •
          (funTranslationFlow t (vecTranslationFlow (gaussianTranslateLp 0) t f) -
            vecTranslationFlow (gaussianTranslateLp 0) t (funTranslationFlow t f)) =
        ∑ k ∈ Finset.range (1 + 1),
          (((-1 : ℝ) ^ k * (Nat.choose 1 k : ℝ)) / (-t) ^ 1) •
            gaussianTranslateLp ((k : ℝ) * (-t)) := by
    rw [funTranslationFlow_vecTranslationFlow_sub, smul_smul,
      funTranslationFlow_gaussianTranslateLp, zero_sub, Finset.sum_range_succ,
      Finset.sum_range_one]
    have ht_div : (1 / t ^ 2) * t = 1 / t := by field_simp [ht_ne]
    have hc₀ : (1 : ℝ) / -t = -(1 / t) := by field_simp [ht_ne]
    have hc₁ : (-1 : ℝ) / -t = 1 / t := by field_simp [ht_ne]
    rw [ht_div]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one, Nat.cast_zero,
      zero_mul, Nat.choose_self, mul_one, sub_eq_add_neg]
    rw [hc₀, hc₁, smul_add, smul_neg, neg_smul, add_comm]
  rw [dist_comm, dist_eq_norm, hcomm]
  exact happrox (-t) hneg_ne hneg_lt

end MeasureTheory

/-! ### 2. Gaussian filter on `L²(ℝ)` and `𝓢'(ℝ, ℂ)`, and short-load-time signal synthesis -/

namespace Real

/-- The unit-mass Gaussian filter kernel `G(x) := (1 / √π) exp (-x ^ 2)`. -/
noncomputable def gaussianFilterKernel (x : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * Real.exp (-x ^ 2)

/-- Function-level definition of `Real.gaussianFilterKernel`. -/
theorem gaussianFilterKernel_def :
    gaussianFilterKernel = fun x : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) := by
  rfl

@[simp, grind =]
theorem gaussianFilterKernel_apply (x : ℝ) :
    gaussianFilterKernel x = (1 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) := by
  rfl

/-- Evenness `G(-x) = G(x)` of the Gaussian filter kernel. -/
@[grind =]
theorem gaussianFilterKernel_neg (x : ℝ) :
    gaussianFilterKernel (-x) = gaussianFilterKernel x := by
  simp [gaussianFilterKernel_apply]

/-- The Gaussian filter kernel `G(x) = (1 / √π) exp (-x ^ 2)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_gaussianFilterKernel :
    Integrable gaussianFilterKernel volume := by
  have hfun : gaussianFilterKernel =
      fun x : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-(x - 0) ^ 2) := by
    funext x; simp [gaussianFilterKernel_apply]
  rw [hfun]
  exact (integrable_gaussianTranslate 0).const_mul (1 / Real.sqrt Real.pi)

/-- The Gaussian filter kernel `G(x) = (1 / √π) exp (-x ^ 2)` has total integral `1` on `ℝ`. -/
@[grind =]
theorem integral_gaussianFilterKernel :
    (∫ x : ℝ, gaussianFilterKernel x) = 1 := by
  have hfun : (fun x : ℝ ↦ gaussianFilterKernel x) =
      fun x : ℝ ↦ (1 / Real.sqrt Real.pi) * Real.exp (-(1 : ℝ) * x ^ 2) := by
    funext x; simp [gaussianFilterKernel_apply]
  rw [hfun, integral_const_mul, integral_gaussian 1, div_one]
  exact one_div_mul_cancel (Real.sqrt_ne_zero'.mpr Real.pi_pos)

end Real

namespace MeasureTheory

/-- The Gaussian filter (Weierstrass convolution operator)
`𝒲(f)(x) := (1 / √π) ∫ y, f(y) exp (-(y - x) ^ 2) dy` on real functions. -/
noncomputable def gaussianFilter (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * ∫ y : ℝ, f y * Real.exp (-(y - x) ^ 2)

/-- Unfolded definition of `MeasureTheory.gaussianFilter`. -/
theorem gaussianFilter_def (f : ℝ → ℝ) (x : ℝ) :
    gaussianFilter f x = (1 / Real.sqrt Real.pi) * ∫ y : ℝ, f y * Real.exp (-(y - x) ^ 2) := by
  rfl

@[simp, grind =]
theorem gaussianFilter_apply (f : ℝ → ℝ) (x : ℝ) :
    gaussianFilter f x = (1 / Real.sqrt Real.pi) * ∫ y : ℝ, f y * Real.exp (-(y - x) ^ 2) := by
  rfl

/-- Convolution-kernel form `(f * G)(x) = ∫ y, f(y) G(x - y) dy` of
`MeasureTheory.gaussianFilter`. -/
theorem gaussianFilter_eq_integral_mul_kernel (f : ℝ → ℝ) (x : ℝ) :
    gaussianFilter f x = ∫ y : ℝ, f y * Real.gaussianFilterKernel (x - y) := by
  rw [gaussianFilter_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Real.gaussianFilterKernel_apply, show -(y - x) ^ 2 = -(x - y) ^ 2 by ring]
  ring

end MeasureTheory

namespace SchwartzMap

/-- The translated Gaussian Schwartz test function `y ↦ (1 / √π) exp (-(y - x) ^ 2)` in `𝓢(ℝ, ℂ)`
representing the Gaussian filter kernel centered at `x : ℝ`. -/
noncomputable def gaussianFilterTestFun (x : ℝ) : 𝓢(ℝ, ℂ) :=
  ((1 / Real.sqrt Real.pi : ℝ) : ℂ) •
    (SchwartzMap.gaussian (V := ℝ) (b := 1) (by simp)).compSubConstCLM ℂ x

/-- Unfolded definition of `SchwartzMap.gaussianFilterTestFun`. -/
theorem gaussianFilterTestFun_def (x : ℝ) :
    gaussianFilterTestFun x =
      ((1 / Real.sqrt Real.pi : ℝ) : ℂ) •
        (SchwartzMap.gaussian (V := ℝ) (b := 1) (by simp)).compSubConstCLM ℂ x := by
  rfl

@[simp, grind =]
theorem gaussianFilterTestFun_apply (x y : ℝ) :
    gaussianFilterTestFun x y = ((Real.gaussianFilterKernel (y - x) : ℝ) : ℂ) := by
  rw [gaussianFilterTestFun_def, smul_apply, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.gaussian_apply]
  have hnorm_sq : ((‖y - x‖ : ℂ) ^ 2) = (((y - x) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq]
  simp only [smul_eq_mul, Real.gaussianFilterKernel_apply, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg, neg_one_mul]

end SchwartzMap

namespace TemperedDistribution

/-- The Gaussian filter `𝒲(T)(x) := T(y ↦ (1 / √π) exp (-(y - x) ^ 2))` acting on tempered
distributions `T ∈ 𝓢'(ℝ, ℂ)`. -/
noncomputable def gaussianFilterDist (T : 𝓢'(ℝ, ℂ)) (x : ℝ) : ℂ :=
  T (SchwartzMap.gaussianFilterTestFun x)

/-- Unfolded definition of `TemperedDistribution.gaussianFilterDist`. -/
theorem gaussianFilterDist_def (T : 𝓢'(ℝ, ℂ)) (x : ℝ) :
    gaussianFilterDist T x = T (SchwartzMap.gaussianFilterTestFun x) := by
  rfl

@[simp, grind =]
theorem gaussianFilterDist_apply (T : 𝓢'(ℝ, ℂ)) (x : ℝ) :
    gaussianFilterDist T x = T (SchwartzMap.gaussianFilterTestFun x) := by
  rfl

/-- Additivity of `gaussianFilterDist` in the tempered-distribution argument. -/
@[grind =]
theorem gaussianFilterDist_add (T₁ T₂ : 𝓢'(ℝ, ℂ)) (x : ℝ) :
    gaussianFilterDist (T₁ + T₂) x = gaussianFilterDist T₁ x + gaussianFilterDist T₂ x := by
  simp

/-- Complex scalar homogeneity of `gaussianFilterDist` in the tempered-distribution argument. -/
@[grind =]
theorem gaussianFilterDist_smul (c : ℂ) (T : 𝓢'(ℝ, ℂ)) (x : ℝ) :
    gaussianFilterDist (c • T) x = c * gaussianFilterDist T x := by
  simp

/-- Impulse response of the distributional Gaussian filter: feeding `𝒲` a Dirac impulse
`δ_s` yields the shifted Gaussian kernel `G(x - s)`. -/
@[grind =]
theorem gaussianFilterDist_delta (s x : ℝ) :
    gaussianFilterDist (TemperedDistribution.delta s) x =
      ((Real.gaussianFilterKernel (x - s) : ℝ) : ℂ) := by
  rw [gaussianFilterDist_def, TemperedDistribution.delta_apply,
    SchwartzMap.gaussianFilterTestFun_apply, ← Real.gaussianFilterKernel_neg (x - s),
    show -(x - s) = s - x by ring]

/-- Linearity of `gaussianFilterDist` on finite linear combinations of Dirac delta distributions. -/
theorem gaussianFilterDist_sum_smul_delta {ι : Type*} (I : Finset ι) (a : ι → ℂ) (s : ι → ℝ)
    (x : ℝ) :
    gaussianFilterDist (∑ i ∈ I, a i • TemperedDistribution.delta (s i)) x =
      ∑ i ∈ I, a i * ((Real.gaussianFilterKernel (x - s i) : ℝ) : ℂ) := by
  induction I using Finset.cons_induction with
  | empty => simp [gaussianFilterDist_apply]
  | cons i I hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, gaussianFilterDist_add, gaussianFilterDist_smul,
      gaussianFilterDist_delta, ih]

/-- Consistency between the distributional Gaussian filter `TemperedDistribution.gaussianFilterDist`
and the classical integral operator `MeasureTheory.gaussianFilter` on `L²(ℝ)`. -/
theorem gaussianFilterDist_coe_Lp (f : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) :
    gaussianFilterDist
        ((((Lp.memLp f).ofReal (K := ℂ)).toLp fun y : ℝ ↦ ((f y : ℝ) : ℂ)) : 𝓢'(ℝ, ℂ)) x =
      ((MeasureTheory.gaussianFilter f x : ℝ) : ℂ) := by
  let fC : Lp ℂ 2 (volume : Measure ℝ) :=
    ((Lp.memLp f).ofReal (K := ℂ)).toLp fun y : ℝ ↦ ((f y : ℝ) : ℂ)
  change gaussianFilterDist (fC : 𝓢'(ℝ, ℂ)) x = _
  rw [gaussianFilterDist_def, Lp.toTemperedDistribution_apply]
  have hfC_ae : (fC : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ ((f y : ℝ) : ℂ) :=
    MemLp.coeFn_toLp ((Lp.memLp f).ofReal (K := ℂ))
  have hae : (fun y : ℝ ↦ SchwartzMap.gaussianFilterTestFun x y • (fC : ℝ → ℂ) y)
      =ᵐ[volume] fun y : ℝ ↦ ((f y * Real.gaussianFilterKernel (x - y) : ℝ) : ℂ) := by
    filter_upwards [hfC_ae] with y hy
    rw [hy, SchwartzMap.gaussianFilterTestFun_apply, smul_eq_mul,
      ← Real.gaussianFilterKernel_neg (x - y), show -(x - y) = y - x by ring, Complex.ofReal_mul]
    ring
  rw [integral_congr_ae hae, integral_complex_ofReal,
    MeasureTheory.gaussianFilter_eq_integral_mul_kernel]

end TemperedDistribution

namespace MeasureTheory

/-- Every finite real impulse train passed through `TemperedDistribution.gaussianFilterDist` has
real part belonging to `L²(ℝ)`. -/
theorem memLp_re_gaussianFilterDist_sum_delta {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    MemLp (fun x : ℝ ↦
      (TemperedDistribution.gaussianFilterDist
        (∑ n : Fin (N + 1), ((a n : ℝ) : ℂ) • TemperedDistribution.delta ((n : ℝ) * t)) x).re)
      2 volume := by
  have hpt : (fun x : ℝ ↦
      (TemperedDistribution.gaussianFilterDist
        (∑ n : Fin (N + 1), ((a n : ℝ) : ℂ) • TemperedDistribution.delta ((n : ℝ) * t)) x).re) =
      fun x : ℝ ↦ ∑ n : Fin (N + 1),
        (a n / Real.sqrt Real.pi) * Real.exp (-(x - (n : ℝ) * t) ^ 2) := by
    funext x
    rw [TemperedDistribution.gaussianFilterDist_sum_smul_delta]
    simp only [Real.gaussianFilterKernel_apply, ← Complex.ofReal_mul, Complex.re_sum,
      Complex.ofReal_re]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hpt]
  exact memLp_finsetSum Finset.univ fun n _ ↦
    (Real.memLp_gaussianTranslate ((n : ℝ) * t) 2).const_mul (a n / Real.sqrt Real.pi)

/-- The `L²(ℝ)` signal produced by feeding the distributional Gaussian filter `𝒲` a finite impulse
train `∑_{n = 0}^N a_n δ_{n t} ∈ 𝓢'(ℝ, ℂ)` with real weights `a : Fin (N + 1) → ℝ`. -/
noncomputable def gaussianFilterDistLp {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_re_gaussianFilterDist_sum_delta a t).toLp fun x : ℝ ↦
    (TemperedDistribution.gaussianFilterDist
      (∑ n : Fin (N + 1), ((a n : ℝ) : ℂ) • TemperedDistribution.delta ((n : ℝ) * t)) x).re

/-- Explicit `MemLp.toLp` definition of `MeasureTheory.gaussianFilterDistLp`. -/
theorem gaussianFilterDistLp_def {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    gaussianFilterDistLp a t =
      (memLp_re_gaussianFilterDist_sum_delta a t).toLp fun x : ℝ ↦
        (TemperedDistribution.gaussianFilterDist
          (∑ n : Fin (N + 1),
            ((a n : ℝ) : ℂ) • TemperedDistribution.delta ((n : ℝ) * t)) x).re := by
  rfl

/-- Almost-everywhere representative of `MeasureTheory.gaussianFilterDistLp` in terms of
`TemperedDistribution.gaussianFilterDist` evaluated on `∑ a_n δ_{n t}`. -/
theorem coeFn_gaussianFilterDistLp {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    (gaussianFilterDistLp a t : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦
      (TemperedDistribution.gaussianFilterDist
        (∑ n : Fin (N + 1), ((a n : ℝ) : ℂ) • TemperedDistribution.delta ((n : ℝ) * t)) x).re :=
  MemLp.coeFn_toLp (memLp_re_gaussianFilterDist_sum_delta a t)

/-- Exact `L²(ℝ)` identity bridging the filtered impulse train
`𝒲(∑_{n = 0}^N a_n δ_{n t})` and the linear combination of shifted Gaussians
`∑_{n = 0}^N (a_n / √π) • gaussianTranslateLp (n * t)`. -/
@[simp, grind =]
theorem gaussianFilterDistLp_eq_sum_gaussianTranslateLp {N : ℕ} (a : Fin (N + 1) → ℝ) (t : ℝ) :
    gaussianFilterDistLp a t =
      ∑ n : Fin (N + 1), (a n / Real.sqrt Real.pi) • gaussianTranslateLp ((n : ℝ) * t) := by
  rw [Lp.ext_iff]
  have hsum_ae : ⇑(∑ n : Fin (N + 1),
      (a n / Real.sqrt Real.pi) • gaussianTranslateLp ((n : ℝ) * t)) =ᵐ[volume]
      fun x : ℝ ↦ ∑ n : Fin (N + 1),
        (a n / Real.sqrt Real.pi) * Real.exp (-(x - (n : ℝ) * t) ^ 2) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [Filter.eventually_all.mpr fun n : Fin (N + 1) ↦
      (Lp.coeFn_smul (a n / Real.sqrt Real.pi) (gaussianTranslateLp ((n : ℝ) * t))).trans
        ((coeFn_gaussianTranslateLp ((n : ℝ) * t)).const_smul _)] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ ↦ hx n
  filter_upwards [coeFn_gaussianFilterDistLp a t, hsum_ae] with x hlhs hrhs
  rw [hlhs, hrhs, TemperedDistribution.gaussianFilterDist_sum_smul_delta]
  simp only [Real.gaussianFilterKernel_apply, ← Complex.ofReal_mul, Complex.re_sum,
    Complex.ofReal_re]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Any `L²(ℝ)` Gaussian-translate approximation `‖f - ∑_{n = 0}^N c_n e^{-(x - n t)^2}‖ < ε` with
`t * N < τ` immediately yields an impulse-train synthesis
`‖f - 𝒲(∑_{n = 0}^N (c_n √π) δ_{n t})‖ < ε` with load time `< τ`. -/
theorem exists_gaussianFilter_sum_delta_approx_of_gaussianApprox
    {f : Lp ℝ 2 (volume : Measure ℝ)} {ε τ : ℝ} {N : ℕ} {t : ℝ} (ht : 0 < t)
    (hload : t * (N : ℝ) < τ) {c : Fin (N + 1) → ℝ}
    (happrox : ‖f - ∑ n : Fin (N + 1), c n • gaussianTranslateLp ((n : ℝ) * t)‖ < ε) :
    ∃ t' > 0, ∃ N' : ℕ, t' * (N' : ℝ) < τ ∧ ∃ a : Fin (N' + 1) → ℝ,
      ‖f - gaussianFilterDistLp a t'‖ < ε := by
  refine ⟨t, ht, N, hload, fun n ↦ c n * Real.sqrt Real.pi, ?_⟩
  rw [gaussianFilterDistLp_eq_sum_gaussianTranslateLp]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsum : (∑ n : Fin (N + 1),
        ((c n * Real.sqrt Real.pi) / Real.sqrt Real.pi) • gaussianTranslateLp ((n : ℝ) * t)) =
      ∑ n : Fin (N + 1), c n • gaussianTranslateLp ((n : ℝ) * t) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [mul_div_cancel_right₀ (c n) hpi]
  rwa [hsum]

private lemma gaussianDerivLp_eq_gaussianIteratedDerivLp (n : ℕ) :
    gaussianDerivLp n = gaussianIteratedDerivLp n := by
  rw [Lp.ext_iff]
  exact (coeFn_gaussianDerivLp n).trans (coeFn_gaussianIteratedDerivLp n).symm

private lemma exists_small_step_gaussianTranslateLp_approx
    (f : Lp ℝ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ∃ c : Fin (N + 1) → ℝ,
        ‖f - ∑ n : Fin (N + 1), c n • gaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  obtain ⟨M, _, N, _, hN⟩ := exists_hermiteDerivCoeff_indicator_Icc_sum_approx f (half_pos hε)
  let b : ℕ → ℝ := Real.hermiteDerivCoeff (Set.indicator (Set.Icc (-M) M) (f : ℝ → ℝ))
  have hN' : ‖f - ∑ k ∈ Finset.range (N + 1), b k • gaussianDerivLp k‖ < ε / 2 := by
    simpa only [gaussianDerivLp_eq_gaussianIteratedDerivLp] using hN
  let η : ℝ := (ε / 2) / (((N : ℝ) + 1) * ((∑ k ∈ Finset.range (N + 1), |b k|) + 1))
  have hden_pos : 0 < ((N : ℝ) + 1) * ((∑ k ∈ Finset.range (N + 1), |b k|) + 1) :=
    mul_pos (by positivity) (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one)
  have hη : 0 < η := div_pos (half_pos hε) hden_pos
  choose δ hδ_pos hδ_err using fun k : Fin (N + 1) ↦
    exists_norm_gaussianDerivLp_sub_backward_diff_lt (k : ℕ) hη
  let t₀ : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty δ
  have ht₀ : 0 < t₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ_pos k
  refine ⟨N, t₀, ht₀, fun t ht ht_lt ↦ ?_⟩
  let w : ℕ → ℕ → ℝ := fun k n ↦
    if n ≤ k then ((-1 : ℝ) ^ n * (Nat.choose k n : ℝ)) / t ^ k else 0
  let c : Fin (N + 1) → ℝ := fun n ↦ ∑ k ∈ Finset.range (N + 1), b k * w k n
  refine ⟨c, ?_⟩
  have hsum_swap :
      (∑ n : Fin (N + 1), c n • gaussianTranslateLp ((n : ℝ) * t)) =
        ∑ k ∈ Finset.range (N + 1), b k •
          ∑ n ∈ Finset.range (k + 1),
            (((-1 : ℝ) ^ n * (Nat.choose k n : ℝ)) / t ^ k) •
              gaussianTranslateLp ((n : ℝ) * t) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (N + 1), b k * w k n) • gaussianTranslateLp ((n : ℝ) * t))
      (N + 1)]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k + 1 ≤ N + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [Finset.smul_sum, ← Finset.sum_subset (Finset.range_mono hkN)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp only [w, ite_eq_left hnk, mul_smul]
    · intro n _ hnk
      have hgt : ¬ n ≤ k := fun hle ↦ hnk (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
      simp [w, ite_eq_right hgt]
  rw [hsum_swap]
  let S₁ := ∑ k ∈ Finset.range (N + 1), b k • gaussianDerivLp k
  let S₂ := ∑ k ∈ Finset.range (N + 1), b k •
    ∑ n ∈ Finset.range (k + 1),
      (((-1 : ℝ) ^ n * (Nat.choose k n : ℝ)) / t ^ k) • gaussianTranslateLp ((n : ℝ) * t)
  have hdiff_S : ‖S₁ - S₂‖ ≤ ε / 2 := by
    have hsub_eq : S₁ - S₂ = ∑ k : Fin (N + 1), b k •
        (gaussianDerivLp k - ∑ n ∈ Finset.range ((k : ℕ) + 1),
          (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) •
            gaussianTranslateLp ((n : ℝ) * t)) := by
      dsimp [S₁, S₂]
      rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
    rw [hsub_eq]
    have hterm_le : ∀ k : Fin (N + 1),
        ‖b k • (gaussianDerivLp k - ∑ n ∈ Finset.range ((k : ℕ) + 1),
          (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) •
            gaussianTranslateLp ((n : ℝ) * t))‖ ≤
          ((∑ j ∈ Finset.range (N + 1), |b j|) + 1) * η := by
      intro k
      rw [norm_smul, Real.norm_eq_abs]
      have ht_δ : |t| < δ k := ht_lt.trans_le (Finset.inf'_le δ (Finset.mem_univ k))
      have herr := (hδ_err k t ht ht_δ).le
      have hbk_le : |b k| ≤ (∑ j ∈ Finset.range (N + 1), |b j|) + 1 := by
        have hmem : (k : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr k.isLt
        linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (b j)) hmem]
      exact mul_le_mul hbk_le herr (norm_nonneg _) (by positivity)
    calc
      ‖∑ k : Fin (N + 1), b k • (gaussianDerivLp k - ∑ n ∈ Finset.range ((k : ℕ) + 1),
          (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) •
            gaussianTranslateLp ((n : ℝ) * t))‖
        ≤ ∑ k : Fin (N + 1), ‖b k • (gaussianDerivLp k - ∑ n ∈ Finset.range ((k : ℕ) + 1),
            (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) •
              gaussianTranslateLp ((n : ℝ) * t))‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (N + 1), ((∑ j ∈ Finset.range (N + 1), |b j|) + 1) * η :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = (((N : ℝ) + 1) * ((∑ j ∈ Finset.range (N + 1), |b j|) + 1)) * η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, mul_assoc]
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hden_pos.ne'
  have htri : ‖f - S₂‖ ≤ ‖f - S₁‖ + ‖S₁ - S₂‖ := by
    rw [show f - S₂ = (f - S₁) + (S₁ - S₂) by abel]
    exact norm_add_le _ _
  linarith

/-- **Universal signal synthesis with arbitrarily short load time**: for any target `f ∈ L²(ℝ)`,
tolerance `ε > 0`, and load-time bound `τ > 0`, there exist a positive impulse spacing `t > 0`, a
finite order `N : ℕ` satisfying `t * N < τ`, and real impulse weights `a : Fin (N + 1) → ℝ` such
that `‖f - 𝒲(∑_{n = 0}^N a_n δ_{n t})‖ < ε`. -/
theorem exists_gaussianFilter_sum_delta_approx
    (f : Lp ℝ 2 (volume : Measure ℝ)) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ t > 0, ∃ N : ℕ, t * (N : ℝ) < τ ∧ ∃ a : Fin (N + 1) → ℝ,
      ‖f - gaussianFilterDistLp a t‖ < ε := by
  obtain ⟨N, t₀, ht₀, happrox⟩ := exists_small_step_gaussianTranslateLp_approx f hε
  let t_max : ℝ := min t₀ (τ / ((N : ℝ) + 1))
  have ht_max_pos : 0 < t_max := lt_min ht₀ (div_pos hτ (by positivity))
  let t : ℝ := t_max / 2
  have ht_pos : 0 < t := half_pos ht_max_pos
  have ht_lt_max : t < t_max := half_lt_self ht_max_pos
  have ht_lt_t₀ : |t| < t₀ := by
    rw [abs_of_pos ht_pos]
    exact ht_lt_max.trans_le (min_le_left _ _)
  have hload : t * (N : ℝ) < τ := by
    have ht_lt_div : t < τ / ((N : ℝ) + 1) := ht_lt_max.trans_le (min_le_right _ _)
    have hmul := mul_lt_mul_of_pos_right ht_lt_div (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    rw [div_mul_cancel₀ τ (by positivity)] at hmul
    nlinarith [ht_pos]
  obtain ⟨c, hc⟩ := happrox t ht_pos.ne' ht_lt_t₀
  exact exists_gaussianFilter_sum_delta_approx_of_gaussianApprox ht_pos hload hc

end MeasureTheory

/-! ### 3. Uniform approximation on `C[a, b]`, non-algebra structure, and dyadic shifts (§2) -/

namespace Real

private lemma exists_monomial_mul_gaussian_eq_sum_iteratedDeriv :
    ∀ m : ℕ, ∃ b : ℕ → ℝ, ∀ x : ℝ,
      x ^ m * Real.exp (-x ^ 2) =
        ∑ k ∈ Finset.range (m + 1),
          b k * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let Q : Polynomial ℝ := TauCeti.hermiteDilated m
    have hdeg_Q : Q.degree = (m : WithBot ℕ) := TauCeti.degree_hermiteDilated m
    have hnat_Q : Q.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hdeg_Q
    have hlead_ne : Q.coeff m ≠ 0 := by
      rw [← hnat_Q]
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_degree_gt (n := ⊥)
        (by rw [hdeg_Q]; exact WithBot.bot_lt_coe m))
    let c_m : ℝ := (-1 : ℝ) ^ m * (Real.sqrt 2) ^ m * Q.coeff m
    have hcm_ne : c_m ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num))
        (pow_ne_zero m (Real.sqrt_ne_zero'.mpr (by norm_num)))) hlead_ne
    have hderiv_eq : ∀ x : ℝ,
        iteratedDeriv m (fun y : ℝ ↦ Real.exp (-y ^ 2)) x =
          c_m * (x ^ m * Real.exp (-x ^ 2)) +
            ∑ j ∈ Finset.range m,
              ((-1 : ℝ) ^ m * (Real.sqrt 2) ^ m * Q.coeff j) *
                (x ^ j * Real.exp (-x ^ 2)) := by
      intro x
      rw [iteratedDeriv_exp_neg_sq, ← TauCeti.eval_hermiteDilated,
        show TauCeti.hermiteDilated m = Q from rfl,
        Q.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hnat_Q)), Finset.sum_range_succ]
      simp only [c_m]
      calc
        (-1 : ℝ) ^ m * √2 ^ m *
            ((∑ j ∈ Finset.range m, Q.coeff j * x ^ j) + Q.coeff m * x ^ m) * Real.exp (-x ^ 2)
          = (-1 : ℝ) ^ m * √2 ^ m * Q.coeff m * (x ^ m * Real.exp (-x ^ 2)) +
              ((-1 : ℝ) ^ m * √2 ^ m * Real.exp (-x ^ 2)) *
                ∑ j ∈ Finset.range m, Q.coeff j * x ^ j := by ring
        _ = (-1 : ℝ) ^ m * √2 ^ m * Q.coeff m * (x ^ m * Real.exp (-x ^ 2)) +
              ∑ j ∈ Finset.range m,
                ((-1 : ℝ) ^ m * √2 ^ m * Q.coeff j) * (x ^ j * Real.exp (-x ^ 2)) := by
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    choose β hβ using fun j : Fin m ↦ ih j j.isLt
    let b : ℕ → ℝ := fun k ↦
      (if k = m then 1 / c_m else 0) -
        (1 / c_m) * ∑ j : Fin m,
          if k ≤ (j : ℕ) then
            ((-1 : ℝ) ^ m * (Real.sqrt 2) ^ m * Q.coeff j) * β j k
          else 0
    refine ⟨b, fun x ↦ ?_⟩
    have hsolve : x ^ m * Real.exp (-x ^ 2) =
        (1 / c_m) * iteratedDeriv m (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
          (1 / c_m) * ∑ j : Fin m,
            ((-1 : ℝ) ^ m * (Real.sqrt 2) ^ m * Q.coeff j) *
              (x ^ (j : ℕ) * Real.exp (-x ^ 2)) := by
      have hd := hderiv_eq x
      rw [← Fin.sum_univ_eq_sum_range] at hd
      rw [hd]; field_simp [hcm_ne]; ring
    rw [hsolve]
    have hterm_top : (1 / c_m) * iteratedDeriv m (fun y : ℝ ↦ Real.exp (-y ^ 2)) x =
        ∑ k ∈ Finset.range (m + 1),
          (if k = m then 1 / c_m else 0) *
            iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm]
      · simp
    have hterm_low :
        (∑ j : Fin m,
          ((-1 : ℝ) ^ m * (Real.sqrt 2) ^ m * Q.coeff j) *
            (x ^ (j : ℕ) * Real.exp (-x ^ 2))) =
        ∑ k ∈ Finset.range (m + 1),
          (∑ j : Fin m,
            if k ≤ (j : ℕ) then
              ((-1 : ℝ) ^ m * (Real.sqrt 2) ^ m * Q.coeff j) * β j k
            else 0) * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
      calc
        (∑ j : Fin m,
            ((-1 : ℝ) ^ m * (Real.sqrt 2) ^ m * Q.coeff j) *
              (x ^ (j : ℕ) * Real.exp (-x ^ 2)))
          = ∑ j : Fin m, ∑ k ∈ Finset.range (m + 1),
              (if k ≤ (j : ℕ) then
                ((-1 : ℝ) ^ m * (Real.sqrt 2) ^ m * Q.coeff j) * β j k
              else 0) * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hβ j x, Finset.mul_sum]
            have hjm : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (le_of_lt j.isLt)
            rw [← Finset.sum_subset (Finset.range_mono hjm)]
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkj : k ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              simp only [ite_eq_left hkj]; ring
            · intro k _ hkj
              have hnot : ¬ k ≤ (j : ℕ) :=
                fun hle ↦ hkj (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
              simp [ite_eq_right hnot]
        _ = ∑ k ∈ Finset.range (m + 1),
              (∑ j : Fin m,
                if k ≤ (j : ℕ) then
                  ((-1 : ℝ) ^ m * (Real.sqrt 2) ^ m * Q.coeff j) * β j k
                else 0) * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hterm_top, hterm_low, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [b]; ring

private lemma exists_poly_mul_gaussian_eq_sum_iteratedDeriv (P : ℝ[X]) :
    ∃ b : Fin (P.natDegree + 1) → ℝ, ∀ x : ℝ,
      P.eval x * Real.exp (-x ^ 2) =
        ∑ k : Fin (P.natDegree + 1),
          b k * iteratedDeriv (k : ℕ) (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
  let d := P.natDegree
  choose β hβ using fun m : Fin (d + 1) ↦ exists_monomial_mul_gaussian_eq_sum_iteratedDeriv m
  refine ⟨fun k ↦ ∑ m : Fin (d + 1), if (k : ℕ) ≤ (m : ℕ) then P.coeff m * β m k else 0,
    fun x ↦ ?_⟩
  rw [P.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  calc
    (∑ m : Fin (d + 1), P.coeff m * x ^ (m : ℕ) * Real.exp (-x ^ 2))
      = ∑ m : Fin (d + 1), ∑ k : Fin (d + 1),
          (if (k : ℕ) ≤ (m : ℕ) then P.coeff m * β m k else 0) *
            iteratedDeriv (k : ℕ) (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_assoc, hβ m x, Finset.mul_sum, Fin.sum_univ_eq_sum_range
          (fun k : ℕ ↦ (if k ≤ (m : ℕ) then P.coeff m * β m k else 0) *
            iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x) (d + 1)]
        have hmd : (m : ℕ) + 1 ≤ d + 1 := Nat.succ_le_succ (Fin.le_last m)
        rw [← Finset.sum_subset (Finset.range_mono hmd)]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ (m : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [ite_eq_left hkm]; ring
        · intro k _ hkm
          have hnot : ¬ k ≤ (m : ℕ) :=
            fun hle ↦ hkm (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
          simp [ite_eq_right hnot]
    _ = ∑ k : Fin (d + 1),
          (∑ m : Fin (d + 1), if (k : ℕ) ≤ (m : ℕ) then P.coeff m * β m k else 0) *
            iteratedDeriv (k : ℕ) (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm

/-- Unbundled uniform approximation on `[a, b]`: for any interval `[a, b]`, any function
`f : ℝ → ℝ` continuous on `[a, b]`, and any tolerance `ε > 0`, there exist `N : ℕ` and `t₀ > 0`
such that for every nonzero step `t ≠ 0` with `|t| < t₀`, some linear combination of shifted
Gaussians `∑_{n = 0}^N c_n exp (-(x - n t)^2)` approximates `f` uniformly to within `ε` on
`[a, b]`. -/
theorem exists_uniform_sub_sum_gaussianTranslate_lt_of_continuousOn
    (a b : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ∃ c : Fin (N + 1) → ℝ, ∀ x ∈ Set.Icc a b,
        |f x - ∑ n : Fin (N + 1), c n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| < ε := by
  have hg_cont : ContinuousOn (fun x : ℝ ↦ Real.exp (x ^ 2) * f x) (Set.Icc a b) :=
    (Real.continuous_exp.comp (continuous_id.pow 2)).continuousOn.mul hf
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b
    (fun x : ℝ ↦ Real.exp (x ^ 2) * f x) hg_cont (ε / 2) (half_pos hε)
  let N := P.natDegree
  obtain ⟨β, hβ⟩ := exists_poly_mul_gaussian_eq_sum_iteratedDeriv P
  let η : ℝ := (ε / 2) / (((N : ℝ) + 1) * ((∑ k : Fin (N + 1), |β k|) + 1))
  have hden_pos : 0 < ((N : ℝ) + 1) * ((∑ k : Fin (N + 1), |β k|) + 1) :=
    mul_pos (by positivity) (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one)
  have hη : 0 < η := div_pos (half_pos hε) hden_pos
  choose δ hδ_pos hδ_err using fun k : Fin (N + 1) ↦
    exists_uniform_iteratedDeriv_gaussian_sub_backward_diff_lt (k : ℕ) hη
  let t₀ : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty δ
  have ht₀ : 0 < t₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ_pos k
  refine ⟨N, t₀, ht₀, fun t ht ht_lt ↦ ?_⟩
  let w : Fin (N + 1) → Fin (N + 1) → ℝ := fun k n ↦
    if (n : ℕ) ≤ (k : ℕ) then
      (((-1 : ℝ) ^ (n : ℕ) * (Nat.choose (k : ℕ) (n : ℕ) : ℝ)) / t ^ (k : ℕ))
    else 0
  let c : Fin (N + 1) → ℝ := fun n ↦ ∑ k : Fin (N + 1), β k * w k n
  refine ⟨c, fun x hx ↦ ?_⟩
  have hfP : |f x - P.eval x * Real.exp (-x ^ 2)| < ε / 2 := by
    have hPx := hP x hx
    have hexp_le : Real.exp (-x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hid : f x - P.eval x * Real.exp (-x ^ 2) =
        (Real.exp (x ^ 2) * f x - P.eval x) * Real.exp (-x ^ 2) := by
      have hcancel : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        f x - P.eval x * Real.exp (-x ^ 2)
          = f x * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) - P.eval x * Real.exp (-x ^ 2) := by
              rw [hcancel, mul_one]
        _ = (Real.exp (x ^ 2) * f x - P.eval x) * Real.exp (-x ^ 2) := by ring
    rw [hid, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    calc
      |P.eval x - Real.exp (x ^ 2) * f x| * Real.exp (-x ^ 2)
        ≤ |P.eval x - Real.exp (x ^ 2) * f x| * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
      _ < ε / 2 := by rw [mul_one]; exact hPx
  have hsum_swap :
      (∑ n : Fin (N + 1), c n * Real.exp (-(x - (n : ℝ) * t) ^ 2)) =
        ∑ k : Fin (N + 1), β k *
          ∑ n ∈ Finset.range ((k : ℕ) + 1),
            (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) *
              Real.exp (-(x - (n : ℝ) * t) ^ 2) := by
    dsimp [c]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun n : ℕ ↦ β k * (if n ≤ (k : ℕ) then
        (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) else 0) *
        Real.exp (-(x - (n : ℝ) * t) ^ 2)) (N + 1)]
    have hkN : (k : ℕ) + 1 ≤ N + 1 := Nat.succ_le_succ (Fin.le_last k)
    rw [← Finset.sum_subset (Finset.range_mono hkN)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnk : n ≤ (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp only [ite_eq_left hnk]; ring
    · intro n _ hnk
      have hnot : ¬ n ≤ (k : ℕ) :=
        fun hle ↦ hnk (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hle))
      simp [ite_eq_right hnot]
  have hdiff_le :
      |P.eval x * Real.exp (-x ^ 2) -
          ∑ n : Fin (N + 1), c n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ≤ ε / 2 := by
    rw [hβ x, hsum_swap, ← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin (N + 1),
        |β k * iteratedDeriv (k : ℕ) (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
          β k * ∑ n ∈ Finset.range ((k : ℕ) + 1),
            (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) *
              Real.exp (-(x - (n : ℝ) * t) ^ 2)| ≤
          ((∑ j : Fin (N + 1), |β j|) + 1) * η := by
      intro k
      rw [← mul_sub, abs_mul]
      have ht_δ : |t| < δ k := ht_lt.trans_le (Finset.inf'_le δ (Finset.mem_univ k))
      have herr := (hδ_err k t ht ht_δ x).le
      have hβ_le : |β k| ≤ (∑ j : Fin (N + 1), |β j|) + 1 := by
        linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (β j)) (Finset.mem_univ k)]
      exact mul_le_mul hβ_le herr (abs_nonneg _) (by positivity)
    calc
      |∑ k : Fin (N + 1), (β k * iteratedDeriv (k : ℕ) (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
          β k * ∑ n ∈ Finset.range ((k : ℕ) + 1),
            (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) *
              Real.exp (-(x - (n : ℝ) * t) ^ 2))|
        ≤ ∑ k : Fin (N + 1),
            |β k * iteratedDeriv (k : ℕ) (fun y : ℝ ↦ Real.exp (-y ^ 2)) x -
              β k * ∑ n ∈ Finset.range ((k : ℕ) + 1),
                (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) *
                  Real.exp (-(x - (n : ℝ) * t) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (N + 1), ((∑ j : Fin (N + 1), |β j|) + 1) * η :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (((N : ℝ) + 1) * ((∑ j : Fin (N + 1), |β j|) + 1)) * η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, mul_assoc]
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hden_pos.ne'
  set Sx := ∑ n : Fin (N + 1), c n * Real.exp (-(x - (n : ℝ) * t) ^ 2)
  have htri : |f x - Sx| ≤ |f x - P.eval x * Real.exp (-x ^ 2)| +
      |P.eval x * Real.exp (-x ^ 2) - Sx| := by
    rw [show f x - Sx = (f x - P.eval x * Real.exp (-x ^ 2)) +
      (P.eval x * Real.exp (-x ^ 2) - Sx) by ring]
    exact abs_add_le _ _
  linarith

end Real

namespace ContinuousMap

/-- Bundled `C([a, b], ℝ)` supremum-norm approximation by shifted Gaussians: for any `a b : ℝ`,
any continuous map `f : C(Set.Icc a b, ℝ)`, and any `ε > 0`, there exist `N : ℕ` and `t₀ > 0` such
that for every `t ≠ 0` with `|t| < t₀`, some linear combination of translated Gaussians
approximates `f` within `< ε` in `C(Set.Icc a b, ℝ)`. -/
theorem exists_norm_sub_sum_gaussianTranslate_lt
    (a b : ℝ) (f : C(Set.Icc a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ∃ c : Fin (N + 1) → ℝ,
        ‖f - ∑ n : Fin (N + 1), c n •
          (⟨fun x : Set.Icc a b ↦ Real.exp (-((x : ℝ) - (n : ℝ) * t) ^ 2),
            by fun_prop⟩ : C(Set.Icc a b, ℝ))‖ < ε := by
  let f_ext : ℝ → ℝ := fun x ↦
    if hab : a ≤ b then
      f ⟨min (max x a) b, le_min (le_max_right x a) hab, min_le_right _ b⟩
    else 0
  have hf_ext_cont : Continuous f_ext := by
    by_cases hab : a ≤ b
    · rw [show f_ext = fun x : ℝ ↦
          f ⟨min (max x a) b, le_min (le_max_right x a) hab, min_le_right _ b⟩ by
        funext x; simp [f_ext, hab]]
      exact f.continuous.comp
        (((continuous_id.max continuous_const).min continuous_const).subtype_mk _)
    · rw [show f_ext = fun _ : ℝ ↦ 0 by funext x; simp [f_ext, hab]]
      exact continuous_const
  obtain ⟨N, t₀, ht₀, happrox⟩ :=
    Real.exists_uniform_sub_sum_gaussianTranslate_lt_of_continuousOn a b
      hf_ext_cont.continuousOn hε
  refine ⟨N, t₀, ht₀, fun t ht ht_lt ↦ ?_⟩
  obtain ⟨c, hc⟩ := happrox t ht ht_lt
  refine ⟨c, (ContinuousMap.norm_lt_iff _ hε).mpr fun x ↦ ?_⟩
  have hab : a ≤ b := x.2.1.trans x.2.2
  have hf_val : f_ext (x : ℝ) = f x := by
    dsimp [f_ext]; rw [dite_eq_left hab]; congr 1; ext; simp [max_eq_left x.2.1, min_eq_left x.2.2]
  have hpt := hc (x : ℝ) x.2
  rw [hf_val] at hpt
  simpa only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul, Real.norm_eq_abs] using hpt

end ContinuousMap

namespace Real

/-- The product of `e^{-x^2}` with itself, `x ↦ e^{-2 x^2}`, does not belong to the linear span of
all fixed-variance Gaussian translates `{x ↦ e^{-(x - s)^2} | s : ℝ}` (so linear combinations of
Gaussians with a single variance do not form an algebra and the Stone–Weierstrass theorem does not
apply). -/
theorem not_mul_mem_span_gaussianTranslate :
    (fun x : ℝ ↦ gaussianFun x * gaussianFun x) ∉
      Submodule.span ℝ (Set.range fun s : ℝ ↦ fun x : ℝ ↦ Real.exp (-(x - s) ^ 2)) := by
  classical
  intro hmem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, hc⟩ := hmem
  rcases Finset.eq_empty_or_nonempty c.support with hempty | hne
  · have hzero := congr_fun hc 0
    simp only [Finsupp.sum, hempty, Finset.sum_empty, Pi.zero_apply, gaussianFun_apply, pow_two,
      mul_zero, neg_zero, Real.exp_zero, one_mul, zero_ne_one] at hzero
  · let s_max : ℝ := c.support.max' hne
    have hs_mem : s_max ∈ c.support := Finset.max'_mem c.support hne
    have hc_ne : c s_max ≠ 0 := Finsupp.mem_support_iff.mp hs_mem
    have hpt_eq : ∀ x : ℝ,
        Real.exp ((x - s_max) ^ 2) * (gaussianFun x * gaussianFun x) =
          c s_max + ∑ s ∈ c.support.erase s_max,
            c s * Real.exp (2 * (s - s_max) * x + (s_max ^ 2 - s ^ 2)) := by
      intro x
      have hval := congr_arg (fun y : ℝ ↦ Real.exp ((x - s_max) ^ 2) * y) (congr_fun hc x)
      dsimp only [Finsupp.sum] at hval
      rw [Finset.sum_apply, Finset.mul_sum, ← Finset.add_sum_erase _ _ hs_mem] at hval
      simp only [Pi.smul_apply, smul_eq_mul] at hval
      rw [← hval]
      congr 1
      · have hcancel : Real.exp ((x - s_max) ^ 2) * Real.exp (-(x - s_max) ^ 2) = 1 := by
          rw [← Real.exp_add]; simp
        calc
          Real.exp ((x - s_max) ^ 2) * (c s_max * Real.exp (-(x - s_max) ^ 2))
            = c s_max * (Real.exp ((x - s_max) ^ 2) * Real.exp (-(x - s_max) ^ 2)) := by ring
          _ = c s_max := by rw [hcancel, mul_one]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hexp : Real.exp ((x - s_max) ^ 2) * Real.exp (-(x - s) ^ 2) =
            Real.exp (2 * (s - s_max) * x + (s_max ^ 2 - s ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp ((x - s_max) ^ 2) * (c s * Real.exp (-(x - s) ^ 2))
            = c s * (Real.exp ((x - s_max) ^ 2) * Real.exp (-(x - s) ^ 2)) := by ring
          _ = c s * Real.exp (2 * (s - s_max) * x + (s_max ^ 2 - s ^ 2)) := by rw [hexp]
    have hlhs_zero :
        Tendsto (fun x : ℝ ↦ Real.exp ((x - s_max) ^ 2) * (gaussianFun x * gaussianFun x))
          atTop (𝓝 0) := by
      have hrew : (fun x : ℝ ↦ Real.exp ((x - s_max) ^ 2) * (gaussianFun x * gaussianFun x)) =
          fun x : ℝ ↦ Real.exp (-((x + s_max) ^ 2 + (-2 * s_max ^ 2))) := by
        funext x; rw [gaussianFun_apply, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hrew]
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_id.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds
    have hrhs_lim :
        Tendsto (fun x : ℝ ↦ c s_max + ∑ s ∈ c.support.erase s_max,
          c s * Real.exp (2 * (s - s_max) * x + (s_max ^ 2 - s ^ 2)))
          atTop (𝓝 (c s_max)) := by
      suffices hsum_zero :
          ∀ S : Finset ℝ, S ⊆ c.support.erase s_max →
            Tendsto (fun x : ℝ ↦ ∑ s ∈ S,
              c s * Real.exp (2 * (s - s_max) * x + (s_max ^ 2 - s ^ 2)))
              atTop (𝓝 0) by
        simpa only [add_zero] using tendsto_const_nhds.add
          (hsum_zero (c.support.erase s_max) Finset.Subset.rfl)
      intro S hS
      induction S using Finset.cons_induction with
      | empty => simp
      | cons s S hsnot ih =>
        have hs_er : s ∈ c.support.erase s_max := hS (Finset.mem_cons_self s S)
        have hs_lt : s < s_max := lt_of_le_of_ne
          (Finset.le_max' c.support s (Finset.mem_of_mem_erase hs_er))
          (Finset.ne_of_mem_erase hs_er)
        have hexp_zero :
            Tendsto (fun x : ℝ ↦ Real.exp (2 * (s - s_max) * x + (s_max ^ 2 - s ^ 2)))
              atTop (𝓝 0) := by
          rw [show (fun x : ℝ ↦ Real.exp (2 * (s - s_max) * x + (s_max ^ 2 - s ^ 2))) =
              fun x : ℝ ↦ Real.exp (-((2 * (s_max - s)) * x + (s ^ 2 - s_max ^ 2))) by
            funext x; congr 1; ring]
          exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
            ((tendsto_id.const_mul_atTop (by linarith)).atTop_add tendsto_const_nhds)
        have hterm_zero :
            Tendsto (fun x : ℝ ↦ c s * Real.exp (2 * (s - s_max) * x + (s_max ^ 2 - s ^ 2)))
              atTop (𝓝 0) := by
          simpa only [mul_zero] using hexp_zero.const_mul (c s)
        simpa only [Finset.sum_cons, add_zero] using
          hterm_zero.add (ih ((Finset.subset_cons _).trans hS))
    exact hc_ne (tendsto_nhds_unique hrhs_lim (hlhs_zero.congr hpt_eq))

end Real

namespace ContinuousMap

/-- On any non-degenerate interval `[a, b]` (`a < b`), the restriction of `x ↦ e^{-2 x^2}` to
`[a, b]` does not belong to the `C([a, b], ℝ)`-span of `{x ↦ e^{-(x - s)^2} | s : ℝ}` (so the
span is not a subalgebra of `C([a, b], ℝ)`). -/
theorem not_mul_mem_span_gaussianTranslate_Icc {a b : ℝ} (hab : a < b) :
    (⟨fun x : Set.Icc a b ↦ Real.gaussianFun (x : ℝ) * Real.gaussianFun (x : ℝ),
        (Real.continuous_gaussianFun.comp continuous_subtype_val).mul
          (Real.continuous_gaussianFun.comp continuous_subtype_val)⟩ : C(Set.Icc a b, ℝ)) ∉
      Submodule.span ℝ (Set.range fun s : ℝ ↦
        (⟨fun x : Set.Icc a b ↦ Real.exp (-((x : ℝ) - s) ^ 2), by fun_prop⟩ :
          C(Set.Icc a b, ℝ))) := by
  classical
  intro hmem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, hc⟩ := hmem
  let f : ℝ → ℝ := fun x ↦ Real.gaussianFun x * Real.gaussianFun x
  let g : ℝ → ℝ := fun x ↦ c.sum fun s r ↦ r * Real.exp (-(x - s) ^ 2)
  have hf_an : AnalyticOnNhd ℝ f Set.univ := by
    intro x _
    have hg1 : AnalyticAt ℝ Real.gaussianFun x := by
      rw [Real.gaussianFun_def]
      fun_prop
    exact hg1.mul hg1
  have hg_an : AnalyticOnNhd ℝ g Set.univ := by
    intro x _
    dsimp [g, Finsupp.sum]
    fun_prop
  let z₀ : ℝ := (a + b) / 2
  have hz₀_mem : z₀ ∈ Set.Ioo a b := ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
  have hfreq : ∃ᶠ x in 𝓝[≠] z₀, f x = g x := by
    have hev : ∀ᶠ x in 𝓝[≠] z₀, f x = g x := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hz₀_mem)] with x hx
      have hx_icc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
      have hpt := congr_arg (fun φ : C(Set.Icc a b, ℝ) ↦ φ ⟨x, hx_icc⟩) hc
      simpa [f, g, Finsupp.sum] using hpt.symm
    exact hev.frequently
  have hfg : f = g := hf_an.eq_of_frequently_eq hg_an hfreq
  apply Real.not_mul_mem_span_gaussianTranslate
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨c, ?_⟩
  ext x
  simpa [f, g, Finsupp.sum] using (congr_fun hfg x).symm

end ContinuousMap

namespace Real

/-- Dyadic step selection: for every `t₀ > 0`, there exists `j : ℕ` such that
`1 / 2 ^ j ∈ [0, t₀)` and `1 / 2 ^ j ≠ 0`. -/
theorem exists_dyadic_mem_Ico {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ j : ℕ, (1 / 2 ^ j : ℝ) ∈ Set.Ico (0 : ℝ) t₀ ∧ (1 / 2 ^ j : ℝ) ≠ 0 := by
  have hlim : Tendsto (fun j : ℕ ↦ (1 / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    rw [show (fun j : ℕ ↦ (1 / 2 ^ j : ℝ)) = fun j : ℕ ↦ ((1 / 2 : ℝ)) ^ j by
      funext j; rw [one_div_pow]]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hlim t₀ ht₀
  refine ⟨j, ⟨by positivity, ?_⟩, by positivity⟩
  have hj0 := hj j le_rfl
  rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hj0

end Real

namespace MeasureTheory

/-- Closed-span density over `[0, ε)`: for every `ε > 0`, the closed linear span of
`{e^{-(x - s)^2} : s ∈ [0, ε)}` equals all of `L²(ℝ)`. -/
theorem topologicalClosure_span_gaussianTranslateLp_Ico_eq_top {ε : ℝ} (hε : 0 < ε) :
    (Submodule.span ℝ (gaussianTranslateLp '' Set.Ico (0 : ℝ) ε)).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, Metric.dense_iff]
  intro f δ hδ
  obtain ⟨N, t₀, ht₀, happrox⟩ := exists_small_step_gaussianTranslateLp_approx f hδ
  let t_max : ℝ := min t₀ (ε / ((N : ℝ) + 1))
  have ht_max_pos : 0 < t_max := lt_min ht₀ (div_pos hε (by positivity))
  let t : ℝ := t_max / 2
  have ht_pos : 0 < t := half_pos ht_max_pos
  have ht_lt_max : t < t_max := half_lt_self ht_max_pos
  have ht_lt_t₀ : |t| < t₀ := by
    rw [abs_of_pos ht_pos]; exact ht_lt_max.trans_le (min_le_left _ _)
  obtain ⟨c, hc⟩ := happrox t ht_pos.ne' ht_lt_t₀
  refine ⟨∑ n : Fin (N + 1), c n • gaussianTranslateLp ((n : ℝ) * t), ?_, ?_⟩
  · rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  · refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ (c n) (Submodule.subset_span ?_)
    refine ⟨(n : ℝ) * t, ⟨by positivity, ?_⟩, rfl⟩
    have ht_lt_div : t < ε / ((N : ℝ) + 1) := ht_lt_max.trans_le (min_le_right _ _)
    have hmul := mul_lt_mul_of_pos_right ht_lt_div (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    rw [div_mul_cancel₀ ε (by positivity)] at hmul
    have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Fin.le_last n)
    nlinarith [ht_pos]

/-- Closed-span density over dyadic rationals in `[0, ε)`: for every `ε > 0`, the closed linear
span of `{e^{-(x - s)^2} : s ∈ {i / 2 ^ j | i, j ∈ ℕ} ∩ [0, ε)}` equals all of `L²(ℝ)`. -/
theorem topologicalClosure_span_gaussianTranslateLp_dyadic_eq_top {ε : ℝ} (hε : 0 < ε) :
    (Submodule.span ℝ
      (gaussianTranslateLp ''
        ({s : ℝ | ∃ i j : ℕ, s = (i : ℝ) / 2 ^ j} ∩ Set.Ico (0 : ℝ) ε))).topologicalClosure =
      ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top, Metric.dense_iff]
  intro f δ hδ
  obtain ⟨N, t₀, ht₀, happrox⟩ := exists_small_step_gaussianTranslateLp_approx f hδ
  let t_max : ℝ := min t₀ (ε / ((N : ℝ) + 1))
  have ht_max_pos : 0 < t_max := lt_min ht₀ (div_pos hε (by positivity))
  obtain ⟨j, hj_mem, hj_ne⟩ := Real.exists_dyadic_mem_Ico ht_max_pos
  let t : ℝ := 1 / 2 ^ j
  have ht_pos : 0 < t := by positivity
  have ht_lt_t₀ : |t| < t₀ := by
    rw [abs_of_pos ht_pos]; exact hj_mem.2.trans_le (min_le_left _ _)
  obtain ⟨c, hc⟩ := happrox t hj_ne ht_lt_t₀
  refine ⟨∑ n : Fin (N + 1), c n • gaussianTranslateLp ((n : ℝ) * t), ?_, ?_⟩
  · rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  · refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ (c n) (Submodule.subset_span ?_)
    refine ⟨(n : ℝ) * t, ⟨⟨(n : ℕ), j, by dsimp [t]; ring⟩, ⟨by positivity, ?_⟩⟩, rfl⟩
    have ht_lt_div : t < ε / ((N : ℝ) + 1) := hj_mem.2.trans_le (min_le_right _ _)
    have hmul := mul_lt_mul_of_pos_right ht_lt_div (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    rw [div_mul_cancel₀ ε (by positivity)] at hmul
    have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Fin.le_last n)
    nlinarith [ht_pos]

end MeasureTheory

/-! ### 4. Non-density benchmark for phase-shifted exponentials -/

namespace Complex

/-- Every finite phase-shifted exponential series `∑_{n = -N}^N a_n exp (-i (x + n t))` factors as
`(∑_{n = -N}^N a_n exp (-i n t)) · exp (-i x)`, a complex multiple of `x ↦ exp (-i x)`. -/
theorem sum_Icc_cexp_neg_I_mul_add (N : ℕ) (a : ℤ → ℂ) (t x : ℝ) :
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        a n * Complex.exp (-Complex.I * ((x : ℂ) + (n : ℂ) * (t : ℂ)))) =
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        a n * Complex.exp (-Complex.I * ((n : ℂ) * (t : ℂ)))) *
        Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show Complex.exp (-Complex.I * ((x : ℂ) + (n : ℂ) * (t : ℂ))) =
      Complex.exp (-Complex.I * ((n : ℂ) * (t : ℂ))) * Complex.exp (-Complex.I * (x : ℂ)) by
    rw [← Complex.exp_add]; congr 1; ring, mul_assoc]

/-- Across all orders `N : ℕ`, step sizes `t : ℝ`, and coefficient sequences `a : ℤ → ℂ`, the
`ℂ`-linear span of all phase-shifted series `x ↦ ∑_{n = -N}^N a_n exp (-i (x + n t))` has complex
dimension at most `1`. -/
theorem finrank_span_sum_cexp_neg_I_add_le_one :
    Module.finrank ℂ
      (Submodule.span ℂ
        {f : ℝ → ℂ | ∃ (N : ℕ) (t : ℝ) (a : ℤ → ℂ),
          f = fun x : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            a n * Complex.exp (-Complex.I * ((x : ℂ) + (n : ℂ) * (t : ℂ)))}) ≤ 1 := by
  let e₀ : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (x : ℂ))
  have hsub :
      Submodule.span ℂ
        {f : ℝ → ℂ | ∃ (N : ℕ) (t : ℝ) (a : ℤ → ℂ),
          f = fun x : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            a n * Complex.exp (-Complex.I * ((x : ℂ) + (n : ℂ) * (t : ℂ)))} ≤
      Submodule.span ℂ ({e₀} : Set (ℝ → ℂ)) := by
    refine Submodule.span_le.mpr ?_
    rintro f ⟨N, t, a, rfl⟩
    rw [show (fun x : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          a n * Complex.exp (-Complex.I * ((x : ℂ) + (n : ℂ) * (t : ℂ)))) =
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          a n * Complex.exp (-Complex.I * ((n : ℂ) * (t : ℂ)))) • e₀ by
      funext x
      simpa only [Pi.smul_apply, smul_eq_mul, e₀] using sum_Icc_cexp_neg_I_mul_add N a t x]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀))
  have hfin : Module.Finite ℂ (Submodule.span ℂ ({e₀} : Set (ℝ → ℂ))) :=
    Module.Finite.span_of_finite ℂ (Set.finite_singleton e₀)
  calc
    Module.finrank ℂ _
      ≤ Module.finrank ℂ (Submodule.span ℂ ({e₀} : Set (ℝ → ℂ))) := Submodule.finrank_mono hsub
    _ ≤ ({e₀} : Set (ℝ → ℂ)).toFinset.card := finrank_span_le_card ({e₀} : Set (ℝ → ℂ))
    _ = 1 := by simp

private lemma mem_real_span_cexp_mul_I (c : ℂ) {s : ℝ} {u₁ u₂ : ℝ → ℂ}
    (hu₁ : u₁ = fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
    (hu₂ : u₂ = fun x : ℝ ↦ Complex.I * Complex.exp (c * (x : ℂ)))
    {B : Finset (ℝ → ℂ)} (h₁ : u₁ ∈ B) (h₂ : u₂ ∈ B) (z₀ : ℂ) :
    (fun x : ℝ ↦ z₀ * Complex.exp (c * ((x : ℂ) + (s : ℂ)))) ∈
      Submodule.span ℝ (B : Set (ℝ → ℂ)) := by
  let z : ℂ := z₀ * Complex.exp (c * (s : ℂ))
  have hdecomp : (fun x : ℝ ↦ z₀ * Complex.exp (c * ((x : ℂ) + (s : ℂ)))) =
      z.re • u₁ + z.im • u₂ := by
    funext x
    have hexp : Complex.exp (c * ((x : ℂ) + (s : ℂ))) =
        Complex.exp (c * (s : ℂ)) * Complex.exp (c * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    rw [hu₁, hu₂]
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, hexp]
    calc
      z₀ * (Complex.exp (c * (s : ℂ)) * Complex.exp (c * (x : ℂ)))
        = z * Complex.exp (c * (x : ℂ)) := by dsimp [z]; ring
      _ = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * Complex.exp (c * (x : ℂ)) := by rw [← hz]
      _ = (z.re : ℂ) * Complex.exp (c * (x : ℂ)) +
          (z.im : ℂ) * (Complex.I * Complex.exp (c * (x : ℂ))) := by ring
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span h₁))
    (Submodule.smul_mem _ _ (Submodule.subset_span h₂))

/-- Over `ℝ`, the real linear span of all positive and negative phase-shifted exponentials
`x ↦ a * exp (-i (x + s))` and `x ↦ b * exp (i (x + s))` (`a, b ∈ ℂ`, `s ∈ ℝ`) has real dimension
at most `4`. -/
theorem finrank_real_span_cexp_pm_I_add_le_four :
    Module.finrank ℝ
      (Submodule.span ℝ
        ({f : ℝ → ℂ | ∃ (a : ℂ) (s : ℝ),
            f = fun x : ℝ ↦ a * Complex.exp (-Complex.I * ((x : ℂ) + (s : ℂ)))} ∪
          {f : ℝ → ℂ | ∃ (b : ℂ) (s : ℝ),
            f = fun x : ℝ ↦ b * Complex.exp (Complex.I * ((x : ℂ) + (s : ℂ)))})) ≤ 4 := by
  classical
  let u₁ : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (x : ℂ))
  let u₂ : ℝ → ℂ := fun x ↦ Complex.I * Complex.exp (-Complex.I * (x : ℂ))
  let u₃ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ))
  let u₄ : ℝ → ℂ := fun x ↦ Complex.I * Complex.exp (Complex.I * (x : ℂ))
  let B : Finset (ℝ → ℂ) := {u₁, u₂, u₃, u₄}
  have hsub :
      Submodule.span ℝ
        ({f : ℝ → ℂ | ∃ (a : ℂ) (s : ℝ),
            f = fun x : ℝ ↦ a * Complex.exp (-Complex.I * ((x : ℂ) + (s : ℂ)))} ∪
          {f : ℝ → ℂ | ∃ (b : ℂ) (s : ℝ),
            f = fun x : ℝ ↦ b * Complex.exp (Complex.I * ((x : ℂ) + (s : ℂ)))}) ≤
      Submodule.span ℝ (B : Set (ℝ → ℂ)) := by
    refine Submodule.span_le.mpr ?_
    rintro f (⟨a, s, rfl⟩ | ⟨b, s, rfl⟩)
    · exact mem_real_span_cexp_mul_I (-Complex.I) (u₁ := u₁) (u₂ := u₂)
        rfl rfl (by simp [B]) (by simp [B]) a
    · exact mem_real_span_cexp_mul_I Complex.I (u₁ := u₃) (u₂ := u₄)
        rfl rfl (by simp [B]) (by simp [B]) b
  have hfin : Module.Finite ℝ (Submodule.span ℝ (B : Set (ℝ → ℂ))) :=
    Module.Finite.span_of_finite ℝ B.finite_toSet
  calc
    Module.finrank ℝ _
      ≤ Module.finrank ℝ (Submodule.span ℝ (B : Set (ℝ → ℂ))) := Submodule.finrank_mono hsub
    _ ≤ (B : Set (ℝ → ℂ)).toFinset.card := finrank_span_le_card (B : Set (ℝ → ℂ))
    _ = B.card := by rw [Finset.toFinset_coe]
    _ ≤ 4 := by
      dsimp [B]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))

end Complex

namespace MeasureTheory

/-- Every phase-shifted unit-modulus exponential `x ↦ exp (-i (x + s))` belongs to
`L²([0, 2π], ℂ)`. -/
theorem memLp_cexp_neg_I_add (s : ℝ) :
    MemLp (fun x : ℝ ↦ Complex.exp (-Complex.I * ((x : ℂ) + (s : ℂ)))) 2
      (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * ((x : ℂ) + (s : ℂ)))) := by
    fun_prop
  refine memLp_top_of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    |>.mono_exponent le_top
  have harg : -Complex.I * ((x : ℂ) + (s : ℂ)) = ((-(x + s) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- In contrast to translated Gaussians (or frequency-scaled exponentials `exp (-i n t s)`), the
linear span of all phase-shifted exponentials `{x ↦ exp (-i (x + s)) | s : ℝ}` is **not** dense in
`L²([0, 2π], ℂ)`. -/
theorem not_dense_span_cexp_neg_I_add_Lp :
    ¬ Dense
      ((Submodule.span ℂ
        (Set.range fun s : ℝ ↦
          (memLp_cexp_neg_I_add s).toLp
            (fun x : ℝ ↦ Complex.exp (-Complex.I * ((x : ℂ) + (s : ℂ)))))) :
        Set (Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
  let v : ℝ → Lp ℂ 2 μ := fun s ↦
    (memLp_cexp_neg_I_add s).toLp (fun x : ℝ ↦ Complex.exp (-Complex.I * ((x : ℂ) + (s : ℂ))))
  have hv_ae : ∀ s : ℝ, (v s : ℝ → ℂ) =ᵐ[μ]
      fun x : ℝ ↦ Complex.exp (-Complex.I * ((x : ℂ) + (s : ℂ))) :=
    fun s ↦ MemLp.coeFn_toLp (memLp_cexp_neg_I_add s)
  let e₀ : Lp ℂ 2 μ := v 0
  let W : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ (Set.range v)
  have hW_le : W ≤ Submodule.span ℂ ({e₀} : Set (Lp ℂ 2 μ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    have heq : v s = Complex.exp (-Complex.I * (s : ℂ)) • e₀ := by
      rw [Lp.ext_iff]
      filter_upwards [hv_ae s, Lp.coeFn_smul (Complex.exp (-Complex.I * (s : ℂ))) e₀,
        hv_ae 0] with x hxs hsmul hx0
      rw [hxs, hsmul, Pi.smul_apply, hx0, smul_eq_mul, Complex.ofReal_zero, add_zero,
        ← Complex.exp_add]
      congr 1; ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀))
  have hmem_one : MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 μ := memLp_const (1 : ℂ)
  let u₁ : Lp ℂ 2 μ := hmem_one.toLp (fun _ : ℝ ↦ (1 : ℂ))
  have hu₁_ae : (u₁ : ℝ → ℂ) =ᵐ[μ] fun _ : ℝ ↦ (1 : ℂ) := MemLp.coeFn_toLp hmem_one
  have hu₁_not_mem : u₁ ∉ Submodule.span ℂ ({e₀} : Set (Lp ℂ 2 μ)) := by
    intro hu
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, hc⟩ := hu
    have hae : (fun x : ℝ ↦ c * Complex.exp (-Complex.I * (x : ℂ))) =ᵐ[μ] fun _ : ℝ ↦ (1 : ℂ) := by
      filter_upwards [Lp.coeFn_smul c e₀, hv_ae 0, hu₁_ae] with x hsmul he0 h1
      have hcx : (c • e₀ : Lp ℂ 2 μ) x = (u₁ : ℝ → ℂ) x := by rw [hc]
      rw [hsmul, Pi.smul_apply, he0, smul_eq_mul, Complex.ofReal_zero, add_zero] at hcx
      exact hcx.trans h1
    have hint₁ : ∫ x in Set.Icc (0 : ℝ) Real.pi, (1 : ℂ) =
        ∫ x in Set.Icc (0 : ℝ) Real.pi, c * Complex.exp (-Complex.I * (x : ℂ)) := by
      have hsub_Icc : Set.Icc (0 : ℝ) Real.pi ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])
      refine integral_congr_ae ?_
      rw [← Measure.restrict_restrict_of_subset hsub_Icc]
      exact ae_restrict_of_ae hae.symm
    have hint₂ : ∫ x in Set.Icc Real.pi (2 * Real.pi), (1 : ℂ) =
        ∫ x in Set.Icc Real.pi (2 * Real.pi), c * Complex.exp (-Complex.I * (x : ℂ)) := by
      have hsub_Icc : Set.Icc Real.pi (2 * Real.pi) ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        Set.Icc_subset_Icc_left Real.pi_pos.le
      refine integral_congr_ae ?_
      rw [← Measure.restrict_restrict_of_subset hsub_Icc]
      exact ae_restrict_of_ae hae.symm
    have hval_const₁ : ∫ x in Set.Icc (0 : ℝ) Real.pi, (1 : ℂ) = (Real.pi : ℂ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal Real.pi_pos.le, Complex.real_smul, mul_one]
    have hval_const₂ : ∫ x in Set.Icc Real.pi (2 * Real.pi), (1 : ℂ) = (Real.pi : ℂ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, show 2 * Real.pi - Real.pi = Real.pi
        by ring, ENNReal.toReal_ofReal Real.pi_pos.le, Complex.real_smul, mul_one]
    have hshift_int : ∫ x in Set.Icc Real.pi (2 * Real.pi),
          c * Complex.exp (-Complex.I * (x : ℂ)) =
        -(∫ x in Set.Icc (0 : ℝ) Real.pi, c * Complex.exp (-Complex.I * (x : ℂ))) := by
      rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
        ← setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)),
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← intervalIntegral.integral_of_le Real.pi_pos.le]
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun x : ℝ ↦ c * Complex.exp (-Complex.I * (x : ℂ))) Real.pi (a := 0) (b := Real.pi)
      rw [zero_add Real.pi, show Real.pi + Real.pi = 2 * Real.pi by ring] at hcomp
      rw [← hcomp]
      have hpt_neg : ∀ x : ℝ,
          c * Complex.exp (-Complex.I * (((x + Real.pi : ℝ) : ℂ))) =
            -(c * Complex.exp (-Complex.I * (x : ℂ))) := fun x ↦ by
        push_cast
        rw [show -Complex.I * ((x : ℂ) + (Real.pi : ℂ)) =
            (-Complex.I * (x : ℂ)) + -((Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        ring
      simp_rw [hpt_neg, intervalIntegral.integral_neg]
    have hpi_eq_neg : (Real.pi : ℂ) = -(Real.pi : ℂ) :=
      hval_const₂.symm.trans (hint₂.trans (hshift_int.trans (congr_arg Neg.neg
        (hint₁.symm.trans hval_const₁))))
    have hpi_real : Real.pi = -Real.pi :=
      Complex.ofReal_injective (by simpa only [Complex.ofReal_neg] using hpi_eq_neg)
    linarith [Real.pi_pos]
  intro hdense
  have hspan_closed : IsClosed (Submodule.span ℂ ({e₀} : Set (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) := by
    have hfd : FiniteDimensional ℂ (Submodule.span ℂ ({e₀} : Set (Lp ℂ 2 μ))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton e₀)
    exact Submodule.isClosed_of_finiteDimensional _
  have huniv_sub : (Set.univ : Set (Lp ℂ 2 μ)) ⊆
      (Submodule.span ℂ ({e₀} : Set (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) := by
    have hcl := hspan_closed.closure_subset_iff.mpr hW_le
    rwa [hdense.closure_eq] at hcl
  exact hu₁_not_mem (huniv_sub (Set.mem_univ u₁))

end MeasureTheory

end Papers.arxiv_0805_3795
