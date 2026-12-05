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

public import Papers.arxiv_0805_3795.FiniteDifference
public import Papers.arxiv_0805_3795.HermiteExpansion

import Papers.arxiv_0805_3795.HermiteTail

/-!
# Density of Single-Variance Gaussian Translates and Explicit Expansion Coefficients in `L²(ℝ)`

This module formalizes the main `L²(ℝ)` Gaussian-translate approximation theorems, explicit
orthogonal-expansion coefficient formulas, summation-swap identities, and concrete benchmark
examples from Sections 1 and 2 of Craig Calcaterra and Axel Boldt, *Approximating with Gaussians*
(`arXiv:0805.3795v1`):

1. **Explicit Gaussian-bump coefficients and triangular summation swap**:
   `Real.gaussianBumpCoeff` defines the closed-form coefficient `a_n(f, N, t)` as a finite sum over
   `k ∈ [n, N]` of Gaussian-derivative moments. `Real.gaussianBumpCoeff_eq_sum_hermiteDerivCoeff`,
   `Real.sum_gaussianBumpCoeff_mul_exp`, and
   `MeasureTheory.sum_gaussianBumpCoeff_smul_gaussianTranslateLp` establish the triangular
   change-of-summation identity equating `∑_{n = 0}^N a_n e^{-(x - n t)^2}` with the
   `b_k`-weighted divided backward-difference expansion of `d^k/dx^k (e^{-x^2})`.
2. **Literal integral-norm bridge**:
   `MeasureTheory.integrable_sq_abs_sub_sum_gaussianTranslate` and
   `MeasureTheory.norm_sub_sum_gaussianTranslateLp_eq_sqrt_integral` prove that the Hilbert-space
   norm on `Lp ℝ 2 (volume : Measure ℝ)` coincides with the literal square-root Lebesgue integral
   `√(∫ x, |f(x) - ∑_{n = 0}^N a_n exp (-(x - n t)^2)|^2 dx)` with genuinely integrable integrand.
3. **Punctured-neighborhood and explicit-coefficient `L²(ℝ)` approximation**:
   * Unconditional punctured-interval existence (`0 < |t| < t₀`):
     `MeasureTheory.exists_punctured_gaussianTranslateLp_sum_lt` and
     `MeasureTheory.exists_punctured_l2_integral_sub_gaussian_sum_lt`.
   * Explicit uncut `Real.gaussianBumpCoeff f N t n` approximation under
     `Integrable (fun x ↦ f x * Real.exp (x ^ 2 / 2)) volume` (and `MemLp ... 2`):
     `MeasureTheory.exists_gaussianBumpCoeff_sum_lt_of_integrable`,
     `MeasureTheory.exists_l2_integral_gaussianBumpCoeff_lt_of_integrable`, and
     `MeasureTheory.exists_gaussianBumpCoeff_sum_lt_of_memLp`.
   * Explicit compact-cutoff `Real.gaussianBumpCoeff (Set.indicator (Set.Icc (-M) M) f) N t n`
     approximation for every `M` satisfying `‖f - f · χ_{[-M, M]}‖_2 < ε` as well as existential
     cutoff selection `∃ M > 0`:
     `MeasureTheory.exists_gaussianBumpCoeff_indicator_Icc_lt_of_norm_lt` and
     `MeasureTheory.exists_cutoff_and_gaussianBumpCoeff_lt`.
4. **Right-translate `L²(ℝ)` density**:
   `MeasureTheory.exists_gaussianTranslateLp_sum_lt`,
   `MeasureTheory.exists_l2_integral_sub_gaussian_sum_lt`,
   `MeasureTheory.dense_span_gaussianTranslateLp_Ici`, and
   `MeasureTheory.dense_span_range_gaussianTranslateLp`.
5. **Intended-domain benchmarks and branch-sharpness witnesses**:
   * Discontinuous negative-support indicator `χ_{[-11, -10]}` approximated by non-negatively
     centered Gaussians `e^{-(x - n t)^2}` (`n * t ≥ 0`):
     `MeasureTheory.exists_gaussianBumpCoeff_approx_indicator_neg_eleven_neg_ten`.
   * Discontinuous piecewise-quadratic `(x - 1)^2 χ_{[-1, 2]}(x)`:
     `MeasureTheory.exists_gaussianBumpCoeff_approx_sq_sub_one_indicator`.
   * Everywhere-positive non-compactly-supported `L¹(e^{x^2 / 2}) ∩ L²(ℝ)` witness
     `x ↦ (1 + x^2)⁻¹ exp (-x^2 / 2)`:
     `MeasureTheory.exists_gaussianBumpCoeff_approx_inv_one_add_sq_exp`.
   * Everywhere-positive `L²(ℝ)` witness `x ↦ (1 + x^2)⁻¹` whose `e^{x^2 / 2}`-weighted product is
     not integrable (`MeasureTheory.not_integrable_inv_one_add_sq_mul_exp_half_sq`), approximated
     via compact truncation (`MeasureTheory.exists_cutoff_gaussianBumpCoeff_approx_inv_one_add_sq`).

## Main declarations

* `Real.gaussianBumpCoeff`: explicit Gaussian-translate coefficient formula `a_n(f, N, t)`.
* `Real.gaussianBumpCoeff_eq_sum_hermiteDerivCoeff`, `Real.sum_gaussianBumpCoeff_mul_exp`,
  `MeasureTheory.sum_gaussianBumpCoeff_smul_gaussianTranslateLp`: triangular summation-swap
  identities between `Real.gaussianBumpCoeff` and `Real.hermiteDerivCoeff`.
* `MeasureTheory.integrable_sq_abs_sub_sum_gaussianTranslate`,
  `MeasureTheory.norm_sub_sum_gaussianTranslateLp_eq_sqrt_integral`: integrability and exact
  identity between `Lp ℝ 2` norm and literal `√(∫ |f - ∑ a_n e^{-(x - n t)^2}|^2)`.
* `MeasureTheory.exists_norm_hermiteDerivCoeff_sum_sub_gaussianBumpCoeff_lt`: small-step `L²(ℝ)`
  replacement of finite Gaussian-derivative sums by `Real.gaussianBumpCoeff` Gaussian sums.
* `MeasureTheory.exists_gaussianTranslateLp_sum_lt`,
  `MeasureTheory.exists_l2_integral_sub_gaussian_sum_lt`,
  `MeasureTheory.dense_span_gaussianTranslateLp_Ici`,
  `MeasureTheory.dense_span_range_gaussianTranslateLp`: right-translate Gaussian approximation and
  span density in `L²(ℝ)`.
* `MeasureTheory.exists_punctured_gaussianTranslateLp_sum_lt`,
  `MeasureTheory.exists_punctured_l2_integral_sub_gaussian_sum_lt`: punctured-interval
  `0 < |t| < t₀` `L²(ℝ)` approximation.
* `MeasureTheory.exists_gaussianBumpCoeff_sum_lt_of_integrable`,
  `MeasureTheory.exists_l2_integral_gaussianBumpCoeff_lt_of_integrable`,
  `MeasureTheory.exists_gaussianBumpCoeff_sum_lt_of_memLp`: uncut `Real.gaussianBumpCoeff`
  approximation under `L¹(e^{x^2 / 2})` and `L²(e^{x^2 / 2})` hypotheses.
* `MeasureTheory.exists_gaussianBumpCoeff_indicator_Icc_lt_of_norm_lt`,
  `MeasureTheory.exists_cutoff_and_gaussianBumpCoeff_lt`: compact-cutoff `Real.gaussianBumpCoeff`
  approximation for general `f ∈ L²(ℝ)`.
* `MeasureTheory.exists_gaussianBumpCoeff_approx_indicator_neg_eleven_neg_ten`,
  `MeasureTheory.exists_gaussianBumpCoeff_approx_sq_sub_one_indicator`,
  `MeasureTheory.exists_gaussianBumpCoeff_approx_inv_one_add_sq_exp`,
  `MeasureTheory.not_integrable_inv_one_add_sq_mul_exp_half_sq`,
  `MeasureTheory.exists_cutoff_gaussianBumpCoeff_approx_inv_one_add_sq`: concrete intended-domain
  witnesses and branch-sharpness benchmarks.

## Source correspondence

* `AppGaussCalcaterraBoldt.tex`, Section 1:
  - Norm and `ε`-approximation notation (lines 65--69):
    `MeasureTheory.integrable_sq_abs_sub_sum_gaussianTranslate`,
    `MeasureTheory.norm_sub_sum_gaussianTranslateLp_eq_sqrt_integral`.
  - Theorem 1 (lines 71--83) and proof steps (Equations (1)--(2), lines 85--126):
    `MeasureTheory.exists_gaussianTranslateLp_sum_lt`,
    `MeasureTheory.exists_l2_integral_sub_gaussian_sum_lt`,
    `MeasureTheory.dense_span_gaussianTranslateLp_Ici`,
    `MeasureTheory.dense_span_range_gaussianTranslateLp`.
  - Negative-interval characteristic function example `χ_{[-11, -10]}` (lines 128--150):
    `MeasureTheory.exists_gaussianBumpCoeff_approx_indicator_neg_eleven_neg_ten`.
* `AppGaussCalcaterraBoldt.tex`, Section 2:
  - Summation-order interchange (Equation (6), lines 436--465):
    `Real.gaussianBumpCoeff_eq_sum_hermiteDerivCoeff`,
    `Real.sum_gaussianBumpCoeff_mul_exp`,
    `MeasureTheory.sum_gaussianBumpCoeff_smul_gaussianTranslateLp`,
    `MeasureTheory.exists_norm_hermiteDerivCoeff_sum_sub_gaussianBumpCoeff_lt`.
  - Theorem 3 (lines 467--502):
    `Real.gaussianBumpCoeff`,
    `MeasureTheory.exists_punctured_gaussianTranslateLp_sum_lt`,
    `MeasureTheory.exists_punctured_l2_integral_sub_gaussian_sum_lt`,
    `MeasureTheory.exists_gaussianBumpCoeff_sum_lt_of_integrable`,
    `MeasureTheory.exists_l2_integral_gaussianBumpCoeff_lt_of_integrable`,
    `MeasureTheory.exists_gaussianBumpCoeff_sum_lt_of_memLp`,
    `MeasureTheory.exists_gaussianBumpCoeff_indicator_Icc_lt_of_norm_lt`,
    `MeasureTheory.exists_cutoff_and_gaussianBumpCoeff_lt`.
  - Piecewise-quadratic example `(x - 1)^2 χ_{[-1, 2]}(x)` (lines 522--538):
    `MeasureTheory.exists_gaussianBumpCoeff_approx_sq_sub_one_indicator`.

## Formalization notes

* In the illustrative display defining `χ_{[-11, -10]}(x)` in Section 1 (line 141 of
  `arXiv:0805.3795v1`), the interval condition is printed with reversed endpoints as
  `x ∈ [-10, -11]` instead of `x ∈ [-11, -10]`. We formalize the intended characteristic
  function `Set.indicator (Set.Icc (-11 : ℝ) (-10)) 1` on `[-11, -10]`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_0805_3795

namespace Real

/-! ### 1. Explicit Gaussian-bump coefficients and triangular summation swap -/

/-- Explicit `n`-th Gaussian-translate expansion coefficient of `f : ℝ → ℝ` at truncation degree
`N : ℕ` and step size `t : ℝ`, defined as
`((-1)^n / (n! √π)) ∑_{k ∈ [n, N]} (1 / ((k - n)! (2 t)^k))` times the `k`-th Gaussian-derivative
moment `∫ x, f(x) e^{x^2} (d^k/dx^k)(e^{-x^2}) dx`. -/
noncomputable def gaussianBumpCoeff (f : ℝ → ℝ) (N : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  ((-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
    ∑ k ∈ Finset.Icc n N,
      (1 / (((k - n).factorial : ℝ) * (2 * t) ^ k)) *
        ∫ x : ℝ, f x * Real.exp (x ^ 2) * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x

/-- Function-level definitional equation for `Real.gaussianBumpCoeff`. -/
theorem gaussianBumpCoeff_def (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    gaussianBumpCoeff f N t =
      fun n : ℕ ↦
        ((-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
          ∑ k ∈ Finset.Icc n N,
            (1 / (((k - n).factorial : ℝ) * (2 * t) ^ k)) *
              ∫ x : ℝ, f x * Real.exp (x ^ 2) *
                iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
  rfl

@[simp, grind =]
theorem gaussianBumpCoeff_apply (f : ℝ → ℝ) (N : ℕ) (t : ℝ) (n : ℕ) :
    gaussianBumpCoeff f N t n =
      ((-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.sqrt Real.pi)) *
        ∑ k ∈ Finset.Icc n N,
          (1 / (((k - n).factorial : ℝ) * (2 * t) ^ k)) *
            ∫ x : ℝ, f x * Real.exp (x ^ 2) *
              iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
  rfl

/-- Above the truncation degree `N`, `Real.gaussianBumpCoeff f N t n` vanishes because the index
interval `Finset.Icc n N` is empty. -/
theorem gaussianBumpCoeff_eq_zero_of_lt (f : ℝ → ℝ) {N n : ℕ} (h : N < n) (t : ℝ) :
    gaussianBumpCoeff f N t n = 0 := by
  rw [gaussianBumpCoeff_apply, Finset.Icc_eq_empty (not_le.mpr h), Finset.sum_empty, mul_zero]

/-- Almost-everywhere congruence invariance of `Real.gaussianBumpCoeff`. -/
theorem gaussianBumpCoeff_congr_ae {f₁ f₂ : ℝ → ℝ} (h : f₁ =ᵐ[volume] f₂)
    (N : ℕ) (t : ℝ) (n : ℕ) :
    gaussianBumpCoeff f₁ N t n = gaussianBumpCoeff f₂ N t n := by
  rw [gaussianBumpCoeff_apply, gaussianBumpCoeff_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- Expression of `Real.gaussianBumpCoeff f N t n` as a binomial-weighted upper-triangular sum of
the Gaussian-derivative expansion coefficients `Real.hermiteDerivCoeff f k`. -/
theorem gaussianBumpCoeff_eq_sum_hermiteDerivCoeff (f : ℝ → ℝ) (N : ℕ) (t : ℝ) (n : ℕ) :
    gaussianBumpCoeff f N t n =
      ∑ k ∈ Finset.Icc n N,
        hermiteDerivCoeff f k * ((-1 : ℝ) ^ n / t ^ k) * (Nat.choose k n : ℝ) := by
  rw [gaussianBumpCoeff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnk : n ≤ k := (Finset.mem_Icc.mp hk).1
  have hchoose : (Nat.choose k n : ℝ) * (n.factorial : ℝ) * ((k - n).factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnk
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkn_ne : ((k - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - n))
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hfac_inv :
      ((n.factorial : ℝ)⁻¹ * ((k - n).factorial : ℝ)⁻¹) =
        (k.factorial : ℝ)⁻¹ * (Nat.choose k n : ℝ) := by
    rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hk_ne, ← hchoose]
    field_simp
  rw [hermiteDerivCoeff_apply, mul_pow]
  set I : ℝ :=
    ∫ x : ℝ, f x * Real.exp (x ^ 2) * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x
  simp only [div_eq_mul_inv, one_mul, mul_inv]
  calc
    (-1 : ℝ) ^ n * ((n.factorial : ℝ)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
        (((k - n).factorial : ℝ)⁻¹ * (((2 : ℝ) ^ k)⁻¹ * (t ^ k)⁻¹) * I)
      = ((n.factorial : ℝ)⁻¹ * ((k - n).factorial : ℝ)⁻¹) *
          ((-1 : ℝ) ^ n * (Real.sqrt Real.pi)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * (t ^ k)⁻¹ * I) := by ring
    _ = ((k.factorial : ℝ)⁻¹ * (Nat.choose k n : ℝ)) *
          ((-1 : ℝ) ^ n * (Real.sqrt Real.pi)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * (t ^ k)⁻¹ * I) := by
        rw [hfac_inv]
    _ = (k.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * (Real.sqrt Real.pi)⁻¹ * I *
          ((-1 : ℝ) ^ n * (t ^ k)⁻¹) * (Nat.choose k n : ℝ) := by ring

private lemma sum_range_sum_Icc_eq_sum_range_sum_range {E : Type*} [AddCommMonoid E] (N : ℕ)
    (g : ℕ → ℕ → E) :
    (∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc n N, g k n) =
      ∑ k ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (k + 1), g k n := by
  have hlhs :
      (∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc n N, g k n) =
        ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), if n ≤ k then g k n else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    tauto
  have hrhs :
      (∑ k ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (k + 1), g k n) =
        ∑ k ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), if n ≤ k then g k n else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.mem_filter]
    exact ⟨fun hnk ↦ ⟨hnk.trans hkN, hnk⟩, fun h ↦ h.2⟩
  rw [hlhs, hrhs, Finset.sum_comm]

/-- Pointwise triangular summation-swap identity equating the `Real.gaussianBumpCoeff` Gaussian
combination with the `Real.hermiteDerivCoeff`-weighted divided backward-difference sum. -/
theorem sum_gaussianBumpCoeff_mul_exp (f : ℝ → ℝ) (N : ℕ) (t x : ℝ) :
    (∑ n ∈ Finset.range (N + 1),
        gaussianBumpCoeff f N t n * Real.exp (-(x - (n : ℝ) * t) ^ 2)) =
      ∑ k ∈ Finset.range (N + 1),
        hermiteDerivCoeff f k * (1 / t ^ k) *
          ∑ n ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ n * (Nat.choose k n : ℝ) * Real.exp (-(x - (n : ℝ) * t) ^ 2) := by
  simp_rw [gaussianBumpCoeff_eq_sum_hermiteDerivCoeff, Finset.sum_mul]
  rw [sum_range_sum_Icc_eq_sum_range_sum_range N
    (fun k n ↦ hermiteDerivCoeff f k * ((-1 : ℝ) ^ n / t ^ k) * (Nat.choose k n : ℝ) *
      Real.exp (-(x - (n : ℝ) * t) ^ 2))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

end Real

namespace MeasureTheory

/-- Vector-valued `L²(ℝ)` triangular summation-swap identity equating the `Real.gaussianBumpCoeff`
linear combination of `gaussianTranslateLp (n * t)` with the `Real.hermiteDerivCoeff`-weighted
divided backward-difference sum. -/
theorem sum_gaussianBumpCoeff_smul_gaussianTranslateLp (f : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.range (N + 1),
        Real.gaussianBumpCoeff f N t n • gaussianTranslateLp ((n : ℝ) * t)) =
      ∑ k ∈ Finset.range (N + 1),
        Real.hermiteDerivCoeff f k •
          ∑ n ∈ Finset.range (k + 1),
            (((-1 : ℝ) ^ n * (Nat.choose k n : ℝ)) / t ^ k) •
              gaussianTranslateLp ((n : ℝ) * t) := by
  simp_rw [Real.gaussianBumpCoeff_eq_sum_hermiteDerivCoeff, Finset.sum_smul]
  rw [Real.sum_range_sum_Icc_eq_sum_range_sum_range N
    (fun k n ↦ (Real.hermiteDerivCoeff f k * ((-1 : ℝ) ^ n / t ^ k) * (Nat.choose k n : ℝ)) •
      gaussianTranslateLp ((n : ℝ) * t))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← mul_smul]
  congr 1
  ring

/-! ### 2. Bridge between `Lp ℝ 2` norm and the literal square-root Lebesgue integral -/

private lemma coeFn_sub_range_gaussianTranslateLp
    (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ) (a : ℕ → ℝ) :
    (⇑(f - ∑ n ∈ Finset.range (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)) : ℝ → ℝ)
      =ᵐ[volume]
      fun x : ℝ ↦
        (f : ℝ → ℝ) x -
          ∑ n ∈ Finset.range (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2) := by
  have hsum :
      (⇑(∑ n ∈ Finset.range (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)) : ℝ → ℝ)
        =ᵐ[volume]
        fun x : ℝ ↦ ∑ n ∈ Finset.range (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2) := by
    refine (Lp.coeFn_finsetSum (Finset.range (N + 1))
      (fun n ↦ a n • gaussianTranslateLp ((n : ℝ) * t))).trans ?_
    have hall : ∀ᵐ x : ℝ ∂volume, ∀ n ∈ Finset.range (N + 1),
        (a n • gaussianTranslateLp ((n : ℝ) * t) : Lp ℝ 2 (volume : Measure ℝ)) x =
          a n * Real.exp (-(x - (n : ℝ) * t) ^ 2) := by
      rw [eventually_all_finset]
      intro n _
      filter_upwards [Lp.coeFn_smul (a n) (gaussianTranslateLp ((n : ℝ) * t)),
        coeFn_gaussianTranslateLp ((n : ℝ) * t)] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    filter_upwards [hall] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun n hn ↦ hx n hn
  filter_upwards [Lp.coeFn_sub f
    (∑ n ∈ Finset.range (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)), hsum]
    with x hsub hxsum
  rw [hsub, Pi.sub_apply, hxsum]

/-- For every `f ∈ L²(ℝ)`, truncation order `N : ℕ`, step `t : ℝ`, and coefficient sequence
`a : ℕ → ℝ`, the squared residual `x ↦ |f(x) - ∑_{n = 0}^N a_n exp (-(x - n t)^2)|^2` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_sq_abs_sub_sum_gaussianTranslate
    (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ) (a : ℕ → ℝ) :
    Integrable (fun x : ℝ ↦
      |(f : ℝ → ℝ) x -
        ∑ n ∈ Finset.range (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2)
      volume := by
  let u : Lp ℝ 2 (volume : Measure ℝ) :=
    f - ∑ n ∈ Finset.range (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)
  refine (L2.integrable_inner (𝕜 := ℝ) u u).congr ?_
  filter_upwards [coeFn_sub_range_gaussianTranslateLp f N t a] with x hx
  change inner ℝ ((u : ℝ → ℝ) x) ((u : ℝ → ℝ) x) = _
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq, sq_abs]

/-- Exact equality between the `Lp ℝ 2` residual norm and the literal square-root Lebesgue integral
`√(∫ x, |f(x) - ∑_{n = 0}^N a_n exp (-(x - n t)^2)|^2 dx)`. -/
theorem norm_sub_sum_gaussianTranslateLp_eq_sqrt_integral
    (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ) (a : ℕ → ℝ) :
    ‖f - ∑ n ∈ Finset.range (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)‖ =
      Real.sqrt (∫ x : ℝ,
        |(f : ℝ → ℝ) x -
          ∑ n ∈ Finset.range (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) := by
  let u : Lp ℝ 2 (volume : Measure ℝ) :=
    f - ∑ n ∈ Finset.range (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)
  have hsq :
      ‖u‖ ^ 2 = ∫ x : ℝ,
        |(f : ℝ → ℝ) x -
          ∑ n ∈ Finset.range (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sub_range_gaussianTranslateLp f N t a] with x hx
    change inner ℝ ((u : ℝ → ℝ) x) ((u : ℝ → ℝ) x) = _
    rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg u)]

/-! ### 3. Punctured-neighborhood and explicit-coefficient `L²(ℝ)` Gaussian approximations -/

/-- For any `f : ℝ → ℝ`, truncation degree `N : ℕ`, and tolerance `ε > 0`, there exists `t₀ > 0`
such that for every nonzero step `t` with `|t| < t₀`, the Gaussian-translate combination with
coefficients `Real.gaussianBumpCoeff f N t n` approximates the `N`-th Gaussian-derivative partial
sum within `ε` in `L²(ℝ)`. -/
theorem exists_norm_hermiteDerivCoeff_sum_sub_gaussianBumpCoeff_lt
    (f : ℝ → ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ‖(∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • gaussianDerivLp k) -
          ∑ n ∈ Finset.range (N + 1),
            Real.gaussianBumpCoeff f N t n • gaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  let B : ℝ := (∑ k ∈ Finset.range (N + 1), |Real.hermiteDerivCoeff f k|) + 1
  have hB_pos : 0 < B :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  have hden_pos : 0 < ((N : ℝ) + 1) * B := mul_pos (by positivity) hB_pos
  let η : ℝ := ε / (((N : ℝ) + 1) * B)
  have hη_pos : 0 < η := div_pos hε hden_pos
  choose δ hδ_pos hδ_err using fun k : Fin (N + 1) ↦
    exists_norm_gaussianDerivLp_sub_backward_diff_lt (k : ℕ) hη_pos
  let t₀ : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty δ
  have ht₀_pos : 0 < t₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ_pos k
  refine ⟨t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  rw [sum_gaussianBumpCoeff_smul_gaussianTranslateLp]
  have hsub_eq :
      (∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • gaussianDerivLp k) -
          (∑ k ∈ Finset.range (N + 1),
            Real.hermiteDerivCoeff f k •
              ∑ n ∈ Finset.range (k + 1),
                (((-1 : ℝ) ^ n * (Nat.choose k n : ℝ)) / t ^ k) •
                  gaussianTranslateLp ((n : ℝ) * t)) =
        ∑ k : Fin (N + 1),
          Real.hermiteDerivCoeff f k •
            (gaussianDerivLp k -
              ∑ n ∈ Finset.range ((k : ℕ) + 1),
                (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) •
                  gaussianTranslateLp ((n : ℝ) * t)) := by
    rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  rw [hsub_eq]
  have hterm_lt : ∀ k : Fin (N + 1),
      ‖Real.hermiteDerivCoeff f k •
          (gaussianDerivLp k -
            ∑ n ∈ Finset.range ((k : ℕ) + 1),
              (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) •
                gaussianTranslateLp ((n : ℝ) * t))‖ < B * η := by
    intro k
    rw [norm_smul, Real.norm_eq_abs]
    have ht_δ : |t| < δ k := ht_lt.trans_le (Finset.inf'_le δ (Finset.mem_univ k))
    have herr : ‖gaussianDerivLp k -
        ∑ n ∈ Finset.range ((k : ℕ) + 1),
          (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) •
            gaussianTranslateLp ((n : ℝ) * t)‖ < η := hδ_err k t ht ht_δ
    have hbk_lt : |Real.hermiteDerivCoeff f k| < B := by
      have hmem : (k : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr k.isLt
      have hle := Finset.single_le_sum (fun j _ ↦ abs_nonneg (Real.hermiteDerivCoeff f j)) hmem
      dsimp [B]
      linarith
    calc
      |Real.hermiteDerivCoeff f k| *
          ‖gaussianDerivLp k -
            ∑ n ∈ Finset.range ((k : ℕ) + 1),
              (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) •
                gaussianTranslateLp ((n : ℝ) * t)‖
        ≤ |Real.hermiteDerivCoeff f k| * η :=
          mul_le_mul_of_nonneg_left herr.le (abs_nonneg _)
      _ < B * η := mul_lt_mul_of_pos_right hbk_lt hη_pos
  calc
    ‖∑ k : Fin (N + 1),
        Real.hermiteDerivCoeff f k •
          (gaussianDerivLp k -
            ∑ n ∈ Finset.range ((k : ℕ) + 1),
              (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) •
                gaussianTranslateLp ((n : ℝ) * t))‖
      ≤ ∑ k : Fin (N + 1),
          ‖Real.hermiteDerivCoeff f k •
            (gaussianDerivLp k -
              ∑ n ∈ Finset.range ((k : ℕ) + 1),
                (((-1 : ℝ) ^ n * (Nat.choose (k : ℕ) n : ℝ)) / t ^ (k : ℕ)) •
                  gaussianTranslateLp ((n : ℝ) * t))‖ := norm_sum_le _ _
    _ < ∑ _k : Fin (N + 1), B * η :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hterm_lt k
    _ = (((N : ℝ) + 1) * B) * η := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, mul_assoc]
    _ = ε := mul_div_cancel₀ ε hden_pos.ne'

/-- Explicit uncut Gaussian-translate approximation in `L²(ℝ)` under `L¹(e^{x^2 / 2})`
integrability: if `x ↦ f(x) e^{x^2 / 2}` is Lebesgue integrable on `ℝ`, then for every `ε > 0`
there exist `N : ℕ` and `t₀ > 0` such that for all `t ≠ 0` with `|t| < t₀`, the explicit
coefficients `Real.gaussianBumpCoeff f N t n` approximate `f` within `ε` in `L²(ℝ)`. -/
theorem exists_gaussianBumpCoeff_sum_lt_of_integrable
    (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : Integrable (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ‖f - ∑ n ∈ Finset.range (N + 1),
        Real.gaussianBumpCoeff f N t n • gaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_hermiteDerivCoeff_sum_of_integrable f hf coeFn_gaussianDerivLp)
    (ε / 2) (half_pos hε)
  have hN_err :
      ‖f - ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • gaussianDerivLp k‖ < ε / 2 := by
    have hd := hN N le_rfl
    rwa [dist_eq_norm, norm_sub_rev] at hd
  obtain ⟨t₀, ht₀_pos, ht₀_err⟩ :=
    exists_norm_hermiteDerivCoeff_sum_sub_gaussianBumpCoeff_lt (f : ℝ → ℝ) N (half_pos hε)
  refine ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  set S₁ := ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • gaussianDerivLp k
  set S₂ := ∑ n ∈ Finset.range (N + 1),
    Real.gaussianBumpCoeff f N t n • gaussianTranslateLp ((n : ℝ) * t)
  calc
    ‖f - S₂‖ = ‖(f - S₁) + (S₁ - S₂)‖ := by congr 1; abel
    _ ≤ ‖f - S₁‖ + ‖S₁ - S₂‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hN_err (ht₀_err t ht ht_lt)
    _ = ε := add_halves ε

/-- Literal integral-norm version of `MeasureTheory.exists_gaussianBumpCoeff_sum_lt_of_integrable`
for `f ∈ L²(ℝ)` satisfying `Integrable (fun x ↦ f x * Real.exp (x ^ 2 / 2)) volume`. -/
theorem exists_l2_integral_gaussianBumpCoeff_lt_of_integrable
    (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : Integrable (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      Real.sqrt (∫ x : ℝ,
        |(f : ℝ → ℝ) x -
          ∑ n ∈ Finset.range (N + 1),
            Real.gaussianBumpCoeff f N t n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) < ε := by
  obtain ⟨N, t₀, ht₀_pos, happrox⟩ := exists_gaussianBumpCoeff_sum_lt_of_integrable f hf hε
  refine ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  rw [← norm_sub_sum_gaussianTranslateLp_eq_sqrt_integral]
  exact happrox t ht ht_lt

/-- Explicit uncut Gaussian-translate approximation in `L²(ℝ)` under the `L²(e^{x^2 / 2})`
weighted hypothesis `MemLp (fun x ↦ f x * Real.exp (x ^ 2 / 2)) 2 volume`. -/
theorem exists_gaussianBumpCoeff_sum_lt_of_memLp
    (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : MemLp (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ‖f - ∑ n ∈ Finset.range (N + 1),
        Real.gaussianBumpCoeff f N t n • gaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_hermiteDerivCoeff_sum_of_memLp f hf coeFn_gaussianDerivLp)
    (ε / 2) (half_pos hε)
  have hN_err :
      ‖f - ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • gaussianDerivLp k‖ < ε / 2 := by
    have hd := hN N le_rfl
    rwa [dist_eq_norm, norm_sub_rev] at hd
  obtain ⟨t₀, ht₀_pos, ht₀_err⟩ :=
    exists_norm_hermiteDerivCoeff_sum_sub_gaussianBumpCoeff_lt (f : ℝ → ℝ) N (half_pos hε)
  refine ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  set S₁ := ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • gaussianDerivLp k
  set S₂ := ∑ n ∈ Finset.range (N + 1),
    Real.gaussianBumpCoeff f N t n • gaussianTranslateLp ((n : ℝ) * t)
  calc
    ‖f - S₂‖ = ‖(f - S₁) + (S₁ - S₂)‖ := by congr 1; abel
    _ ≤ ‖f - S₁‖ + ‖S₁ - S₂‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hN_err (ht₀_err t ht ht_lt)
    _ = ε := add_halves ε

/-- Explicit compact-cutoff Gaussian-translate approximation for any fixed `M : ℝ`: whenever `M` is
chosen so that `‖f - f · χ_{[-M, M]}‖ < ε` in `L²(ℝ)`, there exist `N : ℕ` and `t₀ > 0` such that
for all `t ≠ 0` with `|t| < t₀`, replacing `f` by `Set.indicator (Set.Icc (-M) M) f` in
`Real.gaussianBumpCoeff` approximates `f` within `ε` in `L²(ℝ)`. -/
theorem exists_gaussianBumpCoeff_indicator_Icc_lt_of_norm_lt
    (f : Lp ℝ 2 (volume : Measure ℝ)) {M ε : ℝ}
    (hM : ‖f - ((Lp.memLp f).indicator
        (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
        (Set.indicator (Icc (-M) M) (f : ℝ → ℝ))‖ < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ‖f - ∑ n ∈ Finset.range (N + 1),
        Real.gaussianBumpCoeff (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) N t n •
          gaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  set fM := ((Lp.memLp f).indicator
    (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
    (Set.indicator (Icc (-M) M) (f : ℝ → ℝ))
  let δ : ℝ := ε - ‖f - fM‖
  have hδ_pos : 0 < δ := sub_pos.mpr hM
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_hermiteDerivCoeff_indicator_Icc_sum f M coeFn_gaussianDerivLp)
    (δ / 2) (half_pos hδ_pos)
  have hN_err :
      ‖fM - ∑ k ∈ Finset.range (N + 1),
          Real.hermiteDerivCoeff (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) k •
            gaussianDerivLp k‖ < δ / 2 := by
    have hd := hN N le_rfl
    rwa [dist_eq_norm, norm_sub_rev] at hd
  obtain ⟨t₀, ht₀_pos, ht₀_err⟩ :=
    exists_norm_hermiteDerivCoeff_sum_sub_gaussianBumpCoeff_lt
      (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) N (half_pos hδ_pos)
  refine ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  set S₁ := ∑ k ∈ Finset.range (N + 1),
    Real.hermiteDerivCoeff (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) k • gaussianDerivLp k
  set S₂ := ∑ n ∈ Finset.range (N + 1),
    Real.gaussianBumpCoeff (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) N t n •
      gaussianTranslateLp ((n : ℝ) * t)
  have hstep := ht₀_err t ht ht_lt
  calc
    ‖f - S₂‖ = ‖(f - fM) + (fM - S₁) + (S₁ - S₂)‖ := by congr 1; abel
    _ ≤ ‖(f - fM) + (fM - S₁)‖ + ‖S₁ - S₂‖ := norm_add_le _ _
    _ ≤ ‖f - fM‖ + ‖fM - S₁‖ + ‖S₁ - S₂‖ := by linarith [norm_add_le (f - fM) (fM - S₁)]
    _ < ‖f - fM‖ + δ / 2 + δ / 2 := by linarith
    _ = ε := by dsimp [δ]; ring

/-- Existential compact-cutoff Gaussian-translate approximation for arbitrary `f ∈ L²(ℝ)`: for
every `ε > 0`, there exist `M > 0`, `N : ℕ`, and `t₀ > 0` such that `‖f - f · χ_{[-M, M]}‖ < ε`
and for all `t ≠ 0` with `|t| < t₀`, the explicit coefficients
`Real.gaussianBumpCoeff (Set.indicator (Set.Icc (-M) M) f) N t n` approximate `f` within `ε` in
`L²(ℝ)`. -/
theorem exists_cutoff_and_gaussianBumpCoeff_lt
    (f : Lp ℝ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0,
      ‖f - ((Lp.memLp f).indicator
          (measurableSet_Icc (a := -M) (b := M)).nullMeasurableSet).toLp
          (Set.indicator (Icc (-M) M) (f : ℝ → ℝ))‖ < ε ∧
        ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
          ‖f - ∑ n ∈ Finset.range (N + 1),
            Real.gaussianBumpCoeff (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) N t n •
              gaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  obtain ⟨M, hM_pos, hM_err, _, _⟩ := exists_indicator_Icc_lp_approx f hε
  exact ⟨M, hM_pos, hM_err, exists_gaussianBumpCoeff_indicator_Icc_lt_of_norm_lt f hM_err⟩

/-- Unconditional punctured-interval `L²(ℝ)` Gaussian-translate approximation: for every
`f ∈ L²(ℝ)` and `ε > 0`, there exist `N : ℕ` and `t₀ > 0` such that for every nonzero `t : ℝ` with
`|t| < t₀`, there exists `a : ℕ → ℝ` satisfying
`‖f - ∑_{n = 0}^N a_n • gaussianTranslateLp (n * t)‖ < ε`. -/
theorem exists_punctured_gaussianTranslateLp_sum_lt
    (f : Lp ℝ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ∃ a : ℕ → ℝ,
        ‖f - ∑ n ∈ Finset.range (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  obtain ⟨M, _, _, N, t₀, ht₀_pos, happrox⟩ := exists_cutoff_and_gaussianBumpCoeff_lt f hε
  exact ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦
    ⟨Real.gaussianBumpCoeff (Set.indicator (Icc (-M) M) (f : ℝ → ℝ)) N t, happrox t ht ht_lt⟩⟩

/-- Literal integral-norm version of `MeasureTheory.exists_punctured_gaussianTranslateLp_sum_lt`. -/
theorem exists_punctured_l2_integral_sub_gaussian_sum_lt
    (f : Lp ℝ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ∃ a : ℕ → ℝ,
        Real.sqrt (∫ x : ℝ,
          |(f : ℝ → ℝ) x -
            ∑ n ∈ Finset.range (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) < ε := by
  obtain ⟨N, t₀, ht₀_pos, happrox⟩ := exists_punctured_gaussianTranslateLp_sum_lt f hε
  refine ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  obtain ⟨a, ha⟩ := happrox t ht ht_lt
  refine ⟨a, ?_⟩
  rwa [← norm_sub_sum_gaussianTranslateLp_eq_sqrt_integral]

/-! ### 4. Right-translate Gaussian approximation and span density in `L²(ℝ)` -/

/-- Right-translate Gaussian approximation in `L²(ℝ)`: for every `f ∈ L²(ℝ)` and `ε > 0`, there
exist a positive step `t > 0`, a degree `N : ℕ`, and real coefficients `a : ℕ → ℝ` such that
`‖f - ∑_{n = 0}^N a_n • gaussianTranslateLp (n * t)‖ < ε`. -/
theorem exists_gaussianTranslateLp_sum_lt
    (f : Lp ℝ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, ∃ N : ℕ, ∃ a : ℕ → ℝ,
      ‖f - ∑ n ∈ Finset.range (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  obtain ⟨N, t₀, ht₀_pos, happrox⟩ := exists_punctured_gaussianTranslateLp_sum_lt f hε
  have ht_pos : 0 < t₀ / 2 := half_pos ht₀_pos
  have ht_lt : |t₀ / 2| < t₀ := by
    rw [abs_of_pos ht_pos]
    exact half_lt_self ht₀_pos
  obtain ⟨a, ha⟩ := happrox (t₀ / 2) ht_pos.ne' ht_lt
  exact ⟨t₀ / 2, ht_pos, N, a, ha⟩

/-- Literal integral-norm right-translate Gaussian approximation in `L²(ℝ)`: for every
`f ∈ L²(ℝ)` and `ε > 0`, there exist `t > 0`, `N : ℕ`, and `a : ℕ → ℝ` such that
`√(∫ x, |f(x) - ∑_{n = 0}^N a_n exp (-(x - n t)^2)|^2 dx) < ε`. -/
theorem exists_l2_integral_sub_gaussian_sum_lt
    (f : Lp ℝ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, ∃ N : ℕ, ∃ a : ℕ → ℝ,
      Real.sqrt (∫ x : ℝ,
        |(f : ℝ → ℝ) x -
          ∑ n ∈ Finset.range (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) < ε := by
  obtain ⟨t, ht_pos, N, a, ha⟩ := exists_gaussianTranslateLp_sum_lt f hε
  refine ⟨t, ht_pos, N, a, ?_⟩
  rwa [← norm_sub_sum_gaussianTranslateLp_eq_sqrt_integral]

/-- The `ℝ`-linear span of right-translated Gaussians `{x ↦ exp (-(x - s)^2) | s ≥ 0}` is dense in
`L²(ℝ)`. -/
theorem dense_span_gaussianTranslateLp_Ici :
    Dense ((Submodule.span ℝ (gaussianTranslateLp '' Set.Ici (0 : ℝ))) :
      Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨t, ht_pos, N, a, ha⟩ := exists_gaussianTranslateLp_sum_lt f hε
  refine ⟨∑ n ∈ Finset.range (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t), ?_, ?_⟩
  · rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  · refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ (a n) (Submodule.subset_span ?_)
    exact ⟨(n : ℝ) * t, mul_nonneg (Nat.cast_nonneg n) ht_pos.le, rfl⟩

/-- The `ℝ`-linear span of all single-variance Gaussian translates `{x ↦ exp (-(x - s)^2) | s : ℝ}`
is dense in `L²(ℝ)`. -/
theorem dense_span_range_gaussianTranslateLp :
    Dense ((Submodule.span ℝ (Set.range gaussianTranslateLp)) :
      Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  refine dense_span_gaussianTranslateLp_Ici.mono ?_
  exact Submodule.span_mono (Set.image_subset_range gaussianTranslateLp (Set.Ici (0 : ℝ)))

/-! ### 5. Intended-domain benchmark witnesses and branch sharpness -/

private lemma memLp_two_and_integrable_exp_of_continuous_indicator
    {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    MemLp (Set.indicator (Icc a b) g) 2 volume ∧
      Integrable (fun x : ℝ ↦ Set.indicator (Icc a b) g x * Real.exp (x ^ 2 / 2)) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hg.continuousOn
  have hind_one : MemLp (Set.indicator (Icc a b) (1 : ℝ → ℝ)) 2 volume :=
    memLp_indicator_const 2 (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_Icc_lt_top (a := a) (b := b)).ne)
  have hmeas : AEStronglyMeasurable (Set.indicator (Icc a b) g) volume :=
    hg.aestronglyMeasurable.indicator (measurableSet_Icc (a := a) (b := b))
  have hmem : MemLp (Set.indicator (Icc a b) g) 2 volume := by
    refine (hind_one.const_mul (max C 0)).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc a b
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one, Real.norm_eq_abs]
      exact (hC x hx).trans (le_max_left C 0)
    · simp [Set.indicator_of_notMem hx]
  let fLp : Lp ℝ 2 (volume : Measure ℝ) := hmem.toLp (Set.indicator (Icc a b) g)
  let M : ℝ := max |a| |b|
  have hsub : Icc a b ⊆ Icc (-M) M := by
    intro x hx
    have hM : |x| ≤ M := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have ha : -M ≤ -|a| := neg_le_neg (le_max_left |a| |b|)
        linarith [neg_abs_le a, hx.1]
      · exact hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
    exact abs_le.mp hM
  have hint :
      Integrable (fun x : ℝ ↦ Set.indicator (Icc a b) g x * Real.exp (x ^ 2 / 2)) volume := by
    refine (integrable_indicator_Icc_mul_exp_half_sq fLp M).congr ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    by_cases hx_ab : x ∈ Icc a b
    · have hx_M : x ∈ Icc (-M) M := hsub hx_ab
      rw [Set.indicator_of_mem hx_M, hx]
    · by_cases hx_M : x ∈ Icc (-M) M
      · rw [Set.indicator_of_mem hx_M, hx, Set.indicator_of_notMem hx_ab]
      · rw [Set.indicator_of_notMem hx_M, Set.indicator_of_notMem hx_ab]
  exact ⟨hmem, hint⟩

private lemma sqrt_integral_indicator_approx_of_memLp
    {g : ℝ → ℝ} (hmem : MemLp g 2 volume)
    (hg_int : Integrable (fun x : ℝ ↦ g x * Real.exp (x ^ 2 / 2)) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      Real.sqrt (∫ x : ℝ,
        |g x -
          ∑ n ∈ Finset.range (N + 1),
            Real.gaussianBumpCoeff g N t n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) < ε := by
  let fLp : Lp ℝ 2 (volume : Measure ℝ) := hmem.toLp g
  have hfLp_ae : (fLp : ℝ → ℝ) =ᵐ[volume] g := hmem.coeFn_toLp
  have hfLp_int : Integrable (fun x : ℝ ↦ (fLp : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) volume := by
    refine hg_int.congr ?_
    filter_upwards [hfLp_ae] with x hx
    rw [hx]
  obtain ⟨N, t₀, ht₀_pos, happrox⟩ :=
    exists_l2_integral_gaussianBumpCoeff_lt_of_integrable fLp hfLp_int hε
  refine ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  have hcoeff : ∀ n : ℕ,
      Real.gaussianBumpCoeff (fLp : ℝ → ℝ) N t n = Real.gaussianBumpCoeff g N t n :=
    fun n ↦ Real.gaussianBumpCoeff_congr_ae hfLp_ae N t n
  have hint_eq :
      (∫ x : ℝ,
          |g x -
            ∑ n ∈ Finset.range (N + 1),
              Real.gaussianBumpCoeff g N t n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) =
        ∫ x : ℝ,
          |(fLp : ℝ → ℝ) x -
            ∑ n ∈ Finset.range (N + 1),
              Real.gaussianBumpCoeff (fLp : ℝ → ℝ) N t n *
                Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hfLp_ae] with x hx
    simp_rw [hcoeff]
    rw [hx]
  rw [hint_eq]
  exact happrox t ht ht_lt

/-- Benchmark on the negative-interval characteristic function `χ_{[-11, -10]}`: its support lies
strictly in `(-∞, 0)`, its squared `L²(ℝ)` integral equals `1`, its `e^{x^2 / 2}`-weighted product
is integrable, and for every `ε > 0` it is approximated within `ε` in literal `L²(ℝ)` norm by
right-translated Gaussians `e^{-(x - n t)^2}` with centers `n * t ≥ 0` and explicit coefficients
`Real.gaussianBumpCoeff`. -/
theorem exists_gaussianBumpCoeff_approx_indicator_neg_eleven_neg_ten :
    let g : ℝ → ℝ := Set.indicator (Icc (-11 : ℝ) (-10)) 1
    (∀ x ∈ Function.support g, x < 0) ∧
      (∫ x : ℝ, |g x| ^ 2 = 1) ∧
      Integrable (fun x : ℝ ↦ g x * Real.exp (x ^ 2 / 2)) volume ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ t > 0, ∃ N : ℕ,
          (∀ n ∈ Finset.range (N + 1), 0 ≤ (n : ℝ) * t) ∧
          Real.sqrt (∫ x : ℝ,
            |g x -
              ∑ n ∈ Finset.range (N + 1),
                Real.gaussianBumpCoeff g N t n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) < ε := by
  intro g
  obtain ⟨hmem, hint⟩ :=
    memLp_two_and_integrable_exp_of_continuous_indicator continuous_const (-11 : ℝ) (-10)
  refine ⟨?_, ?_, hint, ?_⟩
  · intro x hx
    have hx_mem : x ∈ Icc (-11 : ℝ) (-10) := by
      by_contra hnot
      exact hx (Set.indicator_of_notMem hnot 1)
    linarith [hx_mem.2]
  · have hpt :
        (fun x : ℝ ↦ |g x| ^ 2) = Set.indicator (Icc (-11 : ℝ) (-10)) (fun _ : ℝ ↦ (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ Icc (-11 : ℝ) (-10) <;> simp [g, hx]
    rw [hpt, integral_indicator (measurableSet_Icc (a := (-11 : ℝ)) (b := -10)),
      setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-11 : ℝ) ≤ -10)]
    norm_num
  · intro ε hε
    obtain ⟨N, t₀, ht₀_pos, happrox⟩ := sqrt_integral_indicator_approx_of_memLp hmem hint hε
    have ht_pos : 0 < t₀ / 2 := half_pos ht₀_pos
    have ht_lt : |t₀ / 2| < t₀ := by
      rw [abs_of_pos ht_pos]
      exact half_lt_self ht₀_pos
    exact ⟨t₀ / 2, ht_pos, N, fun n _ ↦ mul_nonneg (Nat.cast_nonneg n) ht_pos.le,
      happrox (t₀ / 2) ht_pos.ne' ht_lt⟩

/-- Benchmark on the discontinuous piecewise-quadratic function `(x - 1)^2 χ_{[-1, 2]}(x)`: it
belongs to `L²(ℝ)` with `e^{x^2 / 2}`-integrable product, and for every `ε > 0` there exist `N : ℕ`
and `t₀ > 0` such that the uncut `Real.gaussianBumpCoeff` formula approximates it within `ε` in
literal `L²(ℝ)` norm for all nonzero `t` with `|t| < t₀`. -/
theorem exists_gaussianBumpCoeff_approx_sq_sub_one_indicator :
    let g : ℝ → ℝ := Set.indicator (Icc (-1 : ℝ) 2) (fun x : ℝ ↦ (x - 1) ^ 2)
    MemLp g 2 volume ∧
      Integrable (fun x : ℝ ↦ g x * Real.exp (x ^ 2 / 2)) volume ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
          Real.sqrt (∫ x : ℝ,
            |g x -
              ∑ n ∈ Finset.range (N + 1),
                Real.gaussianBumpCoeff g N t n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) < ε := by
  intro g
  have hcont : Continuous (fun x : ℝ ↦ (x - 1) ^ 2) := (continuous_id.sub continuous_const).pow 2
  obtain ⟨hmem, hint⟩ := memLp_two_and_integrable_exp_of_continuous_indicator hcont (-1 : ℝ) 2
  exact ⟨hmem, hint, fun hε ↦ sqrt_integral_indicator_approx_of_memLp hmem hint hε⟩

/-- The Cauchy-type rational profile `x ↦ (1 + x ^ 2)⁻¹` belongs to `L²(ℝ)`. -/
theorem memLp_two_inv_one_add_sq :
    MemLp (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ fun x ↦ by dsimp; positivity
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  refine integrable_inv_one_add_sq.mono' (hcont.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hden : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hinv_le : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
  have hinv_pos : 0 < (1 + x ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos hinv_pos 2), sq]
  nlinarith

/-- The smooth, strictly positive, non-compactly-supported function
`x ↦ (1 + x ^ 2)⁻¹ * Real.exp (-(x ^ 2 / 2))` belongs to `L²(ℝ)`. -/
theorem memLp_two_inv_one_add_sq_mul_exp_neg_half_sq :
    MemLp (fun x : ℝ ↦ (1 + x ^ 2)⁻¹ * Real.exp (-(x ^ 2 / 2))) 2 volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ (1 + x ^ 2)⁻¹ * Real.exp (-(x ^ 2 / 2))) volume :=
    ((continuous_const.add (continuous_id.pow 2)).inv₀ fun x ↦ by dsimp; positivity).mul
      (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2).neg) |>.aestronglyMeasurable
  refine memLp_two_inv_one_add_sq.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hexp_le : Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  have hinv_pos : 0 < (1 + x ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hinv_pos (Real.exp_pos _))]
  nlinarith

/-- Multiplying `x ↦ (1 + x ^ 2)⁻¹ * Real.exp (-(x ^ 2 / 2))` by `Real.exp (x ^ 2 / 2)` yields an
integrable function on `ℝ`. -/
theorem integrable_inv_one_add_sq_mul_exp_neg_half_sq_mul_exp :
    Integrable
      (fun x : ℝ ↦ ((1 + x ^ 2)⁻¹ * Real.exp (-(x ^ 2 / 2))) * Real.exp (x ^ 2 / 2)) volume := by
  refine integrable_inv_one_add_sq.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_assoc, ← Real.exp_add]
  simp

/-- Non-compactly-supported intended-domain witness for the uncut `Real.gaussianBumpCoeff` formula:
`g(x) = (1 + x ^ 2)⁻¹ exp (-x ^ 2 / 2)` is strictly positive on all of `ℝ`, belongs to `L²(ℝ)` with
`g(x) exp (x ^ 2 / 2)` integrable, and is approximated within any `ε > 0` in literal `L²(ℝ)` norm
by `Real.gaussianBumpCoeff g N t n` for all `0 < |t| < t₀`. -/
theorem exists_gaussianBumpCoeff_approx_inv_one_add_sq_exp :
    let g : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹ * Real.exp (-(x ^ 2 / 2))
    (∀ x : ℝ, 0 < g x) ∧
      MemLp g 2 volume ∧
      Integrable (fun x : ℝ ↦ g x * Real.exp (x ^ 2 / 2)) volume ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
          Real.sqrt (∫ x : ℝ,
            |g x -
              ∑ n ∈ Finset.range (N + 1),
                Real.gaussianBumpCoeff g N t n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) < ε := by
  intro g
  refine ⟨fun x ↦ mul_pos (inv_pos.mpr (by positivity)) (Real.exp_pos _),
    memLp_two_inv_one_add_sq_mul_exp_neg_half_sq,
    integrable_inv_one_add_sq_mul_exp_neg_half_sq_mul_exp,
    fun hε ↦ sqrt_integral_indicator_approx_of_memLp
      memLp_two_inv_one_add_sq_mul_exp_neg_half_sq
      integrable_inv_one_add_sq_mul_exp_neg_half_sq_mul_exp hε⟩

/-- Branch-sharpness witness: although `x ↦ (1 + x ^ 2)⁻¹` belongs to `L²(ℝ)`, its
`e^{x^2 / 2}`-weighted product `x ↦ (1 + x ^ 2)⁻¹ * Real.exp (x ^ 2 / 2)` is **not** Lebesgue
integrable on `ℝ`. -/
theorem not_integrable_inv_one_add_sq_mul_exp_half_sq :
    ¬ Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹ * Real.exp (x ^ 2 / 2)) volume := by
  intro hint
  have hconst_int : Integrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume := by
    refine hint.mono' aestronglyMeasurable_const (Eventually.of_forall fun x ↦ ?_)
    have hexp : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (x ^ 2 / 2)
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hhalf_le : (1 / 2 : ℝ) ≤ (1 + x ^ 2)⁻¹ * Real.exp (x ^ 2 / 2) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hpos]
      linarith
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact hhalf_le
  have hfin : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff_isFiniteMeasure (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp hconst_int
  exact hfin.measure_univ_lt_top.ne Real.volume_univ

/-- Compact-cutoff approximation benchmark on `x ↦ (1 + x ^ 2)⁻¹`: despite
`¬ Integrable (fun x ↦ (1 + x ^ 2)⁻¹ * Real.exp (x ^ 2 / 2)) volume`, for every `ε > 0` there exist
`M > 0`, `N : ℕ`, and `t₀ > 0` such that the truncated `Real.gaussianBumpCoeff` formula
approximates `x ↦ (1 + x ^ 2)⁻¹` within `ε` in literal `L²(ℝ)` norm for all `0 < |t| < t₀`. -/
theorem exists_cutoff_gaussianBumpCoeff_approx_inv_one_add_sq {ε : ℝ} (hε : 0 < ε) :
    let g : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
    ∃ M > 0, ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      Real.sqrt (∫ x : ℝ,
        |g x -
          ∑ n ∈ Finset.range (N + 1),
            Real.gaussianBumpCoeff (Set.indicator (Icc (-M) M) g) N t n *
              Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) < ε := by
  intro g
  let fLp : Lp ℝ 2 (volume : Measure ℝ) := memLp_two_inv_one_add_sq.toLp g
  have hfLp_ae : (fLp : ℝ → ℝ) =ᵐ[volume] g := memLp_two_inv_one_add_sq.coeFn_toLp
  obtain ⟨M, hM_pos, _, N, t₀, ht₀_pos, happrox⟩ := exists_cutoff_and_gaussianBumpCoeff_lt fLp hε
  refine ⟨M, hM_pos, N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  have hind_ae :
      Set.indicator (Icc (-M) M) (fLp : ℝ → ℝ) =ᵐ[volume] Set.indicator (Icc (-M) M) g := by
    filter_upwards [hfLp_ae] with x hx
    by_cases hxm : x ∈ Icc (-M) M <;> simp [hxm, hx]
  have hcoeff : ∀ n : ℕ,
      Real.gaussianBumpCoeff (Set.indicator (Icc (-M) M) (fLp : ℝ → ℝ)) N t n =
        Real.gaussianBumpCoeff (Set.indicator (Icc (-M) M) g) N t n :=
    fun n ↦ Real.gaussianBumpCoeff_congr_ae hind_ae N t n
  have hint_eq :
      (∫ x : ℝ,
          |g x -
            ∑ n ∈ Finset.range (N + 1),
              Real.gaussianBumpCoeff (Set.indicator (Icc (-M) M) g) N t n *
                Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2) =
        ∫ x : ℝ,
          |(fLp : ℝ → ℝ) x -
            ∑ n ∈ Finset.range (N + 1),
              Real.gaussianBumpCoeff (Set.indicator (Icc (-M) M) (fLp : ℝ → ℝ)) N t n *
                Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hfLp_ae] with x hx
    simp_rw [hcoeff]
    rw [hx]
  rw [hint_eq, ← norm_sub_sum_gaussianTranslateLp_eq_sqrt_integral]
  exact happrox t ht ht_lt

end MeasureTheory

end Papers.arxiv_0805_3795
