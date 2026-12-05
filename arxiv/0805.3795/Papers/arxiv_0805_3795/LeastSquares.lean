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

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_0805_3795.FiniteDifference

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Continuous Least-Squares Gaussian Approximation and Normal Equations

This module formalizes Section 3 of Craig Calcaterra and Axel Boldt,
*Approximating with Gaussians* (`arXiv:0805.3795v1`):

1. **Gram / normal-equation matrix and Gaussian inner products**:
   The symmetric `(N + 1) × (N + 1)` matrix `Real.gaussianGramMatrix` with entries
   `√(π / 2) * exp (-((k² + j² - (k + j)² / 2) * t²))`, the exact Gaussian overlap integral
   `Real.integral_gaussianTranslate_mul_gaussianTranslate`, the `L²(ℝ)` inner-product formula
   `MeasureTheory.inner_gaussianTranslateLp`, and the identification
   `Real.gaussianGramMatrix_eq_gram`.
2. **Linear independence, positive definiteness, and invertibility**:
   Linear independence of arbitrary families of distinct Gaussian translates in `L²(ℝ)`
   (`MeasureTheory.linearIndependent_gaussianTranslateLp`), strict positive definiteness
   (`Real.posDef_gaussianGramMatrix`), positivity of the determinant
   (`Real.det_gaussianGramMatrix_pos`), and invertibility (`Real.isUnit_gaussianGramMatrix`,
   `Real.isUnit_det_gaussianGramMatrix`) whenever `t ≠ 0`, together with the degenerate
   `t = 0` boundary (`Real.gaussianGramMatrix_zero`, `Real.det_gaussianGramMatrix_zero`,
   `Real.not_isUnit_det_gaussianGramMatrix_zero`).
3. **Continuous least-squares error, normal equations, and unique global minimizer**:
   The `L²` error functional `MeasureTheory.leastSquaresError` and its Hilbert-space norm-squared
   identity `MeasureTheory.leastSquaresError_eq_norm_sq`, the right-hand side inner-product vector
   `MeasureTheory.gaussianInnerVec`, the normal-equation solution
   `MeasureTheory.leastSquaresCoeffs`, the exact partial derivatives
   (`MeasureTheory.hasDerivAt_leastSquaresError_update`,
   `MeasureTheory.deriv_leastSquaresError_update`), equivalence with the normal equations
   (`MeasureTheory.deriv_leastSquaresError_eq_zero_iff`,
   `MeasureTheory.eq_leastSquaresCoeffs_iff_normal_eq`), and the orthogonal decomposition /
   unique global minimizer theorems (`MeasureTheory.leastSquaresError_eq_leastSquaresCoeffs_add`,
   `MeasureTheory.leastSquaresError_leastSquaresCoeffs_le`,
   `MeasureTheory.leastSquaresError_leastSquaresCoeffs_lt_of_ne`,
   `MeasureTheory.eq_leastSquaresCoeffs_of_leastSquaresError_le`).

## Main declarations

* `Real.gaussianGramMatrix`, `Real.gaussianGramMatrix_isSymm`: the `(N + 1) × (N + 1)` symmetric
  Gram matrix of the shifted Gaussians `x ↦ exp (-(x - n * t) ^ 2)`.
* `Real.integral_gaussianTranslate_mul_gaussianTranslate`,
  `MeasureTheory.inner_gaussianTranslateLp`, `Real.gaussianGramMatrix_eq_gram`: exact Gaussian
  overlap integral and identification with `Matrix.gram` in `L²(ℝ)`.
* `MeasureTheory.linearIndependent_gaussianTranslateLp`: linear independence in `L²(ℝ)` of
  any family of Gaussian translates with injective shift parameters.
* `Real.posDef_gaussianGramMatrix`, `Real.det_gaussianGramMatrix_pos`,
  `Real.isUnit_gaussianGramMatrix`, `Real.isUnit_det_gaussianGramMatrix`: positive definiteness,
  strictly positive determinant, and invertibility of `Real.gaussianGramMatrix N t` for `t ≠ 0`.
* `Real.gaussianGramMatrix_zero`, `Real.det_gaussianGramMatrix_zero`,
  `Real.not_isUnit_det_gaussianGramMatrix_zero`: singularity boundary at `t = 0` for `1 ≤ N`.
* `MeasureTheory.leastSquaresError`, `MeasureTheory.leastSquaresError_eq_norm_sq`: continuous
  `L²` least-squares objective `E₂` and its exact Hilbert norm-squared identity.
* `MeasureTheory.gaussianInnerVec`, `MeasureTheory.gaussianInnerVec_eq_inner`,
  `MeasureTheory.leastSquaresCoeffs`, `MeasureTheory.mulVec_leastSquaresCoeffs`: the normal-equation
  right-hand side vector and unique solution `M⁻¹ *ᵥ b`.
* `MeasureTheory.hasDerivAt_leastSquaresError_update`,
  `MeasureTheory.deriv_leastSquaresError_update`,
  `MeasureTheory.deriv_leastSquaresError_eq_zero_iff`,
  `MeasureTheory.eq_leastSquaresCoeffs_iff_normal_eq`: partial derivatives of `E₂` and equivalence
  between stationary points and the normal equations.
* `MeasureTheory.leastSquaresError_eq_leastSquaresCoeffs_add`,
  `MeasureTheory.leastSquaresError_leastSquaresCoeffs_le`,
  `MeasureTheory.leastSquaresError_leastSquaresCoeffs_lt_of_ne`,
  `MeasureTheory.eq_leastSquaresCoeffs_of_leastSquaresError_le`: Pythagoras decomposition and
  strict global optimality of `MeasureTheory.leastSquaresCoeffs`.

## Source correspondence

* Section 3 (Least-squares normal equations): `MeasureTheory.leastSquaresError`,
  `Real.gaussianGramMatrix`, `MeasureTheory.gaussianInnerVec`, `MeasureTheory.leastSquaresCoeffs`,
  `MeasureTheory.deriv_leastSquaresError_eq_zero_iff`, `Real.gaussianGramMatrix_isSymm`,
  `Real.isUnit_det_gaussianGramMatrix`, and
  `MeasureTheory.leastSquaresError_leastSquaresCoeffs_lt_of_ne`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_0805_3795

namespace Real

/-! ### 1. Gram / normal-equation matrix and Gaussian inner-product integral -/

/-- The `(N + 1) × (N + 1)` symmetric Gram matrix `M` of the shifted Gaussians
`x ↦ exp (-(x - n * t) ^ 2)` in `L²(ℝ)`, with `(j, k)`-entry
`√(π / 2) * exp (-((k² + j² - (k + j)² / 2) * t²))`. -/
noncomputable def gaussianGramMatrix (N : ℕ) (t : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun j k ↦
    Real.sqrt (Real.pi / 2) *
      Real.exp (-(((k : ℝ) ^ 2 + (j : ℝ) ^ 2 - ((k : ℝ) + (j : ℝ)) ^ 2 / 2) * t ^ 2))

/-- Unfolded `Matrix.of` definition of `Real.gaussianGramMatrix`. -/
theorem gaussianGramMatrix_def (N : ℕ) (t : ℝ) :
    gaussianGramMatrix N t =
      Matrix.of fun j k : Fin (N + 1) ↦
        Real.sqrt (Real.pi / 2) *
          Real.exp (-(((k : ℝ) ^ 2 + (j : ℝ) ^ 2 - ((k : ℝ) + (j : ℝ)) ^ 2 / 2) * t ^ 2)) := by
  rfl

@[simp, grind =]
theorem gaussianGramMatrix_apply (N : ℕ) (t : ℝ) (j k : Fin (N + 1)) :
    gaussianGramMatrix N t j k =
      Real.sqrt (Real.pi / 2) *
        Real.exp (-(((k : ℝ) ^ 2 + (j : ℝ) ^ 2 - ((k : ℝ) + (j : ℝ)) ^ 2 / 2) * t ^ 2)) := by
  rfl

/-- `Real.gaussianGramMatrix N t` is symmetric for every `N : ℕ` and `t : ℝ`. -/
theorem gaussianGramMatrix_isSymm (N : ℕ) (t : ℝ) : (gaussianGramMatrix N t).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, gaussianGramMatrix_apply]
  ring_nf

/-- At `t = 0`, every entry of `Real.gaussianGramMatrix N 0` equals `√(π / 2)`. -/
theorem gaussianGramMatrix_zero (N : ℕ) :
    gaussianGramMatrix N 0 = Matrix.of fun _ _ : Fin (N + 1) ↦ Real.sqrt (Real.pi / 2) := by
  ext j k
  simp

/-- At `t = 0`, `Real.gaussianGramMatrix N 0` has determinant `0` whenever `1 ≤ N`. -/
theorem det_gaussianGramMatrix_zero (N : ℕ) (hN : 1 ≤ N) :
    (gaussianGramMatrix N 0).det = 0 := by
  let i0 : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  let i1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i0, i1] at hval
  refine Matrix.det_zero_of_row_eq hne ?_
  ext k
  simp

/-- Sharpness boundary at `t = 0`: for `1 ≤ N`, `Real.gaussianGramMatrix N 0` is singular. -/
theorem not_isUnit_det_gaussianGramMatrix_zero (N : ℕ) (hN : 1 ≤ N) :
    ¬ IsUnit (gaussianGramMatrix N 0).det := by
  rw [det_gaussianGramMatrix_zero N hN]
  exact not_isUnit_zero

/-- The pointwise product of two translated Gaussians is Lebesgue integrable on `ℝ`. -/
theorem integrable_gaussianTranslate_mul_gaussianTranslate (s₁ s₂ : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-(x - s₁) ^ 2) * Real.exp (-(x - s₂) ^ 2)) volume := by
  have h_eq : (fun x : ℝ ↦ Real.exp (-(x - s₁) ^ 2) * Real.exp (-(x - s₂) ^ 2)) =
      fun x : ℝ ↦ Real.exp (-((s₁ - s₂) ^ 2 / 2)) *
        Real.exp (-2 * (x - (s₁ + s₂) / 2) ^ 2) := by
    ext x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [h_eq]
  exact ((integrable_exp_neg_mul_sq two_pos).comp_sub_right ((s₁ + s₂) / 2)).const_mul _

/-- Exact overlap integral of two translated Gaussians:
`∫ x : ℝ, exp (-(x - s₁) ^ 2) * exp (-(x - s₂) ^ 2) = √(π / 2) * exp (-((s₁ - s₂) ^ 2 / 2))`. -/
theorem integral_gaussianTranslate_mul_gaussianTranslate (s₁ s₂ : ℝ) :
    ∫ x : ℝ, Real.exp (-(x - s₁) ^ 2) * Real.exp (-(x - s₂) ^ 2) =
      Real.sqrt (Real.pi / 2) * Real.exp (-((s₁ - s₂) ^ 2 / 2)) := by
  have h_eq : (fun x : ℝ ↦ Real.exp (-(x - s₁) ^ 2) * Real.exp (-(x - s₂) ^ 2)) =
      fun x : ℝ ↦ Real.exp (-((s₁ - s₂) ^ 2 / 2)) *
        Real.exp (-2 * (x - (s₁ + s₂) / 2) ^ 2) := by
    ext x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [h_eq, integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-2 * x ^ 2)) ((s₁ + s₂) / 2),
    integral_gaussian 2, mul_comm]

end Real

namespace MeasureTheory

/-- Exact `L²(ℝ)` inner product of two translated Gaussians. -/
theorem inner_gaussianTranslateLp_eq (s₁ s₂ : ℝ) :
    inner ℝ (gaussianTranslateLp s₁) (gaussianTranslateLp s₂) =
      Real.sqrt (Real.pi / 2) * Real.exp (-((s₁ - s₂) ^ 2 / 2)) := by
  rw [L2.inner_def]
  have h_ae : (fun x : ℝ ↦ inner ℝ ((gaussianTranslateLp s₁ : ℝ → ℝ) x)
        ((gaussianTranslateLp s₂ : ℝ → ℝ) x)) =ᵐ[volume]
      fun x : ℝ ↦ Real.exp (-(x - s₁) ^ 2) * Real.exp (-(x - s₂) ^ 2) := by
    filter_upwards [coeFn_gaussianTranslateLp s₁, coeFn_gaussianTranslateLp s₂]
      with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  rw [integral_congr_ae h_ae]
  exact Real.integral_gaussianTranslate_mul_gaussianTranslate s₁ s₂

/-- The `L²(ℝ)` inner product of `gaussianTranslateLp (j * t)` and
`gaussianTranslateLp (k * t)` equals the `(j, k)`-entry of `Real.gaussianGramMatrix N t`. -/
theorem inner_gaussianTranslateLp (N : ℕ) (t : ℝ) (j k : Fin (N + 1)) :
    inner ℝ (gaussianTranslateLp ((j : ℝ) * t)) (gaussianTranslateLp ((k : ℝ) * t)) =
      Real.gaussianGramMatrix N t j k := by
  rw [inner_gaussianTranslateLp_eq, Real.gaussianGramMatrix_apply]
  congr 2
  ring

end MeasureTheory

namespace Real

/-- `Real.gaussianGramMatrix N t` coincides with the Hilbert-space Gram matrix of the family
`fun j ↦ gaussianTranslateLp (j * t)` in `L²(ℝ)`. -/
theorem gaussianGramMatrix_eq_gram (N : ℕ) (t : ℝ) :
    gaussianGramMatrix N t =
      Matrix.gram ℝ (fun j : Fin (N + 1) ↦ MeasureTheory.gaussianTranslateLp ((j : ℝ) * t)) := by
  ext j k
  rw [Matrix.gram_apply, MeasureTheory.inner_gaussianTranslateLp]

end Real

namespace MeasureTheory

/-! ### 2. Linear independence, positive definiteness, and invertibility -/

private noncomputable def expMulChar (r : ℝ) : Multiplicative ℝ →* ℝ where
  toFun x := Real.exp (r * Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' x y := by simp [mul_add, Real.exp_add]

private lemma expMulChar_injective : Function.Injective expMulChar := by
  intro r₁ r₂ h
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℝ))
  simp only [expMulChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_one] at h1
  exact Real.exp_injective h1

/-- Any family of translated Gaussians `gaussianTranslateLp (c i)` with injective shift
parameters `c : ι → ℝ` is linearly independent over `ℝ` in `L²(ℝ)`. -/
theorem linearIndependent_gaussianTranslateLp {ι : Type*} (c : ι → ℝ)
    (hc : Function.Injective c) :
    LinearIndependent ℝ (fun i ↦ gaussianTranslateLp (c i)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  have h_ae : (fun x : ℝ ↦ ∑ i ∈ s, g i * Real.exp (-(x - c i) ^ 2)) =ᵐ[volume]
      (0 : ℝ → ℝ) := by
    have h_sum_ae : (⇑(∑ i ∈ s, g i • gaussianTranslateLp (c i)) : ℝ → ℝ) =ᵐ[volume]
        fun x : ℝ ↦ ∑ i ∈ s, g i * Real.exp (-(x - c i) ^ 2) := by
      refine (Lp.coeFn_finsetSum s fun i ↦ g i • gaussianTranslateLp (c i)).trans ?_
      filter_upwards [s.eventually_all.mpr fun i _ ↦
        (Lp.coeFn_smul (g i) (gaussianTranslateLp (c i))).trans
          ((coeFn_gaussianTranslateLp (c i)).const_smul (g i))] with x hx
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i hi ↦ hx i hi
    have h_zero_ae : (⇑(∑ i ∈ s, g i • gaussianTranslateLp (c i)) : ℝ → ℝ) =ᵐ[volume]
        (0 : ℝ → ℝ) := by
      rw [hg]
      exact Lp.coeFn_zero ℝ 2 volume
    exact h_sum_ae.symm.trans h_zero_ae
  have h_cont : Continuous (fun x : ℝ ↦ ∑ i ∈ s, g i * Real.exp (-(x - c i) ^ 2)) := by
    fun_prop
  have h_pt : ∀ x : ℝ, ∑ i ∈ s, g i * Real.exp (-(x - c i) ^ 2) = 0 := by
    have h_eq := (h_cont.ae_eq_iff_eq (volume : Measure ℝ) continuous_zero).mp h_ae
    intro x
    exact congr_fun h_eq x
  have h_char_inj : Function.Injective (fun i : ι ↦ expMulChar (2 * c i)) :=
    expMulChar_injective.comp (fun i j hij ↦ hc (by linarith))
  have h_li := (linearIndependent_monoidHom (Multiplicative ℝ) ℝ).comp
    (fun i : ι ↦ expMulChar (2 * c i)) h_char_inj
  have h_sum_char :
      ∑ i ∈ s, (g i * Real.exp (-c i ^ 2)) • (expMulChar (2 * c i) : Multiplicative ℝ → ℝ) = 0 := by
    ext y
    let x : ℝ := Multiplicative.toAdd y
    have hx : (∑ i ∈ s, (g i * Real.exp (-c i ^ 2)) * Real.exp (2 * c i * x)) =
        Real.exp (x ^ 2) * ∑ i ∈ s, g i * Real.exp (-(x - c i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h_exp : Real.exp (-c i ^ 2) * Real.exp (2 * c i * x) =
          Real.exp (x ^ 2) * Real.exp (-(x - c i) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        (g i * Real.exp (-c i ^ 2)) * Real.exp (2 * c i * x)
          = g i * (Real.exp (-c i ^ 2) * Real.exp (2 * c i * x)) := by ring
        _ = g i * (Real.exp (x ^ 2) * Real.exp (-(x - c i) ^ 2)) := by rw [h_exp]
        _ = Real.exp (x ^ 2) * (g i * Real.exp (-(x - c i) ^ 2)) := by ring
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change (∑ i ∈ s, (g i * Real.exp (-c i ^ 2)) * Real.exp (2 * c i * x)) = 0
    rw [hx, h_pt x, mul_zero]
  have h_coeff :=
    (linearIndependent_iff'.mp h_li) s (fun i ↦ g i * Real.exp (-c i ^ 2)) h_sum_char
  intro i hi
  exact (mul_eq_zero.mp (h_coeff i hi)).resolve_right (Real.exp_ne_zero _)

end MeasureTheory

namespace Real

/-- Whenever `t ≠ 0`, `Real.gaussianGramMatrix N t` is strictly positive definite. -/
theorem posDef_gaussianGramMatrix (N : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (gaussianGramMatrix N t).PosDef := by
  have hc : Function.Injective (fun j : Fin (N + 1) ↦ (j : ℝ) * t) :=
    fun a b hab ↦ Fin.ext (Nat.cast_injective (mul_right_cancel₀ ht hab))
  rw [gaussianGramMatrix_eq_gram]
  exact Matrix.posDef_gram_of_linearIndependent
    (MeasureTheory.linearIndependent_gaussianTranslateLp _ hc)

/-- Whenever `t ≠ 0`, `Real.gaussianGramMatrix N t` has strictly positive determinant. -/
theorem det_gaussianGramMatrix_pos (N : ℕ) {t : ℝ} (ht : t ≠ 0) :
    0 < (gaussianGramMatrix N t).det :=
  (posDef_gaussianGramMatrix N ht).det_pos

/-- Whenever `t ≠ 0`, `Real.gaussianGramMatrix N t` is invertible as a matrix. -/
theorem isUnit_gaussianGramMatrix (N : ℕ) {t : ℝ} (ht : t ≠ 0) :
    IsUnit (gaussianGramMatrix N t) :=
  (posDef_gaussianGramMatrix N ht).isUnit

/-- Whenever `t ≠ 0`, the determinant of `Real.gaussianGramMatrix N t` is a unit in `ℝ`. -/
theorem isUnit_det_gaussianGramMatrix (N : ℕ) {t : ℝ} (ht : t ≠ 0) :
    IsUnit (gaussianGramMatrix N t).det :=
  isUnit_iff_ne_zero.mpr (det_gaussianGramMatrix_pos N ht).ne'

end Real

namespace MeasureTheory

/-! ### 3. Least-squares error, normal equations, and unique global minimizer -/

/-- The continuous `L²(ℝ)` least-squares error functional
`E₂(a₀, ..., a_N) = ∫ x, |f x - ∑ n, a n * exp (-(x - n * t) ^ 2)| ^ 2`. -/
noncomputable def leastSquaresError (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ} (t : ℝ)
    (a : Fin (N + 1) → ℝ) : ℝ :=
  ∫ x : ℝ, |(f : ℝ → ℝ) x - ∑ n : Fin (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2

/-- Unfolded function-level definition of `MeasureTheory.leastSquaresError`. -/
theorem leastSquaresError_def (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ} (t : ℝ) :
    leastSquaresError (N := N) f t = fun a : Fin (N + 1) → ℝ ↦
      ∫ x : ℝ, |(f : ℝ → ℝ) x - ∑ n : Fin (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2 :=
  by rfl

@[simp, grind =]
theorem leastSquaresError_apply (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ} (t : ℝ)
    (a : Fin (N + 1) → ℝ) :
    leastSquaresError f t a =
      ∫ x : ℝ, |(f : ℝ → ℝ) x - ∑ n : Fin (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2 :=
  by rfl

private lemma coeFn_sub_sum_gaussianTranslateLp (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ}
    (t : ℝ) (a : Fin (N + 1) → ℝ) :
    (⇑(f - ∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ (f : ℝ → ℝ) x -
        ∑ n : Fin (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2) := by
  have h_sum : (⇑(∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)) : ℝ → ℝ)
      =ᵐ[volume] fun x : ℝ ↦ ∑ n : Fin (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2) := by
    refine (Lp.coeFn_finsetSum Finset.univ fun n ↦
      a n • gaussianTranslateLp ((n : ℝ) * t)).trans ?_
    filter_upwards [Filter.eventually_all.mpr fun n : Fin (N + 1) ↦
      (Lp.coeFn_smul (a n) (gaussianTranslateLp ((n : ℝ) * t))).trans
        ((coeFn_gaussianTranslateLp ((n : ℝ) * t)).const_smul (a n))] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ ↦ hx n
  filter_upwards [Lp.coeFn_sub f (∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)),
    h_sum] with x hsub hsum
  rw [hsub, Pi.sub_apply, hsum]

/-- The integrand of `MeasureTheory.leastSquaresError f t a` is Lebesgue integrable on `ℝ`. -/
theorem integrable_leastSquaresError_integrand (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ}
    (t : ℝ) (a : Fin (N + 1) → ℝ) :
    Integrable (fun x : ℝ ↦
      |(f : ℝ → ℝ) x - ∑ n : Fin (N + 1), a n * Real.exp (-(x - (n : ℝ) * t) ^ 2)| ^ 2)
      volume := by
  let u : Lp ℝ 2 (volume : Measure ℝ) :=
    f - ∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)
  have hint := L2.integrable_inner (𝕜 := ℝ) u u
  refine hint.congr ?_
  filter_upwards [coeFn_sub_sum_gaussianTranslateLp f t a] with x hx
  change inner ℝ ((u : ℝ → ℝ) x) ((u : ℝ → ℝ) x) = _
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq, sq_abs]

/-- Exact Hilbert-space norm-squared identity for `MeasureTheory.leastSquaresError`:
`leastSquaresError f t a = ‖f - ∑ n, a n • gaussianTranslateLp (n * t)‖ ^ 2`. -/
theorem leastSquaresError_eq_norm_sq (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ} (t : ℝ)
    (a : Fin (N + 1) → ℝ) :
    leastSquaresError f t a =
      ‖f - ∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)‖ ^ 2 := by
  let u : Lp ℝ 2 (volume : Measure ℝ) :=
    f - ∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)
  rw [leastSquaresError_apply, ← real_inner_self_eq_norm_sq u, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sub_sum_gaussianTranslateLp f t a] with x hx
  change _ = inner ℝ ((u : ℝ → ℝ) x) ((u : ℝ → ℝ) x)
  rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq, sq_abs]

/-- The right-hand side vector `b` of the normal equations, whose `j`-th component is
`∫ x : ℝ, f x * exp (-(x - j * t) ^ 2)`. -/
noncomputable def gaussianInnerVec (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ) :
    Fin (N + 1) → ℝ :=
  fun j ↦ ∫ x : ℝ, (f : ℝ → ℝ) x * Real.exp (-(x - (j : ℝ) * t) ^ 2)

/-- Unfolded function-level definition of `MeasureTheory.gaussianInnerVec`. -/
theorem gaussianInnerVec_def (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ) :
    gaussianInnerVec f N t =
      fun j : Fin (N + 1) ↦ ∫ x : ℝ, (f : ℝ → ℝ) x * Real.exp (-(x - (j : ℝ) * t) ^ 2) := by
  rfl

@[simp, grind =]
theorem gaussianInnerVec_apply (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ)
    (j : Fin (N + 1)) :
    gaussianInnerVec f N t j =
      ∫ x : ℝ, (f : ℝ → ℝ) x * Real.exp (-(x - (j : ℝ) * t) ^ 2) := by
  rfl

/-- For every `f ∈ L²(ℝ)` and `s : ℝ`, the product `x ↦ f x * exp (-(x - s) ^ 2)` is integrable
on `ℝ`. -/
theorem integrable_mul_gaussianTranslate (f : Lp ℝ 2 (volume : Measure ℝ)) (s : ℝ) :
    Integrable (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (-(x - s) ^ 2)) volume := by
  refine (L2.integrable_inner (𝕜 := ℝ) (gaussianTranslateLp s) f).congr ?_
  filter_upwards [coeFn_gaussianTranslateLp s] with x hx
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx]

/-- Each entry `gaussianInnerVec f N t j` equals the `L²(ℝ)` inner product
`inner ℝ (gaussianTranslateLp (j * t)) f`. -/
theorem gaussianInnerVec_eq_inner (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ)
    (j : Fin (N + 1)) :
    gaussianInnerVec f N t j = inner ℝ (gaussianTranslateLp ((j : ℝ) * t)) f := by
  rw [gaussianInnerVec_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_gaussianTranslateLp ((j : ℝ) * t)] with x hx
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hx]

/-- The least-squares coefficient vector `M⁻¹ *ᵥ b` solving the normal equations
`Real.gaussianGramMatrix N t *ᵥ v = gaussianInnerVec f N t`. -/
noncomputable def leastSquaresCoeffs (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ) :
    Fin (N + 1) → ℝ :=
  (Real.gaussianGramMatrix N t)⁻¹ *ᵥ gaussianInnerVec f N t

/-- Unfolded matrix-inverse definition of `MeasureTheory.leastSquaresCoeffs`. -/
theorem leastSquaresCoeffs_def (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ) :
    leastSquaresCoeffs f N t = (Real.gaussianGramMatrix N t)⁻¹ *ᵥ gaussianInnerVec f N t := by
  rfl

private lemma sum_update_gaussianTranslateLp (t : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) (s : ℝ) :
    (∑ n : Fin (N + 1), Function.update a j s n • gaussianTranslateLp ((n : ℝ) * t)) =
      (∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)) +
        (s - a j) • gaussianTranslateLp ((j : ℝ) * t) := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single j ?_ (by simp)).trans ?_
  · intro n _ hnj
    simp [Function.update_of_ne hnj]
  · simp [sub_smul]

private lemma inner_sub_sum_gaussianTranslate (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ}
    (t : ℝ) (a : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    inner ℝ (f - ∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t))
        (gaussianTranslateLp ((j : ℝ) * t)) =
      gaussianInnerVec f N t j - (Real.gaussianGramMatrix N t *ᵥ a) j := by
  rw [inner_sub_left, sum_inner, real_inner_comm (gaussianTranslateLp ((j : ℝ) * t)) f,
    ← gaussianInnerVec_eq_inner f N t j]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_smul_left, inner_gaussianTranslateLp N t n j,
    (Real.gaussianGramMatrix_isSymm N t).apply j n, starRingEnd_apply, star_trivial, mul_comm]

/-- Exact partial derivative of `leastSquaresError` with respect to the `j`-th coefficient `a j`:
`∂E₂/∂a_j (a) = 2 * ((Real.gaussianGramMatrix N t *ᵥ a) j - gaussianInnerVec f N t j)`. -/
theorem hasDerivAt_leastSquaresError_update (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ}
    (t : ℝ) (a : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    HasDerivAt (fun s : ℝ ↦ leastSquaresError f t (Function.update a j s))
      (2 * ((Real.gaussianGramMatrix N t *ᵥ a) j - gaussianInnerVec f N t j)) (a j) := by
  let w : Lp ℝ 2 (volume : Measure ℝ) :=
    f - ∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t)
  let gj : Lp ℝ 2 (volume : Measure ℝ) := gaussianTranslateLp ((j : ℝ) * t)
  have h_quad : (fun s : ℝ ↦ leastSquaresError f t (Function.update a j s)) =
      fun s : ℝ ↦ ‖w‖ ^ 2 - 2 * ((s - a j) * inner ℝ w gj) + (s - a j) ^ 2 * ‖gj‖ ^ 2 := by
    ext s
    rw [leastSquaresError_eq_norm_sq, sum_update_gaussianTranslateLp, sub_add_eq_sub_sub]
    change ‖w - (s - a j) • gj‖ ^ 2 = _
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h_quad]
  have hd_sub : HasDerivAt (fun s : ℝ ↦ s - a j) 1 (a j) :=
    (hasDerivAt_id (a j)).sub_const (a j)
  have hd_lin : HasDerivAt (fun s : ℝ ↦ (s - a j) * inner ℝ w gj) (1 * inner ℝ w gj) (a j) :=
    hd_sub.mul_const (inner ℝ w gj)
  have hd_sq : HasDerivAt (fun s : ℝ ↦ (s - a j) ^ 2) (2 * (a j - a j) ^ (2 - 1) * 1) (a j) :=
    hd_sub.pow 2
  have hd_quad : HasDerivAt
      (fun s : ℝ ↦ ‖w‖ ^ 2 - 2 * ((s - a j) * inner ℝ w gj) + (s - a j) ^ 2 * ‖gj‖ ^ 2)
      (0 - 2 * (1 * inner ℝ w gj) + (2 * (a j - a j) ^ (2 - 1) * 1) * ‖gj‖ ^ 2) (a j) :=
    ((hasDerivAt_const (a j) (‖w‖ ^ 2)).sub (hd_lin.const_mul 2)).add
      (hd_sq.mul_const (‖gj‖ ^ 2))
  convert hd_quad using 1
  have hw : inner ℝ w gj = gaussianInnerVec f N t j - (Real.gaussianGramMatrix N t *ᵥ a) j :=
    inner_sub_sum_gaussianTranslate f t a j
  rw [hw]
  simp only [sub_self, Nat.add_one_sub_one, pow_one, mul_zero, zero_mul, add_zero, zero_sub,
    one_mul]
  ring

/-- `deriv` form of `MeasureTheory.hasDerivAt_leastSquaresError_update`. -/
theorem deriv_leastSquaresError_update (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ} (t : ℝ)
    (a : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    deriv (fun s : ℝ ↦ leastSquaresError f t (Function.update a j s)) (a j) =
      2 * ((Real.gaussianGramMatrix N t *ᵥ a) j - gaussianInnerVec f N t j) :=
  (hasDerivAt_leastSquaresError_update f t a j).deriv

/-- Equivalence between vanishing of all partial derivatives of `leastSquaresError` and the
normal equations `Real.gaussianGramMatrix N t *ᵥ a = gaussianInnerVec f N t`. -/
theorem deriv_leastSquaresError_eq_zero_iff (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ}
    (t : ℝ) (a : Fin (N + 1) → ℝ) :
    (∀ j : Fin (N + 1),
        deriv (fun s : ℝ ↦ leastSquaresError f t (Function.update a j s)) (a j) = 0) ↔
      Real.gaussianGramMatrix N t *ᵥ a = gaussianInnerVec f N t := by
  simp_rw [deriv_leastSquaresError_update, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero,
    ← funext_iff]

/-- For `t ≠ 0`, a vector `a` solves the normal equations if and only if it equals
`MeasureTheory.leastSquaresCoeffs f N t`. -/
theorem eq_leastSquaresCoeffs_iff_normal_eq (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ)
    {t : ℝ} (ht : t ≠ 0) (a : Fin (N + 1) → ℝ) :
    Real.gaussianGramMatrix N t *ᵥ a = gaussianInnerVec f N t ↔
      a = leastSquaresCoeffs f N t := by
  have hu := Real.isUnit_det_gaussianGramMatrix N ht
  constructor
  · intro ha
    calc
      a = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) *ᵥ a := (Matrix.one_mulVec a).symm
      _ = ((Real.gaussianGramMatrix N t)⁻¹ * Real.gaussianGramMatrix N t) *ᵥ a := by
          rw [Matrix.nonsing_inv_mul _ hu]
      _ = (Real.gaussianGramMatrix N t)⁻¹ *ᵥ (Real.gaussianGramMatrix N t *ᵥ a) := by
          rw [Matrix.mulVec_mulVec]
      _ = leastSquaresCoeffs f N t := by rw [ha, leastSquaresCoeffs_def]
  · intro ha
    rw [ha, leastSquaresCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mulVec]

/-- For `t ≠ 0`, `MeasureTheory.leastSquaresCoeffs f N t` satisfies the normal equations. -/
theorem mulVec_leastSquaresCoeffs (f : Lp ℝ 2 (volume : Measure ℝ)) (N : ℕ) {t : ℝ}
    (ht : t ≠ 0) :
    Real.gaussianGramMatrix N t *ᵥ leastSquaresCoeffs f N t = gaussianInnerVec f N t :=
  (eq_leastSquaresCoeffs_iff_normal_eq f N ht (leastSquaresCoeffs f N t)).mpr rfl

/-- Exact Pythagoras decomposition of `MeasureTheory.leastSquaresError` around
`MeasureTheory.leastSquaresCoeffs f N t` for `t ≠ 0`. -/
theorem leastSquaresError_eq_leastSquaresCoeffs_add (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ}
    {t : ℝ} (ht : t ≠ 0) (a : Fin (N + 1) → ℝ) :
    leastSquaresError f t a =
      leastSquaresError f t (leastSquaresCoeffs f N t) +
        ‖∑ n : Fin (N + 1),
          (a n - leastSquaresCoeffs f N t n) • gaussianTranslateLp ((n : ℝ) * t)‖ ^ 2 := by
  let c := leastSquaresCoeffs f N t
  let r : Lp ℝ 2 (volume : Measure ℝ) :=
    f - ∑ n : Fin (N + 1), c n • gaussianTranslateLp ((n : ℝ) * t)
  let d : Lp ℝ 2 (volume : Measure ℝ) :=
    ∑ n : Fin (N + 1), (a n - c n) • gaussianTranslateLp ((n : ℝ) * t)
  have h_decomp : f - ∑ n : Fin (N + 1), a n • gaussianTranslateLp ((n : ℝ) * t) = r - d := by
    dsimp [r, d]
    rw [sub_sub, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← add_smul, add_sub_cancel]
  have h_orth_j : ∀ j : Fin (N + 1), inner ℝ r (gaussianTranslateLp ((j : ℝ) * t)) = 0 := by
    intro j
    dsimp [r]
    rw [inner_sub_sum_gaussianTranslate, mulVec_leastSquaresCoeffs f N ht, sub_self]
  have h_orth : inner ℝ r d = 0 := by
    dsimp [d]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right, h_orth_j j, mul_zero]
  rw [leastSquaresError_eq_norm_sq f t a, leastSquaresError_eq_norm_sq f t c, h_decomp,
    norm_sub_sq_real, h_orth, mul_zero, sub_zero]

/-- Global optimality: for `t ≠ 0`, `MeasureTheory.leastSquaresCoeffs f N t` minimizes
`MeasureTheory.leastSquaresError f t` over all `a : Fin (N + 1) → ℝ`. -/
theorem leastSquaresError_leastSquaresCoeffs_le (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ}
    {t : ℝ} (ht : t ≠ 0) (a : Fin (N + 1) → ℝ) :
    leastSquaresError f t (leastSquaresCoeffs f N t) ≤ leastSquaresError f t a := by
  rw [leastSquaresError_eq_leastSquaresCoeffs_add f ht a]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Unique global minimizer: for `t ≠ 0` and any `a ≠ leastSquaresCoeffs f N t`,
`leastSquaresError f t (leastSquaresCoeffs f N t) < leastSquaresError f t a`. -/
theorem leastSquaresError_leastSquaresCoeffs_lt_of_ne (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ}
    {t : ℝ} (ht : t ≠ 0) {a : Fin (N + 1) → ℝ} (ha : a ≠ leastSquaresCoeffs f N t) :
    leastSquaresError f t (leastSquaresCoeffs f N t) < leastSquaresError f t a := by
  rw [leastSquaresError_eq_leastSquaresCoeffs_add f ht a]
  have hc : Function.Injective (fun n : Fin (N + 1) ↦ (n : ℝ) * t) :=
    fun i j hij ↦ Fin.ext (Nat.cast_injective (mul_right_cancel₀ ht hij))
  have hli := (Fintype.linearIndependent_iff).mp (linearIndependent_gaussianTranslateLp _ hc)
  have hsum_ne : ∑ n : Fin (N + 1),
      (a n - leastSquaresCoeffs f N t n) • gaussianTranslateLp ((n : ℝ) * t) ≠ 0 := by
    intro hzero
    apply ha
    ext n
    exact sub_eq_zero.mp (hli (fun k ↦ a k - leastSquaresCoeffs f N t k) hzero n)
  exact lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr hsum_ne))

/-- Uniqueness of any global minimizer of `MeasureTheory.leastSquaresError f t` when `t ≠ 0`. -/
theorem eq_leastSquaresCoeffs_of_leastSquaresError_le (f : Lp ℝ 2 (volume : Measure ℝ)) {N : ℕ}
    {t : ℝ} (ht : t ≠ 0) {a : Fin (N + 1) → ℝ}
    (hmin : ∀ b : Fin (N + 1) → ℝ, leastSquaresError f t a ≤ leastSquaresError f t b) :
    a = leastSquaresCoeffs f N t := by
  by_contra hne
  exact (leastSquaresError_leastSquaresCoeffs_lt_of_ne f ht hne).not_ge
    (hmin (leastSquaresCoeffs f N t))

end MeasureTheory

end Papers.arxiv_0805_3795
