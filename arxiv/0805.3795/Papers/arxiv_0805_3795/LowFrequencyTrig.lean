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

public import Papers.arxiv_0805_3795.GaussianWeightedFourier
public import Papers.arxiv_0805_3795.HermiteExpansion
import TauCeti.MeasureTheory.Function.WeightL2Isometry
/-!
# Low-Frequency Trigonometric Approximations in Gaussian-Weighted and Bounded-Interval `L²` Spaces

This module formalizes the density theorems of Section 4 of Craig Calcaterra and Axel Boldt,
*Approximating with Gaussians* (`arXiv:0805.3795v1`), building on
`Papers.arxiv_0805_3795.GaussianWeightedFourier`:
1. Density of low-frequency complex exponentials `∑_{n = 0}^N a_n exp (-i n t x)` in
   Gaussian-weighted `L²(ℝ, ℂ)` (Theorem 6).
2. Density of low-frequency real sine and cosine linear combinations on any finite interval
   `[a, b]` (for arbitrary small step `t` and for dyadic steps `t = 1 / 2 ^ j`), together with the
   explicit integral coefficient formula when the `e^{x²/2}`-weighted Gaussian convolution lies in
   `L²(ℝ, ℂ)`.
3. Even/odd function decomposition (`Real.evenPart`, `Real.oddPart`) and density of low-frequency
   cosine linear combinations in `L²([0, b], ℝ)`.

## Main declarations

* `MeasureTheory.realGaussianBumpCoeff`, `MeasureTheory.complexGaussianBumpCoeff`,
  `MeasureTheory.lowFreqTrigCoeff`: explicit Hermite–backward-difference Gaussian-bump and
  low-frequency trigonometric coefficients.
* `MeasureTheory.exists_complexGaussianBumpCoeff_approx_of_memLp`,
  `MeasureTheory.exists_complexGaussianTranslateLp_approx`: complex `L²(ℝ, ℂ)` approximation by
  translated Gaussians.
* `MeasureTheory.norm_gaussianWeightMeasure_sub_trigSum_le_sqrt_two_mul`: Fourier-side inequality
  bounding `‖f - ∑ a_n e^{-intx}‖_{2,G}` by `√2 ‖f₂ - ∑ a_n e^{-(x - nt)²}‖₂`.
* `MeasureTheory.exists_lowFreqExp_gaussianWeightedNorm_lt`,
  `MeasureTheory.exists_lowFreqExp_gaussianWeightLp_lt`: low-frequency complex exponential density
  in `L²(ℝ, ℂ)` with Gaussian weight (Theorem 6) and in `Lp ℂ 2 gaussianWeightMeasure`.
* `MeasureTheory.exists_lowFreqTrig_interval_lt`,
  `MeasureTheory.exists_dyadic_lowFreqTrig_interval_lt`,
  `MeasureTheory.exists_lowFreqTrigCoeff_gaussianWeightedNorm_lt_of_memLp`,
  `MeasureTheory.exists_cutoff_lowFreqTrigCoeff_interval_lt`,
  `MeasureTheory.lowFreqTrigCoeff_ne_two_pi_formula_of_memLp`: low-frequency sine and cosine
  density in `L²([a, b], ℝ)` for arbitrary and dyadic frequencies `1 / 2 ^ j`, explicit
  coefficient specialization on full-line `L²(ℝ, ℂ)` and `[-M, M]`-cutoff interval targets, and
  non-vacuous prefactor comparison witness.
* `Real.evenPart`, `Real.oddPart`, `Real.eq_evenPart_and_oddPart_of_add`,
  `MeasureTheory.memLp_evenPart_restrict_Icc`, `MeasureTheory.norm_evenPart_restrict_Icc_le`,
  `MeasureTheory.memLp_cosPoly_restrict_Icc`,
  `MeasureTheory.exists_lowFreqCos_interval_lt`: even/odd decomposition and low-frequency cosine
  density in `L²([0, b], ℝ)`.

## Source correspondence

* Section 4:
  - Theorem 6 (lines 1158–1266):
    `MeasureTheory.norm_gaussianWeightMeasure_sub_trigSum_le_sqrt_two_mul`,
    `MeasureTheory.exists_lowFreqExp_gaussianWeightedNorm_lt`,
    `MeasureTheory.exists_lowFreqExp_gaussianWeightLp_lt`.
  - Corollary 7 on `[a, b]` and dyadic frequency consequence (via Remark 5, lines 1278–1319):
    `MeasureTheory.exists_lowFreqTrig_interval_lt`,
    `MeasureTheory.exists_dyadic_lowFreqTrig_interval_lt`,
    `MeasureTheory.lowFreqTrigCoeff`,
    `MeasureTheory.lowFreqTrigCoeff_eq_complexGaussianBumpCoeff`,
    `MeasureTheory.exists_lowFreqTrigCoeff_gaussianWeightedNorm_lt_of_memLp`,
    `MeasureTheory.exists_cutoff_lowFreqTrigCoeff_interval_lt`,
    `MeasureTheory.lowFreqTrigCoeff_ne_two_pi_formula_of_memLp`.
  - Proposition 8 on `[0, b]` via even/odd decomposition (lines 1323–1370):
    `Real.evenPart`, `Real.oddPart`, `Real.eq_evenPart_and_oddPart_of_add`,
    `MeasureTheory.memLp_evenPart_restrict_Icc`, `MeasureTheory.norm_evenPart_restrict_Icc_le`,
    `MeasureTheory.exists_lowFreqCos_interval_lt`.

## Formalization notes

* Section 4, proof of Corollary 7 (lines 1300–1313 of `arXiv:0805.3795v1`): substituting
  `f₂(x) = (2π)⁻¹/² e^{-x²} * 𝓕⁻¹[f](x)` into the prefactor `(-1)^n / (n! √π)` of Theorem 3 yields
  `(-1)^n / (n! √2 π)` rather than `(-1)^n / (n! 2π)`, and requires `f₂(x) e^{x²/2}` to be
  square-integrable/integrable (as in the first clause of Theorem 3). Both the unconditional
  Corollary 7 statement and the explicit untruncated formula under `f₂ · e^{x²/2} ∈ L²(ℝ)` are
  formalized here.
* Section 4, proof of Proposition 8 (line 1348 of `arXiv:0805.3795v1`): the odd-part definition is
  typeset with subscript `g_e(x) = (g(x) - g(-x)) / 2` instead of `g_o(x)`.
-/

public section

open MeasureTheory Complex
open scoped ENNReal Real Topology

namespace Papers.arxiv_0805_3795

namespace MeasureTheory

/-! ### 1. Complex Gaussian-bump coefficients and `L²(ℝ, ℂ)` approximation -/

private lemma l2_norm_sq_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (u : Lp E 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : α → E) x‖ ^ 2 ∂μ := by
  have hm : MemLp (u : α → E) 2 μ := Lp.memLp u
  rw [Lp.norm_def, hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) 2) _),
    ← one_div, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) 2)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [Real.rpow_two])
/-- Explicit real Gaussian-bump approximation coefficients indexed over `Fin (N + 1)`. -/
noncomputable def realGaussianBumpCoeff (h : ℝ → ℝ) (N : ℕ) (t : ℝ) (n : Fin (N + 1)) : ℝ :=
  ((-1 : ℝ) ^ (n : ℕ) / (((n : ℕ).factorial : ℝ) * Real.sqrt Real.pi)) *
    ∑ k ∈ Finset.Icc (n : ℕ) N,
      (1 / (((k - (n : ℕ)).factorial : ℝ) * (2 * t) ^ k)) *
        ∫ x : ℝ, h x * Real.exp (x ^ 2) * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x
/-- Unfolded definition of `MeasureTheory.realGaussianBumpCoeff`. -/
theorem realGaussianBumpCoeff_def (h : ℝ → ℝ) (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    realGaussianBumpCoeff h N t n =
      ((-1 : ℝ) ^ (n : ℕ) / (((n : ℕ).factorial : ℝ) * Real.sqrt Real.pi)) *
        ∑ k ∈ Finset.Icc (n : ℕ) N,
          (1 / (((k - (n : ℕ)).factorial : ℝ) * (2 * t) ^ k)) *
            ∫ x : ℝ, h x * Real.exp (x ^ 2) *
              iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by rfl

@[simp, grind =]
theorem realGaussianBumpCoeff_apply (h : ℝ → ℝ) (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    realGaussianBumpCoeff h N t n =
      ((-1 : ℝ) ^ (n : ℕ) / (((n : ℕ).factorial : ℝ) * Real.sqrt Real.pi)) *
        ∑ k ∈ Finset.Icc (n : ℕ) N,
          (1 / (((k - (n : ℕ)).factorial : ℝ) * (2 * t) ^ k)) *
            ∫ x : ℝ, h x * Real.exp (x ^ 2) *
              iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by rfl

private lemma realGaussianBumpCoeff_eq_sum_hermiteDerivCoeff
    (h : ℝ → ℝ) (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    realGaussianBumpCoeff h N t n =
      ∑ k ∈ Finset.Icc (n : ℕ) N,
        Real.hermiteDerivCoeff h k * (((-1 : ℝ) ^ (n : ℕ) * (Nat.choose k n : ℝ)) / t ^ k) := by
  rw [realGaussianBumpCoeff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : (n : ℕ) ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Real.hermiteDerivCoeff_apply]
  have hchoose : (Nat.choose k n : ℝ) * ((n : ℕ).factorial : ℝ) *
      ((k - (n : ℕ)).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfn : ((n : ℕ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfkn : ((k - (n : ℕ)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  rcases eq_or_ne t 0 with rfl | ht
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [Nat.le_zero.mp hkn]
    · simp [zero_pow hk0]
  · have htk : t ^ k ≠ 0 := pow_ne_zero k ht
    rw [mul_pow 2 t k]; field_simp [hfn, hfk, hfkn, hpi, h2k, htk]; rw [← hchoose]; ring

/-- Triangular summation-order exchange relating the divided backward-difference sum of Gaussian
derivatives to `realGaussianBumpCoeff`. -/
theorem sum_hermiteDerivCoeff_backward_diff_eq_sum_realGaussianBumpCoeff
    (h : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range (N + 1),
      Real.hermiteDerivCoeff h k •
        ∑ j ∈ Finset.range (k + 1),
          (((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) / t ^ k) •
            gaussianTranslateLp ((j : ℝ) * t)) =
    ∑ n : Fin (N + 1),
      realGaussianBumpCoeff h N t n • gaussianTranslateLp ((n : ℝ) * t) := by
  simp_rw [realGaussianBumpCoeff_eq_sum_hermiteDerivCoeff, Finset.sum_smul]
  let F : ℕ → ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun k j ↦
    (Real.hermiteDerivCoeff h k * (((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) / t ^ k)) •
      gaussianTranslateLp ((j : ℝ) * t)
  have hrhs : (∑ n : Fin (N + 1), ∑ k ∈ Finset.Icc (n : ℕ) N, F k n) =
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc j N, F k j :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ∑ k ∈ Finset.Icc j N, F k j) (N + 1)
  change (∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff h k •
      ∑ j ∈ Finset.range (k + 1),
        (((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) / t ^ k) • gaussianTranslateLp ((j : ℝ) * t)) =
    ∑ n : Fin (N + 1), ∑ k ∈ Finset.Icc (n : ℕ) N, F k n
  rw [hrhs]
  calc
    (∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff h k •
        ∑ j ∈ Finset.range (k + 1),
          (((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) / t ^ k) • gaussianTranslateLp ((j : ℝ) * t))
      = ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1), F k j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mul_smul _ _ _).symm
    _ = ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), if j ≤ k then F k j else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k < N + 1 := Finset.mem_range.mp hk
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    _ = ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.Icc j N, F k j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjN : j < N + 1 := Finset.mem_range.mp hj
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega

private lemma exists_backward_diff_sum_close (h : ℝ → ℝ) (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ‖(∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff h k • gaussianDerivLp k) -
        ∑ n : Fin (N + 1),
          realGaussianBumpCoeff h N t n • gaussianTranslateLp ((n : ℝ) * t)‖ < η := by
  let B : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), |Real.hermiteDerivCoeff h k|
  have hB_pos : 0 < B := by
    dsimp [B]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (N + 1)) ↦
      abs_nonneg (Real.hermiteDerivCoeff h k)]
  choose δ hδ_pos hδ_bound using fun k : ℕ ↦
    exists_norm_gaussianDerivLp_sub_backward_diff_lt k (div_pos hη hB_pos)
  let t₀ : ℝ := (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one δ
  refine ⟨t₀, (Finset.lt_inf'_iff _).mpr fun k _ ↦ hδ_pos k, fun t ht ht_lt ↦ ?_⟩
  rw [← sum_hermiteDerivCoeff_backward_diff_eq_sum_realGaussianBumpCoeff,
    show (∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff h k • gaussianDerivLp k) -
      (∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff h k •
        ∑ j ∈ Finset.range (k + 1),
          (((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) / t ^ k) • gaussianTranslateLp ((j : ℝ) * t)) =
      ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff h k •
        (gaussianDerivLp k - ∑ j ∈ Finset.range (k + 1),
          (((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) / t ^ k) •
            gaussianTranslateLp ((j : ℝ) * t)) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm]
  calc
    ‖∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff h k •
        (gaussianDerivLp k - ∑ j ∈ Finset.range (k + 1),
          (((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) / t ^ k) • gaussianTranslateLp ((j : ℝ) * t))‖
      ≤ ∑ k ∈ Finset.range (N + 1), |Real.hermiteDerivCoeff h k| * (η / B) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (hδ_bound k t ht (ht_lt.trans_le (Finset.inf'_le δ hk))).le (abs_nonneg _)
    _ = (∑ k ∈ Finset.range (N + 1), |Real.hermiteDerivCoeff h k|) * (η / B) :=
        (Finset.sum_mul _ _ _).symm
    _ < B * (η / B) := mul_lt_mul_of_pos_right (by dsimp [B]; linarith) (div_pos hη hB_pos)
    _ = η := mul_div_cancel₀ η hB_pos.ne'

/-- Complex Gaussian-bump approximation coefficients for a complex-valued function `h : ℝ → ℂ`,
defined componentwise by `a_n(h) = a_n(Re h) + i * a_n(Im h)`. -/
noncomputable def complexGaussianBumpCoeff (h : ℝ → ℂ) (N : ℕ) (t : ℝ) (n : Fin (N + 1)) : ℂ :=
  (realGaussianBumpCoeff (fun x ↦ (h x).re) N t n : ℂ) +
    I * (realGaussianBumpCoeff (fun x ↦ (h x).im) N t n : ℂ)

/-- Unfolded definition of `MeasureTheory.complexGaussianBumpCoeff`. -/
theorem complexGaussianBumpCoeff_def (h : ℝ → ℂ) (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    complexGaussianBumpCoeff h N t n =
      (realGaussianBumpCoeff (fun x ↦ (h x).re) N t n : ℂ) +
        I * (realGaussianBumpCoeff (fun x ↦ (h x).im) N t n : ℂ) := by rfl

@[simp, grind =]
theorem complexGaussianBumpCoeff_apply (h : ℝ → ℂ) (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    complexGaussianBumpCoeff h N t n =
      (realGaussianBumpCoeff (fun x ↦ (h x).re) N t n : ℂ) +
        I * (realGaussianBumpCoeff (fun x ↦ (h x).im) N t n : ℂ) := by rfl

/-- When `x ↦ h(x) exp (x² / 2)` belongs to `L²(ℝ, ℂ)`, `complexGaussianBumpCoeff h N t n` equals
`((-1)^n / (n! √π)) ∑_{k=n}^N (1 / ((k-n)! (2t)^k)) ∫ h(x) e^{x²} (d^k/dx^k)(e^{-x²}) dx`. -/
theorem complexGaussianBumpCoeff_eq_integral_of_memLp {h : ℝ → ℂ}
    (hh : MemLp (fun x : ℝ ↦ h x * (Real.exp (x ^ 2 / 2) : ℂ)) 2 volume)
    (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    complexGaussianBumpCoeff h N t n =
      ((-1 : ℂ) ^ (n : ℕ) / (((n : ℕ).factorial : ℂ) * (Real.sqrt Real.pi : ℂ))) *
        ∑ k ∈ Finset.Icc (n : ℕ) N,
          (1 / (((k - (n : ℕ)).factorial : ℂ) * (2 * (t : ℂ)) ^ k)) *
            ∫ x : ℝ, h x * (Real.exp (x ^ 2) : ℂ) *
              ((iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ) := by
  rw [complexGaussianBumpCoeff_apply, realGaussianBumpCoeff_apply, realGaussianBumpCoeff_apply,
    ofReal_mul, ofReal_mul, ← mul_assoc I,
    show (((-1 : ℝ) ^ (n : ℕ) / (((n : ℕ).factorial : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ) =
      (-1 : ℂ) ^ (n : ℕ) / (((n : ℕ).factorial : ℂ) * (Real.sqrt Real.pi : ℂ)) by push_cast; rfl,
    ofReal_sum, ofReal_sum]
  have hpull : ∀ (P : ℂ) (S₁ S₂ : ℕ → ℂ),
      P * (∑ k ∈ Finset.Icc (n : ℕ) N, S₁ k) + I * P * (∑ k ∈ Finset.Icc (n : ℕ) N, S₂ k) =
        P * ∑ k ∈ Finset.Icc (n : ℕ) N, (S₁ k + I * S₂ k) := fun P S₁ S₂ ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hint_c : Integrable (fun x : ℝ ↦ h x * (Real.exp (x ^ 2) : ℂ) *
      ((iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ)) volume := by
    have hψ : MemLp (fun x : ℝ ↦ (TauCeti.hermiteFunction k x : ℂ)) 2 volume :=
      (TauCeti.memLp_two_hermiteFunction k).ofReal (K := ℂ)
    let c_k : ℂ := (-1 : ℂ) ^ k *
      (Real.sqrt ((k.factorial : ℝ) * 2 ^ k * Real.sqrt Real.pi) : ℂ)
    refine ((hh.integrable_mul hψ).const_mul c_k).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_def]
    have hrod : iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x =
        (-1 : ℝ) ^ k * Real.sqrt ((k.factorial : ℝ) * 2 ^ k * Real.sqrt Real.pi) *
          Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction k x := by
      rw [← Real.paperHermiteFun_eq_hermiteFunction, Real.paperHermiteFun_apply,
        Real.iteratedDeriv_exp_neg_sq_eq_physHermite]
      have hpos : Real.sqrt ((k.factorial : ℝ) * 2 ^ k * Real.sqrt Real.pi) ≠ 0 :=
        (Real.sqrt_pos.mpr (by have := Real.sqrt_pos.mpr Real.pi_pos; positivity)).ne'
      rw [← show Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2) by
        rw [← Real.exp_add]; congr 1; ring]; field_simp [hpos]
    rw [hrod, show c_k * (h x * ↑(Real.exp (x ^ 2 / 2)) * ↑(TauCeti.hermiteFunction k x)) =
        h x * ((Real.exp (x ^ 2) : ℂ) * (Real.exp (-(x ^ 2 / 2)) : ℂ)) *
          c_k * ↑(TauCeti.hermiteFunction k x) by
      rw [← ofReal_mul, ← Real.exp_add, show x ^ 2 + -(x ^ 2 / 2) = x ^ 2 / 2 by ring]; ring]
    dsimp [c_k]; push_cast; ring
  have hre : (∫ x : ℝ, (h x).re * Real.exp (x ^ 2) *
      iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x) =
      (∫ x : ℝ, h x * (Real.exp (x ^ 2) : ℂ) *
        ((iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ)).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Complex.reCLM_apply, mul_assoc (h x), ← ofReal_mul, Complex.mul_re, ofReal_re, ofReal_im]
    ring
  have him : (∫ x : ℝ, (h x).im * Real.exp (x ^ 2) *
      iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x) =
      (∫ x : ℝ, h x * (Real.exp (x ^ 2) : ℂ) *
        ((iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ)).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Complex.imCLM_apply, mul_assoc (h x), ← ofReal_mul, Complex.mul_im, ofReal_re, ofReal_im]
    ring
  rw [ofReal_mul, ofReal_mul, hre, him,
    show ((1 / (((k - (n : ℕ)).factorial : ℝ) * (2 * t) ^ k) : ℝ) : ℂ) =
      1 / (((k - (n : ℕ)).factorial : ℂ) * (2 * (t : ℂ)) ^ k) by push_cast; rfl]
  set J : ℂ := ∫ x : ℝ, h x * (Real.exp (x ^ 2) : ℂ) *
    ((iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ)
  have hJ : (J.re : ℂ) + I * (J.im : ℂ) = J := by rw [mul_comm I, Complex.re_add_im]
  linear_combination (1 / (((k - (n : ℕ)).factorial : ℂ) * (2 * (t : ℂ)) ^ k)) * hJ

private lemma ofRealCLM_compLp_linear_comb {N : ℕ} (ru rv : Fin (N + 1) → ℝ) (t : ℝ) :
    (∑ n : Fin (N + 1), ((ru n : ℂ) + I * (rv n : ℂ)) •
        complexGaussianTranslateLp ((n : ℝ) * t)) =
      Complex.ofRealCLM.compLp
        (∑ n : Fin (N + 1), ru n • gaussianTranslateLp ((n : ℝ) * t)) +
      I • Complex.ofRealCLM.compLp
        (∑ n : Fin (N + 1), rv n • gaussianTranslateLp ((n : ℝ) * t)) := by
  let L : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    Complex.ofRealCLM.compLpₗ 2 volume
  have hL : ∀ w, Complex.ofRealCLM.compLp w = L w := fun _ ↦ rfl
  rw [hL, hL, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [add_smul, mul_smul]
  have hsm : ∀ (r : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)),
      (r : ℂ) • Complex.ofRealCLM.compLp w = L (r • w) := by
    intro r w
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (r : ℂ) (Complex.ofRealCLM.compLp w),
      Complex.ofRealCLM.coeFn_compLp w,
      Complex.ofRealCLM.coeFn_compLp (r • w),
      Lp.coeFn_smul r w] with x hx1 hx2 hx3 hx4
    change ⇑((r : ℂ) • Complex.ofRealCLM.compLp w) x = ⇑(Complex.ofRealCLM.compLp (r • w)) x
    rw [hx1, Pi.smul_apply, hx2, hx3, hx4, Pi.smul_apply, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, smul_eq_mul, ofReal_mul]
  rw [complexGaussianTranslateLp_def, hsm, hsm]

private lemma norm_complex_split_sub_le (f₂ : Lp ℂ 2 (volume : Measure ℝ))
    (Su Sv : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖f₂ - (Complex.ofRealCLM.compLp Su + I • Complex.ofRealCLM.compLp Sv)‖ ≤
      ‖Complex.reCLM.compLp f₂ - Su‖ + ‖Complex.imCLM.compLp f₂ - Sv‖ := by
  let u := Complex.reCLM.compLp f₂; let v := Complex.imCLM.compLp f₂
  let L : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    Complex.ofRealCLM.compLpₗ 2 volume
  have hf₂_eq : f₂ = L u + I • L v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (L u) (I • L v), Complex.ofRealCLM.coeFn_compLp u,
      Lp.coeFn_smul I (L v), Complex.ofRealCLM.coeFn_compLp v,
      Complex.reCLM.coeFn_compLp f₂, Complex.imCLM.coeFn_compLp f₂] with x hadd hu hsm hv hre him
    have hu' : ⇑(L u) x = Complex.ofRealCLM (⇑u x) := hu
    have hv' : ⇑(L v) x = Complex.ofRealCLM (⇑v x) := hv
    rw [hadd, Pi.add_apply, hu', hsm, Pi.smul_apply, hv', hre, him]
    simp only [Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    rw [mul_comm I, Complex.re_add_im]
  have hdiff : f₂ - (Complex.ofRealCLM.compLp Su + I • Complex.ofRealCLM.compLp Sv) =
      Complex.ofRealCLM.compLp (u - Su) + I • Complex.ofRealCLM.compLp (v - Sv) := by
    change f₂ - (L Su + I • L Sv) = L (u - Su) + I • L (v - Sv)
    rw [hf₂_eq, map_sub, map_sub, smul_sub]; abel
  have hnorm_ofReal : ∀ w : Lp ℝ 2 (volume : Measure ℝ), ‖Complex.ofRealCLM.compLp w‖ ≤ ‖w‖ :=
    fun w ↦ (Complex.ofRealCLM.norm_compLp_le w).trans
      ((mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp)
        (norm_nonneg w)).trans_eq (one_mul _))
  rw [hdiff]
  exact (norm_add_le _ _).trans
    ((by rw [norm_smul, norm_I, one_mul] :
      ‖Complex.ofRealCLM.compLp (u - Su)‖ + ‖I • Complex.ofRealCLM.compLp (v - Sv)‖ = _).trans_le
      (add_le_add (hnorm_ofReal _) (hnorm_ofReal _)))

private lemma realGaussianBumpCoeff_congr_ae {h₁ h₂ : ℝ → ℝ} (h : h₁ =ᵐ[volume] h₂)
    (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    realGaussianBumpCoeff h₁ N t n = realGaussianBumpCoeff h₂ N t n := by
  simp only [realGaussianBumpCoeff_eq_sum_hermiteDerivCoeff]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hermiteDerivCoeff_congr_ae h k]

/-- Complex Gaussian-bump approximation when `x ↦ f₂(x) exp (x² / 2)` belongs to `L²(ℝ, ℂ)`,
giving the explicit `complexGaussianBumpCoeff` coefficients. -/
theorem exists_complexGaussianBumpCoeff_approx_of_memLp
    (f₂ : Lp ℂ 2 (volume : Measure ℝ))
    (hf₂ : MemLp (fun x : ℝ ↦ (f₂ : ℝ → ℂ) x * (Real.exp (x ^ 2 / 2) : ℂ)) 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ‖f₂ - ∑ n : Fin (N + 1),
        complexGaussianBumpCoeff f₂ N t n • complexGaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  let u := Complex.reCLM.compLp f₂; let v := Complex.imCLM.compLp f₂
  have hu_mem : MemLp (fun x : ℝ ↦ (u : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) 2 volume :=
    (Complex.reCLM.lipschitzWith.comp_memLp (map_zero _) hf₂).ae_eq (by
      filter_upwards [Complex.reCLM.coeFn_compLp f₂] with x hx
      dsimp only [Function.comp_apply]
      rw [hx, Complex.reCLM_apply, Complex.reCLM_apply, Complex.mul_re, ofReal_re, ofReal_im]
      ring)
  have hv_mem : MemLp (fun x : ℝ ↦ (v : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) 2 volume :=
    (Complex.imCLM.lipschitzWith.comp_memLp (map_zero _) hf₂).ae_eq (by
      filter_upwards [Complex.imCLM.coeFn_compLp f₂] with x hx
      dsimp only [Function.comp_apply]
      rw [hx, Complex.imCLM_apply, Complex.imCLM_apply, Complex.mul_im, ofReal_re, ofReal_im]
      ring)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_hermiteDerivCoeff_sum_of_memLp u hu_mem coeFn_gaussianDerivLp) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_hermiteDerivCoeff_sum_of_memLp v hv_mem coeFn_gaussianDerivLp) (ε / 4) (by positivity)
  let N := max N₁ N₂
  have huN_err := hN₁ N (le_max_left N₁ N₂); have hvN_err := hN₂ N (le_max_right N₁ N₂)
  rw [dist_eq_norm, norm_sub_rev] at huN_err hvN_err
  obtain ⟨t₁, ht₁_pos, hdiff_u⟩ := exists_backward_diff_sum_close u N (by positivity : 0 < ε / 4)
  obtain ⟨t₂, ht₂_pos, hdiff_v⟩ := exists_backward_diff_sum_close v N (by positivity : 0 < ε / 4)
  refine ⟨N, min t₁ t₂, lt_min ht₁_pos ht₂_pos, fun t ht ht_lt ↦ ?_⟩
  have hcu : ∀ n, realGaussianBumpCoeff (fun x ↦ ((f₂ : ℝ → ℂ) x).re) N t n =
      realGaussianBumpCoeff u N t n := fun n ↦
    (realGaussianBumpCoeff_congr_ae (Complex.reCLM.coeFn_compLp f₂) N t n).symm
  have hcv : ∀ n, realGaussianBumpCoeff (fun x ↦ ((f₂ : ℝ → ℂ) x).im) N t n =
      realGaussianBumpCoeff v N t n := fun n ↦
    (realGaussianBumpCoeff_congr_ae (Complex.imCLM.coeFn_compLp f₂) N t n).symm
  simp_rw [complexGaussianBumpCoeff_apply, hcu, hcv, ofRealCLM_compLp_linear_comb]
  have hSu : ‖u - ∑ n : Fin (N + 1),
      realGaussianBumpCoeff u N t n • gaussianTranslateLp ((n : ℝ) * t)‖ < ε / 2 :=
    (by convert norm_add_le (u - ∑ k ∈ Finset.range (N + 1),
          Real.hermiteDerivCoeff u k • gaussianDerivLp k)
          ((∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff u k • gaussianDerivLp k) -
            ∑ n : Fin (N + 1), realGaussianBumpCoeff u N t n • gaussianTranslateLp ((n : ℝ) * t))
        using 2; abel : ‖u - _‖ ≤ _).trans_lt
      ((add_lt_add huN_err (hdiff_u t ht (ht_lt.trans_le (min_le_left _ _)))).trans_eq (by ring))
  have hSv : ‖v - ∑ n : Fin (N + 1),
      realGaussianBumpCoeff v N t n • gaussianTranslateLp ((n : ℝ) * t)‖ < ε / 2 :=
    (by convert norm_add_le (v - ∑ k ∈ Finset.range (N + 1),
          Real.hermiteDerivCoeff v k • gaussianDerivLp k)
          ((∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff v k • gaussianDerivLp k) -
            ∑ n : Fin (N + 1), realGaussianBumpCoeff v N t n • gaussianTranslateLp ((n : ℝ) * t))
        using 2; abel : ‖v - _‖ ≤ _).trans_lt
      ((add_lt_add hvN_err (hdiff_v t ht (ht_lt.trans_le (min_le_right _ _)))).trans_eq (by ring))
  exact (norm_complex_split_sub_le f₂ _ _).trans_lt ((add_lt_add hSu hSv).trans_eq (add_halves ε))

private lemma exists_complex_trunc_Icc (g : Lp ℂ 2 (volume : Measure ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ‖g - ((Lp.memLp g).indicator
      (measurableSet_Icc (a := -R) (b := R)).nullMeasurableSet).toLp
      (Set.indicator (Set.Icc (-R) R) (g : ℝ → ℂ))‖ < η := by
  let gu := Complex.reCLM.compLp g; let gv := Complex.imCLM.compLp g
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (tendsto_indicator_Icc_lp gu) (η / 2) (half_pos hη)
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp (tendsto_indicator_Icc_lp gv) (η / 2) (half_pos hη)
  let R := max 1 (max R₁ R₂)
  refine ⟨R, lt_max_of_lt_left one_pos, ?_⟩
  have huR := hR₁ R ((le_max_left R₁ R₂).trans (le_max_right 1 _))
  have hvR := hR₂ R ((le_max_right R₁ R₂).trans (le_max_right 1 _))
  rw [dist_eq_norm, norm_sub_rev] at huR hvR
  let hIcc : NullMeasurableSet (Set.Icc (-R) R) volume :=
    (measurableSet_Icc (a := -R) (b := R)).nullMeasurableSet
  let guR := ((Lp.memLp gu).indicator hIcc).toLp (Set.indicator (Set.Icc (-R) R) (gu : ℝ → ℝ))
  let gvR := ((Lp.memLp gv).indicator hIcc).toLp (Set.indicator (Set.Icc (-R) R) (gv : ℝ → ℝ))
  have hsplit_R : ((Lp.memLp g).indicator hIcc).toLp
      (Set.indicator (Set.Icc (-R) R) (g : ℝ → ℂ)) =
      Complex.ofRealCLM.compLp guR + I • Complex.ofRealCLM.compLp gvR := by
    apply Lp.ext
    filter_upwards [((Lp.memLp g).indicator hIcc).coeFn_toLp,
      Lp.coeFn_add (Complex.ofRealCLM.compLp guR) (I • Complex.ofRealCLM.compLp gvR),
      Complex.ofRealCLM.coeFn_compLp guR, Lp.coeFn_smul I (Complex.ofRealCLM.compLp gvR),
      Complex.ofRealCLM.coeFn_compLp gvR, ((Lp.memLp gu).indicator hIcc).coeFn_toLp,
      ((Lp.memLp gv).indicator hIcc).coeFn_toLp, Complex.reCLM.coeFn_compLp g,
      Complex.imCLM.coeFn_compLp g] with x hgR hadd hu1 hsm hv1 hguR hgvR hre him
    rw [hgR, hadd, Pi.add_apply, hu1, hsm, Pi.smul_apply, hv1,
      Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, hguR, hgvR]
    by_cases hx : x ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_mem hx, smul_eq_mul]
      rw [hre, him, Complex.reCLM_apply, Complex.imCLM_apply, mul_comm I, Complex.re_add_im]
    · simp [Set.indicator_of_notMem hx]
  rw [hsplit_R]
  exact (norm_complex_split_sub_le g guR gvR).trans_lt
    ((add_lt_add huR hvR).trans_eq (add_halves η))

private lemma exists_cutoff_complexGaussianBumpCoeff_approx
    (f₂ : Lp ℂ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ‖f₂ - ∑ n : Fin (N + 1),
        complexGaussianBumpCoeff
          (Set.indicator (Set.Icc (-R) R) (f₂ : ℝ → ℂ)) N t n •
          complexGaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  obtain ⟨R, hR_pos, hR_err⟩ := exists_complex_trunc_Icc f₂ (half_pos hε)
  have hind : MemLp (Set.indicator (Set.Icc (-R) R) (f₂ : ℝ → ℂ)) 2 volume :=
    (Lp.memLp f₂).indicator (measurableSet_Icc (a := -R) (b := R)).nullMeasurableSet
  let fR := hind.toLp (Set.indicator (Set.Icc (-R) R) (f₂ : ℝ → ℂ))
  have hfR_weight : MemLp (fun x : ℝ ↦ (fR : ℝ → ℂ) x * (Real.exp (x ^ 2 / 2) : ℂ)) 2 volume := by
    refine (hind.norm.const_mul (Real.exp (R ^ 2 / 2))).mono'
      ((Lp.aestronglyMeasurable fR).mul (by fun_prop)) ?_
    filter_upwards [hind.coeFn_toLp] with x hx_coe
    rw [show ⇑fR x = Set.indicator (Set.Icc (-R) R) (f₂ : ℝ → ℂ) x from hx_coe]
    by_cases hx : x ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_mem hx, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hx_sq : x ^ 2 ≤ R ^ 2 := sq_le_sq.mpr
        (by rw [abs_of_nonneg hR_pos.le, abs_le]; exact ⟨hx.1, hx.2⟩)
      rw [mul_comm ‖(f₂ : ℝ → ℂ) x‖]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)
    · simp [Set.indicator_of_notMem hx]
  obtain ⟨N, t₀, ht₀_pos, happrox⟩ :=
    exists_complexGaussianBumpCoeff_approx_of_memLp fR hfR_weight (half_pos hε)
  refine ⟨R, hR_pos, N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  have hre : (fun x ↦ ((fR : ℝ → ℂ) x).re) =ᵐ[volume]
      fun x ↦ (Set.indicator (Set.Icc (-R) R) (f₂ : ℝ → ℂ) x).re := by
    filter_upwards [hind.coeFn_toLp] with x hx; rw [hx]
  have him : (fun x ↦ ((fR : ℝ → ℂ) x).im) =ᵐ[volume]
      fun x ↦ (Set.indicator (Set.Icc (-R) R) (f₂ : ℝ → ℂ) x).im := by
    filter_upwards [hind.coeFn_toLp] with x hx; rw [hx]
  have hcoeff_eq : complexGaussianBumpCoeff fR N t =
      complexGaussianBumpCoeff (Set.indicator (Set.Icc (-R) R) (f₂ : ℝ → ℂ)) N t := by
    funext n; simp only [complexGaussianBumpCoeff_apply,
      realGaussianBumpCoeff_congr_ae hre, realGaussianBumpCoeff_congr_ae him]
  set Sb := ∑ n : Fin (N + 1),
    complexGaussianBumpCoeff (Set.indicator (Set.Icc (-R) R) (f₂ : ℝ → ℂ)) N t n •
      complexGaussianTranslateLp ((n : ℝ) * t)
  have happrox' := happrox t ht ht_lt; rw [hcoeff_eq] at happrox'
  exact (by convert norm_add_le (f₂ - fR) (fR - Sb) using 2; abel : ‖f₂ - Sb‖ ≤ _).trans_lt
    ((add_lt_add hR_err happrox').trans_eq (add_halves ε))

/-- Unconditional complex `L²(ℝ, ℂ)` approximation by linear combinations of translated
Gaussians. -/
theorem exists_complexGaussianTranslateLp_approx
    (f₂ : Lp ℂ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ∃ a : Fin (N + 1) → ℂ,
        ‖f₂ - ∑ n : Fin (N + 1), a n • complexGaussianTranslateLp ((n : ℝ) * t)‖ < ε := by
  obtain ⟨R, _, N, t₀, ht₀_pos, happrox⟩ := exists_cutoff_complexGaussianBumpCoeff_approx f₂ hε
  exact ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦
    ⟨complexGaussianBumpCoeff (Set.indicator (Set.Icc (-R) R) (f₂ : ℝ → ℂ)) N t,
      happrox t ht ht_lt⟩⟩

/-! ### 2. Low-frequency complex exponential density in Gaussian-weighted `L²(ℝ, ℂ)` -/

/-- Fourier-side reduction: approximating `gaussianConvLp (paperFourierTransformLp.symm f)` in
`L²(ℝ, ℂ)` within `δ` by `∑ a_n e^{-(x - nt)²}` yields a low-frequency trigonometric polynomial
`∑ a_n e^{-ints}` approximating `f` in `gaussianWeightMeasure` within `√2 * δ`. -/
theorem norm_gaussianWeightMeasure_sub_trigSum_le_sqrt_two_mul
    (f : Lp ℂ 2 (volume : Measure ℝ)) {N : ℕ} (a : Fin (N + 1) → ℂ) (t : ℝ) :
    ‖(MemLp.toGaussianWeightMeasure (Lp.memLp f)).toLp (f : ℝ → ℂ) -
        (memLp_trigSum_gaussianWeightMeasure a t).toLp
          (fun s : ℝ ↦ ∑ n : Fin (N + 1), a n * cexp (-I * (n : ℂ) * (t : ℂ) * (s : ℂ)))‖ ≤
      Real.sqrt 2 *
        ‖gaussianConvLp (paperFourierTransformLp.symm f) -
          ∑ n : Fin (N + 1), a n • complexGaussianTranslateLp ((n : ℝ) * t)‖ := by
  let g := paperFourierTransformLp.symm f
  let P_gauss := ∑ n : Fin (N + 1), a n • complexGaussianTranslateLp ((n : ℝ) * t)
  let T_fun : ℝ → ℂ := fun s ↦ ∑ n : Fin (N + 1), a n * cexp (-I * (n : ℂ) * (t : ℂ) * (s : ℂ))
  let diffG : Lp ℂ 2 gaussianWeightMeasure :=
    (MemLp.toGaussianWeightMeasure (Lp.memLp f)).toLp (f : ℝ → ℂ) -
      (memLp_trigSum_gaussianWeightMeasure a t).toLp T_fun
  have hF_conv : ⇑(paperFourierTransformLp (gaussianConvLp g)) =ᵐ[volume]
      fun s : ℝ ↦ (1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4) * f s := by
    have hfg : paperFourierTransformLp g = f := paperFourierTransformLp.apply_symm_apply f
    filter_upwards [coeFn_paperFourierTransformLp_gaussianConvLp g] with s hs; rw [hs, hfg]
  have hF_sum : ⇑(paperFourierTransformLp P_gauss) =ᵐ[volume]
      fun s : ℝ ↦ (1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4) * T_fun s := by
    rw [show paperFourierTransformLp P_gauss = ∑ n : Fin (N + 1), a n •
        paperFourierTransformLp (complexGaussianTranslateLp ((n : ℝ) * t)) by
      dsimp [P_gauss]; rw [map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ paperFourierTransformLp.map_smul _ _]
    have hall : ∀ᵐ s : ℝ ∂volume, ∀ n : Fin (N + 1),
        (a n • paperFourierTransformLp (complexGaussianTranslateLp ((n : ℝ) * t)) :
          Lp ℂ 2 volume) s =
          a n * (cexp (-I * (n : ℂ) * (t : ℂ) * (s : ℂ)) *
            ((1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4))) := by
      rw [Filter.eventually_all]; intro n
      filter_upwards [Lp.coeFn_smul (a n)
          (paperFourierTransformLp (complexGaussianTranslateLp ((n : ℝ) * t))),
        coeFn_paperFourierTransformLp_complexGaussianTranslateLp ((n : ℝ) * t)] with s hs1 hs2
      rw [hs1, Pi.smul_apply, hs2, smul_eq_mul]; congr 2
      congr 1; push_cast; ring
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
        (fun n : Fin (N + 1) ↦ a n •
          paperFourierTransformLp (complexGaussianTranslateLp ((n : ℝ) * t))),
      hall] with s hsum hn
    rw [hsum, Finset.sum_apply]; dsimp [T_fun]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [hn n]; ring
  let F_diff := paperFourierTransformLp (gaussianConvLp g - P_gauss)
  have hF_diff_ae : (F_diff : ℝ → ℂ) =ᵐ[volume]
      fun s : ℝ ↦ (1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4) * (f s - T_fun s) := by
    rw [show F_diff = paperFourierTransformLp (gaussianConvLp g) - paperFourierTransformLp P_gauss
      from paperFourierTransformLp.map_sub _ _]
    filter_upwards [Lp.coeFn_sub (paperFourierTransformLp (gaussianConvLp g))
        (paperFourierTransformLp P_gauss), hF_conv, hF_sum] with s hsub hc hs
    rw [hsub, Pi.sub_apply, hc, hs]; ring
  have hdiffG_ae : ∀ᵐ s : ℝ ∂volume, (diffG : ℝ → ℂ) s = f s - T_fun s := by
    filter_upwards [(Lp.coeFn_sub
        ((MemLp.toGaussianWeightMeasure (Lp.memLp f)).toLp (f : ℝ → ℂ))
        ((memLp_trigSum_gaussianWeightMeasure a t).toLp T_fun)).filter_mono
          volume_absolutelyContinuous_gaussianWeightMeasure.ae_le,
      ((MemLp.toGaussianWeightMeasure (Lp.memLp f)).coeFn_toLp).filter_mono
        volume_absolutelyContinuous_gaussianWeightMeasure.ae_le,
      ((memLp_trigSum_gaussianWeightMeasure a t).coeFn_toLp).filter_mono
        volume_absolutelyContinuous_gaussianWeightMeasure.ae_le] with s hsub hf_s hT_s
    rw [hsub, Pi.sub_apply, hf_s, hT_s]
  have hnorm_pt : ∀ᵐ s : ℝ ∂volume,
      ‖(F_diff : ℝ → ℂ) s‖ ^ 2 = (1 / 2 : ℝ) * (‖f s - T_fun s‖ ^ 2 * Real.exp (-s ^ 2 / 2)) := by
    filter_upwards [hF_diff_ae] with s hs
    rw [hs, norm_mul, norm_mul, one_div, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      show -(s : ℂ) ^ 2 / 4 = ((-s ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-s ^ 2 / 4) = -s ^ 2 / 2 by push_cast; ring]
    ring
  have hsq_le : ‖diffG‖ ^ 2 ≤ 2 * ‖F_diff‖ ^ 2 := by
    have hnormG : ‖diffG‖ ^ 2 = ∫ s : ℝ, ‖f s - T_fun s‖ ^ 2 * Real.exp (-s ^ 2) := by
      rw [← gaussianWeightedNorm_eq_lp_norm diffG, gaussianWeightedNorm_apply,
        Real.sq_sqrt (integral_nonneg fun s ↦ by positivity)]
      exact integral_congr_ae (by filter_upwards [hdiffG_ae] with s hs; rw [hs])
    have hnormF : ‖F_diff‖ ^ 2 =
        (1 / 2 : ℝ) * ∫ s : ℝ, ‖f s - T_fun s‖ ^ 2 * Real.exp (-s ^ 2 / 2) := by
      rw [l2_norm_sq_eq, ← integral_const_mul]; exact integral_congr_ae hnorm_pt
    have hint2 : Integrable (fun s : ℝ ↦ ‖f s - T_fun s‖ ^ 2 * Real.exp (-s ^ 2 / 2)) volume := by
      refine (((Lp.memLp F_diff).integrable_norm_pow two_ne_zero).const_mul 2).congr ?_
      filter_upwards [hnorm_pt] with s hs; rw [hs]; ring
    have hint1 : Integrable (fun s : ℝ ↦ ‖f s - T_fun s‖ ^ 2 * Real.exp (-s ^ 2)) volume := by
      refine hint2.mono' ?_ (Filter.Eventually.of_forall fun s ↦ ?_)
      · have hT_meas : AEStronglyMeasurable T_fun volume := by dsimp [T_fun]; fun_prop
        exact (((Lp.aestronglyMeasurable f).sub hT_meas).norm.pow 2).mul (by fun_prop)
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])) (sq_nonneg _)
    rw [hnormG, hnormF, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
    exact integral_mono hint1 hint2 fun s ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])) (sq_nonneg _)
  rw [← paperFourierTransformLp.norm_map (gaussianConvLp g - P_gauss)]
  have hrhs_nn : 0 ≤ Real.sqrt 2 * ‖F_diff‖ := by positivity
  rw [← Real.sqrt_sq (norm_nonneg diffG), ← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hsq_le

private lemma gaussianWeightedNorm_sub_trigSum_le_sqrt_two_mul
    (f : Lp ℂ 2 (volume : Measure ℝ)) {N : ℕ} (a : Fin (N + 1) → ℂ) (t : ℝ) :
    gaussianWeightedNorm
        (fun x : ℝ ↦ (f : ℝ → ℂ) x -
          ∑ n : Fin (N + 1), a n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))) ≤
      Real.sqrt 2 *
        ‖gaussianConvLp (paperFourierTransformLp.symm f) -
          ∑ n : Fin (N + 1), a n • complexGaussianTranslateLp ((n : ℝ) * t)‖ := by
  have hmem_diff : MemLp
      (fun x : ℝ ↦ (f : ℝ → ℂ) x -
        ∑ n : Fin (N + 1), a n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ)))
      2 gaussianWeightMeasure :=
    (MemLp.toGaussianWeightMeasure (Lp.memLp f)).sub (memLp_trigSum_gaussianWeightMeasure a t)
  rw [← norm_toLp_gaussianWeightMeasure hmem_diff]
  have htoLp_sub : hmem_diff.toLp
      (fun x : ℝ ↦ (f : ℝ → ℂ) x -
        ∑ n : Fin (N + 1), a n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))) =
      (MemLp.toGaussianWeightMeasure (Lp.memLp f)).toLp (f : ℝ → ℂ) -
        (memLp_trigSum_gaussianWeightMeasure a t).toLp
          (fun x : ℝ ↦ ∑ n : Fin (N + 1), a n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))) :=
    MemLp.toLp_sub (MemLp.toGaussianWeightMeasure (Lp.memLp f))
      (memLp_trigSum_gaussianWeightMeasure a t)
  rw [htoLp_sub]
  exact norm_gaussianWeightMeasure_sub_trigSum_le_sqrt_two_mul f a t

/-- **Low-frequency complex exponential density in `L²(ℝ, ℂ)` with Gaussian weight**: for every
`f ∈ L²(ℝ, ℂ)` and `ε > 0`, there exist `N : ℕ` and `t₀ > 0` such that for every `t ≠ 0` with
`|t| < t₀`, there exist coefficients `a : Fin (N + 1) → ℂ` with
`‖f - ∑_{n = 0}^N a_n e^{-i n t x}‖_{2,G} < ε`. -/
theorem exists_lowFreqExp_gaussianWeightedNorm_lt
    (f : Lp ℂ 2 (volume : Measure ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ∃ a : Fin (N + 1) → ℂ,
        gaussianWeightedNorm
          (fun x : ℝ ↦ (f : ℝ → ℂ) x -
            ∑ n : Fin (N + 1), a n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))) < ε := by
  obtain ⟨N, t₀, ht₀_pos, happrox⟩ := exists_complexGaussianTranslateLp_approx
    (gaussianConvLp (paperFourierTransformLp.symm f)) (div_pos hε (Real.sqrt_pos.mpr two_pos))
  refine ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  obtain ⟨a, ha⟩ := happrox t ht ht_lt
  exact ⟨a, (gaussianWeightedNorm_sub_trigSum_le_sqrt_two_mul f a t).trans_lt
    ((mul_lt_mul_of_pos_left ha (Real.sqrt_pos.mpr two_pos)).trans_eq
      (mul_div_cancel₀ ε (Real.sqrt_pos.mpr two_pos).ne'))⟩

/-- Extension of `exists_lowFreqExp_gaussianWeightedNorm_lt` to the full Gaussian-weighted Hilbert
space `Lp ℂ 2 gaussianWeightMeasure` via `TauCeti.weightL2Isometry`. -/
theorem exists_lowFreqExp_gaussianWeightLp_lt
    (f : Lp ℂ 2 gaussianWeightMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ∃ a : Fin (N + 1) → ℂ,
        ‖f - (memLp_trigSum_gaussianWeightMeasure a t).toLp
          (fun x : ℝ ↦ ∑ n : Fin (N + 1),
            a n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ)))‖ < ε := by
  let w : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2)
  have hwpos : ∀ᵐ x ∂(volume : Measure ℝ), 0 < w x :=
    Filter.Eventually.of_forall fun x ↦ Real.exp_pos _
  have hwm : AEMeasurable w volume := (by fun_prop : Measurable w).aemeasurable
  let W := TauCeti.weightL2Isometry ℂ (E := ℂ) (volume : Measure ℝ) w hwpos hwm
  have h_w_eq : gaussianWeightMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (w x) :=
    gaussianWeightMeasure_def
  let f_w : Lp ℂ 2 (volume.withDensity fun x ↦ ENNReal.ofReal (w x)) := h_w_eq ▸ f
  let g_vol : Lp ℂ 2 (volume : Measure ℝ) := W f_w
  obtain ⟨R, hR_pos, hR_err⟩ := exists_complex_trunc_Icc g_vol (half_pos hε)
  let hIcc : NullMeasurableSet (Set.Icc (-R) R) volume :=
    (measurableSet_Icc (a := -R) (b := R)).nullMeasurableSet
  let fR_fun : ℝ → ℂ := Set.indicator (Set.Icc (-R) R) (f_w : ℝ → ℂ)
  have hac : volume ≪ volume.withDensity fun x ↦ ENNReal.ofReal (w x) :=
    h_w_eq ▸ volume_absolutelyContinuous_gaussianWeightMeasure
  have hfR_mem_vol : MemLp fR_fun 2 volume := by
    refine (((Lp.memLp g_vol).indicator hIcc).norm.const_mul (Real.exp (R ^ 2 / 2))).mono'
      ((AEStronglyMeasurable.mono_ac hac (Lp.aestronglyMeasurable f_w)).indicator
        measurableSet_Icc) ?_
    filter_upwards [TauCeti.coeFn_weightL2Isometry ℂ (volume : Measure ℝ) w hwpos hwm f_w]
      with x hxW
    have hxW' : ⇑g_vol x = Real.sqrt (w x) • (f_w : ℝ → ℂ) x := hxW
    by_cases hx : x ∈ Set.Icc (-R) R
    · simp only [fR_fun, Set.indicator_of_mem hx, hxW', norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
      rw [show Real.sqrt (w x) = Real.exp (-x ^ 2 / 2) by
        dsimp [w]; rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring, ← Real.exp_add]
      have hx_sq : x ^ 2 ≤ R ^ 2 := sq_le_sq.mpr
        (by rw [abs_of_nonneg hR_pos.le, abs_le]; exact ⟨hx.1, hx.2⟩)
      exact (one_mul ‖(f_w : ℝ → ℂ) x‖).symm.trans_le
        (mul_le_mul_of_nonneg_right (Real.one_le_exp (by linarith)) (norm_nonneg _))
    · simp [fR_fun, Set.indicator_of_notMem hx]
  obtain ⟨N, t₀, ht₀_pos, happrox⟩ :=
    exists_lowFreqExp_gaussianWeightedNorm_lt (hfR_mem_vol.toLp fR_fun) (half_pos hε)
  refine ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  obtain ⟨a, ha⟩ := happrox t ht ht_lt
  refine ⟨a, ?_⟩
  let T_lp := (memLp_trigSum_gaussianWeightMeasure a t).toLp
    (fun x : ℝ ↦ ∑ n : Fin (N + 1), a n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ)))
  have hf_fR_err : ‖f - (MemLp.toGaussianWeightMeasure hfR_mem_vol).toLp fR_fun‖ < ε / 2 := by
    have hmem_fR_w : MemLp fR_fun 2 (volume.withDensity fun x ↦ ENNReal.ofReal (w x)) :=
      h_w_eq ▸ MemLp.toGaussianWeightMeasure hfR_mem_vol
    let g_R := ((Lp.memLp g_vol).indicator hIcc).toLp
      (Set.indicator (Set.Icc (-R) R) (g_vol : ℝ → ℂ))
    have hfR_G_eq : W.symm g_R = hmem_fR_w.toLp fR_fun := by
      apply W.injective; rw [LinearIsometryEquiv.apply_symm_apply]; apply Lp.ext
      filter_upwards [((Lp.memLp g_vol).indicator hIcc).coeFn_toLp,
        TauCeti.coeFn_weightL2Isometry ℂ (volume : Measure ℝ) w hwpos hwm (hmem_fR_w.toLp fR_fun),
        hmem_fR_w.coeFn_toLp.filter_mono hac.ae_le,
        TauCeti.coeFn_weightL2Isometry ℂ (volume : Measure ℝ) w hwpos hwm f_w]
        with x hgR hWfR hfR hWf
      have hWf' : ⇑g_vol x = Real.sqrt (w x) • (f_w : ℝ → ℂ) x := hWf
      have hWfR' : ⇑(W (hmem_fR_w.toLp fR_fun)) x =
          Real.sqrt (w x) • ⇑(hmem_fR_w.toLp fR_fun) x := hWfR
      rw [hgR, hWfR', hfR]
      by_cases hx : x ∈ Set.Icc (-R) R <;> simp [fR_fun, hx, hWf']
    have h_cast_norm : ‖f - (MemLp.toGaussianWeightMeasure hfR_mem_vol).toLp fR_fun‖ =
        ‖f_w - hmem_fR_w.toLp fR_fun‖ := by
      let eqP : ∀ (μ : Measure ℝ) (hμ : gaussianWeightMeasure = μ) (hfμ : MemLp fR_fun 2 μ),
          ‖f - (MemLp.toGaussianWeightMeasure hfR_mem_vol).toLp fR_fun‖ =
            ‖(hμ ▸ f : Lp ℂ 2 μ) - hfμ.toLp fR_fun‖ := fun μ hμ hfμ ↦ by subst hμ; rfl
      exact eqP _ h_w_eq hmem_fR_w
    rw [h_cast_norm, ← hfR_G_eq, ← W.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
    exact hR_err
  have hmid_err : ‖(MemLp.toGaussianWeightMeasure hfR_mem_vol).toLp fR_fun - T_lp‖ < ε / 2 := by
    have hnorm_eq : ‖(MemLp.toGaussianWeightMeasure hfR_mem_vol).toLp fR_fun - T_lp‖ =
        gaussianWeightedNorm (fun x : ℝ ↦ (hfR_mem_vol.toLp fR_fun : ℝ → ℂ) x -
          ∑ n : Fin (N + 1), a n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))) := by
      rw [← gaussianWeightedNorm_eq_lp_norm, gaussianWeightedNorm_apply, gaussianWeightedNorm_apply]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [(Lp.coeFn_sub ((MemLp.toGaussianWeightMeasure hfR_mem_vol).toLp fR_fun)
          T_lp).filter_mono volume_absolutelyContinuous_gaussianWeightMeasure.ae_le,
        (MemLp.toGaussianWeightMeasure hfR_mem_vol).coeFn_toLp.filter_mono
          volume_absolutelyContinuous_gaussianWeightMeasure.ae_le,
        (memLp_trigSum_gaussianWeightMeasure a t).coeFn_toLp.filter_mono
          volume_absolutelyContinuous_gaussianWeightMeasure.ae_le,
        hfR_mem_vol.coeFn_toLp] with x hsub hg1 hT hg2
      rw [hsub, Pi.sub_apply, hg1, hT, hg2]
    rwa [hnorm_eq]
  have htri := norm_add_le (f - (MemLp.toGaussianWeightMeasure hfR_mem_vol).toLp fR_fun)
    ((MemLp.toGaussianWeightMeasure hfR_mem_vol).toLp fR_fun - T_lp)
  rw [sub_add_sub_cancel] at htri
  exact htri.trans_lt ((add_lt_add hf_fR_err hmid_err).trans_eq (add_halves ε))

/-! ### 3. Low-frequency sine and cosine approximations on `[a, b]` -/

/-- Every real trigonometric polynomial
`x ↦ ∑ n : Fin (N + 1), (c n * cos (n t x) + s n * sin (n t x))` belongs to
`L²([a, b], ℝ)` for any `a b : ℝ`. -/
theorem memLp_trigPoly_restrict_Icc (a b : ℝ) {N : ℕ} (c s : Fin (N + 1) → ℝ) (t : ℝ) :
    MemLp (fun x : ℝ ↦ ∑ n : Fin (N + 1),
      (c n * Real.cos ((n : ℝ) * t * x) + s n * Real.sin ((n : ℝ) * t * x)))
      2 (volume.restrict (Set.Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  refine MemLp.of_bound (by fun_prop) (∑ n : Fin (N + 1), (|c n| + |s n|))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Zero-extension of `f ∈ L²([a, b], ℝ)` to `L²(ℝ, ℂ)`. -/
theorem zero_ext_Icc_memLp {a b : ℝ} (f : Lp ℝ 2 (volume.restrict (Set.Icc a b))) :
    MemLp (Set.indicator (Set.Icc a b) (fun x : ℝ ↦ ((f : ℝ → ℝ) x : ℂ))) 2 volume := by
  have hf_real : MemLp (Set.indicator (Set.Icc a b) (f : ℝ → ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet).mpr
      (Lp.memLp f)
  have haesm : AEStronglyMeasurable
      (Set.indicator (Set.Icc a b) (fun x : ℝ ↦ ((f : ℝ → ℝ) x : ℂ))) volume := by
    change AEStronglyMeasurable
      (Set.indicator (Set.Icc a b) (fun x : ℝ ↦ Complex.ofRealCLM ((f : ℝ → ℝ) x))) volume
    have hcomp : AEStronglyMeasurable
        (fun x : ℝ ↦ Complex.ofRealCLM (Set.indicator (Set.Icc a b) (f : ℝ → ℝ) x)) volume :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf_real.aestronglyMeasurable
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc a b <;> simp [hx]
  refine (hf_real.ofReal (K := ℂ)).congr_norm haesm (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Icc a b <;> simp [hx]

private lemma norm_restrict_Icc_trigPoly_le_exp_mul_gaussianWeightedNorm
    {a b : ℝ} (f : Lp ℝ 2 (volume.restrict (Set.Icc a b)))
    {N : ℕ} (coeff : Fin (N + 1) → ℂ) (t : ℝ) :
    ‖f - (memLp_trigPoly_restrict_Icc a b (fun n ↦ (coeff n).re) (fun n ↦ (coeff n).im) t).toLp
        (fun x : ℝ ↦ ∑ n : Fin (N + 1),
          ((coeff n).re * Real.cos ((n : ℝ) * t * x) +
            (coeff n).im * Real.sin ((n : ℝ) * t * x)))‖ ≤
      Real.exp ((max |a| |b|) ^ 2 / 2) *
        gaussianWeightedNorm
          (fun x : ℝ ↦ ((zero_ext_Icc_memLp f).toLp
            (Set.indicator (Set.Icc a b) (fun y : ℝ ↦ ((f : ℝ → ℝ) y : ℂ))) : ℝ → ℂ) x -
            ∑ n : Fin (N + 1), coeff n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))) := by
  let M_ab : ℝ := max |a| |b|
  let P_re : ℝ → ℝ := fun x ↦ ∑ n : Fin (N + 1),
    ((coeff n).re * Real.cos ((n : ℝ) * t * x) + (coeff n).im * Real.sin ((n : ℝ) * t * x))
  let f_ext := (zero_ext_Icc_memLp f).toLp
    (Set.indicator (Set.Icc a b) (fun y : ℝ ↦ ((f : ℝ → ℝ) y : ℂ)))
  let diff_Icc := f - (memLp_trigPoly_restrict_Icc a b
    (fun n ↦ (coeff n).re) (fun n ↦ (coeff n).im) t).toLp P_re
  have hre_trig : ∀ x : ℝ,
      (∑ n : Fin (N + 1), coeff n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))).re = P_re x := by
    intro x; rw [Complex.re_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show -I * (n : ℂ) * (t : ℂ) * (x : ℂ) = (-((n : ℝ) * t * x) : ℝ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  have hdiff_ae : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc a b)),
      (diff_Icc : ℝ → ℝ) x = (f : ℝ → ℝ) x - P_re x := by
    filter_upwards [Lp.coeFn_sub f ((memLp_trigPoly_restrict_Icc a b _ _ t).toLp P_re),
      (memLp_trigPoly_restrict_Icc a b _ _ t).coeFn_toLp] with x hsub hP
    rw [hsub, Pi.sub_apply, hP]
  have hf_ext_ae : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc a b)),
      (f_ext : ℝ → ℂ) x = ((f : ℝ → ℝ) x : ℂ) := by
    filter_upwards [(zero_ext_Icc_memLp f).coeFn_toLp.filter_mono ae_restrict_le,
      ae_restrict_mem (measurableSet_Icc (a := a) (b := b))] with x hx hmem
    rw [hx, Set.indicator_of_mem hmem]
  have hsq_le : ‖diff_Icc‖ ^ 2 ≤
      Real.exp (M_ab ^ 2) *
        ∫ x : ℝ, ‖(f_ext : ℝ → ℂ) x -
          ∑ n : Fin (N + 1), coeff n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))‖ ^ 2 *
          Real.exp (-x ^ 2) := by
    have hlhs : ‖diff_Icc‖ ^ 2 = ∫ x in Set.Icc a b, ((f : ℝ → ℝ) x - P_re x) ^ 2 := by
      rw [l2_norm_sq_eq]; refine integral_congr_ae ?_
      filter_upwards [hdiff_ae] with x hx; rw [Real.norm_eq_abs, sq_abs, hx]
    let H : ℝ → ℝ := fun x ↦ ‖(f_ext : ℝ → ℂ) x -
      ∑ n : Fin (N + 1), coeff n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))‖ ^ 2 *
      Real.exp (-x ^ 2)
    have hH_int : Integrable H volume := by
      have hmemG : MemLp (fun x : ℝ ↦ (f_ext : ℝ → ℂ) x -
          ∑ n : Fin (N + 1), coeff n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ)))
          2 gaussianWeightMeasure :=
        (MemLp.toGaussianWeightMeasure (Lp.memLp f_ext)).sub
          (memLp_trigSum_gaussianWeightMeasure coeff t)
      have hintG := hmemG.integrable_norm_pow two_ne_zero
      rw [gaussianWeightMeasure_def, integrable_withDensity_iff (by fun_prop)
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hintG
      refine hintG.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [H]; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hIcc_int : Integrable (fun x : ℝ ↦ ((f : ℝ → ℝ) x - P_re x) ^ 2)
        (volume.restrict (Set.Icc a b)) := by
      refine ((Lp.memLp diff_Icc).integrable_norm_pow two_ne_zero).congr ?_
      filter_upwards [hdiff_ae] with x hx; rw [Real.norm_eq_abs, sq_abs, hx]
    rw [hlhs]
    calc
      (∫ x in Set.Icc a b, ((f : ℝ → ℝ) x - P_re x) ^ 2)
        ≤ ∫ x in Set.Icc a b, Real.exp (M_ab ^ 2) * H x := by
          refine integral_mono_ae hIcc_int (hH_int.restrict.const_mul _) ?_
          filter_upwards [hf_ext_ae, ae_restrict_mem (measurableSet_Icc (a := a) (b := b))]
            with x hfx hx_mem
          have hre_le : ((f : ℝ → ℝ) x - P_re x) ^ 2 ≤
              ‖(f_ext : ℝ → ℂ) x -
                ∑ n : Fin (N + 1), coeff n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))‖ ^ 2 := by
            rw [← show ((f_ext : ℝ → ℂ) x -
                ∑ n : Fin (N + 1), coeff n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))).re =
                (f : ℝ → ℝ) x - P_re x by rw [Complex.sub_re, hfx, ofReal_re, hre_trig x],
              ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
          have habs_x : |x| ≤ M_ab := by
            dsimp [M_ab]; rw [abs_le]
            exact ⟨by linarith [le_abs_self (-a), abs_neg a, le_max_left |a| |b|, hx_mem.1],
              by linarith [le_abs_self b, le_max_right |a| |b|, hx_mem.2]⟩
          have hx_sq : x ^ 2 ≤ M_ab ^ 2 := by
            rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) habs_x 2
          have hexp_ge : 1 ≤ Real.exp (M_ab ^ 2) * Real.exp (-x ^ 2) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          calc
            ((f : ℝ → ℝ) x - P_re x) ^ 2
              ≤ ‖(f_ext : ℝ → ℂ) x - ∑ n : Fin (N + 1),
                  coeff n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))‖ ^ 2 *
                  (Real.exp (M_ab ^ 2) * Real.exp (-x ^ 2)) :=
                (mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg _)).trans'
                  (by simpa [mul_one] using hre_le)
            _ = Real.exp (M_ab ^ 2) * H x := by dsimp [H]; ring
      _ = Real.exp (M_ab ^ 2) * ∫ x in Set.Icc a b, H x := integral_const_mul _ _
      _ ≤ Real.exp (M_ab ^ 2) * ∫ x : ℝ, H x := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hH_int
            (Filter.Eventually.of_forall fun x ↦ by dsimp [H]; positivity))
          (Real.exp_pos _).le
  rw [gaussianWeightedNorm_apply]
  have hrhs_nn : 0 ≤ Real.exp (M_ab ^ 2 / 2) *
      Real.sqrt (∫ x : ℝ, ‖(f_ext : ℝ → ℂ) x -
        ∑ n : Fin (N + 1), coeff n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))‖ ^ 2 *
        Real.exp (-x ^ 2)) := by positivity
  rw [← Real.sqrt_sq (norm_nonneg diff_Icc), ← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x ↦ by positivity), ← Real.exp_nat_mul,
    show (2 : ℕ) * (M_ab ^ 2 / 2) = M_ab ^ 2 by push_cast; ring]
  exact hsq_le

private lemma mul_lt_freq_bound_of_lt {N : ℕ} {t t₀ ω : ℝ}
    (ht_pos : 0 < t) (ht_lt : t < min t₀ (ω / ((N : ℝ) + 1))) :
    |t| < t₀ ∧ (N : ℝ) * t < ω := by
  refine ⟨by rw [abs_of_pos ht_pos]; exact ht_lt.trans_le (min_le_left _ _), ?_⟩
  have ht_lt_ω : t < ω / ((N : ℝ) + 1) := ht_lt.trans_le (min_le_right _ _)
  calc
    (N : ℝ) * t ≤ ((N : ℝ) + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
    _ < ((N : ℝ) + 1) * (ω / ((N : ℝ) + 1)) := mul_lt_mul_of_pos_left ht_lt_ω (by positivity)
    _ = ω := mul_div_cancel₀ ω (by positivity)

private lemma norm_restrict_Icc_lt_of_gaussianWeightedNorm_lt
    {a b ε : ℝ} (f : Lp ℝ 2 (volume.restrict (Set.Icc a b)))
    {N : ℕ} (coeff : Fin (N + 1) → ℂ) (t : ℝ)
    (hcoeff : gaussianWeightedNorm
      (fun x : ℝ ↦ ((zero_ext_Icc_memLp f).toLp
        (Set.indicator (Set.Icc a b) (fun y : ℝ ↦ ((f : ℝ → ℝ) y : ℂ))) : ℝ → ℂ) x -
        ∑ n : Fin (N + 1), coeff n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))) <
      ε / Real.exp ((max |a| |b|) ^ 2 / 2)) :
    ‖f - (memLp_trigPoly_restrict_Icc a b (fun n ↦ (coeff n).re) (fun n ↦ (coeff n).im) t).toLp
      (fun x : ℝ ↦ ∑ n : Fin (N + 1),
        ((coeff n).re * Real.cos ((n : ℝ) * t * x) +
          (coeff n).im * Real.sin ((n : ℝ) * t * x)))‖ < ε := by
  have hC_pos : 0 < Real.exp ((max |a| |b|) ^ 2 / 2) := Real.exp_pos _
  exact (norm_restrict_Icc_trigPoly_le_exp_mul_gaussianWeightedNorm f coeff t).trans_lt
    ((mul_lt_mul_of_pos_left hcoeff hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne'))

/-- **Dyadic low-frequency trigonometric density**: on any finite interval `[a, b]`, the step size
in `exists_lowFreqTrig_interval_lt` can be chosen of the dyadic form `t = 1 / 2 ^ j` (`j : ℕ`) with
`(N : ℝ) * (1 / 2 ^ j) < ω`. -/
theorem exists_dyadic_lowFreqTrig_interval_lt
    (a b : ℝ) {ω : ℝ} (hω : 0 < ω)
    (f : Lp ℝ 2 (volume.restrict (Set.Icc a b))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ j : ℕ, (N : ℝ) * (1 / (2 : ℝ) ^ j) < ω ∧
      ∃ c s : Fin (N + 1) → ℝ,
        ‖f - (memLp_trigPoly_restrict_Icc a b c s (1 / (2 : ℝ) ^ j)).toLp
          (fun x : ℝ ↦ ∑ n : Fin (N + 1),
            (c n * Real.cos ((n : ℝ) * (1 / (2 : ℝ) ^ j) * x) +
              s n * Real.sin ((n : ℝ) * (1 / (2 : ℝ) ^ j) * x)))‖ < ε := by
  obtain ⟨N, t₀, ht₀_pos, happrox⟩ :=
    exists_lowFreqExp_gaussianWeightedNorm_lt
      ((zero_ext_Icc_memLp f).toLp
        (Set.indicator (Set.Icc a b) (fun y : ℝ ↦ ((f : ℝ → ℝ) y : ℂ))))
      (div_pos hε (Real.exp_pos ((max |a| |b|) ^ 2 / 2)))
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one
    (lt_min ht₀_pos (div_pos hω (by positivity : (0 : ℝ) < (N : ℝ) + 1)))
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div_pow 2 j] at hj
  let t : ℝ := 1 / (2 : ℝ) ^ j
  have ht_pos : 0 < t := by dsimp [t]; positivity
  obtain ⟨ht_lt_t₀, hNt_lt⟩ := mul_lt_freq_bound_of_lt ht_pos hj
  obtain ⟨coeff, hcoeff⟩ := happrox t ht_pos.ne' ht_lt_t₀
  refine ⟨N, j, hNt_lt, fun n ↦ (coeff n).re, fun n ↦ (coeff n).im, ?_⟩
  exact norm_restrict_Icc_lt_of_gaussianWeightedNorm_lt f coeff t hcoeff

/-- Explicit complex coefficient formula for low-frequency trigonometric approximation when
`f₂(x) exp(x²/2)` belongs to `L²(ℝ, ℂ)` (with prefactor `(-1)^n / (n! √2 π)`). -/
noncomputable def lowFreqTrigCoeff
    (f : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ) (n : Fin (N + 1)) : ℂ :=
  ((-1 : ℂ) ^ (n : ℕ) / (((n : ℕ).factorial : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.pi : ℂ)))) *
    ∑ k ∈ Finset.Icc (n : ℕ) N,
      (1 / (((k - (n : ℕ)).factorial : ℂ) * (2 * (t : ℂ)) ^ k)) *
        ∫ x : ℝ,
          (∫ y : ℝ, (paperFourierTransformLp.symm f : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) *
            (Real.exp (x ^ 2) : ℂ) *
            ((iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ)

/-- Unfolded definition of `MeasureTheory.lowFreqTrigCoeff`. -/
theorem lowFreqTrigCoeff_def
    (f : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    lowFreqTrigCoeff f N t n =
      ((-1 : ℂ) ^ (n : ℕ) / (((n : ℕ).factorial : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.pi : ℂ)))) *
        ∑ k ∈ Finset.Icc (n : ℕ) N,
          (1 / (((k - (n : ℕ)).factorial : ℂ) * (2 * (t : ℂ)) ^ k)) *
            ∫ x : ℝ,
              (∫ y : ℝ,
                (paperFourierTransformLp.symm f : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) *
                (Real.exp (x ^ 2) : ℂ) *
                ((iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem lowFreqTrigCoeff_apply
    (f : Lp ℂ 2 (volume : Measure ℝ)) (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    lowFreqTrigCoeff f N t n =
      ((-1 : ℂ) ^ (n : ℕ) / (((n : ℕ).factorial : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.pi : ℂ)))) *
        ∑ k ∈ Finset.Icc (n : ℕ) N,
          (1 / (((k - (n : ℕ)).factorial : ℂ) * (2 * (t : ℂ)) ^ k)) *
            ∫ x : ℝ,
              (∫ y : ℝ,
                (paperFourierTransformLp.symm f : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) *
                (Real.exp (x ^ 2) : ℂ) *
                ((iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ) := by rfl

/-- Identification of `lowFreqTrigCoeff f N t n` with
`complexGaussianBumpCoeff (gaussianConvLp (paperFourierTransformLp.symm f)) N t n` whenever the
`e^{x²/2}`-weighted Gaussian convolution belongs to `L²(ℝ, ℂ)`. -/
theorem lowFreqTrigCoeff_eq_complexGaussianBumpCoeff
    (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf₂ : MemLp (fun x : ℝ ↦
      (gaussianConvLp (paperFourierTransformLp.symm f) : ℝ → ℂ) x *
        (Real.exp (x ^ 2 / 2) : ℂ)) 2 volume)
    (N : ℕ) (t : ℝ) (n : Fin (N + 1)) :
    lowFreqTrigCoeff f N t n =
      complexGaussianBumpCoeff (gaussianConvLp (paperFourierTransformLp.symm f)) N t n := by
  let g := paperFourierTransformLp.symm f
  have hconv_ae := coeFn_gaussianConvLp g
  have hf₂_fun : MemLp (fun x : ℝ ↦ gaussianConvFun g x * (Real.exp (x ^ 2 / 2) : ℂ)) 2 volume :=
    hf₂.ae_eq (by filter_upwards [hconv_ae] with x hx; rw [hx])
  have hcoeff_ae : complexGaussianBumpCoeff (gaussianConvLp g) N t n =
      complexGaussianBumpCoeff (gaussianConvFun g) N t n := by
    simp only [complexGaussianBumpCoeff_apply]
    have hre : (fun x ↦ ((gaussianConvLp g : ℝ → ℂ) x).re) =ᵐ[volume]
        fun x ↦ (gaussianConvFun g x).re := by
      filter_upwards [hconv_ae] with x hx; rw [hx]
    have him : (fun x ↦ ((gaussianConvLp g : ℝ → ℂ) x).im) =ᵐ[volume]
        fun x ↦ (gaussianConvFun g x).im := by
      filter_upwards [hconv_ae] with x hx; rw [hx]
    rw [realGaussianBumpCoeff_congr_ae hre, realGaussianBumpCoeff_congr_ae him]
  rw [hcoeff_ae, complexGaussianBumpCoeff_eq_integral_of_memLp hf₂_fun N t n,
    lowFreqTrigCoeff_apply]
  have hint_pull : ∀ k : ℕ,
      (∫ x : ℝ, gaussianConvFun g x * (Real.exp (x ^ 2) : ℂ) *
        ((iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ)) =
      (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ x : ℝ,
          (∫ y : ℝ, (g : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) *
            (Real.exp (x ^ 2) : ℂ) *
            ((iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ) := fun k ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [gaussianConvFun_apply]
    ring
  simp_rw [hint_pull]; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2pi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
      (Real.sqrt 2 : ℂ) * (Real.pi : ℂ) := by
    have hreal : Real.sqrt Real.pi * Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.pi := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_left_comm,
        Real.mul_self_sqrt Real.pi_pos.le]
    exact_mod_cast hreal
  have hs_pi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs_2pi : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfn : ((n : ℕ).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hg_def : paperFourierTransformLp.symm f = g := rfl
  rw [hg_def, ← h2pi]
  field_simp [hs_pi, hs_2pi, hfn]

/-- Explicit-coefficient low-frequency exponential approximation in Gaussian-weighted `L²(ℝ, ℂ)`
when the `e^{x²/2}`-weighted Gaussian convolution of `𝓕⁻¹ f` belongs to `L²(ℝ, ℂ)`. -/
theorem exists_lowFreqTrigCoeff_gaussianWeightedNorm_lt_of_memLp
    (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf₂ : MemLp (fun x : ℝ ↦
      (gaussianConvLp (paperFourierTransformLp.symm f) : ℝ → ℂ) x *
        (Real.exp (x ^ 2 / 2) : ℂ)) 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      gaussianWeightedNorm
        (fun x : ℝ ↦ (f : ℝ → ℂ) x -
          ∑ n : Fin (N + 1),
            lowFreqTrigCoeff f N t n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ))) < ε := by
  obtain ⟨N, t₀, ht₀_pos, happrox⟩ := exists_complexGaussianBumpCoeff_approx_of_memLp
    (gaussianConvLp (paperFourierTransformLp.symm f)) hf₂ (div_pos hε (Real.sqrt_pos.mpr two_pos))
  refine ⟨N, t₀, ht₀_pos, fun t ht ht_lt ↦ ?_⟩
  refine (gaussianWeightedNorm_sub_trigSum_le_sqrt_two_mul f (lowFreqTrigCoeff f N t) t).trans_lt ?_
  rw [show lowFreqTrigCoeff f N t =
      complexGaussianBumpCoeff (gaussianConvLp (paperFourierTransformLp.symm f)) N t from
    funext fun n ↦ lowFreqTrigCoeff_eq_complexGaussianBumpCoeff f hf₂ N t n]
  exact (mul_lt_mul_of_pos_left (happrox t ht ht_lt) (Real.sqrt_pos.mpr two_pos)).trans_eq
    (mul_div_cancel₀ ε (Real.sqrt_pos.mpr two_pos).ne')

/-- Explicit-coefficient low-frequency trigonometric approximation in `L²([a, b], ℝ)` for an
arbitrary target `f ∈ L²([a, b], ℝ)`, obtained by truncating `gaussianConvLp (𝓕⁻¹ f_ext)` to a
sufficiently large interval `[-M, M]`. -/
theorem exists_cutoff_lowFreqTrigCoeff_interval_lt
    (a b : ℝ) {ω : ℝ} (hω : 0 < ω)
    (f : Lp ℝ 2 (volume.restrict (Set.Icc a b))) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∃ N : ℕ, ∃ t > 0, (N : ℝ) * t < ω ∧
      let f_ext := (zero_ext_Icc_memLp f).toLp
        (Set.indicator (Set.Icc a b) (fun y : ℝ ↦ ((f : ℝ → ℝ) y : ℂ)))
      let f₂_M : ℝ → ℂ := Set.indicator (Set.Icc (-M) M)
        (gaussianConvLp (paperFourierTransformLp.symm f_ext) : ℝ → ℂ)
      let coeff := complexGaussianBumpCoeff f₂_M N t
      ‖f - (memLp_trigPoly_restrict_Icc a b
        (fun n ↦ (coeff n).re) (fun n ↦ (coeff n).im) t).toLp
        (fun x : ℝ ↦ ∑ n : Fin (N + 1),
          ((coeff n).re * Real.cos ((n : ℝ) * t * x) +
            (coeff n).im * Real.sin ((n : ℝ) * t * x)))‖ < ε := by
  let C_ab := Real.exp ((max |a| |b|) ^ 2 / 2)
  have hC_pos : 0 < C_ab := Real.exp_pos _
  let f_ext := (zero_ext_Icc_memLp f).toLp
    (Set.indicator (Set.Icc a b) (fun y : ℝ ↦ ((f : ℝ → ℝ) y : ℂ)))
  obtain ⟨M, hM_pos, N, t₀, ht₀_pos, happrox⟩ := exists_cutoff_complexGaussianBumpCoeff_approx
    (gaussianConvLp (paperFourierTransformLp.symm f_ext))
    (div_pos (div_pos hε hC_pos) (Real.sqrt_pos.mpr two_pos))
  let t : ℝ := (min t₀ (ω / ((N : ℝ) + 1))) / 2
  have ht_pos : 0 < t := half_pos (lt_min ht₀_pos (div_pos hω (by positivity)))
  obtain ⟨ht_lt_t₀, hNt_lt⟩ :=
    mul_lt_freq_bound_of_lt ht_pos (half_lt_self (lt_min ht₀_pos (div_pos hω (by positivity))))
  refine ⟨M, hM_pos, N, t, ht_pos, hNt_lt, ?_⟩
  let coeff := complexGaussianBumpCoeff (Set.indicator (Set.Icc (-M) M)
    (gaussianConvLp (paperFourierTransformLp.symm f_ext) : ℝ → ℂ)) N t
  refine norm_restrict_Icc_lt_of_gaussianWeightedNorm_lt f coeff t
    ((gaussianWeightedNorm_sub_trigSum_le_sqrt_two_mul f_ext coeff t).trans_lt ?_)
  exact (mul_lt_mul_of_pos_left (happrox t ht_pos.ne' ht_lt_t₀)
    (Real.sqrt_pos.mpr two_pos)).trans_eq
    (mul_div_cancel₀ (ε / C_ab) (Real.sqrt_pos.mpr two_pos).ne')

/-- **Low-frequency trigonometric density on finite intervals**: on any finite interval `[a, b]`,
for every frequency bound `ω > 0`, `f ∈ L²([a, b], ℝ)`, and `ε > 0`, there exist `N : ℕ`, `t > 0`
with `(N : ℝ) * t < ω`, and real coefficients `c, s : Fin (N + 1) → ℝ` such that
`∑_{n = 0}^N (c_n cos(n t x) + s_n sin(n t x))` approximates `f` within `ε` in `L²([a, b], ℝ)`. -/
theorem exists_lowFreqTrig_interval_lt
    (a b : ℝ) {ω : ℝ} (hω : 0 < ω)
    (f : Lp ℝ 2 (volume.restrict (Set.Icc a b))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t > 0, (N : ℝ) * t < ω ∧
      ∃ c s : Fin (N + 1) → ℝ,
        ‖f - (memLp_trigPoly_restrict_Icc a b c s t).toLp
          (fun x : ℝ ↦ ∑ n : Fin (N + 1),
            (c n * Real.cos ((n : ℝ) * t * x) + s n * Real.sin ((n : ℝ) * t * x)))‖ < ε := by
  obtain ⟨_, _, N, t, ht_pos, hNt_lt, happrox⟩ :=
    exists_cutoff_lowFreqTrigCoeff_interval_lt a b hω f hε
  exact ⟨N, t, ht_pos, hNt_lt, _, _, happrox⟩

private lemma memLp_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    MemLp (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) 2 volume := by
  rw [memLp_two_iff_integrable_sq
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-a * x ^ 2)).aestronglyMeasurable]
  refine (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * a)).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← Real.exp_nat_mul]; congr 1; ring

private lemma inner_gaussian_conv_of_ae {a : ℝ} (ha : 0 < a) {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : (g : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (Real.exp (-a * x ^ 2) : ℂ)) (x : ℝ) :
    (∫ y : ℝ, (g : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) =
      ((Real.sqrt (Real.pi / (a + 1)) * Real.exp (-(a / (a + 1)) * x ^ 2) : ℝ) : ℂ) := by
  have hae : (fun y : ℝ ↦ (g : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) =ᵐ[volume]
      fun y : ℝ ↦ ((Real.exp (-a * (x - y) ^ 2) * Real.exp (-y ^ 2) : ℝ) : ℂ) := by
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hg]
      with y hy
    rw [show (g : ℝ → ℂ) (x - y) = ((Real.exp (-a * (x - y) ^ 2) : ℝ) : ℂ) from hy, ← ofReal_mul]
  rw [integral_congr_ae hae, integral_complex_ofReal]; congr 1
  have ha1 : a + 1 ≠ 0 := by linarith
  have hsq : (fun y : ℝ ↦ Real.exp (-a * (x - y) ^ 2) * Real.exp (-y ^ 2)) =
      fun y : ℝ ↦ Real.exp (-(a / (a + 1)) * x ^ 2) *
        Real.exp (-(a + 1) * (y - (a / (a + 1)) * x) ^ 2) := by
    funext y; rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [ha1]; ring
  rw [hsq, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(a + 1) * u ^ 2)),
    integral_gaussian (a + 1), mul_comm]

private lemma lowFreqTrigCoeff_gaussian_ne_two_pi {a : ℝ} (ha : 0 < a)
    {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : (g : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (Real.exp (-a * x ^ 2) : ℂ)) (t : ℝ) :
    let f := paperFourierTransformLp g
    lowFreqTrigCoeff f 0 t 0 ≠
      ((1 / (2 * (Real.pi : ℂ))) *
        ∫ x : ℝ,
          (∫ y : ℝ, (paperFourierTransformLp.symm f : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) *
            (Real.exp (x ^ 2) : ℂ) *
            ((iteratedDeriv 0 (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ)) := by
  intro f heq
  have hg_symm : paperFourierTransformLp.symm f = g := paperFourierTransformLp.symm_apply_apply g
  let J : ℂ := ∫ x : ℝ,
    (∫ y : ℝ, (g : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) *
      (Real.exp (x ^ 2) : ℂ) * ((Real.exp (-x ^ 2) : ℝ) : ℂ)
  have hJ : J = ((Real.pi / Real.sqrt a : ℝ) : ℂ) := by
    dsimp [J]
    have houter : (∫ x : ℝ, (∫ y : ℝ, (g : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) *
          (Real.exp (x ^ 2) : ℂ) * ((Real.exp (-x ^ 2) : ℝ) : ℂ)) =
        ∫ x : ℝ,
          ((Real.sqrt (Real.pi / (a + 1)) * Real.exp (-(a / (a + 1)) * x ^ 2) : ℝ) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [inner_gaussian_conv_of_ae ha hg x, ← ofReal_mul, ← ofReal_mul]; congr 1
      rw [mul_assoc, ← Real.exp_add, show x ^ 2 + -x ^ 2 = 0 by ring, Real.exp_zero, mul_one]
    rw [houter, integral_complex_ofReal]; congr 1
    rw [integral_const_mul, integral_gaussian (a / (a + 1)),
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div ha.le]
    have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsa1 : Real.sqrt (a + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hsa, hsa1]; rw [Real.sq_sqrt Real.pi_pos.le]
  have hlhs : lowFreqTrigCoeff f 0 t 0 = (1 / ((Real.sqrt 2 : ℂ) * (Real.pi : ℂ))) * J := by
    rw [lowFreqTrigCoeff_apply, hg_symm]; simp [J]
  rw [hlhs, hg_symm, iteratedDeriv_zero] at heq
  change (1 / ((Real.sqrt 2 : ℂ) * (Real.pi : ℂ))) * J = (1 / (2 * (Real.pi : ℂ))) * J at heq
  have hJ_ne : J ≠ 0 := by
    rw [hJ, Ne, ofReal_eq_zero]; exact (div_pos Real.pi_pos (Real.sqrt_pos.mpr ha)).ne'
  have hpref := mul_right_cancel₀ hJ_ne heq
  have hden := inv_inj.mp (by simpa only [one_div] using hpref)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hreal : Real.sqrt 2 = 2 :=
    ofReal_injective (by simpa using mul_right_cancel₀ hpi_ne hden)
  have hsq := congr_arg (· ^ 2) hreal
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq; norm_num at hsq

/-- Non-equivalence witness for the constant prefactor in `lowFreqTrigCoeff`: for the canonical
target `f(s) = (1 / √2) exp (-s ^ 2 / 4)` (`= paperFourierTransformLp (exp (-x ^ 2))`) at `N = 0`
and `n = 0`, `lowFreqTrigCoeff f 0 t 0 = 1 / √2`, which differs from the `1 / (2 π)`-prefactored
value `1 / 2`. -/
theorem lowFreqTrigCoeff_zero_ne_two_pi_formula (t : ℝ) :
    let f := paperFourierTransformLp (complexGaussianTranslateLp 0)
    lowFreqTrigCoeff f 0 t 0 ≠
      ((1 / (2 * (Real.pi : ℂ))) *
        ∫ x : ℝ,
          (∫ y : ℝ, (paperFourierTransformLp.symm f : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) *
            (Real.exp (x ^ 2) : ℂ) *
            ((iteratedDeriv 0 (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ)) := by
  have hg : (complexGaussianTranslateLp 0 : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (Real.exp (-1 * x ^ 2) : ℂ) := by
    filter_upwards [coeFn_complexGaussianTranslateLp 0] with x hx
    simp [hx]
  exact lowFreqTrigCoeff_gaussian_ne_two_pi zero_lt_one hg t

/-- Joint non-vacuity and prefactor witness for
`exists_lowFreqTrigCoeff_gaussianWeightedNorm_lt_of_memLp`: for `g(x) = exp (-3 * x ^ 2)` and
`f = paperFourierTransformLp g`, `f ≠ 0`, `(gaussianConvLp (𝓕⁻¹ f)) x * exp (x ^ 2 / 2)` equals
`(1 / (2 √2)) exp (-x ^ 2 / 4) ∈ L²(ℝ, ℂ)`, and `lowFreqTrigCoeff f 0 t 0 ≠ (1 / (2 π)) ∫ ...`. -/
theorem lowFreqTrigCoeff_ne_two_pi_formula_of_memLp (t : ℝ) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ),
      f ≠ 0 ∧
      MemLp (fun x : ℝ ↦
        (gaussianConvLp (paperFourierTransformLp.symm f) : ℝ → ℂ) x *
          (Real.exp (x ^ 2 / 2) : ℂ)) 2 volume ∧
      lowFreqTrigCoeff f 0 t 0 ≠
        ((1 / (2 * (Real.pi : ℂ))) *
          ∫ x : ℝ,
            (∫ y : ℝ,
              (paperFourierTransformLp.symm f : ℝ → ℂ) (x - y) * (Real.exp (-y ^ 2) : ℂ)) *
              (Real.exp (x ^ 2) : ℂ) *
              ((iteratedDeriv 0 (fun y : ℝ ↦ Real.exp (-y ^ 2)) x : ℝ) : ℂ)) := by
  have hg₀_mem : MemLp (fun x : ℝ ↦ (Real.exp (-3 * x ^ 2) : ℂ)) 2 volume :=
    (memLp_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3)).ofReal (K := ℂ)
  let g := hg₀_mem.toLp (fun x : ℝ ↦ (Real.exp (-3 * x ^ 2) : ℂ))
  let f := paperFourierTransformLp g
  refine ⟨f, ?_, ?_, lowFreqTrigCoeff_gaussian_ne_two_pi (by norm_num) hg₀_mem.coeFn_toLp t⟩
  · intro hf0
    have hg0 : g = 0 := paperFourierTransformLp.injective (hf0.trans (map_zero _).symm)
    have hae0 : (fun x : ℝ ↦ (Real.exp (-3 * x ^ 2) : ℂ)) =ᵐ[volume] 0 := by
      have hcz : (g : ℝ → ℂ) =ᵐ[volume] 0 := by rw [hg0]; exact Lp.coeFn_zero ℂ 2 volume
      exact hg₀_mem.coeFn_toLp.symm.trans hcz
    have hnull : volume (Set.Icc (0 : ℝ) 1) = 0 := by
      refine measure_mono_null (fun x _ ↦ ?_) (ae_iff.mp hae0)
      simp
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hnull
    exact one_ne_zero hnull
  · have hmem_rhs : MemLp
        (fun x : ℝ ↦ (((1 / (2 * Real.sqrt 2)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) : ℝ) : ℂ))
        2 volume :=
      ((memLp_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
        (1 / (2 * Real.sqrt 2))).ofReal
    refine hmem_rhs.ae_eq ?_
    filter_upwards [coeFn_gaussianConvLp (paperFourierTransformLp.symm f)] with x hx
    rw [hx, paperFourierTransformLp.symm_apply_apply, gaussianConvFun_apply,
      inner_gaussian_conv_of_ae (by norm_num : (0 : ℝ) < 3) hg₀_mem.coeFn_toLp x,
      ← ofReal_one, ← ofReal_div, ← ofReal_mul, ← ofReal_mul]
    congr 1
    rw [show (3 : ℝ) + 1 = 4 by norm_num, Real.sqrt_div Real.pi_pos.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_assoc (1 / (Real.sqrt 2 * Real.sqrt Real.pi)),
      mul_assoc (Real.sqrt Real.pi / 2), ← Real.exp_add,
      show -(3 / 4) * x ^ 2 + x ^ 2 / 2 = -(1 / 4 : ℝ) * x ^ 2 by ring]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hspi, hs2]

end MeasureTheory

/-! ### 4. Even/odd decomposition and low-frequency cosine density on `[0, b]` -/

namespace Real

/-- The even part `g_e(x) = (g(x) + g(-x)) / 2` of a real-valued function on `ℝ`. -/
noncomputable def evenPart (g : ℝ → ℝ) (x : ℝ) : ℝ := (g x + g (-x)) / 2

/-- Unfolded function-level definition of `Real.evenPart`. -/
theorem evenPart_def (g : ℝ → ℝ) : evenPart g = fun x : ℝ ↦ (g x + g (-x)) / 2 := by rfl

@[simp, grind =]
theorem evenPart_apply (g : ℝ → ℝ) (x : ℝ) : evenPart g x = (g x + g (-x)) / 2 := by rfl

/-- The odd part `g_o(x) = (g(x) - g(-x)) / 2` of a real-valued function on `ℝ`. -/
noncomputable def oddPart (g : ℝ → ℝ) (x : ℝ) : ℝ := (g x - g (-x)) / 2

/-- Unfolded function-level definition of `Real.oddPart`. -/
theorem oddPart_def (g : ℝ → ℝ) : oddPart g = fun x : ℝ ↦ (g x - g (-x)) / 2 := by rfl

@[simp, grind =]
theorem oddPart_apply (g : ℝ → ℝ) (x : ℝ) : oddPart g x = (g x - g (-x)) / 2 := by rfl

/-- Every function `g : ℝ → ℝ` decomposes pointwise as `evenPart g + oddPart g`. -/
theorem evenPart_add_oddPart (g : ℝ → ℝ) (x : ℝ) :
    evenPart g x + oddPart g x = g x := by rw [evenPart_apply, oddPart_apply]; ring

/-- `Real.evenPart g` is an even function on `ℝ`. -/
theorem evenPart_neg (g : ℝ → ℝ) (x : ℝ) : evenPart g (-x) = evenPart g x := by
  rw [evenPart_apply, evenPart_apply, neg_neg, add_comm]

/-- `Real.oddPart g` is an odd function on `ℝ`. -/
theorem oddPart_neg (g : ℝ → ℝ) (x : ℝ) : oddPart g (-x) = -oddPart g x := by
  rw [oddPart_apply, oddPart_apply, neg_neg]; ring

/-- Uniqueness of the even/odd decomposition: if `g = e + o` with `e` even and `o` odd, then
`e = evenPart g` and `o = oddPart g`. -/
theorem eq_evenPart_and_oddPart_of_add {g e o : ℝ → ℝ}
    (hsum : ∀ x, e x + o x = g x) (he : ∀ x, e (-x) = e x) (ho : ∀ x, o (-x) = -o x) :
    e = evenPart g ∧ o = oddPart g := by
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · have h1 := hsum x; have h2 := hsum (-x); rw [he, ho] at h2; rw [evenPart_apply]; linarith
  · have h1 := hsum x; have h2 := hsum (-x); rw [he, ho] at h2; rw [oddPart_apply]; linarith

/-- Even part of a trigonometric polynomial `x ↦ ∑ (a_n cos(n t x) + b_n sin(n t x))`: the sine
terms cancel identically, leaving `∑ a_n cos(n t x)`. -/
theorem evenPart_trigPoly {N : ℕ} (a b : Fin (N + 1) → ℝ) (t x : ℝ) :
    evenPart (fun y : ℝ ↦ ∑ n : Fin (N + 1),
      (a n * Real.cos ((n : ℝ) * t * y) + b n * Real.sin ((n : ℝ) * t * y))) x =
      ∑ n : Fin (N + 1), a n * Real.cos ((n : ℝ) * t * x) := by
  rw [evenPart_apply, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * t * (-x) = -((n : ℝ) * t * x) by ring, Real.cos_neg, Real.sin_neg]; ring

end Real

namespace MeasureTheory

/-- Every real cosine polynomial `x ↦ ∑ n : Fin (N + 1), c n * cos (n t x)` belongs to
`L²([0, b], ℝ)`. -/
theorem memLp_cosPoly_restrict_Icc (b : ℝ) {N : ℕ} (c : Fin (N + 1) → ℝ) (t : ℝ) :
    MemLp (fun x : ℝ ↦ ∑ n : Fin (N + 1), c n * Real.cos ((n : ℝ) * t * x))
      2 (volume.restrict (Set.Icc 0 b)) := by
  simpa using memLp_trigPoly_restrict_Icc 0 b c 0 t

private lemma measurePreserving_neg_restrict_symm_Icc (b : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ -x)
      (volume.restrict (Set.Icc (-b) b)) (volume.restrict (Set.Icc (-b) b)) := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
    Measure.restrict_apply hs]
  have hset : (fun x : ℝ ↦ -x) ⁻¹' s ∩ Set.Icc (-b) b =
      (fun x : ℝ ↦ -x) ⁻¹' (s ∩ Set.Icc (-b) b) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith [h2.2], by linarith [h2.1]⟩⟩
  rw [hset, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Icc),
    Measure.map_neg_eq_self (volume : Measure ℝ)]

/-- Membership of `Real.evenPart g` in `L²([-b, b], ℝ)`. -/
theorem memLp_evenPart_restrict_Icc {b : ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc (-b) b))) :
    MemLp (Real.evenPart g) 2 (volume.restrict (Set.Icc (-b) b)) := by
  have hg_neg : MemLp (fun x : ℝ ↦ g (-x)) 2 (volume.restrict (Set.Icc (-b) b)) :=
    hg.comp_measurePreserving (measurePreserving_neg_restrict_symm_Icc b)
  have he_eq : Real.evenPart g = (1 / 2 : ℝ) • (g + fun x : ℝ ↦ g (-x)) := by
    ext x; simp [Real.evenPart_apply, div_eq_inv_mul]
  rw [he_eq]
  exact (hg.add hg_neg).const_smul (1 / 2 : ℝ)

/-- Taking the even part `Real.evenPart g` does not increase the `L²([-b, b], ℝ)` norm
(`‖g_e‖_{L²[-b,b]} ≤ ‖g‖_{L²[-b,b]}`). -/
theorem norm_evenPart_restrict_Icc_le {b : ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc (-b) b))) :
    ‖(memLp_evenPart_restrict_Icc hg).toLp (Real.evenPart g)‖ ≤ ‖hg.toLp g‖ := by
  let μ := volume.restrict (Set.Icc (-b) b)
  have hg_neg : MemLp (fun x : ℝ ↦ g (-x)) 2 μ :=
    hg.comp_measurePreserving (measurePreserving_neg_restrict_symm_Icc b)
  let gLp := hg.toLp g
  let gNegLp := hg_neg.toLp (fun x : ℝ ↦ g (-x))
  have htoLp_eq : (memLp_evenPart_restrict_Icc hg).toLp (Real.evenPart g) =
      (1 / 2 : ℝ) • (gLp + gNegLp) := by
    apply Lp.ext
    filter_upwards [(memLp_evenPart_restrict_Icc hg).coeFn_toLp,
      Lp.coeFn_smul (1 / 2 : ℝ) (gLp + gNegLp), Lp.coeFn_add gLp gNegLp,
      hg.coeFn_toLp, hg_neg.coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, Real.evenPart_apply, smul_eq_mul]
    ring
  have hnorm_neg : ‖gNegLp‖ = ‖gLp‖ := by
    change ‖Lp.compMeasurePreserving (fun x : ℝ ↦ -x)
      (measurePreserving_neg_restrict_symm_Icc b) gLp‖ = ‖gLp‖
    exact Lp.norm_compMeasurePreserving gLp _
  rw [htoLp_eq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans_eq
    (by rw [hnorm_neg]; ring)

private lemma norm_zero_of_measure_Icc_eq_zero {b : ℝ}
    (hvol : volume (Set.Icc (0 : ℝ) b) = 0)
    (d : Lp ℝ 2 (volume.restrict (Set.Icc 0 b))) : ‖d‖ = 0 := by
  have hd_sq : ‖d‖ ^ 2 = 0 := by
    rw [l2_norm_sq_eq]
    exact setIntegral_measure_zero _ hvol
  exact sq_eq_zero_iff.mp hd_sq

/-- **Low-frequency cosine density on `[0, b]`**: on any finite interval `[0, b]`, for every
frequency bound `ω > 0`, `f ∈ L²([0, b], ℝ)`, and `ε > 0`, there exist `N : ℕ`, `t > 0` with
`(N : ℝ) * t < ω`, and real coefficients `c : Fin (N + 1) → ℝ` such that
`∑_{n = 0}^N c_n cos(n t x)` approximates `f` within `ε` in `L²([0, b], ℝ)`. -/
theorem exists_lowFreqCos_interval_lt
    (b : ℝ) {ω : ℝ} (hω : 0 < ω)
    (f : Lp ℝ 2 (volume.restrict (Set.Icc 0 b))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t > 0, (N : ℝ) * t < ω ∧
      ∃ c : Fin (N + 1) → ℝ,
        ‖f - (memLp_cosPoly_restrict_Icc b c t).toLp
          (fun x : ℝ ↦ ∑ n : Fin (N + 1), c n * Real.cos ((n : ℝ) * t * x))‖ < ε := by
  rcases le_or_gt b 0 with hb_le | hb_pos
  · refine ⟨0, ω / 2, half_pos hω, by simpa using hω, fun _ ↦ 0, ?_⟩
    rw [norm_zero_of_measure_Icc_eq_zero
      (by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero.mpr hb_le])]
    exact hε
  · let f_pos : ℝ → ℝ := Set.indicator (Set.Icc 0 b) (f : ℝ → ℝ)
    let f_neg : ℝ → ℝ := Set.indicator (Set.Icc (-b) 0) fun x : ℝ ↦ f_pos (-x)
    let f_even : ℝ → ℝ := f_pos + f_neg
    have hf_pos_mem : MemLp f_pos 2 (volume.restrict (Set.Icc (-b) b)) :=
      ((memLp_indicator_iff_restrict (measurableSet_Icc (a := 0) (b := b)).nullMeasurableSet).mpr
        (Lp.memLp f)).restrict _
    have hf_even_mem : MemLp f_even 2 (volume.restrict (Set.Icc (-b) b)) :=
      hf_pos_mem.add ((hf_pos_mem.comp_measurePreserving
        (measurePreserving_neg_restrict_symm_Icc b)).indicator
        (measurableSet_Icc (a := -b) (b := 0)).nullMeasurableSet)
    obtain ⟨N, t, ht_pos, hNt_lt, c, s, happrox⟩ :=
      exists_lowFreqTrig_interval_lt (-b) b hω (hf_even_mem.toLp f_even) hε
    refine ⟨N, t, ht_pos, hNt_lt, c, ?_⟩
    let P_trig : ℝ → ℝ := fun x ↦ ∑ n : Fin (N + 1),
      (c n * Real.cos ((n : ℝ) * t * x) + s n * Real.sin ((n : ℝ) * t * x))
    let P_cos : ℝ → ℝ := fun x ↦ ∑ n : Fin (N + 1), c n * Real.cos ((n : ℝ) * t * x)
    let err : ℝ → ℝ := f_even - P_trig
    have herr_mem : MemLp err 2 (volume.restrict (Set.Icc (-b) b)) :=
      hf_even_mem.sub (memLp_trigPoly_restrict_Icc (-b) b c s t)
    have herr_even_norm := norm_evenPart_restrict_Icc_le herr_mem
    rw [MemLp.toLp_sub hf_even_mem (memLp_trigPoly_restrict_Icc (-b) b c s t)] at herr_even_norm
    have h_even_ae : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc 0 b)),
        Real.evenPart err x = (f : ℝ → ℝ) x - P_cos x := by
      have hnot0 : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc 0 b)), x ≠ 0 := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
        refine measure_mono_null (t := ({0} : Set ℝ)) (fun x hx ↦ ?_) Real.volume_singleton
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_not] at hx
        exact Set.mem_singleton_iff.mpr hx.1
      filter_upwards [ae_restrict_mem (measurableSet_Icc (a := 0) (b := b)), hnot0] with x hx hx0
      have hx_pos : 0 < x := lt_of_le_of_ne hx.1 hx0.symm
      have hf_even_x : f_even x = (f : ℝ → ℝ) x := by
        have hnot_neg : x ∉ Set.Icc (-b) 0 := fun h ↦ not_le.mpr hx_pos h.2
        simp [f_even, f_pos, f_neg, Set.indicator_of_mem hx, Set.indicator_of_notMem hnot_neg]
      have hf_even_negx : f_even (-x) = (f : ℝ → ℝ) x := by
        have hnot_pos : -x ∉ Set.Icc 0 b := fun h ↦ by linarith [h.1, hx_pos]
        have hmem_neg : -x ∈ Set.Icc (-b) 0 := ⟨by linarith [hx.2], by linarith [hx_pos]⟩
        simp [f_even, f_pos, f_neg, Set.indicator_of_notMem hnot_pos,
          Set.indicator_of_mem hmem_neg, hx]
      have hsub_even : Real.evenPart err x = Real.evenPart f_even x - Real.evenPart P_trig x := by
        simp only [err, Pi.sub_apply, Real.evenPart_apply]; ring
      rw [hsub_even, show Real.evenPart f_even x = (f : ℝ → ℝ) x by
          rw [Real.evenPart_apply, hf_even_x, hf_even_negx]; ring,
        Real.evenPart_trigPoly c s t x]
    have h_sub_le : ‖f - (memLp_cosPoly_restrict_Icc b c t).toLp P_cos‖ ≤
        ‖(memLp_evenPart_restrict_Icc herr_mem).toLp (Real.evenPart err)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      have hlhs_ae : ⇑(f - (memLp_cosPoly_restrict_Icc b c t).toLp P_cos) =ᵐ[
          volume.restrict (Set.Icc 0 b)] Real.evenPart err := by
        filter_upwards [Lp.coeFn_sub f ((memLp_cosPoly_restrict_Icc b c t).toLp P_cos),
          (memLp_cosPoly_restrict_Icc b c t).coeFn_toLp, h_even_ae] with x hsub hcos hev
        rw [hsub, Pi.sub_apply, hcos, ← hev]
      rw [eLpNorm_congr_ae hlhs_ae,
        eLpNorm_congr_ae (memLp_evenPart_restrict_Icc herr_mem).coeFn_toLp]
      have hsub_set : Set.Icc (0 : ℝ) b ⊆ Set.Icc (-b) b :=
        fun x hx ↦ ⟨by linarith [hx.1, hb_pos], hx.2⟩
      exact eLpNorm_mono_measure (Real.evenPart err) (Measure.restrict_mono hsub_set le_rfl)
    exact (h_sub_le.trans herr_even_norm).trans_lt happrox

end MeasureTheory

end Papers.arxiv_0805_3795
