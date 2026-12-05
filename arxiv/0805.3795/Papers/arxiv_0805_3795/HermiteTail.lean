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

public import Papers.arxiv_0805_3795.HermiteExpansion

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Off-Diagonal Hermite Kernel Bounds and `L¹`-Weighted Gaussian-Derivative Convergence

This module completes the analysis of the Gaussian-derivative expansion from Section 2 of
Calcaterra and Boldt, "Approximating with Gaussians" (`arXiv:0805.3795v1`), establishing `L²(ℝ)`
convergence of the partial sums
`∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • d k`
for every `f ∈ L²(ℝ)` satisfying the `L¹`-weighted hypothesis
`Integrable (fun x : ℝ ↦ f x * Real.exp (x ^ 2 / 2)) volume`.

Unlike the `L²`-weighted regime (`MemLp (fun x ↦ f x * Real.exp (x ^ 2 / 2)) 2 volume`) treated in
`Papers.arxiv_0805_3795.HermiteExpansion`, the `L¹`-weighted hypothesis allows functions whose
Gaussian-weighted product `f(x) e^{x^2 / 2}` is integrable without lying in `L²(ℝ)`. We handle the
tail outside `[-M₁, M₁]` (`M₁ ≥ 2`) uniformly in the truncation degree `N` by combining:
1. Near-diagonal unit-square shell `L²` estimates via Bessel's inequality for the orthonormal
   Hermite basis and bounded overlap (`≤ 3`) of the expanded `x^2`-windows.
2. Off-diagonal kernel bounds combining the Christoffel--Darboux identity, the global 1D Sobolev
   bound, and the Sonin--Pólya bulk bound for `TauCeti.hermiteFunction`.

## Main declarations

* `Real.integrable_mul_exp_sq_iteratedDeriv_of_integrable`: Lebesgue integrability of the
  integrand `x ↦ f(x) e^{x^2} (d^n/dx^n)(e^{-x^2})` defining `Real.hermiteDerivCoeff f n` whenever
  `x ↦ f(x) e^{x^2 / 2}` is integrable.
* `Real.hermiteDerivCoeff_add_of_integrable`: additivity of `Real.hermiteDerivCoeff` on
  `L¹(e^{x^2 / 2})`.
* `MeasureTheory.tendsto_hermiteDerivCoeff_sum_of_integrable`: `L²(ℝ)` convergence of the
  Gaussian-derivative partial sums under `Integrable (fun x ↦ f x * Real.exp (x ^ 2 / 2)) volume`.
* `MeasureTheory.tendsto_hermiteDerivCoeff_gaussianIteratedDerivLp_of_integrable`: specialization
  to `MeasureTheory.gaussianIteratedDerivLp`.

## Source correspondence

* `AppGaussCalcaterraBoldt.tex`, Section 2 (Theorem 3, lines 467--502):
  - Integrability and linearity of the Gaussian-derivative coefficient integrals when
    `x ↦ f(x) e^{x^2 / 2}` is integrable (lines 481--497):
    `Real.integrable_mul_exp_sq_iteratedDeriv_of_integrable`,
    `Real.hermiteDerivCoeff_add_of_integrable`.
  - Uncut `L²(ℝ)` convergence of `∑_{k = 0}^N b_k(f) (d^k/dx^k)(e^{-x^2})` to `f` under the
    `L¹(e^{x^2 / 2})` hypothesis of Theorem 3 (lines 481--497):
    `MeasureTheory.tendsto_hermiteDerivCoeff_sum_of_integrable`,
    `MeasureTheory.tendsto_hermiteDerivCoeff_gaussianIteratedDerivLp_of_integrable`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_0805_3795

namespace Real

/-! ### 1. Integrability and additivity of `Real.hermiteDerivCoeff` under `L¹(e^{x²/2})` -/

private lemma abs_hermiteFunction_le (n : ℕ) (x : ℝ) :
    |TauCeti.hermiteFunction n x| ≤ Real.sqrt (2 * Real.sqrt (2 * (n : ℝ) + 1)) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hermiteFunction_sq_le_two_mul_sqrt n x)

private lemma integrable_mul_hermiteFunction_of_integrable {w : ℝ → ℝ}
    (hw : Integrable w volume) (n : ℕ) :
    Integrable (fun y : ℝ ↦ w y * TauCeti.hermiteFunction n y) volume := by
  set B : ℝ := Real.sqrt (2 * Real.sqrt (2 * (n : ℝ) + 1))
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ w y * TauCeti.hermiteFunction n y) volume :=
    hw.aestronglyMeasurable.mul (TauCeti.continuous_hermiteFunction n).aestronglyMeasurable
  refine (hw.norm.mul_const B).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_hermiteFunction_le n y) (abs_nonneg _)

/-- If `x ↦ f(x) e^{x^2 / 2}` is Lebesgue integrable on `ℝ`, then for every `n : ℕ` the integrand
`x ↦ f(x) e^{x^2} (d^n/dx^n)(e^{-x^2})` is Lebesgue integrable on `ℝ`. -/
theorem integrable_mul_exp_sq_iteratedDeriv_of_integrable {f : ℝ → ℝ}
    (hf : Integrable (fun x : ℝ ↦ f x * Real.exp (x ^ 2 / 2)) volume) (n : ℕ) :
    Integrable
      (fun x : ℝ ↦ f x * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x)
      volume := by
  let s : ℝ := Real.sqrt ((n.factorial : ℝ) * 2 ^ n * Real.sqrt Real.pi)
  have hs_ne : s ≠ 0 := by
    refine (Real.sqrt_pos.mpr ?_).ne'
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hpt :
      (fun x : ℝ ↦ f x * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x) =
        fun x : ℝ ↦
          ((-1 : ℝ) ^ n * s) * (f x * Real.exp (x ^ 2 / 2) * TauCeti.hermiteFunction n x) := by
    funext x
    rw [iteratedDeriv_exp_neg_sq_eq_physHermite, ← paperHermiteFun_eq_hermiteFunction,
      paperHermiteFun_apply]
    have hexp : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by rw [← Real.exp_add]; simp
    have hexp_half : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    change f x * Real.exp (x ^ 2) * ((-1 : ℝ) ^ n * physHermite n x * Real.exp (-x ^ 2)) =
      ((-1 : ℝ) ^ n * s) *
        (f x * Real.exp (x ^ 2 / 2) * ((1 / s) * physHermite n x * Real.exp (-(x ^ 2 / 2))))
    calc f x * Real.exp (x ^ 2) * ((-1 : ℝ) ^ n * physHermite n x * Real.exp (-x ^ 2))
        = (-1 : ℝ) ^ n * f x * physHermite n x *
            (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) := by ring
      _ = (-1 : ℝ) ^ n * f x * physHermite n x := by rw [hexp, mul_one]
      _ = (-1 : ℝ) ^ n * f x * physHermite n x * (s / s) *
            (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))) := by
          rw [div_self hs_ne, hexp_half, mul_one, mul_one]
      _ = ((-1 : ℝ) ^ n * s) *
            (f x * Real.exp (x ^ 2 / 2) *
              ((1 / s) * physHermite n x * Real.exp (-(x ^ 2 / 2)))) := by ring
  rw [hpt]
  exact (integrable_mul_hermiteFunction_of_integrable hf n).const_mul _

/-- Additivity of `Real.hermiteDerivCoeff` for functions `f, g : ℝ → ℝ` whose Gaussian-weighted
products `x ↦ f(x) e^{x^2 / 2}` and `x ↦ g(x) e^{x^2 / 2}` are Lebesgue integrable on `ℝ`. -/
theorem hermiteDerivCoeff_add_of_integrable {f g : ℝ → ℝ}
    (hf : Integrable (fun x : ℝ ↦ f x * Real.exp (x ^ 2 / 2)) volume)
    (hg : Integrable (fun x : ℝ ↦ g x * Real.exp (x ^ 2 / 2)) volume) (n : ℕ) :
    hermiteDerivCoeff (fun x : ℝ ↦ f x + g x) n =
      hermiteDerivCoeff f n + hermiteDerivCoeff g n := by
  simp only [hermiteDerivCoeff_apply]
  have hf_int := integrable_mul_exp_sq_iteratedDeriv_of_integrable hf n
  have hg_int := integrable_mul_exp_sq_iteratedDeriv_of_integrable hg n
  have hpt :
      (fun x : ℝ ↦
          (f x + g x) * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x) =
        fun x : ℝ ↦
          f x * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x +
            g x * Real.exp (x ^ 2) * iteratedDeriv n (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
    funext x; ring
  rw [hpt, integral_add hf_int hg_int, mul_add]

end Real

namespace MeasureTheory

/-! ### 2. Off-diagonal Hermite Dirichlet kernel estimates -/

private noncomputable def hermiteDirichletKernel (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k y

private lemma continuous_hermiteDirichletKernel_uncurry (N : ℕ) :
    Continuous (Function.uncurry (hermiteDirichletKernel N)) := by
  unfold Function.uncurry hermiteDirichletKernel
  refine continuous_finsetSum _ fun k _ ↦ ?_
  exact ((TauCeti.continuous_hermiteFunction k).comp continuous_fst).mul
    ((TauCeti.continuous_hermiteFunction k).comp continuous_snd)

private lemma memLp_two_linear_comb_hermiteFunction (n : ℕ) (c : ℕ → ℝ) :
    MemLp (fun x : ℝ ↦ ∑ k ∈ Finset.range n, c k * TauCeti.hermiteFunction k x) 2 volume := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add ((TauCeti.memLp_two_hermiteFunction m).const_mul (c m))

private lemma integral_linear_comb_hermiteFunction_sq (n : ℕ) (c : ℕ → ℝ) :
    ∫ x : ℝ, (∑ k ∈ Finset.range n, c k * TauCeti.hermiteFunction k x) ^ 2 =
      ∑ k ∈ Finset.range n, (c k) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    set Sm : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range m, c k * TauCeti.hermiteFunction k x
    have hSm_lp : MemLp Sm 2 volume := memLp_two_linear_comb_hermiteFunction m c
    have hψm_lp : MemLp (TauCeti.hermiteFunction m) 2 volume :=
      TauCeti.memLp_two_hermiteFunction m
    have hint1 : Integrable (fun x : ℝ ↦ (Sm x) ^ 2) volume := hSm_lp.integrable_sq
    have hint2 : Integrable (fun x : ℝ ↦ 2 * c m * (Sm x * TauCeti.hermiteFunction m x)) volume :=
      (hSm_lp.integrable_mul hψm_lp).const_mul (2 * c m)
    have hint12 : Integrable (fun x : ℝ ↦
        (Sm x) ^ 2 + 2 * c m * (Sm x * TauCeti.hermiteFunction m x)) volume :=
      hint1.add hint2
    have hint3 : Integrable (fun x : ℝ ↦ (c m) ^ 2 * (TauCeti.hermiteFunction m x) ^ 2) volume :=
      hψm_lp.integrable_sq.const_mul ((c m) ^ 2)
    have hcross : ∫ x : ℝ, Sm x * TauCeti.hermiteFunction m x = 0 := by
      have hsum : (fun x : ℝ ↦ Sm x * TauCeti.hermiteFunction m x) =
          fun x : ℝ ↦ ∑ k ∈ Finset.range m,
            c k * (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction m x) := by
        funext x; simp only [Sm, Finset.sum_mul, mul_assoc]
      have hcross_int : ∀ k ∈ Finset.range m, Integrable
          (fun x : ℝ ↦ c k * (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction m x)) volume :=
        fun k _ ↦ ((TauCeti.memLp_two_hermiteFunction k).integrable_mul hψm_lp).const_mul (c k)
      rw [hsum, integral_finsetSum _ hcross_int]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≠ m := Nat.ne_of_lt (Finset.mem_range.mp hk)
      rw [integral_const_mul, TauCeti.integral_hermiteFunction_mul_hermiteFunction,
        ite_eq_right hkm, mul_zero]
    have hdiag : ∫ x : ℝ, (TauCeti.hermiteFunction m x) ^ 2 = 1 := by
      simpa [sq] using TauCeti.integral_hermiteFunction_mul_hermiteFunction m m
    have hpt :
        (fun x : ℝ ↦ (∑ k ∈ Finset.range (m + 1), c k * TauCeti.hermiteFunction k x) ^ 2) =
          fun x : ℝ ↦
            ((Sm x) ^ 2 + 2 * c m * (Sm x * TauCeti.hermiteFunction m x)) +
              (c m) ^ 2 * (TauCeti.hermiteFunction m x) ^ 2 := by
      funext x; rw [Finset.sum_range_succ]
      change (Sm x + c m * TauCeti.hermiteFunction m x) ^ 2 = _; ring
    rw [hpt, integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, ih, hcross, hdiag, Finset.sum_range_succ]
    ring

private lemma hermiteDirichletKernel_eq_sum (N : ℕ) (x y : ℝ) :
    hermiteDirichletKernel N x y =
      ∑ k ∈ Finset.range (N + 1), TauCeti.hermiteFunction k y * TauCeti.hermiteFunction k x := by
  unfold hermiteDirichletKernel
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma integrable_hermiteDirichletKernel_sq (N : ℕ) (y : ℝ) :
    Integrable (fun x : ℝ ↦ (hermiteDirichletKernel N x y) ^ 2) volume := by
  simp_rw [hermiteDirichletKernel_eq_sum N _ y]
  exact (memLp_two_linear_comb_hermiteFunction (N + 1)
    (fun k ↦ TauCeti.hermiteFunction k y)).integrable_sq

private lemma integrable_exp_neg_sq_mul_kernel_sq (N : ℕ) (y : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2) * (hermiteDirichletKernel N x y) ^ 2) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.exp (-x ^ 2) * (hermiteDirichletKernel N x y) ^ 2) volume := by
    refine ((Real.continuous_exp.comp (continuous_id.pow 2).neg).mul ?_).aestronglyMeasurable
    exact ((continuous_hermiteDirichletKernel_uncurry N).comp
      (continuous_id.prodMk continuous_const)).pow 2
  refine (integrable_hermiteDirichletKernel_sq N y).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp1 : Real.exp (-x ^ 2) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  nlinarith [sq_nonneg (hermiteDirichletKernel N x y)]

private lemma integral_hermiteDirichletKernel_sq (N : ℕ) (y : ℝ) :
    ∫ x : ℝ, (hermiteDirichletKernel N x y) ^ 2 =
      ∑ k ∈ Finset.range (N + 1), (TauCeti.hermiteFunction k y) ^ 2 := by
  simp_rw [hermiteDirichletKernel_eq_sum N _ y]
  exact integral_linear_comb_hermiteFunction_sq (N + 1) (fun k ↦ TauCeti.hermiteFunction k y)

private lemma outer_tail_kernel_integral_le (N : ℕ) (y : ℝ) :
    Real.exp (-(2 * (N : ℝ) + 1) / 4) * (∫ x : ℝ, (hermiteDirichletKernel N x y) ^ 2) ≤ 64 := by
  set u : ℝ := 2 * (N : ℝ) + 1
  have hu_ge_one : 1 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hu_nonneg : 0 ≤ u := by positivity
  have hsum_le : ∑ k ∈ Finset.range (N + 1), (TauCeti.hermiteFunction k y) ^ 2 ≤ 2 * u ^ 2 := by
    have hterm : ∀ k ∈ Finset.range (N + 1), (TauCeti.hermiteFunction k y) ^ 2 ≤ 2 * u := by
      intro k hk
      have hkN : (k : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hsqrt_k : Real.sqrt (2 * (k : ℝ) + 1) ≤ Real.sqrt u :=
        Real.sqrt_le_sqrt (by linarith)
      have hsqrt_u : Real.sqrt u ≤ u := by
        calc Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = u := Real.sqrt_sq hu_nonneg
      linarith [Real.hermiteFunction_sq_le_two_mul_sqrt k y]
    calc ∑ k ∈ Finset.range (N + 1), (TauCeti.hermiteFunction k y) ^ 2
        ≤ ∑ _k ∈ Finset.range (N + 1), (2 * u) := Finset.sum_le_sum hterm
      _ = ((N : ℝ) + 1) * (2 * u) := by simp
      _ ≤ u * (2 * u) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
      _ = 2 * u ^ 2 := by ring
  have hexp_pow : 2 * u ^ 2 * Real.exp (-u / 4) ≤ 64 := by
    have hpow := Real.pow_div_factorial_le_exp (x := u / 4) (by positivity) 2
    have hfac : ((2 ! : ℕ) : ℝ) = 2 := by norm_num
    rw [hfac, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hpow
    have hprod : Real.exp (u / 4) * Real.exp (-u / 4) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [Real.exp_pos (-u / 4)]
  rw [integral_hermiteDirichletKernel_sq]
  have heq : -(2 * (N : ℝ) + 1) / 4 = -u / 4 := rfl
  rw [heq]
  nlinarith [Real.exp_pos (-u / 4)]

private lemma christoffel_darboux_sq_le_of_abs_le (N : ℕ) {x : ℝ}
    (hx : |x| ≤ (1 / 2) * Real.sqrt (2 * (N : ℝ) + 1)) (y : ℝ) :
    (x - y) ^ 2 * (hermiteDirichletKernel N x y) ^ 2 ≤
      26 * Real.sqrt (2 * (N : ℝ) + 1) *
        ((TauCeti.hermiteFunction N y) ^ 2 + (TauCeti.hermiteFunction (N + 1) y) ^ 2) := by
  set σ : ℝ := Real.sqrt (2 * (N : ℝ) + 1)
  set σ' : ℝ := Real.sqrt (2 * ((N + 1 : ℕ) : ℝ) + 1)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 2 * (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hσ_le : σ ≤ σ' := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hψNx : (TauCeti.hermiteFunction N x) ^ 2 ≤ 26 / σ :=
    Real.hermiteFunction_sq_le_div_sqrt_of_abs_le N (by linarith)
  have hψN1x : (TauCeti.hermiteFunction (N + 1) x) ^ 2 ≤ 26 / σ :=
    (Real.hermiteFunction_sq_le_div_sqrt_of_abs_le (N + 1) (by linarith)).trans
      (div_le_div_of_nonneg_left (by norm_num) hσ_pos hσ_le)
  have hcd := Real.christoffel_darboux_hermiteFunction N x y
  change (x - y) * hermiteDirichletKernel N x y = _ at hcd
  have hcd_sq :
      (x - y) ^ 2 * (hermiteDirichletKernel N x y) ^ 2 =
        (((N : ℝ) + 1) / 2) *
          (TauCeti.hermiteFunction (N + 1) x * TauCeti.hermiteFunction N y -
            TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N + 1) y) ^ 2 := by
    calc (x - y) ^ 2 * (hermiteDirichletKernel N x y) ^ 2
        = ((x - y) * hermiteDirichletKernel N x y) ^ 2 := by ring
      _ = (Real.sqrt (((N : ℝ) + 1) / 2)) ^ 2 *
            (TauCeti.hermiteFunction (N + 1) x * TauCeti.hermiteFunction N y -
              TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N + 1) y) ^ 2 := by
          rw [hcd, mul_pow]
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  have hcs :
      (TauCeti.hermiteFunction (N + 1) x * TauCeti.hermiteFunction N y -
          TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N + 1) y) ^ 2 ≤
        2 * ((TauCeti.hermiteFunction (N + 1) x) ^ 2 * (TauCeti.hermiteFunction N y) ^ 2 +
          (TauCeti.hermiteFunction N x) ^ 2 * (TauCeti.hermiteFunction (N + 1) y) ^ 2) := by
    nlinarith [sq_nonneg
      (TauCeti.hermiteFunction (N + 1) x * TauCeti.hermiteFunction N y +
        TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N + 1) y)]
  have hN_div_σ : ((N : ℝ) + 1) / σ ≤ σ := by
    rw [div_le_iff₀ hσ_pos, ← sq, hσ_sq]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hsum_x :
      (TauCeti.hermiteFunction (N + 1) x) ^ 2 * (TauCeti.hermiteFunction N y) ^ 2 +
          (TauCeti.hermiteFunction N x) ^ 2 * (TauCeti.hermiteFunction (N + 1) y) ^ 2 ≤
        (26 / σ) *
          ((TauCeti.hermiteFunction N y) ^ 2 + (TauCeti.hermiteFunction (N + 1) y) ^ 2) := by
    nlinarith [sq_nonneg (TauCeti.hermiteFunction N y),
      sq_nonneg (TauCeti.hermiteFunction (N + 1) y)]
  rw [hcd_sq]
  calc (((N : ℝ) + 1) / 2) *
        (TauCeti.hermiteFunction (N + 1) x * TauCeti.hermiteFunction N y -
          TauCeti.hermiteFunction N x * TauCeti.hermiteFunction (N + 1) y) ^ 2
      ≤ ((N : ℝ) + 1) * ((26 / σ) *
          ((TauCeti.hermiteFunction N y) ^ 2 + (TauCeti.hermiteFunction (N + 1) y) ^ 2)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
    _ = 26 * (((N : ℝ) + 1) / σ) *
          ((TauCeti.hermiteFunction N y) ^ 2 + (TauCeti.hermiteFunction (N + 1) y) ^ 2) := by ring
    _ ≤ 26 * σ *
          ((TauCeti.hermiteFunction N y) ^ 2 + (TauCeti.hermiteFunction (N + 1) y) ^ 2) := by
        nlinarith [sq_nonneg (TauCeti.hermiteFunction N y),
          sq_nonneg (TauCeti.hermiteFunction (N + 1) y)]

private lemma bulk_near_diag_kernel_le {K2 x y : ℝ}
    (hK2_nn : 0 ≤ K2) (hy2 : 2 ≤ |y|) (hxy : 1 ≤ |x ^ 2 - y ^ 2|)
    (hxy_near : |x - y| < 1) (hcd_bulk : (x - y) ^ 2 * K2 ≤ 1352) :
    Real.exp (-(x ^ 2 / 2)) * K2 ≤ 67600 := by
  have hsum_abs : |x + y| ≤ (5 / 2) * |y| := by
    have htri : |x + y| ≤ |x - y| + 2 * |y| := by
      calc |x + y| = |(x - y) + 2 * y| := by ring_nf
        _ ≤ |x - y| + |2 * y| := abs_add_le _ _
        _ = |x - y| + 2 * |y| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hprod_ge : 1 ≤ |x - y| * ((5 / 2) * |y|) := by
    have hfac : |x ^ 2 - y ^ 2| = |x - y| * |x + y| := by rw [← abs_mul]; congr 1; ring
    exact hxy.trans (hfac.le.trans (mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)))
  have hprod_sq : 1 ≤ (x - y) ^ 2 * ((25 / 4) * y ^ 2) := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hprod_ge 2
    rw [one_pow, mul_pow, mul_pow, sq_abs, sq_abs] at hsq
    linarith
  have hK_le : K2 ≤ 8450 * y ^ 2 := by
    have h1 : K2 ≤ ((25 / 4) * y ^ 2) * ((x - y) ^ 2 * K2) := by nlinarith
    nlinarith [sq_nonneg y]
  have hx_ge : (1 / 2) * |y| ≤ |x| := by
    have htri : |y| ≤ |x - y| + |x| := by
      calc |y| = |x - (x - y)| := by ring_nf
        _ ≤ |x| + |x - y| := abs_sub _ _
        _ = |x - y| + |x| := add_comm _ _
    linarith
  have hx_sq_ge : y ^ 2 / 4 ≤ x ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hx_ge 2
    rw [mul_pow, sq_abs, sq_abs] at hsq; linarith
  have hexp_le : Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (-(y ^ 2 / 8)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hy_exp : y ^ 2 * Real.exp (-(y ^ 2 / 8)) ≤ 8 := by
    have h1 := Real.add_one_le_exp (y ^ 2 / 8)
    have hprod : Real.exp (y ^ 2 / 8) * Real.exp (-(y ^ 2 / 8)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [Real.exp_pos (-(y ^ 2 / 8))]
  calc Real.exp (-(x ^ 2 / 2)) * K2
      ≤ Real.exp (-(y ^ 2 / 8)) * (8450 * y ^ 2) :=
        mul_le_mul hexp_le hK_le hK2_nn (Real.exp_pos _).le
    _ = 8450 * (y ^ 2 * Real.exp (-(y ^ 2 / 8))) := by ring
    _ ≤ 67600 := by linarith

private lemma inner_off_diag_kernel_pointwise_le (N : ℕ) {x y : ℝ}
    (hx : |x| ≤ (1 / 2) * Real.sqrt (2 * (N : ℝ) + 1))
    (hy2 : 2 ≤ |y|) (hxy : 1 ≤ |x ^ 2 - y ^ 2|) :
    Real.exp (-x ^ 2) * (hermiteDirichletKernel N x y) ^ 2 ≤
      67600 * Real.exp (-(x ^ 2 / 2)) := by
  set σ : ℝ := Real.sqrt (2 * (N : ℝ) + 1)
  set σ' : ℝ := Real.sqrt (2 * ((N + 1 : ℕ) : ℝ) + 1)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = 2 * (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hexp_split : Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le_one : Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  have hcd := christoffel_darboux_sq_le_of_abs_le N hx y
  suffices hhalf : Real.exp (-(x ^ 2 / 2)) * (hermiteDirichletKernel N x y) ^ 2 ≤ 67600 by
    rw [hexp_split]
    calc Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) * (hermiteDirichletKernel N x y) ^ 2
        = Real.exp (-(x ^ 2 / 2)) *
            (Real.exp (-(x ^ 2 / 2)) * (hermiteDirichletKernel N x y) ^ 2) := by ring
      _ ≤ Real.exp (-(x ^ 2 / 2)) * 67600 :=
          mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
      _ = 67600 * Real.exp (-(x ^ 2 / 2)) := by ring
  rcases lt_or_ge ((3 / 4) * σ) |y| with hy_far | hy_bulk
  · have hdiff : (1 / 4) * σ ≤ |x - y| := by
      have htri : |y| ≤ |x - y| + |x| := by
        calc |y| = |x - (x - y)| := by ring_nf
          _ ≤ |x| + |x - y| := abs_sub _ _
          _ = |x - y| + |x| := add_comm _ _
      linarith
    have hdiff_sq : (1 / 16) * σ ^ 2 ≤ (x - y) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hdiff 2
      rw [sq_abs] at h1; linarith
    have hσ'_le : σ' ≤ 2 * σ := by
      have h4 : 2 * ((N + 1 : ℕ) : ℝ) + 1 ≤ (2 * σ) ^ 2 := by
        rw [mul_pow, hσ_sq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
      exact (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_sq (by positivity))
    have hψNy : (TauCeti.hermiteFunction N y) ^ 2 ≤ 2 * σ :=
      Real.hermiteFunction_sq_le_two_mul_sqrt N y
    have hψN1y : (TauCeti.hermiteFunction (N + 1) y) ^ 2 ≤ 4 * σ := by
      linarith [Real.hermiteFunction_sq_le_two_mul_sqrt (N + 1) y]
    have hK_bd : (1 / 16) * σ ^ 2 * (hermiteDirichletKernel N x y) ^ 2 ≤ 156 * σ ^ 2 := by
      calc (1 / 16) * σ ^ 2 * (hermiteDirichletKernel N x y) ^ 2
          ≤ (x - y) ^ 2 * (hermiteDirichletKernel N x y) ^ 2 :=
            mul_le_mul_of_nonneg_right hdiff_sq (sq_nonneg _)
        _ ≤ 26 * σ * ((TauCeti.hermiteFunction N y) ^ 2 +
              (TauCeti.hermiteFunction (N + 1) y) ^ 2) := hcd
        _ ≤ 156 * σ ^ 2 := by nlinarith
    have hK_le : (hermiteDirichletKernel N x y) ^ 2 ≤ 2496 := by
      have hmul : σ ^ 2 * (hermiteDirichletKernel N x y) ^ 2 ≤ σ ^ 2 * 2496 := by linarith
      exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hσ_pos)
    nlinarith [Real.exp_pos (-(x ^ 2 / 2)), sq_nonneg (hermiteDirichletKernel N x y)]
  · have hσ_le : σ ≤ σ' := Real.sqrt_le_sqrt (by push_cast; linarith)
    have hψNy : (TauCeti.hermiteFunction N y) ^ 2 ≤ 26 / σ :=
      Real.hermiteFunction_sq_le_div_sqrt_of_abs_le N hy_bulk
    have hψN1y : (TauCeti.hermiteFunction (N + 1) y) ^ 2 ≤ 26 / σ :=
      (Real.hermiteFunction_sq_le_div_sqrt_of_abs_le (N + 1) (by linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) hσ_pos hσ_le)
    have hcd_bulk : (x - y) ^ 2 * (hermiteDirichletKernel N x y) ^ 2 ≤ 1352 := by
      have hsum_y : σ * ((TauCeti.hermiteFunction N y) ^ 2 +
          (TauCeti.hermiteFunction (N + 1) y) ^ 2) ≤ 52 := by
        have h1 : (TauCeti.hermiteFunction N y) ^ 2 +
            (TauCeti.hermiteFunction (N + 1) y) ^ 2 ≤ 26 / σ + 26 / σ := add_le_add hψNy hψN1y
        calc σ * ((TauCeti.hermiteFunction N y) ^ 2 +
              (TauCeti.hermiteFunction (N + 1) y) ^ 2)
            ≤ σ * (26 / σ + 26 / σ) := mul_le_mul_of_nonneg_left h1 hσ_pos.le
          _ = 52 := by field_simp [hσ_pos.ne']; ring
      nlinarith
    rcases le_or_gt 1 |x - y| with hxy_far | hxy_near
    · have h1 : 1 ≤ (x - y) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hxy_far 2
        rwa [sq_abs, one_pow] at this
      nlinarith [Real.exp_pos (-(x ^ 2 / 2)), sq_nonneg (hermiteDirichletKernel N x y)]
    · exact bulk_near_diag_kernel_le (sq_nonneg _) hy2 hxy hxy_near hcd_bulk

private def shellSet (m : ℕ) : Set ℝ :=
  {y : ℝ | (m : ℝ) ≤ y ^ 2 ∧ y ^ 2 < (m : ℝ) + 1}

private def windowSet (m : ℕ) : Set ℝ :=
  {x : ℝ | (m : ℝ) - 1 ≤ x ^ 2 ∧ x ^ 2 < (m : ℝ) + 2}

private lemma measurableSet_shellSet (m : ℕ) : MeasurableSet (shellSet m) :=
  (measurableSet_le measurable_const (measurable_id.pow_const 2)).inter
    (measurableSet_lt (measurable_id.pow_const 2) measurable_const)

private lemma measurableSet_windowSet (m : ℕ) : MeasurableSet (windowSet m) :=
  (measurableSet_le measurable_const (measurable_id.pow_const 2)).inter
    (measurableSet_lt (measurable_id.pow_const 2) measurable_const)

private lemma one_le_abs_sq_sub_sq_of_shell_window {m : ℕ} {x y : ℝ}
    (hy : y ∈ shellSet m) (hx : x ∉ windowSet m) :
    1 ≤ |x ^ 2 - y ^ 2| := by
  simp only [shellSet, Set.mem_ofPred_eq] at hy
  simp only [windowSet, Set.mem_ofPred_eq, not_and_or, not_le, not_lt] at hx
  rcases hx with hlow | hhigh
  · exact le_abs.mpr (Or.inr (by linarith [hy.1]))
  · exact le_abs.mpr (Or.inl (by linarith [hy.2]))

private lemma two_le_abs_of_mem_shellSet {m : ℕ} (hm : 4 ≤ m) {y : ℝ} (hy : y ∈ shellSet m) :
    2 ≤ |y| := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hy2 : (2 : ℝ) ^ 2 ≤ |y| ^ 2 := by rw [sq_abs]; linarith [hy.1]
  nlinarith [abs_nonneg y]

private noncomputable def kernelBoundConst : ℝ :=
  64 + 67600 * Real.sqrt (2 * Real.pi)

private lemma kernelBoundConst_pos : 0 < kernelBoundConst := by
  unfold kernelBoundConst; positivity

private lemma setIntegral_compl_windowSet_kernel_sq_le {m : ℕ} (hm : 4 ≤ m) (N : ℕ)
    {y : ℝ} (hy : y ∈ shellSet m) :
    ∫ x in (windowSet m)ᶜ, Real.exp (-x ^ 2) * (hermiteDirichletKernel N x y) ^ 2 ≤
      kernelBoundConst := by
  set c_N : ℝ := Real.exp (-(2 * (N : ℝ) + 1) / 4)
  have hK_int := integrable_hermiteDirichletKernel_sq N y
  have hsrc_int := integrable_exp_neg_sq_mul_kernel_sq N y
  have hg_eq : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) =
      fun x : ℝ ↦ Real.exp (-(1 / 2) * x ^ 2) := by funext x; congr 1; ring
  have hg_int : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) volume := by
    rw [hg_eq]; exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hg_val : ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
    rw [hg_eq, integral_gaussian (1 / 2)]; congr 1; ring
  have hdom_int : Integrable (fun x : ℝ ↦
      c_N * (hermiteDirichletKernel N x y) ^ 2 + 67600 * Real.exp (-(x ^ 2 / 2))) volume :=
    (hK_int.const_mul c_N).add (hg_int.const_mul 67600)
  have hpt_on : ∀ x ∈ (windowSet m)ᶜ,
      Real.exp (-x ^ 2) * (hermiteDirichletKernel N x y) ^ 2 ≤
        c_N * (hermiteDirichletKernel N x y) ^ 2 + 67600 * Real.exp (-(x ^ 2 / 2)) := by
    intro x hx
    set σ : ℝ := Real.sqrt (2 * (N : ℝ) + 1)
    rcases le_or_gt |x| ((1 / 2) * σ) with hx_in | hx_out
    · have hbd := inner_off_diag_kernel_pointwise_le N hx_in
        (two_le_abs_of_mem_shellSet hm hy) (one_le_abs_sq_sub_sq_of_shell_window hy hx)
      have hpos : 0 ≤ c_N * (hermiteDirichletKernel N x y) ^ 2 := by positivity
      linarith
    · have hx_sq : (2 * (N : ℝ) + 1) / 4 ≤ x ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hx_out.le 2
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs] at h1; linarith
      have hexp_le : Real.exp (-x ^ 2) ≤ c_N := Real.exp_le_exp.mpr (by linarith)
      have h1 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg (hermiteDirichletKernel N x y))
      have hpos : 0 ≤ 67600 * Real.exp (-(x ^ 2 / 2)) := by positivity
      linarith
  calc ∫ x in (windowSet m)ᶜ, Real.exp (-x ^ 2) * (hermiteDirichletKernel N x y) ^ 2
      ≤ ∫ x in (windowSet m)ᶜ,
          (c_N * (hermiteDirichletKernel N x y) ^ 2 + 67600 * Real.exp (-(x ^ 2 / 2))) :=
        setIntegral_mono_on hsrc_int.integrableOn hdom_int.integrableOn
          (measurableSet_windowSet m).compl hpt_on
    _ ≤ ∫ x : ℝ,
          (c_N * (hermiteDirichletKernel N x y) ^ 2 + 67600 * Real.exp (-(x ^ 2 / 2))) :=
        setIntegral_le_integral hdom_int (Eventually.of_forall fun _ ↦ by positivity)
    _ = c_N * (∫ x : ℝ, (hermiteDirichletKernel N x y) ^ 2) +
          67600 * (∫ x : ℝ, Real.exp (-(x ^ 2 / 2))) := by
        rw [integral_add (hK_int.const_mul c_N) (hg_int.const_mul 67600),
          integral_const_mul, integral_const_mul]
    _ ≤ kernelBoundConst := by
        unfold kernelBoundConst; rw [hg_val]; linarith [outer_tail_kernel_integral_le N y]

/-! ### 3. Shell-and-window operator estimates for `weightedHermiteSum` -/

private noncomputable def weightedHermiteSum (N : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 / 2)) * ∑ k ∈ Finset.range (N + 1),
    (∫ y : ℝ, h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) *
      TauCeti.hermiteFunction k x

private lemma exp_neg_half_sq_le_one' (x : ℝ) : Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
  rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])

private lemma memLp_two_exp_neg_half_sq_mul' {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    MemLp (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) * u x) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) * u x) volume :=
    ((Real.continuous_exp.comp (((continuous_id.pow 2).div_const 2).neg)).aestronglyMeasurable).mul
      hu.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine hu.integrable_sq.mono' (hmeas.pow 2) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
  have hle : (Real.exp (-(x ^ 2 / 2))) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-(x ^ 2 / 2)), exp_neg_half_sq_le_one' x]
  nlinarith [sq_nonneg (u x)]

private lemma memLp_two_weightedHermiteSum (N : ℕ) (h : ℝ → ℝ) :
    MemLp (weightedHermiteSum N h) 2 volume := by
  unfold weightedHermiteSum
  exact memLp_two_exp_neg_half_sq_mul' (memLp_two_linear_comb_hermiteFunction (N + 1)
    (fun k ↦ ∫ y : ℝ, h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y))

private noncomputable def weightedHermiteSumLp (N : ℕ) (h : ℝ → ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_two_weightedHermiteSum N h).toLp (weightedHermiteSum N h)

private lemma coeFn_weightedHermiteSumLp (N : ℕ) (h : ℝ → ℝ) :
    (weightedHermiteSumLp N h : ℝ → ℝ) =ᵐ[volume] weightedHermiteSum N h :=
  MemLp.coeFn_toLp _

private lemma lp_norm_sq_eq_integral_sq' (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖u‖ ^ 2 = ∫ x : ℝ, (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])

private lemma coeFn_finset_sum_lp' {ι : Type*} (s : Finset ι)
    (v : ι → Lp ℝ 2 (volume : Measure ℝ)) :
    ((∑ i ∈ s, v i : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ ∑ i ∈ s, v i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx
    simp only [Finset.sum_empty]
    exact hx
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (v a) (∑ i ∈ s, v i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

private noncomputable def expMulHermiteLp (k : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_two_exp_neg_half_sq_mul' (TauCeti.memLp_two_hermiteFunction k)).toLp
    (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction k x)

private lemma coeFn_expMulHermiteLp (k : ℕ) :
    (expMulHermiteLp k : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction k x :=
  MemLp.coeFn_toLp _

private lemma weightedHermiteSumLp_eq_sum_expMulHermiteLp (N : ℕ) (h : ℝ → ℝ) :
    weightedHermiteSumLp N h = ∑ k ∈ Finset.range (N + 1),
      (∫ y : ℝ, h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) • expMulHermiteLp k := by
  refine Lp.ext ?_
  have hsum := coeFn_finset_sum_lp' (Finset.range (N + 1))
    (fun k ↦ (∫ y : ℝ, h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) •
      expMulHermiteLp k)
  have hall : ∀ᵐ x : ℝ ∂volume, ∀ k ∈ Finset.range (N + 1),
      ((∫ y : ℝ, h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) •
        expMulHermiteLp k : Lp ℝ 2 volume) x =
        (∫ y : ℝ, h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) *
          (Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction k x) := by
    rw [eventually_all_finset]
    intro k _
    filter_upwards [Lp.coeFn_smul
      (∫ y : ℝ, h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) (expMulHermiteLp k),
      coeFn_expMulHermiteLp k] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  filter_upwards [coeFn_weightedHermiteSumLp N h, hsum, hall] with x hxw hxs hxa
  rw [hxw, hxs]
  unfold weightedHermiteSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hxa k hk]; ring

private lemma hermiteDerivCoeff_sum_lp_eq_weightedHermiteSumLp (N : ℕ) (h : ℝ → ℝ)
    {d : ℕ → Lp ℝ 2 (volume : Measure ℝ)}
    (hd : ∀ k : ℕ, (d k : ℝ → ℝ) =ᵐ[volume] iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2))) :
    (∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff h k • d k) =
      weightedHermiteSumLp N h := by
  refine Lp.ext ?_
  have h1 := coeFn_finset_sum_lp' (Finset.range (N + 1))
    (fun k ↦ Real.hermiteDerivCoeff h k • d k)
  have hall_d : ∀ᵐ x : ℝ ∂volume, ∀ k ∈ Finset.range (N + 1),
      (Real.hermiteDerivCoeff h k • d k : Lp ℝ 2 volume) x =
        Real.hermiteDerivCoeff h k * iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2)) x := by
    rw [eventually_all_finset]
    intro k _
    filter_upwards [Lp.coeFn_smul (Real.hermiteDerivCoeff h k) (d k), hd k] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  filter_upwards [h1, hall_d, coeFn_weightedHermiteSumLp N h] with x hx1 hxd hxw
  rw [hx1, hxw]
  unfold weightedHermiteSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hxd k hk, Real.hermiteDerivCoeff_mul_iteratedDeriv_exp_neg_sq]; ring

private lemma weightedHermiteSum_eq_integral_kernel (N : ℕ) {h : ℝ → ℝ}
    (hh : Integrable (fun y : ℝ ↦ h y * Real.exp (y ^ 2 / 2)) volume) (x : ℝ) :
    weightedHermiteSum N h x =
      ∫ y : ℝ,
        (Real.exp (-(x ^ 2 / 2)) * hermiteDirichletKernel N x y) *
          (h y * Real.exp (y ^ 2 / 2)) := by
  have hint : ∀ k ∈ Finset.range (N + 1),
      Integrable (fun y : ℝ ↦
        (Real.exp (-(x ^ 2 / 2)) *
            (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k y)) *
          (h y * Real.exp (y ^ 2 / 2))) volume := fun k _ ↦
    ((Real.integrable_mul_hermiteFunction_of_integrable hh k).const_mul
      (Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction k x)).congr
      (Eventually.of_forall fun y ↦ by dsimp only; ring)
  unfold weightedHermiteSum hermiteDirichletKernel
  have hsum :
      Real.exp (-(x ^ 2 / 2)) * ∑ k ∈ Finset.range (N + 1),
          (∫ y : ℝ, h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) *
            TauCeti.hermiteFunction k x =
        ∑ k ∈ Finset.range (N + 1), ∫ y : ℝ,
          (Real.exp (-(x ^ 2 / 2)) *
              (TauCeti.hermiteFunction k x * TauCeti.hermiteFunction k y)) *
            (h y * Real.exp (y ^ 2 / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc Real.exp (-(x ^ 2 / 2)) *
          ((∫ y : ℝ, h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) *
            TauCeti.hermiteFunction k x)
        = (Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction k x) *
            ∫ y : ℝ, h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y := by ring
      _ = ∫ y : ℝ, (Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction k x) *
            (h y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) := by
          rw [← integral_const_mul]
      _ = _ := integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; ring)
  rw [hsum, ← integral_finsetSum _ hint]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Finset.mul_sum, Finset.sum_mul]

private lemma weightedHermiteSumLp_finset_sum {ι : Type*} (s : Finset ι) (N : ℕ)
    (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Integrable (fun y : ℝ ↦ g i y * Real.exp (y ^ 2 / 2)) volume) :
    weightedHermiteSumLp N (fun y : ℝ ↦ ∑ i ∈ s, g i y) =
      ∑ i ∈ s, weightedHermiteSumLp N (g i) := by
  simp_rw [weightedHermiteSumLp_eq_sum_expMulHermiteLp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hint : ∀ i ∈ s, Integrable
      (fun y : ℝ ↦ g i y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) volume :=
    fun i hi ↦ Real.integrable_mul_hermiteFunction_of_integrable (hg i hi) k
  have hpt : (fun y : ℝ ↦ (∑ i ∈ s, g i y) * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) =
      fun y : ℝ ↦ ∑ i ∈ s, g i y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y := by
    funext y; simp only [Finset.sum_mul]
  rw [hpt, integral_finsetSum s hint, Finset.sum_smul]

private lemma bessel_sum_hermiteFunction_sq_le {u : ℝ → ℝ} (hu : MemLp u 2 volume) (N : ℕ) :
    ∫ x : ℝ, (∑ k ∈ Finset.range (N + 1),
        (∫ y : ℝ, u y * TauCeti.hermiteFunction k y) * TauCeti.hermiteFunction k x) ^ 2 ≤
      ∫ y : ℝ, (u y) ^ 2 := by
  set uLp : Lp ℝ 2 (volume : Measure ℝ) := hu.toLp u
  have hinner : ∀ k : ℕ, ∫ y : ℝ, u y * TauCeti.hermiteFunction k y =
      inner ℝ (TauCeti.hermiteFunctionLp ℝ k) uLp := by
    intro k
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp_real k, hu.coeFn_toLp] with y hy1 hy2
    rw [hy1, hy2]; simp
  rw [integral_linear_comb_hermiteFunction_sq]
  have hsq_eq : ∀ k : ℕ, (∫ y : ℝ, u y * TauCeti.hermiteFunction k y) ^ 2 =
      ‖inner ℝ (TauCeti.hermiteFunctionLp ℝ k) uLp‖ ^ 2 := by
    intro k; rw [hinner k, Real.norm_eq_abs, sq_abs]
  simp_rw [hsq_eq]
  calc ∑ k ∈ Finset.range (N + 1), ‖inner ℝ (TauCeti.hermiteFunctionLp ℝ k) uLp‖ ^ 2
      ≤ ∑' k : ℕ, ‖inner ℝ (TauCeti.hermiteFunctionLp ℝ k) uLp‖ ^ 2 :=
        (TauCeti.summable_norm_sq_inner_hermiteFunctionLp uLp).sum_le_tsum (Finset.range (N + 1))
          (fun _ _ ↦ sq_nonneg _)
    _ = ‖uLp‖ ^ 2 := TauCeti.tsum_norm_sq_inner_hermiteFunctionLp uLp
    _ = ∫ y : ℝ, (u y) ^ 2 := by
        rw [lp_norm_sq_eq_integral_sq']
        refine integral_congr_ae ?_
        filter_upwards [hu.coeFn_toLp] with y hy; rw [hy]

private lemma memLp_two_shell_mul_exp (m : ℕ) {r : ℝ → ℝ} (hr : MemLp r 2 volume) :
    MemLp (fun y : ℝ ↦ Set.indicator (shellSet m) r y * Real.exp (y ^ 2 / 2)) 2 volume := by
  have hind : MemLp (Set.indicator (shellSet m) r) 2 volume :=
    hr.indicator (measurableSet_shellSet m).nullMeasurableSet
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ Set.indicator (shellSet m) r y * Real.exp (y ^ 2 / 2)) volume :=
    hind.aestronglyMeasurable.mul
      (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2)).aestronglyMeasurable
  refine (hind.norm.const_mul (Real.exp (((m : ℝ) + 1) / 2))).mono' hmeas
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ shellSet m
  · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs]
    have hexp : Real.exp (y ^ 2 / 2) ≤ Real.exp (((m : ℝ) + 1) / 2) :=
      Real.exp_le_exp.mpr (by linarith [hy.2])
    nlinarith [abs_nonneg (r y)]
  · simp [Set.indicator_of_notMem hy]

private lemma integral_indicator_windowSet_weightedHermiteSum_sq_le (N m : ℕ) {r : ℝ → ℝ}
    (hr : MemLp r 2 volume) :
    ∫ x : ℝ,
        (Set.indicator (windowSet m)
          (weightedHermiteSum N (Set.indicator (shellSet m) r)) x) ^ 2 ≤
      Real.exp 2 * ∫ y : ℝ, (Set.indicator (shellSet m) r y) ^ 2 := by
  set gm : ℝ → ℝ := Set.indicator (shellSet m) r
  set u : ℝ → ℝ := fun y ↦ gm y * Real.exp (y ^ 2 / 2)
  have hu_lp : MemLp u 2 volume := memLp_two_shell_mul_exp m hr
  have hgm_lp : MemLp gm 2 volume := hr.indicator (measurableSet_shellSet m).nullMeasurableSet
  set PNu : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (N + 1),
    (∫ y : ℝ, u y * TauCeti.hermiteFunction k y) * TauCeti.hermiteFunction k x
  have hPNu_int : Integrable (fun x : ℝ ↦ (PNu x) ^ 2) volume :=
    (memLp_two_linear_comb_hermiteFunction (N + 1)
      (fun k ↦ ∫ y : ℝ, u y * TauCeti.hermiteFunction k y)).integrable_sq
  have hind_int : Integrable
      (fun x : ℝ ↦ (Set.indicator (windowSet m) (weightedHermiteSum N gm) x) ^ 2) volume :=
    ((memLp_two_weightedHermiteSum N gm).indicator
      (measurableSet_windowSet m).nullMeasurableSet).integrable_sq
  have hpt_x : ∀ x : ℝ,
      (Set.indicator (windowSet m) (weightedHermiteSum N gm) x) ^ 2 ≤
        Real.exp (-((m : ℝ) - 1)) * (PNu x) ^ 2 := by
    intro x
    by_cases hx : x ∈ windowSet m
    · rw [Set.indicator_of_mem hx]
      change (Real.exp (-(x ^ 2 / 2)) * PNu x) ^ 2 ≤ _
      rw [mul_pow]
      have hexp_sq : (Real.exp (-(x ^ 2 / 2))) ^ 2 = Real.exp (-x ^ 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp_sq]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [hx.1])) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hx, zero_pow two_ne_zero]; positivity
  have hpt_y : ∀ y : ℝ, (u y) ^ 2 ≤ Real.exp ((m : ℝ) + 1) * (gm y) ^ 2 := by
    intro y
    by_cases hy : y ∈ shellSet m
    · dsimp only [u, gm]
      rw [Set.indicator_of_mem hy, mul_pow]
      have hexp_sq : (Real.exp (y ^ 2 / 2)) ^ 2 = Real.exp (y ^ 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp_sq]
      have hexp_le : Real.exp (y ^ 2) ≤ Real.exp ((m : ℝ) + 1) :=
        Real.exp_le_exp.mpr hy.2.le
      nlinarith [sq_nonneg (r y)]
    · dsimp only [u, gm]; simp [Set.indicator_of_notMem hy]
  have hexp_prod : Real.exp (-((m : ℝ) - 1)) * Real.exp ((m : ℝ) + 1) = Real.exp 2 := by
    rw [← Real.exp_add]; congr 1; ring
  calc ∫ x : ℝ, (Set.indicator (windowSet m) (weightedHermiteSum N gm) x) ^ 2
      ≤ ∫ x : ℝ, Real.exp (-((m : ℝ) - 1)) * (PNu x) ^ 2 :=
        integral_mono hind_int (hPNu_int.const_mul _) hpt_x
    _ = Real.exp (-((m : ℝ) - 1)) * ∫ x : ℝ, (PNu x) ^ 2 := integral_const_mul _ _
    _ ≤ Real.exp (-((m : ℝ) - 1)) * ∫ y : ℝ, (u y) ^ 2 :=
        mul_le_mul_of_nonneg_left (bessel_sum_hermiteFunction_sq_le hu_lp N) (Real.exp_pos _).le
    _ ≤ Real.exp (-((m : ℝ) - 1)) * (Real.exp ((m : ℝ) + 1) * ∫ y : ℝ, (gm y) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← integral_const_mul]
        exact integral_mono hu_lp.integrable_sq (hgm_lp.integrable_sq.const_mul _) hpt_y
    _ = Real.exp 2 * ∫ y : ℝ, (gm y) ^ 2 := by rw [← mul_assoc, hexp_prod]

private lemma sum_near_window_pointwise_sq_le (s : Finset ℕ) (f : ℕ → ℝ → ℝ) (x : ℝ) :
    (∑ m ∈ s, Set.indicator (windowSet m) (f m) x) ^ 2 ≤
      3 * ∑ m ∈ s, (Set.indicator (windowSet m) (f m) x) ^ 2 := by
  classical
  set t : Finset ℕ := s.filter (fun m ↦ x ∈ windowSet m)
  set n : ℕ := ⌊x ^ 2⌋₊
  have hn_low : (n : ℝ) ≤ x ^ 2 := Nat.floor_le (sq_nonneg x)
  have hn_high : x ^ 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one (x ^ 2)
  have ht_sub : t ⊆ Finset.Icc (n - 1) (n + 1) := by
    intro m hm
    have hx_win : x ∈ windowSet m := (Finset.mem_filter.mp hm).2
    have hm_lt_nat : m < n + 2 := by exact_mod_cast (by linarith [hx_win.1] : (m : ℝ) < (n : ℝ) + 2)
    have hn_lt_nat : n < m + 2 := by exact_mod_cast (by linarith [hx_win.2] : (n : ℝ) < (m : ℝ) + 2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard_real : (t.card : ℝ) ≤ 3 := by
    have hcard : t.card ≤ 3 := by
      calc t.card ≤ (Finset.Icc (n - 1) (n + 1)).card := Finset.card_le_card ht_sub
        _ = (n + 1) + 1 - (n - 1) := Nat.card_Icc (n - 1) (n + 1)
        _ ≤ 3 := by omega
    exact_mod_cast hcard
  have hsum_eq : ∑ m ∈ s, Set.indicator (windowSet m) (f m) x =
      ∑ m ∈ t, Set.indicator (windowSet m) (f m) x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hx : x ∈ windowSet m <;> simp [hx]
  have hsub_sq : ∑ m ∈ t, (Set.indicator (windowSet m) (f m) x) ^ 2 ≤
      ∑ m ∈ s, (Set.indicator (windowSet m) (f m) x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) (fun _ _ _ ↦ sq_nonneg _)
  calc (∑ m ∈ s, Set.indicator (windowSet m) (f m) x) ^ 2
      = (∑ m ∈ t, Set.indicator (windowSet m) (f m) x) ^ 2 := by rw [hsum_eq]
    _ ≤ (t.card : ℝ) * ∑ m ∈ t, (Set.indicator (windowSet m) (f m) x) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ 3 * ∑ m ∈ s, (Set.indicator (windowSet m) (f m) x) ^ 2 := by
        nlinarith [Finset.sum_nonneg (fun m (_ : m ∈ t) ↦
          sq_nonneg (Set.indicator (windowSet m) (f m) x))]

private lemma integral_mul_abs_sq_le {a w : ℝ → ℝ} (hw : Integrable w volume)
    {B : ℝ} (ha_meas : AEStronglyMeasurable a volume) (ha_le : ∀ y, |a y| ≤ B) :
    (∫ y : ℝ, a y * w y) ^ 2 ≤ (∫ y : ℝ, |w y|) * ∫ y : ℝ, (a y) ^ 2 * |w y| := by
  have hw_abs : Integrable (fun y : ℝ ↦ |w y|) volume := hw.abs
  have ha1_int : Integrable (fun y : ℝ ↦ |a y| * |w y|) volume := by
    refine (hw_abs.const_mul B).mono' (ha_meas.norm.mul hw_abs.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
    exact mul_le_mul_of_nonneg_right (ha_le y) (abs_nonneg _)
  have ha2_int : Integrable (fun y : ℝ ↦ (a y) ^ 2 * |w y|) volume := by
    refine (hw_abs.const_mul (B ^ 2)).mono' ((ha_meas.pow 2).mul hw_abs.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_abs]
    have hsq : (a y) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (a y)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_le y) 2
    exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
  set I0 : ℝ := ∫ y : ℝ, |w y|
  set I1 : ℝ := ∫ y : ℝ, |a y| * |w y|
  set I2 : ℝ := ∫ y : ℝ, (a y) ^ 2 * |w y|
  have hI0_nonneg : 0 ≤ I0 := integral_nonneg fun _ ↦ abs_nonneg _
  have hI1_nonneg : 0 ≤ I1 := integral_nonneg fun _ ↦ by positivity
  have habs_int : (∫ y : ℝ, a y * w y) ^ 2 ≤ I1 ^ 2 := by
    have h1 : |∫ y : ℝ, a y * w y| ≤ I1 := by
      calc |∫ y : ℝ, a y * w y| ≤ ∫ y : ℝ, |a y * w y| := abs_integral_le_integral_abs
        _ = I1 := by simp_rw [abs_mul]; rfl
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at hsq
  suffices hcs : I1 ^ 2 ≤ I0 * I2 from le_trans habs_int hcs
  rcases eq_or_lt_of_le hI0_nonneg with hI0_zero | hI0_pos
  · have hI1_le : I1 ≤ B * I0 := by
      rw [← integral_const_mul]
      exact integral_mono ha1_int (hw_abs.const_mul B)
        (fun y ↦ mul_le_mul_of_nonneg_right (ha_le y) (abs_nonneg _))
    rw [← hI0_zero, mul_zero] at hI1_le
    have hI1_zero : I1 = 0 := le_antisymm hI1_le hI1_nonneg
    rw [hI1_zero, ← hI0_zero]; simp
  · have h2a : Integrable (fun y : ℝ ↦ I0 ^ 2 * ((a y) ^ 2 * |w y|)) volume :=
      ha2_int.const_mul (I0 ^ 2)
    have h1a : Integrable (fun y : ℝ ↦ 2 * I0 * I1 * (|a y| * |w y|)) volume :=
      ha1_int.const_mul (2 * I0 * I1)
    have hdiff_int : Integrable (fun y : ℝ ↦
        I0 ^ 2 * ((a y) ^ 2 * |w y|) - 2 * I0 * I1 * (|a y| * |w y|)) volume :=
      h2a.sub h1a
    have h0a : Integrable (fun y : ℝ ↦ I1 ^ 2 * |w y|) volume := hw_abs.const_mul (I1 ^ 2)
    have hpt : (fun y : ℝ ↦ (I0 * |a y| - I1) ^ 2 * |w y|) =
        fun y : ℝ ↦ (I0 ^ 2 * ((a y) ^ 2 * |w y|) - 2 * I0 * I1 * (|a y| * |w y|)) +
          I1 ^ 2 * |w y| := by
      funext y
      have hsq : |a y| ^ 2 = (a y) ^ 2 := sq_abs _
      calc (I0 * |a y| - I1) ^ 2 * |w y|
          = (I0 ^ 2 * (|a y| ^ 2 * |w y|) - 2 * I0 * I1 * (|a y| * |w y|)) +
              I1 ^ 2 * |w y| := by ring
        _ = _ := by rw [hsq]
    have hnonneg : 0 ≤ ∫ y : ℝ, (I0 * |a y| - I1) ^ 2 * |w y| :=
      integral_nonneg fun _ ↦ by positivity
    rw [hpt, integral_add hdiff_int h0a, integral_sub h2a h1a,
      integral_const_mul, integral_const_mul, integral_const_mul] at hnonneg
    change 0 ≤ I0 ^ 2 * I2 - 2 * I0 * I1 * I1 + I1 ^ 2 * I0 at hnonneg
    nlinarith

private lemma integral_indicator_compl_windowSet_weightedHermiteSum_sq_le
    {m : ℕ} (hm : 4 ≤ m) (N : ℕ) {g : ℝ → ℝ}
    (hg_supp : ∀ y ∉ shellSet m, g y = 0)
    (hg_int : Integrable (fun y : ℝ ↦ g y * Real.exp (y ^ 2 / 2)) volume) :
    ∫ x : ℝ, (Set.indicator (windowSet m)ᶜ (weightedHermiteSum N g) x) ^ 2 ≤
      kernelBoundConst * (∫ y : ℝ, |g y * Real.exp (y ^ 2 / 2)|) ^ 2 := by
  set S : Set ℝ := (windowSet m)ᶜ
  have hS : MeasurableSet S := (measurableSet_windowSet m).compl
  set w : ℝ → ℝ := fun y ↦ g y * Real.exp (y ^ 2 / 2)
  set W : ℝ := ∫ y : ℝ, |w y|
  have hW_nonneg : 0 ≤ W := integral_nonneg fun _ ↦ abs_nonneg _
  set L : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-(x ^ 2 / 2)) * hermiteDirichletKernel N x y
  set BN : ℝ := ∑ k ∈ Finset.range (N + 1),
    Real.sqrt (2 * Real.sqrt (2 * (k : ℝ) + 1)) * Real.sqrt (2 * Real.sqrt (2 * (k : ℝ) + 1))
  have hL_le : ∀ x y : ℝ, |L x y| ≤ BN := by
    intro x y; dsimp only [L]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := exp_neg_half_sq_le_one' x
    have hker_le : |hermiteDirichletKernel N x y| ≤ BN := by
      unfold hermiteDirichletKernel
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (Real.abs_hermiteFunction_le k x) (Real.abs_hermiteFunction_le k y)
        (abs_nonneg _) (by positivity)
    nlinarith [abs_nonneg (hermiteDirichletKernel N x y)]
  have hL_cont : ∀ x : ℝ, Continuous (L x) := fun x ↦
    continuous_const.mul ((continuous_hermiteDirichletKernel_uncurry N).comp
      (continuous_const.prodMk continuous_id))
  have hpt_cs : ∀ x : ℝ, (weightedHermiteSum N g x) ^ 2 ≤ W * ∫ y : ℝ, (L x y) ^ 2 * |w y| := by
    intro x
    rw [weightedHermiteSum_eq_integral_kernel N hg_int x]
    exact integral_mul_abs_sq_le hg_int (hL_cont x).aestronglyMeasurable (hL_le x)
  have hL2w_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ (L x y) ^ 2 * |w y|) volume := by
    intro x
    refine (hg_int.abs.const_mul (BN ^ 2)).mono'
      (((hL_cont x).pow 2).aestronglyMeasurable.mul hg_int.abs.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_abs]
    have hsq : (L x y) ^ 2 ≤ BN ^ 2 := by
      rw [← sq_abs (L x y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hL_le x y) 2
    exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
  have hprod_meas : AEMeasurable
      (Function.uncurry fun x y : ℝ ↦
        ENNReal.ofReal ((L x y) ^ 2) * ENNReal.ofReal |w y|)
      ((volume.restrict S).prod volume) := by
    have hL_uncurry_cont : Continuous (fun p : ℝ × ℝ ↦ (L p.1 p.2) ^ 2) :=
      ((Real.continuous_exp.comp (((continuous_fst.pow 2).div_const 2).neg)).mul
        (continuous_hermiteDirichletKernel_uncurry N)).pow 2
    exact ((ENNReal.continuous_ofReal.comp hL_uncurry_cont).measurable.aemeasurable).mul
      (hg_int.abs.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hL_sq_eq : ∀ x y : ℝ,
      (L x y) ^ 2 = Real.exp (-x ^ 2) * (hermiteDirichletKernel N x y) ^ 2 := by
    intro x y; dsimp only [L]; rw [mul_pow]
    have hexp : (Real.exp (-(x ^ 2 / 2))) ^ 2 = Real.exp (-x ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp]
  have hy_bound : ∀ y : ℝ,
      (∫⁻ x in S, ENNReal.ofReal ((L x y) ^ 2)) * ENNReal.ofReal |w y| ≤
        ENNReal.ofReal kernelBoundConst * ENNReal.ofReal |w y| := by
    intro y
    by_cases hy : y ∈ shellSet m
    · have hLx_int : Integrable (fun x : ℝ ↦ (L x y) ^ 2) volume := by
        simp_rw [hL_sq_eq]; exact integrable_exp_neg_sq_mul_kernel_sq N y
      have hker_le : ∫⁻ x in S, ENNReal.ofReal ((L x y) ^ 2) ≤
          ENNReal.ofReal kernelBoundConst := by
        rw [← ofReal_integral_eq_lintegral_ofReal hLx_int.integrableOn
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        simp_rw [hL_sq_eq]
        exact ENNReal.ofReal_le_ofReal (setIntegral_compl_windowSet_kernel_sq_le hm N hy)
      gcongr
    · have hwy : |w y| = 0 := by simp [w, hg_supp y hy]
      simp [hwy]
  have hlintegral :
      ∫⁻ x in S, ENNReal.ofReal ((weightedHermiteSum N g x) ^ 2) ≤
        ENNReal.ofReal (kernelBoundConst * W ^ 2) := by
    calc ∫⁻ x in S, ENNReal.ofReal ((weightedHermiteSum N g x) ^ 2)
        ≤ ∫⁻ x in S, ENNReal.ofReal (W * ∫ y : ℝ, (L x y) ^ 2 * |w y|) :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpt_cs x)
      _ = ∫⁻ x in S, ENNReal.ofReal W *
            ∫⁻ y : ℝ, ENNReal.ofReal ((L x y) ^ 2) * ENNReal.ofReal |w y| := by
          refine lintegral_congr fun x ↦ ?_
          rw [ENNReal.ofReal_mul hW_nonneg,
            ofReal_integral_eq_lintegral_ofReal (hL2w_int x)
              (Eventually.of_forall fun _ ↦ by positivity)]
          congr 1
          exact lintegral_congr fun y ↦ ENNReal.ofReal_mul (sq_nonneg _)
      _ = ENNReal.ofReal W *
            ∫⁻ x in S, ∫⁻ y : ℝ, ENNReal.ofReal ((L x y) ^ 2) * ENNReal.ofReal |w y| :=
          lintegral_const_mul' (ENNReal.ofReal W) _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal W *
            ∫⁻ y : ℝ, ∫⁻ x in S, ENNReal.ofReal ((L x y) ^ 2) * ENNReal.ofReal |w y| := by
          rw [lintegral_lintegral_swap hprod_meas]
      _ = ENNReal.ofReal W *
            ∫⁻ y : ℝ, (∫⁻ x in S, ENNReal.ofReal ((L x y) ^ 2)) * ENNReal.ofReal |w y| := by
          congr 1; refine lintegral_congr fun y ↦ ?_
          exact lintegral_mul_const' (ENNReal.ofReal |w y|) _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal W *
            ∫⁻ y : ℝ, ENNReal.ofReal kernelBoundConst * ENNReal.ofReal |w y| := by
          have hmono := lintegral_mono (μ := volume) hy_bound
          gcongr
      _ = ENNReal.ofReal W *
            (ENNReal.ofReal kernelBoundConst * ∫⁻ y : ℝ, ENNReal.ofReal |w y|) := by
          rw [lintegral_const_mul' (ENNReal.ofReal kernelBoundConst) _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (kernelBoundConst * W ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hg_int.abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)]
          change ENNReal.ofReal W * (ENNReal.ofReal kernelBoundConst * ENNReal.ofReal W) = _
          rw [← ENNReal.ofReal_mul kernelBoundConst_pos.le, ← ENNReal.ofReal_mul hW_nonneg]
          congr 1; ring
  have hind_sq_eq : ∫ x : ℝ, (Set.indicator S (weightedHermiteSum N g) x) ^ 2 =
      ∫ x in S, (weightedHermiteSum N g x) ^ 2 := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hind_sq_eq]
  have hT_int : IntegrableOn (fun x : ℝ ↦ (weightedHermiteSum N g x) ^ 2) S volume :=
    (memLp_two_weightedHermiteSum N g).integrable_sq.integrableOn
  have hofReal_le : ENNReal.ofReal (∫ x in S, (weightedHermiteSum N g x) ^ 2) ≤
      ENNReal.ofReal (kernelBoundConst * W ^ 2) := by
    rwa [ofReal_integral_eq_lintegral_ofReal hT_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg kernelBoundConst_pos.le (sq_nonneg W))).mp
    hofReal_le

/-! ### 4. Finite-shell truncation and uniform `L²` bound on the tail operator -/

private lemma sum_shellSet_indicator_eq {M₁ : ℕ} (K : ℕ) {r : ℝ → ℝ}
    (hr_supp : ∀ y ∈ Icc (-(M₁ : ℝ)) (M₁ : ℝ), r y = 0) (y : ℝ) :
    ∑ m ∈ Finset.Ico (M₁ ^ 2) K, Set.indicator (shellSet m) r y =
      Set.indicator {z : ℝ | z ^ 2 < (K : ℝ)} r y := by
  by_cases hy_in : y ∈ Icc (-(M₁ : ℝ)) (M₁ : ℝ)
  · have hry : r y = 0 := hr_supp y hy_in
    have hl : ∀ m ∈ Finset.Ico (M₁ ^ 2) K, Set.indicator (shellSet m) r y = 0 :=
      fun _ _ ↦ Set.indicator_apply_eq_zero.mpr fun _ ↦ hry
    rw [Finset.sum_eq_zero hl, Set.indicator_apply_eq_zero.mpr fun _ ↦ hry]
  · have hy_abs : (M₁ : ℝ) < |y| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hy_in
      rcases hy_in with hlt | hgt
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hgt)
    have hy_sq : ((M₁ ^ 2 : ℕ) : ℝ) < y ^ 2 := by
      have hsq := pow_lt_pow_left₀ hy_abs (by positivity) two_ne_zero
      rw [sq_abs] at hsq; exact_mod_cast hsq
    set m₀ : ℕ := ⌊y ^ 2⌋₊
    have hm₀_low : (m₀ : ℝ) ≤ y ^ 2 := Nat.floor_le (sq_nonneg y)
    have hm₀_high : y ^ 2 < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one (y ^ 2)
    have hM_le_m₀ : M₁ ^ 2 ≤ m₀ := by
      have hlt_nat : M₁ ^ 2 < m₀ + 1 := by exact_mod_cast (lt_trans hy_sq hm₀_high)
      omega
    by_cases hyK : y ^ 2 < (K : ℝ)
    · have hm₀_lt_K : m₀ < K := by exact_mod_cast (lt_of_le_of_lt hm₀_low hyK)
      have hm₀_mem : m₀ ∈ Finset.Ico (M₁ ^ 2) K := Finset.mem_Ico.mpr ⟨hM_le_m₀, hm₀_lt_K⟩
      have hy_mem : y ∈ shellSet m₀ := ⟨hm₀_low, hm₀_high⟩
      rw [Set.indicator_of_mem hyK r, Finset.sum_eq_single m₀]
      · exact Set.indicator_of_mem hy_mem r
      · intro m _ hm_ne
        refine Set.indicator_of_notMem (fun hym ↦ hm_ne ?_) r
        have h1_nat : m < m₀ + 1 := by exact_mod_cast (lt_of_le_of_lt hym.1 hm₀_high)
        have h2_nat : m₀ < m + 1 := by exact_mod_cast (lt_of_le_of_lt hm₀_low hym.2)
        omega
      · intro hnot; exact absurd hm₀_mem hnot
    · rw [Set.indicator_of_notMem hyK r]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm1_le_K : (m : ℝ) + 1 ≤ (K : ℝ) := by
        have : m + 1 ≤ K := (Finset.mem_Ico.mp hm).2
        exact_mod_cast this
      exact Set.indicator_of_notMem (s := shellSet m)
        (fun hym ↦ hyK (lt_of_lt_of_le hym.2 hm1_le_K)) r

private lemma norm_weightedHermiteSumLp_trunc_le (N : ℕ) {M₁ : ℕ} (K : ℕ)
    (hM₁ : 2 ≤ M₁) {r : ℝ → ℝ}
    (hr_supp : ∀ y ∈ Icc (-(M₁ : ℝ)) (M₁ : ℝ), r y = 0)
    (hr_lp : MemLp r 2 volume)
    (hr_int : Integrable (fun y : ℝ ↦ r y * Real.exp (y ^ 2 / 2)) volume) :
    ‖weightedHermiteSumLp N (Set.indicator {z : ℝ | z ^ 2 < (K : ℝ)} r)‖ ≤
      Real.sqrt (3 * Real.exp 2) * Real.sqrt (∫ y : ℝ, (r y) ^ 2) +
        Real.sqrt kernelBoundConst * ∫ y : ℝ, |r y * Real.exp (y ^ 2 / 2)| := by
  set s : Finset ℕ := Finset.Ico (M₁ ^ 2) K
  let g : ℕ → ℝ → ℝ := fun m ↦ Set.indicator (shellSet m) r
  have hg_int : ∀ m ∈ s, Integrable (fun y : ℝ ↦ g m y * Real.exp (y ^ 2 / 2)) volume := by
    intro m _
    have hpt : (fun y : ℝ ↦ g m y * Real.exp (y ^ 2 / 2)) =
        Set.indicator (shellSet m) (fun y : ℝ ↦ r y * Real.exp (y ^ 2 / 2)) := by
      funext y; by_cases hy : y ∈ shellSet m <;> simp [g, hy]
    rw [hpt]; exact hr_int.indicator (measurableSet_shellSet m)
  have hg_sum_eq : (Set.indicator {z : ℝ | z ^ 2 < (K : ℝ)} r) = fun y : ℝ ↦ ∑ m ∈ s, g m y :=
    funext fun y ↦ (sum_shellSet_indicator_eq K hr_supp y).symm
  let nearLp : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun m ↦
    ((memLp_two_weightedHermiteSum N (g m)).indicator
      (measurableSet_windowSet m).nullMeasurableSet).toLp
      (Set.indicator (windowSet m) (weightedHermiteSum N (g m)))
  let farLp : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun m ↦
    ((memLp_two_weightedHermiteSum N (g m)).indicator
      (measurableSet_windowSet m).compl.nullMeasurableSet).toLp
      (Set.indicator (windowSet m)ᶜ (weightedHermiteSum N (g m)))
  have hnear_coe : ∀ m : ℕ, (nearLp m : ℝ → ℝ) =ᵐ[volume]
      Set.indicator (windowSet m) (weightedHermiteSum N (g m)) := fun _ ↦ MemLp.coeFn_toLp _
  have hfar_coe : ∀ m : ℕ, (farLp m : ℝ → ℝ) =ᵐ[volume]
      Set.indicator (windowSet m)ᶜ (weightedHermiteSum N (g m)) := fun _ ↦ MemLp.coeFn_toLp _
  have hsplit : ∀ m : ℕ, weightedHermiteSumLp N (g m) = nearLp m + farLp m := by
    intro m; refine Lp.ext ?_
    filter_upwards [coeFn_weightedHermiteSumLp N (g m), Lp.coeFn_add (nearLp m) (farLp m),
      hnear_coe m, hfar_coe m] with x hx hxadd hxn hxf
    rw [hx, hxadd, Pi.add_apply, hxn, hxf]
    exact (congr_fun
      (Set.indicator_self_add_compl (windowSet m) (weightedHermiteSum N (g m))) x).symm
  have htrunc_eq :
      weightedHermiteSumLp N (Set.indicator {z : ℝ | z ^ 2 < (K : ℝ)} r) =
        (∑ m ∈ s, nearLp m) + (∑ m ∈ s, farLp m) := by
    rw [hg_sum_eq, weightedHermiteSumLp_finset_sum s N g hg_int, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ hsplit m
  have hnear_sq : ‖∑ m ∈ s, nearLp m‖ ^ 2 ≤ 3 * Real.exp 2 * ∫ y : ℝ, (r y) ^ 2 := by
    rw [lp_norm_sq_eq_integral_sq']
    have hcoe : ((∑ m ∈ s, nearLp m : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
        fun x : ℝ ↦ ∑ m ∈ s, Set.indicator (windowSet m) (weightedHermiteSum N (g m)) x := by
      have hall : ∀ᵐ x : ℝ ∂volume, ∀ m ∈ s, (nearLp m : ℝ → ℝ) x =
          Set.indicator (windowSet m) (weightedHermiteSum N (g m)) x := by
        rw [eventually_all_finset]; intro m _; exact hnear_coe m
      filter_upwards [coeFn_finset_sum_lp' s nearLp, hall] with x hx1 hxa
      rw [hx1]; exact Finset.sum_congr rfl fun m hm ↦ hxa m hm
    have hcongr : ∫ x : ℝ, ((∑ m ∈ s, nearLp m : Lp ℝ 2 volume) x) ^ 2 =
        ∫ x : ℝ, (∑ m ∈ s, Set.indicator (windowSet m) (weightedHermiteSum N (g m)) x) ^ 2 := by
      refine integral_congr_ae ?_; filter_upwards [hcoe] with x hx; rw [hx]
    have hsum_int : Integrable
        (fun x : ℝ ↦ (∑ m ∈ s, Set.indicator (windowSet m) (weightedHermiteSum N (g m)) x) ^ 2)
        volume := by
      refine (Lp.memLp (∑ m ∈ s, nearLp m)).integrable_sq.congr ?_
      filter_upwards [hcoe] with x hx; rw [hx]
    have hterm_int : ∀ m ∈ s, Integrable
        (fun x : ℝ ↦ (Set.indicator (windowSet m) (weightedHermiteSum N (g m)) x) ^ 2) volume :=
      fun m _ ↦ ((memLp_two_weightedHermiteSum N (g m)).indicator
        (measurableSet_windowSet m).nullMeasurableSet).integrable_sq
    have hgm_sq_sum : ∀ y : ℝ, ∑ m ∈ s, (g m y) ^ 2 ≤ (r y) ^ 2 := by
      intro y
      have hterm_eq : ∀ m ∈ s, (g m y) ^ 2 =
          Set.indicator (shellSet m) (fun z : ℝ ↦ (r z) ^ 2) y := by
        intro m _; by_cases hy : y ∈ shellSet m <;> simp [g, hy]
      have hsupp2 : ∀ z ∈ Icc (-(M₁ : ℝ)) (M₁ : ℝ), (r z) ^ 2 = 0 :=
        fun z hz ↦ by simp [hr_supp z hz]
      rw [Finset.sum_congr rfl hterm_eq, sum_shellSet_indicator_eq K hsupp2 y]
      by_cases hyK : y ^ 2 < (K : ℝ)
      · rw [Set.indicator_of_mem hyK]
      · rw [Set.indicator_of_notMem hyK]; exact sq_nonneg _
    have hgm_sq_int : ∀ m ∈ s, Integrable (fun y : ℝ ↦ (g m y) ^ 2) volume :=
      fun m _ ↦ (hr_lp.indicator (measurableSet_shellSet m).nullMeasurableSet).integrable_sq
    rw [hcongr]
    calc ∫ x : ℝ, (∑ m ∈ s, Set.indicator (windowSet m) (weightedHermiteSum N (g m)) x) ^ 2
        ≤ ∫ x : ℝ, 3 * ∑ m ∈ s,
            (Set.indicator (windowSet m) (weightedHermiteSum N (g m)) x) ^ 2 :=
          integral_mono hsum_int ((integrable_finsetSum s hterm_int).const_mul 3)
            (sum_near_window_pointwise_sq_le s (fun m ↦ weightedHermiteSum N (g m)))
      _ = 3 * ∑ m ∈ s,
            ∫ x : ℝ, (Set.indicator (windowSet m) (weightedHermiteSum N (g m)) x) ^ 2 := by
          rw [integral_const_mul, integral_finsetSum s hterm_int]
      _ ≤ 3 * ∑ m ∈ s, Real.exp 2 * ∫ y : ℝ, (g m y) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
            integral_indicator_windowSet_weightedHermiteSum_sq_le N m hr_lp) (by norm_num)
      _ = 3 * Real.exp 2 * ∫ y : ℝ, ∑ m ∈ s, (g m y) ^ 2 := by
          rw [← Finset.mul_sum, integral_finsetSum s hgm_sq_int]; ring
      _ ≤ 3 * Real.exp 2 * ∫ y : ℝ, (r y) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (integral_mono (integrable_finsetSum s hgm_sq_int) hr_lp.integrable_sq hgm_sq_sum)
            (by positivity)
  have hnear_norm :
      ‖∑ m ∈ s, nearLp m‖ ≤ Real.sqrt (3 * Real.exp 2) * Real.sqrt (∫ y : ℝ, (r y) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hnear_sq
  have hfar_term : ∀ m ∈ s,
      ‖farLp m‖ ≤ Real.sqrt kernelBoundConst * ∫ y : ℝ, |g m y * Real.exp (y ^ 2 / 2)| := by
    intro m hm
    have hm4 : 4 ≤ m := le_trans (by nlinarith) (Finset.mem_Ico.mp hm).1
    have hsupp_m : ∀ y ∉ shellSet m, g m y = 0 := fun y hy ↦ Set.indicator_of_notMem hy r
    have hsq : ‖farLp m‖ ^ 2 ≤
        kernelBoundConst * (∫ y : ℝ, |g m y * Real.exp (y ^ 2 / 2)|) ^ 2 := by
      rw [lp_norm_sq_eq_integral_sq']
      have hcongr : ∫ x : ℝ, ((farLp m : Lp ℝ 2 volume) x) ^ 2 =
          ∫ x : ℝ, (Set.indicator (windowSet m)ᶜ (weightedHermiteSum N (g m)) x) ^ 2 := by
        refine integral_congr_ae ?_; filter_upwards [hfar_coe m] with x hx; rw [hx]
      rw [hcongr]
      exact integral_indicator_compl_windowSet_weightedHermiteSum_sq_le hm4 N hsupp_m (hg_int m hm)
    have hnonneg_int : 0 ≤ ∫ y : ℝ, |g m y * Real.exp (y ^ 2 / 2)| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul kernelBoundConst_pos.le, Real.sqrt_sq hnonneg_int])
  have hfar_norm :
      ‖∑ m ∈ s, farLp m‖ ≤
        Real.sqrt kernelBoundConst * ∫ y : ℝ, |r y * Real.exp (y ^ 2 / 2)| := by
    have habs_int : ∀ m ∈ s, Integrable (fun y : ℝ ↦ |g m y * Real.exp (y ^ 2 / 2)|) volume :=
      fun m hm ↦ (hg_int m hm).abs
    have habs_sum : ∀ y : ℝ,
        ∑ m ∈ s, |g m y * Real.exp (y ^ 2 / 2)| ≤ |r y * Real.exp (y ^ 2 / 2)| := by
      intro y
      have hterm_eq : ∀ m ∈ s, |g m y * Real.exp (y ^ 2 / 2)| =
          Set.indicator (shellSet m) (fun z : ℝ ↦ |r z * Real.exp (z ^ 2 / 2)|) y := by
        intro m _; by_cases hy : y ∈ shellSet m <;> simp [g, hy]
      have hsupp_abs : ∀ z ∈ Icc (-(M₁ : ℝ)) (M₁ : ℝ), |r z * Real.exp (z ^ 2 / 2)| = 0 :=
        fun z hz ↦ by simp [hr_supp z hz]
      rw [Finset.sum_congr rfl hterm_eq, sum_shellSet_indicator_eq K hsupp_abs y]
      by_cases hyK : y ^ 2 < (K : ℝ)
      · rw [Set.indicator_of_mem hyK]
      · rw [Set.indicator_of_notMem hyK]; exact abs_nonneg _
    calc ‖∑ m ∈ s, farLp m‖
        ≤ ∑ m ∈ s, ‖farLp m‖ := norm_sum_le s farLp
      _ ≤ ∑ m ∈ s, Real.sqrt kernelBoundConst * ∫ y : ℝ, |g m y * Real.exp (y ^ 2 / 2)| :=
          Finset.sum_le_sum hfar_term
      _ = Real.sqrt kernelBoundConst * ∫ y : ℝ, ∑ m ∈ s, |g m y * Real.exp (y ^ 2 / 2)| := by
          rw [← Finset.mul_sum, integral_finsetSum s habs_int]
      _ ≤ Real.sqrt kernelBoundConst * ∫ y : ℝ, |r y * Real.exp (y ^ 2 / 2)| :=
          mul_le_mul_of_nonneg_left
            (integral_mono (integrable_finsetSum s habs_int) hr_int.abs habs_sum) (by positivity)
  rw [htrunc_eq]
  exact (norm_add_le _ _).trans (add_le_add hnear_norm hfar_norm)

private lemma tendsto_weightedHermiteSumLp_trunc (N : ℕ) {r : ℝ → ℝ}
    (hr_int : Integrable (fun y : ℝ ↦ r y * Real.exp (y ^ 2 / 2)) volume) :
    Tendsto
      (fun K : ℕ ↦ weightedHermiteSumLp N (Set.indicator {z : ℝ | z ^ 2 < (K : ℝ)} r))
      atTop (𝓝 (weightedHermiteSumLp N r)) := by
  simp_rw [weightedHermiteSumLp_eq_sum_expMulHermiteLp]
  refine tendsto_finsetSum (Finset.range (N + 1)) fun k _ ↦ ?_
  refine Tendsto.smul_const ?_ (expMulHermiteLp k)
  set dom : ℝ → ℝ := fun y ↦ ‖r y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y‖
  have hdom_int : Integrable dom volume :=
    (Real.integrable_mul_hermiteFunction_of_integrable hr_int k).norm
  refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
  · refine Eventually.of_forall fun K ↦ ?_
    have hs : MeasurableSet {z : ℝ | z ^ 2 < (K : ℝ)} :=
      measurableSet_lt (measurable_id.pow_const 2) measurable_const
    have hpt : (fun y : ℝ ↦
        Set.indicator {z : ℝ | z ^ 2 < (K : ℝ)} r y * Real.exp (y ^ 2 / 2) *
          TauCeti.hermiteFunction k y) =
      Set.indicator {z : ℝ | z ^ 2 < (K : ℝ)}
        (fun y : ℝ ↦ r y * Real.exp (y ^ 2 / 2) * TauCeti.hermiteFunction k y) := by
      funext y; by_cases hy : y ^ 2 < (K : ℝ) <;> simp [hy]
    rw [hpt]
    have hkm := (Real.integrable_mul_hermiteFunction_of_integrable hr_int k).aestronglyMeasurable
    exact hkm.indicator hs
  · refine Eventually.of_forall fun K ↦ Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ^ 2 < (K : ℝ)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, zero_mul, zero_mul, norm_zero]; exact norm_nonneg _
  · refine Eventually.of_forall fun y ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌊y ^ 2⌋₊] with K hK
    have hyK : y ^ 2 < (K : ℝ) := by
      calc y ^ 2 < (⌊y ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (y ^ 2)
        _ ≤ (K : ℝ) := by
          have : ⌊y ^ 2⌋₊ + 1 ≤ K := hK
          exact_mod_cast this
    rw [Set.indicator_of_mem hyK]

private lemma norm_weightedHermiteSumLp_tail_le (N : ℕ) {M₁ : ℕ} (hM₁ : 2 ≤ M₁)
    {r : ℝ → ℝ} (hr_supp : ∀ y ∈ Icc (-(M₁ : ℝ)) (M₁ : ℝ), r y = 0)
    (hr_lp : MemLp r 2 volume)
    (hr_int : Integrable (fun y : ℝ ↦ r y * Real.exp (y ^ 2 / 2)) volume) :
    ‖weightedHermiteSumLp N r‖ ≤
      Real.sqrt (3 * Real.exp 2) * Real.sqrt (∫ y : ℝ, (r y) ^ 2) +
        Real.sqrt kernelBoundConst * ∫ y : ℝ, |r y * Real.exp (y ^ 2 / 2)| := by
  refine le_of_tendsto (tendsto_weightedHermiteSumLp_trunc N hr_int).norm ?_
  exact Eventually.of_forall fun K ↦
    norm_weightedHermiteSumLp_trunc_le N K hM₁ hr_supp hr_lp hr_int

/-! ### 5. `L²(ℝ)` convergence under `L¹(e^{x²/2})` integrability -/

private lemma tendsto_integral_abs_indicator_compl_Icc {w : ℝ → ℝ} (hw : Integrable w volume) :
    Tendsto
      (fun M : ℕ ↦ ∫ y : ℝ, |Set.indicator (Icc (-(M : ℝ)) (M : ℝ))ᶜ w y|) atTop (𝓝 0) := by
  have hzero : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : ℝ ↦ |w y|) ?_ ?_ hw.abs ?_
  · refine Eventually.of_forall fun M ↦ ?_
    have hs : MeasurableSet (Icc (-(M : ℝ)) (M : ℝ))ᶜ :=
      (measurableSet_Icc (a := -(M : ℝ)) (b := (M : ℝ))).compl
    have hpt : (fun y : ℝ ↦ |Set.indicator (Icc (-(M : ℝ)) (M : ℝ))ᶜ w y|) =
        Set.indicator (Icc (-(M : ℝ)) (M : ℝ))ᶜ (fun y : ℝ ↦ |w y|) := by
      funext y; by_cases hy : y ∈ Icc (-(M : ℝ)) (M : ℝ) <;> simp [hy]
    rw [hpt]; exact hw.abs.aestronglyMeasurable.indicator hs
  · refine Eventually.of_forall fun M ↦ Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    by_cases hy : y ∈ (Icc (-(M : ℝ)) (M : ℝ))ᶜ
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, abs_zero]; exact abs_nonneg _
  · refine Eventually.of_forall fun y ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌊|y|⌋₊] with M hM
    have hy_lt : |y| < (M : ℝ) := by
      calc |y| < (⌊|y|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |y|
        _ ≤ (M : ℝ) := by
          have : ⌊|y|⌋₊ + 1 ≤ M := hM
          exact_mod_cast this
    have hy_in : y ∈ Icc (-(M : ℝ)) (M : ℝ) := by
      rw [abs_lt] at hy_lt; exact ⟨hy_lt.1.le, hy_lt.2.le⟩
    simp [hy_in]

/-- If `f ∈ L²(ℝ)` satisfies `Integrable (fun x ↦ f x * Real.exp (x ^ 2 / 2)) volume`, then the
Gaussian-derivative partial sums `∑_{k = 0}^N Real.hermiteDerivCoeff f k • d k` converge to `f`
in `L²(ℝ)` as `N → ∞`. -/
theorem tendsto_hermiteDerivCoeff_sum_of_integrable (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : Integrable (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) volume)
    {d : ℕ → Lp ℝ 2 (volume : Measure ℝ)}
    (hd : ∀ k : ℕ, (d k : ℝ → ℝ) =ᵐ[volume] iteratedDeriv k (fun y : ℝ ↦ Real.exp (-y ^ 2))) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • d k)
      atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let fInLp : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun M ↦
    ((Lp.memLp f).indicator
      (measurableSet_Icc (a := -(M : ℝ)) (b := (M : ℝ))).nullMeasurableSet).toLp
      (Set.indicator (Icc (-(M : ℝ)) (M : ℝ)) (f : ℝ → ℝ))
  let rTail : ℕ → ℝ → ℝ := fun M ↦ Set.indicator (Icc (-(M : ℝ)) (M : ℝ))ᶜ (f : ℝ → ℝ)
  have htend_lp : Tendsto (fun M : ℕ ↦ ‖f - fInLp M‖) atTop (𝓝 0) := by
    have h1 := (tendsto_indicator_Icc_lp f).comp tendsto_natCast_atTop_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1
    exact h1.congr fun M ↦ norm_sub_rev _ _
  have htend_l1 : Tendsto
      (fun M : ℕ ↦ ∫ y : ℝ, |rTail M y * Real.exp (y ^ 2 / 2)|) atTop (𝓝 0) := by
    refine (tendsto_integral_abs_indicator_compl_Icc hf).congr fun M ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Icc (-(M : ℝ)) (M : ℝ) <;> simp [rTail, hy]
  set C_lp : ℝ := 1 + Real.sqrt (3 * Real.exp 2)
  set C_l1 : ℝ := Real.sqrt kernelBoundConst
  have h_ev_lp : ∀ᶠ M : ℕ in atTop, C_lp * ‖f - fInLp M‖ < ε / 3 := by
    have hlim : Tendsto (fun M : ℕ ↦ C_lp * ‖f - fInLp M‖) atTop (𝓝 0) := by
      simpa using htend_lp.const_mul C_lp
    exact (tendsto_order.mp hlim).2 (ε / 3) (by linarith)
  have h_ev_l1 : ∀ᶠ M : ℕ in atTop,
      C_l1 * (∫ y : ℝ, |rTail M y * Real.exp (y ^ 2 / 2)|) < ε / 3 := by
    have hlim : Tendsto
        (fun M : ℕ ↦ C_l1 * ∫ y : ℝ, |rTail M y * Real.exp (y ^ 2 / 2)|) atTop (𝓝 0) := by
      simpa using htend_l1.const_mul C_l1
    exact (tendsto_order.mp hlim).2 (ε / 3) (by linarith)
  obtain ⟨M₁, ⟨⟨hM₁_ge, hM₁_lp⟩, hM₁_l1⟩⟩ :=
    ((eventually_ge_atTop 2).and h_ev_lp |>.and h_ev_l1).exists
  set f_in : ℝ → ℝ := Set.indicator (Icc (-(M₁ : ℝ)) (M₁ : ℝ)) (f : ℝ → ℝ)
  set r : ℝ → ℝ := rTail M₁
  have hf_in_int : Integrable (fun x : ℝ ↦ f_in x * Real.exp (x ^ 2 / 2)) volume :=
    integrable_indicator_Icc_mul_exp_half_sq f (M₁ : ℝ)
  have hr_int : Integrable (fun x : ℝ ↦ r x * Real.exp (x ^ 2 / 2)) volume := by
    have hpt : (fun x : ℝ ↦ r x * Real.exp (x ^ 2 / 2)) =
        Set.indicator (Icc (-(M₁ : ℝ)) (M₁ : ℝ))ᶜ
          (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) := by
      funext x; by_cases hx : x ∈ Icc (-(M₁ : ℝ)) (M₁ : ℝ) <;> simp [r, rTail, hx]
    rw [hpt]; exact hf.indicator (measurableSet_Icc (a := -(M₁ : ℝ)) (b := (M₁ : ℝ))).compl
  have hr_lp : MemLp r 2 volume :=
    (Lp.memLp f).indicator
      (measurableSet_Icc (a := -(M₁ : ℝ)) (b := (M₁ : ℝ))).compl.nullMeasurableSet
  have hr_supp : ∀ y ∈ Icc (-(M₁ : ℝ)) (M₁ : ℝ), r y = 0 := fun y hy ↦ by simp [r, rTail, hy]
  have hr_norm_eq : Real.sqrt (∫ y : ℝ, (r y) ^ 2) = ‖f - fInLp M₁‖ := by
    have hsq : ‖f - fInLp M₁‖ ^ 2 = ∫ y : ℝ, (r y) ^ 2 := by
      rw [lp_norm_sq_eq_integral_sq']
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f (fInLp M₁),
        ((Lp.memLp f).indicator
          (measurableSet_Icc (a := -(M₁ : ℝ)) (b := (M₁ : ℝ))).nullMeasurableSet).coeFn_toLp]
        with y hy1 hy2
      rw [hy1, Pi.sub_apply, hy2]
      by_cases hy : y ∈ Icc (-(M₁ : ℝ)) (M₁ : ℝ) <;> simp [r, rTail, hy]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hcoeff_split : ∀ k : ℕ,
      Real.hermiteDerivCoeff (f : ℝ → ℝ) k =
        Real.hermiteDerivCoeff f_in k + Real.hermiteDerivCoeff r k := by
    intro k
    have hsum_fn : (f : ℝ → ℝ) = fun x : ℝ ↦ f_in x + r x :=
      funext fun x ↦ (congr_fun
        (Set.indicator_self_add_compl (Icc (-(M₁ : ℝ)) (M₁ : ℝ)) (f : ℝ → ℝ)) x).symm
    conv_lhs => rw [hsum_fn]
    exact Real.hermiteDerivCoeff_add_of_integrable hf_in_int hr_int k
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_hermiteDerivCoeff_indicator_Icc_sum f (M₁ : ℝ) hd) (ε / 3) (by linarith)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set SN_f := ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • d k
  set SN_in := ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f_in k • d k
  set SN_r := ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff r k • d k
  have hSN_split : SN_f = SN_in + SN_r := by
    dsimp only [SN_f, SN_in, SN_r]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff_split k, add_smul]
  have hSN_r_norm : ‖SN_r‖ ≤
      Real.sqrt (3 * Real.exp 2) * ‖f - fInLp M₁‖ +
        C_l1 * ∫ y : ℝ, |r y * Real.exp (y ^ 2 / 2)| := by
    have heq := hermiteDerivCoeff_sum_lp_eq_weightedHermiteSumLp N r hd
    dsimp only [SN_r]; rw [heq, ← hr_norm_eq]
    exact norm_weightedHermiteSumLp_tail_le N hM₁_ge hr_supp hr_lp hr_int
  have h_in_err : ‖SN_in - fInLp M₁‖ < ε / 3 := by
    simpa [SN_in, f_in, fInLp, dist_eq_norm] using hN₀ N hN
  rw [dist_eq_norm, hSN_split]
  have hdecomp : SN_in + SN_r - f = (SN_in - fInLp M₁) + SN_r - (f - fInLp M₁) := by abel
  rw [hdecomp]
  calc ‖(SN_in - fInLp M₁) + SN_r - (f - fInLp M₁)‖
      ≤ ‖(SN_in - fInLp M₁) + SN_r‖ + ‖f - fInLp M₁‖ := norm_sub_le _ _
    _ ≤ ‖SN_in - fInLp M₁‖ + ‖SN_r‖ + ‖f - fInLp M₁‖ := by
        linarith [norm_add_le (SN_in - fInLp M₁) SN_r]
    _ ≤ ‖SN_in - fInLp M₁‖ +
          (Real.sqrt (3 * Real.exp 2) * ‖f - fInLp M₁‖ +
            C_l1 * ∫ y : ℝ, |r y * Real.exp (y ^ 2 / 2)|) +
          ‖f - fInLp M₁‖ := by linarith [hSN_r_norm]
    _ = ‖SN_in - fInLp M₁‖ + C_lp * ‖f - fInLp M₁‖ +
          C_l1 * ∫ y : ℝ, |r y * Real.exp (y ^ 2 / 2)| := by dsimp only [C_lp]; ring
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [h_in_err, hM₁_lp, hM₁_l1]
    _ = ε := by ring

/-- Specialization of `MeasureTheory.tendsto_hermiteDerivCoeff_sum_of_integrable` to
`MeasureTheory.gaussianIteratedDerivLp`. -/
theorem tendsto_hermiteDerivCoeff_gaussianIteratedDerivLp_of_integrable
    (f : Lp ℝ 2 (volume : Measure ℝ))
    (hf : Integrable (fun x : ℝ ↦ (f : ℝ → ℝ) x * Real.exp (x ^ 2 / 2)) volume) :
    Tendsto
      (fun N : ℕ ↦
        ∑ k ∈ Finset.range (N + 1), Real.hermiteDerivCoeff f k • gaussianIteratedDerivLp k)
      atTop (𝓝 f) :=
  tendsto_hermiteDerivCoeff_sum_of_integrable f hf coeFn_gaussianIteratedDerivLp

end MeasureTheory

end Papers.arxiv_0805_3795
