module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Rufty, "Uniqueness Theorems for Point
   Source Expansions: DIDACKS V", arXiv:0804.4436 (v1), https://arxiv.org/abs/0804.4436v1. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# Complex Point-Source Expansions and Uniqueness

This module formalizes the complex-analytic and planar harmonic uniqueness framework from Alan
Rufty, *Uniqueness Theorems for Point Source Expansions: DIDACKS V* (`arXiv:0804.4436v1`,
Sections 2, 3, 4, and Appendix A).

## Main declarations

* `exteriorUnitDiskC`, `openExteriorUnitDiskC`, `exteriorUnitDiskR2`: exterior unit-disk domains in
  `ℂ` and `EuclideanSpace ℝ (Fin 2)`.
* `complexToR2`, `r2ToComplex`: canonical real-linear isometric equivalence between `ℂ` and
  `EuclideanSpace ℝ (Fin 2)`.
* `IsUniqueComplexExpansion`, `IsUniqueR2Expansion`: uniqueness criteria for finite exterior-disk
  expansions in `ℂ` and `EuclideanSpace ℝ (Fin 2)`.
* `eq_zero_on_exteriorUnitDiskC_of_re_eq_zero`, `complexToR2_uniqueness`,
  `isUniqueR2Expansion_of_isUniqueComplexExpansion`, `harmonicOnNhd_re_comp_r2ToComplex`,
  `harmonicOnNhd_im_comp_r2ToComplex`: transfer of complex exterior-disk uniqueness to pairs of real
  and imaginary harmonic parts on `EuclideanSpace ℝ (Fin 2)`.
* `simplePoleBasis`, `complexLogBasis`, `higherPoleBasis`: complex point-source basis functions,
  together with branch-cut regularity (`re_div_sub_pos`, `complexLogBasis_eq_neg_log_one_sub`,
  `re_complexLogBasis`, `abs_im_complexLogBasis_lt_pi_div_two`, `analyticOnNhd_complexLogBasis`,
  `complexLogBasis_hasSum`, `analyticOnNhd_higherPoleBasis`).
* `simplePoleExpansion_eq_zero_iff`, `isUniqueComplexExpansion_simplePole`,
  `complexLogExpansion_eq_zero_iff`, `isUniqueComplexExpansion_complexLog`,
  `higherPoleExpansion_eq_zero_iff`, `isUniqueComplexExpansion_higherPole`: linear independence and
  uniqueness of finite interior point-source expansions of simple poles, complex logarithms, and
  higher-order poles of fixed positive order.

## Source correspondence

* Section 2, Eq. (9): `complexLogBasis`.
* Section 3, Definition 3.1: `IsUniqueComplexExpansion`, `IsUniqueR2Expansion`.
* Section 3, Theorem 1: `eq_zero_on_exteriorUnitDiskC_of_re_eq_zero`, `complexToR2_uniqueness`,
  `isUniqueR2Expansion_of_isUniqueComplexExpansion`, `harmonicOnNhd_re_comp_r2ToComplex`,
  `harmonicOnNhd_im_comp_r2ToComplex`.
* Section 4, Theorem 2: `simplePoleExpansion_eq_zero_iff`, `isUniqueComplexExpansion_simplePole`.
* Section 4, Theorem 3: `complexLogExpansion_eq_zero_iff`, `isUniqueComplexExpansion_complexLog`.
* Section 4, Theorem 4: `higherPoleExpansion_eq_zero_iff`, `isUniqueComplexExpansion_higherPole`.
* Appendix A: `re_div_sub_pos`, `complexLogBasis_eq_neg_log_one_sub`,
  `re_complexLogBasis`, `abs_im_complexLogBasis_lt_pi_div_two`, `analyticOnNhd_complexLogBasis`,
  `complexLogBasis_hasSum`.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped Topology NNReal

namespace Papers.arxiv_0804_4436

/-! ### Exterior Unit-Disk Domains and Planar Isometry -/

/-- The closed exterior of the unit disk in `ℂ`: `{z : ℂ | 1 ≤ ‖z‖}`. -/
def exteriorUnitDiskC : Set ℂ := {z : ℂ | 1 ≤ ‖z‖}

@[simp]
theorem mem_exteriorUnitDiskC {z : ℂ} : z ∈ exteriorUnitDiskC ↔ 1 ≤ ‖z‖ :=
  Iff.rfl

/-- The open exterior of the unit disk in `ℂ`: `{z : ℂ | 1 < ‖z‖}`. -/
def openExteriorUnitDiskC : Set ℂ := {z : ℂ | 1 < ‖z‖}

@[simp]
theorem mem_openExteriorUnitDiskC {z : ℂ} : z ∈ openExteriorUnitDiskC ↔ 1 < ‖z‖ :=
  Iff.rfl

/-- The closed exterior of the unit disk in `EuclideanSpace ℝ (Fin 2)`: `{X | 1 ≤ ‖X‖}`. -/
def exteriorUnitDiskR2 : Set (EuclideanSpace ℝ (Fin 2)) := {X | 1 ≤ ‖X‖}

@[simp]
theorem mem_exteriorUnitDiskR2 {X : EuclideanSpace ℝ (Fin 2)} :
    X ∈ exteriorUnitDiskR2 ↔ 1 ≤ ‖X‖ :=
  Iff.rfl

/-- Canonical real-linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending
`z ↦ !₂[z.re, z.im]`. -/
noncomputable def complexToR2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

@[simp]
theorem complexToR2_apply (z : ℂ) : complexToR2 z = !₂[z.re, z.im] := by
  ext i
  fin_cases i <;> rfl

/-- Canonical real-linear isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` inverse to
`complexToR2`, sending `X ↦ X 0 + X 1 * Complex.I`. -/
noncomputable def r2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  complexToR2.symm

@[simp]
theorem r2ToComplex_apply (X : EuclideanSpace ℝ (Fin 2)) :
    r2ToComplex X = X 0 + X 1 * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply X

theorem r2ToComplex_re (X : EuclideanSpace ℝ (Fin 2)) : (r2ToComplex X).re = X 0 := by
  simp [r2ToComplex_apply]

theorem r2ToComplex_im (X : EuclideanSpace ℝ (Fin 2)) : (r2ToComplex X).im = X 1 := by
  simp [r2ToComplex_apply]

theorem r2ToComplex_complexToR2 (z : ℂ) : r2ToComplex (complexToR2 z) = z :=
  complexToR2.symm_apply_apply z

theorem complexToR2_r2ToComplex (X : EuclideanSpace ℝ (Fin 2)) :
    complexToR2 (r2ToComplex X) = X :=
  complexToR2.apply_symm_apply X

/-! ### Uniqueness Definitions for Complex and Planar Expansions -/

/-- A finite family `f : Fin N_k → ℂ → ℂ` produces a unique expansion on the exterior of the
unit disk when every `f k` is complex-analytic on a neighborhood of `exteriorUnitDiskC`, bounded on
`exteriorUnitDiskC`, vanishes at infinity, and the family is `ℂ`-linearly independent on
`exteriorUnitDiskC`. -/
def IsUniqueComplexExpansion {N_k : ℕ} (f : Fin N_k → ℂ → ℂ) : Prop :=
  (∀ k, AnalyticOnNhd ℂ (f k) exteriorUnitDiskC) ∧
  (∀ k, Bornology.IsBounded ((f k) '' exteriorUnitDiskC)) ∧
  (∀ k, Filter.Tendsto (f k) (Filter.cocompact ℂ) (𝓝 0)) ∧
  (∀ μ : Fin N_k → ℂ, (∀ z : ℂ, 1 ≤ ‖z‖ → ∑ k, μ k * f k z = 0) ↔ (∀ k, μ k = 0))

/-- Unfolding characterization of `IsUniqueComplexExpansion`. -/
theorem isUniqueComplexExpansion_def {N_k : ℕ} (f : Fin N_k → ℂ → ℂ) :
    IsUniqueComplexExpansion f ↔
      (∀ k, AnalyticOnNhd ℂ (f k) exteriorUnitDiskC) ∧
      (∀ k, Bornology.IsBounded ((f k) '' exteriorUnitDiskC)) ∧
      (∀ k, Filter.Tendsto (f k) (Filter.cocompact ℂ) (𝓝 0)) ∧
      (∀ μ : Fin N_k → ℂ,
        (∀ z : ℂ, 1 ≤ ‖z‖ → ∑ k, μ k * f k z = 0) ↔ (∀ k, μ k = 0)) :=
  Iff.rfl

/-- A finite family `u : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ` produces a unique expansion on the
exterior of the unit disk when every `u k` is bounded on `exteriorUnitDiskR2`, vanishes at
infinity, and the family is `ℝ`-linearly independent on `exteriorUnitDiskR2`. -/
def IsUniqueR2Expansion {M : ℕ} (u : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ k, Bornology.IsBounded ((u k) '' exteriorUnitDiskR2)) ∧
  (∀ k, Filter.Tendsto (u k) (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)) ∧
  (∀ c : Fin M → ℝ,
    (∀ X : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖X‖ → ∑ k, c k * u k X = 0) ↔ (∀ k, c k = 0))

/-- Unfolding characterization of `IsUniqueR2Expansion`. -/
theorem isUniqueR2Expansion_def {M : ℕ} (u : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsUniqueR2Expansion u ↔
      (∀ k, Bornology.IsBounded ((u k) '' exteriorUnitDiskR2)) ∧
      (∀ k, Filter.Tendsto (u k) (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)) ∧
      (∀ c : Fin M → ℝ,
        (∀ X : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖X‖ → ∑ k, c k * u k X = 0) ↔ (∀ k, c k = 0)) :=
  Iff.rfl

/-! ### Uniqueness Transfer from Complex Expansions to Planar Harmonic Expansions -/

/-- The open exterior of the unit disk `{z : ℂ | 1 < ‖z‖}` is connected. -/
theorem isConnected_openExteriorUnitDiskC : IsConnected openExteriorUnitDiskC := by
  have hsphere : IsPathConnected (Metric.sphere (0 : ℂ) 2) := by
    refine isPathConnected_sphere ?_ 0 (by norm_num)
    rw [Complex.rank_real_complex]
    norm_num
  have hsub : Metric.sphere (0 : ℂ) 2 ⊆ openExteriorUnitDiskC := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    rw [mem_openExteriorUnitDiskC, hw]
    norm_num
  have h2mem : (2 : ℂ) ∈ openExteriorUnitDiskC := by
    rw [mem_openExteriorUnitDiskC]
    norm_num
  refine IsPathConnected.isConnected ⟨2, h2mem, fun {z} hz ↦ ?_⟩
  rw [mem_openExteriorUnitDiskC] at hz
  have hzpos : 0 < ‖z‖ := by linarith
  let w : ℂ := ((2 / ‖z‖ : ℝ) : ℂ) * z
  have hw_sphere : w ∈ Metric.sphere (0 : ℂ) 2 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hzpos.ne']
  have h2_sphere : (2 : ℂ) ∈ Metric.sphere (0 : ℂ) 2 := by
    rw [mem_sphere_zero_iff_norm]
    norm_num
  have hj1 : JoinedIn openExteriorUnitDiskC (2 : ℂ) w :=
    (hsphere.joinedIn 2 h2_sphere w hw_sphere).mono hsub
  have hj2 : JoinedIn openExteriorUnitDiskC w z := by
    let γ : Path w z :=
      { toFun := fun t ↦ (((1 - (t : ℝ)) * (2 / ‖z‖) + (t : ℝ) : ℝ) : ℂ) * z
        continuous_toFun := by fun_prop
        source' := by simp [w]
        target' := by simp }
    refine ⟨γ, fun t ↦ ?_⟩
    rw [mem_openExteriorUnitDiskC, Path.coe_mk_mk, norm_mul, Complex.norm_real]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hc_pos : 0 < (1 - (t : ℝ)) * (2 / ‖z‖) + (t : ℝ) := by
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · rw [← ht0']
        positivity
      · have h1 : 0 ≤ (1 - (t : ℝ)) * (2 / ‖z‖) := by positivity
        linarith
    rw [Real.norm_of_nonneg hc_pos.le, add_mul, mul_assoc, div_mul_cancel₀ _ hzpos.ne']
    have hgap : 0 < (1 - (t : ℝ)) + (t : ℝ) * (‖z‖ - 1) := by
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · rw [← ht0']
        norm_num
      · have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1
        have h2 : 0 < (t : ℝ) * (‖z‖ - 1) := mul_pos ht0' (sub_pos.mpr hz)
        linarith
    linarith
  exact hj1.trans hj2

/-- An analytic function on a neighborhood of `{z : ℂ | 1 ≤ ‖z‖}` that tends to `0` at infinity and
has vanishing real part on `{z : ℂ | 1 ≤ ‖z‖}` vanishes identically on `{z : ℂ | 1 ≤ ‖z‖}`. -/
theorem eq_zero_on_exteriorUnitDiskC_of_re_eq_zero {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f exteriorUnitDiskC)
    (htend : Filter.Tendsto f (Filter.cocompact ℂ) (𝓝 0))
    (hre : ∀ z : ℂ, 1 ≤ ‖z‖ → (f z).re = 0) :
    ∀ z : ℂ, 1 ≤ ‖z‖ → f z = 0 := by
  have hopen : IsOpen openExteriorUnitDiskC := isOpen_lt continuous_const continuous_norm
  have hdiff : DifferentiableOn ℂ f openExteriorUnitDiskC := fun z hz ↦
    (hf z (le_of_lt (mem_openExteriorUnitDiskC.mp hz))).differentiableAt.differentiableWithinAt
  have hderiv : openExteriorUnitDiskC.EqOn (deriv f) 0 := by
    intro z hz
    have hmem : z ∈ exteriorUnitDiskC := le_of_lt (mem_openExteriorUnitDiskC.mp hz)
    have hd : HasDerivAt f (deriv f z) z := (hf z hmem).differentiableAt.hasDerivAt
    have hfd : HasFDerivAt (fun w ↦ (f w).re)
        (Complex.reCLM.comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ)) z :=
      Complex.reCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)
    have hev : (fun w ↦ (f w).re) =ᶠ[𝓝 z] (fun _ : ℂ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw ↦
        hre w (le_of_lt (mem_openExteriorUnitDiskC.mp hw))
    have hfd0 : HasFDerivAt (fun w ↦ (f w).re) (0 : ℂ →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
    have hclm := hfd.unique hfd0
    have h1 : (deriv f z).re = 0 := by
      simpa using DFunLike.congr_fun hclm 1
    have h2 : (deriv f z).im = 0 := by
      simpa using DFunLike.congr_fun hclm Complex.I
    exact Complex.ext h1 h2
  obtain ⟨a, ha⟩ := hopen.exists_is_const_of_deriv_eq_zero
    isConnected_openExteriorUnitDiskC.isPreconnected hdiff hderiv
  have ha0 : a = 0 := by
    let u : ℕ → ℂ := fun n ↦ ((n + 2 : ℕ) : ℂ)
    have hu_mem : ∀ n : ℕ, u n ∈ openExteriorUnitDiskC := by
      intro n
      rw [mem_openExteriorUnitDiskC, Complex.norm_natCast]
      exact_mod_cast (by omega : 1 < n + 2)
    have hu_cocompact : Filter.Tendsto u Filter.atTop (Filter.cocompact ℂ) := by
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) ?_
      simp only [dist_zero_right, u, Complex.norm_natCast]
      push_cast
      exact Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have hfa : Filter.Tendsto (fun n ↦ f (u n)) Filter.atTop (𝓝 a) := by
      simp_rw [fun n ↦ ha (u n) (hu_mem n)]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hfa (htend.comp hu_cocompact)
  intro z hz
  let w : ℕ → ℂ := fun n ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * z
  have hw_mem : ∀ n : ℕ, w n ∈ openExteriorUnitDiskC := by
    intro n
    rw [mem_openExteriorUnitDiskC, norm_mul, Complex.norm_real]
    have hpos : (0 : ℝ) < 1 + ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    rw [Real.norm_of_nonneg hpos.le]
    have hgt : (1 : ℝ) < 1 + ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    nlinarith
  have hw_tend : Filter.Tendsto w Filter.atTop (𝓝 z) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hscale : Filter.Tendsto (fun n : ℕ ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
        Filter.atTop (𝓝 ((1 + 0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.add hinv)
    simpa [w] using hscale.mul tendsto_const_nhds
  have hfw0 : Filter.Tendsto (fun n ↦ f (w n)) Filter.atTop (𝓝 0) := by
    simp_rw [fun n ↦ (ha (w n) (hw_mem n)).trans ha0]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ((hf z hz).continuousAt.tendsto.comp hw_tend) hfw0

/-- Given a unique complex expansion `f : Fin N_k → ℂ → ℂ`, any real linear combination of the
real and imaginary parts of `f k ∘ r2ToComplex` that vanishes on `{X | 1 ≤ ‖X‖}` must have all
coefficients equal to zero. -/
theorem complexToR2_uniqueness {N_k : ℕ} {f : Fin N_k → ℂ → ℂ}
    (hf : IsUniqueComplexExpansion f) (α β : Fin N_k → ℝ)
    (hsum : ∀ X : EuclideanSpace ℝ (Fin 2), 1 ≤ ‖X‖ →
      ∑ k, (α k * (f k (r2ToComplex X)).re + β k * (f k (r2ToComplex X)).im) = 0) :
    (∀ k, α k = 0) ∧ (∀ k, β k = 0) := by
  let μ : Fin N_k → ℂ := fun k ↦ ⟨α k, -β k⟩
  let F : ℂ → ℂ := fun z ↦ ∑ k, μ k * f k z
  have hF_an : AnalyticOnNhd ℂ F exteriorUnitDiskC := by
    intro z hz
    have hsum_fn : F = ∑ k ∈ Finset.univ, fun w ↦ μ k * f k w := by
      ext w
      simp [F]
    rw [hsum_fn]
    exact Finset.analyticAt_sum Finset.univ fun k _ ↦
      analyticAt_const.mul (hf.1 k z hz)
  have hF_tend : Filter.Tendsto F (Filter.cocompact ℂ) (𝓝 0) := by
    suffices h : ∀ s : Finset (Fin N_k),
        Filter.Tendsto (fun z ↦ ∑ k ∈ s, μ k * f k z) (Filter.cocompact ℂ) (𝓝 0) from
      h Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (tendsto_const_nhds.mul (hf.2.2.1 a)).add ih
  have hF_re : ∀ z : ℂ, 1 ≤ ‖z‖ → (F z).re = 0 := by
    intro z hz
    have hX : 1 ≤ ‖complexToR2 z‖ := by
      rw [complexToR2.norm_map]
      exact hz
    have hsumX := hsum (complexToR2 z) hX
    simp only [r2ToComplex_complexToR2] at hsumX
    simp only [F, Complex.re_sum, Complex.mul_re, μ]
    convert hsumX using 2 with k
    ring
  have hF0 : ∀ z : ℂ, 1 ≤ ‖z‖ → ∑ k, μ k * f k z = 0 :=
    eq_zero_on_exteriorUnitDiskC_of_re_eq_zero hF_an hF_tend hF_re
  have hμ0 : ∀ k, μ k = 0 := (hf.2.2.2 μ).mp hF0
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa [μ] using congrArg Complex.re (hμ0 k)
  · simpa [μ] using congrArg Complex.im (hμ0 k)

/-- If `f : ℂ → ℂ` is complex-analytic on a neighborhood of `{z : ℂ | 1 ≤ ‖z‖}`, then the real
part of `f ∘ r2ToComplex` is harmonic on `{X : EuclideanSpace ℝ (Fin 2) | 1 < ‖X‖}`. -/
theorem harmonicOnNhd_re_comp_r2ToComplex {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f exteriorUnitDiskC) :
    InnerProductSpace.HarmonicOnNhd (fun X ↦ (f (r2ToComplex X)).re)
      {X : EuclideanSpace ℝ (Fin 2) | 1 < ‖X‖} := by
  intro X hX
  have hmem : r2ToComplex X ∈ exteriorUnitDiskC := by
    rw [mem_exteriorUnitDiskC, r2ToComplex.norm_map]
    exact le_of_lt hX
  exact (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff r2ToComplex).2
    (hf (r2ToComplex X) hmem).harmonicAt_re

/-- If `f : ℂ → ℂ` is complex-analytic on a neighborhood of `{z : ℂ | 1 ≤ ‖z‖}`, then the
imaginary part of `f ∘ r2ToComplex` is harmonic on `{X : EuclideanSpace ℝ (Fin 2) | 1 < ‖X‖}`. -/
theorem harmonicOnNhd_im_comp_r2ToComplex {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f exteriorUnitDiskC) :
    InnerProductSpace.HarmonicOnNhd (fun X ↦ (f (r2ToComplex X)).im)
      {X : EuclideanSpace ℝ (Fin 2) | 1 < ‖X‖} := by
  intro X hX
  have hmem : r2ToComplex X ∈ exteriorUnitDiskC := by
    rw [mem_exteriorUnitDiskC, r2ToComplex.norm_map]
    exact le_of_lt hX
  exact (TauCeti.harmonicAt_comp_linearIsometryEquiv_right_iff r2ToComplex).2
    (hf (r2ToComplex X) hmem).harmonicAt_im

/-- Given a unique complex expansion `f : Fin N_k → ℂ → ℂ`, the combined `Fin (2 * N_k)` family of
real and imaginary parts of `f k ∘ r2ToComplex` is a unique planar expansion in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isUniqueR2Expansion_of_isUniqueComplexExpansion {N_k : ℕ}
    {f : Fin N_k → ℂ → ℂ} (hf : IsUniqueComplexExpansion f) :
    IsUniqueR2Expansion (fun i : Fin (2 * N_k) ↦
      Fin.addCases (fun k X ↦ (f k (r2ToComplex X)).re)
        (fun k X ↦ (f k (r2ToComplex X)).im) (i.cast (two_mul N_k))) := by
  let u₁ : Fin N_k → EuclideanSpace ℝ (Fin 2) → ℝ := fun k X ↦ (f k (r2ToComplex X)).re
  let u₂ : Fin N_k → EuclideanSpace ℝ (Fin 2) → ℝ := fun k X ↦ (f k (r2ToComplex X)).im
  let u : Fin (2 * N_k) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i ↦ Fin.addCases u₁ u₂ (i.cast (two_mul N_k))
  change IsUniqueR2Expansion u
  have hu_left : ∀ (i : Fin (2 * N_k)) (hi : (i : ℕ) < N_k), u i = u₁ ⟨i, hi⟩ := by
    intro i hi
    have hcast : i.cast (two_mul N_k) = Fin.castAdd N_k ⟨i, hi⟩ := Fin.ext rfl
    dsimp only [u]
    rw [hcast, Fin.addCases_left]
  have hu_right : ∀ (i : Fin (2 * N_k)) (hi : N_k ≤ (i : ℕ)),
      u i = u₂ ⟨i - N_k, by omega⟩ := by
    intro i hi
    have hcast : i.cast (two_mul N_k) = Fin.natAdd N_k ⟨i - N_k, by omega⟩ :=
      Fin.ext (by simp; omega)
    dsimp only [u]
    rw [hcast, Fin.addCases_right]
  have hbnd₁ : ∀ k, Bornology.IsBounded ((u₁ k) '' exteriorUnitDiskR2) := by
    intro k
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hf.2.1 k)
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    have hz : r2ToComplex X ∈ exteriorUnitDiskC := by
      rw [mem_exteriorUnitDiskC, r2ToComplex.norm_map]
      exact hX
    exact (Complex.abs_re_le_norm (f k (r2ToComplex X))).trans
      (hC (f k (r2ToComplex X)) ⟨r2ToComplex X, hz, rfl⟩)
  have hbnd₂ : ∀ k, Bornology.IsBounded ((u₂ k) '' exteriorUnitDiskR2) := by
    intro k
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hf.2.1 k)
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    have hz : r2ToComplex X ∈ exteriorUnitDiskC := by
      rw [mem_exteriorUnitDiskC, r2ToComplex.norm_map]
      exact hX
    exact (Complex.abs_im_le_norm (f k (r2ToComplex X))).trans
      (hC (f k (r2ToComplex X)) ⟨r2ToComplex X, hz, rfl⟩)
  have htend_r2 : Filter.Tendsto r2ToComplex
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (Filter.cocompact ℂ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) ?_
    have hdist : (fun X : EuclideanSpace ℝ (Fin 2) ↦ dist (r2ToComplex X) 0) =
        fun X ↦ dist X 0 := by
      ext X
      simp only [dist_zero_right, r2ToComplex.norm_map]
    rw [hdist]
    exact tendsto_dist_right_cocompact_atTop (0 : EuclideanSpace ℝ (Fin 2))
  have htend₁ : ∀ k, Filter.Tendsto (u₁ k)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := fun k ↦
    Complex.zero_re ▸ (Complex.continuous_re.tendsto 0).comp ((hf.2.2.1 k).comp htend_r2)
  have htend₂ : ∀ k, Filter.Tendsto (u₂ k)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := fun k ↦
    Complex.zero_im ▸ (Complex.continuous_im.tendsto 0).comp ((hf.2.2.1 k).comp htend_r2)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun c ↦ ?_⟩
  · rcases lt_or_ge (i : ℕ) N_k with hi | hi
    · rw [hu_left i hi]
      exact hbnd₁ ⟨i, hi⟩
    · rw [hu_right i hi]
      exact hbnd₂ ⟨i - N_k, by omega⟩
  · rcases lt_or_ge (i : ℕ) N_k with hi | hi
    · rw [hu_left i hi]
      exact htend₁ ⟨i, hi⟩
    · rw [hu_right i hi]
      exact htend₂ ⟨i - N_k, by omega⟩
  · constructor
    · intro hsum
      let α : Fin N_k → ℝ := fun k ↦ c ((Fin.castAdd N_k k).cast (two_mul N_k).symm)
      let β : Fin N_k → ℝ := fun k ↦ c ((Fin.natAdd N_k k).cast (two_mul N_k).symm)
      have huniq := complexToR2_uniqueness hf α β fun X hX ↦ by
        have hsumX := hsum X hX
        let e : Fin (N_k + N_k) ≃ Fin (2 * N_k) := finCongr (two_mul N_k).symm
        have hu_e_left : ∀ k : Fin N_k, u (e (Fin.castAdd N_k k)) = u₁ k := fun k ↦ by
          simpa [e] using hu_left (e (Fin.castAdd N_k k)) k.isLt
        have hu_e_right : ∀ k : Fin N_k, u (e (Fin.natAdd N_k k)) = u₂ k := fun k ↦ by
          have h := hu_right (e (Fin.natAdd N_k k)) (by simp [e])
          convert h using 2
          ext
          simp [e]
        rw [← e.sum_comp, Fin.sum_univ_add] at hsumX
        simp_rw [hu_e_left, hu_e_right] at hsumX
        dsimp only [e, finCongr_apply, α, β, u₁, u₂] at hsumX ⊢
        simpa [Finset.sum_add_distrib] using hsumX
      intro i
      rcases lt_or_ge (i : ℕ) N_k with hi | hi
      · have hci : c ((Fin.castAdd N_k ⟨i, hi⟩).cast (two_mul N_k).symm) = 0 :=
          huniq.1 ⟨i, hi⟩
        have hidx : ((Fin.castAdd N_k ⟨i, hi⟩).cast (two_mul N_k).symm) = i :=
          Fin.ext rfl
        rwa [hidx] at hci
      · have hci : c ((Fin.natAdd N_k ⟨i - N_k, by omega⟩).cast (two_mul N_k).symm) = 0 :=
          huniq.2 ⟨i - N_k, by omega⟩
        have hidx : ((Fin.natAdd N_k ⟨i - N_k, by omega⟩).cast (two_mul N_k).symm) = i :=
          Fin.ext (by simp; omega)
        rwa [hidx] at hci
    · intro hc X _
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hc i]

/-! ### Complex Point-Source Basis Functions and Branch-Cut Regularity -/

/-- Simple pole point-source basis function `z ↦ (z - z₀)⁻¹` in `ℂ`. -/
noncomputable def simplePoleBasis (z₀ z : ℂ) : ℂ := (z - z₀)⁻¹

@[simp]
theorem simplePoleBasis_apply (z₀ z : ℂ) : simplePoleBasis z₀ z = (z - z₀)⁻¹ :=
  rfl

/-- Complex logarithmic point-source basis function `z ↦ Complex.log (z / (z - z₀))` in `ℂ`. -/
noncomputable def complexLogBasis (z₀ z : ℂ) : ℂ := Complex.log (z / (z - z₀))

@[simp]
theorem complexLogBasis_apply (z₀ z : ℂ) :
    complexLogBasis z₀ z = Complex.log (z / (z - z₀)) :=
  rfl

/-- Higher-order pole point-source basis function `z ↦ ((z - z₀) ^ m)⁻¹` of order `m` in `ℂ`. -/
noncomputable def higherPoleBasis (m : ℕ) (z₀ z : ℂ) : ℂ := ((z - z₀) ^ m)⁻¹

@[simp]
theorem higherPoleBasis_apply (m : ℕ) (z₀ z : ℂ) :
    higherPoleBasis m z₀ z = ((z - z₀) ^ m)⁻¹ :=
  rfl

/-- If `‖z₀‖ < ‖z‖`, then `0 < ‖z‖`. -/
theorem norm_pos_of_norm_lt {z₀ z : ℂ} (h : ‖z₀‖ < ‖z‖) : 0 < ‖z‖ :=
  (norm_nonneg z₀).trans_lt h

/-- If `‖z₀‖ < ‖z‖`, then `0 < ‖z - z₀‖`. -/
theorem norm_sub_pos_of_norm_lt {z₀ z : ℂ} (h : ‖z₀‖ < ‖z‖) : 0 < ‖z - z₀‖ :=
  lt_of_lt_of_le (sub_pos.mpr h) (norm_sub_norm_le z z₀)

/-- If `‖z₀‖ < ‖z‖`, then `(z / (z - z₀)).re > 0`, so `z / (z - z₀)` lies in the right
half-plane (away from the principal logarithm branch cut). -/
theorem re_div_sub_pos {z₀ z : ℂ} (h : ‖z₀‖ < ‖z‖) : 0 < (z / (z - z₀)).re := by
  have hsub_ne : z - z₀ ≠ 0 := norm_pos_iff.mp (norm_sub_pos_of_norm_lt h)
  have hnsq_pos : 0 < Complex.normSq (z - z₀) := Complex.normSq_pos.mpr hsub_ne
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ hnsq_pos
  have hcs : (z * starRingEnd ℂ z₀).re < ‖z‖ ^ 2 := by
    calc (z * starRingEnd ℂ z₀).re
        ≤ ‖z * starRingEnd ℂ z₀‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖z₀‖ := by rw [norm_mul, Complex.norm_conj]
      _ < ‖z‖ * ‖z‖ := mul_lt_mul_of_pos_left h (norm_pos_of_norm_lt h)
      _ = ‖z‖ ^ 2 := (sq ‖z‖).symm
  have hnum : z.re * (z - z₀).re + z.im * (z - z₀).im =
      ‖z‖ ^ 2 - (z * starRingEnd ℂ z₀).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  linarith

/-- For `‖z₀‖ < ‖z‖` and `z ≠ 0`, `complexLogBasis z₀ z = - Complex.log (1 - z₀ / z)`. -/
theorem complexLogBasis_eq_neg_log_one_sub {z₀ z : ℂ} (h : ‖z₀‖ < ‖z‖) (hz : z ≠ 0) :
    complexLogBasis z₀ z = - Complex.log (1 - z₀ / z) := by
  have hsub_ne : z - z₀ ≠ 0 := norm_pos_iff.mp (norm_sub_pos_of_norm_lt h)
  have hnorm_div : ‖z₀ / z‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_of_norm_lt h)).mpr h
  have harg : (1 - z₀ / z).arg ≠ Real.pi :=
    Complex.slitPlane_arg_ne_pi
      (sub_eq_add_neg 1 (z₀ / z) ▸ Complex.mem_slitPlane_of_norm_lt_one (by simpa using hnorm_div))
  have hinv : z / (z - z₀) = (1 - z₀ / z)⁻¹ := by
    field_simp [hz, hsub_ne]
  rw [complexLogBasis_apply, hinv, Complex.log_inv _ harg]

/-- For `‖z₀‖ < ‖z‖`, the real part of `complexLogBasis z₀ z` equals
`Real.log (‖z‖ / ‖z - z₀‖)`, with both `0 < ‖z‖` and `0 < ‖z - z₀‖`. -/
theorem re_complexLogBasis {z₀ z : ℂ} (h : ‖z₀‖ < ‖z‖) :
    (complexLogBasis z₀ z).re = Real.log (‖z‖ / ‖z - z₀‖) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_of_norm_lt h
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  rw [complexLogBasis_eq_neg_log_one_sub h hz_ne, Complex.neg_re, Complex.log_re]
  have hsub_div : (1 : ℂ) - z₀ / z = (z - z₀) / z := by rw [sub_div, div_self hz_ne]
  rw [hsub_div, norm_div, ← Real.log_inv, inv_div]

/-- For `‖z₀‖ < ‖z‖`, the imaginary part of `complexLogBasis z₀ z` satisfies
`|(complexLogBasis z₀ z).im| < Real.pi / 2`. -/
theorem abs_im_complexLogBasis_lt_pi_div_two {z₀ z : ℂ} (h : ‖z₀‖ < ‖z‖) :
    |(complexLogBasis z₀ z).im| < Real.pi / 2 := by
  rw [complexLogBasis_apply, Complex.log_im, Complex.abs_arg_lt_pi_div_two_iff]
  exact Or.inl (re_div_sub_pos h)

/-- For `‖z₀‖ < 1`, `complexLogBasis z₀` is complex-analytic on a neighborhood of
`exteriorUnitDiskC`. -/
theorem analyticOnNhd_complexLogBasis {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    AnalyticOnNhd ℂ (complexLogBasis z₀) exteriorUnitDiskC := by
  intro z hz
  have hlt : ‖z₀‖ < ‖z‖ := hz₀.trans_le hz
  have hsub_ne : z - z₀ ≠ 0 := norm_pos_iff.mp (norm_sub_pos_of_norm_lt hlt)
  have hslit : z / (z - z₀) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (re_div_sub_pos hlt))
  have hdiv : AnalyticAt ℂ (fun w ↦ w / (w - z₀)) z :=
    AnalyticAt.div analyticAt_id (analyticAt_id.sub analyticAt_const) hsub_ne
  exact (analyticAt_clog hslit).comp (f := fun w ↦ w / (w - z₀)) hdiv

/-- Power series expansion of `complexLogBasis z₀ z` for `‖z₀‖ < 1` and `1 ≤ ‖z‖`:
`∑' n, (z₀ ^ (n + 1) / (n + 1)) * z⁻¹ ^ (n + 1) = complexLogBasis z₀ z`. -/
theorem complexLogBasis_hasSum {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : 1 ≤ ‖z‖) :
    HasSum (fun n : ℕ ↦ (z₀ ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) * z⁻¹ ^ (n + 1))
      (complexLogBasis z₀ z) := by
  have hlt : ‖z₀‖ < ‖z‖ := hz₀.trans_le hz
  have hz_pos : 0 < ‖z‖ := norm_pos_of_norm_lt hlt
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hnorm : ‖z₀ / z‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one hz_pos).mpr hlt
  rw [complexLogBasis_eq_neg_log_one_sub hlt hz_ne]
  refine (Complex.hasSum_taylorSeries_neg_log' hnorm).congr_fun fun n ↦ ?_
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hz_ne, hne]
  rw [div_pow, one_pow]
  push_cast
  ring

/-- For `‖z₀‖ < 1` and any `m : ℕ`, `higherPoleBasis m z₀` is complex-analytic on a neighborhood of
`exteriorUnitDiskC`. -/
theorem analyticOnNhd_higherPoleBasis (m : ℕ) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    AnalyticOnNhd ℂ (higherPoleBasis m z₀) exteriorUnitDiskC := by
  intro z hz
  have hlt : ‖z₀‖ < ‖z‖ := hz₀.trans_le hz
  have hsub_ne : z - z₀ ≠ 0 := norm_pos_iff.mp (norm_sub_pos_of_norm_lt hlt)
  exact ((analyticAt_id.sub analyticAt_const).pow m).inv (pow_ne_zero m hsub_ne)

/-! ### Uniqueness Theorems for Poles and Complex Logarithms -/

private lemma hasFPowerSeriesAt_ofScalars_of_hasSum
    {g : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0} (hr : 0 < r) {C : ℝ}
    (hbound : ∀ n : ℕ, ‖c n‖ * (r : ℝ) ^ n ≤ C)
    (hsum : ∀ w : ℂ, ‖w‖ < r → HasSum (fun n : ℕ ↦ c n * w ^ n) (g w)) :
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  refine ⟨r, ⟨?_, ENNReal.coe_pos.mpr hr, fun {w} hw ↦ ?_⟩⟩
  · refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_bound C fun n ↦ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hbound n
  · rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr)] at hw
    simp_rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hsum w hw

/-- Linear independence of higher-order poles of fixed positive order `m` on the exterior of the
unit disk when the interior pole locations `z₀ : Fin N_k → ℂ` satisfy `0 < ‖z₀ k‖ < 1` and are
pairwise distinct. -/
theorem higherPoleExpansion_eq_zero_iff {N_k m : ℕ} (hm : 0 < m) {z₀ : Fin N_k → ℂ}
    (hz₀_pos : ∀ k, 0 < ‖z₀ k‖) (hz₀_lt : ∀ k, ‖z₀ k‖ < 1)
    (hz₀_inj : Function.Injective z₀) (ν : Fin N_k → ℂ) :
    (∀ z : ℂ, 1 ≤ ‖z‖ → ∑ k, ν k * higherPoleBasis m (z₀ k) z = 0) ↔ (∀ k, ν k = 0) := by
  refine ⟨fun hsum ↦ ?_, fun hν z _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hν k]⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let g : ℂ → ℂ := fun w ↦ ∑ k : Fin N_k, ν k * (w ^ (a + 1) / (1 - z₀ k * w) ^ (a + 1))
  let c : ℕ → ℂ := fun n ↦
    if n < a + 1 then 0
    else ∑ k : Fin N_k, ν k * (((n - (a + 1) + a).choose a : ℂ) * z₀ k ^ (n - (a + 1)))
  have hc_eq : ∀ n : ℕ, c (n + (a + 1)) =
      ∑ k : Fin N_k, ν k * (((n + a).choose a : ℂ) * z₀ k ^ n) := fun n ↦ by
    dsimp only [c]
    split_ifs with hlt
    · omega
    · simp
  have hp : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    refine hasFPowerSeriesAt_ofScalars_of_hasSum (r := 1 / 2) (by norm_num)
      (C := ∑ k : Fin N_k, ‖ν k‖) ?_ ?_
    · intro n
      by_cases hn : n < a + 1
      · simp only [c, hn, ↓reduceIte, norm_zero, zero_mul]
        exact Finset.sum_nonneg fun k _ ↦ norm_nonneg _
      · obtain ⟨d, rfl⟩ : ∃ d, n = d + (a + 1) := ⟨n - (a + 1), by omega⟩
        rw [hc_eq]
        have h1 : ‖∑ k : Fin N_k, ν k * (((d + a).choose a : ℂ) * z₀ k ^ d)‖ ≤
            ∑ k : Fin N_k, ‖ν k‖ * ((d + a).choose a : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, ← mul_assoc]
          exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg (ν k)) (Nat.cast_nonneg _))
            (pow_le_one₀ (norm_nonneg (z₀ k)) (hz₀_lt k).le)
        have h2 : ((d + a).choose a : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) ^ (d + (a + 1)) ≤ 1 := by
          have hch : ((d + a).choose a : ℝ) ≤ (2 : ℝ) ^ (d + a) := by
            exact_mod_cast Nat.choose_le_two_pow (d + a) a
          have hpow : (2 : ℝ) ^ (d + a) * ((1 / 2 : ℝ≥0) : ℝ) ^ (d + (a + 1)) = 1 / 2 := by
            push_cast
            rw [← add_assoc, pow_succ, ← mul_assoc, ← mul_pow]
            norm_num
          have hnonneg : (0 : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) ^ (d + (a + 1)) :=
            pow_nonneg (NNReal.coe_nonneg _) _
          linarith [mul_le_mul_of_nonneg_right hch hnonneg]
        calc ‖∑ k : Fin N_k, ν k * (((d + a).choose a : ℂ) * z₀ k ^ d)‖ *
              ((1 / 2 : ℝ≥0) : ℝ) ^ (d + (a + 1))
            ≤ (∑ k : Fin N_k, ‖ν k‖ * ((d + a).choose a : ℝ)) *
                ((1 / 2 : ℝ≥0) : ℝ) ^ (d + (a + 1)) :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg (NNReal.coe_nonneg _) _)
          _ = (∑ k : Fin N_k, ‖ν k‖) *
                (((d + a).choose a : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) ^ (d + (a + 1))) := by
              simp only [mul_assoc, ← Finset.sum_mul]
          _ ≤ (∑ k : Fin N_k, ‖ν k‖) * 1 :=
              mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
          _ = ∑ k : Fin N_k, ‖ν k‖ := mul_one _
    · intro w hw
      have hw1 : ‖w‖ < 1 := hw.trans (by norm_num)
      have hterm : ∀ k : Fin N_k, HasSum
          (fun n : ℕ ↦ (ν k * (((n + a).choose a : ℂ) * z₀ k ^ n)) * w ^ (n + (a + 1)))
          (ν k * (w ^ (a + 1) / (1 - z₀ k * w) ^ (a + 1))) := by
        intro k
        have hzw : ‖z₀ k * w‖ < 1 := by
          calc ‖z₀ k * w‖ = ‖z₀ k‖ * ‖w‖ := norm_mul _ _
            _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hz₀_lt k).le (norm_nonneg _)
            _ < 1 := by linarith
        have hs := (hasSum_choose_mul_geometric_of_norm_lt_one a hzw).mul_left (ν k * w ^ (a + 1))
        have hlim : ν k * w ^ (a + 1) * (1 / (1 - z₀ k * w) ^ (a + 1)) =
            ν k * (w ^ (a + 1) / (1 - z₀ k * w) ^ (a + 1)) := by ring
        rw [hlim] at hs
        refine hs.congr_fun fun n ↦ ?_
        rw [mul_pow, pow_add]
        ring
      have hsum_add : HasSum (fun n : ℕ ↦ c (n + (a + 1)) * w ^ (n + (a + 1))) (g w) := by
        simp_rw [hc_eq, Finset.sum_mul]
        exact hasSum_sum fun k _ ↦ hterm k
      rw [← hasSum_nat_add_iff' (a + 1)]
      have hzero : ∑ m ∈ Finset.range (a + 1), c m * w ^ m = 0 :=
        Finset.sum_eq_zero fun m hm' ↦ by
          have hlt : m < a + 1 := Finset.mem_range.mp hm'
          dsimp only [c]
          split_ifs
          simp
      simpa [hzero] using hsum_add
  have hg0 : g =ᶠ[𝓝 0] 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      fun w hw ↦ ?_
    rw [mem_ball_zero_iff] at hw
    have hw1 : ‖w‖ < 1 := hw.trans (by norm_num)
    by_cases hwz : w = 0
    · simp [g, hwz]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hwz
      have hz_ge : 1 ≤ ‖w⁻¹‖ := by
        rw [norm_inv]
        exact (one_le_inv₀ hw_pos).mpr hw1.le
      have hrew : ∀ k : Fin N_k,
          w ^ (a + 1) / (1 - z₀ k * w) ^ (a + 1) = higherPoleBasis (a + 1) (z₀ k) w⁻¹ := by
        intro k
        have hzw_ne : (1 : ℂ) - z₀ k * w ≠ 0 := by
          intro h
          have h1 : ‖z₀ k * w‖ = 1 := by
            rw [sub_eq_zero] at h
            rw [← h, norm_one]
          have h2 : ‖z₀ k * w‖ < 1 := by
            calc ‖z₀ k * w‖ = ‖z₀ k‖ * ‖w‖ := norm_mul _ _
              _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hz₀_lt k).le (norm_nonneg _)
              _ = ‖w‖ := one_mul _
              _ < 1 := hw1
          linarith
        rw [higherPoleBasis_apply, ← div_pow, ← inv_pow]
        congr 1
        field_simp [hwz, hzw_ne]
      simp_rw [g, hrew]
      exact hsum w⁻¹ hz_ge
  have hc0 : c = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp (hp.eq_zero_of_eventually hg0)
  have hv0 : (fun k ↦ ν k * z₀ k) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz₀_inj fun i ↦ ?_
    have hci := congr_fun hc0 ((i : ℕ) + 1 + (a + 1))
    simp only [Pi.zero_apply] at hci
    rw [hc_eq] at hci
    have hch_ne : (((((i : ℕ) + 1 + a).choose a : ℕ) : ℂ)) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left a ((i : ℕ) + 1))).ne'
    have hfac : ∑ k : Fin N_k, ν k * (((((i : ℕ) + 1 + a).choose a : ℕ) : ℂ) *
        z₀ k ^ ((i : ℕ) + 1)) =
        (((((i : ℕ) + 1 + a).choose a : ℕ) : ℂ)) *
          ∑ k : Fin N_k, (ν k * z₀ k) * z₀ k ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hfac, mul_eq_zero] at hci
    exact hci.resolve_left hch_ne
  intro k
  have hk := congr_fun hv0 k
  rw [Pi.zero_apply, mul_eq_zero] at hk
  exact hk.resolve_right (norm_pos_iff.mp (hz₀_pos k))

/-- Any finite family of higher-order poles of fixed positive order `m` at pairwise distinct
interior points `0 < ‖z₀ k‖ < 1` produces a unique complex expansion on `exteriorUnitDiskC`. -/
theorem isUniqueComplexExpansion_higherPole {N_k m : ℕ} (hm : 0 < m) {z₀ : Fin N_k → ℂ}
    (hz₀_pos : ∀ k, 0 < ‖z₀ k‖) (hz₀_lt : ∀ k, ‖z₀ k‖ < 1)
    (hz₀_inj : Function.Injective z₀) :
    IsUniqueComplexExpansion (fun k ↦ higherPoleBasis m (z₀ k)) := by
  refine ⟨fun k ↦ analyticOnNhd_higherPoleBasis m (hz₀_lt k), fun k ↦ ?_, fun k ↦ ?_,
    higherPoleExpansion_eq_zero_iff hm hz₀_pos hz₀_lt hz₀_inj⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨((1 - ‖z₀ k‖) ^ m)⁻¹, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [higherPoleBasis_apply, norm_inv, norm_pow]
    have hsub_ge : 1 - ‖z₀ k‖ ≤ ‖z - z₀ k‖ :=
      (sub_le_sub_right hz ‖z₀ k‖).trans (norm_sub_norm_le z (z₀ k))
    have hpos : 0 < 1 - ‖z₀ k‖ := sub_pos.mpr (hz₀_lt k)
    exact inv_anti₀ (pow_pos hpos m) (pow_le_pow_left₀ hpos.le hsub_ge m)
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp_rw [higherPoleBasis_apply, norm_inv, norm_pow]
    refine Filter.Tendsto.inv_tendsto_atTop ((tendsto_pow_atTop hm.ne').comp ?_)
    have hsub : Filter.Tendsto (fun z : ℂ ↦ ‖z‖ - ‖z₀ k‖) (Filter.cocompact ℂ) Filter.atTop :=
      tendsto_norm_cocompact_atTop.atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono (fun z ↦ norm_sub_norm_le z (z₀ k)) hsub

/-- Linear independence of simple poles on the exterior of the unit disk when the interior pole
locations `z₀ : Fin N_k → ℂ` satisfy `0 < ‖z₀ k‖ < 1` and are pairwise distinct. -/
theorem simplePoleExpansion_eq_zero_iff {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_pos : ∀ k, 0 < ‖z₀ k‖) (hz₀_lt : ∀ k, ‖z₀ k‖ < 1)
    (hz₀_inj : Function.Injective z₀) (μ : Fin N_k → ℂ) :
    (∀ z : ℂ, 1 ≤ ‖z‖ → ∑ k, μ k * simplePoleBasis (z₀ k) z = 0) ↔ (∀ k, μ k = 0) := by
  simpa [simplePoleBasis, higherPoleBasis] using
    higherPoleExpansion_eq_zero_iff (m := 1) Nat.zero_lt_one hz₀_pos hz₀_lt hz₀_inj μ

/-- Any finite family of simple poles at pairwise distinct interior points `0 < ‖z₀ k‖ < 1`
produces a unique complex expansion on `exteriorUnitDiskC`. -/
theorem isUniqueComplexExpansion_simplePole {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_pos : ∀ k, 0 < ‖z₀ k‖) (hz₀_lt : ∀ k, ‖z₀ k‖ < 1)
    (hz₀_inj : Function.Injective z₀) :
    IsUniqueComplexExpansion (fun k ↦ simplePoleBasis (z₀ k)) := by
  have h : (fun k ↦ simplePoleBasis (z₀ k)) = (fun k ↦ higherPoleBasis 1 (z₀ k)) := by
    ext k z
    simp
  rw [h]
  exact isUniqueComplexExpansion_higherPole Nat.zero_lt_one hz₀_pos hz₀_lt hz₀_inj

/-- Linear independence of complex logarithmic point-source basis functions on the exterior of
the unit disk when the interior source locations `z₀ : Fin N_k → ℂ` satisfy `0 < ‖z₀ k‖ < 1`
and are pairwise distinct. -/
theorem complexLogExpansion_eq_zero_iff {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_pos : ∀ k, 0 < ‖z₀ k‖) (hz₀_lt : ∀ k, ‖z₀ k‖ < 1)
    (hz₀_inj : Function.Injective z₀) (μ : Fin N_k → ℂ) :
    (∀ z : ℂ, 1 ≤ ‖z‖ → ∑ k, μ k * complexLogBasis (z₀ k) z = 0) ↔ (∀ k, μ k = 0) := by
  refine ⟨fun hsum ↦ ?_, fun hμ z _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hμ k]⟩
  let g : ℂ → ℂ := fun w ↦ ∑ k : Fin N_k, μ k * (- Complex.log (1 - z₀ k * w))
  let c : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => ∑ k : Fin N_k, μ k * (z₀ k ^ (m + 1) / ((m + 1 : ℕ) : ℂ))
  have hp : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    refine hasFPowerSeriesAt_ofScalars_of_hasSum (r := 1 / 2) (by norm_num)
      (C := ∑ k : Fin N_k, ‖μ k‖) ?_ ?_
    · intro n
      cases n with
      | zero =>
        simp only [c, norm_zero, zero_mul]
        exact Finset.sum_nonneg fun k _ ↦ norm_nonneg _
      | succ m =>
        have h1 : ‖c (m + 1)‖ ≤ ∑ k : Fin N_k, ‖μ k‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
          have hpow : ‖z₀ k‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (hz₀_lt k).le
          have hden : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          have hdiv : ‖z₀ k‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (hpow.trans hden) (by positivity)
          exact mul_le_of_le_one_right (norm_nonneg _) hdiv
        have h2 : ((1 / 2 : ℝ≥0) : ℝ) ^ (m + 1) ≤ 1 :=
          pow_le_one₀ (by positivity) (by norm_num)
        calc ‖c (m + 1)‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ (m + 1)
            ≤ (∑ k : Fin N_k, ‖μ k‖) * 1 :=
              mul_le_mul h1 h2 (by positivity) (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
          _ = ∑ k : Fin N_k, ‖μ k‖ := mul_one _
    · intro w hw
      have hw1 : ‖w‖ < 1 := hw.trans (by norm_num)
      have hterm : ∀ k : Fin N_k, HasSum
          (fun m : ℕ ↦ (μ k * (z₀ k ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) * w ^ (m + 1))
          (μ k * (- Complex.log (1 - z₀ k * w))) := by
        intro k
        have hzw : ‖z₀ k * w‖ < 1 := by
          calc ‖z₀ k * w‖ = ‖z₀ k‖ * ‖w‖ := norm_mul _ _
            _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hz₀_lt k).le (norm_nonneg _)
            _ < 1 := by linarith
        refine ((Complex.hasSum_taylorSeries_neg_log' hzw).mul_left (μ k)).congr_fun fun m ↦ ?_
        simp only [div_eq_mul_inv, mul_pow]
        push_cast
        ring
      have hsum_add : HasSum (fun m : ℕ ↦ c (m + 1) * w ^ (m + 1)) (g w) := by
        simp_rw [c, Finset.sum_mul]
        exact hasSum_sum fun k _ ↦ hterm k
      rw [← hasSum_nat_add_iff' 1]
      simpa [c] using hsum_add
  have hg0 : g =ᶠ[𝓝 0] 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      fun w hw ↦ ?_
    rw [mem_ball_zero_iff] at hw
    by_cases hwz : w = 0
    · simp [g, hwz]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hwz
      have hw_lt : ‖w‖ < 1 := hw.trans (by norm_num)
      have hz_ge : 1 ≤ ‖w⁻¹‖ := by
        rw [norm_inv]
        exact (one_le_inv₀ hw_pos).mpr hw_lt.le
      have hrew : ∀ k : Fin N_k,
          - Complex.log (1 - z₀ k * w) = complexLogBasis (z₀ k) w⁻¹ := by
        intro k
        have hlt : ‖z₀ k‖ < ‖w⁻¹‖ := (hz₀_lt k).trans_le hz_ge
        have hdiv : z₀ k / w⁻¹ = z₀ k * w := by field_simp [hwz]
        rw [complexLogBasis_eq_neg_log_one_sub hlt (inv_ne_zero hwz), hdiv]
      simp_rw [g, hrew]
      exact hsum w⁻¹ hz_ge
  have hc0 : c = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp (hp.eq_zero_of_eventually hg0)
  have hμz0 : (fun k ↦ μ k * z₀ k) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz₀_inj fun i ↦ ?_
    have hci := congr_fun hc0 ((i : ℕ) + 1)
    simp only [c, Pi.zero_apply] at hci
    have hden_ne : (((i : ℕ) + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have hfac : ∑ k : Fin N_k, μ k * (z₀ k ^ ((i : ℕ) + 1) / (((i : ℕ) + 1 : ℕ) : ℂ)) =
        (∑ k : Fin N_k, (μ k * z₀ k) * z₀ k ^ (i : ℕ)) / (((i : ℕ) + 1 : ℕ) : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hfac, div_eq_zero_iff] at hci
    exact hci.resolve_right hden_ne
  intro k
  have hk := congr_fun hμz0 k
  rw [Pi.zero_apply, mul_eq_zero] at hk
  exact hk.resolve_right (norm_pos_iff.mp (hz₀_pos k))

/-- Any finite family of complex logarithmic point-source basis functions at pairwise distinct
interior points `0 < ‖z₀ k‖ < 1` produces a unique complex expansion on `exteriorUnitDiskC`. -/
theorem isUniqueComplexExpansion_complexLog {N_k : ℕ} {z₀ : Fin N_k → ℂ}
    (hz₀_pos : ∀ k, 0 < ‖z₀ k‖) (hz₀_lt : ∀ k, ‖z₀ k‖ < 1)
    (hz₀_inj : Function.Injective z₀) :
    IsUniqueComplexExpansion (fun k ↦ complexLogBasis (z₀ k)) := by
  refine ⟨fun k ↦ analyticOnNhd_complexLogBasis (hz₀_lt k), fun k ↦ ?_, fun k ↦ ?_,
    complexLogExpansion_eq_zero_iff hz₀_pos hz₀_lt hz₀_inj⟩
  · refine isBounded_iff_forall_norm_le.mpr
      ⟨max (Real.log 2) (Real.log (1 - ‖z₀ k‖)⁻¹) + Real.pi / 2, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    have hlt : ‖z₀ k‖ < ‖z‖ := (hz₀_lt k).trans_le hz
    have hz_pos : 0 < ‖z‖ := norm_pos_of_norm_lt hlt
    have hsub_pos : 0 < ‖z - z₀ k‖ := norm_sub_pos_of_norm_lt hlt
    have h1 : 0 < 1 - ‖z₀ k‖ := sub_pos.mpr (hz₀_lt k)
    have hlow : (1 : ℝ) / 2 ≤ ‖z‖ / ‖z - z₀ k‖ := by
      have htri : ‖z - z₀ k‖ ≤ 2 * ‖z‖ := by
        have hltz : ‖z₀ k‖ ≤ ‖z‖ := hlt.le
        calc ‖z - z₀ k‖ ≤ ‖z‖ + ‖z₀ k‖ := norm_sub_le z (z₀ k)
          _ ≤ ‖z‖ + ‖z‖ := add_le_add_right hltz ‖z‖
          _ = 2 * ‖z‖ := (two_mul ‖z‖).symm
      rw [div_le_div_iff₀ (by norm_num) hsub_pos]
      linarith
    have hhigh : ‖z‖ / ‖z - z₀ k‖ ≤ (1 - ‖z₀ k‖)⁻¹ := by
      have hsub_ge : (1 - ‖z₀ k‖) * ‖z‖ ≤ ‖z - z₀ k‖ := by
        have hmul : ‖z₀ k‖ ≤ ‖z₀ k‖ * ‖z‖ := le_mul_of_one_le_right (norm_nonneg _) hz
        have hdiff : (1 - ‖z₀ k‖) * ‖z‖ ≤ ‖z‖ - ‖z₀ k‖ := by linarith
        exact hdiff.trans (norm_sub_norm_le z (z₀ k))
      rw [div_le_iff₀ hsub_pos]
      calc ‖z‖ = (1 - ‖z₀ k‖)⁻¹ * ((1 - ‖z₀ k‖) * ‖z‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ h1.ne', one_mul]
        _ ≤ (1 - ‖z₀ k‖)⁻¹ * ‖z - z₀ k‖ :=
            mul_le_mul_of_nonneg_left hsub_ge (by positivity)
    have hre_abs : |(complexLogBasis (z₀ k) z).re| ≤
        max (Real.log 2) (Real.log (1 - ‖z₀ k‖)⁻¹) := by
      rw [re_complexLogBasis hlt, abs_le]
      refine ⟨?_, ?_⟩
      · have hlog_low : - Real.log 2 ≤ Real.log (‖z‖ / ‖z - z₀ k‖) := by
          rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
          exact Real.log_le_log (by norm_num) hlow
        linarith [le_max_left (Real.log 2) (Real.log (1 - ‖z₀ k‖)⁻¹)]
      · have hlog_high : Real.log (‖z‖ / ‖z - z₀ k‖) ≤ Real.log (1 - ‖z₀ k‖)⁻¹ :=
          Real.log_le_log (div_pos hz_pos hsub_pos) hhigh
        exact hlog_high.trans (le_max_right _ _)
    have him_abs : |(complexLogBasis (z₀ k) z).im| ≤ Real.pi / 2 :=
      (abs_im_complexLogBasis_lt_pi_div_two hlt).le
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre_abs him_abs)
  · have hgt : ∀ᶠ z : ℂ in Filter.cocompact ℂ, 1 < ‖z‖ :=
      tendsto_norm_cocompact_atTop.eventually_gt_atTop 1
    have hev : (fun z ↦ complexLogBasis (z₀ k) z) =ᶠ[Filter.cocompact ℂ]
        (fun z ↦ - Complex.log (1 - z₀ k / z)) := by
      filter_upwards [hgt] with z hz
      have hlt : ‖z₀ k‖ < ‖z‖ := (hz₀_lt k).trans hz
      exact complexLogBasis_eq_neg_log_one_sub hlt (norm_pos_iff.mp (norm_pos_of_norm_lt hlt))
    refine Filter.Tendsto.congr' hev.symm ?_
    have hdiv : Filter.Tendsto (fun z : ℂ ↦ z₀ k / z) (Filter.cocompact ℂ) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simp_rw [norm_div]
      exact tendsto_const_nhds.div_atTop tendsto_norm_cocompact_atTop
    have hsub1 : Filter.Tendsto (fun z : ℂ ↦ (1 : ℂ) - z₀ k / z) (Filter.cocompact ℂ) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    have hclog : Filter.Tendsto (fun z : ℂ ↦ - Complex.log (1 - z₀ k / z))
        (Filter.cocompact ℂ) (𝓝 (- Complex.log 1)) :=
      (analyticAt_clog (by simp)).continuousAt.tendsto.neg.comp hsub1
    simpa using hclog

end Papers.arxiv_0804_4436
