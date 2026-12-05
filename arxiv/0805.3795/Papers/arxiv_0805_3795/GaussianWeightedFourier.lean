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
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Gaussian-Weighted `L²` Norm and Unitary Angular-Frequency Fourier Transform

This module develops the Gaussian-weighted `L²(ℝ, ℂ)` measure and seminorm `‖f‖_{2,G}`, the
unitary angular-frequency Fourier transform `(2π)⁻¹/² ∫ f(x) exp (-i s x) dx` on `L²(ℝ, ℂ)`, and
its Gaussian evaluation, translation-modulation, and Gaussian-convolution identities from Section 4
of Craig Calcaterra and Axel Boldt, *Approximating with Gaussians* (`arXiv:0805.3795v1`).

## Main declarations

* `MeasureTheory.gaussianWeightMeasure`: the Gaussian-weighted Borel measure `exp (-x ^ 2) dx`
  on `ℝ`, with total mass `√π` (`MeasureTheory.gaussianWeightMeasure_univ`,
  `MeasureTheory.gaussianWeightMeasure_real_univ`).
* `MeasureTheory.gaussianWeightedNorm`, `MeasureTheory.gaussianWeightedNorm_eq_lp_norm`:
  `‖f‖_{2,G} = √(∫ x : ℝ, ‖f x‖ ^ 2 * exp (-x ^ 2))` and its agreement with the canonical norm on
  `Lp ℂ 2 gaussianWeightMeasure`.
* `MeasureTheory.paperFourierDilateLp`, `MeasureTheory.paperFourierTransformLp`: the unitary
  `L²(ℝ, ℂ)` Fourier transform matching the angular-frequency normalization
  `(2π)⁻¹/² ∫ f(x) exp (-i s x) dx`, with `L¹ ∩ L²` integral representations
  `MeasureTheory.coeFn_paperFourierTransformLp_of_integrable` and
  `MeasureTheory.coeFn_paperFourierTransformLp_symm_of_integrable`.
* `MeasureTheory.paperFourierTransformLp_gaussian`,
  `MeasureTheory.coeFn_paperFourierTransformLp_translate_sub`,
  `MeasureTheory.coeFn_paperFourierTransformLp_translate_add`,
  `MeasureTheory.coeFn_paperFourierTransformLp_complexGaussianTranslateLp`: Gaussian evaluation and
  shift-modulation identities.
* `MeasureTheory.gaussianConvFun`, `MeasureTheory.gaussianConvLp`,
  `MeasureTheory.coeFn_gaussianConvLp`, `MeasureTheory.norm_gaussianConvLp_le`,
  `MeasureTheory.norm_sq_gaussianConvLp_le`,
  `MeasureTheory.coeFn_paperFourierTransformLp_gaussianConvLp`: normalized Gaussian convolution
  `f₂(x) = (2π)⁻¹/² ∫ g(x - y) exp (-y ^ 2) dy` on `L²(ℝ, ℂ)`, its `(1 / √2)` operator norm bound,
  and its Fourier multiplier identity `(1 / √2) exp (-s ^ 2 / 4) 𝓕_paper[g](s)`.
* `MeasureTheory.eq_zero_of_memLp_gaussianConvLp_mul_exp_half_sq_Icc`,
  `MeasureTheory.eq_zero_of_integrable_gaussianConvLp_mul_exp_half_sq_Icc`,
  `MeasureTheory.not_integrable_gaussianConvLp_indicator_zero_one`: analytic-continuation
  impossibility for compactly supported targets when `f₂(x) exp (x² / 2)` is in `L²(ℝ)` or
  `L¹(ℝ)`, with a concrete nonzero witness on `χ_{[0, 1]}`.

## Source correspondence

* Section 4 (lines 1146–1254):
  - Gaussian-weighted `L²` norm (lines 1146–1156): `MeasureTheory.gaussianWeightMeasure`,
    `MeasureTheory.gaussianWeightedNorm`, `MeasureTheory.gaussianWeightedNorm_eq_lp_norm`.
  - Angular-frequency Fourier transform and properties (lines 1175–1195):
    `MeasureTheory.paperFourierTransformLp`, `MeasureTheory.paperFourierTransformLp_gaussian`,
    `MeasureTheory.coeFn_paperFourierTransformLp_translate_sub`,
    `MeasureTheory.coeFn_paperFourierTransformLp_translate_add`.
  - Gaussian convolution `L²` membership, norm bound, and Fourier product (lines 1197–1254):
    `MeasureTheory.gaussianConvFun`, `MeasureTheory.memLp_two_gaussianConvFun`,
    `MeasureTheory.gaussianConvLp`, `MeasureTheory.norm_gaussianConvLp_le`,
    `MeasureTheory.norm_sq_gaussianConvLp_le`,
    `MeasureTheory.coeFn_paperFourierTransformLp_gaussianConvLp`.

## Formalization notes

* Section 4, proof of Theorem 6 (line 1190 of `arXiv:0805.3795v1`): the displayed shift rule writes
  `𝓕[f(x + r)] = e^{-irs} 𝓕[f(x)]`, whereas under `𝓕[f](s) = (2π)⁻¹/² ∫ f(x) e^{-isx} dx` one has
  `𝓕[f(x + r)](s) = e^{+irs} 𝓕[f](s)` and `𝓕[f(x - r)](s) = e^{-irs} 𝓕[f](s)`. The subsequent
  application at lines 1238–1253 to `e^{-(x - nt)²}` uses `e^{-ints}`. Documented by
  `MeasureTheory.not_ae_eq_paperFourierTransformLp_translate_add_neg` and proved cleanly in
  `MeasureTheory.coeFn_paperFourierTransformLp_translate_sub` and
  `MeasureTheory.coeFn_paperFourierTransformLp_translate_add`.
* Section 4, proof of Theorem 6 (lines 1212–1222 of `arXiv:0805.3795v1`): the displayed
  Cauchy–Schwarz step writes
  `∫ |∫ (2π)⁻¹/² g(x - y) e^{-y²} dy|² dx ≤ (2π)⁻¹ ∫∫ |g(x - y)|² e^{-2y²} dy dx`, omitting a
  `√π` factor from `‖e^{-y²/2}‖₂²` and squaring `e^{-y²}` to `e^{-2y²}`. Documented for
  `g(x) = e^{-x²}` (`√π / 4 > 1 / 4`) by
  `MeasureTheory.not_norm_sq_gaussianConvFun_le_double_integral`, and replaced by
  `MeasureTheory.norm_gaussianConvLp_le` (`‖f₂‖₂ ≤ (1 / √2) ‖g‖₂`) and
  `MeasureTheory.norm_sq_gaussianConvLp_le` (`‖f₂‖₂² ≤ (1 / 2) ‖g‖₂²`).
-/

public section

open MeasureTheory Complex
open scoped ENNReal FourierTransform Real SchwartzMap Topology

namespace Papers.arxiv_0805_3795

namespace MeasureTheory

/-! ### 1. Gaussian-weighted measure and `‖f‖_{2,G}` norm -/

/-- The Gaussian-weighted measure `exp (-x ^ 2) dx` on `ℝ`. -/
noncomputable def gaussianWeightMeasure : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x ^ 2))

/-- Unfolded `withDensity` definition of `MeasureTheory.gaussianWeightMeasure`. -/
theorem gaussianWeightMeasure_def :
    gaussianWeightMeasure =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x ^ 2)) := by
  rfl

/-- Total mass of `gaussianWeightMeasure` on `ℝ`, equal to `ENNReal.ofReal √π`. -/
@[simp, grind =]
theorem gaussianWeightMeasure_univ :
    gaussianWeightMeasure Set.univ = ENNReal.ofReal (Real.sqrt Real.pi) := by
  rw [gaussianWeightMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (by simpa using integrable_exp_neg_mul_sq one_pos)
      (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos _).le)]
  simpa using congrArg ENNReal.ofReal (integral_gaussian 1)

/-- `gaussianWeightMeasure` is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureGaussianWeightMeasure : IsFiniteMeasure gaussianWeightMeasure where
  measure_univ_lt_top := by rw [gaussianWeightMeasure_univ]; exact ENNReal.ofReal_lt_top

/-- Real-valued total mass of `gaussianWeightMeasure` on `ℝ`, equal to `√π`. -/
@[simp, grind =]
theorem gaussianWeightMeasure_real_univ :
    gaussianWeightMeasure.real Set.univ = Real.sqrt Real.pi := by
  rw [measureReal_def, gaussianWeightMeasure_univ, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Lebesgue measure is absolutely continuous with respect to `gaussianWeightMeasure` since
`exp (-x ^ 2) > 0` everywhere. -/
theorem volume_absolutelyContinuous_gaussianWeightMeasure : volume ≪ gaussianWeightMeasure := by
  rw [gaussianWeightMeasure_def]
  exact absolutelyContinuous_withDensity_ofReal (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ Real.exp_pos _)

/-- `gaussianWeightMeasure` is absolutely continuous with respect to Lebesgue measure. -/
theorem gaussianWeightMeasure_absolutelyContinuous_volume : gaussianWeightMeasure ≪ volume := by
  rw [gaussianWeightMeasure_def]; exact withDensity_absolutelyContinuous _ _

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

/-- The Gaussian-weighted `L²` quantity `‖f‖_{2,G} = √(∫ x : ℝ, ‖f x‖ ^ 2 * exp (-x ^ 2))` for
complex-valued functions on `ℝ`. -/
noncomputable def gaussianWeightedNorm (f : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ x : ℝ, ‖f x‖ ^ 2 * Real.exp (-x ^ 2))

/-- Unfolded function-level definition of `MeasureTheory.gaussianWeightedNorm`. -/
theorem gaussianWeightedNorm_def :
    gaussianWeightedNorm = fun f : ℝ → ℂ ↦
      Real.sqrt (∫ x : ℝ, ‖f x‖ ^ 2 * Real.exp (-x ^ 2)) := by
  rfl

@[simp, grind =]
theorem gaussianWeightedNorm_apply (f : ℝ → ℂ) :
    gaussianWeightedNorm f = Real.sqrt (∫ x : ℝ, ‖f x‖ ^ 2 * Real.exp (-x ^ 2)) := by
  rfl

theorem gaussianWeightedNorm_nonneg (f : ℝ → ℂ) : 0 ≤ gaussianWeightedNorm f :=
  Real.sqrt_nonneg _

theorem gaussianWeightedNorm_zero : gaussianWeightedNorm 0 = 0 := by simp

/-- Integration against `gaussianWeightMeasure` rewrites as Lebesgue integration against
`exp (-x ^ 2)`. -/
theorem integral_gaussianWeightMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ x : ℝ, g x ∂gaussianWeightMeasure = ∫ x : ℝ, Real.exp (-x ^ 2) • g x := by
  rw [gaussianWeightMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le])

/-- Every function in `L²(ℝ, ℂ)` with respect to Lebesgue measure also belongs to
`L²(gaussianWeightMeasure)`. -/
theorem MemLp.toGaussianWeightMeasure {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp f 2 gaussianWeightMeasure := by
  refine hf.mono_measure ?_
  rw [gaussianWeightMeasure_def]
  exact (withDensity_mono (Filter.Eventually.of_forall fun x : ℝ ↦ by
    simpa using ENNReal.ofReal_le_one.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))))).trans_eq withDensity_one

/-- For every `f : Lp ℂ 2 gaussianWeightMeasure`, `gaussianWeightedNorm f = ‖f‖`. -/
theorem gaussianWeightedNorm_eq_lp_norm (f : Lp ℂ 2 gaussianWeightMeasure) :
    gaussianWeightedNorm f = ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg f), l2_norm_sq_eq, gaussianWeightedNorm_apply,
    integral_gaussianWeightMeasure]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [smul_eq_mul, mul_comm])

/-- For any function `f : ℝ → ℂ` with `hf : MemLp f 2 gaussianWeightMeasure`, `‖hf.toLp f‖` equals
`gaussianWeightedNorm f`. -/
theorem norm_toLp_gaussianWeightMeasure {f : ℝ → ℂ} (hf : MemLp f 2 gaussianWeightMeasure) :
    ‖hf.toLp f‖ = gaussianWeightedNorm f := by
  rw [← gaussianWeightedNorm_eq_lp_norm, gaussianWeightedNorm_apply, gaussianWeightedNorm_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp.filter_mono
    volume_absolutelyContinuous_gaussianWeightMeasure.ae_le] with x hx
  rw [hx]

/-- Every bounded measurable function on `ℝ` belongs to `L²(gaussianWeightMeasure)`. -/
theorem memLp_gaussianWeightMeasure_of_bound {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (C : ℝ) (hbound : ∀ x : ℝ, ‖f x‖ ≤ C) :
    MemLp f 2 gaussianWeightMeasure :=
  MemLp.of_bound
    (AEStronglyMeasurable.mono_ac gaussianWeightMeasure_absolutelyContinuous_volume hf) C
    (Filter.Eventually.of_forall hbound)

/-- Every complex exponential `x ↦ cexp (-I * ω * x)` belongs to `L²(gaussianWeightMeasure)`. -/
theorem memLp_cexp_gaussianWeightMeasure (ω : ℝ) :
    MemLp (fun x : ℝ ↦ cexp (-I * (ω : ℂ) * (x : ℂ))) 2 gaussianWeightMeasure :=
  memLp_gaussianWeightMeasure_of_bound (by fun_prop) 1 fun x ↦ by
    rw [show -I * (ω : ℂ) * (x : ℂ) = (-(ω * x) : ℝ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

/-- Every finite complex trigonometric combination `x ↦ ∑ n : Fin (N + 1), a n * exp (-i n t x)`
belongs to `L²(gaussianWeightMeasure)`. -/
theorem memLp_trigSum_gaussianWeightMeasure {N : ℕ} (a : Fin (N + 1) → ℂ) (t : ℝ) :
    MemLp (fun x : ℝ ↦
      ∑ n : Fin (N + 1), a n * cexp (-I * (n : ℂ) * (t : ℂ) * (x : ℂ)))
      2 gaussianWeightMeasure := by
  refine memLp_finsetSum Finset.univ fun n _ ↦ ?_
  have hfreq : ∀ x : ℝ, -I * (n : ℂ) * (t : ℂ) * (x : ℂ) =
      -I * (((n : ℝ) * t : ℝ) : ℂ) * (x : ℂ) := fun x ↦ by push_cast; ring
  simpa only [hfreq] using (memLp_cexp_gaussianWeightMeasure ((n : ℝ) * t)).const_mul (a n)

/-! ### 2. Unitary angular-frequency Fourier transform on `L²(ℝ, ℂ)` -/

/-- The `ℂ`-linear unitary dilation on `L²(ℝ, ℂ)` sending `g` almost everywhere to
`s ↦ (2π)⁻¹/² * g (s / (2π))`. -/
noncomputable def paperFourierDilateLp :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) := by
  have hpos : 0 < 2 * Real.pi := by positivity
  let R := Measure.dilateLp (F := ℂ) (volume : Measure ℝ) 2 (2 * Real.pi) hpos
  refine
    { toFun := R, invFun := R.symm, left_inv := R.left_inv, right_inv := R.right_inv,
      map_add' := R.map_add, norm_map' := R.norm_map,
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [Measure.coeFn_dilateLp (μ := volume) hpos (c • f),
          Lp.coeFn_smul c (R f), Measure.coeFn_dilateLp (μ := volume) hpos f,
          (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
            (inv_ne_zero hpos.ne')).ae_eq_comp (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
        change ⇑(R (c • f)) x = ⇑(c • R f) x
        have h4' : ⇑(c • f) ((2 * Real.pi)⁻¹ • x) = c • ⇑f ((2 * Real.pi)⁻¹ • x) := h4
        rw [h1, h2, Pi.smul_apply, h3, h4']; exact smul_comm _ c _ }

/-- Almost-everywhere evaluation of `MeasureTheory.paperFourierDilateLp`. -/
theorem coeFn_paperFourierDilateLp (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(paperFourierDilateLp g) =ᵐ[volume]
      fun s : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) • g ((2 * Real.pi)⁻¹ * s) := by
  have hpos : 0 < 2 * Real.pi := by positivity
  filter_upwards [Measure.coeFn_dilateLp (μ := (volume : Measure ℝ)) (p := 2) hpos g] with s hs
  change ⇑(Measure.dilateLp (volume : Measure ℝ) 2 (2 * Real.pi) hpos g) s = _
  rw [hs, show (2 * Real.pi) ^ (-((Module.finrank ℝ ℝ : ℝ) / (2 : ℝ≥0∞).toReal)) =
      (Real.sqrt (2 * Real.pi))⁻¹ by
    simp only [Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat]
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow], smul_eq_mul]

/-- The unitary `L²(ℝ, ℂ)` Fourier transform matching the paper's normalization
`𝓕_paper[f](s) = (2π)⁻¹/² ∫ x : ℝ, f x * exp (-i s x) dx`. -/
noncomputable def paperFourierTransformLp :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans paperFourierDilateLp

/-- Unfolded composition definition of `MeasureTheory.paperFourierTransformLp`. -/
theorem paperFourierTransformLp_def :
    paperFourierTransformLp = (Lp.fourierTransformₗᵢ ℝ ℂ).trans paperFourierDilateLp := by rfl

/-- Plancherel's identity for `paperFourierTransformLp`. -/
theorem norm_paperFourierTransformLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖paperFourierTransformLp f‖ = ‖f‖ :=
  paperFourierTransformLp.norm_map f

/-- On `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, `paperFourierTransformLp` agrees almost everywhere with the explicit
Fourier integral `s ↦ (1 / √(2π)) * ∫ x : ℝ, f x * cexp (-I * s * x)`. -/
theorem coeFn_paperFourierTransformLp_of_integrable {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(paperFourierTransformLp (hf₂.toLp f)) =ᵐ[volume]
      fun s : ℝ ↦ (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ x : ℝ, f x * cexp (-I * (s : ℂ) * (x : ℂ)) := by
  have hpos : 0 < 2 * Real.pi := by positivity
  filter_upwards [coeFn_paperFourierDilateLp (Lp.fourierTransformₗᵢ ℝ ℂ (hf₂.toLp f)),
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (inv_ne_zero hpos.ne')).ae_eq_comp (hf₁.coeFn_fourier_toLp hf₂)] with s hs1 hs2
  have hs2' : ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hf₂.toLp f)) ((2 * Real.pi)⁻¹ * s) =
      𝓕 f ((2 * Real.pi)⁻¹ * s) := hs2
  change ⇑(paperFourierDilateLp (Lp.fourierTransformₗᵢ ℝ ℂ (hf₂.toLp f))) s = _
  rw [hs1, hs2', Real.fourier_real_eq_integral_exp_smul, Complex.real_smul]
  push_cast; rw [one_div]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm (cexp _) (f x)]; congr 2
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp [hpi]

/-- On `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, `paperFourierTransformLp.symm` agrees almost everywhere with
`x ↦ (1 / √(2π)) * ∫ s : ℝ, g s * cexp (I * s * x)`. -/
theorem coeFn_paperFourierTransformLp_symm_of_integrable {g : ℝ → ℂ}
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ⇑(paperFourierTransformLp.symm (hg₂.toLp g)) =ᵐ[volume]
      fun x : ℝ ↦ (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ s : ℝ, g s * cexp (I * (s : ℂ) * (x : ℂ)) := by
  have hpos : 0 < 2 * Real.pi := by positivity
  let h : ℝ → ℂ := fun u ↦ (Real.sqrt (2 * Real.pi) : ℂ) * g ((2 * Real.pi) * u)
  have hh₁ : Integrable h volume :=
    (hg₁.comp_mul_left' hpos.ne').const_mul (Real.sqrt (2 * Real.pi) : ℂ)
  have hh₂ : MemLp h 2 volume := by
    have hcomp : MemLp (fun u : ℝ ↦ g ((2 * Real.pi) * u)) 2 volume := by
      rw [memLp_iff, show (fun u : ℝ ↦ g ((2 * Real.pi) * u)) =
        fun u : ℝ ↦ g (((2 * Real.pi)⁻¹)⁻¹ • u) by ext u; simp,
        Measure.eLpNorm_comp_inv_smul volume g (inv_ne_zero hpos.ne') 2]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg₂.eLpNorm_lt_top
    exact hcomp.const_mul (Real.sqrt (2 * Real.pi) : ℂ)
  have hsymm_dil : paperFourierDilateLp.symm (hg₂.toLp g) = hh₂.toLp h := by
    apply paperFourierDilateLp.injective; rw [LinearIsometryEquiv.apply_symm_apply]; apply Lp.ext
    filter_upwards [coeFn_paperFourierDilateLp (hh₂.toLp h),
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hpos.ne')).ae_eq_comp
        hh₂.coeFn_toLp, hg₂.coeFn_toLp] with s hs1 hs2 hs3
    have hs2' : ⇑(hh₂.toLp h) ((2 * Real.pi)⁻¹ * s) = h ((2 * Real.pi)⁻¹ * s) := hs2
    rw [hs1, hs2', hs3, Complex.real_smul]; dsimp only [h]
    have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    rw [mul_inv_cancel_left₀ hpos.ne' s]; push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
  have hinv_ae : ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm (hh₂.toLp h)) =ᵐ[volume] 𝓕⁻ h := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hh₁.continuous_fourierInv.locallyIntegrable
      fun φ ↦ ?_
    change ((𝓕⁻ (hh₂.toLp h) : Lp ℂ 2 (volume : Measure ℝ)) : TemperedDistribution ℝ ℂ) φ = _
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply _ hh₁ hh₂.coeFn_toLp φ
  have hmain : paperFourierTransformLp.symm (hg₂.toLp g) =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hh₂.toLp h) := by
    rw [paperFourierTransformLp_def]
    change (Lp.fourierTransformₗᵢ ℝ ℂ).symm (paperFourierDilateLp.symm (hg₂.toLp g)) = _
    rw [hsymm_dil]
  rw [hmain]
  filter_upwards [hinv_ae] with x hx
  rw [hx, Real.fourierInv_eq']; dsimp only [h]
  have hsub : (∫ v : ℝ, cexp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * I) •
      ((Real.sqrt (2 * Real.pi) : ℂ) * g (2 * Real.pi * v))) =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ v : ℝ, g (2 * Real.pi * v) * cexp (I * ((2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [show inner ℝ v x = v * x by simp [mul_comm], smul_eq_mul,
      show ((2 * Real.pi * (v * x) : ℝ) : ℂ) * I =
        I * ((2 * Real.pi * v : ℝ) : ℂ) * (x : ℂ) by push_cast; ring]
    ring
  rw [hsub, Measure.integral_comp_mul_left (fun s : ℝ ↦ g s * cexp (I * (s : ℂ) * (x : ℂ))),
    abs_of_pos (inv_pos.mpr hpos), Complex.real_smul]
  have hpi_eq : (Real.sqrt (2 * Real.pi) : ℂ) * ((2 * Real.pi)⁻¹ : ℝ) =
      1 / (Real.sqrt (2 * Real.pi) : ℂ) := by
    push_cast
    have hsq : (2 * Real.pi : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 := by
      exact_mod_cast (Real.sq_sqrt hpos.le).symm
    have hs_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    rw [hsq]; field_simp [hs_ne]
  linear_combination (∫ s : ℝ, g s * cexp (I * (s : ℂ) * (x : ℂ))) * hpi_eq

/-! ### 3. Gaussian transform, translation modulation, and Gaussian convolution -/

/-- Every width-`α` complex Gaussian `x ↦ cexp (-α * x ^ 2)` (`0 < α`) is integrable on `ℝ`. -/
theorem integrable_cexp_neg_mul_sq_real {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ ↦ cexp (-(α : ℂ) * (x : ℂ) ^ 2)) volume :=
  integrable_cexp_neg_mul_sq (by simpa using hα)

/-- Every width-`α` complex Gaussian `x ↦ cexp (-α * x ^ 2)` (`0 < α`) belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_cexp_neg_mul_sq_real {α : ℝ} (hα : 0 < α) :
    MemLp (fun x : ℝ ↦ cexp (-(α : ℂ) * (x : ℂ) ^ 2)) 2 volume := by
  have hcont : Continuous fun x : ℝ ↦ cexp (-(α : ℂ) * (x : ℂ) ^ 2) := by fun_prop
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_cexp_neg_mul_sq]
  rw [show (fun x : ℝ ↦ Real.exp (-((α : ℂ).re) * x ^ 2) ^ 2) =
      fun x : ℝ ↦ Real.exp (-(2 * α) * x ^ 2) by
    ext x; rw [ofReal_re, sq, ← Real.exp_add]; congr 1; ring]
  exact integrable_exp_neg_mul_sq (by positivity)

/-- Pointwise evaluation of the paper's Fourier integral on `x ↦ exp (-α x ^ 2)` (`0 < α`). -/
theorem paperFourier_integral_gaussian {α : ℝ} (hα : 0 < α) (s : ℝ) :
    (1 / Real.sqrt (2 * Real.pi) : ℂ) *
        (∫ x : ℝ, cexp (-(α : ℂ) * (x : ℂ) ^ 2) * cexp (-I * (s : ℂ) * (x : ℂ))) =
      (1 / Real.sqrt (2 * α) : ℂ) * cexp (-(s : ℂ) ^ 2 / (4 * (α : ℂ))) := by
  have hcomm : (∫ x : ℝ, cexp (-(α : ℂ) * (x : ℂ) ^ 2) * cexp (-I * (s : ℂ) * (x : ℂ))) =
      ∫ x : ℝ, cexp (I * (-(s : ℂ)) * (x : ℂ)) * cexp (-(α : ℂ) * (x : ℂ) ^ 2) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [show -I * (s : ℂ) * (x : ℂ) = I * (-(s : ℂ)) * (x : ℂ) by ring, mul_comm])
  rw [hcomm, fourierIntegral_gaussian (by simpa using hα) (-(s : ℂ)),
    show ((Real.pi : ℂ) / (α : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / α) : ℂ) by
      rw [← ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_cpow (div_pos Real.pi_pos hα).le, Real.sqrt_eq_rpow],
    show -(-(s : ℂ)) ^ 2 = -(s : ℂ) ^ 2 by ring, ← mul_assoc]
  congr 1
  have hreal : (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Real.pi / α) =
      1 / Real.sqrt (2 * α) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have ha : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    field_simp [hpi, h2, ha]
  exact_mod_cast hreal

/-- `paperFourierTransformLp` maps `x ↦ exp (-α x ^ 2)` (`0 < α`) to
`s ↦ (1 / √(2α)) * exp (-s ^ 2 / (4α))` in `L²(ℝ, ℂ)`. -/
theorem paperFourierTransformLp_gaussian {α : ℝ} (hα : 0 < α) :
    paperFourierTransformLp ((memLp_two_cexp_neg_mul_sq_real hα).toLp
      (fun x : ℝ ↦ cexp (-(α : ℂ) * (x : ℂ) ^ 2))) =
    (1 / Real.sqrt (2 * α) : ℂ) •
      (memLp_two_cexp_neg_mul_sq_real (by positivity : 0 < 1 / (4 * α))).toLp
        (fun s : ℝ ↦ cexp (-((1 / (4 * α) : ℝ) : ℂ) * (s : ℂ) ^ 2)) := by
  apply Lp.ext
  filter_upwards [coeFn_paperFourierTransformLp_of_integrable
      (integrable_cexp_neg_mul_sq_real hα) (memLp_two_cexp_neg_mul_sq_real hα),
    Lp.coeFn_smul (1 / Real.sqrt (2 * α) : ℂ)
      ((memLp_two_cexp_neg_mul_sq_real (by positivity : 0 < 1 / (4 * α))).toLp _),
    (memLp_two_cexp_neg_mul_sq_real (by positivity : 0 < 1 / (4 * α))).coeFn_toLp]
    with s hs1 hs2 hs3
  rw [hs1, hs2, Pi.smul_apply, hs3, smul_eq_mul, paperFourier_integral_gaussian hα s]
  congr 2; push_cast; ring

/-- The unitary right-shift operator `f ↦ (x ↦ f (x - r))` on `L²(ℝ, ℂ)`. -/
noncomputable def translateSubLp (r : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - r)
    (measurePreserving_sub_right volume r)).toContinuousLinearMap

/-- Unfolded definition of `MeasureTheory.translateSubLp`. -/
theorem translateSubLp_def (r : ℝ) :
    translateSubLp r =
      (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ x - r)
        (measurePreserving_sub_right volume r)).toContinuousLinearMap := by rfl

/-- Almost-everywhere evaluation of `translateSubLp r f`. -/
theorem coeFn_translateSubLp (r : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(translateSubLp r f) =ᵐ[volume] fun x : ℝ ↦ f (x - r) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume r)

/-- Shift-modulation identity for `paperFourierTransformLp` at `x - r`:
`𝓕_paper[x ↦ f (x - r)](s) = exp (-i r s) * 𝓕_paper[f](s)` almost everywhere. -/
theorem coeFn_paperFourierTransformLp_translate_sub (r : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(paperFourierTransformLp (translateSubLp r f)) =ᵐ[volume]
      fun s : ℝ ↦ cexp (-I * (r : ℂ) * (s : ℂ)) * paperFourierTransformLp f s := by
  have hm_meas : AEStronglyMeasurable (fun s : ℝ ↦ cexp (-I * (r : ℂ) * (s : ℂ))) volume := by
    fun_prop
  have hm_bdd : ∀ s : ℝ, ‖cexp (-I * (r : ℂ) * (s : ℂ))‖ ≤ 1 := fun s ↦ by
    rw [show -I * (r : ℂ) * (s : ℂ) = (-(r * s) : ℝ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let mInf : Lp ℂ ∞ (volume : Measure ℝ) :=
    (memLp_top_of_bound hm_meas 1 (Filter.Eventually.of_forall hm_bdd)).toLp
      (fun s : ℝ ↦ cexp (-I * (r : ℂ) * (s : ℂ)))
  let M : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2 mInf
  have hM_coe : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      ⇑(M g) =ᵐ[volume] fun s : ℝ ↦ cexp (-I * (r : ℂ) * (s : ℂ)) * g s := fun g ↦ by
    filter_upwards [
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) mInf g,
      (memLp_top_of_bound hm_meas 1 (Filter.Eventually.of_forall hm_bdd)).coeFn_toLp]
      with s hs1 hs2
    change ⇑((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 mInf g) s = _
    rw [hs1, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; exact congrArg (· * g s) hs2
  suffices h_op : paperFourierTransformLp (translateSubLp r f) = M (paperFourierTransformLp f) by
    rw [h_op]; exact hM_coe (paperFourierTransformLp f)
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    f (isClosed_eq (paperFourierTransformLp.continuous.comp (translateSubLp r).continuous)
      (M.continuous.comp paperFourierTransformLp.continuous)) fun φ ↦ ?_
  change paperFourierTransformLp (translateSubLp r (φ.toLp 2)) =
    M (paperFourierTransformLp (φ.toLp 2))
  apply Lp.ext
  have hφ_sub : translateSubLp r (φ.toLp 2) =
      ((φ.memLp 2 volume).comp_measurePreserving
        (measurePreserving_sub_right volume r)).toLp (φ ∘ fun x : ℝ ↦ x - r) := by
    apply Lp.ext
    filter_upwards [coeFn_translateSubLp r (φ.toLp 2),
      (measurePreserving_sub_right volume r).quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2),
      ((φ.memLp 2 volume).comp_measurePreserving
        (measurePreserving_sub_right volume r)).coeFn_toLp] with x hx1 hx2 hx3
    have hx2' : ⇑(φ.toLp 2) (x - r) = φ (x - r) := hx2
    have hx3' : ⇑(((φ.memLp 2 volume).comp_measurePreserving
        (measurePreserving_sub_right volume r)).toLp (φ ∘ fun y : ℝ ↦ y - r)) x = φ (x - r) := hx3
    rw [hx1, hx2', hx3']
  rw [hφ_sub]
  have hφ_int : Integrable (φ ∘ fun x : ℝ ↦ x - r) volume := φ.integrable.comp_sub_right r
  filter_upwards [coeFn_paperFourierTransformLp_of_integrable hφ_int
      ((φ.memLp 2 volume).comp_measurePreserving (measurePreserving_sub_right volume r)),
    hM_coe (paperFourierTransformLp (φ.toLp 2)),
    coeFn_paperFourierTransformLp_of_integrable φ.integrable (φ.memLp 2 volume)]
    with s hs1 hs2 hs3
  have htoLp_eq : φ.toLp 2 volume = (φ.memLp 2 volume).toLp φ := rfl
  rw [hs1, hs2, htoLp_eq, hs3]
  have hcov : (∫ x : ℝ, (φ ∘ fun u : ℝ ↦ u - r) x * cexp (-I * (s : ℂ) * (x : ℂ))) =
      cexp (-I * (r : ℂ) * (s : ℂ)) * ∫ y : ℝ, φ y * cexp (-I * (s : ℂ) * (y : ℂ)) := by
    have hshift := integral_sub_right_eq_self
      (fun y : ℝ ↦ φ y * cexp (-I * (s : ℂ) * ((y + r : ℝ) : ℂ))) r (μ := volume)
    have hlhs : (∫ x : ℝ, (φ ∘ fun u : ℝ ↦ u - r) x * cexp (-I * (s : ℂ) * (x : ℂ))) =
        ∫ x : ℝ, φ (x - r) * cexp (-I * (s : ℂ) * ((x - r + r : ℝ) : ℂ)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]; rw [sub_add_cancel])
    rw [hlhs, hshift, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [show -I * (s : ℂ) * ((y + r : ℝ) : ℂ) =
        (-I * (r : ℂ) * (s : ℂ)) + (-I * (s : ℂ) * (y : ℂ)) by push_cast; ring, Complex.exp_add]
    ring
  rw [hcov]; ring

/-- Shift-modulation identity for `paperFourierTransformLp` at `x + r` (`x + r = x - (-r)`):
`𝓕_paper[x ↦ f (x + r)](s) = exp (i r s) * 𝓕_paper[f](s)` almost everywhere. -/
theorem coeFn_paperFourierTransformLp_translate_add (r : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(paperFourierTransformLp (translateSubLp (-r) f)) =ᵐ[volume]
      fun s : ℝ ↦ cexp (I * (r : ℂ) * (s : ℂ)) * paperFourierTransformLp f s := by
  filter_upwards [coeFn_paperFourierTransformLp_translate_sub (-r) f] with s hs
  rw [hs]; congr 2; push_cast; ring

/-- Complex translated Gaussian `x ↦ (exp (-(x - s) ^ 2) : ℂ)` packaged in `L²(ℝ, ℂ)`. -/
noncomputable def complexGaussianTranslateLp (s : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.ofRealCLM.compLp (gaussianTranslateLp s)

/-- Unfolded definition of `MeasureTheory.complexGaussianTranslateLp`. -/
theorem complexGaussianTranslateLp_def (s : ℝ) :
    complexGaussianTranslateLp s = Complex.ofRealCLM.compLp (gaussianTranslateLp s) := by rfl

/-- Almost-everywhere evaluation of `complexGaussianTranslateLp`. -/
theorem coeFn_complexGaussianTranslateLp (s : ℝ) :
    ⇑(complexGaussianTranslateLp s) =ᵐ[volume] fun x : ℝ ↦ (Real.exp (-(x - s) ^ 2) : ℂ) := by
  rw [complexGaussianTranslateLp_def]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (gaussianTranslateLp s),
    coeFn_gaussianTranslateLp s] with x hx1 hx2
  rw [hx1, Complex.ofRealCLM_apply, hx2]

/-- `paperFourierTransformLp` maps `complexGaussianTranslateLp r` to
`s ↦ exp (-i r s) * (1 / √2) * exp (-s ^ 2 / 4)` almost everywhere. -/
theorem coeFn_paperFourierTransformLp_complexGaussianTranslateLp (r : ℝ) :
    ⇑(paperFourierTransformLp (complexGaussianTranslateLp r)) =ᵐ[volume]
      fun s : ℝ ↦ cexp (-I * (r : ℂ) * (s : ℂ)) *
        ((1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4)) := by
  let g₀ := (memLp_two_cexp_neg_mul_sq_real one_pos).toLp
    (fun x : ℝ ↦ cexp (-((1 : ℝ) : ℂ) * (x : ℂ) ^ 2))
  have heq : complexGaussianTranslateLp r = translateSubLp r g₀ := by
    apply Lp.ext
    filter_upwards [coeFn_complexGaussianTranslateLp r, coeFn_translateSubLp r g₀,
      (measurePreserving_sub_right volume r).quasiMeasurePreserving.ae_eq_comp
        (memLp_two_cexp_neg_mul_sq_real one_pos).coeFn_toLp] with x hx1 hx2 hx3
    have hx3' : ⇑g₀ (x - r) = cexp (-((1 : ℝ) : ℂ) * ((x - r : ℝ) : ℂ) ^ 2) := hx3
    rw [hx1, hx2, hx3', ofReal_exp]; congr 1; push_cast; ring
  rw [heq]
  filter_upwards [coeFn_paperFourierTransformLp_translate_sub r g₀,
    Lp.coeFn_smul (1 / Real.sqrt (2 * 1) : ℂ)
      ((memLp_two_cexp_neg_mul_sq_real (by positivity : 0 < 1 / (4 * (1 : ℝ)))).toLp
        (fun s : ℝ ↦ cexp (-((1 / (4 * (1 : ℝ)) : ℝ) : ℂ) * (s : ℂ) ^ 2))),
    (memLp_two_cexp_neg_mul_sq_real (by positivity : 0 < 1 / (4 * (1 : ℝ)))).coeFn_toLp]
    with s hs1 hs2 hs3
  rw [hs1, show g₀ = (memLp_two_cexp_neg_mul_sq_real one_pos).toLp _ from rfl,
    paperFourierTransformLp_gaussian one_pos, hs2, Pi.smul_apply, hs3, smul_eq_mul]
  congr 1; rw [mul_one]; congr 2; push_cast; ring

/-- Pointwise normalized Gaussian convolution `(2π)⁻¹/² ∫ y : ℝ, g (x - y) * exp (-y ^ 2)`. -/
noncomputable def gaussianConvFun (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / Real.sqrt (2 * Real.pi) : ℂ) * ∫ y : ℝ, g (x - y) * (Real.exp (-y ^ 2) : ℂ)

/-- Unfolded function-level definition of `MeasureTheory.gaussianConvFun`. -/
theorem gaussianConvFun_def (g : ℝ → ℂ) :
    gaussianConvFun g = fun x : ℝ ↦
      (1 / Real.sqrt (2 * Real.pi) : ℂ) * ∫ y : ℝ, g (x - y) * (Real.exp (-y ^ 2) : ℂ) := by rfl

@[simp, grind =]
theorem gaussianConvFun_apply (g : ℝ → ℂ) (x : ℝ) :
    gaussianConvFun g x =
      (1 / Real.sqrt (2 * Real.pi) : ℂ) * ∫ y : ℝ, g (x - y) * (Real.exp (-y ^ 2) : ℂ) := by rfl

/-- For every `g : ℝ → ℂ` in `L²(ℝ, ℂ)` and `x : ℝ`, `y ↦ g (x - y) * exp (-y ^ 2)` is integrable
on `ℝ`. -/
theorem integrable_gaussianConv_integrand {g : ℝ → ℂ} (hg : MemLp g 2 volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ g (x - y) * (Real.exp (-y ^ 2) : ℂ)) volume :=
  (hg.comp_measurePreserving (volume.measurePreserving_sub_left x)).integrable_mul
    (by simpa using (Real.memLp_gaussianTranslate 0 2).ofReal (K := ℂ))

/-- For every `g : ℝ → ℂ` in `L²(ℝ, ℂ)`, `gaussianConvFun g` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_gaussianConvFun {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (gaussianConvFun g) 2 volume := by
  let K : ℝ → ℂ := fun y ↦ (Real.exp (-y ^ 2) : ℂ)
  have hK_int : Integrable K volume := by
    simpa [K] using (Real.integrable_gaussianTranslate 0).ofReal (𝕜 := ℂ)
  have hconv_eq : gaussianConvFun g = fun x : ℝ ↦ (1 / Real.sqrt (2 * Real.pi) : ℂ) *
      (convolution K g (ContinuousLinearMap.mul ℂ ℂ) volume x) := by
    ext x; rw [gaussianConvFun_apply, convolution_def]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [K, mul_comm])
  rw [memLp_iff, hconv_eq]
  have hconv_mem : MemLp (convolution K g (ContinuousLinearMap.mul ℂ ℂ) volume) 2 volume := by
    rw [memLp_iff]
    exact (eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
      (by fun_prop) hg.aestronglyMeasurable one_le_two).trans_lt
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top eNorm_lt_top (memLp_one_iff_integrable.mpr hK_int).eLpNorm_lt_top)
        hg.eLpNorm_lt_top)
  exact (hconv_mem.const_mul (1 / Real.sqrt (2 * Real.pi) : ℂ)).eLpNorm_lt_top

/-- The Schwartz Gaussian symbol `u ↦ exp (-π² u²)` underlying `gaussianConvLp`. -/
noncomputable def gaussianConvSymbol : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian
    (by rw [← ofReal_pow, ofReal_re]; positivity : (0 : ℝ) < (Real.pi ^ 2 : ℂ).re)

/-- Unfolded definition of `MeasureTheory.gaussianConvSymbol`. -/
theorem gaussianConvSymbol_def :
    gaussianConvSymbol =
      SchwartzMap.gaussian
        (by rw [← ofReal_pow, ofReal_re]; positivity : (0 : ℝ) < (Real.pi ^ 2 : ℂ).re) := by
  rfl

@[simp, grind =]
theorem gaussianConvSymbol_apply (u : ℝ) :
    gaussianConvSymbol u = cexp (-(Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2) := by
  rw [gaussianConvSymbol_def, SchwartzMap.gaussian_apply, Real.norm_eq_abs,
    show ((|u| : ℝ) : ℂ) ^ 2 = (u : ℂ) ^ 2 by rw [← ofReal_pow, sq_abs, ofReal_pow]]

/-- `gaussianConvSymbol` belongs to `L^∞(ℝ, ℂ)` with uniform bound `1`. -/
theorem memLp_top_gaussianConvSymbol : MemLp (gaussianConvSymbol : ℝ → ℂ) ∞ volume :=
  memLp_top_of_bound gaussianConvSymbol.continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u ↦ by
      rw [gaussianConvSymbol_apply,
        show -(Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2 = (-(Real.pi ^ 2 * u ^ 2) : ℝ) by push_cast; ring,
        Complex.norm_exp_ofReal, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (by positivity))

/-- Normalized Gaussian convolution `f₂(x) = (2π)⁻¹/² ∫ g(x - y) e^{-y²} dy` as a continuous
`ℂ`-linear operator on `L²(ℝ, ℂ)`. -/
noncomputable def gaussianConvLp :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (1 / Real.sqrt 2 : ℂ) •
    Lp.fourierMultiplierCLM ℂ (memLp_top_gaussianConvSymbol.toLp gaussianConvSymbol)

/-- Unfolded definition of `MeasureTheory.gaussianConvLp`. -/
theorem gaussianConvLp_def :
    gaussianConvLp =
      (1 / Real.sqrt 2 : ℂ) •
        Lp.fourierMultiplierCLM ℂ (memLp_top_gaussianConvSymbol.toLp gaussianConvSymbol) := by
  rfl

/-- Almost-everywhere pointwise identification of `gaussianConvLp g` with `gaussianConvFun g`. -/
theorem coeFn_gaussianConvLp (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(gaussianConvLp g) =ᵐ[volume] gaussianConvFun g := by
  have htoLp_eq : memLp_top_gaussianConvSymbol.toLp gaussianConvSymbol =
      gaussianConvSymbol.toLp ∞ := by
    apply Lp.ext
    filter_upwards [memLp_top_gaussianConvSymbol.coeFn_toLp,
      gaussianConvSymbol.coeFn_toLp ∞] with u hu1 hu2
    rw [hu1, hu2]
  have hker : ∀ z : ℝ,
      𝓕⁻ gaussianConvSymbol z = (1 / Real.sqrt Real.pi : ℂ) * (Real.exp (-z ^ 2) : ℂ) := fun z ↦ by
    rw [gaussianConvSymbol_def, SchwartzMap.fourierInv_gaussian _ z]
    simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show ((|z| : ℝ) : ℂ) ^ 2 = (z : ℂ) ^ 2 by rw [← ofReal_pow, sq_abs, ofReal_pow],
      show (Real.pi : ℂ) / (Real.pi : ℂ) ^ 2 = ((Real.pi⁻¹ : ℝ) : ℂ) by
        push_cast; field_simp [hpi],
      show ((Real.pi⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (1 / Real.sqrt Real.pi : ℂ) by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← ofReal_cpow (inv_pos.mpr Real.pi_pos).le, ← Real.sqrt_eq_rpow,
          Real.sqrt_inv, one_div, ofReal_inv],
      show -(Real.pi : ℂ) ^ 2 * (z : ℂ) ^ 2 / (Real.pi : ℂ) ^ 2 = -(z : ℂ) ^ 2 by
        field_simp [hpi], ofReal_exp]
    congr 2; push_cast; ring
  rw [gaussianConvLp_def, htoLp_eq]
  filter_upwards [Lp.coeFn_smul (1 / Real.sqrt 2 : ℂ)
      (Lp.fourierMultiplierCLM ℂ (gaussianConvSymbol.toLp ∞) g),
    SchwartzMap.coeFn_fourierMultiplierCLM_toLp gaussianConvSymbol g] with x hx1 hx2
  change ⇑(((1 / Real.sqrt 2 : ℂ) •
      Lp.fourierMultiplierCLM ℂ (gaussianConvSymbol.toLp ∞)) g) x = _
  rw [smul_apply, hx1, Pi.smul_apply, hx2, smul_eq_mul, gaussianConvFun_apply]
  have h_int : (∫ y : ℝ, 𝓕⁻ gaussianConvSymbol (x - y) • g y) =
      (1 / Real.sqrt Real.pi : ℂ) * ∫ y : ℝ, g (x - y) * (Real.exp (-y ^ 2) : ℂ) := by
    have hswap := integral_sub_left_eq_self
      (fun y : ℝ ↦ (1 / Real.sqrt Real.pi : ℂ) * (g (x - y) * (Real.exp (-y ^ 2) : ℂ)))
      (volume : Measure ℝ) x
    have hlhs : (∫ y : ℝ, 𝓕⁻ gaussianConvSymbol (x - y) • g y) =
        ∫ y : ℝ, (1 / Real.sqrt Real.pi : ℂ) *
          (g (x - (x - y)) * (Real.exp (-(x - y) ^ 2) : ℂ)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [hker (x - y), sub_sub_cancel, smul_eq_mul]; ring)
    rw [hlhs, hswap, integral_const_mul]
  rw [h_int, ← mul_assoc]; congr 1
  have hsqrt : (1 / Real.sqrt 2) * (1 / Real.sqrt Real.pi) = 1 / Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  exact_mod_cast hsqrt

/-- `L²` norm bound for `gaussianConvLp` (`‖f₂‖₂ ≤ (1 / √2) ‖g‖₂`). -/
theorem norm_gaussianConvLp_le (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖gaussianConvLp g‖ ≤ (1 / Real.sqrt 2) * ‖g‖ := by
  let symLp := memLp_top_gaussianConvSymbol.toLp gaussianConvSymbol
  have hσ_norm : ‖symLp‖ ≤ 1 := by
    rw [Lp.norm_toLp]
    have hbdd : eLpNorm (gaussianConvSymbol : ℝ → ℂ) ∞ volume ≤ 1 := by
      rw [eLpNorm_exponent_top gaussianConvSymbol.continuous.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [← ofReal_norm, gaussianConvSymbol_apply,
        show -(Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2 = (-(Real.pi ^ 2 * u ^ 2) : ℝ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hbdd)
  rw [gaussianConvLp_def, smul_apply, norm_smul,
    show ‖(1 / Real.sqrt 2 : ℂ)‖ = 1 / Real.sqrt 2 by
      rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div]]
  exact mul_le_mul_of_nonneg_left ((Lp.norm_fourierMultiplierCLM_apply_le symLp g).trans
    ((mul_le_mul_of_nonneg_right hσ_norm (norm_nonneg g)).trans_eq (one_mul _))) (by positivity)

/-- Convolution-multiplication theorem for `paperFourierTransformLp` and `gaussianConvLp`:
`paperFourierTransformLp (gaussianConvLp g) s` equals
`(1 / √2) * exp (-s ^ 2 / 4) * paperFourierTransformLp g s` almost everywhere. -/
theorem coeFn_paperFourierTransformLp_gaussianConvLp (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(paperFourierTransformLp (gaussianConvLp g)) =ᵐ[volume]
      fun s : ℝ ↦ (1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4) *
        paperFourierTransformLp g s := by
  let symLp := memLp_top_gaussianConvSymbol.toLp gaussianConvSymbol
  have hpos : 0 < 2 * Real.pi := by positivity
  rw [paperFourierTransformLp_def, gaussianConvLp_def]
  change ⇑(paperFourierDilateLp (Lp.fourierTransformₗᵢ ℝ ℂ
    ((1 / Real.sqrt 2 : ℂ) • Lp.fourierMultiplierCLM ℂ symLp g))) =ᵐ[volume] _
  rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul,
    show Lp.fourierTransformₗᵢ ℝ ℂ (Lp.fourierMultiplierCLM ℂ symLp g) =
      (symLp • (Lp.fourierTransformₗᵢ ℝ ℂ g) : Lp ℂ 2 (volume : Measure ℝ)) from
      Lp.fourier_fourierMultiplierCLM symLp g]
  have hprod_ae : ⇑(symLp • (Lp.fourierTransformₗᵢ ℝ ℂ g) : Lp ℂ 2 (volume : Measure ℝ))
      =ᵐ[volume] fun u : ℝ ↦ gaussianConvSymbol u * (Lp.fourierTransformₗᵢ ℝ ℂ g) u := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) symLp (Lp.fourierTransformₗᵢ ℝ ℂ g),
      memLp_top_gaussianConvSymbol.coeFn_toLp] with u hu1 hu2
    rw [hu1, Pi.smul_apply', hu2, smul_eq_mul]
  filter_upwards [Lp.coeFn_smul (1 / Real.sqrt 2 : ℂ)
      (paperFourierDilateLp (symLp • (Lp.fourierTransformₗᵢ ℝ ℂ g))),
    coeFn_paperFourierDilateLp (symLp • (Lp.fourierTransformₗᵢ ℝ ℂ g)),
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (inv_ne_zero hpos.ne')).ae_eq_comp hprod_ae,
    coeFn_paperFourierDilateLp (Lp.fourierTransformₗᵢ ℝ ℂ g)] with s hs1 hs2 hs3 hs4
  have hs3' : ⇑(symLp • (Lp.fourierTransformₗᵢ ℝ ℂ g) : Lp ℂ 2 (volume : Measure ℝ))
      ((2 * Real.pi)⁻¹ * s) =
      gaussianConvSymbol ((2 * Real.pi)⁻¹ * s) *
        (Lp.fourierTransformₗᵢ ℝ ℂ g) ((2 * Real.pi)⁻¹ * s) := hs3
  change ⇑((1 / Real.sqrt 2 : ℂ) •
      paperFourierDilateLp (symLp • (Lp.fourierTransformₗᵢ ℝ ℂ g))) s =
    (1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4) *
      paperFourierDilateLp (Lp.fourierTransformₗᵢ ℝ ℂ g) s
  rw [hs1, Pi.smul_apply, hs2, hs3', hs4, smul_eq_mul, Complex.real_smul, Complex.real_smul,
    show gaussianConvSymbol ((2 * Real.pi)⁻¹ * s) = cexp (-(s : ℂ) ^ 2 / 4) by
      rw [gaussianConvSymbol_apply]; congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]; ring]
  ring

/-- Non-equivalence witness for the left-shift modulation sign: for `r = 1`, `s ↦ exp (-i r s)` does
not represent the angular-frequency Fourier transform of `x ↦ exp (-x ^ 2)` shifted by `+r`
(`x ↦ exp (-(x + 1) ^ 2)`). -/
theorem not_ae_eq_paperFourierTransformLp_translate_add_neg :
    ¬ ((⇑(paperFourierTransformLp
          (translateSubLp (-1) (complexGaussianTranslateLp 0)))) =ᵐ[volume]
        fun s : ℝ ↦ cexp (-I * ((1 : ℝ) : ℂ) * (s : ℂ)) *
          paperFourierTransformLp (complexGaussianTranslateLp 0) s) := by
  intro hfalse
  have htrue := coeFn_paperFourierTransformLp_translate_add 1 (complexGaussianTranslateLp 0)
  have hgauss := coeFn_paperFourierTransformLp_complexGaussianTranslateLp 0
  have hae : (fun s : ℝ ↦ cexp (I * (s : ℂ)) *
        ((1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4))) =ᵐ[volume]
      fun s : ℝ ↦ cexp (-I * (s : ℂ)) *
        ((1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4)) := by
    filter_upwards [htrue, hfalse, hgauss] with s ht hf hg
    have hg0 : ⇑(paperFourierTransformLp (complexGaussianTranslateLp 0)) s =
        (1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4) := by
      simpa using hg
    have ht' : ⇑(paperFourierTransformLp (translateSubLp (-1) (complexGaussianTranslateLp 0))) s =
        cexp (I * (s : ℂ)) * ((1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4)) := by
      simpa [hg0] using ht
    have hf' : ⇑(paperFourierTransformLp (translateSubLp (-1) (complexGaussianTranslateLp 0))) s =
        cexp (-I * (s : ℂ)) * ((1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4)) := by
      simpa [hg0] using hf
    exact ht'.symm.trans hf'
  have hc1 : Continuous fun s : ℝ ↦
      cexp (I * (s : ℂ)) * ((1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4)) := by fun_prop
  have hc2 : Continuous fun s : ℝ ↦
      cexp (-I * (s : ℂ)) * ((1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4)) := by fun_prop
  have hval := congr_fun ((hc1.ae_eq_iff_eq volume hc2).mp hae) (Real.pi / 2)
  have hfactor_ne : ((1 / Real.sqrt 2 : ℂ) * cexp (-((Real.pi / 2 : ℝ) : ℂ) ^ 2 / 4)) ≠ 0 :=
    mul_ne_zero (by norm_cast; positivity) (Complex.exp_ne_zero _)
  have hexp_eq : cexp (I * ((Real.pi / 2 : ℝ) : ℂ)) = cexp (-I * ((Real.pi / 2 : ℝ) : ℂ)) :=
    mul_right_cancel₀ hfactor_ne hval
  have him := congr_arg Complex.im hexp_eq
  rw [show I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I by ring,
    show -I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
    at him
  linarith

/-- Squared `L²` norm bound for `gaussianConvLp` (`‖f₂‖₂² ≤ (1 / 2) ‖g‖₂²`). -/
theorem norm_sq_gaussianConvLp_le (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖gaussianConvLp g‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖g‖ ^ 2 := by
  have hnorm := norm_gaussianConvLp_le g
  have hsq : ‖gaussianConvLp g‖ ^ 2 ≤ ((1 / Real.sqrt 2) * ‖g‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  exact hsq

/-- Counterexample for the Cauchy–Schwarz double-integral inequality in the low-frequency
Gaussian convolution proof (`arXiv:0805.3795v1`, Section 4, lines 1212–1222): for the Schwartz
function `g(x) = exp (-x ^ 2)`, `‖f₂‖₂² = √π / 4` whereas
`(2π)⁻¹ ∫ x, ∫ y, ‖g (x - y)‖² exp (-2 y²) dy dx = 1 / 4 < √π / 4`. -/
theorem not_norm_sq_gaussianConvFun_le_double_integral :
    let g : ℝ → ℂ := fun x ↦ (Real.exp (-x ^ 2) : ℂ)
    ¬ ((∫ x : ℝ, ‖gaussianConvFun g x‖ ^ 2) ≤
        (1 / (2 * Real.pi)) * ∫ x : ℝ, ∫ y : ℝ, ‖g (x - y)‖ ^ 2 * Real.exp (-2 * y ^ 2)) := by
  intro g hle
  have hconv : ∀ x : ℝ, gaussianConvFun g x =
      (((1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) : ℝ) : ℂ) := fun x ↦ by
    rw [gaussianConvFun_apply]
    have hint : (∫ y : ℝ, g (x - y) * (Real.exp (-y ^ 2) : ℂ)) =
        ((Real.sqrt (Real.pi / 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) : ℝ) : ℂ) := by
      have hrew : (fun y : ℝ ↦ g (x - y) * (Real.exp (-y ^ 2) : ℂ)) =
          fun y : ℝ ↦ ((Real.exp (-(x - y) ^ 2) * Real.exp (-y ^ 2) : ℝ) : ℂ) := by
        funext y; dsimp [g]; rw [ofReal_mul]
      rw [hrew, integral_complex_ofReal]
      congr 1
      have hreal : (fun y : ℝ ↦ Real.exp (-(x - y) ^ 2) * Real.exp (-y ^ 2)) =
          fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.exp (-2 * (y - x / 2) ^ 2) := by
        funext y; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hreal, integral_const_mul,
        integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-2 * u ^ 2)) (x / 2),
        integral_gaussian 2, mul_comm]
    rw [hint, show (1 / Real.sqrt (2 * Real.pi) : ℂ) =
        ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul]
    congr 1
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div Real.pi_pos.le,
      show 1 / (Real.sqrt 2 * Real.sqrt Real.pi) *
          (Real.sqrt Real.pi / Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
          (Real.sqrt Real.pi / Real.sqrt Real.pi) *
            (1 / (Real.sqrt 2 * Real.sqrt 2)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) by ring,
      div_self hpi, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hlhs : (∫ x : ℝ, ‖gaussianConvFun g x‖ ^ 2) = Real.sqrt Real.pi / 4 := by
    have hpt : (fun x : ℝ ↦ ‖gaussianConvFun g x‖ ^ 2) =
        fun x : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-1 * x ^ 2) := by
      funext x
      rw [hconv x, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.exp_nat_mul]
      congr 1
      · norm_num
      · congr 1; push_cast; ring
    rw [hpt, integral_const_mul, integral_gaussian 1, div_one]
    ring
  have hinner : ∀ x : ℝ, (∫ y : ℝ, ‖g (x - y)‖ ^ 2 * Real.exp (-2 * y ^ 2)) =
      Real.sqrt (Real.pi / 4) * Real.exp (-x ^ 2) := fun x ↦ by
    have hpt : (fun y : ℝ ↦ ‖g (x - y)‖ ^ 2 * Real.exp (-2 * y ^ 2)) =
        fun y : ℝ ↦ Real.exp (-x ^ 2) * Real.exp (-4 * (y - x / 2) ^ 2) := by
      funext y
      dsimp [g]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hpt, integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-4 * u ^ 2)) (x / 2),
      integral_gaussian 4, mul_comm]
  have hrhs : ((1 / (2 * Real.pi)) *
      ∫ x : ℝ, ∫ y : ℝ, ‖g (x - y)‖ ^ 2 * Real.exp (-2 * y ^ 2)) = 1 / 4 := by
    simp_rw [hinner]
    rw [integral_const_mul, show (fun x : ℝ ↦ Real.exp (-x ^ 2)) =
        fun x : ℝ ↦ Real.exp (-1 * x ^ 2) by funext x; congr 1; ring,
      integral_gaussian 1, div_one, Real.sqrt_div Real.pi_pos.le,
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [show (1 / (2 * Real.pi)) * (Real.sqrt Real.pi / 2 * Real.sqrt Real.pi) =
        (Real.sqrt Real.pi * Real.sqrt Real.pi) / (4 * Real.pi) by ring,
      Real.mul_self_sqrt Real.pi_pos.le]
    field_simp [hpi]
  rw [hlhs, hrhs] at hle
  have hsqrt_le : Real.sqrt Real.pi ≤ 1 := by linarith
  have hpi_le : Real.pi ≤ 1 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt Real.pi_pos.le, one_pow] at hsq
  linarith [Real.two_le_pi]

private lemma eq_zero_of_forall_integrable_norm_mul_exp_Icc
    (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hsupp : ∀ᵐ s : ℝ ∂volume, s ∉ Set.Icc a b → (f : ℝ → ℂ) s = 0)
    (hint_exp : ∀ R : ℝ,
      Integrable (fun x : ℝ ↦
        ‖(gaussianConvLp (paperFourierTransformLp.symm f) : ℝ → ℂ) x‖ *
          Real.exp (R * |x|)) volume) :
    f = 0 := by
  let u : Lp ℂ 2 (volume : Measure ℝ) := gaussianConvLp (paperFourierTransformLp.symm f)
  have hu_int : Integrable (u : ℝ → ℂ) volume := by
    refine (integrable_norm_iff (Lp.aestronglyMeasurable u)).mp ?_
    refine (hint_exp 0).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [u]
  let F : ℂ → ℂ := fun z ↦
    (1 / Real.sqrt (2 * Real.pi) : ℂ) * ∫ x : ℝ, (u : ℝ → ℂ) x * cexp (-I * z * (x : ℂ))
  have hF_diff : Differentiable ℂ F := by
    refine Differentiable.const_mul (fun z₀ ↦ ?_) _
    let K : ℂ → ℝ → ℂ := fun z x ↦ (u : ℝ → ℂ) x * cexp (-I * z * (x : ℂ))
    let K' : ℂ → ℝ → ℂ := fun z x ↦ -I * (x : ℂ) * (u : ℝ → ℂ) x * cexp (-I * z * (x : ℂ))
    let R : ℝ := ‖z₀‖ + 2
    let bound : ℝ → ℝ := fun x ↦ ‖(u : ℝ → ℂ) x‖ * Real.exp (R * |x|)
    have hK_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (K z) volume := by
      refine Filter.Eventually.of_forall fun z ↦ ?_
      exact (Lp.aestronglyMeasurable u).mul (by fun_prop)
    have hK_int : Integrable (K z₀) volume := by
      refine (hint_exp (‖z₀‖ + 2)).mono' ((Lp.aestronglyMeasurable u).mul (by fun_prop))
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [K]
      rw [norm_mul, Complex.norm_exp,
        show (-I * z₀ * (x : ℂ)).re = z₀.im * x by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have him_le : |z₀.im| ≤ ‖z₀‖ := Complex.abs_im_le_norm z₀
      calc
        z₀.im * x ≤ |z₀.im * x| := le_abs_self _
        _ = |z₀.im| * |x| := abs_mul _ _
        _ ≤ (‖z₀‖ + 2) * |x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hK'_meas : AEStronglyMeasurable (K' z₀) volume := by
      exact (((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable u)).mul (by fun_prop)
    have h_bound : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖K' z x‖ ≤ bound x := by
      refine Filter.Eventually.of_forall fun x z hz ↦ ?_
      dsimp [K', bound]
      have hz_norm : ‖z‖ < ‖z₀‖ + 1 := by
        have hdist : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
        have hball : ‖z - z₀‖ < 1 := Complex.dist_eq z z₀ ▸ Metric.mem_ball.mp hz
        linarith
      have him_le : |z.im| ≤ ‖z₀‖ + 1 := (Complex.abs_im_le_norm z).trans hz_norm.le
      have hre : (-I * z * (x : ℂ)).re = z.im * x := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_exp, hre]
      have hx_exp : |x| ≤ Real.exp |x| := by
        linarith [Real.add_one_le_exp |x|]
      calc
        |x| * ‖(u : ℝ → ℂ) x‖ * Real.exp (z.im * x)
          ≤ Real.exp |x| * ‖(u : ℝ → ℂ) x‖ * Real.exp ((‖z₀‖ + 1) * |x|) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hx_exp (norm_nonneg _))
              (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
            calc
              z.im * x ≤ |z.im * x| := le_abs_self _
              _ = |z.im| * |x| := abs_mul _ _
              _ ≤ (‖z₀‖ + 1) * |x| := mul_le_mul_of_nonneg_right him_le (abs_nonneg _)
        _ = ‖(u : ℝ → ℂ) x‖ * (Real.exp |x| * Real.exp ((‖z₀‖ + 1) * |x|)) := by ring
        _ = ‖(u : ℝ → ℂ) x‖ * Real.exp (R * |x|) := by
            rw [← Real.exp_add]; congr 2; dsimp [R]; ring
    have h_diff : ∀ᵐ x ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (K · x) (K' z x) z := by
      refine Filter.Eventually.of_forall fun x z _ ↦ ?_
      dsimp [K, K']
      have hd_arg : HasDerivAt (fun w : ℂ ↦ -I * w * (x : ℂ)) (-I * 1 * (x : ℂ)) z :=
        ((hasDerivAt_id z).const_mul (-I)).mul_const (x : ℂ)
      have hd_exp := hd_arg.cexp.const_mul ((u : ℝ → ℂ) x)
      refine hd_exp.congr_deriv ?_
      ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
      hK_meas hK_int hK'_meas h_bound (hint_exp R) h_diff).2.differentiableAt
  have hF_analytic : AnalyticOnNhd ℂ F Set.univ :=
    (analyticOnNhd_univ_iff_differentiable).mpr hF_diff
  have hF_ae : (fun s : ℝ ↦ F (s : ℂ)) =ᵐ[volume]
      fun s : ℝ ↦ (1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4) * (f : ℝ → ℂ) s := by
    have h1 := coeFn_paperFourierTransformLp_of_integrable hu_int (Lp.memLp u)
    have hto : (Lp.memLp u).toLp (u : ℝ → ℂ) = u := Lp.toLp_coeFn u (Lp.memLp u)
    rw [hto] at h1
    have h2 := coeFn_paperFourierTransformLp_gaussianConvLp (paperFourierTransformLp.symm f)
    have hfg : paperFourierTransformLp (paperFourierTransformLp.symm f) = f :=
      paperFourierTransformLp.apply_symm_apply f
    rw [hfg] at h2
    filter_upwards [h1, h2] with s hs1 hs2
    dsimp [F]
    rw [← hs1, hs2]
  let B : ℝ := max a b + 1
  have hF_zero_right : ∀ s : ℝ, B < s → F (s : ℂ) = 0 := by
    intro s hs
    by_contra hne
    have hcont : Continuous fun r : ℝ ↦ F (r : ℂ) :=
      hF_diff.continuous.comp Complex.continuous_ofReal
    have hopen : IsOpen {r : ℝ | B < r ∧ F (r : ℂ) ≠ 0} :=
      isOpen_Ioi.inter (hcont.isOpen_preimage _ isOpen_ne)
    have hs_mem : s ∈ {r : ℝ | B < r ∧ F (r : ℂ) ≠ 0} := ⟨hs, hne⟩
    have hpos_vol : 0 < volume {r : ℝ | B < r ∧ F (r : ℂ) ≠ 0} :=
      hopen.measure_pos volume ⟨s, hs_mem⟩
    have hnull : volume {r : ℝ | B < r ∧ F (r : ℂ) ≠ 0} = 0 := by
      refine measure_mono_null
        (t := {r : ℝ | ¬ (F (r : ℂ) =
            (1 / Real.sqrt 2 : ℂ) * cexp (-(r : ℂ) ^ 2 / 4) * (f : ℝ → ℂ) r ∧
            (r ∉ Set.Icc a b → (f : ℝ → ℂ) r = 0))})
        ?_ (ae_iff.mp (hF_ae.and hsupp))
      intro r ⟨hrB, hrne⟩
      rw [Set.mem_ofPred_eq]
      rintro ⟨hF_r, hsupp_r⟩
      have hnot_Icc : r ∉ Set.Icc a b := fun hr_mem ↦ by
        have : r ≤ b := hr_mem.2
        linarith [le_max_right a b]
      have hf0 : (f : ℝ → ℂ) r = 0 := hsupp_r hnot_Icc
      rw [hF_r, hf0, mul_zero] at hrne
      exact hrne rfl
    exact hpos_vol.ne' hnull
  have hF_univ_zero : Set.EqOn F 0 Set.univ := by
    refine hF_analytic.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ
      (Set.mem_univ ((B + 1 : ℝ) : ℂ)) ?_
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let r : ℝ := (B + 1) + min (δ / 2) (1 / 2)
    have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
    refine ⟨(r : ℂ), ⟨?_, ?_⟩, ?_⟩
    · exact hF_zero_right r (by dsimp [r]; linarith)
    · intro heq
      have hreal := Complex.ofReal_injective (Set.mem_singleton_iff.mp heq)
      dsimp [r] at hreal
      linarith
    · rw [Complex.dist_eq, show ((B + 1 : ℝ) : ℂ) - (r : ℂ) =
          ((-(min (δ / 2) (1 / 2)) : ℝ) : ℂ) by dsimp [r]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hmin_pos]
      linarith [min_le_left (δ / 2) (1 / 2)]
  have hf_ae_zero : (f : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hF_ae] with s hs
    have hFs : F (s : ℂ) = 0 := hF_univ_zero (Set.mem_univ _)
    rw [hFs, eq_comm] at hs
    have hfac : (1 / Real.sqrt 2 : ℂ) * cexp (-(s : ℂ) ^ 2 / 4) ≠ 0 :=
      mul_ne_zero (by norm_cast; positivity) (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp hs).resolve_left hfac
  exact Lp.ext (hf_ae_zero.trans (Lp.coeFn_zero ℂ 2 volume).symm)

/-- Analytic-continuation impossibility for compactly supported targets (`L²` weight): if
`f ∈ L²(ℝ, ℂ)` is almost everywhere supported on `[a, b]` and the `e^{x² / 2}`-weighted Gaussian
convolution `x ↦ (gaussianConvLp (paperFourierTransformLp.symm f)) x * exp (x² / 2)` belongs to
`L²(ℝ, ℂ)`, then `f = 0` in `L²(ℝ, ℂ)`. -/
theorem eq_zero_of_memLp_gaussianConvLp_mul_exp_half_sq_Icc
    (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hsupp : ∀ᵐ s : ℝ ∂volume, s ∉ Set.Icc a b → (f : ℝ → ℂ) s = 0)
    (hf₂ : MemLp (fun x : ℝ ↦
      (gaussianConvLp (paperFourierTransformLp.symm f) : ℝ → ℂ) x *
        (Real.exp (x ^ 2 / 2) : ℂ)) 2 volume) :
    f = 0 := by
  let u : Lp ℂ 2 (volume : Measure ℝ) := gaussianConvLp (paperFourierTransformLp.symm f)
  refine eq_zero_of_forall_integrable_norm_mul_exp_Icc a b f hsupp fun R ↦ ?_
  let e : ℝ → ℝ := fun x ↦ Real.exp (R ^ 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)
  have he_mem : MemLp e 2 volume := by
    have hquad : MemLp (fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2)) 2 volume := by
      have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by fun_prop
      rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
      have hsq : (fun x : ℝ ↦ (Real.exp (-(1 / 4 : ℝ) * x ^ 2)) ^ 2) =
          fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        funext x; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hsq]
      exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    exact hquad.const_mul (Real.exp (R ^ 2))
  have hprod_int := hf₂.norm.integrable_mul he_mem
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ‖(u : ℝ → ℂ) x‖ * Real.exp (R * |x|)) volume :=
    (Lp.aestronglyMeasurable u).norm.mul (by fun_prop)
  refine hprod_int.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change ‖(u : ℝ → ℂ) x‖ * Real.exp (R * |x|) ≤
    ‖(u : ℝ → ℂ) x * (Real.exp (x ^ 2 / 2) : ℂ)‖ * e x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  dsimp [e]
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq_abs : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hsq_abs]
  nlinarith [sq_nonneg (|x| / 2 - R)]

/-- Analytic-continuation impossibility for compactly supported targets (`L¹` weight): if
`f ∈ L²(ℝ, ℂ)` is almost everywhere supported on `[a, b]` and the `e^{x² / 2}`-weighted Gaussian
convolution `x ↦ (gaussianConvLp (paperFourierTransformLp.symm f)) x * exp (x² / 2)` is Lebesgue
integrable on `ℝ`, then `f = 0` in `L²(ℝ, ℂ)`. -/
theorem eq_zero_of_integrable_gaussianConvLp_mul_exp_half_sq_Icc
    (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hsupp : ∀ᵐ s : ℝ ∂volume, s ∉ Set.Icc a b → (f : ℝ → ℂ) s = 0)
    (hf₂ : Integrable (fun x : ℝ ↦
      (gaussianConvLp (paperFourierTransformLp.symm f) : ℝ → ℂ) x *
        (Real.exp (x ^ 2 / 2) : ℂ)) volume) :
    f = 0 := by
  let u : Lp ℂ 2 (volume : Measure ℝ) := gaussianConvLp (paperFourierTransformLp.symm f)
  refine eq_zero_of_forall_integrable_norm_mul_exp_Icc a b f hsupp fun R ↦ ?_
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ‖(u : ℝ → ℂ) x‖ * Real.exp (R * |x|)) volume :=
    (Lp.aestronglyMeasurable u).norm.mul (by fun_prop)
  refine (hf₂.norm.const_mul (Real.exp (R ^ 2 / 2))).mono' hmeas
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change ‖(u : ℝ → ℂ) x‖ * Real.exp (R * |x|) ≤
    Real.exp (R ^ 2 / 2) * ‖(u : ℝ → ℂ) x * (Real.exp (x ^ 2 / 2) : ℂ)‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_comm (Real.exp (R ^ 2 / 2)), mul_assoc, mul_comm (Real.exp (x ^ 2 / 2))]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq_abs : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hsq_abs]
  nlinarith [sq_nonneg (|x| - R)]

/-- Membership of the complex indicator function `χ_{[0, 1]}` in `L²(ℝ, ℂ)`. -/
theorem memLp_indicator_zero_one_complex :
    MemLp (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ)) 2 volume :=
  memLp_indicator_const 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)).nullMeasurableSet (1 : ℂ)
    (Or.inr (measure_Icc_lt_top (a := (0 : ℝ)) (b := 1)).ne)

private lemma indicator_zero_one_toLp_ne_zero :
    memLp_indicator_zero_one_complex.toLp
      (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ)) ≠ 0 := by
  intro hzero
  have hae : Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
    have h1 := memLp_indicator_zero_one_complex.coeFn_toLp.symm
    have h2 : ⇑(memLp_indicator_zero_one_complex.toLp
        (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ))) =ᵐ[volume] (0 : ℝ → ℂ) := by
      rw [hzero]; exact Lp.coeFn_zero ℂ 2 volume
    exact h1.trans h2
  have hnull : volume (Set.Icc (0 : ℝ) 1) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
    rw [Set.mem_ofPred_eq, Set.indicator_of_mem hx, Pi.one_apply, Pi.zero_apply]
    exact one_ne_zero
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hnull
  exact one_ne_zero hnull

/-- Concrete witness for the impossibility of the uncut `L²` condition on `[0, 1]`: for
`f = χ_{[0, 1]} ∈ L²(ℝ, ℂ)`, `f₂(x) * exp (x² / 2)` does not belong to `L²(ℝ, ℂ)`. -/
theorem not_memLp_gaussianConvLp_indicator_zero_one :
    let f := memLp_indicator_zero_one_complex.toLp
      (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ))
    ¬ MemLp (fun x : ℝ ↦
      (gaussianConvLp (paperFourierTransformLp.symm f) : ℝ → ℂ) x *
        (Real.exp (x ^ 2 / 2) : ℂ)) 2 volume := by
  intro f hf₂
  have hsupp : ∀ᵐ s : ℝ ∂volume, s ∉ Set.Icc (0 : ℝ) 1 → (f : ℝ → ℂ) s = 0 := by
    filter_upwards [memLp_indicator_zero_one_complex.coeFn_toLp] with s hs hnot
    rw [hs, Set.indicator_of_notMem hnot]
  exact indicator_zero_one_toLp_ne_zero
    (eq_zero_of_memLp_gaussianConvLp_mul_exp_half_sq_Icc 0 1 f hsupp hf₂)

/-- Concrete witness for the impossibility of the uncut `L¹` condition on `[0, 1]`: for
`f = χ_{[0, 1]} ∈ L²(ℝ, ℂ)`, `f₂(x) * exp (x² / 2)` is not Lebesgue integrable on `ℝ`. -/
theorem not_integrable_gaussianConvLp_indicator_zero_one :
    let f := memLp_indicator_zero_one_complex.toLp
      (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ))
    ¬ Integrable (fun x : ℝ ↦
      (gaussianConvLp (paperFourierTransformLp.symm f) : ℝ → ℂ) x *
        (Real.exp (x ^ 2 / 2) : ℂ)) volume := by
  intro f hf₂
  have hsupp : ∀ᵐ s : ℝ ∂volume, s ∉ Set.Icc (0 : ℝ) 1 → (f : ℝ → ℂ) s = 0 := by
    filter_upwards [memLp_indicator_zero_one_complex.coeFn_toLp] with s hs hnot
    rw [hs, Set.indicator_of_notMem hnot]
  exact indicator_zero_one_toLp_ne_zero
    (eq_zero_of_integrable_gaussianConvLp_mul_exp_half_sq_Icc 0 1 f hsupp hf₂)

end MeasureTheory

end Papers.arxiv_0805_3795
