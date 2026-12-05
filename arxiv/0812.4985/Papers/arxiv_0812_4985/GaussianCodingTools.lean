module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Chung, S. Sridharan, S. Vishwanath, C.
   S. Hwang, "On the Capacity of Partially Cognitive Radios", arXiv:0812.4985 (v1),
   https://arxiv.org/abs/0812.4985. Original paper copyright (c) 2008 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0812_4985.GaussianChannelDefs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Random Gaussian Coding Primitives for the Partially Cognitive Radio Channel

Provides the self-contained probabilistic and measure-theoretic coding tools used to prove
operational achievability (Theorem 3, `ISIT_ver.tex:373-425`) of G. Chung, S. Sridharan,
S. Vishwanath, and C. S. Hwang, *"On the Capacity of Partially Cognitive Radios"*,
`arXiv:0812.4985v1`, under standard Lean axioms.

## Main declarations

- **I.i.d. Gaussian block measure**: `iidGaussianMeasure`, `iidGaussianMeasure_def`,
  `iidGaussianMeasure_one`, `iidGaussianMeasure_zero`.
- **Quadratic Chernoff packing**: `integral_exp_neg_mul_sub_sq_gaussianReal`,
  `iidGaussian_ball_prob_le`.
- **Gaussian norm and inner-product concentration**: `integral_sq_gaussianReal`,
  `integral_pow_four_gaussianReal`, `iidGaussian_sq_norm_dev_prob_le`,
  `iidGaussian_inner_dev_prob_le`.
- **Costa Gaussian covering**: `costaCoverSet`, `costaCoverConst`, `costa_covering_prob_ge`,
  `costa_bin_covering_fail_le`.
- **Deterministic code extraction and measurable selection**: `exists_of_integral_le`,
  `integral_prod_measure_real_eq`, `selectFirst`, `measurable_selectFirst`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_0812_4985

/-! ### 1. I.i.d. Gaussian Measure on $\mathbb{R}^n$ -/

section IidGaussian

/-- Independent identically distributed centered Gaussian measure $\mathcal{N}(0, v)^{\otimes n}$
on $\mathbb{R}^n$. -/
def iidGaussianMeasure (n : ℕ) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 v

theorem iidGaussianMeasure_def (n : ℕ) (v : ℝ≥0) :
    iidGaussianMeasure n v = Measure.pi fun _ : Fin n ↦ gaussianReal 0 v := by rfl

instance instIsProbabilityMeasureIidGaussianMeasure (n : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (iidGaussianMeasure n v) := by
  rw [iidGaussianMeasure_def]; infer_instance

/-- Standard i.i.d. Gaussian measure with unit variance coincides with `gaussNoiseMeasure`. -/
theorem iidGaussianMeasure_one (n : ℕ) : iidGaussianMeasure n 1 = gaussNoiseMeasure n := by
  rw [iidGaussianMeasure_def, gaussNoiseMeasure_def]

/-- Zero-variance i.i.d. Gaussian measure is the Dirac measure at `0`. -/
theorem iidGaussianMeasure_zero (n : ℕ) : iidGaussianMeasure n 0 = Measure.dirac 0 := by
  rw [iidGaussianMeasure_def]
  simp_rw [gaussianReal_zero_var]
  refine Measure.pi_eq (μ := fun _ : Fin n ↦ Measure.dirac (0 : ℝ)) fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h0 : (0 : Fin n → ℝ) ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem h0]
    symm
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [Measure.dirac_apply' _ (hs i),
        Set.indicator_of_mem (by simpa using h0 i (Set.mem_univ i))]; rfl
  · rw [Set.indicator_of_notMem h0]
    rw [Set.mem_univ_pi] at h0; push Not at h0
    rcases h0 with ⟨i, hi⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem (by simpa using hi)]

private theorem pi_withDensity_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hfin : ∀ i, SigmaFinite ((μ i).withDensity (f i))) :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  have := hfin
  refine Measure.pi_eq (μ := fun i ↦ (μ i).withDensity (f i)) fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod : ∫⁻ x in Set.univ.pi s, (∏ i, f i (x i)) ∂(Measure.pi μ) =
      ∫⁻ x, (∏ i, (s i).indicator (f i) (x i)) ∂(Measure.pi μ) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1; ext x
    by_cases hx : x ∈ Set.univ.pi s
    · simp only [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · simp only [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi] at hx; push Not at hx
      rcases hx with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  rw [hprod]
  have hmeas : ∀ i, Measurable ((s i).indicator (f i)) := fun i ↦ (hf i).indicator (hs i)
  have hFub : ∫⁻ x, (∏ i, (s i).indicator (f i) (x i)) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ y, (s i).indicator (f i) y ∂(μ i) :=
    TauCeti.lintegral_fintype_prod_eq_prod μ (f := fun i y ↦ (s i).indicator (f i) y) hmeas
  rw [hFub]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- Product of univariate Gaussian measures with positive variance equals Lebesgue measure
weighted by the product Gaussian density. -/
theorem pi_gaussianReal_eq_withDensity {n : ℕ} (m : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun i : Fin n ↦ gaussianReal (m i) v) =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
        (fun x ↦ ∏ i, gaussianPDF (m i) v (x i)) := by
  have h1 : (fun i : Fin n ↦ gaussianReal (m i) v) =
      fun i ↦ (volume : Measure ℝ).withDensity (gaussianPDF (m i) v) := by
    funext i; exact gaussianReal_of_var_ne_zero (m i) hv
  rw [h1]
  refine pi_withDensity_eq (fun _ ↦ volume) (fun i ↦ gaussianPDF (m i) v)
    (fun i ↦ measurable_gaussianPDF (m i) v) fun i ↦ ?_
  rw [← gaussianReal_of_var_ne_zero (m i) hv]
  infer_instance

end IidGaussian

/-! ### 2. Quadratic Chernoff Packing Lemma -/

section QuadraticChernoff

/-- Exact 1D shifted quadratic Gaussian moment generating integral: for $v > 0$, $t > 0$,
and $g, y \in \mathbb{R}$,
$\int \exp(-t (y - g x)^2) \, d\mathcal{N}(0, v)(x) =
(1 + 2 t g^2 v)^{-1/2} \exp(-t y^2 / (1 + 2 t g^2 v))$. -/
theorem integral_exp_neg_mul_sub_sq_gaussianReal {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (g y : ℝ) :
    ∫ x, Real.exp (-t * (y - g * x) ^ 2) ∂(gaussianReal 0 v.toNNReal) =
      (1 + 2 * t * (g ^ 2 * v)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-t * y ^ 2 / (1 + 2 * t * (g ^ 2 * v))) := by
  have hv_ne : v.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hv)
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  rw [integral_gaussianReal_eq_integral_smul hv_ne]
  simp only [smul_eq_mul, gaussianPDFReal_def, hv_coe, sub_zero]
  set s := g ^ 2 * v
  have hden_pos : 0 < 1 + 2 * t * s := by positivity
  set a := (1 + 2 * t * s) / (2 * v)
  have ha_pos : 0 < a := div_pos hden_pos (by positivity)
  set c := t * g * y / a
  have hexp : ∀ x : ℝ, (√(2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) *
      Real.exp (-t * (y - g * x) ^ 2) =
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-t * y ^ 2 / (1 + 2 * t * s)) *
        Real.exp (-a * (x - c) ^ 2) := fun x ↦ by
    rw [mul_assoc (√(2 * Real.pi * v))⁻¹, ← Real.exp_add,
      mul_assoc (√(2 * Real.pi * v))⁻¹, ← Real.exp_add]
    congr 2
    have hv0 : v ≠ 0 := hv.ne'
    have hden0 : 1 + 2 * t * s ≠ 0 := hden_pos.ne'
    have ha0 : a ≠ 0 := ha_pos.ne'
    dsimp only [c, a, s]
    field_simp [hv0, hden0, ha0]
    ring
  simp_rw [hexp, integral_const_mul, integral_sub_right_eq_self (fun u ↦ Real.exp (-a * u ^ 2)) c,
    integral_gaussian]
  have hsqrt_eq : (√(2 * Real.pi * v))⁻¹ * √(Real.pi / a) =
      (1 + 2 * t * s) ^ (-(1 / 2 : ℝ)) := by
    have hpa : Real.pi / a = 2 * Real.pi * v / (1 + 2 * t * s) := by
      dsimp only [a]; field_simp [hv.ne', hden_pos.ne']
    rw [hpa, Real.sqrt_div (by positivity), Real.rpow_neg hden_pos.le, ← Real.sqrt_eq_rpow]
    have h1 : √(2 * Real.pi * v) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have h2 : √(1 + 2 * t * s) ≠ 0 := Real.sqrt_ne_zero'.mpr hden_pos
    field_simp [h1, h2]
  calc (√(2 * Real.pi * v))⁻¹ * Real.exp (-t * y ^ 2 / (1 + 2 * t * s)) * √(Real.pi / a)
      = ((√(2 * Real.pi * v))⁻¹ * √(Real.pi / a)) *
          Real.exp (-t * y ^ 2 / (1 + 2 * t * s)) := by ring
    _ = (1 + 2 * t * s) ^ (-(1 / 2 : ℝ)) * Real.exp (-t * y ^ 2 / (1 + 2 * t * s)) := by
        rw [hsqrt_eq]

/-- Product-space shifted quadratic Gaussian MGF over `Fin n`. -/
theorem integral_exp_neg_sum_sub_sq_iidGaussian {n : ℕ} {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (g : ℝ) (y : Fin n → ℝ) :
    ∫ x, Real.exp (-t * ∑ i : Fin n, (y i - g * x i) ^ 2) ∂(iidGaussianMeasure n v.toNNReal) =
      (1 + 2 * t * (g ^ 2 * v)) ^ (-(n : ℝ) / 2) *
        Real.exp (-t * (∑ i : Fin n, (y i) ^ 2) / (1 + 2 * t * (g ^ 2 * v))) := by
  rw [iidGaussianMeasure_def]
  have hrew : ∀ x : Fin n → ℝ,
      Real.exp (-t * ∑ i : Fin n, (y i - g * x i) ^ 2) =
        ∏ i : Fin n, Real.exp (-t * (y i - g * x i) ^ 2) := fun x ↦ by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hrew]
  rw [integral_fintype_prod_eq_prod (f := fun i x ↦ Real.exp (-t * (y i - g * x) ^ 2))]
  simp_rw [integral_exp_neg_mul_sub_sq_gaussianReal hv ht g]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hden_pos : 0 < 1 + 2 * t * (g ^ 2 * v) := by positivity
  congr 1
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le]
    congr 1; ring
  · congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum]

/-- **Quadratic Chernoff Packing Lemma**: for any fixed vector $y \in \mathbb{R}^n$ with
$\|y\|^2 \ge n B$ and $0 < A < B$, an independent $X \sim \mathcal{N}(0, v I_n)$ ($v > 0$,
$g \ne 0$) falls in the ball $\{\|y - g X\|^2 \le n A\}$ with probability at most
$(A / B)^{n / 2}$. -/
theorem iidGaussian_ball_prob_le {n : ℕ} (_hn : 1 ≤ n) {v g A B : ℝ} (hv : 0 < v) (hg : g ≠ 0)
    (hA : 0 < A) (hAB : A < B) {y : Fin n → ℝ} (hy : (n : ℝ) * B ≤ ∑ i : Fin n, (y i) ^ 2) :
    (iidGaussianMeasure n v.toNNReal).real {x | ∑ i : Fin n, (y i - g * x i) ^ 2 ≤ (n : ℝ) * A} ≤
      (A / B) ^ ((n : ℝ) / 2) := by
  set μ := iidGaussianMeasure n v.toNNReal
  set s := g ^ 2 * v
  have hs : 0 < s := mul_pos (sq_pos_of_ne_zero hg) hv
  set t := (B - A) / (2 * s * A)
  have ht : 0 < t := div_pos (sub_pos.mpr hAB) (by positivity)
  have hB : 0 < B := hA.trans hAB
  have h1ts : 1 + 2 * t * s = B / A := by
    dsimp only [t]; field_simp [hs.ne', hA.ne']; ring
  set S : Set (Fin n → ℝ) := {x | ∑ i : Fin n, (y i - g * x i) ^ 2 ≤ (n : ℝ) * A}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ ↦
      (measurable_const.sub (measurable_const.mul (measurable_pi_apply i))).pow_const 2
  set f : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp (-t * ∑ i : Fin n, (y i - g * x i) ^ 2)
  have hf_meas : Measurable f :=
    Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_const.sub (measurable_const.mul (measurable_pi_apply i))).pow_const 2))
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  have hmarkov : Real.exp (-t * ((n : ℝ) * A)) * μ.real S ≤ ∫ x, f x ∂μ := by
    have h1 : Real.exp (-t * ((n : ℝ) * A)) * μ.real S =
        ∫ x, S.indicator (fun _ ↦ Real.exp (-t * ((n : ℝ) * A))) x ∂μ := by
      rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
    rw [h1]
    refine integral_mono ((integrable_const _).indicator hS_meas) hf_int fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact Real.exp_le_exp.mpr (by nlinarith [show ∑ i, (y i - g * x i) ^ 2 ≤ (n : ℝ) * A from hx])
    · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
  have hint := integral_exp_neg_sum_sub_sq_iidGaussian hv ht g y
  have hmgf_le : ∫ x, f x ∂μ ≤
      (1 + 2 * t * s) ^ (-(n : ℝ) / 2) * Real.exp (-t * ((n : ℝ) * B) / (1 + 2 * t * s)) := by
    rw [hint]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (by positivity) _)
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hexp_eq : -t * ((n : ℝ) * B) / (1 + 2 * t * s) = -t * ((n : ℝ) * A) := by
    rw [h1ts]; field_simp [hA.ne', hB.ne']
  have hcomb : Real.exp (-t * ((n : ℝ) * A)) * μ.real S ≤
      (B / A) ^ (-(n : ℝ) / 2) * Real.exp (-t * ((n : ℝ) * A)) := by
    calc Real.exp (-t * ((n : ℝ) * A)) * μ.real S
        ≤ (1 + 2 * t * s) ^ (-(n : ℝ) / 2) * Real.exp (-t * ((n : ℝ) * B) / (1 + 2 * t * s)) :=
          hmarkov.trans hmgf_le
      _ = (B / A) ^ (-(n : ℝ) / 2) * Real.exp (-t * ((n : ℝ) * A)) := by
          rw [hexp_eq, h1ts]
  have hcancel : μ.real S ≤ (B / A) ^ (-(n : ℝ) / 2) :=
    le_of_mul_le_mul_left (by simpa [mul_comm] using hcomb) (Real.exp_pos _)
  refine hcancel.trans_eq ?_
  rw [neg_div, Real.rpow_neg (div_nonneg hB.le hA.le), ← Real.inv_rpow (div_nonneg hB.le hA.le),
    inv_div]

end QuadraticChernoff

/-! ### 3. Gaussian Norm and Inner-Product Concentration (Chebyshev) -/

section Concentration

private theorem integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private theorem integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ :=
      integrable_finset_sum_aux t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Second moment $\mathbb{E}[X^2] = v$ for $X \sim \mathcal{N}(0, v)$. -/
theorem integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

/-- Fourth moment $\mathbb{E}[X^4] = 3 v^2$ for $X \sim \mathcal{N}(0, v)$. -/
theorem integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero]
  set F : ℝ → ℝ := fun x ↦ (-(v : ℝ) * x ^ 3 - 3 * (v : ℝ) ^ 2 * x) *
    Real.exp (-(x ^ 2) / (2 * (v : ℝ)))
  set g : ℝ → ℝ := fun x ↦ (x ^ 4 - 3 * (v : ℝ) ^ 2) * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))
  have hderiv : ∀ x : ℝ, HasDerivAt F (g x) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(v : ℝ) * u ^ 3 - 3 * (v : ℝ) ^ 2 * u)
        (-(v : ℝ) * (3 * x ^ 2) - 3 * (v : ℝ) ^ 2) x := by
      have ha : HasDerivAt (fun u : ℝ ↦ -(v : ℝ) * u ^ 3) (-(v : ℝ) * (3 * x ^ 2)) x := by
        simpa using (hasDerivAt_pow 3 x).const_mul (-(v : ℝ))
      have hb : HasDerivAt (fun u : ℝ ↦ 3 * (v : ℝ) ^ 2 * u) (3 * (v : ℝ) ^ 2) x := by
        simpa using (hasDerivAt_id x).const_mul (3 * (v : ℝ) ^ 2)
      exact ha.sub hb
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ 2) / (2 * (v : ℝ))))
        (Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * (-x / (v : ℝ))) x := by
      have he : HasDerivAt (fun u : ℝ ↦ -(u ^ 2) / (2 * (v : ℝ))) (-x / (v : ℝ)) x := by
        have hsq : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)) (-(2 * x)) x := by
          simpa using (hasDerivAt_pow 2 x).const_mul (-1 : ℝ)
        convert hsq.div_const (2 * (v : ℝ)) using 1
        field_simp [hv_pos.ne']
      exact he.exp
    convert h1.mul h2 using 1
    dsimp only [g]; field_simp [hv_pos.ne']; ring
  have hpoly_tendsto : ∀ k : ℕ, Tendsto (fun x : ℝ ↦ |x| ^ k * Real.exp (-(x ^ 2) / (2 * v)))
      atTop (nhds 0) := fun k ↦ by
    have hb : 0 < (2 * (v : ℝ))⁻¹ := inv_pos.mpr (by positivity)
    have h1 : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-u)) atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have h2 : Tendsto (fun x : ℝ ↦ (2 * (v : ℝ))⁻¹ * x ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hb
    have h3 : Tendsto (fun x : ℝ ↦ ((2 * (v : ℝ))⁻¹ * x ^ 2) ^ k *
        Real.exp (-((2 * (v : ℝ))⁻¹ * x ^ 2))) atTop (nhds 0) := h1.comp h2
    have h4 : Tendsto (fun x : ℝ ↦ (2 * (v : ℝ)) ^ k * (((2 * (v : ℝ))⁻¹ * x ^ 2) ^ k *
        Real.exp (-((2 * (v : ℝ))⁻¹ * x ^ 2)))) atTop (nhds 0) := by
      simpa using h3.const_mul ((2 * (v : ℝ)) ^ k)
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hxk : |x| ^ k ≤ (x ^ 2) ^ k := by
      rw [abs_of_nonneg (by linarith)]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith) k
    have heq : (2 * (v : ℝ)) ^ k * ((2 * (v : ℝ))⁻¹ * x ^ 2) ^ k = (x ^ 2) ^ k := by
      rw [← mul_pow]
      congr 1; field_simp [hv_pos.ne']
    rw [← mul_assoc, heq]
    have hexp_eq : -(x ^ 2) / (2 * (v : ℝ)) = -((2 * (v : ℝ))⁻¹ * x ^ 2) := by ring
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right hxk (Real.exp_pos _).le
  have hF_top : Tendsto F atTop (nhds 0) := by
    have h3 := (hpoly_tendsto 3).const_mul (v : ℝ)
    have h1 := (hpoly_tendsto 1).const_mul (3 * (v : ℝ) ^ 2)
    have hsum : Tendsto (fun x : ℝ ↦ (v : ℝ) * (|x| ^ 3 * Real.exp (-(x ^ 2) / (2 * v))) +
        3 * (v : ℝ) ^ 2 * (|x| ^ 1 * Real.exp (-(x ^ 2) / (2 * v)))) atTop (nhds 0) := by
      simpa using h3.add h1
    refine squeeze_zero_norm (fun x ↦ ?_) hsum
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri : |-(v : ℝ) * x ^ 3 - 3 * (v : ℝ) ^ 2 * x| ≤
        (v : ℝ) * |x| ^ 3 + 3 * (v : ℝ) ^ 2 * |x| ^ 1 := by
      calc |-(v : ℝ) * x ^ 3 - 3 * (v : ℝ) ^ 2 * x|
          = |-(v : ℝ) * x ^ 3 + -(3 * (v : ℝ) ^ 2 * x)| := by ring_nf
        _ ≤ |-(v : ℝ) * x ^ 3| + |-(3 * (v : ℝ) ^ 2 * x)| := abs_add_le _ _
        _ = (v : ℝ) * |x| ^ 3 + 3 * (v : ℝ) ^ 2 * |x| ^ 1 := by
            simp [abs_mul, abs_pow, abs_of_pos hv_pos]
    nlinarith [Real.exp_pos (-(x ^ 2) / (2 * (v : ℝ)))]
  have hF_bot : Tendsto F atBot (nhds 0) := by
    have hneg : Tendsto (fun x : ℝ ↦ -F (-x)) atBot (nhds 0) := by
      simpa using (hF_top.comp tendsto_neg_atBot_atTop).neg
    refine hneg.congr fun x ↦ ?_
    dsimp only [F]; ring_nf
  have hg_int : Integrable g volume := by
    have hmem : MemLp id 4 (gaussianReal 0 v) := memLp_id_gaussianReal 4
    have hx4_int : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) := by
      have h1 := hmem.integrable_norm_pow (by norm_num : 4 ≠ 0)
      refine h1.congr (Eventually.of_forall fun x ↦ ?_)
      simp only [id_eq, Real.norm_eq_abs]
      exact (by decide : Even 4).pow_abs x
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff
      (measurable_gaussianPDF 0 v) (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hx4_int
    have hx4_exp : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) volume := by
      have hscale : Integrable (fun x : ℝ ↦
          √(2 * Real.pi * (v : ℝ)) * (gaussianPDFReal 0 v x * x ^ 4)) volume := by
        refine (Integrable.const_mul ?_ _)
        simpa [toReal_gaussianPDF, mul_comm] using hx4_int
      refine hscale.congr (Eventually.of_forall fun x ↦ ?_)
      rw [gaussianPDFReal_def]
      simp only [sub_zero]
      have hsq_ne : √(2 * Real.pi * (v : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      field_simp [hsq_ne]
    have hc_exp : Integrable (fun x : ℝ ↦
        3 * (v : ℝ) ^ 2 * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) volume := by
      have := (integrable_exp_neg_mul_sq (by positivity : 0 < (2 * (v : ℝ))⁻¹)).const_mul
        (3 * (v : ℝ) ^ 2)
      refine this.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      congr 2; ring
    refine (hx4_exp.sub hc_exp).congr (Eventually.of_forall fun x ↦ ?_)
    change x ^ 4 * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) -
        3 * (v : ℝ) ^ 2 * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) = g x
    dsimp only [g]; ring
  have hg_zero : ∫ x, g x = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hg_int hF_bot hF_top
  have hpdf_int : ∫ x, (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) = 1 := by
    simpa [gaussianPDFReal_def, sub_zero] using integral_gaussianPDFReal_eq_one 0 hv
  have hsplit : ∫ x, (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) *
      x ^ 4 -
      3 * (v : ℝ) ^ 2 * ((√(2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) = 0 := by
    have hrew : ∀ x, (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * x ^ 4 -
        3 * (v : ℝ) ^ 2 * ((√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) =
        (√(2 * Real.pi * (v : ℝ)))⁻¹ * g x := fun x ↦ by dsimp only [g]; ring
    simp_rw [hrew, integral_const_mul, hg_zero, mul_zero]
  have hint1 : Integrable (fun x : ℝ ↦
      (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * x ^ 4) volume := by
    have h1 := hg_int.const_mul (√(2 * Real.pi * (v : ℝ)))⁻¹
    have h2 := (integrable_gaussianPDFReal 0 v).const_mul (3 * (v : ℝ) ^ 2)
    refine (h1.add h2).congr (Eventually.of_forall fun x ↦ ?_)
    change (√(2 * Real.pi * (v : ℝ)))⁻¹ * g x + 3 * (v : ℝ) ^ 2 * gaussianPDFReal 0 v x = _
    rw [gaussianPDFReal_def]; simp only [g, sub_zero]; ring
  have hint2 : Integrable (fun x : ℝ ↦
      3 * (v : ℝ) ^ 2 * ((√(2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(x ^ 2) / (2 * (v : ℝ))))) volume := by
    simpa [gaussianPDFReal_def, sub_zero] using
      (integrable_gaussianPDFReal 0 v).const_mul (3 * (v : ℝ) ^ 2)
  rw [integral_sub hint1 hint2, integral_const_mul, hpdf_int, mul_one] at hsplit
  linarith

private theorem integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v) := by
  by_cases hk : k = 0
  · subst hk; simp
  have hmem : MemLp id k (gaussianReal 0 v) := memLp_id_gaussianReal k
  have hnorm := hmem.integrable_norm_pow hk
  refine hnorm.mono (measurable_id.pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs]

private theorem integral_coord_pow_iidGaussian {n : ℕ} (v : ℝ≥0) (k : ℕ) (i : Fin n) :
    ∫ x, (x i) ^ k ∂(iidGaussianMeasure n v) = ∫ t, t ^ k ∂(gaussianReal 0 v) := by
  rw [iidGaussianMeasure_def]
  let h : (j : Fin n) → ℝ → ℝ := fun j t ↦ if j = i then t ^ k else 1
  have hprod : ∀ x : Fin n → ℝ, (x i) ^ k = ∏ j : Fin n, h j (x j) := fun x ↦ by
    rw [Finset.prod_eq_single i]
    · simp [h]
    · intro j _ hji; simp [h, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (f := h), Finset.prod_eq_single i]
  · simp [h]
  · intro j _ hji; simp [h, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem integrable_coord_pow_iidGaussian {n : ℕ} (v : ℝ≥0) (k : ℕ) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ (x i) ^ k) (iidGaussianMeasure n v) := by
  rw [iidGaussianMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v) i).integrable_comp_of_integrable
    (integrable_pow_gaussianReal v k)

private theorem integral_coord_mul_iidGaussian {n : ℕ} (v : ℝ≥0) {i j : Fin n} (hij : i ≠ j)
    (f g : ℝ → ℝ) :
    ∫ x, f (x i) * g (x j) ∂(iidGaussianMeasure n v) =
      (∫ t, f t ∂(gaussianReal 0 v)) * (∫ t, g t ∂(gaussianReal 0 v)) := by
  rw [iidGaussianMeasure_def]
  let h : (k : Fin n) → ℝ → ℝ := fun k t ↦ if k = i then f t else if k = j then g t else 1
  have hprod : ∀ x : Fin n → ℝ, f (x i) * g (x j) = ∏ k : Fin n, h k (x k) := fun x ↦ by
    have h1 : ∏ k : Fin n, h k (x k) = h i (x i) * ∏ k ∈ Finset.univ.erase i, h k (x k) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ h k (x k)) (Finset.mem_univ i)).symm
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h2 : ∏ k ∈ Finset.univ.erase i, h k (x k) =
        h j (x j) * ∏ k ∈ (Finset.univ.erase i).erase j, h k (x k) :=
      (Finset.mul_prod_erase _ (fun k ↦ h k (x k)) hj_mem).symm
    have h3 : ∏ k ∈ (Finset.univ.erase i).erase j, h k (x k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [h, hki, hkj]
    rw [h1, h2, h3, mul_one]
    simp [h, hij.symm]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (f := h)]
  have h1 : ∏ k : Fin n, ∫ t, h k t ∂(gaussianReal 0 v) =
      (∫ t, h i t ∂(gaussianReal 0 v)) *
        ∏ k ∈ Finset.univ.erase i, ∫ t, h k t ∂(gaussianReal 0 v) :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ t, h k t ∂(gaussianReal 0 v))
      (Finset.mem_univ i)).symm
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have h2 : ∏ k ∈ Finset.univ.erase i, ∫ t, h k t ∂(gaussianReal 0 v) =
      (∫ t, h j t ∂(gaussianReal 0 v)) *
        ∏ k ∈ (Finset.univ.erase i).erase j, ∫ t, h k t ∂(gaussianReal 0 v) :=
    (Finset.mul_prod_erase _ (fun k ↦ ∫ t, h k t ∂(gaussianReal 0 v)) hj_mem).symm
  have h3 : ∏ k ∈ (Finset.univ.erase i).erase j, ∫ t, h k t ∂(gaussianReal 0 v) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [h, hki, hkj]
  rw [h1, h2, h3, mul_one]
  simp [h, hij.symm]

private theorem integrable_coord_mul_iidGaussian {n : ℕ} (v : ℝ≥0) {i j : Fin n} (hij : i ≠ j)
    (f g : ℝ → ℝ) (hf : Integrable f (gaussianReal 0 v)) (hg : Integrable g (gaussianReal 0 v)) :
    Integrable (fun x : Fin n → ℝ ↦ f (x i) * g (x j)) (iidGaussianMeasure n v) := by
  have hi : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ f (x i)) (iidGaussianMeasure n v) := by
    rw [iidGaussianMeasure_def]
    exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v) i).quasiMeasurePreserving
  have hj : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ g (x j)) (iidGaussianMeasure n v) := by
    rw [iidGaussianMeasure_def]
    exact hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v) j).quasiMeasurePreserving
  refine ⟨hi.mul hj, ?_⟩
  rw [HasFiniteIntegral, iidGaussianMeasure_def]
  let h : (k : Fin n) → ℝ → ℝ≥0∞ :=
    fun k t ↦ if k = i then ‖f t‖ₑ else if k = j then ‖g t‖ₑ else 1
  have hprod : ∀ x : Fin n → ℝ, ‖f (x i) * g (x j)‖ₑ = ∏ k : Fin n, h k (x k) := fun x ↦ by
    rw [eNorm_mul]
    have h1 : ∏ k : Fin n, h k (x k) = h i (x i) * ∏ k ∈ Finset.univ.erase i, h k (x k) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ h k (x k)) (Finset.mem_univ i)).symm
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h2 : ∏ k ∈ Finset.univ.erase i, h k (x k) =
        h j (x j) * ∏ k ∈ (Finset.univ.erase i).erase j, h k (x k) :=
      (Finset.mul_prod_erase _ (fun k ↦ h k (x k)) hj_mem).symm
    have h3 : ∏ k ∈ (Finset.univ.erase i).erase j, h k (x k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [h, hki, hkj]
    rw [h1, h2, h3, mul_one]; simp [h, hij.symm]
  simp_rw [hprod]
  let hm : (k : Fin n) → ℝ → ℝ≥0∞ :=
    fun k t ↦ if k = i then ‖hf.aemeasurable.mk f t‖ₑ
      else if k = j then ‖hg.aemeasurable.mk g t‖ₑ else 1
  have hmeas_hm : ∀ k : Fin n, Measurable (hm k) := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp only [hm, ↓reduceIte]; exact hf.aemeasurable.measurable_mk.eNorm
    · by_cases hkj : k = j
      · subst hkj; simp only [hm, hki, ↓reduceIte]; exact hg.aemeasurable.measurable_mk.eNorm
      · simp only [hm, hki, hkj, ↓reduceIte]; exact measurable_const
  have hae : (fun x : Fin n → ℝ ↦ ∏ k : Fin n, h k (x k)) =ᵐ[Measure.pi fun _ : Fin n ↦
      gaussianReal 0 v] fun x ↦ ∏ k : Fin n, hm k (x k) := by
    have hae_i : (fun x : Fin n → ℝ ↦ f (x i)) =ᵐ[Measure.pi fun _ : Fin n ↦ gaussianReal 0 v]
        fun x ↦ hf.aemeasurable.mk f (x i) :=
      (measurePreserving_eval _ i).quasiMeasurePreserving.ae_eq_comp hf.aemeasurable.ae_eq_mk
    have hae_j : (fun x : Fin n → ℝ ↦ g (x j)) =ᵐ[Measure.pi fun _ : Fin n ↦ gaussianReal 0 v]
        fun x ↦ hg.aemeasurable.mk g (x j) :=
      (measurePreserving_eval _ j).quasiMeasurePreserving.ae_eq_comp hg.aemeasurable.ae_eq_mk
    filter_upwards [hae_i, hae_j] with x hxi hxj
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp [h, hm, hxi]
    · by_cases hkj : k = j
      · subst hkj; simp [h, hm, hki, hxj]
      · simp [h, hm, hki, hkj]
  have hprod_eq : ∫⁻ x, ∏ k : Fin n, hm k (x k) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 v) =
      ∏ k : Fin n, ∫⁻ y, hm k y ∂(gaussianReal 0 v) :=
    TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin n ↦ gaussianReal 0 v) (f := hm) hmeas_hm
  rw [lintegral_congr_ae hae, hprod_eq]
  refine ENNReal.prod_lt_top fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; simp only [hm, ↓reduceIte]
    have hfe : (fun y ↦ ‖hf.aemeasurable.mk f y‖ₑ) =ᵐ[gaussianReal 0 v] fun y ↦ ‖f y‖ₑ :=
      hf.aemeasurable.ae_eq_mk.symm.mono fun y hy ↦ by dsimp only; rw [hy]
    rw [lintegral_congr_ae hfe]
    exact hf.hasFiniteIntegral
  · by_cases hkj : k = j
    · subst hkj; simp only [hm, hki, ↓reduceIte]
      have hge : (fun y ↦ ‖hg.aemeasurable.mk g y‖ₑ) =ᵐ[gaussianReal 0 v] fun y ↦ ‖g y‖ₑ :=
        hg.aemeasurable.ae_eq_mk.symm.mono fun y hy ↦ by dsimp only; rw [hy]
      rw [lintegral_congr_ae hge]
      exact hg.hasFiniteIntegral
    · simp [hm, hki, hkj]

private theorem chebyshev_real_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable (fun ω ↦ (f ω) ^ 2) μ)
    (hmeas : Measurable f) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | |f ω| > t} ≤ (∫ ω, (f ω) ^ 2 ∂μ) / t ^ 2 := by
  set S : Set Ω := {ω | |f ω| > t}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hmeas)
  have h1 : t ^ 2 * μ.real S ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
    have hconst : t ^ 2 * μ.real S = ∫ ω, S.indicator (fun _ ↦ t ^ 2) ω ∂μ := by
      rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
    rw [hconst]
    refine integral_mono ((integrable_const _).indicator hS) hf fun ω ↦ ?_
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have habs : t ≤ |f ω| := le_of_lt hω
      calc t ^ 2 ≤ |f ω| ^ 2 := pow_le_pow_left₀ ht.le habs 2
        _ = (f ω) ^ 2 := sq_abs (f ω)
    · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  exact (le_div_iff₀ (sq_pos_of_pos ht)).mpr (by linarith)

/-- **Gaussian Norm Concentration (Chebyshev)**: for $X \sim \mathcal{N}(0, v I_n)$ ($v \ge 0$),
$\delta > 0$, $n \ge 1$,
$\mathbb{P}(|\|X\|^2 - n v| > n \delta) \le 2 v^2 / (n \delta^2)$. -/
theorem iidGaussian_sq_norm_dev_prob_le {n : ℕ} (hn : 1 ≤ n) {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 < δ) :
    (iidGaussianMeasure n v.toNNReal).real
        {x | |(∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * v| > (n : ℝ) * δ} ≤
      2 * v ^ 2 / ((n : ℝ) * δ ^ 2) := by
  set v0 := v.toNNReal
  have hv_coe : (v0 : ℝ) = v := Real.coe_toNNReal v hv
  set μ := iidGaussianMeasure n v0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  set f : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, ((x i) ^ 2 - v)
  have hf_eq : ∀ x : Fin n → ℝ, (∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * v = f x := fun x ↦ by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hf_eq]
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).pow_const 2).sub measurable_const
  have hterm_int : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ ((x i) ^ 2 - v) ^ 2) μ := fun i ↦ by
    have h4 := integrable_coord_pow_iidGaussian (n := n) v0 4 i
    have h2 := integrable_coord_pow_iidGaussian (n := n) v0 2 i
    refine ((h4.sub (h2.const_mul (2 * v))).add (integrable_const (v ^ 2))).congr
      (Eventually.of_forall fun x ↦ ?_)
    change (x i) ^ 4 - 2 * v * (x i) ^ 2 + v ^ 2 = ((x i) ^ 2 - v) ^ 2; ring
  have hcross_int : ∀ i j : Fin n, i ≠ j →
      Integrable (fun x : Fin n → ℝ ↦ ((x i) ^ 2 - v) * ((x j) ^ 2 - v)) μ := fun i j hij ↦
    integrable_coord_mul_iidGaussian v0 hij (fun t ↦ t ^ 2 - v) (fun t ↦ t ^ 2 - v)
      ((integrable_pow_gaussianReal v0 2).sub (integrable_const v))
      ((integrable_pow_gaussianReal v0 2).sub (integrable_const v))
  have hf_sq_eq : ∀ x : Fin n → ℝ,
      (f x) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ((x i) ^ 2 - v) * ((x j) ^ 2 - v) := fun x ↦ by
    dsimp only [f]; rw [sq, Finset.sum_mul_sum]
  have hpair_int : ∀ i j : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ ((x i) ^ 2 - v) * ((x j) ^ 2 - v)) μ := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa [sq] using hterm_int i
    · exact hcross_int i j hij
  have hf_sq_int : Integrable (fun x ↦ (f x) ^ 2) μ := by
    simp_rw [hf_sq_eq]
    exact integrable_finset_sum_aux _ _ fun i _ ↦ integrable_finset_sum_aux _ _ fun j _ ↦
      hpair_int i j
  have hterm_val : ∀ i : Fin n, ∫ x, ((x i) ^ 2 - v) ^ 2 ∂μ = 2 * v ^ 2 := fun i ↦ by
    have h4 := integrable_coord_pow_iidGaussian (n := n) v0 4 i
    have h2 := integrable_coord_pow_iidGaussian (n := n) v0 2 i
    have hrew : ∀ x : Fin n → ℝ, ((x i) ^ 2 - v) ^ 2 = (x i) ^ 4 - 2 * v * (x i) ^ 2 + v ^ 2 :=
      fun x ↦ by ring
    simp_rw [hrew]
    have hsub_int : Integrable (fun x : Fin n → ℝ ↦ (x i) ^ 4 - 2 * v * (x i) ^ 2) μ :=
      h4.sub (h2.const_mul (2 * v))
    rw [integral_add hsub_int (integrable_const (v ^ 2)),
      integral_sub h4 (h2.const_mul (2 * v)),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_coord_pow_iidGaussian v0 4 i, integral_coord_pow_iidGaussian v0 2 i,
      integral_pow_four_gaussianReal v0, integral_sq_gaussianReal v0, hv_coe]
    ring
  have hcross_val : ∀ i j : Fin n, i ≠ j →
      ∫ x, ((x i) ^ 2 - v) * ((x j) ^ 2 - v) ∂μ = 0 := fun i j hij ↦ by
    rw [integral_coord_mul_iidGaussian v0 hij (fun t ↦ t ^ 2 - v) (fun t ↦ t ^ 2 - v),
      integral_sub (integrable_pow_gaussianReal v0 2) (integrable_const v),
      integral_sq_gaussianReal v0, integral_const, probReal_univ, one_smul, hv_coe, sub_self,
      zero_mul]
  have hvar : ∫ x, (f x) ^ 2 ∂μ = (n : ℝ) * (2 * v ^ 2) := by
    simp_rw [hf_sq_eq]
    rw [integral_finset_sum_aux _ _ fun i _ ↦ integrable_finset_sum_aux _ _ fun j _ ↦
      hpair_int i j]
    calc ∑ i : Fin n, ∫ x, ∑ j : Fin n, ((x i) ^ 2 - v) * ((x j) ^ 2 - v) ∂μ
        = ∑ i : Fin n, ∑ j : Fin n, ∫ x, ((x i) ^ 2 - v) * ((x j) ^ 2 - v) ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ integral_finset_sum_aux _ _ fun j _ ↦ hpair_int i j
      _ = ∑ i : Fin n, (2 * v ^ 2) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single i]
          · simpa [sq] using hterm_val i
          · intro j _ hji; exact hcross_val i j hji.symm
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = (n : ℝ) * (2 * v ^ 2) := by simp
  have hcheb := chebyshev_real_gt hf_sq_int hf_meas (mul_pos hn_pos hδ)
  rw [hvar] at hcheb
  refine hcheb.trans_eq ?_
  field_simp [hn_pos.ne', hδ.ne']

/-- **Gaussian Inner-Product Concentration (Chebyshev)**: for $X \sim \mathcal{N}(0, v I_n)$
($v \ge 0$), fixed $w \in \mathbb{R}^n$, $\delta > 0$, $n \ge 1$,
$\mathbb{P}(|\langle X, w \rangle| > n \delta) \le v \|w\|^2 / (n^2 \delta^2)$. -/
theorem iidGaussian_inner_dev_prob_le {n : ℕ} (hn : 1 ≤ n) {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 < δ)
    (w : Fin n → ℝ) :
    (iidGaussianMeasure n v.toNNReal).real {x | |∑ i : Fin n, x i * w i| > (n : ℝ) * δ} ≤
      v * (∑ i : Fin n, (w i) ^ 2) / ((n : ℝ) ^ 2 * δ ^ 2) := by
  set v0 := v.toNNReal
  have hv_coe : (v0 : ℝ) = v := Real.coe_toNNReal v hv
  set μ := iidGaussianMeasure n v0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  set f : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, x i * w i
  have hf_meas : Measurable f :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul measurable_const
  have hf_sq_eq : ∀ x : Fin n → ℝ,
      (f x) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (w i * w j) * (x i * x j) := fun x ↦ by
    dsimp only [f]; rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hid_int : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 v0) := by
    simpa using integrable_pow_gaussianReal v0 1
  have hpair_int : ∀ i j : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ (w i * w j) * (x i * x j)) μ := fun i j ↦ by
    refine Integrable.const_mul ?_ (w i * w j)
    by_cases hij : i = j
    · subst hij; simpa [sq] using integrable_coord_pow_iidGaussian (n := n) v0 2 i
    · exact integrable_coord_mul_iidGaussian v0 hij (fun t ↦ t) (fun t ↦ t) hid_int hid_int
  have hf_sq_int : Integrable (fun x ↦ (f x) ^ 2) μ := by
    simp_rw [hf_sq_eq]
    exact integrable_finset_sum_aux _ _ fun i _ ↦ integrable_finset_sum_aux _ _ fun j _ ↦
      hpair_int i j
  have hvar : ∫ x, (f x) ^ 2 ∂μ = v * ∑ i : Fin n, (w i) ^ 2 := by
    simp_rw [hf_sq_eq]
    rw [integral_finset_sum_aux _ _ fun i _ ↦ integrable_finset_sum_aux _ _ fun j _ ↦
      hpair_int i j]
    calc ∑ i : Fin n, ∫ x, ∑ j : Fin n, (w i * w j) * (x i * x j) ∂μ
        = ∑ i : Fin n, ∑ j : Fin n, ∫ x, (w i * w j) * (x i * x j) ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ integral_finset_sum_aux _ _ fun j _ ↦ hpair_int i j
      _ = ∑ i : Fin n, v * (w i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single i]
          · rw [integral_const_mul]
            have hsq : ∫ x, x i * x i ∂μ = v := by
              simpa [sq, hv_coe] using (integral_coord_pow_iidGaussian (n := n) v0 2 i).trans
                (integral_sq_gaussianReal v0)
            rw [hsq]; ring
          · intro j _ hji
            rw [integral_const_mul, integral_coord_mul_iidGaussian v0 hji.symm (fun t ↦ t)
              (fun t ↦ t)]
            simp [integral_id_gaussianReal]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = v * ∑ i : Fin n, (w i) ^ 2 := by rw [← Finset.mul_sum]
  have hcheb := chebyshev_real_gt hf_sq_int hf_meas (mul_pos hn_pos hδ)
  rw [hvar] at hcheb
  refine hcheb.trans_eq ?_
  ring

end Concentration

/-! ### 4. Costa Gaussian Covering Lemma -/

section CostaCovering

/-- Typical covering set for Costa dirty-paper coding: vectors $u \in \mathbb{R}^n$ whose
residual $x = u - \gamma \lambda c_0$ has empirical power close to $Q$ and small inner product
with $c_0$. -/
def costaCoverSet (n : ℕ) (Q γ lam δ : ℝ) (c₀ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {u | |(∑ i : Fin n, (u i - γ * (lam * c₀ i)) ^ 2) - (n : ℝ) * Q| ≤ (n : ℝ) * δ ∧
    |∑ i : Fin n, (u i - γ * (lam * c₀ i)) * c₀ i| ≤ (n : ℝ) * δ}

theorem costaCoverSet_def (n : ℕ) (Q γ lam δ : ℝ) (c₀ : Fin n → ℝ) :
    costaCoverSet n Q γ lam δ c₀ =
      {u | |(∑ i : Fin n, (u i - γ * (lam * c₀ i)) ^ 2) - (n : ℝ) * Q| ≤ (n : ℝ) * δ ∧
        |∑ i : Fin n, (u i - γ * (lam * c₀ i)) * c₀ i| ≤ (n : ℝ) * δ} := by rfl

@[simp, grind =]
theorem mem_costaCoverSet_iff {n : ℕ} {Q γ lam δ : ℝ} {c₀ u : Fin n → ℝ} :
    u ∈ costaCoverSet n Q γ lam δ c₀ ↔
      |(∑ i : Fin n, (u i - γ * (lam * c₀ i)) ^ 2) - (n : ℝ) * Q| ≤ (n : ℝ) * δ ∧
        |∑ i : Fin n, (u i - γ * (lam * c₀ i)) * c₀ i| ≤ (n : ℝ) * δ := Iff.rfl

/-- `costaCoverSet` is measurable. -/
theorem measurableSet_costaCoverSet (n : ℕ) (Q γ lam δ : ℝ) (c₀ : Fin n → ℝ) :
    MeasurableSet (costaCoverSet n Q γ lam δ c₀) := by
  rw [costaCoverSet_def]
  have h1 : Measurable (fun u : Fin n → ℝ ↦
      (∑ i : Fin n, (u i - γ * (lam * c₀ i)) ^ 2) - (n : ℝ) * Q) :=
    (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).sub measurable_const).pow_const 2).sub measurable_const
  have h2 : Measurable (fun u : Fin n → ℝ ↦
      ∑ i : Fin n, (u i - γ * (lam * c₀ i)) * c₀ i) :=
    Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).sub measurable_const).mul measurable_const
  exact (measurableSet_le (continuous_abs.measurable.comp h1) measurable_const).inter
    (measurableSet_le (continuous_abs.measurable.comp h2) measurable_const)

/-- Explicit Radon-Nikodym exponent constant $C(Q, \gamma, \lambda)$ for the Costa covering
density ratio bound. -/
def costaCoverConst (Q γ lam : ℝ) : ℝ := (2 * Q)⁻¹ + |γ * lam| / Q + 2⁻¹

theorem costaCoverConst_def (Q γ lam : ℝ) :
    costaCoverConst Q γ lam = (2 * Q)⁻¹ + |γ * lam| / Q + 2⁻¹ := by rfl

theorem costaCoverConst_pos {Q : ℝ} (hQ : 0 < Q) (γ lam : ℝ) :
    0 < costaCoverConst Q γ lam := by
  rw [costaCoverConst_def]; positivity

/-- **Costa Gaussian Covering Lower Bound**: for a single draw
$U \sim \mathcal{N}(0, (Q + \gamma^2 \lambda^2) I_n)$ and any state vector $c_0$ with
$|\|c_0\|^2 - n| \le n \delta_0$, when $n$ is large enough that
$(2 Q^2 + Q (1 + \delta_0)) / (n \delta^2) \le 1 / 2$,
$\mathbb{P}(U \in \mathrm{costaCoverSet}) \ge
\frac{1}{2} (Q / v)^{n / 2} \exp(-C n (\delta + \delta_0))$. -/
theorem costa_covering_prob_ge {n : ℕ} (hn : 1 ≤ n) {Q γ lam δ δ₀ : ℝ}
    (hQ : 0 < Q) (hδ : 0 < δ) (hδ₀ : 0 ≤ δ₀) {c₀ : Fin n → ℝ}
    (hc₀ : |(∑ i : Fin n, (c₀ i) ^ 2) - (n : ℝ)| ≤ (n : ℝ) * δ₀)
    (hn_large : (2 * Q ^ 2 + Q * (1 + δ₀)) / ((n : ℝ) * δ ^ 2) ≤ 2⁻¹) :
    (1 / 2 : ℝ) * (Q / (Q + γ ^ 2 * lam ^ 2)) ^ ((n : ℝ) / 2) *
        Real.exp (-costaCoverConst Q γ lam * (n : ℝ) * (δ + δ₀)) ≤
      (iidGaussianMeasure n (Q + γ ^ 2 * lam ^ 2).toNNReal).real
        (costaCoverSet n Q γ lam δ c₀) := by
  set v := Q + γ ^ 2 * lam ^ 2
  have hv_pos : 0 < v := by positivity
  have hv_ge_Q : Q ≤ v := le_add_of_nonneg_right (by positivity)
  have hv_ne : v.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hv_pos)
  have hQ_ne : Q.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hQ)
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv_pos.le
  have hQ_coe : (Q.toNNReal : ℝ) = Q := Real.coe_toNNReal Q hQ.le
  set S := costaCoverSet n Q γ lam δ c₀
  have hS_meas : MeasurableSet S := measurableSet_costaCoverSet n Q γ lam δ c₀
  set m : Fin n → ℝ := fun i ↦ γ * (lam * c₀ i)
  set p := iidGaussianMeasure n v.toNNReal
  set q := Measure.pi (fun i : Fin n ↦ gaussianReal (m i) Q.toNNReal)
  have hp_eq : p = (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
      (fun u ↦ ∏ i, gaussianPDF 0 v.toNNReal (u i)) := by
    dsimp only [p]; rw [iidGaussianMeasure_def]
    exact pi_gaussianReal_eq_withDensity (fun _ ↦ 0) hv_ne
  have hq_eq : q = (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).withDensity
      (fun u ↦ ∏ i, gaussianPDF (m i) Q.toNNReal (u i)) :=
    pi_gaussianReal_eq_withDensity m hQ_ne
  set factor : ℝ := (Q / v) ^ ((n : ℝ) / 2) *
    Real.exp (-costaCoverConst Q γ lam * (n : ℝ) * (δ + δ₀))
  have hfactor_nonneg : 0 ≤ factor := by positivity
  -- Step 1: Pointwise density ratio bound on S
  have hdens : ∀ u ∈ S,
      ENNReal.ofReal factor * (∏ i, gaussianPDF (m i) Q.toNNReal (u i)) ≤
        ∏ i, gaussianPDF 0 v.toNNReal (u i) := fun u hu ↦ by
    simp only [gaussianPDF_def,
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul hfactor_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal_def, hv_coe, hQ_coe, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Real.exp_sum]
    have hconst_eq : (√(2 * Real.pi * v))⁻¹ ^ n =
        (Q / v) ^ ((n : ℝ) / 2) * (√(2 * Real.pi * Q))⁻¹ ^ n := by
      have h1 : (√(2 * Real.pi * v))⁻¹ = (Q / v) ^ (1 / 2 : ℝ) * (√(2 * Real.pi * Q))⁻¹ := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_div hQ.le]
        have hsqv : √(2 * Real.pi * v) = √(2 * Real.pi) * √v :=
          Real.sqrt_mul (by positivity) v
        have hsqQ : √(2 * Real.pi * Q) = √(2 * Real.pi) * √Q :=
          Real.sqrt_mul (by positivity) Q
        rw [hsqv, hsqQ]
        have hpi0 : √(2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        have hQ0 : √Q ≠ 0 := Real.sqrt_ne_zero'.mpr hQ
        have hv0 : √v ≠ 0 := Real.sqrt_ne_zero'.mpr hv_pos
        field_simp [hpi0, hQ0, hv0]
      rw [h1, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hQ.le hv_pos.le)]
      congr 2; ring
    have hexp_le : -costaCoverConst Q γ lam * (n : ℝ) * (δ + δ₀) +
        ∑ i : Fin n, -(u i - m i) ^ 2 / (2 * Q) ≤ ∑ i : Fin n, -(u i) ^ 2 / (2 * v) := by
      set x : Fin n → ℝ := fun i ↦ u i - m i
      have hu_eq : ∀ i, u i = x i + m i := fun i ↦ by dsimp only [x]; ring
      have hsum_u : ∑ i : Fin n, (u i) ^ 2 =
          (∑ i : Fin n, (x i) ^ 2) + 2 * (γ * lam) * (∑ i : Fin n, x i * c₀ i) +
            γ ^ 2 * lam ^ 2 * (∑ i : Fin n, (c₀ i) ^ 2) := by
        have hpt : ∀ i, (u i) ^ 2 = (x i) ^ 2 + 2 * (γ * lam) * (x i * c₀ i) +
            γ ^ 2 * lam ^ 2 * (c₀ i) ^ 2 := fun i ↦ by rw [hu_eq i]; dsimp only [m]; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdiff_id : (∑ i : Fin n, (x i) ^ 2) / (2 * Q) - (∑ i : Fin n, (u i) ^ 2) / (2 * v) =
          ((2 * Q)⁻¹ - (2 * v)⁻¹) * ((∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * Q) -
            (γ * lam / v) * (∑ i : Fin n, x i * c₀ i) -
            (γ ^ 2 * lam ^ 2 / (2 * v)) * ((∑ i : Fin n, (c₀ i) ^ 2) - (n : ℝ)) := by
        rw [hsum_u]
        have hvdef : v = Q + γ ^ 2 * lam ^ 2 := rfl
        field_simp [hQ.ne', hv_pos.ne']
        rw [hvdef]; ring
      have h1_bound : -((2 * Q)⁻¹ * ((n : ℝ) * δ)) ≤
          ((2 * Q)⁻¹ - (2 * v)⁻¹) * ((∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * Q) := by
        have hcoeff_nonneg : 0 ≤ (2 * Q)⁻¹ - (2 * v)⁻¹ := by
          rw [sub_nonneg]; exact inv_anti₀ (by positivity) (by linarith)
        have hcoeff_le : (2 * Q)⁻¹ - (2 * v)⁻¹ ≤ (2 * Q)⁻¹ := by
          linarith [inv_pos.mpr (show 0 < 2 * v by positivity)]
        have habs : |(∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * Q| ≤ (n : ℝ) * δ := hu.1
        have hlo := (abs_le.mp habs).1
        nlinarith [show 0 ≤ (n : ℝ) * δ by positivity]
      have h2_bound : -(|γ * lam| / Q * ((n : ℝ) * δ)) ≤
          -(γ * lam / v) * (∑ i : Fin n, x i * c₀ i) := by
        have habs : |∑ i : Fin n, x i * c₀ i| ≤ (n : ℝ) * δ := hu.2
        have hmul : |(γ * lam / v) * (∑ i : Fin n, x i * c₀ i)| ≤
            |γ * lam| / Q * ((n : ℝ) * δ) := by
          rw [abs_mul, abs_div, abs_of_pos hv_pos]
          have hdiv : |γ * lam| / v ≤ |γ * lam| / Q :=
            div_le_div_of_nonneg_left (abs_nonneg _) hQ hv_ge_Q
          exact mul_le_mul hdiv habs (abs_nonneg _) (by positivity)
        linarith [(abs_le.mp hmul).2]
      have h3_bound : -(2⁻¹ * ((n : ℝ) * δ₀)) ≤
          -(γ ^ 2 * lam ^ 2 / (2 * v)) * ((∑ i : Fin n, (c₀ i) ^ 2) - (n : ℝ)) := by
        have hcoeff_le : γ ^ 2 * lam ^ 2 / (2 * v) ≤ 2⁻¹ := by
          rw [div_le_iff₀ (by positivity)]
          have : γ ^ 2 * lam ^ 2 ≤ v := by dsimp only [v]; linarith
          linarith
        have hcoeff_nonneg : 0 ≤ γ ^ 2 * lam ^ 2 / (2 * v) := by positivity
        have hhi := (abs_le.mp hc₀).2
        nlinarith [show 0 ≤ (n : ℝ) * δ₀ by positivity]
      have hsum_neg : ∀ (f : Fin n → ℝ) (c : ℝ),
          ∑ i : Fin n, -(f i) / c = -(∑ i : Fin n, f i) / c := fun f c ↦ by
        rw [← Finset.sum_div, Finset.sum_neg_distrib]
      rw [hsum_neg, hsum_neg]
      have hcomb : -costaCoverConst Q γ lam * (n : ℝ) * (δ + δ₀) ≤
          (∑ i : Fin n, (x i) ^ 2) / (2 * Q) - (∑ i : Fin n, (u i) ^ 2) / (2 * v) := by
        rw [hdiff_id, costaCoverConst_def]
        have hnd : (0 : ℝ) ≤ (n : ℝ) * δ := by positivity
        have hnd0 : (0 : ℝ) ≤ (n : ℝ) * δ₀ := by positivity
        have h1 : (2 * Q)⁻¹ * ((n : ℝ) * δ) ≤ (2 * Q)⁻¹ * ((n : ℝ) * (δ + δ₀)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : |γ * lam| / Q * ((n : ℝ) * δ) ≤ |γ * lam| / Q * ((n : ℝ) * (δ + δ₀)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 : 2⁻¹ * ((n : ℝ) * δ₀) ≤ 2⁻¹ * ((n : ℝ) * (δ + δ₀)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hneg_div : ∀ a b : ℝ, -a / b = -(a / b) := fun a b ↦ neg_div b a
      rw [hneg_div, hneg_div]
      linarith
    calc factor * ((√(2 * Real.pi * Q))⁻¹ ^ n * Real.exp (∑ i, -(u i - m i) ^ 2 / (2 * Q)))
        = (Q / v) ^ ((n : ℝ) / 2) * (√(2 * Real.pi * Q))⁻¹ ^ n *
            (Real.exp (-costaCoverConst Q γ lam * (n : ℝ) * (δ + δ₀)) *
              Real.exp (∑ i, -(u i - m i) ^ 2 / (2 * Q))) := by dsimp only [factor]; ring
      _ = (√(2 * Real.pi * v))⁻¹ ^ n *
            Real.exp (-costaCoverConst Q γ lam * (n : ℝ) * (δ + δ₀) +
              ∑ i, -(u i - m i) ^ 2 / (2 * Q)) := by rw [← hconst_eq, ← Real.exp_add]
      _ ≤ (√(2 * Real.pi * v))⁻¹ ^ n * Real.exp (∑ i, -(u i) ^ 2 / (2 * v)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
  -- Step 2: Integrate the density ratio over S
  have hp_ge_q : factor * q.real S ≤ p.real S := by
    have hlint : ENNReal.ofReal factor * q S ≤ p S := by
      rw [hp_eq, hq_eq, withDensity_apply _ hS_meas, withDensity_apply _ hS_meas,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hp_meas : Measurable (fun u : Fin n → ℝ ↦ ∏ i, gaussianPDF 0 v.toNNReal (u i)) :=
        Finset.measurable_prod _ fun i _ ↦
          (measurable_gaussianPDF 0 v.toNNReal).comp (measurable_pi_apply i)
      exact setLIntegral_mono_ae hp_meas.aemeasurable (Eventually.of_forall hdens)
    have htoReal := ENNReal.toReal_mono (measure_ne_top p S) hlint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfactor_nonneg] at htoReal
    exact htoReal
  -- Step 3: Show q.real S ≥ 1 / 2 via translation to iidGaussianMeasure n Q.toNNReal
  have hq_map : q = (iidGaussianMeasure n Q.toNNReal).map (fun x i ↦ x i + m i) := by
    have hcoord : ∀ i : Fin n,
        gaussianReal (m i) Q.toNNReal = (gaussianReal 0 Q.toNNReal).map (· + m i) := fun i ↦ by
      rw [gaussianReal_map_add_const, zero_add]
    dsimp only [q]
    simp_rw [hcoord]
    rw [iidGaussianMeasure_def]
    exact (Measure.pi_map_pi (fun i ↦ (measurable_id.add_const (m i)).aemeasurable)).symm
  have hq_real_eq : q.real S =
      (iidGaussianMeasure n Q.toNNReal).real
        {x | |(∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * Q| ≤ (n : ℝ) * δ ∧
          |∑ i : Fin n, x i * c₀ i| ≤ (n : ℝ) * δ} := by
    have hshift_meas : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ x i + m i) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).add measurable_const
    rw [hq_map, Measure.real, Measure.map_apply hshift_meas hS_meas, ← Measure.real]
    congr 1; ext x; simp [S, costaCoverSet_def, m]
  have hq_ge : (1 / 2 : ℝ) ≤ q.real S := by
    rw [hq_real_eq]
    set μQ := iidGaussianMeasure n Q.toNNReal
    set A₁ : Set (Fin n → ℝ) := {x | |(∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * Q| > (n : ℝ) * δ}
    set A₂ : Set (Fin n → ℝ) := {x | |∑ i : Fin n, x i * c₀ i| > (n : ℝ) * δ}
    have hcompl : {x | |(∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * Q| ≤ (n : ℝ) * δ ∧
        |∑ i : Fin n, x i * c₀ i| ≤ (n : ℝ) * δ} = (A₁ ∪ A₂)ᶜ := by
      ext x; simp [A₁, A₂]
    have hA₁_meas : MeasurableSet A₁ :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2).sub
          measurable_const))
    have hA₂_meas : MeasurableSet A₂ :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul measurable_const))
    rw [hcompl, probReal_compl_eq_one_sub (hA₁_meas.union hA₂_meas)]
    have hunion : μQ.real (A₁ ∪ A₂) ≤ μQ.real A₁ + μQ.real A₂ := measureReal_union_le A₁ A₂
    have hb1 : μQ.real A₁ ≤ 2 * Q ^ 2 / ((n : ℝ) * δ ^ 2) :=
      iidGaussian_sq_norm_dev_prob_le hn hQ.le hδ
    have hb2 : μQ.real A₂ ≤ Q * (∑ i : Fin n, (c₀ i) ^ 2) / ((n : ℝ) ^ 2 * δ ^ 2) :=
      iidGaussian_inner_dev_prob_le hn hQ.le hδ c₀
    have hc₀_hi : ∑ i : Fin n, (c₀ i) ^ 2 ≤ (n : ℝ) * (1 + δ₀) := by
      have := (abs_le.mp hc₀).2; linarith
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hb2' : Q * (∑ i : Fin n, (c₀ i) ^ 2) / ((n : ℝ) ^ 2 * δ ^ 2) ≤
        Q * (1 + δ₀) / ((n : ℝ) * δ ^ 2) := by
      calc Q * (∑ i : Fin n, (c₀ i) ^ 2) / ((n : ℝ) ^ 2 * δ ^ 2)
          ≤ Q * ((n : ℝ) * (1 + δ₀)) / ((n : ℝ) ^ 2 * δ ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc₀_hi hQ.le) (by positivity)
        _ = Q * (1 + δ₀) / ((n : ℝ) * δ ^ 2) := by field_simp [hn_pos.ne', hδ.ne']
    have hsum_le : μQ.real (A₁ ∪ A₂) ≤ 2⁻¹ := by
      calc μQ.real (A₁ ∪ A₂)
          ≤ 2 * Q ^ 2 / ((n : ℝ) * δ ^ 2) + Q * (1 + δ₀) / ((n : ℝ) * δ ^ 2) := by linarith
        _ = (2 * Q ^ 2 + Q * (1 + δ₀)) / ((n : ℝ) * δ ^ 2) := by rw [← add_div]
        _ ≤ 2⁻¹ := hn_large
    linarith
  calc (1 / 2 : ℝ) * (Q / v) ^ ((n : ℝ) / 2) *
        Real.exp (-costaCoverConst Q γ lam * (n : ℝ) * (δ + δ₀))
      = factor * (1 / 2 : ℝ) := by dsimp only [factor]; ring
    _ ≤ factor * q.real S := mul_le_mul_of_nonneg_left hq_ge hfactor_nonneg
    _ ≤ p.real S := hp_ge_q

/-- **Costa Bin Covering Failure Bound**: for $L$ i.i.d. draws $U_1, \dots, U_L \sim
\mathcal{N}(0, v I_n)$, the probability that none falls in $S$ is at most
$\exp(-L \cdot \mathbb{P}(U_1 \in S))$. -/
theorem costa_bin_covering_fail_le {n L : ℕ} {v : ℝ≥0} {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin L ↦ iidGaussianMeasure n v).real {u | ∀ ℓ : Fin L, u ℓ ∉ S} ≤
      Real.exp (-(L : ℝ) * (iidGaussianMeasure n v).real S) := by
  set p := iidGaussianMeasure n v
  have hle1 : p.real S ≤ 1 := by
    rw [Measure.real, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hset : {u : Fin L → Fin n → ℝ | ∀ ℓ : Fin L, u ℓ ∉ S} =
      Set.univ.pi (fun _ : Fin L ↦ Sᶜ) := by
    ext u; simp
  rw [hset, Measure.real, Measure.pi_pi]
  have hcompl : p Sᶜ = ENNReal.ofReal (1 - p.real S) := by
    rw [measure_compl hS (measure_ne_top p S), measure_univ, Measure.real,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top p S)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcompl,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr hle1),
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hle1) L)]
  have h1 : 1 - p.real S ≤ Real.exp (-p.real S) := by
    have := Real.add_one_le_exp (-p.real S); linarith
  calc (1 - p.real S) ^ L
      ≤ (Real.exp (-p.real S)) ^ L :=
        pow_le_pow_left₀ (sub_nonneg.mpr hle1) h1 L
    _ = Real.exp ((L : ℝ) * (-p.real S)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-(L : ℝ) * p.real S) := by congr 1; ring

end CostaCovering

/-! ### 5. Deterministic Code Extraction and Measurable Selection -/

section ExtractionAndSelection

/-- **Deterministic Code Extraction**: if an integrable function $f$ on a probability space has
expectation at most $\varepsilon$, then there exists an outcome $\omega$ with
$f(\omega) \le \varepsilon$. -/
theorem exists_of_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_int : Integrable f μ) {ε : ℝ}
    (h_le : ∫ ω, f ω ∂μ ≤ ε) : ∃ ω : Ω, f ω ≤ ε := by
  by_contra hnot
  push Not at hnot
  have hdiff_nn : 0 ≤ fun ω ↦ f ω - ε := fun ω ↦ sub_nonneg.mpr (hnot ω).le
  have hdiff_int : Integrable (fun ω ↦ f ω - ε) μ := hf_int.sub (integrable_const ε)
  have hsupp : Function.support (fun ω ↦ f ω - ε) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ sub_ne_zero.mpr (hnot ω).ne'
  have hpos : 0 < ∫ ω, (f ω - ε) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hdiff_nn hdiff_int, hsupp, measure_univ]
    exact one_pos
  rw [integral_sub hf_int (integrable_const ε), integral_const, probReal_univ, one_smul] at hpos
  linarith

/-- Measurability of the fiber probability $x \mapsto \nu(\{y \mid (x, y) \in S\})$ for a
jointly measurable set $S$. -/
theorem measurable_measure_real_prodMk_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SigmaFinite ν] {S : Set (α × β)} (hS : MeasurableSet S) :
    Measurable (fun x : α ↦ ν.real {y : β | (x, y) ∈ S}) := by
  have h1 : Measurable (fun x : α ↦ ν (Prod.mk x ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  exact ENNReal.measurable_toReal.comp h1

/-- Fubini formula for product-measure probabilities in `Measure.real`. -/
theorem integral_prod_measure_real_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    ∫ x, ν.real {y : β | (x, y) ∈ S} ∂μ = (μ.prod ν).real S := by
  have hmeas : Measurable (fun x : α ↦ ν (Prod.mk x ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  have hfin : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' S) < ⊤ :=
    Eventually.of_forall fun x ↦ measure_lt_top ν _
  have hint : ∫⁻ x, ν (Prod.mk x ⁻¹' S) ∂μ = (μ.prod ν) S := (Measure.prod_apply hS).symm
  have hreal := integral_toReal hmeas.aemeasurable hfin
  rw [hint] at hreal
  have hfn : (fun x : α ↦ ν.real {y : β | (x, y) ∈ S}) =
      fun x : α ↦ (ν (Prod.mk x ⁻¹' S)).toReal := by ext x; rfl
  rw [hfn, Measure.real]
  exact hreal

/-- Deterministic first-match selector over a list of candidate indices: returns the first
element `b ∈ l` satisfying `P b x`, or `d` if none satisfies `P b x`. -/
def selectFirst {α β : Type*} (l : List β) (P : β → α → Prop) [∀ b x, Decidable (P b x)]
    (d : β) (x : α) : β :=
  l.foldr (fun b acc ↦ if P b x then b else acc) d

theorem selectFirst_def {α β : Type*} (l : List β) (P : β → α → Prop) [∀ b x, Decidable (P b x)]
    (d : β) (x : α) :
    selectFirst l P d x = l.foldr (fun b acc ↦ if P b x then b else acc) d := by rfl

@[simp, grind =]
theorem selectFirst_nil {α β : Type*} (P : β → α → Prop) [∀ b x, Decidable (P b x)]
    (d : β) (x : α) : selectFirst [] P d x = d := by rfl

@[simp, grind =]
theorem selectFirst_cons {α β : Type*} (b : β) (l : List β) (P : β → α → Prop)
    [∀ b x, Decidable (P b x)] (d : β) (x : α) :
    selectFirst (b :: l) P d x = if P b x then b else selectFirst l P d x := by rfl

/-- `selectFirst` is measurable whenever each predicate slice `{x | P b x}` is measurable. -/
theorem measurable_selectFirst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (l : List β) (P : β → α → Prop) [∀ b x, Decidable (P b x)] (d : β)
    (hP : ∀ b ∈ l, MeasurableSet {x | P b x}) :
    Measurable (selectFirst l P d) := by
  induction l with
  | nil => exact measurable_const
  | cons b tl ih =>
    have hEq : selectFirst (b :: tl) P d =
        fun x ↦ if P b x then b else selectFirst tl P d x := by
      ext x; exact selectFirst_cons b tl P d x
    rw [hEq]
    exact Measurable.ite (hP b (List.mem_cons_self ..)) measurable_const
      (ih fun c hc ↦ hP c (List.mem_cons_of_mem b hc))

/-- Whenever some element of `l` satisfies `P · x`, the selected element satisfies `P · x` and
belongs to `l`. -/
theorem selectFirst_spec {α β : Type*} (l : List β) (P : β → α → Prop) [∀ b x, Decidable (P b x)]
    (d : β) {x : α} (hex : ∃ b ∈ l, P b x) :
    selectFirst l P d x ∈ l ∧ P (selectFirst l P d x) x := by
  induction l with
  | nil => rcases hex with ⟨b, hb, _⟩; exact absurd hb List.not_mem_nil
  | cons b tl ih =>
    rw [selectFirst_cons]
    by_cases hb : P b x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
      exact ⟨List.mem_cons_self .., hb⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
      rcases hex with ⟨c, hc, hPc⟩
      rcases List.mem_cons.mp hc with rfl | hctl
      · exact absurd hPc hb
      · rcases ih ⟨c, hctl, hPc⟩ with ⟨hm, hP⟩
        exact ⟨List.mem_cons_of_mem b hm, hP⟩

/-- If `b₀ ∈ l` satisfies `P b₀ x` and no element `b ∈ l` with `f b ≠ f b₀` satisfies `P b x`,
then `f (selectFirst l P d x) = f b₀`. -/
theorem selectFirst_map_eq {α β γ : Type*} (l : List β) (P : β → α → Prop)
    [∀ b x, Decidable (P b x)] (d : β) (f : β → γ) {b₀ : β} {x : α}
    (hb₀ : b₀ ∈ l) (hP₀ : P b₀ x) (huniq : ∀ b ∈ l, P b x → f b = f b₀) :
    f (selectFirst l P d x) = f b₀ := by
  rcases selectFirst_spec l P d ⟨b₀, hb₀, hP₀⟩ with ⟨hm, hP⟩
  exact huniq _ hm hP

end ExtractionAndSelection

end Papers.arxiv_0812_4985

end
